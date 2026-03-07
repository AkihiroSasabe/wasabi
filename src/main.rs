#![no_std]
#![no_main]
#![feature(offset_of)]

use core::arch::asm;
use core::cmp::min;
use core::fmt;
use core::fmt::Write;
use core::mem::offset_of;
use core::mem::size_of;
use core::panic::PanicInfo;
use core::ptr::null_mut;
use core::writeln;

type EfiVoid = u8;
type EfiHandle = u64;
type Result<T> = core::result::Result<T, &'static str>;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EfiGuid {
    data0: u32,
    data1: u16,
    data2: u16,
    data3: [u8; 8],
}

const EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID: EfiGuid = EfiGuid {
    data0: 0x9042a9de,
    data1: 0x23dc,
    data2: 0x4a38,
    data3: [0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a],
};

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[must_use]
#[repr(u64)]
enum EfiStatus {
    Success = 0,
}

#[repr(i64)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(non_camel_case_types)]
pub enum EfiMemoryType {
    RESERVED = 0,     // i64 の 0
    LOADER_CODE,      // i64 の 1
    LOADER_DATA,      // i64 の 2
    BOOT_SERVICES_CODE,
    BOOT_SERVICES_DATA,
    RUNTIME_SERVICES_CODE,
    RUNTIME_SERVICES_DATA,
    CONVENTIONAL_MEMORY,
    UNUSABLE_MEMORY,
    ACPI_RECLAIM_MEMORY,
    ACPI_MEMORY_NVS,
    MEMORY_MAPPED_IO,
    MEMORY_MAPPED_IO_PORT_SPACE,
    PAL_CODE,
    PERIPHERAL_MEMORY,
}


//
// MemoryMapHolder
// UEFIから受け取った生バイト列[u8; 32768]を保持する入れ物。
// エントリが何バイト単位で並んでいるか（ descriptor_size ）も記憶する
// 
// MemoryMapIterator
// ofsカーソルをdescriptor_sizeずつ進めながら、
// バイト列の各部分を&EfiMemoryDescriptor にunsafeキャストして1件ずつ返すイテレータ
// 
// EfiMemoryDescriptor
// 1つのメモリ領域 を表すCレイアウト構造体。例：アドレス0x100000から512ページの通常メモリ
//
// MemoryMapHolder.iter() を呼ぶと、MemoryMapIterator が返る。


#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EfiMemoryDescriptor {
    memory_type: EfiMemoryType, // この領域の用途（例：CONVENTIONAL_MEMORY = OSが自由に使える通常RAM）
    physical_start: u64, // 領域の物理アドレス先頭（例：0x00100000）
    virtual_start: u64, // 仮想アドレス先頭（ExitBootServices後にOSが設定するまでは未使用）
    number_of_pages: u64, // 領域のサイズ（単位：4KiBページ。10なら40KiB）
    attribute: u64, // キャッシュ可否・書き込み可否などのメモリ属性フラグ
}

const MEMORY_MAP_BUFFER_SIZE: usize = 0x8000; // 8 * 16^3 = 2^15 = 32_768

struct MemoryMapHolder {
    memory_map_buffer: [u8; MEMORY_MAP_BUFFER_SIZE], // get_memory_map() がエントリを書き込む生バッファ。複数の EfiMemoryDescriptor が連続して並ぶ
    memory_map_size: usize, // バッファのうち実際に書き込まれたバイト数（呼び出し前はバッファ全サイズを渡す）
    map_key: usize, // この時点のメモリマップを一意に示すキー。ExitBootServices() に渡して「マップが変わっていないこと」を証明する
    descriptor_size: usize, // 1エントリのバイト数。UEFIバージョンによって変わるため固定値にできない（これを使ってイテレートする）
    descriptor_version: u32, // EfiMemoryDescriptor 構造体のバージョン番号（現在は 1 が一般的）
}
struct MemoryMapIterator<'a> {
    map: &'a MemoryMapHolder, // 走査対象の MemoryMapHolder への参照
    ofs: usize, // 次に読み出すエントリのバイトオフセット。next() が呼ばれるたびに descriptor_size だけ進む。 memory_map_size 以上になると None を返して終了
}
impl<'a> Iterator for MemoryMapIterator<'a> {
    type Item = &'a EfiMemoryDescriptor;

    fn next(&mut self) -> Option<&'a EfiMemoryDescriptor> {
        if self.ofs >= self.map.memory_map_size {
            None
        } else {
            let e: &EfiMemoryDescriptor = unsafe {
                &*(self.map.memory_map_buffer.as_ptr().add(self.ofs) 
                    as *const EfiMemoryDescriptor) // ← バイト列を構造体として解釈
            };
            self.ofs += self.map.descriptor_size; // ← 次エントリへ
            Some(e)
        }
    }
}

impl MemoryMapHolder {
    pub const fn new() -> MemoryMapHolder {
        MemoryMapHolder {
            memory_map_buffer: [0; MEMORY_MAP_BUFFER_SIZE],
            memory_map_size: MEMORY_MAP_BUFFER_SIZE,
            map_key: 0,
            descriptor_size: 0,
            descriptor_version: 0,
        }
    }
    pub fn iter(&self) -> MemoryMapIterator {
        MemoryMapIterator { map: self, ofs: 0 }
    }
}

// #[repr(C)] は構造体のメモリレイアウトを C と同じにする属性です。
// Rust はデフォルトでフィールドの並び順やパディングをコンパイラが自由に最適化します。そのため、メモリ上の配置が保証されません。
#[repr(C)]
struct EfiBootServicesTable {
    // _reserved0: [u64; 40],
    _reserved0: [u64; 7], // オフセット 0〜55 (64bitx 7 = 8バイト x 7個 = 56バイト）。実は7フィールドが省略されている

    // extern "win64" は 呼び出し規約（calling convention） を指定するキーワードです。UEFI ファームウェアは Windows x64 ABI で書かれた関数テーブルを提供します。
    // Rust のデフォルト ABI（extern "Rust"）とは異なるため、明示的に指定しないとレジスタの使い方が食い違い、クラッシュや誤動作が起きます。
    get_memory_map: extern "win64" fn(
        memory_map_size: *mut usize, // *mut T — 型 T への可変生ポインタ。usize 型の値が置かれたメモリアドレスを渡し、呼び出し先がその値を書き換える。UEFI のファームウェアは C で書かれており、関数シグネチャも C の ABI（ここでは extern "win64"）に従う。C には借用チェッカーも生存期間も存在しないため、Rust 側も C と同じ「ただのアドレス」として渡す必要がある。
        memory_map: *mut u8, // EfiMemoryDescriptor が並ぶバッファへのポインタ
        map_key: *mut usize, // ExitBootServices に渡す「マップ変更検知キー」
        descriptor_size: *mut usize, // 1エントリのバイト数
        descriptor_version: *mut u32, // EfiMemoryDescriptor のバージョン番号(通常は 1)
    ) -> EfiStatus,

    // _reserved1: [u64; 32],
    _reserved1: [u64; 21], // オフセット64-231(64bit=8byte x 21個) -> 21フィールド分省略

    // UEFI ブートフェーズの終了を宣言する最重要関数。呼び出し後：
    // UEFI BootServices はすべて使用不可になる
    // OS がメモリの完全な制御権を取得する
    // map_key が古い（呼び出し間にメモリマップが変化した）場合は
    // EFI_INVALID_PARAMETER が返るため、get_memory_map -> exit_boot_services をアトミックに近い形で呼ぶ必要がある
    exit_boot_services:
        extern "win64" fn(
            image_handle: EfiHandle, // efi_main に渡された自分自身のハンドル
            map_key: usize // get_memory_map で取得した直近のキー
        ) -> EfiStatus,

    _reserved4: [u64; 10],

    // GUID を指定してシステム上で唯一のプロトコルインスタンスを検索します。
    // このコードでは EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID を渡すことで 
    // GOP（グラフィックス描画インタフェース）を取得し、
    // フレームバッファアドレスを得るために使っています。
    locate_protocol: extern "win64" fn(
        protocol: *const EfiGuid, // 探したいプロトコルの GUID
        registration: *const EfiVoid, // 通常 null（RegisterProtocolNotify 用）
        interface: *mut *mut EfiVoid, // 見つかったプロトコルへのポインタが書き込まれる
    ) -> EfiStatus,
}

impl EfiBootServicesTable {
    fn get_memory_map(&self, map: &mut MemoryMapHolder) -> EfiStatus {
        (self.get_memory_map)(
            &mut map.memory_map_size,
            map.memory_map_buffer.as_mut_ptr(),
            &mut map.map_key,
            &mut map.descriptor_size,
            &mut map.descriptor_version,
        )
    }
}


// 1. _reserved0: [u64; 7] と書いているのに offset_of! でアサートする意味は？
// ・ミスの検出（デフェンシブプログラミング）
// UEFI の ABI は非常に厳密で、1バイトでもズレると無音のクラッシュや不正メモリアクセスになります。[u64; 7] を [u64; 6] と書き間違えても、アサートがなければコンパイルは通り、実行時に壊れます。
// ・将来の変更への防護
// 誰かが構造体にフィールドを追加したり、型を変えたりしたとき、アサートが「契約違反」をコンパイル時に検出します。
// ・仕様との照合の明示
// コードが「UEFIスペックのオフセット 56 バイト目にこれがある」という事実を検証可能な形で文書化しています。コメントだけでは古くなっても気づけません。
// 2. const _: () = assert!(...) の意味
// assert! を普通に書くと実行時チェックになります（関数内で呼ばれたときだけ検証）。
// const _: () = assert!(...) と書くことでコンパイル時チェック（C++ の static_assert 相当）になります：
// 「このアサートをコンパイル時に確定的に検証せよ。実行ファイルには一切のオーバーヘッドを残すな」
// という意図です。実行時ゼロコストで、ビルドが通った瞬間にレイアウトの正しさが保証されます。
const _: () = assert!(offset_of!(EfiBootServicesTable, get_memory_map) == 56); // 56 バイト分のオフセット
const _: () = assert!(offset_of!(EfiBootServicesTable, exit_boot_services) == 232);
const _: () = assert!(offset_of!(EfiBootServicesTable, locate_protocol) == 320);



#[repr(C)]
struct EfiSystemTable {
    _reserved0: [u64; 12],
    pub boot_services: &'static EfiBootServicesTable, // &'static は 「プログラムが終了するまで有効な参照」 を意味するライフタイム注釈。
}
const _: () = assert!(offset_of!(EfiSystemTable, boot_services) == 96);

#[repr(C)]
#[derive(Debug)]
struct EfiGraphicsOutputProtocolPixelInfo {
    version: u32,
    pub horizontal_resolution: u32,
    pub vertical_resolution: u32,
    _padding0: [u32; 5],
    pub pixels_per_scan_line: u32,
}
const _: () = assert!(size_of::<EfiGraphicsOutputProtocolPixelInfo>() == 36);

#[repr(C)]
#[derive(Debug)]
struct EfiGraphicsOutputProtocolMode<'a> {
    pub max_mode: u32,
    pub mode: u32,
    pub info: &'a EfiGraphicsOutputProtocolPixelInfo,
    pub size_of_info: u64,
    pub frame_buffer_base: usize,
    pub frame_buffer_size: usize,
}

#[repr(C)]
#[derive(Debug)]
struct EfiGraphicsOutputProtocol<'a> {
    reserved: [u64; 3],
    pub mode: &'a EfiGraphicsOutputProtocolMode<'a>,
}

fn locate_graphic_protocol<'a>(
    efi_system_table: &EfiSystemTable,
) -> Result<&'a EfiGraphicsOutputProtocol<'a>> {
    let mut graphic_output_protocol = null_mut::<EfiGraphicsOutputProtocol>();
    let status = (efi_system_table.boot_services.locate_protocol)(
        &EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID,
        null_mut::<EfiVoid>(),
        &mut graphic_output_protocol as *mut *mut EfiGraphicsOutputProtocol as *mut *mut EfiVoid,
    );
    if status != EfiStatus::Success {
        return Err("Failed to locate graphics output protocol");
    }
    Ok(unsafe { &*graphic_output_protocol })
}

pub fn hlt() {
    unsafe { asm!("hlt") }
}


// mangle: 〔切ったりたたいたりして～を〕ずたずたにする、めちゃくちゃにする、押しつぶす
// Rust のコンパイラはデフォルトで関数名をマングル（変形）する。
// 例えば、 efi_main  →  _ZN6wasabi8efi_main17h1234567890abcdefE
// のような長い名前にエンコードされます（型情報・クレート名などを埋め込むため）。
// #[no_mangle] を付けると、この変形をやめて 
// バイナリ中の関数名を efi_main のままに保ちます。
// ターゲット x86_64-unknown-uefi はエントリーポイントとして efi_main という名前を期待しているため、この属性がないとリンカがエントリーポイントを見つけられずビルドに失敗します。
// efi_main の引数は、UEFIファームウェア（ここでは OVMF） が渡してきます。
// 起動の流れ：
// 
// QEMU 起動
//   └─ OVMF ファームウェアが初期化
//        └─ mnt/EFI/BOOT/BOOTX64.EFI を発見・ロード
//             └─ UEFI 仕様に従い efi_main を呼び出す
//                  ├─ 第1引数:  ImageHandle （ロードされた自分自身への識別子）
//                  └─ 第2引数:  *EFI_SYSTEM_TABLE （メモリマップ・プロトコル群へのアクセス口）
// ビルド成果物 (wasabi.efi) ← ディスク上のファイル
//          ↓  OVMFがメモリにロード
//   [メモリ上のイメージ管理構造体]  ← image_handle はここを指す
// 
// efi_system_table は、UEFIの 中央情報テーブル。ファームウェアが提供するあらゆるサービスへの入口。
//  フィールド	     　　説明
//  EFI_TABLE_HEADER	シグネチャ・バージョン等
//  FirmwareVendor	    "EDK II" などの文字列ポインタ
//  ConIn / ConOut	    キーボード入力 / テキスト出力プロトコル
//  BootServices	    このコードで使用。メモリマップ・プロトコルロケート等
//  RuntimeServices	    時刻取得・変数アクセス（ExitBootServices後も使える）
// OVMF（物理メモリ上）
//  ├─ image_handle ──→ [イメージ管理構造体]
//  └─ efi_system_table ──→ [EFI_SYSTEM_TABLE]
//                                └─ boot_services ──→ [EFI_BOOT_SERVICES]
//                                                           ├─ get_memory_map()
//                                                           └─ locate_protocol()
#[no_mangle]
fn efi_main(_image_handle: EfiHandle, efi_system_table: &EfiSystemTable) {
    // // println!("Hello, world!");
    // // locate_graphic_protocol() 関数はいったん、あるものと仮定。
    // let efi_graphics_output_protocol = locate_graphic_protocol(efi_system_table).unwrap();
    // let vram_addr = efi_graphics_output_protocol.mode.frame_buffer_base;
    // let vram_byte_size = efi_graphics_output_protocol.mode.frame_buffer_size;
    // let vram = unsafe {
    //     slice::from_raw_parts_mut(vram_addr as *mut u32, vram_byte_size / size_of::<u32>())
    // };
    // for e in vram {
    //     *e = 0xffffff;
    // }
    // vram を呼んで、色塗りした。
    let mut vram = init_vram(efi_system_table).expect("init_vram failed");
    for y in 0..vram.height {
        for x in 0..vram.width {
            if let Some(pixel) = vram.pixel_at_mut(x, y) {
                *pixel = 0x00ff00;
            }
        }
    }
    // for y in 0..vram.height {
    //     for x in 0..vram.width {
    //         if let Some(pixel) = vram.pixel_at_mut(x, y) {
    //             *pixel = 0x00ff00;
    //         }
    //     }
    // }
    // for y in 0..vram.height/2 {
    //     for x in 0..vram.width/2 {
    //         if let Some(pixel) = vram.pixel_at_mut(x, y) {
    //             *pixel = 0xff0000;
    //         }
    //     }
    // }
    let vw = vram.width();
    let vh = vram.height();
    fill_rect(&mut vram, 0x000000, 0, 0, vw, vh).expect("fill_rect failed");
    // fill_rect(&mut vram, 0xff0000, 32, 32, 32, 32).expect("fill_rect failed");
    // fill_rect(&mut vram, 0x00ff00, 64, 64, 64, 64).expect("fill_rect failed");
    // fill_rect(&mut vram, 0x0000ff, 128, 128, 128, 128).expect("fill_rect failed");
    // for i in 0..256 {
    //     let _ = draw_point(&mut vram, 0x010101 * i as u32, i, i);
    // }

    // let grid_size: i64 = 32;
    // let rect_size: i64 = grid_size * 8;
    // for i in (0..=rect_size).step_by(grid_size as usize) {
    //     let _ = draw_line(&mut vram, 0xff0000, 0, i, rect_size, i);
    //     let _ = draw_line(&mut vram, 0xff0000, i, 0, i, rect_size);
    // }
    // let cx = rect_size / 2;
    // let cy = rect_size / 2;
    // for i in (0..=rect_size).step_by(grid_size as usize) {
    //     let _ = draw_line(&mut vram, 0xffff00, cx, cy, 0, i);
    //     let _ = draw_line(&mut vram, 0x00ffff, cx, cy, i, 0);
    //     let _ = draw_line(&mut vram, 0xff00ff, cx, cy, rect_size, i);
    //     let _ = draw_line(&mut vram, 0xffffff, cx, cy, i, rect_size);
    // }

    // for (i, c) in "ABCDEF".chars().enumerate() {
    //     draw_font_fg(&mut vram, i as i64 * 16 + 256, i as i64 * 16, 0xffffff, c);
    // }
    // draw_str_fg(&mut vram, 256, 256, 0xffffff, "Hello, world!");
    draw_test_pattern(&mut vram);
    let mut w = VramTextWriter::new(&mut vram);
    for i in 0..4 {
        writeln!(w, "i = {i}").expect("Failed to write line");
    }

    // メモリマップとは、
    // memory_mapはUEFIブートサービスが提供するメモリマップ情報です。
    // 具体的には、システムの　物理メモリ　がどのように区切られているか（どの領域がどの用途に使われているか）を示すテーブルです。
    // OSカーネルが起動時に利用可能な物理メモリを把握するために使用します。
    // 特にRust製UEFIアプリ（このプロジェクトのような）では、uefi::table::boot::BootServices::memory_map()などで取得し、以降のメモリ管理（ページアロケータ等）の基盤として使います。
    let mut memory_map = MemoryMapHolder::new();

    // boot_services は UEFI Boot Services Table へのポインタ
    // OVMF（ファームウェア）
    // └─ EfiSystemTable  ← efi_main の第2引数で渡される
    //     └─ boot_services  ← オフセット 96 バイト目
    //         ├─ get_memory_map()  ← 物理メモリのレイアウトを取得
    //         └─ locate_protocol() ← GOP など各種プロトコルを探す
    let status = efi_system_table
        .boot_services
        .get_memory_map(&mut memory_map);
    writeln!(w, "{status:?}").unwrap();

    
    let mut total_memory_pages = 0; // ここに、DRAM全体の容量 (CONVENTIONAL_MEMORY タイプのページ数の合計) を蓄積していく
    for e in memory_map.iter() {
        if e.memory_type != EfiMemoryType::CONVENTIONAL_MEMORY {
            continue;
        }
        total_memory_pages += e.number_of_pages;
        
        writeln!(w, "{e:?}").unwrap();
    }

    // MiB (Mebbi byte: メビバイト) は、 2^20 = 1,048,576 バイト
    // MB (メガバイト)は、 10^6 = 1,000,000 バイト
    // * 4096 の意味: UEFIのメモリマップでは number_of_pages の単位が 4KiB (=4096バイト) なので、ページ数に 4096 を掛けるとバイト数になる。
    // / 1024 の意味: KiB (キビバイト) に換算
    // / 1024 の意味: MiB (メビバイト) に換算
    let total_memory_size_mib = total_memory_pages * 4096 / 1024 / 1024;
    writeln!(
        w, 
        "Total: {total_memory_pages} pages = {total_memory_size_mib} MiB"
    )
    .unwrap();


    exit_from_efi_boot_services(
        image_handle,
        efi_system_table,
        &mut memory_map,
    );
    writeln!(w, "Exited from EFI Boot Services").unwrap();
    loop {
        hlt();
    }
}

fn draw_font_fg<T: Bitmap>(buf: &mut T, x: i64, y: i64, color: u32, c: char) {
//     if let Ok(_c) = u8::try_from(c) {
//     let font_a = "
// ........
// ...**...
// ...**...
// ...**...
// ...**...
// ..*..*..
// ..*..*..
// ..*..*..
// ..*..*..
// .******.
// .*....*.
// .*....*.
// .*....*.
// ***..***
// ........
// ........
// ";
//         for (dy, row) in font_a.trim().split('\n').enumerate() {
//             for (dx, pixel) in row.chars().enumerate() {
//                 let color = match pixel {
//                     '*' => 0xffffff,
//                     _ => continue,
//                 };
//                 let _ = draw_point(buf, color, x + dx as i64, y + dy as i64);
//             }
//         }
//     }

    if let Some(font) = lookup_font(c) {
        for (dy, row) in font.iter().enumerate() {
            for (dx, pixel) in row.iter().enumerate() {
                let color = match pixel {
                    '*' => 0xffffff,
                    _ => continue,
                };
                let _ = draw_point(buf, color, x + dx as i64, y + dy as i64);
            }
        }
    }
}

fn draw_str_fg<T: Bitmap>(buf: &mut T, x: i64, y: i64, color: u32, s: &str) {
    for (i, c) in s.chars().enumerate() {
        draw_font_fg(buf, x + i as i64 * 8, y, color, c);
    }
}

struct VramTextWriter<'a> {
    vram: &'a mut VramBufferInfo,
    cursor_x: i64,
    cursor_y: i64,
}
impl<'a> VramTextWriter<'a> {
    fn new(vram: &'a mut VramBufferInfo) -> Self {
        Self { vram, cursor_x: 0, cursor_y: 0 }
    }
}
impl fmt::Write for VramTextWriter<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        // draw_str_fg(self.vram, 0, 0, 0xffffff, s);
        for c in s.chars() {
            if c == '\n' {
                self.cursor_x = 0;
                self.cursor_y += 16;
                continue;
            }
            draw_font_fg(self.vram, self.cursor_x, self.cursor_y, 0xffffff, c);
            self.cursor_x += 8;
        }
        Ok(())
    }
}

fn exit_from_efi_boot_services(
    image_handle: EfiHandle,
    efi_system_table: &EfiSystemTable,
    memory_map: &mut MemoryMapHolder,
) {
    loop {
        let status = (efi_system_table
            .boot_services
            .get_memory_map)(memory_map);
        assert_eq!(status, EfiStatus::Success);
        let status = (efi_system_table
                .boot_services
                .exit_boot_services)(
                    image_handle, 
                    memory_map.map_key,
                );
        if status == EfiStatus::Success {
            break;
        }
    }
    // let status = (efi_system_table.boot_services.exit_boot_services)(image_handle, memory_map.map_key);
    // if status != EfiStatus::Success {
    //     panic!("Failed to exit EFI Boot Services: {status:?}");
    // }
}

fn draw_test_pattern<T: Bitmap>(buf: &mut T) {
    let w = 128;
    let left = buf.width() - w - 1;
    let colors = [0x000000, 0xff0000, 0x00ff00, 0x0000ff];
    let h = 64;
    for (i, c) in colors.iter().enumerate() {
        let y = i as i64 * h;
        fill_rect(buf, *c, left, y, h, h).expect("fill_rect failed");
        fill_rect(buf, !*c, left + h, y,h, h).expect("fill_rect failed");
    }
    let points = [(0,0), (0,w), (w,0), (w,w)];
    for (x0, y0) in points.iter() {
        for (x1, y1) in points.iter() {
            let _ = draw_line(buf, 0xffffff, left + *x0, *y0, left + *x1, *y1).expect("draw_line failed");
        }
    }
    draw_str_fg(buf, left, h* colors.len() as i64, 0x00ff00, "0123456789");
    draw_str_fg(buf, left, h* colors.len() as i64 + 16, 0x00ff00, "ABCDEF");
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {
        hlt();
    }
}

trait Bitmap {
    fn bytes_per_pixel(&self) -> i64;
    fn pixels_per_line(&self) -> i64;
    fn width(&self) -> i64;
    fn height(&self) -> i64;
    fn buf_mut(&mut self) -> *mut u8;

    unsafe fn unchecked_pixel_at_mut(&mut self, x: i64, y: i64) -> *mut u32 {
        self.buf_mut()
            .add(((y * self.pixels_per_line() + x) * self.bytes_per_pixel()) as usize)
            as *mut u32
    }
    fn pixel_at_mut(&mut self, x: i64, y: i64) -> Option<&mut u32> {
        if self.is_in_x_range(x) && self.is_in_y_range(y) {
            unsafe { Some(&mut *(self.unchecked_pixel_at_mut(x, y))) }
        } else {
            None
        }
    }
    fn is_in_x_range(&self, px: i64) -> bool {
        0 <= px && px < min(self.width(), self.pixels_per_line())
    }
    fn is_in_y_range(&self, py: i64) -> bool {
        0 <= py && py < self.height()
    }
}

#[derive(Clone, Copy)]
struct VramBufferInfo {
    buf: *mut u8,
    width: i64,
    height: i64,
    pixels_per_line: i64,
}

impl Bitmap for VramBufferInfo {
    fn bytes_per_pixel(&self) -> i64 {
        4
    }
    fn pixels_per_line(&self) -> i64 {
        self.pixels_per_line
    }
    fn width(&self) -> i64 {
        self.width
    }
    fn height(&self) -> i64 {
        self.height
    }
    fn buf_mut(&mut self) -> *mut u8 {
        self.buf
    }
}

fn init_vram(efi_system_table: &EfiSystemTable) -> Result<VramBufferInfo> {
    let gp = locate_graphic_protocol(efi_system_table)?;
    Ok(VramBufferInfo {
        buf: gp.mode.frame_buffer_base as *mut u8,
        width: gp.mode.info.horizontal_resolution as i64,
        height: gp.mode.info.vertical_resolution as i64,
        pixels_per_line: gp.mode.info.pixels_per_scan_line as i64,
    })
}

unsafe fn unchecked_draw_point<T: Bitmap>(buf: &mut T, color: u32, x: i64, y: i64) {
    *buf.unchecked_pixel_at_mut(x, y) = color;
}

fn draw_point<T: Bitmap>(buf: &mut T, color: u32, x: i64, y: i64) -> Result<()> {
    *(buf.pixel_at_mut(x, y).ok_or("Out of range")?) = color;
    Ok(())
}

fn fill_rect<T: Bitmap>(
    buf: &mut T,
    color: u32,
    px: i64,
    py: i64,
    w: i64,
    h: i64,
) -> Result<()> {

    if     !buf.is_in_x_range(px)
        || !buf.is_in_x_range(px + w - 1)
        || !buf.is_in_y_range(py)
        || !buf.is_in_y_range(py + h - 1)
    {
        return Err("Out of range");
    }

    for y in py..py + h {
        for x in px..px + w {
            unsafe { unchecked_draw_point(buf, color, x, y) };
        }
    }
    Ok(())
}

fn calc_slope_point(da: i64, db: i64, ia: i64) -> Option<i64> {
    if da < db {
        None
    }
    else if da == 0 {
        Some(0)
    }
    else if (0..=da).contains(&ia) {
        Some((2 * db * ia + da) / da / 2)
    }
    else {
        None
    }
}

fn draw_line<T: Bitmap>(
    buf: &mut T,
    color: u32,
    x0: i64,
    y0: i64,
    x1: i64,
    y1: i64,
) -> Result<()> {
    if !buf.is_in_x_range(x0)
        || !buf.is_in_x_range(x1)
        || !buf.is_in_y_range(y0)
        || !buf.is_in_y_range(y1)
    {
        return Err("Out of range");
    }

    let dx = (x1 - x0).abs();
    let sx = (x1 - x0).signum();
    let dy = (y1 - y0).abs();
    let sy = (y1 - y0).signum();
    if dx >= dy {
        for (rx, ry) in (0..dx)
            .flat_map(|rx| calc_slope_point(dx, dy, rx).map(|ry| (rx, ry)))
            {
                draw_point(buf, color, x0 + rx * sx, y0 + ry * sy)?;
            }
    }
    else {
        for (ry, rx) in (0..dy)
            .flat_map(|ry| calc_slope_point(dy, dx, ry).map(|rx| (ry, rx)))
            {
                draw_point(buf, color, x0 + rx * sx, y0 + ry * sy)?;
            }
    }
    Ok(())
}


fn lookup_font(c: char) -> Option<[[char; 8]; 16]> {
    const FONT_SOURCE: &str = include_str!("./font.txt");
    if let Ok(c) = u8::try_from(c) {
        let mut fi = FONT_SOURCE.split('\n');
        while let Some(line) = fi.next() {
            if let Some(line) = line.strip_prefix("0x") {
                if let Ok(idx) = u8::from_str_radix(line, 16) {
                    if idx != c {
                        continue;
                    }
                    let mut font = [['*'; 8]; 16];
                    for (y, line) in fi.clone().take(16).enumerate() {
                        for (x, c) in line.chars().enumerate() {
                            if let Some(e) = font[y].get_mut(x) {
                                *e = c;
                            }
                        }
                    }
                    return Some(font);
                }
            }
        }
    }
    None
}
