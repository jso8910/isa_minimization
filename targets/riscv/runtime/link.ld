OUTPUT_ARCH(riscv)
ENTRY(_start)
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); extra PT_LOAD FLAGS(5); }
SECTIONS {
    . = 0x10000;
    .text : {
        KEEP(*(.text.boot))
        *(.text .text.*)
        . = ALIGN(4);
    } :text =0x13000000
    ASSERT(. <= 0x50000, "application text exceeds the reserved redirect range")
    . = 0x50000;
    .rodata : { *(.rodata .rodata.*) *(.srodata .srodata.*) } :data
    .data : { *(.data .data.*) *(.sdata .sdata.*) } :data
    .bss (NOLOAD) : { *(.bss .bss.*) *(.sbss .sbss.*) *(COMMON) } :data
    . = ALIGN(16);
    _heap_start = .;
    _heap_end = 0x7f000;
    ASSERT(. <= _heap_end, "application data exceeds the reserved heap")
    .tailor 0x80000 : { KEEP(*(.tailor)) } :extra
    _stack_top = 0x1ff000;
    /DISCARD/ : { *(.eh_frame*) *(.comment*) *(.note*) }
}
