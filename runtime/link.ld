ENTRY(_start)
PHDRS { program PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); extra PT_LOAD FLAGS(5); }
SECTIONS {
 . = 0x10000;
 .text : { KEEP(*(.start)) *(.text .text.*) KEEP(*(.tailor_guards)) } :program
 .rodata : { *(.rodata .rodata.*) } :program
 . = ALIGN(4096);
 .data : { *(.data .data.*) } :ram
 .bss : { *(.bss .bss.* COMMON) } :ram
 . = ALIGN(8);
 end = .;
 _end = .;
 ASSERT(end < 0x700000, "application exceeds RAM")
 /* This four-byte segment is expanded by the translator. */
 .isaopt 0x1000000 : { LONG(0) } :extra
 /DISCARD/ : { *(.ARM.exidx* .ARM.extab* .comment .note*) }
}
