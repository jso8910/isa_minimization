.section .text.boot,"ax",@progbits
.option norvc
.option norelax
# Ibex resets to boot_addr + 0x80 and initializes mtvec at boot_addr.
.rept 32
    j .Ltrap
.endr
.global _start
_start:
    la sp, _stack_top
    li a0, 0
    li a1, 0
    call main
    tail _exit
.Ltrap:
    li a0, 127
    tail _exit

.section .tailor,"ax",@progbits
    nop
