.syntax unified
.arm
.section .start,"ax"
.global _start
_start:
    mov sp, #0x1000000
    mov r0, #0
    mov r1, #0
    bl main
    bl exit
    b .
