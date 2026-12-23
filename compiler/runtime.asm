; The run-time of every program the compiler makes: ARM64 instructions, macOS system calls.
; compiler/assemble.mlt turns this file into the functions runtime_plain acts_plain runtime_checked and acts_checked of compiler.mlt.
;
; One instruction, label or order per line; ; starts a remark; numbers are decimal or 0x hexadecimal.
; + in the first column: only in the checking variant.  - in the first column: only in the plain variant.
;   name:                    a label
;   const NAME N             a constant
;   place NAME label N       refused unless the label stands at word N; compiler.mlt has the same number in NAME
;   word N                   one data word
;   text "a\0a"              bytes, filled up with zeros to whole words
;   when serves / when takes / when acts / when is_bool / otherwise / end   arms of the same length; the compiler keeps the first that fits
;   only acts                what follows is added only to programs whose main has capabilities; no holes there
;   only serves              the same for services, behind that of acts
; Holes, filled in by the compiler for each program:
;   bl ?entry                main of the program
;   bl ?far label            a call that compiler.mlt works out itself
;   ?table_low ?table_high   place of the table of shapes, in words from the base
;   mov x1, ?takes A B       A when main takes the input (raw), else B
;   INSTRUCTION ?takes       that instruction when main takes the input, else nop
; takes: main has a raw parameter and gives a row.  is_bool: main gives a bool.
; serves: the program is a service; then acts holds too.
; acts: main has capabilities; ?entry is then a function of the compiler that takes argc and argv and gives the exit code.
;
; Storage, in words of 8 bytes: x28 = base, x27 = next free word.
;   Words 0..1055 are heads of lists of free boxes: head n (below 1024) for data boxes of n words with the header,
;   head 1024+j for row boxes of 2^j words with the header. The first word of a free box is the next one, 0 ends it.
;   Row box: word 0 holders (32 bits), word 1 kind of the values, word 2 used (low half) and room (high half), values.
;   A row is place of its first value * 2^32 + length. A row with holders and values behind its end shares its box.
;   Data box: holders (32 bits) and shape (32 bits), then the fields. A data value is the address of its first field.
;   Kind of a value: 0 number, 1 row, else data. Shape: (type + 64) * 256 + case.
;   Table of shapes: per type the place of its cases, per case the place of its description: count of fields,
;   then for each 16 fields a word with two bits a field, the lowest first: 0 number, 1 row, 2 data.
;   Boxes of constants start with 0x80000000 holders, so they are never given back.
; Checking variant: a box given back is filled with 0x77 and never used again, word 0 of the storage counts the
;   boxes that are held, a box with 0 holders that is used ends the program with exit 10, a box left over with exit 9.

const EXIT 1
const READ 3
const WRITE 4
const SIGPROCMASK 48
const MMAP 197
const MUNMAP 73
const SIGACTION 46
const SIGRETURN 184
const SIGALRM 14
const ROW_LISTS 1024
const FIRST_FREE 1056
const ROUND 1024             ; the head of row boxes of one word, which nobody makes: here the stack of the round in hand, or 0
const PAR_STATE 1055         ; the head of row boxes of 2^31 words, which nobody makes: here the address of the state of par, or 0
const ROW_LISTS_63 1087       ; ROW_LISTS + 63

place PUSH_CODE push 131
place RESULT_CODE result_at 46
-place FAR_STUB_CODE far_stub 568
+place FAR_STUB_CODE far_stub 619
place STOP_CODE stop 80
-place STOP_INSIDE_CODE stop_inside 472
+place STOP_INSIDE_CODE stop_inside 523
place LIMIT_CODE limit 93
place REFUSE_CODE refuse 77
-place OWN_ROW_CODE own_row 237
+place OWN_ROW_CODE own_row 248
-place REFILL_CODE refill 270
+place REFILL_CODE refill 283
-place ROW_FREE_CODE free_row 276
+place ROW_FREE_CODE free_row 292
-place BOX_FREE_CODE free_box 278
+place BOX_FREE_CODE free_box 294
-place OWN_CODE own 397
+place OWN_CODE own 427
+place DEAD_CODE dead 493
-place SYS_CODE sys 615
+place SYS_CODE sys 666
-place BYTE_CODE put_byte 622
+place BYTE_CODE put_byte 673
-place GUARD_CODE guard 647
+place GUARD_CODE guard 698

; start: the first instruction of the program. Takes 4 GB of address space, copies the constants into it.
; out: x28 base, x27 next free word. uses x0-x5 x16
start:
  when serves
    b serves_start
  when acts
    b acts_start
  otherwise
    mov x0, 0
  end
started:
  movz x1, 1, lsl 32
  mov x2, 3                   ; read and write
  mov x3, 0x1042              ; private, no file, no swap reserved
  movn x4, 0
  mov x5, 0
  mov x16, MMAP
  svc 0x80
  b.hs limit
  mov x28, x0
  when serves
    adr x1, serves_constants
  when acts
    adr x1, acts_constants
  otherwise
    adr x1, constants
  end
  ldr w2, [x1], 4             ; 32-bit count, then the constants as 32-bit words
  mov x27, FIRST_FREE
constant:
  cbz x2, constants_done
  ldr w0, [x1], 4
  str x0, [x28, x27, lsl 3]
  add x27, x27, 1
  sub x2, x2, 1
  b constant
constants_done:
  when takes
    b tail                    ; the rest of the start; comes back to begin
begin:
    nop
  otherwise
    b tail
-   bl ?entry
+   bl ?far main_check
  end
  when takes
    add x19, x28, x27, lsl 3  ; x19 = address of the box of the input
  when acts
    b leave
  when is_bool
    b print_bool
  otherwise
    b print_int
  end

; The input: reads everything, one byte a word, as a constant box. out: x0 the row. uses x1 x2 x16 x19 x20
  add x19, x19, 24            ; first value
  mov x20, 0                  ; bytes so far
read:
  mov x0, 0                   ; from file 0
  add x1, x19, x20
  movz x2, 16, lsl 16         ; 1 MB at a time
  mov x16, READ
  svc 0x80
  b.hs limit
  add x20, x20, x0
  lsr x1, x20, 28
  cbnz x1, limit
  cbnz x0, read
  mov x2, x20
widen:                        ; bytes to words, the last first
  cbz x2, widened
  sub x2, x2, 1
  ldrb w0, [x19, x2]
  str x0, [x19, x2, lsl 3]
  b widen
widened:
  add x0, x27, 3
  orr x0, x20, x0, lsl 32
  add x27, x27, x20
  add x27, x27, 3
  str x0, [sp, -16]!
- bl ?entry
+ bl ?far main_check
result_at:
  nop                         ; the compiler puts adr x23 here: the stub of the place that the answer comes from, or far_stub
  mov x21, 1                  ; the answer goes to file 1, exit 0
  mov x22, 0

; write_row: x0 = row of bytes, x21 = file, x22 = exit code; does not come back. A value over 255 is a stop: x23 = its stub.
write_row:
  lsr x19, x0, 32
  add x19, x28, x19, lsl 3
  mov w20, w0
  mov x2, 0
narrow:                       ; words to bytes in place
  cmp x2, x20
  b.eq write
  ldr x0, [x19, x2, lsl 3]
  cmp x0, 255
  b.hi not_a_byte
  strb w0, [x19, x2]
  add x2, x2, 1
  b narrow
not_a_byte:
  br x23
; write: x19 = address, x20 = bytes, x21 = file, x22 = exit code; writes and ends the program
write:
  cbz x20, exit
  mov x0, x21
  mov x1, x19
  mov x2, x20
  mov x16, WRITE
  svc 0x80
  b.hs write_failed
  add x19, x19, x0
  sub x20, x20, x0
  b write
write_failed:                 ; an answer that cannot be delivered is a limit, a stop stays a stop
  cmp x22, 0
  b.eq limit
exit:
  mov x0, x22
leave:                        ; x0 = exit code
  mov x16, EXIT
  svc 0x80
; refuse: x0 = row of the message, x23 = the stub for a value over 255; to file 2, exit 2
refuse:
  mov x21, 2
  mov x22, 2
  b write_row
; stop: called by the stub of the place that stops, x30 = its record (see told_where in compiler.mlt).
; "stop" to file 1, or 2 when main takes the input or has capabilities, then what and where to file 2, exit 1
stop:
  mov x25, 0
stop_known:                   ; x30 = record, or 0 for none; x25 = what, or 0 when the record says it
  mov x24, x30
  when serves
    b serves_stop
  otherwise
    adr x19, text_stop
  end
stop_told:
  mov x20, 5
  when acts
    mov x21, 2
  otherwise
    mov x21, ?takes 2 1
  end
  mov x0, x21
  mov x1, x19
  mov x2, x20
  mov x16, WRITE
  svc 0x80
  bl tell
  mov x22, 1
  b exit
; limit: jumped to from anywhere; "limit" to file 2, exit 3
limit:
  when serves
    b serves_limit
  otherwise
    adr x19, text_limit
  end
limit_told:
  mov x20, 6
  mov x21, 2
  mov x22, 3
  b write

; print_int: x0 = number; writes "value N" and ends the program. Text is made from its end, below x9
print_int:
  sub sp, sp, 48
  add x9, sp, 48
  mov w10, 10
  strb w10, [x9, -1]!
  mov x10, 10
  cmp x0, 0
  cneg x12, x0, lt
digit:
  udiv x13, x12, x10
  msub x14, x13, x10, x12
  add w14, w14, 48
  strb w14, [x9, -1]!
  mov x12, x13
  cbnz x12, digit
  tbz x0, 63, no_sign
  mov w14, 45
  strb w14, [x9, -1]!
no_sign:
  adr x15, text_true          ; "value " is six bytes of it
  ldr w14, [x15]
  ldrh w13, [x15, 4]
  strh w13, [x9, -2]!
  str w14, [x9, -4]!
  mov x19, x9
  add x2, sp, 48
  sub x20, x2, x9
print:
  mov x21, 1
  mov x22, 0
  b write
; print_bool: x0 = 0 or 1; writes "value true" or "value false" and ends the program
print_bool:
  adr x19, text_true
  mov x20, 11
  cbnz x0, print
  adr x19, text_false
  mov x20, 12
  b print

; push: x0 = value, x1 = row, both given; out: x0 = the row with the value behind it. uses x2-x17
; In place when the box has room and nothing that is seen stands behind the end of the row.
push:
  lsr x2, x1, 32
  add x2, x28, x2, lsl 3
  mov w3, w1
+ ldur w4, [x2, -24]
+ cbz w4, dead
push_again:
  ldur x4, [x2, -8]
  cmp w3, w4
  b.ne push_longer
  cmp x3, x4, lsr 32
  b.hs push_grow
  str x0, [x2, x3, lsl 3]
  add x4, x4, 1
  stur x4, [x2, -8]
  add x0, x1, 1
  ret
push_longer:                  ; values behind the end that nobody else can see are dropped
  ldur w5, [x2, -24]
  cmp w5, 1
  b.ne push_grow
  ldur x17, [x2, -16]
  cbz x17, push_cut
  sub x4, x4, 1
  stur x4, [x2, -8]
  ldr x16, [x2, w4, uxtw 3]
  adr x15, push_again
  b release
push_cut:
  bfxil x4, x3, 0, 32
  stur x4, [x2, -8]
  b push_again
push_grow:
  mov x13, x30
  adr x30, push_copied
  b copied
push_copied:
  str x0, [x6, x3, lsl 3]
  ldur x4, [x6, -8]
  add x4, x4, 1
  stur x4, [x6, -8]
  add x0, x11, 1
  ret x13

; copied: x2 = first value of a row, x3 = its length, the row is given; back to x30
; out: x6 = first value of a new box with the same values and room for one more, x11 = the row, x3 stays
; uses x2 x4 x5 x7 x8 x10 x12; x0 x13 x14 stay
copied:
  add x4, x3, 3
  mov x5, 7
  cmp x4, x5
  csel x4, x4, x5, hi
  clz x4, x4
  mov x5, 64
  sub x5, x5, x4              ; the box has 2^x5 words
  add x7, x5, ROW_LISTS
  ldr x6, [x28, x7, lsl 3]
  cbz x6, copied_new
  ldr x8, [x6]
  str x8, [x28, x7, lsl 3]
  b copied_box
copied_new:
  mov x8, 1
  lsl x8, x8, x5
  add x6, x28, x27, lsl 3
  add x27, x27, x8
  lsr x7, x27, 29
  cbnz x7, limit
+ ldr x7, [x28]
+ add x7, x7, 1
+ str x7, [x28]
copied_box:
  add x6, x6, 24
  mov x7, 1
  stur x7, [x6, -24]
  lsl x7, x7, x5
  sub x7, x7, 3
  orr x7, x3, x7, lsl 32
  stur x7, [x6, -8]
  ldur x10, [x2, -16]
  stur x10, [x6, -16]
  sub x11, x6, x28
  lsr x11, x11, 3
  orr x11, x3, x11, lsl 32
  mov x4, 0
copied_two:                   ; two at a time; one too many is only read, and the new box has room for it
  cmp x4, x3
  b.hs copied_all
  add x5, x2, x4, lsl 3
  add x12, x6, x4, lsl 3
  ldp x7, x8, [x5]
  stp x7, x8, [x12]
  add x4, x4, 2
  b copied_two
copied_all:
  ldur w7, [x2, -24]
  subs w7, w7, 1
  b.eq copied_alone
  stur w7, [x2, -24]
  cbz x10, copied_done
  mov x4, x3
copied_hold:                  ; the old box stays, so each value has one holder more
  cbz x4, copied_done
  sub x4, x4, 1
  ldr x5, [x6, x4, lsl 3]
  mov x7, x5
  cmp x10, 1
  b.ne copied_count
  lsr x7, x5, 32
  add x7, x28, x7, lsl 3
  sub x7, x7, 16
copied_count:
  ldur w8, [x7, -8]
+ cbz w8, dead
  add w8, w8, 1
  stur w8, [x7, -8]
  b copied_hold
copied_done:
  ret
copied_alone:                 ; nobody else held the old box: its values moved, the box goes to its list
  ldur x7, [x2, -8]
  lsr x7, x7, 32
  add x7, x7, 3
  clz x8, x7
  mov x5, ROW_LISTS_63
  sub x5, x5, x8
  sub x2, x2, 24
+ orr x8, xzr, 0x7777777777777777
+copied_fill:
+ sub x7, x7, 1
+ str x8, [x2, x7, lsl 3]
+ cbnz x7, copied_fill
+ str wzr, [x2]
+ ldr x8, [x28]
+ sub x8, x8, 1
+ str x8, [x28]
- ldr x8, [x28, x5, lsl 3]
- str x8, [x2]
- str x2, [x28, x5, lsl 3]
  ret

; own_row: x16 = row, given, that others hold too; out: x16 = a copy with one holder; back to x15
own_row:
  stp x2, x3, [sp, -96]!
  stp x4, x5, [sp, 16]
  stp x6, x7, [sp, 32]
  stp x8, x10, [sp, 48]
  stp x11, x12, [sp, 64]
  str x30, [sp, 80]
  lsr x2, x16, 32
  add x2, x28, x2, lsl 3
  mov w3, w16
  adr x30, own_row_copied
  b copied
own_row_copied:
  mov x16, x11
  ldr x30, [sp, 80]
  ldp x11, x12, [sp, 64]
  ldp x8, x10, [sp, 48]
  ldp x6, x7, [sp, 32]
  ldp x4, x5, [sp, 16]
  ldp x2, x3, [sp], 96
  br x15

; release: x16 = value, x17 = its kind (not 0); it loses one holder; back to x15. Only x16 x17 change
release:
  cmp x17, 1
  b.ne release_data
  lsr x16, x16, 32
  add x16, x28, x16, lsl 3
  ldur w17, [x16, -24]
+ cbz w17, dead
  subs w17, w17, 1
  stur w17, [x16, -24]
  b.eq free_row
  br x15
release_data:
  ldur w17, [x16, -8]
+ cbz w17, dead
  subs w17, w17, 1
  stur w17, [x16, -8]
  b.eq free_box
  br x15

; refill: x17 = words of a data box whose list is empty; puts one new box on the list; back to x16. uses x15 x17
refill:
  add x15, x28, x27, lsl 3
  add x27, x27, x17
  str x15, [x28, x17, lsl 3]
  lsr x17, x27, 29
  cbnz x17, limit
+ ldr x17, [x28]
+ add x17, x17, 1
+ str x17, [x28]
  br x16

; free_row, free_box: x16 = first value of a box that nobody holds; gives it back, and every box that only it
; held; back to x15. Only x16 x17 change. No recursion: boxes that wait are linked through their holder counts.
; An entry of that list is words of 4 bytes from the base to the first value, with bit 0 set for a row.
free_row:
  mov w17, 1
  b free
free_box:
  mov w17, 0
free:
  stp x0, x1, [sp, -96]!
  stp x2, x3, [sp, 16]
  stp x4, x5, [sp, 32]
  stp x6, x7, [sp, 48]
  stp x8, x9, [sp, 64]
  str x10, [sp, 80]
  sub x0, x16, x28
  lsr x0, x0, 2
  orr x0, x0, x17             ; x0 = the box in hand, w10 = the list that waits
free_next:
  tbnz w0, 0, free_a_row
  add x1, x28, x0, lsl 2
  ldur w10, [x1, -8]
  ldur w2, [x1, -4]
  movz x3, ?table_low         ; x4 = description of the shape w2, x5 = count of fields
  movk x3, ?table_high, lsl 16
  add x3, x28, x3, lsl 3
  lsr w4, w2, 8
  sub w4, w4, 64
  and w2, w2, 255
  ldr x4, [x3, x4, lsl 3]
  add x4, x4, x2
  ldr x4, [x3, x4, lsl 3]
  add x4, x3, x4, lsl 3
  ldr x5, [x4], 8
  mov x6, 0
free_field:
  cmp x6, x5
  b.hs free_empty_box
  tst x6, 15
  b.ne free_kind
  ldr x7, [x4], 8
  cbnz x7, free_kind
  add x6, x6, 16              ; sixteen numbers
  b free_field
free_kind:
  ands x8, x7, 3
  lsr x7, x7, 2
  b.eq free_field_done
  ldr x9, [x1, x6, lsl 3]     ; the value x9 of kind x8 loses one holder
  cmp x8, 1
  b.ne field_data
  lsr x9, x9, 32
  add x8, x28, x9, lsl 3
  ldur w2, [x8, -24]
+ cbz w2, dead
  subs w2, w2, 1
  b.eq field_last_row
  stur w2, [x8, -24]
  b free_field_done
field_last_row:               ; the last one: in front of the list that waits
  stur w10, [x8, -24]
  lsl x10, x9, 1
  orr x10, x10, 1
  b free_field_done
field_data:
  ldur w2, [x9, -8]
+ cbz w2, dead
  subs w2, w2, 1
  b.eq field_last_box
  stur w2, [x9, -8]
  b free_field_done
field_last_box:
  stur w10, [x9, -8]
  sub x9, x9, x28
  lsr x10, x9, 2
free_field_done:
  add x6, x6, 1
  b free_field
free_empty_box:               ; the data box itself: x5 words with the header
  sub x1, x1, 8
  add x5, x5, 1
  mov x4, x5
+ orr x2, xzr, 0x7777777777777777
+box_fill:
+ sub x5, x5, 1
+ str x2, [x1, x5, lsl 3]
+ cbnz x5, box_fill
+ str wzr, [x1]
+ ldr x2, [x28]
+ sub x2, x2, 1
+ str x2, [x28]
- ldr x2, [x28, x4, lsl 3]
- str x2, [x1]
- str x1, [x28, x4, lsl 3]
  b free_more
free_a_row:
  lsr x1, x0, 1
  add x1, x28, x1, lsl 3
  ldur w10, [x1, -24]
  ldur x3, [x1, -16]
  ldur x4, [x1, -8]
  cbz x3, free_empty_row
  mov w5, w4
free_value:
  cbz x5, free_empty_row
  sub x5, x5, 1
  ldr x9, [x1, x5, lsl 3]     ; the value x9 of kind x8 loses one holder, as above
  mov x8, x3
  cmp x8, 1
  b.ne value_data
  lsr x9, x9, 32
  add x8, x28, x9, lsl 3
  ldur w2, [x8, -24]
+ cbz w2, dead
  subs w2, w2, 1
  b.eq value_last_row
  stur w2, [x8, -24]
  b free_value_done
value_last_row:
  stur w10, [x8, -24]
  lsl x10, x9, 1
  orr x10, x10, 1
  b free_value_done
value_data:
  ldur w2, [x9, -8]
+ cbz w2, dead
  subs w2, w2, 1
  b.eq value_last_box
  stur w2, [x9, -8]
  b free_value_done
value_last_box:
  stur w10, [x9, -8]
  sub x9, x9, x28
  lsr x10, x9, 2
free_value_done:
  b free_value
free_empty_row:               ; the row box itself: room + 3 words, a power of two
  lsr x5, x4, 32
  add x5, x5, 3
  clz x4, x5
  mov x3, ROW_LISTS_63
  sub x4, x3, x4
  sub x1, x1, 24
+ orr x2, xzr, 0x7777777777777777
+row_fill:
+ sub x5, x5, 1
+ str x2, [x1, x5, lsl 3]
+ cbnz x5, row_fill
+ str wzr, [x1]
+ ldr x2, [x28]
+ sub x2, x2, 1
+ str x2, [x28]
- ldr x2, [x28, x4, lsl 3]
- str x2, [x1]
- str x1, [x28, x4, lsl 3]
free_more:
  mov w0, w10
  cbnz x0, free_next
  ldr x10, [sp, 80]
  ldp x8, x9, [sp, 64]
  ldp x6, x7, [sp, 48]
  ldp x4, x5, [sp, 32]
  ldp x2, x3, [sp, 16]
  ldp x0, x1, [sp], 96
  br x15

; own: x16 = data value, given, that others hold too; out: x16 = a copy with one holder; back to x15. uses x17
own:
  stp x0, x1, [sp, -80]!
  stp x2, x3, [sp, 16]
  stp x4, x5, [sp, 32]
  stp x6, x7, [sp, 48]
  stp x8, x9, [sp, 64]
  ldp w1, w2, [x16, -8]
+ cbz w1, dead
  sub w1, w1, 1
  stur w1, [x16, -8]
  lsl x9, x2, 32
  orr x9, x9, 1               ; header of the copy: same shape, one holder
  movz x3, ?table_low         ; x4 = description of the shape w2, x5 = count of fields
  movk x3, ?table_high, lsl 16
  add x3, x28, x3, lsl 3
  lsr w4, w2, 8
  sub w4, w4, 64
  and w2, w2, 255
  ldr x4, [x3, x4, lsl 3]
  add x4, x4, x2
  ldr x4, [x3, x4, lsl 3]
  add x4, x3, x4, lsl 3
  ldr x5, [x4], 8
  add x6, x5, 1
own_box:
  ldr x1, [x28, x6, lsl 3]
  cbnz x1, own_found
  mov x8, x15
  mov x17, x6
  mov x7, x16
  adr x16, own_refilled
  b refill
own_refilled:
  mov x15, x8
  mov x16, x7
  b own_box
own_found:
  ldr x7, [x1]
  str x7, [x28, x6, lsl 3]
  str x9, [x1], 8
  mov x6, 0
own_field:
  cmp x6, x5
  b.hs own_done
  tst x6, 15
  b.ne own_copy
  ldr x7, [x4], 8
own_copy:
  ldr x8, [x16, x6, lsl 3]
  str x8, [x1, x6, lsl 3]
  ands x9, x7, 3
  lsr x7, x7, 2
  b.eq own_field_done
  mov x2, x8                  ; one holder more
  cmp x9, 1
  b.ne own_count
  lsr x2, x8, 32
  add x2, x28, x2, lsl 3
  sub x2, x2, 16
own_count:
  ldur w3, [x2, -8]
+ cbz w3, dead
  add w3, w3, 1
  stur w3, [x2, -8]
own_field_done:
  add x6, x6, 1
  b own_field
own_done:
  mov x16, x1
  ldp x8, x9, [sp, 64]
  ldp x6, x7, [sp, 48]
  ldp x4, x5, [sp, 32]
  ldp x2, x3, [sp, 16]
  ldp x0, x1, [sp], 80
  br x15

; dead: jumped to when a box is used after it was given back; exit 10
+dead:
+ mov x0, 10
+ mov x16, EXIT
+ svc 0x80
; main_check: calls main, as main itself is called; exit 9 when a box besides the answer is still held
+main_check:
+ str x30, [sp, -16]!
+ bl ?entry
+ ldr x1, [x28]
+ mov x2, ?takes 1 0          ; does main give a row
+ cbz x2, main_count
+ lsr x2, x0, 32
+ add x2, x28, x2, lsl 3
+ ldur w2, [x2, -24]
+ tbnz w2, 31, main_count     ; a constant is not counted
+ sub x1, x1, 1
+main_count:
+ cbz x1, main_done
+ mov x0, 9
+ mov x16, EXIT
+ svc 0x80
+main_done:
+ ldr x30, [sp], 16
+ ret

; tail: the rest of the start, before main and before the input. Blocks SIGPIPE, so that a lost reader is an error of write.
; The box of the input is a constant: its count never comes near 0. uses x0-x2 x16
tail:
  mov x0, 0x1000
  str x0, [sp, -16]!
  mov x0, 1
  mov x1, sp
  mov x2, 0
  mov x16, SIGPROCMASK
  svc 0x80
  add x0, x28, x27, lsl 3
  movz x1, 0x8000, lsl 16
  str x1, [x0] ?takes
  when acts
    b acts_tail
  otherwise
    b begin
  end

; stop_inside: called by a stub in a function that the compiler added, whose own return address is in x17 or in its frame.
; Goes back from call to call, by the list of calls, to the first place in the program. x30 = the stub from word 2 on.
stop_inside:
  ldr w9, [x30]
  ldur w10, [x30, 4]
  add x11, x30, x10           ; the list of calls
  ands x25, x9, 15
hop:
  lsr x12, x9, 20
  mov x13, sp
  cmp x12, 4095
  b.eq hop_ready
  ldr x17, [x13, x12, lsl 3]
hop_ready:
  lsr x12, x9, 4
  ands x12, x12, 0xffff
  add x13, x13, x12, lsl 3
  mov sp, x13
  mov x14, x11
  ldr w15, [x14], 4
  ldr w16, [x14], 4
seek:
  cbz x15, not_listed
  ldr w12, [x14], 4
  ldr w9, [x14], 4
  sub x15, x15, 1
  ands x10, x12, 1
  sub x12, x12, x10
  sub x13, x11, x12
  cmp x13, x17
  b.ne seek
  cbnz x10, hop
  lsl x9, x9, 2
  sub x30, x11, x9
  b stop_known
not_listed:                   ; the system called: the text of an Err that main or start gives, or nothing that is known
  mov x30, 0
  cmp x25, 8
  b.ne stop_known
  cbz x16, stop_known
  lsl x16, x16, 2
  sub x30, x11, x16
  b stop_known

; tell: x24 = record or 0, x25 = what or 0; writes the lines what and where to file 2. A line that cannot be written is lost.
; uses x0-x5 x16 x19 x25 x26
tell:
  cbz x24, told
  mov x26, x30
  cbnz x25, tell_what
  ldr w25, [x24]
  ands x25, x25, 15
tell_what:
  adr x19, text_what
  bl say_text
  adr x19, text_whats
  add x19, x19, x25, lsl 4
  bl say_text
  adr x19, text_where
  bl say_text
  ldr w1, [x24]
  lsr x1, x1, 4
  add x19, x24, x1, lsl 2     ; the text of the owner: the path, then behind its 0 the name and the part
  bl say_text
  ldur w0, [x24, 4]
  mov x5, 58                  ; a colon behind the line
  bl say_number
  ldur w0, [x24, 8]
  mov x5, 0
  bl say_number
  bl say_text
  ret x26
told:
  ret
; say_text: x19 = text ended by 0, written to file 2; out: x19 behind the 0. uses x0-x3 x16
say_text:
  mov x1, x19
  mov x2, 0
say_more:
  ldrb w3, [x1, x2]
  add x2, x2, 1
  cbnz x3, say_more
  add x19, x19, x2
  sub x2, x2, 1
say:
  mov x0, 2
  mov x16, WRITE
  svc 0x80
  ret
; say_number: x0 = number, x5 = sign behind it or 0; uses x0-x4 x16
say_number:
  mov x1, sp                  ; below the stack, where nobody writes before the call of the system
  cbz x5, say_digit
  strb w5, [x1, -1]!
say_digit:
  mov x2, 10
  udiv x3, x0, x2
  msub x4, x3, x2, x0
  add w4, w4, 48
  strb w4, [x1, -1]!
  mov x0, x3
  cbnz x0, say_digit
  mov x2, sp
  sub x2, x2, x1
  b say

text_true:
  text "value true\0a"
text_false:
  text "value false\0a"
text_what:
  text "what: \00"
text_where:
  text "\0awhere: \00"
text_whats:                   ; 16 bytes each; what is never 0
far_stub:
  word 0                      ; in a program of more than 1 MB the compiler puts here a jump to the stub meant at result_at
  text "\00\00\00\00\00\00\00\00\00\00\00\00"
  text "index-outside\00"
  text "overflow\00\00\00\00\00\00\00\00"
  text "divide-by-zero\00"
  text "shift-outside\00"
  text "requires-false\00"
  text "ensures-false\00"
  text "data-invalid\00\00\00\00"
  text "not-a-byte\00\00\00\00\00\00"
text_stop:
  text "stop\0a"
text_limit:
  text "limit\0a"
constants:                    ; the compiler puts the count and the constants here

only acts
; acts_start: the system calls the program with x0 = argc, x1 = argv; start and tail leave x19 and x20 alone.
acts_start:
  mov x19, x0
  mov x20, x1
  mov x0, 0
  b started
acts_tail:
  mov x0, x19
  mov x1, x20
  b begin
; sys: x0-x5 = arguments, x6 = number of the system call; out: x0 = its answer, or 0 less the number of the error. uses x1 x16
sys:
  mov x16, x6
  svc 0x80
  b.hs sys_failed
  ret
sys_failed:
  mov x1, 0
  sub x0, x1, x0
  ret
; put_byte: x0 = address, x1 = value; stores its low byte. out: x0 as it was. uses x2
put_byte:
  mov x2, 0
  strb w1, [x0, x2]
  ret
acts_constants:               ; as constants, for these programs

only serves
; Until the storage is there x28 is 0.
serves_start:
  mov x28, 0
  b acts_start
; A stop, a limit or the end of the time inside a round ends that round only: x9 = 1, 2 or 3. Outside a round, the program.
serves_stop:
  adr x19, text_stop
  mov x9, 1
  adr x15, stop_told
  b serves_ends
serves_limit:
  adr x19, text_limit
  mov x9, 2
  adr x15, limit_told
serves_ends:
  cbz x28, serves_told
  mov x10, ROUND
  ldr x10, [x28, x10, lsl 3]
  cbnz x10, recover
serves_told:
  br x15
; caught: the system comes here with SIGALRM, x1 x4 x5 = what sigreturn wants; the other registers are as they were.
caught:
  mov x10, ROUND
  ldr x10, [x28, x10, lsl 3]
  mov x9, 3
  cbnz x10, recover
  mov x0, x4
  mov x2, x5
  mov x16, SIGRETURN
  svc 0x80

; guard: called in the place of $round, the function of the compiler that runs one round. x0 = address of the numbers of the
; service, x1 = its state, given, x2 = the kind of the state. out: x0 = the new state and 0 at x0 + 8, or, when the round
; ended by a stop, a limit or its time, the old state and x9 of above there. Then every other box is gone, so whoever
; calls may hold nothing but the state. The state gets a holder more, so the round changes no value in a box of it.
guard:
  stp x30, x0, [sp, -96]!
  stp x1, x2, [sp, 16]
  stp x19, x20, [sp, 32]
  stp x21, x22, [sp, 48]
  stp x23, x24, [sp, 64]
  stp x25, x26, [sp, 80]
  mov x3, 0
  stur x3, [x0, 8]
  cbz x2, guard_held
  mov x3, x1
  cmp x2, 1
  b.ne guard_count
  lsr x3, x1, 32
  add x3, x28, x3, lsl 3
  sub x3, x3, 16
guard_count:
  ldur w4, [x3, -8]
+ cbz w4, dead
  add w4, w4, 1
  stur w4, [x3, -8]
guard_held:
  mov x4, 0x50                ; the information, and no blocking while it is handled, because caught may never return
  lsl x4, x4, 32
  str x4, [sp, -16]!
  adr x5, caught              ; both the handler and what the system jumps to; the first may not be 1, which says ignore
  stp x5, x5, [sp, -16]!
  mov x0, SIGALRM
  mov x1, sp
  mov x2, 0
  mov x16, SIGACTION
  svc 0x80
  ldr x4, [sp], 16
  ldr x4, [sp], 16
  ldr x0, [sp, 8]
  ldp x1, x2, [sp, 16]
  mov x3, sp
  mov x4, ROUND
  str x3, [x28, x4, lsl 3]
  adr x30, guard_back
  b round
guard_back:
  mov x3, 0
  mov x4, ROUND
  str x3, [x28, x4, lsl 3]
  ldp x16, x17, [sp, 16]
  cbz x17, guard_done
  adr x15, guard_done
  b release
guard_done:
  ldp x19, x20, [sp, 32]
  ldp x21, x22, [sp, 48]
  ldp x23, x24, [sp, 64]
  ldp x25, x26, [sp, 80]
  ldr x30, [sp], 96
  ret

; recover: x9 = how the round ended, x10 = the stack at guard. Copies the old state into new storage and lets the old one go.
; x20 new storage, x21 its next free word, x22 first word behind the constants, x23 next box to look at, x28 old storage.
recover:
  mov x0, 0
  mov x1, ROUND
  str x0, [x28, x1, lsl 3]
  mov sp, x10
  ldr x0, [sp, 8]
  stur x9, [x0, 8]
  cmp x9, 1
  b.ne recover_told
  adr x19, text_stop
  mov x1, x19
  mov x2, 5
  bl say
  bl tell
recover_told:
  mov x0, 0
  movz x1, 1, lsl 32
  mov x2, 3
  mov x3, 0x1042
  movn x4, 0
  mov x5, 0
  mov x16, MMAP
  svc 0x80
  b.hs limit
  mov x20, x0
  adr x1, serves_constants
  ldr w2, [x1], 4
  mov x4, PAR_STATE           ; the state of par outlives the round
  ldr x0, [x28, x4, lsl 3]
  str x0, [x20, x4, lsl 3]
  mov x21, FIRST_FREE
again:
  cbz x2, again_done
  ldr w0, [x1], 4
  ldr x3, [x28, x21, lsl 3]   ; its upper half was put in place at the start, see front in the compiler, and never changes
  bfxil x3, x0, 0, 32         ; the holders are counted anew
  str x3, [x20, x21, lsl 3]
  add x21, x21, 1
  sub x2, x2, 1
  b again
again_done:
  mov x22, x21
  mov x23, x21
  ldp x0, x1, [sp, 16]
  adr x30, state_moved
  b moved
state_moved:
  str x0, [sp, 16]
look:                         ; each box behind x23 still names boxes of the old storage
  cmp x23, x21
  b.hs looked
  add x24, x20, x23, lsl 3
  ldr x1, [x24]
  lsr x1, x1, 32
  cbz x1, look_row
  adr x30, look_fields
  b described
look_fields:
  mov x26, x5                 ; fields left out of x19, their kinds from x25 on, sixteen in x27
  mov x25, x4
  add x24, x24, 8
  add x23, x23, x26
  add x23, x23, 1
  mov x19, 0
look_field:
  cmp x19, x26
  b.hs look
  tst x19, 15
  b.ne look_kind
  ldr x27, [x25], 8
look_kind:
  ands x1, x27, 3
  lsr x27, x27, 2
  b.eq look_next
  ldr x0, [x24, x19, lsl 3]
  adr x30, field_moved
  b moved
field_moved:
  str x0, [x24, x19, lsl 3]
look_next:
  add x19, x19, 1
  b look_field
look_row:
  add x24, x24, 24
  ldur x25, [x24, -16]        ; the kind of the values
  ldur x26, [x24, -8]
  lsr x1, x26, 32
  add x23, x23, x1
  add x23, x23, 3
  cbz x25, look
  mov w26, w26
  mov x19, 0
look_value:
  cmp x19, x26
  b.hs look
  ldr x0, [x24, x19, lsl 3]
  mov x1, x25
  adr x30, value_moved
  b moved
value_moved:
  str x0, [x24, x19, lsl 3]
  add x19, x19, 1
  b look_value
looked:
  mov x0, x28
  mov x28, x20                ; first, because a late alarm reads ROUND there, and may come as the old storage goes
  movz x1, 1, lsl 32
  mov x16, MUNMAP
  svc 0x80
  mov x27, x21
  ldr x0, [sp, 16]
  b guard_done

; described: x1 = shape; out: x4 = address of the kinds of its fields, x5 = count of fields; back to x30. uses x1 x3
described:
  adr x3, serves_table
  ldr w3, [x3]
  add x3, x20, x3, lsl 3
  lsr x4, x1, 8
  sub x4, x4, 64
  and w1, w1, 255
  ldr x4, [x3, x4, lsl 3]
  add x4, x4, x1
  ldr x4, [x3, x4, lsl 3]
  add x4, x3, x4, lsl 3
  ldr x5, [x4], 8
  ret

; moved: x0 = value of the old storage, x1 = its kind; out: x0 = the same value in the new one, whose box has a holder more
; and is copied when it is seen first. An old box that was copied starts with 2^32 + its new place. uses x1-x8 x15
moved:
  cbz x1, moved_as_it_is
  cmp x1, 1
  b.ne moved_data
  lsr x2, x0, 32
  mov w3, w0
  cmp x2, x22
  b.hi moved_row
  b row_there                 ; a constant stands at the same place
moved_row:
  add x4, x28, x2, lsl 3
  ldur x5, [x4, -24]
  mov w2, w5
  lsr x5, x5, 32
  cbnz x5, row_there
  add x6, x20, x21, lsl 3
  add x2, x21, 3
  mov x7, 1
  lsl x7, x7, 32
  orr x7, x7, x2
  stur x7, [x4, -24]
  mov x7, 0
  str x7, [x6], 8
  ldur x7, [x4, -16]
  str x7, [x6], 8
  ldur x7, [x4, -8]
  str x7, [x6], 8
  mov w5, w7
  lsr x7, x7, 32
  add x21, x2, x7
+ ldr x7, [x20]
+ add x7, x7, 1
+ str x7, [x20]
row_value:
  cbz x5, row_there
  ldr x7, [x4], 8
  str x7, [x6], 8
  sub x5, x5, 1
  b row_value
row_there:
  add x4, x20, x2, lsl 3
  ldur w5, [x4, -24]
  add w5, w5, 1
  stur w5, [x4, -24]
  orr x0, x3, x2, lsl 32
moved_as_it_is:
  ret
moved_data:
  sub x2, x0, x28
  lsr x2, x2, 3
  cmp x2, x22
  b.hi data_old
  b data_there
data_old:
  ldur x6, [x0, -8]
  lsr x1, x6, 32
  mov w2, w6
  cmp x1, 1
  b.eq data_there
  mov x15, x30
  mov x8, x1
  adr x30, data_known
  b described
data_known:
  mov x30, x15
  add x6, x20, x21, lsl 3
  add x2, x21, 1
  lsl x8, x8, 32
  str x8, [x6], 8
  mov x7, 1
  lsl x7, x7, 32
  orr x7, x7, x2
  stur x7, [x0, -8]
  add x21, x2, x5
+ ldr x7, [x20]
+ add x7, x7, 1
+ str x7, [x20]
data_field:
  cbz x5, data_there
  ldr x7, [x0], 8
  str x7, [x6], 8
  sub x5, x5, 1
  b data_field
data_there:
  add x0, x20, x2, lsl 3
  ldur w5, [x0, -8]
  add w5, w5, 1
  stur w5, [x0, -8]
  ret
round:                        ; the compiler puts b $round here
  word 0
serves_table:                 ; and the place of the table of shapes here
  word 0
serves_constants:             ; as constants, for services
