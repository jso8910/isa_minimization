// Deterministic split-port memory. The pattern includes back-pressure and
// an extra response cycle so the application replay exercises stalls.
module tailor_board;
    localparam int DATA_START = 'h50000, DATA_END = 'h7f000;
    localparam int RAM_SIZE = 'h200000;
    localparam int UART = 'h10000000, EXIT_PORT = UART + 4;
    bit clk = 0, rst = 0;
    logic [31:0] inst = 32'h13, ram = 0, pc, addr, data;
    logic i_req, i_gnt, i_valid = 0, i_err = 0;
    logic d_gnt, d_valid = 0, d_err = 0, read_enable, write_enable;
    logic [3:0] be;
    bit [7:0] memory [0:RAM_SIZE-1];
    bit [7:0] instructions [0:RAM_SIZE-1];
    logic legal;
    instruction_legal monitor(inst, legal);
    bit ipending = 0, dpending = 0;
    bit [31:0] iaddr, daddr;
    longint unsigned cycles = 0, maxcycles;
    integer serial, status, dump, image, nread, n;
    tailor_ibex dut (.*);
    always #5 clk = !clk;
    assign i_gnt = rst && i_req && !ipending && cycles % 5 != 1;
    assign d_gnt = rst && (read_enable || write_enable) && !dpending && cycles % 7 != 1;

    initial begin
        image = $fopen("memory.bin", "rb");
        if (image == 0) $fatal(1, "cannot open memory.bin");
        nread = $fread(memory, image);
        $fclose(image);
        if (nread != RAM_SIZE) $fatal(1, "bad memory image");
        image = $fopen("instructions.bin", "rb");
        if (image == 0) $fatal(1, "cannot open instructions.bin");
        nread = $fread(instructions, image);
        $fclose(image);
        if (nread != RAM_SIZE) $fatal(1, "bad instruction image");
        serial = $fopen("uart.bin", "wb");
        if (!$value$plusargs("cycles=%d", maxcycles)) $fatal(1, "missing cycle limit");
        repeat (4) @(negedge clk);
        rst = 1;
    end

    always @(posedge clk) if (rst) begin
        cycles <= cycles + 1;
        if (!legal) $fatal(1, "illegal word on fetch bus at %h", iaddr);
        if (cycles >= maxcycles) $fatal(1, "cycle budget at pc=%h", pc);
        i_valid <= 0;
        d_valid <= 0;
        d_err <= 0;
        if (i_gnt) begin
            ipending <= 1;
            iaddr <= pc;
        end
        if (ipending && cycles % 3 != 0) begin
            ipending <= 0;
            i_valid <= 1;
            if (iaddr < RAM_SIZE - 3)
                inst <= {instructions[iaddr+3], instructions[iaddr+2], instructions[iaddr+1], instructions[iaddr]};
            else inst <= 32'h13;
        end
        if (d_gnt) begin
            dpending <= 1;
            daddr <= addr;
            if (write_enable) begin
                if (addr == UART) $fwrite(serial, "%c", data[7:0]);
                else if (addr == EXIT_PORT) begin
                    status = $fopen("status.txt", "w");
                    $fdisplay(status, "%08x %d", data, cycles + 1);
                    $fclose(status);
                    $fclose(serial);
                    dump = $fopen("data.bin", "wb");
                    for (n = DATA_START; n < DATA_END; n++) $fwrite(dump, "%c", memory[n]);
                    $fclose(dump);
                    $finish;
                end else if (addr < RAM_SIZE - 3) begin
                    for (n = 0; n < 4; n++) if (be[n]) memory[addr+n] <= data[8*n +: 8];
                end
            end
        end
        if (dpending && cycles % 3 != 0) begin
            dpending <= 0;
            d_valid <= 1;
            if (daddr < RAM_SIZE - 3)
                ram <= {memory[daddr+3], memory[daddr+2], memory[daddr+1], memory[daddr]};
            else begin
                ram <= 0;
                d_err <= daddr != UART && daddr != EXIT_PORT;
            end
        end
    end
endmodule
