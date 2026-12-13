// Fixed-latency scalar memory and the existing newlib MMIO interface.
`timescale 1ns / 1ps
module tailor_pipeline_tb;
    reg clk = 0;
    reg rst = 0;
    always #5 clk = ~clk;
    reg [7:0] mem [0:33554431];
    reg [32:0] instructions [0:8388607];
    reg [7:0] expected [0:14680063];
    wire [31:0] pc, addr, write_data;
    wire rd, wr;
    wire [2:0] mode;
    reg [31:0] read_data;
    wire [32:0] entry = instructions[pc[24:2]];
    wire mapped_instruction = pc < 32'h02000000 && pc[1:0] == 0 && entry[32] === 1'b1;
    wire [31:0] inst = mapped_instruction ? entry[31:0] : `TAILOR_FILLER;
    wire legal;
    instruction_legal check_inst(inst, legal);
    `include "connected.vh"

    wire [24:0] index = addr[24:0];
    always @* begin
        case (mode)
            0: read_data = {24'b0, mem[index]};
            1: read_data = {16'b0, mem[index+1], mem[index]};
            4: read_data = {{24{mem[index][7]}}, mem[index]};
            5: read_data = {{16{mem[index+1][7]}}, mem[index+1], mem[index]};
            default: read_data = {mem[index+3],mem[index+2],mem[index+1],mem[index]};
        endcase
    end

    reg finished = 0;
    reg [31:0] status;
    integer uart, fd, data_start, cycles, max_cycles, i;
    string image;
    always @(posedge clk) if (rst && !finished) begin
        if (!legal) $fatal(1,"illegal pipeline fetch %08x at %08x",inst,pc);
        if ((rd || wr) && addr >= 32'h02000000 &&
            !(wr && (addr == 32'hffff0000 || addr == 32'hffff0004)))
            $fatal(1,"unmapped data address %08x",addr);
        if (wr) begin
            if (addr == 32'hffff0000) $fwrite(uart,"%c",write_data[7:0]);
            else if (addr == 32'hffff0004) begin
                finished <= 1;
                status <= write_data;
            end else begin
                mem[index] <= write_data[7:0];
                if (mode[1:0] != 0) mem[index+1] <= write_data[15:8];
                if (mode[1:0] == 2) begin
                    mem[index+2] <= write_data[23:16];
                    mem[index+3] <= write_data[31:24];
                end
            end
        end
    end

    initial begin
        if (!$value$plusargs("IMAGE=%s",image) ||
            !$value$plusargs("DATA=%d",data_start) ||
            !$value$plusargs("MAX_CYCLES=%d",max_cycles))
            $fatal(1,"missing pipeline board arguments");
        $readmemh(image, mem);
        $readmemh("instructions.mem", instructions);
        uart=$fopen("uart.bin","wb");
        repeat (2) @(posedge clk);
        @(negedge clk);
        rst=1;
        cycles=0;
        while (cycles < max_cycles && !finished) begin
            @(negedge clk);
            cycles++;
        end
        $fclose(uart);
        if (!finished) $fatal(1,"pipeline timeout at PC %08x",pc);
        fd=$fopen("expected.bin","rb");
        if (!fd || $fread(expected,fd) != 14680064-data_start)
            $fatal(1,"invalid reference memory");
        for (i=data_start; i<14680064; i++)
            if (mem[i] !== expected[i-data_start])
                $fatal(1,"memory mismatch at %08x: %02x expected %02x",i,mem[i],expected[i-data_start]);
        $display("CYCLES=%0d STATUS=%08x",cycles,status);
        $finish;
    end
endmodule
