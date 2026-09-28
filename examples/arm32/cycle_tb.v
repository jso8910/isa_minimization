`timescale 1ns / 1ps
`include "params.vh"

// Full-address byte memory for linked ARM ELFs and the 0x80000 stack.
// The core repository demonstration system uses eight-bit addresses.
module arm32_cycle_tb;
    reg clk = 0;
    reg rst = 0;
    always #5 clk = ~clk;

    reg [7:0] mem [0:1048575];
    reg [31:0] entry, halt, trampoline;
    string image;
    integer max_cycles, cycles, i, read_count, write_count;
    reg started, finished;

    function integer mapped;
        input [31:0] addr;
        begin
            mapped = addr < 32'h100000 ? addr : -1;
        end
    endfunction
    function [31:0] word_at;
        input [31:0] addr;
        begin
            word_at = {mem[mapped(addr + 3)], mem[mapped(addr + 2)],
                       mem[mapped(addr + 1)], mem[mapped(addr)]};
        end
    endfunction
    task store_word;
        input [31:0] addr, value;
        begin
            mem[mapped(addr)] <= value[7:0];
            mem[mapped(addr + 1)] <= value[15:8];
            mem[mapped(addr + 2)] <= value[23:16];
            mem[mapped(addr + 3)] <= value[31:24];
        end
    endtask

    wire [31:0] pc, op_a, reg_b, op_c, op_d;
    wire [31:0] alu_out_1, alu_out_2, next_pc_seq;
    wire [31:0] data_address;
    wire [31:0] inst = pc == 0 ? trampoline : word_at(pc);
    wire [511:0] bulk_data_reg;
    reg [511:0] bulk_data_sram;
    reg [31:0] dram_dout;
    wire condition_fulfilled, cs_data, bulk_store_enable, bulk_load_enable;
    wire we_data, wr_en_a, wr_en_b, bulk_writeback, mem_op;
    wire [2:0] load_addressing_mode;
    wire [15:0] bulk_reglist;
    wire [3:0] rd_addr_a, rd_addr_b, rd_addr_c, rd_addr_d;
    wire [3:0] wr_addr_a, wr_addr_b, pc_offset;
    wire [1:0] address_gen_mode;
    wire [31:0] bulkAddrResult;
    reg [4:0] bulk_count;
    reg [31:0] raw_word, bulk_addr;

    assign data_address = address_gen_mode[0] ? alu_out_1 : op_a;
    assign bulkAddrResult = load_addressing_mode[0]
        ? data_address + 4 * bulk_count
        : data_address - 4 * bulk_count;

    always @(*) begin
        bulk_count = 0;
        for (integer bit_index = 0; bit_index < 16; bit_index = bit_index + 1)
            bulk_count = bulk_count + bulk_reglist[bit_index];
        raw_word = word_at(data_address);
        case (load_addressing_mode[1:0])
            2'b00: dram_dout = load_addressing_mode[2]
                ? {{24{mem[mapped(data_address)][7]}}, mem[mapped(data_address)]}
                : {24'b0, mem[mapped(data_address)]};
            2'b01: dram_dout = load_addressing_mode[2]
                ? {{16{mem[mapped(data_address + 1)][7]}},
                   mem[mapped(data_address + 1)], mem[mapped(data_address)]}
                : {16'b0, mem[mapped(data_address + 1)], mem[mapped(data_address)]};
            2'b10: begin
                case (data_address[1:0])
                    2'b00: dram_dout = raw_word;
                    2'b01: dram_dout = {raw_word[7:0], raw_word[31:8]};
                    2'b10: dram_dout = {raw_word[15:0], raw_word[31:16]};
                    2'b11: dram_dout = {raw_word[23:0], raw_word[31:24]};
                endcase
            end
            default: dram_dout = 32'hffffffff;
        endcase
        bulk_data_sram = 0;
        read_count = 0;
        if (bulk_load_enable) begin
            if (load_addressing_mode[0]) begin
                for (integer r = 0; r < 16; r = r + 1)
                    if (bulk_reglist[r]) begin
                        bulk_addr = data_address + 4 * (read_count + load_addressing_mode[1]);
                        bulk_data_sram[r*32 +: 32] = word_at(bulk_addr);
                        read_count = read_count + 1;
                    end
            end else begin
                for (integer r = 15; r >= 0; r = r - 1)
                    if (bulk_reglist[r]) begin
                        bulk_addr = data_address - 4 * (read_count + load_addressing_mode[1]);
                        bulk_data_sram[r*32 +: 32] = word_at(bulk_addr);
                        read_count = read_count + 1;
                    end
            end
        end
    end
    always @(posedge clk) begin
        if (rst && condition_fulfilled &&
            (mem_op || we_data || bulk_load_enable || bulk_store_enable) &&
            (mapped(data_address) < 0 || mapped(data_address + 3) < 0)) begin
            $display("ERROR: invalid data address %08x", data_address);
            $fatal(1);
        end
        if (rst && we_data && condition_fulfilled) begin
            case (load_addressing_mode[1:0])
                2'b00: mem[mapped(data_address)] <= op_d[7:0];
                2'b01: begin
                    mem[mapped(data_address)] <= op_d[7:0];
                    mem[mapped(data_address + 1)] <= op_d[15:8];
                end
                2'b10: store_word(data_address, op_d);
            endcase
        end
        if (rst && bulk_store_enable && condition_fulfilled) begin
            write_count = 0;
            if (load_addressing_mode[0]) begin
                for (integer r = 0; r < 16; r = r + 1)
                    if (bulk_reglist[r]) begin
                        store_word(data_address + 4 * (write_count + load_addressing_mode[1]),
                                   bulk_data_reg[r*32 +: 32]);
                        write_count = write_count + 1;
                    end
            end else begin
                for (integer r = 15; r >= 0; r = r - 1)
                    if (bulk_reglist[r]) begin
                        store_word(data_address - 4 * (write_count + load_addressing_mode[1]),
                                   bulk_data_reg[r*32 +: 32]);
                        write_count = write_count + 1;
                    end
            end
        end
    end

    regfile regfile_inst (
        .wr_addr_a(wr_addr_a), .wr_addr_b(wr_addr_b),
        .rd_addr_a(rd_addr_a), .rd_addr_b(rd_addr_b),
        .rd_addr_c(rd_addr_c), .rd_addr_d(rd_addr_d),
        .wr_en_a(wr_en_a & condition_fulfilled),
        .wr_en_b(wr_en_b & condition_fulfilled),
        .clk(clk), .rst(rst), .pc_offset(pc_offset),
        .next_pc(next_pc_seq), .data_in_a(alu_out_1),
        .data_in_b(mem_op ? dram_dout : alu_out_2),
        .reg_a(op_a), .reg_b(reg_b), .reg_c(op_c), .reg_d(op_d),
        .bulk_store_enable(bulk_store_enable & condition_fulfilled),
        .bulk_load_enable(bulk_load_enable & condition_fulfilled),
        .bulk_writeback(bulk_writeback), .bulk_reglist(bulk_reglist),
        .bulkAddrResult(bulkAddrResult), .bulk_data_sram(bulk_data_sram),
        .bulk_data_reg(bulk_data_reg)
    );
    arm32_core core_inst (
        .clk(clk), .rst(rst), .inst(inst), .dram_dout(dram_dout),
        .bulk_data_sram(bulk_data_sram), .bulkAddrResult(bulkAddrResult),
        .op_a(op_a), .reg_b(reg_b), .op_c(op_c), .op_d(op_d),
        .condition_fulfilled(condition_fulfilled), .cs_data(cs_data),
        .load_addressing_mode(load_addressing_mode),
        .bulk_store_enable(bulk_store_enable),
        .bulk_load_enable(bulk_load_enable), .bulk_reglist(bulk_reglist),
        .we_data(we_data), .alu_out_1(alu_out_1), .alu_out_2(alu_out_2),
        .rd_addr_a(rd_addr_a), .rd_addr_b(rd_addr_b),
        .rd_addr_c(rd_addr_c), .rd_addr_d(rd_addr_d),
        .wr_addr_a(wr_addr_a), .wr_addr_b(wr_addr_b),
        .wr_en_a(wr_en_a), .wr_en_b(wr_en_b), .pc_offset(pc_offset),
        .next_pc_seq(next_pc_seq), .bulk_writeback(bulk_writeback),
        .address_gen_mode(address_gen_mode), .mem_op(mem_op), .pc(pc)
    );

    initial begin : run
        if (!$value$plusargs("IMAGE=%s", image) ||
            !$value$plusargs("ENTRY=%h", entry) ||
            !$value$plusargs("HALT=%h", halt) ||
            !$value$plusargs("MAX_CYCLES=%d", max_cycles)) begin
            $display("ERROR: missing cycle simulation arguments");
            $fatal(1);
        end
        if (entry[1:0] != 0 || entry < 8 || entry >= 32'h100000 ||
            halt >= 32'h100000) begin
            $display("ERROR: ELF entry or halt address is outside 1 MiB memory");
            $fatal(1);
        end
        for (i = 0; i < 1048576; i = i + 1)
            mem[i] = 0;
        $readmemh(image, mem);
        trampoline = 32'hea000000 | ((entry - 8) >> 2);
        repeat (2) @(posedge clk);
        @(negedge clk);
        rst = 1;
        cycles = 0;
        started = 0;
        finished = 0;
        while (cycles < max_cycles && !finished) begin
            @(posedge clk);
            #1;
            if (pc === entry && !started)
                started = 1;
            else if (started)
                cycles = cycles + 1;
            if (started && pc === halt)
                finished = 1;
            if (^pc === 1'bx || (pc != 0 && mapped(pc) < 0)) begin
                $display("ERROR: invalid PC %08x after %0d cycles", pc, cycles);
                $fatal(1);
            end
        end
        if (finished) begin
            $display("CYCLES=%0d R0=%08x", cycles, regfile_inst.regarray[0]);
            $finish;
        end
        else begin
        $display("ERROR: timed out at PC %08x after %0d cycles", pc, cycles);
        $fatal(1);
        end
    end
endmodule
