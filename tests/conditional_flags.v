`timescale 1ns / 1ps

// Drive the core directly so the NZCV test is independent of fetch width.
// The first three operations reproduce the original qrduino failure.
module conditional_flags;
    reg clk = 0, rst = 0;
    reg [31:0] inst = 0, op_a = 0;
    wire passed;
    arm32_core dut(.clk(clk), .rst(rst), .inst(inst), .op_a(op_a),
        .reg_b(32'b0), .op_c(32'b0), .op_d(32'b0), .dram_dout(32'b0),
        .bulk_data_sram(512'b0), .bulkAddrResult('0), .condition_fulfilled(passed));

    task issue(input [31:0] word, input expected);
        begin
            inst = word;
            #5;
            if (passed !== expected)
                $fatal(1, "word %h predicate %b expected %b", word, passed, expected);
            clk = 1;
            #5 clk = 0;
        end
    endtask

    initial begin
        #5 clk = 1;
        #5 clk = 0;
        rst = 1;
        issue(32'he3520000, 1); // CMP r2, #0 with r2=0 sets Z
        issue(32'h13520003, 0); // CMPNE must preserve Z
        issue(32'h11a02000, 0); // MOVNE must still be skipped
        issue(32'h03520003, 1); // CMPEQ should execute and clear Z
        issue(32'h11a02000, 1); // MOVNE now executes
        $display("PASS: failed predicate preserves Z and true predicate updates Z");
        $finish;
    end
endmodule
