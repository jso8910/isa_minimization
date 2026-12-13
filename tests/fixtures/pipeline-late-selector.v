// The mode is registered twice before it controls the result. A stalled
// pipeline can hold it indefinitely, so proving a single cycle is insufficient.
module late_selector(input clk,rst,input [31:0] inst,dram,
                     output reg [31:0] pc,output [31:0] addr,data,
                     output [2:0] mode,output read,write);
    reg [31:0] decode;
    reg valid, staged_bit, delayed_mode;
    reg [7:0] architect;
    wire hold = dram[31];
    wire [7:0] result = delayed_mode ? dram[15:8] : dram[7:0];
    // Equivalent adds with swapped operand order make independent
    // disagreement bits pessimistic once their results reconverge.
    wire [7:0] a = dram[23:16] + 8'd1;
    wire [7:0] b = 8'd1 + dram[23:16];
    reg reset_captured;
    wire reset_data = !rst && dram[24];
    always @(posedge clk) if (!rst)
        reset_captured <= reset_data;
    // This direct state input is outside the combinational decode walk.
    // A stall holds decode, so the sampled bit remains aligned.
    always @(posedge clk or negedge rst)
        if (!rst) staged_bit <= 0;
        else staged_bit <= decode[0];

    always @(posedge clk or negedge rst) begin
        if (!rst) begin
            pc <= 0;
            decode <= 0;
            valid <= 0;
            delayed_mode <= 0;
            architect <= 0;
        end else if (!hold) begin
            pc <= pc + 4;
            decode <= inst;
            valid <= 1;
            delayed_mode <= valid && staged_bit;
            architect <= result ^ a ^ b;
        end
    end
    assign addr = 0;
    assign mode = 2;
    assign data = {23'b0,reset_captured,architect};
    assign read = 0;
    assign write = 1;
endmodule
