// Adapts the external artifact's core and register file to the shared bus roles.
module tailor_ibex (
    input logic clk, rst,
    input logic [31:0] inst, ram,
    input logic i_gnt, i_valid, i_err, d_gnt, d_valid, d_err,
    output logic i_req, read_enable, write_enable,
    output logic [31:0] pc, addr, data,
    output logic [3:0] be
);
    logic d_req, d_write;
    (* keep, tailor_analysis *) logic decode_ok;
    assign read_enable = d_req && !d_write;
    assign write_enable = d_req && d_write;
    assign decode_ok = dut.core_i.instr_valid_id && !dut.core_i.instr_fetch_err;

    ibex_core_with_rf dut (
        .clk_i(clk), .rst_ni(rst), .hart_id_i(32'd0), .boot_addr_i(32'h10000),
        .instr_req_o(i_req), .instr_gnt_i(i_gnt), .instr_rvalid_i(i_valid),
        .instr_addr_o(pc), .instr_rdata_i(inst), .instr_err_i(i_err),
        .data_req_o(d_req), .data_gnt_i(d_gnt), .data_rvalid_i(d_valid),
        .data_we_o(d_write), .data_be_o(be), .data_addr_o(addr),
        .data_wdata_o(data), .data_rdata_i(ram), .data_err_i(d_err),
        .ic_tag_rdata_i('{default:'0}), .ic_data_rdata_i('{default:'0}),
        .ic_scr_key_valid_i(1'b0), .irq_software_i(1'b0), .irq_timer_i(1'b0),
        .irq_external_i(1'b0), .irq_fast_i('0), .irq_nm_i(1'b0),
        .debug_req_i(1'b0), .fetch_enable_i(ibex_pkg::IbexMuBiOn)
    );
endmodule
