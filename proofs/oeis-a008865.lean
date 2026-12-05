import OMAStatements.S_oeis_a008865

-- Shorter proof: the statement is closed by one automation call.
open OMA.S_oeis_a008865 in
theorem OMA.solution : type_of% @OMA.S_oeis_a008865.main := by grind [a, upperEndpointGap]
