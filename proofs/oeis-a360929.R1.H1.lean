import OMAReductions.R_oeis_a360929_R1

/-!
`1446377` is odd and is not `p + q * (q + 1)` with `p, q` prime.

Since `1203 * 1204 > 1446377`, any such `q` is at most `1202`. For each `q ≤ 1202`, either `q` is not
prime or `1446377 - q * (q + 1)` is composite; `norm_num` checks each case.
-/

open OMA.S_oeis_a360929

theorem OMA.solution : OMA.R_oeis_a360929_R1.H1 := by
  unfold OMA.R_oeis_a360929_R1.H1
  refine ⟨⟨723188, by norm_num⟩, ?_⟩
  rintro ⟨p, q, hp, hq, hn⟩
  have hq' : q < 1203 := by
    by_contra h
    have : 1203 * 1204 ≤ q * (q + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain rfl : p = 1446377 - q * (q + 1) := by omega
  interval_cases q <;> first | (norm_num at hq; done) | (norm_num at hp; done)
