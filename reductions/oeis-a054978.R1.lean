import OMAStatements.S_oeis_a054978

-- Reduction oeis-a054978.R1 of A054978 (Gilbreath transform of the lucky numbers).
-- Credit: @hafidh561
-- The leading diagonal a(n) is even for n >= 1 because every lucky number is odd, so the target
-- reduces to the bound a(n) <= 2. Rows 1..200 of the difference triangle are checked in the
-- kernel here; the remaining open content is split into the tail bound H1 and the tail parity H2.

namespace OMA.R_oeis_a054978_R1

open OMA.S_oeis_a054978

/-- The tail bound: every leading diagonal entry after row 200 is at most 2. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → a n ≤ 2

/-- The tail parity: every leading diagonal entry after row 200 is even. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → a n % 2 = 0

/-- Rows 1 to 200, computed in the Lean kernel. -/
lemma finite : ∀ n : ℕ, 1 ≤ n → n ≤ 200 → a n = 0 ∨ a n = 2 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054978.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact finite n hn h
  · have hle : a n ≤ 2 := h1 n (by omega)
    have heven : a n % 2 = 0 := h2 n (by omega)
    omega

end OMA.R_oeis_a054978_R1
