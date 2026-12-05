import Mathlib

/-!
# Possible dual distances of odd-length 8-divisible binary linear codes

Source: https://mathoverflow.net/questions/101362

The question asks which finite minimum distances occur. A zero dual has
no nonzero word and consequently contributes no finite distance.
-/

namespace OMA.S_mo_101362

abbrev Word (n : ℕ) := Fin n → ZMod 2

def weight {n : ℕ} (word : Word n) : ℕ :=
  (Finset.univ.filter fun i => word i ≠ 0).card

def dualWeights {n : ℕ} (code : Submodule (ZMod 2) (Word n)) : Set ℕ :=
  {w | ∃ word : Word n, word ≠ 0 ∧
    (∀ c ∈ code, (∑ i, word i * c i) = 0) ∧ weight word = w}

theorem main : ∀ d : ℕ, 0 < d →
    ∃ (n : ℕ) (code : Submodule (ZMod 2) (Word n)),
      Odd n ∧ (∀ word ∈ code, 8 ∣ weight word) ∧ IsLeast (dualWeights code) d := by
  sorry

end OMA.S_mo_101362
