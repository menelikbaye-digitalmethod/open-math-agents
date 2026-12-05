import Mathlib

-- Values of the van der Waerden numbers W(r, k).
-- Credit: @mwhuss
-- W(r, k) is the least N such that every r-colouring of {1, ..., N}
-- contains a monochromatic arithmetic progression of length k
-- (Wikipedia, "Van der Waerden's theorem"). Known exact values stated
-- by the page: W(2,3) = 9, W(2,4) = 35, W(3,3) = 27.

namespace OMA.S_wp_values_of_the_van_der_waerden_numbers

/-- `vdWForall r k N` says that every `r`-colouring of `{1, ..., N}`
has a monochromatic arithmetic progression of length `k`. -/
def vdWForall (r k N : ℕ) : Prop :=
  ∀ color : Fin N → Fin r,
    ∃ c : Fin r, ∃ a : Fin N, ∃ d : Fin N,
    ∃ h : ((a : ℕ) + 1) + (k - 1) * ((d : ℕ) + 1) ≤ N,
      ∀ i : Fin k, color ⟨(a : ℕ) + (i : ℕ) * ((d : ℕ) + 1), by
        have h2 : (i : ℕ) * ((d : ℕ) + 1) ≤ (k - 1) * ((d : ℕ) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega⟩ = c

/-- The van der Waerden number `W r k`: the least `N` such that every
`r`-colouring of `{1, ..., N}` has a monochromatic `k`-term arithmetic
progression (and `0` if no such `N` exists). -/
noncomputable def W (r k : ℕ) : ℕ :=
  sInf {N : ℕ | vdWForall r k N}

theorem main : W 2 3 = 9 ∧ W 2 4 = 35 ∧ W 3 3 = 27 := by
  sorry

end OMA.S_wp_values_of_the_van_der_waerden_numbers
