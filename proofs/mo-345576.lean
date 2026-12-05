import OMAStatements.S_mo_345576
import Mathlib

open OMA.S_mo_345576 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345576.main) := by
  intro h
  have down : MidExact Cone := by
    intro a b ha hb
    constructor
    · intro he
      have hu : u ≠ 0 := X_ne_zero
      have hz : u * (a + v^2*b) = 0 := by unfold w at he; linear_combination he
      have hab : a = -(v^2*b) := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hu)
      have hd (i : ℕ) (hi : b.coeff i ≠ 0) : 2 + (b.coeff i).natDegree ≤ 2*i := by
        have e := ha i
        rw [hab] at e
        simp only [v, ← map_pow, coeff_neg, coeff_C_mul, natDegree_neg] at e
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hi, natDegree_X_pow] at e
        exact e
      have hb0 : b.coeff 0 = 0 := by
        by_contra hn
        have := hd 0 hn
        omega
      have hbu : b = u*b.divX := by
        have hh := b.divX_mul_X_add
        simpa [u, hb0, mul_comm] using hh.symm
      refine ⟨b.divX, ?_, ?_, hbu⟩
      · intro i
        rw [coeff_divX]
        by_cases h0 : b.coeff (i+1) = 0
        · simp [h0]
        · have := hd (i+1) h0
          omega
      · calc
          a = -(v^2*b) := hab
          _ = -(v^2*(u*b.divX)) := congrArg (fun z : Chart => -(v^2*z)) hbu
          _ = -(w*b.divX) := by unfold w; ring
    · rintro ⟨c, hc, rfl, rfl⟩
      ring
  obtain ⟨c, _, _, hc⟩ := (h down (-(v^2)) 1 trivial trivial).mp (by unfold w; ring)
  have he := congrArg (fun f : Chart => f.coeff 0) hc
  simpa [u] using he
