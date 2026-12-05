import OMAStatements.S_mo_252973
import Mathlib
open Polynomial Finset OMA.S_mo_252973

theorem OMA.solution : type_of% @OMA.S_mo_252973.main := by
  intro p n hp hn x y hx d hd hd'
  let G := Finset.univ.gcd (fun i => constraintPoly (x i) (y i) d)
  have root (r : ZMod p) : X - C r ∣ G ↔ ∀ i, ∃ e : ℤ, |(e : ℝ)| ≤ d * p ∧ r * x i = y i + (e : ZMod p) := by
    simp only [G, Finset.dvd_gcd_iff, mem_univ, forall_const, dvd_iff_isRoot, IsRoot, constraintPoly, eval_prod, Finset.prod_eq_zero_iff, Finset.mem_Icc, eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero]
    constructor <;> intro h i <;> obtain ⟨e, he, he'⟩ := h i
    · refine ⟨e, abs_le.mpr ⟨?_, Int.le_floor.mp he.2⟩, by simpa [mul_comm] using he'⟩
      have hh := Int.le_floor.mp (show -e ≤ ⌊d * p⌋ by omega)
      push_cast at hh
      linarith
    · obtain ⟨h1,h2⟩ := abs_le.mp he
      have hh : -e ≤ ⌊d * p⌋ := Int.le_floor.mpr (by push_cast; linarith)
      exact ⟨e, ⟨by omega, Int.le_floor.mpr h2⟩, by simpa [mul_comm] using he'⟩
  constructor
  · rintro ⟨r,hr⟩ hc
    have hdv := (root r).mpr hr
    have hprod := Finset.dvd_prod_of_mem (fun a : ZMod p => X - C a) (mem_univ r)
    exact (irreducible_X_sub_C r).not_isUnit (hc.isUnit_of_dvd' hdv hprod)
  · intro h
    by_contra hnot
    apply h
    apply IsCoprime.prod_right
    intro a _
    apply IsCoprime.symm
    apply (irreducible_X_sub_C a).prime.coprime_iff_not_dvd.mpr
    intro hh
    exact hnot ⟨a, (root a).mp hh⟩
