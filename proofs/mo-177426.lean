import OMAStatements.S_mo_177426
import Mathlib

open OMA.S_mo_177426

theorem OMA.solution : type_of% @OMA.S_mo_177426.main := by
  intro p d hp a b
  let F := fun x : Point p => (ev a x, ev b x)
  let o : Point p := (0,0)
  change (Function.Bijective F ↔ discriminant F ≠ 0) ∧
    (Function.minimalPeriod F o = p^2 ↔ F^[p^2] o = o ∧ F^[p] o ≠ o)
  have henc : Function.Injective (encode (p := p)) := by
    intro x y h
    apply Prod.ext
    · simpa [encode, Polynomial.coeff_C_mul_X] using
        congrArg (fun q : Polynomial (ZMod p) => q.coeff 0) h
    · simpa [encode, Polynomial.coeff_C_mul_X] using
        congrArg (fun q : Polynomial (ZMod p) => q.coeff 1) h
  constructor
  · rw [← Finite.injective_iff_bijective]
    simp only [discriminant, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
      Finset.mem_erase, and_true, sub_ne_zero, ne_eq, henc.eq_iff]
    constructor
    · intro h x y hy hxy
      exact hy (h hxy).symm
    · intro h x y hxy
      by_contra hn
      exact h x y (Ne.symm hn) hxy
  · change _ ↔ Function.IsPeriodicPt F (p^2) o ∧ ¬ Function.IsPeriodicPt F p o
    rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.isPeriodicPt_iff_minimalPeriod_dvd]
    have hprime : p.Prime := Fact.out
    constructor
    · rintro h
      rw [h]
      refine ⟨dvd_refl _, fun hd => ?_⟩
      have hle := Nat.le_of_dvd hprime.pos hd
      have ht := hprime.two_le
      nlinarith [Nat.mul_le_mul_right p ht]
    · rintro ⟨h,hp'⟩
      obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hprime).1 h
      interval_cases k <;> simp_all
