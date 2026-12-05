import OMAStatements.S_mo_309781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  have sq : ∀ f : MulAut (Multiplicative ℤ), f * f = 1 := by
    intro f
    have key : ∀ x : Multiplicative ℤ, Multiplicative.toAdd (f x) = Multiplicative.toAdd x * Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) := by
      intro x
      have : f x = f (Multiplicative.ofAdd 1 ^ Multiplicative.toAdd x) := by
        congr 1
        apply Multiplicative.toAdd.injective
        simp
      rw [this, map_zpow]
      simp
    have this := key (f.symm (Multiplicative.ofAdd 1))
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd] at this
    have hu : Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) * Multiplicative.toAdd (f.symm (Multiplicative.ofAdd 1)) = 1 := by
      rw [mul_comm]; exact this.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h
    · ext x
      simp only [MulAut.mul_apply, MulAut.one_apply]
      apply Multiplicative.toAdd.injective
      have e1 := key (f x)
      have e2 := key x
      rw [h] at e1 e2
      rw [e1, e2]; ring_nf
    · ext x
      simp only [MulAut.mul_apply, MulAut.one_apply]
      apply Multiplicative.toAdd.injective
      have e1 := key (f x)
      have e2 := key x
      rw [h] at e1 e2
      rw [e1, e2]; ring_nf
  refine MonoidHom.ext fun g => ?_
  have hg : g ^ N = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  obtain ⟨k, rfl⟩ := hN
  have h1 : φ g ^ (2 * k + 1) = 1 := by rw [← map_pow, hg, map_one]
  have h2 : φ g ^ 2 = 1 := by rw [pow_two]; exact sq _
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at h1
  simpa using h1
