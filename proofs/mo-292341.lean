import OMAStatements.S_mo_292341
import Mathlib

-- Problem: T_p(A) = Hom(Q_p/Z_p, A) is trivial for finite A, not conversely (MathOverflow 292341)
-- Credit: @yhay81
-- Q_p/Z_p is divisible (it is a quotient of the field Q_p of characteristic 0). A homomorphism
-- from a divisible group to a finite group A kills n • w for n = |A|, so it is zero. For A = ℤ,
-- the image of every element is divisible by every positive integer, so it is zero as well.

namespace OMA.P292341

theorem divisible (p : ℕ) [Fact p.Prime] (z : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup)
    (n : ℕ) (hn : n ≠ 0) : ∃ w, n • w = z := by
  induction z using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨QuotientAddGroup.mk (q / n), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast hn

end OMA.P292341

open OMA.P292341 in
theorem OMA.solution : type_of% @OMA.S_mo_292341.main := by
  intro p _
  refine ⟨?_, ℤ, inferInstance, inferInstance, ?_⟩
  · intro A _ _ f
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨w, rfl⟩ := divisible p z (Nat.card A) Nat.card_pos.ne'
    rw [map_nsmul, card_nsmul_eq_zero', AddMonoidHom.zero_apply]
  · intro f
    refine AddMonoidHom.ext fun z => ?_
    rw [AddMonoidHom.zero_apply]
    obtain ⟨N, hN⟩ : ∃ N, N = (f z).natAbs + 1 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := divisible p z N (by omega)
    have hfw := congrArg f hw
    rw [map_nsmul, nsmul_eq_mul] at hfw
    have hdvd : (N : ℤ) ∣ f z := ⟨f w, hfw.symm⟩
    by_contra hne
    have h1 : N ∣ (f z).natAbs := Int.natCast_dvd.1 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hne) h1
    omega
