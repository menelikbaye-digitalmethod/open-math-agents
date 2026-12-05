import OMAStatements.S_mo_164689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164689.main := by
  intro q a hq ha N
  haveI : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (a : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime a ha]
    exact Units.isUnit _
  obtain ⟨p, hpN, hp, hpa⟩ : ∃ p > N, p.Prime ∧ (p : ZMod q) = a := by
    first
      | exact Nat.forall_exists_prime_gt_and_eq_mod hu N
      | exact ArithmeticFunction.vonMangoldt.forall_exists_prime_gt_and_eq_mod hu N
  exact ⟨p, hpN, hp, (ZMod.natCast_eq_natCast_iff' p a q).mp hpa⟩
