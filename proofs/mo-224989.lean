import OMAStatements.S_mo_224989
import Mathlib

open OMA.S_mo_224989

private def integral : ℤ →+ ℚ := Int.castAddHom ℚ

private theorem filtration : Abuts ℤ (ℚ ⧸ integral.range) ℚ := by
  refine ⟨integral, QuotientAddGroup.mk' _, ?_, QuotientAddGroup.mk'_surjective _, ?_⟩
  · exact Int.cast_injective
  · ext x
    exact (QuotientAddGroup.eq_zero_iff x).symm

private theorem rat_red (n : ℕ) (x : ℚ ⧸ powers 2 ℚ n) : x = 0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply (QuotientAddGroup.eq_zero_iff a).2
  refine ⟨a / (2 : ℚ)^n, ?_⟩
  simp [nsmul_eq_mul, field]

private def oneZ : completion 2 ℤ := ⟨fun n => red 2 ℤ n 1, fun _ => ⟨1,rfl,rfl⟩⟩

private theorem oneZ_ne : oneZ ≠ 0 := by
  intro h
  have hc := congrArg (fun z : completion 2 ℤ => z.val 1) h
  change red 2 ℤ 1 1 = 0 at hc
  obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).1 hc
  norm_num [nsmul_eq_mul] at hy
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224989.main) := by
  intro h
  obtain ⟨i,_,hi,_,_⟩ := h 2 Nat.prime_two _ _ _ filtration
  apply oneZ_ne
  apply hi
  apply Subtype.ext
  funext n
  exact (rat_red n _).trans (rat_red n _).symm
