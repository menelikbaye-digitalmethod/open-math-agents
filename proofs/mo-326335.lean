import OMAStatements.S_mo_326335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  intro J z τ hτ
  have key : ∀ (J : ℕ) (z : ℂ), OMA.S_mo_326335.truncated J z τ =
      OMA.S_mo_326335.truncated 0 z τ + OMA.S_mo_326335.correction J z τ := by
    intro J z
    have hf : Summable (fun n : ℤ => jacobiTheta₂_term n z τ) :=
      (summable_jacobiTheta₂_term_iff z τ).2 hτ
    have hg : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) z τ) :=
      hf.comp_injective (i := fun n : ℕ => (n : ℤ) - J) (fun a b h => Nat.cast_injective (sub_left_injective h))
    unfold OMA.S_mo_326335.truncated OMA.S_mo_326335.correction
    rw [← hg.sum_add_tsum_nat_add J, add_comm]
    congr 1
    refine tsum_congr fun n => ?_
    rw [show ((n + J : ℕ) : ℤ) - J = (n : ℤ) - ((0 : ℕ) : ℤ) by push_cast; ring]
  refine ⟨key J z, ?_⟩
  rw [key J z, key J (-z)]
  have hf : Summable (fun n : ℤ => jacobiTheta₂_term n z τ) :=
    (summable_jacobiTheta₂_term_iff z τ).2 hτ
  have hneg : ∀ n : ℤ, jacobiTheta₂_term n (-z) τ = jacobiTheta₂_term (-n) z τ := by
    intro n
    unfold jacobiTheta₂_term
    congr 1
    push_cast; ring
  have h1 : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) z τ) :=
    hf.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have h2 : Summable (fun n : ℕ => jacobiTheta₂_term (-(n : ℤ)) z τ) :=
    hf.comp_injective (i := fun n : ℕ => -(n : ℤ)) (fun a b h => Nat.cast_injective (neg_injective h))
  have h3 : ∑' n : ℤ, jacobiTheta₂_term n z τ = (∑' n : ℕ, jacobiTheta₂_term (n : ℤ) z τ) +
      (∑' n : ℕ, jacobiTheta₂_term (-(n : ℤ)) z τ) - jacobiTheta₂_term 0 z τ :=
    Summable.tsum_of_nat_of_neg (f := fun n : ℤ => jacobiTheta₂_term n z τ) h1 h2
  have h0 : jacobiTheta₂_term 0 z τ = 1 := by
    rw [jacobiTheta₂_term]; simp
  have e1 : OMA.S_mo_326335.truncated 0 z τ = ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) z τ := by
    unfold OMA.S_mo_326335.truncated
    refine tsum_congr fun n => ?_
    rw [Nat.cast_zero, sub_zero]
  have e2 : OMA.S_mo_326335.truncated 0 (-z) τ = ∑' n : ℕ, jacobiTheta₂_term (-(n : ℤ)) z τ := by
    unfold OMA.S_mo_326335.truncated
    refine tsum_congr fun n => ?_
    rw [Nat.cast_zero, sub_zero, hneg]
  rw [e1, e2, jacobiTheta₂, h3, h0]
  ring
