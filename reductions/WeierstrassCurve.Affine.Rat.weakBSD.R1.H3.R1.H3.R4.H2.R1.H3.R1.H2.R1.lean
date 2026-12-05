import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2
-- Credit: @brennanmceachran
-- Uses the growth and strict-count lemmas in the merged ancestors. The
-- Mordell-Weil and Sha[2] finiteness needed for H1 are both established in
-- the proof of WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R1.H1 (#142330).
-- H2 isolates the arithmetic issue: bounding the order of two-torsion
-- divisible by 2^m at a single finite level.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 (index_range_nsmul_eq relIndex_torsion_bound card_quotient_range_nsmul_pow_succ)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1 (quotient_growth)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1 (one_count_iff)

/-- A finite-level bound on divisible two-torsion gives a strict witness.
The stable Mordell–Weil multiplier equals two to the rank, and the stable
Sha subgroup embeds in every finite-level subgroup. -/
theorem finite_layer_witness (A S : Type*) [AddCommGroup A] [AddCommGroup S]
    [Module.Finite ℤ A] (hs : Finite ((nsmulAddMonoidHom (α := S) 2).ker))
    (T : ℕ) (m : ℕ)
    (hm : 2^Module.finrank ℤ A *
      Nat.card ((nsmulAddMonoidHom (α := S) 2).ker ⊓
        (nsmulAddMonoidHom (α := S) (2^m)).range : AddSubgroup S) < T) :
    ∃ n : ℕ, 0 < n ∧
      let x := Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (2^n)).range) *
        Nat.card {z : S // (2^n : ℕ) • z = 0}
      0 < x ∧ x < T^n := by
  let U := (nsmulAddMonoidHom (α:=A) 2).range ⊔ ⨆ k : ℕ, (nsmulAddMonoidHom (α:=A) (2^k)).ker
  let V := (nsmulAddMonoidHom (α:=S) 2).ker ⊓ ⨅ k : ℕ, (nsmulAddMonoidHom (α:=S) (2^k)).range
  let K := (nsmulAddMonoidHom (α:=S) 2).ker ⊓ (nsmulAddMonoidHom (α:=S) (2^m)).range
  have fa : Finite (A ⧸ (nsmulAddMonoidHom (α:=A) 2).range) := by
    apply Nat.finite_of_card_ne_zero
    change (nsmulAddMonoidHom (α:=A) 2).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  obtain ⟨hp,i,hi⟩ := quotient_growth A 2 fa
  obtain ⟨j,hj⟩ := card_quotient_range_nsmul_pow_succ (A:=A)
  have hu : Nat.card (A ⧸ U) = 2^Module.finrank ℤ A :=
    Nat.eq_of_mul_eq_mul_right (hp (max i j))
      ((hi (max i j) (le_max_left ..)).symm.trans (hj _ (le_max_right ..)))
  letI : Finite ((nsmulAddMonoidHom (α:=S) 2).ker) := hs
  letI : Finite K := Finite.of_injective _ (AddSubgroup.inclusion_injective
    (show K ≤ (nsmulAddMonoidHom (α:=S) 2).ker from inf_le_left))
  have hsub : V ≤ K := inf_le_inf_left _ (iInf_le _ m)
  have hv := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hsub)
  apply (one_count_iff A S 2 T fa hs).mp
  change Nat.card (A ⧸ U) * Nat.card V < T
  rw [hu]
  exact (Nat.mul_le_mul_left _ hv).trans_lt hm

def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Module.Finite ℤ E.Point ∧ Finite ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker)

def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let h := fun m : ℕ => Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      (nsmulAddMonoidHom (α := E.tateShafarevich) (2^m)).range : AddSubgroup E.tateShafarevich)
    ∀ j : ℕ, 2 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
      ∃ m, 2^Module.finrank ℤ E.Point * h m < 2^(j+2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1.H2 := by
  intro hfinite harith E he N hN f hf
  dsimp only
  intro j hj hv hn
  obtain ⟨hw, hs⟩ := hfinite E
  letI := hw
  obtain ⟨m,hm⟩ := harith E N f hf j hj hv hn
  simpa only [pow_mul] using finite_layer_witness E.Point E.tateShafarevich hs _ m hm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1
