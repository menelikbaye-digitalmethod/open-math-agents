import OMAReductions.R_oeis_a085495_R1

/- A proper finite overgroup has index at least two. Consequently only
finite special-linear groups whose images are already maximal among the
finite rational linear groups can obstruct the desired equality. -/
open Matrix OMA.S_oeis_a085495
namespace OMA.R_oeis_a085495_R1_H2_R1

private theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two

/-- The remaining maximal finite images in this dimension range. -/
def H1 : Prop := ∀ n : ℕ, Even n → 12 ≤ n → n % 4 = 0 →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

/-- The remaining maximal finite images in this dimension range. -/
def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n → n % 4 = 2 →
  ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

theorem main : H1 → H2 → OMA.R_oeis_a085495_R1.H2 := by
  intro h1 h2 n ev lo
  classical
  let A := {k : ℕ | ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ Nat.card K = k}
  let B := {k : ℕ | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
  have enlarge : ∀ b ∈ B, ∃ a ∈ A, 2*b ≤ a := by
    rintro _ ⟨H, hH, rfl⟩
    let S := H.map SpecialLinearGroup.toGL
    have iso := H.equivMapOfInjective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
    have eqc : Nat.card H = Nat.card S := Nat.card_congr iso.toEquiv
    by_cases ext : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ S < K
    · obtain ⟨K, hK, hlt⟩ := ext
      exact ⟨_, ⟨K,hK,rfl⟩, eqc ▸ proper_double hlt⟩
    · have maximal : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → S ≤ K → S = K := by
        intro K hK le
        by_contra ne
        exact ext ⟨K,hK,lt_of_le_of_ne le ne⟩
      obtain ⟨K,hK,card⟩ : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2*Nat.card H ≤ Nat.card K := by
        by_cases left : n % 4 = 0
        · exact h1 n ev lo left H hH maximal
        · exact h2 n ev lo (by obtain ⟨k,hk⟩ := ev; omega) H hH maximal
      exact ⟨_,⟨K,hK,rfl⟩,card⟩
  have halve : ∀ a ∈ A, ∃ b ∈ B, a ≤ 2*b := by
    rintro _ ⟨K,hK,rfl⟩
    obtain ⟨H,hH,le⟩ := OMA.R_oeis_a085495_R1.halve K
    exact ⟨_,⟨H,hH,rfl⟩,le⟩
  have an : A.Nonempty := ⟨1,⊥,inferInstance,Subgroup.card_bot⟩
  have bn : B.Nonempty := ⟨1,⊥,inferInstance,Subgroup.card_bot⟩
  change 2 * sSup B = sSup A
  by_cases bb : BddAbove B
  · obtain ⟨c,hc⟩ := bb
    have ab : BddAbove A := by
      refine ⟨2*c,fun a ha => ?_⟩
      obtain ⟨b,hb,le⟩ := halve a ha
      exact le.trans (Nat.mul_le_mul_left 2 (hc hb))
    have bb' : BddAbove B := ⟨c,hc⟩
    obtain ⟨a,ha,le⟩ := enlarge _ (Nat.sSup_mem bn bb')
    obtain ⟨b,hb,rev⟩ := halve _ (Nat.sSup_mem an ab)
    exact le_antisymm (le.trans (le_csSup ab ha))
      (rev.trans (Nat.mul_le_mul_left 2 (le_csSup bb' hb)))
  · have ab : ¬ BddAbove A := by
      rintro ⟨c,hc⟩
      apply bb
      refine ⟨c,fun b hb => ?_⟩
      obtain ⟨a,ha,le⟩ := enlarge b hb
      have := hc ha
      omega
    rw [csSup_of_not_bddAbove bb, csSup_of_not_bddAbove ab, csSup_empty]
    simp

end OMA.R_oeis_a085495_R1_H2_R1
