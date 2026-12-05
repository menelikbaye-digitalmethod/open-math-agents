import OMAStatements.S_mo_12305
import Mathlib

open OMA.S_mo_12305 in
theorem OMA.solution : type_of% @OMA.S_mo_12305.main := by
  intro G _ _ _ _ _ _ A _ _ H K hcop n hH hK
  cases n with
  | zero =>
    intro a ha
    exact hH a (fun g _ => ha g trivial)
  | succ n =>
    intro z hz hdz
    have key : ∀ L : OpenSubgroup G, Vanishes L.toSubgroup A (n+1) →
        ∃ c : TopRep.resolutionX A (n+1), Fixed ⊤ _ c ∧
          (TopRep.d A (n+1)).hom c = (L.toSubgroup.index : ℤ) • z := by
      intro L hL
      have : Finite (G ⧸ L.toSubgroup) :=
        Subgroup.quotient_finite_of_isOpen L.toSubgroup L.isOpen
      cases nonempty_fintype (G ⧸ L.toSubgroup)
      obtain ⟨b, hb, hdb⟩ := hL z (fun g _ => hz g trivial) hdz
      refine ⟨∑ q : G ⧸ L.toSubgroup, (TopRep.resolutionX A (n+1)).ρ q.out b, ?_, ?_⟩
      · intro g _
        rw [map_sum]
        refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => ?_)
        change _ = (TopRep.resolutionX A (n+1)).ρ (g • q).out b
        have hm : (g • q).out⁻¹ * (g * q.out) ∈ L.toSubgroup := by
          apply QuotientGroup.eq.1
          calc (((g • q).out : G) : G ⧸ L.toSubgroup) = g • q := QuotientGroup.out_eq' _
            _ = g • ((q.out : G) : G ⧸ L.toSubgroup) := by rw [QuotientGroup.out_eq']
            _ = ((g * q.out : G) : G ⧸ L.toSubgroup) := rfl
        have h1 := hb _ hm
        have h2 : ∀ x y : G, (TopRep.resolutionX A (n+1)).ρ (x * y) b
            = (TopRep.resolutionX A (n+1)).ρ x ((TopRep.resolutionX A (n+1)).ρ y b) := by
          intro x y; rw [map_mul]; rfl
        rw [← h2]
        conv_lhs => rw [← mul_inv_cancel_left (g • q).out (g * q.out)]
        rw [h2, h1]
      · rw [map_sum]
        trans ∑ _q : G ⧸ L.toSubgroup, z
        · refine Finset.sum_congr rfl (fun q _ => ?_)
          have comm : (TopRep.d A (n+1)).hom ((TopRep.resolutionX A (n+1)).ρ q.out b)
              = (TopRep.resolutionX A (n+2)).ρ q.out ((TopRep.d A (n+1)).hom b) := by
            first
              | exact TopRep.hom_comm_apply (TopRep.d A (n+1)) q.out b
              | exact DFunLike.congr_fun ((TopRep.d A (n+1)).hom.isIntertwining' q.out) b
              | exact LinearMap.congr_fun ((TopRep.d A (n+1)).hom.isIntertwining' q.out) b
              | exact (TopRep.d A (n+1)).hom.isIntertwining_apply q.out b
              | exact (TopRep.d A (n+1)).hom.2 q.out b
              | exact DFunLike.congr_fun ((TopRep.d A (n+1)).hom.2 q.out) b
          rw [comm, hdb]
          exact hz _ trivial
        · simp [Subgroup.index_eq_card]
    obtain ⟨c, hc, hdc⟩ := key H hH
    obtain ⟨e, he, hde⟩ := key K hK
    have bez := Nat.gcd_eq_gcd_ab H.toSubgroup.index K.toSubgroup.index
    rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at bez
    refine ⟨Nat.gcdA H.toSubgroup.index K.toSubgroup.index • c +
      Nat.gcdB H.toSubgroup.index K.toSubgroup.index • e, ?_, ?_⟩
    · intro g hg
      simp only [map_add, map_zsmul, hc g hg, he g hg]
    · simp only [map_add, map_zsmul, hdc, hde, smul_smul, ← add_smul]
      rw [mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _), ← bez, one_smul]
