import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012.
  The proper collinear triple bound used here is a self-contained proof of the qualitative real-sample form of that theorem. -/

/-!
Localize the lines with exactly three curve points to irreducible cubics.
Use a real projective Weierstrass chart on each cubic and transfer a uniform
incidence estimate after deleting the sample points on its exceptional line.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2_H2_R1

/-- Up to a small exceptional family, the lines localize to at most d cubics. -/
def H1 : Prop := by
  classical
  exact
    ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (W : Finset (EuclideanSpace ℝ (Fin 2))), N ≤ W.card → EuclideanGeometry.NonCollinearFor 5 (W : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ (F : MvPolynomial (Fin 2) ℝ), F ≠ 0 → F.totalDegree ≤ d →
      ∀ (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (∀ L ∈ B, L ∈ EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))) ∧
          (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval p F = 0)).card = 3) →
        ∃ (C : Finset (MvPolynomial (Fin 2) ℝ))
          (part : MvPolynomial (Fin 2) ℝ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
          (exceptional : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
          C.card ≤ d ∧ (exceptional.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 ∧
          B ⊆ exceptional ∪ C.biUnion part ∧
          ∀ G ∈ C, G.totalDegree = 3 ∧ Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G) ∧
            ∀ L ∈ part G, L ∈ EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))) ∧
              (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval p G = 0)).card = 3

/-- An absolutely irreducible real plane cubic admits a short Weierstrass chart. -/
def H2 : Prop :=
  ∀ (G : MvPolynomial (Fin 2) ℝ), G.totalDegree = 3 →
    Irreducible (MvPolynomial.map Complex.ofRealHom G) →
    ∃ (a b : ℝ) (φ : (ℝ × (EuclideanSpace ℝ (Fin 2))) ≃ₗ[ℝ] (ℝ × (EuclideanSpace ℝ (Fin 2)))),
      ∀ x : (EuclideanSpace ℝ (Fin 2)), (φ (1, x)).1 ≠ 0 →
        let y : (EuclideanSpace ℝ (Fin 2)) := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        MvPolynomial.eval x G = 0 ↔
          MvPolynomial.eval y (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
            MvPolynomial.C b - MvPolynomial.X 1 ^ 2) = 0

/-- In short Weierstrass coordinates, the seeded lines have vanishing quadratic density. -/
def H3 : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (W : Finset (EuclideanSpace ℝ (Fin 2))), N ≤ W.card → EuclideanGeometry.NonCollinearFor 5 (W : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ (a b : ℝ) (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        let G : MvPolynomial (Fin 2) ℝ :=
          MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
            MvPolynomial.C b - MvPolynomial.X 1 ^ 2
        (∀ L ∈ B, L ∈ EuclideanGeometry.linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))) ∧
          (W.filter (fun p => p ∈ L ∧ MvPolynomial.eval p G = 0)).card = 3) →
        (B.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2

open EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical

private theorem line_eq_join {W : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)} (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private theorem erase_boundary_lines (W D : Finset ℝ²) (G : (MvPolynomial (Fin 2) ℝ)) (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3)) :
    let W₀ := W \ D
    let B₀ := B.filter (fun L => ∀ p ∈ D, p ∉ L)
    B.card ≤ D.card * W.card + B₀.card ∧
      ∀ L ∈ B₀, (L ∈ linesWithPointsFor 4 (W₀ : Set ℝ²) ∧
      (W₀.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3) := by
  intro W₀ B₀
  let kept (L : (AffineSubspace ℝ ℝ²)) := ∀ p ∈ D, p ∉ L
  let lost := B.filter (fun L => ¬ kept L)
  have hsub : lost ⊆ (D ×ˢ W).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hl
    obtain ⟨hlB, hd⟩ := Finset.mem_filter.mp hl
    obtain ⟨hL, _⟩ := hB L hlB
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∈ L := by
      simpa [kept, not_forall, Classical.not_imp, not_not] using hd
    let U := W.filter (fun y => y ∈ L)
    have hU : U.card = 4 := by
      rw [← Set.ncard_coe_finset]
      convert hL.2 using 2
      ext y
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    obtain ⟨y, hy, hneq⟩ : ∃ y ∈ U, y ≠ x := by
      have hcard : 0 < (U.erase x).card := by
        by_cases hxU : x ∈ U
        · rw [Finset.card_erase_of_mem hxU, hU]; decide
        · rw [Finset.erase_eq_of_notMem hxU, hU]; decide
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
      exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
    obtain ⟨hyW, hyL⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxD, hyW⟩,
      line_eq_join hL hx hyL hneq.symm⟩
  have hlost : lost.card ≤ D.card * W.card := by
    simpa only [Finset.card_product] using (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨?_, ?_⟩
  · change B.card ≤ D.card * W.card + (B.filter kept).card
    rw [← Finset.card_filter_add_card_filter_not (s := B) kept]
    exact (Nat.add_comm ..).le.trans (Nat.add_le_add_right hlost _)
  · intro L hL₀
    obtain ⟨hLB, hsafe⟩ := Finset.mem_filter.mp hL₀
    obtain ⟨hL, hseed⟩ := hB L hLB
    have hr : (L : Set ℝ²) ∩ (W₀ : Set ℝ²) = (L : Set ℝ²) ∩ (W : Set ℝ²) := by
      ext p
      simp only [W₀, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hd => hsafe p hd h.1⟩⟩
    have hcount : W₀.filter (fun p => p ∈ L ∧ eval p G = 0) =
        W.filter (fun p => p ∈ L ∧ eval p G = 0) := by
      ext p
      simp only [W₀, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hd => hsafe p hd h.2.1⟩, h.2⟩⟩
    refine ⟨⟨?_, hr ▸ hL.2⟩, hcount ▸ hseed⟩
    obtain ⟨p, hp, q, hq, hne, he⟩ := hL.1
    have hpL := he ▸ left_mem_affineSpan_pair ℝ p q
    have hqL := he ▸ right_mem_affineSpan_pair ℝ p q
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun hd => hsafe p hd hpL⟩, q,
      Finset.mem_sdiff.mpr ⟨hq, fun hd => hsafe q hd hqL⟩, hne, he⟩

private theorem projective_chart_incidence {W : Finset ℝ²}
    (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) (hφ : ∀ x ∈ W, (φ (1, x)).1 ≠ 0) :
    let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
    Set.InjOn ψ (W : Set ℝ²) ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
        c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b] := by
  intro ψ
  obtain ⟨hinj, hforward⟩ :=
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.projective_map_inj_and_collinear φ hφ
  let W' := W.image ψ
  let χ (x : ℝ²) : ℝ² := ((φ.symm (1, x)).1)⁻¹ • (φ.symm (1, x)).2
  have hlift (x : ℝ²) (hx : x ∈ W) :
      φ.symm (1, ψ x) = ((φ (1, x)).1)⁻¹ • ((1 : ℝ), x) := by
    have h : ((1 : ℝ), ψ x) = ((φ (1, x)).1)⁻¹ • φ (1, x) := by
      apply Prod.ext
      · simp [inv_mul_cancel₀ (hφ x hx)]
      · rfl
    rw [h, map_smul, LinearEquiv.symm_apply_apply]
  have hχ (x : ℝ²) (hx : x ∈ W) : χ (ψ x) = x := by
    change ((φ.symm (1, ψ x)).1)⁻¹ • (φ.symm (1, ψ x)).2 = x
    rw [hlift x hx]
    simp [smul_smul, mul_inv_cancel₀ (hφ x hx)]
  have hvalid (x : ℝ²) (hx : x ∈ W') : (φ.symm (1, x)).1 ≠ 0 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hlift y hy]
    simp [hφ y hy]
  obtain ⟨_, hback⟩ :=
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.projective_map_inj_and_collinear φ.symm hvalid
  refine ⟨hinj, ?_⟩
  intro a ha b hb c hc
  refine ⟨hforward a ha b hb c hc, ?_⟩
  intro h
  have hmem : χ (ψ c) ∈ line[ℝ, χ (ψ a), χ (ψ b)] :=
    hback _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      _ (Finset.mem_image_of_mem _ hc) h
  rwa [hχ a ha, hχ b hb, hχ c hc] at hmem

private theorem projective_chart_no_five {W : Finset ℝ²} {ψ : ℝ² → ℝ²}
    (hW : NonCollinearFor 5 (W : Set ℝ²)) (hinj : Set.InjOn ψ (W : Set ℝ²))
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b]) :
    NonCollinearFor 5 (W.image ψ : Set ℝ²) := by
  intro U hU hfin hcard hcol
  let V : Set ℝ² := (W : Set ℝ²) ∩ ψ ⁻¹' U
  have hVW : V ⊆ (W : Set ℝ²) := Set.inter_subset_left
  have hVfin := W.finite_toSet.subset hVW
  have himage : ψ '' V = U := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.2
    · intro hp
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (hU hp)
      refine ⟨q, ⟨hq, ?_⟩, he⟩
      change ψ q ∈ U
      rwa [he]
  have hVc : V.ncard = 5 := (hinj.mono hVW).ncard_image.symm.trans
    ((congrArg Set.ncard himage).trans hcard)
  obtain ⟨a, b, ha, hb, hne⟩ := (Set.one_lt_ncard_iff hVfin).mp (by rw [hVc]; decide)
  apply hW V hVW hVfin hVc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun c hc => ?_⟩
  have hcL := (hline a ha.1 b hb.1 c hc.1).mpr
    (hcol.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hc.2 (fun h => hne (hinj ha.1 hb.1 h)))
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hcL
  exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩
set_option maxHeartbeats 1000000 in
private theorem transport_seeded_lines {W : Finset ℝ²} {ψ : ℝ² → ℝ²}
    (hinj : Set.InjOn ψ (W : Set ℝ²))
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b])
    (G H : (MvPolynomial (Fin 2) ℝ)) (hz : ∀ x ∈ W, eval x G = 0 ↔ eval (ψ x) H = 0)
    (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3)) :
    ∃ B' : Finset (AffineSubspace ℝ ℝ²), B.card = B'.card ∧
      ∀ L ∈ B', L ∈ linesWithPointsFor 4 (W.image ψ : Set ℝ²) ∧
        ((W.image ψ).filter (fun p => p ∈ L ∧ eval p H = 0)).card = 3 := by
  classical
  have endpoints (L : (AffineSubspace ℝ ℝ²)) (h : L ∈ B) :
      ∃ ab : ℝ² × ℝ², ab.1 ∈ W ∧ ab.2 ∈ W ∧ ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] = L := by
    obtain ⟨a, ha, b, hb, hne, he⟩ := (hB L h).1.1
    exact ⟨(a, b), ha, hb, hne, he⟩
  let ab (L : (AffineSubspace ℝ ℝ²)) : ℝ² × ℝ² := if h : L ∈ B then (endpoints L h).choose else 0
  have hab (L : (AffineSubspace ℝ ℝ²)) (h : L ∈ B) :
      (ab L).1 ∈ W ∧ (ab L).2 ∈ W ∧ (ab L).1 ≠ (ab L).2 ∧
        line[ℝ, (ab L).1, (ab L).2] = L := by
    simpa only [ab, dif_pos h] using (endpoints L h).choose_spec
  let imageLine (L : (AffineSubspace ℝ ℝ²)) := line[ℝ, ψ (ab L).1, ψ (ab L).2]
  have hmem (L : (AffineSubspace ℝ ℝ²)) (hL : L ∈ B) (p : ℝ²) (hp : p ∈ W) :
      p ∈ L ↔ ψ p ∈ imageLine L := by
    obtain ⟨ha, hb, _, he⟩ := hab L hL
    simpa only [he, imageLine] using hline _ ha _ hb p hp
  have hI : Set.InjOn imageLine (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro K hK L hL he
    obtain ⟨ha, hb, hne, hjoin⟩ := hab K hK
    have hinL (p : ℝ²) (hp : p ∈ W) (h : p ∈ K) : p ∈ L :=
      (hmem L hL p hp).mpr (he ▸ (hmem K hK p hp).mp h)
    have hleft : (ab K).1 ∈ line[ℝ, (ab K).1, (ab K).2] := left_mem_affineSpan_pair ..
    have hright : (ab K).2 ∈ line[ℝ, (ab K).1, (ab K).2] := right_mem_affineSpan_pair ..
    rw [hjoin] at hleft hright
    exact hjoin.symm.trans (line_eq_join (hB L hL).1
      (hinL _ ha hleft) (hinL _ hb hright) hne)
  refine ⟨B.image imageLine, (Finset.card_image_of_injOn hI).symm, ?_⟩
  intro L hL
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨ha, hb, hne, _⟩ := hab K hK
  have hcount (P Q : ℝ² → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ x ∈ W, P x ↔ Q (ψ x)) :
      ((W.image ψ).filter Q).card = (W.filter P).card := by
    have him : (W.image ψ).filter Q = (W.filter P).image ψ := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyW, hyQ⟩ := Finset.mem_filter.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyW
        exact Finset.mem_image_of_mem ψ (Finset.mem_filter.mpr ⟨hx, (h x hx).mpr hyQ⟩)
      · intro hy
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hx, hxP⟩ := Finset.mem_filter.mp hxP
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ψ hx, (h x hx).mp hxP⟩
    rw [him]
    exact Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset P W)))
  refine ⟨⟨⟨_, Finset.mem_image_of_mem ψ ha, _, Finset.mem_image_of_mem ψ hb,
    fun h => hne (hinj ha hb h), rfl⟩, ?_⟩, ?_⟩
  · have hc := hcount (fun p => p ∈ K) (fun p => p ∈ imageLine K) (hmem K hK)
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at hc
    have hset (M : (AffineSubspace ℝ ℝ²)) (T : Finset ℝ²) :
        ((T.filter (fun p => p ∈ M) : Finset ℝ²) : Set ℝ²) = (M : Set ℝ²) ∩ T := by
      ext p
      simp [and_comm]
    rw [hset, hset] at hc
    exact hc.trans (hB K hK).1.2
  · exact (hcount (fun p => p ∈ K ∧ eval p G = 0)
      (fun p => p ∈ imageLine K ∧ eval p H = 0)
      (fun x hx => and_congr (hmem K hK x hx) (hz x hx))).trans (hB K hK).2
private theorem chart_boundary_card_le_four {W : Finset ℝ²} (hW : NonCollinearFor 5 (W : Set ℝ²))
    (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) :
    (W.filter (fun p => (φ (1, p)).1 = 0)).card ≤ 4 := by
  let f : ℝ² →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ²).comp
    (φ.toLinearMap.comp (LinearMap.inr ℝ ℝ ℝ²))
  let D := W.filter (fun p => (φ (1, p)).1 = 0)
  by_contra! hD
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ D.card from hD)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hzero (p : ℝ²) (hp : p ∈ U) : (φ (1, p)).1 = 0 := (Finset.mem_filter.mp (hU hp)).2
  have hfun (p q : ℝ²) : f (p - q) = (φ (1, p)).1 - (φ (1, q)).1 := by
    change (φ (0, p - q)).1 = _
    rw [show ((0 : ℝ), p - q) = (1, p) - (1, q) by simp, map_sub]
    rfl
  have hf : ∃ v, f v ≠ 0 := by
    let q := φ.symm ((1 : ℝ), 0)
    refine ⟨q.2 - q.1 • p₀, ?_⟩
    change (φ (0, q.2 - q.1 • p₀)).1 ≠ 0
    have hq : ((0 : ℝ), q.2 - q.1 • p₀) = q - q.1 • ((1 : ℝ), p₀) := by
      apply Prod.ext <;> simp
    rw [hq, map_sub, map_smul]
    change (φ q).1 - q.1 * (φ (1, p₀)).1 ≠ 0
    rw [hzero p₀ hp₀]
    simp [q]
  obtain ⟨v, hv⟩ := hf
  have hs : Function.Surjective f := by
    intro y
    refine ⟨(y / f v) • v, ?_⟩
    simpa only [map_smul, smul_eq_mul] using div_mul_cancel₀ y hv
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hr
  apply hW (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hc)
  apply collinear_iff_finrank_le_one.mpr
  have hspan : vectorSpan ℝ (U : Set ℝ²) ≤ f.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change (p -ᵥ q) ∈ f.ker
    rw [LinearMap.mem_ker, vsub_eq_sub, hfun, hzero p hp, hzero q hq, sub_zero]
  exact (Submodule.finrank_mono hspan).trans (by omega)

private theorem cubic_sparse (charts : H2) (shortSparse : H3) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (W : Finset ℝ²), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      ∀ (G : MvPolynomial (Fin 2) ℝ), G.totalDegree = 3 →
        Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3) →
          (B.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 := by
  classical
  intro ε hε
  obtain ⟨M, hM⟩ := shortSparse (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / ε)
  refine ⟨max (M + 4) N, ?_⟩
  intro W hsize hW G hdeg hirr L hL
  obtain ⟨A, B, φ, hφ⟩ := charts G hdeg hirr
  let D := W.filter (fun p => (φ (1, p)).1 = 0)
  let W₀ := W \ D
  let L₀ := L.filter (fun l => ∀ x ∈ D, x ∉ l)
  let ψ (x : ℝ²) := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
  have hD (p : ℝ²) (hp : p ∈ W₀) : (φ (1, p)).1 ≠ 0 := by
    obtain ⟨hpW, hpD⟩ := Finset.mem_sdiff.mp hp
    exact fun hz => hpD (Finset.mem_filter.mpr ⟨hpW, hz⟩)
  have hc : D.card ≤ 4 := chart_boundary_card_le_four hW φ
  have hsub : W₀ ⊆ W := Finset.sdiff_subset
  obtain ⟨hcost, hseed⟩ := erase_boundary_lines W D G L hL
  obtain ⟨hinj, hline⟩ := projective_chart_incidence (W := W₀) φ hD
  have hcap := projective_chart_no_five
    (NonCollinearFor.subset (Finset.coe_subset.mpr hsub) hW) hinj hline
  let G' : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + C A * X 0 + C B - X 1 ^ 2
  obtain ⟨L', hL', hseed'⟩ := transport_seeded_lines hinj hline G G'
    (fun p hp => hφ p (hD p hp)) L₀ hseed
  have hsum : W₀.card + D.card = W.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have hsize₀ : M ≤ (W₀.image ψ).card := by
    rw [Finset.card_image_of_injOn hinj]
    have hbound := (le_max_left (M + 4) N).trans hsize
    omega
  have hbound := hM (W₀.image ψ) hsize₀ hcap A B L' hseed'
  have himage : ((W₀.image ψ).card : ℝ) ≤ W.card := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_le_card hsub) :
      (W₀.image ψ).card ≤ W.card)
  have h4 : (4 : ℝ) ≤ ε / 2 * W.card := by
    have hn : (N : ℝ) ≤ W.card := by exact_mod_cast (le_max_right (M + 4) N).trans hsize
    nlinarith [(div_le_iff₀ hε).mp (hN.trans hn)]
  calc
    (L.card : ℝ) ≤ (D.card : ℝ) * W.card + L₀.card := by exact_mod_cast hcost
    _ ≤ 4 * (W.card : ℝ) + ε / 2 * (W.card : ℝ)^2 := by
      apply add_le_add
      · gcongr
        exact_mod_cast hc
      · rw [hL']
        exact hbound.trans (by gcongr)
    _ ≤ ε * (W.card : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ W.card by positivity)]

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2.H2 := by
  classical
  intro localize charts shortSparse d η hη
  let ε : ℝ := η / (2 * ((d : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := localize d ε hε
  obtain ⟨N₂, hN₂⟩ := cubic_sparse charts shortSparse ε hε
  refine ⟨1, zero_lt_one, max 1 (max N₁ N₂), ?_⟩
  intro W hN hW F hF hdegree B hdense hB
  have hpos : 0 < W.card := le_trans (le_max_left ..) hN
  have hN₁W : N₁ ≤ W.card := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hN
  have hN₂W : N₂ ≤ W.card := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hN
  obtain ⟨C, part, exceptional, hC, hExc, hcover, hpart⟩ :=
    hN₁ W hN₁W hW F hF hdegree B (fun L hL => ⟨(hB L hL).1, (hB L hL).2.symm⟩)
  have hpartbound : ∀ G ∈ C, ((part G).card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 := by
    intro G hG
    obtain ⟨hdeg, hirr, hp⟩ := hpart G hG
    exact hN₂ W hN₂W hW G hdeg hirr (part G) hp
  have hcard : B.card ≤ exceptional.card + ∑ G ∈ C, (part G).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcardR : (B.card : ℝ) ≤ exceptional.card + ∑ G ∈ C, ((part G).card : ℝ) := by
    exact_mod_cast hcard
  have hCR : (C.card : ℝ) ≤ d := by exact_mod_cast hC
  have hsmall : (B.card : ℝ) ≤ η / 2 * (W.card : ℝ) ^ 2 := by
    calc
      _ ≤ exceptional.card + ∑ G ∈ C, ((part G).card : ℝ) := hcardR
      _ ≤ ε * (W.card : ℝ) ^ 2 + ∑ _G ∈ C, ε * (W.card : ℝ) ^ 2 :=
        add_le_add hExc (Finset.sum_le_sum hpartbound)
      _ ≤ ε * (W.card : ℝ) ^ 2 + (d : ℝ) * (ε * (W.card : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hCR
          (show 0 ≤ ε * (W.card : ℝ) ^ 2 by positivity)) _
      _ = _ := by
        dsimp [ε]
        field_simp
        ring
  have hn : 0 < (W.card : ℝ) := by exact_mod_cast hpos
  have hstrict : η / 2 * (W.card : ℝ) ^ 2 < η * (W.card : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hn)
  exact False.elim ((hsmall.trans_lt hstrict).not_ge hdense)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R2_H2_R1
