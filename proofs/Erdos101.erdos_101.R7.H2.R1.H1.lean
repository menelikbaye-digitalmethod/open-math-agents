import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R1
-- Credit: @futurum-dev
-- The affine transport lemmas (coords_eq, collinear_image_affineMap, nonCollinearFor_image_affineEquiv, map_line_affineEquiv,
-- mem_map_affineEquiv_iff, map_affineEquiv_injective, linesWithPointsFor_map_affineEquiv) are copied from @Dolcruz's
-- reduction Erdos101.erdos_101.R5.H2.R2 (pull request 48005); four_lines_finite is from the merged reduction
-- Erdos101.erdos_101.R5.

/-! Apply the linear map (x, y) -> ((m2 - m1) (y - m0 x), (m2 - m0) (y - m1 x)). It is injective, so it is a linear
equivalence of the plane: it keeps the number of points, the absence of five collinear points, and sends four-point
lines to four-point lines injectively. Lines of slope m0, m1, m2, m3 become the lines x = const, y = const,
y - x = const and y - lam x = const with lam = (m2 - m0)(m3 - m1) / ((m2 - m1)(m3 - m0)), and the constants are
rescaled by a nonzero factor, so the families of rich fibres keep their sizes. -/

namespace OMA101Norm

open EuclideanGeometry
open scoped Classical

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma collinear_image_affineMap (f : ℝ² →ᵃ[ℝ] ℝ²) {s : Set ℝ²}
    (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p0, v, hv⟩ := hs
  refine ⟨f p0, f.linear v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := hv x hx
  refine ⟨r, ?_⟩
  rw [AffineMap.map_vadd, LinearMap.map_smul]

lemma nonCollinearFor_image_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²}
    (h : NonCollinearFor 5 s) : NonCollinearFor 5 (e '' s) := by
  intro t ht hfin hcard hcol
  let t' : Set ℝ² := e.symm '' t
  have ht'_sub : t' ⊆ s := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := ht hy
    simpa using hz
  have ht'_fin : t'.Finite := hfin.image _
  have ht'_card : t'.ncard = 5 := by
    rw [Set.ncard_image_of_injective t e.symm.injective, hcard]
  have ht'_col : Collinear ℝ t' := collinear_image_affineMap e.symm.toAffineMap hcol
  exact h t' ht'_sub ht'_fin ht'_card ht'_col

lemma map_line_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    line[ℝ, a, b].map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

lemma mem_map_affineEquiv_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toAffineMap ↔ p ∈ L := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact e.injective hqp ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

lemma map_affineEquiv_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext p
  rw [← mem_map_affineEquiv_iff e L1 p, ← mem_map_affineEquiv_iff e L2 p, h]

lemma linesWithPointsFor_map_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {V : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor 4 ((V.image e : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hne, rfl⟩, hcard⟩ := hL
  refine ⟨⟨e a, by simpa using Finset.mem_image_of_mem e ha,
      e b, by simpa using Finset.mem_image_of_mem e hb,
      e.injective.ne hne, (map_line_affineEquiv e a b).symm⟩, ?_⟩
  have hset : ((line[ℝ, a, b].map e.toAffineMap : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩
      ((V.image e : Finset ℝ²) : Set ℝ²) =
      e '' (((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (V : Set ℝ²)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hxL, rfl⟩, hyV⟩
      rw [Finset.coe_image] at hyV
      obtain ⟨z, hzV, hzx⟩ := hyV
      have hxz : z = x := e.injective hzx
      exact ⟨x, ⟨hxL, hxz ▸ hzV⟩, rfl⟩
    · rintro ⟨x, ⟨hxL, hxV⟩, rfl⟩
      refine ⟨⟨x, hxL, rfl⟩, ?_⟩
      rw [Finset.coe_image]
      exact ⟨x, hxV, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective, hcard]

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma exists_nmap (m0 m1 a b : ℝ) : ∃ f : ℝ² →ₗ[ℝ] ℝ²,
    (∀ p, f p 0 = a * (p 1 - m0 * p 0)) ∧ (∀ p, f p 1 = b * (p 1 - m1 * p 0)) :=
  ⟨{ toFun := fun p => WithLp.toLp 2 ![a * (p 1 - m0 * p 0), b * (p 1 - m1 * p 0)]
     map_add' := fun x y => by
       apply coords_eq <;> simp [PiLp.add_apply] <;> ring
     map_smul' := fun r x => by
       apply coords_eq <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring },
   fun p => rfl, fun p => rfl⟩

lemma exists_equiv (m0 m1 a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hm : m0 ≠ m1) : ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
    (∀ p, e p 0 = a * (p 1 - m0 * p 0)) ∧ (∀ p, e p 1 = b * (p 1 - m1 * p 0)) := by
  obtain ⟨f, hf0, hf1⟩ := exists_nmap m0 m1 a b
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : a * (p 1 - m0 * p 0) = 0 := by
      rw [← hf0, hp]
      rfl
    have h1 : b * (p 1 - m1 * p 0) = 0 := by
      rw [← hf1, hp]
      rfl
    have h0' : p 1 - m0 * p 0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
    have h1' : p 1 - m1 * p 0 = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2 : (m1 - m0) * p 0 = 0 := by linear_combination h0' - h1'
    have hp0 : p 0 = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hm.symm)
    have hp1 : p 1 = 0 := by
      rw [hp0] at h0'
      linarith
    exact coords_eq hp0 hp1
  refine ⟨(LinearEquiv.ofInjectiveEndo f hinj).toAffineEquiv, fun p => ?_, fun p => ?_⟩
  · rw [← hf0]
    rfl
  · rw [← hf1]
    rfl

lemma transport {α : Type*} [DecidableEq α] {U : Finset α} {e : α → α} (he : Function.Injective e)
    {η : ℝ} {C : Finset ℝ} (P Q : ℝ → α → Prop) [∀ c, DecidablePred (P c)]
    [∀ c, DecidablePred (Q c)] (κ : ℝ) (hκ : κ ≠ 0) (hPQ : ∀ c q, P c q → Q (κ * c) (e q))
    (hC : η * (U.card : ℝ) ≤ C.card) (h3 : ∀ c ∈ C, 3 ≤ (U.filter (P c)).card) :
    ∃ C' : Finset ℝ, η * ((U.image e).card : ℝ) ≤ C'.card ∧
      ∀ c ∈ C', 3 ≤ ((U.image e).filter (Q c)).card := by
  refine ⟨C.image (fun c => κ * c), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ he,
      Finset.card_image_of_injective _ (mul_right_injective₀ hκ)]
    exact hC
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    refine (h3 c hc).trans (Finset.card_le_card_of_injOn e ?_ he.injOn)
    intro q hq
    have hq : q ∈ U.filter (P c) := hq
    obtain ⟨hqU, hqP⟩ := Finset.mem_filter.mp hq
    show e q ∈ (U.image e).filter (Q (κ * c))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e hqU, hPQ c q hqP⟩

end OMA101Norm

open EuclideanGeometry OMA101Norm in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1.H1 := by
  intro η hη U hU m hm hfib
  have h01 : m 0 ≠ m 1 := hm.ne (by decide)
  have h02 : m 0 ≠ m 2 := hm.ne (by decide)
  have h03 : m 0 ≠ m 3 := hm.ne (by decide)
  have h12 : m 1 ≠ m 2 := hm.ne (by decide)
  have h13 : m 1 ≠ m 3 := hm.ne (by decide)
  have h23 : m 2 ≠ m 3 := hm.ne (by decide)
  have ha : m 2 - m 1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hb : m 2 - m 0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have h30 : m 3 - m 0 ≠ 0 := sub_ne_zero.mpr h03.symm
  have h31 : m 3 - m 1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have h10 : m 1 - m 0 ≠ 0 := sub_ne_zero.mpr h01.symm
  obtain ⟨e, he0, he1⟩ := exists_equiv (m 0) (m 1) (m 2 - m 1) (m 2 - m 0) ha hb h01
  refine ⟨U.image e, ((m 2 - m 0) * (m 3 - m 1)) / ((m 2 - m 1) * (m 3 - m 0)),
    Finset.card_image_of_injective _ e.injective, ?_,
    div_ne_zero (mul_ne_zero hb h31) (mul_ne_zero ha h30), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact nonCollinearFor_image_affineEquiv e hU
  · intro h
    rw [div_eq_one_iff_eq (mul_ne_zero ha h30)] at h
    have hfac : (m 2 - m 3) * (m 0 - m 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h | h
    · exact h23 (sub_eq_zero.mp h)
    · exact h01 (sub_eq_zero.mp h)
  · exact Set.ncard_le_ncard_of_injOn (fun L => L.map e.toAffineMap)
      (fun L hL => linesWithPointsFor_map_affineEquiv e hL)
      ((map_affineEquiv_injective e).injOn) (four_lines_finite _)
  · obtain ⟨C, hC, h3⟩ := hfib 0
    exact transport e.injective (fun c q => q 1 = m 0 * q 0 + c) (fun c q => q 0 = c)
      (m 2 - m 1) ha (fun c q h => by rw [he0, h]; ring) hC h3
  · obtain ⟨C, hC, h3⟩ := hfib 1
    exact transport e.injective (fun c q => q 1 = m 1 * q 0 + c) (fun c q => q 1 = c)
      (m 2 - m 0) hb (fun c q h => by rw [he1, h]; ring) hC h3
  · obtain ⟨C, hC, h3⟩ := hfib 2
    exact transport e.injective (fun c q => q 1 = m 2 * q 0 + c) (fun c q => q 1 - q 0 = c)
      (m 1 - m 0) h10 (fun c q h => by rw [he1, he0, h]; ring) hC h3
  · obtain ⟨C, hC, h3⟩ := hfib 3
    exact transport e.injective (fun c q => q 1 = m 3 * q 0 + c)
      (fun c q => q 1 - ((m 2 - m 0) * (m 3 - m 1)) / ((m 2 - m 1) * (m 3 - m 0)) * q 0 = c)
      ((m 2 - m 0) * (m 1 - m 0) / (m 3 - m 0)) (div_ne_zero (mul_ne_zero hb h10) h30)
      (fun c q h => by
        rw [he1, he0, h]
        field_simp
        ring) hC h3
