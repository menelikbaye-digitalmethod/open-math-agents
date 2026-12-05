import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1_H2_R1
import Mathlib

namespace OMAE101R21
open Finset EuclideanGeometry
open scoped Classical

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

private lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) :
    w ∈ line[ℝ, u, v] ↔ (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨fun ⟨r, hr⟩ => by rw [← hr, lineMap_coord, lineMap_coord]; ring, fun hD => ?_⟩
  have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by by_contra hc; push_neg at hc; exact h (r2_ext hc.1 hc.2)
  rcases hne with h0 | h1
  · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
    have hr := div_mul_cancel₀ (w 0 - u 0) hne'
    refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext (by rw [lineMap_coord]; linarith) ?_⟩
    rw [lineMap_coord]; apply mul_right_cancel₀ hne'; linear_combination (v 1 - u 1) * hr - hD
  · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hr := div_mul_cancel₀ (w 1 - u 1) hne'
    refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ (by rw [lineMap_coord]; linarith)⟩
    rw [lineMap_coord]; apply mul_right_cancel₀ hne'; linear_combination (v 0 - u 0) * hr + hD

private lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop)
    (hP : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, P u → P v → P w → u ≠ v →
      (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  obtain ⟨G, hG, hG5⟩ := exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => mem_filter.mp (hG hx)
  refine hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5]) ?_
  have hcol : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
    exact ⟨v -ᵥ u, fun x hx => by obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx; exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩⟩
  exact hcol.subset fun w hw => (mem_line_iff huv).mpr
    (hP u (hGS u hu).1 v (hGS v hv).1 w (hGS w hw).1 (hGS u hu).2 (hGS v hv).2 (hGS w hw).2 huv)

private lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter fun x => x ∈ line[ℝ, u, v]).card ≤ 4 :=
  cap5 hS _ fun x _ y _ z _ hx hy hz hxy =>
    (mem_line_iff hxy).mp (by rwa [affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy])

private lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  have h2 := h.2
  rwa [show ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) by ext x; simp [and_comm],
    Set.ncard_coe_finset] at h2

private lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, -, b, -, -, he⟩, -⟩ := hL
  rw [← he]; exact affineSpan_pair_eq_of_mem_of_mem_of_ne (he.symm ▸ hp) (he.symm ▸ hq) hpq

private lemma l4_fin (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite :=
  ((S ×ˢ S).image fun pq => line[ℝ, pq.1, pq.2]).finite_toSet.subset fun L ⟨⟨p, hp, q, hq, _, he⟩, _⟩ => by
    rw [coe_image]; exact ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, he⟩

private lemma lvl {P0 Q0 P1 Q1 K D : ℝ} (h0 : Q0 ≠ 0) (h1 : Q1 ≠ 0) (hK : K ≠ 0)
    (hid : Q0 * P1 - P0 * Q1 = K * D) : P0 / Q0 = P1 / Q1 ↔ D = 0 := by
  rw [div_eq_div_iff h0 h1]
  exact ⟨fun h => (mul_eq_zero.mp (by rw [← hid]; linarith)).resolve_left hK, fun h => by rw [h, mul_zero] at hid; linarith⟩

private lemma projid (a0 a1 b0 b1 c δ u0 u1 v0 v1 w0 w1 : ℝ) (hδ : δ = (b0 - a0) ^ 2 + (b1 - a1) ^ 2)
    (hu : (b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0) ≠ 0)
    (hv : (b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0) ≠ 0)
    (hw : (b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0) ≠ 0) :
    let d := fun x0 x1 => (b0 - a0) * (x1 - a1) - (b1 - a1) * (x0 - a0)
    let p1 := fun x0 x1 => (c - δ) * ((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1)) / d x0 x1
    let p2 := fun x0 x1 => c * ((x0 - a0) * (b0 - a0) + (x1 - a1) * (b1 - a1) - δ) / d x0 x1
    d u0 u1 * d v0 v1 * d w0 w1 * ((p1 v0 v1 - p1 u0 u1) * (p2 w0 w1 - p2 u0 u1) -
      (p2 v0 v1 - p2 u0 u1) * (p1 w0 w1 - p1 u0 u1)) =
      c * (c - δ) * δ ^ 2 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) := by
  dsimp only; field_simp; subst hδ; ring

private lemma slope_iff {x1 y1 x2 y2 X Y : ℝ} (h : x2 - x1 ≠ 0) :
    Y = (y2 - y1) / (x2 - x1) * X + (y1 - (y2 - y1) / (x2 - x1) * x1) ↔
      (x2 - x1) * (Y - y1) - (y2 - y1) * (X - x1) = 0 := by
  have key : (x2 - x1) * (Y - ((y2 - y1) / (x2 - x1) * X + (y1 - (y2 - y1) / (x2 - x1) * x1))) =
      (x2 - x1) * (Y - y1) - (y2 - y1) * (X - x1) := by field_simp; ring
  exact ⟨fun h0 => by rw [← key, ← h0, sub_self, mul_zero],
    fun h0 => sub_eq_zero.mp ((mul_eq_zero.mp (key.trans h0)).resolve_left h)⟩

set_option maxHeartbeats 1600000 in
theorem main : OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1.H1 := fun S T u v h5 hu hv huv hTS hT => by
  let L0 : ℝ² → ℝ := fun x => (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0)
  let δ : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  let c : ℝ := 2 * δ
  let L1 : ℝ² → ℝ := fun x => (c - δ) * ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1))
  let L2 : ℝ² → ℝ := fun x => c * ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1) - δ)
  let φ : ℝ² → ℝ × ℝ := fun x => (L1 x / L0 x, L2 x / L0 x)
  have hL0line : ∀ x, L0 x = 0 ↔ x ∈ line[ℝ, u, v] := fun x => (mem_line_iff huv).symm
  have hL0u : L0 u = 0 := by dsimp [L0]; ring
  have hL0v : L0 v = 0 := by dsimp [L0]; ring
  have hδ : δ ≠ 0 := fun h => huv (r2_ext (by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)])
    (by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)])).symm
  have hc0 : c ≠ 0 := mul_ne_zero two_ne_zero hδ
  have hcδ : c - δ ≠ 0 := by dsimp [c]; ring_nf; exact hδ
  have hoff : ∀ x, L0 x ≠ 0 → ∀ q, L0 q = 0 → q ≠ x := fun x hx q hq h => hx (h ▸ hq)
  have hf0 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x).1 = (φ y).1 ↔ y ∈ line[ℝ, u, x]) := fun x y hx hy => by
    rw [mem_line_iff (hoff x hx u hL0u)]
    exact lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hcδ hδ)) (by dsimp [L0, L1, δ]; ring)
  have hf1 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x).2 = (φ y).2 ↔ y ∈ line[ℝ, v, x]) := fun x y hx hy => by
    rw [mem_line_iff (hoff x hx v hL0v)]
    exact lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hc0 hδ)) (by dsimp [L0, L2, δ]; ring)
  have hK : c * (c - δ) * δ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hcδ) (pow_ne_zero 2 hδ)
  have hDφ : ∀ a b w, L0 a ≠ 0 → L0 b ≠ 0 → L0 w ≠ 0 →
      (((φ b).1 - (φ a).1) * ((φ w).2 - (φ a).2) - ((φ b).2 - (φ a).2) * ((φ w).1 - (φ a).1) = 0 ↔
        (b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0) = 0) := fun a b w ha hb hw => by
    have h := projid (u 0) (u 1) (v 0) (v 1) c δ (a 0) (a 1) (b 0) (b 1) (w 0) (w 1) rfl ha hb hw
    change L0 a * L0 b * L0 w * (((φ b).1 - (φ a).1) * ((φ w).2 - (φ a).2) -
      ((φ b).2 - (φ a).2) * ((φ w).1 - (φ a).1)) = _ at h
    exact ⟨fun h0 => by rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h.symm).resolve_left hK,
      fun h0 => by rw [h0, mul_zero] at h; exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hw)⟩
  have hinj : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → φ x = φ y → x = y := fun x y hx hy he => by
    by_contra hne
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u x) ((hf0 x y hx hy).mp (congrArg Prod.fst he)) hne
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ v x) ((hf1 x y hx hy).mp (congrArg Prod.snd he)) hne
    have e3 := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ u x)
      (show v ∈ line[ℝ, u, x] by rw [← e1, e2]; exact left_mem_affineSpan_pair ℝ v x) huv
    exact hx ((hL0line x).mpr (e3.symm ▸ right_mem_affineSpan_pair ℝ u x))
  set S' := S.filter fun x => L0 x ≠ 0
  set P := S'.image φ
  have hPm : ∀ p ∈ P, ∃ x ∈ S, L0 x ≠ 0 ∧ φ x = p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; obtain ⟨h1, h2⟩ := mem_filter.mp hx; exact ⟨x, h1, h2, rfl⟩
  have hPin : ∀ x ∈ S, L0 x ≠ 0 → φ x ∈ P := fun x hx hx0 => mem_image_of_mem φ (mem_filter.mpr ⟨hx, hx0⟩)
  have hS'inj : Set.InjOn φ (S' : Set ℝ²) := fun x hx y hy => hinj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hPcard : P.card = S'.card := card_image_of_injOn hS'inj
  have hSL : (S.filter fun x => ¬ L0 x ≠ 0).card ≤ 4 :=
    (card_le_card fun x hx => by obtain ⟨h1, h2⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨h1, (hL0line x).mp (not_not.mp h2)⟩).trans (line_cap4 h5 huv)
  have hSsplit := card_filter_add_card_filter_not (s := S) (fun x => L0 x ≠ 0)
  have hToff : ∀ x ∈ T, L0 x ≠ 0 := fun x hx h => by
    obtain ⟨hxu, hxv, -, -, hne⟩ := hT x hx; have hxl := (hL0line x).mp h
    exact hne (by rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ u v) hxl (Ne.symm hxu),
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u v) hxl (Ne.symm hxv)])
  set A := (l4_fin S).toFinset
  have hAm : ∀ M, M ∈ A ↔ M ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun _ => Set.Finite.mem_toFinset _
  set SL := S.filter fun x => x ∈ line[ℝ, u, v]
  have hthrough : ∀ q ∈ S, (A.filter fun M => q ∈ M).card ≤ S.card := fun q hq => by
    have hex : ∀ M ∈ A.filter fun M => q ∈ M, ∃ r ∈ S, r ≠ q ∧ r ∈ M := fun M hM => by
      obtain ⟨hMA, hqM⟩ := mem_filter.mp hM
      have hqf : q ∈ S.filter fun x => x ∈ M := mem_filter.mpr ⟨hq, hqM⟩
      obtain ⟨r, hr⟩ := card_pos.mp (by rw [card_erase_of_mem hqf, l4_four ((hAm M).mp hMA)]; norm_num)
      obtain ⟨hrq, hrf⟩ := mem_erase.mp hr; obtain ⟨hrS, hrM⟩ := mem_filter.mp hrf; exact ⟨r, hrS, hrq, hrM⟩
    choose! r hr using hex
    exact card_le_card_of_injOn r (fun M hM => (hr M hM).1) fun M hM M' hM' he => by
      obtain ⟨hMA, hqM⟩ := mem_filter.mp hM; obtain ⟨hMA', hqM'⟩ := mem_filter.mp hM'
      rw [← line_eq_of_two ((hAm M).mp hMA) hqM (hr M hM).2.2 (hr M hM).2.1.symm,
        ← line_eq_of_two ((hAm M').mp hMA') hqM' (hr M' hM').2.2 (hr M' hM').2.1.symm, he]
  set A1 := A.filter fun M => ∃ q ∈ SL, q ∈ M
  set A2 := A.filter fun M => ¬ ∃ q ∈ SL, q ∈ M
  have hsplit := card_filter_add_card_filter_not (s := A) (fun M => ∃ q ∈ SL, q ∈ M)
  have hA1le : A1.card ≤ 4 * S.card := by
    have h1 := (card_le_card (show A1 ⊆ SL.biUnion fun q => A.filter fun M => q ∈ M from fun M hM => by
      obtain ⟨hMA, q, hq, hqM⟩ := mem_filter.mp hM; exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hMA, hqM⟩⟩)).trans card_biUnion_le
    have h2 : ∑ q ∈ SL, (A.filter fun M => q ∈ M).card ≤ SL.card * S.card := by
      simpa using sum_le_sum fun q hq => hthrough q (mem_filter.mp hq).1
    have hSL4 : SL.card ≤ 4 := line_cap4 h5 huv
    have := Nat.mul_le_mul_right S.card hSL4; omega
  have hex2 : ∀ M ∈ A2, ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ line[ℝ, x, y] = M := fun M hM => by
    obtain ⟨⟨x, hx, y, hy, hxy, he⟩, -⟩ := (hAm M).mp (mem_filter.mp hM).1; exact ⟨x, y, hx, hy, hxy, he⟩
  choose! xM yM hxy using hex2
  have hA2off : ∀ M ∈ A2, ∀ x ∈ S, x ∈ M → L0 x ≠ 0 := fun M hM x hx hxM h =>
    (mem_filter.mp hM).2 ⟨x, mem_filter.mpr ⟨hx, (hL0line x).mp h⟩, hxM⟩
  have hxM0 : ∀ M ∈ A2, L0 (xM M) ≠ 0 := fun M hM => hA2off M hM _ (hxy M hM).1
    (by have := left_mem_affineSpan_pair ℝ (xM M) (yM M); rwa [(hxy M hM).2.2.2] at this)
  have hyM0 : ∀ M ∈ A2, L0 (yM M) ≠ 0 := fun M hM => hA2off M hM _ (hxy M hM).2.1
    (by have := right_mem_affineSpan_pair ℝ (xM M) (yM M); rwa [(hxy M hM).2.2.2] at this)
  have hx1ne : ∀ M ∈ A2, (φ (yM M)).1 - (φ (xM M)).1 ≠ 0 := fun M hM h => by
    have i1 := (hf0 _ _ (hxM0 M hM) (hyM0 M hM)).mp (sub_eq_zero.mp h).symm
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u _) i1 (hxy M hM).2.2.1
    exact (mem_filter.mp hM).2 ⟨u, mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ℝ u v⟩,
      by rw [← (hxy M hM).2.2.2, e1]; exact left_mem_affineSpan_pair ℝ u _⟩
  let ψ : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun M =>
    (((φ (yM M)).2 - (φ (xM M)).2) / ((φ (yM M)).1 - (φ (xM M)).1),
      (φ (xM M)).2 - ((φ (yM M)).2 - (φ (xM M)).2) / ((φ (yM M)).1 - (φ (xM M)).1) * (φ (xM M)).1)
  have hψmem : ∀ M ∈ A2, ∀ z, L0 z ≠ 0 → ((φ z).2 = (ψ M).1 * (φ z).1 + (ψ M).2 ↔ z ∈ M) := fun M hM z hz => by
    dsimp only [ψ]; rw [slope_iff (hx1ne M hM), hDφ _ _ _ (hxM0 M hM) (hyM0 M hM) hz, ← mem_line_iff (hxy M hM).2.2.1, (hxy M hM).2.2.2]
  have hψinj : Set.InjOn ψ (A2 : Set (AffineSubspace ℝ ℝ²)) := fun M hM M' hM' he => by
    have i1 : xM M' ∈ M := by
      rw [← hψmem M hM _ (hxM0 M' hM'), he, hψmem M' hM' _ (hxM0 M' hM')]
      have := left_mem_affineSpan_pair ℝ (xM M') (yM M'); rwa [(hxy M' hM').2.2.2] at this
    have i2 : yM M' ∈ M := by
      rw [← hψmem M hM _ (hyM0 M' hM'), he, hψmem M' hM' _ (hyM0 M' hM')]
      have := right_mem_affineSpan_pair ℝ (xM M') (yM M'); rwa [(hxy M' hM').2.2.2] at this
    rw [← (hxy M' hM').2.2.2]; exact (line_eq_of_two ((hAm M).mp (mem_filter.mp hM).1) i1 i2 (hxy M' hM').2.2.1).symm
  have hcol : ∀ x ∈ S, L0 x ≠ 0 → P.filter (fun p => p.1 = (φ x).1) ⊆ (S'.filter fun z => z ∈ line[ℝ, u, x]).image φ := fun x _ hx0 p hp => by
    obtain ⟨hpP, hpe⟩ := mem_filter.mp hp; obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP
    exact mem_image_of_mem φ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS, hz0⟩, (hf0 x z hx0 hz0).mp hpe.symm⟩)
  have hrow : ∀ x ∈ S, L0 x ≠ 0 → P.filter (fun p => p.2 = (φ x).2) ⊆ (S'.filter fun z => z ∈ line[ℝ, v, x]).image φ := fun x _ hx0 p hp => by
    obtain ⟨hpP, hpe⟩ := mem_filter.mp hp; obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP
    exact mem_image_of_mem φ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS, hz0⟩, (hf1 x z hx0 hz0).mp hpe.symm⟩)
  have hS'sub : ∀ w x : ℝ², w ∈ S → L0 w = 0 → L0 x ≠ 0 →
      S'.filter (fun z => z ∈ line[ℝ, w, x]) ⊆ (S.filter fun z => z ∈ line[ℝ, w, x]).erase w := fun w x _ hw0 _ z hz => by
    obtain ⟨hzS', hzl⟩ := mem_filter.mp hz; obtain ⟨hzS, hz0⟩ := mem_filter.mp hzS'
    exact mem_erase.mpr ⟨fun h => hz0 (h ▸ hw0), mem_filter.mpr ⟨hzS, hzl⟩⟩
  have hcap3 : ∀ w x : ℝ², w ∈ S → L0 w = 0 → L0 x ≠ 0 → (S'.filter fun z => z ∈ line[ℝ, w, x]).card ≤ 3 := fun w x hw hw0 hx0 => by
    have h1 := card_le_card (hS'sub w x hw hw0 hx0)
    rw [card_erase_of_mem (mem_filter.mpr ⟨hw, left_mem_affineSpan_pair ℝ w x⟩)] at h1
    change _ ≤ (S.filter fun z => z ∈ line[ℝ, w, x]).card - 1 at h1
    have h2 := line_cap4 h5 (hoff x hx0 w hw0); omega
  refine ⟨P, T.image φ, A2.image ψ, hPcard ▸ card_filter_le _ _, by change S'.card + _ = S.card at hSsplit; omega,
    fun p hp => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; exact hPin x (hTS hx) (hToff x hx),
    by rw [card_image_of_injOn fun x hx y hy => hinj x y (hToff x hx) (hToff y hy)]; omega,
    by have hAcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card := Set.ncard_eq_toFinset_card _ (l4_fin S)
       rw [hAcard, card_image_of_injOn hψinj]; change A1.card + A2.card = A.card at hsplit; omega,
    fun a => ?_, fun b => ?_, fun l => ?_, fun l hl => ?_, fun p hp => ?_⟩
  · rcases (P.filter fun p => p.1 = a).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    · obtain ⟨hpP, hpa⟩ := mem_filter.mp hp; obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hpP
      exact hpa ▸ (card_le_card (hcol x hxS hx0)).trans (card_image_le.trans (hcap3 u x hu hL0u hx0))
  · rcases (P.filter fun p => p.2 = b).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    · obtain ⟨hpP, hpb⟩ := mem_filter.mp hp; obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hpP
      exact hpb ▸ (card_le_card (hrow x hxS hx0)).trans (card_image_le.trans (hcap3 v x hv hL0v hx0))
  · refine (card_le_card (show P.filter (fun p => p.2 = l.1 * p.1 + l.2) ⊆ (S'.filter fun z => (φ z).2 = l.1 * (φ z).1 + l.2).image φ from
      fun p hp => by obtain ⟨hpP, hpl⟩ := mem_filter.mp hp; obtain ⟨z, hzS, hz0, rfl⟩ := hPm p hpP; exact mem_image_of_mem φ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS, hz0⟩, hpl⟩))).trans
      (card_image_le.trans (cap5 (h5.subset (coe_subset.mpr (filter_subset _ _))) _ fun a ha b hb w hw hal hbl hwl _ =>
        (hDφ a b w (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hw).2).mp (by rw [hal, hbl, hwl]; ring)))
  · obtain ⟨M, hM, rfl⟩ := mem_image.mp hl
    rw [show P.filter (fun p => p.2 = (ψ M).1 * p.1 + (ψ M).2) = (S.filter fun x => x ∈ M).image φ by
      ext p; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hp, hpl⟩; obtain ⟨x, hxS, hx0, rfl⟩ := hPm p hp; exact ⟨x, ⟨hxS, (hψmem M hM x hx0).mp hpl⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, hxM⟩, rfl⟩; exact ⟨hPin x hxS (hA2off M hM x hxS hxM), (hψmem M hM x (hA2off M hM x hxS hxM)).mpr hxM⟩,
      card_image_of_injOn fun x hx y hy => hinj x y (hA2off M hM x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
        (hA2off M hM y (mem_filter.mp hy).1 (mem_filter.mp hy).2), l4_four ((hAm M).mp (mem_filter.mp hM).1)]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp; obtain ⟨hxu, hxv, hlu, hlv, -⟩ := hT x hx; have hx0 := hToff x hx
    have hexact : ∀ w ∈ S, L0 w = 0 → line[ℝ, w, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        ((S'.filter fun z => z ∈ line[ℝ, w, x]).image φ).card = 3 := fun w hw hw0 hl4 => by
      rw [card_image_of_injOn fun a ha b hb => hS'inj (mem_filter.mp ha).1 (mem_filter.mp hb).1]
      have heq : S'.filter (fun z => z ∈ line[ℝ, w, x]) = (S.filter fun z => z ∈ line[ℝ, w, x]).erase w :=
        Subset.antisymm (hS'sub w x hw hw0 hx0) fun z hz => by
          obtain ⟨hzw, hz⟩ := mem_erase.mp hz; obtain ⟨hzS, hzl⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hzS, fun hz0 => hx0 ((hL0line x).mpr ?_)⟩, hzl⟩
          rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne ((hL0line w).mp hw0) ((hL0line z).mp hz0) (Ne.symm hzw),
            affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ w x) hzl (Ne.symm hzw)]
          exact right_mem_affineSpan_pair ℝ w x
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hw, left_mem_affineSpan_pair ℝ w x⟩), l4_four hl4]
    refine ⟨?_, ?_⟩
    · rw [Subset.antisymm (hcol x (hTS hx) hx0) fun q hq => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hq; obtain ⟨hzS', hzl⟩ := mem_filter.mp hz; obtain ⟨hzS, hz0⟩ := mem_filter.mp hzS'
        exact mem_filter.mpr ⟨hPin z hzS hz0, ((hf0 x z hx0 hz0).mpr hzl).symm⟩]
      exact hexact u hu hL0u hlu
    · rw [Subset.antisymm (hrow x (hTS hx) hx0) fun q hq => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hq; obtain ⟨hzS', hzl⟩ := mem_filter.mp hz; obtain ⟨hzS, hz0⟩ := mem_filter.mp hzS'
        exact mem_filter.mpr ⟨hPin z hzS hz0, ((hf1 x z hx0 hz0).mpr hzl).symm⟩]
      exact hexact v hv hL0v hlv

end OMAE101R21

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1.H1 := OMAE101R21.main
