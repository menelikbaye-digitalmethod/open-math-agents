import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R2
import Mathlib
namespace OMAProof77622H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)

lemma ncard_eq_filter (L : AffineSubspace ℝ ℝ²) (X : Finset ℝ²) :
    ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = (X.filter (fun p => p ∈ L)).card := by
  have e : ((L : Set ℝ²) ∩ (X : Set ℝ²)) = ((X.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [e, Set.ncard_coe_finset]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma l4_fin (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])))
  intro L hL
  obtain ⟨p, hp, q, hq, -, he⟩ := l4_det hL
  rw [Finset.coe_image]
  exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩), he⟩


lemma lvl {P0 Q0 P1 Q1 K D : ℝ} (h0 : Q0 ≠ 0) (h1 : Q1 ≠ 0) (hK : K ≠ 0)
    (hid : Q0 * P1 - P0 * Q1 = K * D) : P0 / Q0 = P1 / Q1 ↔ D = 0 := by
  rw [div_eq_div_iff h0 h1]
  constructor
  · intro h
    have : K * D = 0 := by rw [← hid]; linarith
    exact (mul_eq_zero.mp this).resolve_left hK
  · intro h
    have : Q0 * P1 - P0 * Q1 = 0 := by rw [hid, h, mul_zero]
    linarith

lemma ncf_image {Y : Finset ℝ²} (hY : NonCollinearFor 5 (Y : Set ℝ²)) (φ : ℝ² → ℝ²)
    (hinj : ∀ x ∈ Y, ∀ y ∈ Y, φ x = φ y → x = y)
    (hcorr : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → φ z ∈ line[ℝ, φ x, φ y] → z ∈ line[ℝ, x, y]) :
    NonCollinearFor 5 ((Y.image φ : Finset ℝ²) : Set ℝ²) := by
  intro G hGT hGfin hG5 hGcol
  set Y' := Y.filter (fun s => φ s ∈ G) with hY'
  have hYf : (Y.image φ).filter (fun x => x ∈ G) = Y'.image φ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, hY']
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hz⟩
  have hcard : Y'.card = 5 := by
    have e1 : ((Y.image φ).filter (fun x => x ∈ G)).card = 5 := by
      rw [← hG5, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Finset.mem_coe]
      exact ⟨fun h => h.2, fun h => ⟨hGT h, h⟩⟩
    rw [hYf, Finset.card_image_of_injOn] at e1
    · exact e1
    · intro x hx y hy h
      exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < Y'.card by omega)
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  apply hY (Y' : Set ℝ²) (fun x hx => (Finset.mem_filter.mp hx).1) (Finset.finite_toSet _)
    (by rw [Set.ncard_coe_finset, hcard])
  apply (line_collinear u v).subset
  intro w hw
  have hw' := Finset.mem_filter.mp hw
  have hφuv : φ u ≠ φ v := fun h => huv (hinj u hu'.1 v hv'.1 h)
  exact hcorr u hu'.1 v hv'.1 w hw'.1 huv (hGcol.mem_affineSpan_of_mem_of_ne hu'.2 hv'.2 hw'.2 hφuv)

lemma projid (a0 a1 b0 b1 c δ u0 u1 v0 v1 w0 w1 : ℝ) (hδ : δ = (b0-a0)^2+(b1-a1)^2)
    (hu : ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)) ≠ 0) (hv : ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0)) ≠ 0) (hw : ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0)) ≠ 0) :
    ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)) * ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0)) * ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0)) * (((((c - δ) * ((v0 - a0) * (b0 - a0) + (v1 - a1) * (b1 - a1))) / ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0))) - (((c - δ) * ((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1))) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) * (((c * (((w0 - a0) * (b0 - a0) + (w1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0))) - ((c * (((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) - (((c * (((v0 - a0) * (b0 - a0) + (v1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (v1 - a1) - (b1 - a1) * (v0 - a0))) - ((c * (((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1)) - δ)) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0)))) * ((((c - δ) * ((w0 - a0) * (b0 - a0) + (w1 - a1) * (b1 - a1))) / ((b0 - a0) * (w1 - a1) - (b1 - a1) * (w0 - a0))) - (((c - δ) * ((u0 - a0) * (b0 - a0) + (u1 - a1) * (b1 - a1))) / ((b0 - a0) * (u1 - a1) - (b1 - a1) * (u0 - a0))))) = c * (c - δ) * δ ^ 2 * ((v0 - u0) * (w1 - u1) - (v1 - u1) * (w0 - u0)) := by
  field_simp
  subst hδ
  ring

set_option maxHeartbeats 1600000 in
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R2.H1 := by
  intro G B hGB h5 hgen A hA L hL s hs
  beta_reduce at hgen ⊢
  have hLG := hA L hL
  set GLs := G.filter (fun x => x ∈ L) with hGL
  have hGL4 : GLs.card = 4 := l4_four hLG
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < GLs.card by rw [hGL4]; norm_num)
  have hq1' := Finset.mem_filter.mp hq1
  have hq2' := Finset.mem_filter.mp hq2
  have hq3' := Finset.mem_filter.mp hq3
  have hLeq : line[ℝ, q1, q2] = L := line_eq_of_two hLG hq1'.2 hq2'.2 h12
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ² → ℝ, ∀ x, L0 x =
      (q2 0 - q1 0) * (x 1 - q1 1) - (q2 1 - q1 1) * (x 0 - q1 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (q2 0 - q1 0) ^ 2 + (q2 1 - q1 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (q3 0 - q1 0) * (q2 0 - q1 0) + (q3 1 - q1 1) * (q2 1 - q1 1) :=
    ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ² → ℝ, ∀ x, L1 x =
      (c - δ) * ((x 0 - q1 0) * (q2 0 - q1 0) + (x 1 - q1 1) * (q2 1 - q1 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ² → ℝ, ∀ x, L2 x =
      c * ((x 0 - q1 0) * (q2 0 - q1 0) + (x 1 - q1 1) * (q2 1 - q1 1) - δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ² → ℝ², ∀ x, φ x = WithLp.toLp 2 ![L1 x / L0 x, L2 x / L0 x] :=
    ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ x, (φ x) 0 = L1 x / L0 x := fun x => by rw [hφ]; simp
  have hφ1 : ∀ x, (φ x) 1 = L2 x / L0 x := fun x => by rw [hφ]; simp
  have hL0line : ∀ x, L0 x = 0 ↔ x ∈ L := by
    intro x
    rw [← hLeq, mem_line_iff h12, hL0]
  have hL0q1 : L0 q1 = 0 := (hL0line q1).mpr hq1'.2
  have hL0q2 : L0 q2 = 0 := (hL0line q2).mpr hq2'.2
  have hL0q3 : L0 q3 = 0 := (hL0line q3).mpr hq3'.2
  have hq3e : (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) = 0 := by
    rw [← hL0]; exact hL0q3
  -- nondegeneracy
  have hsq : ∀ u v : ℝ², (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 → u = v := by
    intro u v h
    have h0 : u 0 - v 0 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    have h1 : u 1 - v 1 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    exact r2_ext (by linarith) (by linarith)
  have hδ : δ ≠ 0 := by
    intro h
    apply h12
    exact (hsq q2 q1 (by rw [← hδdef]; exact h)).symm
  have hc0 : c ≠ 0 := by
    intro h
    have e : c ^ 2 + ((q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)) ^ 2 =
        δ * ((q3 0 - q1 0) ^ 2 + (q3 1 - q1 1) ^ 2) := by rw [hc, hδdef]; ring
    rw [h, hq3e] at e
    have e2 : (q3 0 - q1 0) ^ 2 + (q3 1 - q1 1) ^ 2 = 0 := by
      have : δ * ((q3 0 - q1 0) ^ 2 + (q3 1 - q1 1) ^ 2) = 0 := by rw [← e]; ring
      exact (mul_eq_zero.mp this).resolve_left hδ
    exact h13 (hsq q3 q1 e2).symm
  have hcδ : c - δ ≠ 0 := by
    intro h
    have e : (c - δ) ^ 2 + ((q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)) ^ 2 =
        δ * ((q3 0 - q2 0) ^ 2 + (q3 1 - q2 1) ^ 2) := by rw [hc, hδdef]; ring
    rw [h, hq3e] at e
    have e2 : (q3 0 - q2 0) ^ 2 + (q3 1 - q2 1) ^ 2 = 0 := by
      have : δ * ((q3 0 - q2 0) ^ 2 + (q3 1 - q2 1) ^ 2) = 0 := by rw [← e]; ring
      exact (mul_eq_zero.mp this).resolve_left hδ
    exact h23 (hsq q3 q2 e2).symm
  have hoff : ∀ x, L0 x ≠ 0 → ∀ q, L0 q = 0 → q ≠ x := by
    intro x hx q hq h; rw [h] at hq; exact hx hq
  -- level sets
  have hf0 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x) 0 = (φ y) 0 ↔ y ∈ line[ℝ, q1, x]) := by
    intro x y hx hy
    rw [hφ0, hφ0, mem_line_iff (hoff x hx q1 hL0q1)]
    refine lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hcδ hδ)) ?_
    simp only [hL0, hL1]; rw [hδdef]; ring
  have hf1 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → ((φ x) 1 = (φ y) 1 ↔ y ∈ line[ℝ, q2, x]) := by
    intro x y hx hy
    rw [hφ1, hφ1, mem_line_iff (hoff x hx q2 hL0q2)]
    refine lvl hx hy (neg_ne_zero.mpr (mul_ne_zero hc0 hδ)) ?_
    simp only [hL0, hL2]; rw [hδdef]; ring
  have hf2 : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 →
      ((φ x) 0 - (φ x) 1 = (φ y) 0 - (φ y) 1 ↔ y ∈ line[ℝ, q3, x]) := by
    intro x y hx hy
    rw [hφ0, hφ0, hφ1, hφ1, ← sub_div, ← sub_div, mem_line_iff (hoff x hx q3 hL0q3)]
    refine lvl hx hy (mul_ne_zero hδ hδ) ?_
    simp only [hL0, hL1, hL2]; rw [hc, hδdef]
    linear_combination (-((q2 0 - q1 0) ^ 2 + (q2 1 - q1 1) ^ 2)) *
      ((y 0 - x 0) * (q2 0 - q1 0) + (y 1 - x 1) * (q2 1 - q1 1)) * hq3e
  have hid : ∀ u v w, L0 u ≠ 0 → L0 v ≠ 0 → L0 w ≠ 0 →
      L0 u * L0 v * L0 w * ((φ v 0 - φ u 0) * (φ w 1 - φ u 1) - (φ v 1 - φ u 1) * (φ w 0 - φ u 0)) =
        c * (c - δ) * δ ^ 2 * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) := by
    intro u v w hu hv hw
    have hu' := hu; have hv' := hv; have hw' := hw
    rw [hL0] at hu' hv' hw'
    have := projid (q1 0) (q1 1) (q2 0) (q2 1) c δ (u 0) (u 1) (v 0) (v 1) (w 0) (w 1) hδdef hu' hv' hw'
    simp only [hφ0, hφ1, hL0, hL1, hL2]
    exact this
  have hK : c * (c - δ) * δ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hcδ) (pow_ne_zero 2 hδ)
  have hinj : ∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → φ x = φ y → x = y := by
    intro x y hx hy he
    by_contra hne
    have i1 : y ∈ line[ℝ, q1, x] := (hf0 x y hx hy).mp (by rw [he])
    have i2 : y ∈ line[ℝ, q2, x] := (hf1 x y hx hy).mp (by rw [he])
    have e1 : line[ℝ, x, y] = line[ℝ, q1, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ q1 x) i1 hne
    have e2 : line[ℝ, x, y] = line[ℝ, q2, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ q2 x) i2 hne
    have i3 : q2 ∈ line[ℝ, q1, x] := by rw [← e1, e2]; exact left_mem_affineSpan_pair ℝ q2 x
    have e3 : line[ℝ, q1, q2] = line[ℝ, q1, x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ q1 x) i3 h12
    apply hx
    rw [hL0line, ← hLeq, e3]
    exact right_mem_affineSpan_pair ℝ q1 x
  have hline : ∀ x y z, L0 x ≠ 0 → L0 y ≠ 0 → L0 z ≠ 0 → x ≠ y →
      (φ z ∈ line[ℝ, φ x, φ y] ↔ z ∈ line[ℝ, x, y]) := by
    intro x y z hx hy hz hxy
    have hφxy : φ x ≠ φ y := fun h => hxy (hinj x y hx hy h)
    rw [mem_line_iff hφxy, mem_line_iff hxy]
    have h := hid x y z hx hy hz
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hK
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hx hy) hz)
  -- anchors avoid L
  have hBoff : ∀ b ∈ B, L0 b ≠ 0 := by
    intro b hb h
    have hbL : b ∈ L := (hL0line b).mp h
    have hbG : b ∉ G := fun h' => Finset.disjoint_left.mp hGB h' hb
    have hsub : insert b GLs ⊆ (G ∪ B).filter (fun x => x ∈ line[ℝ, q1, q2]) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hb, by rw [hLeq]; exact hbL⟩
      · have := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ this.1, by rw [hLeq]; exact this.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h' => hbG (Finset.mem_filter.mp h').1), hGL4] at h1
    have h2 := line_cap4 h5 h12
    omega
  -- the new sets
  set G' := G.filter (fun x => L0 x ≠ 0) with hG'
  set V := G'.image φ with hV
  set Q := B.image φ with hQ
  have hG'm : ∀ x, x ∈ G' ↔ x ∈ G ∧ L0 x ≠ 0 := fun x => Finset.mem_filter
  have hVm : ∀ z ∈ V, ∃ x, x ∈ G ∧ L0 x ≠ 0 ∧ φ x = z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, ((hG'm x).mp hx).1, ((hG'm x).mp hx).2, rfl⟩
  have hVin : ∀ x, x ∈ G → L0 x ≠ 0 → φ x ∈ V :=
    fun x hx hx0 => Finset.mem_image_of_mem φ ((hG'm x).mpr ⟨hx, hx0⟩)
  -- lines of A meeting L at a point of GLs
  have hMeet : ∀ M ∈ A, M ≠ L → ∀ q, q ∈ M → q ∈ L → ∀ x, x ∈ M → x ∈ L → x = q := by
    intro M hM hML q hqM hqL x hxM hxL
    by_contra hxq
    apply hML
    rw [← line_eq_of_two (hA M hM) hqM hxM (Ne.symm hxq), line_eq_of_two hLG hqL hxL (Ne.symm hxq)]
  refine ⟨V, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  · exact Finset.card_image_le
  · rw [Finset.disjoint_left]
    intro z hzV hzQ
    obtain ⟨x, hxG, hx0, rfl⟩ := hVm _ hzV
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hzQ
    have := hinj b x (hBoff b hb) hx0 hbe
    subst this
    exact Finset.disjoint_left.mp hGB hxG hb
  · have hU : V ∪ Q = (G' ∪ B).image φ := by rw [Finset.image_union]
    rw [hU]
    have hY0 : ∀ x ∈ G' ∪ B, L0 x ≠ 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ((hG'm x).mp h).2
      · exact hBoff x h
    apply ncf_image (h5.subset ?_) φ
    · intro x hx y hy h
      exact hinj x y (hY0 x hx) (hY0 y hy) h
    · intro x hx y hy z hz hxy h
      exact (hline x y z (hY0 x hx) (hY0 y hy) (hY0 z hz) hxy).mp h
    · intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx ⊢
      rcases hx with h | h
      · exact Or.inl ((hG'm x).mp h).1
      · exact Or.inr h
  · intro z hz
    obtain ⟨x, hxG, hx0, rfl⟩ := hVm z hz
    obtain ⟨a, ha, b, hb, e, he, f, hf, hab, hef, hne, hxab, hxef⟩ := hgen x hxG
    have ha0 := hBoff a ha
    have hb0 := hBoff b hb
    have he0 := hBoff e he
    have hf0' := hBoff f hf
    refine ⟨φ a, Finset.mem_image_of_mem φ ha, φ b, Finset.mem_image_of_mem φ hb,
      φ e, Finset.mem_image_of_mem φ he, φ f, Finset.mem_image_of_mem φ hf,
      fun h => hab (hinj a b ha0 hb0 h), fun h => hef (hinj e f he0 hf0' h), ?_,
      (hline a b x ha0 hb0 hx0 hab).mpr hxab, (hline e f x he0 hf0' hx0 hef).mpr hxef⟩
    intro heq
    apply hne
    have i1 : e ∈ line[ℝ, a, b] := (hline a b e ha0 hb0 he0 hab).mp
      (by rw [heq]; exact left_mem_affineSpan_pair ℝ _ _)
    have i2 : f ∈ line[ℝ, a, b] := (hline a b f ha0 hb0 hf0' hab).mp
      (by rw [heq]; exact right_mem_affineSpan_pair ℝ _ _)
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne i1 i2 hef).symm
  · -- counting lines
    have hthrough : ∀ q ∈ G, (A.filter (fun M => q ∈ M)).card ≤ G.card := by
      intro q hq
      have hex : ∀ M ∈ A.filter (fun M => q ∈ M), ∃ r, r ∈ G ∧ r ≠ q ∧ r ∈ M := by
        intro M hM
        have hM' := Finset.mem_filter.mp hM
        have h4 := l4_four (hA M hM'.1)
        have hqf : q ∈ G.filter (fun x => x ∈ M) := Finset.mem_filter.mpr ⟨hq, hM'.2⟩
        have : 0 < ((G.filter (fun x => x ∈ M)).erase q).card := by
          rw [Finset.card_erase_of_mem hqf, h4]; norm_num
        obtain ⟨r, hr⟩ := Finset.card_pos.mp this
        have hr' := Finset.mem_erase.mp hr
        exact ⟨r, (Finset.mem_filter.mp hr'.2).1, hr'.1, (Finset.mem_filter.mp hr'.2).2⟩
      choose! r hr using hex
      apply Finset.card_le_card_of_injOn r
      · intro M hM; exact (hr M hM).1
      · intro M hM M' hM' he
        have hM1 := Finset.mem_filter.mp hM
        have hM2 := Finset.mem_filter.mp hM'
        have e1 := line_eq_of_two (hA M hM1.1) hM1.2 (hr M hM).2.2 (hr M hM).2.1.symm
        have e2 := line_eq_of_two (hA M' hM2.1) hM2.2 (hr M' hM').2.2 (hr M' hM').2.1.symm
        rw [← e1, ← e2, he]
    set A1 := A.filter (fun M => ∃ q ∈ GLs, q ∈ M) with hA1
    set A2 := A.filter (fun M => ¬ ∃ q ∈ GLs, q ∈ M) with hA2
    have hsplit : A1.card + A2.card = A.card := Finset.card_filter_add_card_filter_not _
    have hA1le : A1.card ≤ 4 * G.card := by
      have hsub : A1 ⊆ GLs.biUnion (fun q => A.filter (fun M => q ∈ M)) := by
        intro M hM
        obtain ⟨hMA, q, hq, hqM⟩ := Finset.mem_filter.mp hM
        exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hMA, hqM⟩⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∑ q ∈ GLs, (A.filter (fun M => q ∈ M)).card ≤ ∑ _q ∈ GLs, G.card :=
        Finset.sum_le_sum (fun q hq => hthrough q (Finset.mem_filter.mp hq).1)
      rw [Finset.sum_const, smul_eq_mul, hGL4] at h2
      omega
    have hex2 : ∀ M ∈ A2, ∃ u v, u ∈ G ∧ v ∈ G ∧ u ≠ v ∧ line[ℝ, u, v] = M := by
      intro M hM
      obtain ⟨u, hu, v, hv, huv, he⟩ := l4_det (hA M (Finset.mem_filter.mp hM).1)
      exact ⟨u, v, hu, hv, huv, he⟩
    choose! u v huv using hex2
    have hA2off : ∀ M ∈ A2, ∀ x, x ∈ G → x ∈ M → L0 x ≠ 0 := by
      intro M hM x hx hxM h
      exact (Finset.mem_filter.mp hM).2 ⟨x, Finset.mem_filter.mpr ⟨hx, (hL0line x).mp h⟩, hxM⟩
    have hu0 : ∀ M ∈ A2, L0 (u M) ≠ 0 := fun M hM =>
      hA2off M hM _ (huv M hM).1 (by have := left_mem_affineSpan_pair ℝ (u M) (v M); rwa [(huv M hM).2.2.2] at this)
    have hv0 : ∀ M ∈ A2, L0 (v M) ≠ 0 := fun M hM =>
      hA2off M hM _ (huv M hM).2.1 (by have := right_mem_affineSpan_pair ℝ (u M) (v M); rwa [(huv M hM).2.2.2] at this)
    set ψ : AffineSubspace ℝ ℝ² → AffineSubspace ℝ ℝ² := fun M => line[ℝ, φ (u M), φ (v M)] with hψ
    have hψmem : ∀ M ∈ A2, ∀ x, L0 x ≠ 0 → (φ x ∈ ψ M ↔ x ∈ M) := by
      intro M hM x hx
      rw [hψ]
      dsimp only
      rw [hline _ _ x (hu0 M hM) (hv0 M hM) hx (huv M hM).2.2.1, (huv M hM).2.2.2]
    have hψ4 : ∀ M ∈ A2, ψ M ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      intro M hM
      have hφuv : φ (u M) ≠ φ (v M) := fun h =>
        (huv M hM).2.2.1 (hinj _ _ (hu0 M hM) (hv0 M hM) h)
      refine ⟨⟨φ (u M), hVin _ (huv M hM).1 (hu0 M hM), φ (v M), hVin _ (huv M hM).2.1 (hv0 M hM),
        hφuv, rfl⟩, ?_⟩
      rw [ncard_eq_filter]
      have heq : V.filter (fun z => z ∈ ψ M) = (G.filter (fun x => x ∈ M)).image φ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hz, hzM⟩
          obtain ⟨x, hxG, hx0, rfl⟩ := hVm z hz
          exact ⟨x, ⟨hxG, (hψmem M hM x hx0).mp hzM⟩, rfl⟩
        · rintro ⟨x, ⟨hxG, hxM⟩, rfl⟩
          have hx0 := hA2off M hM x hxG hxM
          exact ⟨hVin x hxG hx0, (hψmem M hM x hx0).mpr hxM⟩
      rw [heq, Finset.card_image_of_injOn, l4_four (hA M (Finset.mem_filter.mp hM).1)]
      intro x hx y hy h
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      exact hinj x y (hA2off M hM x hx'.1 hx'.2) (hA2off M hM y hy'.1 hy'.2) h
    have hψinj : Set.InjOn ψ (A2 : Set (AffineSubspace ℝ ℝ²)) := by
      intro M hM M' hM' he
      have hM0 := Finset.mem_coe.mp hM
      have hM0' := Finset.mem_coe.mp hM'
      have i1 : u M' ∈ M := by
        rw [← hψmem M hM0 _ (hu0 M' hM0'), he]
        exact left_mem_affineSpan_pair ℝ _ _
      have i2 : v M' ∈ M := by
        rw [← hψmem M hM0 _ (hv0 M' hM0'), he]
        exact right_mem_affineSpan_pair ℝ _ _
      rw [← (huv M' hM0').2.2.2]
      exact (line_eq_of_two (hA M (Finset.mem_filter.mp hM0).1) i1 i2 (huv M' hM0').2.2.1).symm
    have hA2le : A2.card ≤ (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
      rw [← Finset.card_image_of_injOn hψinj, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (l4_fin V)
      intro N hN
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hN)
      exact hψ4 M hM
    omega
  · -- three directions
    have hdir : ∀ (f : ℝ² → ℝ) (qi : ℝ²), qi ∈ GLs →
        (∀ x y, L0 x ≠ 0 → L0 y ≠ 0 → (f (φ x) = f (φ y) ↔ y ∈ line[ℝ, qi, x])) →
        s - 1 ≤ (((V.image f).filter (fun t => (V.filter (fun p => f p = t)).card = 3)).card : ℝ) := by
      intro f qi hqi hfeq
      have hqi' := Finset.mem_filter.mp hqi
      set Aq := (A.filter (fun M => qi ∈ M)).erase L with hAq
      have hLf : L ∈ A.filter (fun M => qi ∈ M) := Finset.mem_filter.mpr ⟨hL, hqi'.2⟩
      have hAqcard : (Aq.card : ℝ) = ((A.filter (fun M => qi ∈ M)).card : ℝ) - 1 := by
        rw [hAq, Finset.card_erase_of_mem hLf]
        have : 1 ≤ (A.filter (fun M => qi ∈ M)).card := Finset.card_pos.mpr ⟨L, hLf⟩
        push_cast [Nat.cast_sub this]
        ring
      have hsq' := hs qi hqi'.1 hqi'.2
      have hex : ∀ M ∈ Aq, ∃ r, r ∈ G ∧ r ≠ qi ∧ r ∈ M := by
        intro M hM
        have hM' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hM)
        have h4 := l4_four (hA M hM'.1)
        have hqf : qi ∈ G.filter (fun x => x ∈ M) := Finset.mem_filter.mpr ⟨hqi'.1, hM'.2⟩
        have : 0 < ((G.filter (fun x => x ∈ M)).erase qi).card := by
          rw [Finset.card_erase_of_mem hqf, h4]; norm_num
        obtain ⟨r, hr⟩ := Finset.card_pos.mp this
        have hr' := Finset.mem_erase.mp hr
        exact ⟨r, (Finset.mem_filter.mp hr'.2).1, hr'.1, (Finset.mem_filter.mp hr'.2).2⟩
      choose! r hr using hex
      have hMinfo : ∀ M ∈ Aq, M ∈ A ∧ qi ∈ M ∧ M ≠ L := by
        intro M hM
        have h1 := Finset.mem_erase.mp hM
        exact ⟨(Finset.mem_filter.mp h1.2).1, (Finset.mem_filter.mp h1.2).2, h1.1⟩
      have hoffM : ∀ M ∈ Aq, ∀ x, x ∈ M → x ≠ qi → L0 x ≠ 0 := by
        intro M hM x hxM hxq h
        obtain ⟨hMA, hqM, hML⟩ := hMinfo M hM
        exact hxq (hMeet M hMA hML qi hqM hqi'.2 x hxM ((hL0line x).mp h))
      have hr0 : ∀ M ∈ Aq, L0 (r M) ≠ 0 := fun M hM =>
        hoffM M hM _ (hr M hM).2.2 (hr M hM).2.1
      have hrM : ∀ M ∈ Aq, line[ℝ, qi, r M] = M := fun M hM =>
        line_eq_of_two (hA M (hMinfo M hM).1) (hMinfo M hM).2.1 (hr M hM).2.2 (hr M hM).2.1.symm
      have hmaps : ∀ M ∈ Aq, f (φ (r M)) ∈
          (V.image f).filter (fun t => (V.filter (fun p => f p = t)).card = 3) := by
        intro M hM
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (hVin _ (hr M hM).1 (hr0 M hM)), ?_⟩
        have heq : V.filter (fun p => f p = f (φ (r M))) =
            ((G.filter (fun x => x ∈ M)).erase qi).image φ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨hz, hzf⟩
            obtain ⟨x, hxG, hx0, rfl⟩ := hVm z hz
            have hxM : x ∈ M := by
              rw [← hrM M hM]; exact (hfeq (r M) x (hr0 M hM) hx0).mp hzf.symm
            exact ⟨x, ⟨hoff x hx0 qi ((hL0line qi).mpr hqi'.2) |>.symm, hxG, hxM⟩, rfl⟩
          · rintro ⟨x, ⟨hxq, hxG, hxM⟩, rfl⟩
            have hx0 := hoffM M hM x hxM hxq
            refine ⟨hVin x hxG hx0, ((hfeq (r M) x (hr0 M hM) hx0).mpr ?_).symm⟩
            rw [hrM M hM]; exact hxM
        rw [heq, Finset.card_image_of_injOn]
        · have hqf : qi ∈ G.filter (fun x => x ∈ M) :=
            Finset.mem_filter.mpr ⟨hqi'.1, (hMinfo M hM).2.1⟩
          rw [Finset.card_erase_of_mem hqf, l4_four (hA M (hMinfo M hM).1)]
        · intro x hx y hy h
          have hx' := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
          have hy' := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
          exact hinj x y (hoffM M hM x (Finset.mem_filter.mp hx'.2).2 hx'.1)
            (hoffM M hM y (Finset.mem_filter.mp hy'.2).2 hy'.1) h
      have hginj : Set.InjOn (fun M => f (φ (r M))) (Aq : Set (AffineSubspace ℝ ℝ²)) := by
        intro M hM M' hM' he
        have hM0 := Finset.mem_coe.mp hM
        have hM0' := Finset.mem_coe.mp hM'
        have i1 : r M' ∈ M := by
          rw [← hrM M hM0]
          exact (hfeq (r M) (r M') (hr0 M hM0) (hr0 M' hM0')).mp he
        rw [← hrM M' hM0']
        exact (line_eq_of_two (hA M (hMinfo M hM0).1) (hMinfo M hM0).2.1 i1 (hr M' hM0').2.1.symm).symm
      have hle := Finset.card_le_card_of_injOn (fun M => f (φ (r M))) hmaps hginj
      have hle' : (Aq.card : ℝ) ≤
          (((V.image f).filter (fun t => (V.filter (fun p => f p = t)).card = 3)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hdir _ q1 hq1 (fun x y hx hy => hf0 x y hx hy)
    · exact hdir _ q2 hq2 (fun x y hx hy => hf1 x y hx hy)
    · exact hdir _ q3 hq3 (fun x y hx hy => hf2 x y hx hy)


end OMAProof77622H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R2.H1 := OMAProof77622H1.main
