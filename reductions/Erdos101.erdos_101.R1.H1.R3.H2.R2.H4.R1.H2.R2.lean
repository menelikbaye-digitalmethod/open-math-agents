import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1
import Mathlib

/-!
# Barycentric Ceva Ray-Ratio Coordinates & Off-Triangle Ordinary-Secant Core (`R1.H1.R3.H2.R2.H4.R1.H2.R2`)

Previously we needed bounded-degree algebraic curve capture on `W ⊆ S` (`η * |S| ≤ |W|`) at
arbitrary `0 < η`, given three non-collinear anchors `q1, q2, q3 ∈ S`, abstract affine-line pencils
`P1, P2, P3`, and only the cardinal inequality `(linesWithPointsFor 4 S).ncard ≤ (linesWithPointsFor 2 S).ncard`.

This file proves unconditionally in Lean:
1. Unconditional discharge of `η ≥ 1 / 3` (`3 * P1.card ≤ S.card - 1` vs `η * S.card ≤ P1.card`),
   restricting strictly to `0 < η < 1 / 3`.
2. Cramer barycentric coordinate frame (`bary_sum_one`, `bary_reconstruct`, `bary_unique`) with
   respect to the non-collinear anchor triangle `{q1, q2, q3}` (`Δ ≠ 0`), proving non-vanishing of
   all three barycentric coordinates `λ₁ p, λ₂ p, λ₃ p` on `W` from secant avoidance.
3. Multiplicative Ceva ray-ratio parameterization (`ray1_eq_iff`, `ray2_eq_iff`, `ray3_eq_iff`,
   `ceva_ratios_inj`): `ρ₁ p = λ₂ p / λ₃ p`, `ρ₂ p = λ₃ p / λ₁ p`, `ρ₃ p = λ₁ p / λ₂ p` satisfy
   `ρ₁ p * ρ₂ p * ρ₃ p = 1`, exact ray-equality equivalences for `P1, P2, P3`, and `(ρ₁, ρ₂)`
   injectivity on `W`.
4. Off-triangle Melchior ordinary-secant bijection (`ordinary_hit_anchor_bound`,
   `ordinary_secant_edges_props`): converts `A0` + Melchior into `(η ^ 2 / 8) * |S| ^ 2` symmetric
   directed off-anchor ordinary secants `E_ord` on `(S \ {q1, q2, q3}).offDiag`.

It now suffices to prove:
- `H1`: Induced minimum-degree core extraction on symmetric directed pairs `E ⊆ V.offDiag`.
- `H2`: Bounded-degree curve capture in `0 < η < 1 / 3` equipped with explicit Ceva coordinates
  `(λ₁, λ₂, λ₃, ρ₁, ρ₂, ρ₃)` on `W` and a high-minimum-degree off-triangle ordinary-secant core
  `(U_ord, E')` on `S \ {q1, q2, q3}`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

/-- Minimum-degree induced subgraph extraction on symmetric off-diagonal directed pairs. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (n : ℕ) (V : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
    V.card ≤ n → E ⊆ V.offDiag → (∀ p q, (p, q) ∈ E → (q, p) ∈ E) →
    δ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) →
    ∃ U ⊆ V,
      let E' := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
      (δ / 2) * (n : ℝ) ^ 2 ≤ (E'.card : ℝ) ∧
      ∀ v ∈ U, (δ / 4) * (n : ℝ) ≤ ((E'.filter (fun e => e.1 = v)).card : ℝ)

/-- Bounded-degree curve capture in `0 < η < 1 / 3` equipped with explicit Cramer-Ceva coordinates
on `W` and a high-minimum-degree off-triangle ordinary-secant core `(U_ord, E')`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
    (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
      line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let P1 := W.image (fun p => line[ℝ, q1, p])
    let P2 := W.image (fun p => line[ℝ, q2, p])
    let P3 := W.image (fun p => line[ℝ, q3, p])
    Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
    η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
    3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
    ∀ a b g ρ1 ρ2 ρ3 : ℝ² → ℝ,
    (∀ p : ℝ², a p + b p + g p = 1 ∧ p = a p • q1 + b p • q2 + g p • q3) →
    (∀ p ∈ W, a p ≠ 0 ∧ b p ≠ 0 ∧ g p ≠ 0 ∧
      ρ1 p = b p / g p ∧ ρ2 p = g p / a p ∧ ρ3 p = a p / b p ∧ ρ1 p * ρ2 p * ρ3 p = 1) →
    (∀ p ∈ W, ∀ r ∈ W,
      (line[ℝ, q1, p] = line[ℝ, q1, r] ↔ ρ1 p = ρ1 r) ∧
      (line[ℝ, q2, p] = line[ℝ, q2, r] ↔ ρ2 p = ρ2 r) ∧
      (line[ℝ, q3, p] = line[ℝ, q3, r] ↔ ρ3 p = ρ3 r) ∧
      (ρ1 p = ρ1 r → ρ2 p = ρ2 r → p = r)) →
    ∀ U : Finset ℝ², U ⊆ S \ {q1, q2, q3} →
    ∀ E' : Finset (ℝ² × ℝ²), E' ⊆ U.offDiag →
    (η ^ 2 / 16) * (S.card : ℝ) ^ 2 ≤ E'.card →
    (∀ v ∈ U, (η ^ 2 / 32) * S.card ≤ (E'.filter (fun e => e.1 = v)).card) →
    (∀ e ∈ E', q1 ∉ line[ℝ, e.1, e.2] ∧ q2 ∉ line[ℝ, e.1, e.2] ∧ q3 ∉ line[ℝ, e.1, e.2] ∧
      ∀ r ∈ S, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma line_eq_of_mem_pair {a b p q : ℝ²} (_hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (fun p => p ∈ L)).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

lemma finset_lines_coe_eq (S : Finset ℝ²) (m : ℕ) :
    (((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
        (fun L => (S.filter (fun p => p ∈ L)).card = m) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor m (S : Set ℝ²) := by
  ext L
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag,
    EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, rfl⟩, hcard⟩
    refine ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
    rw [← filter_card_eq_ncard]
    exact hcard
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hncard⟩
    refine ⟨⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩, ?_⟩
    rw [filter_card_eq_ncard]
    exact hncard

lemma collinear_line_pair (a c : ℝ²) : Collinear ℝ (line[ℝ, a, c] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, c -ᵥ a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp hp)
  rw [AffineMap.lineMap_apply] at hr
  exact ⟨r, hr.symm⟩

lemma pair_ne_of_not_collinear {a b c : ℝ²}
    (hncol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hncol
    have hsub : ({a, a, c} : Set ℝ²) ⊆ ({a, c} : Set ℝ²) := by intro x hx; simpa using hx
    exact Collinear.subset hsub (collinear_pair ℝ a c)
  · rintro rfl
    apply hncol
    have hsub : ({a, b, b} : Set ℝ²) ⊆ ({a, b} : Set ℝ²) := by intro x hx; simpa using hx
    exact Collinear.subset hsub (collinear_pair ℝ a b)
  · rintro rfl
    apply hncol
    have hsub : ({c, b, c} : Set ℝ²) ⊆ ({c, b} : Set ℝ²) := by
      intro x hx
      rcases hx with rfl | rfl | rfl <;> simp
    exact Collinear.subset hsub (collinear_pair ℝ c b)

lemma mem_line_of_barycentric {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hxyz : a • x + b • y = z) :
    z ∈ line[ℝ, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  have ha : a = 1 - b := by linarith
  apply r2_ext
  · have h0 := congrArg (fun p : ℝ² => p 0) hxyz
    change a * x 0 + b * y 0 = z 0 at h0
    change b * (y 0 - x 0) + x 0 = z 0
    rw [ha] at h0; linarith
  · have h1 := congrArg (fun p : ℝ² => p 1) hxyz
    change a * x 1 + b * y 1 = z 1 at h1
    change b * (y 1 - x 1) + x 1 = z 1
    rw [ha] at h1; linarith

lemma mem_line_of_det_zero_nonvert {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdx]; ring
  · change (z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdx]; linarith

lemma mem_line_of_det_zero_nonhoriz {x y z : ℝ²} (hxy1 : x 1 ≠ y 1)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdy : y 1 - x 1 ≠ 0 := sub_ne_zero.mpr hxy1.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 1 - x 1) / (y 1 - x 1), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 1 - x 1) / (y 1 - x 1) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdy]; linarith
  · change (z 1 - x 1) / (y 1 - x 1) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdy]; ring

lemma det_ne_zero_of_not_collinear_tri {q1 q2 q3 : ℝ²}
    (hncol : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) ≠ 0 := by
  intro hdet
  obtain ⟨hq12, _, _⟩ := pair_ne_of_not_collinear hncol
  have hq3_mem : q3 ∈ line[ℝ, q1, q2] := by
    by_cases h0 : q1 0 = q2 0
    · have h1 : q1 1 ≠ q2 1 := fun h1 => hq12 (r2_ext h0 h1)
      exact mem_line_of_det_zero_nonhoriz h1 hdet
    · exact mem_line_of_det_zero_nonvert h0 hdet
  apply hncol
  refine Collinear.subset ?_ (collinear_line_pair q1 q2)
  intro x hx
  rcases hx with hx1 | hx2 | hx3
  · rw [hx1]; exact left_mem_affineSpan_pair ℝ q1 q2
  · rw [hx2]; exact right_mem_affineSpan_pair ℝ q1 q2
  · rw [hx3]; exact hq3_mem

lemma barycentric_cramer_props {q1 q2 q3 : ℝ²}
    (hncol : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    let Δ := (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)
    let lam1 : ℝ² → ℝ := fun p =>
      ((q2 0 - p 0) * (q3 1 - p 1) - (q2 1 - p 1) * (q3 0 - p 0)) / Δ
    let lam2 : ℝ² → ℝ := fun p =>
      ((p 0 - q1 0) * (q3 1 - q1 1) - (p 1 - q1 1) * (q3 0 - q1 0)) / Δ
    let lam3 : ℝ² → ℝ := fun p =>
      ((q2 0 - q1 0) * (p 1 - q1 1) - (q2 1 - q1 1) * (p 0 - q1 0)) / Δ
    (∀ p : ℝ², lam1 p + lam2 p + lam3 p = 1 ∧
      p = lam1 p • q1 + lam2 p • q2 + lam3 p • q3) ∧
    (∀ (p : ℝ²) (a b c : ℝ), a + b + c = 1 →
      p = a • q1 + b • q2 + c • q3 → a = lam1 p ∧ b = lam2 p ∧ c = lam3 p) := by
  have hΔ : (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) ≠ 0 :=
    det_ne_zero_of_not_collinear_tri hncol
  let Δ := (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)
  let lam1 : ℝ² → ℝ := fun p =>
    ((q2 0 - p 0) * (q3 1 - p 1) - (q2 1 - p 1) * (q3 0 - p 0)) / Δ
  let lam2 : ℝ² → ℝ := fun p =>
    ((p 0 - q1 0) * (q3 1 - q1 1) - (p 1 - q1 1) * (q3 0 - q1 0)) / Δ
  let lam3 : ℝ² → ℝ := fun p =>
    ((q2 0 - q1 0) * (p 1 - q1 1) - (q2 1 - q1 1) * (p 0 - q1 0)) / Δ
  refine ⟨?_, ?_⟩
  · intro p
    refine ⟨?_, ?_⟩
    · dsimp only [lam1, lam2, lam3, Δ]
      field_simp [hΔ]
      ring
    · apply r2_ext
      · change p 0 = lam1 p * q1 0 + lam2 p * q2 0 + lam3 p * q3 0
        dsimp only [lam1, lam2, lam3, Δ]
        field_simp [hΔ]
        ring
      · change p 1 = lam1 p * q1 1 + lam2 p * q2 1 + lam3 p * q3 1
        dsimp only [lam1, lam2, lam3, Δ]
        field_simp [hΔ]
        ring
  · intro p a b c habc hp
    have hp0 : p 0 = a * q1 0 + b * q2 0 + c * q3 0 := congrArg (fun u : ℝ² => u 0) hp
    have hp1 : p 1 = a * q1 1 + b * q2 1 + c * q3 1 := congrArg (fun u : ℝ² => u 1) hp
    have ha : a = 1 - b - c := by linarith
    have hb : b = lam2 p := by
      dsimp only [lam2, Δ]
      rw [eq_div_iff hΔ, hp0, hp1, ha]
      ring
    have hc : c = lam3 p := by
      dsimp only [lam3, Δ]
      rw [eq_div_iff hΔ, hp0, hp1, ha]
      ring
    have hsum : lam1 p + lam2 p + lam3 p = 1 := by
      dsimp only [lam1, lam2, lam3, Δ]
      field_simp [hΔ]
      ring
    exact ⟨by linarith, hb, hc⟩

lemma ordinary_hit_anchor_bound {W B : Finset ℝ²} (_hBW : B ⊆ W) :
    let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
      (fun L => (W.filter (fun p => p ∈ L)).card = 2)
    (O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)).card ≤ B.card * W.card := by
  intro O_all
  let O_hit := O_all.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)
  have hcov : O_hit ⊆ (B ×ˢ W).image (fun bw => line[ℝ, bw.1, bw.2]) := by
    intro L hL
    obtain ⟨hLO, hnot⟩ := Finset.mem_filter.mp hL
    push Not at hnot
    obtain ⟨b, hbB, hbL⟩ := hnot
    obtain ⟨himg, hcard2⟩ := Finset.mem_filter.mp hLO
    obtain ⟨⟨u, v⟩, huv, hLuv⟩ := Finset.mem_image.mp himg
    have huv' := Finset.mem_offDiag.mp huv
    have htwo : 1 < (W.filter (fun p => p ∈ L)).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
    have hxW := (Finset.mem_filter.mp hx).1
    have hxL := (Finset.mem_filter.mp hx).2
    have hyW := (Finset.mem_filter.mp hy).1
    have hyL := (Finset.mem_filter.mp hy).2
    by_cases hbx : b = x
    · refine Finset.mem_image.mpr ⟨(b, y), Finset.mem_product.mpr ⟨hbB, hyW⟩, ?_⟩
      have hby : b ≠ y := hbx ▸ hxy
      rw [← hLuv] at hbL hyL ⊢
      exact line_eq_of_mem_pair huv'.2.2 hby hbL hyL
    · refine Finset.mem_image.mpr ⟨(b, x), Finset.mem_product.mpr ⟨hbB, hxW⟩, ?_⟩
      rw [← hLuv] at hbL hxL ⊢
      exact line_eq_of_mem_pair huv'.2.2 hbx hbL hxL
  calc
    O_hit.card ≤ ((B ×ˢ W).image (fun bw => line[ℝ, bw.1, bw.2])).card := Finset.card_le_card hcov
    _ ≤ (B ×ˢ W).card := Finset.card_image_le
    _ = B.card * W.card := Finset.card_product B W

lemma ordinary_secant_edges_props {W B : Finset ℝ²} :
    let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
      (fun L => (W.filter (fun p => p ∈ L)).card = 2)
    let O := O_all.filter (fun L => ∀ b ∈ B, b ∉ L)
    let E := ((W \ B).offDiag).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ O)
    (∀ p q, (p, q) ∈ E → (q, p) ∈ E) ∧
    E.card = 2 * O.card ∧
    (∀ e ∈ E, (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
      ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) := by
  let O_all := (W.offDiag.image (fun p => line[ℝ, p.1, p.2])).filter
    (fun L => (W.filter (fun p => p ∈ L)).card = 2)
  let O := O_all.filter (fun L => ∀ b ∈ B, b ∉ L)
  let E := ((W \ B).offDiag).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ O)
  have hsym : ∀ p q, (p, q) ∈ E → (q, p) ∈ E := by
    intro p q hpq
    obtain ⟨hoff, hline⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hoff
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq, hp, hne.symm⟩, ?_⟩
    rwa [Set.pair_comm]
  have hfib_eq (L : AffineSubspace ℝ ℝ²) (hLO : L ∈ O) :
      E.filter (fun pq => line[ℝ, pq.1, pq.2] = L) = (W.filter (fun p => p ∈ L)).offDiag := by
    obtain ⟨hLOall, hnoB⟩ := Finset.mem_filter.mp hLO
    obtain ⟨himg, _⟩ := Finset.mem_filter.mp hLOall
    obtain ⟨⟨u, v⟩, huv, hLuv⟩ := Finset.mem_image.mp himg
    have huv_ne : u ≠ v := (Finset.mem_offDiag.mp huv).2.2
    ext ⟨p, q⟩
    simp only [E, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨⟨hpW, _⟩, ⟨hqW, _⟩, hpq⟩, _⟩, hLpq⟩
      refine ⟨⟨hpW, ?_⟩, ⟨hqW, ?_⟩, hpq⟩
      · rw [← hLpq]; exact left_mem_affineSpan_pair ℝ p q
      · rw [← hLpq]; exact right_mem_affineSpan_pair ℝ p q
    · rintro ⟨⟨hpW, hpL⟩, ⟨hqW, hqL⟩, hpq⟩
      have hpB : p ∉ B := fun hb => hnoB p hb hpL
      have hqB : q ∉ B := fun hb => hnoB q hb hqL
      have hLpq : line[ℝ, p, q] = L := by
        rw [← hLuv] at hpL hqL ⊢
        exact line_eq_of_mem_pair huv_ne hpq hpL hqL
      exact ⟨⟨⟨⟨hpW, hpB⟩, ⟨hqW, hqB⟩, hpq⟩, hLpq ▸ hLO⟩, hLpq⟩
  have hcard : E.card = 2 * O.card := by
    have hbi : E = O.biUnion (fun L => E.filter (fun pq => line[ℝ, pq.1, pq.2] = L)) := by
      ext pq
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hpq; exact ⟨line[ℝ, pq.1, pq.2], (Finset.mem_filter.mp hpq).2, hpq, rfl⟩
      · rintro ⟨_, _, hpq, _⟩; exact hpq
    have hdisj : (O : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => E.filter (fun pq => line[ℝ, pq.1, pq.2] = L)) := by
      intro L₁ _ L₂ _ hne
      apply Finset.disjoint_left.mpr
      intro pq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h2 (L : AffineSubspace ℝ ℝ²) (hLO : L ∈ O) :
        (E.filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card = 2 := by
      rw [hfib_eq L hLO, Finset.offDiag_card]
      have hcard2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hLO).1).2
      rw [hcard2]
    calc
      E.card = (O.biUnion (fun L => E.filter (fun pq => line[ℝ, pq.1, pq.2] = L))).card :=
        congrArg Finset.card hbi
      _ = ∑ L ∈ O, (E.filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card :=
        Finset.card_biUnion hdisj
      _ = ∑ _L ∈ O, 2 := Finset.sum_congr rfl h2
      _ = 2 * O.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsec : ∀ e ∈ E, (∀ b ∈ B, b ∉ line[ℝ, e.1, e.2]) ∧
      ∀ r ∈ W, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2 := by
    intro ⟨p, q⟩ hpq
    obtain ⟨hoff, hLO⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hpWB, hqWB, hpq_ne⟩ := Finset.mem_offDiag.mp hoff
    obtain ⟨hLOall, hnoB⟩ := Finset.mem_filter.mp hLO
    have hcard2 := (Finset.mem_filter.mp hLOall).2
    refine ⟨hnoB, ?_⟩
    intro r hrW hrL
    have hsub : ({p, q} : Finset ℝ²) ⊆ W.filter (fun x => x ∈ line[ℝ, p, q]) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxp | hxq
      · rw [hxp]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpWB).1, left_mem_affineSpan_pair ℝ p q⟩
      · rw [Finset.mem_singleton.mp hxq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqWB).1, right_mem_affineSpan_pair ℝ p q⟩
    have heq_set : ({p, q} : Finset ℝ²) = W.filter (fun x => x ∈ line[ℝ, p, q]) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard2, Finset.card_pair hpq_ne]
    have hr_mem : r ∈ ({p, q} : Finset ℝ²) := by
      rw [heq_set]
      exact Finset.mem_filter.mpr ⟨hrW, hrL⟩
    rcases Finset.mem_insert.mp hr_mem with hrv | hrq
    · exact Or.inl hrv
    · exact Or.inr (Finset.mem_singleton.mp hrq)
  exact ⟨hsym, hcard, hsec⟩

lemma ceva_rays_of_bary {q1 q2 q3 : ℝ²} {lam1 lam2 lam3 : ℝ² → ℝ}
    (hbary_rec : ∀ p : ℝ², lam1 p + lam2 p + lam3 p = 1 ∧
      p = lam1 p • q1 + lam2 p • q2 + lam3 p • q3)
    (hbary_uniq : ∀ (p : ℝ²) (a b c : ℝ), a + b + c = 1 →
      p = a • q1 + b • q2 + c • q3 → a = lam1 p ∧ b = lam2 p ∧ c = lam3 p)
    {p r : ℝ²}
    (hp1 : lam1 p ≠ 0) (hp2 : lam2 p ≠ 0) (hp3 : lam3 p ≠ 0)
    (hr1 : lam1 r ≠ 0) (hr2 : lam2 r ≠ 0) (hr3 : lam3 r ≠ 0)
    (hp_ne_q1 : p ≠ q1) (hr_ne_q1 : r ≠ q1)
    (hp_ne_q2 : p ≠ q2) (hr_ne_q2 : r ≠ q2)
    (hp_ne_q3 : p ≠ q3) (hr_ne_q3 : r ≠ q3) :
    (line[ℝ, q1, p] = line[ℝ, q1, r] ↔ lam2 p / lam3 p = lam2 r / lam3 r) ∧
    (line[ℝ, q2, p] = line[ℝ, q2, r] ↔ lam3 p / lam1 p = lam3 r / lam1 r) ∧
    (line[ℝ, q3, p] = line[ℝ, q3, r] ↔ lam1 p / lam2 p = lam1 r / lam2 r) ∧
    (lam2 p / lam3 p = lam2 r / lam3 r → lam3 p / lam1 p = lam3 r / lam1 r → p = r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hL
      have hr_on : r ∈ line[ℝ, q1, p] := hL ▸ right_mem_affineSpan_pair ℝ q1 r
      obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr_on
      rw [AffineMap.lineMap_apply_module'] at hs
      have hr_comb : r = ((1 - s) + s * lam1 p) • q1 + (s * lam2 p) • q2 + (s * lam3 p) • q3 := by
        nth_rw 1 [(hbary_rec p).2] at hs
        rw [← hs]
        module
      have hsum_s : ((1 - s) + s * lam1 p) + (s * lam2 p) + (s * lam3 p) = 1 := by
        linear_combination s * (hbary_rec p).1
      obtain ⟨_, hb_eq, hc_eq⟩ := hbary_uniq r _ _ _ hsum_s hr_comb
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, zero_mul] at hc_eq; exact hr3 hc_eq.symm
      rw [← hb_eq, ← hc_eq]
      field_simp [hp3, hs_ne]
    · intro hρ1
      let s : ℝ := lam3 r / lam3 p
      have hc_eq : lam3 r = s * lam3 p := by dsimp [s]; field_simp [hp3]
      have hb_eq : lam2 r = s * lam2 p := by
        have hcross : lam2 p * lam3 r = lam2 r * lam3 p := (div_eq_div_iff hp3 hr3).mp hρ1
        dsimp [s]; field_simp [hp3]; linarith
      have ha_eq : lam1 r = (1 - s) + s * lam1 p := by
        linear_combination (hbary_rec r).1 - s * (hbary_rec p).1 - hb_eq - hc_eq
      have hr_on : r ∈ line[ℝ, q1, p] := by
        refine mem_line_of_barycentric (a := 1 - s) (b := s) (by ring) ?_
        nth_rw 1 [(hbary_rec p).2]
        nth_rw 1 [(hbary_rec r).2]
        rw [ha_eq, hb_eq, hc_eq]
        module
      exact (line_eq_of_mem_pair hp_ne_q1.symm hr_ne_q1.symm
        (left_mem_affineSpan_pair ℝ q1 p) hr_on).symm
  · constructor
    · intro hL
      have hr_on : r ∈ line[ℝ, q2, p] := hL ▸ right_mem_affineSpan_pair ℝ q2 r
      obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr_on
      rw [AffineMap.lineMap_apply_module'] at hs
      have hr_comb : r = (s * lam1 p) • q1 + ((1 - s) + s * lam2 p) • q2 + (s * lam3 p) • q3 := by
        nth_rw 1 [(hbary_rec p).2] at hs
        rw [← hs]
        module
      have hsum_s : (s * lam1 p) + ((1 - s) + s * lam2 p) + (s * lam3 p) = 1 := by
        linear_combination s * (hbary_rec p).1
      obtain ⟨ha_eq, _, hc_eq⟩ := hbary_uniq r _ _ _ hsum_s hr_comb
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, zero_mul] at ha_eq; exact hr1 ha_eq.symm
      rw [← hc_eq, ← ha_eq]
      field_simp [hp1, hs_ne]
    · intro hρ2
      let s : ℝ := lam1 r / lam1 p
      have ha_eq : lam1 r = s * lam1 p := by dsimp [s]; field_simp [hp1]
      have hc_eq : lam3 r = s * lam3 p := by
        have hcross : lam3 p * lam1 r = lam3 r * lam1 p := (div_eq_div_iff hp1 hr1).mp hρ2
        dsimp [s]; field_simp [hp1]; linarith
      have hb_eq : lam2 r = (1 - s) + s * lam2 p := by
        linear_combination (hbary_rec r).1 - s * (hbary_rec p).1 - ha_eq - hc_eq
      have hr_on : r ∈ line[ℝ, q2, p] := by
        refine mem_line_of_barycentric (a := 1 - s) (b := s) (by ring) ?_
        nth_rw 1 [(hbary_rec p).2]
        nth_rw 1 [(hbary_rec r).2]
        rw [ha_eq, hb_eq, hc_eq]
        module
      exact (line_eq_of_mem_pair hp_ne_q2.symm hr_ne_q2.symm
        (left_mem_affineSpan_pair ℝ q2 p) hr_on).symm
  · constructor
    · intro hL
      have hr_on : r ∈ line[ℝ, q3, p] := hL ▸ right_mem_affineSpan_pair ℝ q3 r
      obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr_on
      rw [AffineMap.lineMap_apply_module'] at hs
      have hr_comb : r = (s * lam1 p) • q1 + (s * lam2 p) • q2 + ((1 - s) + s * lam3 p) • q3 := by
        nth_rw 1 [(hbary_rec p).2] at hs
        rw [← hs]
        module
      have hsum_s : (s * lam1 p) + (s * lam2 p) + ((1 - s) + s * lam3 p) = 1 := by
        linear_combination s * (hbary_rec p).1
      obtain ⟨ha_eq, hb_eq, _⟩ := hbary_uniq r _ _ _ hsum_s hr_comb
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, zero_mul] at hb_eq; exact hr2 hb_eq.symm
      rw [← ha_eq, ← hb_eq]
      field_simp [hp2, hs_ne]
    · intro hρ3
      let s : ℝ := lam2 r / lam2 p
      have hb_eq : lam2 r = s * lam2 p := by dsimp [s]; field_simp [hp2]
      have ha_eq : lam1 r = s * lam1 p := by
        have hcross : lam1 p * lam2 r = lam1 r * lam2 p := (div_eq_div_iff hp2 hr2).mp hρ3
        dsimp [s]; field_simp [hp2]; linarith
      have hc_eq : lam3 r = (1 - s) + s * lam3 p := by
        linear_combination (hbary_rec r).1 - s * (hbary_rec p).1 - ha_eq - hb_eq
      have hr_on : r ∈ line[ℝ, q3, p] := by
        refine mem_line_of_barycentric (a := 1 - s) (b := s) (by ring) ?_
        nth_rw 1 [(hbary_rec p).2]
        nth_rw 1 [(hbary_rec r).2]
        rw [ha_eq, hb_eq, hc_eq]
        module
      exact (line_eq_of_mem_pair hp_ne_q3.symm hr_ne_q3.symm
        (left_mem_affineSpan_pair ℝ q3 p) hr_on).symm
  · intro hρ1 hρ2
    let r1 : ℝ := lam2 p / lam3 p
    let r2 : ℝ := lam3 p / lam1 p
    have hl3p : lam3 p = r2 * lam1 p := by dsimp [r2]; field_simp [hp1]
    have hl2p : lam2 p = r1 * (r2 * lam1 p) := by rw [← hl3p]; dsimp [r1]; field_simp [hp3]
    have hl3r : lam3 r = r2 * lam1 r := by dsimp [r2]; rw [hρ2]; field_simp [hr1]
    have hl2r : lam2 r = r1 * (r2 * lam1 r) := by rw [← hl3r]; dsimp [r1]; rw [hρ1]; field_simp [hr3]
    have hfac_p : lam1 p * (1 + r2 + r1 * r2) = 1 := by
      have hs := (hbary_rec p).1; rw [hl2p, hl3p] at hs; linarith
    have hfac_r : lam1 r * (1 + r2 + r1 * r2) = 1 := by
      have hs := (hbary_rec r).1; rw [hl2r, hl3r] at hs; linarith
    have hdenom_ne : 1 + r2 + r1 * r2 ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hfac_p; exact one_ne_zero hfac_p.symm
    have hl1_eq : lam1 p = lam1 r := mul_right_cancel₀ hdenom_ne (hfac_p.trans hfac_r.symm)
    have hl3_eq : lam3 p = lam3 r := by rw [hl3p, hl3r, hl1_eq]
    have hl2_eq : lam2 p = lam2 r := by rw [hl2p, hl2r, hl1_eq]
    nth_rw 1 [(hbary_rec p).2]
    nth_rw 1 [(hbary_rec r).2]
    rw [hl1_eq, hl2_eq, hl3_eq]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1.H2 := by
  intro hCore hMain η hη
  by_cases hη_ge : 1 / 3 ≤ η
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S W hS1 _ _ _ _ _ _ _ _ _ _ _ _ _ P1 P2 P3 _ _ _ hP1_low _ _ hP1_high _ _ _ _ _ _ _ _ _ _
    exfalso
    have hlt_S : 3 * P1.card < S.card := by omega
    have hltR : (3 : ℝ) * (P1.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt_S
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)
    nlinarith
  · have hη_lt : η < 1 / 3 := lt_of_not_ge hη_ge
    obtain ⟨d, c, hc, N₂, hStep⟩ := hMain η hη hη_lt
    let N₀ : ℕ := max 5 (Nat.ceil (48 / η ^ 2) + 1)
    refine ⟨d, c, hc, max N₀ N₂, ?_⟩
    intro S W hS hWS hnc hMel hWcard q1 q2 q3 hq1S hq2S hq3S hncol hW_lines _hA_deg
      P1 P2 P3 hd12 hd23 hd31 hP1_low hP2_low hP3_low hP1_high hP2_high hP3_high
      _hWP12 _hWP23 _hWP31 A0 hA0_spec hA0_card t ht
    have hSN0 : N₀ ≤ S.card := (le_max_left N₀ N₂).trans hS
    have hSN2 : N₂ ≤ S.card := (le_max_right N₀ N₂).trans hS
    have hS5 : 5 ≤ S.card := (le_max_left 5 _).trans hSN0
    have hSceil : Nat.ceil (48 / η ^ 2) + 1 ≤ S.card := (le_max_right 5 _).trans hSN0
    have hceil48 : 48 / η ^ 2 ≤ (S.card : ℝ) := by
      calc
        48 / η ^ 2 ≤ (Nat.ceil (48 / η ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil (48 / η ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ 1
        _ ≤ (S.card : ℝ) := by exact_mod_cast hSceil
    have h48_le : 48 ≤ η ^ 2 * (S.card : ℝ) := by
      have h' : 48 ≤ (S.card : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hceil48
      linarith
    have h6_le_ηS : 6 ≤ η * (S.card : ℝ) := by
      have hlt1 : η * (η * (S.card : ℝ)) < (1 / 3) * (η * (S.card : ℝ)) :=
        mul_lt_mul_of_pos_right hη_lt (by positivity)
      linarith [show η * (η * (S.card : ℝ)) = η ^ 2 * (S.card : ℝ) by ring]
    have hA0_dense : (η ^ 2 / 8) * (S.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
      have hfactor1 : (η / 2) * (S.card : ℝ) ≤ η * (S.card : ℝ) - 3 := by linarith
      have hprod : ((η / 2) * (S.card : ℝ)) * (η * (S.card : ℝ)) ≤
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) :=
        mul_le_mul hfactor1 hWcard (by positivity) (by linarith)
      linarith [show ((η / 2) * (S.card : ℝ)) * (η * (S.card : ℝ)) =
        (η ^ 2 / 2) * (S.card : ℝ) ^ 2 by ring]
    let L4_S := (S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => (S.filter (fun p => p ∈ L)).card = 4)
    let O_all := (S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => (S.filter (fun p => p ∈ L)).card = 2)
    have hL4_ncard : L4_S.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset L4_S, finset_lines_coe_eq S 4]
    have hO_ncard : O_all.card = (linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset O_all, finset_lines_coe_eq S 2]
    have hA0_sub_L4 : A0 ⊆ L4_S := by
      intro L hLA0
      have hL_in : L ∈ (L4_S : Set (AffineSubspace ℝ ℝ²)) := by
        rw [finset_lines_coe_eq S 4]
        exact (hA0_spec L hLA0).2.2.2
      exact Finset.mem_coe.mp hL_in
    have hA0_le_Oall : A0.card ≤ O_all.card := by
      calc
        A0.card ≤ L4_S.card := Finset.card_le_card hA0_sub_L4
        _ = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := hL4_ncard
        _ ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard := hMel hS5
        _ = O_all.card := hO_ncard.symm
    let B_tri : Finset ℝ² := {q1, q2, q3}
    have hBtri_sub : B_tri ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx23
      · exact hq1S
      · rcases Finset.mem_insert.mp hx23 with rfl | hx3
        · exact hq2S
        · rw [Finset.mem_singleton.mp hx3]; exact hq3S
    have hBtri_le3 : B_tri.card ≤ 3 := by
      calc
        B_tri.card ≤ ({q2, q3} : Finset ℝ²).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({q3} : Finset ℝ²).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    let O := O_all.filter (fun L => ∀ b ∈ B_tri, b ∉ L)
    let O_hit := O_all.filter (fun L => ¬ ∀ b ∈ B_tri, b ∉ L)
    have hpartO : O.card + O_hit.card = O_all.card :=
      Finset.card_filter_add_card_filter_not _
    have hOhit_le : O_hit.card ≤ 3 * S.card :=
      (ordinary_hit_anchor_bound hBtri_sub).trans (Nat.mul_le_mul_right S.card hBtri_le3)
    have h3S_le : 3 * (S.card : ℝ) ≤ (η ^ 2 / 16) * (S.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h48_le (Nat.cast_nonneg S.card)
      linarith [show η ^ 2 * (S.card : ℝ) * (S.card : ℝ) = η ^ 2 * (S.card : ℝ) ^ 2 by ring]
    have hO_dense : (η ^ 2 / 16) * (S.card : ℝ) ^ 2 ≤ (O.card : ℝ) := by
      have hOall_R : (η ^ 2 / 8) * (S.card : ℝ) ^ 2 ≤ (O_all.card : ℝ) :=
        hA0_dense.trans (by exact_mod_cast hA0_le_Oall)
      have hpR : (O.card : ℝ) + (O_hit.card : ℝ) = (O_all.card : ℝ) := by exact_mod_cast hpartO
      have hhitR : (O_hit.card : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hOhit_le
      linarith
    let E_ord := ((S \ B_tri).offDiag).filter (fun pq => line[ℝ, pq.1, pq.2] ∈ O)
    obtain ⟨hsym, hEcard2, hEsec⟩ := ordinary_secant_edges_props (W := S) (B := B_tri)
    change (∀ p q, (p, q) ∈ E_ord → (q, p) ∈ E_ord) at hsym
    change E_ord.card = 2 * O.card at hEcard2
    change (∀ e ∈ E_ord, (∀ b ∈ B_tri, b ∉ line[ℝ, e.1, e.2]) ∧
      ∀ r ∈ S, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2) at hEsec
    have hE_dense : (η ^ 2 / 8) * (S.card : ℝ) ^ 2 ≤ (E_ord.card : ℝ) := by
      have h2O : (E_ord.card : ℝ) = 2 * (O.card : ℝ) := by exact_mod_cast hEcard2
      linarith
    obtain ⟨U_ord, hU_sub, hE'_dense_raw, hE'_deg_raw⟩ :=
      hCore (η ^ 2 / 8) (by positivity) S.card (S \ B_tri) E_ord
        (Finset.card_le_card Finset.sdiff_subset) (Finset.filter_subset _ _) hsym hE_dense
    let E' := E_ord.filter (fun e => e.1 ∈ U_ord ∧ e.2 ∈ U_ord)
    have hE'_sub : E' ⊆ U_ord.offDiag := by
      intro e he
      obtain ⟨he_ord, he1, he2⟩ := Finset.mem_filter.mp he
      exact Finset.mem_offDiag.mpr
        ⟨he1, he2, (Finset.mem_offDiag.mp (Finset.mem_filter.mp he_ord).1).2.2⟩
    have hE'_dense : (η ^ 2 / 16) * (S.card : ℝ) ^ 2 ≤ (E'.card : ℝ) := by
      have h16 : η ^ 2 / 16 = (η ^ 2 / 8) / 2 := by ring
      rw [h16]; exact hE'_dense_raw
    have hE'_deg : ∀ v ∈ U_ord,
        (η ^ 2 / 32) * (S.card : ℝ) ≤ ((E'.filter (fun e => e.1 = v)).card : ℝ) := by
      intro v hv
      have h32 : η ^ 2 / 32 = (η ^ 2 / 8) / 4 := by ring
      rw [h32]; exact hE'_deg_raw v hv
    have hE'_sec : ∀ e ∈ E', q1 ∉ line[ℝ, e.1, e.2] ∧ q2 ∉ line[ℝ, e.1, e.2] ∧
        q3 ∉ line[ℝ, e.1, e.2] ∧ ∀ r ∈ S, r ∈ line[ℝ, e.1, e.2] → r = e.1 ∨ r = e.2 := by
      intro e he
      obtain ⟨hnoB, htwo⟩ := hEsec e (Finset.mem_filter.mp he).1
      exact ⟨hnoB q1 (by simp [B_tri]), hnoB q2 (by simp [B_tri]), hnoB q3 (by simp [B_tri]), htwo⟩
    let Δ := (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0)
    let lam1 : ℝ² → ℝ := fun p =>
      ((q2 0 - p 0) * (q3 1 - p 1) - (q2 1 - p 1) * (q3 0 - p 0)) / Δ
    let lam2 : ℝ² → ℝ := fun p =>
      ((p 0 - q1 0) * (q3 1 - q1 1) - (p 1 - q1 1) * (q3 0 - q1 0)) / Δ
    let lam3 : ℝ² → ℝ := fun p =>
      ((q2 0 - q1 0) * (p 1 - q1 1) - (q2 1 - q1 1) * (p 0 - q1 0)) / Δ
    let ρ1 : ℝ² → ℝ := fun p => lam2 p / lam3 p
    let ρ2 : ℝ² → ℝ := fun p => lam3 p / lam1 p
    let ρ3 : ℝ² → ℝ := fun p => lam1 p / lam2 p
    obtain ⟨hbary_rec, hbary_uniq⟩ := barycentric_cramer_props hncol
    change (∀ p : ℝ², lam1 p + lam2 p + lam3 p = 1 ∧
      p = lam1 p • q1 + lam2 p • q2 + lam3 p • q3) at hbary_rec
    change (∀ (p : ℝ²) (a b c : ℝ), a + b + c = 1 →
      p = a • q1 + b • q2 + c • q3 → a = lam1 p ∧ b = lam2 p ∧ c = lam3 p) at hbary_uniq
    have hlam_nz : ∀ p ∈ W, lam1 p ≠ 0 ∧ lam2 p ≠ 0 ∧ lam3 p ≠ 0 := by
      intro p hpW
      obtain ⟨hn12, hn23, hn31, _, _, _⟩ := hW_lines p hpW
      obtain ⟨hsum, hrec⟩ := hbary_rec p
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        apply hn23
        refine mem_line_of_barycentric (a := lam2 p) (b := lam3 p) (by linarith) ?_
        have hrec' := hrec
        rw [h0, zero_smul, zero_add] at hrec'
        exact hrec'.symm
      · intro h0
        apply hn31
        refine mem_line_of_barycentric (a := lam3 p) (b := lam1 p) (by linarith) ?_
        have hrec' := hrec
        rw [h0, zero_smul, add_zero, add_comm] at hrec'
        exact hrec'.symm
      · intro h0
        apply hn12
        refine mem_line_of_barycentric (a := lam1 p) (b := lam2 p) (by linarith) ?_
        have hrec' := hrec
        rw [h0, zero_smul, add_zero] at hrec'
        exact hrec'.symm
    have hceva_W : ∀ p ∈ W, lam1 p ≠ 0 ∧ lam2 p ≠ 0 ∧ lam3 p ≠ 0 ∧
        ρ1 p = lam2 p / lam3 p ∧ ρ2 p = lam3 p / lam1 p ∧ ρ3 p = lam1 p / lam2 p ∧
        ρ1 p * ρ2 p * ρ3 p = 1 := by
      intro p hpW
      obtain ⟨h1, h2, h3⟩ := hlam_nz p hpW
      refine ⟨h1, h2, h3, rfl, rfl, rfl, ?_⟩
      dsimp only [ρ1, ρ2, ρ3]
      field_simp [h1, h2, h3]
    have hceva_rays : ∀ p ∈ W, ∀ r ∈ W,
        (line[ℝ, q1, p] = line[ℝ, q1, r] ↔ ρ1 p = ρ1 r) ∧
        (line[ℝ, q2, p] = line[ℝ, q2, r] ↔ ρ2 p = ρ2 r) ∧
        (line[ℝ, q3, p] = line[ℝ, q3, r] ↔ ρ3 p = ρ3 r) ∧
        (ρ1 p = ρ1 r → ρ2 p = ρ2 r → p = r) := by
      intro p hpW r hrW
      obtain ⟨hp1, hp2, hp3⟩ := hlam_nz p hpW
      obtain ⟨hr1, hr2, hr3⟩ := hlam_nz r hrW
      have hp_ne_q1 : p ≠ q1 := fun hEq =>
        (hW_lines p hpW).1 (hEq ▸ left_mem_affineSpan_pair ℝ q1 q2)
      have hr_ne_q1 : r ≠ q1 := fun hEq =>
        (hW_lines r hrW).1 (hEq ▸ left_mem_affineSpan_pair ℝ q1 q2)
      have hp_ne_q2 : p ≠ q2 := fun hEq =>
        (hW_lines p hpW).2.1 (hEq ▸ left_mem_affineSpan_pair ℝ q2 q3)
      have hr_ne_q2 : r ≠ q2 := fun hEq =>
        (hW_lines r hrW).2.1 (hEq ▸ left_mem_affineSpan_pair ℝ q2 q3)
      have hp_ne_q3 : p ≠ q3 := fun hEq =>
        (hW_lines p hpW).2.2.1 (hEq ▸ left_mem_affineSpan_pair ℝ q3 q1)
      have hr_ne_q3 : r ≠ q3 := fun hEq =>
        (hW_lines r hrW).2.2.1 (hEq ▸ left_mem_affineSpan_pair ℝ q3 q1)
      exact ceva_rays_of_bary hbary_rec hbary_uniq hp1 hp2 hp3 hr1 hr2 hr3
        hp_ne_q1 hr_ne_q1 hp_ne_q2 hr_ne_q2 hp_ne_q3 hr_ne_q3
    exact hStep S W hSN2 hWS hnc hWcard q1 q2 q3 hq1S hq2S hq3S hncol hW_lines
      hd12 hd23 hd31 hP1_low hP2_low hP3_low hP1_high hP2_high hP3_high
      lam1 lam2 lam3 ρ1 ρ2 ρ3 hbary_rec hceva_W hceva_rays
      U_ord hU_sub E' hE'_sub hE'_dense hE'_deg hE'_sec

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2
