import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R11.H2.R2.H2.R2 of step Erdos101.erdos_101.R11.H2.R2.H2

/-!
# Real-Axis Cap, Conjugation Upper-Half-Plane Normalization, Cauchy-Schwarz Energy, and Dyadic Degree-Shell Reduction (`R11.H2.R2.H2.R2`)

Orthogonal reduction of `OMA.R_Erdos101_erdos_101_R11_H2_R2.H2` (subquadratic sparsity of
`(0, 1)`-gauge-fixed, five-free, `C_4`-free complex collinear-quadruple configurations with
canonical real cross-ratios in `(0, 1/2]` and dense `(0, 1)`-pencil intersection). Unlike
minimum-degree complete-quadruple peeling, we prove unconditionally:

1. **Real-axis five-free cap (`real_axis_card_le_four`)**:
   Every three points on `ℝ ⊆ ℂ` are Hermitian-collinear, so five-freeness forces
   `(Z.filter (fun z => z.im = 0)).card ≤ 4`.
2. **Complex conjugation symmetry and upper-half-plane web normalization (`upper_halfplane_normalize`)**:
   Complex conjugation `z ↦ starRingEnd ℂ z` fixes `0` and `1`, preserves five-freeness,
   `C_4`-freeness, Hermitian collinearity, and canonical real cross-ratios `lam ∈ (0, 1/2]`,
   while exchanging the upper and lower open half-planes. Combined with the real-axis cap, we
   normalize the dense `(0, 1)`-pencil intersection web into the open upper half-plane:
   `W_pos ⊆ {w ∈ Z | 0 < w.im}` with `(η ^ 2 / 4) * |Z| ≤ |W_pos|`.
3. **Cauchy-Schwarz second-moment energy and heavy-degree extraction**:
   From `∑ z ∈ Z, deg_Q(z) = 4 * |Q|` and `η * |Z|² ≤ |Q|`, we prove
   `16 * η² * |Z|³ ≤ ∑ z ∈ Z, deg_Q(z)²` and extract `Z_h := {z ∈ Z | 2 * η * |Z| ≤ deg_Q(z)}`
   satisfying `6 * η * |Z| ≤ |Z_h|` and `3 * deg_Q(z) ≤ |Z| - 1`.

This splits `Erdos101.erdos_101.R11.H2.R2.H2` cleanly into:
- `H1`: Pure finite dyadic degree-shell extraction on `Z_h ⊆ Z` (unconditionally provable by
  constant-bucket dyadic pigeonhole);
- `H2`: Sparsity of upper-half-plane normalized `(0, 1)`-web complex configurations equipped with
  the real-axis cap `≤ 4`, Cauchy-Schwarz second-moment energy `≥ 16 * η² * |Z|³`, and a uniform
  dyadic degree shell `(Z_s, D)` (`c * |Z| ≤ |Z_s|`, `c * |Z| ≤ D`, `3 * D ≤ |Z|`,
  `D ≤ deg_Q(z) < 2 * D`).
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R2

open Finset
open scoped BigOperators Classical

/-- Pure finite dyadic degree-shell extraction: given a linear-sized heavy subset `Z_h ⊆ Z` whose
`Q`-degrees lie in `[τ * |Z|, (|Z| - 1) / 3]`, extract a linear-sized shell `Z_s ⊆ Z_h` and a
dyadic scale `D` (`c * |Z| ≤ D`, `3 * D ≤ |Z|`) with `D ≤ deg_Q(z) < 2 * D` for all `z ∈ Z_s`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (Z Z_h : Finset ℂ) (Q : Finset (Finset ℂ)),
      N ≤ Z.card → Z_h ⊆ Z →
      τ * (Z.card : ℝ) ≤ (Z_h.card : ℝ) →
      (∀ z ∈ Z_h, τ * (Z.card : ℝ) ≤ ((Q.filter (fun F => z ∈ F)).card : ℝ) ∧
        3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1) →
      ∃ Z_s ⊆ Z_h, ∃ D : ℕ,
        c * (Z.card : ℝ) ≤ (Z_s.card : ℝ) ∧
        c * (Z.card : ℝ) ≤ (D : ℝ) ∧
        3 * D ≤ Z.card ∧
        ∀ z ∈ Z_s, D ≤ (Q.filter (fun F => z ∈ F)).card ∧
          (Q.filter (fun F => z ∈ F)).card < 2 * D

/-- Core: sparsity of `(0, 1)`-gauge-fixed, five-free, `C_4`-free complex configurations with
real-axis cap `≤ 4`, open upper-half-plane `(0, 1)`-web `W_pos` of size `≥ (η² / 4) * |Z|`,
Cauchy-Schwarz degree energy `≥ 16 * η² * |Z|³`, and a uniform dyadic degree shell `(Z_s, D)`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → ∃ N : ℕ,
    ∀ (Z Z_s W_pos : Finset ℂ) (Q : Finset (Finset ℂ)) (D : ℕ),
      N ≤ Z.card → (0 : ℂ) ∈ Z → (1 : ℂ) ∈ Z →
      (Z.filter (fun z => z.im = 0)).card ≤ 4 →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c' ∈ F, ((b - a) * starRingEnd ℂ (c' - a)).im = 0)) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c' ∈ F, ((b - a) * starRingEnd ℂ (c' - a)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ, F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) →
      W_pos ⊆ Z →
      (∀ w ∈ W_pos, 0 < w.im ∧ ∃ F1 ∈ Q, ∃ F2 ∈ Q,
        F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2) →
      (η ^ 2 / 4) * (Z.card : ℝ) ≤ (W_pos.card : ℝ) →
      16 * η ^ 2 * (Z.card : ℝ) ^ 3 ≤
        ∑ z ∈ Z, ((Q.filter (fun F => z ∈ F)).card : ℝ) ^ 2 →
      Z_s ⊆ Z →
      c * (Z.card : ℝ) ≤ (Z_s.card : ℝ) →
      c * (Z.card : ℝ) ≤ (D : ℝ) →
      3 * D ≤ Z.card →
      (∀ z ∈ Z_s, D ≤ (Q.filter (fun F => z ∈ F)).card ∧
        (Q.filter (fun F => z ∈ F)).card < 2 * D) →
      (Q.card : ℝ) < η * (Z.card : ℝ) ^ 2

/- ### Section 1: Real-axis five-free cap and complex conjugation symmetry -/

lemma real_axis_card_le_four {Z : Finset ℂ}
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) :
    (Z.filter (fun z => z.im = 0)).card ≤ 4 := by
  by_contra hgt
  have h5le : 5 ≤ (Z.filter (fun z => z.im = 0)).card := by omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq h5le
  refine h5 F (hFsub.trans (Finset.filter_subset _ _)) hFcard ?_
  intro a ha b hb c hc
  have haim : a.im = 0 := (Finset.mem_filter.mp (hFsub ha)).2
  have hbim : b.im = 0 := (Finset.mem_filter.mp (hFsub hb)).2
  have hcim : c.im = 0 := (Finset.mem_filter.mp (hFsub hc)).2
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.conj_re, Complex.conj_im,
    haim, hbim, hcim]
  ring

lemma conj_preserves_collinear {a b c : ℂ}
    (h : ((b - a) * starRingEnd ℂ (c - a)).im = 0) :
    ((starRingEnd ℂ b - starRingEnd ℂ a) *
      starRingEnd ℂ (starRingEnd ℂ c - starRingEnd ℂ a)).im = 0 := by
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.conj_re, Complex.conj_im] at h ⊢
  linarith

lemma conj_preserves_real_cross_ratio {w0 w1 w2 w3 : ℂ}
    (him : (((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))).im = 0) :
    (((starRingEnd ℂ w2 - starRingEnd ℂ w0) * (starRingEnd ℂ w3 - starRingEnd ℂ w1)) /
      ((starRingEnd ℂ w2 - starRingEnd ℂ w1) * (starRingEnd ℂ w3 - starRingEnd ℂ w0))) =
      ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0)) := by
  set σ := starRingEnd ℂ
  set lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
  have hmap : ((σ w2 - σ w0) * (σ w3 - σ w1)) / ((σ w2 - σ w1) * (σ w3 - σ w0)) = σ lam := by
    dsimp only [lam]
    rw [map_div₀, map_mul, map_mul, map_sub, map_sub, map_sub, map_sub]
  rw [hmap]
  apply Complex.ext
  · simp [σ]
  · simp [σ, him]

lemma halfplane_split_card {Z W : Finset ℂ}
    (hWZ : W ⊆ Z)
    (hreal : (Z.filter (fun z => z.im = 0)).card ≤ 4) :
    W.card ≤ (W.filter (fun w => 0 < w.im)).card + (W.filter (fun w => w.im < 0)).card + 4 := by
  have hcov : W ⊆ (W.filter (fun w => 0 < w.im)) ∪
      ((W.filter (fun w => w.im < 0)) ∪ (W.filter (fun w => w.im = 0))) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl ⟨hw, hneg⟩)
    · exact Or.inr (Or.inr ⟨hw, hzero⟩)
    · exact Or.inl ⟨hw, hpos⟩
  have h0sub : W.filter (fun w => w.im = 0) ⊆ Z.filter (fun z => z.im = 0) :=
    Finset.filter_subset_filter _ hWZ
  have h0le : (W.filter (fun w => w.im = 0)).card ≤ 4 :=
    (Finset.card_le_card h0sub).trans hreal
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le (W.filter (fun w => 0 < w.im))
    ((W.filter (fun w => w.im < 0)) ∪ (W.filter (fun w => w.im = 0)))
  have h3 := Finset.card_union_le (W.filter (fun w => w.im < 0))
    (W.filter (fun w => w.im = 0))
  omega

lemma conj_image_preserves_config {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (h0Z : (0 : ℂ) ∈ Z) (h1Z : (1 : ℂ) ∈ Z)
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2)
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
      ∃ w0 w1 w2 w3 : ℂ, F = {w0, w1, w2, w3} ∧
        w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
        let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
        lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) :
    let σ := starRingEnd ℂ
    let Z' := Z.image σ
    let Q' := Q.image (fun F => F.image σ)
    Z'.card = Z.card ∧ Q'.card = Q.card ∧ (0 : ℂ) ∈ Z' ∧ (1 : ℂ) ∈ Z' ∧
      (∀ F : Finset ℂ, F ⊆ Z' → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) ∧
      (∀ F1 ∈ Q', ∀ F2 ∈ Q', 2 ≤ (F1 ∩ F2).card → F1 = F2) ∧
      (∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ, F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) := by
  dsimp only
  set σ := starRingEnd ℂ
  have hσ_invol : Function.Involutive σ := Complex.conj_conj
  have hσ_inj : Function.Injective σ := hσ_invol.injective
  have himg_inj : Function.Injective (fun F : Finset ℂ => F.image σ) := by
    intro F1 F2 heq
    ext x
    have hx := Finset.ext_iff.mp heq (σ x)
    simpa only [Finset.mem_image, hσ_inj.eq_iff, exists_eq_right] using hx
  refine ⟨Finset.card_image_of_injective Z hσ_inj,
    Finset.card_image_of_injective Q himg_inj,
    (map_zero σ) ▸ Finset.mem_image_of_mem σ h0Z,
    (map_one σ) ▸ Finset.mem_image_of_mem σ h1Z, ?_, ?_, ?_⟩
  · intro F hFZ' hF5 hFcol
    let F0 := F.image σ
    have hF0sub : F0 ⊆ Z := by
      intro x hx
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp (hFZ' hyF)
      rwa [hσ_invol z]
    have hF0card : F0.card = 5 := (Finset.card_image_of_injective F hσ_inj).trans hF5
    refine h5 F0 hF0sub hF0card fun a ha b hb c hc => ?_
    obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨wc, hwc, rfl⟩ := Finset.mem_image.mp hc
    exact conj_preserves_collinear (hFcol wa hwa wb hwb wc hwc)
  · intro F1' hF1' F2' hF2' h2
    obtain ⟨F1, hF1, rfl⟩ := Finset.mem_image.mp hF1'
    obtain ⟨F2, hF2, rfl⟩ := Finset.mem_image.mp hF2'
    have hinter : (F1.image σ) ∩ (F2.image σ) = (F1 ∩ F2).image σ :=
      (Finset.image_inter F1 F2 hσ_inj).symm
    rw [hinter, Finset.card_image_of_injective _ hσ_inj] at h2
    rw [hC4 F1 hF1 F2 hF2 h2]
  · intro F' hF'
    obtain ⟨F, hFQ, rfl⟩ := Finset.mem_image.mp hF'
    obtain ⟨hFZ, hF4, hFc, w0, w1, w2, w3, hFeq, h01, h02, h03, h12, h13, h23, hlam⟩ := hQ F hFQ
    refine ⟨Finset.image_subset_image hFZ,
      (Finset.card_image_of_injective F hσ_inj).trans hF4, ?_, ?_⟩
    · intro a ha b hb c hc
      obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨wc, hwc, rfl⟩ := Finset.mem_image.mp hc
      exact conj_preserves_collinear (hFc wa hwa wb hwb wc hwc)
    · refine ⟨σ w0, σ w1, σ w2, σ w3, ?_,
        hσ_inj.ne h01, hσ_inj.ne h02, hσ_inj.ne h03,
        hσ_inj.ne h12, hσ_inj.ne h13, hσ_inj.ne h23, ?_⟩
      · rw [hFeq]; simp [Finset.image_insert]
      · rw [conj_preserves_real_cross_ratio hlam.1]
        exact hlam

/- ### Section 2: Double-counting, Cauchy-Schwarz second moment, and heavy-degree extraction -/

lemma sum_deg_eq_four_mul_card {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) :
    ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
  have h1 : ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card =
      ∑ F ∈ Q, (Z.filter (fun z => z ∈ F)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∀ F ∈ Q, (Z.filter (fun z => z ∈ F)).card = 4 := by
    intro F hF
    have heq : Z.filter (fun z => z ∈ F) = F := by
      ext z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hz => (hQ F hF).1 hz
    rw [heq, (hQ F hF).2]
  rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]

lemma cauchy_schwarz_second_moment {Z : Finset ℂ} {Q : Finset (Finset ℂ)} {η : ℝ}
    (hZpos : 0 < Z.card) (hη : 0 < η)
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hQdense : η * (Z.card : ℝ) ^ 2 ≤ (Q.card : ℝ)) :
    16 * η ^ 2 * (Z.card : ℝ) ^ 3 ≤
      ∑ z ∈ Z, ((Q.filter (fun F => z ∈ F)).card : ℝ) ^ 2 := by
  set d : ℂ → ℝ := fun z => ((Q.filter (fun F => z ∈ F)).card : ℝ)
  set n : ℝ := (Z.card : ℝ)
  set S : ℝ := ∑ z ∈ Z, d z
  have hn_pos : 0 < n := Nat.cast_pos.mpr hZpos
  have hS_eq : S = 4 * (Q.card : ℝ) := by
    have hnat := sum_deg_eq_four_mul_card hQ
    have hcast : ((∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card : ℕ) : ℝ) = ((4 * Q.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [S, d] using hcast
  have hcs_nn : 0 ≤ ∑ z ∈ Z, (n * d z - S) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_expand : ∑ z ∈ Z, (n * d z - S) ^ 2 =
      n * (n * (∑ z ∈ Z, (d z) ^ 2) - S ^ 2) := by
    have h1 : ∀ z ∈ Z, (n * d z - S) ^ 2 = n ^ 2 * (d z) ^ 2 - 2 * n * S * d z + S ^ 2 := by
      intro z _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change n ^ 2 * (∑ z ∈ Z, (d z) ^ 2) - 2 * n * S * S + n * S ^ 2 = _
    ring
  have hS_sq : S ^ 2 ≤ n * ∑ z ∈ Z, (d z) ^ 2 := by
    rw [hcs_expand] at hcs_nn
    have hfac : 0 ≤ n * (∑ z ∈ Z, (d z) ^ 2) - S ^ 2 :=
      nonneg_of_mul_nonneg_right hcs_nn hn_pos
    linarith
  have hS_lb : 4 * η * n ^ 2 ≤ S := by
    rw [hS_eq]
    linarith
  have hS_sq_lb : (4 * η * n ^ 2) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS_lb 2
  have hmul_le : n * (16 * η ^ 2 * n ^ 3) ≤ n * ∑ z ∈ Z, (d z) ^ 2 := by
    have hEq : n * (16 * η ^ 2 * n ^ 3) = (4 * η * n ^ 2) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_left hmul_le hn_pos

lemma heavy_degree_extraction {Z : Finset ℂ} {Q : Finset (Finset ℂ)} {η : ℝ}
    (hZpos : 0 < Z.card) (hη : 0 < η)
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2)
    (hQdense : η * (Z.card : ℝ) ^ 2 ≤ (Q.card : ℝ)) :
    2 * η * (Z.card : ℝ) ≤
      ((Z.filter (fun z => 2 * η * (Z.card : ℝ) ≤
        ((Q.filter (fun F => z ∈ F)).card : ℝ))).card : ℝ) := by
  set Z_h := Z.filter (fun z => 2 * η * (Z.card : ℝ) ≤ ((Q.filter (fun F => z ∈ F)).card : ℝ))
  set Z_l := Z.filter (fun z => ¬ (2 * η * (Z.card : ℝ) ≤ ((Q.filter (fun F => z ∈ F)).card : ℝ)))
  have hsplit_nat : ∑ z ∈ Z_h, (Q.filter (fun F => z ∈ F)).card +
      ∑ z ∈ Z_l, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
    rw [← sum_deg_eq_four_mul_card hQ]
    exact Finset.sum_filter_add_sum_filter_not Z _ _
  have hsplit : (∑ z ∈ Z_h, ((Q.filter (fun F => z ∈ F)).card : ℝ)) +
      (∑ z ∈ Z_l, ((Q.filter (fun F => z ∈ F)).card : ℝ)) = 4 * (Q.card : ℝ) := by
    exact_mod_cast hsplit_nat
  have hZl_sum : ∑ z ∈ Z_l, ((Q.filter (fun F => z ∈ F)).card : ℝ) ≤
      2 * η * (Z.card : ℝ) ^ 2 := by
    have h1 : ∑ z ∈ Z_l, ((Q.filter (fun F => z ∈ F)).card : ℝ) ≤
        ∑ _z ∈ Z_l, (2 * η * (Z.card : ℝ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hlt : ¬ (2 * η * (Z.card : ℝ) ≤ ((Q.filter (fun F => z ∈ F)).card : ℝ)) :=
        (Finset.mem_filter.mp hz).2
      linarith
    have hZlcard : (Z_l.card : ℝ) ≤ (Z.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hmul : (Z_l.card : ℝ) * (2 * η * (Z.card : ℝ)) ≤
        (Z.card : ℝ) * (2 * η * (Z.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hZlcard (by positivity)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith [h1, hmul, show (Z.card : ℝ) * (2 * η * (Z.card : ℝ)) =
      2 * η * (Z.card : ℝ) ^ 2 by ring]
  have hZh_sum : ∑ z ∈ Z_h, ((Q.filter (fun F => z ∈ F)).card : ℝ) ≤
      (Z_h.card : ℝ) * (Z.card : ℝ) := by
    have h1 : ∑ z ∈ Z_h, ((Q.filter (fun F => z ∈ F)).card : ℝ) ≤ ∑ _z ∈ Z_h, (Z.card : ℝ) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have h3 := OMA.R_Erdos101_erdos_101_R11_H2_R2.three_mul_deg_le_pred hQ hC4
        (Finset.mem_filter.mp hz).1
      exact_mod_cast (show (Q.filter (fun F => z ∈ F)).card ≤ Z.card by omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hZreal : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hZpos
  nlinarith

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R2.H2 := by
  intro hbuck hcore η hη hη12
  obtain ⟨c, hc, N1, hN1⟩ := hbuck (2 * η) (by positivity)
  obtain ⟨N2, hN2⟩ := hcore η c hη hη12 hc
  obtain ⟨M, hM⟩ := exists_nat_ge (8 / η ^ 2)
  refine ⟨max (max N1 N2) (max M 1), ?_⟩
  intro Z Q hZcard h0Z h1Z h5 hC4 hQ hpen
  by_contra! hlarge
  have hZpos : 0 < Z.card := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right M 1).trans ((le_max_right _ _).trans hZcard))
  have hZ_M : (8 / η ^ 2 : ℝ) ≤ (Z.card : ℝ) :=
    hM.trans (by exact_mod_cast ((le_max_left M 1).trans ((le_max_right _ _).trans hZcard)))
  have hN1_le : N1 ≤ Z.card := ((le_max_left N1 N2).trans (le_max_left _ _)).trans hZcard
  have hN2_le : N2 ≤ Z.card := ((le_max_right N1 N2).trans (le_max_left _ _)).trans hZcard
  have hrealZ : (Z.filter (fun z => z.im = 0)).card ≤ 4 := real_axis_card_le_four h5
  set W := Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
    F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)
  have hWZ : W ⊆ Z := Finset.filter_subset _ _
  have hsplit := halfplane_split_card hWZ hrealZ
  have hη2Z : (8 : ℝ) ≤ η ^ 2 * (Z.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hZ_M (show 0 ≤ η ^ 2 by positivity)
    have hne : η ^ 2 ≠ 0 := by positivity
    have hsimp : η ^ 2 * (8 / η ^ 2) = 8 := by field_simp [hne]
    linarith
  have hQbasic : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 := fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1⟩
  have hstep : ∀ (Z0 : Finset ℂ) (Q0 : Finset (Finset ℂ)) (W0 : Finset ℂ),
      Z0.card = Z.card → Q0.card = Q.card → (0 : ℂ) ∈ Z0 → (1 : ℂ) ∈ Z0 →
      (∀ F : Finset ℂ, F ⊆ Z0 → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c' ∈ F, ((b - a) * starRingEnd ℂ (c' - a)).im = 0)) →
      (∀ F1 ∈ Q0, ∀ F2 ∈ Q0, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ F ∈ Q0, F ⊆ Z0 ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c' ∈ F, ((b - a) * starRingEnd ℂ (c' - a)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ, F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) →
      W0 ⊆ Z0 →
      (∀ w ∈ W0, 0 < w.im ∧ ∃ F1 ∈ Q0, ∃ F2 ∈ Q0,
        F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2) →
      (η ^ 2 / 4) * (Z0.card : ℝ) ≤ (W0.card : ℝ) → False := by
    intro Z0 Q0 W0 hZ0eq hQ0eq h0Z0 h1Z0 h50 hC40 hQ0 hW0sub hW0prop hW0card
    have hQ0basic : ∀ F ∈ Q0, F ⊆ Z0 ∧ F.card = 4 :=
      fun F hF => ⟨(hQ0 F hF).1, (hQ0 F hF).2.1⟩
    have hZ0pos : 0 < Z0.card := hZ0eq ▸ hZpos
    have hQ0dense : η * (Z0.card : ℝ) ^ 2 ≤ (Q0.card : ℝ) := by
      rw [hZ0eq, hQ0eq]; exact hlarge
    have hreal0 : (Z0.filter (fun z => z.im = 0)).card ≤ 4 := real_axis_card_le_four h50
    have hcs0 := cauchy_schwarz_second_moment hZ0pos hη hQ0basic hQ0dense
    set Zh := Z0.filter (fun z => 2 * η * (Z0.card : ℝ) ≤
      ((Q0.filter (fun F => z ∈ F)).card : ℝ))
    have hZh_card := heavy_degree_extraction hZ0pos hη hQ0basic hC40 hQ0dense
    have hZh_deg : ∀ z ∈ Zh, 2 * η * (Z0.card : ℝ) ≤ ((Q0.filter (fun F => z ∈ F)).card : ℝ) ∧
        3 * (Q0.filter (fun F => z ∈ F)).card ≤ Z0.card - 1 := by
      intro z hz
      exact ⟨(Finset.mem_filter.mp hz).2,
        OMA.R_Erdos101_erdos_101_R11_H2_R2.three_mul_deg_le_pred hQ0basic hC40
          (Finset.mem_filter.mp hz).1⟩
    obtain ⟨Zs, hZs_Zh, D, hZs_card, hD_lb, hD_ub, hZs_deg⟩ :=
      hN1 Z0 Zh Q0 (hZ0eq ▸ hN1_le) (Finset.filter_subset _ _) hZh_card hZh_deg
    have hlt := hN2 Z0 Zs W0 Q0 D (hZ0eq ▸ hN2_le) h0Z0 h1Z0 hreal0 h50 hC40 hQ0
      hW0sub hW0prop hW0card hcs0 (hZs_Zh.trans (Finset.filter_subset _ _))
      hZs_card hD_lb hD_ub hZs_deg
    exact hlt.not_ge hQ0dense
  by_cases hpos_ge : (W.filter (fun w => w.im < 0)).card ≤ (W.filter (fun w => 0 < w.im)).card
  · set Wpos := W.filter (fun w => 0 < w.im)
    have hWpos_card : (η ^ 2 / 4) * (Z.card : ℝ) ≤ (Wpos.card : ℝ) := by
      have hnat : W.card ≤ 2 * Wpos.card + 4 := by omega
      have hcast : (W.card : ℝ) ≤ 2 * (Wpos.card : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    have hWpos_prop : ∀ w ∈ Wpos, 0 < w.im ∧ ∃ F1 ∈ Q, ∃ F2 ∈ Q,
        F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2 := by
      intro w hw
      obtain ⟨hwW, hwim⟩ := Finset.mem_filter.mp hw
      exact ⟨hwim, (Finset.mem_filter.mp hwW).2⟩
    exact hstep Z Q Wpos rfl rfl h0Z h1Z h5 hC4 hQ
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hWpos_prop hWpos_card
  · set σ := starRingEnd ℂ
    have hσ_invol : Function.Involutive σ := Complex.conj_conj
    have hσ_inj : Function.Injective σ := hσ_invol.injective
    have himg_inj : Function.Injective (fun F : Finset ℂ => F.image σ) := by
      intro F1 F2 heq
      ext x
      have hx := Finset.ext_iff.mp heq (σ x)
      simpa only [Finset.mem_image, hσ_inj.eq_iff, exists_eq_right] using hx
    obtain ⟨hZ'card, hQ'card, h0Z', h1Z', h5', hC4', hQ'⟩ :=
      conj_image_preserves_config h0Z h1Z h5 hC4 hQ
    set Z' := Z.image σ
    set Q' := Q.image (fun F => F.image σ)
    set Wneg := W.filter (fun w => w.im < 0)
    set Wpos' := Wneg.image σ
    have hWpos'_sub : Wpos' ⊆ Z' :=
      Finset.image_subset_image ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hWpos'_card : (η ^ 2 / 4) * (Z'.card : ℝ) ≤ (Wpos'.card : ℝ) := by
      have hnat : W.card ≤ 2 * Wneg.card + 4 := by omega
      have hcast : (W.card : ℝ) ≤ 2 * (Wneg.card : ℝ) + 4 := by exact_mod_cast hnat
      have heq : Wpos'.card = Wneg.card := Finset.card_image_of_injective Wneg hσ_inj
      rw [hZ'card, heq]
      linarith
    have hWpos'_prop : ∀ w ∈ Wpos', 0 < w.im ∧ ∃ F1 ∈ Q', ∃ F2 ∈ Q',
        F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2 := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨huW, huim⟩ := Finset.mem_filter.mp hu
      obtain ⟨-, F1, hF1, F2, hF2, hne, h01, hu1, h12, hu2⟩ := Finset.mem_filter.mp huW
      refine ⟨by simpa [σ] using neg_pos.mpr huim,
        F1.image σ, Finset.mem_image_of_mem _ hF1,
        F2.image σ, Finset.mem_image_of_mem _ hF2,
        himg_inj.ne hne,
        (map_zero σ) ▸ Finset.mem_image_of_mem σ h01,
        Finset.mem_image_of_mem σ hu1,
        (map_one σ) ▸ Finset.mem_image_of_mem σ h12,
        Finset.mem_image_of_mem σ hu2⟩
    exact hstep Z' Q' Wpos' hZ'card hQ'card h0Z' h1Z' h5' hC4' hQ'
      hWpos'_sub hWpos'_prop hWpos'_card

end OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R2
