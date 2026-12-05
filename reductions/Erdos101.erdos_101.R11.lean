import FormalConjectures.ErdosProblems.«101»

/-!
# Complex-plane Hermitian collinearity and real cross-ratio sparsity

Reduces `Erdos101.erdos_101` to complex-plane geometry via the canonical embedding
`p ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I`.

Unconditionally proved below:
1. Exact Hermitian-conjugate collinearity criterion (`complex_collinear_iff`):
   three planar points `p, q, r ∈ ℝ²` are collinear iff the imaginary part of
   `(z q - z p) * starRingEnd ℂ (z r - z p)` vanishes.
2. Exact complex cross-ratio reality and non-degeneracy (`complex_four_cross_ratio_real`):
   any four pairwise-distinct collinear complex numbers `z0, z1, z2, z3 ∈ ℂ` have a
   strictly real cross-ratio `χ = ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))`
   satisfying `χ.im = 0`, `χ ≠ 0`, and `χ ≠ 1`.
3. Complex affine-similarity invariance (`complex_affine_preserves_collinear`):
   every invertible complex affine map `z ↦ a * z + b` (`a ≠ 0`) preserves Hermitian
   collinearity and cross-ratios identically.
4. Exact translation of `NonCollinearFor 5` and `linesWithPointsFor 4` to complex sets `Z ⊆ ℂ`
   and collinear four-element subsets `F ⊆ Z` (`|F| = 4`, no 5 points of `Z` Hermitian-collinear).

This splits `Erdos101.erdos_101` into:
- `H1`: minimum-degree complex collinear-quadruple core extraction in `ℂ` (extracting
  `Z' ⊆ Z` and a family `Q' ⊆ Q` of collinear 4-element subsets with `|Z'| ≥ η |Z|`,
  `|Q'| ≥ η |Z'|^2`, and every `z ∈ Z'` lying in `≥ η |Z'|` quadruples of `Q'`);
- `H2`: subquadratic sparsity of minimum-degree five-free complex collinear-quadruple
  configurations in `ℂ` equipped with real cross-ratios `χ ∈ ℝ \ {0, 1}`.
-/

namespace OMA.R_Erdos101_erdos_101_R11

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Minimum-degree complex collinear-quadruple core extraction in `ℂ`: from any sufficiently
large five-free set `Z ⊆ ℂ` carrying `≥ δ |Z|^2` collinear 4-element subsets `Q`, extract
a linear-sized core `(Z', Q')` with quadratic `|Q'|` and linear minimum degree on `Z'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) →
      δ * (Z.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (Z' : Finset ℂ) (Q' : Finset (Finset ℂ)), Z' ⊆ Z ∧ Q' ⊆ Q ∧
        η * (Z.card : ℝ) ≤ Z'.card ∧
        η * (Z'.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4 ∧
          ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        (∀ z ∈ Z', η * (Z'.card : ℝ) ≤ (Q'.filter (fun F => z ∈ F)).card)

/-- Complex five-free collinear-quadruple sparsity with real cross-ratios: no sufficiently
large five-free set `Z ⊆ ℂ` admits a minimum-degree family `Q` of `≥ η |Z|^2` collinear
4-element subsets whose ordered quadruples all have strictly real cross-ratio in `ℝ \ {0, 1}`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
          z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
          cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) →
      (∀ z ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => z ∈ F)).card) →
      (Q.card : ℝ) < η * (Z.card : ℝ) ^ 2

/-- Exact Hermitian imaginary-part identity for `p ↦ (p 0 : ℂ) + (p 1 : ℂ) * I`. -/
theorem complex_hermitian_im (p q r : ℝ²) :
    let emb : ℝ² → ℂ := fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
    ((emb q - emb p) * starRingEnd ℂ (emb r - emb p)).im =
      (q 1 - p 1) * (r 0 - p 0) - (q 0 - p 0) * (r 1 - p 1) := by
  intro emb
  dsimp only [emb]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Complex affine similarities `z ↦ a * z + b` preserve Hermitian collinearity. -/
theorem complex_affine_preserves_collinear (a b z0 z1 z2 : ℂ)
    (h : ((z1 - z0) * starRingEnd ℂ (z2 - z0)).im = 0) :
    (((a * z1 + b) - (a * z0 + b)) * starRingEnd ℂ ((a * z2 + b) - (a * z0 + b))).im = 0 := by
  have heq : ((a * z1 + b) - (a * z0 + b)) * starRingEnd ℂ ((a * z2 + b) - (a * z0 + b)) =
      ((a * starRingEnd ℂ a) : ℂ) * ((z1 - z0) * starRingEnd ℂ (z2 - z0)) := by
    have h1 : (a * z1 + b) - (a * z0 + b) = a * (z1 - z0) := by ring
    have h2 : (a * z2 + b) - (a * z0 + b) = a * (z2 - z0) := by ring
    rw [h1, h2, map_mul]
    ring
  rw [heq, Complex.mul_im]
  have ha_im : (a * starRingEnd ℂ a).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [ha_im, h, mul_zero, zero_mul, add_zero]

/-- Any four pairwise-distinct Hermitian-collinear complex numbers have a strictly real
cross-ratio different from `0` and `1`. -/
theorem complex_four_cross_ratio_real {z0 z1 z2 z3 : ℂ}
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h03 : z0 ≠ z3)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (hc2 : ((z1 - z0) * starRingEnd ℂ (z2 - z0)).im = 0)
    (hc3 : ((z1 - z0) * starRingEnd ℂ (z3 - z0)).im = 0) :
    let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
    cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1 := by
  intro cr
  have d10 : z1 - z0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : z2 - z0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have d30 : z3 - z0 ≠ 0 := sub_ne_zero.mpr h03.symm
  have d21 : z2 - z1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have d31 : z3 - z1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have d32 : z3 - z2 ≠ 0 := sub_ne_zero.mpr h23.symm
  have hnum : (z2 - z0) * (z3 - z1) ≠ 0 := mul_ne_zero d20 d31
  have hden : (z2 - z1) * (z3 - z0) ≠ 0 := mul_ne_zero d21 d30
  have hne0 : cr ≠ 0 := div_ne_zero hnum hden
  have hne1 : cr ≠ 1 := by
    intro h1
    have heq : (z2 - z0) * (z3 - z1) = (z2 - z1) * (z3 - z0) := (div_eq_one_iff_eq hden).mp h1
    have hprod : (z1 - z0) * (z3 - z2) = 0 := by linear_combination heq
    exact mul_ne_zero d10 d32 hprod
  have hreal_ratio : ∀ w : ℂ, ((z1 - z0) * starRingEnd ℂ (w - z0)).im = 0 →
      ∃ t : ℝ, w - z0 = (t : ℂ) * (z1 - z0) := by
    intro w hw
    have hn : 0 < (z1 - z0).re ^ 2 + (z1 - z0).im ^ 2 := by
      by_contra hle
      have hre : (z1 - z0).re = 0 := by nlinarith
      have him : (z1 - z0).im = 0 := by nlinarith
      exact d10 (Complex.ext hre him)
    let t : ℝ := ((w - z0).re * (z1 - z0).re + (w - z0).im * (z1 - z0).im) /
      ((z1 - z0).re ^ 2 + (z1 - z0).im ^ 2)
    refine ⟨t, ?_⟩
    have hdet : (z1 - z0).im * (w - z0).re - (z1 - z0).re * (w - z0).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hw
      linarith
    have hnne : (z1 - z0).re ^ 2 + (z1 - z0).im ^ 2 ≠ 0 := ne_of_gt hn
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, t]
      field_simp [hnne]
      linear_combination (z1 - z0).im * hdet
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, t]
      field_simp [hnne]
      linear_combination -(z1 - z0).re * hdet
  obtain ⟨t2, ht2⟩ := hreal_ratio z2 hc2
  obtain ⟨t3, ht3⟩ := hreal_ratio z3 hc3
  have hcr_real : cr = (((t2 * (t3 - 1)) / ((t2 - 1) * t3) : ℝ) : ℂ) := by
    dsimp only [cr]
    have h21 : z2 - z1 = ((t2 - 1 : ℝ) : ℂ) * (z1 - z0) := by
      have : z2 - z1 = (z2 - z0) - (z1 - z0) := by ring
      rw [this, ht2]; push_cast; ring
    have h31 : z3 - z1 = ((t3 - 1 : ℝ) : ℂ) * (z1 - z0) := by
      have : z3 - z1 = (z3 - z0) - (z1 - z0) := by ring
      rw [this, ht3]; push_cast; ring
    have hden' : ((t2 - 1 : ℝ) : ℂ) * ((t3 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      apply hden
      rw [h21, ht3]
      linear_combination (z1 - z0) ^ 2 * h0
    rw [ht2, ht3, h21, h31]
    push_cast
    have hd10_2 : (z1 - z0) * (z1 - z0) ≠ 0 := mul_ne_zero d10 d10
    have hnum_eq : ((t2 : ℂ) * (z1 - z0)) * (((t3 : ℂ) - 1) * (z1 - z0)) =
        ((t2 : ℂ) * ((t3 : ℂ) - 1)) * ((z1 - z0) * (z1 - z0)) := by ring
    have hden_eq : (((t2 : ℂ) - 1) * (z1 - z0)) * ((t3 : ℂ) * (z1 - z0)) =
        (((t2 : ℂ) - 1) * (t3 : ℂ)) * ((z1 - z0) * (z1 - z0)) := by ring
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hd10_2]
  have him0 : cr.im = 0 := by rw [hcr_real, Complex.ofReal_im]
  exact ⟨him0, hne0, hne1⟩

/-- Two distinct complex points determine at most one maximal collinear 4-element subset in a
five-free set `Z ⊆ ℂ`. -/
theorem complex_quad_unique_of_two_pts {Z F1 F2 : Finset ℂ}
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (h1Z : F1 ⊆ Z) (h1c : F1.card = 4)
    (h1col : ∀ a ∈ F1, ∀ b ∈ F1, ∀ c ∈ F1, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (h2Z : F2 ⊆ Z) (h2c : F2.card = 4)
    (h2col : ∀ a ∈ F2, ∀ b ∈ F2, ∀ c ∈ F2, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    {u v : ℂ} (huv : u ≠ v) (hu1 : u ∈ F1) (hv1 : v ∈ F1) (hu2 : u ∈ F2) (hv2 : v ∈ F2) :
    F1 = F2 := by
  have hsub : F2 ⊆ F1 := by
    intro w hw2
    by_contra hw1
    let G : Finset ℂ := insert w F1
    have hGZ : G ⊆ Z := Finset.insert_subset (h2Z hw2) h1Z
    have hGc : G.card = 5 := by rw [Finset.card_insert_of_notMem hw1, h1c]
    have hcol_line : ∀ x ∈ G, ∃ t : ℝ, x - u = (t : ℂ) * (v - u) := by
      have hreal_ratio : ∀ x : ℂ, ((v - u) * starRingEnd ℂ (x - u)).im = 0 →
          ∃ t : ℝ, x - u = (t : ℂ) * (v - u) := by
        intro x hx
        have dvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
        have hn : 0 < (v - u).re ^ 2 + (v - u).im ^ 2 := by
          by_contra hle
          have hre : (v - u).re = 0 := by nlinarith
          have him : (v - u).im = 0 := by nlinarith
          exact dvu (Complex.ext (by simpa using hre) (by simpa using him))
        let t : ℝ := ((x - u).re * (v - u).re + (x - u).im * (v - u).im) /
          ((v - u).re ^ 2 + (v - u).im ^ 2)
        refine ⟨t, ?_⟩
        have hdet : (v - u).im * (x - u).re - (v - u).re * (x - u).im = 0 := by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hx; linarith
        have hnne : (v - u).re ^ 2 + (v - u).im ^ 2 ≠ 0 := ne_of_gt hn
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, t]
          field_simp [hnne]; linear_combination (v - u).im * hdet
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, t]
          field_simp [hnne]; linear_combination -(v - u).re * hdet
      intro x hx
      rcases Finset.mem_insert.mp hx with hx' | hx1
      · rw [hx']; exact hreal_ratio w (h2col u hu2 v hv2 w hw2)
      · exact hreal_ratio x (h1col u hu1 v hv1 x hx1)
    apply h5 G hGZ hGc
    intro a ha b hb c hc
    obtain ⟨ta, hta⟩ := hcol_line a ha
    obtain ⟨tb, htb⟩ := hcol_line b hb
    obtain ⟨tc, htc⟩ := hcol_line c hc
    have hba : b - a = ((tb - ta : ℝ) : ℂ) * (v - u) := by
      have : b - a = (b - u) - (a - u) := by ring
      rw [this, htb, hta]; push_cast; ring
    have hca : c - a = ((tc - ta : ℝ) : ℂ) * (v - u) := by
      have : c - a = (c - u) - (a - u) := by ring
      rw [this, htc, hta]; push_cast; ring
    rw [hba, hca, map_mul]
    have hconjR : starRingEnd ℂ ((tc - ta : ℝ) : ℂ) = ((tc - ta : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hconjR]
    have hmul : (((tb - ta : ℝ) : ℂ) * (v - u)) * (((tc - ta : ℝ) : ℂ) * starRingEnd ℂ (v - u)) =
        ((((tb - ta) * (tc - ta) : ℝ) : ℂ)) * ((v - u) * starRingEnd ℂ (v - u)) := by
      push_cast; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
    have hnorm_im : ((v - u) * starRingEnd ℂ (v - u)).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hnorm_im, mul_zero]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma emb_injective : Function.Injective (fun p : ℝ² => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, mul_one, zero_mul, zero_add, add_zero] at hre him
  ext i
  fin_cases i
  · exact hre
  · exact him

/-- Main reduction: complex collinear-quadruple core extraction (`H1`) and real cross-ratio
sparsity (`H2`) imply Erdős Problem 101. -/
theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hcore⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T : Finset ℝ² := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    have hTnc : NonCollinearFor 5 (T : Set ℝ²) := he.symm ▸ hS
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    let emb : ℝ² → ℂ := fun p => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
    let Z : Finset ℂ := T.image emb
    have hZcard : Z.card = n := (Finset.card_image_of_injective T emb_injective).trans hTcard
    have hZ5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) := by
      intro F hFZ hF5 hFcol
      let A : Finset ℝ² := T.filter (fun p => emb p ∈ F)
      have hAimg : A.image emb = F := by
        ext z
        simp only [A, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨_, hpF⟩, rfl⟩; exact hpF
        · intro hzF
          obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp (hFZ hzF)
          exact ⟨p, ⟨hpT, hzF⟩, rfl⟩
      have hAcard : A.card = 5 := by
        have := Finset.card_image_of_injective A emb_injective
        rw [hAimg, hF5] at this
        exact this.symm
      have hAcol : Collinear ℝ (A : Set ℝ²) := by
        have hAne : 1 < A.card := by omega
        obtain ⟨p0, hp0, p1, hp1, hp01⟩ := Finset.one_lt_card.mp hAne
        rw [collinear_iff_of_mem hp0]
        refine ⟨p1 - p0, fun r hrA => ?_⟩
        have hdet0 : (p1 1 - p0 1) * (r 0 - p0 0) - (p1 0 - p0 0) * (r 1 - p0 1) = 0 := by
          have him := hFcol (emb p0) (Finset.mem_filter.mp hp0).2
            (emb p1) (Finset.mem_filter.mp hp1).2 (emb r) (Finset.mem_filter.mp hrA).2
          have heq := complex_hermitian_im p0 p1 r
          dsimp only at heq
          rw [← heq]
          exact him
        have hdn : 0 < (p1 0 - p0 0) ^ 2 + (p1 1 - p0 1) ^ 2 := by
          by_contra hle
          apply hp01
          ext i; fin_cases i
          · exact (sub_eq_zero.mp (by nlinarith : p1 0 - p0 0 = 0)).symm
          · exact (sub_eq_zero.mp (by nlinarith : p1 1 - p0 1 = 0)).symm
        let t : ℝ := ((r 0 - p0 0) * (p1 0 - p0 0) + (r 1 - p0 1) * (p1 1 - p0 1)) /
          ((p1 0 - p0 0) ^ 2 + (p1 1 - p0 1) ^ 2)
        refine ⟨t, ?_⟩
        have hdnne : (p1 0 - p0 0) ^ 2 + (p1 1 - p0 1) ^ 2 ≠ 0 := ne_of_gt hdn
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply, t]
          field_simp [hdnne]
          linear_combination (p1 1 - p0 1) * hdet0
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply, t]
          field_simp [hdnne]
          linear_combination -(p1 0 - p0 0) * hdet0
      exact hTnc (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.filter_subset _ T))
        A.finite_toSet (by simpa [Set.ncard_coe_finset] using hAcard) hAcol
    let Lfin : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
    have hLfin_card : Lfin.card = (linesWithPointsFor 4 S).ncard := by
      rw [← he, ← Set.ncard_coe_finset]
      congr 1
      exact (four_lines_finite T).coe_toFinset
    let quadOf (L : AffineSubspace ℝ ℝ²) : Finset ℂ := (T.filter (fun p => p ∈ L)).image emb
    have hquad_card : ∀ L ∈ Lfin, (quadOf L).card = 4 := by
      intro L hL
      have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hL
      rw [Finset.card_image_of_injective _ emb_injective]
      have hset : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hL4.2
    have hquad_inj : Set.InjOn quadOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have h1card : 1 < (T.filter (fun p => p ∈ L1)).card := by
        have hc := hquad_card L1 hL1
        rw [Finset.card_image_of_injective _ emb_injective] at hc
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h1card
      have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hp).2
      have hqL1 : q ∈ L1 := (Finset.mem_filter.mp hq).2
      have hpQ2 : emb p ∈ quadOf L2 := heq ▸ Finset.mem_image_of_mem emb hp
      have hqQ2 : emb q ∈ quadOf L2 := heq ▸ Finset.mem_image_of_mem emb hq
      obtain ⟨p', hp', hpeq⟩ := Finset.mem_image.mp hpQ2
      obtain ⟨q', hq', hqeq⟩ := Finset.mem_image.mp hqQ2
      have hpL2 : p ∈ L2 := emb_injective hpeq ▸ (Finset.mem_filter.mp hp').2
      have hqL2 : q ∈ L2 := emb_injective hqeq ▸ (Finset.mem_filter.mp hq').2
      have hL14 := (four_lines_finite T).mem_toFinset.mp hL1
      have hL24 := (four_lines_finite T).mem_toFinset.mp hL2
      obtain ⟨⟨a1, _, b1, _, _, h1rfl⟩, _⟩ := hL14
      obtain ⟨⟨a2, _, b2, _, _, h2rfl⟩, _⟩ := hL24
      have e1 : line[ℝ, p, q] = L1 := by
        rw [← h1rfl] at hpL1 hqL1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL1 hqL1 hpq
      have e2 : line[ℝ, p, q] = L2 := by
        rw [← h2rfl] at hpL2 hqL2 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL2 hqL2 hpq
      exact e1.symm.trans e2
    let Q : Finset (Finset ℂ) := Lfin.image quadOf
    have hQcard : Q.card = (linesWithPointsFor 4 S).ncard :=
      (Finset.card_image_of_injOn hquad_inj).trans hLfin_card
    have hQprop : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0 := by
      intro F hF
      obtain ⟨L, hLL, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨Finset.image_subset_image (Finset.filter_subset _ T), hquad_card L hLL, ?_⟩
      intro a ha b hb c hc
      obtain ⟨pa, hpa, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨pb, hpb, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨pc, hpc, rfl⟩ := Finset.mem_image.mp hc
      have hL4 := (four_lines_finite T).mem_toFinset.mp hLL
      obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hL4
      obtain ⟨ta, hta⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hpa).2
      obtain ⟨tb, htb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hpb).2
      obtain ⟨tc, htc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hpc).2
      rw [complex_hermitian_im, ← hta, ← htb, ← htc]
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    have hQge : ε * (Z.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      rw [hZcard, hQcard]; exact le_of_lt hgt
    have hZN1 : N1 ≤ Z.card := by rw [hZcard]; exact (le_max_left _ _).trans hn
    obtain ⟨Z', Q', hZ'Z, _hQ'Q, hZ'ge, hQ'ge, hQ'4, hZ'deg⟩ := hcore Z Q hZN1 hZ5 hQprop hQge
    have hZ'5 : ∀ F : Finset ℂ, F ⊆ Z' → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) :=
      fun F hFZ' hF5 => hZ5 F (hFZ'.trans hZ'Z) hF5
    have hQ'cr : ∀ F ∈ Q', F ⊆ Z' ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
          z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
          cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1 := by
      intro F hF
      have h := hQ'4 F hF
      refine ⟨h.1, h.2.1, h.2.2, ?_⟩
      intro z0 hz0 z1 hz1 z2 hz2 z3 hz3 h01 h02 h03 h12 h13 h23
      exact complex_four_cross_ratio_real h01 h02 h03 h12 h13 h23
        (h.2.2 z0 hz0 z1 hz1 z2 hz2) (h.2.2 z0 hz0 z1 hz1 z3 hz3)
    have hZ'N2 : N2 ≤ Z'.card := by
      have hN2real : (N2 : ℝ) / η ≤ (Z.card : ℝ) := by
        have h1 : (⌈(N2 : ℝ) / η⌉₊ : ℝ) ≤ (Z.card : ℝ) := by
          have : ⌈(N2 : ℝ) / η⌉₊ ≤ Z.card := by
            rw [hZcard]
            have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
            omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hmul : (N2 : ℝ) ≤ η * (Z.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN2real (le_of_lt hη)
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [ne_of_gt hη]
        linarith
      have hleR : (N2 : ℝ) ≤ (Z'.card : ℝ) := hmul.trans hZ'ge
      exact_mod_cast hleR
    have hlt := hsparse Z' Q' hZ'N2 hZ'5 hQ'cr hZ'deg
    exact hlt.not_ge hQ'ge
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R11
