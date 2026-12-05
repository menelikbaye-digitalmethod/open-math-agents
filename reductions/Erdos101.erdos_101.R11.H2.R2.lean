import OMAReductions.R_Erdos101_erdos_101_R11

/-!
# Reduction of `Erdos101.erdos_101.R11.H2`: complex `C_4`-freeness, pair-packing threshold,
canonical cross-ratio in `(0, 1/2]`, and `(0, 1)`-pencil gauge fixing

Target `OMA.R_Erdos101_erdos_101_R11.H2` asks for subquadratic sparsity `(Q.card : ℝ) < η * Z.card^2`
of minimum-degree five-free complex collinear-quadruple configurations `(Z, Q)` in `ℂ`.

We prove unconditionally:
1. Complex `C_4`-free uniqueness (`complex_quad_unique_of_two_common`):
   in any five-free `Z ⊆ ℂ`, two Hermitian-collinear `4`-element subsets `F1, F2 ⊆ Z` sharing
   at least two distinct points must coincide (`F1 = F2`).
2. Pair-packing degree and global bounds (`three_mul_deg_le_pred`, `twelve_mul_Q_le`):
   `3 * deg_Q(z) ≤ Z.card - 1` for every `z ∈ Z`, and `12 * Q.card ≤ Z.card * (Z.card - 1)`.
   Hence `R11.H2` holds unconditionally whenever `1 / 12 ≤ η`.
3. Canonical `S_4`-orbit cross-ratio (`complex_cross_ratio_canonical`):
   every collinear `4`-element subset `F ∈ Q` admits an ordering `(w0, w1, w2, w3)` whose real
   cross-ratio `λ = ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))` lies in `(0, 1/2]`.
4. Complex affine gauge fixing (`complex_affine_preserves_cross_ratio`):
   mapping `z ↦ (z - z1) / (z2 - z1)` sends any chosen pair `(z1, z2)` to `(0, 1)` while
   preserving Hermitian collinearity, five-freeness, `C_4`-freeness, and all cross-ratios.

This splits `R11.H2` into:
- `H1`: dense pencil-intersection pair extraction (double counting `2`-paths through `w ∈ Z`):
  every sufficiently large `C_4`-free `4`-uniform configuration with minimum degree `≥ η |Z|`
  has two distinct points `z1 ≠ z2 ∈ Z` sharing `≥ η^2 * |Z|` common `Q`-neighbors via distinct
  quadruples `F1 ≠ F2`.
- `H2`: subquadratic sparsity for `0 < η < 1 / 12` on `(0, 1)`-gauge-fixed, five-free, `C_4`-free
  complex configurations with `≥ η^2 * |Z|` points lying in the `(0, 1)`-pencil intersection and
  canonical cross-ratios in `(0, 1/2]`.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R2

open OMA.R_Erdos101_erdos_101_R11
open scoped Classical Finset

/-- Dense pencil-intersection pair extraction: in any sufficiently large `C_4`-free 4-uniform
configuration `(Z, Q)` with minimum degree `≥ η |Z|`, there exist distinct `z1 ≠ z2 ∈ Z` with at
least `η^2 * |Z|` points `w ∈ Z` lying on a quadruple through `z1` and a distinct quadruple
through `z2`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ z ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => z ∈ F)).card) →
      ∃ z1 ∈ Z, ∃ z2 ∈ Z, z1 ≠ z2 ∧
        η ^ 2 * (Z.card : ℝ) ≤
          (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
            F1 ≠ F2 ∧ z1 ∈ F1 ∧ w ∈ F1 ∧ z2 ∈ F2 ∧ w ∈ F2)).card

/-- Core: subquadratic sparsity for `0 < η < 1 / 12` on `(0, 1)`-gauge-fixed, five-free,
`C_4`-free complex collinear-quadruple configurations with canonical cross-ratios in `(0, 1/2]`
and at least `η^2 * |Z|` points in the `(0, 1)`-pencil intersection. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (0 : ℂ) ∈ Z → (1 : ℂ) ∈ Z →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ,
          F = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2) →
      η ^ 2 * (Z.card : ℝ) ≤
        (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
          F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)).card →
      (Q.card : ℝ) < η * (Z.card : ℝ) ^ 2

/-- Three complex numbers lying on the same line through distinct `u ≠ v` are Hermitian-collinear. -/
lemma hermitian_collinear_on_line {u v a b c : ℂ} (huv : u ≠ v)
    (ha : ((a - u) * starRingEnd ℂ (v - u)).im = 0)
    (hb : ((b - u) * starRingEnd ℂ (v - u)).im = 0)
    (hc : ((c - u) * starRingEnd ℂ (v - u)).im = 0) :
    ((b - a) * starRingEnd ℂ (c - a)).im = 0 := by
  let d : ℂ := v - u
  have hdne : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hdpos : 0 < d.re ^ 2 + d.im ^ 2 := by
    by_contra hle
    apply hdne
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith
    · simp only [Complex.zero_im]; nlinarith
  have h1 : ((b - a) * starRingEnd ℂ d).im = 0 := by
    have heq : (b - a) * starRingEnd ℂ d =
        (b - u) * starRingEnd ℂ d - (a - u) * starRingEnd ℂ d := by ring
    rw [heq, Complex.sub_im, hb, ha, sub_self]
  have h2 : ((c - a) * starRingEnd ℂ d).im = 0 := by
    have heq : (c - a) * starRingEnd ℂ d =
        (c - u) * starRingEnd ℂ d - (a - u) * starRingEnd ℂ d := by ring
    rw [heq, Complex.sub_im, hc, ha, sub_self]
  have hid : ((b - a) * starRingEnd ℂ (c - a)).im * (d.re ^ 2 + d.im ^ 2) =
      ((b - a) * starRingEnd ℂ d).im * ((c - a) * starRingEnd ℂ d).re -
      ((b - a) * starRingEnd ℂ d).re * ((c - a) * starRingEnd ℂ d).im := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1, h2] at hid
  nlinarith

/-- In a five-free set `Z ⊆ ℂ`, two Hermitian-collinear 4-element subsets sharing ≥ 2 points
must coincide (`C_4`-freeness). -/
theorem complex_quad_unique_of_two_common {Z F1 F2 : Finset ℂ}
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0))
    (h1sub : F1 ⊆ Z) (h2sub : F2 ⊆ Z) (h1card : F1.card = 4) (h2card : F2.card = 4)
    (h1col : ∀ a ∈ F1, ∀ b ∈ F1, ∀ c ∈ F1, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (h2col : ∀ a ∈ F2, ∀ b ∈ F2, ∀ c ∈ F2, ((b - a) * starRingEnd ℂ (c - a)).im = 0)
    (hinter : 2 ≤ (F1 ∩ F2).card) :
    F1 = F2 := by
  by_contra hne
  have hnot_sub : ¬ F2 ⊆ F1 := fun h =>
    hne ((Finset.eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨w, hw2, hw1⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (F1 ∩ F2).card)
  obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
  have hsub5 : insert w F1 ⊆ Z := Finset.insert_subset (h2sub hw2) h1sub
  have hcard5 : (insert w F1).card = 5 := by
    rw [Finset.card_insert_of_notMem hw1, h1card]
  have hon : ∀ x ∈ insert w F1, ((x - u) * starRingEnd ℂ (v - u)).im = 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact h2col u hu2 x hw2 v hv2
    · exact h1col u hu1 x hx1 v hv1
  exact h5 (insert w F1) hsub5 hcard5 fun a ha b hb c hc =>
    hermitian_collinear_on_line huv (hon a ha) (hon b hb) (hon c hc)

/-- Point-degree pair-packing bound: `3 * deg_Q(z) ≤ |Z| - 1`. -/
theorem three_mul_deg_le_pred {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2)
    {z : ℂ} (hz : z ∈ Z) :
    3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1 := by
  let Qz := Q.filter (fun F => z ∈ F)
  let fib (F : Finset ℂ) : Finset ℂ := F.erase z
  have hsub : Qz.biUnion fib ⊆ Z.erase z := by
    intro x hx
    obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxne, hxF'⟩ := Finset.mem_erase.mp hxF
    exact Finset.mem_erase.mpr ⟨hxne, (hQ F (Finset.mem_filter.mp hF).1).1 hxF'⟩
  have hdisj : Set.PairwiseDisjoint (Qz : Set (Finset ℂ)) fib := by
    intro F1 hF1 F2 hF2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨hxne, hx1'⟩ := Finset.mem_erase.mp hx1
    obtain ⟨_, hx2'⟩ := Finset.mem_erase.mp hx2
    have hz1 : z ∈ F1 := (Finset.mem_filter.mp hF1).2
    have hz2 : z ∈ F2 := (Finset.mem_filter.mp hF2).2
    have hpair : ({z, x} : Finset ℂ) ⊆ F1 ∩ F2 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hz1, hz2⟩
      · exact Finset.mem_inter.mpr ⟨hx1', hx2'⟩
    have h2 : 2 ≤ (F1 ∩ F2).card := by
      calc 2 = ({z, x} : Finset ℂ).card := (Finset.card_pair hxne.symm).symm
        _ ≤ (F1 ∩ F2).card := Finset.card_le_card hpair
    exact hne (hC4 F1 (Finset.mem_filter.mp hF1).1 F2 (Finset.mem_filter.mp hF2).1 h2)
  have hfib : ∀ F ∈ Qz, (fib F).card = 3 := by
    intro F hF
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hF).2,
      (hQ F (Finset.mem_filter.mp hF).1).2]
  have hbi : (Qz.biUnion fib).card = 3 * Qz.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Qz.biUnion fib).card ≤ (Z.erase z).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hz] at hle
  exact hle

/-- Global pair-packing bound: `12 * |Q| ≤ |Z| * (|Z| - 1)`. -/
theorem twelve_mul_Q_le {Z : Finset ℂ} {Q : Finset (Finset ℂ)}
    (hQ : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4)
    (hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2) :
    12 * Q.card ≤ Z.card * (Z.card - 1) := by
  have hdouble : ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card := by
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
  calc 12 * Q.card
      = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card := by rw [hdouble]
    _ = ∑ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _z ∈ Z, (Z.card - 1) :=
        Finset.sum_le_sum fun z hz => three_mul_deg_le_pred hQ hC4 hz
    _ = Z.card * (Z.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Every 4-element set with real cross-ratio in `ℝ \ {0, 1}` admits an ordering whose cross-ratio
lies in `(0, 1/2]`. -/
theorem complex_cross_ratio_canonical {F : Finset ℂ} (hcard : F.card = 4)
    (hcr : ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
      z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
      let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
      cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) :
    ∃ w0 w1 w2 w3 : ℂ,
      F = {w0, w1, w2, w3} ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
      lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2 := by
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hc1 : (F.erase z0).card = 3 := by rw [Finset.card_erase_of_mem hz0, hcard]
  obtain ⟨z1, hz1e⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase z0).card)
  obtain ⟨h10, hz1⟩ := Finset.mem_erase.mp hz1e
  have hc2 : ((F.erase z0).erase z1).card = 2 := by rw [Finset.card_erase_of_mem hz1e, hc1]
  obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase z0).erase z1).card)
  obtain ⟨h21, hz2e1⟩ := Finset.mem_erase.mp hz2e
  obtain ⟨h20, hz2⟩ := Finset.mem_erase.mp hz2e1
  have hc3 : (((F.erase z0).erase z1).erase z2).card = 1 := by
    rw [Finset.card_erase_of_mem hz2e, hc2]
  obtain ⟨z3, hz3eq⟩ := Finset.card_eq_one.mp hc3
  have hz3e : z3 ∈ ((F.erase z0).erase z1).erase z2 := by rw [hz3eq]; exact Finset.mem_singleton_self z3
  obtain ⟨h32, hz3e2⟩ := Finset.mem_erase.mp hz3e
  obtain ⟨h31, hz3e1⟩ := Finset.mem_erase.mp hz3e2
  obtain ⟨h30, hz3⟩ := Finset.mem_erase.mp hz3e1
  have hF : F = {z0, z1, z2, z3} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hx0 : x = z0
      · exact Or.inl hx0
      · by_cases hx1 : x = z1
        · exact Or.inr (Or.inl hx1)
        · by_cases hx2 : x = z2
          · exact Or.inr (Or.inr (Or.inl hx2))
          · right; right; right
            have hmem : x ∈ ((F.erase z0).erase z1).erase z2 :=
              Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩⟩
            rw [hz3eq] at hmem
            exact Finset.mem_singleton.mp hmem
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have h01 : z0 ≠ z1 := h10.symm
  have h02 : z0 ≠ z2 := h20.symm
  have h03 : z0 ≠ z3 := h30.symm
  have h12 : z1 ≠ z2 := h21.symm
  have h13 : z1 ≠ z3 := h31.symm
  have h23 : z2 ≠ z3 := h32.symm
  let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
  obtain ⟨hcrim, hcr0, hcr1⟩ := hcr z0 hz0 z1 hz1 z2 hz2 z3 hz3 h01 h02 h03 h12 h13 h23
  change cr.im = 0 at hcrim
  change cr ≠ 0 at hcr0
  change cr ≠ 1 at hcr1
  have hx_eq : cr = (cr.re : ℂ) := by apply Complex.ext <;> simp [hcrim]
  set x : ℝ := cr.re
  have hx0 : x ≠ 0 := by intro h; apply hcr0; rw [hx_eq, h]; simp
  have hx1 : x ≠ 1 := by intro h; apply hcr1; rw [hx_eq, h]; simp
  have d21 : z2 - z1 ≠ 0 := sub_ne_zero.mpr h21
  have d30 : z3 - z0 ≠ 0 := sub_ne_zero.mpr h30
  have d31 : z3 - z1 ≠ 0 := sub_ne_zero.mpr h31
  have d20 : z2 - z0 ≠ 0 := sub_ne_zero.mpr h20
  have d12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : z1 - z3 ≠ 0 := sub_ne_zero.mpr h13
  have d32 : z3 - z2 ≠ 0 := sub_ne_zero.mpr h32
  have d23 : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
  have d10 : z1 - z0 ≠ 0 := sub_ne_zero.mpr h10
  have h_inv : ((z3 - z0) * (z2 - z1)) / ((z3 - z1) * (z2 - z0)) = ((x⁻¹ : ℝ) : ℂ) := by
    have : ((z3 - z0) * (z2 - z1)) / ((z3 - z1) * (z2 - z0)) = cr⁻¹ := by
      dsimp only [cr]; field_simp
    rw [this, hx_eq]; push_cast; rfl
  have h_one_sub : ((z1 - z0) * (z3 - z2)) / ((z1 - z2) * (z3 - z0)) = ((1 - x : ℝ) : ℂ) := by
    have : ((z1 - z0) * (z3 - z2)) / ((z1 - z2) * (z3 - z0)) = 1 - cr := by
      dsimp only [cr]; field_simp; ring
    rw [this, hx_eq]; push_cast; rfl
  have h_one_sub_inv :
      ((z1 - z0) * (z2 - z3)) / ((z1 - z3) * (z2 - z0)) = ((1 - x⁻¹ : ℝ) : ℂ) := by
    have : ((z1 - z0) * (z2 - z3)) / ((z1 - z3) * (z2 - z0)) = 1 - cr⁻¹ := by
      dsimp only [cr]; field_simp; ring
    rw [this, hx_eq]; push_cast; rfl
  have h_inv_one_sub :
      ((z3 - z0) * (z1 - z2)) / ((z3 - z2) * (z1 - z0)) = (((1 - x)⁻¹ : ℝ) : ℂ) := by
    have : ((z3 - z0) * (z1 - z2)) / ((z3 - z2) * (z1 - z0)) = (1 - cr)⁻¹ := by
      have h1c : 1 - cr ≠ 0 := sub_ne_zero.mpr hcr1.symm
      have heq : 1 - cr = ((z1 - z0) * (z3 - z2)) / ((z1 - z2) * (z3 - z0)) := by
        dsimp only [cr]; field_simp; ring
      rw [heq]; field_simp
    rw [this, hx_eq]; push_cast; rfl
  have h_neg_ratio :
      ((z2 - z0) * (z1 - z3)) / ((z2 - z3) * (z1 - z0)) = ((-x / (1 - x) : ℝ) : ℂ) := by
    have h1c : 1 - cr ≠ 0 := sub_ne_zero.mpr hcr1.symm
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have : ((z2 - z0) * (z1 - z3)) / ((z2 - z3) * (z1 - z0)) = -cr / (1 - cr) := by
      have heq : 1 - cr = ((z1 - z0) * (z3 - z2)) / ((z1 - z2) * (z3 - z0)) := by
        dsimp only [cr]; field_simp; ring
      rw [heq]; dsimp only [cr]; field_simp; ring
    rw [this, hx_eq]; push_cast; rfl
  by_cases hpos : 0 < x
  · by_cases hhalf : x ≤ 1 / 2
    · refine ⟨z0, z1, z2, z3, hF, h01, h02, h03, h12, h13, h23, hcrim, hpos, hhalf⟩
    · by_cases hlt1 : x < 1
      · refine ⟨z0, z2, z1, z3, ?_, h02, h01, h03, h21, h23, h13, ?_⟩
        · rw [hF]; ext y; simp [or_comm, or_left_comm]
        · dsimp only; rw [h_one_sub]; simp; constructor <;> linarith
      · have hgt1 : 1 < x := lt_of_le_of_ne (not_lt.mp hlt1) hx1.symm
        by_cases hle2 : x ≤ 2
        · refine ⟨z0, z3, z1, z2, ?_, h03, h01, h02, h31, h32, h12, ?_⟩
          · rw [hF]; ext y; simp [or_comm, or_left_comm]
          · dsimp only; rw [h_one_sub_inv]; simp
            have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
            have hinv_ge : (1 / 2 : ℝ) ≤ x⁻¹ := by
              rw [one_div, inv_le_inv₀ (by positivity) hpos]; exact hle2
            constructor <;> linarith
        · have hgt2 : 2 < x := not_le.mp hle2
          refine ⟨z0, z1, z3, z2, ?_, h01, h03, h02, h13, h12, h32, ?_⟩
          · rw [hF]; ext y; simp [or_comm]
          · dsimp only; rw [h_inv]; simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
            refine ⟨inv_pos.mpr hpos, ?_⟩
            rw [one_div, inv_le_inv₀ hpos (by positivity)]; linarith
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0
    by_cases hge_m1 : -1 ≤ x
    · refine ⟨z0, z3, z2, z1, ?_, h03, h02, h01, h32, h31, h21, ?_⟩
      · rw [hF]; ext y; simp [or_comm, or_left_comm]
      · dsimp only; rw [h_neg_ratio]; simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
        have hden : 0 < 1 - x := by linarith
        refine ⟨div_pos (by linarith) hden, ?_⟩
        rw [div_le_iff₀ hden]; linarith
    · refine ⟨z0, z2, z3, z1, ?_, h02, h03, h01, h23, h21, h31, ?_⟩
      · rw [hF]; ext y; simp [or_comm, or_left_comm]
      · dsimp only; rw [h_inv_one_sub]; simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
        have hden : 2 < 1 - x := by linarith
        refine ⟨inv_pos.mpr (by linarith), ?_⟩
        rw [one_div, inv_le_inv₀ (by linarith) (by positivity)]; linarith

/-- Invertible complex affine maps `z ↦ a * z + b` (`a ≠ 0`) preserve cross-ratios identically. -/
theorem complex_affine_preserves_cross_ratio {a b z0 z1 z2 z3 : ℂ} (ha : a ≠ 0) :
    (((a * z2 + b) - (a * z0 + b)) * ((a * z3 + b) - (a * z1 + b))) /
      (((a * z2 + b) - (a * z1 + b)) * ((a * z3 + b) - (a * z0 + b))) =
    ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0)) := by
  have h1 : (a * z2 + b) - (a * z0 + b) = a * (z2 - z0) := by ring
  have h2 : (a * z3 + b) - (a * z1 + b) = a * (z3 - z1) := by ring
  have h3 : (a * z2 + b) - (a * z1 + b) = a * (z2 - z1) := by ring
  have h4 : (a * z3 + b) - (a * z0 + b) = a * (z3 - z0) := by ring
  rw [h1, h2, h3, h4]
  have hnum : a * (z2 - z0) * (a * (z3 - z1)) = (a * a) * ((z2 - z0) * (z3 - z1)) := by ring
  have hden : a * (z2 - z1) * (a * (z3 - z0)) = (a * a) * ((z2 - z1) * (z3 - z0)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero ha ha)]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11.H2 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun Z Q hZ h5 hQ _ => ?_⟩
    have hQbasic : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 := fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1⟩
    have hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2 := fun F1 hF1 F2 hF2 h2c =>
      complex_quad_unique_of_two_common h5 (hQ F1 hF1).1 (hQ F2 hF2).1 (hQ F1 hF1).2.1
        (hQ F2 hF2).2.1 (hQ F1 hF1).2.2.1 (hQ F2 hF2).2.2.1 h2c
    have hpack : (12 : ℝ) * (Q.card : ℝ) ≤ (Z.card : ℝ) * ((Z.card : ℝ) - 1) := by
      have hnat := twelve_mul_Q_le hQbasic hC4
      have hcast : ((12 * Q.card : ℕ) : ℝ) ≤ ((Z.card * (Z.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hZ] at hcast
      exact hcast
    have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast (by omega : 0 < Z.card)
    have hlt : (Q.card : ℝ) < (1 / 12 : ℝ) * (Z.card : ℝ) ^ 2 := by nlinarith
    have hle : (1 / 12 : ℝ) * (Z.card : ℝ) ^ 2 ≤ η * (Z.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
    linarith
  · have hηlt : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N1, hN1⟩ := h1 η hη
    obtain ⟨N2, hN2⟩ := h2 η hη hηlt
    refine ⟨max N1 N2, fun Z Q hZ h5 hQ hdeg => ?_⟩
    have hQbasic : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 := fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1⟩
    have hC4 : ∀ F1 ∈ Q, ∀ F2 ∈ Q, 2 ≤ (F1 ∩ F2).card → F1 = F2 := fun F1 hF1 F2 hF2 h2c =>
      complex_quad_unique_of_two_common h5 (hQ F1 hF1).1 (hQ F2 hF2).1 (hQ F1 hF1).2.1
        (hQ F2 hF2).2.1 (hQ F1 hF1).2.2.1 (hQ F2 hF2).2.2.1 h2c
    obtain ⟨z1, hz1, z2, hz2, h12, hpen⟩ :=
      hN1 Z Q ((le_max_left N1 N2).trans hZ) hQbasic hC4 hdeg
    let a : ℂ := (z2 - z1)⁻¹
    let b : ℂ := -z1 * a
    have ha : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr h12.symm)
    let φ : ℂ → ℂ := fun z => a * z + b
    let φInv : ℂ → ℂ := fun w => a⁻¹ * w + (-a⁻¹ * b)
    have hφ_left : ∀ z : ℂ, φInv (φ z) = z := fun z => by
      dsimp only [φ, φInv]; field_simp [ha]; ring
    have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_left
    have hφ1 : φ z1 = 0 := by dsimp only [φ, b]; ring
    have hφ2 : φ z2 = 1 := by
      dsimp only [φ, b, a]
      have hdz : z2 - z1 ≠ 0 := sub_ne_zero.mpr h12.symm
      field_simp [hdz]
      ring
    let Z' : Finset ℂ := Z.image φ
    let Q' : Finset (Finset ℂ) := Q.image (fun F => F.image φ)
    have hZ'card : Z'.card = Z.card := Finset.card_image_of_injective Z hφ_inj
    have himg_inj : Function.Injective (fun F : Finset ℂ => F.image φ) := by
      intro F1 F2 heq
      ext x
      have hx := Finset.ext_iff.mp heq (φ x)
      simpa only [Finset.mem_image, hφ_inj.eq_iff, exists_eq_right] using hx
    have hQ'card : Q'.card = Q.card := Finset.card_image_of_injective Q himg_inj
    have h0Z' : (0 : ℂ) ∈ Z' := hφ1 ▸ Finset.mem_image_of_mem φ hz1
    have h1Z' : (1 : ℂ) ∈ Z' := hφ2 ▸ Finset.mem_image_of_mem φ hz2
    have h5' : ∀ F : Finset ℂ, F ⊆ Z' → F.card = 5 →
        ¬ (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ((y - x) * starRingEnd ℂ (z - x)).im = 0) := by
      intro F hFZ' hF5 hFcol
      let F0 : Finset ℂ := F.image φInv
      have hF0sub : F0 ⊆ Z := by
        intro u hu
        obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp (hFZ' hwF)
        rwa [hφ_left z]
      have hφInv_inj : Function.Injective φInv := by
        intro w1 w2 heq
        have : φ (φInv w1) = φ (φInv w2) := congrArg φ heq
        have hright : ∀ w : ℂ, φ (φInv w) = w := fun w => by
          dsimp only [φ, φInv]; field_simp [ha]; ring
        rwa [hright, hright] at this
      have hF0card : F0.card = 5 := (Finset.card_image_of_injective F hφInv_inj).trans hF5
      refine h5 F0 hF0sub hF0card fun x hx y hy z hz => ?_
      obtain ⟨wx, hwx, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨wy, hwy, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨wz, hwz, rfl⟩ := Finset.mem_image.mp hz
      exact complex_affine_preserves_collinear a⁻¹ (-a⁻¹ * b) wx wy wz (hFcol wx hwx wy hwy wz hwz)
    have hQ'col : ∀ F' ∈ Q', F' ⊆ Z' ∧ F'.card = 4 ∧
        (∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', ((y - x) * starRingEnd ℂ (z - x)).im = 0) ∧
        ∃ w0 w1 w2 w3 : ℂ,
          F' = {w0, w1, w2, w3} ∧
          w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
          let lam : ℂ := ((w2 - w0) * (w3 - w1)) / ((w2 - w1) * (w3 - w0))
          lam.im = 0 ∧ 0 < lam.re ∧ lam.re ≤ 1 / 2 := by
      intro F' hF'
      obtain ⟨F, hFQ, rfl⟩ := Finset.mem_image.mp hF'
      obtain ⟨hFZ, hF4, hFc, hFcr⟩ := hQ F hFQ
      refine ⟨Finset.image_subset_image hFZ, Finset.card_image_of_injective F hφ_inj |>.trans hF4,
        ?_, ?_⟩
      · intro x hx y hy z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact complex_affine_preserves_collinear a b u v w (hFc u hu v hv w hw)
      · obtain ⟨u0, u1, u2, u3, hFeq, h01, h02, h03, h12, h13, h23, hlam⟩ :=
          complex_cross_ratio_canonical hF4 hFcr
        refine ⟨φ u0, φ u1, φ u2, φ u3, ?_,
          hφ_inj.ne h01, hφ_inj.ne h02, hφ_inj.ne h03,
          hφ_inj.ne h12, hφ_inj.ne h13, hφ_inj.ne h23, ?_⟩
        · rw [hFeq]; simp [Finset.image_insert]
        · dsimp only
          rw [complex_affine_preserves_cross_ratio ha]
          exact hlam
    have hC4' : ∀ F1 ∈ Q', ∀ F2 ∈ Q', 2 ≤ (F1 ∩ F2).card → F1 = F2 := fun F1 hF1 F2 hF2 h2c =>
      complex_quad_unique_of_two_common h5' (hQ'col F1 hF1).1 (hQ'col F2 hF2).1
        (hQ'col F1 hF1).2.1 (hQ'col F2 hF2).2.1 (hQ'col F1 hF1).2.2.1 (hQ'col F2 hF2).2.2.1 h2c
    have hpen' : η ^ 2 * (Z'.card : ℝ) ≤
        (Z'.filter (fun w => ∃ F1 ∈ Q', ∃ F2 ∈ Q',
          F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)).card := by
      have hfilt :
          (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
            F1 ≠ F2 ∧ z1 ∈ F1 ∧ w ∈ F1 ∧ z2 ∈ F2 ∧ w ∈ F2)).image φ ⊆
          Z'.filter (fun w => ∃ F1 ∈ Q', ∃ F2 ∈ Q',
            F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2) := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hwZ, F1, hF1, F2, hF2, hneF, hz1F1, hwF1, hz2F2, hwF2⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ hwZ,
          F1.image φ, Finset.mem_image_of_mem _ hF1,
          F2.image φ, Finset.mem_image_of_mem _ hF2,
          himg_inj.ne hneF,
          hφ1 ▸ Finset.mem_image_of_mem φ hz1F1, Finset.mem_image_of_mem φ hwF1,
          hφ2 ▸ Finset.mem_image_of_mem φ hz2F2, Finset.mem_image_of_mem φ hwF2⟩
      have hcle : (Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
            F1 ≠ F2 ∧ z1 ∈ F1 ∧ w ∈ F1 ∧ z2 ∈ F2 ∧ w ∈ F2)).card ≤
          (Z'.filter (fun w => ∃ F1 ∈ Q', ∃ F2 ∈ Q',
            F1 ≠ F2 ∧ (0 : ℂ) ∈ F1 ∧ w ∈ F1 ∧ (1 : ℂ) ∈ F2 ∧ w ∈ F2)).card := by
        calc _ = ((Z.filter (fun w => ∃ F1 ∈ Q, ∃ F2 ∈ Q,
              F1 ≠ F2 ∧ z1 ∈ F1 ∧ w ∈ F1 ∧ z2 ∈ F2 ∧ w ∈ F2)).image φ).card :=
              (Finset.card_image_of_injective _ hφ_inj).symm
          _ ≤ _ := Finset.card_le_card hfilt
      rw [hZ'card]
      exact hpen.trans (by exact_mod_cast hcle)
    have hlt := hN2 Z' Q' (by rw [hZ'card]; exact (le_max_right N1 N2).trans hZ)
      h0Z' h1Z' h5' hC4' hQ'col hpen'
    rwa [hQ'card, hZ'card] at hlt

end OMA.R_Erdos101_erdos_101_R11_H2_R2
