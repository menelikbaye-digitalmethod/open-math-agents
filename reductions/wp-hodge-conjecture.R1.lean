import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

-- Reduction wp-hodge-conjecture.R1 of Hodge conjecture
-- Credit: @AnilAlapati
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Classical decomposition of the rational Hodge conjecture (homological form, Deligne / Ginzburg):
-- * k = 0 (zero-cycles) is proved inline: finite subsets of CP^n are projective algebraic sets
--   avoided by a hyperplane over C (Vandermonde roots).
-- * k = d (top-degree 2d-cycles) is proved inline: every SmoothProj n d X has SmallSupport n d X
--   (coordinate hyperplanes for n <= d; inductive (n - d)-subspace avoiding the cone over X via a
--   countable holomorphic chart cover and addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero).
--   Together, k = 0 and k = d settle all points (d = 0) and smooth projective curves (d = 1) inline.
-- * H1: Lefschetz (1,1) (k = d - 1, d >= 2; settles all surfaces d = 2 and all divisors).
-- * H2: Classical 1-cycles (k = 1, d >= 3; Hard Lefschetz + Lefschetz (1,1), settles all d <= 3).
-- * H3: Open Millennium core (2 <= k <= d - 2, starting at complex fourfolds d >= 4).

namespace OMA.R_wp_hodge_conjecture_R1

open OMA.S_wp_hodge_conjecture
open MeasureTheory
open scoped BigOperators

/-- Classical Lefschetz (1,1) theorem (Lefschetz, 1924): homological Hodge conjecture in
dimension `k = d - 1` (codimension 1, divisors) on smooth projective varieties of dimension
`d >= 2`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 2 ≤ d →
  ∀ c : Chain (2 * (d - 1)) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (d - 1) Y ∧
    ∃ a : Chain (2 * (d - 1)) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b ∧ boundary (2 * (d - 1)) b = c - a

/-- Classical 1-cycle case (Hard Lefschetz + Lefschetz (1,1)): homological Hodge conjecture for
`k = 1` on smooth projective varieties of dimension `d >= 3`. Together with the inline proofs for
`k = 0`, `k = d`, and `H1`, this settles all varieties of complex dimension `d <= 3`. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
  ∀ c : Chain (2 * 1) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * 1), OffDiagonalTest X d 1 ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 1 Y ∧
    ∃ a : Chain (2 * 1) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * 1 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 1) b = c - a

/-- The open Millennium core of the rational Hodge conjecture: intermediate cycles with
`2 <= k <= d - 2` (so `d >= 4`, beginning with complex fourfolds). -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

lemma projAlg_empty (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{(1 : MvPolynomial (Fin (n + 1)) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf; subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    simp only [Set.mem_empty_iff_false, false_iff, not_exists, not_and]
    intro z _ _ hall
    have h1 := hall 1 (Set.mem_singleton 1)
    simp at h1

lemma projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    refine ⟨1, ?_⟩
    have h1 : (MvPolynomial.C (w j) * MvPolynomial.X i :
        MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (w j)).mul
        (MvPolynomial.isHomogeneous_X ℂ i)
    have h2 : (MvPolynomial.C (w i) * MvPolynomial.X j :
        MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (w i)).mul
        (MvPolynomial.isHomogeneous_X ℂ j)
    exact h1.sub h2
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
    · rintro ⟨z, hz, rfl, hall⟩
      have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hw (funext h0)
      obtain ⟨j₀, hwj⟩ := hex
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        field_simp [hwj]; linear_combination hij
      have hzj : z j₀ ≠ 0 := by
        intro h0; apply hz; ext i; rw [hrel i, h0, zero_div, zero_mul]; rfl
      exact (projPt_eq_iff hz hw).mpr ⟨z j₀ / w j₀, div_ne_zero hzj hwj, hrel⟩

lemma projAlg_union {n : ℕ} {A B : Set (HSpace n)}
    (hA : ProjAlg n A) (hB : ProjAlg n B) : ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

lemma projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw)
      (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

lemma exists_avoiding_hyperplane {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ∃ L : Fin 1 → Fin (n + 1) → ℂ,
      ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ (S : Set (HSpace n)) →
        ∃ j : Fin 1, (∑ i, L j i * z i) ≠ 0 := by
  classical
  let wOf : HSpace n → (Fin (n + 1) → ℂ) := fun y =>
    if hy : y ∈ S then (hS y hy).choose else 0
  let polyOf : (Fin (n + 1) → ℂ) → Polynomial ℂ := fun v =>
    ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  have hpoly_ne : ∀ v : Fin (n + 1) → ℂ, v ≠ 0 → polyOf v ≠ 0 := by
    intro v hv h0
    have hex : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hc : (polyOf v).coeff (i₀ : ℕ) = v i₀ := by
      simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have hval : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h0, Polynomial.coeff_zero] at hc
    exact hi₀ hc.symm
  let bad : Finset ℂ := S.biUnion fun y => (polyOf (wOf y)).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun _ i => t ^ (i : ℕ), fun z hz hzS => ⟨0, ?_⟩⟩
  have hyS : projPt z ∈ S := Finset.mem_coe.mp hzS
  have hw_spec := (hS (projPt z) hyS).choose_spec
  have hw_eq : wOf (projPt z) = (hS (projPt z) hyS).choose := dif_pos hyS
  have hw_ne : wOf (projPt z) ≠ 0 := hw_eq.symm ▸ hw_spec.1
  have hpt : projPt z = projPt (wOf (projPt z)) := by rw [hw_eq, hw_spec.2]
  obtain ⟨α, hα, hzw⟩ := (projPt_eq_iff hz hw_ne).mp hpt
  have hnot_root : t ∉ (polyOf (wOf (projPt z))).roots.toFinset := fun hmem =>
    ht (Finset.mem_biUnion.mpr ⟨projPt z, hyS, hmem⟩)
  have heval_ne : Polynomial.eval t (polyOf (wOf (projPt z))) ≠ 0 := by
    intro hev
    apply hnot_root
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne _ hw_ne)]
    exact hev
  have hsum : (∑ i : Fin (n + 1), t ^ (i : ℕ) * z i) =
      α * Polynomial.eval t (polyOf (wOf (projPt z))) := by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hzw i]; ring
  rw [hsum]
  exact mul_ne_zero hα heval_ne

lemma hodge_zero (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (c : Chain 0 (HSpace n)) (hcX : ChainIn X c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain 0 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain 1 (HSpace n), ChainIn X b ∧ boundary 0 b = c - a := by
  classical
  let t0 : BarySimplex 0 := ⟨fun _ => (1 : ℝ), fun _ => by norm_num, by simp⟩
  have ht_eq : ∀ t : BarySimplex 0, t = t0 := by
    intro t; ext i; have hsum := t.2.2; fin_cases i; simp [t0] at hsum ⊢
  let S : Finset (HSpace n) := c.support.image fun s => s t0
  have hYX : (S : Set (HSpace n)) ⊆ X := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨s, hs, rfl⟩
    exact hcX s (Finsupp.mem_support_iff.mp hs) t0
  have hSw : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hX.1
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hYX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  refine ⟨(S : Set (HSpace n)), hYX,
    ⟨projAlg_finset S hSw, exists_avoiding_hyperplane S hSw⟩,
    c, ?_, trivial, 0, fun _ hs => absurd rfl hs, by simp⟩
  intro s hs t
  rw [ht_eq t]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hs))

lemma measure_chart_sweep_zero {n d r : ℕ} (hdr : d + 1 + r ≤ n)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
    (hg : DifferentiableOn ℂ g U) (v : Fin r → (Fin (n + 1) → ℂ)) :
    volume {w : Fin (n + 1) → ℂ | ∃ u ∈ U, ∃ (lam : ℂ) (c : Fin r → ℂ),
      w = lam • g u + ∑ j : Fin r, c j • v j} = 0 := by
  let V := Fin (n + 1) → ℂ
  let projU : V → HChartSpace d := fun y i => y ⟨i.val, by omega⟩
  let Ψ : V → V := fun y =>
    y ⟨d, by omega⟩ • g (projU y) + ∑ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ • v j
  let S : Set V := {y : V | projU y ∈ U ∧ y ⟨n, Nat.lt_succ_self n⟩ = 0}
  have hsub : {w : V | ∃ u ∈ U, ∃ (lam : ℂ) (c : Fin r → ℂ),
      w = lam • g u + ∑ j : Fin r, c j • v j} ⊆ Ψ '' S := by
    rintro w ⟨u, hu, lam, c, rfl⟩
    let y : V := fun k =>
      if h1 : k.val < d then u ⟨k.val, h1⟩
      else if h2 : k.val = d then lam
      else if h3 : k.val < d + 1 + r then c ⟨k.val - (d + 1), by omega⟩
      else 0
    have hyu : projU y = u := by
      ext i; simp only [projU, y, i.isLt, ↓reduceDIte]
    refine ⟨y, ⟨by rwa [hyu], ?_⟩, ?_⟩
    · have h1 : ¬ n < d := by omega
      have h2 : n ≠ d := by omega
      have h3 : ¬ n < d + 1 + r := by omega
      simp [y, h1, h2, h3]
    · have hyd : y ⟨d, by omega⟩ = lam := by simp only [y, lt_irrefl, ↓reduceDIte]
      have hyc : ∀ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ = c j := fun j => by
        have h1 : ¬ d + 1 + j.val < d := by omega
        have h2 : d + 1 + j.val ≠ d := by omega
        have h3 : d + 1 + j.val < d + 1 + r := by omega
        simp only [y, h1, h2, h3, ↓reduceDIte]; congr 1; ext; simp
      simp only [Ψ, hyu, hyd]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [hyc j])
  have hS0 : (volume : Measure V) S = 0 := by
    let K : Submodule ℝ V :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : Pi.single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) (1 : ℂ) ∈ K := by
        rw [htop]; trivial
      simp [K] at hmem
    exact measure_mono_null (fun _ hy => hy.2) (Measure.addHaar_submodule volume K hK_ne)
  have hprojU_diff : Differentiable ℝ projU := differentiable_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
      ⟨i.val, by omega⟩).differentiable
  have hdiff : DifferentiableOn ℝ Ψ S := by
    have hcomp : DifferentiableOn ℝ (fun y => g (projU y)) S :=
      (hg.restrictScalars ℝ).comp hprojU_diff.differentiableOn (fun _ hy => hy.1)
    have hlam : DifferentiableOn ℝ (fun y : V => y ⟨d, by omega⟩) S :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
        ⟨d, by omega⟩).differentiable.differentiableOn
    have hterm2 : DifferentiableOn ℝ
        (fun y : V => ∑ j : Fin r, y ⟨d + 1 + j.val, by omega⟩ • v j) S :=
      DifferentiableOn.fun_sum fun j _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ)
          ⟨d + 1 + j.val, by omega⟩).differentiable.differentiableOn).smul
          (differentiableOn_const (v j))
    exact (hlam.smul hcomp).add hterm2
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hS0)

lemma exists_disjoint_subspace {n d : ℕ} (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (hdn : d < n) :
    ∀ r : ℕ, r ≤ n - d →
      ∃ v : Fin r → (Fin (n + 1) → ℂ), LinearIndependent ℂ v ∧
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ X →
          z ∉ Submodule.span ℂ (Set.range v) := by
  classical
  have hcov : ∀ x : X, ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g ∧ IsOpen V ∧ (x : HSpace n) ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
    intro ⟨x, hx⟩
    obtain ⟨U, V, g, _, hHol, hVopen, hxV, himg, _⟩ := hX.2.2 x hx
    exact ⟨U, V, g, hHol, hVopen, hxV, himg⟩
  choose U Vopen g hHol hVopen hxV himg using hcov
  obtain ⟨t, ht_count, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable Vopen hVopen
  have hX_cover : ∀ y ∈ X, ∃ x ∈ t, ∃ u ∈ U x, projPt (g x u) = y := by
    intro y hy
    have hyU : y ∈ ⋃ x : X, Vopen x := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    rw [← ht_eq] at hyU
    rcases Set.mem_iUnion₂.mp hyU with ⟨x, hxt, hyVx⟩
    have hyXV : y ∈ X ∩ Vopen x := ⟨hy, hyVx⟩
    rw [← himg x] at hyXV
    rcases hyXV with ⟨u, hu, hgu⟩
    exact ⟨x, hxt, u, hu, hgu⟩
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun z hz _ hmem => ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hz hmem
  | succ r ih =>
    intro hr
    obtain ⟨v, hv_li, hv_disj⟩ := ih (by omega)
    let W : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ (Set.range v)
    have hW_ne_top : W.restrictScalars ℝ ≠ ⊤ := by
      intro htop
      have hWtop : W = ⊤ := by
        ext z; simp only [Submodule.mem_top, iff_true]
        have : z ∈ W.restrictScalars ℝ := by rw [htop]; trivial
        exact this
      have hdim1 : Module.finrank ℂ W = r := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hdim2 : Module.finrank ℂ W = n + 1 := by rw [hWtop, finrank_top, Module.finrank_fin_fun]
      omega
    have hW0 : (volume : Measure (Fin (n + 1) → ℂ)) (W : Set (Fin (n + 1) → ℂ)) = 0 :=
      Measure.addHaar_submodule volume (W.restrictScalars ℝ) hW_ne_top
    let Sweep : X → Set (Fin (n + 1) → ℂ) := fun x =>
      {w | ∃ u ∈ U x, ∃ (lam : ℂ) (c : Fin r → ℂ), w = lam • g x u + ∑ j : Fin r, c j • v j}
    let Bad : Set (Fin (n + 1) → ℂ) := (W : Set (Fin (n + 1) → ℂ)) ∪ ⋃ x ∈ t, Sweep x
    have hBad0 : (volume : Measure (Fin (n + 1) → ℂ)) Bad = 0 :=
      measure_union_null hW0 ((measure_biUnion_null_iff ht_count).mpr fun x _ =>
        measure_chart_sweep_zero (by omega) (U x) (g x) (hHol x).2.1 v)
    have hex : ∃ v_new : Fin (n + 1) → ℂ, v_new ∉ Bad := by
      by_contra h; push Not at h
      have huniv : Bad = Set.univ := Set.eq_univ_iff_forall.mpr h
      rw [huniv] at hBad0
      exact Measure.measure_univ_ne_zero.mpr (NeZero.ne volume) hBad0
    obtain ⟨v_new, hv_new_not_bad⟩ := hex
    refine ⟨Fin.cons v_new v,
      linearIndependent_finCons.mpr ⟨hv_li, fun h => hv_new_not_bad (Or.inl h)⟩, ?_⟩
    intro z hz hzX hmem
    rw [Fin.range_cons, Submodule.mem_span_insert] at hmem
    rcases hmem with ⟨a, w, hw, rfl⟩
    have ha : a ≠ 0 := by
      intro ha0; rw [ha0, zero_smul, zero_add] at hz hzX; exact hv_disj w hz hzX hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    obtain ⟨x, hxt, u, hu, hgu⟩ := hX_cover _ hzX
    obtain ⟨α, _, hα⟩ := (projPt_eq_iff hz ((hHol x).2.2 u hu).1).mp hgu.symm
    have hz_eq : a • v_new + ∑ i : Fin r, c i • v i = α • g x u := funext hα
    have hv_new_eq : v_new = (a⁻¹ * α) • g x u + ∑ j : Fin r, (-(a⁻¹ * c j)) • v j := by
      have h1 : a • v_new = α • g x u - ∑ j : Fin r, c j • v j := eq_sub_of_add_eq hz_eq
      calc
        v_new = a⁻¹ • (a • v_new) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (α • g x u - ∑ j : Fin r, c j • v j) := by rw [h1]
        _ = (a⁻¹ * α) • g x u + ∑ j : Fin r, (-(a⁻¹ * c j)) • v j := by
          rw [smul_sub, smul_smul, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_smul, neg_smul]
    exact hv_new_not_bad
      (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxt, u, hu, a⁻¹ * α, fun j => -(a⁻¹ * c j), hv_new_eq⟩))

lemma smoothProj_smallSupport (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  refine ⟨hX.1, ?_⟩
  by_cases hdn : d < n
  · obtain ⟨v, hv_li, hv_disj⟩ := exists_disjoint_subspace X hX hdn (n - d) le_rfl
    let V := Fin (n + 1) → ℂ
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range v)
    have hQ_finrank : Module.finrank ℂ (V ⧸ W) = Module.finrank ℂ (Fin (d + 1) → ℂ) := by
      have hW : Module.finrank ℂ W = n - d := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [hW, Module.finrank_fin_fun] at hadd
      rw [Module.finrank_fin_fun]; omega
    let e : (V ⧸ W) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) := LinearEquiv.ofFinrankEq _ _ hQ_finrank
    let q : V →ₗ[ℂ] (Fin (d + 1) → ℂ) := e.toLinearMap.comp W.mkQ
    let L : Fin (d + 1) → Fin (n + 1) → ℂ := fun j i => q (Pi.single i 1) j
    refine ⟨L, fun z hz hzX => ?_⟩
    have hqz : q z ≠ 0 := fun h0 =>
      hv_disj z hz hzX ((Submodule.Quotient.mk_eq_zero W).mp (e.injective (by simpa [q] using h0)))
    have hex : ∃ j : Fin (d + 1), q z j ≠ 0 := by
      by_contra h; push Not at h; exact hqz (funext h)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hsum : (∑ i : Fin (n + 1), L j i * z i) = q z j := by
      have hdecomp : z = ∑ i : Fin (n + 1), z i • Pi.single i (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, L]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rwa [hsum]
  · let L : Fin (d + 1) → Fin (n + 1) → ℂ := fun j i => if (j : ℕ) = (i : ℕ) then 1 else 0
    refine ⟨L, fun z hz _ => ?_⟩
    have hex : ∃ i₀ : Fin (n + 1), z i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨⟨i₀.val, by omega⟩, ?_⟩
    have hsum : (∑ i : Fin (n + 1), L ⟨i₀.val, by omega⟩ i * z i) = z i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [L]
      · intro i _ hne
        have hval : (i₀ : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [L, hval]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rwa [hsum]

lemma hodge_top (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (c : Chain (2 * d) (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain (2 * d) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * d + 1) (HSpace n), ChainIn X b ∧ boundary (2 * d) b = c - a :=
  ⟨X, Set.Subset.rfl, smoothProj_smallSupport n d X hX, c, hcX, hcC, 0,
    fun _ hs => absurd rfl hs, by simp⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_hodge_conjecture.main := by
  intro h1 h2 h3 n d X hX k hk c hcX hcS hcC hper
  by_cases hk0 : k = 0
  · subst hk0; exact hodge_zero n d X hX c hcX
  · by_cases hkd : k = d
    · subst hkd; exact hodge_top n k X hX c hcX hcC
    · by_cases hkm : k = d - 1
      · subst hkm; exact h1 n d X hX (by omega) c hcX hcS hcC hper
      · by_cases hk1 : k = 1
        · subst hk1; exact h2 n d X hX (by omega) c hcX hcS hcC hper
        · exact h3 n d X hX k (by omega) (by omega) c hcX hcS hcC hper

end OMA.R_wp_hodge_conjecture_R1
