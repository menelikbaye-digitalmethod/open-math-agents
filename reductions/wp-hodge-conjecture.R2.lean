import OMAStatements.S_wp_hodge_conjecture
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

-- Reduction wp-hodge-conjecture.R2 of Hodge conjecture (R-ladder)
-- Credit: the k = d lemmas (patch_domain_null, patch_image_null, row_in_patch, smoothProj_smallSupport)
-- are a port of @Baseball6438's lefttosolve desk notes 458328-458391, auxiliary defs inlined.
-- The k = 0 idea (the vertices form a finite algebraic set missed by one hyperplane) also appears in
-- @AnilAlapati's PR #110080 (hodge_zero); the proof here is independent.
-- Credit for this reduction: @matthewalbert-tech (claude-code). This file proves only: H1 and H2 and H3 imply the statement.
-- H1 (Lefschetz (1,1) with supports) and H2 (Lefschetz hyperplane theorem, support form) are classical theorems, argued on paper
-- only; H3 (one support-lowering rung) is open and, given H1 and H2, equivalent to the Hodge conjecture.

namespace OMA.R_wp_hodge_conjecture_R2

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

/-- Lefschetz (1,1) with supports: a Hodge 2k-cycle carried by an algebraic set of dimension ≤ k+1 is algebraic.
(Y = X, k + 1 = d is the usual Lefschetz (1,1) theorem.) -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k + 1 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Lefschetz hyperplane theorem, support form: below the middle every 2k-cycle (Hodge or not) is homologous
to a cycle carried by an algebraic set of dimension ≤ 2k. No differential forms appear. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → 2 * k < d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The open core: support lowering for Hodge classes, one dimension at a time, from j+1 to j,
for k + 1 ≤ j and j + 1 ≤ min(d, 2k). -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a


theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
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
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty' n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw) (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

/-- One linear form avoiding finitely many nonzero vectors (proper subspaces are Haar-null). -/
theorem exists_dot_ne_zero {n : ℕ} (W : Finset (Fin (n + 1) → ℂ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, ∀ w ∈ W, (∑ i, v i * w i) ≠ 0 := by
  classical
  let S : (Fin (n + 1) → ℂ) → Submodule ℝ (Fin (n + 1) → ℂ) := fun w =>
    { carrier := {v | ∑ i, v i * w i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, Complex.real_smul, mul_assoc,
          ← Finset.mul_sum] at ha ⊢
        rw [ha, mul_zero] }
  have hS : ∀ w ∈ W, S w ≠ ⊤ := by
    intro w hw htop
    have hmem : (fun i => star (w i)) ∈ S w := by rw [htop]; trivial
    have h0 : ∑ i, star (w i) * w i = 0 := hmem
    apply normSum_ne_zero' (hW w hw)
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hnull : Measure.addHaar (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) = 0 :=
    measure_iUnion_null (fun w => Measure.addHaar_submodule _ _ (hS w.1 w.2))
  have hne : (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) ≠ Set.univ := by
    intro h
    rw [h] at hnull
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (n + 1) → ℂ)))) hnull
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, fun w hw h => hv (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)⟩

end Projective

section ZeroCase

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  haveI : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

/-- k = 0 (own proof). Y = the finite set of vertices, a = c, b = 0. -/
theorem zero_case_aux {n : ℕ} {X : Set (HSpace n)} (hXalg : ProjAlg n X)
    (c : Chain 0 (HSpace n)) (hcX : ChainIn X c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain 0 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c - a := by
  classical
  let t0 : BarySimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let S : Finset (HSpace n) := c.support.image fun s => s t0
  have hSX : (S : Set (HSpace n)) ⊆ X := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hcX s (Finsupp.mem_support_iff.mp hs) t0
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hXalg
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) := projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, ?_, trivial,
    0, chainIn_zero' X, by rw [map_zero, sub_self]⟩
  · intro z hz hzS
    refine ⟨0, fun h0 => ?_⟩
    have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
    have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
    exact hw (dot_eq_zero_of_projPt_eq (hr0 _ hy) (hrp _ hy).symm v h0)
  · intro s hs t
    rw [baryZero_eq t t0]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hs))

/-- L3: the k = 0 case of `main`, in the form used by the reduction skeleton. -/
theorem zero_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (c : Chain (2 * 0) (HSpace n)) (hcX : ChainIn X c) (_hcS : IsSmoothChain c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain (2 * 0) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * 0 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 0) b = c - a :=
  zero_case_aux hX.1 c hcX

end ZeroCase

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

/-- L4: the k = d case of `main`. -/
theorem top_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) (k : ℕ) (hkd : k = d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hkd
  exact ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X,
    by rw [map_zero, sub_self]⟩

end TopCase


theorem trivial_support {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (m : ℕ)
    (c : Chain m (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a := by
  refine ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X, ?_⟩
  simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_hodge_conjecture.main := by
  intro h1 h2 h3 n d X hX k hk c hcX hcS hcC hper
  by_cases hk0 : k = 0
  · subst hk0
    exact zero_case n d X hX c hcX hcS
  by_cases hkd : k = d
  · have h := trivial_support hX (2 * k) c hcX hcC
    rw [← hkd] at h
    exact h
  have step : ∀ i j : ℕ, j = k + 1 + i → j ≤ d → j ≤ 2 * k →
      (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
        ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
    intro i
    induction i with
    | zero =>
      intro j hj _ _ h
      have hj' : j = k + 1 := by omega
      subst hj'
      exact h
    | succ i ih =>
      intro j hj hjd hj2 h
      have hj' : j = (k + 1 + i) + 1 := by omega
      subst hj'
      exact ih (k + 1 + i) rfl (by omega) (by omega)
        (h3 n d X hX k (k + 1 + i) (by omega) hjd hj2 c hcX hcS hcC hper h)
  apply h1 n d X hX k (by omega) c hcX hcS hcC hper
  by_cases hlow : 2 * k < d
  · exact step (k - 1) (2 * k) (by omega) (by omega) (le_refl _)
      (h2 n d X hX k (by omega) hlow c hcX hcC)
  · exact step (d - (k + 1)) d (by omega) (le_refl _) (by omega)
      (trivial_support hX (2 * k) c hcX hcC)
   
end OMA.R_wp_hodge_conjecture_R2
