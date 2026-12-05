import OMAStatements.S_mo_454499
import Mathlib.Analysis.Normed.Lp.Finsupp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UrysohnsLemma

/-
The Nagata–Smirnov subproof is derived from FormalFrontier/metrization,
commit 9c7cf0d82ab3c69a759c43e2ab6a246d537b7235.
SPDX-License-Identifier: Apache-2.0
Authors of the derived subproof: Formal Frontier Agents
Source declarations: Metrization/RegularBasis.lean, Metrization/Finsupp.lean,
and Metrization/LocallyFinite.lean. This port uses the ambient normality
assumption and provides the auxiliary instance only inside the proof.
https://github.com/FormalFrontier/metrization/tree/9c7cf0d82ab3c69a759c43e2ab6a246d537b7235
-/

open Set Filter Topology TopologicalSpace
open scoped Topology NNReal ENNReal BigOperators

namespace OMA.R_mo_454499_R1

universe u v w

private theorem metric_basis_layers (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] :
    ∃ B : ℕ → Y → Set Y,
      (∀ k, LocallyFinite (B k)) ∧ IsTopologicalBasis (⋃ k, range (B k)) := by
  letI : MetricSpace Y := metrizableSpaceMetric Y
  let radius : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have radius_pos (k : ℕ) : 0 < radius k := by
    dsimp [radius]
    positivity
  have covers (k : ℕ) : (⋃ y : Y, Metric.ball y (radius k)) = univ :=
    iUnion_eq_univ_iff.mpr fun y ↦ ⟨y, Metric.mem_ball_self (radius_pos k)⟩
  have refinements (k : ℕ) := precise_refinement
    (fun y : Y ↦ Metric.ball y (radius k)) (fun _ ↦ Metric.isOpen_ball) (covers k)
  choose B hOpen hCover hFinite hRefine using refinements
  refine ⟨B, hFinite, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · intro V hV
    obtain ⟨k, hk⟩ := mem_iUnion.mp hV
    obtain ⟨j, rfl⟩ := hk
    exact hOpen k j
  · intro y V hy hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
    have hRadius : radius k < δ / 2 := hk
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp (hCover k) y
    refine ⟨B k j, mem_iUnion_of_mem k (mem_range_self j), hj, ?_⟩
    intro z hz
    apply hδV
    have hyj : dist y j < radius k := hRefine k j hj
    have hzj : dist z j < radius k := hRefine k j hz
    change dist z y < δ
    calc
      dist z y ≤ dist z j + dist j y := dist_triangle _ _ _
      _ < δ := by
        rw [dist_comm j y]
        linarith

private theorem locallyFinite_clipped {X I : Type} [TopologicalSpace X]
    {U W : Set X} (hU : IsOpen U) (hWU : closure W ⊆ U)
    (B : I → Set U) (hB : LocallyFinite B) :
    LocallyFinite (fun i ↦ W ∩ (Subtype.val '' B i)) := by
  intro x
  by_cases hx : x ∈ U
  · let y : U := ⟨x, hx⟩
    obtain ⟨T, hT, hFinite⟩ := hB y
    obtain ⟨V, hVT, hV, hyV⟩ := mem_nhds_iff.mp hT
    refine ⟨Subtype.val '' V, (hU.isOpenMap_subtype_val V hV).mem_nhds ?_, hFinite.subset ?_⟩
    · exact ⟨y, hyV, rfl⟩
    · rintro i ⟨z, ⟨_, hzB⟩, hzV⟩
      obtain ⟨a, ha, rfl⟩ := hzB
      obtain ⟨b, hb, hab⟩ := hzV
      have hba : b = a := Subtype.ext hab
      subst b
      exact ⟨a, ha, hVT hb⟩
  · refine ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl.mem_nhds ?_, finite_empty.subset ?_⟩
    · exact fun hxW ↦ hx (hWU hxW)
    · rintro i ⟨z, ⟨hzW, _⟩, hz⟩
      exact (hz (subset_closure hzW)).elim

/-- The closed-exhaustion step in the Nagata–Smirnov metrization theorem:
every open set in a regular space with a sigma-locally-finite basis is a
countable union of closed subsets contained in it. The closed sets need not
form an increasing sequence. -/
private theorem exists_isClosed_iUnion_eq_of_sigmaLocallyFinite_isTopologicalBasis
    {X : Type u} [TopologicalSpace X] [RegularSpace X] {ι : ℕ → Type v}
    (B : ∀ n, ι n → Set X)
    (hB : IsTopologicalBasis (⋃ n, range (B n)))
    (hfin : ∀ n, LocallyFinite (B n)) (U : Set X) (hU : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ k, IsClosed (C k)) ∧
      (∀ k, C k ⊆ U) ∧ (⋃ k, C k) = U := by
  classical
  let C : ℕ → Set X := fun n =>
    ⋃ a : {a : ι n // closure (B n a) ⊆ U}, closure (B n a)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    have hloc : LocallyFinite
        (fun a : {a : ι n // closure (B n a) ⊆ U} => closure (B n a)) :=
      (hfin n).closure.comp_injective Subtype.val_injective
    exact hloc.isClosed_iUnion fun _ => isClosed_closure
  · intro n x hx
    rcases mem_iUnion.mp hx with ⟨a, hxa⟩
    exact a.property hxa
  · apply Subset.antisymm
    · intro x hx
      rcases mem_iUnion.mp hx with ⟨n, hx⟩
      rcases mem_iUnion.mp hx with ⟨a, hxa⟩
      exact a.property hxa
    · intro x hx
      obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_closure_subset (hU.mem_nhds hx)
      rcases mem_iUnion.mp hV with ⟨n, a, rfl⟩
      exact mem_iUnion.mpr
        ⟨n, mem_iUnion.mpr ⟨⟨a, hVU⟩, subset_closure hxV⟩⟩

/-- Continuous coordinates whose nonzero loci form a locally finite family give a continuous
finite-support map for the `WithLp 1` pseudometric. No additive structure on the
coordinate space is required. -/
private theorem continuous_toLp_one_ofSupportFinite
    {X : Type u} {ι : Type v} {E : Type w}
    [TopologicalSpace X] [Zero E] [PseudoMetricSpace E] [Fact ((1 : NNReal) ≤ 1)]
    {f : ι → X → E} (hl : LocallyFinite fun i => Function.support (f i))
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => WithLp.toLp ((1 : NNReal) : ENNReal)
      (Finsupp.ofSupportFinite (fun i => f i x)
        (show (Function.support (fun i => f i x)).Finite from hl.point_finite x))) := by
  classical
  let F : X → WithLp ((1 : NNReal) : ENNReal) (ι →₀ E) := fun x =>
    WithLp.toLp _ (Finsupp.ofSupportFinite (fun i => f i x)
      (show (Function.support (fun i => f i x)).Finite from hl.point_finite x))
  change Continuous F
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨t, ht, hfin⟩ := hl x
  let s : Finset ι := hfin.toFinset
  have hzero : ∀ y ∈ t, ∀ i ∉ s, f i y = 0 := by
    intro y hy i hi
    by_contra hne
    exact hi (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hdist : ∀ y ∈ t, dist (F y) (F x) = ∑ i ∈ s, dist (f i y) (f i x) := by
    intro y hy
    have hsupp : ((F y).ofLp.zipWith dist (dist_self _) (F x).ofLp).support ⊆ s := by
      intro i hi
      by_contra his
      have hz : ((F y).ofLp.zipWith dist (dist_self _) (F x).ofLp) i = 0 := by
        change dist (f i y) (f i x) = 0
        rw [hzero y hy i his, hzero x (mem_of_mem_nhds ht) i his, dist_self]
      exact (Finsupp.mem_support_iff.mp hi) hz
    rw [Finsupp.dist_def]
    simp only [NNReal.coe_one, inv_one, Real.rpow_one]
    exact Finsupp.sum_of_support_subset _ hsupp _ (by intro i hi; rfl)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hsum : Tendsto (fun y => ∑ i ∈ s, dist (f i y) (f i x)) (𝓝 x) (𝓝 0) := by
    have hcont : Continuous (fun y => ∑ i ∈ s, dist (f i y) (f i x)) :=
      continuous_finsetSum s (fun i _ => (hf i).dist continuous_const)
    have hx : Tendsto (fun y => ∑ i ∈ s, dist (f i y) (f i x))
        (𝓝 x) (𝓝 (∑ i ∈ s, dist (f i x) (f i x))) := hcont.continuousAt
    simpa only [dist_self, Finset.sum_const_zero] using hx
  apply hsum.congr'
  filter_upwards [ht] with y hy using (hdist y hy).symm

/-- The Nagata–Smirnov metrization criterion: a normal T₁ space with a basis in countably many
locally finite indexed levels is metrizable.
Local finiteness counts the original indices, including repetitions. -/
private theorem metrizableSpace_of_sigmaLocallyFinite_isTopologicalBasis
    {X : Type u} [TopologicalSpace X] [T4Space X] {ι : ℕ → Type v}
    (B : ∀ n, ι n → Set X)
    (hB : IsTopologicalBasis (⋃ n, range (B n)))
    (hfin : ∀ n, LocallyFinite (B n)) : MetrizableSpace X := by
  classical
  have hopen : ∀ n a, IsOpen (B n a) := fun n a =>
    hB.isOpen (mem_iUnion.mpr ⟨n, mem_range_self a⟩)
  have hexhaust : ∀ n a, ∃ C : ℕ → Set X,
      (∀ m, IsClosed (C m)) ∧ (∀ m, C m ⊆ B n a) ∧ (⋃ m, C m) = B n a := by
    intro n a
    exact exists_isClosed_iUnion_eq_of_sigmaLocallyFinite_isTopologicalBasis
      B hB hfin (B n a) (hopen n a)
  choose C hCclosed hCsub hCunion using hexhaust
  have hury : ∀ n a m, ∃ f : C(X, ℝ),
      EqOn f 0 (B n a)ᶜ ∧ EqOn f 1 (C n a m) := by
    intro n a m
    have hd : Disjoint (B n a)ᶜ (C n a m) := by
      refine disjoint_left.mpr ?_
      intro x hx hxC
      exact hx (hCsub n a m hxC)
    obtain ⟨f, hfzero, hfone, -⟩ := exists_continuous_zero_one_of_isClosed
      (hopen n a).isClosed_compl (hCclosed n a m) hd
    exact ⟨f, hfzero, hfone⟩
  choose ρ hρzero hρone using hury
  have hρfin : ∀ n m,
      LocallyFinite (fun a : ι n => Function.support (fun x => ρ n a m x)) := by
    intro n m
    refine (hfin n).subset ?_
    intro a x hx
    by_contra hxB
    exact hx (hρzero n a m hxB)
  letI : Fact (1 ≤ (1 : ℝ≥0)) := ⟨le_rfl⟩
  -- The countable-product metric has exactly the product uniformity.
  let : MetricSpace
      (∀ nm : ℕ × ℕ, WithLp ((1 : ℝ≥0) : ℝ≥0∞) (ι nm.1 →₀ ℝ)) :=
    PiCountable.metricSpace
  let Φ : X → ∀ nm : ℕ × ℕ,
      WithLp ((1 : ℝ≥0) : ℝ≥0∞) (ι nm.1 →₀ ℝ) := fun x nm =>
    WithLp.toLp ((1 : ℝ≥0) : ℝ≥0∞)
      (Finsupp.ofSupportFinite (fun a => ρ nm.1 a nm.2 x)
        (show (Function.support (fun a => ρ nm.1 a nm.2 x)).Finite from
          (hρfin nm.1 nm.2).point_finite x))
  have hΦ : Continuous Φ := by
    apply continuous_pi
    intro nm
    exact continuous_toLp_one_ofSupportFinite (hρfin nm.1 nm.2)
      (fun a => (ρ nm.1 a nm.2).continuous)
  -- A coefficient is 1-Lipschitz for the finite-support ℓ¹ metric.
  have heval : ∀ n (a : ι n),
      Continuous (fun z : WithLp ((1 : ℝ≥0) : ℝ≥0∞) (ι n →₀ ℝ) => z.ofLp a) := by
    intro n a
    have hlip : LipschitzWith 1
        (fun z : WithLp ((1 : ℝ≥0) : ℝ≥0∞) (ι n →₀ ℝ) => z.ofLp a) := by
      apply LipschitzWith.mk_one
      intro f g
      rw [Finsupp.dist_def]
      simp only [NNReal.coe_one, inv_one, Real.rpow_one]
      let d : ι n →₀ ℝ := f.ofLp.zipWith dist (dist_self _) g.ofLp
      change d a ≤ ∑ b ∈ d.support, d b
      by_cases ha : a ∈ d.support
      · exact Finset.single_le_sum
          (fun b _ => show (0 : ℝ) ≤ dist (f.ofLp b) (g.ofLp b) from dist_nonneg) ha
      · rw [Finsupp.notMem_support_iff.mp ha]
        exact Finset.sum_nonneg
          (fun b _ => show (0 : ℝ) ≤ dist (f.ofLp b) (g.ofLp b) from dist_nonneg)
    exact hlip.continuous
  have hind : Topology.IsInducing Φ := by
    apply Topology.isInducing_iff_nhds.mpr
    intro x
    apply le_antisymm
    · exact hΦ.continuousAt.le_comap
    · intro U hU
      obtain ⟨V, hVB, hxV, hVU⟩ := hB.mem_nhds_iff.mp hU
      rcases mem_iUnion.mp hVB with ⟨n, a, rfl⟩
      have hxC : x ∈ ⋃ m, C n a m := by
        rw [hCunion n a]
        exact hxV
      obtain ⟨m, hxm⟩ := mem_iUnion.mp hxC
      let W : Set (∀ nm : ℕ × ℕ,
          WithLp ((1 : ℝ≥0) : ℝ≥0∞) (ι nm.1 →₀ ℝ)) :=
        {z | (1 / 2 : ℝ) < (z (n, m)).ofLp a}
      have hW : IsOpen W :=
        isOpen_lt continuous_const ((heval n a).comp (continuous_apply (n, m)))
      refine Filter.mem_comap.mpr ⟨W, hW.mem_nhds ?_, ?_⟩
      · change (1 / 2 : ℝ) < ρ n a m x
        rw [hρone n a m hxm]
        norm_num
      · intro y hy
        apply hVU
        by_contra hyB
        change (1 / 2 : ℝ) < ρ n a m y at hy
        have hyzero : ρ n a m y = 0 := hρzero n a m hyB
        rw [hyzero] at hy
        norm_num at hy
  exact hind.isEmbedding.metrizableSpace


-- Nyikos, Problem 4: find an increasing metrizable open cover.
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] (U : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) → (⋃ n, U n) = univ →
      ∃ M : ℕ → Set X,
        Monotone M ∧ (∀ n, IsOpen (M n)) ∧ (∀ n, MetrizableSpace (M n)) ∧
          (⋃ n, M n) = univ

-- Dowker's shrinking condition for sequences with metrizable complements.
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] (F : ℕ → Set X),
    Antitone F → (∀ n, IsClosed (F n)) → (∀ n, MetrizableSpace ((F n)ᶜ : Set X)) →
      (⋂ n, F n) = ∅ →
        ∃ G : ℕ → Set X,
          (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ (⋂ n, closure (G n)) = ∅

theorem main : H1 → H2 → type_of% @OMA.S_mo_454499.main := by
  intro hMonotone hShrink X _ _ _ U hUopen hUmetric hUcover
  obtain ⟨M, hMmono, hMopen, hMmetric, hMcover⟩ := hMonotone X U hUopen hUmetric hUcover
  let F : ℕ → Set X := fun n ↦ (M n)ᶜ
  have hFanti : Antitone F := fun _ _ h ↦ compl_subset_compl.mpr (hMmono h)
  have hFclosed (n : ℕ) : IsClosed (F n) := (hMopen n).isClosed_compl
  have hFmetric (n : ℕ) : MetrizableSpace ((F n)ᶜ : Set X) := by
    have hFM : (F n)ᶜ = M n := compl_compl (M n)
    exact Eq.mpr (congrArg (fun V : Set X ↦ MetrizableSpace V) hFM) (hMmetric n)
  have hFempty : (⋂ n, F n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hMcover x
    exact (mem_iInter.mp hx n) hn
  obtain ⟨G, hGopen, hFG, hGempty⟩ := hShrink X F hFanti hFclosed hFmetric hFempty
  let W : ℕ → Set X := fun n ↦ (closure (G n))ᶜ
  have hWopen (n : ℕ) : IsOpen (W n) := isClosed_closure.isOpen_compl
  have hWM (n : ℕ) : closure (W n) ⊆ M n := by
    have hWG : W n ⊆ (G n)ᶜ := compl_subset_compl.mpr subset_closure
    have hGF : (G n)ᶜ ⊆ (F n)ᶜ := compl_subset_compl.mpr (hFG n)
    have h := (closure_minimal hWG (hGopen n).isClosed_compl).trans hGF
    simpa only [F, compl_compl] using h
  have hWcover : (⋃ n, W n) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_contra h
    have hx : x ∈ ⋂ n, closure (G n) := mem_iInter.mpr fun n ↦ by
      by_contra hn
      exact h ⟨n, hn⟩
    rw [hGempty] at hx
    exact hx
  have localBases (n : ℕ) : ∃ B : ℕ → M n → Set (M n),
      (∀ k, LocallyFinite (B k)) ∧ IsTopologicalBasis (⋃ k, range (B k)) := by
    letI : MetrizableSpace (M n) := hMmetric n
    exact metric_basis_layers (M n)
  choose B hBfinite hBasis using localBases
  let C : (q : ℕ × ℕ) → M q.1 → Set X := fun q y ↦ W q.1 ∩ (Subtype.val '' B q.1 q.2 y)
  have hBasisPairs : IsTopologicalBasis (⋃ q, range (C q)) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro V hV
      obtain ⟨⟨n, k⟩, hk⟩ := mem_iUnion.mp hV
      obtain ⟨y, rfl⟩ := hk
      exact (hWopen n).inter ((hMopen n).isOpenMap_subtype_val _
        ((hBasis n).isOpen (mem_iUnion_of_mem k (mem_range_self y))))
    · intro x V hx hV
      obtain ⟨n, hxn⟩ := iUnion_eq_univ_iff.mp hWcover x
      let y : M n := ⟨x, hWM n (subset_closure hxn)⟩
      have hy : y ∈ (Subtype.val ⁻¹' V : Set (M n)) := hx
      obtain ⟨S, hS, hyS, hSV⟩ := (hBasis n).exists_subset_of_mem_open hy
        (hV.preimage continuous_subtype_val)
      obtain ⟨k, hk⟩ := mem_iUnion.mp hS
      obtain ⟨z, rfl⟩ := hk
      refine ⟨C (n, k) z, mem_iUnion_of_mem (n, k) (mem_range_self z),
        ⟨hxn, ⟨y, hyS, rfl⟩⟩, ?_⟩
      rintro a ⟨_, b, hb, rfl⟩
      exact hSV hb
  let D : (j : ℕ) → M (Nat.unpair j).1 → Set X := fun j ↦ C (Nat.unpair j)
  have hRange : (⋃ j, range (D j)) = ⋃ q, range (C q) := by
    ext S
    constructor
    · intro hS
      obtain ⟨j, hj⟩ := mem_iUnion.mp hS
      exact mem_iUnion_of_mem (Nat.unpair j) hj
    · intro hS
      obtain ⟨⟨n, k⟩, hk⟩ := mem_iUnion.mp hS
      apply mem_iUnion_of_mem (Nat.pair n k)
      change S ∈ range (C (Nat.unpair (Nat.pair n k)))
      exact Eq.mpr
        (congrArg (fun q : ℕ × ℕ ↦ S ∈ range (C q)) (Nat.unpair_pair n k)) hk
  have hBasisNat : IsTopologicalBasis (⋃ j, range (D j)) := by
    rwa [hRange]
  refine metrizableSpace_of_sigmaLocallyFinite_isTopologicalBasis D hBasisNat ?_
  intro j
  exact locallyFinite_clipped (hMopen (Nat.unpair j).1) (hWM (Nat.unpair j).1)
    (B (Nat.unpair j).1 (Nat.unpair j).2) (hBfinite (Nat.unpair j).1 (Nat.unpair j).2)

end OMA.R_mo_454499_R1

