import OMAStatements.S_mo_201945
import Mathlib

/-!
Disproof. Counterexample: X = the natural numbers together with one free ultrafilter, as a
subspace of the Stone-Cech compactification (the space of ultrafilters on the naturals).
Every compact subset of X is finite, so the compact-open topology on C(X) is the topology of
pointwise convergence. E = all functions g on X vanishing at the free ultrafilter with
sum over n of |g n| at most 1 (all of them are continuous). E is absolutely convex and
pointwise compact, yet sup E is 1 at every natural number and 0 at the free ultrafilter.
-/

namespace OMA.P_mo_201945

open Filter Topology Set

/-- the underlying set: one free ultrafilter and all principal ones -/
def XS : Set (Ultrafilter ℕ) := {u | u = hyperfilter ℕ ∨ ∃ n : ℕ, u = pure n}

abbrev X : Type := XS

/-- the free point -/
noncomputable def pt : X := ⟨hyperfilter ℕ, Or.inl rfl⟩

/-- the isolated points -/
def ι (n : ℕ) : X := ⟨pure n, Or.inr ⟨n, rfl⟩⟩

lemma cases (x : X) : x = pt ∨ ∃ n, x = ι n := by
  obtain ⟨u, hu⟩ := x
  rcases hu with h | ⟨n, h⟩
  · left; exact Subtype.ext h
  · right; exact ⟨n, Subtype.ext h⟩

lemma hyper_ne_pure (n : ℕ) : (hyperfilter ℕ : Ultrafilter ℕ) ≠ pure n := by
  intro h
  have h1 : ({n}ᶜ : Set ℕ) ∈ hyperfilter ℕ := (Set.finite_singleton n).compl_mem_hyperfilter
  rw [h, Ultrafilter.mem_pure] at h1
  exact h1 rfl

lemma pt_ne (n : ℕ) : pt ≠ ι n := fun h => hyper_ne_pure n (congrArg Subtype.val h)

lemma ι_inj {m n : ℕ} : ι m = ι n ↔ m = n := by
  constructor
  · intro h
    have h1 : (pure m : Ultrafilter ℕ) = pure n := congrArg Subtype.val h
    have h2 : ({n} : Set ℕ) ∈ (pure m : Ultrafilter ℕ) := by
      rw [h1, Ultrafilter.mem_pure]; rfl
    rw [Ultrafilter.mem_pure] at h2
    exact h2
  · rintro rfl; rfl

lemma isOpen_basic (s : Set ℕ) : IsOpen {x : X | s ∈ x.1} :=
  (ultrafilter_isOpen_basic s).preimage continuous_subtype_val

lemma mem_basic_ι (s : Set ℕ) (n : ℕ) : ι n ∈ {x : X | s ∈ x.1} ↔ n ∈ s := by
  change s ∈ (pure n : Ultrafilter ℕ) ↔ n ∈ s
  exact Ultrafilter.mem_pure

/-- the pointwise compact set of functions -/
def Kfun : Set (X → ℝ) := {g | g pt = 0 ∧ ∀ s : Finset ℕ, ∑ n ∈ s, |g (ι n)| ≤ 1}

lemma abs_le_one {g : X → ℝ} (hg : g ∈ Kfun) (n : ℕ) : |g (ι n)| ≤ 1 := by
  simpa using hg.2 {n}

lemma finite_large {g : X → ℝ} (hg : g ∈ Kfun) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ε ≤ |g (ι n)|}.Finite := by
  by_contra hinf
  obtain ⟨s, hsF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈1 / ε⌉₊ + 1)
  have h1 : s.card • ε ≤ ∑ n ∈ s, |g (ι n)| :=
    Finset.card_nsmul_le_sum s _ ε (fun n hn => hsF hn)
  have h2 := hg.2 s
  rw [hcard, nsmul_eq_mul] at h1
  have h3 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : 1 < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * ε := by
    push_cast
    have : 1 / ε * ε = 1 := by field_simp
    nlinarith
  linarith

lemma cont_of_mem {g : X → ℝ} (hg : g ∈ Kfun) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases cases x with rfl | ⟨n, rfl⟩
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hF := finite_large hg hε
    have hU : IsOpen {x : X | {n : ℕ | ε ≤ |g (ι n)|}ᶜ ∈ x.1} := isOpen_basic _
    have hpt : pt ∈ {x : X | {n : ℕ | ε ≤ |g (ι n)|}ᶜ ∈ x.1} := by
      change _ ∈ hyperfilter ℕ
      exact hF.compl_mem_hyperfilter
    filter_upwards [hU.mem_nhds hpt] with y hy
    rw [hg.1]
    rcases cases y with rfl | ⟨m, rfl⟩
    · rw [hg.1]; simpa using hε
    · have hy : m ∈ {n : ℕ | ε ≤ |g (ι n)|}ᶜ := Ultrafilter.mem_pure.1 hy
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hy
      simpa [Real.dist_eq] using hy
  · have ho : IsOpen ({ι n} : Set X) := by
      have h := isOpen_basic {n}
      have e : {x : X | ({n} : Set ℕ) ∈ x.1} = {ι n} := by
        ext y
        rcases cases y with rfl | ⟨m, rfl⟩
        · simp only [Set.mem_singleton_iff, pt_ne, iff_false]
          intro h1
          have h2 : ({n}ᶜ : Set ℕ) ∈ hyperfilter ℕ :=
            (Set.finite_singleton n).compl_mem_hyperfilter
          have h3 : ({n} : Set ℕ) ∈ hyperfilter ℕ := h1
          have h4 := Filter.inter_mem h3 h2
          simp at h4
        · rw [mem_basic_ι, Set.mem_singleton_iff, Set.mem_singleton_iff, ι_inj]
      rwa [e] at h
    rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure _).1 ho]
    exact tendsto_pure_nhds g (ι n)

lemma exists_bad {A : Set ℕ} (hA : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ B ⊆ A ∧ B ∉ (hyperfilter ℕ : Ultrafilter ℕ) := by
  let e := hA.natEmbedding A
  have hinj : Function.Injective (fun k : ℕ => (e k : ℕ)) :=
    fun a b h => e.injective (Subtype.ext h)
  have i0 : (Set.range (fun k : ℕ => (e (2 * k) : ℕ))).Infinite :=
    Set.infinite_range_of_injective (fun a b h => by have := hinj h; omega)
  have i1 : (Set.range (fun k : ℕ => (e (2 * k + 1) : ℕ))).Infinite :=
    Set.infinite_range_of_injective (fun a b h => by have := hinj h; omega)
  by_cases h0 : Set.range (fun k : ℕ => (e (2 * k) : ℕ)) ∈ (hyperfilter ℕ : Ultrafilter ℕ)
  · refine ⟨_, i1, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact (e _).2
    · intro h1
      obtain ⟨m, ⟨k, hk⟩, ⟨l, hl⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem h0 h1)
      have := hinj (hk.trans hl.symm)
      omega
  · refine ⟨_, i0, ?_, h0⟩
    rintro _ ⟨k, rfl⟩; exact (e _).2

lemma compact_finite {A : Set X} (hA : IsCompact A) : A.Finite := by
  by_contra hinf
  have hA' : {n : ℕ | ι n ∈ A}.Infinite := by
    intro hfin
    apply hinf
    apply ((Set.finite_singleton pt).union (hfin.image ι)).subset
    intro x hx
    rcases cases x with rfl | ⟨n, rfl⟩
    · left; rfl
    · right; exact ⟨n, hx, rfl⟩
  obtain ⟨B, hBinf, hBA, hB⟩ := exists_bad hA'
  have hBc : Bᶜ ∈ (hyperfilter ℕ : Ultrafilter ℕ) := Ultrafilter.compl_mem_iff_notMem.2 hB
  let U : Option ℕ → Set X := fun i =>
    match i with
    | none => {x : X | Bᶜ ∈ x.1}
    | some n => {x : X | ({n} : Set ℕ) ∈ x.1}
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | none => exact isOpen_basic _
    | some n => exact isOpen_basic _
  have hcover : A ⊆ ⋃ i, U i := by
    intro x _
    rw [Set.mem_iUnion]
    rcases cases x with rfl | ⟨n, rfl⟩
    · exact ⟨none, hBc⟩
    · exact ⟨some n, (mem_basic_ι _ _).2 rfl⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U hUo hcover
  have hfin : {n : ℕ | some n ∈ t}.Finite :=
    Set.Finite.preimage (Option.some_injective ℕ).injOn t.finite_toSet
  obtain ⟨b, hbB, hbt⟩ := (hBinf.diff hfin).nonempty
  have hb := ht (hBA hbB)
  simp only [Set.mem_iUnion] at hb
  obtain ⟨i, hit, hi⟩ := hb
  cases i with
  | none =>
    have : b ∈ Bᶜ := (mem_basic_ι _ _).1 hi
    exact this hbB
  | some n =>
    have : b ∈ ({n} : Set ℕ) := (mem_basic_ι _ _).1 hi
    rw [Set.mem_singleton_iff] at this
    subst this
    exact hbt hit

lemma inducing_coe : IsInducing (DFunLike.coe : C(X, ℝ) → X → ℝ) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1 continuous_coeFun) ?_⟩
  rw [ContinuousMap.compactOpen_eq]
  apply le_generateFrom
  rintro _ ⟨K, hK, V, hV, rfl⟩
  have e : {f : C(X, ℝ) | Set.MapsTo f K V}
      = ⋂ x ∈ K, (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' {g | g x ∈ V} := by
    ext f
    simp [Set.MapsTo]
  have key : IsOpen[TopologicalSpace.induced (DFunLike.coe : C(X, ℝ) → X → ℝ) inferInstance]
      (⋂ x ∈ K, (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' {g | g x ∈ V}) := by
    apply @Set.Finite.isOpen_biInter _ _ (TopologicalSpace.induced _ _) _ _ (compact_finite hK)
    intro x _
    apply isOpen_induced
    have hV' : IsOpen V := hV
    exact hV'.preimage (continuous_apply x)
  rw [← e] at key
  exact key

lemma Kfun_compact : IsCompact Kfun := by
  have hcl : IsClosed Kfun := by
    have e : Kfun = {g : X → ℝ | g pt = 0} ∩ ⋂ s : Finset ℕ, {g | ∑ n ∈ s, |g (ι n)| ≤ 1} := by
      ext g; simp [Kfun]
    rw [e]
    apply IsClosed.inter (isClosed_eq (continuous_apply pt) continuous_const)
    apply isClosed_iInter
    intro s
    exact isClosed_le (continuous_finset_sum _ fun n _ => (continuous_apply (ι n)).abs)
      continuous_const
  have hsub : Kfun ⊆ Set.pi Set.univ (fun _ : X => Set.Icc (-1 : ℝ) 1) := by
    intro g hg x _
    rcases cases x with rfl | ⟨n, rfl⟩
    · rw [hg.1]; constructor <;> norm_num
    · exact abs_le.1 (abs_le_one hg n)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hcl hsub

/-- the counterexample family -/
def E : Set C(X, ℝ) := (DFunLike.coe : C(X, ℝ) → X → ℝ) ⁻¹' Kfun

lemma E_compact : IsCompact E := by
  refine (inducing_coe.isCompact_preimage_iff ?_).2 Kfun_compact
  intro g hg
  exact ⟨⟨g, cont_of_mem hg⟩, rfl⟩

lemma E_convex (a b : ℝ) (hab : |a| + |b| ≤ 1) (f : C(X, ℝ)) (hf : f ∈ E) (g : C(X, ℝ))
    (hg : g ∈ E) : a • f + b • g ∈ E := by
  have hf' : (f : X → ℝ) ∈ Kfun := hf
  have hg' : (g : X → ℝ) ∈ Kfun := hg
  change ((a • f + b • g : C(X, ℝ)) : X → ℝ) ∈ Kfun
  constructor
  · simp [hf'.1, hg'.1]
  · intro s
    have h1 : ∑ n ∈ s, |(a • f + b • g : C(X, ℝ)) (ι n)|
        ≤ ∑ n ∈ s, (|a| * |f (ι n)| + |b| * |g (ι n)|) := by
      apply Finset.sum_le_sum
      intro n _
      rw [← abs_mul, ← abs_mul]
      simpa using abs_add_le (a * f (ι n)) (b * g (ι n))
    have h2 : ∑ n ∈ s, (|a| * |f (ι n)| + |b| * |g (ι n)|)
        = |a| * ∑ n ∈ s, |f (ι n)| + |b| * ∑ n ∈ s, |g (ι n)| := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (hf'.2 s) (abs_nonneg a)
    have h4 := mul_le_mul_of_nonneg_left (hg'.2 s) (abs_nonneg b)
    linarith

open Classical in
/-- indicator of an isolated point -/
noncomputable def ind (n : ℕ) : X → ℝ := fun x => if x = ι n then 1 else 0

lemma ind_mem (n : ℕ) : ind n ∈ Kfun := by
  constructor
  · simp [ind, pt_ne]
  · intro s
    simp only [ind, ι_inj]
    have : ∀ m : ℕ, |(if m = n then (1 : ℝ) else 0)| = if m = n then 1 else 0 := by
      intro m; split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq']
    split_ifs <;> norm_num

end OMA.P_mo_201945

open OMA.P_mo_201945 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201945.main) := by
  intro h
  have hc := h X E E_convex E_compact.closure
  have h0 : sSup ((fun f : C(X, ℝ) => f pt) '' E) < 1 := by
    have : sSup ((fun f : C(X, ℝ) => f pt) '' E) ≤ 0 := by
      apply csSup_le
      · exact ⟨_, ⟨⟨ind 0, cont_of_mem (ind_mem 0)⟩, ind_mem 0, rfl⟩⟩
      · rintro _ ⟨f, hf, rfl⟩
        have hf' : (f : X → ℝ) ∈ Kfun := hf
        exact le_of_eq hf'.1
    linarith
  have h1 : ∀ n : ℕ, 1 ≤ sSup ((fun f : C(X, ℝ) => f (ι n)) '' E) := by
    intro n
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf' : (f : X → ℝ) ∈ Kfun := hf
      exact (le_abs_self _).trans (abs_le_one hf' n)
    · refine ⟨⟨ind n, cont_of_mem (ind_mem n)⟩, ind_mem n, ?_⟩
      simp [ind]
  have hU : IsOpen ((fun x : X => sSup ((fun f : C(X, ℝ) => f x) '' E)) ⁻¹' Set.Iio 1) :=
    isOpen_Iio.preimage hc
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have hpV : (hyperfilter ℕ : Ultrafilter ℕ) ∈ V := by
    have : pt ∈ Subtype.val ⁻¹' V := by rw [hVU]; exact h0
    exact this
  have h2 : (pure : ℕ → Ultrafilter ℕ) ⁻¹' V ∈ (hyperfilter ℕ : Ultrafilter ℕ) :=
    (Ultrafilter.tendsto_pure_self _) (hV.mem_nhds hpV)
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem h2
  have h3 : ι n ∈ Subtype.val ⁻¹' V := hn
  rw [hVU] at h3
  have h4 : sSup ((fun f : C(X, ℝ) => f (ι n)) '' E) < 1 := h3
  exact absurd (h1 n) (not_le.2 h4)
