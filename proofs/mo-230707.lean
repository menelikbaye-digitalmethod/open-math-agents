import OMAStatements.S_mo_230707
import Mathlib

/-
Proof of `OMA.S_mo_230707.main` (MathOverflow 230707): a net of finite-rank operators of norm
at most `lam` that converges to the identity in the point-weak topology (variant (1) of the
question) can be replaced by one that converges pointwise in norm (the `lam`-BAP). This is the
convex-combination argument the asker suspects, written with the Hahn-Banach theorem.

Step 1 (`OMA.aux230707_comb`). A linear combination `a S + b T` of two finite-rank operators
has finite rank: its range lies in the sum of the two ranges.

Step 2 (`OMA.aux230707_approx`). Assume (1), with net `(S i)`. Let `F` be a finite set of
vectors and `ε > 0`. In the finite product `F → X` (sup norm) consider the set
`K = { (T x)_{x ∈ F} : T of finite rank, ‖T‖ ≤ lam }`. It is convex, by Step 1 and the triangle
inequality. Claim: the point `p₀ = (x)_{x ∈ F}` is in the norm closure of `K`. Otherwise the
geometric Hahn-Banach theorem gives a continuous linear functional `f` on `F → X` and a real
`s` with `re f < s` on the closure of `K` and `s < re f p₀`. A continuous linear functional on
a finite product is the sum of its restrictions to the factors:
`f p = ∑ x ∈ F, f_x (p x)` with `f_x` continuous linear functionals on `X`. Each
`(S i x)_{x ∈ F}` is in `K`, so `re f ((S i x)_x) < s` for all `i`. By the weak convergence
`f_x (S i x) → f_x x` for each `x`, hence `f ((S i x)_x) → f p₀` and `re f p₀ ≤ s`, a
contradiction. So there is `T` of finite rank with `‖T‖ ≤ lam` and `‖T x - x‖ < ε` for all
`x ∈ F`.

Step 3 (`OMA.solution`). Index a new net by the directed set `Finset X × ℕ` (inclusion on the
first factor, the usual order on the second), and for `(F, n)` choose by Step 2 an operator
`S (F, n)` with `‖S (F, n) x - x‖ < 1 / (n + 1)` for all `x ∈ F`. Given `x` and `ε > 0` take `N`
with `1 / (N + 1) < ε`; for every index `(F, n) ≥ ({x}, N)` we have `x ∈ F` and
`‖S (F, n) x - x‖ < 1 / (n + 1) ≤ 1 / (N + 1) < ε`. So `‖S i x - x‖ → 0` along the net.
-/

open Filter Topology
open OMA.S_mo_230707

universe u v w

/-- A linear combination of two finite-rank operators has finite rank. -/
theorem OMA.aux230707_comb {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {S T : X →L[𝕜] X} (hS : IsFiniteRank S) (hT : IsFiniteRank T) (a b : 𝕜) :
    IsFiniteRank (a • S + b • T) := by
  unfold IsFiniteRank at *
  have := hS
  have := hT
  have hle : LinearMap.range ((a • S + b • T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤
      LinearMap.range (S : X →ₗ[𝕜] X) ⊔ LinearMap.range (T : X →ₗ[𝕜] X) := by
    rintro _ ⟨x, rfl⟩
    have hx : ((a • S + b • T : X →L[𝕜] X) : X →ₗ[𝕜] X) x = a • S x + b • T x := by simp
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨x, rfl⟩)
      (Submodule.smul_mem _ _ ⟨x, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- Key step: under (1), every finite set of vectors is moved by less than `ε` by some
finite-rank operator of norm at most `lam`. -/
theorem OMA.aux230707_approx {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (lam : ℝ) (h : HasPointWeakBAP.{u, v, w} 𝕜 X lam) (F : Finset X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : X →L[𝕜] X, IsFiniteRank T ∧ ‖T‖ ≤ lam ∧ ∀ x ∈ F, ‖T x - x‖ < ε := by
  classical
  obtain ⟨ι, hP, hD, hN, S, hfin, hnorm, hweak⟩ := h
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let K : Set (F → X) :=
    {p | ∃ T : X →L[𝕜] X, IsFiniteRank T ∧ ‖T‖ ≤ lam ∧ ∀ x : F, p x = T x}
  have hKconv : Convex ℝ K := by
    rintro p ⟨T, hT1, hT2, hT3⟩ q ⟨T', hT1', hT2', hT3'⟩ a b ha hb hab
    refine ⟨(a : 𝕜) • T + (b : 𝕜) • T', OMA.aux230707_comb hT1 hT1' _ _, ?_, ?_⟩
    · calc ‖(a : 𝕜) • T + (b : 𝕜) • T'‖ ≤ ‖(a : 𝕜) • T‖ + ‖(b : 𝕜) • T'‖ := norm_add_le _ _
        _ = a * ‖T‖ + b * ‖T'‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * lam + b * lam := by gcongr
        _ = lam := by rw [← add_mul, hab, one_mul]
    · intro x
      show a • p x + b • q x = (a : 𝕜) • T x + (b : 𝕜) • T' x
      rw [hT3 x, hT3' x, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  let p₀ : F → X := fun x => (x : X)
  have hmem : p₀ ∈ closure K := by
    by_contra hnot
    obtain ⟨f, s, hf1, hf2⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      hKconv.closure isClosed_closure hnot
    have hSK : ∀ i, (fun x : F => S i x) ∈ K := fun i => ⟨S i, hfin i, hnorm i, fun x => rfl⟩
    have hlt : ∀ i, RCLike.re (f (fun x : F => S i x)) < s :=
      fun i => hf1 _ (subset_closure (hSK i))
    have hsum : ∀ p : F → X,
        f p = ∑ x : F, f.comp (ContinuousLinearMap.single 𝕜 (fun _ : F => X) x) (p x) :=
      fun p => (ContinuousLinearMap.sum_comp_single 𝕜 (fun _ : F => X) f p).symm
    have htend : Tendsto (fun i => f (fun x : F => S i x)) atTop (𝓝 (f p₀)) := by
      rw [hsum p₀]
      simp only [hsum (fun x : F => S _ x)]
      refine tendsto_finsetSum _ fun x _ => ?_
      exact hweak x (f.comp (ContinuousLinearMap.single 𝕜 (fun _ : F => X) x))
    have htend' : Tendsto (fun i => RCLike.re (f (fun x : F => S i x))) atTop
        (𝓝 (RCLike.re (f p₀))) :=
      (RCLike.continuous_re.tendsto _).comp htend
    have hle : RCLike.re (f p₀) ≤ s := le_of_tendsto' htend' fun i => (hlt i).le
    linarith
  obtain ⟨q, ⟨T, hT1, hT2, hT3⟩, hq⟩ := Metric.mem_closure_iff.1 hmem ε hε
  refine ⟨T, hT1, hT2, fun x hx => ?_⟩
  have h1 := (dist_le_pi_dist p₀ q ⟨x, hx⟩).trans_lt hq
  rw [hT3, dist_comm, dist_eq_norm] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_230707.main := by
  intro 𝕜 _ X _ _ _ lam h
  classical
  have key : ∀ i : Finset X × ℕ, ∃ T : X →L[𝕜] X, IsFiniteRank T ∧ ‖T‖ ≤ lam ∧
      ∀ x ∈ i.1, ‖T x - x‖ < 1 / ((i.2 : ℝ) + 1) :=
    fun i => OMA.aux230707_approx lam h i.1 (by positivity)
  choose S hS1 hS2 hS3 using key
  refine ⟨Finset X × ℕ, inferInstance, inferInstance, inferInstance, S, hS1, hS2, fun x => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨({x}, N), fun i hi => ?_⟩
  have hx : x ∈ i.1 := hi.1 (Finset.mem_singleton_self x)
  have hN' : N ≤ i.2 := hi.2
  have h1 := hS3 i x hx
  have h2 : 1 / ((i.2 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ (i.2 : ℝ) := by exact_mod_cast hN'
    linarith
  rw [Real.dist_eq, sub_zero, abs_norm]
  linarith
