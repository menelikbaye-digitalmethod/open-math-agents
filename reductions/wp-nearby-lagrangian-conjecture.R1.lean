import OMAStatements.S_wp_nearby_lagrangian_conjecture

-- Reduction wp-nearby-lagrangian-conjecture.R1 of Arnold's Nearby Lagrangian Conjecture

/-!
Reflexivity of Hamiltonian Isotopy, Zero-Dimensional Proof, and Dimension Split

Proves unconditionally:
1. Reflexivity of Hamiltonian Isotopy (`liouville_zero`, `symplectic_zero_left`,
   `hamiltonianIsotopic_refl`): for every `n : ℕ`, smooth manifold `Q`, and subset
   `S : Set (Cotangent n Q)`, `HamiltonianIsotopic S S` holds via the zero Hamiltonian `H = 0`
   (compactly supported on `∅`) and the stationary flow `flow (t, z) = z` (realized at every time
   `t` by the identity diffeomorphism), resolving `range e = range (zeroSection ...)` across all
   dimensions `n`.
2. Zero-Dimensional Nearby Lagrangian Theorem (`subsingleton_zero_manifold`,
   `tangentSpace_zero_eq_zero`, `cotangent_zero_eq`, `nearby_lagrangian_zero`): in dimension
   `n = 0`, every chart on `Q` maps an open neighborhood injectively into `Model 0` (`Fin 0 → ℝ`),
   making every singleton `{x}` clopen in connected `Q`; hence both `Q` and `Cotangent 0 Q` have a
   single point, forcing `range e = range (zeroSection ...)` and proving `n = 0` unconditionally.

Splits the remaining nontrivial exact Lagrangian embeddings (`1 ≤ n`,
`range e ≠ range (zeroSection ...)`) by manifold dimension `n`:
* `H1`: Dimension `n = 1` (exact Lagrangians in cotangent bundles of compact connected `1`-manifolds
  `Q ≅ S¹` — classically proved theorem via exactness of `p dq` around closed curves).
* `H2`: Higher dimensions (`2 ≤ n` — the open Arnold Nearby Lagrangian Conjecture).
-/

namespace OMA.R_wp_nearby_lagrangian_conjecture_R1

open Manifold Bundle Set OMA.S_wp_nearby_lagrangian_conjecture
open scoped Manifold ContDiff Bundle

/-- The canonical Liouville one-form vanishes on the zero tangent vector. -/
private lemma liouville_zero {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q] (z : Cotangent n Q) :
    liouville z 0 = 0 :=
  (congrArg z.2 (mfderiv (CotModel n) (𝓡 n) (fun w : Cotangent n Q => w.1) z).map_zero).trans
    z.2.map_zero

/-- Evaluating the canonical symplectic form on `0` in its first argument yields `0`. -/
private lemma symplectic_zero_left {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q] (z : Cotangent n Q)
    (w : TangentSpace (CotModel n) z) :
    symplectic z 0 w = 0 := by
  let c := extChartAt (CotModel n) z
  let a := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z 0
  let b := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z w
  let pullback := fun (u x : Model n × DualModel n) =>
    liouville (c.symm x) (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u)
  have ha0 : a = 0 := (mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z).map_zero
  have haE : (a : Model n × DualModel n) = (0 : Model n × DualModel n) := ha0
  have hterm1 : fderiv ℝ (pullback b) (c z) a = 0 :=
    (congrArg (fderiv ℝ (pullback b) (c z)) haE).trans (fderiv ℝ (pullback b) (c z)).map_zero
  have hpull0 : pullback a = fun _ => (0 : ℝ) := by
    funext x
    have hm0 :
        mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x
          (0 : TangentSpace 𝓘(ℝ, Model n × DualModel n) x) = 0 :=
      (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x).map_zero
    exact (congrArg (fun u : Model n × DualModel n => pullback u x) haE).trans
      ((congrArg (liouville (c.symm x)) hm0).trans (liouville_zero (c.symm x)))
  have hterm2 : fderiv ℝ (pullback a) (c z) b = 0 :=
    (congrArg (fun g => fderiv ℝ g (c z) b) hpull0).trans
      (by rw [fderiv_const_apply]; rfl)
  exact (congrArg₂ Sub.sub hterm1 hterm2).trans (sub_zero 0)

/-- Every subset `S` of `Cotangent n Q` is Hamiltonian isotopic to itself via `H = 0` and the
stationary flow `flow (t, z) = z`. -/
private lemma hamiltonianIsotopic_refl {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    (S : Set (Cotangent n Q)) :
    HamiltonianIsotopic S S := by
  refine ⟨fun _ => 0, Prod.snd, contMDiff_const, contMDiff_snd,
    ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩,
    fun _ => rfl,
    fun _ _ => ⟨⟨Equiv.refl _, contMDiff_id, contMDiff_id⟩, fun _ => rfl⟩,
    fun t _ z w => ?_, ?_⟩
  · dsimp only
    have hm1 : mfderiv 𝓘(ℝ, ℝ) (CotModel n) (fun _ : ℝ => z) t 1 = 0 := by
      rw [mfderiv_const]; rfl
    have hm2 : mfderiv (CotModel n) 𝓘(ℝ, ℝ) (fun _ : Cotangent n Q => (0 : ℝ)) z w = 0 := by
      rw [mfderiv_const]; rfl
    exact ((congrArg (fun v => symplectic z v w) hm1).trans (symplectic_zero_left z w)).trans
      ((congrArg Neg.neg hm2).trans neg_zero).symm
  · ext z
    simp only [mem_image, exists_eq_right]

/-- Every connected `T2` manifold modelled on `Model 0` has at most one point. -/
private lemma subsingleton_zero_manifold {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [ConnectedSpace Q] [ChartedSpace (Model 0) Q] (x y : Q) : x = y := by
  have hmodel_eq : ∀ u v : Model 0, u = v := fun u v => PiLp.ext fun i => i.elim0
  have hsrc_eq : (chartAt (Model 0) x).source = ({x} : Set Q) := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr (mem_chart_source (Model 0) x))
    exact mem_singleton_iff.mpr
      ((chartAt (Model 0) x).injOn hz (mem_chart_source (Model 0) x) (hmodel_eq _ _))
  have hopen : IsOpen ({x} : Set Q) := by
    rw [← hsrc_eq]
    exact (chartAt (Model 0) x).open_source
  have hclopen : IsClopen ({x} : Set Q) := ⟨isClosed_singleton, hopen⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact absurd (mem_singleton x) (hempty ▸ notMem_empty x)
  · have hy_mem : y ∈ ({x} : Set Q) := by
      rw [huniv]
      exact mem_univ y
    exact (mem_singleton_iff.mp hy_mem).symm

/-- Every `0`-dimensional tangent vector vanishes. -/
private lemma tangentSpace_zero_eq_zero {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 0) Q] {x : Q} (v : TangentSpace (𝓡 0) x) : v = 0 := by
  unfold TangentSpace at v ⊢
  exact PiLp.ext fun i => i.elim0

/-- Every two points of `Cotangent 0 Q` over a connected `T2` `0`-manifold `Q` are equal. -/
private lemma cotangent_zero_eq {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [ConnectedSpace Q] [ChartedSpace (Model 0) Q] (z₁ z₂ : Cotangent 0 Q) : z₁ = z₂ := by
  rcases z₁ with ⟨x₁, α₁⟩
  rcases z₂ with ⟨x₂, α₂⟩
  have hx : x₁ = x₂ := subsingleton_zero_manifold x₁ x₂
  subst hx
  congr 1
  ext v
  rw [tangentSpace_zero_eq_zero v, map_zero, map_zero]

/-- Complete unconditional proof of Arnold's Nearby Lagrangian Conjecture in dimension `n = 0`. -/
private lemma nearby_lagrangian_zero (Q L : Type)
    [TopologicalSpace Q] [T2Space Q] [ConnectedSpace Q]
    [ChartedSpace (Model 0) Q] [IsManifold (𝓡 0) ∞ Q]
    [TopologicalSpace L] [ConnectedSpace L]
    (e : L → Cotangent 0 Q) :
    HamiltonianIsotopic (range e)
      (range (Bundle.zeroSection (DualModel 0)
        (fun x : Q => TangentSpace (𝓡 0) x →L[ℝ] Bundle.Trivial Q ℝ x))) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨q₀⟩ := (inferInstance : Nonempty Q)
  let s₀ :=
    Bundle.zeroSection (DualModel 0)
      (fun x : Q => TangentSpace (𝓡 0) x →L[ℝ] Bundle.Trivial Q ℝ x)
  have hrange_eq : range e = range s₀ := by
    ext z
    constructor
    · intro _
      refine ⟨q₀, ?_⟩
      exact cotangent_zero_eq (s₀ q₀) z
    · intro _
      refine ⟨p₀, ?_⟩
      exact cotangent_zero_eq (e p₀) z
  rw [hrange_eq]
  exact hamiltonianIsotopic_refl (range s₀)

/-- Dimension `n = 1` Nearby Lagrangian Theorem (exact Lagrangians in cotangent bundles of compact
connected `1`-manifolds). -/
def H1 : Prop :=
  ∀ (Q L : Type)
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace (Model 1) L] [IsManifold (𝓡 1) ∞ L]
    (e : L → Cotangent 1 Q),
    range e ≠
      range (Bundle.zeroSection (DualModel 1)
        (fun x : Q => TangentSpace (𝓡 1) x →L[ℝ] Bundle.Trivial Q ℝ x)) →
    IsExactLagrangian e →
      HamiltonianIsotopic (range e)
        (range (Bundle.zeroSection (DualModel 1)
          (fun x : Q => TangentSpace (𝓡 1) x →L[ℝ] Bundle.Trivial Q ℝ x)))

/-- Higher-dimensional Arnold Nearby Lagrangian Conjecture (`2 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (Q L : Type)
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
    (e : L → Cotangent n Q),
    range e ≠
      range (Bundle.zeroSection (DualModel n)
        (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x)) →
    IsExactLagrangian e →
      HamiltonianIsotopic (range e)
        (range (Bundle.zeroSection (DualModel n)
          (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x)))

theorem main : H1 → H2 → type_of% @OMA.S_wp_nearby_lagrangian_conjecture.main := by
  intro h1 h2 n Q L _ _ _ _ _ _ _ _ _ _ _ _ e hexact
  by_cases heq :
      range e =
        range (Bundle.zeroSection (DualModel n)
          (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x))
  · rw [heq]
    exact hamiltonianIsotopic_refl _
  · rcases n with _ | _ | m
    · exact nearby_lagrangian_zero Q L e
    · exact h1 Q L e heq hexact
    · exact h2 (m + 2) (Nat.le_add_left 2 m) Q L e heq hexact

end OMA.R_wp_nearby_lagrangian_conjecture_R1
