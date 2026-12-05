import OMAStatements.S_wp_filling_area_conjecture

-- Reduction wp-filling-area-conjecture.R1 of Filling area conjecture
-- Credit: @eltociear

/-!
Gromov's filling area conjecture, step R1: unconditional resolution of low ambient dimensions
(`N ≤ 1`) and zero-length boundaries, together with boundary inclusion, chord-intrinsic metric
bounds, and the topological disk (genus-`0`) versus higher-genus split.

What this file proves unconditionally:
1. Boundary Inclusion and Surface Nonemptiness (`boundary_subset` and `surface_nonempty`):
   Every boundary point `p ∈ boundary M` lies in `M` via `0 ≤ (0 : ℝ)` in the upper half-plane
   chart image `φ '' (W ∩ upperHalf) = M ∩ U`, and `IsConnected (boundary M)` implies `M.Nonempty`.
2. Ambient Euclidean Dimension Bound (`two_le_ambient_dim`):
   At any point of a nonempty smooth surface with boundary `M ⊆ ℝᴺ`, injectivity of `fderiv ℝ φ u`
   maps `Plane` linearly and injectively into `EuclideanSpace ℝ (Fin N)`, forcing `2 ≤ N` and
   discharging `N = 0` and `N = 1` unconditionally.
3. Chord-Length Lower Bound and Set Antitonicity for Intrinsic Distance (`edist_le_intrinsicDist`
   and `intrinsicDist_anti`):
   Via `eVariationOn.edist_le`, Euclidean distance bounds intrinsic distance from below on every
   subset `S ⊆ ℝᴺ`, and `S ⊆ T` implies `intrinsicDist T x y ≤ intrinsicDist S x y`.
4. Zero-Length Boundary Discharge (`filling_ineq_of_boundary_measure_zero`):
   When `μH[1] (boundary M) = 0`, `(μH[1] (boundary M)) ^ 2 = 0` satisfies the filling inequality.

Remaining two-way topological split (`2 ≤ N`, `M.Nonempty`, `boundary M ⊆ M`, `0 < μH[1] ∂M`):
* `H1`: Topological disks `Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1)` — proved by M. Gromov
  (1983, Filling Riemannian manifolds, Section 5.5B).
* `H2`: Non-disk surfaces `¬ Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1)` — higher-genus open
  core of Gromov's filling area conjecture.
-/

open MeasureTheory Set OMA.S_wp_filling_area_conjecture
open scoped ContDiff ENNReal

namespace OMA.R_wp_filling_area_conjecture_R1

/-- Every boundary point of `M` belongs to `M`. -/
private lemma boundary_subset {N : ℕ} (M : Set (EuclideanSpace ℝ (Fin N))) :
    boundary M ⊆ M := by
  rintro p ⟨W, φ, hchart, u, huW, hu1, rfl⟩
  rcases hchart with ⟨_, _, _, _, _, U, _, himg⟩
  have huWH : u ∈ W ∩ upperHalf := ⟨huW, by simp [upperHalf, hu1]⟩
  have hmem : φ u ∈ φ '' (W ∩ upperHalf) := ⟨u, huWH, rfl⟩
  rw [himg] at hmem
  exact hmem.1

/-- Connectedness of `boundary M` implies `M.Nonempty`. -/
private lemma surface_nonempty {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (hconn : IsConnected (boundary M)) : M.Nonempty :=
  hconn.nonempty.mono (boundary_subset M)

/-- Every nonempty smooth embedded surface with boundary in `ℝᴺ` requires ambient dimension
`2 ≤ N`. -/
private lemma two_le_ambient_dim {N : ℕ} {M : Set (EuclideanSpace ℝ (Fin N))}
    (hsurf : IsSurfaceWithBoundary M) (hne : M.Nonempty) : 2 ≤ N := by
  rcases hne with ⟨p, hp⟩
  rcases hsurf p hp with ⟨W, φ, hchart, u, huWH, _⟩
  have hinj : Function.Injective (fderiv ℝ φ u).toLinearMap := hchart.2.2.1 u huWH
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Plane, finrank_euclideanSpace_fin] using hle

/-- Extrinsic Euclidean distance bounds intrinsic path distance from below on any set `S`. -/
private lemma edist_le_intrinsicDist {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) : edist x y ≤ intrinsicDist S x y := by
  unfold intrinsicDist
  refine le_iInf fun γ => le_iInf fun _ => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => ?_
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa [h0, h1] using eVariationOn.edist_le γ h0_mem h1_mem

/-- Enlarging the ambient subset `S ⊆ T` can only decrease or preserve `intrinsicDist`. -/
private lemma intrinsicDist_anti {N : ℕ} {S T : Set (EuclideanSpace ℝ (Fin N))} (hST : S ⊆ T)
    (x y : EuclideanSpace ℝ (Fin N)) : intrinsicDist T x y ≤ intrinsicDist S x y := by
  unfold intrinsicDist
  refine le_iInf fun γ => le_iInf fun hcont => le_iInf fun hmaps => le_iInf fun h0 =>
    le_iInf fun h1 => ?_
  exact iInf_le_of_le γ (iInf_le_of_le hcont
    (iInf_le_of_le (hmaps.mono_right hST) (iInf_le_of_le h0 (iInf_le _ h1))))

/-- Unconditional discharge when the boundary has zero `1`-dimensional Hausdorff measure. -/
private lemma filling_ineq_of_boundary_measure_zero {N : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin N))) (h0 : μH[1] (boundary M) = 0) :
    (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M) := by
  simp [h0]

/-- Genus-`0` / topological disk case of Gromov's filling area conjecture (proved by M. Gromov,
1983): every compact orientable smooth surface `M ⊆ ℝᴺ` (`2 ≤ N`) homeomorphic to the closed unit
disk `Metric.closedBall (0 : Plane) 1` that fills its positive-length connected boundary curve
isometrically satisfies the hemisphere area bound. -/
def H1 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    2 ≤ N → M.Nonempty → boundary M ⊆ M → 0 < μH[1] (boundary M) →
    (∀ x ∈ boundary M, ∀ y ∈ boundary M,
      edist x y ≤ intrinsicDist M x y ∧ intrinsicDist M x y ≤ intrinsicDist (boundary M) x y) →
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) → IsIsometricFilling M →
    Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1) →
    (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

/-- Higher-genus / non-disk case of Gromov's filling area conjecture (`2 ≤ N`, positive boundary
length, and `M` not homeomorphic to the closed unit disk). -/
def H2 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    2 ≤ N → M.Nonempty → boundary M ⊆ M → 0 < μH[1] (boundary M) →
    (∀ x ∈ boundary M, ∀ y ∈ boundary M,
      edist x y ≤ intrinsicDist M x y ∧ intrinsicDist M x y ≤ intrinsicDist (boundary M) x y) →
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) → IsIsometricFilling M →
    ¬ Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1) →
    (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

theorem main : H1 → H2 → type_of% @OMA.S_wp_filling_area_conjecture.main := by
  intro h1 h2 N M hcomp hsurf horient hconn hiso
  by_cases hlen0 : μH[1] (boundary M) = 0
  · exact filling_ineq_of_boundary_measure_zero M hlen0
  · have hlen_pos : 0 < μH[1] (boundary M) := pos_iff_ne_zero.mpr hlen0
    have hsub : boundary M ⊆ M := boundary_subset M
    have hne : M.Nonempty := surface_nonempty hconn
    have hdim : 2 ≤ N := two_le_ambient_dim hsurf hne
    have hmetric : ∀ x ∈ boundary M, ∀ y ∈ boundary M,
        edist x y ≤ intrinsicDist M x y ∧
          intrinsicDist M x y ≤ intrinsicDist (boundary M) x y :=
      fun x _ y _ => ⟨edist_le_intrinsicDist M x y, intrinsicDist_anti hsub x y⟩
    by_cases hdisk : Nonempty (M ≃ₜ Metric.closedBall (0 : Plane) 1)
    · exact h1 N M hdim hne hsub hlen_pos hmetric hcomp hsurf horient hconn hiso hdisk
    · exact h2 N M hdim hne hsub hlen_pos hmetric hcomp hsurf horient hconn hiso hdisk

end OMA.R_wp_filling_area_conjecture_R1
