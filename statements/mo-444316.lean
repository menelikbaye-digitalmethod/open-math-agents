import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Support

/-!
Problem: mo-444316 — Energy bounds for the pseudoholomorphic energy between almost Hermitian manifolds
Source: https://mathoverflow.net/questions/444316
LeftToSolve: https://lefttosolve.com/p/mo-444316
Credit: @dzako

Suppose that `(M, g, J_M)` and `(N, h, J_N)` are almost Hermitian manifolds. For a smooth
map `f : M → N`, its pseudoholomorphic energy is
  `E_+(f) = (1 / 4) ∫_M |Df + J_N Df J_M|² dV_g`,
and its Dirichlet energy is
  `E(f) = (1 / 2) ∫_M |Df|² dV_g`.

Does there exist a compact connected Riemann surface `(Σ, g, J_Σ)`, a compact connected
almost Hermitian manifold `(N, h, J_N)`, and a sequence of smooth maps `f_n : Σ → N` such
that all `f_n` are homotopic to each other, `E_+(f_n)` is bounded, and `E(f_n) → +∞`?
-/

namespace OMA.S_mo_444316

open scoped ContDiff Classical

/-- Inner product induced by a `K × K` matrix `M` on `ℝ^K`. -/
def metricInner {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (v w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j : Fin K, M i j * v i * w j

/-- A compact connected smooth `d`-dimensional almost Hermitian manifold embedded in `ℝ^K`,
equipped with a finite smooth coordinate atlas, a smooth Riemannian metric, a compatible
smooth almost complex structure, and a smooth subordinate partition of unity. -/
structure CompactAlmostHermitian (K d : ℕ) where
  carrier : Set (Fin K → ℝ)
  compact : IsCompact carrier
  connected : IsConnected carrier
  nbhd : Set (Fin K → ℝ)
  nbhd_open : IsOpen nbhd
  carrier_sub_nbhd : carrier ⊆ nbhd
  numCharts : ℕ
  dom : Fin numCharts → Set (Fin d → ℝ)
  dom_open : ∀ α, IsOpen (dom α)
  chart : Fin numCharts → (Fin d → ℝ) → (Fin K → ℝ)
  chart_smooth : ∀ α, ContDiffOn ℝ ∞ (chart α) (dom α)
  chart_mapsTo : ∀ α, Set.MapsTo (chart α) (dom α) carrier
  chart_cover : (⋃ α, chart α '' dom α) = carrier
  ambientOpen : Fin numCharts → Set (Fin K → ℝ)
  ambientOpen_open : ∀ α, IsOpen (ambientOpen α)
  chart_image : ∀ α, chart α '' dom α = ambientOpen α ∩ carrier
  invChart : Fin numCharts → (Fin K → ℝ) → (Fin d → ℝ)
  invChart_smooth : ∀ α, ContDiffOn ℝ ∞ (invChart α) (ambientOpen α)
  left_inv : ∀ α, ∀ u ∈ dom α, invChart α (chart α u) = u
  right_inv : ∀ α, ∀ x ∈ ambientOpen α ∩ carrier, chart α (invChart α x) = x
  metric : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ
  metric_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => metric x i j) nbhd
  metric_symm : ∀ x ∈ carrier, ∀ i j, metric x i j = metric x j i
  metric_pos : ∀ α, ∀ u ∈ dom α, ∀ w : Fin d → ℝ, w ≠ 0 →
    0 < metricInner (metric (chart α u))
      (fderiv ℝ (chart α) u w) (fderiv ℝ (chart α) u w)
  J : (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ
  J_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => J x i j) nbhd
  J_maps_tangent : ∀ α, ∀ u ∈ dom α, ∀ w : Fin d → ℝ,
    ∃ w' : Fin d → ℝ,
      (J (chart α u)).mulVec (fderiv ℝ (chart α) u w) = fderiv ℝ (chart α) u w'
  J_sq : ∀ α, ∀ u ∈ dom α, ∀ w : Fin d → ℝ,
    let v := fderiv ℝ (chart α) u w
    (J (chart α u)).mulVec ((J (chart α u)).mulVec v) = -v
  J_hermitian : ∀ α, ∀ u ∈ dom α, ∀ w₁ w₂ : Fin d → ℝ,
    let v₁ := fderiv ℝ (chart α) u w₁
    let v₂ := fderiv ℝ (chart α) u w₂
    metricInner (metric (chart α u))
      ((J (chart α u)).mulVec v₁) ((J (chart α u)).mulVec v₂) =
    metricInner (metric (chart α u)) v₁ v₂
  pou : Fin numCharts → (Fin K → ℝ) → ℝ
  pou_smooth : ∀ α, ContDiffOn ℝ ∞ (pou α) nbhd
  pou_nonneg : ∀ α, ∀ x ∈ carrier, 0 ≤ pou α x
  pou_sum : ∀ x ∈ carrier, ∑ α, pou α x = 1
  pou_support : ∀ α,
    IsCompact (tsupport (fun u => if u ∈ dom α then pou α (chart α u) else 0)) ∧
    tsupport (fun u => if u ∈ dom α then pou α (chart α u) else 0) ⊆ dom α

/-- The `i`-th coordinate basis tangent vector `∂_i φ_α(u)` in chart `α` of a surface `S`. -/
noncomputable def chartBasis {K : ℕ} (S : CompactAlmostHermitian K 2)
    (α : Fin S.numCharts) (u : Fin 2 → ℝ) (i : Fin 2) : Fin K → ℝ :=
  fderiv ℝ (S.chart α) u (Pi.single i (1 : ℝ))

/-- Pullback `2 × 2` metric tensor `g_{ij}(u)` in chart `α` of a surface `S`. -/
noncomputable def pullbackMetric {K : ℕ} (S : CompactAlmostHermitian K 2)
    (α : Fin S.numCharts) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    metricInner (S.metric (S.chart α u)) (chartBasis S α u i) (chartBasis S α u j)

/-- Determinant of the `2 × 2` pullback metric tensor in chart `α`. -/
noncomputable def pullbackDet {K : ℕ} (S : CompactAlmostHermitian K 2)
    (α : Fin S.numCharts) (u : Fin 2 → ℝ) : ℝ :=
  let G := pullbackMetric S α u
  G 0 0 * G 1 1 - G 0 1 * G 1 0

/-- Inverse `2 × 2` pullback metric tensor `g^{ij}(u)` in chart `α`. -/
noncomputable def pullbackInv {K : ℕ} (S : CompactAlmostHermitian K 2)
    (α : Fin S.numCharts) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let G := pullbackMetric S α u
  let D := pullbackDet S α u
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => G 1 1 / D
    | 0, 1 => -(G 0 1) / D
    | 1, 0 => -(G 1 0) / D
    | 1, 1 => G 0 0 / D

/-- Hilbert–Schmidt squared norm `|A|_{g, h}²` of a linear map `T_x S → T_{f(x)} N` evaluated
on the coordinate frame `(∂_0 φ_α(u), ∂_1 φ_α(u))`. -/
noncomputable def hsNormSq {K L dN : ℕ}
    (S : CompactAlmostHermitian K 2) (N : CompactAlmostHermitian L dN)
    (f : (Fin K → ℝ) → (Fin L → ℝ)) (α : Fin S.numCharts) (u : Fin 2 → ℝ)
    (A : Fin 2 → Fin L → ℝ) : ℝ :=
  let Ginv := pullbackInv S α u
  ∑ i : Fin 2, ∑ j : Fin 2,
    Ginv i j * metricInner (N.metric (f (S.chart α u))) (A i) (A j)

/-- The Dirichlet energy `E(f) = (1 / 2) ∫_S |Df|² dV_g`. -/
noncomputable def dirichletEnergy {K L dN : ℕ}
    (S : CompactAlmostHermitian K 2) (N : CompactAlmostHermitian L dN)
    (f : (Fin K → ℝ) → (Fin L → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : Fin S.numCharts,
    ∫ u in S.dom α,
      S.pou α (S.chart α u) *
      hsNormSq S N f α u (fun i => fderiv ℝ f (S.chart α u) (chartBasis S α u i)) *
      Real.sqrt (pullbackDet S α u)

/-- The pseudoholomorphic energy `E_+(f) = (1 / 4) ∫_S |Df + J_N Df J_S|² dV_g`. -/
noncomputable def pseudoHolomorphicEnergy {K L dN : ℕ}
    (S : CompactAlmostHermitian K 2) (N : CompactAlmostHermitian L dN)
    (f : (Fin K → ℝ) → (Fin L → ℝ)) : ℝ :=
  (1 / 4 : ℝ) * ∑ α : Fin S.numCharts,
    ∫ u in S.dom α,
      S.pou α (S.chart α u) *
      hsNormSq S N f α u (fun i =>
        let x := S.chart α u
        let ei := chartBasis S α u i
        fderiv ℝ f x ei +
          (N.J (f x)).mulVec (fderiv ℝ f x ((S.J x).mulVec ei))) *
      Real.sqrt (pullbackDet S α u)

/-- Two maps `f, g : M → N` are homotopic if there is a continuous homotopy `[0, 1] × M → N`
connecting `f` to `g`. -/
def AreHomotopicOn {K L : ℕ} (M : Set (Fin K → ℝ)) (N : Set (Fin L → ℝ))
    (f g : (Fin K → ℝ) → (Fin L → ℝ)) : Prop :=
  ∃ H : ℝ × (Fin K → ℝ) → (Fin L → ℝ),
    ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ M) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ M, H (t, x) ∈ N) ∧
    (∀ x ∈ M, H (0, x) = f x) ∧
    (∀ x ∈ M, H (1, x) = g x)

/-- Does there exist a compact connected Riemann surface `S`, a compact connected almost
Hermitian manifold `N`, and a sequence of mutually homotopic smooth maps `f_n : S → N`
with bounded pseudoholomorphic energy `E_+(f_n)` and diverging Dirichlet energy
`E(f_n) → +∞`? -/
theorem main :
    ∃ (K L m : ℕ) (_ : 1 ≤ m)
      (S : CompactAlmostHermitian K 2)
      (N : CompactAlmostHermitian L (2 * m))
      (f : ℕ → (Fin K → ℝ) → (Fin L → ℝ)),
      (∀ n, ContDiffOn ℝ ∞ (f n) S.nbhd) ∧
      (∀ n, Set.MapsTo (f n) S.carrier N.carrier) ∧
      (∀ n, AreHomotopicOn S.carrier N.carrier (f n) (f 0)) ∧
      (∃ C : ℝ, ∀ n, pseudoHolomorphicEnergy S N (f n) ≤ C) ∧
      Filter.Tendsto (fun n => dirichletEnergy S N (f n)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_444316
