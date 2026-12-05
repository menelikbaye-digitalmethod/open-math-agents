import Mathlib

/-!
# Grand Riemann hypothesis

Source: https://en.wikipedia.org/wiki/Grand_Riemann_hypothesis

Question: do the nontrivial zeros of all automorphic L-functions lie on the critical line
`1/2 + it`, `t` real? `main` states the positive answer for the standard L-functions
`L(s, π)` of the unitary cuspidal automorphic representations `π` of `GL_n(𝔸_K)`, for every
number field `K` and every `n ≥ 1`. (By Langlands functoriality every automorphic L-function
is expected to be a product of these; this is the usual precise form of the conjecture,
e.g. Iwaniec–Kowalski §5.7. For `n = 1` it is GRH for Hecke L-functions, which contains
RH, GRH for Dirichlet L-functions and ERH for Dedekind zeta functions.)

## Objects (all on pinned Mathlib)

* `𝔸_K = NumberField.AdeleRing (𝓞 K) K = K_∞ × 𝔸_{K,f}`, with Mathlib's topology (product
  of the infinite places with the restricted product of the `K_v` over the `𝒪_v`), and
  `G(𝔸) = GL_n(𝔸_K)` with the topology of units (`g ↦ (g, g⁻¹)`), the adelic topology.
  `GL_n(K)` sits inside diagonally, the centre is `𝔸_K^×` (scalar matrices).
  For a finite place `v`, `localMatrix v g` is the component `g_v ∈ GL_n(K_v)`.

* Cusp forms (`IsUnitaryCuspForm φ ω`): `φ : GL_n(𝔸_K) → ℂ`, not identically zero,
  continuous, bounded, left `GL_n(K)`-invariant, with central character `ω` of absolute value
  one (`φ (z g) = ω z φ g`), smooth (right invariant under an open subgroup of `GL_n(𝔸_f)`,
  i.e. under the elements with trivial archimedean component of some neighbourhood of `1`),
  and cuspidal: for every maximal parabolic `P = MN` (`N` = matrices `[[1_r, X], [0, 1_{n-r}]]`,
  `0 < r < n`; the constant terms along the other parabolics are iterated integrals of these)
  and every `g`, the constant term `∫_{N(K)\N(𝔸)} φ (u g) du` vanishes.

  Constant term. Mathlib has no Haar measure on `𝔸_f`, so the constant term is computed on
  the archimedean part, which is equivalent by strong approximation: if `φ` is right
  invariant under the open subgroup `U`, put `V = N(𝔸_f) ∩ g U g⁻¹` (open); then
  `N(𝔸) = N(K) (N(K_∞) × V)`, `u ↦ φ (u g)` is right `V`-invariant, and
  `∫_{N(K)\N(𝔸)} φ (u g) du = vol(V) ∫_D φ (n_∞(x) g) dx`, `D` a fundamental domain in
  `N(K_∞) = M_{r×(n-r)}(K_∞)` of the lattice `Λ = N(K) ∩ V` (which contains
  `Λ_N = M_{r×(n-r)}(N 𝒪_K)` for `N` divisible enough). For another lattice of periods
  `Λ' ⊆ N(K)` of the continuous function `x ↦ φ (n_∞(x) g)` the mean over `K_∞^{r(n-r)}/Λ'`
  is the same (`Λ ∩ Λ'` has finite index in both). `IsCuspidal` asks for the vanishing of
  `∫_D φ (n_∞(x) g) dμ` for every `N ≥ 1` for which `Λ_N` is a lattice of periods, every
  Haar measure `μ` on `K_∞^{r(n-r)}` (Borel sets) and every fundamental domain `D` of `Λ_N`.
  The integrand is bounded and continuous and `μ D` is the covolume, so the integral is a
  genuine (non-junk) Bochner integral.

  `K_∞`-finiteness and `Z(𝔤)`-finiteness are not imposed; they are not needed: a bounded
  continuous cuspidal `φ` lies in `L²_cusp(Z(𝔸) GL_n(K)\GL_n(𝔸), ω)` (finite volume), which
  is a Hilbert direct sum of cuspidal automorphic representations `π`, and the Hecke
  operators below commute with the projections onto the `π`-isotypic parts; a nonzero
  projection of an eigenform is an eigenform with the same eigenvalues. So the eigenvalue
  systems below are exactly those of unitary cuspidal automorphic representations (each `π`
  contains a smooth `K`-finite pure tensor `φ`, spherical outside its ramification).

* Hecke eigenvalues and Satake parameters. At a finite place `v ∉ S`, `φ` is right invariant
  under `GL_n(𝒪_v)` (placed at `v`, identity elsewhere) and an eigenfunction of the Hecke
  operators `T_{v,k} = 1_{GL_n(𝒪_v) t_k GL_n(𝒪_v)}`, `t_k = diag(ϖ_v,…,ϖ_v,1,…,1)` (`k`
  entries `ϖ_v`, `0 ≤ k ≤ n`), Haar measure with `vol GL_n(𝒪_v) = 1`:
  `(T_{v,k} φ)(g) = ∑_{r} φ (g r)`, `r` running over representatives of the cosets
  `r GL_n(𝒪_v)` in the double coset (finitely many). The double coset is described without a
  chosen uniformiser (Cartan decomposition): `h_v ∈ GL_n(𝒪_v) t_k GL_n(𝒪_v)` iff `h_v` and
  `ϖ_v h_v⁻¹` have integral entries and `v(det h_v) = k`; in Mathlib's multiplicative
  convention (`Valued.v ϖ_v = exp (-1)`) this is `Valued.v (h_v)_{ij} ≤ 1`,
  `Valued.v (h_v⁻¹)_{ij} ≤ exp 1`, `Valued.v (det h_v) = exp (-k)`.
  The eigenvalue condition is required for every set of coset representatives (such sets
  exist; the sum does not depend on the choice by `GL_n(𝒪_v)`-invariance).
  If `T_{v,k} φ = c_{v,k} φ`, the Satake parameters `α_{v,1},…,α_{v,n}` of `π_v` satisfy
  `c_{v,k} = q_v^{k(n-k)/2} e_k(α_v)` (`e_k` the elementary symmetric polynomial,
  `q_v = |𝒪_K/𝔭_v|`), so the local factor is
  `L_v(s, π_v) = ∏_j (1 - α_{v,j} q_v^{-s})⁻¹ = (∑_{k=0}^n (-1)^k q_v^{-k(n-k)/2} c_{v,k} q_v^{-ks})⁻¹`
  (`localFactor`; `c_{v,0} = 1` is forced since `T_{v,0}` is the identity).

* The L-function. `partialLFunction K n S c s = ∏'_{v ∉ S} L_v(s, π_v)` is the partial
  L-function `L^S(s, π)`; it converges absolutely for `Re s > 1` (Jacquet–Shalika). By
  Godement–Jacquet it continues holomorphically to `ℂ` minus a finite set (`ℂ` itself if
  `n ≥ 2`; for `n = 1`, `π = ω` a Hecke character, the only possible pole is at `1 - iτ`
  when `ω = |·|^{iτ}`). `main` quantifies over every `F` holomorphic off a finite set `E`
  and equal to `L^S` on `Re s > 1`; `ℂ \ E` is connected, so `F` is the continuation, and
  zeros are only read off `E` (values of `F` on `E` are unconstrained).

## Why the half plane `Re s ≥ 1/2`

The complete L-function `Λ(s, π) = L_∞(s, π_∞) ∏_{v<∞} L_v(s, π_v)` satisfies
`Λ(s, π) = ε(s, π) Λ(1 - s, π̃)`, `ε` entire without zeros, and the contragredient `π̃` is
again a unitary cuspidal representation (with the same unramified places). Its zeros (the
nontrivial zeros) lie in `0 < Re s < 1`. For a unitary generic `π_v` (every local component of
a cuspidal `π`) the exponents are `< 1/2` in absolute value, so every local factor
`L_v(s, π_v)`, ramified, unramified or archimedean, is holomorphic and zero-free on
`Re s ≥ 1/2`. Hence on `Re s ≥ 1/2` the zeros of `L^S(s, π)` are exactly the zeros of
`Λ(s, π)`, and by the functional equation applied to `π̃` the statement "every zero of
`L^S(s, π)` with `Re s ≥ 1/2` has `Re s = 1/2`, for every `π`" is equivalent to "every
nontrivial zero of every `L(s, π)` lies on `Re s = 1/2`". (Zeros of the incomplete L-function
in `0 < Re s < 1/2` can be trivial: poles of omitted local factors, or of `L_∞` for a
non-tempered `π_∞`, are not excluded unconditionally; that is why the left half is obtained
from `π̃` rather than read off directly.)

Sanity check: `K = ℚ`, `n = 1`, `φ = 1`, `ω = 1`, `S = ∅` gives `c_{p,1} = 1`, local factors
`(1 - p^{-s})⁻¹`, `L^S = ζ`, `E = {1}`: the Riemann hypothesis.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_wp_grand_riemann_hypothesis

open NumberField IsDedekindDomain MeasureTheory
open scoped Topology

noncomputable section

/-- The adele ring `𝔸_K = K_∞ × 𝔸_{K,f}` of the number field `K`. -/
abbrev Adeles (K : Type) [Field K] [NumberField K] : Type := AdeleRing (𝓞 K) K

/-- The adelic group `GL_n(𝔸_K)`. -/
abbrev GLA (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  Matrix.GeneralLinearGroup (Fin n) (Adeles K)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The component `g_v ∈ GL_n(K_v)` of `g ∈ GL_n(𝔸_K)` at the finite place `v`. -/
def localMatrix (v : HeightOneSpectrum (𝓞 K)) (g : GLA K n) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  (g : Matrix (Fin n) (Fin n) (Adeles K)).map fun a => a.2 v

/-- `h` is concentrated at the finite place `v`: its archimedean component and its components
at all finite places `w ≠ v` are the identity matrix. -/
def IsSupportedAt (v : HeightOneSpectrum (𝓞 K)) (h : GLA K n) : Prop :=
  (∀ i j, ((h : Matrix (Fin n) (Fin n) (Adeles K)) i j).1 =
    (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j) ∧
  ∀ w, w ≠ v → localMatrix w h = 1

/-- `h` is an element of `GL_n(𝒪_v)`, placed at `v`: `h_v` and `h_v⁻¹` have entries in `𝒪_v`. -/
def IsInMaximalCompactAt (v : HeightOneSpectrum (𝓞 K)) (h : GLA K n) : Prop :=
  IsSupportedAt v h ∧ (∀ i j, localMatrix v h i j ∈ v.adicCompletionIntegers K) ∧
    ∀ i j, localMatrix v h⁻¹ i j ∈ v.adicCompletionIntegers K

/-- `h` is an element of `GL_n(𝒪_v) diag(ϖ_v,…,ϖ_v,1,…,1) GL_n(𝒪_v)` (`k` entries `ϖ_v`),
placed at `v`: `h_v` and `ϖ_v h_v⁻¹` have entries in `𝒪_v`, and `v(det h_v) = k`. -/
def IsInHeckeDoubleCosetAt (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (h : GLA K n) : Prop :=
  IsSupportedAt v h ∧ (∀ i j, Valued.v (localMatrix v h i j) ≤ 1) ∧
    (∀ i j, Valued.v (localMatrix v h⁻¹ i j) ≤ WithZero.exp (1 : ℤ)) ∧
    Valued.v (localMatrix v h).det = WithZero.exp (-(k : ℤ))

/-- `R` is a set of representatives of the cosets `r GL_n(𝒪_v)` contained in the Hecke double
coset `GL_n(𝒪_v) t_k GL_n(𝒪_v)` at `v`. -/
def IsHeckeCosetReps (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (R : Finset (GLA K n)) : Prop :=
  (∀ r ∈ R, IsInHeckeDoubleCosetAt v k r) ∧
    ∀ h, IsInHeckeDoubleCosetAt v k h → ∃! r, r ∈ R ∧ IsInMaximalCompactAt v (r⁻¹ * h)

/-- `φ` is spherical at `v` (right `GL_n(𝒪_v)`-invariant) and an eigenfunction of the Hecke
operators `T_{v,k}`, `0 ≤ k ≤ n`, with eigenvalues `c k`:
`(T_{v,k} φ)(g) = ∑_{r ∈ R} φ (g r) = c k * φ g`. -/
def IsSphericalHeckeEigenformAt (φ : GLA K n → ℂ) (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ) :
    Prop :=
  (∀ g u, IsInMaximalCompactAt v u → φ (g * u) = φ g) ∧
    ∀ k, k ≤ n → ∀ R : Finset (GLA K n), IsHeckeCosetReps v k R →
      ∀ g, ∑ r ∈ R, φ (g * r) = c k * φ g

/-- The block `[[0, X], [0, 0]]` (`X` of size `r × (n - r)`) with archimedean entries `x` and
finite components `0`. -/
def unipotentPart (r : ℕ) (x : Fin r → Fin (n - r) → InfiniteAdeleRing K) :
    Matrix (Fin n) (Fin n) (Adeles K) := fun i j =>
  if h : (i : ℕ) < r ∧ r ≤ (j : ℕ) then
    ((x ⟨i, h.1⟩ ⟨j - r, by have := j.isLt; omega⟩, 0) :
      InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
  else 0

/-- `n_∞(x) = [[1_r, x], [0, 1_{n-r}]] ∈ N(K_∞) ⊆ GL_n(𝔸_K)`, the unipotent radical of the
standard maximal parabolic of type `(r, n - r)`, at the infinite places (identity at the
finite places). Its inverse is `n_∞(-x)`. -/
def unipotent (r : ℕ) (x : Fin r → Fin (n - r) → InfiniteAdeleRing K) : GLA K n :=
  have hX : unipotentPart r x * unipotentPart r x = 0 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (i : ℕ) < r ∧ r ≤ (j : ℕ)
    · have h2 : ¬((j : ℕ) < r ∧ r ≤ (k : ℕ)) := fun h => absurd h1.2 (Nat.not_le.mpr h.1)
      simp [unipotentPart, h2]
    · simp [unipotentPart, h1]
  ⟨1 + unipotentPart r x, 1 - unipotentPart r x,
    by simp only [mul_sub, add_mul, one_mul, mul_one, hX]; abel,
    by simp only [sub_mul, mul_add, one_mul, mul_one, hX]; abel⟩

/-- The lattice `M_{r×m}(N 𝒪_K)` in `M_{r×m}(K_∞)`. -/
def unipotentLattice (r m N : ℕ) : AddSubgroup (Fin r → Fin m → InfiniteAdeleRing K) where
  carrier := {x | ∀ i j, ∃ a : 𝓞 K, x i j = algebraMap K (InfiniteAdeleRing K) ((N : K) * (a : K))}
  add_mem' := by
    intro x y hx hy i j
    obtain ⟨a, ha⟩ := hx i j
    obtain ⟨b, hb⟩ := hy i j
    exact ⟨a + b, by simp [ha, hb, mul_add]⟩
  zero_mem' := fun i j => ⟨0, by simp⟩
  neg_mem' := by
    intro x hx i j
    obtain ⟨a, ha⟩ := hx i j
    exact ⟨-a, by simp [ha]⟩

/-- Cuspidality: the constant term of `φ` along the unipotent radical of every standard maximal
parabolic vanishes, computed (see the module docstring) as the integral over a fundamental
domain of a lattice of periods `M_{r×(n-r)}(N 𝒪_K)` of `x ↦ φ (n_∞(x) g)` on `M_{r×(n-r)}(K_∞)`,
against any Haar measure. -/
def IsCuspidal (φ : GLA K n → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∀ (g : GLA K n) (N : ℕ), 0 < N →
    (∀ x, ∀ y ∈ unipotentLattice (K := K) r (n - r) N,
      φ (unipotent r (x + y) * g) = φ (unipotent r x * g)) →
    letI : MeasurableSpace (Fin r → Fin (n - r) → InfiniteAdeleRing K) := borel _
    ∀ μ : Measure (Fin r → Fin (n - r) → InfiniteAdeleRing K), μ.IsAddHaarMeasure →
    ∀ D, IsAddFundamentalDomain (unipotentLattice (K := K) r (n - r) N) D μ →
      ∫ x in D, φ (unipotent r x * g) ∂μ = 0

/-- Smoothness at the finite places: `φ` is right invariant under every element with trivial
archimedean component of some neighbourhood of `1`, i.e. under an open subgroup of
`GL_n(𝔸_f)`. -/
def IsSmooth (φ : GLA K n → ℂ) : Prop :=
  ∃ W ∈ 𝓝 (1 : GLA K n), ∀ h ∈ W,
    (∀ i j, ((h : Matrix (Fin n) (Fin n) (Adeles K)) i j).1 =
      (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j) →
    ∀ g, φ (g * h) = φ g

/-- `φ` is a nonzero bounded continuous smooth cusp form on `GL_n(K)\GL_n(𝔸_K)` with unitary
central character `ω`. -/
def IsUnitaryCuspForm (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ) : Prop :=
  (∃ g, φ g ≠ 0) ∧ Continuous φ ∧ (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) ∧
  (∀ (γ : Matrix.GeneralLinearGroup (Fin n) K) g,
    φ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) γ * g) = φ g) ∧
  (∀ z, ‖ω z‖ = 1) ∧
  (∀ z g, φ (Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z * g) = ω z * φ g) ∧
  IsSmooth φ ∧ IsCuspidal φ

/-- The unramified local factor `∏_j (1 - α_j q^{-s})⁻¹` written with the Hecke eigenvalues
`c k = q^{k(n-k)/2} e_k(α)`: `(∑_{k=0}^n (-1)^k q^{-k(n-k)/2} c k q^{-ks})⁻¹`. -/
def localFactor (n q : ℕ) (c : ℕ → ℂ) (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k * c k * (q : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2) - k * s))⁻¹

/-- The partial L-function `L^S(s, π) = ∏_{v ∉ S} L_v(s, π_v)`, `q_v = |𝒪_K / 𝔭_v|`. -/
def partialLFunction (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1) s

/-- The grand Riemann hypothesis: for a unitary cuspidal automorphic representation `π` of
`GL_n(𝔸_K)` (given by a cusp form `φ` in it, spherical with Hecke eigenvalues `c v` outside the
finite set `S`), every zero of the continuation of `L^S(s, π)` with `Re s ≥ 1/2` lies on the
critical line `Re s = 1/2`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
      (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
      ∀ s : ℂ, s ∉ E → 1 / 2 ≤ s.re → F s = 0 → s.re = 1 / 2 := by
  sorry

end

end OMA.S_wp_grand_riemann_hypothesis
