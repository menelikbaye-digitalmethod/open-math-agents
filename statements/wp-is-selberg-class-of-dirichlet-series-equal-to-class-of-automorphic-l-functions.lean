import Mathlib

/-!
# Is the Selberg class equal to the class of automorphic L-functions?

Source: https://en.wikipedia.org/wiki/Selberg_class

Question: is the Selberg class `𝒮` of Dirichlet series equal to the class of automorphic
L-functions? `main` states the positive answer in its standard precise form (Selberg;
M. R. Murty, *Selberg's conjectures and Artin L-functions*; Conrey–Ghosh; Kaczorowski–Perelli):
`𝒮` is exactly the set of finite products
`L(s, π_1) ⋯ L(s, π_m)` (`m ≥ 0`; `m = 0` is `F = 1`) of standard L-functions of unitary
cuspidal automorphic representations `π_i` of `GL_{n_i}(𝔸_ℚ)`, `n_i ≥ 1`, none of which is a
character `|·|_𝔸^{iτ}` with `τ ≠ 0` (these are excluded on purpose, see below). Members of `𝒮`
are Dirichlet series over `ℚ`, so representations over `ℚ` are the standard choice; for `π`
over a number field `K`, `L(s, π)` is expected to be `L(s, AI(π))` for the automorphic
induction `AI(π)` to `GL_{n[K:ℚ]}(𝔸_ℚ)`.

## The Selberg class (`IsSelbergClass a`, `F(s) = ∑_{n ≥ 1} a(n) n^{-s}`)

* `a 1 = 1`.
* (i) `∑ a(n) n^{-s}` converges absolutely for `Re s > 1` (`LSeriesSummable`; on `ℂ`,
  summability of a `tsum` is absolute convergence).
* (ii) for some `m ∈ ℕ` there is an entire `G` of finite order (`‖G s‖ ≤ C exp(‖s‖^ρ)`) with
  `G s = (s - 1)^m F(s)` on `Re s > 1`. `ℂ \ {1}` is connected, so `G` and the continuation
  `F(s) = G(s) / (s - 1)^m` are unique.
* (iii) functional equation: `Φ(s) = ω conj(Φ(1 - conj s))` for
  `Φ(s) = Q^s ∏_{j<k} Γ(λ_j s + μ_j) F(s)`, with `Q > 0`, `λ_j > 0`, `Re μ_j ≥ 0`, `|ω| = 1`,
  `k ≥ 0`. It is imposed on the strip `0 < Re s < 1`. There every Gamma argument has positive
  real part (`Re(λ_j s + μ_j) ≥ λ_j Re s > 0` and `Re(λ_j (1 - conj s) + μ_j) > 0`), and
  `s ≠ 1 ≠ 1 - conj s`. So both sides are holomorphic there, with no junk values of `Gamma`
  or of the division, and by the identity theorem the identity on the strip is the same as
  the identity of meromorphic functions on `ℂ`.
* (iv) Ramanujan hypothesis: for every `ε > 0`, `a(n) = O(n^ε)`.
* (v) Euler product: `F(s) = exp(∑ b(n) n^{-s})` on `Re s > 1`, where `b(n) = 0` unless `n` is a
  prime power and `b(n) = O(n^θ)` for some `θ < 1/2`. Absolute convergence of `∑ b(n) n^{-s}`
  on `Re s > 1` is also required, which rules out the junk value `tsum = 0`. Every member of `𝒮`
  satisfies this anyway: `b(p) = a(p) = O(p^ε)` and `∑_{p, k ≥ 2} p^{k(θ - σ)} < ∞` for
  `σ > θ + 1/2`. Axiom (v) makes `a` multiplicative, so the Euler factor of `F` at `p` is
  `F_p(s) = ∑_{k ≥ 0} a(p^k) p^{-ks}` (`localSeries a p`).

## Automorphic side (verbatim from the statement `wp-grand-riemann-hypothesis`, with `K = ℚ`)

`IsUnitaryCuspForm φ ω` describes a nonzero bounded continuous smooth cusp form `φ` on
`GL_n(ℚ)\GL_n(𝔸_ℚ)` with unitary central character `ω`. Cuspidality is a vanishing constant
term along every maximal parabolic, computed at the archimedean place.
`IsSphericalHeckeEigenformAt φ v c` says that `φ` is right `GL_n(𝒪_v)`-invariant with
`T_{v,k} φ = c k • φ`, where `T_{v,k}` is the Hecke operator of
`GL_n(𝒪_v) diag(ϖ_v,…,ϖ_v,1,…,1) GL_n(𝒪_v)` (`k` copies of `ϖ_v`) and `vol GL_n(𝒪_v) = 1`.
`localFactor n p c s = ∏_j (1 - α_j p^{-s})⁻¹` is the unramified local factor, written with
`c k = p^{k(n-k)/2} e_k(α)`. The definitions and the reasons behind them are explained in that
file. In short:
* `K_∞`- and `Z(𝔤)`-finiteness are not needed. Each Hecke operator is a finite sum of right
  translations, so it commutes with the projections of `L²_cusp` onto the `π`-isotypic parts.
  So the systems `(c v)_{v ∉ S}` of eigenvalues are exactly those of unitary cuspidal `π`
  unramified outside `S`. By strong multiplicity one, such a system determines `π`.
* The places of `ℚ` are `v : HeightOneSpectrum (𝓞 ℚ)`, and `v ↦ Ideal.absNorm v.asIdeal` is a
  bijection onto the primes.

## Why `|·|^{iτ}`, `τ ≠ 0`, is excluded, and nothing else (`IsShiftedTrivialCharacter`)

* Case `n = 1`. Here `φ = φ(1) ω`, and `ω` is a unitary Hecke character `χ |·|^{iτ}` with `χ` of
  finite order, i.e. a primitive Dirichlet character, and `τ ∈ ℝ`. Then
  `L(s, ω) = L(s + iτ, χ)`. This is entire unless `χ = 1`. For `χ = 1` it is `ζ(s + iτ)`, with a
  pole at `1 - iτ`. Axiom (ii) allows a pole only at `s = 1`, so `ζ(s + iτ) ∉ 𝒮` for `τ ≠ 0`.
  - Every other `n = 1` case is in `𝒮`. If `τ = 0` and `χ = 1` we get `ζ`. If `χ ≠ 1`, then
    `L(s + iτ, χ)` is in `𝒮`, with `μ' = μ + iτ/2`, `ω' = ε(χ) (q/π)^{-iτ}` and
    `b(p^k) = χ(p)^k p^{-ikτ}/k`.
  - Since `𝔸_ℚ^× = ℚ^× ℝ_{>0} ẑ^×`, a Hecke character of `ℚ` is `|·|^{iτ}` exactly when it is
    trivial on `ẑ^× = ∏_p ℤ_p^×`. For `n = 1` that means `φ` is right `GL_1(𝒪_v)`-invariant at
    every finite `v`. And `τ ≠ 0` means `ω ≠ 1`.
* Case `n ≥ 2`. `L(s, π)` is entire. Twists `π ⊗ |det|^{iτ}`, which give `F(s) = L(s + iτ, π)`,
  have to be kept. For an entire `F` with functional-equation data `(Q, λ_j, μ_j, ω)`, the shift
  `F(s + iτ)` satisfies (iii) with
  `μ'_j = μ_j + iλ_j τ` (same real part) and `ω' = ω Q^{-2iτ}`. The reason is
  `1 - conj s + iτ = 1 - conj (s + iτ)`, which together with `conj Φ(1 - conj z) = ω⁻¹ Φ(z)`
  gives the claim. Its Euler product has `b'(n) = b(n) n^{-iτ}`.
* Normalising every `π` to have central character trivial on `ℝ_{>0}` would therefore be
  wrong: it would delete `L(s + iτ, χ)` and `L(s + iτ, π)` from the automorphic side, and these
  are in `𝒮`.
* Excluding `|·|^{iτ}` loses nothing either: a product with such a factor has a pole off
  `s = 1`, because `L(s, π)` has no zeros on `Re s = 1` (Jacquet–Shalika).

## Ramified primes, and why agreement outside a finite set is faithful

The complete `L(s, π) = ∏_p L_p(s, π_p)` also needs the local factors at the ramified primes
(Godement–Jacquet / Jacquet–Piatetski-Shapiro–Shalika), which are not available in Mathlib.
`main` compares Euler factors only at the places `v ∉ S`. Both directions then still say
exactly `𝒮 = 𝒜`, because of the following rigidity.

**Lemma.** Suppose `F ∈ 𝒮` and `L(s, Π) = ∏_i L(s, π_i)`, with the `π_i` unitary cuspidal,
have the same Euler factors at every `p ∉ T`, `T` finite. Then `F = L(s, Π)`.

*Proof sketch.* This follows the method of strong multiplicity one in `𝒮` (M. R. Murty and
V. K. Murty, 1994), whose theorem assumes that both functions lie in `𝒮`, so it does not apply
here. The closest published result, Farmer–Pitale–Ryan–Schmidt (arXiv:1305.3972, Proposition
2.1), assumes tempered Gamma factors and polynomial Euler factors, so it does not apply either.
Of `L(s, Π)` the argument uses only its analytic continuation, its Euler product, its functional
equation and the bound below. It does not need `L(s, Π) ∈ 𝒮`.
1. Put `R = F / L(s, Π) = ∏_{p ∈ T} F_p / L_p(Π_p)`.
   - By (v), `F_p` is holomorphic and zero-free on `Re s > θ`.
   - The local components of a cuspidal `π` are unitary and generic, so their exponents are
     `< 1/2`. Hence every `L_p(s, π_p)`, ramified or not, is zero-free and holomorphic on
     `Re s > θ_Π`, for some `θ_Π < 1/2`.
   - So `R` is holomorphic, zero-free and uniformly almost periodic on vertical lines in
     `Re s > θ_0 = max(θ, θ_Π) < 1/2`.
2. The functional equations `Φ_F(s) = ω conj Φ_F(1 - conj s)` and
   `Λ(s, Π) = ε N^{1/2-s} conj Λ(1 - conj s, Π)` (`Π̃ = conj Π` for unitary `Π`) give
   `R(s) = H(s) conj R(1 - conj s)`, where `H` is an exponential times a ratio of Gamma
   factors.
3. On `θ_0 < Re s < 1 - θ_0`, both `R` and `conj R(1 - conj s)` are almost periodic and bounded
   above and below, and therefore so is `H`. Stirling's formula then forces:
   - the degrees to agree;
   - no `t^{iA}` term (by the mean value);
   - `H(s) = c e^{κ s}`, since an almost periodic function with a limit at infinity is
     constant.
4. So `R` is entire, zero-free and of order `≤ 1`, i.e. `R = e^{αs+β}`. Since `R(σ) → 1` as
   `σ → +∞`, `R ≡ 1`. ∎

Consequences:
* In direction 1 (`𝒮 ⊆ 𝒜`), agreement outside `S` with `∏ L(s, π_i)` gives `F = ∏ L(s, π_i)`.
* In direction 2 (`𝒜 ⊆ 𝒮`), the `a ∈ 𝒮` found satisfies `∑ a(n) n^{-s} = ∏ L(s, π_i)`.
  Conversely, the coefficients of `∏ L(s, π_i)` are such an `a`.

So `main` holds if and only if `𝒮 = 𝒜`. For `v ∉ S` every `π_i` is unramified at `v`, since
`φ_i` is spherical there, and the eigenvalues `c i v k`, `k ≤ n i`, are determined by `φ_i`
(`φ_i ≠ 0`; also `c i v 0 = 1`). So `localFactor (n i) p (c i v)` is `L_p(s, π_{i,p})`. On
`Re s > 1` both sides of the comparison converge absolutely, and the polynomials in `p^{-s}`
do not vanish there (`|α_j| < p^{1/2}`), so no junk values arise. Equality on `Re s > 1`, i.e.
on `0 < |X| < 1/p` with `X = p^{-s}`, is the same as equality of power series in `X`.

## What `main` contains

* Direction 2 contains the generalised Ramanujan conjecture for `GL_n(𝔸_ℚ)` at the finite
  places (axiom (iv)) and at infinity (`Re μ_j ≥ 0`, which includes Selberg's `1/4`
  conjecture). Direction 1 contains, for example, the factorisation of every Dedekind zeta
  function `ζ_K` (which is in `𝒮`) into cuspidal automorphic L-functions over `ℚ`, which the
  strong Artin conjecture predicts. Both are expected; neither is known.
* Edge cases. `F = 1` (`a = δ`) is in `𝒮` (`Q = 1`, `k = 0`, `ω = 1`, `m = 0`), and it is the
  empty product. `ζ` corresponds to `n = 1`, `φ = 1`, `ω = 1`, `c = 1`, `S = ∅`, which gives
  `localFactor 1 p 1 s = (1 - p^{-s})⁻¹ = ∑_k p^{-ks}`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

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

/-- The function `Φ(s) = Q^s ∏_j Γ(λ_j s + μ_j) F(s)` of Selberg's functional equation, where
`F(s) = G(s) / (s - 1)^m` is the continuation of the Dirichlet series. -/
def selbergCompleted (Q : ℝ) {k : ℕ} (lam : Fin k → ℝ) (mu : Fin k → ℂ) (m : ℕ) (G : ℂ → ℂ)
    (s : ℂ) : ℂ :=
  (Q : ℂ) ^ s * (∏ j, Complex.Gamma ((lam j : ℂ) * s + mu j)) * (G s / (s - 1) ^ m)

/-- `F(s) = ∑_{n ≥ 1} a(n) n^{-s}` belongs to the Selberg class: `a(1) = 1`, absolute
convergence on `Re s > 1`, `(s - 1)^m F(s)` entire of finite order, the functional equation
`Φ(s) = ω conj(Φ(1 - conj s))` (on the strip `0 < Re s < 1`, which determines it), the
Ramanujan hypothesis `a(n) = O(n^ε)`, and an Euler product `F = exp(∑ b(n) n^{-s})` with `b`
supported on prime powers and `b(n) = O(n^θ)` for some `θ < 1/2`. -/
def IsSelbergClass (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) ∧
  (∃ (m : ℕ) (G : ℂ → ℂ), Differentiable ℂ G ∧
    (∃ C ρ : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (‖s‖ ^ ρ)) ∧
    (∀ s : ℂ, 1 < s.re → G s = (s - 1) ^ m * LSeries a s) ∧
    ∃ (Q : ℝ) (k : ℕ) (lam : Fin k → ℝ) (mu : Fin k → ℂ) (ω : ℂ),
      0 < Q ∧ (∀ j, 0 < lam j) ∧ (∀ j, 0 ≤ (mu j).re) ∧ ‖ω‖ = 1 ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        selbergCompleted Q lam mu m G s =
          ω * starRingEnd ℂ (selbergCompleted Q lam mu m G (1 - starRingEnd ℂ s))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε) ∧
  ∃ b : ℕ → ℂ, (∀ n, ¬ IsPrimePow n → b n = 0) ∧
    (∃ θ : ℝ, θ < 1 / 2 ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = Complex.exp (LSeries b s)

/-- The Euler factor `F_p(s) = ∑_{k ≥ 0} a(p^k) p^{-ks}` of `F(s) = ∑ a(n) n^{-s}` at `p = q`. -/
def localSeries (a : ℕ → ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, a (q ^ k) * (q : ℂ) ^ (-((k : ℂ) * s))

/-- `π` is the character `|·|_𝔸^{iτ}` of `GL_1(𝔸_ℚ)` with `τ ≠ 0`, whose L-function `ζ(s + iτ)`
has its pole at `1 - iτ ≠ 1`: `n = 1`, `φ` is spherical at every finite place (so its central
character `ω` is trivial on `∏_p ℤ_p^×`, hence `ω = |·|^{iτ}` as `𝔸_ℚ^× = ℚ^× ℝ_{>0} ∏_p ℤ_p^×`),
and `ω ≠ 1`. -/
def IsShiftedTrivialCharacter {n : ℕ} (φ : GLA ℚ n → ℂ) (ω : (Adeles ℚ)ˣ → ℂ) : Prop :=
  n = 1 ∧ (∀ (v : HeightOneSpectrum (𝓞 ℚ)) (g u : GLA ℚ n), IsInMaximalCompactAt v u →
    φ (g * u) = φ g) ∧ ∃ z, ω z ≠ 1

/-- `φ` is a cusp form in a unitary cuspidal automorphic representation `π` of `GL_n(𝔸_ℚ)`,
`n ≥ 1`, with `π ≠ |·|^{iτ}` for `τ ≠ 0`: a factor allowed in a product `∏ L(s, π_i)`. -/
def IsAutomorphicFactor (n : ℕ) (φ : GLA ℚ n → ℂ) (ω : (Adeles ℚ)ˣ → ℂ) : Prop :=
  1 ≤ n ∧ IsUnitaryCuspForm φ ω ∧ ¬ IsShiftedTrivialCharacter φ ω

/-- At every place `v ∉ S` (prime `p = |𝒪/𝔭_v|`), the Euler factor of `∑ a(n) n^{-s}` is the
product of the unramified local factors with Hecke eigenvalues `c i v`:
`F_p(s) = ∏_i L_p(s, π_{i,p})` on `Re s > 1`. -/
def EulerFactorsAgree (a : ℕ → ℂ) {m : ℕ} (n : Fin m → ℕ)
    (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Prop :=
  ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
    localSeries a (Ideal.absNorm v.asIdeal) s =
      ∏ i, localFactor (n i) (Ideal.absNorm v.asIdeal) (c i v) s

/-- The Selberg class equals the class of automorphic L-functions. Every `F ∈ 𝒮` is
`∏_{i<m} L(s, π_i)` for unitary cuspidal `π_i` of `GL_{n_i}(𝔸_ℚ)`, none equal to `|·|^{iτ}`
with `τ ≠ 0` (its Euler factors agree with those of the product outside a finite set `S`).
Conversely, every such product is in `𝒮` (some `F ∈ 𝒮` has its Euler factors at all
`v ∉ S`). By the rigidity lemma of the module docstring, agreeing outside `S` is the same as
being equal. -/
theorem main :
    (∀ a : ℕ → ℂ, IsSelbergClass a →
      ∃ (m : ℕ) (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
        (ω : Fin m → (Adeles ℚ)ˣ → ℂ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
        (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
        (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) ∧
        (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) ∧
        EulerFactorsAgree a n c S) ∧
    ∀ (m : ℕ) (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
      (ω : Fin m → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
        (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
        ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S := by
  sorry

end

end OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions
