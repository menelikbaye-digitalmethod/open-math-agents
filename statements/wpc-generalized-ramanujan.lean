import Mathlib

/-!
# Generalized Ramanujan conjecture for `GL(n)`

Source: https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Petersson_conjecture
(catalogue entry `wpc-generalized-ramanujan`; see also Sarnak, *Notes on the generalized
Ramanujan conjectures*, Clay Math. Proc. 4 (2005)).

Conjecture: every cuspidal automorphic representation `π = ⊗'_v π_v` of `GL_n(𝔸_K)` with unitary
central character, `K` a number field, is tempered at every place `v`. At an unramified finite
place this says that the Satake parameters `α_{v,1}, …, α_{v,n}` of `π_v` have absolute value
`1`. At an infinite place it contains Selberg's eigenvalue conjecture (`λ₁ ≥ 1/4` for congruence
subgroups of `SL_2(ℤ)`): take `K = ℚ`, `n = 2` and `π_∞` spherical.

`main` states, for every `K`, every `n ≥ 1` and every unitary central character `ω`:

* (I) unramified finite places: for every cusp form `φ` that is a spherical Hecke eigenform at
  a finite place `v` with eigenvalues `c`, every root `α` of the Satake polynomial has `‖α‖ = 1`;
* (II) every infinite place `v`: `IsTemperedAt` for `GL_n(K_v)`, `K_v = ℝ` or `ℂ`;
* (III) every finite place `v`, ramified or not: `IsTemperedAt` for `GL_n(K_v)`.

(III) at an unramified place implies (I). (I) is stated separately because it is the classical
form of the conjecture and needs no measure theory.

## Cusp forms and Hecke operators (unchanged from `wp-grand-riemann-hypothesis`)

`𝔸_K = NumberField.AdeleRing (𝓞 K) K`, `GL_n(𝔸_K)` with the topology of units. A cusp form
(`IsUnitaryCuspForm φ ω`) is a function `φ : GL_n(𝔸_K) → ℂ` that is:

* nonzero, continuous and bounded;
* left `GL_n(K)`-invariant;
* of central character `ω`, with `‖ω‖ = 1`;
* right invariant under an open subgroup of `GL_n(𝔸_f)`;
* cuspidal: the constant terms along the maximal parabolics vanish. They are computed at the
  infinite places by strong approximation, against every Haar measure and every fundamental
  domain of every lattice of periods.

`IsSphericalHeckeEigenformAt φ v c` means that `φ` is right `GL_n(𝒪_v)`-invariant and that
`T_{v,k} φ = c k • φ` for `0 ≤ k ≤ n`. Here `(T_{v,k} φ)(g) = ∑_r φ (g r)` sums over every set of
representatives `r` of the cosets `GL_n(𝒪_v) t_k GL_n(𝒪_v) / GL_n(𝒪_v)`, with
`t_k = diag(ϖ, …, ϖ, 1, …, 1)`. The double coset is described without a uniformiser.

`L²_cusp(ω)` is a Hilbert direct sum of the cuspidal `π`, and the projections onto the `π` commute
with right translations. So the conditions of (I)–(III), which are stated for functions rather
than representations, give exactly the local components of the cuspidal `π` with central
character `ω`: for (I) by linearity, for (II) and (III) by the module argument below. `K_∞`- and
`Z(𝔤)`-finiteness are not imposed globally; (II) imposes `K_v`-finiteness at the one place it
tests. Unitarity of `ω` is essential: twisting by
`|det|^t` multiplies the Satake parameters by `q_v^{-t}`.

## (I) Satake normalisation

If `π_v` is unramified with Satake parameters `α_j`, the spherical vector has
`T_{v,k}`-eigenvalue `c k = q_v^{k(n-k)/2} e_k(α_1, …, α_n)`, where `q_v = |𝒪_K/𝔭_v|` and `e_k` is
the elementary symmetric polynomial. For `n = 2` this gives `c 1 = q^{1/2} (α_1 + α_2)` and
`c 2 = α_1 α_2`. Hence `satakePolynomialEval n q_v c X = ∑_k (-1)^k q_v^{-k(n-k)/2} c k X^{n-k}` is
`∏_j (X - α_j)`. Since `T_{v,0} = 1`, `c 0 = 1` is forced. For `n = 1`, `φ = 1` we get `X - 1`.
For `n = 2` and a normalised Hecke eigenform we get `X² - (α_1 + α_2) X + α_1 α_2`: Deligne's
theorem in the holomorphic case. Using `c` and `q^{1/2}` via `Real.sqrt` avoids any branch
choice.

## (II), (III) Temperedness through local matrix coefficients

Fix a place `v`, `G = GL_n(K_v)`, `Z` its centre and `K_v` the standard maximal compact subgroup:
`O(n)` or `U(n)` at an infinite place (`infiniteMaxCompact`), `GL_n(𝒪_v)` at a finite one
(`finiteMaxCompact`).

**The criterion.** An irreducible unitary `σ` of `G` with unitary central character is
tempered (weakly contained in `L²(Z\G, ω)`) iff one of the following equivalent conditions holds:

* every `K_v`-finite matrix coefficient lies in `L^{2+ε}(Z\G)` for all `ε > 0` (Harish-Chandra;
  Cowling–Haagerup–Howe, J. reine angew. Math. 387 (1988), which also gives the bound `C·Ξ`);
* the same holds for one nonzero diagonal coefficient `g ↦ ⟨σ^{⊕m}(g) ξ, ξ⟩` of a finite
  multiple `σ^{⊕m}`. This is CHH, Thm. 1, applied to the cyclic span of `ξ`, which is again a
  multiple of `σ`. For `GL_n` one passes through `G¹ = {|det| = 1}`, which has compact centre,
  and at a finite place uses that `G/G¹ ≅ ℤ` is amenable.

**Why matrix coefficients are not taken globally.** The natural coefficient
`g ↦ ⟨R(g)φ, φ⟩_{L²(Z(𝔸)GL_n(K)\GL_n(𝔸))}` needs a Haar measure on the adelic quotient.
The pinned Mathlib has none: no local compactness for `𝔸_f`, and no measure on `GL_n(𝔸)`. Instead
`IsTemperedAt` reads a diagonal coefficient off the local Hecke algebra, pointwise and with no
global inner product:

* `f_1, …, f_d` are linearly independent cusp forms of central character `ω`. Their span `W` is
  stable under right translation `R(k)` by `k ∈ K_v`, placed at `v`, with matrices `ρ k`.
* `Q = ∫_{K_v} conj (tr ρ k) R(k) dk`, with `dk` the Haar probability measure.
* `W` is stable under `Q R(g)` for every `g ∈ G`, with matrices `Φ g`, i.e.
  `∫_{K_v} conj (tr ρ k) f_j(x k g) dk = ∑_i Φ(g)_{ij} f_i(x)` for all `x`.
* Conclusion: `g ↦ tr Φ(g)` is in `L^{2+ε}` for every `ε > 0`.

**Why this is equivalent to temperedness.** Write `W ≅ ⊕_τ τ^{m_τ}` as a `K_v`-module. Then
`tr ρ = ∑ m_τ χ_τ` and `Q = ∑_τ (m_τ / dim τ) P_τ`, where `P_τ` is the `τ`-isotypic projection.

1. Stability under `Q R(g)` means that `W` is a finite-dimensional module over the Hecke algebra
   generated by the `P_τ R(g) P_τ'`.
2. Inside `L²_cusp(ω) = ⊕̂_σ σ ⊗ H_σ`, grouped by the isomorphism class `σ` of `π_v`, `W` is
   therefore `≅ ⊕_σ σ[S]^{a_σ}`. Here `S` is the set of `K_v`-types of `W`, `σ[S]` is finite
   dimensional by admissibility, and finitely many `σ` occur. The reason is that these operators
   are closed under adjoints, so `W` is completely reducible, and each `σ[S]` is an irreducible
   module.
3. Hence `tr Φ(g) = ∑_σ a_σ ∑_τ (m_τ / dim τ) ∑_{e ∈ ONB σ[τ]} ⟨σ(g) e, e⟩`. This is a positive
   combination of diagonal `K_v`-finite coefficients of local components of cuspidal `π`.
4. If every such `σ` is tempered, `tr Φ ∈ L^{2+ε}` (finite sum, bounded by `C·Ξ`).
5. Conversely, if some cuspidal `π` has a non-tempered `π_v = σ`, take a `K_v`-type `τ` of `σ`.
   Take `W = σ[τ] ⊗ f ⊂ π`, with `f` a smooth vector of `⊗_{w ≠ v} π_w` which is finite under
   the maximal compact subgroups at the other infinite places. Its elements are smooth,
   `K`-finite cusp forms, hence bounded. Then `tr Φ` is a positive multiple of
   `∑_e ⟨σ(g) e, e⟩`, which fails to be in `L^{2+ε}` for some `ε` by CHH.

So (II) and (III) are equivalent to "`π_v` is tempered at every infinite place, resp. at every
finite place, for every cuspidal `π` with central character `ω`".

**Special cases.**

* `d = 1`, `ρ = 1` (a spherical eigenform at `v`): `Φ` is the spherical function `Ω_{π_v}`, by
  the mean value property `∫_{K_v} φ(x k g) dk = Ω_{π_v}(g) φ(x)`. The condition says that
  `Ω_{π_v} ∈ L^{2+ε}`, i.e. that the spherical parameter is unitary.
* For `K = ℚ`, `n = 2` at `∞` this is exactly `λ ≥ 1/4` for the Laplace eigenvalue `λ` of a Maass
  cusp form on a congruence subgroup, i.e. Selberg's conjecture. Here `λ = 1/4 - s²` with
  `0 < s < 1/2` gives `Ω ≍ e^{(s - 1/2) t}` as a function on `ℍ` of the hyperbolic distance `t`
  from `i` (density `sinh t`), which is not in `L^p` for `p ≤ 2 / (1 - 2s)`. Odd Maass forms are
  covered after twisting by a Hecke character with archimedean component `sgn`.

**Measures.**

* Integrability is tested against every additive Haar measure `μ` of `M_n(K_v)`, on Borel sets.
  The additive Haar measures are all proportional.
* On `G ⊂ M_n(K_v)` the Haar measure is `|det g|_v^{-n} dμ`.
* At an infinite place, `infiniteSlab = {1 ≤ ‖det g‖ ≤ 2}`. `G = ℝ_{>0} × G¹` with `dg = dt/t dg¹`,
  so `∫_slab |F| dg = c ∫_{G¹} |F|` for `|F|` invariant under `Z`. The density is pinched between
  constants on the slab, and `Z\G` is `G¹` modulo a compact group. So integrability on the slab
  against `μ` is integrability on `Z\G`.
* At a finite place, `finiteSlab = G¹ = {|det g|_v = 1}` is open, with Haar measure `μ|_{G¹}`, and
  `L^{2+ε}(G¹)` for the coefficient is equivalent to temperedness by CHH applied to `G¹`.
* `|tr Φ|` is `Z`-invariant because `ω` is unitary.
* `dk` is quantified as every Borel probability measure on `M_n(K_v)` that is concentrated on
  `K_v` and invariant under left multiplication by `K_v`. Such measures exist (the Haar
  probability of the compact group `K_v`) and are unique (uniqueness of Haar measure on a
  compact metrizable group). The quantifier is universal on the hypothesis side, so if no such
  measure existed the statement would become false, not vacuous.

**No junk values.**

* `toGL` is applied only to invertible matrices: `k ∈ K_v`, and `det M ≠ 0`.
* `ρ` and `Φ` are determined on `K_v`, resp. on `det ≠ 0`, by linear independence, and are
  continuous there.
* The `dk`-integrands are bounded and measurable on a set of full measure, and `tr Φ` is
  continuous on the slab.
* At infinite places Haar measures and the measures `dk` (the Haar probability of the compact
  group `K_v`) exist, and the slab has positive measure. In Lean this was checked only for
  `n = 1`.
* At finite places the pinned Mathlib has no instance of local compactness for `K_v`. The Haar measures
  quantified over in (III) exist mathematically (`K_v` is locally compact), so (III) is not
  vacuous, but this cannot yet be exhibited in Mathlib. (I) covers the unramified finite places
  without measures.

## Sanity checks (proved separately in Lean with the same definitions)

* `φ = 1` on `GL_1(𝔸_K)` is a unitary cusp form and a spherical Hecke eigenform with `c = 1` at
  every finite place.
* Its Satake polynomial is `X - 1`, whose only root `1` has `‖1‖ = 1`.
* `c 0 = 1` is forced.
* `satakePolynomialEval n q c = ∏ (X - α_j)` when `c k = q^{k(n-k)/2} e_k(α)` (Vieta), plus the
  explicit `n = 2` case.
* `infinitePlaceMatrix` and `finitePlaceMatrix` are multiplicative, send units to units, and
  have component `M` at `v` and `1` elsewhere.
* For `n = 1` the constant family meets every hypothesis of `IsTemperedAt`, and its conclusion
  holds on an infinite-place slab of finite, positive Haar measure.
* At a real place with `n = 1`, the measure `dk` (uniform on `O(1) = {±1}`) exists.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_wpc_generalized_ramanujan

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

/-- The Satake (Hecke) polynomial of a spherical eigenform at a finite place with residue field
of size `q` and Hecke eigenvalues `c k`, evaluated at `X`:
`∑_{k=0}^n (-1)^k q^{-k(n-k)/2} c k X^{n-k}`. If `c k = q^{k(n-k)/2} e_k(α_1, …, α_n)` this is
`∏_j (X - α_j)`, so its roots are the Satake parameters. -/
def satakePolynomialEval (n q : ℕ) (c : ℕ → ℂ) (X : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k * c k / (Real.sqrt q : ℂ) ^ (k * (n - k)) * X ^ (n - k)

open Classical in
/-- The element of `GL_n(𝔸_K)` given by an invertible matrix `A ∈ M_n(𝔸_K)`, and `1` if `A` is
not invertible. `IsTemperedAt` applies it only to invertible matrices (`k ∈ Kmax`, `det M ≠ 0`). -/
def toGL (A : Matrix (Fin n) (Fin n) (Adeles K)) : GLA K n :=
  if h : IsUnit A then h.unit else 1

open Classical in
/-- The adele with component `a` at the infinite place `v` and `0` at every other place. -/
def infiniteSingle (v : InfinitePlace K) (a : v.Completion) : Adeles K :=
  ((Pi.single v a : InfiniteAdeleRing K), 0)

open Classical in
/-- The adele with component `a` at the finite place `v` and `0` at every other place. -/
def finiteSingle (v : HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K) : Adeles K :=
  (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletionIntegers K)
    v a)

/-- The matrix in `M_n(𝔸_K)` with component `M` at the infinite place `v` and the identity matrix
at every other place. -/
def infinitePlaceMatrix (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) v.Completion) :
    Matrix (Fin n) (Fin n) (Adeles K) :=
  1 + (M - 1).map (infiniteSingle v)

/-- The matrix in `M_n(𝔸_K)` with component `M` at the finite place `v` and the identity matrix
at every other place. -/
def finitePlaceMatrix (v : HeightOneSpectrum (𝓞 K))
    (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : Matrix (Fin n) (Fin n) (Adeles K) :=
  1 + (M - 1).map (finiteSingle v)

/-- The standard maximal compact subgroup of `GL_n(K_v)` at an infinite place: the matrices
preserving the standard Euclidean (real place, `O(n)`) or Hermitian (complex place, `U(n)`)
norm on `K_v^n`. -/
def infiniteMaxCompact (v : InfinitePlace K) : Set (Matrix (Fin n) (Fin n) v.Completion) :=
  {k | ∀ x : Fin n → v.Completion, ∑ i, ‖k.mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2}

/-- At an infinite place: the matrices with `1 ≤ ‖det M‖ ≤ 2`. This contains a fundamental domain
of `GL_n(K_v)` modulo the positive scalars, and the Haar measure of `GL_n(K_v)` is bounded above
and below by constant multiples of an additive Haar measure of `M_n(K_v)` on it. -/
def infiniteSlab (v : InfinitePlace K) : Set (Matrix (Fin n) (Fin n) v.Completion) :=
  {M | 1 ≤ ‖M.det‖ ∧ ‖M.det‖ ≤ 2}

/-- The maximal compact subgroup `GL_n(𝒪_v)` of `GL_n(K_v)` at a finite place. -/
def finiteMaxCompact (v : HeightOneSpectrum (𝓞 K)) :
    Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {k | (∀ i j, Valued.v (k i j) ≤ 1) ∧ Valued.v k.det = 1}

/-- At a finite place: the open subgroup `{g : |det g|_v = 1}` of `GL_n(K_v)`, on which the Haar
measure of `GL_n(K_v)` is the restriction of an additive Haar measure of `M_n(K_v)`. -/
def finiteSlab (v : HeightOneSpectrum (𝓞 K)) :
    Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {M | Valued.v M.det = 1}

/-- Temperedness at one place `v` of the local components `π_v` of the cuspidal representations
with central character `ω`, through local matrix coefficients (see the module docstring).
`E M` is the matrix with component `M ∈ M_n(K_v)` at `v` and `1` elsewhere, `Kmax` is the maximal
compact subgroup `K_v` of `GL_n(K_v)`, and `slab` is the set on which integrability is tested.
For every finite family `f` of linearly independent cusp forms with central character `ω` whose
span `W` is stable under right translation by `K_v` (matrices `ρ k`) and under the operators
`Q R(g)`, `g ∈ GL_n(K_v)` (matrices `Φ g`), where `(Q h)(x) = ∫_{K_v} conj (tr ρ k) h(x k) dk`
(Haar probability `dk`), the function `g ↦ tr Φ g` is in `L^{2+ε}` for every `ε > 0`. -/
def IsTemperedAt {F : Type} [Field F] [TopologicalSpace F]
    (E : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) (Adeles K))
    (Kmax slab : Set (Matrix (Fin n) (Fin n) F)) (ω : (Adeles K)ˣ → ℂ) : Prop :=
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure → ∀ ε : ℝ, 0 < ε →
    IntegrableOn (fun M => ‖(Φ M).trace‖ ^ (2 + ε)) slab μ

/-- The generalized Ramanujan conjecture for `GL_n` over a number field `K`: for every unitary
central character `ω`, (I) the Satake parameters of the cuspidal representations with central
character `ω` at their unramified finite places have absolute value `1`, and their local
components are tempered (II) at every infinite place and (III) at every finite place. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ ω : (Adeles K)ˣ → ℂ,
      (∀ φ : GLA K n → ℂ, IsUnitaryCuspForm φ ω →
        ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
          ∀ α : ℂ, satakePolynomialEval n (Ideal.absNorm v.asIdeal) c α = 0 → ‖α‖ = 1) ∧
      (∀ v : InfinitePlace K, IsTemperedAt (n := n)
        (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v) ω) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), IsTemperedAt (n := n)
        (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω) := by
  sorry

end

end OMA.S_wpc_generalized_ramanujan
