import Mathlib

/-!
# Particular Lie bialgebra structure

Source: https://mathoverflow.net/questions/450828

Question (MathOverflow 450828, 2023). Let `g` be a real finite-dimensional Lie algebra and let
`r ∈ ⋀²g` be a solution of the Yang-Baxter equation, which the asker writes as `ad_x [r, r] = 0`
for all `x ∈ g`; here `[r, r]` is the Schouten-Nijenhuis bracket and `ad_x` is extended to `⋀*g`
as a derivation. Let `δ : g → ⋀²g` be a linear map which is a 1-cocycle,
`δ([x, y]) = ad_x δ(y) - ad_y δ(x)`. The asker wants to determine the conditions under which the
1-cocycle `ξ = δ + ad r` (where `(ad r)(x) = ad_x r`) defines a Lie bialgebra, i.e. the transpose
`ξᵗ : ⋀²g* → g*` defines a Lie bracket on the dual space `g*`, and asks in particular: is it
necessary for `(g, δ)` to be a Lie bialgebra?

`main` formalizes this last yes/no question as the affirmative claim: for every real
finite-dimensional Lie algebra `g`, every `r ∈ ⋀²g` with `ad_x [r, r] = 0` for all `x ∈ g`, and
every linear 1-cocycle `δ : g → ⋀²g`, if `(g, δ + ad r)` is a Lie bialgebra then `(g, δ)` is a
Lie bialgebra. The open-ended first part of the question (determine the conditions) is not
formalized.

## Conventions (everything is written in coordinates)

* `g` has dimension `n` and a basis `e_0, ..., e_{n-1}` indexed by `Fin n` (0-based). The bracket
  is given by real structure constants: `[e_i, e_j] = ∑_k c i j k • e_k`. `IsLieAlgebraCoeffs c`
  says that `c` is antisymmetric in `i j` and satisfies the Jacobi identity. Every real
  finite-dimensional Lie algebra has this form after choosing a basis, and every notion below is
  basis independent, so quantifying over all `n` and all such `c` quantifies over all real
  finite-dimensional Lie algebras.
* A `k`-vector `w ∈ ⋀^k g` is stored as its alternating coefficient array, so that
  `w = (1/k!) ∑ w a_1 ... a_k • e_{a_1} ∧ ... ∧ e_{a_k}`. A bivector is therefore a skew matrix
  `r a b` (`IsBivector r`), and a trivector is an alternating array with three indices.
* `ad_x` acts on `⋀*g` as a derivation: `ad_x (u ∧ v) = [x, u] ∧ v + u ∧ [x, v]`. In
  coordinates, with `x = e_i`: `adBivector` and `adTrivector` below. Since `x ↦ ad_x` is linear,
  conditions `ad_x T = 0` for all `x` only need to be imposed for the basis vectors `x = e_i`.
* The Schouten-Nijenhuis bracket is
  `[x_1 ∧ ... ∧ x_p, y_1 ∧ ... ∧ y_q] = ∑_{i,j} (-1)^(i+j) [x_i, y_j] ∧ x_1 ∧ ... (omit x_i) ... ∧
  x_p ∧ y_1 ∧ ... (omit y_j) ... ∧ y_q`. For two bivectors `P`, `Q` it is the trivector
  `∑ P^{ij} Q^{kl} [e_i, e_k] ∧ e_j ∧ e_l`, whose alternating coefficient array is
  `schoutenBracket c P Q`. (Another sign convention changes `[r, r]` by a sign only, which is
  irrelevant for `ad_x [r, r] = 0`.) `IsYangBaxter c r` is the condition `ad_x [r, r] = 0` for
  all `x`, exactly as written in the question.
* A linear map `δ : g → ⋀²g` is given by the bivectors `δ(e_i)`: `δ i a b` is the coefficient
  array of `δ(e_i)` (skew in `a b`, `IsBivectorMap δ`). The cocycle identity is imposed for
  basis vectors `x = e_i`, `y = e_j`; by bilinearity this is equivalent to the identity for all
  `x`, `y`. `(ad r)(e_i) = ad_{e_i} r` and `ξ = δ + ad r` is `xi c r δ`. (With the opposite sign
  convention `(ad r)(x) = -ad_x r` the claim is the same one, with `r` replaced by `-r`, because
  `IsYangBaxter c (-r)` and `IsYangBaxter c r` are equivalent.)
* The transpose `δᵗ : ⋀²g* → g*` is, in the dual basis `e^0, ..., e^{n-1}`, the bracket
  `[e^a, e^b] = ∑_i δ i a b • e^i`, for the pairing `⟨e^a ∧ e^b, e_c ∧ e_d⟩ = δ_{ac} δ_{bd} -
  δ_{ad} δ_{bc}` (another normalization of the pairing rescales the bracket and does not affect
  the Jacobi identity). It is alternating because `δ` takes values in `⋀²g`; it is a Lie bracket
  exactly when the Jacobi identity `DualJacobi δ` holds.
* `(g, δ)` is a Lie bialgebra (`IsLieBialgebra c δ`) when `δ` is a 1-cocycle `g → ⋀²g` and `δᵗ`
  is a Lie bracket on `g*`.
* Consistency check of these conventions: for every bivector `r`, put `δ i = ad_{e_i} r`; then the
  Jacobiator `∑_i (δ i a b * δ m i d + δ i b d * δ m i a + δ i d a * δ m i b)` of the dual bracket
  equals `-(1/2)` times the component `(ad_{e_m} [r, r])^{abd}`. So `IsYangBaxter c r` says
  exactly that `(g, ad r)` is a Lie bialgebra (Drinfeld). This identity, the formulas for
  `adBivector`, `adTrivector`, `schoutenBracket`, and the fact that coboundaries are cocycles were
  cross-checked by computer against a direct exterior-algebra implementation of the definitions
  above, on several Lie algebras (`so(3)`, `sl(2)`, `gl(2)`, `sl(3)`, upper triangular matrices).
-/

namespace OMA.S_mo_450828

/-- `c i j k` is the coefficient of `e_k` in `[e_i, e_j]`: the bracket is alternating and satisfies
the Jacobi identity `[[e_i, e_j], e_k] + [[e_j, e_k], e_i] + [[e_k, e_i], e_j] = 0`. -/
def IsLieAlgebraCoeffs {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k, c i j k = - c j i k) ∧
  (∀ i j k l, ∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l) = 0)

/-- `r a b` is the coefficient matrix of a bivector `r = (1/2) ∑ r a b • e_a ∧ e_b`: it is skew. -/
def IsBivector {n : ℕ} (r : Fin n → Fin n → ℝ) : Prop :=
  ∀ a b, r a b = - r b a

/-- `δ i a b` is the coefficient matrix of the bivector `δ(e_i)` of a linear map `δ : g → ⋀²g`:
each `δ i` is skew. -/
def IsBivectorMap {n : ℕ} (δ : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i a b, δ i a b = - δ i b a

/-- `adBivector c i B` is `ad_{e_i} B` for a bivector `B`, where `ad_{e_i}` acts as a derivation,
`ad_{e_i} (u ∧ v) = [e_i, u] ∧ v + u ∧ [e_i, v]`. In coordinates
`(ad_{e_i} B)^{ab} = ∑_m c_{im}^a B^{mb} + c_{im}^b B^{am}`. -/
def adBivector {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (i : Fin n) (B : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun a b => ∑ m, (c i m a * B m b + c i m b * B a m)

/-- `adTrivector c i S` is `ad_{e_i} S` for a trivector `S` (derivation action on three slots):
`(ad_{e_i} S)^{abd} = ∑_m c_{im}^a S^{mbd} + c_{im}^b S^{amd} + c_{im}^d S^{abm}`. -/
def adTrivector {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (i : Fin n)
    (S : Fin n → Fin n → Fin n → ℝ) : Fin n → Fin n → Fin n → ℝ :=
  fun a b d => ∑ m, (c i m a * S m b d + c i m b * S a m d + c i m d * S a b m)

/-- The non-alternated coefficients `∑_{i,k} c_{ik}^x P^{iy} Q^{kz}` of the trivector
`∑ P^{ij} Q^{kl} [e_i, e_k] ∧ e_j ∧ e_l`. -/
def schoutenRaw {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (P Q : Fin n → Fin n → ℝ)
    (x y z : Fin n) : ℝ :=
  ∑ i, ∑ k, c i k x * P i y * Q k z

/-- The Schouten-Nijenhuis bracket `[P, Q] ∈ ⋀³g` of two bivectors `P`, `Q` (for the bracket of `g`),
as an alternating coefficient array: the alternation (sum over the six permutations of the three
indices, with signs) of `schoutenRaw`. -/
def schoutenBracket {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (P Q : Fin n → Fin n → ℝ)
    (a b d : Fin n) : ℝ :=
  schoutenRaw c P Q a b d - schoutenRaw c P Q a d b + schoutenRaw c P Q b d a
    - schoutenRaw c P Q b a d + schoutenRaw c P Q d a b - schoutenRaw c P Q d b a

/-- The Yang-Baxter equation of the question: `ad_x [r, r] = 0` for all `x ∈ g` (it is enough to
take the basis vectors `x = e_i`). -/
def IsYangBaxter {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (r : Fin n → Fin n → ℝ) : Prop :=
  ∀ i a b d, adTrivector c i (schoutenBracket c r r) a b d = 0

/-- `δ` is a linear 1-cocycle `g → ⋀²g`: it takes values in bivectors and
`δ([e_i, e_j]) = ad_{e_i} δ(e_j) - ad_{e_j} δ(e_i)`. -/
def IsOneCocycle {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → Fin n → ℝ) : Prop :=
  IsBivectorMap δ ∧
  ∀ i j a b, ∑ k, c i j k * δ k a b = adBivector c i (δ j) a b - adBivector c j (δ i) a b

/-- The Jacobi identity for the dual bracket `[e^a, e^b] = ∑_i δ i a b • e^i` on `g*`, i.e. for the
transpose `δᵗ`:
`[[e^a, e^b], e^d] + [[e^b, e^d], e^a] + [[e^d, e^a], e^b] = 0`, tested on the component `e^m`. -/
def DualJacobi {n : ℕ} (δ : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ a b d m, ∑ i, (δ i a b * δ m i d + δ i b d * δ m i a + δ i d a * δ m i b) = 0

/-- `(g, δ)` is a Lie bialgebra: `δ` is a 1-cocycle `g → ⋀²g` whose transpose `δᵗ` is a Lie
bracket on `g*`. -/
def IsLieBialgebra {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → Fin n → ℝ) : Prop :=
  IsOneCocycle c δ ∧ DualJacobi δ

/-- `ξ = δ + ad r`, that is `ξ(e_i) = δ(e_i) + ad_{e_i} r`. -/
def xi {n : ℕ} (c : Fin n → Fin n → Fin n → ℝ) (r : Fin n → Fin n → ℝ)
    (δ : Fin n → Fin n → Fin n → ℝ) : Fin n → Fin n → Fin n → ℝ :=
  fun i a b => δ i a b + adBivector c i r a b

/-- Is it necessary for `(g, δ)` to be a Lie bialgebra? The affirmative claim: for every real
finite-dimensional Lie algebra `g` (structure constants `c` in a basis), every bivector `r` with
`ad_x [r, r] = 0` for all `x`, and every linear 1-cocycle `δ : g → ⋀²g`, if `ξ = δ + ad r`
defines a Lie bialgebra then `δ` defines a Lie bialgebra. -/
theorem main :
    ∀ (n : ℕ) (c : Fin n → Fin n → Fin n → ℝ), IsLieAlgebraCoeffs c →
    ∀ r : Fin n → Fin n → ℝ, IsBivector r → IsYangBaxter c r →
    ∀ δ : Fin n → Fin n → Fin n → ℝ, IsOneCocycle c δ →
      IsLieBialgebra c (xi c r δ) → IsLieBialgebra c δ := by
  sorry

end OMA.S_mo_450828
