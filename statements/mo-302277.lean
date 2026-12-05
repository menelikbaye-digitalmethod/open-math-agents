import Mathlib

/-!
# Approximate eigenvectors for a set of non-commuting self-adjoint operators

Source: https://mathoverflow.net/questions/302277 (David Mumford, 7 June 2018; CC BY-SA 3.0)

Let `H` be a complex Hilbert space and `S` a bounded self-adjoint operator on `H`. A nonzero vector
`x ∈ H` is an `ε`-approximate eigenvector of `S` if `‖S x - λ(S, x) x‖ < ε ‖x‖`, where
`λ(S, x) = Re ⟨x, S x⟩ / ‖x‖²` is the Rayleigh quotient. A finite family `S₁, …, Sₙ` of bounded
self-adjoint operators is `ε⃗`-classical if `H` is spanned by joint `ε⃗`-approximate eigenvectors.
The question asks for natural commutator bounds and structural theorems governing `ε⃗`-classicality,
with the motivating example of Gaussian wave packets `x_{a,b}(t) = e^{i a t} e^{-(t-b)²/(2σ²)}`.

We formalize five core structural, quantitative, and sharp theorems answering this question:

1. **Rayleigh-quotient optimality and Robertson–Heisenberg commutator obstruction
   (`RayleighAndRobertsonObstruction`):**
   On any complex inner product space `H`, the Rayleigh quotient `λ(S, x)` uniquely minimizes
   `‖S x - μ x‖²` over `μ ∈ ℝ` with exact value `‖S x‖² - λ(S, x)² ‖x‖²`. For any two self-adjoint
   operators `S₁, S₂` and `x ≠ 0`, the dispersion product satisfies the Robertson–Heisenberg bound
   `Δ(S₁, x) Δ(S₂, x) ≥ |⟨x, [S₁, S₂] x⟩| / (2 ‖x‖²)`. In particular, on a nontrivial space, if
   `i⁻¹ [S₁, S₂] ≥ c I` (`c > 0`), no joint `(ε₁, ε₂)`-approximate eigenvector exists whenever
   `ε₁ ε₂ ≤ c / 2`, so `(S₁, S₂)` cannot be `(ε₁, ε₂)`-classical.

2. **Commuting-perturbation sufficiency (`CommutingPerturbationClassicality`):**
   On `ℂᵈ`, every pairwise commuting family of Hermitian matrices admits a joint orthonormal
   eigenbasis and is `ε⃗`-classical for every `ε⃗ > 0`. More generally, if Hermitian matrices
   `S₁, …, Sₙ` satisfy `‖S_k - T_k‖_op < ε_k` for some pairwise commuting Hermitian matrices
   `T₁, …, Tₙ`, then every joint eigenvector of `T` is a joint `ε⃗`-approximate eigenvector of `S`,
   and `(S₁, …, Sₙ)` is `ε⃗`-classical.

3. **Quantitative commutator-to-classicality theorem via spectral-cluster compression
   (`SpectralClusterCommutatorClassicality`):**
   For Hermitian matrices `S₁, S₂ ∈ M_d(ℂ)` where the eigenvalues of `S₁` partition into spectral
   clusters of radius `≤ r` separated pairwise by gap `≥ δ > 0`, compressing `S₂` to the cluster
   block diagonal yields an orthonormal basis of `ℂᵈ` whose vectors all satisfy
   `Δ(S₁, w_i) ≤ r` and `Δ(S₂, w_i) ≤ ‖[S₁, S₂]‖_HS / δ`. In particular, whenever `r < ε₁` and
   `‖[S₁, S₂]‖_HS < δ ε₂`, `(S₁, S₂)` is `(ε₁, ε₂)`-classical.

4. **Exact necessary and sufficient threshold for the `2 × 2` Pauli matrices (`PauliExactThreshold`):**
   For the Pauli matrices `σ_x, σ_y ∈ M₂(ℂ)`, `‖[σ_x, σ_y]‖_op = 2`, every unit vector `v ∈ ℂ²`
   satisfies `Δ(σ_x, v)² + Δ(σ_y, v)² ≥ 1` (with equality on the Bloch equator), and for all
   `ε₁, ε₂ > 0`, `(σ_x, σ_y)` is `(ε₁, ε₂)`-classical if and only if `ε₁² + ε₂² > 1`.

5. **Exact Gaussian wave-packet minimum-uncertainty calculation (`GaussianWavePacketMinUncertainty`):**
   For `x_{a,b}(t) = exp(i a t) exp(-(t - b)² / (2 σ²))` (`σ > 0`), we prove exact `L²`-norm
   `σ √π`, exact position mean `b` and variance `σ² / 2`, exact momentum (`-i d/dt`) mean `a` and
   variance `1 / (2 σ²)`, and exact Heisenberg saturation `Δ_X · Δ_P = 1 / 2`.
-/

namespace OMA.S_mo_302277

/-- Rayleigh quotient `λ(S, x) = Re ⟨x, S x⟩ / ‖x‖²`. -/
noncomputable def rayleigh {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (x : H) : ℝ :=
  (inner ℂ x (S x)).re / ‖x‖ ^ 2

/-- Spectral dispersion `Δ(S, x) = ‖S x - λ(S, x) • x‖ / ‖x‖`. -/
noncomputable def dispersion {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (x : H) : ℝ :=
  ‖S x - (rayleigh S x : ℂ) • x‖ / ‖x‖

/-- `x` is an `ε`-approximate eigenvector of `S` if `x ≠ 0` and `‖S x - λ(S, x) • x‖ < ε ‖x‖`. -/
def IsApproxEigenvector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (ε : ℝ) (x : H) : Prop :=
  x ≠ 0 ∧ ‖S x - (rayleigh S x : ℂ) • x‖ < ε * ‖x‖

/-- A finite family `S : Fin n → (H →L[ℂ] H)` is `ε`-classical if `H` is spanned by joint
`ε`-approximate eigenvectors of `S`. -/
def IsEpsClassical {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (S : Fin n → (H →L[ℂ] H)) (ε : Fin n → ℝ) : Prop :=
  Submodule.span ℂ {x : H | ∀ k : Fin n, IsApproxEigenvector (S k) (ε k) x} = ⊤

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin d)` induced by a `d × d` complex matrix. -/
noncomputable def matOp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Hilbert–Schmidt (Frobenius) norm `√(∑_{i,j} ‖M_{i,j}‖²)` of a `d × d` complex matrix. -/
noncomputable def hsNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2)

/-- Pauli `X` matrix `[[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Y` matrix `[[0, -i], [i, 0]]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Gaussian wave packet `x_{a,b,σ}(t) = exp(i a t) * exp(-(t - b)² / (2 σ²))`. -/
noncomputable def wavePacket (a b σ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) *
    ((Real.exp (-((t - b) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ)

/-- Action of the momentum operator `-i d/dt` on the Gaussian wave packet `wavePacket a b σ`. -/
noncomputable def momAction (a b σ t : ℝ) : ℂ :=
  -Complex.I * deriv (wavePacket a b σ) t

/-- Part 1: Rayleigh-quotient optimality, Robertson–Heisenberg uncertainty bound, and the exact
commutator lower-bound obstruction to `(ε₁, ε₂)`-classicality. -/
def RayleighAndRobertsonObstruction : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (S : H →L[ℂ] H), S.toLinearMap.IsSymmetric →
      ∀ x : H, x ≠ 0 →
        (inner ℂ x (S x)).im = 0 ∧
        ‖S x - (rayleigh S x : ℂ) • x‖ ^ 2 = ‖S x‖ ^ 2 - (rayleigh S x) ^ 2 * ‖x‖ ^ 2 ∧
        ∀ μ : ℝ, ‖S x - (rayleigh S x : ℂ) • x‖ ^ 2 ≤ ‖S x - (μ : ℂ) • x‖ ^ 2) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (S₁ S₂ : H →L[ℂ] H), S₁.toLinearMap.IsSymmetric → S₂.toLinearMap.IsSymmetric →
      ∀ x : H, x ≠ 0 →
        ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ / (2 * ‖x‖ ^ 2) ≤
          dispersion S₁ x * dispersion S₂ x) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      (S₁ S₂ : H →L[ℂ] H), S₁.toLinearMap.IsSymmetric → S₂.toLinearMap.IsSymmetric →
      ∀ (c ε₁ ε₂ : ℝ), 0 < c → 0 < ε₁ → 0 < ε₂ → ε₁ * ε₂ ≤ c / 2 →
        (∀ x : H, c * ‖x‖ ^ 2 ≤ (Complex.I⁻¹ * inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)).re) →
        (∀ x : H, ¬ (IsApproxEigenvector S₁ ε₁ x ∧ IsApproxEigenvector S₂ ε₂ x)) ∧
        ¬ IsEpsClassical ![S₁, S₂] ![ε₁, ε₂])

/-- Part 2: Joint orthonormal eigenbasis for pairwise commuting Hermitian matrices and
perturbation sufficiency for `ε`-classicality. -/
def CommutingPerturbationClassicality : Prop :=
  (∀ (d n : ℕ) (S : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ k : Fin n, (S k).IsHermitian) →
      (∀ j k : Fin n, S j * S k = S k * S j) →
      (∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
          ∀ (k : Fin n) (i : Fin d), ∃ μ : ℝ, matOp (S k) (b i) = (μ : ℂ) • b i) ∧
      (∀ ε : Fin n → ℝ, (∀ k : Fin n, 0 < ε k) →
          IsEpsClassical (fun k => matOp (S k)) ε)) ∧
  (∀ (d n : ℕ) (S T : Fin n → Matrix (Fin d) (Fin d) ℂ) (ε : Fin n → ℝ),
      (∀ k : Fin n, (S k).IsHermitian) →
      (∀ k : Fin n, (T k).IsHermitian) →
      (∀ j k : Fin n, T j * T k = T k * T j) →
      (∀ k : Fin n, ‖matOp (S k) - matOp (T k)‖ < ε k) →
      (∀ v : EuclideanSpace ℂ (Fin d), v ≠ 0 →
          (∀ k : Fin n, ∃ μ : ℝ, matOp (T k) v = (μ : ℂ) • v) →
          ∀ k : Fin n, IsApproxEigenvector (matOp (S k)) (ε k) v) ∧
      IsEpsClassical (fun k => matOp (S k)) ε)

/-- Part 3: Quantitative commutator-to-classicality theorem via spectral-cluster compression. -/
def SpectralClusterCommutatorClassicality : Prop :=
  ∀ (d M : ℕ) (S₁ S₂ : Matrix (Fin d) (Fin d) ℂ),
    S₁.IsHermitian → S₂.IsHermitian →
    ∀ (u : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
      (ev : Fin d → ℝ)
      (cluster : Fin d → Fin M)
      (center : Fin M → ℝ)
      (r δ : ℝ),
      (∀ a : Fin d, matOp S₁ (u a) = (ev a : ℂ) • u a) →
      0 ≤ r → 0 < δ →
      (∀ a : Fin d, |ev a - center (cluster a)| ≤ r) →
      (∀ a b : Fin d, cluster a ≠ cluster b → δ ≤ |ev a - ev b|) →
      (∃ w : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
          ∀ i : Fin d,
            dispersion (matOp S₁) (w i) ≤ r ∧
            dispersion (matOp S₂) (w i) ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ) ∧
      (∀ ε₁ ε₂ : ℝ, r < ε₁ → hsNorm (S₁ * S₂ - S₂ * S₁) < δ * ε₂ →
          IsEpsClassical ![matOp S₁, matOp S₂] ![ε₁, ε₂])

/-- Part 4: Exact necessary and sufficient `(ε₁, ε₂)`-classicality threshold for the `2 × 2`
Pauli matrices `(σ_x, σ_y)`. -/
def PauliExactThreshold : Prop :=
  pauliX.IsHermitian ∧
  pauliY.IsHermitian ∧
  ‖matOp (pauliX * pauliY - pauliY * pauliX)‖ = 2 ∧
  (∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 →
      1 ≤ dispersion (matOp pauliX) v ^ 2 + dispersion (matOp pauliY) v ^ 2) ∧
  (∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧
      dispersion (matOp pauliX) v ^ 2 + dispersion (matOp pauliY) v ^ 2 = 1) ∧
  (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ →
      (IsEpsClassical ![matOp pauliX, matOp pauliY] ![ε₁, ε₂] ↔ 1 < ε₁ ^ 2 + ε₂ ^ 2))

/-- Part 5: Exact Gaussian wave-packet minimum-uncertainty identities on `L²(ℝ)`. -/
def GaussianWavePacketMinUncertainty : Prop :=
  ∀ a b σ : ℝ, 0 < σ →
    let normSq : ℝ := ∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2
    let varX : ℝ := (∫ t : ℝ, (t - b) ^ 2 * ‖wavePacket a b σ t‖ ^ 2) / normSq
    let varP : ℝ :=
      (∫ t : ℝ, ‖momAction a b σ t - (a : ℂ) * wavePacket a b σ t‖ ^ 2) / normSq
    (∀ t : ℝ,
        HasDerivAt (wavePacket a b σ)
          ((Complex.I * (a : ℂ) - (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t) t) ∧
    normSq = σ * Real.sqrt Real.pi ∧
    (∫ t : ℝ, t * ‖wavePacket a b σ t‖ ^ 2) / normSq = b ∧
    varX = σ ^ 2 / 2 ∧
    (∫ t : ℝ, (star (wavePacket a b σ t) * momAction a b σ t).re) / normSq = a ∧
    varP = 1 / (2 * σ ^ 2) ∧
    Real.sqrt varX * Real.sqrt varP = 1 / 2

/-- **MathOverflow 302277.** Structural, commutator-bound, sharp Pauli, and Gaussian wave-packet
theorems governing `ε`-approximate eigenvectors and `ε⃗`-classicality for non-commuting
self-adjoint operators. -/
theorem main :
    RayleighAndRobertsonObstruction ∧
    CommutingPerturbationClassicality ∧
    SpectralClusterCommutatorClassicality ∧
    PauliExactThreshold ∧
    GaussianWavePacketMinUncertainty := by
  sorry

end OMA.S_mo_302277
