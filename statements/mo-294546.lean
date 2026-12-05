import Mathlib

/-!
# Generalizing the Fourier isomorphism between Sobolev spaces and weighted L² spaces to compact groups

Source: https://mathoverflow.net/questions/294546 (Saal Hardali, 6 March 2018).

Question (MathOverflow 294546). Classically, the Fourier transform induces topological isomorphisms
`H^s(V, dv) ≅ L²(V*, (1 + |ξ|²)^s dξ)` on Euclidean spaces and
`H^s(S¹, dθ) ≅ ℓ²(ℤ, (1 + |n|²)^s dn)` on the circle. Does this generalize to non-abelian Fourier
transforms on compact Lie groups `G` with Haar measure `dg` and Plancherel measure on `Ĝ`, with a
weight `q : Ĝ → ℝ` given by the Casimir eigenvalue?

The answer is yes: for a compact Lie group `G`, the Peter–Weyl decomposition yields an isometric
isomorphism between `L²(G)` and the Plancherel-weighted Hilbert–Schmidt direct sum
`⊕_{ρ ∈ Ĝ} d_ρ · HS(H_ρ)` (with Plancherel weights `d_ρ = dim ρ`), and a central self-adjoint
Laplacian / Casimir operator `Δ` acts by a real scalar `λ_ρ ≥ 0` on each irreducible representation
`ρ ∈ Ĝ` by Schur's lemma, giving the Sobolev isomorphism with weight `q(ρ) = (1 + λ_ρ)^s`.

`main` formalizes all four pillars of this correspondence:
1. **Circle baseline (`S¹`)**: for every trigonometric polynomial `f(θ) = ∑_{n ∈ S} c_n e^{2πinθ}`,
   the exact derivative-to-multiplier identity `widehat(f^(k))(n) = (2πin)^k c_n`, Parseval's
   identity `∫_0^1 |f^(k)(θ)|² dθ = ∑_{n ∈ S} (2πn)^{2k} |c_n|²`, and explicit norm equivalence
   between the classical Sobolev norm `∑_{k=0}^m ‖f^(k)‖_{L²}²` and the weighted `ℓ²` norms with
   weights `(1 + (2πn)²)^m` and `(1 + n²)^m`.
2. **Non-abelian finite groups & explicit `S₃` Peter–Weyl Sobolev isomorphism**: for any finite
   group `G`, any central Hermitian convolution kernel `k`, and any unitary Schur-irreducible
   representation `ρ`, Schur's lemma gives `k̂(ρ) = λ_ρ I` with `λ_ρ ∈ ℝ` and
   `widehat((I + L_k)^m f)(ρ) = (1 + λ_ρ)^m f̂(ρ)`. Explicitly on the smallest non-abelian group
   `S₃` (`Equiv.Perm (Fin 3)`), there exist unitary Schur-irreducible representations of dimensions
   `1, 1, 2` giving the exact Peter–Weyl inversion formula, Plancherel identity, and Sobolev
   diagonalization of the Cayley-graph transposition Laplacian with exact eigenvalues `0, 6, 3`.
3. **Exact `su(2)` Casimir eigenvalues on all spin-`n/2` irreps**: for every `n : ℕ`, the explicit
   `(n + 1) × (n + 1)` matrices `J_x, J_y, J_z` are Hermitian, satisfy the `su(2)` commutation
   relations `[J_x, J_y] = i J_z`, `[J_y, J_z] = i J_x`, `[J_z, J_x] = i J_y`, and have exact
   Casimir eigenvalue `J_x² + J_y² + J_z² = (n(n + 2) / 4) I_{n + 1}`.
4. **Peter–Weyl Casimir Sobolev space `H^s(SU(2))` and sharp Sobolev embedding threshold
   `s > 3/2 = dim(SU(2)) / 2`**: the Casimir-weighted embedding series
   `∑_{n=0}^∞ (n + 1)² / (1 + n(n + 2) / 4)^s` converges if and only if `s > 3/2`; for every
   `s > 3/2`, every sequence of matrix Fourier coefficients in `H^s(SU(2))` belongs to the
   Peter–Weyl Wiener algebra with a quantitative Cauchy–Schwarz bound (yielding uniform convergence
   of the Peter–Weyl series over all unitary matrices); and for every `s ≤ 3/2`, there exists an
   element of `H^s(SU(2))` whose Peter–Weyl Wiener series diverges.
-/

namespace OMA.S_mo_294546

open Matrix

/-- A 1-periodic trigonometric polynomial `θ ↦ ∑_{n ∈ S} c n * exp (2π i n θ)` on the circle. -/
noncomputable def trigPoly (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * n * θ)

/-- The squared classical `H^m(S¹)` Sobolev norm `∑_{k=0}^m ∫_0^1 ‖f^(k)(θ)‖² dθ`. -/
noncomputable def circleSobolevNormSq (m : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ∫ θ in (0 : ℝ)..1, ‖iteratedDeriv k (trigPoly S c) θ‖ ^ 2

/-- The squared Hilbert–Schmidt norm `Re(tr(Mᴴ M))` of a `d × d` complex matrix. -/
def hsNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Mᴴ * M).trace).re

/-- The Hilbert–Schmidt norm `√(Re(tr(Mᴴ M)))` of a `d × d` complex matrix. -/
noncomputable def hsNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (hsNormSq M)

/-- Normalized Haar convolution `(k * f)(g) = |G|⁻¹ ∑_{h ∈ G} k(h) f(h⁻¹ g)` on a finite group. -/
noncomputable def haarConv {G : Type*} [Group G] [Fintype G] (k f : G → ℂ) (g : G) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ h : G, k h * f (h⁻¹ * g)

/-- Non-abelian Fourier coefficient `f̂(ρ) = |G|⁻¹ ∑_{g ∈ G} f(g) ρ(g)` at a matrix representation. -/
noncomputable def groupFourier {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (f : G → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, f g • ρ g

/-- A kernel `k : G → ℂ` is central (class function) if it is invariant under conjugation. -/
def IsCentralKernel {G : Type*} [Group G] (k : G → ℂ) : Prop :=
  ∀ g h : G, k (g * h * g⁻¹) = k h

/-- A kernel `k : G → ℂ` is Hermitian if `k(g⁻¹) = conj(k(g))` for all `g`. -/
def IsHermitianKernel {G : Type*} [Group G] (k : G → ℂ) : Prop :=
  ∀ g : G, k g⁻¹ = star (k g)

/-- A matrix group homomorphism `ρ : G →* M_d(ℂ)` is unitary if `ρ(g)ᴴ = ρ(g⁻¹)` for all `g`. -/
def IsUnitaryRep {G : Type*} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ g : G, (ρ g)ᴴ = ρ g⁻¹

/-- A positive-dimensional matrix representation is Schur-irreducible if its commutant consists
only of scalar multiples of the identity. -/
def IsSchurIrrep {G : Type*} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ M : Matrix (Fin d) (Fin d) ℂ,
    (∀ g : G, M * ρ g = ρ g * M) → ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The central Cayley-graph Laplacian on `S₃` generated by the conjugacy class of transpositions. -/
def s3Laplacian (f : Equiv.Perm (Fin 3) → ℂ) (g : Equiv.Perm (Fin 3)) : ℂ :=
  3 * f g - (f (Equiv.swap 0 1 * g) + f (Equiv.swap 1 2 * g) + f (Equiv.swap 0 2 * g))

/-- The `J_z` generator of the spin-`n/2` irreducible representation of `su(2)`. -/
noncomputable def su2Jz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k => ((k.val : ℂ) - (n : ℂ) / 2)

/-- The raising operator `J_+` of the spin-`n/2` irreducible representation of `su(2)`. -/
noncomputable def su2Jplus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k l =>
    if k.val = l.val + 1 then (Real.sqrt (((l.val : ℝ) + 1) * ((n : ℝ) - l.val)) : ℂ) else 0

/-- The lowering operator `J_-` of the spin-`n/2` irreducible representation of `su(2)`. -/
noncomputable def su2Jminus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k l =>
    if l.val = k.val + 1 then (Real.sqrt (((k.val : ℝ) + 1) * ((n : ℝ) - k.val)) : ℂ) else 0

/-- The Hermitian `J_x = (J_+ + J_-) / 2` generator of the spin-`n/2` representation of `su(2)`. -/
noncomputable def su2Jx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((2 : ℂ)⁻¹) • (su2Jplus n + su2Jminus n)

/-- The Hermitian `J_y = (J_+ - J_-) / (2i)` generator of the spin-`n/2` representation of `su(2)`. -/
noncomputable def su2Jy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-(Complex.I / 2)) • (su2Jplus n - su2Jminus n)

/-- The quadratic Casimir operator `J_x² + J_y² + J_z²` on the spin-`n/2` representation of `su(2)`. -/
noncomputable def su2Casimir (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  su2Jx n * su2Jx n + su2Jy n * su2Jy n + su2Jz n * su2Jz n

/-- The exact Casimir eigenvalue `j(j + 1) = n(n + 2) / 4` on the spin-`n/2` representation. -/
noncomputable def su2CasimirEig (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 2) / 4

/-- The Casimir Sobolev weight `q_s(n) = (1 + λ_n)^s` on `SU(2)̂ ≅ ℕ`. -/
noncomputable def su2SobolevWeight (s : ℝ) (n : ℕ) : ℝ :=
  (1 + su2CasimirEig n) ^ s

/-- The Sobolev embedding weight `(n + 1)² / (1 + λ_n)^s` on `SU(2)̂`. -/
noncomputable def su2EmbedWeight (s : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 2) / su2SobolevWeight s n

/-- The `n`-th Plancherel-weighted `H^s(SU(2))` squared norm term
`d_n (1 + λ_n)^s ‖c_n‖_{HS}²`. -/
noncomputable def su2SobolevTerm (s : ℝ)
    (c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * su2SobolevWeight s n * hsNormSq (c n)

/-- The `n`-th Peter–Weyl Wiener algebra term `d_n^{3/2} ‖c_n‖_{HS}`. -/
noncomputable def su2WienerTerm
    (c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) * hsNorm (c n)

/-- Generalizing the Sobolev-to-weighted-`L²` Fourier isomorphism from `S¹` to non-abelian finite
groups (`S₃`) and the compact Lie group `SU(2)` via Plancherel weights and Casimir eigenvalues. -/
theorem main :
    -- 1. Classical circle baseline: derivative multiplier, Parseval, and exact Sobolev equivalence
    ((∀ (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) (n : ℤ),
        (∫ θ in (0 : ℝ)..1,
            iteratedDeriv k (trigPoly S c) θ * Complex.exp (-(2 * Real.pi * Complex.I * n * θ))) =
          (2 * Real.pi * Complex.I * n) ^ k * (if n ∈ S then c n else 0)) ∧
      (∀ (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ),
        (∫ θ in (0 : ℝ)..1, ‖iteratedDeriv k (trigPoly S c) θ‖ ^ 2) =
          ∑ n ∈ S, (2 * Real.pi * n) ^ (2 * k) * ‖c n‖ ^ 2) ∧
      (∀ (m : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
        circleSobolevNormSq m S c ≤ ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ∧
        ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
          (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
        ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
          (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
        circleSobolevNormSq m S c ≤
          (2 * Real.pi) ^ (2 * m) * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2)) ∧
    -- 2. Non-abelian finite-group Schur multiplier theorem & explicit S₃ Peter–Weyl Sobolev isomorphism
    ((∀ (G : Type) [Group G] [Fintype G] (d : ℕ)
        (k : G → ℂ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
        IsCentralKernel k → IsHermitianKernel k → IsUnitaryRep ρ → IsSchurIrrep ρ →
        ∃ lam : ℝ,
          groupFourier ρ k = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
          ∀ (f : G → ℂ) (m : ℕ),
            groupFourier ρ ((fun u => u + haarConv k u)^[m] f) =
              (((1 + lam) ^ m : ℝ) : ℂ) • groupFourier ρ f) ∧
      (∃ (ρ₀ : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ)
         (ρ₁ : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ)
         (ρ₂ : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ),
        IsUnitaryRep ρ₀ ∧ IsSchurIrrep ρ₀ ∧
        IsUnitaryRep ρ₁ ∧ IsSchurIrrep ρ₁ ∧
        IsUnitaryRep ρ₂ ∧ IsSchurIrrep ρ₂ ∧
        (∀ (f : Equiv.Perm (Fin 3) → ℂ) (g : Equiv.Perm (Fin 3)),
          f g = (groupFourier ρ₀ f * (ρ₀ g)ᴴ).trace +
                (groupFourier ρ₁ f * (ρ₁ g)ᴴ).trace +
                2 * (groupFourier ρ₂ f * (ρ₂ g)ᴴ).trace) ∧
        (∀ f : Equiv.Perm (Fin 3) → ℂ,
          (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖f g‖ ^ 2 =
            hsNormSq (groupFourier ρ₀ f) +
            hsNormSq (groupFourier ρ₁ f) +
            2 * hsNormSq (groupFourier ρ₂ f)) ∧
        (∀ (m : ℕ) (f : Equiv.Perm (Fin 3) → ℂ),
          (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖((fun u => u + s3Laplacian u)^[m] f) g‖ ^ 2 =
            (1 + 0 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₀ f) +
            (1 + 6 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₁ f) +
            2 * (1 + 3 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₂ f)))) ∧
    -- 3. Exact su(2) Hermitian generators, commutation relations, and Casimir eigenvalue n(n+2)/4
    (∀ n : ℕ,
      (su2Jx n)ᴴ = su2Jx n ∧ (su2Jy n)ᴴ = su2Jy n ∧ (su2Jz n)ᴴ = su2Jz n ∧
      su2Jx n * su2Jy n - su2Jy n * su2Jx n = Complex.I • su2Jz n ∧
      su2Jy n * su2Jz n - su2Jz n * su2Jy n = Complex.I • su2Jx n ∧
      su2Jz n * su2Jx n - su2Jx n * su2Jz n = Complex.I • su2Jy n ∧
      su2Casimir n = (su2CasimirEig n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ∧
    -- 4. SU(2) Peter–Weyl Casimir Sobolev embedding and sharp threshold s > 3/2 = dim(SU(2))/2
    ((∀ s : ℝ, Summable (su2EmbedWeight s) ↔ (3 : ℝ) / 2 < s) ∧
      (∀ (s : ℝ), (3 : ℝ) / 2 < s →
        ∀ c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          Summable (su2SobolevTerm s c) →
          Summable (su2WienerTerm c) ∧
          (∑' n, su2WienerTerm c n) ^ 2 ≤
            (∑' n, su2EmbedWeight s n) * (∑' n, su2SobolevTerm s c n) ∧
          ∀ U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
            (∀ n, (U n)ᴴ * U n = 1) →
            Summable (fun n : ℕ => ((n : ℂ) + 1) * (c n * U n).trace) ∧
            ‖∑' n : ℕ, ((n : ℂ) + 1) * (c n * U n).trace‖ ≤
              Real.sqrt (∑' n, su2EmbedWeight s n) *
                Real.sqrt (∑' n, su2SobolevTerm s c n)) ∧
      (∀ s : ℝ, s ≤ (3 : ℝ) / 2 →
        ∃ c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          Summable (su2SobolevTerm s c) ∧ ¬ Summable (su2WienerTerm c))) := by
  sorry

end OMA.S_mo_294546
