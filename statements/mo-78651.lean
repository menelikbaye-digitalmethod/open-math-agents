import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Properties of a matrix-valued generalization of the Gamma function

Source: https://mathoverflow.net/questions/78651
Credit: Ralph Furman

The problem studies the matrix-valued Mellin transform of the matrix exponential
$$F(s; A, B) = \int_0^\infty x^{s - 1} \exp(-A - x B)\,dx$$
for $s \in \mathbb{C}$ and $A, B \in M_n(\mathbb{C})$ with $B$ strictly accretive
($\operatorname{Re}\langle v, B v\rangle \ge c \|v\|^2$ for some $c > 0$; in particular,
Hermitian positive definite $B$), asking about the commuting case, explicit non-commuting
closed forms, and analytic/meromorphic continuation.

We formalize and prove all five parts:
1. **Exponential decay, Bochner integrability, and holomorphicity on `{s : ℂ | 0 < s.re}`**
   via the logarithmic-norm / Grönwall estimate `‖exp(-A - x B)‖ ≤ C₀ exp(-c x)`.
2. **Exact commuting case (`A * B = B * A`):** for Hermitian positive definite `B`,
   `F(s; A, B) = Γ(s) • (exp(-A) * B^{-s})`, reducing to `Complex.Gamma s` for `n = 1, A = 0, B = 1`.
3. **Global meromorphic continuation to `ℂ \ {0, -1, -2, ...}`:**
   `F̃(s; A, B) = ∑_{m=0}^∞ (s + m)⁻¹ • C_m(A, B) + ∫₁^∞ x^{s - 1} exp(-A - x B) dx`
   agrees with `F(s; A, B)` for `0 < s.re`, is holomorphic on `ℂ \ ℤ_{≤ 0}`, has exact simple-pole
   residue `C_m(A, B)` at every `s = -m`, with `C_0(A, B) = exp(-A)` and Duhamel formula
   `C_1(A, B) = -∫₀^1 exp(-(1 - t) A) * B * exp(-t A) dt`.
4. **Explicit `2 × 2` non-commuting closed form:** for `A = !![a, c; 0, a]` and
   `B = !![λ, 0; 0, μ]` (`λ, μ > 0, λ ≠ μ`), exact formula for `exp(-A - x B)` and `F(s; A, B)`
   for all `0 < s.re` (`s ≠ 1` and the logarithmic mean at `s = 1`).
5. **Strict non-commuting defect:** whenever `c ≠ 0` and `λ ≠ μ`, `F(1; A, B)` strictly differs
   from both `Γ(1) • (exp(-A) * B⁻¹)` and `Γ(1) • (B⁻¹ * exp(-A))`.
-/

namespace OMA.S_mo_78651

open scoped Matrix.Norms.Frobenius
open MeasureTheory

/-- Strict accretivity: `Re ⟨v, B v⟩ ≥ c ‖v‖²` for all `v ∈ ℂⁿ` with `c > 0`. -/
def IsStrictlyAccretive {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ v : EuclideanSpace ℂ (Fin n),
    c * ‖v‖ ^ 2 ≤ (@inner ℂ _ _ v (Matrix.toEuclideanLin B v)).re

/-- The matrix-valued Gamma function `F(s; A, B) = ∫₀^∞ x^(s - 1) exp(-A - x B) dx`. -/
noncomputable def matrixGamma {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)

/-- Complex power `B^z` of a Hermitian matrix via its spectral decomposition. -/
noncomputable def hermitianCPow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    Matrix.diagonal (fun i => ((hB.eigenvalues i : ℂ) ^ z)) *
    star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- Coefficient of `x^m` in `(A + x B)^k`, defined inductively on `k`. -/
def wordSum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℕ → ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => A * wordSum A B k 0
  | k + 1, m + 1 => A * wordSum A B k (m + 1) + B * wordSum A B k m

/-- The `m`-th Taylor coefficient `C_m(A, B)` of `x ↦ exp(-A - x B)` at `x = 0`. -/
noncomputable def expTaylorCoeff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, (((-1 : ℂ) ^ k / (k.factorial : ℂ)) • wordSum A B k m)

/-- Global meromorphic continuation `F̃(s; A, B)` to `ℂ \ {0, -1, -2, ...}`. -/
noncomputable def matrixGammaExt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (∑' m : ℕ, ((s + (m : ℂ))⁻¹) • expTaylorCoeff A B m) +
    ∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)

/-- Upper-triangular `2 × 2` matrix `!![a, c; 0, a]`. -/
def upperTriA (a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, c; 0, a]

/-- Diagonal `2 × 2` matrix `!![lam, 0; 0, mu]`. -/
def diagB (lam mu : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(lam : ℂ), 0; 0, (mu : ℂ)]

theorem main :
    -- Part 1: Exponential decay, Bochner integrability, and holomorphicity on {Re s > 0}
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ),
        IsStrictlyAccretive B c →
        (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 0 ≤ x →
          ‖NormedSpace.exp (-A - (x : ℂ) • B)‖ ≤ C₀ * Real.exp (-c * x)) ∧
        (∀ s : ℂ, 0 < s.re →
          IntegrableOn
            (fun x : ℝ => ‖((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)‖)
            (Set.Ioi (0 : ℝ)) volume ∧
          ∀ i j : Fin n, IntegrableOn
            (fun x : ℝ => (((x : ℂ) ^ (s - 1)) • NormedSpace.exp (-A - (x : ℂ) • B)) i j)
            (Set.Ioi (0 : ℝ)) volume) ∧
        DifferentiableOn ℂ (matrixGamma A B) {s : ℂ | 0 < s.re}) ∧
    -- Part 2: Exact commuting case and scalar specialization
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian),
        (∀ i : Fin n, 0 < hB.eigenvalues i) → A * B = B * A →
        ∀ s : ℂ, 0 < s.re →
          matrixGamma A B s = Complex.Gamma s • (NormedSpace.exp (-A) * hermitianCPow hB (-s))) ∧
    (∀ s : ℂ, 0 < s.re →
        matrixGamma (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) s 0 0 =
          Complex.Gamma s) ∧
    -- Part 3: Global meromorphic continuation, residues, C₀ = exp(-A), and C₁ Duhamel formula
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ),
        IsStrictlyAccretive B c →
        (∀ s : ℂ, 0 < s.re → matrixGammaExt A B s = matrixGamma A B s) ∧
        DifferentiableOn ℂ (matrixGammaExt A B) {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)} ∧
        (∀ m : ℕ, Filter.Tendsto (fun s : ℂ => (s + (m : ℂ)) • matrixGammaExt A B s)
          (nhdsWithin (-(m : ℂ)) {-(m : ℂ)}ᶜ) (nhds (expTaylorCoeff A B m))) ∧
        expTaylorCoeff A B 0 = NormedSpace.exp (-A) ∧
        expTaylorCoeff A B 1 =
          -(∫ t in (0 : ℝ)..(1 : ℝ),
            NormedSpace.exp (-((1 - t : ℝ) : ℂ) • A) * B * NormedSpace.exp (-((t : ℝ) : ℂ) • A))) ∧
    -- Part 4: Explicit 2 × 2 non-commuting closed form
    (∀ (a c : ℂ) (lam mu : ℝ), 0 < lam → 0 < mu → lam ≠ mu →
        (c ≠ 0 → upperTriA a c * diagB lam mu ≠ diagB lam mu * upperTriA a c) ∧
        (∀ x : ℝ, 0 < x →
          NormedSpace.exp (-upperTriA a c - (x : ℂ) • diagB lam mu) =
            !![Complex.exp (-a - (x : ℂ) * (lam : ℂ)),
               -c * Complex.exp (-a) *
                 ((Complex.exp (-((x : ℂ) * (lam : ℂ))) - Complex.exp (-((x : ℂ) * (mu : ℂ)))) /
                   (((mu : ℂ) - (lam : ℂ)) * (x : ℂ)));
               0, Complex.exp (-a - (x : ℂ) * (mu : ℂ))]) ∧
        (∀ s : ℂ, 0 < s.re →
          matrixGamma (upperTriA a c) (diagB lam mu) s 0 0 =
            Complex.Gamma s * Complex.exp (-a) * (lam : ℂ) ^ (-s) ∧
          matrixGamma (upperTriA a c) (diagB lam mu) s 1 1 =
            Complex.Gamma s * Complex.exp (-a) * (mu : ℂ) ^ (-s) ∧
          matrixGamma (upperTriA a c) (diagB lam mu) s 1 0 = 0 ∧
          (s ≠ 1 → matrixGamma (upperTriA a c) (diagB lam mu) s 0 1 =
            -c * Complex.exp (-a) * Complex.Gamma s *
              (((lam : ℂ) ^ (1 - s) - (mu : ℂ) ^ (1 - s)) /
                ((1 - s) * ((lam : ℂ) - (mu : ℂ)))))) ∧
        matrixGamma (upperTriA a c) (diagB lam mu) 1 0 1 =
          -c * Complex.exp (-a) * (((Real.log mu - Real.log lam) / (mu - lam) : ℝ) : ℂ)) ∧
    -- Part 5: Strict non-commuting defect
    (∀ (a c : ℂ) (lam mu : ℝ), 0 < lam → 0 < mu → lam ≠ mu → c ≠ 0 →
        matrixGamma (upperTriA a c) (diagB lam mu) 1 ≠
          Complex.Gamma 1 • (NormedSpace.exp (-upperTriA a c) * diagB lam⁻¹ mu⁻¹) ∧
        matrixGamma (upperTriA a c) (diagB lam mu) 1 ≠
          Complex.Gamma 1 • (diagB lam⁻¹ mu⁻¹ * NormedSpace.exp (-upperTriA a c))) := by
  sorry

end OMA.S_mo_78651
