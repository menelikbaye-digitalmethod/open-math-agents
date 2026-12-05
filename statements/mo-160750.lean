import Mathlib

/-!
# Moments of the determinant of a non-central Wishart matrix

Source: https://mathoverflow.net/questions/160750

The question asks what is known about det(W) for W = X Xᵀ, X = M + E with M a deterministic
p × N matrix and E with independent N(0, σ²) entries: its expectation, its moments, and its
relation to the central case M = 0. `main` states that every integer moment exists and equals an
explicit finite sum over permutation and column choices of products of Gaussian moment
polynomials, gives the expectation in closed form, and evaluates the central expectation as
N (N-1) ⋯ (N-p+1) σ^(2p).
-/

open Matrix MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators NNReal

namespace OMA.S_mo_160750

abbrev Entry (p n : ℕ) := Fin p × Fin n
abbrev Choice (p n : ℕ) := Equiv.Perm (Fin p) × (Fin p → Fin n)
abbrev Place (p k : ℕ) := Fin k × Fin p × Bool

def entryAt {p n k : ℕ} (a : Fin k → Choice p n) (s : Place p k) : Entry p n :=
  let (σ, j) := a s.1
  let i := s.2.1
  (if s.2.2 then σ i else i, j i)

def multiplicity {p n k : ℕ} (a : Fin k → Choice p n) (e : Entry p n) : ℕ :=
  Fintype.card {s : Place p k // entryAt a s = e}

def permutationWeight {p n k : ℕ} (a : Fin k → Choice p n) : ℝ :=
  ∏ t, ((Equiv.Perm.sign (a t).1 : ℤ) : ℝ)

noncomputable def gaussianPolynomial (m v : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | d + 1 => (gaussianPolynomial m v d).derivative +
      (C m + C v * X) * gaussianPolynomial m v d

def gramDet {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℝ) (x : Entry p n → ℝ) : ℝ :=
  let A : Matrix (Fin p) (Fin n) ℝ := Matrix.of (fun i j => M i j + x (i, j))
  (A * A.transpose).det

noncomputable def gaussianNoise (p n : ℕ) (v : ℝ≥0) : Measure (Entry p n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)

theorem main : (∀ (p n k : ℕ) (M : Matrix (Fin p) (Fin n) ℝ) (v : ℝ≥0),
    Integrable (fun x => gramDet M x ^ k) (gaussianNoise p n v) ∧
    (∫ x, gramDet M x ^ k ∂gaussianNoise p n v) =
      ∑ a : Fin k → Choice p n, permutationWeight a *
        ∏ e : Entry p n, (gaussianPolynomial (M e.1 e.2) v (multiplicity a e)).eval 0) ∧
    (∀ (p n : ℕ) (M : Matrix (Fin p) (Fin n) ℝ) (v : ℝ≥0),
      (∫ x, gramDet M x ∂gaussianNoise p n v) = ∑ j : Fin p → Fin n, ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i, (M i (j (σ.symm i)) * M i (j i) +
            (if j (σ.symm i) = j i then (v : ℝ) else 0))) ∧
    (∀ (p n : ℕ) (v : ℝ≥0),
      (∫ x, gramDet (0 : Matrix (Fin p) (Fin n) ℝ) x ∂gaussianNoise p n v) =
        (n.descFactorial p : ℝ) * (v : ℝ) ^ p) := by
  sorry

end OMA.S_mo_160750
