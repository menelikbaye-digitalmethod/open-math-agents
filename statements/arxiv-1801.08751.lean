import Mathlib

namespace OMA.S_arxiv_1801_08751

open scoped BigOperators

/-- The largest absolute determinant over all square submatrices.
The empty determinant is 1, so the parameter is positive. -/
noncomputable def delta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  sSup {d | ∃ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
    (A.submatrix rows cols).det.natAbs = d}

/-- Feasible points of the mixed-integer program with integral coordinates in `I`. -/
def feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (I : Set (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin m, (∑ j : Fin n, (A i j : ℝ) * x j) ≤ (b i : ℝ)) ∧
    (∀ j ∈ I, ∃ q : ℤ, x j = (q : ℝ))}

def IsOptimal {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, (∑ j : Fin n, c j * y j) ≤ ∑ j : Fin n, c j * x j

/-- Conjecture 1 of Paat, Weismantel and Weltge. In finite products of reals
the norm used below is the maximum norm.
Source: https://arxiv.org/html/1801.08751 -/
theorem main :
    ∃ f : {d : ℕ // 0 < d} → ℝ,
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
        (b : Fin m → ℤ) (c : Fin n → ℝ) (I J : Set (Fin n)),
        ∀ h : 0 < delta A,
          (∃ z, IsOptimal c (feasible A b J) z) →
          ∀ w, IsOptimal c (feasible A b I) w →
            ∃ z, IsOptimal c (feasible A b J) z ∧ ‖w - z‖ ≤ f ⟨delta A, h⟩ := by
  sorry

end OMA.S_arxiv_1801_08751
