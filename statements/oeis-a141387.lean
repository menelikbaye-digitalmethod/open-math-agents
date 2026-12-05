import Mathlib

/-!
# OEIS A141387: the diagonal of the squared angular-momentum matrices

Source: https://oeis.org/A141387
Credit: @JensFred

The Jordan--Schwinger representation splits by total degree n into spin n/2
blocks with basis k = 0, ..., n. The magnetic quantum number in that basis
is k - n/2. We state the source's diagonal identity on each finite block,
which gives the same diagonal entries in the full direct sum.
-/

namespace OMA.S_oeis_a141387

noncomputable def raising (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun row col => if row.val = col.val + 1 then
    (Real.sqrt (((n - col.val) * (col.val + 1) : ℕ) : ℝ) : ℂ)
  else 0

noncomputable def J₁ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (raising n + (raising n).transpose)

noncomputable def J₂ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (-Complex.I / 2 : ℂ) • (raising n - (raising n).transpose)

noncomputable def J₃ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k : Fin (n + 1) => (k.val : ℂ) - (n : ℂ) / 2

def triangle (n k : ℕ) : ℕ := n + 2 * k * (n - k)

theorem main : ∀ (n : ℕ) (k : Fin (n + 1)),
    (J₁ n * J₁ n) k k = (triangle n k.val : ℂ) / 4 ∧
    (J₂ n * J₂ n) k k = (triangle n k.val : ℂ) / 4 := by
  sorry

end OMA.S_oeis_a141387
