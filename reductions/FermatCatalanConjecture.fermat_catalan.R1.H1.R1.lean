import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1

-- Reduction FermatCatalanConjecture.fermat_catalan.R1.H1.R1 of step FermatCatalanConjecture.fermat_catalan.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Ordered-Exponent Height-Bound Reduction for Fixed-Signature Fermat–Catalan (`FermatCatalanConjecture`)

Eliminates `ℝ`, reciprocal-sum division `(1 / m : ℝ) + 1 / n + 1 / k < 1`, `(m, n)` exponent
symmetry, and `Set.Finite` from `OMA.R_FermatCatalanConjecture_fermat_catalan_R1.H1`, reducing
finiteness for every hyperbolic triple `(m, n, k)` equivalently to an explicit pure-`ℕ` height
bound `c ≤ B` for ordered exponents `0 < m ≤ n` satisfying `n * k + m * k + m * n < m * n * k`.
-/

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1

def H1 : Prop :=
  (∀ m n k : ℕ, 0 < m → m ≤ n → 0 < k → n * k + m * k + m * n < m * n * k →
    ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ m + b ^ n = c ^ k →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → c ≤ B) →
  (∀ m n k : ℕ, 0 < m → 0 < n → 0 < k → (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ m + b ^ n = c ^ k ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime}.Finite)

def H2 : Prop :=
  ∀ m n k : ℕ, 0 < m → m ≤ n → 0 < k → n * k + m * k + m * n < m * n * k →
    ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ m + b ^ n = c ^ k →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → c ≤ B

theorem main : H1 → H2 → OMA.R_FermatCatalanConjecture_fermat_catalan_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1
