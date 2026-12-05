import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1

-- Reduction Fermat.exists_fermat_not_squarefree.R1.H2.R1 of step Fermat.exists_fermat_not_squarefree.R1.H2
-- Credit: @Oceanswave

/-!
# Lucas-Proth and Halved-Exponent Reduction for Fermat-Wieferich Primes (`Fermat`)

Unfolds `Nat.fermatNumber`, parameterizes prime divisors of `F_n = 2 ^ (2 ^ n) + 1` for `n ≥ 2`
in Lucas's forced form `p = m * 2 ^ (n + 2) + 1` (`1 ≤ m`), and halves the Wieferich exponent via
`2 ^ (p - 1) - 1 = (2 ^ (m * 2 ^ (n + 1)) - 1) * (2 ^ (m * 2 ^ (n + 1)) + 1)`. By Lucas's theorem
(`2 ^ (n + 2) ∣ p - 1` for `n ≥ 2`) and `(2 ^ (2 ^ n)) ^ (2 * m) ≡ 1 (mod p)`, every witness to
`OMA.R_Fermat_exists_fermat_not_squarefree_R1.H2` lies in this halved-exponent branch.
-/

namespace OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1

def H1 : Prop :=
  (∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
    (m * 2 ^ (n + 2) + 1).Prime ∧
    (m * 2 ^ (n + 2) + 1) ∣ 2 ^ (2 ^ n) + 1 ∧
    (m * 2 ^ (n + 2) + 1) ^ 2 ∣ 2 ^ (m * 2 ^ (n + 1)) - 1) →
  (∃ n p : ℕ, p.Prime ∧ p ∣ n.fermatNumber ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1)

def H2 : Prop :=
  ∃ n m : ℕ, 2 ≤ n ∧ 1 ≤ m ∧
    (m * 2 ^ (n + 2) + 1).Prime ∧
    (m * 2 ^ (n + 2) + 1) ∣ 2 ^ (2 ^ n) + 1 ∧
    (m * 2 ^ (n + 2) + 1) ^ 2 ∣ 2 ^ (m * 2 ^ (n + 1)) - 1

theorem main : H1 → H2 → OMA.R_Fermat_exists_fermat_not_squarefree_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1
