import OMAReductions.R_mse_1416221_R1_H2_R1

-- Reduction mse-1416221.R1.H2.R1.H1.R1 of step mse-1416221.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Halved-Exponent Base-9 Modular Reduction of Mersenne Fermat Pseudoprimes (`mse-1416221`)

Unfolds `mersenne q = 2 ^ q - 1`, halves the Fermat exponent from `2 ^ q - 2` (base `3`) to
`2 ^ (q - 1) - 1` (base `9`) via `ReixLocal.mersenne_fermat_factor`, and replaces divisibility of
`3 ^ (mersenne q - 1) - 1` by the explicit remainder equation
`9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1`.
-/

namespace OMA.R_mse_1416221_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀ q : ℕ, q.Prime → 2 < q →
    9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 → (2 ^ q - 1).Prime) →
  (∀ q : ℕ, q.Prime → 2 < q →
    mersenne q ∣ 3 ^ (mersenne q - 1) - 1 → (mersenne q).Prime)

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 → (2 ^ q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1416221_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_mse_1416221_R1_H2_R1_H1_R1
