import OMAStatements.S_oeis_a331905

namespace OMA.R_oeis_a331905_R1

open OMA.S_oeis_a331905

-- Delete the row for vertex zero from the oriented incidence matrix.
-- Loops give zero columns. Parallel edges retain distinct column indices.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let B : Matrix (Fin (n - 1)) (Fin n × Fin 3) ℤ := fun i e =>
      (if i.val + 1 = (edgeEndpoints n e).1.val then 1 else 0) -
      (if i.val + 1 = (edgeEndpoints n e).2.val then 1 else 0)
    (a n : ℤ) = (B * B.transpose).det

-- Evaluate the same cofactor for the three cyclic jumps.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let B : Matrix (Fin (n - 1)) (Fin n × Fin 3) ℤ := fun i e =>
      (if i.val + 1 = (edgeEndpoints n e).1.val then 1 else 0) -
      (if i.val + 1 = (edgeEndpoints n e).2.val then 1 else 0)
    (B * B.transpose).det =
      (if n % 2 = 0 then (2 : ℤ) else 1) * (n : ℤ) * A005822 n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331905.main := by
  intro count eval n hn
  exact (count n hn).trans (eval n hn)

end OMA.R_oeis_a331905_R1
