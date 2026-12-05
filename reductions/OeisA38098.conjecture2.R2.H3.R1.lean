import OMAReductions.R_OeisA38098_conjecture2_R2
import Mathlib

-- Reduction OeisA38098.conjecture2.R2.H3.R1 of step OeisA38098.conjecture2.R2.H3
-- Credit: @PetrouilFan

/-!
# Prime-counting-difference form of the square-gap quota step

The step H3 asks a non-strict integer quota for the number of primes between
two consecutive squares: the gap cardinality `((Ioc (n^2) ((n+1)^2)).filter
Nat.Prime).card` times `n^2` is at most `(2*n+1) * (n^2).primeCounting`.

The upstream-proved `square_gap_count` of the parent reduction identifies that
gap cardinality with the difference of consecutive prime-counting values
`((n+1)^2).primeCounting - (n^2).primeCounting`.

H1 states the quota in this prime-counting-difference form, which is the
genuine separable open core about the ratio `π(n^2)/n^2`. H2 is the
upstream-proved bridge. The glue rewrites the gap cardinality of the target
into the prime-counting difference using H2 and applies H1.
-/

namespace OMA.R_OeisA38098_conjecture2_R2_H3_R1

open Finset

/-- Open core: the quota written with the prime-counting difference. -/
def H1 : Prop :=
  ∀ n : ℕ, 15646 < n →
    (((n + 1) ^ 2).primeCounting - (n ^ 2).primeCounting) * n ^ 2 ≤
      (2 * n + 1) * (n ^ 2).primeCounting

/-- Upstream-proved bridge (parent `square_gap_count`): the prime gap count
up to the next square equals the difference of prime-counting values. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (n ^ 2).primeCounting + ((Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card =
      ((n + 1) ^ 2).primeCounting

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R2.H3 := by
  intro hOpen hBridge n hn
  have hgap := hBridge n
  have hsub :
      ((Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card =
        ((n + 1) ^ 2).primeCounting - (n ^ 2).primeCounting := by
    omega
  rw [hsub]
  exact hOpen n hn

end OMA.R_OeisA38098_conjecture2_R2_H3_R1
