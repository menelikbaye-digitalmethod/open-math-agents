import Mathlib

/-!
# The smallest coefficient of a signed partition product

Source: https://mathoverflow.net/questions/302318/
David S. Newman allows a separate sign in each positive-degree term of each
geometric factor, while keeping its constant coefficient equal to one.

The formula below uses only ordinary partitions of the index. A subfamily is
retained if each particular positive multiplicity of each part size occurs
an even number of times. The coefficient minimum is the number of partitions
minus twice the degree of the resulting explicitly given integer polynomial.
This applies to every even index as well as every odd index.
-/

namespace OMA.S_mo_302318

open Finset Polynomial

/-- A multiplicity vector gives each part size from 1 through n a multiplicity at most n. -/
abbrev Row (n : ℕ) := Fin n → Fin (n + 1)

abbrev Slot (n : ℕ) := Fin n × Fin (n + 1)

/-- The usual partitions of n in multiplicity notation. -/
def partitions (n : ℕ) : Finset (Row n) :=
  univ.filter fun m => (∑ i, (i.val + 1) * (m i).val) = n

/-- Positive part-size/multiplicity pairs present in one partition. -/
def support {n : ℕ} (m : Row n) : Finset (Slot n) :=
  (univ.filter fun i => m i ≠ 0).image fun i => (i, m i)

/-- Each slot occurs in an even number of the chosen partitions. -/
def balanced {n : ℕ} (t : Finset (Row n)) : Prop :=
  ∀ u : Slot n, Even ((t.filter fun m => u ∈ support m).card)

/-- An explicit polynomial using subcollections of ordinary partitions. -/
noncomputable def enumerator (n : ℕ) : ℤ[X] := by
  classical
  exact ∑ t ∈ (partitions n).powerset, if balanced t then
    (1 + X) ^ ((partitions n).card - t.card) * (1 - X) ^ t.card else 0

noncomputable def minimumFormula (n : ℕ) : ℤ :=
  ((partitions n).card : ℤ) - 2 * ((enumerator n).natDegree : ℤ)

/-- The k-th original infinite factor. A true entry changes the indicated sign. -/
noncomputable def signedFactor (e : ℕ → ℕ → Bool) (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if d = 0 then 1 else
    if k ∣ d then (if e k (d / k) then -1 else 1) else 0

/-- Terms beyond the cutoff N have no effect in degrees at most N. -/
noncomputable def coefficient (N n : ℕ) (e : ℕ → ℕ → Bool) : ℤ :=
  PowerSeries.coeff n (∏ i : Fin N, signedFactor e (i.val + 1))

theorem main : ∀ n : ℕ,
    (∀ N : ℕ, n ≤ N → IsLeast {z : ℤ | ∃ e : ℕ → ℕ → Bool, coefficient N n e = z}
      (minimumFormula n)) ∧
    (Odd n → minimumFormula n = -((partitions n).card : ℤ)) := by
  sorry

end OMA.S_mo_302318
