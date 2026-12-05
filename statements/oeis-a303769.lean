import Mathlib

/-!
# OEIS A303769 equals A048675 applied to A303762

Source: https://oeis.org/A303769

Credit: @max-otc

Claim: for all n ≥ 0, A303769(n) = A048675(A303762(n)).
Conventions: both sequences have offset 0 here. The A048675 argument is always at least 1.
A303769 uses the official definition: from a(n), take the largest a(n) - 2^j (bit j set) not yet present; if none, take the least a(n) + 2^j (bit j clear) not yet present.
A303762: the largest divisor of the previous term not yet present; else previous term times the least prime p not dividing it with p * previous not yet present.
Histories are stored as lists with the newest term first.
-/

namespace OMA.S_oeis_a303769

/-- One step of A303769, given the history (newest term first). -/
noncomputable def stepA (l : List ℕ) : ℕ :=
  let x := l.headD 0
  let down : Finset ℕ :=
    (((Finset.range (x + 1)).filter (fun j => x.testBit j = true)).image
      (fun j => x - 2 ^ j)).filter (fun y => y ∉ l)
  if h : down.Nonempty then down.max' h
  else sInf {y | ∃ j : ℕ, x.testBit j = false ∧ y = x + 2 ^ j ∧ y ∉ l}

/-- History of A303769 up to index n, newest term first. -/
noncomputable def histA : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => stepA (histA n) :: histA n

/-- A303769(n). -/
noncomputable def a303769 (n : ℕ) : ℕ := (histA n).headD 0

/-- One step of A303762, given the history (newest term first). -/
noncomputable def stepB (l : List ℕ) : ℕ :=
  let x := l.headD 1
  let ds : Finset ℕ := (Nat.divisors x).filter (fun d => d ∉ l)
  if h : ds.Nonempty then ds.max' h
  else x * sInf {p | p.Prime ∧ ¬ p ∣ x ∧ x * p ∉ l}

/-- History of A303762 up to index n, newest term first. -/
noncomputable def histB : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => stepB (histB n) :: histB n

/-- A303762(n). -/
noncomputable def a303762 (n : ℕ) : ℕ := (histB n).headD 1

/-- A048675(m): sum of e_i * 2^(i-1) over m = prod prime(i)^e_i. -/
noncomputable def a048675 (m : ℕ) : ℕ :=
  m.factorization.sum (fun p e => e * 2 ^ (Nat.primeCounting' p))

theorem main : ∀ n : ℕ, a303769 n = a048675 (a303762 n) := by
  sorry

end OMA.S_oeis_a303769
