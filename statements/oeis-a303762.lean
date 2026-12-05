import Mathlib

/-!
# OEIS A303762: a(n) = A019565(A303769(n)) (conjectured)

Source: https://oeis.org/A303762
Credit: @max-otc

Claim: the sequence A303762 (largest unused divisor of the previous term, else previous term times the least admissible prime) equals A019565 applied to A303769 (the bit-toggling walk starting at 0), for all n ≥ 0.
Conventions: both sequences have offset 0, and each is built by iterating a step on the reversed list of terms so far. In A303769, a bit toggle is x XOR 2^k. The search range for k is bounded by x + (number of used terms) + 2, which is large enough to always contain an unused candidate.
A019565(n) is the product of Nat.nth Nat.Prime k over the set bits k of n.
Not stated here: nothing is omitted.
-/

namespace OMA.S_oeis_a303762

/-- One step of A303762 on the reversed list of terms (head = latest term). -/
noncomputable def step1 (l : List ℕ) : List ℕ :=
  let x := l.headD 1
  let ds := (Nat.divisors x).filter (fun d => d ∉ l)
  if h : ds.Nonempty then ds.max' h :: l
  else (sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ p * x ∉ l}) * x :: l

/-- A303762 with offset 0. -/
noncomputable def a (n : ℕ) : ℕ := ((step1^[n]) [1]).headD 1

/-- One step of A303769 on the reversed list of terms (head = latest term). -/
def step2 (l : List ℕ) : List ℕ :=
  let x := l.headD 0
  let offs := (((Finset.range (x + l.length + 2)).filter (fun k => x.testBit k = true)).image
    (fun k => x ^^^ 2 ^ k)).filter (fun d => d ∉ l)
  let ons := (((Finset.range (x + l.length + 2)).filter (fun k => x.testBit k = false)).image
    (fun k => x ^^^ 2 ^ k)).filter (fun d => d ∉ l)
  if h : offs.Nonempty then offs.max' h :: l
  else if h2 : ons.Nonempty then ons.min' h2 :: l
  else l

/-- A303769 with offset 0. -/
def b (n : ℕ) : ℕ := ((step2^[n]) [0]).headD 0

/-- A019565: product of prime(k+1) over set bits k of n. -/
noncomputable def A019565 (n : ℕ) : ℕ :=
  ∏ k ∈ (Finset.range (n + 1)).filter (fun k => n.testBit k = true), Nat.nth Nat.Prime k

theorem main : ∀ n : ℕ, a n = A019565 (b n) := by
  sorry

end OMA.S_oeis_a303762
