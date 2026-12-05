import Mathlib

/-!
# A351904: Infinitely many mutual pairs of subpart indices

Source: https://oeis.org/A351904
Sequence and conjecture: Omar E. Pol.
Credit: @MattGaiser

The source defines a(n) as the least positive k whose symmetric
representation of sigma(k) has a subpart of size n, and conjectures infinitely
many pairs a(x)=y and a(y)=x. `leastIndex n k` states this least-index relation
directly, including existence and minimality; the theorem quantifies over all
ordered pairs and does not assume that every input has a value.

For the full source construction of subparts see A279387 and the explicit
width and length algorithm of A280851, due to Hartmut F. W. Hoft:
https://oeis.org/A280851. We encode every layer component, not a special family.
The half-row has r=floor((sqrt(8n+1)-1)/2) segments. Its segment lengths are
F(i)-F(i+1), where F(i)=ceil((n+1)/i-(i+1)/2). On 1<=i<=r+1, `endpoint`
is exactly this ceiling in integer arithmetic. The layer height at a segment
is the cumulative sum of the signed events given by the A280851 algorithm;
the second half is its reflection. For a positive integer level a maximal
contiguous run of segments at or above that level is one subpart. Its area is
the sum of segment lengths, except that a run crossing the middle has one
central cell counted twice, so one is subtracted. `subpart` quantifies over all
levels and maximal runs in both halves. The integer-valued height and width
formulas agree with the nonnegative source values on the valid half-row.
-/

namespace OMA.S_oeis_a351904

def radius (n : ℕ) : ℕ := (Nat.sqrt (8*n+1)-1)/2

def endpoint (n i : ℕ) : ℕ := (2*(n+1)+2*i-1-i*(i+1))/(2*i)

def event (n i : ℕ) : ℤ :=
  if (n-i*(i+1)/2)%i = 0 then if Odd i then 1 else -1 else 0

def halfHeight (n i : ℕ) : ℤ := ∑ j ∈ Finset.range i, event n (j+1)

def height (n i : ℕ) : ℤ :=
  if i < radius n then halfHeight n (i+1) else halfHeight n (2*radius n-i)

def width (n i : ℕ) : ℤ :=
  let j := if i < radius n then i+1 else 2*radius n-i
  (endpoint n j : ℤ) - endpoint n (j+1)

def subpart (n p : ℕ) : Prop :=
  ∃ (level : ℤ) (start stop : ℕ),
    0 < level ∧ start < stop ∧ stop ≤ 2*radius n ∧
    (∀ i ∈ Finset.Ico start stop, level ≤ height n i) ∧
    (start = 0 ∨ height n (start-1) < level) ∧
    (stop = 2*radius n ∨ height n stop < level) ∧
    (p : ℤ) = (∑ i ∈ Finset.Ico start stop, width n i) -
      if start < radius n ∧ radius n < stop then 1 else 0

def leastIndex (p n : ℕ) : Prop :=
  0 < p ∧ 0 < n ∧ subpart n p ∧ ∀ m : ℕ, 0 < m → m < n → ¬ subpart m p

theorem main : Set.Infinite {xy : ℕ × ℕ |
    leastIndex xy.1 xy.2 ∧ leastIndex xy.2 xy.1} := by
  sorry

end OMA.S_oeis_a351904
