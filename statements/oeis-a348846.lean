import Mathlib

namespace OMA.S_oeis_a348846

def greatestPrimeFactor (n : ℕ) : ℕ :=
  max 1 (n.primeFactors.sup id)

/-- An entry that has neither been reduced nor read still has its original value. -/
def value (table : ℕ → Option ℕ) (n : ℕ) : ℕ :=
  (table n).getD n

/-- The index chosen by the three cases of Michael De Vlieger's program.
Here `k` is the current value at position `i`. -/
noncomputable def chosenIndex (table : ℕ → Option ℕ) (i k : ℕ) : ℕ := by
  classical
  exact if i.Prime then 2 * k
    else if ∃ e : ℕ, k = 2 ^ e then
      sInf {m : ℕ | k < m ∧ (∃ e : ℕ, m = 2 ^ e) ∧ k < value table m}
    else
      let p := greatestPrimeFactor k
      sInf {m : ℕ | k < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ table m = none}

/-- A stage records the current entry and divides the chosen entry by
the greatest prime factor of its current value. -/
noncomputable def process (table : ℕ → Option ℕ) (i : ℕ) : ℕ → Option ℕ :=
  let k := value table i
  let recorded := Function.update table i (some k)
  let m := chosenIndex recorded i k
  let u := value recorded m
  Function.update recorded m (some (u / greatestPrimeFactor u))

noncomputable def before : ℕ → ℕ → Option ℕ
  | 0 => fun _ => none
  | i + 1 => if 2 ≤ i then process (before i) i else before i

noncomputable def a (n : ℕ) : ℕ :=
  value (before n) n

def fixedPoints (p : ℕ) : Set ℕ :=
  {n | a n = n ∧ greatestPrimeFactor n = p}

/-- For each odd prime the fixed points of A348846 with that greatest prime
factor form a finite set whose greatest element lies in `(p^2, p^3]`.
The sequence follows the entry's executable program, including reductions
of entries that were already reduced.
Source: https://oeis.org/A348846 -/
theorem main :
    ∀ p : ℕ, p.Prime → Odd p →
      (fixedPoints p).Finite ∧
      ∃ m : ℕ, IsGreatest (fixedPoints p) m ∧ p ^ 2 < m ∧ m ≤ p ^ 3 := by
  sorry

end OMA.S_oeis_a348846
