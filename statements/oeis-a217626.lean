import Mathlib

namespace OMA.S_oeis_a217626

/-- Remaining letters of a decimal permutation, in increasing order. -/
def letters (m mask : ℕ) : List ℕ := (List.range m).filter (fun j => mask.testBit j)

/-- Lexicographic depth-first enumeration. The next letter d appends d in
the base-10 positional evaluation and removes its bit from the remaining mask. -/
def lexRows (m : ℕ) : ℕ → ℕ → ℤ → List ℤ
  | 0,_,p => [p]
  | k+1,mask,p => (letters m mask).flatMap fun (d:ℕ) => lexRows m k (mask-2^d) (10*p+(d:ℤ))

def values (m : ℕ) := lexRows m m (2^m-1) 0

def differences (x : List ℤ) := List.zipWith (fun b a => b-a) x.tail x

/-- k counts the differences taken AFTER the normalized first difference A217626. -/
def word (k : ℕ) (x : List ℤ) : List ℤ :=
  differences^[k] ((differences x).map fun z => z/9)

def matchWord (n k : ℕ) (x : List ℤ) : Bool := word k x == word k (values n)

/-- Count ordinary contiguous occurrences, allowing overlaps. Looking at raw
windows of n! entries supplies exactly n!-1-k entries after differencing. -/
def windows (w : ℕ) (p : List ℤ → Bool) : List ℤ → ℕ
  | [] => 0
  | a::s => (if w≤(a::s).length ∧ p ((a::s).take w) then 1 else 0)+windows w p s

def start (n M k i : ℕ) : Prop :=
  i+n.factorial≤M.factorial ∧ matchWord n k (((values M).drop i).take n.factorial)

def Statement : Prop := ∀ n M k : ℕ, 1<n → n≤M → k+1<n.factorial →
  windows n.factorial (matchWord n k) (values M)=(M-n+1).factorial ∧
  (∀ i, i+n.factorial≤M.factorial →
    (start n M k i ↔ start n M k (M.factorial-n.factorial-i))) ∧
  let w := word k (values n)
  w.reverse = w.map (fun z => (-1:ℤ)^k*z)

theorem main : Statement := by sorry

end OMA.S_oeis_a217626
