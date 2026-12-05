import Mathlib

/-! MathOverflow 484868. Count ordered pairs of n-bit words whose two values
and bitwise sum in the elementary abelian 2-group meet the three thresholds.
The third word of a counted triple is determined by the first two. -/
namespace OMA.S_mo_484868

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance wordFintype : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := wordFintype n
    inferInstanceAs (Fintype (Bool × Word n))

def value : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n+1, x => 2 * value n x.2 + x.1.toNat

def sumValue : (n : ℕ) → Word n → Word n → ℕ
  | 0, _, _ => 0
  | n+1, x, y => 2 * sumValue n x.2 y.2 + (xor x.1 y.1).toNat

def count (n A B C : ℕ) : ℕ :=
  ∑ x : Word n, ∑ y : Word n,
    if A ≤ value n x ∧ B ≤ value n y ∧ C ≤ sumValue n x y then 1 else 0

/-- Eight entries, indexed by the three pending borrows. -/
abbrev Table := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))

def pair {α} (f : Bool → α) : α × α := (f false, f true)
def pick {α} (p : α × α) (b : Bool) : α := if b then p.2 else p.1
def tab (f : Bool → Bool → Bool → ℕ) : Table := pair fun i => pair fun j => pair (f i j)
def get (T : Table) (i j k : Bool) : ℕ := pick (pick (pick T i) j) k

def borrow (a : ℕ) (k b : Bool) : Bool := decide (b.toNat < a % 2 + k.toNat)

/-- A bottom-up digit computation, with four transitions per entry per bit. -/
def digits : ℕ → ℕ → ℕ → ℕ → Table
  | 0, A, B, C => tab fun i j k =>
    if A+i.toNat = 0 ∧ B+j.toNat = 0 ∧ C+k.toNat = 0 then 1 else 0
  | n+1, A, B, C =>
    let prev := digits n (A/2) (B/2) (C/2)
    tab fun i j k => ∑ b : Bool, ∑ d : Bool,
      get prev (borrow A i b) (borrow B j d) (borrow C k (xor b d))

theorem main : ∀ n s t : ℕ, 1 ≤ s → s ≤ 2^(n-1) → 2^(n-1) < t → t ≤ 2^n-1 →
    count n (2^n-s) (2^n-s) (2^n-t) =
      get (digits n (2^n-s) (2^n-s) (2^n-t)) false false false := by sorry

end OMA.S_mo_484868

