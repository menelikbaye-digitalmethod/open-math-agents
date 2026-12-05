import Mathlib
/-! # A195354: records of the prime p when q is maximal
Source: https://oeis.org/A195354
-/
namespace OMA.S_oeis_a195354

def Valid (n q : ℕ) : Prop :=
  Nat.Prime q ∧ Nat.Prime ((n-q)/2) ∧ n = 2*((n-q)/2)+q

instance (n q : ℕ) : Decidable (Valid n q) := by
  unfold Valid
  infer_instance

/-- Search downwards from k; `none` means that no representation was found. -/
def search (n : ℕ) : ℕ → Option ℕ
  | 0 => if Valid n 0 then some 0 else none
  | k+1 => if Valid n (k+1) then some (k+1) else search n k

def selected (n : ℕ) : Option ℕ :=
  if 5 < n ∧ n % 2 = 1 then (search n n).map (fun q => (n-q)/2) else none

/-- Running maximum and chronologically ordered list of (index, record value).
The initial maximum 0 is only a comparison threshold, not a representation. -/
def run : ℕ → ℕ × List (ℕ × ℕ)
  | 0 => (0, [])
  | k+1 =>
    let (b, out) := run k
    match selected (k+1) with
    | none => (b, out)
    | some p => if b < p then (p, out ++ [(k+1,p)]) else (b, out)

def Best (n p : ℕ) : Prop :=
  5 < n ∧ n % 2 = 1 ∧ Nat.Prime p ∧
    ∃ q, Nat.Prime q ∧ n = 2*p+q ∧
      ∀ r s, Nat.Prime r → Nat.Prime s → n = 2*r+s → s ≤ q

theorem main :
    (∀ n p, selected n = some p ↔ Best n p) ∧
    ∀ N n p, (n,p) ∈ (run N).2 ↔
      n ≤ N ∧ Best n p ∧ ∀ m r, m < n → Best m r → r < p := by sorry
end OMA.S_oeis_a195354
