import Mathlib

/-!
A022553 counts binary Lyndon words with n false letters and n true letters.
A Lyndon word is taken to be a nonempty word strictly lexicographically smaller than
each nonempty proper suffix, with false ordered below true.
The OEIS offset is zero and its formula specifies a(0) = 1; for positive n it gives
2 * n * a(n) = sum over d dividing n of mu(n/d) * binom(2*d,d).
The sum is stated in rationals so the signed Möbius values are represented exactly.
The exact integer formula was checked against all 29 published terms for n = 0..28.
Source: https://oeis.org/A022553
-/

namespace OMA.S_oeis_a022553

def lexLess : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | _ :: xs, _ :: ys => lexLess xs ys

def isLyndonWord (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ i : Fin w.length, 0 < i.val → lexLess w (w.drop i.val)

noncomputable def a022553WordCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin (2 * n) → Bool =>
    (((List.ofFn w).filter (fun b => b)).length = n) ∧
      isLyndonWord (List.ofFn w))).card

noncomputable def a022553 (n : ℕ) : ℕ :=
  if n = 0 then 1 else a022553WordCount n

def a022553MobiusSum (n : ℕ) : ℚ :=
  Finset.sum (Nat.divisors n) (fun d =>
    ((ArithmeticFunction.moebius (n / d) : ℤ) : ℚ) *
      ((Nat.choose (2 * d) d : ℕ) : ℚ))

theorem main :
    a022553 0 = 1 ∧
      ∀ n : ℕ, 0 < n →
        ((2 * n : ℕ) : ℚ) * (a022553 n : ℚ) = a022553MobiusSum n := by
  sorry

end OMA.S_oeis_a022553
