import Mathlib

/-!
# OEIS A387731: a Yellowstone-like permutation variant

Source: https://oeis.org/A387731

Credit: @max-otc

Claim: the sequence a (offset 1) is a permutation of the positive integers, i.e. a is injective on n ≥ 1, takes only positive values, and every positive integer occurs.
Conventions: a(1)=1, a(2)=2, a(3)=3. For n ≥ 4, a(n) is the greatest unused k < a(n-1) with gcd(k,a(n-1))=1 and gcd(k,a(n-2))>1 (k ≥ 1). If there is none, a(n) is the smallest such unused k > a(n-1) (sInf of that set).
The history is stored as a list with the latest term at the head.
-/

namespace OMA.S_oeis_a387731

/-- Admissibility of a candidate k given the history l (latest first), last term p and the one before it q. -/
def ok (l : List ℕ) (p q k : ℕ) : Prop :=
  0 < k ∧ k ∉ l ∧ Nat.gcd k p = 1 ∧ 1 < Nat.gcd k q

open Classical in
/-- Next term given the history (latest term first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  match l with
  | p :: q :: _ =>
    if h : ((Finset.range p).filter (fun k => ok l p q k)).Nonempty then
      ((Finset.range p).filter (fun k => ok l p q k)).max' h
    else
      sInf {k | p < k ∧ ok l p q k}
  | _ => 0

/-- History after m steps beyond the initial terms 1,2,3 (latest term first). -/
noncomputable def hist : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | m + 1 => next (hist m) :: hist m

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n ≤ 3 then n else (hist (n - 3)).headD 0

theorem main :
    (∀ n, 0 < n → 0 < a n) ∧
    (∀ n m, 0 < n → 0 < m → a n = a m → n = m) ∧
    (∀ m, 0 < m → ∃ n, 0 < n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a387731
