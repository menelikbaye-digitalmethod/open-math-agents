import Mathlib

/-!
# A298468: Solution (aa(n)) of the system of 3 complementary equations in Comments

Source: https://oeis.org/A298468
Author of the entry: Clark Kimberling.

Definition (from the entry): "Define sequences aa(n), bb(n), cc(n) recursively, starting with
aa(0) = 1, bb(0) = 2, cc(0) = 3:
aa(n) = least new;
bb(n) = aa(n) + cc(n-1);
cc(n) = least new;
where 'least new k' means the least positive integer not yet placed."

Conjecture (from the entry, N. J. A. Sloane, Nov 05 2019): "For t >= 1, aa(2t) = 5t+1(+1 if
binary expansion of t ends in an odd number of 0's), and for t >= 0, aa(2t+1) = 5t+4."

Formalization notes.
* Offset 0. `step n` is the state after stage n: the triple (aa(n), bb(n), cc(n)) and the
  finite set of all numbers placed so far. At stage n + 1 the numbers are placed in the order
  aa, bb, cc: aa(n+1) is the least positive integer not in the set, bb(n+1) = aa(n+1) + cc(n),
  and cc(n+1) is the least positive integer not yet placed once aa(n+1), bb(n+1) are placed.
* `leastNew S` is the least positive integer not in `S` (`Nat.find`).
* For t >= 1 the number of trailing zeros of the binary expansion of t is the 2-adic
  valuation `padicValNat 2 t`.
-/

namespace OMA.S_oeis_a298468

/-- The least positive integer not in `S`. -/
def leastNew (S : Finset ℕ) : ℕ :=
  Nat.find (p := fun x => 0 < x ∧ x ∉ S)
    ⟨S.sup id + 1, Nat.succ_pos _, fun h => absurd (Finset.le_sup (f := id) h) (Nat.not_succ_le_self _)⟩

/-- State after stage `n`: `((aa n, bb n, cc n), set of numbers placed so far)`. -/
def step : ℕ → (ℕ × ℕ × ℕ) × Finset ℕ
  | 0 => ((1, 2, 3), {1, 2, 3})
  | n + 1 =>
    let S := (step n).2
    let a := leastNew S
    let b := a + (step n).1.2.2
    let S' := insert b (insert a S)
    let c := leastNew S'
    ((a, b, c), insert c S')

/-- A298468: aa(n). -/
def aa (n : ℕ) : ℕ := (step n).1.1

theorem main :
    (∀ t : ℕ, 1 ≤ t →
      aa (2 * t) = 5 * t + 1 + (if padicValNat 2 t % 2 = 1 then 1 else 0)) ∧
    (∀ t : ℕ, aa (2 * t + 1) = 5 * t + 4) := by
  sorry

end OMA.S_oeis_a298468
