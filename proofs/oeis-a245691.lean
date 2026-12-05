import OMAStatements.S_oeis_a245691
import Mathlib

/-!
# A245691: the 6-trajectory and the Collatz trajectory have the same first hitting times (claim is true)

Setup. Let collatz(x) = x/2 if x is even and 3x+1 if x is odd (A006370). Let step(x) = (x+1)/2
(the ceiling of x/2) if 3 divides x, and step(x) = 3x otherwise. The A245691 trajectory from n is
T(n,0) = n and T(n,j+1) = step^j(3n).

Statement. For every n > 1 and every k: k is the least j >= 1 with T(n,j) = 6 if and only if k is the
least j with collatz^j(n) = 1.

Proof. Define dec(x) = collatz(x/3) if 3 divides x, and dec(x) = x otherwise.

1. Intertwining: dec(step(x)) = collatz(dec(x)) for every x. This is a case check on the residues of
   x modulo 3 and 2 (done by omega after splitting the ifs).
2. Tracking: for n > 1 and every j, step^j(3n) > 1 and dec(step^j(3n)) = collatz^(j+1)(n).
   - Base j = 0: 3n > 1 and dec(3n) = collatz(n), since 3 divides 3n.
   - Step: if x > 1 then step(x) > 1 (for x > 1 divisible by 3, (x+1)/2 >= 2; otherwise 3x > 1).
     Then dec commutes with the update by step 1, so the induction hypothesis carries over.
3. Hitting 1 under dec: for x > 1, dec(x) = 1 if and only if x = 6. Indeed dec(x) = 1 with x > 1
   forces 3 | x and collatz(x/3) = 1. Since collatz(m) = 1 only for m = 2 (the even case m/2 = 1),
   this means x/3 = 2, so x = 6. Conversely dec(6) = collatz(2) = 1.
4. Combining: for j >= 0, T(n,j+1) = 6 if and only if step^j(3n) = 6, which by steps 2 and 3 holds
   if and only if collatz^(j+1)(n) = 1. The index j = 0 is excluded from both sets, since T(n,0) is
   not counted (j >= 1) and collatz^0(n) = n is not 1 for n > 1. So the two sets of indices are equal,
   and their least elements agree.
-/

namespace OMA.S_oeis_a245691

/-- The Collatz state represented by a trajectory state: dec(x) = collatz(x/3) if 3 | x, else x. -/
def decode (x : ℕ) := if x % 3 = 0 then collatz (x/3) else x

/-- Step 1: one update commutes with decoding, dec(step x) = collatz(dec x). -/
lemma decode_step (x : ℕ) : decode (step x) = collatz (decode x) := by
  unfold step decode collatz
  split_ifs <;> omega

/-- Step 2 (first part): no update from a state above one reaches zero or one. -/
lemma step_large (x : ℕ) (hx : 1 < x) : 1 < step x := by
  unfold step
  split <;> omega

/-- Step 2: for n > 1, every iterate step^j(3n) stays above one, and decoding it gives
collatz^(j+1)(n). Proved by induction on j. -/
lemma track (n j : ℕ) (hn : 1 < n) :
    1 < step^[j] (3*n) ∧ decode (step^[j] (3*n)) = collatz^[j+1] n := by
  induction j with
  | zero => simp [decode]; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply' step, Function.iterate_succ_apply' collatz]
    exact ⟨step_large _ ih.1, (decode_step _).trans (congrArg collatz ih.2)⟩

/-- Step 3: for x > 1, the decoded state equals 1 exactly when x = 6. -/
lemma decode_eq_one_iff (x : ℕ) (hx : 1 < x) : decode x = 1 ↔ x = 6 := by
  unfold decode collatz
  -- Finite case check on x mod 3 and on the parity of x/3.
  split_ifs <;> omega

end OMA.S_oeis_a245691

open OMA.S_oeis_a245691 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245691.main := by
  intro n hn k
  -- Reduce the two IsLeast statements to equality of the index sets.
  suffices he : {j : ℕ | 1 ≤ j ∧ T n j = 6} = {j : ℕ | collatz^[j] n = 1} by rw [he]
  ext j
  cases j with
  | zero =>
    -- Index 0 is not in the first set (needs j >= 1), and collatz^0 n = n > 1 is not 1.
    simp; omega
  | succ j =>
    -- Tracking (step 2): the state after j+1 steps is above one and decodes to collatz^(j+1) n.
    obtain ⟨hl, hd⟩ := track n j hn
    -- Unfold T and rewrite collatz^(j+1) n as the decoded state.
    simp only [Set.mem_ofPred_eq, Nat.succ_le_succ_iff, Nat.zero_le, true_and, T, ← hd]
    -- Step 3: the decoded state is 1 exactly when the state is 6.
    rw [decode_eq_one_iff _ hl]
