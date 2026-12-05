import OMAStatements.S_oeis_a115801

/-!
The merged proof uses a carry-state bisimulation. Here one rejecting state per
machine handles every mismatched bit.

Reading a binary input from the least significant end leaves two carries: one
for ordinary multiplication and one for polynomial multiplication over GF(2).
It suffices
to check the two machines agree when the input ends and stay related on both bits.
-/

namespace Carryless
open OMA.S_oeis_a115801

private abbrev State := Option (ℕ × ℕ)

private def accepts (a b k : ℕ) : State → Prop
  | none => False
  | some (u,v) => a*k + u = clmul b k ^^^ v

private def advance (a b : ℕ) (bit : Fin 2) : State → State
  | none => none
  | some (u,v) =>
    let x := u + a*bit
    let y := v ^^^ (if bit.val = 1 then b else 0)
    if x % 2 = y % 2 then some (x/2, y/2) else none

private theorem split (a b x y : ℕ) :
    (2*a+x = (2*b) ^^^ y) ↔ x%2 = y%2 ∧ a+x/2 = b ^^^ (y/2) := by
  have hd := @Nat.xor_div_two_pow (2*b) y 1
  have hm := @Nat.xor_mod_two_pow (2*b) y 1
  have bits := Nat.div_add_mod ((2*b) ^^^ y) 2
  simp only [Nat.pow_one] at hd hm
  rw [hd, hm] at bits
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, Nat.zero_xor] at bits
  omega

private theorem read_bit (a b k : ℕ) (hk : k ≠ 0) (s : State) :
    accepts a b k s ↔ accepts a b (k/2) (advance a b ⟨k%2, by omega⟩ s) := by
  rcases s with _ | ⟨u,v⟩
  · rfl
  · have h : a*k+u = 2*(a*(k/2)) + (u+a*(k%2)) := by
      calc
        _ = a*(2*(k/2)+k%2)+u := by rw [Nat.div_add_mod]
        _ = _ := by ring
    simp only [accepts, advance, clmul.eq_1 b k, dif_neg hk, h]
    rw [Nat.xor_comm (if k%2=1 then b else 0), Nat.xor_assoc, Nat.xor_comm _ v, split]
    split_ifs <;> simp_all

private def finish : State → Bool
  | none => false
  | some (u,v) => u == v

private theorem at_zero (a b : ℕ) (s : State) : accepts a b 0 s ↔ finish s = true := by
  rcases s with _ | ⟨u,v⟩ <;> simp [accepts, finish, clmul.eq_1 b 0]

-- All pairs reachable from two zero carries, including the rejecting states.
private def reachable : List (State × State) := [
  (some (0,0), some (0,0)), (some (4,12), some (7,9)),
  (some (2,6), some (3,4)), (some (6,10), some (11,13)),
  (some (1,3), none), (some (5,15), none),
  (some (3,5), some (5,6)), (some (7,9), some (13,15)),
  (some (0,1), none), (some (5,13), none),
  (some (2,7), none), (some (7,11), none),
  (some (1,2), none), (some (6,14), none),
  (some (3,4), some (6,7)), (some (8,8), some (14,14)),
  (none, none), (some (2,6), none),
  (some (7,10), none), (some (3,5), none),
  (some (8,9), none), (some (3,7), none),
  (some (4,4), some (7,7)), (some (6,15), none),
  (some (2,2), some (3,3)), (some (6,14), some (11,10)),
  (some (1,1), some (1,1)), (some (5,13), some (9,8)),
  (some (5,12), some (8,9))]

private theorem closed : ∀ s ∈ reachable, ∀ bit : Fin 2,
    (advance 9 25 bit s.1, advance 15 19 bit s.2) ∈ reachable := by decide

private theorem agree : ∀ s ∈ reachable, finish s.1 = finish s.2 := by decide

private theorem equivalent (k : ℕ) : ∀ s ∈ reachable, accepts 9 25 k s.1 ↔ accepts 15 19 k s.2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    by_cases hk : k = 0
    · subst k
      rw [at_zero, at_zero, agree s hs]
    · rw [read_bit _ _ _ hk, read_bit 15 19 _ hk]
      exact ih (k/2) (by omega) _ (closed s hs _)

end Carryless

open Carryless in
theorem OMA.solution : type_of% @OMA.S_oeis_a115801.main := by
  intro k
  simpa [accepts] using equivalent k (some (0,0), some (0,0)) (by decide)
