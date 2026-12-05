import Mathlib

/-!
# Sequential prize searching

Source: https://mathoverflow.net/questions/334560

The search stops upon the first success and may try at most n rooms. The
objective is to maximize the probability of success minus the expected cost.
The theorem states that sorting the rooms by the priority below and applying
the take-or-skip recurrence gives the utility of an optimal legal plan.

Formalization notes:
* Each room has a success probability in [0,1] and a nonnegative search cost.
  The list of rooms records one occurrence per room, even if two rooms have
  identical data. `Subperm` allows any order with no room occurrence reused.
* `utility` is the conditional recurrence for the expected net reward in the
  question. Trying a room contributes p minus c and reaches the rest of the
  plan with probability 1 minus p. Stopping immediately has utility zero.
* Sorting by p/(p+c) has the same order as sorting by p/c for positive costs,
  and also handles free searches. A room with p = c = 0 has no effect.
* `best` is the dynamic programming recurrence on a suffix and a remaining
  budget. At each room it compares skipping the room with searching it.
-/

namespace OMA.S_mo_334560

structure Room where
  p : ℝ
  c : ℝ
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  c_nonneg : 0 ≤ c

noncomputable def priority (room : Room) : ℝ := room.p / (room.p + room.c)

noncomputable def ordered (rooms : List Room) : List Room :=
  rooms.mergeSort (fun x y => decide (priority y ≤ priority x))

noncomputable def utility : List Room → ℝ
  | [] => 0
  | room :: next => room.p - room.c + (1 - room.p) * utility next

noncomputable def best : List Room → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 0
  | room :: next, k + 1 =>
      max (best next (k + 1)) (room.p - room.c + (1 - room.p) * best next k)

theorem main : ∀ (rooms : List Room) (n : ℕ),
    ∃ plan : List Room, plan.Subperm rooms ∧ plan.length ≤ n ∧
      utility plan = best (ordered rooms) n ∧
      ∀ other : List Room, other.Subperm rooms → other.length ≤ n →
        utility other ≤ utility plan := by
  sorry

end OMA.S_mo_334560
