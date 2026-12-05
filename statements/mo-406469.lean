import Mathlib

/-!
# Longest lines of marbles on a self-avoiding walk

Source: https://mathoverflow.net/questions/406469
Credit: @romechenko

The first marble is placed after N steps. All affine lines are allowed.
The recurrence computes the total weight and the weighted longest-line
count. Their quotient is the requested average. Unit weights give
uniform completed walks. The other weights choose a uniformly random
unvisited neighbor at each step and condition on completing N*K steps.
-/

namespace OMA.S_mo_406469

open scoped BigOperators

abbrev Point := ℤ × ℤ

def displacement (j : Fin 4) : Point :=
  if j = 0 then (1, 0) else if j = 1 then (-1, 0)
  else if j = 2 then (0, 1) else (0, -1)

def options (p : Point) (visited : Finset Point) : Finset Point :=
  (Finset.univ.image fun j : Fin 4 => p + displacement j) \ visited

def position {n : ℕ} (w : Fin n → Fin 4) (t : ℕ) : Point :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < t), displacement (w j)

def seen {n : ℕ} (w : Fin n → Fin 4) (t : ℕ) : Finset Point :=
  (Finset.range (t + 1)).image (position w)

def marbleSet {n : ℕ} (w : Fin n → Fin 4) (N K : ℕ) : Finset Point :=
  (Finset.range K).image fun j => position w ((j + 1) * N)

def OnLine (a b x : Point) : Prop :=
  (b.1 - a.1) * (x.2 - a.2) = (b.2 - a.2) * (x.1 - a.1)

noncomputable def longestLine (marbles : Finset Point) : ℕ := by
  classical
  exact if marbles.card ≤ 1 then marbles.card
    else ((marbles.product marbles).filter fun ab => ab.1 ≠ ab.2).sup
      fun ab => (marbles.filter (OnLine ab.1 ab.2)).card

def stepWeight (kinetic : Bool) (next : Finset Point) : ℚ :=
  if kinetic then (next.card : ℚ)⁻¹ else 1

noncomputable def totals (N : ℕ) (kinetic : Bool) :
    ℕ → ℕ → Point → Finset Point → Finset Point → ℚ × ℚ
  | 0, _, _, _, marbles => (1, longestLine marbles)
  | r + 1, t, p, visited, marbles =>
      let next := options p visited
      ∑ v ∈ next,
        let newMarbles := if N ∣ t + 1 then insert v marbles else marbles
        let sub := totals N kinetic r (t + 1) v (insert v visited) newMarbles
        let q := stepWeight kinetic next
        (q * sub.1, q * sub.2)

noncomputable def completedWalks (n : ℕ) : Finset (Fin n → Fin 4) := by
  classical
  exact Finset.univ.filter fun w =>
    Function.Injective fun t : Fin (n + 1) => position w t.val

def walkWeight {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) : ℚ :=
  ∏ t ∈ Finset.range n, stepWeight kinetic (options (position w t) (seen w t))

theorem main :
    ∀ N K : ℕ, 0 < N → 0 < K → ∀ kinetic : Bool,
      let n := N * K
      let W := completedWalks n
      let a := totals N kinetic n 0 (0, 0) {(0, 0)} ∅
      0 < a.1 ∧
      a.1 = (∑ w ∈ W, walkWeight kinetic w) ∧
      a.2 = ∑ w ∈ W, walkWeight kinetic w * (longestLine (marbleSet w N K) : ℚ) := by
  sorry

end OMA.S_mo_406469
