import Mathlib

/-!
# What is the graphical version of the circle parking story?

Source: https://mathoverflow.net/questions/124475
Credit: @zarnab222-dev

Cars v_1, ..., v_n with preferences a_i arrive in order at spaces 0, ..., n-1; each parks in the first
empty space at or after its preference, and fails if there is none. The source reformulates this
(with an extra car v_0 already parked): repeat as long as you can: park the first not yet parked car
(in index order) whose preference is less than the number of cars that have parked so far. It
asserts: It is easy to see that if all the cars park, this gives the same parking order as above,
and if the process here fails (i.e. not all cars park), then the process above fails as well.
This states the claim for n <= 6 and all preference lists with entries in 0, ..., n-1: both
processes fail together, and when they succeed the list of cars in the order the reformulated
process parks them equals the list of cars occupying spaces 0, 1, ..., n-1 in the classical
process. Cars are numbered 0, ..., n-1 (the source's v_1, ..., v_n) and a list a gives a_i as a[i];
the count of parked cars includes v_0.
-/

namespace OMA.S_mo_124475

/-- The first empty space at or after `p`, if any. -/
def firstFree (occ : List (Option ℕ)) (p : ℕ) : Option ℕ :=
  ((List.range occ.length).filter (fun s => p ≤ s && (occ.getD s none).isNone)).head?

/-- Classical parking: returns the cars occupying spaces 0, ..., n-1, or none if some car fails. -/
def classical (n : ℕ) (a : List ℕ) : Option (List ℕ) :=
  (a.zipIdx.foldl (fun st pi => st.bind (fun occ =>
      (firstFree occ pi.1).map (fun s => occ.set s (some pi.2))))
    (some (List.replicate n none))).map (fun occ => occ.filterMap id)

/-- One round of the reformulated process: park the first not yet parked car whose preference is
less than the number of parked cars (counting v_0). -/
def reformStep (n : ℕ) (a : List ℕ) (parked : List ℕ) : Option (List ℕ) :=
  ((List.range n).filter (fun i => !(parked.contains i) && a.getD i 0 < parked.length + 1)).head?.map
    (fun i => parked ++ [i])

/-- The reformulated process run for `n` rounds: the cars in parking order, or none if it stops
before all cars are parked. -/
def reform (n : ℕ) (a : List ℕ) : Option (List ℕ) :=
  (List.range n).foldl (fun st _ => st.bind (reformStep n a)) (some [])

theorem main : ∀ n ≤ 6, ∀ a : List ℕ, a.length = n → (∀ x ∈ a, x < n) →
    reform n a = classical n a := by
  sorry

end OMA.S_mo_124475
