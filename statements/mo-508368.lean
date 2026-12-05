import Mathlib

/-!
Counting endofunctions of an n-element set whose k-th iterate has a singleton image.
The formula sums over depth assignments with exactly one root. For each vertex it
counts the choices of a parent at the previous depth, with the root fixed.
Source: https://mathoverflow.net/questions/508368
-/

open Function
open scoped BigOperators

namespace OMA.S_mo_508368

def depthProfiles (n k : ℕ) : Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter (fun d => (Finset.univ.filter (fun x => d x = 0)).card = 1)

def parents {n k : ℕ} (d : Fin n → Fin (k + 1)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => if d x = 0 then y = x else (d y : ℕ) + 1 = d x)

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k < n →
      Nat.card {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1} =
        ∑ d ∈ depthProfiles n k, ∏ x : Fin n, (parents d x).card := by sorry

end OMA.S_mo_508368
