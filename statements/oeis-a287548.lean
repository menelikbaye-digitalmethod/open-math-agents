import Mathlib

/-! # Roger Ford’s noncrossing arch triangle, OEIS A287548

The upper arches form a noncrossing perfect matching. After rotating the circle,
the first `r` nested lower arches occupy the first `2*r` endpoints. A configuration
reaches column `r+1` precisely when adding those lower arches has formed no loop.
The upper matching on these endpoints is a Dyck prefix. Each unmatched opening
can close later, and the number of valid completions depends only on the height.

Ford proposed the initial columns in 2017. Hunter Hogan proposed the fifth and
sixth columns in October 2026. Source: https://oeis.org/A287548
-/

namespace OMA.S_oeis_a287548

/-- Number of suffixes of length `steps` that close `height` outstanding arches
without ever closing an arch when the stack is empty. -/
def finishes : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | l+1, 0 => finishes l 1
  | l+1, h+1 => finishes l h + finishes l (h+2)

/-- Start with singleton components and add the matching edges. Joining two
vertices already in one component is exactly the elimination of a closed loop. -/
def forest (component : Nat → Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a,b)::edges =>
    if component a = component b then false
    else forest (fun v => if component v = component b then component a else component v) edges

/-- Across the seam the first `r` bottom arches are nested, with endpoints
`r-1-i` and `r+i`. The upper arch matching is encoded by a Dyck word. -/
def bottom (r : Nat) := (List.range r).map fun i => (r-1-i, r+i)

/-- Enumerate the possible prefixes in the ordinary left-to-right order on
the circle cut immediately before the bottom arches. The stack stores the
positions of the opening steps. Each surviving prefix contributes its height. -/
def heights (r : Nat) : Nat → Nat → List Nat → List (Nat × Nat) → List Nat
  | 0, _, stack, top =>
    if forest id (top ++ bottom r) then [stack.length] else []
  | l+1, i, stack, top =>
    heights r l (i+1) (i::stack) top ++
      match stack with
      | [] => []
      | j::rest => heights r l (i+1) rest ((j,i)::top)

/-- Each bin counts the surviving prefixes with a given number of unclosed arches. -/
def profile (r : Nat) : List Nat :=
  let hs := heights r (2*r) 0 [] []
  (List.range (2*r+1)).map fun h => hs.count h

def countCompletions (steps : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | h, a::as => a * finishes steps h + countCompletions steps (h+1) as

/-- Column `r+1` after advancing through `r` of the lower arches. The
remaining `2*(n-r)` upper endpoints may complete any surviving prefix. -/
def entry (n r : Nat) := countCompletions (2*(n-r)) 0 (profile r)

theorem main : (∀ m : Nat, 0 < m → entry (m+4) 4 + catalan (m+3) + 3*catalan (m+2) + 3*catalan m = catalan (m+4)) ∧
    (∀ m : Nat, 0 < m → entry (m+5) 5 + catalan (m+4) + 4*catalan (m+3) + 5*catalan (m+1) + 5*catalan m = catalan (m+5) + catalan (m+2)) := by
  sorry

end OMA.S_oeis_a287548
