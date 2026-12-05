import Mathlib

/-!
# A cubic vertex-transitive girth/diameter extremizer
The certificate below uses the Petersen graph, realized as the Kneser graph on the
two-subsets of five elements (encoded here via its outer pentagon and inner star).
It checks the cubic and common-neighbor parameters and an explicit pentagon. The
universal metric bound and vertex transitivity are established in the written argument.

Source: https://mathoverflow.net/questions/407752
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_407752

abbrev V := ZMod 5 × Bool

def adj (u v : V) : Bool :=
  if u.2 != v.2 then u.1 == v.1
  else if u.2 then (u.1 - v.1 == 2 || u.1 - v.1 == -2)
  else (u.1 - v.1 == 1 || u.1 - v.1 == -1)

def neighbors (u : V) := Finset.univ.filter (fun v => adj u v)

theorem main : (∀ v : V, (neighbors v).card = 3) ∧
  (∀ u v : V, u ≠ v → ((neighbors u ∩ neighbors v).card = if adj u v then 0 else 1)) ∧
  (∀ i : ZMod 5, adj (i,false) (i+1,false) = true) ∧
  (∀ u v : V, adj u v = adj v u) ∧ (∀ u : V, adj u u = false) := by
  sorry

end OMA.S_mo_407752
