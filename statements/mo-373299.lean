import Mathlib

/-!
# Infection on a complete graph

Source: https://mathoverflow.net/questions/373299
Credit: @zarnab222-dev

On the complete graph with 2n vertices and one infected vertex, at each time step a perfect matching is
chosen (no pair may be used twice) and every vertex matched to an infected vertex becomes infected. The source
asks: if we choose the matchings so that it takes the maximum amount of time for the whole graph to be
infected, how long can we wait? This file answers the question in the case 2n = 6: the maximum is 3 steps.
Precisely: any three perfect matchings of K_6 with no common pair infect every vertex, and there are perfect
matchings for which the infection is not complete after two steps but complete after three.
Conventions: vertices are Fin 6 and the initially infected vertex is 0 (all vertices are alike); a perfect
matching is a fixed-point-free involution m (vertex v is paired with m v); two matchings share a pair exactly
when m v = m' v for some v; after a step with matching m, vertex v is infected iff v or m v was infected.
-/

namespace OMA.S_mo_373299

/-- `m` is a perfect matching of the six vertices: a fixed-point-free involution. -/
def IsPM (m : Fin 6 → Fin 6) : Prop := ∀ v, m (m v) = v ∧ m v ≠ v

/-- One infection step with the matching `m`, starting from the infected set `S`. -/
def step (m : Fin 6 → Fin 6) (S : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter (fun v => v ∈ S ∨ m v ∈ S)

theorem main :
    (∀ m1 m2 m3 : Fin 6 → Fin 6, IsPM m1 → IsPM m2 → IsPM m3 →
      (∀ v, m1 v ≠ m2 v) → (∀ v, m1 v ≠ m3 v) → (∀ v, m2 v ≠ m3 v) →
      step m3 (step m2 (step m1 {0})) = Finset.univ) ∧
    (∃ m1 m2 m3 : Fin 6 → Fin 6, IsPM m1 ∧ IsPM m2 ∧ IsPM m3 ∧
      (∀ v, m1 v ≠ m2 v) ∧ (∀ v, m1 v ≠ m3 v) ∧ (∀ v, m2 v ≠ m3 v) ∧
      step m2 (step m1 {0}) ≠ Finset.univ ∧ step m3 (step m2 (step m1 {0})) = Finset.univ) := by
  sorry

end OMA.S_mo_373299
