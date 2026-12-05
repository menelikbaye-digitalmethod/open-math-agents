import Mathlib

/-!
# Torsion in complexes built by successive cones

Source: https://mathoverflow.net/questions/84395
Credit: @futurum-dev

Start with one vertex and repeatedly attach the cone of a subcomplex at a new vertex,
without identifying any simplices. Must the integral homology be torsion-free?
`main` states the negative answer in terms of integral simplicial cycles and boundaries.

Faces use increasing vertex order for their orientation. At step i the family L i
generates the attaching subcomplex inside the previous stage by taking subfaces.
Every choice of subcomplex occurs by taking its own faces as generators.
-/

namespace OMA.S_mo_84395

abbrev Face := Finset ℕ
abbrev Complex := Finset Face

def stage (L : ℕ → Complex) : ℕ → Complex
  | 0 => {∅, {0}}
  | n + 1 =>
    let K := stage L n
    let S := insert ∅ (K.filter fun s => 0 < ((L (n+1)).filter (fun t => s ⊆ t)).card)
    K ∪ S.image (fun s => insert (n+1) s)

def incidence (s t : Face) : ℤ :=
  if s ⊆ t ∧ t.card = s.card + 1 then
    ∑ v ∈ t \ s, (-1 : ℤ) ^ (t.filter (· < v)).card
  else 0

def boundary (K : Complex) (c : Face → ℤ) (s : Face) : ℤ :=
  (∑ t ∈ K.filter (fun t => incidence s t = 1), c t) -
    ∑ t ∈ K.filter (fun t => incidence s t = -1), c t

/-- Coefficients of a degree d chain matter only on the (d+1)-vertex faces.
In degree zero the ordinary chain differential out of the vertices is zero. -/
def TorsionFreeHomology (K : Complex) : Prop :=
  ∀ (d : ℕ) (z : Face → ℤ),
    (d = 0 ∨ ∀ s ∈ K, s.card = d → boundary K z s = 0) →
    ∀ (m : ℕ), 0 < m →
      (∃ c : Face → ℤ, ∀ s ∈ K, s.card = d+1 → boundary K c s = m * z s) →
      ∃ b : Face → ℤ, ∀ s ∈ K, s.card = d+1 → boundary K b s = z s

theorem main : ¬ ∀ (L : ℕ → Complex) (n : ℕ), TorsionFreeHomology (stage L n) := by
  sorry

end OMA.S_mo_84395
