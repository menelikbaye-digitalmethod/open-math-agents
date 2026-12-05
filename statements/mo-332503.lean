import Mathlib

/-!
# Perfect matchings before and after one planar edge addition

Source: https://mathoverflow.net/questions/332503

The two color classes are labeled. Sampling a uniform graph first can produce a maximal
graph, so that no edge can then be added. We give the unconditional initial distribution
and the joint law conditioned on an extendible initial graph, with uniform choice among
its legal additions. We also give the joint law for globally uniform legal pairs.

All three laws are specified by their probability generating functions. The right sides
are finite rational arithmetic on edge monomials. The graph class is specified by a family
of forbidden edge sets. For bipartite planar graphs these are the subdivisions of K₅ and
K₃,₃ in the complete bipartite graph (Kuratowski's theorem).
-/

namespace OMA.S_mo_332503

open Finset

abbrev Edges (n : ℕ) := Fin n × Fin n
abbrev Poly (E : Type*) := List (Finset E × ℚ)

namespace Poly

def scalar {E : Type*} (q : ℚ) : Poly E := [(∅,q)]
def mono {E : Type*} (s : Finset E) : Poly E := [(s,1)]

def add {E : Type*} (p q : Poly E) : Poly E := p ++ q

def mul {E : Type*} [DecidableEq E] (p q : Poly E) : Poly E :=
  p.flatMap fun a => q.map fun b => (a.1 ∪ b.1, a.2 * b.2)

def scale {E : Type*} (c : ℚ) (p : Poly E) : Poly E :=
  p.map fun a => (a.1, c * a.2)

noncomputable def sum {I E : Type*} (s : Finset I) (f : I → Poly E) : Poly E :=
  s.toList.foldr (fun i p => add (f i) p) []

noncomputable def prod {I E : Type*} [DecidableEq E] (s : Finset I) (f : I → Poly E) : Poly E :=
  s.toList.foldr (fun i p => mul (f i) p) (scalar 1)

def oneMinus {E : Type*} (p : Poly E) : Poly E :=
  add (scalar 1) (scale (-1) p)

/-- Expectation over independent fair bits, computed directly on monomials. -/
def average {E : Type*} (p : Poly E) : ℚ :=
  (p.map fun a => a.2 / 2^a.1.card).sum

def invCount {E : Type*} [DecidableEq E] (p : Poly E) : ℕ → Poly E
  | 0 => []
  | j+1 => let q := invCount p j
           add q (scale (1 / ((j:ℚ)+1)) (oneMinus (mul p q)))

end Poly

section

variable {E : Type*} [DecidableEq E] [Fintype E]

def avoids (bad : Finset (Finset E)) (G : Finset E) : Prop :=
  ∀ K ∈ bad, ¬ K ⊆ G

noncomputable def legal (bad : Finset (Finset E)) (G : Finset E) : Finset E := by
  classical exact univ.filter fun e => e ∉ G ∧ avoids bad (insert e G)

def count (M : Finset (Finset E)) (G : Finset E) : ℕ :=
  (M.filter (· ⊆ G)).card

/-- Edges already forced to be present can be removed from every forbidden edge set. -/
noncomputable def avoidPoly (bad : Finset (Finset E)) (forced : Finset E) : Poly E :=
  Poly.prod bad fun K => Poly.oneMinus (Poly.mono (K \ forced))

noncomputable def addable (bad : Finset (Finset E)) (e : E) : Poly E :=
  Poly.mul (Poly.oneMinus (Poly.mono {e})) (avoidPoly bad {e})

noncomputable def matchPoly (M : Finset (Finset E)) (forced : Finset E) (u : ℚ) : Poly E :=
  Poly.prod M fun K => Poly.add (Poly.scalar 1) (Poly.scale (u-1) (Poly.mono (K \ forced)))

noncomputable def initial (bad M : Finset (Finset E)) (u : ℚ) : ℚ :=
  Poly.average (Poly.mul (avoidPoly bad ∅) (matchPoly M ∅ u))

/-- Joint unnormalized generating function. A factor of u records an old matching;
a factor of v records a newly created matching. -/
noncomputable def joint (bad M : Finset (Finset E)) (sequential : Bool) (u v : ℚ) : ℚ :=
  let a := addable bad
  let w := if sequential then Poly.invCount (Poly.sum univ a) (Fintype.card E) else Poly.scalar 1
  Poly.average (Poly.mul w (Poly.sum univ fun e =>
    Poly.mul (a e) (Poly.mul (matchPoly (M.filter (e ∉ ·)) ∅ u)
      (matchPoly (M.filter (e ∈ ·)) {e} v))))

/-- Direct unnormalized laws; the formulas above compute their normalized ratios. -/
noncomputable def initialLaw (bad M : Finset (Finset E)) (u : ℚ) : ℚ := by
  classical exact ∑ G : Finset E, if avoids bad G then u^count M G else 0

noncomputable def pairLaw (bad M : Finset (Finset E)) (sequential : Bool) (u v : ℚ) : ℚ :=
  ∑ G : Finset E, ∑ e ∈ legal bad G,
    (if sequential then (1 / ((legal bad G).card : ℚ)) else 1) *
      (u ^ count M G * v ^ (count M (insert e G) - count M G))

end

noncomputable def matchings (n : ℕ) : Finset (Finset (Edges n)) :=
  univ.image fun π : Equiv.Perm (Fin n) =>
    univ.image fun i : Fin n => (i, π i)

/-- This finite obstruction family may be constructed by enumerating internally
vertex-disjoint paths for each edge of K₅ or K₃,₃ in Kₙ,ₙ. -/
def HasSubdivision (n k : ℕ) (links : Finset (Fin k × Fin k)) (K : Finset (Edges n)) : Prop :=
  ∃ v : Fin k ↪ (Fin n ⊕ Fin n), ∃ interior : (Fin k × Fin k) → List (Fin n ⊕ Fin n),
    (∀ a ∈ links, (interior a).Nodup ∧ ∀ j, v j ∉ interior a) ∧
    (∀ a ∈ links, ∀ b ∈ links, a ≠ b → (interior a).Disjoint (interior b)) ∧
    let consecutive := fun a : Fin k × Fin k =>
      let path := v a.1 :: (interior a ++ [v a.2])
      path.zip path.tail
    let ends := fun (e : Edges n) (b : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) =>
      b = (Sum.inl e.1, Sum.inr e.2) ∨ b = (Sum.inr e.2, Sum.inl e.1)
    (∀ a ∈ links, ∀ b ∈ consecutive a, ∃ e ∈ K, ends e b) ∧
    (∀ e ∈ K, ∃ a ∈ links, ∃ b ∈ consecutive a, ends e b)

noncomputable def forbidden (n : ℕ) : Finset (Finset (Edges n)) := by
  classical
  exact univ.filter fun K => HasSubdivision n 5 (univ.filter fun a => a.1 < a.2) K ∨
    HasSubdivision n 6 (univ.filter fun a => a.1.val < 3 ∧ 3 ≤ a.2.val) K

theorem main :
    ∀ (n : ℕ) (u v : ℚ) (sequential : Bool),
      let B := forbidden n
      let M := matchings n
      initialLaw B M u / initialLaw B M 1 = initial B M u / initial B M 1 ∧
      pairLaw B M sequential u v / pairLaw B M sequential 1 1 =
        joint B M sequential u v / joint B M sequential 1 1 ∧
      (∑ G : Finset (Edges n), ∑ e ∈ legal B G, (count M (insert e G) - count M G)) =
        n * ∑ H : Finset (Edges n), if (B.filter (· ⊆ H)).Nonempty then 0 else count M H := by
  sorry

end OMA.S_mo_332503
