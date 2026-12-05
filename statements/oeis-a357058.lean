import Mathlib

/-!
# A357058: regions of equally spaced internal squares

Source: https://oeis.org/A357058 (Scott R. Shannon, September 2022).
Formalization: 7fff-zip with Codex (gpt-6-astra).

On each side of a regular square mark n equally spaced interior points.
Internal square k joins the k-th point on each successive side. Boundary
labels are (side, k), ordered cyclically by side and then by k. Two chords
with four distinct boundary endpoints cross precisely when their endpoints
alternate in this cyclic order. Edges of one internal square do not cross;
we index pairs from different internal squares by k < l, so each pair occurs
once. `crossPairs` applies the endpoint alternation test, without assuming
how many pairs pass it.

We compute intersection locations in the rational affine image with corners
(1,0), (0,1), (-1,0), (0,-1), scaled by n+1. This invertible
linear change of coordinates preserves intersections and vertices. `simple`
says that different crossing pairs give different interior points: precisely
that no three internal edges meet. Taking the image deduplicates intersections
even for the nonsimple drawings. Every boundary mark adds a boundary edge.
For each internal edge, its distinct interior intersection points split it
into one more segment than the number of those points. The edge count includes
these segments and boundary edges, including for nonsimple drawings.
The graph is connected because each internal square meets the outer boundary.
The number of bounded regions is therefore E-V+1 by Euler's formula, as also
stated explicitly in the OEIS entry. We use this relation to define `a` from
the finite edge and vertex counts; no conjectured count is used.
This is a finite incidence translation; the geometric correspondence above
is part of the human statement review. The second conjunct includes the
source's additional assertion that simplicity is impossible for odd n >= 5.
-/

namespace OMA.S_oeis_a357058

abbrev Label (n : ℕ) := Fin 4 × Fin n
abbrev PairIndex (n : ℕ) := (Fin 4 × Fin 4) × (Fin n × Fin n)

def before {n : ℕ} (p q : Label n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
instance {n : ℕ} (p q : Label n) : Decidable (before p q) := inferInstanceAs (Decidable (_ ∨ _))

def between {n : ℕ} (a b c : Label n) : Prop :=
  (before a c ∧ before c b) ∨ (before b a ∧ (before a c ∨ before c b))
instance {n : ℕ} (a b c : Label n) : Decidable (between a b c) := inferInstanceAs (Decidable (_ ∨ _))

def alternating {n : ℕ} (a b c d : Label n) : Prop :=
  (between a b c ∧ ¬ between a b d) ∨ (¬ between a b c ∧ between a b d)
instance {n : ℕ} (a b c d : Label n) : Decidable (alternating a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

def crossPairs (n : ℕ) : Finset (PairIndex n) :=
  Finset.univ.filter fun c => c.2.1 < c.2.2 ∧
    alternating (c.1.1,c.2.1) (c.1.1+1,c.2.1) (c.1.2,c.2.2) (c.1.2+1,c.2.2)

def corner (i : Fin 4) : ℚ × ℚ :=
  ![(1,0), (0,1), (-1,0), (0,-1)] i

def position (n : ℕ) (p : Label n) : ℚ × ℚ :=
  ((n : ℚ) - (p.2 : ℚ)) • corner p.1 + ((p.2 : ℚ) + 1) • corner (p.1+1)

def det (p q : ℚ × ℚ) : ℚ := p.1*q.2 - p.2*q.1

def intersection (n : ℕ) (c : PairIndex n) : ℚ × ℚ :=
  let p := position n (c.1.1,c.2.1)
  let q := position n (c.1.2,c.2.2)
  let u := position n (c.1.1+1,c.2.1) - p
  let v := position n (c.1.2+1,c.2.2) - q
  p + (det (q-p) v / det u v) • u

def simple (n : ℕ) : Prop := Set.InjOn (intersection n) (crossPairs n)

def incident {n : ℕ} (e : Label n) (c : PairIndex n) : Prop :=
  e = (c.1.1,c.2.1) ∨ e = (c.1.2,c.2.2)
instance {n : ℕ} (e : Label n) (c : PairIndex n) : Decidable (incident e c) :=
  inferInstanceAs (Decidable (_ ∨ _))

def cuts (n : ℕ) (e : Label n) : Finset (ℚ × ℚ) :=
  ((crossPairs n).filter (incident e)).image (intersection n)

def numEdges (n : ℕ) : ℕ :=
  Fintype.card (Fin 4 ⊕ Label n) + ∑ e : Label n, (1 + (cuts n e).card)

def numVertices (n : ℕ) : ℕ :=
  Fintype.card (Fin 4 ⊕ Label n) + ((crossPairs n).image (intersection n)).card

def a (n : ℕ) : ℕ := numEdges n + 1 - numVertices n

theorem main :
    (∀ n : ℕ, simple n → a n = 4*n^2 + 1) ∧
    (∀ n : ℕ, Odd n → 5 ≤ n → ¬ simple n) := by
  sorry

end OMA.S_oeis_a357058
