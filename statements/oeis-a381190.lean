import Mathlib

/-!
# OEIS A381190: connected minimal dominating sets in the n-trapezohedral graph

Source: https://oeis.org/A381190 (OEIS Foundation, CC BY-SA 4.0).

Entry A381190 (Eric W. Weisstein, Feb 16 2025), offset 3: Number of connected minimal dominating
sets in the n-trapezohedral graph. Data: 6, 16, 30, 36, 70, 96, 144, 220, 308, 456, 650, ...
Formula section:
* Conjectured g.f.: -2 * x^3 * (4*x^5 + 8*x^4 + 4*x^3 - 9*x^2 - 8*x - 3) / (x^3 + x^2 - 1)^2.
  - Joerg Arndt, Jan 07 2026

Formalization notes:
* The n-trapezohedral graph is the skeleton of the n-gonal trapezohedron: it has 2n + 2 vertices,
  namely 2n vertices on a zigzag cycle and two apices. Here the cycle vertices are `Sum.inl i` for
  `i : Fin (2 * n)`, consecutive (cyclically) cycle vertices are adjacent, the top apex `Sum.inr 0`
  is adjacent to the cycle vertices with even index and the bottom apex `Sum.inr 1` to those with
  odd index (`Adj`). For n = 3 this is the cube graph.
* A set S of vertices is dominating when every vertex is in S or adjacent to a vertex of S, and a
  minimal dominating set when moreover no proper subset of S is dominating.
* S is connected (`Connected`) when it is nonempty and, for every proper nonempty part A of S, some
  vertex of A is adjacent to some vertex of S outside A; this is connectivity of the subgraph
  induced by S.
* The generating function is A(x) = Sum_{n >= 3} a(n) x^n (offset 3); since the denominator
  (x^3 + x^2 - 1)^2 has constant term 1, it is stated as A(x) * (x^3 + x^2 - 1)^2 = numerator in
  the ring of formal power series over the integers, with a(n) for n < 3 replaced by 0.
* A direct enumeration of these definitions gives 6, 16, 30, 36, 70, 96, 144 for n = 3..9, the
  entry's data.
-/

namespace OMA.S_oeis_a381190

open PowerSeries

/-- The vertices of the n-trapezohedral graph. -/
abbrev V (n : ℕ) := Fin (2 * n) ⊕ Fin 2

/-- Adjacency in the n-trapezohedral graph. -/
def Adj {n : ℕ} : V n → V n → Prop
  | .inl i, .inl j => (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val
  | .inl i, .inr b => i.val % 2 = b.val
  | .inr b, .inl i => i.val % 2 = b.val
  | .inr _, .inr _ => False

instance {n : ℕ} (u v : V n) : Decidable (Adj u v) := by
  cases u <;> cases v <;> unfold Adj <;> infer_instance

/-- S dominates: every vertex is in S or adjacent to a vertex of S. -/
def Dominating {n : ℕ} (S : Finset (V n)) : Prop :=
  ∀ v : V n, v ∈ S ∨ ∃ u ∈ S, Adj u v

instance {n : ℕ} (S : Finset (V n)) : Decidable (Dominating S) := by
  unfold Dominating; infer_instance

/-- S is a minimal dominating set: it dominates and no proper subset of S dominates. -/
def MinimalDominating {n : ℕ} (S : Finset (V n)) : Prop :=
  Dominating S ∧ ∀ T ∈ S.ssubsets, ¬ Dominating T

instance {n : ℕ} (S : Finset (V n)) : Decidable (MinimalDominating S) := by
  unfold MinimalDominating; infer_instance

/-- S induces a connected subgraph: S is nonempty and every proper nonempty part of S has a
neighbour in the rest of S. -/
def Connected {n : ℕ} (S : Finset (V n)) : Prop :=
  S.Nonempty ∧ ∀ A ∈ S.powerset, A.Nonempty → A ≠ S → ∃ u ∈ A, ∃ v ∈ S, v ∉ A ∧ Adj u v

instance {n : ℕ} (S : Finset (V n)) : Decidable (Connected S) := by
  unfold Connected; infer_instance

/-- A381190(n): the number of connected minimal dominating sets in the n-trapezohedral graph. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (V n))).filter (fun S => Connected S ∧ MinimalDominating S)).card

/-- Arndt's conjectured generating function. -/
theorem main :
    PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) * (X ^ 3 + X ^ 2 - 1) ^ 2 =
      -2 * X ^ 3 * (4 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 - 9 * X ^ 2 - 8 * X - 3) := by
  sorry

end OMA.S_oeis_a381190
