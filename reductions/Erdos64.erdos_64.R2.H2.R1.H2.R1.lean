import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1
import Mathlib

/-!
# Order floor for the C8-free step with a triangle in the strict cubic-density branch (Erdos Problem 64)

Step Erdos64.erdos_64.R2.H2.R1.H2 concerns connected graphs on `Fin n` with minimum degree at least 3, codegree at most
one (no 4-cycle), a triangle, no 8-cycle and further degree and structure conditions, on at least 9 vertices. An
exhaustive nauty-geng enumeration of connected C4-free graphs of minimum degree at least 3 (geng -c -f -d3) finds
0, 0, 0, 4, 9, 55, 499, 6036, 91284 and 1653989 graphs WITH A TRIANGLE on 7, 8, ..., 16 vertices, and every one of them
contains an 8-cycle. So the step has no instance on at most 16 vertices.

1. H1 (small orders): every connected graph on `Fin n` with minimum degree at least 3, codegree at most one and a
   triangle, with `n ≤ 16`, contains an 8-cycle.
2. H2 (the core): the step with its order floor raised from 9 to 17.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- Connected C4-free graphs of minimum degree at least 3 with a triangle on at most 16 vertices contain an 8-cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    n ≤ 16 → cycleGraph 8 ⊑ G

/-- The step on at least 17 vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    17 ≤ n →
    3 ≤ G.minDegree →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1.H2 := by
  intro h1 h2 n G _ hc h9 hmin hdens hadj hcub hpair hcd h8 htri hC hm
  by_cases hs : n ≤ 16
  · exact absurd (h1 n G hc hmin hcd htri hs) h8
  · exact h2 n G hc (by omega) hmin hdens hadj hcub hpair hcd h8 htri hC hm

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R1
