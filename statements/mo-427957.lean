import Mathlib

/-!
# Non-Desarguesian finite projective planes with ≤3 (non-collinear) chosen points, and coordinatisation

Source: https://mathoverflow.net/questions/427957
Credit: @Aryan-Poonacha

In any of these cases, is it possible to map one choice onto any other possible choice by an automorphism of the plane?

No, for each of one, two, and three chosen points. The source specifies ordered
choices and noncollinear triples. Gordon Royle answered the one-point case
in a comment on 2022-08-05. The question, its edit, and that comment were read
on 2026-11-29 UTC. There was no accepted answer. Only the Lean formalization
is this submission's own. The conditional question about planar ternary rings
and the edit's questions on orbits and induced morphisms are left out.
-/

namespace OMA.S_mo_427957

def noThreeCollinear {P L : Type} {n : ℕ} (inc : P → L → Prop)
    (a : Fin n ↪ P) : Prop :=
  ∀ (l : L) (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k →
    inc (a i) l → inc (a j) l → ¬ inc (a k) l

def failsDesargues {P L : Type} (inc : P → L → Prop) : Prop :=
  ∃ (a b : Fin 3 ↪ P) (s t c : Fin 3 ↪ L) (o : P) (d : Fin 3 ↪ P),
    (∀ i j, inc (a i) (s j) ↔ i ≠ j) ∧
    (∀ i j, inc (b i) (t j) ↔ i ≠ j) ∧
    (∀ i, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ inc o (c i) ∧
      inc (a i) (c i) ∧ inc (b i) (c i) ∧ s i ≠ t i ∧
      inc (d i) (s i) ∧ inc (d i) (t i)) ∧
    ¬ (∃ l : L, ∀ i, inc (d i) l)

theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
      ¬ (∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
        [Configuration.ProjectivePlane P L],
        failsDesargues (fun (p : P) (l : L) => p ∈ l) →
        ∀ a b : Fin n ↪ P, noThreeCollinear (fun (p : P) (l : L) => p ∈ l) a → noThreeCollinear (fun (p : P) (l : L) => p ∈ l) b →
          ∃ (e : Equiv.Perm P) (f : Equiv.Perm L),
            (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧
            ∀ j, e (a j) = b j) := by
  sorry

end OMA.S_mo_427957
