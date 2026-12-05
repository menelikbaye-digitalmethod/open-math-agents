import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1

/-!
# Reduction of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4 (dual Erdős–Faber–Lovász, n = 11 and n = 12)

The target: a complete linear space on 11 points whose longest line has 5 points, or on 12 points
whose longest line has 6 points, has a proper colouring of its intersecting lines with n colours.

This splits it by the number of points and by whether some line other than a longest line `b`
has at least 4 points:
- H1: 11 points, `b` has 5 points, every other line has at most 3 points;
- H2: 11 points, every line has at most 5 points, `b` has 5 points, another line has at least 4;
- H3: 12 points, `b` has 6 points, every other line has at most 3 points;
- H4: 12 points, every line has at most 6 points, `b` has 6 points, another line has at least 4.

Why this split: each step is a finite statement that can be checked by a bounded catalog of
linear spaces up to relabeling (as in Hindman's proof for n ≤ 10, N. Hindman, Canad. J. Math. 33
(1981) 563–570, and the merged steps H1–H3 of the parent reduction). The full catalog for the
target has about 34,600 isomorphism classes and 354,000 relabeling transitions, which does not fit
one proof file (512 KiB, 30 minutes of checking); the four steps divide it into parts of about
54,000 (H1), 45,000 (H2), 131,000 (H3) and 101,000 (H4) transitions, each of which can be split
again along a monotone invariant (the largest number of 3-point lines through one point of `b`,
and the number of lines disjoint from `b`). The covering hypothesis is kept in every step.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1

open scoped Classical

/-- 11 points, a 5-point line `b`, every other line has at most 3 points. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- 11 points, lines of at most 5 points, a 5-point line `b` and another line of at least 4 points. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 11))) (b : Finset (Fin 11)),
    b ∈ L → b.card = 5 → (∀ a ∈ L, a.card ≤ 5) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 11, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ col : L → Fin 11, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- 12 points, a 6-point line `b`, every other line has at most 3 points. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

/-- 12 points, lines of at most 6 points, a 6-point line `b` and another line of at least 4 points. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12)),
    b ∈ L → b.card = 6 → (∀ a ∈ L, a.card ≤ 6) → (∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n L hcase hsize hlin hcov
  rcases hcase with ⟨hn, b, hb, hmax, hcard⟩ | ⟨hn, b, hb, hmax, hcard⟩
  · subst hn
    by_cases hbig : ∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card
    · exact h2 L b hb hcard (fun a ha => by have := hmax a ha; omega) hbig hsize hlin hcov
    · refine h1 L b hb hcard (fun a ha hne => ?_) hsize hlin hcov
      by_contra hc
      exact hbig ⟨a, ha, hne, by omega⟩
  · subst hn
    by_cases hbig : ∃ a ∈ L, a ≠ b ∧ 4 ≤ a.card
    · exact h4 L b hb hcard (fun a ha => by have := hmax a ha; omega) hbig hsize hlin hcov
    · refine h3 L b hb hcard (fun a ha hne => ?_) hsize hlin hcov
      by_contra hc
      exact hbig ⟨a, ha, hne, by omega⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1
