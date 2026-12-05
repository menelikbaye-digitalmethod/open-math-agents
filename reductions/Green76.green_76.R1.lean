import FormalConjectures.GreensOpenProblems.«76»

-- Reduction Green76.green_76.R1 of Ben Green's Open Problem 76
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: sets of at most 1998 points. Take any `⌊n/2⌋` of the points as `A'`. A rectangle that
misses `A'` meets `A` only in the other `n - ⌊n/2⌋ ≤ 999` points, so it contains fewer than 1000
points of `A`.

The rest is split by position: `H1` is the case of at least 1999 points in general position (no two
share a coordinate), the usual normal form for rectangle problems, and `H2` the case of at least
1999 points with two sharing a coordinate.
-/

namespace OMA.R_Green76_green_76_R1

open Finset Green76

/-- At least 1999 points in general position (distinct first coordinates and distinct second
coordinates). -/
def H1 : Prop :=
  ∀ A : Finset (ℝ × ℝ), 1999 ≤ #A →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
    ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles 1000 A A'

/-- At least 1999 points, two of which share a coordinate. -/
def H2 : Prop :=
  ∀ A : Finset (ℝ × ℝ), 1999 ≤ #A →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)) →
    ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles 1000 A A'

/-- For at most 1998 points, any `⌊n/2⌋` of them work: a rectangle with at least 1000 points of `A`
cannot fit inside the other `⌈n/2⌉ ≤ 999` points. -/
lemma small (A : Finset (ℝ × ℝ)) (hA : #A ≤ 1998) :
    ∃ A', #A' ≤ #A / 2 ∧ HitsRichRectangles 1000 A A' := by
  classical
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := #A / 2) (Nat.div_le_self _ _)
  refine ⟨B, hB.le, fun a b hk => ?_⟩
  by_contra hno
  push Not at hno
  have hsub : ({p ∈ A | p ∈ Set.Icc a b} : Finset _) ⊆ A \ B := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_sdiff.mpr ⟨hp.1, fun hpB => hno p hpB hp.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hBA, hB] at h1
  omega

theorem main : H1 → H2 → type_of% @Green76.green_76 := by
  intro h1 h2 A
  rcases Nat.lt_or_ge #A 1999 with hA | hA
  · exact small A (by omega)
  by_cases hg : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2
  · exact h1 A hA hg
  · push Not at hg
    obtain ⟨p, hp, q, hq, hpq, h⟩ := hg
    refine h2 A hA ⟨p, hp, q, hq, hpq, ?_⟩
    by_contra hc
    push Not at hc
    exact hc.2 (h hc.1)

end OMA.R_Green76_green_76_R1
