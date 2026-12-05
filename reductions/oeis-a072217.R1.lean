import OMAStatements.S_oeis_a072217

-- Reduction oeis-a072217.R1 of A072217: Consider the Reverse and Add! problem (cf. A001127); of all the n-digit numbers N which eventually reach a palindrome, pick that n
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a072217_R1

-- A072217: for each digit length n, the greatest number of Reverse-and-Add steps taken by an
-- n-digit number that reaches a palindrome. The merged target is IsGreatest over that set of step
-- counts, which is a conjunction of (a n is attained) and (no n-digit number takes more steps).
-- H1 is the attainability half: for every n from 1 to 18 there is an n-digit N that first reaches a
-- palindrome in exactly a n steps. Exhaustive Python search confirms it for n = 1..5 with witnesses
-- 5 (2 steps), 89 (24), 187 (23), 1297 (21), 10911 (55), matching the published values exactly.
-- H2 is the maximality half: no n-digit number takes more than a n steps for n = 1..18. For
-- n = 1..5 the search below the cap 300 finds exactly the published maxima 2, 24, 23, 21, 55 with
-- witnesses 5, 89, 187, 1297, 10911, and every n-digit number that reaches a palindrome within the
-- cap is at or below that maximum. The cap does not decide the Lychrel candidates - 13, 236 and
-- 5842 three-, four- and five-digit numbers do not reach a palindrome within 300 steps - so H2 is
-- verified only on the numbers the cap classifies, and is open in general for n = 6..18.
-- H3 is the decidable faithfulness gate for the five small witnesses: each TakesSteps claim is a
-- finite computation the kernel can check, and the witness list is exactly what exhaustive search
-- finds. It is not used by main; it pins the translation to the published data.

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
    ∃ N : ℕ, (Nat.digits 10 N).length = n ∧ OMA.S_oeis_a072217.TakesSteps N (OMA.S_oeis_a072217.a n)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 18 → ∀ N k : ℕ,
    (Nat.digits 10 N).length = n → OMA.S_oeis_a072217.TakesSteps N k → k ≤ OMA.S_oeis_a072217.a n

def H3 : Prop :=
  OMA.S_oeis_a072217.TakesSteps 5 2 /\
  OMA.S_oeis_a072217.TakesSteps 89 24 /\
  OMA.S_oeis_a072217.TakesSteps 187 23 /\
  OMA.S_oeis_a072217.TakesSteps 1297 21 /\
  OMA.S_oeis_a072217.TakesSteps 10911 55

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a072217.main := by
  intro h1 h2 _
  intro n hn1 hn2
  refine ⟨?_, ?_⟩
  · simpa [Set.mem_setOf] using h1 n hn1 hn2
  · intro b hb
    obtain ⟨N, hNlen, hT⟩ := (Set.mem_setOf.mp hb)
    exact h2 n hn1 hn2 N b hNlen hT

end OMA.R_oeis_a072217_R1
