import Mathlib

/-!
# OEIS A299641: the entry's conjectures on Kimberling's system of five complementary equations (least new numbers a, b, c, d, then e = a + b + c + d): the five inequalities of the Comments together with Wu's recurrence and g.f. for d(n)

Source: https://oeis.org/A299641 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A299641: Solution (d(n)) of the system of 5 complementary equations in Comments.
The conjecture, as the entry gives it:
  Conjecture: for all n >= 0,
  Conjectures from Chai Wah Wu, Sep 07 2025: a(n) = a(n-1) + a(n-4) - a(n-5) for n > 4. G.f.: (4*x^3 + 5*x^2 + 4*x + 4)/(x^5 - x^4 - x + 1).

Formalization notes:
* The entry's Comments define the sequences: "Define sequences a(n), b(n), c(n), d(n)
  recursively, starting with a(0) = 1, b(0) = 2, c(0) = 3: a(n) = least new; b(n) = least new;
  c(n) = least new; d(n) = least new; e(n) = a(n) + b(n) + c(n) + d(n); where 'least new k'
  means the least positive integer not yet placed." Here `placed n` is the finite set of the
  numbers placed before step n (empty for n = 0), `leastNew S` is the least positive integer
  not in S, and step n places, in this order, `stepA`, `stepB`, `stepC`, `stepD` (each the
  least new number at its turn) and then their sum. The starting values a(0) = 1, b(0) = 2,
  c(0) = 3 of the entry are what this rule gives from the empty set, so they are not imposed
  separately. `a n`, `b n`, `c n`, `d n`, `e n` are the five sequences, offset 0; the entry's
  own sequence is `d`.
* The data begin 4, 8, 13, 17, 21, 25, 30, ..., matching the entry: a literal copy of this
  definition reproduces all 57 listed terms of d (and the entry's example rows for a, b, c,
  d, e).
* The entry carries two conjectures, and `main` states both, as one conjunction.
  (1) Comments, Kimberling: "Conjecture: for all n >= 0, 0 <= 17n - 11 - 4 a(n) <= 4,
  0 <= 17n - 7 - 4 b(n) <= 4, 0 <= 17n - 3 - 4 c(n) <= 3, 0 <= 17n + 1 - 4 d(n) <= 3,
  0 <= 17n - 5 - e(n) <= 3."
  (2) Formula, Chai Wah Wu: a(n) = a(n-1) + a(n-4) - a(n-5) for n > 4 and the g.f.
  (4*x^3 + 5*x^2 + 4*x + 4)/(x^5 - x^4 - x + 1), where a(n) is the entry's own sequence, d(n)
  here.
* Index shift in (1). With the offset 0 of the entry the five inequalities are false as
  printed: at n = 0 they give 17*0 - 11 - 4*a(0) = -15, and all five left sides are negative
  for every n (checked for n < 2000). They are of the right size when the terms are counted
  from 1 (first terms a = 1, b = 2, c = 3, d = 4, e = 10 give 17 - 11 - 4 = 2, 17 - 7 - 8 = 2,
  17 - 3 - 12 = 2, 17 + 1 - 16 = 2, 17 - 5 - 10 = 2). So (1) is stated in this charitable
  form, for all n >= 0 at offset 0: 0 <= 17(n+1) - 11 - 4 a(n) <= 4, and so on, in the
  integers. This is the form in which the same conjecture of the sister entry A297465 was
  stated. Counting the terms from 2 makes all five false at n = 0 again.
* (2) is stated as in the earlier members of this run: the recurrence in ℤ for every n > 4
  (then n - 5 ≥ 0, so the natural-number subtractions are exact), and the g.f.
  Sum_{n ≥ 0} d(n) x^n as `PowerSeries.mk`, over ℤ⟦X⟧ with the denominator
  x^5 - x^4 - x + 1 cleared (constant coefficient 1, a unit).
* What a computation with this definition finds: (2) holds for all n < 20000, and four of the
  five inequalities of (1) hold in the charitable form for all n < 2000. The inequality for c
  does not: at n = 26 (the 27th terms a, b, c, d, e = 111, 112, 113, 115, 451) it reads
  17*27 - 3 - 4*113 = 4 <= 3, and it fails again at n = 90, 154, 218, ... So `main` is false,
  and the proof file gives a refutation, `OMA.disproof`, from the value c(26) = 113.
-/

namespace OMA.S_oeis_a299641

open PowerSeries

/-- "Least new": the least positive integer not in the set S of the numbers placed so far. -/
noncomputable def leastNew (S : Finset ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ S}

/-- a of a step that starts with the placed set S: the least new number. -/
noncomputable def stepA (S : Finset ℕ) : ℕ := leastNew S

/-- b of that step: the least new number once a is placed. -/
noncomputable def stepB (S : Finset ℕ) : ℕ := leastNew (insert (stepA S) S)

/-- c of that step: the least new number once a and b are placed. -/
noncomputable def stepC (S : Finset ℕ) : ℕ := leastNew (insert (stepB S) (insert (stepA S) S))

/-- d of that step: the least new number once a, b and c are placed. -/
noncomputable def stepD (S : Finset ℕ) : ℕ :=
  leastNew (insert (stepC S) (insert (stepB S) (insert (stepA S) S)))

/-- The numbers placed before step n: every step places its a, b, c, d and then
e = a + b + c + d. -/
noncomputable def placed : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    insert (stepA (placed n) + stepB (placed n) + stepC (placed n) + stepD (placed n))
      (insert (stepD (placed n)) (insert (stepC (placed n)) (insert (stepB (placed n))
        (insert (stepA (placed n)) (placed n)))))

/-- a(n) of the system (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := stepA (placed n)

/-- b(n) of the system (offset 0). -/
noncomputable def b (n : ℕ) : ℕ := stepB (placed n)

/-- c(n) of the system (offset 0). -/
noncomputable def c (n : ℕ) : ℕ := stepC (placed n)

/-- A299641: the sequence d(n) of the system (offset 0). -/
noncomputable def d (n : ℕ) : ℕ := stepD (placed n)

/-- e(n) = a(n) + b(n) + c(n) + d(n) of the system (offset 0). -/
noncomputable def e (n : ℕ) : ℕ := a n + b n + c n + d n

/-- The entry's conjectures: Kimberling's five inequalities (terms counted from 1, see the
notes), and Wu's g.f. (4*x^3 + 5*x^2 + 4*x + 4)/(x^5 - x^4 - x + 1), with the denominator
cleared, and recurrence d(n) = d(n-1) + d(n-4) - d(n-5) for n > 4. -/
theorem main :
    (∀ n : ℕ,
      (0 ≤ 17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 11 - 4 * (a n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 7 - 4 * (b n : ℤ) ≤ 4) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 3 - 4 * (c n : ℤ) ≤ 3) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ∧
        17 * ((n : ℤ) + 1) + 1 - 4 * (d n : ℤ) ≤ 3) ∧
      (0 ≤ 17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ∧
        17 * ((n : ℤ) + 1) - 5 - (e n : ℤ) ≤ 3)) ∧
    PowerSeries.mk (fun n => (d n : ℤ)) * (X ^ 5 - X ^ 4 - X + 1 : PowerSeries ℤ) =
      4 * X ^ 3 + 5 * X ^ 2 + 4 * X + 4 ∧
    ∀ n : ℕ, 4 < n → (d n : ℤ) = d (n - 1) + d (n - 4) - d (n - 5) := by
  sorry

end OMA.S_oeis_a299641
