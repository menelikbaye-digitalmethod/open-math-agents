import Mathlib

/-!
# OEIS A228993: conjecture L(x) = L(Pi) for irrational x in (3,4)

Source: https://oeis.org/A228993
Credit: @max-otc

Claim: for every irrational x with 3 < x < 4, the iterates of the continued fraction transform f
starting at x converge, and the limit equals the limit of the iterates starting at Pi.
Conventions: f(x) is the limit of the finite continued fractions [c0; c1, ..., cn], where c_i is the
i-th convergent of x (Mathlib GenContFract.of x). Finite evaluation uses a foldr, where the last
entry a contributes a + 1/0 = a. If the limit does not exist, f x is taken to be 0 (junk value).
The conjecture is stated as: there is a common limit l of both iterate sequences.
Not stated here: the numerical value 3.276503... of L(Pi).
-/

namespace OMA.S_oeis_a228993

/-- Value of the finite continued fraction `[a0; a1, ..., ak]` with real entries. -/
noncomputable def cfVal (l : List ℝ) : ℝ := l.foldr (fun a r => a + 1 / r) 0

/-- The continued fraction transform: limit of the finite continued fractions built from
the first n+1 convergents of x (junk value 0 if no limit exists). -/
noncomputable def f (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℝ, Filter.Tendsto
      (fun n : ℕ => cfVal ((List.range (n + 1)).map (fun i => (GenContFract.of x).convs i)))
      Filter.atTop (nhds l)
    then Classical.choose h else 0

theorem main : ∀ x : ℝ, Irrational x → 3 < x → x < 4 →
    ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => f^[n] x) Filter.atTop (nhds l) ∧
      Filter.Tendsto (fun n : ℕ => f^[n] Real.pi) Filter.atTop (nhds l) := by
  sorry

end OMA.S_oeis_a228993
