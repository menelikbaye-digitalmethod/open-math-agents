import OMAStatements.S_oeis_a216231

-- Reduction oeis-a216231.R1 of A216231: Fibonacci with priority for primes: a(0)=0, a(1)=1, for n >= 2, a(n) = a(n-1) + a(k), where 0 < k <= n-2 is maximal index such tha
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a216231_R1

open OMA.S_oeis_a216231

-- There are arbitrarily long intervals in which the sequence grows by a factor below two.
def H1 : Prop := ∀ L : ℕ, ∃ n : ℕ, a (n + L) < 2 * a n

-- When the search for a prime sum fails, the recurrence adds the two preceding terms.
def H2 : Prop := Monotone a ∧
  ∀ j : ℕ, ¬ (a (j + 2)).Prime → a (j + 2) = a j + a (j + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216231.main := by
  intro windows dynamics L
  obtain ⟨n, hend⟩ := windows (L + 2)
  obtain ⟨hmono, hfallback⟩ := dynamics
  refine ⟨n + 2, ?_⟩
  intro i hi
  rw [show n + 2 + i = (n + i) + 2 by omega]
  by_contra h
  have heq := hfallback (n + i) h
  have hfirst := hmono (show n ≤ n + i by omega)
  have hsecond := hmono (show n ≤ n + i + 1 by omega)
  have hlast := hmono (show n + i + 2 ≤ n + (L + 2) by omega)
  omega

end OMA.R_oeis_a216231_R1
