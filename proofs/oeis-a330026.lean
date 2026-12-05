import OMAStatements.S_oeis_a330026

-- Problem: oeis-a330026. The lower bound fails at n = 1: pr 1 + 2 = 4 but pr 2 = 3.
-- `simp` evaluates the first two primes once `pr` is unfolded.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330026.main) :=
  fun h => by simpa [OMA.S_oeis_a330026.pr] using h 1
