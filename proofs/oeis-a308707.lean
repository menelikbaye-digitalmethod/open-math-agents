import OMAStatements.S_oeis_a308707

-- Idea: m = 14 refutes the second conjecture: a(196) = gcd(196, 84 + 399) = 7.
-- The kernel evaluates totient, sigma and gcd at 196 directly.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308707.main) :=
  fun H => absurd (H.2 14) (by decide +kernel)
