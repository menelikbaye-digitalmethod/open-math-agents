import OMAStatements.S_oeis_a104863

-- Problem: A104863: a(1) = 10, a(2) = 30, a(n) = floor(sqrt(a(n-1)^2 + a(n-2)^2)).
-- Shorter proof of the disproof first found by @ivillar: the kernel evaluates the sequence,
-- a(13) = 358, a(15) = 578 and a(17) = 935, while the conjectured recurrence gives 578 + 358 + 1 = 937.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a104863.main) :=
  fun h => absurd (h 17 le_rfl) (by decide +kernel)
