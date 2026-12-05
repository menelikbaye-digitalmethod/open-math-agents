import OMAStatements.S_mo_495589

/-!
# MathOverflow 495589: the first-failure characterisation is false for `k = 0`, `l = 4`

Here `k` is even and `l ≡ 1 (mod 3)`, so the right-hand side of the first equivalence holds.
But `weighted 0 4 0 = 4` and `weighted 0 4 1 = 1 · (4 + 4⁰) / 2 = 5/2`, which is not an integer,
so the first failure happens at `n = 2`, not at `n = 3`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495589.main) := by
  intro h
  have hden := ((h.1 0 4).1.2 (by decide)).2.2 2 (by decide) (by decide)
  revert hden
  decide +kernel
