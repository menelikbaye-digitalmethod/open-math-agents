import OMAStatements.S_oeis_a219033

-- `434 * 5 ^ n = 428 * 5 ^ n + 6 * 5 ^ n`, and both divisor sums factor through `5 ^ n`.
theorem OMA.solution : type_of% @OMA.S_oeis_a219033.main :=
  Set.infinite_of_injective_forall_mem (f := (434 * 5 ^ ·))
    (fun m n h => by simpa using h) fun n => by
    have c {j k : ℕ} (h : k.Coprime 5) :=
      (ArithmeticFunction.isMultiplicative_sigma (k := j)).map_mul_of_coprime (h.pow_right n)
    refine ⟨428 * 5 ^ n, 6 * 5 ^ n, by simp, by simp, by ring, ?_, ?_⟩ <;>
      rw [c (by decide), c (by decide), c (by decide), ← add_mul] <;> congr 1
