import OMAStatements.S_oeis_a144751

namespace OMA.A144751G

open OMA.S_oeis_a144751

def f : ℕ → ℕ
  | 0 => 3
  | n + 1 => 1 + f n + (f n).minFac

lemma e (n : ℕ) : Odd (f n) ∧ f n = b n := by
  induction n with
  | zero => exact ⟨⟨1, rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨o, q⟩ := ih
    have := o.of_dvd_nat (Nat.minFac_dvd _)
    refine ⟨?_, ?_⟩
    · rw [Nat.odd_iff] at o this ⊢; simp only [f]; omega
    · simp only [f, b, lopf, ← q, Nat.factorization_eq_zero_of_not_dvd o.not_two_dvd_nat, pow_zero,
        Nat.div_one]

end OMA.A144751G

open OMA.S_oeis_a144751 OMA.A144751G in
theorem OMA.solution : type_of% @OMA.S_oeis_a144751.main := fun h => by
  have := h 43 (by omega)
  change (b 42 : ℤ) = 5 * (b 36 : ℤ) - 4 * (b 30 : ℤ) at this
  rw [← (e 42).2, ← (e 36).2, ← (e 30).2] at this
  revert this
  decide +kernel
