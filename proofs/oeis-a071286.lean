import OMAStatements.S_oeis_a071286

namespace OMA.S_oeis_a071286

-- Moving forward n+1 insertion blocks shifts the input by one old period.
-- That shift is even, so it also preserves the separator rule.
theorem expandStream_period {n : ℕ} (hn : 0 < n) (old : ℕ → Symbol)
    (hold : ∀ i, old (i + n * (n + 1)) = old i) (i : ℕ) :
    expandStream n old (i + (n + 1) * (n + 2)) = expandStream n old i := by
  have copy (q r : ℕ) : (q + (n + 1)) * n + r = q * n + r + n * (n + 1) := by ring
  have last (q : ℕ) : (q + (n + 1) + 1) * n = (q + 1) * n + n * (n + 1) := by ring
  have predLast (q : ℕ) : (q + 1) * n + n * (n + 1) - 1 =
      ((q + 1) * n - 1) + n * (n + 1) := by
    have : 0 < (q + 1) * n := by positivity
    omega
  have parity (j : ℕ) : (j + n * (n + 1)) % 2 = j % 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    omega
  simp only [expandStream, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega : 0 < n + 2), copy, last, predLast, parity, hold]

theorem peirce_period : ∀ n i, peirce n (i + n * (n + 1)) = peirce n i
  | 0, _ => rfl
  | 1, i => by simp [peirce]
  | n + 2, i => expandStream_period (by omega) _ (peirce_period (n + 1)) i

theorem denominator_period (n i : ℕ) :
    denominatorAt n (i + n * (n + 1) / 2) = denominatorAt n i := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold denominatorAt
  rw [show 2 * (i + n * (n + 1) / 2) = 2 * i + n * (n + 1) by omega, peirce_period]

end OMA.S_oeis_a071286

open OMA.S_oeis_a071286

theorem OMA.solution : type_of% @OMA.S_oeis_a071286.main := by
  intro i
  have periodic : Function.Periodic (denominatorAt 5) 15 := denominator_period 5
  have first : ∀ r : Fin 15, denominatorAt 5 r =
      ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[r.val]! := by decide
  let r : Fin 15 := ⟨i % 15, Nat.mod_lt _ (by decide)⟩
  have h := periodic.nsmul (i / 15) r.val
  simpa [r, nsmul_eq_mul, Nat.mul_comm (i / 15), Nat.mod_add_div] using h.trans (first r)
