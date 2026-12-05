import OMAStatements.S_oeis_a349948

namespace OMA.S_oeis_a349948

open Polynomial

private noncomputable def trace (n : ℕ) : ℤ := (Chebyshev.C ℤ (n : ℤ)).eval 4

private theorem trace_step (n : ℕ) : trace (n + 2) = 4 * trace (n + 1) - trace n := by
  simp [trace, Chebyshev.C_add_two]

private theorem terms_mono_step : ∀ n : ℕ, terms n ≤ terms (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := terms_mono_step n
    change terms (n + 1) ≤ 4 * terms (n + 1) + 8 - terms n
    omega

private theorem terms_trace : ∀ n : ℕ, (terms n : ℤ) = trace (n + 1) - 4
  | 0 => by norm_num [terms, trace]
  | 1 => by
    have h := trace_step 0
    norm_num [trace, terms] at h ⊢
    omega
  | n + 2 => by
    have h := terms_mono_step n
    change ((4 * terms (n + 1) + 8 - terms n : ℕ) : ℤ) = trace (n + 3) - 4
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, terms_trace n,
      terms_trace (n + 1), show n + 3 = (n + 1) + 2 from rfl, trace_step (n + 1)]
    push_cast
    ring

private theorem a_trace {n : ℕ} (hn : 0 < n) : (a n : ℤ) = trace n - 4 := by
  rw [a, terms_trace, Nat.sub_add_cancel hn]

private theorem eval_trace_mul (i j : ℕ) :
    trace (i * j) = (Chebyshev.C ℤ (i : ℤ)).eval (trace j) := by
  simp [trace, Chebyshev.C_mul, eval_comp]

-- Chebyshev composition makes an index shift a polynomial in the current trace.
private theorem orbit_shift {k : ℕ} (hk : 0 < k) (j r : ℕ) :
    (a (k ^ j) : ℤ) ∣ (a (k ^ (j + r)) : ℤ) - (a (k ^ r) : ℤ) := by
  have hp (i : ℕ) : 0 < k ^ i := pow_pos hk _
  rw [a_trace (hp j), a_trace (hp (j + r)), a_trace (hp r), pow_add,
    mul_comm (k ^ j), eval_trace_mul]
  change trace (k ^ j) - 4 ∣
    (Chebyshev.C ℤ (↑(k ^ r))).eval (trace (k ^ j)) - 4 -
      ((Chebyshev.C ℤ (↑(k ^ r))).eval 4 - 4)
  rw [sub_sub_sub_cancel_right]
  exact sub_dvd_eval_sub _ _ _

private theorem return_shift {k : ℕ} (hk : 0 < k) (d j r : ℕ) (hj : d ∣ a (k ^ j)) :
    d ∣ a (k ^ (j + r)) ↔ d ∣ a (k ^ r) := by
  have hj' : (d : ℤ) ∣ (a (k ^ j) : ℤ) := by exact_mod_cast hj
  have hs := dvd_trans hj' (orbit_shift hk j r)
  have he := (Int.modEq_iff_dvd.mpr hs).dvd_iff
  exact_mod_cast he.symm

private theorem return_mul {k : ℕ} (hk : 0 < k) (d j : ℕ) (hj : d ∣ a (k ^ j)) (r : ℕ) :
    d ∣ a (k ^ (j * r)) := by
  induction r with
  | zero => simp [a, terms]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact (return_shift hk d j (j * r) hj).mpr ih

-- Returns modulo d are closed under the subtraction steps of the Euclidean algorithm.
private theorem return_gcd {k : ℕ} (hk : 0 < k) (d m n : ℕ) (hm : d ∣ a (k ^ m)) (hn : d ∣ a (k ^ n)) :
    d ∣ a (k ^ Nat.gcd m n) := by
  by_cases hz : m = 0
  · simpa [hz] using hn
  by_cases hz' : n = 0
  · simpa [hz'] using hm
  by_cases h : m ≤ n
  · have hs := (return_shift hk d m (n - m) hm).mp (by rwa [Nat.add_sub_of_le h])
    rw [← Nat.gcd_sub_self_right h]
    exact return_gcd hk d m (n - m) hm hs
  · have h' : n ≤ m := by omega
    have hs := (return_shift hk d n (m - n) hn).mp (by rwa [Nat.add_sub_of_le h'])
    rw [← Nat.gcd_sub_self_left h']
    exact return_gcd hk d (m - n) n hs hn
termination_by m + n
decreasing_by all_goals omega

end OMA.S_oeis_a349948

open OMA.S_oeis_a349948 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349948.main := by
  intro k hk m n _ _
  apply Nat.dvd_antisymm
  · exact return_gcd hk _ m n (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  · apply Nat.dvd_gcd
    · obtain ⟨r, hr⟩ := Nat.gcd_dvd_left m n
      simpa only [← hr] using return_mul hk _ (Nat.gcd m n) (dvd_refl _) r
    · obtain ⟨r, hr⟩ := Nat.gcd_dvd_right m n
      simpa only [← hr] using return_mul hk _ (Nat.gcd m n) (dvd_refl _) r
