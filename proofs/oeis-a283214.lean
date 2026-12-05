import OMAStatements.S_oeis_a283214

namespace OMA.S_oeis_a283214

open PowerSeries

def g (t d : ℕ) : Prop := 0 < t ∧ t < d ∨ d ≤ t ∧ ((d + t % 2) % 4 = t % 4 ↔ t % 2 = 0)

theorem T : ∀ c p q r s : Bool, Nat.testBit 597 (c.toNat + 2 * (p.toNat + q.toNat + r.toNat + s.toNat)) = true ↔ (c = true ↔ p = true ∧ q = true ∧ r = true ∧ s = true) := by decide

theorem L (t d : ℕ) : g (t + 1) d ↔ (g t d ↔ ∀ e, e = d + 1 ∨ e + 1 = d → g t e) := by
  rcases d with _ | d <;> simp [g] <;> omega

theorem P (t : ℕ) : ∀ x y, state t x y = true ↔ g t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => intro x y; simp [state, g]; omega
  | succ t ih =>
    intro x y
    have H : ∀ e, e = (x - 1).natAbs + y.natAbs ∨ e = (x + 1).natAbs + y.natAbs ∨ e = x.natAbs + (y - 1).natAbs ∨ e = x.natAbs + (y + 1).natAbs ↔ e = x.natAbs + y.natAbs + 1 ∨ e + 1 = x.natAbs + y.natAbs := by omega
    simp only [state, T, ih, L, ← H]
    simp

theorem S (n : ℕ) : a (n + 4) = a n + 10 ^ (n + 1) * if n % 2 = 0 then 1000 else 1011 := by
  have e : ∑ k ∈ Finset.range (n + 1), (if state (n + 4) (-(k : ℤ)) 0 then 10 ^ k else 0) = a n :=
    Finset.sum_congr rfl fun k h => by
      have := Finset.mem_range.1 h
      rw [show state (n + 4) (-(k : ℤ)) 0 = state n (-(k : ℤ)) 0 by rw [Bool.eq_iff_iff]; simp only [P, g]; omega]
  rw [a, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, e]
  simp only [P, g, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero, add_zero]
  split_ifs <;> first | ring1 | omega

theorem R (m : ℕ) : (a (m + 6) : ℤ) = 100 * a (m + 4) + a (m + 2) - 100 * a m := by
  simp [S]
  split_ifs <;> ring

end OMA.S_oeis_a283214

open OMA.S_oeis_a283214 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283214.main := by
  refine ⟨?_, fun n h => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩; exact R m⟩
  have v : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 100 ∧ a 3 = 1011 ∧ a 4 = 10001 ∧ a 5 = 101110 := by decide +kernel
  rw [show ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) : ℤ⟦X⟧) = 1 - 100 * X ^ 2 - X ^ 4 + 100 * X ^ 6 by ring]
  ext n
  rcases n with _|_|_|_|_|_|m <;> simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_one, ← map_ofNat C, -eq_intCast, v]
  linarith [R m]
