import OMAStatements.S_oeis_a133044

namespace A133044P
open OMA.S_oeis_a133044 PowerSeries

/-- The Padovan sequence A000931: 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, ... -/
def q : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | k + 3 => q k + q (k + 1)

lemma hq (k : ℕ) : q (k + 3) = q k + q (k + 1) := rfl

lemma pq : ∀ k, p k = q (k + 5)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by rw [p, pq k, pq (k + 1)]; rfl

lemma ca (n : ℕ) : a n = 2 * q (n + 4) * q (n + 5) - q (n + 2) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih, pq]
    simp only [Nat.add_assoc, Nat.reduceAdd, hq]
    ring

lemma rec (n : ℕ) (hn : 7 ≤ n) :
    a n = a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) + a (n - 5) - a (n - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
  simp only [Nat.reduceSubDiff, ca, Nat.add_assoc, Nat.reduceAdd, hq]
  ring

lemma cm (f : ℕ → ℚ) (d n : ℕ) :
    coeff n (mk f * X ^ d) = if d ≤ n then f (n - d) else 0 := by
  rw [coeff_mul_X_pow', coeff_mk]

lemma gf : mk (fun n => (a n : ℚ)) * ((X ^ 3 - X ^ 2 + 2 * X - 1) * (X ^ 3 - X - 1) : ℚ⟦X⟧) =
      X * (X ^ 3 + X + 1) := by
  set f : ℕ → ℚ := fun n => (a n : ℚ) with hf
  have key : mk f * ((X ^ 3 - X ^ 2 + 2 * X - 1) * (X ^ 3 - X - 1) : ℚ⟦X⟧) =
      mk f - mk f * X ^ 1 - mk f * X ^ 2 - mk f * X ^ 3
        + mk f * X ^ 4 - mk f * X ^ 5 + mk f * X ^ 6 := by ring
  rw [key, show (X * (X ^ 3 + X + 1) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 + X ^ 4 by ring]
  ext n
  simp only [map_sub, map_add, cm, coeff_mk, coeff_X_pow]
  by_cases hn : 7 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ n)
    have r := rec (m + 7) hn
    simp (disch := omega) only [hf, if_pos, if_neg]
    rw [r]
    push_cast
    ring
  · have v : ∀ k, (a k : ℚ) = ((2 * q (k + 4) * q (k + 5) - q (k + 2) ^ 2 : ℤ) : ℚ) := fun k => by
      rw [ca]
    interval_cases n <;> simp [hf, v, q] <;> norm_num

end A133044P

theorem OMA.solution : type_of% @OMA.S_oeis_a133044.main := ⟨A133044P.rec, A133044P.gf⟩
