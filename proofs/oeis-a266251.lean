import OMAStatements.S_oeis_a266251

namespace OMA.S_oeis_a266251

open Finset

def E (n : ℕ) (i : ℤ) := decide (n % 2 = 0 ∧ 0 ≤ i ∧ n - 4 ≤ i ∧ i ≤ n ∧ i ≠ n - 1 ∨
  n % 2 = 1 ∧ ¬(-1 ≤ i ∧ n - 6 ≤ i ∧ i ≤ n ∧ i ≠ n - 5))

lemma P (n i) : row 9 n i = E n i := by
  induction n generalizing i <;> simp only [row, E, *, decide_eq_decide,
    show ∀ l c x, rule 9 l c x = decide (l = false ∧ c = x) by decide] <;> simp <;> omega

lemma A n (h : 3 < n) : (a n : ℤ) = if n % 2 = 0 then 2 * n - 3 else 6 := by
  have : (range (2 * n + 1)).filter (fun k : ℕ => row 9 n (k - n) = false) =
      if n % 2 = 0 then insert (2 * n - 1) (range (2 * n - 4)) else insert (2 * n - 6) (Icc (2 * n - 4) (2 * n)) := by
    ext
    split_ifs <;> simp [P, E, *] <;> omega
  rw [a, this]
  split_ifs <;> simp (disch := (simp; omega)) <;> omega

end OMA.S_oeis_a266251

open OMA.S_oeis_a266251 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a266251.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  iterate 2 · simp (disch := omega) [A, neg_one_pow_eq_ite, Nat.even_iff]; split_ifs <;> omega
  · rw [show ((1 - X) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - X ^ 2 * 2 + X ^ 4 by ring]
    ext n
    rcases n with _|_|_|_|_|_|_|_|n <;> simp only [mul_sub, mul_add, ← mul_assoc, ← map_ofNat (C (R := ℤ)),
      map_sub, map_add, coeff_mul_C, coeff_succ_mul_X, coeff_mul_X_pow'] <;> simp [A, coeff_X] <;> try decide +kernel
    split_ifs <;> omega
