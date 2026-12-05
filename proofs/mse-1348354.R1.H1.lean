import OMAReductions.R_mse_1348354_R1

-- Step mse-1348354.R1.H1: hypothesis H1 of reduction mse-1348354.R1
-- Credit: @shenxicao
-- Brocard's equation n! + 1 = m ^ 2 for n <= 150. For each n other than 4, 5, 7 a prime q > n
-- (at most 173) is given for which n! + 1 is a quadratic non-residue mod q; both facts are
-- checked by kernel evaluation.

lemma OMA.brocard_mod (N m q c : ℕ) (hq : 0 < q) (h : N = m ^ 2) (hN : N % q = c)
    (key : ∀ r < q, r * r % q ≠ c) : False := by
  apply key (m % q) (Nat.mod_lt _ hq)
  rw [← Nat.mul_mod, ← Nat.pow_two, ← h, hN]

theorem OMA.solution : OMA.R_mse_1348354_R1.H1 := by
  intro n m hn h
  interval_cases n
  · exact (OMA.brocard_mod _ m 3 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 3 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 5 3 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 5 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (OMA.brocard_mod _ m 11 6 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact Or.inr (Or.inr rfl)
  · exact (OMA.brocard_mod _ m 11 6 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 11 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 13 7 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 13 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 29 17 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 23 19 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 31 30 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 19 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 19 10 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 19 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 31 30 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 23 5 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 29 27 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 31 6 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 31 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 39 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 31 23 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 31 24 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 29 15 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 29 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 43 30 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 15 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 14 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 41 27 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 41 13 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 32 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 19 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 37 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 41 30 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 43 20 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 39 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 43 37 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 43 22 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 43 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 47 46 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 61 44 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 50 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 33 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 71 68 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 20 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 12 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 50 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 27 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 53 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 55 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 31 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 50 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 11 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 30 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 59 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 61 31 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 61 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 5 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 44 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 89 38 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 57 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 34 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 67 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 71 69 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 71 13 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 79 63 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 73 62 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 14 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 79 75 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 57 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 79 28 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 79 24 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 19 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 97 15 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 89 28 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 39 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 15 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 42 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 83 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 89 12 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 89 24 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 97 41 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 103 27 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 51 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 8 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 11 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 83 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 8 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 97 39 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 97 5 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 97 82 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 32 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 103 45 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 107 54 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 18 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 51 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 101 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 132 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 113 58 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 107 50 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 109 11 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 107 54 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 107 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 109 55 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 109 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 127 77 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 113 20 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 90 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 8 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 127 45 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 127 20 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 128 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 147 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 103 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 14 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 31 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 149 147 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 127 125 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 119 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 118 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 66 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 102 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 120 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 116 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 23 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 66 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 131 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 91 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 149 51 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 157 69 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 137 24 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 111 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 130 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 70 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 139 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 114 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 173 32 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 119 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 163 112 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 51 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 54 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 149 32 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 151 113 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 149 75 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 149 2 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 157 66 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 163 122 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
  · exact (OMA.brocard_mod _ m 173 105 (by norm_num) h (by decide +kernel) (by decide +kernel)).elim
