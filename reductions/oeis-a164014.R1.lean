import OMAStatements.S_oeis_a164014

-- Reduction oeis-a164014.R1 of A164014: Numbers k for which the Hurwitz equation (x1)^2 + (x2)^2 + ... + (xn)^2 = z * x1 * x2 * ... * xk has solutions only for z = k.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (a fixed tuple of entries a_1, ..., a_m padded with k - m ones gives the sum of
-- squares k - m + sum a_i^2 and the product prod a_i, so it gives a second value of z on a
-- whole residue class of k):
-- * k - 1 composite, k - 1 = d * e with d, e at least 2: the tuple (d) gives z = d + e, not k.
--   So every term k at least 4 has k - 1 prime, hence k is even.
-- * k = 2 mod 4: the tuple (2, 2) gives z = (k + 6) / 4.
-- * k = 2 mod 9: the tuple (3, 3) gives z = (k + 16) / 9.
-- * k = 4 mod 16: (2, 2, 2, 2).  k = 8 mod 32: (2, 2, 2, 4).
-- * k = 28 mod 64: (2, 2, 4, 4).  k = 56 mod 64: (2, 2, 2, 8).
-- Left open: k - 1 prime, k not 2 mod 9, and k in one of the 2-adic classes
-- 12 mod 16 (but not 28 mod 64), 0 mod 16, or 24 mod 64.
-- The known terms 12, 60, 108, 972, 1020 lie in H1; 32, 48, 240, 384, 480, 608, 2688 in H2;
-- 24, 984 in H3.

namespace OMA.R_oeis_a164014_R1

open OMA.S_oeis_a164014

/-- Finitely many terms k with k - 1 prime, k = 12 mod 16, k not 28 mod 64, k not 2 mod 9. -/
def H1 : Prop :=
  {k : ℕ | (k - 1).Prime ∧ k % 16 = 12 ∧ k % 64 ≠ 28 ∧ k % 9 ≠ 2 ∧
    ∀ z : ℕ, OMA.S_oeis_a164014.HasSolution k z → z = k}.Finite

/-- Finitely many terms k with k - 1 prime, k = 0 mod 16, k not 2 mod 9. -/
def H2 : Prop :=
  {k : ℕ | (k - 1).Prime ∧ k % 16 = 0 ∧ k % 9 ≠ 2 ∧
    ∀ z : ℕ, OMA.S_oeis_a164014.HasSolution k z → z = k}.Finite

/-- Finitely many terms k with k - 1 prime, k = 24 mod 64, k not 2 mod 9. -/
def H3 : Prop :=
  {k : ℕ | (k - 1).Prime ∧ k % 64 = 24 ∧ k % 9 ≠ 2 ∧
    ∀ z : ℕ, OMA.S_oeis_a164014.HasSolution k z → z = k}.Finite

/-- A tuple `v` padded with `n` ones solves the equation in `m + n` variables. -/
lemma ofTuple {m : ℕ} (v : Fin m → ℕ) (hv : ∀ i, 0 < v i) (n z : ℕ)
    (h : ∑ i, v i ^ 2 + n = z * ∏ i, v i) : HasSolution (m + n) z := by
  refine ⟨Fin.append v (fun _ : Fin n => 1), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [hv j]
    · simp
  · rw [Fin.sum_univ_add, Fin.prod_univ_add]
    simpa using h

/-- If a padded tuple gives a value `z ≠ k`, then `k` is not a term. -/
lemma kill {m : ℕ} (k z : ℕ) (v : Fin m → ℕ) (hv : ∀ i, 0 < v i) (hm : m ≤ k)
    (h : ∑ i, v i ^ 2 + (k - m) = z * ∏ i, v i) (hz : z ≠ k) :
    ¬ ∀ z : ℕ, HasSolution k z → z = k := by
  intro ht
  have hs := ofTuple v hv (k - m) z h
  rw [Nat.add_sub_cancel' hm] at hs
  exact hz (ht z hs)

lemma pos2 : ∀ i, 0 < (![2, 2] : Fin 2 → ℕ) i := by decide
lemma pos33 : ∀ i, 0 < (![3, 3] : Fin 2 → ℕ) i := by decide
lemma pos2222 : ∀ i, 0 < (![2, 2, 2, 2] : Fin 4 → ℕ) i := by decide
lemma pos2224 : ∀ i, 0 < (![2, 2, 2, 4] : Fin 4 → ℕ) i := by decide
lemma pos2244 : ∀ i, 0 < (![2, 2, 4, 4] : Fin 4 → ℕ) i := by decide
lemma pos2228 : ∀ i, 0 < (![2, 2, 2, 8] : Fin 4 → ℕ) i := by decide

/-- Every term `k ≥ 4` has `k - 1` prime. -/
lemma prime_of_term (k : ℕ) (hk : 4 ≤ k) (ht : ∀ z : ℕ, HasSolution k z → z = k) :
    (k - 1).Prime := by
  by_contra hp
  obtain ⟨d, hd, hd2, hdl⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  obtain ⟨e, he⟩ := hd
  have he2 : 2 ≤ e := by
    by_contra hlt
    interval_cases e <;> omega
  refine kill k (d + e) ![d] (by intro i; fin_cases i; simp; omega) (by omega) ?_ ?_ ht
  · simp only [Fin.sum_univ_one, Fin.prod_univ_one, Matrix.cons_val_fin_one]
    rw [he]
    ring
  · intro hde
    have hk' : k = d * e + 1 := by omega
    nlinarith

/-- The residue-class kills, for a term `k ≥ 4`. -/
lemma classes (k : ℕ) (hk : 4 ≤ k) (ht : ∀ z : ℕ, HasSolution k z → z = k) :
    (k - 1).Prime ∧ k % 9 ≠ 2 ∧
      ((k % 16 = 12 ∧ k % 64 ≠ 28) ∨ k % 16 = 0 ∨ k % 64 = 24) := by
  have hp := prime_of_term k hk ht
  have hev : k % 2 = 0 := by
    by_contra hodd
    have h2 : 2 ∣ k - 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have h4 : k % 4 ≠ 2 := by
    intro hc
    refine kill k ((k + 6) / 4) ![2, 2] pos2 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_two, Fin.prod_univ_two]; omega
    · omega
  have h9 : k % 9 ≠ 2 := by
    intro hc
    refine kill k ((k + 16) / 9) ![3, 3] pos33 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_two, Fin.prod_univ_two]; omega
    · omega
  have h16 : k % 16 ≠ 4 := by
    intro hc
    refine kill k ((k + 12) / 16) ![2, 2, 2, 2] pos2222 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_four, Fin.prod_univ_four]; omega
    · omega
  have h32 : k % 32 ≠ 8 := by
    intro hc
    refine kill k ((k + 24) / 32) ![2, 2, 2, 4] pos2224 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_four, Fin.prod_univ_four]; omega
    · omega
  have h28 : k % 64 ≠ 28 := by
    intro hc
    refine kill k ((k + 36) / 64) ![2, 2, 4, 4] pos2244 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_four, Fin.prod_univ_four]; omega
    · omega
  have h56 : k % 64 ≠ 56 := by
    intro hc
    refine kill k ((k + 72) / 64) ![2, 2, 2, 8] pos2228 (by omega) ?_ ?_ ht
    · simp [Fin.sum_univ_four, Fin.prod_univ_four]; omega
    · omega
  exact ⟨hp, h9, by omega⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a164014.main := by
  intro h1 h2 h3
  refine ((((Set.finite_Iic 3).union h1).union h2).union h3).subset ?_
  intro k hk
  obtain ⟨_, ht⟩ : IsTerm k := hk
  by_cases hk4 : k ≤ 3
  · left; left; left; exact hk4
  obtain ⟨hp, h9, hc⟩ := classes k (by omega) ht
  rcases hc with ⟨ha, hb⟩ | ha | ha
  · left; left; right; exact ⟨hp, ha, hb, h9, ht⟩
  · left; right; exact ⟨hp, ha, h9, ht⟩
  · right; exact ⟨hp, ha, h9, ht⟩

end OMA.R_oeis_a164014_R1
