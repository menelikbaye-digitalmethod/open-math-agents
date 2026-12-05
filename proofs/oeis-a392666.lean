import OMAStatements.S_oeis_a392666

-- Problem: A392666: Triangle read by rows: T(n,k) (1 <= k <= n) given by T(n,1) = T(n,n) = 1, otherwise T(n,k) = (m*n-m*k+1)*T(n-1,k-1) + (m*k-m+1)*T(n-1,k), where m = -5.
-- Upstream: formal-conjectures statements/oeis-a392666.lean:0 (declaration OMA.S_oeis_a392666.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: both coefficients 1-5(n-k) and 6-5k are negative for 1 < k < n. So, by induction,
-- every row with n even is nonnegative and every row with n odd is nonpositive inside
-- (2 <= k <= n-1): an odd row is a negative combination of a nonnegative row, and an inner entry
-- 3 <= k <= n-2 of an even row is a negative combination of two inner entries of an odd row. The
-- two remaining entries of an even row are given exactly: 10*T(n,2) = 10*T(n,n-1) = (-4)^n + 14 - 10n
-- (induction from the recurrence), which is 4^n + 14 - 10n >= 0 for even n.

open OMA.S_oeis_a392666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392666.main := by
  have hrec : ∀ n k : ℕ, 1 < k → k < n + 1 →
      T (n + 1) k = (-5 * ((n : ℤ) + 1) + 5 * (k : ℤ) + 1) * T n (k - 1) +
        (-5 * (k : ℤ) + 5 + 1) * T n k := by
    intro n k h1 h2
    rw [T, if_neg (show ¬(k = 1 ∨ k = n + 1) by omega), if_pos (show 1 < k ∧ k < n + 1 from ⟨h1, h2⟩)]
  have hp : ∀ m : ℕ, 10 * m ≤ 4 ^ m + 14 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := m)
      rw [pow_succ]
      omega
  have hu : ∀ n : ℕ, 2 ≤ n → 10 * T n 2 = (-4 : ℤ) ^ n + 14 - 10 * (n : ℤ) ∧
      10 * T n (n - 1) = (-4 : ℤ) ^ n + 14 - 10 * (n : ℤ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [T]
    | succ n hn ih =>
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 : T n 1 = 1 := by simp [hm, T]
      have h2 : T n n = 1 := by simp [hm, T]
      have r1 := hrec n 2 (by norm_num) (by omega)
      have r2 := hrec n n (by omega) (by omega)
      constructor
      · rw [r1, show (2 : ℕ) - 1 = 1 from rfl, h1]
        push_cast
        linear_combination (-4 : ℤ) * ih.1
      · rw [show n + 1 - 1 = n by omega, r2, h2]
        push_cast
        linear_combination (-4 : ℤ) * ih.2
  have hc : ∀ n k : ℕ, 1 < k → k < n + 1 →
      -5 * ((n : ℤ) + 1) + 5 * (k : ℤ) + 1 ≤ 0 ∧ -5 * (k : ℤ) + 5 + 1 ≤ 0 := by
    intros
    omega
  have key : ∀ n : ℕ, (Even n → ∀ k : ℕ, 1 ≤ k → k ≤ n → 0 ≤ T n k) ∧
      (¬ Even n → ∀ k : ℕ, 2 ≤ k → k + 1 ≤ n → T n k ≤ 0) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ k _ _ => by omega, fun h => (h ⟨0, rfl⟩).elim⟩
    | succ n ih =>
      obtain ⟨ihE, ihO⟩ := ih
      constructor
      · intro he k h1 h2
        have hno : ¬ Even n := fun hn => (Nat.even_add_one.mp he) hn
        have hq : (10 : ℤ) * (n + 1) ≤ 4 ^ (n + 1) + 14 := by exact_mod_cast hp (n + 1)
        have hv := hu (n + 1)
        rcases (show k = 1 ∨ k = n + 1 ∨ k = 2 ∨ k = n ∨ (3 ≤ k ∧ k + 1 ≤ n) by omega) with
          hk | hk | hk | hk | hk
        · simp [hk, T]
        · simp [hk, T]
        · obtain ⟨h3, -⟩ := hv (by omega)
          rw [Even.neg_pow he] at h3
          push_cast at h3
          rw [hk]
          linarith
        · obtain ⟨-, h4⟩ := hv (by omega)
          rw [Even.neg_pow he] at h4
          push_cast at h4
          rw [hk]
          linarith
        · rw [hrec n k (by omega) (by omega)]
          obtain ⟨c1, c2⟩ := hc n k (by omega) (by omega)
          have a1 := ihO hno (k - 1) (by omega) (by omega)
          have a2 := ihO hno k (by omega) (by omega)
          nlinarith [mul_nonneg (neg_nonneg.mpr c1) (neg_nonneg.mpr a1),
            mul_nonneg (neg_nonneg.mpr c2) (neg_nonneg.mpr a2)]
      · intro ho k h1 h2
        have hev : Even n := by
          by_contra hn
          exact ho (Nat.even_add_one.mpr hn)
        rw [hrec n k (by omega) (by omega)]
        obtain ⟨c1, c2⟩ := hc n k (by omega) (by omega)
        have a1 := ihE hev (k - 1) (by omega) (by omega)
        have a2 := ihE hev k (by omega) (by omega)
        nlinarith [mul_nonneg (neg_nonneg.mpr c1) a1, mul_nonneg (neg_nonneg.mpr c2) a2]
  exact fun n k he => (key n).1 he k
