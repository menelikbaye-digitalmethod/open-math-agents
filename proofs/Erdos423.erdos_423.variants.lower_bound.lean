import FormalConjectures.ErdosProblems.«423»

open Erdos423 Finset Filter Asymptotics

lemma L0 (i j c : ℕ) (hij : i ≤ j) :
    2 * (∑ l ∈ Ico i j, (l+c)) + (i+c-1)*(i+c) = (j+c-1)*(j+c) := by
  rw [sum_Ico_add' (fun n : ℕ => n)]
  have := sum_range_add_sum_Ico (fun n : ℕ => n) (Nat.add_le_add_right hij c)
  nlinarith only [this, sum_range_id_mul_two (i+c), sum_range_id_mul_two (j+c)]

lemma L1 {d m : ℕ} (hd : 1 < d) (hm : d ∣ 2 ^ m) :
    Even d := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  cases k with
  | zero => simp at hd
  | succ k =>
      refine ⟨2 ^ k, ?_⟩
      rw [pow_succ]
      omega

lemma L2 {x y A B : ℕ}
    (hxy : x ≠ y) (hA : A < x) (hB : B < x) (h : x ^ 2 + A = y ^ 2 + B) :
    False := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hs : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · have hs : y ^ 2 ≤ (x - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have heq : x - 1 + 1 = x := by omega
    nlinarith [congrArg (· * (x-1)) heq]

lemma L3 {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
    (d c : ℕ) (hN : 256 ≤ (2 : ℕ) ^ d) (hc : c ≤ 2 ^ d)
    (h9 : ∀ n, 2 ^ d ≤ n → n ≤ (2 ^ d) ^ 8 → a n = n + c) : False := by
  let N : ℕ := 2 ^ d
  change 256 ≤ N at hN
  change c ≤ N at hc
  change ∀ n, N ≤ n → n ≤ N ^ 8 → a n = n + c at h9
  have hN2 : N ≤ N^2 := Nat.le_self_pow (by decide) _

  let S := ∑ l ∈ Ico 1 N, a l
  let z := N + c - 1
  let m := 6 + 2 * d
  let t := 2 ^ m
  let P := 2 ^ (2 * m + 1)
  have ht : t = 64 * N ^ 2 := by
    dsimp [t, m, N]
    rw [pow_add, ← pow_mul, Nat.mul_comm 2 d]
    norm_num
  have hP : P = 2 * t ^ 2 := by
    dsimp [P, t]
    rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hPt : 4 * t ≤ P := by
    rw [ht] at hP ⊢
    nlinarith [sq_nonneg (N ^ 2 - 1)]
  have hNP : N+c ≤ P := by rw [ht] at hPt; omega
  have hS : S ≤ 2 * N ^ 2 := by
    have haN := h9 N le_rfl (Nat.le_self_pow (by decide) _)
    calc
      S ≤ ∑ l ∈ Ico 1 N, (N + c) := by
        apply Finset.sum_le_sum
        intro l hl
        have h := (mem_Ico.mp hl)
        rw [← haN]
        exact ((ha.lt_iff_lt h.1 (by omega)).2 h.2).le
      _ ≤ N * (N + c) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 2 * N ^ 2 := by
        calc
          N * (N + c) ≤ N * (2 * N) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * N ^ 2 := by ring
  have h0 : (2 * z + 1) ^ 2 < 4 * t := by
    have hz : 2 * z + 1 ≤ 4 * N := by dsimp [z]; omega
    have hb := Nat.pow_le_pow_left hz 2
    rw [ht]
    nlinarith
  have hblocks : 8 * S < 4 * t := by rw [ht]; omega
  have hSP : S < P := by omega
  have hbound : P ≤ N ^ 8 := by
    have hs : 8192 ≤ N ^ 4 := (by decide : 8192 ≤ (256 : ℕ) ^ 4).trans
      (Nat.pow_le_pow_left hN 4)
    calc
      P = 8192 * N ^ 4 := by rw [hP, ht]; ring
      _ ≤ N ^ 4 * N ^ 4 := Nat.mul_le_mul_right _ hs
      _ = N ^ 8 := by rw [← pow_add]

  
  have h1 := (ha.2.2 (P - c) (by omega)).1
  rw [h9 _ (by omega) (by omega), Nat.sub_add_cancel (by omega : c ≤ P)] at h1
  obtain ⟨i, j, hi, hij, hjbound, heq⟩ := h1
  rw [← Finset.Ico_succ_right_eq_Icc] at heq
  change P = ∑ l ∈ Ico i (j + 1), a l at heq

  have hj : N ≤ j := by
    by_contra! h
    have h2 : Ico i (j + 1) ⊆ Ico 1 N := by
      intro l hl
      simp only [mem_Ico] at hl ⊢
      omega
    have hle : (∑ l ∈ Ico i (j + 1), a l) ≤ S := Finset.sum_le_sum_of_subset h2
    omega

  have h3 (k : ℕ) (hk : N ≤ k) (hkj : k ≤ j + 1) :
      2 * (∑ l ∈ Ico k (j + 1), a l) + (k + c - 1) * (k + c) =
        (j + c) * (j + c + 1) := by
    rw [sum_congr rfl fun l hl => h9 l (hk.trans (mem_Ico.mp hl).1)
      (by have := (mem_Ico.mp hl).2; omega)]
    convert L0 k (j+1) c hkj using 1
    congr 1 <;> omega

  by_cases hNi : N ≤ i
  · have hformula := h3 i hNi (by omega)
    rw [← heq] at hformula
    have h4 : j + 1 - i + i = j + 1 := by omega
    have h5 : i + c - 1 + 1 = i + c := by omega
    have h6 : (j + 1 - i) * (i + j + 2 * c) = 2 * P := by
      nlinarith [congrArg (· * (i+j+2*c)) h4,
        congrArg (· * (i+c)) h5]
    have h7 : 2 * P = 2 ^ (2 * m + 1 + 1) := by simp [P, pow_succ, mul_comm]
    rw [h7] at h6
    obtain ⟨p, hp⟩ := L1
      (d := j + 1 - i) (by omega) ⟨_, h6.symm⟩
    obtain ⟨q, hq⟩ := L1
      (d := i + j + 2 * c) (by omega) ⟨_, h6.symm.trans (mul_comm _ _)⟩
    omega
  · let A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsplit : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]
      rw [Finset.sum_Ico_consecutive _ (by omega : i ≤ N) (by omega : N ≤ j + 1)]
      exact heq.symm
    have hz : N + c = z + 1 := by dsimp [z]; omega
    have hformula := h3 N (le_refl _) (by omega)
    change 2 * (∑ l ∈ Ico N (j + 1), a l) + z * (N + c) =
      (j + c) * (j + c + 1) at hformula
    rw [hz] at hformula
    have h8 : (4 * t) ^ 2 + (2 * z + 1) ^ 2 =
        (2 * (j + c) + 1) ^ 2 + 8 * A := by nlinarith
    apply L2 (x := 4 * t) (y := 2 * (j + c) + 1)
      (A := (2 * z + 1) ^ 2) (B := 8 * A)
    · omega
    · exact h0
    · omega
    · exact h8

def L4 (k : ℕ) : ℕ := 2 ^ (8 ^ (k + 1))

lemma L5 (k : ℕ) : L4 (k + 1) = L4 k ^ 8 := by
  unfold L4
  rw [pow_succ (8 : ℕ) (k + 1), pow_mul]

lemma L6 (k : ℕ) : L4 k + 1 ≤ L4 (k + 1) := by
  have hp : 2 ≤ L4 k := by
    change 2 ≤ (2 : ℕ) ^ (8 ^ (k + 1))
    exact Nat.le_self_pow (by positivity) _
  rw [L5]
  have hsq : L4 k + 1 ≤ L4 k ^ 2 := by
    have hm := Nat.mul_le_mul_left (L4 k) hp
    rw [pow_two]
    omega
  exact hsq.trans (Nat.pow_le_pow_right (by omega) (by decide))

lemma L7 : Monotone L4 :=
  monotone_nat_of_le_succ fun k => (Nat.le_succ _).trans (L6 k)

lemma L8 (k : ℕ) : 256 ≤ L4 k ∧ k + 1 ≤ L4 k := by
  refine ⟨(show 256 ≤ L4 0 by decide).trans (L7 (Nat.zero_le _)), ?_⟩
  induction k with
  | zero => decide
  | succ k ih => have := L6 k; omega

lemma L9 {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (k : ℕ) :
    k ≤ a (L4 k) - L4 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hN := (L8 k).1
    have hk : k ≤ L4 k := (Nat.le_succ k).trans (L8 k).2
    by_contra! h
    have h9 (n : ℕ) (hn : L4 k ≤ n) (hn' : n ≤ L4 k ^ 8) : a n = n + k := by
      rw [← L5] at hn'
      have hlo := erdos_423.variants.nondecreasing a ha (L4 k) n (by omega) hn
      have hhi := erdos_423.variants.nondecreasing a ha n (L4 (k + 1)) (by omega) hn'
      have hle := ha.le_apply n (by omega)
      omega
    exact L3 ha (8 ^ (k + 1)) k hN hk h9

lemma L10 (k : ℕ) :
    Real.log (Real.log (L4 k : ℝ)) =
      (k + 1 : ℝ) * Real.log 8 + Real.log (Real.log 2) := by
  have h10 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (0 : ℝ) < 8 ^ (k + 1) := by positivity
  simp only [L4, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul hp.ne' h10.ne', Real.log_pow]
  simp

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.lower_bound := by
  intro a ha
  let C : ℝ := 3 * Real.log 8 + |Real.log (Real.log 2)|
  have h11 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (L4 1)] with n hn
  have hex : ∃ t, n < L4 t := ⟨n, by have := (L8 n).2; omega⟩
  let m := Nat.find hex
  have hm : n < L4 m := Nat.find_spec hex
  have hm1 : 1 < m := by
    by_contra! h
    have := L7 h
    omega
  let k := m - 1
  have hk : 1 ≤ k := by omega
  have hmk : k + 1 = m := by omega
  have hkn : L4 k ≤ n := le_of_not_gt (Nat.find_min hex (by omega : k < m))
  have hnu : n < L4 (k + 1) := by rwa [hmk]
  have hN := (L8 1).1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have h12 : 1 ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hn3)
    simpa using h
  have h13 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg h12
  have hu : Real.log (Real.log n) < Real.log (Real.log (L4 (k + 1) : ℝ)) :=
    Real.log_lt_log (by linarith) (Real.log_lt_log (by linarith) (by exact_mod_cast hnu))
  rw [L10, Nat.cast_add, Nat.cast_one] at hu
  have hstep := erdos_423.variants.nondecreasing a ha (L4 k) n
    (by have := (L8 k).1; omega) hkn
  have h14 : (k : ℝ) ≤ (a n : ℝ) - n := by
    have h15 : k + n ≤ a n := by
      have := L9 ha k
      have := ha.le_apply n (by omega)
      omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h15)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (a n : ℝ) - n ≥ 0 := (by positivity : (0 : ℝ) ≤ k).trans h14
  rw [Real.norm_of_nonneg h13, Real.norm_of_nonneg hr]
  calc
    _ ≤ C * (k : ℝ) := by
      dsimp [C]
      nlinarith [le_abs_self (Real.log (Real.log 2)),
        mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) h11,
        mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (abs_nonneg (Real.log (Real.log 2)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left h14 hC
