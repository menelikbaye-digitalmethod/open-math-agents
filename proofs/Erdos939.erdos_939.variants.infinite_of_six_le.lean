import FormalConjectures.ErdosProblems.«939»

/-! With `k = r - 3`, `n = 2k`, `B = (4 ^ r + M)!` and `B ^ r = Y + 1`, use
`(Y + 2) ^ n = Y ^ n + ∑_{i<k} 2 * C(n, 2i+1) * (Y + 1) ^ (n - 2i - 1)`. Taking the even exponent
`n = 2r - 6 ≥ r` gives exactly `r - 3` odd terms, so no splitting is needed; `Y` is coprime to `B`,
the pieces are told apart by `Nat.log (Y + 1)`, and the sum exceeds the bound `M`.
Reused from the incumbent (credit @ldy985): the `(X + Y) ^ r - (X - Y) ^ r` odd-term identity, a
factorial base absorbing the primes of the binomial coefficients, the `u ^ r * w` fullness
argument and the bounded-above image argument for infinitude. -/

open Finset

lemma OMA.key (x : ℤ) (k : ℕ) : (x + 1) ^ (2 * k) = (x - 1) ^ (2 * k) +
    ∑ i ∈ range k, 2 * ((2 * k).choose (2 * i + 1) : ℤ) * x ^ (2 * k - (2 * i + 1)) := by
  have h : ∀ g : ℕ → ℤ, (∀ i, g (2 * i) = 0) → ∀ N,
      ∑ m ∈ range (2 * N + 1), g m = ∑ i ∈ range N, g (2 * i + 1) := by
    intro g hg N
    induction N with
    | zero => simpa using hg 0
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, show 2 * N + 1 + 1 = 2 * (N + 1) by ring, hg, add_zero]
  rw [add_comm x, sub_eq_neg_add x, add_pow, add_pow, ← sub_eq_iff_eq_add', ← sum_sub_distrib, h]
  · refine sum_congr rfl fun i _ => ?_
    simp [pow_succ, pow_mul]; ring
  · intro i
    simp [pow_mul]

theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.infinite_of_six_le := by
  intro r hr hfin
  obtain ⟨M, hM⟩ := (hfin.image fun S : Finset ℕ => ∑ s ∈ S, s).bddAbove
  obtain ⟨k, hk⟩ : ∃ k, k = r - 3 := ⟨_, rfl⟩
  have h4 : 2 * 2 ^ (2 * k) < 4 ^ r := by
    rw [← pow_succ', show 4 ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hB : 4 ^ r + M ≤ (4 ^ r + M).factorial := Nat.self_le_factorial _
  have hc : ∀ i < k, 0 < 2 * (2 * k).choose (2 * i + 1) ∧
      2 * (2 * k).choose (2 * i + 1) ∣ (4 ^ r + M).factorial ∧ 2 * (2 * k).choose (2 * i + 1) < 4 ^ r :=
    fun i hi => by
      have := Nat.choose_pos (show 2 * i + 1 ≤ 2 * k by omega)
      have := Nat.choose_le_two_pow (2 * k) (2 * i + 1)
      exact ⟨by omega, Nat.dvd_factorial (by omega) (by omega), by omega⟩
  generalize (4 ^ r + M).factorial = B at hB hc
  have hBr : B ≤ B ^ r := Nat.le_self_pow (by omega) B
  have := Nat.one_le_two_pow (n := 2 * k)
  obtain ⟨Y, hY⟩ : ∃ Y, B ^ r = Y + 1 := ⟨B ^ r - 1, by omega⟩
  have hY1 : Nat.Coprime Y (Y + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hYB : Nat.Coprime Y B := hY1.coprime_dvd_right (hY ▸ dvd_pow_self B (by omega))
  have hF : ∀ a b e, a ∣ b ^ e → r ≤ e → r.Full (a * b ^ e) := fun a b e h he p hp =>
    (pow_dvd_pow_of_dvd ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
      ((Nat.dvd_of_mem_primeFactors hp).trans (pow_add b e e ▸ mul_dvd_mul_right h _))) r).trans
      ((pow_dvd_pow b he).trans (dvd_mul_left _ _))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ i,
      f i = 2 * (2 * k).choose (2 * i + 1) * (Y + 1) ^ (2 * k - (2 * i + 1)) := ⟨_, fun _ => rfl⟩
  have hcop : ∀ i < k, Nat.Coprime Y (f i) := fun i hi => by
    rw [hf]; exact (hYB.coprime_dvd_right (hc i hi).2.1).mul_right (hY1.pow_right _)
  have hlog : ∀ i < k, Nat.log (Y + 1) (f i) = 2 * k - (2 * i + 1) := fun i hi => by
    have := hc i hi
    rw [hf]
    exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_mul_of_pos_left _ this.1)
      (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
  have hinj : Set.InjOn f (range k) := fun i hi j hj h => by
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := congrArg (Nat.log (Y + 1)) h
    rw [hlog i hi, hlog j hj] at this
    omega
  have hnot : Y ^ (2 * k) ∉ (range k).image f := fun h => by
    obtain ⟨i, hi, e⟩ := mem_image.1 h
    have := Nat.eq_one_of_dvd_coprimes (hcop i (mem_range.1 hi)) dvd_rfl
      (e ▸ dvd_pow_self Y (by omega))
    omega
  have hsum : ∑ s ∈ insert (Y ^ (2 * k)) ((range k).image f), s = (Y + 1 + 1) ^ (2 * k) := by
    rw [sum_insert hnot, sum_image hinj]
    simp only [hf]
    zify
    rw [OMA.key, add_sub_cancel_right]
  have hmem : insert (Y ^ (2 * k)) ((range k).image f) ∈ Erdos939.Erdos939Sums r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_range]; omega
    · exact Nat.eq_one_of_dvd_coprimes ((hcop 0 (by omega)).pow_left (2 * k))
        (gcd_dvd (mem_insert_self _ _))
        (gcd_dvd (mem_insert_of_mem (mem_image_of_mem f (mem_range.2 (by omega)))))
    · rw [hsum]; simpa using hF 1 (Y + 1 + 1) (2 * k) (one_dvd _) (by omega)
    · intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact ⟨pow_pos (by omega) _, by simpa using hF 1 Y (2 * k) (one_dvd _) (by omega)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
        have hi := mem_range.1 hi
        have := hc i hi
        rw [hf, ← hY, ← pow_mul]
        exact ⟨Nat.mul_pos this.1 (pow_pos (by omega) _), hF _ B _ (this.2.1.trans (dvd_pow_self B (Nat.mul_ne_zero
          (by omega) (by omega)))) (Nat.le_mul_of_pos_right r (by omega))⟩
  have := hM (Set.mem_image_of_mem _ hmem)
  have := Nat.le_self_pow (n := 2 * k) (by omega) (Y + 1 + 1)
  simp only [hsum] at *
  omega
