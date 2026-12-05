import OMAStatements.S_oeis_a167493

open OMA.S_oeis_a167493

private theorem gap_not_dvd {p j : ℕ} (lo : p < j) (hi : j < 3 * p) (mid : j ≠ 2 * p) :
    ¬ p ∣ j := by
  rintro ⟨k, rfl⟩
  have hk : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases k <;> omega

private theorem successor (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = step (n + 1) (a n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

-- With c - 1 and c + 1 prime, every gcd contribution in this interval
-- is one. The offset c survives to the endpoint m.
private theorem prime_gap (c n k : ℕ) {m v w : ℕ}
    (cert : n + k = m ∧ n + c = v ∧ m + c = w ∧
      7 ≤ c ∧ c + 3 ≤ n ∧ m ≤ 2 * c + 3 ∧ (c - 1).Prime ∧ (c + 1).Prime)
    (start : a n = v) : a m = w := by
  obtain ⟨rfl, rfl, rfl, hc, lo, hi, hp, hq⟩ := cert
  induction k with
  | zero => simpa using start
  | succ k ih =>
    change a (n + k + 1) = n + k + 1 + c
    rw [successor (n + k) (by omega), ih (by omega)]
    set j := n + k + 1
    have prev : n + k + c = j - 1 + c := by omega
    rw [prev]
    unfold step
    by_cases odd : j % 2 = 1
    · have h : j.gcd (c - 1) = 1 :=
        (hp.coprime_iff_not_dvd.mpr (gap_not_dvd (by omega) (by omega) (by omega))).symm
      rw [if_pos odd, show j - 1 + c = (c - 1) + j by omega, Nat.gcd_add_self_right, h]
      omega
    · have h : (j - 2).gcd (c + 1) = 1 :=
        (hq.coprime_iff_not_dvd.mpr (gap_not_dvd (by omega) (by omega) (by omega))).symm
      rw [if_neg odd, show j - 1 + c = (c + 1) + (j - 2) by omega, Nat.gcd_add_self_right, h]
      omega

-- Compute the short transitions between the certified prime gaps.
private def iterate : ℕ → ℕ → ℕ → ℕ
  | 0, _, value => value
  | k + 1, n, value => iterate k (n + 1) (step (n + 1) value)

private theorem iterate_eq (k n : ℕ) (hn : 1 ≤ n) :
    iterate k n (a n) = a (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate, ← successor n hn, ih (n + 1) (by omega)]
    congr 1
    omega

private theorem checkpoint (k : ℕ) {n m v w : ℕ} (indices : 1 ≤ n ∧ n + k = m)
    (start : a n = v) (finish : iterate k n v = w) : a m = w := by
  rw [← indices.2, ← iterate_eq _ _ indices.1, start, finish]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a167493.main) := by
  intro h
  have h0 : a 1 = 2 := rfl
  have h1 : a 9351 = 18693 := checkpoint 9350 (by decide) h0 (by decide +kernel)
  have h2 : a 18687 = 28029 := prime_gap 9342 9351 9336 (by norm_num) h1
  have h3 : a 19143 = 38283 := checkpoint 456 (by decide) h2 (by decide +kernel)
  have h4 : a 38283 = 57423 := prime_gap 19140 19143 19140 (by norm_num) h3
  have h5 : a 38572 = 77140 := checkpoint 289 (by decide) h4 (by decide +kernel)
  have h6 : a 77139 = 115707 := prime_gap 38568 38572 38567 (by norm_num) h5
  have h7 : a 77422 = 154840 := checkpoint 283 (by decide) h6 (by decide +kernel)
  have h8 : a 154839 = 232257 := prime_gap 77418 77422 77417 (by norm_num) h7
  have h9 : a 154881 = 309753 := checkpoint 42 (by decide) h8 (by decide +kernel)
  have h10 : a 309747 = 464619 := prime_gap 154872 154881 154866 (by norm_num) h9
  have h11 : a 310233 = 620463 := checkpoint 486 (by decide) h10 (by decide +kernel)
  have h12 : a 620463 = 930693 := prime_gap 310230 310233 310230 (by norm_num) h11
  have prev : a 620756 = 1241460 := checkpoint 293 (by decide) h12 (by decide +kernel)
  have next : a 620757 = 1241487 := checkpoint 1 (by decide) prev (by decide +kernel)
  have primeOrOne := h.1 620757 (by decide)
  unfold difference at primeOrOne
  rw [show 620757 - 1 = 620756 from rfl, next, prev] at primeOrOne
  exact (by decide : ¬ (1241487 - 1241460 = 1 ∨ Nat.Prime (1241487 - 1241460))) primeOrOne
