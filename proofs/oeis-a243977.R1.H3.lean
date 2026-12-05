import OMAReductions.R_oeis_a243977_R1

/-!
`a 77 = 0`: powers of `77` end in arbitrarily long runs of the digit `3`.

Write `R m` for the repunit of length `m`. We start from `77 ^ 163 ≡ 3333 (mod 10 ^ 4)` and
`77 ^ 500 = 1 + 10 ^ 4 * w₀` with `w₀ ≡ 3 (mod 10)`.

* Lifting: for `m ≥ 2`, `(1 + 10 ^ m * w) ^ 10 = 1 + 10 ^ (m + 1) * w'` with `w' ≡ w (mod 10)`.
  So for every `m ≥ 4` some `L > 0` has `77 ^ L = 1 + 10 ^ m * w` with `w ≡ 3 (mod 10)`.
* Step: if `77 ^ k ≡ 3 * R m (mod 10 ^ m)`, then
  `77 ^ (k + j * L) ≡ 77 ^ k + j * w * 77 ^ k * 10 ^ m (mod 10 ^ (m + 1))`. The last digit of `w * 77 ^ k`
  is `9`, so as `j` runs over `1, …, 10` the digit in position `m` takes every value, and one choice of `j`
  gives `77 ^ (k + j * L) ≡ 3 * R (m + 1) (mod 10 ^ (m + 1))`.

Hence every length `m ≥ 4` is attained (with exponent `k ≥ m`, so `77 ^ k ≥ 10 ^ (m - 1)`), the set of
lengths has no upper bound, and its supremum in `ℕ` is `0`.
-/

open OMA.S_oeis_a243977

theorem a243977_77_repunit_succ (m : ℕ) : repunit (m + 1) = 10 ^ m + repunit m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show 1 + 10 * repunit (m + 1) = 10 ^ (m + 1) + (1 + 10 * repunit m)
    rw [ih]
    ring

theorem a243977_77_nine_repunit (m : ℕ) : 9 * repunit m + 1 = 10 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show repunit (m + 1) = 1 + 10 * repunit m from rfl, pow_succ, ← ih]
    ring

/-- Raising `1 + 10 ^ m * w` to the tenth power gains one factor of `10` and keeps the next digit. -/
theorem a243977_77_lift (m w : ℕ) (hm : 2 ≤ m) :
    ∃ w', (1 + 10 ^ m * w) ^ 10 = 1 + 10 ^ (m + 1) * w' ∧ w' % 10 = w % 10 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
  refine ⟨w + 10 * (10 ^ t * w ^ 2 * (45 + 120 * (10 ^ (t + 2) * w) + 210 * (10 ^ (t + 2) * w) ^ 2
    + 252 * (10 ^ (t + 2) * w) ^ 3 + 210 * (10 ^ (t + 2) * w) ^ 4 + 120 * (10 ^ (t + 2) * w) ^ 5
    + 45 * (10 ^ (t + 2) * w) ^ 6 + 10 * (10 ^ (t + 2) * w) ^ 7 + (10 ^ (t + 2) * w) ^ 8)), ?_, ?_⟩
  · ring
  · exact Nat.add_mul_mod_self_left _ _ _

theorem a243977_77_period (n m0 L0 w0 : ℕ) (hm0 : 2 ≤ m0) (hL0 : 0 < L0)
    (h0 : n ^ L0 = 1 + 10 ^ m0 * w0) (m : ℕ) (hm : m0 ≤ m) :
    ∃ L w, 0 < L ∧ n ^ L = 1 + 10 ^ m * w ∧ w % 10 = w0 % 10 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨L0, w0, hL0, h0, rfl⟩
  | succ m hm ih =>
    obtain ⟨L, w, hL, hLw, hw⟩ := ih
    obtain ⟨w', h1, h2⟩ := a243977_77_lift m w (by omega)
    exact ⟨L * 10, w', by omega, by rw [pow_mul, hLw, h1], by rw [h2, hw]⟩

theorem a243977_77_binom (m w j : ℕ) :
    ∃ e, (1 + 10 ^ m * w) ^ j = 1 + j * (10 ^ m * w) + 10 ^ m * 10 ^ m * e := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨j * w ^ 2 + e + e * (10 ^ m * w), ?_⟩
    rw [pow_succ, he]
    ring

/-- One more digit: from a run of length `m` to a run of length `m + 1`. -/
theorem a243977_77_step (n d m k L w c : ℕ) (hm : 1 ≤ m) (hd : d < 10)
    (hk : n ^ k % 10 ^ m = d * repunit m) (hL : n ^ L = 1 + 10 ^ m * w)
    (hc : w % 10 * d % 10 = c)
    (hunit : ∀ r < 10, ∃ j < 11, 1 ≤ j ∧ (r + j * c) % 10 = d) :
    ∃ j, 1 ≤ j ∧ n ^ (k + j * L) % 10 ^ (m + 1) = d * repunit (m + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, hdiv⟩ : ∃ q, 10 ^ (t + 1) * q + d * repunit (t + 1) = n ^ k :=
    ⟨n ^ k / 10 ^ (t + 1), by rw [← hk]; exact Nat.div_add_mod _ _⟩
  have hA10 : n ^ k % 10 = d := by
    rw [← Nat.mod_mod_of_dvd (n ^ k) (dvd_pow_self 10 (Nat.succ_ne_zero t)), hk,
      show repunit (t + 1) = 1 + 10 * repunit t from rfl, mul_add, mul_one,
      show d * (10 * repunit t) = 10 * (d * repunit t) by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hd
  have hc10 : c < 10 := by rw [← hc]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨j, -, hj1, hj⟩ := hunit (q % 10) (Nat.mod_lt _ (by norm_num))
  refine ⟨j, hj1, ?_⟩
  obtain ⟨e, he⟩ := a243977_77_binom (t + 1) w j
  have hX : (q + j * (w * n ^ k)) % 10 = d := by
    have h2 : w * n ^ k ≡ c [MOD 10] := by
      show w * n ^ k % 10 = c % 10
      rw [Nat.mul_mod, hA10, hc, Nat.mod_eq_of_lt hc10]
    have h3 : (q + j * (w * n ^ k)) % 10 = (q % 10 + j * c) % 10 :=
      Nat.ModEq.add (Nat.mod_modEq q 10).symm (Nat.ModEq.mul_left j h2)
    rw [h3]
    exact hj
  obtain ⟨Y, hY⟩ : ∃ Y, 10 * Y + d = q + j * (w * n ^ k) :=
    ⟨(q + j * (w * n ^ k)) / 10, by rw [← hX]; exact Nat.div_add_mod _ _⟩
  have hR : d * repunit (t + 1 + 1) < 10 ^ (t + 1 + 1) := by
    have h9 := a243977_77_nine_repunit (t + 1 + 1)
    have : d * repunit (t + 1 + 1) ≤ 9 * repunit (t + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have key : n ^ (k + j * L) =
      d * repunit (t + 1 + 1) + 10 ^ (t + 1 + 1) * (Y + 10 ^ t * (n ^ k * e)) := by
    rw [pow_add n k (j * L), pow_mul' n j L, hL, he, a243977_77_repunit_succ (t + 1)]
    apply Nat.cast_injective (R := ℤ)
    have hdiv' : (10 : ℤ) ^ (t + 1) * q + d * repunit (t + 1) = (n : ℤ) ^ k := by exact_mod_cast hdiv
    have hY' : (10 : ℤ) * Y + d = q + j * (w * (n : ℤ) ^ k) := by exact_mod_cast hY
    push_cast
    linear_combination (-1 : ℤ) * hdiv' - (10 : ℤ) ^ (t + 1) * hY'
  rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]

theorem a243977_77_runs (n d m0 k0 L0 w0 c : ℕ) (hd : d < 10) (hm0 : 2 ≤ m0) (hL0 : 0 < L0)
    (h0 : n ^ L0 = 1 + 10 ^ m0 * w0) (hk0 : m0 ≤ k0) (hrun0 : n ^ k0 % 10 ^ m0 = d * repunit m0)
    (hc : w0 % 10 * d % 10 = c)
    (hunit : ∀ r < 10, ∃ j < 11, 1 ≤ j ∧ (r + j * c) % 10 = d) (m : ℕ) (hm : m0 ≤ m) :
    ∃ k, m ≤ k ∧ n ^ k % 10 ^ m = d * repunit m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨k0, hk0, hrun0⟩
  | succ m hm ih =>
    obtain ⟨k, hk, hkm⟩ := ih
    obtain ⟨L, w, hL, hLw, hw⟩ := a243977_77_period n m0 L0 w0 hm0 hL0 h0 m hm
    obtain ⟨j, hj, hjm⟩ :=
      a243977_77_step n d m k L w c (by omega) hd hkm hLw (by rw [hw]; exact hc) hunit
    refine ⟨k + j * L, ?_, hjm⟩
    have : 0 < j * L := Nat.mul_pos (by omega) hL
    omega

theorem a243977_77_hasRun (m : ℕ) (hm : 4 ≤ m) : HasRun 77 m := by
  obtain ⟨k, hk, hkm⟩ := a243977_77_runs 77 3 4 163 500 ((77 ^ 500 - 1) / 10 ^ 4) 9
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide) m hm
  unfold HasRun
  refine ⟨by omega, k, 3, by omega, by norm_num, ?_, hkm⟩
  calc 10 ^ (m - 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 77 ^ k := Nat.pow_le_pow_left (by norm_num) k

theorem OMA.solution : OMA.R_oeis_a243977_R1.H3 := by
  unfold OMA.R_oeis_a243977_R1.H3 OMA.S_oeis_a243977.a
  apply Nat.sSup_of_not_bddAbove
  rintro ⟨B, hB⟩
  have h := hB (a243977_77_hasRun (B + 4) (by omega))
  omega
