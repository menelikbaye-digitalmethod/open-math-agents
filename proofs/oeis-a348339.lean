import OMAStatements.S_oeis_a348339

namespace OMA.S_oeis_a348339

open Finset

/-! ## Step 1: Iteration of `step` and CRT decomposition -/

private lemma step_iterate (n x t : ℕ) (hx : x < 10 ^ n) :
    (step n)^[t] x = x ^ (2 ^ t) % 10 ^ n := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt hx]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, step, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private lemma coprime_two_five_pow (n : ℕ) : Nat.Coprime (2 ^ n) (5 ^ n) :=
  (by decide : Nat.Coprime 2 5).pow n n

private lemma ten_pow_eq (n : ℕ) : 10 ^ n = 2 ^ n * 5 ^ n := by
  rw [← mul_pow]; rfl

private lemma step_eq_iff_mod (n x j t : ℕ) (hx : x < 10 ^ n) :
    (step n)^[j] x = (step n)^[t] x ↔
      x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 2 ^ n] ∧ x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 5 ^ n] := by
  rw [step_iterate n x j hx, step_iterate n x t hx]
  change x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 10 ^ n] ↔ _
  rw [ten_pow_eq, Nat.modEq_and_modEq_iff_modEq_mul (coprime_two_five_pow n)]

private lemma le_two_pow_sub_two {n : ℕ} (hn : 4 ≤ n) : n ≤ 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : m + 1 + 4 - 2 = (m + 4 - 2) + 1 := by omega
    rw [h1, pow_succ]
    omega

/-! ## Step 2: Modulo `2 ^ n` orbit analysis -/

/-- For any odd `u` and odd `m ≥ 1`, `2 ^ n ∣ u ^ m - 1 ↔ 2 ^ n ∣ u - 1`. -/
private lemma two_pow_dvd_pow_sub_one_iff_of_odd {n u m : ℕ}
    (hu : Odd u) (hm : Odd m) :
    2 ^ n ∣ u ^ m - 1 ↔ 2 ^ n ∣ u - 1 := by
  have hu1 : 1 ≤ u := by rcases hu with ⟨k, rfl⟩; omega
  have hfac : u ^ m - 1 = (u - 1) * ∑ i ∈ Finset.range m, u ^ i := by
    zify [hu1, Nat.one_le_pow m u (by omega)]
    rw [mul_comm, geom_sum_mul]
  have hsum_odd : Odd (∑ i ∈ Finset.range m, u ^ i) := by
    have hmod : (∑ i ∈ Finset.range m, u ^ i) % 2 = m % 2 := by
      rw [Finset.sum_nat_mod]
      have h1 : ∀ i ∈ Finset.range m, u ^ i % 2 = 1 := by
        intro i _
        have : Odd (u ^ i) := hu.pow
        rcases this with ⟨k, hk⟩; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rcases hm with ⟨k, rfl⟩
    have : (∑ i ∈ Finset.range (2 * k + 1), u ^ i) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  have hcop : Nat.Coprime (2 ^ n) (∑ i ∈ Finset.range m, u ^ i) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
      rcases hsum_odd with ⟨k, hk⟩; rcases hd with ⟨q, hq⟩; omega)
  rw [hfac]
  exact hcop.dvd_mul_right

/-- For `n ≥ 3` and odd `x`, `2 ^ n ∣ x ^ (2 ^ (n - 2)) - 1`. -/
private lemma two_pow_dvd_odd_pow_two_pow {n x : ℕ} (hn : 3 ≤ n) (hx : Odd x) :
    2 ^ n ∣ x ^ (2 ^ (n - 2)) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  induction m with
  | zero =>
    rcases hx with ⟨k, rfl⟩
    change 8 ∣ (2 * k + 1) ^ 2 - 1
    have h1 : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
      have : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
      zify [this]; ring
    rw [h1]
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
  | succ m ih =>
    have hsub : m + 1 + 3 - 2 = (m + 3 - 2) + 1 := by omega
    rw [hsub, show 2 ^ (m + 3 - 2 + 1) = 2 ^ (m + 3 - 2) * 2 by rw [pow_succ], pow_mul]
    set y := x ^ (2 ^ (m + 3 - 2))
    have hy_odd : Odd y := hx.pow
    have hy1 : 1 ≤ y := by rcases hy_odd with ⟨k, hk⟩; omega
    have hsq : y ^ 2 - 1 = (y - 1) * (y + 1) := by
      zify [hy1, Nat.one_le_pow 2 y hy1]; ring
    have h2 : 2 ∣ y + 1 := by rcases hy_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    rw [hsq, pow_succ]
    exact mul_dvd_mul (ih (by omega)) h2

/-- Condition for `x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 2 ^ n]` when `j < t`. -/
private def ok2 (n x j : ℕ) : Prop :=
  if 2 ∣ x then 2 ^ n ∣ x ^ (2 ^ j) else 2 ^ n ∣ x ^ (2 ^ j) - 1

private lemma mod2_iff_ok2 {n x j t : ℕ} (hjt : j < t) :
    x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 2 ^ n] ↔ ok2 n x j := by
  have hle : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (le_of_lt hjt)
  have hlt : 2 ^ j < 2 ^ t := Nat.pow_lt_pow_right (by decide) hjt
  have hpow_le : x ^ (2 ^ j) ≤ x ^ (2 ^ t) := by
    cases x with
    | zero => simp
    | succ x' => exact Nat.pow_le_pow_right (Nat.succ_pos _) hle
  rw [Nat.modEq_iff_dvd' hpow_le]
  have hfac : x ^ (2 ^ t) - x ^ (2 ^ j) = x ^ (2 ^ j) * (x ^ (2 ^ t - 2 ^ j) - 1) := by
    cases x with
    | zero =>
      rw [Nat.zero_pow (by positivity), Nat.zero_pow (by positivity)]
      simp
    | succ x' =>
      have h1 : 1 ≤ (x' + 1) ^ (2 ^ t - 2 ^ j) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      zify [hpow_le, h1]
      rw [mul_sub, mul_one, ← pow_add, show 2 ^ j + (2 ^ t - 2 ^ j) = 2 ^ t by omega]
  rw [hfac]
  unfold ok2
  by_cases hev : 2 ∣ x
  · rw [if_pos hev]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hpow_pos : 1 ≤ x ^ (2 ^ t - 2 ^ j) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hx0)
      have h2_pow : 2 ∣ x ^ (2 ^ t - 2 ^ j) := dvd_pow hev (by omega)
      have hodd : Odd (x ^ (2 ^ t - 2 ^ j) - 1) := by
        rcases h2_pow with ⟨q, hq⟩
        refine ⟨q - 1, ?_⟩; omega
      have hcop : Nat.Coprime (2 ^ n) (x ^ (2 ^ t - 2 ^ j) - 1) := by
        apply Nat.Coprime.pow_left
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
          rcases hodd with ⟨k, hk⟩; rcases hd with ⟨q, hq⟩; omega)
      exact hcop.dvd_mul_right
  · rw [if_neg hev]
    have hx_odd : Odd x := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hev)
    have hcopx : Nat.Coprime (2 ^ n) (x ^ (2 ^ j)) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.pow_right
      exact Nat.prime_two.coprime_iff_not_dvd.mpr hev
    rw [hcopx.dvd_mul_left]
    have hsub : 2 ^ t - 2 ^ j = 2 ^ j * (2 ^ (t - j) - 1) := by
      have h1 : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, show j + (t - j) = t by omega]
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
    rw [hsub, pow_mul]
    have hm_odd : Odd (2 ^ (t - j) - 1) := by
      have h2 : 2 ∣ 2 ^ (t - j) := dvd_pow_self 2 (by omega)
      have hpos : 1 ≤ 2 ^ (t - j) := Nat.one_le_pow _ _ (by decide)
      rcases h2 with ⟨q, hq⟩
      exact ⟨q - 1, by omega⟩
    exact two_pow_dvd_pow_sub_one_iff_of_odd hx_odd.pow hm_odd

private lemma ok2_mono {n x j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (hok : ok2 n x j₁) : ok2 n x j₂ := by
  unfold ok2 at hok ⊢
  split_ifs at hok ⊢ with hev
  · exact dvd_trans hok (pow_dvd_pow x (Nat.pow_le_pow_right (by decide) h))
  · have hmul : 2 ^ j₂ = 2 ^ j₁ * 2 ^ (j₂ - j₁) := by rw [← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega]
    rw [hmul, pow_mul]
    have h1 : 1 ≤ x ^ (2 ^ j₁) := by
      have : x ≠ 0 := fun h0 => hev (h0 ▸ dvd_zero 2)
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero this)
    have hdvd : x ^ (2 ^ j₁) - 1 ∣ (x ^ (2 ^ j₁)) ^ (2 ^ (j₂ - j₁)) - 1 := by
      refine ⟨∑ i ∈ Finset.range (2 ^ (j₂ - j₁)), (x ^ (2 ^ j₁)) ^ i, ?_⟩
      zify [h1, Nat.one_le_pow (2 ^ (j₂ - j₁)) (x ^ (2 ^ j₁)) h1]
      rw [mul_comm, geom_sum_mul]
    exact dvd_trans hok hdvd

private lemma ok2_bound {n x : ℕ} (hn : 4 ≤ n) : ok2 n x (n - 2) := by
  unfold ok2
  split_ifs with hev
  · exact dvd_trans (pow_dvd_pow 2 (le_two_pow_sub_two hn)) (pow_dvd_pow_of_dvd hev _)
  · have hx_odd : Odd x := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hev)
    exact two_pow_dvd_odd_pow_two_pow (by omega) hx_odd

/-- Lifting lemma for `(2 ^ r + 1) ^ (2 ^ k)` when `r ≥ 2`. -/
private lemma two_pow_add_one_pow_two_pow (r k : ℕ) (hr : 2 ≤ r) :
    ∃ u : ℕ, Odd u ∧ (2 ^ r + 1) ^ (2 ^ k) = 1 + 2 ^ (r + k) * u := by
  induction k with
  | zero =>
    exact ⟨1, ⟨0, rfl⟩, by simp; omega⟩
  | succ k ih =>
    rcases ih with ⟨u, hu, heq⟩
    rw [pow_succ, pow_mul, heq]
    have hge : r + k + 1 ≤ 2 * (r + k) := by omega
    have hdiv : 2 ^ (r + k) * 2 ^ (r + k) = 2 ^ (r + k + 1) * 2 ^ (r + k - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    refine ⟨u + 2 ^ (r + k - 1) * u ^ 2, ?_, ?_⟩
    · have h2 : 2 ∣ 2 ^ (r + k - 1) := dvd_pow_self 2 (by omega)
      rcases hu with ⟨a, rfl⟩
      rcases h2 with ⟨b, hb⟩
      refine ⟨a + b * (2 * a + 1) ^ 2, ?_⟩
      rw [hb]; ring
    · calc (1 + 2 ^ (r + k) * u) ^ 2
          = 1 + 2 * 2 ^ (r + k) * u + (2 ^ (r + k) * 2 ^ (r + k)) * u ^ 2 := by ring
        _ = 1 + 2 ^ (r + (k + 1)) * u + 2 ^ (r + k + 1) * 2 ^ (r + k - 1) * u ^ 2 := by
            rw [hdiv, show r + (k + 1) = (r + k) + 1 by omega, pow_succ]; ring
        _ = 1 + 2 ^ (r + (k + 1)) * (u + 2 ^ (r + k - 1) * u ^ 2) := by
            rw [show r + (k + 1) = r + k + 1 by omega]; ring

/-- Every `μ ∈ [0, n - 2]` is realized as the exact threshold of `ok2 n x₂`! -/
private lemma exists_x2_exact {n μ : ℕ} (hn : 4 ≤ n) (hμ : μ ≤ n - 2) :
    ∃ x₂ : ℕ, ∀ j : ℕ, ok2 n x₂ j ↔ μ ≤ j := by
  by_cases h0 : μ = 0
  · subst h0
    refine ⟨1, fun j => ?_⟩
    simp [ok2]
  · by_cases h1 : μ = 1
    · subst h1
      refine ⟨2 ^ n - 1, fun j => ?_⟩
      have hpos : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ n by omega); simpa using this
      have hodd : ¬ (2 ∣ 2 ^ n - 1) := by
        have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        intro hd; rcases h2 with ⟨a, ha⟩; rcases hd with ⟨b, hb⟩; omega
      unfold ok2
      rw [if_neg hodd]
      constructor
      · intro hd
        by_contra hlt
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [pow_zero, pow_one] at hd
        have hge4 : 4 ≤ 2 ^ n := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ n by omega); simpa using this
        have hlt2 : 2 ^ n - 1 - 1 < 2 ^ n := by omega
        have hpos2 : 0 < 2 ^ n - 1 - 1 := by omega
        have := Nat.le_of_dvd hpos2 hd
        omega
      · intro hj1
        have hok1 : ok2 n (2 ^ n - 1) 1 := by
          unfold ok2; rw [if_neg hodd]
          have hsq : (2 ^ n - 1) ^ 2 - 1 = 2 ^ n * (2 ^ n - 2) := by
            have h1' : 1 ≤ (2 ^ n - 1) ^ 2 := Nat.one_le_pow 2 (2 ^ n - 1) (by omega)
            zify [hpos, h1', show 1 ≤ 2 ^ n by omega]; ring
          rw [show (2 : ℕ) ^ 1 = 2 by rfl, hsq]
          exact dvd_mul_right _ _
        have := ok2_mono hj1 hok1
        unfold ok2 at this; rwa [if_neg hodd] at this
    · -- `2 ≤ μ ≤ n - 2`: take `x₂ = 2 ^ (n - μ) + 1`!
      set r := n - μ
      have hr : 2 ≤ r := by omega
      refine ⟨2 ^ r + 1, fun j => ?_⟩
      have hodd : ¬ (2 ∣ 2 ^ r + 1) := by
        have h2 : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
        intro hd; rcases h2 with ⟨a, ha⟩; rcases hd with ⟨b, hb⟩; omega
      unfold ok2
      rw [if_neg hodd]
      rcases two_pow_add_one_pow_two_pow r j hr with ⟨u, hu, heq⟩
      rw [heq, Nat.add_sub_cancel_left]
      constructor
      · intro hd
        by_contra hlt
        have hrj : r + j < n := by omega
        have h2p : 2 ^ (r + j + 1) ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
        have hd' : 2 ^ (r + j + 1) ∣ 2 ^ (r + j) * u := dvd_trans h2p hd
        rw [pow_succ] at hd'
        have h2u : 2 ∣ u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (r + j))).mp hd'
        rcases hu with ⟨a, rfl⟩; rcases h2u with ⟨b, hb⟩; omega
      · intro hμj
        exact dvd_trans (pow_dvd_pow 2 (by omega : n ≤ r + j)) (dvd_mul_right _ _)

/-! ## Step 3: Modulo `5 ^ n` orbit analysis -/

/-- Lifting lemma for `(1 + 5 ^ r * u) ^ 5` when `r ≥ 1` and `¬ (5 ∣ u)`. -/
private lemma five_pow_lift {r u : ℕ} (hr : 1 ≤ r) (hu : ¬ 5 ∣ u) :
    ∃ u' : ℕ, ¬ 5 ∣ u' ∧ (1 + 5 ^ r * u) ^ 5 = 1 + 5 ^ (r + 1) * u' := by
  set A := 5 ^ r * u
  have h1 : (1 + A) ^ 5 = 1 + 5 * A + 10 * A ^ 2 + 10 * A ^ 3 + 5 * A ^ 4 + A ^ 5 := by ring
  have h5r : 5 ∣ 5 ^ r := dvd_pow_self 5 (by omega)
  have hA2 : 5 ^ (r + 1) * 5 ∣ 10 * A ^ 2 := by
    refine ⟨2 * 5 ^ (r - 1) * u ^ 2, ?_⟩
    have : 5 ^ (r + 1) * 5 * (2 * 5 ^ (r - 1) * u ^ 2) = 10 * (5 ^ r * 5 ^ r) * u ^ 2 := by
      have hpow : 5 ^ (r + 1) * 5 * 5 ^ (r - 1) = 5 ^ r * 5 ^ r * 5 := by
        rw [← pow_succ, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
      calc 5 ^ (r + 1) * 5 * (2 * 5 ^ (r - 1) * u ^ 2)
          = 2 * (5 ^ (r + 1) * 5 * 5 ^ (r - 1)) * u ^ 2 := by ring
        _ = 2 * (5 ^ r * 5 ^ r * 5) * u ^ 2 := by rw [hpow]
        _ = 10 * (5 ^ r * 5 ^ r) * u ^ 2 := by ring
    rw [this]; ring
  have hA3 : 5 ^ (r + 1) * 5 ∣ 10 * A ^ 3 := by
    have : 10 * A ^ 3 = (10 * A ^ 2) * A := by ring
    rw [this]; exact dvd_mul_of_dvd_left hA2 _
  have hA4 : 5 ^ (r + 1) * 5 ∣ 5 * A ^ 4 := by
    refine ⟨5 ^ (3 * r - 1) * u ^ 4, ?_⟩
    have hpow : 5 ^ (r + 1) * 5 * 5 ^ (3 * r - 1) = 5 * (5 ^ r) ^ 4 := by
      rw [← pow_succ, ← pow_add, ← pow_mul, ← pow_succ']
      congr 1; omega
    calc 5 * A ^ 4 = 5 * (5 ^ r) ^ 4 * u ^ 4 := by ring
      _ = 5 ^ (r + 1) * 5 * 5 ^ (3 * r - 1) * u ^ 4 := by rw [hpow]
      _ = 5 ^ (r + 1) * 5 * (5 ^ (3 * r - 1) * u ^ 4) := by ring
  have hA5 : 5 ^ (r + 1) * 5 ∣ A ^ 5 := by
    refine ⟨5 ^ (4 * r - 2) * u ^ 5, ?_⟩
    have hpow : 5 ^ (r + 1) * 5 * 5 ^ (4 * r - 2) = (5 ^ r) ^ 5 := by
      rw [← pow_succ, ← pow_add, ← pow_mul]
      congr 1; omega
    calc A ^ 5 = (5 ^ r) ^ 5 * u ^ 5 := by ring
      _ = 5 ^ (r + 1) * 5 * 5 ^ (4 * r - 2) * u ^ 5 := by rw [hpow]
      _ = 5 ^ (r + 1) * 5 * (5 ^ (4 * r - 2) * u ^ 5) := by ring
  have hsum : 5 ^ (r + 1) * 5 ∣ 10 * A ^ 2 + 10 * A ^ 3 + 5 * A ^ 4 + A ^ 5 :=
    dvd_add (dvd_add (dvd_add hA2 hA3) hA4) hA5
  rcases hsum with ⟨q, hq⟩
  refine ⟨u + 5 * q, ?_, ?_⟩
  · intro hd
    have h5u : 5 ∣ u := (Nat.dvd_add_left (dvd_mul_right 5 q)).mp hd
    exact hu h5u
  · rw [h1, show 1 + 5 * A + 10 * A ^ 2 + 10 * A ^ 3 + 5 * A ^ 4 + A ^ 5 =
        1 + 5 * A + (10 * A ^ 2 + 10 * A ^ 3 + 5 * A ^ 4 + A ^ 5) by ring, hq]
    have h5A : 5 * A = 5 ^ (r + 1) * u := by rw [pow_succ']; ring
    rw [h5A]; ring

private lemma five_pow_lift_iter (r u k : ℕ) (hr : 1 ≤ r) (hu : ¬ 5 ∣ u) :
    ∃ u' : ℕ, ¬ 5 ∣ u' ∧ (1 + 5 ^ r * u) ^ (5 ^ k) = 1 + 5 ^ (r + k) * u' := by
  induction k with
  | zero => exact ⟨u, hu, by simp⟩
  | succ k ih =>
    rcases ih with ⟨u₁, hu₁, heq⟩
    rw [pow_succ, pow_mul, heq]
    rcases five_pow_lift (show 1 ≤ r + k by omega) hu₁ with ⟨u₂, hu₂, heq₂⟩
    exact ⟨u₂, hu₂, by rwa [show r + k + 1 = r + (k + 1) by omega] at heq₂⟩

/-- `2 ^ (4 * 5 ^ k) = 1 + 5 ^ (k + 1) * u` with `¬ 5 ∣ u`. -/
private lemma two_pow_four_five_pow (k : ℕ) :
    ∃ u : ℕ, ¬ 5 ∣ u ∧ 2 ^ (4 * 5 ^ k) = 1 + 5 ^ (k + 1) * u := by
  rw [pow_mul]
  have h16 : (2 : ℕ) ^ 4 = 1 + 5 ^ 1 * 3 := by decide
  rw [h16]
  rcases five_pow_lift_iter 1 3 k le_rfl (by decide) with ⟨u, hu, heq⟩
  exact ⟨u, hu, by rwa [show 1 + k = k + 1 by omega] at heq⟩

private def lam : ℕ → ℕ
  | 0 => 1
  | s + 1 => 4 * 5 ^ s

private lemma lam_pos (s : ℕ) : 0 < lam s := by
  cases s with
  | zero => decide
  | succ s => unfold lam; positivity

/-- `orderOf (2 : ZMod (5 ^ s)) = lam s` for all `s`. -/
private lemma two_pow_dvd_iff_lam (s d : ℕ) :
    5 ^ s ∣ 2 ^ d - 1 ↔ lam s ∣ d := by
  cases s with
  | zero => simp [lam]
  | succ s' =>
    have : NeZero (5 ^ (s' + 1)) := ⟨by positivity⟩
    have hiff : ∀ k : ℕ, 5 ^ (s' + 1) ∣ 2 ^ k - 1 ↔ ((2 : ZMod (5 ^ (s' + 1))) ^ k = 1) := by
      intro k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rw [← Nat.modEq_iff_dvd' h1, ← ZMod.natCast_eq_natCast_iff]
      simp [eq_comm]
    rw [hiff d, orderOf_dvd_iff_pow_eq_one.symm]
    -- Show `orderOf (2 : ZMod (5 ^ (s' + 1))) = 4 * 5 ^ s'`
    set ord := orderOf (2 : ZMod (5 ^ (s' + 1)))
    have hpow_eq : (2 : ZMod (5 ^ (s' + 1))) ^ (4 * 5 ^ s') = 1 := by
      rw [← hiff]
      rcases two_pow_four_five_pow s' with ⟨u, _, heq⟩
      rw [heq, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
    have hdvd : ord ∣ 4 * 5 ^ s' := orderOf_dvd_of_pow_eq_one hpow_eq
    have hnot2 : ¬ (ord ∣ 2 * 5 ^ s') := by
      intro h2
      have h2eq : (2 : ZMod (5 ^ (s' + 1))) ^ (2 * 5 ^ s') = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp h2
      rw [← hiff] at h2eq
      have h5 : 5 ∣ 2 ^ (2 * 5 ^ s') - 1 := dvd_trans (dvd_pow_self 5 (Nat.succ_ne_zero _)) h2eq
      have hmod : 2 ^ (2 * 5 ^ s') % 5 = 4 := by
        rw [pow_mul]
        have h4 : (4 : ℕ) ^ (5 ^ s') % 5 = 4 := by
          have hodd : Odd (5 ^ s') := (by decide : Odd 5).pow
          rcases hodd with ⟨q, hq⟩
          rw [hq, pow_succ, pow_mul]
          have : (4 ^ 2) % 5 = 1 := by decide
          rw [Nat.mul_mod, Nat.pow_mod, this]
          simp
        simpa using h4
      have h1 : 1 ≤ 2 ^ (2 * 5 ^ s') := Nat.one_le_pow _ _ (by decide)
      omega
    have hnot5 : ∀ k, s' = k + 1 → ¬ (ord ∣ 4 * 5 ^ k) := by
      intro k hk h5
      have h5eq : (2 : ZMod (5 ^ (s' + 1))) ^ (4 * 5 ^ k) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp h5
      rw [← hiff] at h5eq
      rcases two_pow_four_five_pow k with ⟨u, hu, heq⟩
      rw [heq, Nat.add_sub_cancel_left, hk, show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ] at h5eq
      have h5u : 5 ∣ u := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ (k + 1))).mp h5eq
      exact hu h5u
    have hord_eq : ord = 4 * 5 ^ s' := by
      have hpos : 0 < ord := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_dvd_iff] at hdvd; exact (by positivity : 4 * 5 ^ s' ≠ 0) hdvd)
      have hfac_le := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hdvd
      have hv2_le : ord.factorization 2 ≤ 2 := by
        have h1 := hfac_le 2
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
        simp at h1; exact h1
      have hv5_le : ord.factorization 5 ≤ s' := by
        have h1 := hfac_le 5
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
        simp at h1; exact h1
      have hv_other : ∀ q, q ≠ 2 → q ≠ 5 → ord.factorization q = 0 := by
        intro q hq2 hq5
        have h1 := hfac_le q
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
        simp [hq2, hq5] at h1
        exact h1
      have hv2_eq : ord.factorization 2 = 2 := by
        by_contra hne
        have hle1 : ord.factorization 2 ≤ 1 := by omega
        apply hnot2
        rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
        intro q
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (2 : ℕ) = 2 ^ 1 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
        by_cases hq2 : q = 2
        · subst hq2; simp; omega
        · by_cases hq5 : q = 5
          · subst hq5; simp; exact hv5_le
          · rw [hv_other q hq2 hq5]; omega
      have hv5_eq : ord.factorization 5 = s' := by
        by_contra hne
        have hlt : ord.factorization 5 < s' := by omega
        obtain ⟨k, hk⟩ : ∃ k, s' = k + 1 := ⟨s' - 1, by omega⟩
        apply hnot5 k hk
        rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
        intro q
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
        by_cases hq2 : q = 2
        · subst hq2; simp; exact hv2_le
        · by_cases hq5 : q = 5
          · subst hq5; simp; omega
          · rw [hv_other q hq2 hq5]; omega
      apply Nat.eq_of_factorization_eq (by omega) (by positivity)
      intro q
      rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
      by_cases hq2 : q = 2
      · subst hq2; simp [hv2_eq]
      · by_cases hq5 : q = 5
        · subst hq5; simp [hv5_eq]
        · simp [hq2, hq5, hv_other q hq2 hq5]
    rw [hord_eq]; rfl

/-- For `5 ∤ x`, characterize `x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 5 ^ n]` for `j < t`. -/
private lemma mod5_coprime_params {n x : ℕ} (hn : 1 ≤ n) (hx : ¬ 5 ∣ x) :
    ∃ e s : ℕ, e ≤ 2 ∧ s ≤ n - 1 ∧
      ∀ j t : ℕ, j < t →
        (x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 5 ^ n] ↔ e ≤ j ∧ lam s ∣ (t - j)) := by
  have : NeZero (5 ^ n) := ⟨by positivity⟩
  set u : ZMod (5 ^ n) := (x : ZMod (5 ^ n))
  have hcop : Nat.Coprime x (5 ^ n) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hx).symm.pow_right n
  have hunit : IsUnit u := (ZMod.isUnit_iff_coprime x (5 ^ n)).mpr hcop
  have hphi : (5 ^ n).totient = 4 * 5 ^ (n - 1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) hn]; ring
  have hpow_phi : u ^ (4 * 5 ^ (n - 1)) = 1 := by
    rw [← hphi]
    rcases hunit with ⟨u', hu'⟩
    rw [← hu', ← Units.val_pow_eq_pow_val, ZMod.pow_totient u', Units.val_one]
  set ord := orderOf u
  have hdvd : ord ∣ 4 * 5 ^ (n - 1) := orderOf_dvd_of_pow_eq_one hpow_phi
  have hord_pos : 0 < ord := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, zero_dvd_iff] at hdvd; exact (by positivity : 4 * 5 ^ (n - 1) ≠ 0) hdvd)
  set e := ord.factorization 2
  set s := ord.factorization 5
  have hfac_le := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hdvd
  have he : e ≤ 2 := by
    have h1 := hfac_le 2
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
    simp at h1; exact h1
  have hs : s ≤ n - 1 := by
    have h1 := hfac_le 5
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
    simp at h1; exact h1
  have hord_eq : ord = 2 ^ e * 5 ^ s := by
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro q
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    by_cases hq2 : q = 2
    · subst hq2; simp [e]
    · by_cases hq5 : q = 5
      · subst hq5; simp [s]
      · simp [hq2, hq5]
        have h1 := hfac_le q
        rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two,
            Nat.Prime.factorization_pow (by decide : Nat.Prime 5)] at h1
        simp [hq2, hq5] at h1
        exact h1
  refine ⟨e, s, he, hs, fun j t hjt => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  change u ^ (2 ^ j) = u ^ (2 ^ t) ↔ _
  have hmul : u ^ (2 ^ t) = u ^ (2 ^ j) * u ^ (2 ^ t - 2 ^ j) := by
    rw [← pow_add, show 2 ^ j + (2 ^ t - 2 ^ j) = 2 ^ t by
      have : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (le_of_lt hjt); omega]
  rw [hmul]
  have hcancel : u ^ (2 ^ j) = u ^ (2 ^ j) * u ^ (2 ^ t - 2 ^ j) ↔ u ^ (2 ^ t - 2 ^ j) = 1 := by
    constructor
    · intro h
      have hu' : IsUnit (u ^ (2 ^ j)) := hunit.pow _
      rcases hu' with ⟨v, hv⟩
      have h1 : (v : ZMod (5 ^ n)) * 1 = (v : ZMod (5 ^ n)) * u ^ (2 ^ t - 2 ^ j) := by
        rw [mul_one, hv]; exact h
      exact ((Units.mul_right_inj v).mp h1).symm
    · intro h; rw [h, mul_one]
  rw [hcancel, ← orderOf_dvd_iff_pow_eq_one]
  change ord ∣ 2 ^ t - 2 ^ j ↔ _
  rw [hord_eq]
  have hsub : 2 ^ t - 2 ^ j = 2 ^ j * (2 ^ (t - j) - 1) := by
    have h1 : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, show j + (t - j) = t by omega]
    rw [h1, Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]
  have hcop_es : Nat.Coprime (2 ^ e) (5 ^ s) := (by decide : Nat.Coprime 2 5).pow e s
  have hsplit : 2 ^ e * 5 ^ s ∣ 2 ^ j * (2 ^ (t - j) - 1) ↔
      2 ^ e ∣ 2 ^ j * (2 ^ (t - j) - 1) ∧ 5 ^ s ∣ 2 ^ j * (2 ^ (t - j) - 1) :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
     fun ⟨h1, h2⟩ => hcop_es.mul_dvd_of_dvd_of_dvd h1 h2⟩
  rw [hsplit]
  have hm_odd : Odd (2 ^ (t - j) - 1) := by
    have h2 : 2 ∣ 2 ^ (t - j) := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ (t - j) := Nat.one_le_pow _ _ (by decide)
    rcases h2 with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
  have hcop2 : Nat.Coprime (2 ^ e) (2 ^ (t - j) - 1) := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
      rcases hm_odd with ⟨k, hk⟩; rcases hd with ⟨q, hq⟩; omega)
  have hcop5 : Nat.Coprime (5 ^ s) (2 ^ j) := (by decide : Nat.Coprime 5 2).pow s j
  rw [hcop2.dvd_mul_right, hcop5.dvd_mul_left,
      Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2), two_pow_dvd_iff_lam]

/-- For `5 ∣ x` and `n ≥ 4`, `x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 5 ^ n] ↔ 5 ^ n ∣ x ^ (2 ^ j)` for `j < t`. -/
private lemma mod5_dvd_params {n x : ℕ} (hn : 4 ≤ n) (hx : 5 ∣ x) :
    ∃ μ₅ : ℕ, μ₅ ≤ n - 2 ∧
      ∀ j t : ℕ, j < t → (x ^ (2 ^ j) ≡ x ^ (2 ^ t) [MOD 5 ^ n] ↔ μ₅ ≤ j) := by
  have hex : ∃ j, 5 ^ n ∣ x ^ (2 ^ j) :=
    ⟨n - 2, dvd_trans (pow_dvd_pow 5 (le_two_pow_sub_two hn)) (pow_dvd_pow_of_dvd hx _)⟩
  let μ₅ := Nat.find hex
  have hμ_spec : 5 ^ n ∣ x ^ (2 ^ μ₅) := Nat.find_spec hex
  have hμ_le : μ₅ ≤ n - 2 := Nat.find_min' hex
    (dvd_trans (pow_dvd_pow 5 (le_two_pow_sub_two hn)) (pow_dvd_pow_of_dvd hx _))
  refine ⟨μ₅, hμ_le, fun j t hjt => ?_⟩
  have hle : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (le_of_lt hjt)
  have hlt : 2 ^ j < 2 ^ t := Nat.pow_lt_pow_right (by decide) hjt
  have hpow_le : x ^ (2 ^ j) ≤ x ^ (2 ^ t) := by
    cases x with
    | zero => simp
    | succ x' => exact Nat.pow_le_pow_right (Nat.succ_pos _) hle
  rw [Nat.modEq_iff_dvd' hpow_le]
  have hfac : x ^ (2 ^ t) - x ^ (2 ^ j) = x ^ (2 ^ j) * (x ^ (2 ^ t - 2 ^ j) - 1) := by
    cases x with
    | zero =>
      rw [Nat.zero_pow (by positivity), Nat.zero_pow (by positivity)]
      simp
    | succ x' =>
      have h1 : 1 ≤ (x' + 1) ^ (2 ^ t - 2 ^ j) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      zify [hpow_le, h1]
      rw [mul_sub, mul_one, ← pow_add, show 2 ^ j + (2 ^ t - 2 ^ j) = 2 ^ t by omega]
  rw [hfac]
  have h5_iff : 5 ^ n ∣ x ^ (2 ^ j) * (x ^ (2 ^ t - 2 ^ j) - 1) ↔ 5 ^ n ∣ x ^ (2 ^ j) := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have h5p : 5 ∣ x ^ (2 ^ t - 2 ^ j) := dvd_pow hx (by omega)
      have hpos : 1 ≤ x ^ (2 ^ t - 2 ^ j) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hx0)
      have hcop : Nat.Coprime (5 ^ n) (x ^ (2 ^ t - 2 ^ j) - 1) := by
        apply Nat.Coprime.pow_left
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun hd => by
          rcases h5p with ⟨a, ha⟩; rcases hd with ⟨b, hb⟩; omega)
      exact hcop.dvd_mul_right
  rw [h5_iff]
  constructor
  · intro hd
    by_contra hlt'
    exact Nat.find_min hex (by omega) hd
  · intro hle'
    exact dvd_trans hμ_spec (pow_dvd_pow x (Nat.pow_le_pow_right (by decide) hle'))

/-- Realize `μ₅ = 0` and any `s ∈ [0, n - 1]` modulo `5 ^ n`! -/
private lemma exists_x5_exact {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n - 1) :
    ∃ x₅ : ℕ, ∀ j t : ℕ, j < t →
      (x₅ ^ (2 ^ j) ≡ x₅ ^ (2 ^ t) [MOD 5 ^ n] ↔ lam s ∣ (t - j)) := by
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨1, fun j t _ => ?_⟩
    simp [lam, Nat.ModEq.refl]
  · -- `1 ≤ s ≤ n - 1`: take `x₅ = 1 + 5 ^ (n - s)`!
    set r := n - s
    have hr : 1 ≤ r := by omega
    refine ⟨1 + 5 ^ r, fun j t hjt => ?_⟩
    have : NeZero (5 ^ n) := ⟨by positivity⟩
    have hnot5 : ¬ 5 ∣ 1 + 5 ^ r := by
      have h5 : 5 ∣ 5 ^ r := dvd_pow_self 5 (by omega)
      intro hd; rcases h5 with ⟨a, ha⟩; rcases hd with ⟨b, hb⟩; omega
    set u : ZMod (5 ^ n) := ((1 + 5 ^ r : ℕ) : ZMod (5 ^ n))
    have hcop : Nat.Coprime (1 + 5 ^ r) (5 ^ n) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot5).symm.pow_right n
    have hunit : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    -- Show `orderOf u = 5 ^ s`!
    have hpow_s : u ^ (5 ^ s) = 1 := by
      have h1 : (1 + 5 ^ r * 1) ^ (5 ^ s) ≡ 1 [MOD 5 ^ n] := by
        rcases five_pow_lift_iter r 1 s hr (by decide) with ⟨u', _, heq⟩
        rw [heq, show r + s = n by omega]
        apply Nat.ModEq.symm
        rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 5 ^ n * u'), Nat.add_sub_cancel_left]
        exact dvd_mul_right _ _
      simpa [u, ← ZMod.natCast_eq_natCast_iff] using h1
    have hnot_prev : u ^ (5 ^ (s - 1)) ≠ 1 := by
      intro h1
      have hmod : (1 + 5 ^ r * 1) ^ (5 ^ (s - 1)) ≡ 1 [MOD 5 ^ n] := by
        simpa [u, ← ZMod.natCast_eq_natCast_iff] using h1
      rcases five_pow_lift_iter r 1 (s - 1) hr (by decide) with ⟨u', hu', heq⟩
      rw [heq, show r + (s - 1) = n - 1 by omega] at hmod
      have hmod' := hmod.symm
      rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 5 ^ (n - 1) * u'), Nat.add_sub_cancel_left] at hmod'
      rw [show n = (n - 1) + 1 by omega, pow_succ] at hmod'
      have h5u : 5 ∣ u' := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ (n - 1))).mp hmod'
      exact hu' h5u
    have hord : orderOf u = 5 ^ s := by
      have hdvd : orderOf u ∣ 5 ^ s := orderOf_dvd_of_pow_eq_one hpow_s
      rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvd with ⟨k, hks, hkeq⟩
      by_cases hlt : k < s
      · exfalso
        apply hnot_prev
        rw [← orderOf_dvd_iff_pow_eq_one, hkeq]
        exact pow_dvd_pow 5 (by omega)
      · rw [hkeq, show k = s by omega]
    -- Now reduce `u ^ (2 ^ j) = u ^ (2 ^ t)`!
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
    change u ^ (2 ^ j) = u ^ (2 ^ t) ↔ _
    have hmul : u ^ (2 ^ t) = u ^ (2 ^ j) * u ^ (2 ^ t - 2 ^ j) := by
      rw [← pow_add, show 2 ^ j + (2 ^ t - 2 ^ j) = 2 ^ t by
        have : 2 ^ j ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (le_of_lt hjt); omega]
    rw [hmul]
    have hcancel : u ^ (2 ^ j) = u ^ (2 ^ j) * u ^ (2 ^ t - 2 ^ j) ↔ u ^ (2 ^ t - 2 ^ j) = 1 := by
      constructor
      · intro h
        rcases hunit.pow (2 ^ j) with ⟨v, hv⟩
        have h1 : (v : ZMod (5 ^ n)) * 1 = (v : ZMod (5 ^ n)) * u ^ (2 ^ t - 2 ^ j) := by
          rw [mul_one, hv]; exact h
        exact ((Units.mul_right_inj v).mp h1).symm
      · intro h; rw [h, mul_one]
    rw [hcancel, ← orderOf_dvd_iff_pow_eq_one, hord]
    have hsub : 2 ^ t - 2 ^ j = 2 ^ j * (2 ^ (t - j) - 1) := by
      have h1 : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, show j + (t - j) = t by omega]
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
    rw [hsub]
    have hcop5 : Nat.Coprime (5 ^ s) (2 ^ j) := (by decide : Nat.Coprime 5 2).pow s j
    rw [hcop5.dvd_mul_left, two_pow_dvd_iff_lam]

/-! ## Step 4: Exact description of `repeatTime` and its image `targetSet n` -/

private lemma repeatTime_eq_of_params {n x μ L : ℕ} (hL : 0 < L)
    (hiff : ∀ j t : ℕ, j < t → ((step n)^[j] x = (step n)^[t] x ↔ μ ≤ j ∧ L ∣ (t - j))) :
    repeatTime n x = μ + L := by
  unfold repeatTime
  apply IsLeast.csInf_eq
  refine ⟨⟨μ, by omega, (hiff μ (μ + L) (by omega)).mpr ⟨le_rfl, by simp⟩⟩, ?_⟩
  rintro t ⟨j, hjt, hstep⟩
  rcases (hiff j t hjt).mp hstep with ⟨hμj, hLdvd⟩
  have hpos : 0 < t - j := by omega
  have hle : L ≤ t - j := Nat.le_of_dvd hpos hLdvd
  omega

private def targetSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (n - 1) ∪
    (Finset.Icc 1 (n - 1)).biUnion (fun s => Finset.Icc (4 * 5 ^ (s - 1)) (4 * 5 ^ (s - 1) + (n - 2)))

private lemma image_repeatTime_eq_targetSet {n : ℕ} (hn : 4 ≤ n) :
    (Finset.range (10 ^ n)).image (repeatTime n) = targetSet n := by
  classical
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    -- Obtain `μ₂ ≤ n - 2`
    have hex2 : ∃ j, ok2 n x j := ⟨n - 2, ok2_bound hn⟩
    let μ₂ := Nat.find hex2
    have hμ₂_le : μ₂ ≤ n - 2 := Nat.find_min' hex2 (ok2_bound hn)
    have hμ₂_iff : ∀ j, ok2 n x j ↔ μ₂ ≤ j := fun j =>
      ⟨fun h => Nat.find_min' hex2 h, fun h => ok2_mono h (Nat.find_spec hex2)⟩
    by_cases h5 : 5 ∣ x
    · rcases mod5_dvd_params hn h5 with ⟨μ₅, hμ₅_le, hμ₅_iff⟩
      have hrt : repeatTime n x = max μ₂ μ₅ + 1 := by
        apply repeatTime_eq_of_params Nat.one_pos
        intro j t' hjt'
        rw [step_eq_iff_mod n x j t' hx, mod2_iff_ok2 hjt', hμ₂_iff, hμ₅_iff j t' hjt']
        simp
      rw [hrt]
      unfold targetSet
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rcases mod5_coprime_params (n := n) (by omega) h5 with ⟨e, s, he, hs, h5_iff⟩
      have hrt : repeatTime n x = max μ₂ e + lam s := by
        apply repeatTime_eq_of_params (lam_pos s)
        intro j t' hjt'
        rw [step_eq_iff_mod n x j t' hx, mod2_iff_ok2 hjt', hμ₂_iff, h5_iff j t' hjt']
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨max_le h1 h2, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h3⟩
      rw [hrt]
      have hmax_le : max μ₂ e ≤ n - 2 := by omega
      unfold targetSet
      cases s with
      | zero =>
        simp only [lam]
        exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      | succ s' =>
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨s' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simp only [lam, Nat.add_sub_cancel]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · -- Converse: every `t ∈ targetSet n` is realized via CRT!
    intro ht
    have hreal : ∀ (μ s : ℕ), μ ≤ n - 2 → s ≤ n - 1 →
        ∃ x < 10 ^ n, repeatTime n x = μ + lam s := by
      intro μ s hμ hs
      rcases exists_x2_exact hn hμ with ⟨x₂, hx₂⟩
      rcases exists_x5_exact (by omega : 1 ≤ n) hs with ⟨x₅, hx₅⟩
      let crt := Nat.chineseRemainder (coprime_two_five_pow n) x₂ x₅
      set x := crt.val % 10 ^ n
      have hxlt : x < 10 ^ n := Nat.mod_lt _ (by positivity)
      have hx_mod2 : x ≡ x₂ [MOD 2 ^ n] := by
        have h1 : x ≡ crt.val [MOD 2 ^ n] := by
          have : 2 ^ n ∣ 10 ^ n := by rw [ten_pow_eq]; exact dvd_mul_right _ _
          exact Nat.ModEq.of_dvd this (Nat.mod_modEq crt.val (10 ^ n))
        exact h1.trans crt.property.1
      have hx_mod5 : x ≡ x₅ [MOD 5 ^ n] := by
        have h1 : x ≡ crt.val [MOD 5 ^ n] := by
          have : 5 ^ n ∣ 10 ^ n := by rw [ten_pow_eq]; exact dvd_mul_left _ _
          exact Nat.ModEq.of_dvd this (Nat.mod_modEq crt.val (10 ^ n))
        exact h1.trans crt.property.2
      refine ⟨x, hxlt, ?_⟩
      apply repeatTime_eq_of_params (lam_pos s)
      intro j t' hjt'
      rw [step_eq_iff_mod n x j t' hxlt]
      have h2eq : x ^ (2 ^ j) ≡ x ^ (2 ^ t') [MOD 2 ^ n] ↔
          x₂ ^ (2 ^ j) ≡ x₂ ^ (2 ^ t') [MOD 2 ^ n] := by
        constructor
        · intro h; exact (hx_mod2.pow _).symm.trans (h.trans (hx_mod2.pow _))
        · intro h; exact (hx_mod2.pow _).trans (h.trans (hx_mod2.pow _).symm)
      have h5eq : x ^ (2 ^ j) ≡ x ^ (2 ^ t') [MOD 5 ^ n] ↔
          x₅ ^ (2 ^ j) ≡ x₅ ^ (2 ^ t') [MOD 5 ^ n] := by
        constructor
        · intro h; exact (hx_mod5.pow _).symm.trans (h.trans (hx_mod5.pow _))
        · intro h; exact (hx_mod5.pow _).trans (h.trans (hx_mod5.pow _).symm)
      rw [h2eq, h5eq, mod2_iff_ok2 hjt', hx₂, hx₅ j t' hjt']
    unfold targetSet at ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · rcases Finset.mem_Icc.mp h1 with ⟨ht1, htn⟩
      rcases hreal (t - 1) 0 (by omega) (Nat.zero_le _) with ⟨x, hx, hrt⟩
      exact ⟨x, hx, by rw [hrt, lam]; omega⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hts⟩
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsn⟩
      rcases Finset.mem_Icc.mp hts with ⟨ht1, ht2⟩
      rcases hreal (t - 4 * 5 ^ (s - 1)) s (by omega) hsn with ⟨x, hx, hrt⟩
      have hlam : lam s = 4 * 5 ^ (s - 1) := by
        cases s with | zero => omega | succ s' => rfl
      exact ⟨x, hx, by rw [hrt, hlam]; omega⟩

/-! ## Step 5: Maximum and recurrence for `countTimes n` -/

private lemma targetSet_greatest {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {t : ℕ | ∃ x < 10 ^ n, repeatTime n x = t} (4 * 5 ^ (n - 2) + (n - 2)) := by
  have hset : {t : ℕ | ∃ x < 10 ^ n, repeatTime n x = t} = (targetSet n : Set ℕ) := by
    ext t
    rw [Finset.mem_coe, ← image_repeatTime_eq_targetSet hn, Finset.mem_image]
    simp only [Finset.mem_range, Set.mem_ofPred_eq]
  rw [hset]
  constructor
  · rw [Finset.mem_coe]
    unfold targetSet
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    rw [show n - 1 - 1 = n - 2 by omega]
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  · intro t ht
    rw [Finset.mem_coe] at ht
    unfold targetSet at ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · rcases Finset.mem_Icc.mp h1 with ⟨_, htn⟩
      have : 1 ≤ 5 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    · rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hts⟩
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsn⟩
      rcases Finset.mem_Icc.mp hts with ⟨_, ht2⟩
      have : 5 ^ (s - 1) ≤ 5 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

private lemma sixteen_mul_five_pow_gt (k : ℕ) : k + 2 < 16 * 5 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]; omega

private lemma targetSet_subset_pred {n : ℕ} (hn : 5 ≤ n) :
    targetSet (n - 1) ⊆ targetSet n := by
  intro t ht
  unfold targetSet at ht ⊢
  rcases Finset.mem_union.mp ht with h1 | h2
  · rcases Finset.mem_Icc.mp h1 with ⟨a, b⟩
    exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨a, by omega⟩)
  · rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hts⟩
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsn⟩
    rcases Finset.mem_Icc.mp hts with ⟨a, b⟩
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    exact ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩

private lemma targetSet_card_diff {n : ℕ} (hn : 5 ≤ n) :
    (targetSet n).card = (targetSet (n - 1)).card + (n - 1) +
      ((Finset.Icc 1 (n - 2)).filter (fun s => n - 2 < 16 * 5 ^ (s - 1))).card := by
  set T1 := Finset.Icc (4 * 5 ^ (n - 2)) (4 * 5 ^ (n - 2) + (n - 2))
  set S_surv := (Finset.Icc 1 (n - 2)).filter (fun s => n - 2 < 16 * 5 ^ (s - 1))
  set T2 := S_surv.image (fun s => 4 * 5 ^ (s - 1) + (n - 2))
  have hdiff : targetSet n \ targetSet (n - 1) = T1 ∪ T2 := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_union, T1, T2, S_surv, Finset.mem_image,
        Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨htn, htnot⟩
      unfold targetSet at htn
      rcases Finset.mem_union.mp htn with h1 | h2
      · -- `t ∈ Icc 1 (n - 1)`: must be `t = n - 1`, which is ALREADY in `I_1` of `targetSet (n - 1)`!
        exfalso
        rcases Finset.mem_Icc.mp h1 with ⟨ht1, htle⟩
        apply htnot
        by_cases hlt : t ≤ n - 2
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
        · have hteq : t = n - 1 := by omega
          subst hteq
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
            Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hts⟩
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hsn⟩
        rcases Finset.mem_Icc.mp hts with ⟨ht1, ht2⟩
        by_cases hstop : s = n - 1
        · subst hstop
          left
          rw [show n - 1 - 1 = n - 2 by omega] at ht1 ht2
          exact ⟨ht1, ht2⟩
        · -- `1 ≤ s ≤ n - 2`: if `t ≤ 4 * 5^(s-1) + (n - 3)` it's in `targetSet (n - 1)`!
          have hteq : t = 4 * 5 ^ (s - 1) + (n - 2) := by
            by_contra hne
            apply htnot
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            exact ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩,
              Finset.mem_Icc.mpr ⟨ht1, by omega⟩⟩
          right
          refine ⟨s, ⟨⟨hs1, by omega⟩, ?_⟩, hteq.symm⟩
          by_contra hle16
          push Not at hle16
          apply htnot
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          -- Then `t = 4 * 5^(s-1) + (n - 2) ≥ 4 * 5^s`, so `t ∈ I_{s+1}` of `targetSet (n - 1)`?
          -- Wait: what if `s = n - 2`? For `s = n - 2`, `16 * 5^(n - 3) > n - 2`, impossible!
          have hs_lt : s < n - 2 := by
            by_contra hge
            have hseq : s = n - 2 := by omega
            have hgt := sixteen_mul_five_pow_gt (n - 3)
            rw [hseq, show n - 2 - 1 = n - 3 by omega] at hle16
            omega
          have hpow : 4 * 5 ^ s = 20 * 5 ^ (s - 1) := by
            calc 4 * 5 ^ s = 4 * 5 ^ ((s - 1) + 1) := by congr 2; omega
              _ = 20 * 5 ^ (s - 1) := by rw [pow_succ]; ring
          have hpos : 1 ≤ 5 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
          refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · rw [hteq, Nat.add_sub_cancel]; omega
          · rw [hteq, Nat.add_sub_cancel]; omega
    · rintro (⟨ht1, ht2⟩ | ⟨s, ⟨⟨hs1, hsn⟩, hlt16⟩, rfl⟩)
      · refine ⟨?_, ?_⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
            Finset.mem_Icc.mpr ⟨by rwa [show n - 1 - 1 = n - 2 by omega],
              by rwa [show n - 1 - 1 = n - 2 by omega]⟩⟩
        · intro hmem
          have hmax : t ≤ 4 * 5 ^ (n - 1 - 2) + (n - 1 - 2) := by
            have hg := (targetSet_greatest (n := n - 1) (by omega)).2
            have hset : {t : ℕ | ∃ x < 10 ^ (n - 1), repeatTime (n - 1) x = t} =
                (targetSet (n - 1) : Set ℕ) := by
              ext u; rw [Finset.mem_coe, ← image_repeatTime_eq_targetSet (by omega), Finset.mem_image]
              simp only [Finset.mem_range, Set.mem_ofPred_eq]
            rw [hset] at hg
            exact hg hmem
          have hpow : 4 * 5 ^ (n - 2) = 20 * 5 ^ (n - 3) := by
            calc 4 * 5 ^ (n - 2) = 4 * 5 ^ ((n - 3) + 1) := by congr 2; omega
              _ = 20 * 5 ^ (n - 3) := by rw [pow_succ]; ring
          have hgt := sixteen_mul_five_pow_gt (n - 3)
          rw [show n - 1 - 2 = n - 3 by omega] at hmax
          omega
      · refine ⟨?_, ?_⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          exact ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        · intro hmem
          unfold targetSet at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_Icc.mp h1 with ⟨_, hle⟩
            have : 1 ≤ 5 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          · rcases Finset.mem_biUnion.mp h2 with ⟨r, hr, htr⟩
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
            rcases Finset.mem_Icc.mp htr with ⟨ha, hb⟩
            by_cases hrs : r ≤ s
            · have : 5 ^ (r - 1) ≤ 5 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            · have hsr : s ≤ r - 1 := by omega
              have h5 : 5 ^ s ≤ 5 ^ (r - 1) := Nat.pow_le_pow_right (by decide) hsr
              have hpow : 4 * 5 ^ s = 20 * 5 ^ (s - 1) := by
                calc 4 * 5 ^ s = 4 * 5 ^ ((s - 1) + 1) := by congr 2; omega
                  _ = 20 * 5 ^ (s - 1) := by rw [pow_succ]; ring
              omega
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [T1, T2, S_surv, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter] at ht1 ht2
    rcases ht2 with ⟨s, ⟨⟨hs1, hsn⟩, hlt16⟩, rfl⟩
    have h5 : 5 ^ s ≤ 5 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 4 * 5 ^ s = 20 * 5 ^ (s - 1) := by
      calc 4 * 5 ^ s = 4 * 5 ^ ((s - 1) + 1) := by congr 2; omega
        _ = 20 * 5 ^ (s - 1) := by rw [pow_succ]; ring
    omega
  have hT1_card : T1.card = n - 1 := by
    simp only [T1, Nat.card_Icc]; omega
  have hT2_card : T2.card = S_surv.card := by
    apply Finset.card_image_of_injOn
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, S_surv, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
    have hpow_eq : 5 ^ (s₁ - 1) = 5 ^ (s₂ - 1) := by omega
    have hsub_eq := Nat.pow_right_injective (by decide : 1 < 5) hpow_eq
    omega
  have hsum := Finset.card_sdiff_add_card_eq_card (targetSet_subset_pred hn)
  rw [hdiff, Finset.card_union_of_disjoint hdisj, hT1_card, hT2_card] at hsum
  omega

private lemma ceil_logb_five_eq {n : ℕ} (hn : 5 ≤ n) :
    (((Finset.Icc 1 (n - 2)).filter (fun s => 16 * 5 ^ (s - 1) ≤ n - 2)).card : ℤ) =
      ⌈Real.logb 5 (((n : ℝ) - 1) / 16)⌉ := by
  set F := (Finset.Icc 1 (n - 2)).filter (fun s => 16 * 5 ^ (s - 1) ≤ n - 2)
  set c := F.card
  -- First show `F = Finset.Icc 1 c`!
  have hF_down : ∀ a b, 1 ≤ a → a ≤ b → b ∈ F → a ∈ F := by
    intro a b ha hab hb
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    have h5 : 5 ^ (a - 1) ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨⟨ha, by omega⟩, by omega⟩
  have hF_eq : F = Finset.Icc 1 c := by
    -- Every element of `F` is in `Icc 1 (n - 2)`, and `F` is downward closed from `1`, so `F = Icc 1 F.card`!
    by_cases hc0 : c = 0
    · rw [hc0]; simp [Finset.card_eq_zero.mp hc0]
    · have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      set m := F.max' hne
      have hm_mem : m ∈ F := Finset.max'_mem F hne
      have hsub : F = Finset.Icc 1 m := by
        ext x
        simp only [Finset.mem_Icc]
        constructor
        · intro hx
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
          exact ⟨hx1, Finset.le_max' F x hx⟩
        · rintro ⟨hx1, hxm⟩
          exact hF_down x m hx1 hxm hm_mem
      have hmc : m = c := by
        have := congrArg Finset.card hsub
        rw [Nat.card_Icc] at this
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
        omega
      rwa [hmc] at hsub
  have hc_le : c ≤ n - 2 := by
    calc c = F.card := rfl
      _ ≤ (Finset.Icc 1 (n - 2)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - 2 := by rw [Nat.card_Icc]; omega
  -- Prove upper bound: `n - 1 ≤ 16 * 5 ^ c`
  have hhi : n - 1 ≤ 16 * 5 ^ c := by
    by_contra hgt
    push Not at hgt
    have hc_lt : c < n - 2 := by
      by_contra hge
      have hceq : c = n - 2 := by omega
      have hbig := sixteen_mul_five_pow_gt (n - 2)
      rw [hceq] at hgt; omega
    have hc1_mem : c + 1 ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]; omega⟩
    rw [hF_eq, Finset.mem_Icc] at hc1_mem
    omega
  -- Prove lower bound in ℝ: `(c : ℝ) - 1 < Real.logb 5 (((n : ℝ) - 1) / 16) ≤ (c : ℝ)`
  have hpos_arg : (0 : ℝ) < ((n : ℝ) - 1) / 16 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h5gt1 : (1 : ℝ) < 5 := by norm_num
  have hlog_le : Real.logb 5 (((n : ℝ) - 1) / 16) ≤ (c : ℝ) := by
    rw [Real.logb_le_iff_le_rpow h5gt1 hpos_arg]
    rw [Real.rpow_natCast]
    have hhiR : ((n : ℝ) - 1) ≤ 16 * (5 : ℝ) ^ c := by
      have h1 : (n - 1 : ℕ) ≤ 16 * 5 ^ c := hhi
      have h2 : ((n - 1 : ℕ) : ℝ) ≤ ((16 * 5 ^ c : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at h2
      simpa using h2
    linarith
  have hlog_gt : (c : ℝ) - 1 < Real.logb 5 (((n : ℝ) - 1) / 16) := by
    rw [Real.lt_logb_iff_rpow_lt h5gt1 hpos_arg]
    by_cases hc0 : c = 0
    · rw [hc0]
      simp only [Nat.cast_zero, zero_sub]
      rw [show (-1 : ℝ) = -(1 : ℝ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_one]
      have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · have hc_mem : c ∈ F := by rw [hF_eq]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hlo : 16 * 5 ^ (c - 1) ≤ n - 2 := (Finset.mem_filter.mp hc_mem).2
      have hloR : 16 * (5 : ℝ) ^ (c - 1) < (n : ℝ) - 1 := by
        have h1 : 16 * 5 ^ (c - 1) < n - 1 := by omega
        have h2 : ((16 * 5 ^ (c - 1) : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at h2
        simpa using h2
      have hcR : (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      rw [hcR, Real.rpow_natCast]
      linarith
  symm
  rw [Int.ceil_eq_iff]
  exact ⟨by simpa using hlog_gt, by simpa using hlog_le⟩

private theorem main_proof :
    (∀ n : ℕ, 5 ≤ n →
      (countTimes n : ℤ) = (countTimes (n - 1) : ℤ) + 2 * (n : ℤ) - 3 -
        ⌈Real.logb 5 (((n : ℝ) - 1) / 16)⌉) ∧
    (∀ n : ℕ, 4 ≤ n →
      IsGreatest {t : ℕ | ∃ x < 10 ^ n, repeatTime n x = t}
        (4 * 5 ^ (n - 2) + (n - 2))) := by
  refine ⟨fun n hn => ?_, fun n hn => targetSet_greatest hn⟩
  unfold countTimes
  rw [image_repeatTime_eq_targetSet (by omega), image_repeatTime_eq_targetSet (by omega)]
  have hdiff := targetSet_card_diff hn
  have hcomp :
      ((Finset.Icc 1 (n - 2)).filter (fun s => n - 2 < 16 * 5 ^ (s - 1))).card +
      ((Finset.Icc 1 (n - 2)).filter (fun s => 16 * 5 ^ (s - 1) ≤ n - 2)).card = n - 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (n - 2))
      (p := fun s => 16 * 5 ^ (s - 1) ≤ n - 2)
    have heq : (Finset.Icc 1 (n - 2)).filter (fun s => ¬ 16 * 5 ^ (s - 1) ≤ n - 2) =
        (Finset.Icc 1 (n - 2)).filter (fun s => n - 2 < 16 * 5 ^ (s - 1)) := by
      ext s; simp only [Finset.mem_filter, not_le]
    rw [heq, Nat.card_Icc] at h1
    omega
  rw [← ceil_logb_five_eq hn]
  omega

end OMA.S_oeis_a348339

theorem OMA.solution : type_of% @OMA.S_oeis_a348339.main :=
  OMA.S_oeis_a348339.main_proof

