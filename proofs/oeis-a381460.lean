import OMAStatements.S_oeis_a381460
import Mathlib

-- Credit: @harryxo

namespace OMA.P_oeis_a381460

open OMA.S_oeis_a381460

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem power_gt_one {x n : ℕ} (hx : 1 < x) (hn : n ≠ 0) : 1 < x ^ n :=
  Nat.one_lt_pow hn hx

private theorem square_sub_one (x : ℕ) : x ^ 2 - 1 = (x + 1) * (x - 1) := by
  simpa using Nat.pow_two_sub_pow_two x 1

private theorem fourth_sub_one (x : ℕ) : x ^ 4 - 1 = (x ^ 2 + 1) * (x ^ 2 - 1) := by
  rw [show 4 = 2 * 2 by decide, pow_mul]
  simpa using Nat.pow_two_sub_pow_two (x ^ 2) 1

private theorem two_lte {x n : ℕ} (hx : 1 < x) (ho : ¬ 2 ∣ x) (hn : n ≠ 0) :
    padicValNat 2 ((x ^ n) ^ 2 - 1) - 1 =
      padicValNat 2 (x ^ 2 - 1) - 1 + padicValNat 2 n := by
  have h := padicValNat.pow_two_sub_one hx ho (n := n * 2) (by positivity)
    (even_two.mul_left n)
  have h₂ := padicValNat.pow_two_sub_one hx ho (n := 2) (by decide) even_two
  rw [pow_mul, padicValNat.mul hn (by decide), padicValNat_self] at h
  rw [padicValNat_self] at h₂
  have h₃ := padicValNat.pow_two_sub_one_ge hx ho (n := 2) (by decide) even_two
  omega

private theorem five_dvd_fourth_sub_one {x : ℕ} (hx : 1 < x) (h5 : ¬ 5 ∣ x) :
    5 ∣ x ^ 4 - 1 := by
  have hmod : x % 5 ≠ 0 := by omega
  have hm : x ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have hb : x % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases h : x % 5 <;> first | contradiction | decide
  have hp : 1 ≤ x ^ 4 := le_of_lt (power_gt_one hx (by decide))
  omega

private theorem five_lte {x n : ℕ} (hx : 1 < x) (h5 : ¬ 5 ∣ x) (hn : n ≠ 0) :
    padicValNat 5 ((x ^ n) ^ 4 - 1) = padicValNat 5 (x ^ 4 - 1) + padicValNat 5 n := by
  have hx4 : ¬ 5 ∣ x ^ 4 := fun h => h5 (Nat.prime_five.dvd_of_dvd_pow h)
  have h := padicValNat.pow_sub_pow (p := 5) (by decide) (power_gt_one hx (by decide : 4 ≠ 0))
    (five_dvd_fourth_sub_one hx h5) hx4 hn
  rw [← pow_mul, mul_comm 4 n, pow_mul] at h
  simpa using h

private theorem valuation_one {x : ℕ} (hp : x ≠ 0) (hd : 2 ∣ x) (hn : ¬ 4 ∣ x) :
    padicValNat 2 x = 1 := by
  have hl : 1 ≤ padicValNat 2 x := (padicValNat_dvd_iff_le hp).mp (by simpa using hd)
  have hu : ¬ 2 ≤ padicValNat 2 x := fun h => hn ((padicValNat_dvd_iff_le hp).mpr h)
  omega

private theorem two_val_split {x : ℕ} (hx : 1 < x) (ho : ¬ 2 ∣ x) :
    padicValNat 2 (x ^ 2 - 1) = padicValNat 2 (x + 1) + padicValNat 2 (x - 1) ∧
    (padicValNat 2 (x + 1) = 1 ∨ padicValNat 2 (x - 1) = 1) := by
  refine ⟨?_, ?_⟩
  · rw [square_sub_one, padicValNat.mul (by omega) (by omega)]
  · by_cases h : 4 ∣ x + 1
    · exact Or.inr (valuation_one (by omega) (by omega) (by omega))
    · exact Or.inl (valuation_one (by omega) (by omega) h)

-- For u = 2^s, one of u ± 1 or 3u ± 1 is divisible by 5.
private def rootBound (s : ℕ) : ℕ :=
  let u := 2 ^ s
  match u % 5 with
  | 1 => u - 1
  | 2 => 3 * u - 1
  | 3 => 3 * u + 1
  | _ => u + 1

private theorem rootBound_spec {s : ℕ} (hs : 2 ≤ s) :
    1 < rootBound s ∧ ¬ 2 ∣ rootBound s ∧ 5 ∣ rootBound s ∧
    rootBound s ≤ 3 * 2 ^ s + 1 ∧ padicValNat 2 (rootBound s ^ 2 - 1) = s + 1 := by
  simp only [rootBound]
  generalize huEq : 2 ^ s = u
  have hu4 : 4 ∣ u := by rw [← huEq]; exact pow_dvd_pow 2 hs
  have hu : 4 ≤ u := Nat.le_of_dvd (by rw [← huEq]; positivity) hu4
  have hu5 : ¬ 5 ∣ u := by
    rw [← huEq]
    exact fun h => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  have huLt : u % 5 < 5 := Nat.mod_lt _ (by decide)
  have huNz : u % 5 ≠ 0 := by omega
  have val_mul {c : ℕ} (hc : c ≠ 0) (hco : ¬ 2 ∣ c) : padicValNat 2 (c * u) = s := by
    rw [padicValNat.mul hc (by omega), padicValNat.eq_zero_of_not_dvd hco]
    rw [← huEq, padicValNat.prime_pow]
    simp
  have val_plus {c : ℕ} (hc : c = 1 ∨ c = 3) : padicValNat 2 ((c * u + 1) ^ 2 - 1) = s + 1 := by
    have hcu : 4 ∣ c * u := dvd_mul_of_dvd_right hu4 c
    have hcu' : 4 ≤ c * u := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hcu
    have ho : ¬ 2 ∣ c * u + 1 := by omega
    have h := (two_val_split (by omega) ho).1
    have hv : padicValNat 2 (c * u + 1 + 1) = 1 := valuation_one (by omega) (by omega) (by omega)
    rw [hv, Nat.add_sub_cancel, val_mul (by omega) (by omega)] at h
    omega
  have val_minus {c : ℕ} (hc : c = 1 ∨ c = 3) : padicValNat 2 ((c * u - 1) ^ 2 - 1) = s + 1 := by
    have hcu : 4 ∣ c * u := dvd_mul_of_dvd_right hu4 c
    have hcu' : 4 ≤ c * u := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hcu
    have ho : ¬ 2 ∣ c * u - 1 := by omega
    have h := (two_val_split (by omega) ho).1
    have hv : padicValNat 2 (c * u - 1 - 1) = 1 := valuation_one (by omega) (by omega) (by omega)
    rw [hv, Nat.sub_add_cancel (by omega : 1 ≤ c * u), val_mul (by omega) (by omega)] at h
    exact h
  change (let k := match u % 5 with
    | 1 => u - 1
    | 2 => 3 * u - 1
    | 3 => 3 * u + 1
    | _ => u + 1
    1 < k ∧ ¬ 2 ∣ k ∧ 5 ∣ k ∧ k ≤ 3 * u + 1 ∧ padicValNat 2 (k ^ 2 - 1) = s + 1)
  interval_cases h : u % 5
  · contradiction
  · have hval : padicValNat 2 ((u - 1) ^ 2 - 1) = s + 1 := by
      simpa using val_minus (c := 1) (Or.inl rfl)
    have hspec : 1 < u - 1 ∧ ¬ 2 ∣ u - 1 ∧ 5 ∣ u - 1 ∧ u - 1 ≤ 3 * u + 1 := by omega
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hval⟩
  · have hspec : 1 < 3 * u - 1 ∧ ¬ 2 ∣ 3 * u - 1 ∧ 5 ∣ 3 * u - 1 ∧
        3 * u - 1 ≤ 3 * u + 1 := by omega
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, val_minus (c := 3) (Or.inr rfl)⟩
  · have hspec : 1 < 3 * u + 1 ∧ ¬ 2 ∣ 3 * u + 1 ∧ 5 ∣ 3 * u + 1 := by omega
    exact ⟨hspec.1, hspec.2.1, hspec.2.2, le_rfl, val_plus (c := 3) (Or.inr rfl)⟩
  · have hval : padicValNat 2 ((u + 1) ^ 2 - 1) = s + 1 := by
      simpa using val_plus (c := 1) (Or.inl rfl)
    have hspec : 1 < u + 1 ∧ ¬ 2 ∣ u + 1 ∧ 5 ∣ u + 1 ∧ u + 1 ≤ 3 * u + 1 := by omega
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hval⟩

private theorem exponent_two_le {n : ℕ} (hn : 2 < n) : 2 ≤ n - padicValNat 2 n := by
  have h := Nat.le_of_dvd (by omega : 0 < n) (pow_padicValNat_dvd (p := 2) (n := n))
  have hb (v : ℕ) (hv : 2 ≤ v) : v + 2 ≤ 2 ^ v := by
    induction v, hv using Nat.le_induction with
    | base => decide
    | succ v hv ih => rw [pow_succ]; omega
  by_cases hv : 2 ≤ padicValNat 2 n
  · have := hb _ hv
    omega
  · omega

private def candidate (n : ℕ) : ℕ := rootBound (n - padicValNat 2 n)

private theorem candidate_eligible {n : ℕ} (hn : 2 < n) : Eligible n (candidate n) := by
  obtain ⟨hk, ho, h5, _, hv⟩ := rootBound_spec (exponent_two_le hn)
  change 1 < candidate n at hk
  change ¬ 2 ∣ candidate n at ho
  change 5 ∣ candidate n at h5
  change padicValNat 2 (candidate n ^ 2 - 1) = n - padicValNat 2 n + 1 at hv
  have h5' : 5 ∣ candidate n ^ n := h5.trans (dvd_pow_self _ (by omega))
  have h10 : ¬ 10 ∣ candidate n ^ n := fun h => ho (Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans h))
  refine ⟨hk, h10, ?_⟩
  have h := two_lte hk ho (by omega : n ≠ 0)
  have hle := exponent_two_le hn
  simp only [speed, if_pos h5']
  omega


private theorem five_factor {x t : ℕ} (hx : 1 < x) (h5 : ¬ 5 ∣ x)
    (ht : t ≤ padicValNat 5 (x ^ 4 - 1)) :
    5 ^ t ∣ x - 1 ∨ 5 ^ t ∣ x + 1 ∨ 5 ^ t ∣ x ^ 2 + 1 := by
  have hp : 1 < x ^ 2 := power_gt_one hx (by decide)
  rw [fourth_sub_one, padicValNat.mul (by positivity) (by omega), square_sub_one,
    padicValNat.mul (by omega) (by omega)] at ht
  have hm : x % 5 < 5 := Nat.mod_lt _ (by decide)
  have hz : x % 5 ≠ 0 := by omega
  have hs : (x ^ 2 + 1) % 5 = ((x % 5) ^ 2 + 1) % 5 :=
    ((Nat.mod_modEq x 5).symm.pow 2).add_right 1
  interval_cases h : x % 5
  · contradiction
  · have h₁ : ¬ 5 ∣ x + 1 := by omega
    have h₂ : ¬ 5 ∣ x ^ 2 + 1 := by norm_num at hs; omega
    rw [padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂] at ht
    exact Or.inl ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
  · have h₁ : ¬ 5 ∣ x + 1 := by omega
    have h₂ : ¬ 5 ∣ x - 1 := by omega
    rw [padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂] at ht
    exact Or.inr (Or.inr ((padicValNat_dvd_iff_le (by positivity)).mpr (by omega)))
  · have h₁ : ¬ 5 ∣ x + 1 := by omega
    have h₂ : ¬ 5 ∣ x - 1 := by omega
    rw [padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂] at ht
    exact Or.inr (Or.inr ((padicValNat_dvd_iff_le (by positivity)).mpr (by omega)))
  · have h₁ : ¬ 5 ∣ x - 1 := by omega
    have h₂ : ¬ 5 ∣ x ^ 2 + 1 := by norm_num at hs; omega
    rw [padicValNat.eq_zero_of_not_dvd h₁, padicValNat.eq_zero_of_not_dvd h₂] at ht
    exact Or.inr (Or.inl ((padicValNat_dvd_iff_le (by omega)).mpr (by omega)))

private theorem eligible_five_bound {n x : ℕ} (hn : 2 < n) (hx : Eligible n x) (h5 : ¬ 5 ∣ x) :
    5 ^ (n - padicValNat 5 n) ∣ x - 1 ∨
    5 ^ (n - padicValNat 5 n) ∣ x + 1 ∨
    5 ^ (n - padicValNat 5 n) ∣ x ^ 2 + 1 := by
  have h5' : ¬ 5 ∣ x ^ n := fun h => h5 (Nat.prime_five.dvd_of_dvd_pow h)
  have hl := five_lte hx.1 h5 (by omega : n ≠ 0)
  have hs : speed (x ^ n) ≤ padicValNat 5 ((x ^ n) ^ 4 - 1) := by
    simp only [speed, if_neg h5']
    split <;> first | exact le_rfl | exact min_le_right _ _
  rw [hx.2.2, hl] at hs
  exact five_factor hx.1 h5 (by omega)

private theorem square_bound {x q : ℕ} (hx : 1 < x)
    (hd : q ∣ x - 1 ∨ q ∣ x + 1 ∨ q ∣ x ^ 2 + 1) : q ≤ x ^ 2 + 1 := by
  have hsq : x ≤ x ^ 2 := by simpa [pow_two] using Nat.le_mul_self x
  rcases hd with hd | hd | hd
  · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
  · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
  · exact Nat.le_of_dvd (by positivity) hd

-- Above the finite range, even the square of the candidate is too small.
private theorem exponential_gap {n : ℕ} (hn : 32 ≤ n) : 16 * 4 ^ n * n < 5 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 4, pow_succ 5]
    calc
      16 * (4 ^ n * 4) * (n + 1) = (16 * 4 ^ n) * (4 * (n + 1)) := by ring
      _ ≤ (16 * 4 ^ n) * (5 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = (16 * 4 ^ n * n) * 5 := by ring
      _ < 5 ^ n * 5 := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem large_bound {n x : ℕ} (hn : 32 ≤ n) (hx : x ≤ candidate n) :
    x ^ 2 + 1 < 5 ^ (n - padicValNat 5 n) := by
  have hs := rootBound_spec (exponent_two_le (by omega : 2 < n))
  have hroot : candidate n ≤ 3 * 2 ^ (n - padicValNat 2 n) + 1 := hs.2.2.2.1
  have hpow : (2 : ℕ) ^ (n - padicValNat 2 n) ≤ 2 ^ n := by gcongr <;> omega
  have hlarge : 2 ≤ (2 : ℕ) ^ n := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : 1 ≤ n)
  have hb : x ≤ 3 * 2 ^ n + 1 := by omega
  have hsq : x ^ 2 + 1 ≤ 16 * 4 ^ n := by
    have hfour : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]; simp [pow_mul]
    calc
      x ^ 2 + 1 ≤ (x + 1) ^ 2 := by nlinarith
      _ ≤ (4 * 2 ^ n) ^ 2 := by gcongr; omega
      _ = 16 * 4 ^ n := by rw [hfour]; ring
  have hval : 5 ^ padicValNat 5 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hle : padicValNat 5 n ≤ n := (padicValNat_le_nat_log _).trans (Nat.log_le_self _ _)
  have hadd : n - padicValNat 5 n + padicValNat 5 n = n := Nat.sub_add_cancel hle
  have h := calc
    (x ^ 2 + 1) * 5 ^ padicValNat 5 n ≤ (16 * 4 ^ n) * n := Nat.mul_le_mul hsq hval
    _ < 5 ^ n := exponential_gap hn
    _ = (5 ^ (n - padicValNat 5 n)) * 5 ^ padicValNat 5 n := by rw [← pow_add, hadd]
  exact Nat.lt_of_mul_lt_mul_right h

-- The exceptional exponents use a root r of -1 modulo 5^e.
private def rootCertificate (n : ℕ) : ℕ × ℕ :=
  match n with
  | 3 => (3, 57)
  | 5 => (4, 182)
  | 7 => (5, 1068)
  | 9 => (7, 32318)
  | 10 => (7, 32318)
  | 15 => (8, 110443)
  | _ => (0, 0)

private theorem small_bound {n : ℕ} (hn : 2 < n) (hn' : n < 32) :
    let b := candidate n
    let t := n - padicValNat 5 n
    let (e, r) := rootCertificate n
    b + 1 < 5 ^ t ∧ (b ^ 2 + 1 < 5 ^ t ∨
      e ≤ t ∧ b < r ∧ b + r < 5 ^ e ∧ ¬ 5 ∣ r ∧ 5 ^ e ∣ r ^ 2 + 1) := by
  interval_cases n <;> decide +kernel

private theorem root_excluded {x e r : ℕ} (hx : x < r) (hs : x + r < 5 ^ e)
    (hr : ¬ 5 ∣ r) (hd : 5 ^ e ∣ r ^ 2 + 1) (hx' : 5 ^ e ∣ x ^ 2 + 1) : False := by
  have hdiff := Nat.dvd_sub hd hx'
  rw [Nat.add_sub_add_right, Nat.pow_two_sub_pow_two] at hdiff
  have hsmall : r - x < 5 ^ e := by omega
  have h₁ : ¬ 5 ^ e ∣ r - x := fun hd => (not_le_of_gt hsmall) (Nat.le_of_dvd (by omega) hd)
  have h₂ : ¬ 5 ^ e ∣ r + x := fun hd => (not_le_of_gt (by omega : r + x < 5 ^ e))
    (Nat.le_of_dvd (by omega) hd)
  by_cases hd' : 5 ∣ r - x
  · have hd'' : ¬ 5 ∣ r + x := by omega
    have hc := ((Nat.prime_five.coprime_iff_not_dvd.mpr hd'').pow_left e)
    exact h₁ (hc.dvd_of_dvd_mul_left hdiff)
  · have hc := ((Nat.prime_five.coprime_iff_not_dvd.mpr hd').pow_left e)
    exact h₂ (hc.dvd_of_dvd_mul_right hdiff)

private theorem small_exclusion {n x : ℕ} (hn : 2 < n) (hn' : n < 32) (hx : 1 < x)
    (hb : x ≤ candidate n)
    (hd : 5 ^ (n - padicValNat 5 n) ∣ x - 1 ∨ 5 ^ (n - padicValNat 5 n) ∣ x + 1 ∨
      5 ^ (n - padicValNat 5 n) ∣ x ^ 2 + 1) : False := by
  have h := small_bound hn hn'
  dsimp only at h
  obtain ⟨hlin, hsplit⟩ := h
  rcases hsplit with hsq | ⟨he, hr, hsum, hr', hroot⟩
  · have hl := square_bound hx hd
    have hb' : x ^ 2 ≤ candidate n ^ 2 := by gcongr
    omega
  · rcases hd with hd | hd | hd
    · have hl := Nat.le_of_dvd (by omega : 0 < x - 1) hd
      omega
    · have hl := Nat.le_of_dvd (by omega : 0 < x + 1) hd
      omega
    · exact root_excluded (by omega) (by omega) hr' hroot ((pow_dvd_pow 5 he).trans hd)

private theorem eligible_minimum {n : ℕ} (hn : 2 < n) :
    ∃ k : ℕ, Eligible n k ∧ (∀ j : ℕ, Eligible n j → k ≤ j) ∧ 5 ∣ k := by
  classical
  let hex : ∃ k, Eligible n k := ⟨candidate n, candidate_eligible hn⟩
  let k := Nat.find hex
  have hk : Eligible n k := Nat.find_spec hex
  have hmin (j : ℕ) (hj : Eligible n j) : k ≤ j := Nat.find_min' hex hj
  refine ⟨k, hk, hmin, ?_⟩
  by_contra h5
  have hb := hmin _ (candidate_eligible hn)
  have hd := eligible_five_bound hn hk h5
  by_cases hn' : n < 32
  · exact small_exclusion hn hn' hk.1 hb hd
  · exact (not_lt_of_ge (square_bound hk.1 hd)) (large_bound (by omega) hb)

private theorem root_signature {n k : ℕ} (hn : 2 < n) (hk : Eligible n k) (h5 : 5 ∣ k) :
    5 ^ n ∣ k ^ n ∧ (2 ^ n ∣ k ^ n - 1 ∨ 2 ^ n ∣ k ^ n + 1) := by
  have h5n : 5 ^ n ∣ k ^ n := pow_dvd_pow_of_dvd h5 n
  have h5' : 5 ∣ k ^ n := (dvd_pow_self 5 (by omega)).trans h5n
  have ho : ¬ 2 ∣ k ^ n := fun h => hk.2.1 (by omega)
  have hgt : 1 < k ^ n := power_gt_one hk.1 (by omega)
  have hs := hk.2.2
  simp only [speed, if_pos h5'] at hs
  obtain ⟨hv, hcases⟩ := two_val_split hgt ho
  refine ⟨h5n, ?_⟩
  rcases hcases with h | h
  · exact Or.inl ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
  · exact Or.inr ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))

end OMA.P_oeis_a381460

theorem OMA.solution : type_of% @OMA.S_oeis_a381460.main := by
  intro n hn
  obtain ⟨k, hk, hmin, h5⟩ := OMA.P_oeis_a381460.eligible_minimum hn
  exact ⟨k, hk, hmin, OMA.P_oeis_a381460.root_signature hn hk h5⟩
