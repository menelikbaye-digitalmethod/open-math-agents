import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1

/-! The first two products settle small outputs, and a four-digit suffix
can force the second product to vanish. The remaining outputs separate by parity. -/

open Arxiv.«2110.04263»

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1

private theorem digitAt_mem (i : ℕ) {n : ℕ} (hn : 10 ^ i ≤ n) :
    n / 10 ^ i % 10 ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have hn' : 0 < n := by simp at hn; omega
    rw [Nat.digits_def' (by decide) hn']
    simp
  | succ i ih =>
    have hn' : 0 < n := (by positivity : 0 < (10 : ℕ) ^ (i + 1)).trans_le hn
    have hdiv : 10 ^ i ≤ n / 10 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [pow_succ] using hn)
    rw [Nat.digits_def' (by decide) hn']
    apply List.mem_cons_of_mem
    rw [pow_succ, mul_comm (10 ^ i) 10, ← Nat.div_div_eq_div_mul]
    exact ih hdiv

private theorem suffix_mem {n r d : ℕ} (hn : 10000 ≤ n) (hr : n % 10000 = r)
    (hd : d ∈ [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]) :
    d ∈ Nat.digits 10 n := by
  have h0 : r % 10 = n % 10 := by omega
  have h1 : r / 10 % 10 = n / 10 % 10 := by omega
  have h2 : r / 100 % 10 = n / 100 % 10 := by omega
  have h3 : r / 1000 % 10 = n / 1000 % 10 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · rw [h0]
    simpa using digitAt_mem 0 (n := n) (by omega)
  · rw [h1]
    exact digitAt_mem 1 (by omega)
  · rw [h2]
    exact digitAt_mem 2 (by omega)
  · rw [h3]
    exact digitAt_mem 3 (by omega)

private theorem residue (b c : ℕ) :
    (3^b * 7^c) % 10000 = (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000 := by
  have hc : (7 : ℕ)^4 ≡ 3^420 [MOD 10000] := by decide +kernel
  have hp : (3 : ℕ)^500 ≡ 1 [MOD 10000] := by decide +kernel
  have hperiod (n : ℕ) : (3 : ℕ)^n ≡ 3^(n % 500) [MOD 10000] := by
    conv_lhs => rw [← Nat.div_add_mod n 500, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (hp.pow (n / 500)).mul (Nat.ModEq.refl (3^(n % 500)))
  change 3^b * 7^c ≡ 3^((b + 420 * (c / 4)) % 500) * 7^(c % 4) [MOD 10000]
  calc
    3^b * 7^c = 3^b * ((7^4)^(c / 4) * 7^(c % 4)) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 3^b * ((3^420)^(c / 4) * 7^(c % 4)) [MOD 10000] :=
      (Nat.ModEq.refl _).mul ((hc.pow _).mul (Nat.ModEq.refl _))
    _ = 3^(b + 420 * (c / 4)) * 7^(c % 4) := by rw [pow_add, pow_mul, mul_assoc]
    _ ≡ _ [MOD 10000] := (hperiod _).mul (Nat.ModEq.refl _)

private theorem zero_of_ten_dvd {n : ℕ} (hn : 10 ∣ n) : digitProduct n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [digitProduct, Nat.digits_def' (by decide) (Nat.succ_pos _),
      Nat.mod_eq_zero_of_dvd hn, List.prod_cons, zero_mul]

private theorem zero_after_safe_suffix {n r : ℕ} (hn : 10000 ≤ n) (hr : n % 10000 = r) :
    let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
    (0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)) → digitProduct (digitProduct n) = 0 := by
  intro ds h
  have hprod : digitProduct n = (Nat.digits 10 n).prod := by
    cases n with
    | zero => omega
    | succ n => rfl
  rcases h with h0 | ⟨h5, d, hd, h2⟩
  · have hz : digitProduct n = 0 := by
      rw [hprod]
      exact List.prod_eq_zero (suffix_mem hn hr h0)
    rw [hz]
    rfl
  · have hfive : 5 ∣ digitProduct n := by
      rw [hprod]
      exact List.dvd_prod (suffix_mem hn hr h5)
    have htwo : 2 ∣ digitProduct n := by
      rw [hprod]
      exact h2.trans (List.dvd_prod (suffix_mem hn hr hd))
    exact zero_of_ten_dvd ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd htwo hfive)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
private theorem small_output {m : ℕ} (hm : m < 1000) : (digitProduct^[8]) m < 10 := by
  have h : ∀ n : Fin 1000, (digitProduct^[8]) n.val < 10 := by decide +kernel
  exact h ⟨m, hm⟩

private theorem small_seed {b c : ℕ} (h : 3^b * 7^c < 10000) :
    (digitProduct^[10]) (3^b * 7^c) < 10 := by
  have hb : b < 9 := by
    by_contra! h'
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h'
    have hpos : 1 ≤ (7 : ℕ)^c := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul hpow hpos
    norm_num at hmul
    omega
  have hc : c < 5 := by
    by_contra! h'
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) h'
    have hpos : 1 ≤ (3 : ℕ)^b := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul hpos hpow
    norm_num at hmul
    omega
  interval_cases b <;> interval_cases c <;> decide +kernel

/-- Surviving odd second products. Both earlier products were odd. -/
def H1 : Prop :=
  ∀ b c : ℕ,
    let n := 3^b * 7^c
    let r := (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000
    let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
    let m := digitProduct (digitProduct n)
    10000 ≤ n → 1000 ≤ m →
    ¬ (0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)) →
    ¬ 2 ∣ m → (digitProduct^[8]) m < 10

/-- Surviving even second products. A factor five would force a zero. -/
def H2 : Prop :=
  ∀ b c : ℕ,
    let n := 3^b * 7^c
    let r := (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000
    let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
    let m := digitProduct (digitProduct n)
    10000 ≤ n → 1000 ≤ m →
    ¬ (0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)) →
    2 ∣ m → ¬ 5 ∣ m → (digitProduct^[8]) m < 10

theorem main : H1 → H2 → OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1.H1 := by
  intro hOdd hEven b c
  let n := 3^b * 7^c
  let r := (3^((b + 420 * (c / 4)) % 500) * 7^(c % 4)) % 10000
  let ds := [r % 10, r / 10 % 10, r / 100 % 10, r / 1000 % 10]
  let m := digitProduct (digitProduct n)
  by_cases hn : 10000 ≤ n
  · change (digitProduct^[10]) n < 10
    rw [show (10 : ℕ) = 8 + 2 by decide, Function.iterate_add_apply]
    change (digitProduct^[8]) m < 10
    by_cases hSafe : 0 ∈ ds ∨ (5 ∈ ds ∧ ∃ d ∈ ds, 2 ∣ d)
    · have hm : m = 0 := zero_after_safe_suffix hn (residue b c) hSafe
      exact small_output (by omega)
    by_cases hm : m < 1000
    · exact small_output hm
    have hm0 : 1000 ≤ m := le_of_not_gt hm
    by_cases h2 : 2 ∣ m
    · by_cases h5 : 5 ∣ m
      · have hz : digitProduct m = 0 :=
          zero_of_ten_dvd ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 h5)
        rw [show (8 : ℕ) = 7 + 1 by decide, Function.iterate_succ_apply, hz]
        decide
      · exact hEven b c hn hm0 hSafe h2 h5
    · exact hOdd b c hn hm0 hSafe h2
  · exact small_seed (by omega : n < 10000)

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1
