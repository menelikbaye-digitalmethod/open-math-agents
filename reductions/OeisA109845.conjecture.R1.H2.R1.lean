import OMAReductions.R_OeisA109845_conjecture_R1

-- Reduction OeisA109845.conjecture.R1.H2.R1 of step OeisA109845.conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Adjacent-square exclusion, modular power-residue obstructions (primes 2..19), and mod-120 base constraints for OeisA109845.R1.H2

For the recurrence `a 0 = 2`, `a 1 = 3`, `a (j + 2) = a (j + 1)^2 - a (j + 1) - 1` (even `j`),
`a (j + 2) = a (j + 1)^2 + a (j + 1) + 1` (odd `j`), suppose `j ≥ 8` and `a (j + 2) = p ^ e`
with `p.Prime` and `2 ≤ e`:
1. **Adjacent-square exclusion (`Odd e`):** `j + 3 ≤ a (j + 1)` places `a (j + 2)` strictly
   between consecutive squares, eliminating all even exponents (`2 ∤ e`).
2. **Modular power-residue obstructions (`e.Coprime 9699690`, hence `23 ≤ e`):** projecting the
   recurrence into `ZMod q` yields tiny eventually-periodic cycles starting by `n = 10` where no
   cycle element is an `r`-th power (`a ^ ((q - 1) / r) ≠ 1` in `ZMod q`):
   - `q = 7` (period 2) eliminates `3 ∣ e`,
   - `q = 11` (period 2) eliminates `5 ∣ e`,
   - `q = 197` (period 10) eliminates `7 ∣ e`,
   - `q = 617` (period 2) eliminates `11 ∣ e`,
   - `q = 131` (period 4) eliminates `13 ∣ e`,
   - `q = 409` (period 2) eliminates `17 ∣ e`,
   - `q = 191` (period 8) eliminates `19 ∣ e`.
   Hence `e` is coprime to `2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690`, forcing `23 ≤ e`.
3. **Exact mod-120 base classification:** `a n` enters a period-4 cycle `[29, 31, 89, 91]` mod `120`
   by `n = 10`. Since `λ(120) = 4` and `e` is odd, `p ^ e % 120 = r` uniquely forces `p % 120 = r`:
   - even `j`: `p % 60 = 29` (`p % 120 = 29` for `j % 4 = 0`, `p % 120 = 89` for `j % 4 = 2`, so `29 ≤ p`),
   - odd `j`: `p % 60 = 31` (`p % 120 = 31` for `j % 4 = 1`, `p % 120 = 91` for `j % 4 = 3`, so `31 ≤ p`).

This splits `OeisA109845.R1.H2` into its two independent polynomial branches (`H1`: minus branch
`x^2 - x - 1 = p^e`; `H2`: plus branch `x^2 + x + 1 = p^e`) carrying all exponent and congruence
restrictions.
-/

namespace OMA.R_OeisA109845_conjecture_R1_H2_R1

open OeisA109845

private theorem growth (j : ℕ) : j + 3 ≤ a (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    set x := a (j + 1)
    have hx : 3 ≤ x := by omega
    by_cases h : j % 2 = 0
    · have hnext : a (j + 2) = x * x - (x + 1) := by simp [a, h, x]
      rw [hnext]
      have h2x : 2 * x + 2 ≤ x * x := by nlinarith only [hx]
      omega
    · have hnext : a (j + 2) = x * x + x + 1 := by simp [a, h, x]
      rw [hnext]
      nlinarith only [ih, hx]

private theorem between_squares (j : ℕ) : ∃ b : ℕ, b ^ 2 < a (j + 2) ∧ a (j + 2) < (b + 1) ^ 2 := by
  set x := a (j + 1)
  have hx : 3 ≤ x := by have := growth j; omega
  by_cases h : j % 2 = 0
  · have hnext : a (j + 2) = x * x - (x + 1) := by simp [a, h, x]
    have hle : x + 1 ≤ x * x := by nlinarith only [hx]
    refine ⟨x - 1, ?_, ?_⟩
    · rw [hnext]
      zify [show 1 ≤ x by omega, hle]
      nlinarith only [hx]
    · rw [hnext, show x - 1 + 1 = x by omega]
      zify [hle]
      nlinarith only [hx]
  · have hnext : a (j + 2) = x * x + x + 1 := by simp [a, h, x]
    refine ⟨x, ?_, ?_⟩ <;> rw [hnext] <;> nlinarith only [hx]

private theorem odd_exponent {j p e : ℕ} (heq : a (j + 2) = p ^ e) : Odd e := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
  obtain ⟨b, hlo, hhi⟩ := between_squares j
  rw [heq, pow_add] at hlo hhi
  by_cases hle : p ^ k ≤ b
  · have := Nat.mul_le_mul hle hle
    nlinarith only [hlo, this]
  · have hge : b + 1 ≤ p ^ k := by omega
    have := Nat.mul_le_mul hge hge
    nlinarith only [hhi, this]

private def modStep (q n : ℕ) (x : ZMod q) : ZMod q :=
  if n % 2 = 0 then x * x - (x + 1) else x * x + x + 1

private def modSeq (q : ℕ) : ℕ → ZMod q
  | 0 => 2
  | 1 => 3
  | n + 2 => modStep q n (modSeq q (n + 1))

private theorem cast_a_eq_modSeq (q n : ℕ) : (a n : ZMod q) = modSeq q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a, modSeq]
    | 1 => simp [a, modSeq]
    | m + 2 =>
      have hm1 : (a (m + 1) : ZMod q) = modSeq q (m + 1) := ih (m + 1) (by omega)
      have hx : 3 ≤ a (m + 1) := by have := growth m; omega
      by_cases h : m % 2 = 0
      · have hnext : a (m + 2) = a (m + 1) * a (m + 1) - (a (m + 1) + 1) := by simp [a, h]
        have hle : a (m + 1) + 1 ≤ a (m + 1) * a (m + 1) := by nlinarith only [hx]
        rw [hnext, Nat.cast_sub hle]
        push_cast
        rw [hm1]
        simp [modSeq, modStep, h]
      · have hnext : a (m + 2) = a (m + 1) * a (m + 1) + a (m + 1) + 1 := by simp [a, h]
        rw [hnext]
        push_cast
        rw [hm1]
        simp [modSeq, modStep, h]

private theorem modSeq_step (q n : ℕ) : modSeq q (n + 2) = modStep q n (modSeq q (n + 1)) := rfl

private theorem modSeq_periodic (q start per : ℕ) (hstart : 1 ≤ start) (hper : per % 2 = 0)
    (hmatch : modSeq q (start + per) = modSeq q start) :
    ∀ k : ℕ, modSeq q (start + k + per) = modSeq q (start + k) := by
  intro k
  induction k with
  | zero => simpa using hmatch
  | succ k ih =>
    have h1 : start + (k + 1) + per = (start + k + per - 1) + 2 := by omega
    have h2 : start + (k + 1) = (start + k - 1) + 2 := by omega
    have h3 : (start + k + per - 1) + 1 = start + k + per := by omega
    have h4 : (start + k - 1) + 1 = start + k := by omega
    have hpar : (start + k + per - 1) % 2 = (start + k - 1) % 2 := by omega
    rw [h1, h2, modSeq_step, modSeq_step, h3, h4, ih]
    dsimp only [modStep]
    rw [hpar]

private theorem modSeq_eq_mod (q start per : ℕ) (hstart : 1 ≤ start)
    (hper_pos : 0 < per) (hper_even : per % 2 = 0)
    (hmatch : modSeq q (start + per) = modSeq q start) :
    ∀ n : ℕ, start ≤ n → modSeq q n = modSeq q (start + (n - start) % per) := by
  intro n hn
  have hshift : ∀ m : ℕ, ∀ r : ℕ, modSeq q (start + r + m * per) = modSeq q (start + r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      have heq : start + r + (m + 1) * per = start + (r + m * per) + per := by ring
      rw [heq, modSeq_periodic q start per hstart hper_even hmatch (r + m * per)]
      have heq2 : start + (r + m * per) = start + r + m * per := by ring
      rw [heq2, ih r]
  have hdecomp : n = start + (n - start) % per + ((n - start) / per) * per := by
    have hdiv := Nat.div_add_mod (n - start) per
    rw [Nat.mul_comm] at hdiv
    omega
  conv_lhs => rw [hdecomp]
  exact hshift ((n - start) / per) ((n - start) % per)

private theorem not_dvd_exp_of_zmod {q per r j p e : ℕ}
    (hq : q.Prime) (hper_pos : 0 < per) (hper_even : per % 2 = 0)
    (hr_dvd : r ∣ q - 1) (hj : 8 ≤ j) (heq : a (j + 2) = p ^ e)
    (hmatch : modSeq q (10 + per) = modSeq q 10)
    (hobst : ∀ i : Fin per, modSeq q (10 + i.val) ≠ 0 ∧
      modSeq q (10 + i.val) ^ ((q - 1) / r) ≠ 1) : ¬ r ∣ e := by
  intro hre
  letI : Fact q.Prime := ⟨hq⟩
  have hval : (a (j + 2) : ZMod q) = modSeq q (10 + (j + 2 - 10) % per) := by
    rw [cast_a_eq_modSeq]
    exact modSeq_eq_mod q 10 per (by decide) hper_pos hper_even hmatch (j + 2) (by omega)
  have hlt : (j + 2 - 10) % per < per := Nat.mod_lt _ hper_pos
  obtain ⟨hne0, hne1⟩ := hobst ⟨(j + 2 - 10) % per, hlt⟩
  rw [← hval, heq, Nat.cast_pow] at hne0 hne1
  have hp_ne0 : (p : ZMod q) ≠ 0 := by
    intro h0
    apply hne0
    obtain ⟨m, hm⟩ := hre
    have he_pos : e ≠ 0 := by
      intro he0
      obtain ⟨b, hlo, hhi⟩ := between_squares j
      rw [heq, he0, pow_zero] at hlo hhi
      have hb0 : b = 0 := by nlinarith only [hlo]
      subst hb0
      omega
    rw [h0, zero_pow he_pos]
  obtain ⟨m, rfl⟩ := hre
  have hmul : r * ((q - 1) / r) = q - 1 := Nat.mul_div_cancel' hr_dvd
  apply hne1
  calc ((p : ZMod q) ^ (r * m)) ^ ((q - 1) / r)
      = ((p : ZMod q) ^ (r * ((q - 1) / r))) ^ m := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ = ((p : ZMod q) ^ (q - 1)) ^ m := by rw [hmul]
    _ = 1 ^ m := by rw [ZMod.pow_card_sub_one_eq_one hp_ne0]
    _ = 1 := one_pow m

private theorem base_mod_120 {j p e : ℕ} (hj : 8 ≤ j) (hodd : Odd e)
    (heq : a (j + 2) = p ^ e) :
    (j % 4 = 0 → p % 120 = 29) ∧
    (j % 4 = 1 → p % 120 = 31) ∧
    (j % 4 = 2 → p % 120 = 89) ∧
    (j % 4 = 3 → p % 120 = 91) := by
  have hmatch : modSeq 120 (10 + 4) = modSeq 120 10 := by decide
  have hval : (a (j + 2) : ZMod 120) = modSeq 120 (10 + (j + 2 - 10) % 4) := by
    rw [cast_a_eq_modSeq]
    exact modSeq_eq_mod 120 10 4 (by decide) (by decide) (by decide) hmatch (j + 2) (by omega)
  rw [heq, Nat.cast_pow] at hval
  have hred : ∀ (x : ZMod 120) (r : ZMod 120),
      (r = 29 ∨ r = 31 ∨ r = 89 ∨ r = 91) → x ^ e = r → x = r := by
    intro x r hr hpow
    have hcop : Nat.Coprime x.val 120 := by
      have hpow_val : x.val ^ e % 120 = r.val := by
        have h1 : ((x.val ^ e : ℕ) : ZMod 120) = r := by
          rw [Nat.cast_pow, ZMod.natCast_zmod_val]; exact hpow
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast] at h2
        exact h2
      have hr_cop : Nat.Coprime r.val 120 := by
        rcases hr with rfl | rfl | rfl | rfl <;> decide
      have he_pos : 0 < e := by obtain ⟨k, rfl⟩ := hodd; omega
      have hcop_pow : Nat.Coprime (x.val ^ e) 120 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hpow_val]
        exact Nat.coprime_iff_gcd_eq_one.mp hr_cop
      exact (Nat.coprime_pow_left_iff he_pos x.val 120).mp hcop_pow
    have hpow4 : x ^ 4 = 1 := by
      have hcheck : ∀ y : ZMod 120, Nat.Coprime y.val 120 → y ^ 4 = 1 := by decide +kernel
      exact hcheck x hcop
    have hmod4 : x ^ e = x ^ (e % 4) := by
      conv_lhs => rw [← Nat.div_add_mod e 4]
      rw [pow_add, pow_mul, hpow4, one_pow, one_mul]
    rw [hmod4] at hpow
    have he4 : e % 4 = 1 ∨ e % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
    have hcheck1 : ∀ y : ZMod 120, (y ^ 1 = 29 → y = 29) ∧ (y ^ 3 = 29 → y = 29) ∧
        (y ^ 1 = 31 → y = 31) ∧ (y ^ 3 = 31 → y = 31) ∧
        (y ^ 1 = 89 → y = 89) ∧ (y ^ 3 = 89 → y = 89) ∧
        (y ^ 1 = 91 → y = 91) ∧ (y ^ 3 = 91 → y = 91) := by decide +kernel
    have hc := hcheck1 x
    rcases he4 with he1 | he3
    · rw [he1] at hpow
      rcases hr with rfl | rfl | rfl | rfl
      · exact hc.1 hpow
      · exact hc.2.2.1 hpow
      · exact hc.2.2.2.2.1 hpow
      · exact hc.2.2.2.2.2.2.1 hpow
    · rw [he3] at hpow
      rcases hr with rfl | rfl | rfl | rfl
      · exact hc.2.1 hpow
      · exact hc.2.2.2.1 hpow
      · exact hc.2.2.2.2.2.1 hpow
      · exact hc.2.2.2.2.2.2.2 hpow
  have h10 : modSeq 120 10 = 29 := by decide
  have h11 : modSeq 120 11 = 31 := by decide
  have h12 : modSeq 120 12 = 89 := by decide
  have h13 : modSeq 120 13 = 91 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hj0
    have hrem : (j + 2 - 10) % 4 = 0 := by omega
    rw [hrem, add_zero, h10] at hval
    have hpeq := hred (p : ZMod 120) 29 (Or.inl rfl) hval
    have h1 := congrArg ZMod.val hpeq
    have h2 : (29 : ZMod 120).val = 29 := rfl
    simpa [ZMod.val_natCast, h2] using h1
  · intro hj1
    have hrem : (j + 2 - 10) % 4 = 1 := by omega
    rw [hrem, h11] at hval
    have hpeq := hred (p : ZMod 120) 31 (Or.inr (Or.inl rfl)) hval
    have h1 := congrArg ZMod.val hpeq
    have h2 : (31 : ZMod 120).val = 31 := rfl
    simpa [ZMod.val_natCast, h2] using h1
  · intro hj2
    have hrem : (j + 2 - 10) % 4 = 2 := by omega
    rw [hrem, h12] at hval
    have hpeq := hred (p : ZMod 120) 89 (Or.inr (Or.inr (Or.inl rfl))) hval
    have h1 := congrArg ZMod.val hpeq
    have h2 : (89 : ZMod 120).val = 89 := rfl
    simpa [ZMod.val_natCast, h2] using h1
  · intro hj3
    have hrem : (j + 2 - 10) % 4 = 3 := by omega
    rw [hrem, h13] at hval
    have hpeq := hred (p : ZMod 120) 91 (Or.inr (Or.inr (Or.inr rfl))) hval
    have h1 := congrArg ZMod.val hpeq
    have h2 : (91 : ZMod 120).val = 91 := rfl
    simpa [ZMod.val_natCast, h2] using h1

/-- Eventually the even-index (minus) branch `a (j + 1)^2 - a (j + 1) - 1` is never a prime power
`p ^ e` with `23 ≤ e`, `e.Coprime 9699690`, and `p % 60 = 29` (`p % 120 ∈ {29, 89}`). -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ j ≥ b, j % 2 = 0 → ∀ p e : ℕ, p.Prime → 23 ≤ e →
    e.Coprime 9699690 →
    p % 60 = 29 →
    (j % 4 = 0 → p % 120 = 29) →
    (j % 4 = 2 → p % 120 = 89) →
    a (j + 1) * a (j + 1) - (a (j + 1) + 1) ≠ p ^ e

/-- Eventually the odd-index (plus) branch `a (j + 1)^2 + a (j + 1) + 1` is never a prime power
`p ^ e` with `23 ≤ e`, `e.Coprime 9699690`, and `p % 60 = 31` (`p % 120 ∈ {31, 91}`). -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ j ≥ b, j % 2 = 1 → ∀ p e : ℕ, p.Prime → 23 ≤ e →
    e.Coprime 9699690 →
    p % 60 = 31 →
    (j % 4 = 1 → p % 120 = 31) →
    (j % 4 = 3 → p % 120 = 91) →
    a (j + 1) * a (j + 1) + a (j + 1) + 1 ≠ p ^ e

theorem main : H1 → H2 → OMA.R_OeisA109845_conjecture_R1.H2 := by
  rintro ⟨b1, hb1⟩ ⟨b2, hb2⟩
  refine ⟨max 8 (max b1 b2), ?_⟩
  intro j hj p e hp he2 heq
  have hj8 : 8 ≤ j := le_trans (le_max_left _ _) hj
  have hjb1 : b1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hjb2 : b2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have ha_eq : a (j + 2) = p ^ e := heq
  have hodd : Odd e := odd_exponent ha_eq
  have h2 : ¬ 2 ∣ e := by obtain ⟨k, rfl⟩ := hodd; omega
  have h3 : ¬ 3 ∣ e := not_dvd_exp_of_zmod (q := 7) (per := 2) (r := 3)
    (by decide) (by decide) (by decide) (by decide) hj8 ha_eq (by decide) (by decide)
  have h5 : ¬ 5 ∣ e := not_dvd_exp_of_zmod (q := 11) (per := 2) (r := 5)
    (by decide) (by decide) (by decide) (by decide) hj8 ha_eq (by decide) (by decide)
  have h7 : ¬ 7 ∣ e := not_dvd_exp_of_zmod (q := 197) (per := 10) (r := 7)
    (by norm_num) (by decide) (by decide) (by decide) hj8 ha_eq (by decide +kernel) (by decide +kernel)
  have h11 : ¬ 11 ∣ e := not_dvd_exp_of_zmod (q := 617) (per := 2) (r := 11)
    (by norm_num) (by decide) (by decide) (by decide) hj8 ha_eq (by decide +kernel) (by decide +kernel)
  have h13 : ¬ 13 ∣ e := not_dvd_exp_of_zmod (q := 131) (per := 4) (r := 13)
    (by norm_num) (by decide) (by decide) (by decide) hj8 ha_eq (by decide +kernel) (by decide +kernel)
  have h17 : ¬ 17 ∣ e := not_dvd_exp_of_zmod (q := 409) (per := 2) (r := 17)
    (by norm_num) (by decide) (by decide) (by decide) hj8 ha_eq (by decide +kernel) (by decide +kernel)
  have h19 : ¬ 19 ∣ e := not_dvd_exp_of_zmod (q := 191) (per := 8) (r := 19)
    (by norm_num) (by decide) (by decide) (by decide) hj8 ha_eq (by decide +kernel) (by decide +kernel)
  have hcop : e.Coprime 9699690 := by
    have hfac : (9699690 : ℕ) = 2 * (3 * (5 * (7 * (11 * (13 * (17 * 19)))))) := by decide
    rw [hfac]
    refine ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).mul_right ?_
    refine (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm).mul_right ?_
    refine (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm).mul_right ?_
    refine (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm).mul_right ?_
    refine (((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h11).symm).mul_right ?_
    refine (((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h13).symm).mul_right ?_
    refine (((by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr h17).symm).mul_right ?_
    exact ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr h19).symm
  have he23 : 23 ≤ e := by
    by_contra hlt
    have hnot_cop : ¬ e.Coprime 9699690 := by
      have he22 : e ≤ 22 := by omega
      interval_cases e <;> decide
    exact hnot_cop hcop
  obtain ⟨hm0, hm1, hm2, hm3⟩ := base_mod_120 hj8 hodd ha_eq
  by_cases hpar : j % 2 = 0
  · simp only [if_pos hpar] at heq
    have hp60 : p % 60 = 29 := by
      have : j % 4 = 0 ∨ j % 4 = 2 := by omega
      rcases this with h0 | h2'
      · have := hm0 h0; omega
      · have := hm2 h2'; omega
    exact hb1 j hjb1 hpar p e hp he23 hcop hp60 hm0 hm2 heq
  · have hpar1 : j % 2 = 1 := by omega
    simp only [if_neg hpar] at heq
    have hp60 : p % 60 = 31 := by
      have : j % 4 = 1 ∨ j % 4 = 3 := by omega
      rcases this with h1 | h3'
      · have := hm1 h1; omega
      · have := hm3 h3'; omega
    exact hb2 j hjb2 hpar1 p e hp he23 hcop hp60 hm1 hm3 heq

end OMA.R_OeisA109845_conjecture_R1_H2_R1
