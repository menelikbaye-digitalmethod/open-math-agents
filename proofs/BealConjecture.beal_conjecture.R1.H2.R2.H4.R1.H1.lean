import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1

-- Step BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H1`

Establishes all seven local arithmetic invariants for any positive coprime solution to
`(u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p` with prime `p ≥ 5`:
1. `Odd u` by comparing 2-adic valuations (`2 * (p - 3)` cannot equal a multiple `k * p`),
2. `w % 8 = 1` from `u ^ 2 ≡ 1 (mod 8)`, `8 ∣ (2 ^ (p - 3)) ^ 2`, and `w ^ p ≡ w (mod 8)`,
3. `u.Coprime w` and `v.Coprime w`,
4. `u ^ 2 < w` from strict positivity of the second summand,
5. `(16 * w) % p = (16 * u ^ 2 + v ^ 2) % p` via Fermat's Little Theorem in `ZMod p`, and
6. `3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2` from squaring residues modulo `3`.
-/

namespace OMA.BealWeightedFermatLocalH1

private lemma two_factor : ∀ n : ℕ, 0 < n → ∃ k t : ℕ, ¬ 2 ∣ t ∧ n = 2 ^ k * t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      obtain ⟨k, t, ht, rfl⟩ := ih m hm_lt hm_pos
      exact ⟨k + 1, t, ht, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, n, h2, by simp⟩

private lemma odd_u_of_eq {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hw : 0 < w)
    (hcop : u.Coprime v) (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    Odd u := by
  rw [Nat.odd_iff]
  by_contra hnot
  have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
  have h2v : ¬ 2 ∣ v := by
    intro hv2
    exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2u hv2)
  let e : ℕ := 2 * (p - 3)
  have he_eq : (2 ^ (p - 3)) ^ 2 = 2 ^ e := by
    dsimp [e]
    rw [← pow_mul, Nat.mul_comm]
  have hu_pow_succ : 2 ^ (e + 1) ∣ (u ^ 2) ^ p := by
    have h1 : 2 ^ (2 * p) ∣ u ^ (2 * p) := pow_dvd_pow_of_dvd h2u (2 * p)
    have h2 : 2 ^ (e + 1) ∣ 2 ^ (2 * p) := Nat.pow_dvd_pow 2 (by dsimp [e]; omega)
    rw [← pow_mul]
    exact dvd_trans h2 h1
  have hu_pow : 2 ^ e ∣ (u ^ 2) ^ p :=
    dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ e)) hu_pow_succ
  have hv_pow : 2 ^ e ∣ (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p := by
    rw [he_eq]
    exact dvd_mul_right _ _
  have hw_dvd : 2 ^ e ∣ w ^ p := heq ▸ dvd_add hu_pow hv_pow
  have hw_ndvd : ¬ 2 ^ (e + 1) ∣ w ^ p := by
    intro h
    rw [← heq] at h
    have hterm : 2 ^ (e + 1) ∣ (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p :=
      (Nat.dvd_add_iff_right hu_pow_succ).mpr h
    rw [he_eq, pow_succ] at hterm
    have h2vp : 2 ∣ (v ^ 2) ^ p :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ e ≠ 0)).mp hterm
    exact h2v (Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h2vp))
  obtain ⟨k, t, ht2, hwt⟩ := two_factor w hw
  have hwp : w ^ p = 2 ^ (k * p) * t ^ p := by
    rw [hwt, mul_pow, ← pow_mul]
  have hcop2t : Nat.Coprime (2 ^ e) (t ^ p) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr ht2).pow_left e).pow_right p
  have he_le : e ≤ k * p := by
    have h1 : 2 ^ e ∣ 2 ^ (k * p) := hcop2t.dvd_of_dvd_mul_right (hwp ▸ hw_dvd)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) h1)
  have hkp_le : k * p ≤ e := by
    by_contra hgt
    have h1 : 2 ^ (e + 1) ∣ 2 ^ (k * p) := Nat.pow_dvd_pow 2 (by omega)
    exact hw_ndvd (hwp ▸ dvd_mul_of_dvd_left h1 _)
  have hkpe : k * p = 2 * (p - 3) := by dsimp [e] at he_le hkp_le; omega
  have hk_lt : k < 2 := by
    by_contra hge
    have h2p : 2 * p ≤ k * p := Nat.mul_le_mul_right p (by omega)
    omega
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · omega
  · have hp6 : p = 6 := by omega
    subst hp6
    exact absurd hp (by decide)

private lemma sq_mod_eight_of_odd {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases ha8 with h | h | h | h <;> rw [h]

private lemma w_mod_eight {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (huOdd : Odd u)
    (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    w % 8 = 1 := by
  have hu_sq8 : u ^ 2 % 8 = 1 := sq_mod_eight_of_odd (Nat.odd_iff.mp huOdd)
  have hu_pow8 : (u ^ 2) ^ p % 8 = 1 := by
    rw [Nat.pow_mod, hu_sq8, one_pow]
    rfl
  have h8_dvd : 8 ∣ (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p := by
    have h1 : 2 ^ 3 ∣ 2 ^ (2 * (p - 3)) := Nat.pow_dvd_pow 2 (by omega)
    have h2 : (2 ^ (p - 3)) ^ 2 = 2 ^ (2 * (p - 3)) := by rw [← pow_mul, Nat.mul_comm]
    rw [h2]
    exact dvd_mul_of_dvd_left (by simpa using h1) _
  have hwp8 : w ^ p % 8 = 1 := by
    rw [← heq, Nat.add_mod, hu_pow8, Nat.mod_eq_zero_of_dvd h8_dvd]
  have hw2 : w % 2 = 1 := by
    by_contra hne
    have h2w : 2 ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
    have h2wp : 2 ∣ w ^ p := dvd_trans h2w (dvd_pow_self w (by omega))
    have hmod := Nat.mod_eq_zero_of_dvd h2wp
    omega
  have hw_sq8 : w ^ 2 % 8 = 1 := sq_mod_eight_of_odd hw2
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
  have hp_split : p = 2 * (p / 2) + 1 := by omega
  have hwp_eq : w ^ p = (w ^ 2) ^ (p / 2) * w := by
    conv_lhs => rw [hp_split, pow_succ, pow_mul]
  rw [hwp_eq, Nat.mul_mod, Nat.pow_mod (w ^ 2), hw_sq8, one_pow] at hwp8
  have h18 : 1 % 8 = 1 := rfl
  rw [h18, one_mul, Nat.mod_mod] at hwp8
  exact hwp8

private lemma u_coprime_w {p u v w : ℕ} (hp5 : 5 ≤ p) (hcop : u.Coprime v) (huOdd : Odd u)
    (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    u.Coprime w := by
  apply Nat.coprime_of_dvd
  intro q hq hqu hqw
  have hq_u2p : q ∣ (u ^ 2) ^ p :=
    dvd_trans hqu (dvd_trans (dvd_pow_self u (by decide : 2 ≠ 0)) (dvd_pow_self (u ^ 2) (by omega)))
  have hq_wp : q ∣ w ^ p := dvd_trans hqw (dvd_pow_self w (by omega))
  have hq_term : q ∣ (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p :=
    (Nat.dvd_add_iff_right hq_u2p).mpr (heq ▸ hq_wp)
  rcases hq.dvd_mul.mp hq_term with hq2 | hqv
  · have hq_two : q ∣ 2 := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hq2)
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
    have hu2 := Nat.mod_eq_zero_of_dvd (hq_eq2 ▸ hqu)
    have hu1 := Nat.odd_iff.mp huOdd
    omega
  · have hq_v : q ∣ v := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqv)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu hq_v)

private lemma v_coprime_w {p u v w : ℕ} (hp5 : 5 ≤ p) (hcop : u.Coprime v)
    (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    v.Coprime w := by
  apply Nat.coprime_of_dvd
  intro q hq hqv hqw
  have hq_v2p : q ∣ (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p :=
    dvd_mul_of_dvd_right
      (dvd_trans hqv (dvd_trans (dvd_pow_self v (by decide : 2 ≠ 0))
        (dvd_pow_self (v ^ 2) (by omega)))) _
  have hq_wp : q ∣ w ^ p := dvd_trans hqw (dvd_pow_self w (by omega))
  have hq_u2p : q ∣ (u ^ 2) ^ p := (Nat.dvd_add_iff_left hq_v2p).mpr (heq ▸ hq_wp)
  have hq_u : q ∣ u := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hq_u2p)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_u hqv)

private lemma mod_p_congruence {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    (16 * w) % p = (16 * u ^ 2 + v ^ 2) % p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h2p : 64 * (2 ^ (p - 3)) ^ 2 = 4 ^ p := by
    calc 64 * (2 ^ (p - 3)) ^ 2
        = 2 ^ 6 * 2 ^ (2 * (p - 3)) := by rw [← pow_mul, Nat.mul_comm (p - 3) 2]; rfl
      _ = 2 ^ (6 + 2 * (p - 3)) := by rw [← pow_add]
      _ = 2 ^ (2 * p) := by congr 1; omega
      _ = (2 ^ 2) ^ p := by rw [pow_mul]
      _ = 4 ^ p := by norm_num
  have heq64 : 64 * (u ^ 2) ^ p + 4 ^ p * (v ^ 2) ^ p = 64 * w ^ p := by
    calc 64 * (u ^ 2) ^ p + 4 ^ p * (v ^ 2) ^ p
        = 64 * (u ^ 2) ^ p + (64 * (2 ^ (p - 3)) ^ 2) * (v ^ 2) ^ p := by rw [h2p]
      _ = 64 * ((u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p) := by ring
      _ = 64 * w ^ p := by rw [heq]
  have hz : (((64 * (u ^ 2) ^ p + 4 ^ p * (v ^ 2) ^ p : ℕ) : ZMod p)) =
      (((64 * w ^ p : ℕ) : ZMod p)) := congrArg (Nat.cast : ℕ → ZMod p) heq64
  push_cast at hz
  simp only [ZMod.pow_card] at hz
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hmul : (4 : ZMod p) * (16 * (w : ZMod p)) =
      (4 : ZMod p) * (16 * (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2) := by
    linear_combination -hz
  have hcancel : (16 : ZMod p) * (w : ZMod p) =
      (16 : ZMod p) * (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 :=
    mul_left_cancel₀ h4ne hmul
  have hcast : ((16 * w : ℕ) : ZMod p) = ((16 * u ^ 2 + v ^ 2 : ℕ) : ZMod p) := by
    push_cast
    exact hcancel
  exact (ZMod.natCast_eq_natCast_iff' (16 * w) (16 * u ^ 2 + v ^ 2) p).mp hcast

private lemma ternary_obstruction {p u v w : ℕ} (hp5 : 5 ≤ p)
    (heq : (u ^ 2) ^ p + (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p = w ^ p) :
    3 ∣ u ∨ 3 ∣ v ∨ w % 3 = 2 := by
  by_cases hu3 : 3 ∣ u
  · exact Or.inl hu3
  · by_cases hv3 : 3 ∣ v
    · exact Or.inr (Or.inl hv3)
    · refine Or.inr (Or.inr ?_)
      have sq_mod3 : ∀ a : ℕ, ¬ 3 ∣ a → a ^ 2 % 3 = 1 := by
        intro a ha
        have h12 : a % 3 = 1 ∨ a % 3 = 2 := by
          have : a % 3 ≠ 0 := fun h0 => ha (Nat.dvd_of_mod_eq_zero h0)
          omega
        rw [Nat.pow_mod]
        rcases h12 with h | h <;> rw [h]
      have hu2p : (u ^ 2) ^ p % 3 = 1 := by
        rw [Nat.pow_mod, sq_mod3 u hu3, one_pow]
        rfl
      have hv2p : (v ^ 2) ^ p % 3 = 1 := by
        rw [Nat.pow_mod, sq_mod3 v hv3, one_pow]
        rfl
      have h2p3 : (2 ^ (p - 3)) ^ 2 % 3 = 1 := by
        have hswap : (2 ^ (p - 3)) ^ 2 = (2 ^ 2) ^ (p - 3) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [hswap, Nat.pow_mod]
        have h4 : 2 ^ 2 % 3 = 1 := rfl
        rw [h4, one_pow]
        rfl
      have hwp3 : w ^ p % 3 = 2 := by
        rw [← heq, Nat.add_mod, Nat.mul_mod, hu2p, h2p3, hv2p]
      have hw012 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
      rcases hw012 with h0 | h1 | h2
      · exfalso
        rw [Nat.pow_mod, h0, zero_pow (by omega : p ≠ 0)] at hwp3
        norm_num at hwp3
      · exfalso
        rw [Nat.pow_mod, h1, one_pow] at hwp3
        norm_num at hwp3
      · exact h2

end OMA.BealWeightedFermatLocalH1

open OMA.BealWeightedFermatLocalH1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1.H1 := by
  intro p u v w hp hp5 hu hv hw hcop heq
  have huOdd : Odd u := odd_u_of_eq hp hp5 hw hcop heq
  have hw8 : w % 8 = 1 := w_mod_eight hp hp5 huOdd heq
  have hcuw : u.Coprime w := u_coprime_w hp5 hcop huOdd heq
  have hcvw : v.Coprime w := v_coprime_w hp5 hcop heq
  have hlt : u ^ 2 < w := by
    apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
    have hpos : 0 < (2 ^ (p - 3)) ^ 2 * (v ^ 2) ^ p := by positivity
    omega
  exact ⟨huOdd, hw8, hcuw, hcvw, hlt, mod_p_congruence hp hp5 heq,
    ternary_obstruction hp5 heq⟩
