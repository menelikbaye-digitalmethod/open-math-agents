import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1

-- Reduction WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R1
-- of step WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2
-- Credit: @galkatz373

/-!
# Exact multiplicative-order binomial lifting and parity split for WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2

For any hypothetical Mirimanoff prime `p ≥ 970000000000000` (`p.Prime` and `p ^ 2 ∣ 3 ^ (p - 1) - 1`),
let `d := orderOf (3 : ZMod p)`:
1. **Order divisibility and lower bound:** `d ∣ p - 1`, `0 < d`, `p ∣ 3 ^ d - 1`, and `32 ≤ d`
   (since `3 ^ 31 < 970000000000000 ≤ p < 3 ^ d`).
2. **Exact `p`-adic binomial lifting (`p ^ 2 ∣ 3 ^ d - 1`):** writing `3 ^ d = 1 + k * p` and
   `p - 1 = d * m` (`1 ≤ m < p`, so `p ∤ m`), induction gives
   `3 ^ (p - 1) = (1 + k * p) ^ m ≡ 1 + m * k * p [MOD p ^ 2]`, forcing `p ∣ m * k`, hence
   `p ∣ k` and `p ^ 2 ∣ 3 ^ d - 1`.
3. **Exact parity split of `d = orderOf (3 : ZMod p)`:**
   - `H1` (**Odd order `d`**): `33 ≤ d`, `Odd d`, `d ∣ (p - 1) / 2`, `IsSquare (3 : ZMod p)`, and
     `p ^ 2 ∣ 3 ^ d - 1`.
   - `H2` (**Even order `d = 2 * e`**): `32 ≤ e` (since `p ^ 2 ∣ 3 ^ e + 1` forces
     `3 ^ 31 + 1 < 970000000000000 ≤ p ≤ 3 ^ e + 1`), `2 * e = orderOf (3 : ZMod p)`,
     `2 * e ∣ p - 1`, and `p ^ 2 ∣ 3 ^ e + 1` (from `p ∤ 3 ^ e - 1` by minimality of `d`).
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1

private theorem one_add_mul_pow_modEq {p k m : ℕ} :
    (1 + k * p) ^ m ≡ 1 + m * k * p [MOD p ^ 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    have hmul : (1 + k * p) ^ (n + 1) ≡ (1 + n * k * p) * (1 + k * p) [MOD p ^ 2] := by
      rw [pow_succ]
      exact ih.mul_right (1 + k * p)
    have hexp : (1 + n * k * p) * (1 + k * p) = 1 + (n + 1) * k * p + (n * k * k) * p ^ 2 := by
      ring
    have hmod : 1 + (n + 1) * k * p + (n * k * k) * p ^ 2 ≡ 1 + (n + 1) * k * p [MOD p ^ 2] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hmul.trans (hexp ▸ hmod)

private theorem sq_dvd_order_pow_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw : p ^ 2 ∣ 3 ^ (p - 1) - 1) :
    let d := orderOf (3 : ZMod p)
    0 < d ∧ d ∣ p - 1 ∧ p ^ 2 ∣ 3 ^ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (3 : ZMod p)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h3d
    omega
  have hfermat : (3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3ne
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd; omega
  have hpowd_z : (3 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (3 : ZMod p)
  have h1le : 1 ≤ 3 ^ d := one_le_pow₀ (by decide)
  have hp_dvd_d : p ∣ 3 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hpowd_z, sub_self]
  obtain ⟨k, hk⟩ := hp_dvd_d
  have h3d_eq : 3 ^ d = 1 + k * p := by rw [mul_comm k p]; omega
  obtain ⟨m, hm⟩ := hd_dvd
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hm_lt : m < p := by
    have : m ≤ d * m := Nat.le_mul_of_pos_left m hd_pos
    omega
  have hp_not_m : ¬ p ∣ m := fun h => by
    have := Nat.le_of_dvd hm_pos h; omega
  have hmod_big : 3 ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
    ((Nat.modEq_iff_dvd' (one_le_pow₀ (by decide))).mpr hw).symm
  have hmod_lift : 3 ^ (p - 1) ≡ 1 + m * k * p [MOD p ^ 2] := by
    rw [hm, pow_mul, h3d_eq]
    exact one_add_mul_pow_modEq
  have hmod_mk : 1 + m * k * p ≡ 1 [MOD p ^ 2] := hmod_lift.symm.trans hmod_big
  have hdvd_mkp : p ^ 2 ∣ m * k * p := by
    have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + m * k * p)).mp hmod_mk.symm
    rwa [Nat.add_sub_cancel_left] at h1
  have hdvd_mk : p ∣ m * k := by
    rw [pow_two] at hdvd_mkp
    exact (mul_dvd_mul_iff_right hp.ne_zero).mp hdvd_mkp
  have hdvd_k : p ∣ k := (hp.dvd_mul.mp hdvd_mk).resolve_left hp_not_m
  obtain ⟨j, rfl⟩ := hdvd_k
  refine ⟨hd_pos, ⟨m, hm⟩, ⟨j, ?_⟩⟩
  have : 3 ^ d - 1 = p * j * p := by omega
  rw [this]; ring

/-- Odd-order Mirimanoff branch: `d = orderOf (3 : ZMod p)` is odd with `33 ≤ d`,
`d ∣ (p - 1) / 2`, `IsSquare (3 : ZMod p)`, and `p ^ 2 ∣ 3 ^ d - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, 970000000000000 ≤ p → p.Prime →
    let d := orderOf (3 : ZMod p)
    33 ≤ d → Odd d → d ∣ (p - 1) / 2 → IsSquare (3 : ZMod p) →
    p ^ 2 ∣ 3 ^ d - 1 → False

/-- Even-order Mirimanoff branch: `orderOf (3 : ZMod p) = 2 * e` with `32 ≤ e`,
`2 * e ∣ p - 1`, and `p ^ 2 ∣ 3 ^ e + 1`. -/
def H2 : Prop :=
  ∀ p e : ℕ, 970000000000000 ≤ p → p.Prime →
    orderOf (3 : ZMod p) = 2 * e → 32 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 3 ^ e + 1 → False

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1.H2 := by
  intro hOdd hEven p hp97 hw
  have hp : p.Prime := hw.prime
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hp_odd : p % 2 = 1 := by
    have : p ≠ 2 := by omega
    have h2 := Nat.Prime.eq_two_or_odd hp
    omega
  obtain ⟨hd_pos, hd_dvd, hsq_d⟩ := sq_dvd_order_pow_sub_one hp hp5 hw.sq_dvd_pow_sub_one
  set d := orderOf (3 : ZMod p)
  have hd_ge32 : 32 ≤ d := by
    have hpos : 0 < 3 ^ d - 1 := by
      have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
      omega
    have hle : p ^ 2 ≤ 3 ^ d - 1 := Nat.le_of_dvd hpos hsq_d
    have hlt : 3 ^ 31 < 3 ^ d := by
      have hp1 : 970000000000000 ≤ p ^ 2 := le_trans hp97 (Nat.le_self_pow (by decide) p)
      have hcmp : 3 ^ 31 < 970000000000000 := by decide
      omega
    have : 31 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
    omega
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · obtain ⟨e, he⟩ := hd_even
    have hd_eq : d = 2 * e := by omega
    have he_pos : 0 < e := by omega
    have hnot_dvd : ¬ p ∣ 3 ^ e - 1 := by
      intro hdiv
      have h1le : 1 ≤ 3 ^ e := one_le_pow₀ (by decide)
      have hz : (3 : ZMod p) ^ e = 1 := by
        have h0 : ((3 ^ e - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hdvd_e : d ∣ e := orderOf_dvd_of_pow_eq_one hz
      have := Nat.le_of_dvd he_pos hdvd_e
      omega
    have hfac : 3 ^ d - 1 = (3 ^ e - 1) * (3 ^ e + 1) := by
      have h1le : 1 ≤ 3 ^ e := one_le_pow₀ (by decide)
      have h1le2 : 1 ≤ 3 ^ d := one_le_pow₀ (by decide)
      zify [h1le, h1le2]
      rw [hd_eq, pow_mul']
      ring
    rw [hfac] at hsq_d
    have hcop : Nat.Coprime (p ^ 2) (3 ^ e - 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2
    have hsq_add : p ^ 2 ∣ 3 ^ e + 1 := hcop.dvd_of_dvd_mul_left hsq_d
    have he32 : 32 ≤ e := by
      have hle : p ^ 2 ≤ 3 ^ e + 1 := Nat.le_of_dvd (by positivity) hsq_add
      have hlt : 3 ^ 31 < 3 ^ e := by
        have hp2_ge : 970000000000000 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp97 2
        have hcmp : 3 ^ 31 + 1 < 970000000000000 ^ 2 := by decide
        omega
      have : 31 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
      omega
    exact hEven p e hp97 hp hd_eq he32 (hd_eq ▸ hd_dvd) hsq_add
  · have hd_ge33 : 33 ≤ d := by obtain ⟨k, hk⟩ := hd_odd; omega
    have hd_half : d ∣ (p - 1) / 2 := by
      have hcop2 : Nat.Coprime d 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
          obtain ⟨k, hk⟩ := h2d
          obtain ⟨j, hj⟩ := hd_odd
          omega).symm
      have h2mul : d ∣ 2 * ((p - 1) / 2) := by
        rwa [show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hcop2.dvd_of_dvd_mul_left h2mul
    have hsq3 : IsSquare (3 : ZMod p) := by
      obtain ⟨j, hj⟩ := hd_odd
      refine ⟨(3 : ZMod p) ^ (j + 1), ?_⟩
      have hpow : (3 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (3 : ZMod p)
      calc (3 : ZMod p) = 1 * (3 : ZMod p) := (one_mul _).symm
        _ = (3 : ZMod p) ^ d * (3 : ZMod p) := by rw [hpow]
        _ = (3 : ZMod p) ^ (j + 1) * (3 : ZMod p) ^ (j + 1) := by
            rw [← pow_add, hj, ← pow_succ]; congr 1; omega
    exact hOdd p hp97 hp hd_ge33 hd_odd hd_half hsq3 hsq_d

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1
