import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1

-- Reduction WieferichPrime.isWieferichPrime_iff.R1.H2.R1
-- of step WieferichPrime.isWieferichPrime_iff.R1.H2
-- Credit: @galkatz373

/-!
# Exact multiplicative-order binomial lifting (Wieferich–Mersenne equivalence) and parity split for WieferichPrime.isWieferichPrime_iff.R1.H2

For any hypothetical Wieferich prime `p ≥ 2 ^ 64` (`p.Prime` and `p ^ 2 ∣ 2 ^ (p - 1) - 1`), let
`d := orderOf (2 : ZMod p)`:
1. **Order divisibility and lower bound:** `d ∣ p - 1`, `0 < d`, `p ∣ 2 ^ d - 1`, and `65 ≤ d`
   (since `2 ^ d ≥ p + 1 > 2 ^ 64`).
2. **Exact `p`-adic binomial lifting (`p ^ 2 ∣ 2 ^ d - 1`):** writing `2 ^ d = 1 + k * p` and
   `p - 1 = d * m` (`1 ≤ m < p`, so `p ∤ m`), induction gives
   `2 ^ (p - 1) = (1 + k * p) ^ m ≡ 1 + m * k * p [MOD p ^ 2]`, forcing `p ∣ m * k`, hence
   `p ∣ k` and `p ^ 2 ∣ 2 ^ d - 1`.
3. **Exact parity split of `d = orderOf (2 : ZMod p)`:**
   - `H1` (**Odd order `d`**): `65 ≤ d`, `Odd d`, `d ∣ (p - 1) / 2`, `p % 8 = 1 ∨ p % 8 = 7`
     (since `2 = (2 ^ ((d + 1) / 2)) ^ 2` in `ZMod p`, invoking `ZMod.exists_sq_eq_two_iff`), and
     `p ^ 2 ∣ 2 ^ d - 1`.
   - `H2` (**Even order `d = 2 * e`**): `64 ≤ e` (since `p ∣ 2 ^ e + 1` forces `2 ^ e + 1 ≥ 2 ^ 64`),
     `2 * e = orderOf (2 : ZMod p)`, `2 * e ∣ p - 1`, and `p ^ 2 ∣ 2 ^ e + 1` (from
     `p ∤ 2 ^ e - 1` by minimality of `d`).
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1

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
    (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    let d := orderOf (2 : ZMod p)
    0 < d ∧ d ∣ p - 1 ∧ p ^ 2 ∣ 2 ^ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (2 : ZMod p)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2d
    omega
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd; omega
  have hpowd_z : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have h1le : 1 ≤ 2 ^ d := one_le_pow₀ (by decide)
  have hp_dvd_d : p ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hpowd_z, sub_self]
  obtain ⟨k, hk⟩ := hp_dvd_d
  have h2d_eq : 2 ^ d = 1 + k * p := by rw [mul_comm k p]; omega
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
  have hmod_big : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
    ((Nat.modEq_iff_dvd' (one_le_pow₀ (by decide))).mpr hw).symm
  have hmod_lift : 2 ^ (p - 1) ≡ 1 + m * k * p [MOD p ^ 2] := by
    rw [hm, pow_mul, h2d_eq]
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
  have : 2 ^ d - 1 = p * j * p := by omega
  rw [this]; ring

/-- Odd-order Wieferich–Mersenne branch: `d = orderOf (2 : ZMod p)` is odd with `65 ≤ d`,
`d ∣ (p - 1) / 2`, `p % 8 ∈ {1, 7}`, and `p ^ 2 ∣ 2 ^ d - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, 2 ^ 64 ≤ p → p.Prime →
    let d := orderOf (2 : ZMod p)
    65 ≤ d → Odd d → d ∣ (p - 1) / 2 → (p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ 2 ^ d - 1 → False

/-- Even-order Wieferich–Fermat branch: `orderOf (2 : ZMod p) = 2 * e` with `64 ≤ e`,
`2 * e ∣ p - 1`, and `p ^ 2 ∣ 2 ^ e + 1`. -/
def H2 : Prop :=
  ∀ p e : ℕ, 2 ^ 64 ≤ p → p.Prime →
    orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 2 ^ e + 1 → False

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1.H2 := by
  intro hOdd hEven p hp64 hw
  have hp : p.Prime := hw.prime
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hp_odd : p % 2 = 1 := by
    have : p ≠ 2 := by omega
    have h2 := Nat.Prime.eq_two_or_odd hp
    omega
  obtain ⟨hd_pos, hd_dvd, hsq_d⟩ := sq_dvd_order_pow_sub_one hp hp5 hw.sq_dvd_pow_sub_one
  set d := orderOf (2 : ZMod p)
  have hd_ge65 : 65 ≤ d := by
    have hpos : 0 < 2 ^ d - 1 := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
      omega
    have hle : p ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hsq_d
    have hlt : 2 ^ 64 < 2 ^ d := by
      have hp1 : 2 ^ 64 ≤ p ^ 2 := le_trans hp64 (Nat.le_self_pow (by decide) p)
      omega
    have : 64 < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  rcases Nat.even_or_odd d with hd_even | hd_odd
  · obtain ⟨e, he⟩ := hd_even
    have hd_eq : d = 2 * e := by omega
    have he_pos : 0 < e := by omega
    have hnot_dvd : ¬ p ∣ 2 ^ e - 1 := by
      intro hdiv
      have h1le : 1 ≤ 2 ^ e := one_le_pow₀ (by decide)
      have hz : (2 : ZMod p) ^ e = 1 := by
        have h0 : ((2 ^ e - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hdvd_e : d ∣ e := orderOf_dvd_of_pow_eq_one hz
      have := Nat.le_of_dvd he_pos hdvd_e
      omega
    have hfac : 2 ^ d - 1 = (2 ^ e - 1) * (2 ^ e + 1) := by
      have h1le : 1 ≤ 2 ^ e := one_le_pow₀ (by decide)
      have h1le2 : 1 ≤ 2 ^ d := one_le_pow₀ (by decide)
      zify [h1le, h1le2]
      rw [hd_eq, pow_mul']
      ring
    rw [hfac] at hsq_d
    have hcop : Nat.Coprime (p ^ 2) (2 ^ e - 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2
    have hsq_add : p ^ 2 ∣ 2 ^ e + 1 := hcop.dvd_of_dvd_mul_left hsq_d
    have he64 : 64 ≤ e := by
      have hle : p ^ 2 ≤ 2 ^ e + 1 := Nat.le_of_dvd (by positivity) hsq_add
      have hlt : 2 ^ 63 < 2 ^ e := by
        have hp2_ge : (2 ^ 64) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp64 2
        have hcmp : 2 ^ 63 + 1 < (2 ^ 64) ^ 2 := by decide
        omega
      have : 63 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    exact hEven p e hp64 hp hd_eq he64 (hd_eq ▸ hd_dvd) hsq_add
  · have hd_half : d ∣ (p - 1) / 2 := by
      have hcop2 : Nat.Coprime d 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
          obtain ⟨k, hk⟩ := h2d
          obtain ⟨j, hj⟩ := hd_odd
          omega).symm
      have h2mul : d ∣ 2 * ((p - 1) / 2) := by
        rwa [show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hcop2.dvd_of_dvd_mul_left h2mul
    have hsq2 : IsSquare (2 : ZMod p) := by
      obtain ⟨j, hj⟩ := hd_odd
      refine ⟨(2 : ZMod p) ^ (j + 1), ?_⟩
      have hpow : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
      calc (2 : ZMod p) = 1 * (2 : ZMod p) := (one_mul _).symm
        _ = (2 : ZMod p) ^ d * (2 : ZMod p) := by rw [hpow]
        _ = (2 : ZMod p) ^ (j + 1) * (2 : ZMod p) ^ (j + 1) := by
            rw [← pow_add, hj, ← pow_succ]; congr 1; omega
    have hmod8 : p % 8 = 1 ∨ p % 8 = 7 := by
      have h8 := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp hsq2
      rcases h8 with h1 | h7
      · left; exact h1
      · right; exact h7
    exact hOdd p hp64 hp hd_ge65 hd_odd hd_half hmod8 hsq_d

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1
