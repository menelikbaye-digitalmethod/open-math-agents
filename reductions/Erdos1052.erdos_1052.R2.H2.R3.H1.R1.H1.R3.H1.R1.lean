import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3

/-!
# Fermat-layer Lucas congruence and odd-quotient split for even-exponent `1 mod 12` seed primes

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1` (bounding the number of
primes `p ∈ S` dividing `2^a + 1` with `p % 12 = 1` for even `a ≥ 5` and a fixed
odd powerful core `c`).

Writing `a = 2^s * m` with `s = a.factorization 2 ≥ 1` and `m = ordCompl[2] a` odd,
the Fermat factor `F_s = 2^(2^s) + 1` divides `2^a + 1` with quotient `Q_s = (2^a + 1) / F_s`:
1. **Fermat branch (`H1`):** When `s = 1` (`¬ 4 ∣ a`), `F_1 = 5` has `5 % 12 ≠ 1`,
   eliminating `a ≡ 2 (mod 4)` completely. When `s ≥ 2` (`4 ∣ a`), Lucas's congruence
   (`Nat.fermat_primeFactors_one_lt`) combines with `p % 12 = 1` to force
   `3 * 2^(s + 2) ∣ p - 1` (in particular `48 ∣ p - 1`).
2. **Odd-quotient branch (`H2`):** Pure powers of `2` (`ordCompl[2] a = 1`) yield `Q_s = 1`
   and are eliminated; exponents `a = 2 * 5^t` satisfy `5^(t + 1) ∣ 2^a + 1` and hence
   `t ≤ c.factorization 5`, bounding `a` and `2^a + 1` in terms of `c` alone; and on the
   remaining exponents (`1 < ordCompl[2] a`, `a ≠ 2 * 5^t`), multiplicative order of
   `(2 : ZMod p)^m` upgrades `p % 12 = 1` to `3 * 2^(s + 1) ∣ p - 1`.
3. **Equivalence (`estimates_necessary`):** Both `H1` and `H2` follow back from the parent
   bound with the identical constant.

Credit: @ApolloLaboratory
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1

open scoped BigOperators Classical

/-- Uniform bound on `1 mod 12` seed primes dividing the Fermat factor `2^(2^v_2(a)) + 1`,
needed only when `4 ∣ a` and satisfying `3 * 2^(v_2(a) + 2) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        3 * 2 ^ (a.factorization 2 + 2) ∣ p - 1)).card ≤ K

/-- Uniform bound on `1 mod 12` seed primes dividing `(2^a + 1) / (2^(2^v_2(a)) + 1)`
for even `a` with `1 < ordCompl[2] a` and `a` not of the form `2 * 5^t`, satisfying
`3 * 2^(v_2(a) + 1) ∣ p - 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 2 * 5 ^ t) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1) ∧
        3 * 2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ K

theorem fermat_dvd_seed_of_pos {a : ℕ} (ha : 0 < a) :
    2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
  have hm_odd : Odd (ordCompl[2] a) :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha.ne'))
  have hd := hm_odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1
  rwa [one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self a 2] at hd

private theorem five_pow_dvd_two_mul_five_pow (t : ℕ) :
    5 ^ (t + 1) ∣ 2 ^ (2 * 5 ^ t) + 1 := by
  have hz : ((5 : ℤ) ^ (t + 1)) ∣ (4 : ℤ) ^ (5 ^ t) + 1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      obtain ⟨k, hk⟩ := ih
      set w : ℤ := (5 : ℤ) ^ t
      set y : ℤ := 5 * w * k
      have hx : (4 : ℤ) ^ (5 ^ t) = y - 1 := by
        have hw : (5 : ℤ) ^ (t + 1) * k = y := by dsimp [y, w]; ring
        linarith
      have hpow : (4 : ℤ) ^ (5 ^ (t + 1)) + 1 = ((4 : ℤ) ^ (5 ^ t)) ^ 5 + 1 := by
        rw [pow_succ, pow_mul]
      rw [hpow, hx]
      have h5 : (5 : ℤ) ^ (t + 1 + 1) = 25 * w := by
        rw [pow_succ, pow_succ]
        dsimp [w]
        ring
      rw [h5]
      refine ⟨k * (w * k * y ^ 3 - y ^ 3 + 2 * y ^ 2 - 2 * y + 1), ?_⟩
      dsimp [y]
      ring
  have h4 : 2 ^ (2 * 5 ^ t) + 1 = 4 ^ (5 ^ t) + 1 := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact Int.ofNat_dvd.mp (by simpa using hz)

private theorem prod_factorization_le_one {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q ≤ 1 := by
  rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).factorization, Finsupp.single_apply])]
  rw [Finset.sum_ite_eq' S q]
  split_ifs <;> omega

private theorem exp_le_of_two_mul_five_pow {a c t : ℕ} {S : Finset ℕ}
    (ha_eq : a = 2 * 5 ^ t) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    t ≤ c.factorization 5 := by
  have ha0 : 0 < a := by rw [ha_eq]; positivity
  have hu_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha0 hc
  have h5_seed : 5 ^ (t + 1) ∣ 2 ^ a + 1 := ha_eq ▸ five_pow_dvd_two_mul_five_pow t
  have h5_lhs : 5 ^ (t + 1) ∣
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) := by
    rw [hu_eq]
    exact (h5_seed.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  rw [hbal] at h5_lhs
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2b0 : 2 * (2 ^ a * c) ≠ 0 := by positivity
  have hSp0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have hrhs0 : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ≠ 0 := mul_ne_zero h2b0 hSp0
  have hv := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hrhs0).mp h5_lhs
  have h2pow0 : 2 * 2 ^ a ≠ 0 := by positivity
  have h2not5 : ¬ 5 ∣ 2 * 2 ^ a := by
    rw [show 2 * 2 ^ a = 2 ^ (a + 1) by rw [pow_succ']]
    intro hd
    exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  rw [show 2 * (2 ^ a * c) = (2 * 2 ^ a) * c by ring,
    Nat.factorization_mul (mul_ne_zero h2pow0 hc0) hSp0, Finsupp.add_apply,
    Nat.factorization_mul h2pow0 hc0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2not5, zero_add] at hv
  have hSp5 := prod_factorization_le_one (fun p h => (hp p h).1) 5
  omega

private theorem three_mul_two_pow_succ_dvd {p a : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (_ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1) (hmod12 : p % 12 = 1) :
    3 * 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set s := a.factorization 2
  set m := ordCompl[2] a
  have hsm : 2 ^ s * m = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  set x : ZMod p := (2 : ZMod p) ^ m
  have hx0 : x ≠ 0 := pow_ne_zero m h2ne0
  have hneg : x ^ (2 ^ s) = -1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm, hsm]
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact h2ne0 (by linear_combination -h)
  have hx_pow_succ : x ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hodvd : orderOf x ∣ 2 ^ (s + 1) := orderOf_dvd_of_pow_eq_one hx_pow_succ
  have honot : ¬ orderOf x ∣ 2 ^ s := by
    intro h
    exact hneg_ne (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hodvd
  have hkeq : k = s + 1 := by
    by_contra hne
    have hk_le_s : k ≤ s := by omega
    exact honot (hk_eq ▸ Nat.pow_dvd_pow 2 hk_le_s)
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h2pow_dvd : 2 ^ (s + 1) ∣ p - 1 := hkeq ▸ hk_eq ▸ orderOf_dvd_of_pow_eq_one hflt
  have h3_dvd : 3 ∣ p - 1 := by omega
  have hcop : Nat.Coprime 3 (2 ^ (s + 1)) :=
    ((by decide : Nat.Coprime 3 2)).pow_right (s + 1)
  exact hcop.mul_dvd_of_dvd_of_dvd h3_dvd h2pow_dvd

private theorem three_mul_fermat_two_pow_dvd {p s : ℕ}
    (hs : 1 < s) (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 ^ s) + 1) (hmod12 : p % 12 = 1) :
    3 * 2 ^ (s + 2) ∣ p - 1 := by
  have hF : p ∣ Nat.fermatNumber s := by unfold Nat.fermatNumber; exact hdvd
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s p hs hp hF
  have h2pow_dvd : 2 ^ (s + 2) ∣ p - 1 := ⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩
  have h3_dvd : 3 ∣ p - 1 := by have := hp.two_le; omega
  have hcop : Nat.Coprime 3 (2 ^ (s + 2)) :=
    ((by decide : Nat.Coprime 3 2)).pow_right (s + 2)
  exact hcop.mul_dvd_of_dvd_of_dvd h3_dvd h2pow_dvd

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H1 := by
  intro h₁ h₂ c hc hcf
  obtain ⟨K₁, hK₁⟩ := h₁ c hc hcf
  obtain ⟨K₂, hK₂⟩ := h₂ c hc hcf
  let M₅ := 2 ^ (2 * 5 ^ c.factorization 5) + 2
  refine ⟨max M₅ (K₁ + K₂), ?_⟩
  intro a S b u ha hae hcard hsub hp hbal
  by_cases hfive : ∃ t : ℕ, a = 2 * 5 ^ t
  · obtain ⟨t, ht_eq⟩ := hfive
    have ht_le : t ≤ c.factorization 5 := exp_le_of_two_mul_five_pow ht_eq hc hp hbal
    have ha_le : a ≤ 2 * 5 ^ c.factorization 5 :=
      ht_eq ▸ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ht_le)
    have hseed_le : 2 ^ a + 1 ≤ 2 ^ (2 * 5 ^ c.factorization 5) + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ha_le) 1
    have hrange : S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1) ⊆ Finset.range M₅ := by
      intro p hp'
      obtain ⟨_, hdvd, _⟩ := Finset.mem_filter.mp hp'
      have hple : p ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
      exact Finset.mem_range.mpr (lt_of_le_of_lt (hple.trans hseed_le) (by dsimp [M₅]; omega))
    calc
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1)).card ≤ (Finset.range M₅).card :=
        Finset.card_le_card hrange
      _ = M₅ := Finset.card_range M₅
      _ ≤ max M₅ (K₁ + K₂) := le_max_left _ _
  · set s := a.factorization 2
    set F := 2 ^ (2 ^ s) + 1
    set Q := (2 ^ a + 1) / F
    have ha0 : 0 < a := by omega
    have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := hae; exact ⟨k, by omega⟩
    have hs1 : 1 ≤ s := Nat.prime_two.factorization_pos_of_dvd ha0.ne' h2a
    have hFdvd : F ∣ 2 ^ a + 1 := fermat_dvd_seed_of_pos ha0
    have hFQ : F * Q = 2 ^ a + 1 := Nat.mul_div_cancel' hFdvd
    let WF := S.filter (fun p => p ∣ F ∧ p % 12 = 1)
    let WQ := S.filter (fun p => p ∣ Q ∧ p % 12 = 1)
    have hcover : S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1) ⊆ WF ∪ WQ := by
      intro p hp'
      obtain ⟨hps, hdvd, h12⟩ := Finset.mem_filter.mp hp'
      rw [← hFQ] at hdvd
      rcases (hp p hps).1.dvd_mul.mp hdvd with hpF | hpQ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hps, hpF, h12⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hps, hpQ, h12⟩)
    have hWF_le : WF.card ≤ K₁ := by
      by_cases h4a : 4 ∣ a
      · have hs2 : 1 < s := by
          have hpow : 2 ^ 2 ∣ a := h4a
          have hv := (Nat.prime_two.pow_dvd_iff_le_factorization ha0.ne').mp hpow
          omega
        have hsubF : WF ⊆ S.filter (fun p => p ∣ F ∧ 3 * 2 ^ (s + 2) ∣ p - 1) := by
          intro p hp'
          obtain ⟨hps, hpF, h12⟩ := Finset.mem_filter.mp hp'
          exact Finset.mem_filter.mpr ⟨hps, hpF,
            three_mul_fermat_two_pow_dvd hs2 (hp p hps).1 hpF h12⟩
        exact (Finset.card_le_card hsubF).trans (hK₁ a S ha h4a hcard hsub hp hbal)
      · have hs_eq1 : s = 1 := by
          by_contra hne
          have hs2 : 2 ≤ s := by omega
          exact h4a ((Nat.pow_dvd_pow 2 hs2).trans (Nat.ordProj_dvd a 2))
        have hWF_emp : WF = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hps ⟨hpF, h12⟩
          have hF5 : F = 5 := by dsimp [F]; rw [hs_eq1]; norm_num
          rw [hF5] at hpF
          have hp5 : p = 5 :=
            ((by decide : Nat.Prime 5).dvd_iff_eq (hp p hps).1.ne_one).mp hpF |>.symm
          rw [hp5] at h12
          exact (by decide : 5 % 12 ≠ 1) h12
        rw [hWF_emp, Finset.card_empty]
        exact Nat.zero_le _
    have hWQ_le : WQ.card ≤ K₂ := by
      by_cases hm1 : 1 < ordCompl[2] a
      · have hsubQ : WQ ⊆ S.filter (fun p => p ∣ Q ∧ 3 * 2 ^ (s + 1) ∣ p - 1) := by
          intro p hp'
          obtain ⟨hps, hpQ, h12⟩ := Finset.mem_filter.mp hp'
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hps)).1
          have hp_seed : p ∣ 2 ^ a + 1 := hFQ ▸ dvd_mul_of_dvd_right hpQ F
          exact Finset.mem_filter.mpr ⟨hps, hpQ,
            three_mul_two_pow_succ_dvd (hp p hps).1 hp3 ha0 hp_seed h12⟩
        exact (Finset.card_le_card hsubQ).trans
          (hK₂ a S ha hae hm1 hfive hcard hsub hp hbal)
      · have hm_pos : 0 < ordCompl[2] a := Nat.ordCompl_pos 2 ha0.ne'
        have hm_eq1 : ordCompl[2] a = 1 := by omega
        have ha_pow : a = 2 ^ s := by
          have hsm := Nat.ordProj_mul_ordCompl_eq_self a 2
          change 2 ^ s * ordCompl[2] a = a at hsm
          rw [hm_eq1, mul_one] at hsm
          exact hsm.symm
        have hQ1 : Q = 1 := by
          dsimp [Q, F]
          rw [← ha_pow]
          exact Nat.div_self (by positivity)
        have hWQ_emp : WQ = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hps ⟨hpQ, _⟩
          rw [hQ1] at hpQ
          exact (hp p hps).1.not_dvd_one hpQ
        rw [hWQ_emp, Finset.card_empty]
        exact Nat.zero_le _
    calc
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1)).card ≤ (WF ∪ WQ).card :=
        Finset.card_le_card hcover
      _ ≤ WF.card + WQ.card := Finset.card_union_le _ _
      _ ≤ K₁ + K₂ := Nat.add_le_add hWF_le hWQ_le
      _ ≤ max M₅ (K₁ + K₂) := le_max_right _ _

/-- Both sub-bounds follow back from the parent `1 mod 12` seed bound with the same constant. -/
theorem estimates_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.H1) :
    H1 ∧ H2 := by
  constructor
  · intro c hc hcf
    obtain ⟨K, hK⟩ := h c hc hcf
    refine ⟨K, ?_⟩
    intro a S b u ha h4a hcard hsub hp hbal
    have hae : Even a := by obtain ⟨k, rfl⟩ := h4a; exact ⟨2 * k, by ring⟩
    have hFdvd : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 :=
      fermat_dvd_seed_of_pos (by omega)
    have hinc : S.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        3 * 2 ^ (a.factorization 2 + 2) ∣ p - 1) ⊆
        S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1) := by
      intro p hp'
      obtain ⟨hps, hpF, hdiv⟩ := Finset.mem_filter.mp hp'
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hps)).1
      have h12 : 12 ∣ p - 1 := by
        have hpow : 4 ∣ 2 ^ (a.factorization 2 + 2) :=
          Nat.pow_dvd_pow 2 (by omega : 2 ≤ a.factorization 2 + 2)
        exact (show 12 = 3 * 4 by decide) ▸ (mul_dvd_mul_left 3 hpow).trans hdiv
      exact Finset.mem_filter.mpr ⟨hps, hpF.trans hFdvd, by omega⟩
    exact (Finset.card_le_card hinc).trans (hK a S ha hae hcard hsub hp hbal)
  · intro c hc hcf
    obtain ⟨K, hK⟩ := h c hc hcf
    refine ⟨K, ?_⟩
    intro a S b u ha hae _ _ hcard hsub hp hbal
    have ha0 : 0 < a := by omega
    have h2a : 2 ∣ a := by obtain ⟨k, hk⟩ := hae; exact ⟨k, by omega⟩
    have hs1 : 1 ≤ a.factorization 2 := Nat.prime_two.factorization_pos_of_dvd ha0.ne' h2a
    have hFdvd : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := fermat_dvd_seed_of_pos ha0
    have hQdvd : (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1) ∣ 2 ^ a + 1 :=
      Nat.div_dvd_of_dvd hFdvd
    have hinc : S.filter (fun p => p ∣ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1) ∧
        3 * 2 ^ (a.factorization 2 + 1) ∣ p - 1) ⊆
        S.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 12 = 1) := by
      intro p hp'
      obtain ⟨hps, hpQ, hdiv⟩ := Finset.mem_filter.mp hp'
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hps)).1
      have h12 : 12 ∣ p - 1 := by
        have hpow : 4 ∣ 2 ^ (a.factorization 2 + 1) :=
          Nat.pow_dvd_pow 2 (by omega : 2 ≤ a.factorization 2 + 1)
        exact (show 12 = 3 * 4 by decide) ▸ (mul_dvd_mul_left 3 hpow).trans hdiv
      exact Finset.mem_filter.mpr ⟨hps, hpQ.trans hQdvd, by omega⟩
    exact (Finset.card_le_card hinc).trans (hK a S ha hae hcard hsub hp hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1
