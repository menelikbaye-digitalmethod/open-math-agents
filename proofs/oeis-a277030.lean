import OMAStatements.S_oeis_a277030
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

namespace OMA.P_oeis_a277030

open OMA.S_oeis_a277030

private lemma carmichael_pos (n : ℕ) [NeZero n] : 0 < carmichael n :=
  Monoid.exponent_pos_of_exists (n := Fintype.card (ZMod n)ˣ) Fintype.card_pos (fun _ => pow_card_eq_one)

private lemma carmichael_dvd_totient (n : ℕ) [NeZero n] : carmichael n ∣ Nat.totient n := by
  unfold carmichael
  rw [← ZMod.card_units_eq_totient]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one (fun _ => pow_card_eq_one)

private lemma carmichael_dvd_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    carmichael m ∣ carmichael n := by
  unfold carmichael
  have hsurj : Function.Surjective (Units.map (ZMod.castHom h (ZMod m)).toMonoidHom) :=
    ZMod.unitsMap_surjective h
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  obtain ⟨v, rfl⟩ := hsurj u
  rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]

/-- Lifting `5^(2^k) ≡ 1 + 2^(k+2) (mod 2^(k+3))` for `k ≥ 0`. -/
private lemma five_pow_two_pow (k : ℕ) :
    ∃ t : ℕ, Odd t ∧ 5 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * t := by
  induction k with
  | zero => exact ⟨1, ⟨0, rfl⟩, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨t, ⟨u, rfl⟩, ht⟩
    refine ⟨(2 * u + 1) * (1 + 2 ^ (k + 1) * (2 * u + 1)), ?_, ?_⟩
    · refine ⟨u + (2 * u + 1) * (2 ^ k * (2 * u + 1)), ?_⟩
      rw [pow_succ]; ring
    · rw [pow_succ, pow_mul, ht]
      have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
      rw [h2, h1]
      ring

private lemma two_pow_le_carmichael_two_pow {e : ℕ} (he : 4 ≤ e) :
    2 ^ (e - 2) ≤ carmichael (2 ^ e) := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have h5cop : Nat.Coprime 5 (2 ^ e) := by
    apply Nat.Coprime.pow_right
    decide
  let u : (ZMod (2 ^ e))ˣ := ZMod.unitOfCoprime 5 h5cop
  have hord : orderOf u ∣ carmichael (2 ^ e) :=
    orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one u)
  have hne : u ^ (2 ^ (e - 3)) ≠ 1 := by
    intro h1
    have hval : ((5 : ℕ) : ZMod (2 ^ e)) ^ (2 ^ (e - 3)) = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    rw [← Nat.cast_pow] at hval
    have hdvd : 2 ^ e ∣ 5 ^ (2 ^ (e - 3)) - 1 := by
      have hsub : ((5 ^ (2 ^ (e - 3)) - 1 : ℕ) : ZMod (2 ^ e)) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_one, hval, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
    obtain ⟨t, ht_odd, ht_eq⟩ := five_pow_two_pow (e - 3)
    have hsub_eq : 5 ^ (2 ^ (e - 3)) - 1 = 2 ^ (e - 1) * t := by
      have : e - 3 + 2 = e - 1 := by omega
      rw [ht_eq, this]; omega
    rw [hsub_eq] at hdvd
    have h2e : 2 ^ e = 2 ^ (e - 1) * 2 := by
      rw [← pow_succ, show e - 1 + 1 = e by omega]
    rw [h2e] at hdvd
    have h2t : 2 ∣ t := (mul_dvd_mul_iff_left (by positivity : 2 ^ (e - 1) ≠ 0)).mp hdvd
    rcases ht_odd with ⟨m, rfl⟩
    omega
  have hpow_eq : u ^ (2 ^ (e - 2)) = 1 := by
    apply Units.ext
    have : ((5 : ℕ) : ZMod (2 ^ e)) ^ (2 ^ (e - 2)) = 1 := by
      obtain ⟨t, _, ht_eq⟩ := five_pow_two_pow (e - 2)
      have heq : 5 ^ (2 ^ (e - 2)) = 1 + 2 ^ e * t := by
        rwa [show e - 2 + 2 = e by omega] at ht_eq
      rw [← Nat.cast_pow, heq, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, add_zero]
    simpa [u] using this
  have hdvd_ord : orderOf u ∣ 2 ^ (e - 2) := orderOf_dvd_of_pow_eq_one hpow_eq
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd_ord
  rcases hdvd_ord with ⟨k, hkle, hk_eq⟩
  have hkeq : k = e - 2 := by
    by_contra hne_k
    have hklt : k ≤ e - 3 := by omega
    have hdiv : orderOf u ∣ 2 ^ (e - 3) := by
      rw [hk_eq]; exact Nat.pow_dvd_pow 2 hklt
    exact hne (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  rw [hkeq] at hk_eq
  have hpos := carmichael_pos (2 ^ e)
  have hle := Nat.le_of_dvd hpos hord
  omega

private lemma carmichael_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 1 ≤ e) :
    carmichael (p ^ e) = p ^ (e - 1) * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hodd : p ≠ 2 := by omega
  have hcyc : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hodd e
  unfold carmichael
  rw [hcyc.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega)]

private lemma exponent_le_carmichael {n p : ℕ} (hn : 2 ≤ n) (hn8 : n ≠ 8) (hn24 : n ≠ 24)
    (hp : p.Prime) : n.factorization p ≤ carmichael n := by
  have : NeZero n := ⟨by omega⟩
  set e := n.factorization p
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · omega
  have hdvd_pe : p ^ e ∣ n := Nat.ordProj_dvd n p
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcdvd : carmichael (p ^ e) ∣ carmichael n := carmichael_dvd_of_dvd hdvd_pe
  have hcpos : 0 < carmichael n := carmichael_pos n
  have hcle : carmichael (p ^ e) ≤ carmichael n := Nat.le_of_dvd hcpos hcdvd
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he1 : e = 1
    · omega
    · by_cases he2 : e = 2
      · have h4 : carmichael 4 = 2 := by
          have hd := carmichael_dvd_totient 4
          have htot : Nat.totient 4 = 2 := by decide
          rw [htot] at hd
          have hne1 : carmichael 4 ≠ 1 := by
            intro h1
            have : (ZMod.unitOfCoprime 3 (by decide) : (ZMod 4)ˣ) ^ 1 = 1 := by
              rw [← h1]; exact Monoid.pow_exponent_eq_one _
            revert this; decide
          have hpos4 := carmichael_pos 4
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        have : carmichael (2 ^ e) = 2 := by rw [he2]; exact h4
        omega
      · by_cases he3 : e = 3
        · -- 8 ∥ n and n ≠ 8, 24 ⇒ either 9 ∣ n or some prime q ≥ 5 divides n
          have h8n : 8 ∣ n := by simpa [he3] using hdvd_pe
          have h16n : ¬ 16 ∣ n := by
            intro h16
            have hle4 : 4 ≤ n.factorization 2 :=
              (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using h16)
            omega
          set m := n / 8
          have hnm : n = 8 * m := (Nat.mul_div_cancel' h8n).symm
          have hm_odd : ¬ 2 ∣ m := by
            intro ⟨c, hc⟩; apply h16n; exact ⟨c, by omega⟩
          have hm_ne1 : m ≠ 1 := by intro h1; apply hn8; omega
          have hm_ne3 : m ≠ 3 := by intro h3; apply hn24; omega
          have hm_pos : 0 < m := by omega
          have hm_ge2 : 2 ≤ m := by omega
          by_cases h9 : 9 ∣ m
          · have h9n : 3 ^ 2 ∣ n := dvd_trans (by simpa using h9) ⟨8, by linarith⟩
            have : NeZero (3 ^ 2) := ⟨by norm_num⟩
            have hc9 : carmichael (3 ^ 2) = 6 := by
              rw [carmichael_odd_prime_pow (by decide) (by norm_num) (by norm_num)]; norm_num
            have hle9 := Nat.le_of_dvd hcpos (carmichael_dvd_of_dvd h9n)
            omega
          · -- m has a prime factor q ≥ 5
            have hexq : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ m := by
              by_cases h3m : 3 ∣ m
              · set m' := m / 3
                have hmm' : m = 3 * m' := (Nat.mul_div_cancel' h3m).symm
                have hm'_ge2 : 2 ≤ m' := by
                  by_contra hlt
                  have hle1 : m' ≤ 1 := by omega
                  interval_cases m'
                  · exact absurd (show m = 0 by omega) (by omega)
                  · exact hm_ne3 (by omega)
                let q := m'.minFac
                have hq : q.Prime := Nat.minFac_prime (by omega)
                have hqm' : q ∣ m' := Nat.minFac_dvd m'
                have hqm : q ∣ m := dvd_trans hqm' ⟨3, by linarith⟩
                have hq2 : q ≠ 2 := fun h => hm_odd (h ▸ hqm)
                have hq3 : q ≠ 3 := fun h => h9 (by rw [hmm']; exact mul_dvd_mul_left 3 (h ▸ hqm'))
                have hq4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
                have hq2le := hq.two_le
                exact ⟨q, hq, by omega, hqm⟩
              · let q := m.minFac
                have hq : q.Prime := Nat.minFac_prime (by omega)
                have hqm : q ∣ m := Nat.minFac_dvd m
                have hq2 : q ≠ 2 := fun h => hm_odd (h ▸ hqm)
                have hq3 : q ≠ 3 := fun h => h3m (h ▸ hqm)
                have hq4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
                have hq2le := hq.two_le
                exact ⟨q, hq, by omega, hqm⟩
            rcases hexq with ⟨q, hq, hq5, hqm⟩
            have hqn : q ^ 1 ∣ n := dvd_trans (by simpa using hqm) ⟨8, by linarith⟩
            have : NeZero (q ^ 1) := ⟨by simpa using hq.ne_zero⟩
            have hcq : carmichael (q ^ 1) = q - 1 := by
              rw [carmichael_odd_prime_pow hq (by omega) (by norm_num)]; simp
            have hleq := Nat.le_of_dvd hcpos (carmichael_dvd_of_dvd hqn)
            omega
        · have he4 : 4 ≤ e := by omega
          have h2le := two_pow_le_carmichael_two_pow he4
          have hlin : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 2) := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ih =>
              by_cases hk4 : k = 3
              · subst hk4; norm_num
              · have hk4' : 4 ≤ k := by omega
                have h1 := ih hk4'
                have h2 : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
                  rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; ring
                omega
          have := hlin e he4
          omega
  · have hp3 : 2 < p := by have := hp.two_le; omega
    rw [carmichael_odd_prime_pow hp hp3 he_pos] at hcle
    have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * 3 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · have h1 := ih (by omega)
          have h2 : 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
          omega
    have h3 : 3 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left (by omega) (e - 1)
    have h4 : 2 ≤ p - 1 := by omega
    have h5 : 2 * 3 ^ (e - 1) ≤ p ^ (e - 1) * (p - 1) := by
      calc 2 * 3 ^ (e - 1) = 3 ^ (e - 1) * 2 := mul_comm _ _
        _ ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul h3 h4
    have h6 := hpow e he_pos
    omega

private lemma pow_totient_eq_pow_of_prime_pow {p e k m : ℕ} (hp : p.Prime) (_he : 1 ≤ e)
    (hle : e ≤ m) (hmk : m ≤ k) (hdvd : carmichael (p ^ e) ∣ k - m) (b : ℤ) :
    (b : ZMod (p ^ e)) ^ k = (b : ZMod (p ^ e)) ^ m := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  by_cases hpb : (p : ℤ) ∣ b
  · rcases hpb with ⟨c, rfl⟩
    have hpow_z : ∀ r : ℕ, e ≤ r → (((p : ℤ) * c : ℤ) : ZMod (p ^ e)) ^ r = 0 := by
      intro r hr
      rw [Int.cast_mul, Int.cast_natCast, mul_pow]
      have hpe : ((p : ZMod (p ^ e)) ^ r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact Nat.pow_dvd_pow p hr
      rw [hpe, zero_mul]
    rw [hpow_z k (by omega), hpow_z m hle]
  · have hcop : IsCoprime (b : ℤ) (p ^ e : ℤ) := by
      apply IsCoprime.pow_right
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpz.coprime_iff_not_dvd.mpr hpb).symm
    have hunit : IsUnit (b : ZMod (p ^ e)) := by
      rcases hcop with ⟨x, y, hxy⟩
      refine isUnit_iff_exists_inv.mpr ⟨(x : ZMod (p ^ e)), ?_⟩
      have hcast := congrArg (Int.cast (R := ZMod (p ^ e))) hxy
      push_cast at hcast
      have hpe0 : ((p : ZMod (p ^ e)) ^ e) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hpe0, mul_zero, add_zero] at hcast
      rw [mul_comm]
      exact hcast
    rcases hunit with ⟨u, hu⟩
    rw [← hu]
    have hkm : k = m + (k - m) := by omega
    rw [hkm, pow_add]
    have h1 : u ^ (k - m) = 1 := by
      unfold carmichael at hdvd
      rcases hdvd with ⟨t, ht⟩
      rw [ht, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    have h1' : (u : ZMod (p ^ e)) ^ (k - m) = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    rw [h1', mul_one]

private lemma zmod_eq_of_forall_prime_pow {n : ℕ} (hn : 1 ≤ n) {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → 1 ≤ n.factorization p →
      (x : ZMod (p ^ n.factorization p)) = (y : ZMod (p ^ n.factorization p))) :
    (x : ZMod n) = (y : ZMod n) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [← hprod, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Nat.mem_primeFactors] at hp hq
    exact (Nat.coprime_primes hp.1 hq.1 |>.mpr hpq).pow _ _ |>.isCoprime
  · intro p hp
    rw [Nat.mem_primeFactors] at hp
    have he : 1 ≤ n.factorization p :=
      (hp.1.dvd_iff_one_le_factorization (by omega)).mp hp.2.1
    have hxy := h p hp.1 he
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy
    exact_mod_cast hxy

private lemma carmichael_le_a {n : ℕ} (hn : 2 ≤ n) : carmichael n ≤ a n := by
  have : NeZero n := ⟨by omega⟩
  have hmem : a n ∈ {m : ℕ | ∀ b : ℤ, (b : ZMod n) ^ Nat.totient n = (b : ZMod n) ^ m} :=
    Nat.sInf_mem ⟨Nat.totient n, fun _ => rfl⟩
  have ha_pos : 0 < a n := by
    by_contra h0
    have ha0 : a n = 0 := by omega
    have h0b := hmem 0
    rw [ha0, pow_zero, Int.cast_zero, zero_pow (Nat.ne_of_gt (Nat.totient_pos.mpr (by omega)))] at h0b
    have h10 : (0 : ZMod n) ≠ 1 := by
      intro heq
      have := ZMod.one_eq_zero_iff.mp heq.symm
      omega
    exact h10 h0b
  have hdvd : carmichael n ∣ a n := by
    unfold carmichael
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    apply Units.ext
    have hb := hmem (u.val.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hb
    have htot : (u : ZMod n) ^ Nat.totient n = 1 := by
      have : u ^ Fintype.card (ZMod n)ˣ = 1 := pow_card_eq_one
      rw [ZMod.card_units_eq_totient] at this
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    rw [htot] at hb
    simpa using hb.symm
  exact Nat.le_of_dvd ha_pos hdvd

private lemma a_eq_carmichael {n : ℕ} (hn : 2 ≤ n) (hn8 : n ≠ 8) (hn24 : n ≠ 24) :
    a n = carmichael n := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm _ (carmichael_le_a hn)
  apply Nat.sInf_le
  intro b
  have hcdvd : carmichael n ∣ Nat.totient n := carmichael_dvd_totient n
  have hcle : carmichael n ≤ Nat.totient n :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcdvd
  have hsub_dvd : carmichael n ∣ Nat.totient n - carmichael n := by
    rcases hcdvd with ⟨t, ht⟩
    refine ⟨t - 1, ?_⟩
    rw [ht, Nat.mul_sub_left_distrib, mul_one]
  rw [← Int.cast_pow, ← Int.cast_pow]
  apply zmod_eq_of_forall_prime_pow (by omega)
  intro p hp he
  rw [Int.cast_pow, Int.cast_pow]
  have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpe_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hle_e : n.factorization p ≤ carmichael n := exponent_le_carmichael hn hn8 hn24 hp
  have hdvd_pe : carmichael (p ^ n.factorization p) ∣ Nat.totient n - carmichael n :=
    dvd_trans (carmichael_dvd_of_dvd hpe_dvd) hsub_dvd
  exact pow_totient_eq_pow_of_prime_pow hp he hle_e hcle hdvd_pe b

private lemma a_one : a 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro b
  exact Subsingleton.elim _ _

private lemma a_eight : a 8 = 4 := by
  have htot8 : Nat.totient 8 = 4 := by decide
  have hle : a 8 ≤ 4 := Nat.sInf_le (fun _ => by rw [htot8])
  have hmem : a 8 ∈ {m : ℕ | ∀ b : ℤ, (b : ZMod 8) ^ Nat.totient 8 = (b : ZMod 8) ^ m} :=
    Nat.sInf_mem ⟨4, fun _ => by rw [htot8]⟩
  have hne0 : a 8 ≠ 0 := by
    intro h0; have := hmem 0; rw [h0, htot8] at this; revert this; decide
  have hne1 : a 8 ≠ 1 := by
    intro h1; have := hmem 2; rw [h1, htot8] at this; revert this; decide
  have hne2 : a 8 ≠ 2 := by
    intro h2; have := hmem 2; rw [h2, htot8] at this; revert this; decide
  have hne3 : a 8 ≠ 3 := by
    intro h3; have := hmem 3; rw [h3, htot8] at this; revert this; decide
  omega

private lemma a_twentyfour : a 24 = 4 := by
  have htot24 : Nat.totient 24 = 8 := by decide
  have h4mem : ∀ b : ℤ, (b : ZMod 24) ^ 8 = (b : ZMod 24) ^ 4 := by
    intro b
    have hfin : ∀ x : ZMod 24, x ^ 8 = x ^ 4 := by decide
    exact hfin (b : ZMod 24)
  have hle : a 24 ≤ 4 := Nat.sInf_le (fun b => by rw [htot24]; exact h4mem b)
  have hmem : a 24 ∈ {m : ℕ | ∀ b : ℤ, (b : ZMod 24) ^ Nat.totient 24 = (b : ZMod 24) ^ m} :=
    Nat.sInf_mem ⟨4, fun b => by rw [htot24]; exact h4mem b⟩
  have hne0 : a 24 ≠ 0 := by
    intro h0; have := hmem 0; rw [h0, htot24] at this; revert this; decide
  have hne1 : a 24 ≠ 1 := by
    intro h1; have := hmem 2; rw [h1, htot24] at this; revert this; decide
  have hne2 : a 24 ≠ 2 := by
    intro h2; have := hmem 2; rw [h2, htot24] at this; revert this; decide
  have hne3 : a 24 ≠ 3 := by
    intro h3; have := hmem 5; rw [h3, htot24] at this; revert this; decide
  omega

private lemma carmichael_one : carmichael 1 = 1 := by
  unfold carmichael
  have hcard : Fintype.card (ZMod 1)ˣ = 1 := by decide
  have hd : Monoid.exponent (ZMod 1)ˣ ∣ 1 := by
    rw [← hcard]; exact Monoid.exponent_dvd_of_forall_pow_eq_one (fun _ => pow_card_eq_one)
  exact Nat.eq_one_of_dvd_one hd

private lemma carmichael_eight : carmichael 8 = 2 := by
  unfold carmichael
  have hd : Monoid.exponent (ZMod 8)ˣ ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
  have hpos := carmichael_pos 8
  have hne1 : Monoid.exponent (ZMod 8)ˣ ≠ 1 := by
    intro h1
    have h3 : (ZMod.unitOfCoprime 3 (by decide) : (ZMod 8)ˣ) ^ 1 = 1 := by
      rw [← h1]; exact Monoid.pow_exponent_eq_one _
    revert h3; decide
  have := Nat.le_of_dvd (by norm_num) hd
  unfold carmichael at hpos
  omega

private lemma carmichael_twentyfour : carmichael 24 = 2 := by
  unfold carmichael
  have hd : Monoid.exponent (ZMod 24)ˣ ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
  have hpos := carmichael_pos 24
  have hne1 : Monoid.exponent (ZMod 24)ˣ ≠ 1 := by
    intro h1
    have h5 : (ZMod.unitOfCoprime 5 (by decide) : (ZMod 24)ˣ) ^ 1 = 1 := by
      rw [← h1]; exact Monoid.pow_exponent_eq_one _
    revert h5; decide
  have := Nat.le_of_dvd (by norm_num) hd
  unfold carmichael at hpos
  omega

private theorem prove_main : type_of% @OMA.S_oeis_a277030.main := by
  refine ⟨a_one, a_eight, a_twentyfour, fun n hn hn8 hn24 => a_eq_carmichael hn hn8 hn24, ?_⟩
  intro n hn
  constructor
  · intro hlt
    by_cases hn1 : n = 1
    · subst hn1; rw [a_one, carmichael_one] at hlt; omega
    · by_contra hnot
      push Not at hnot
      have heq := a_eq_carmichael (by omega) hnot.1 hnot.2
      omega
  · rintro (rfl | rfl)
    · rw [a_eight, carmichael_eight]; norm_num
    · rw [a_twentyfour, carmichael_twentyfour]; norm_num

end OMA.P_oeis_a277030

theorem OMA.solution : type_of% @OMA.S_oeis_a277030.main :=
  OMA.P_oeis_a277030.prove_main
