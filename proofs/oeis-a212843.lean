import OMAStatements.S_oeis_a212843
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

namespace OMA.P_oeis_a212843

open OMA.S_oeis_a212843

/-! ### Korselt's necessary conditions for Carmichael numbers -/

private lemma carmichael_not_sq_dvd {n p : ℕ} (hc : IsCarmichael n) (hp : p.Prime) :
    ¬ (p ^ 2 ∣ n) := by
  intro hsq
  have hn0 : n ≠ 0 := by have := hc.1; omega
  set k := n.factorization p
  have hk2 : 2 ≤ k := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn0).mpr hsq p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  set m := n / p ^ k
  have hnm : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop : Nat.Coprime (p ^ k) m := by
    have hndp : ¬ (p ∣ m) := by
      intro hpm; rcases hpm with ⟨t, ht⟩
      have hdiv : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht, pow_succ]; ring⟩
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0).mpr hdiv p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at hle; omega
    exact (hp.coprime_iff_not_dvd.mpr hndp).pow_left k
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop (p + 1) 1
  have hcop_a_pk : Nat.Coprime a (p ^ k) := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha1]
    have hnd : ¬ (p ∣ p + 1) := fun h => by
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
      exact hp.not_dvd_one h1
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k
  have hcop_a_m : Nat.Coprime a m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha2]
    exact Nat.coprime_one_left m
  have hcop_a_n : Nat.Coprime a n := by
    rw [← hnm]; exact hcop_a_pk.mul_right hcop_a_m
  have hflt : a ^ (n - 1) ≡ 1 [MOD n] := hc.2.2 a hcop_a_n
  have hmod_p2 : a ^ (n - 1) ≡ 1 [MOD p ^ 2] := hflt.of_dvd hsq
  have ha_p2 : a ≡ p + 1 [MOD p ^ 2] := ha1.of_dvd (Nat.pow_dvd_pow p hk2)
  have hpow_p2 : (p + 1) ^ (n - 1) ≡ 1 [MOD p ^ 2] := (ha_p2.pow (n - 1)).symm.trans hmod_p2
  -- Expand (1 + p)^(n - 1) mod p^2: (p + 1)^r ≡ 1 + r * p (mod p^2)
  have hlin : ∀ r : ℕ, (p + 1) ^ r ≡ 1 + r * p [MOD p ^ 2] := by
    intro r
    induction r with
    | zero => simp [Nat.ModEq]
    | succ r ih =>
      calc (p + 1) ^ (r + 1) = (p + 1) ^ r * (p + 1) := by rw [pow_succ]
        _ ≡ (1 + r * p) * (p + 1) [MOD p ^ 2] := ih.mul_right (p + 1)
        _ = 1 + (r + 1) * p + r * p ^ 2 := by ring
        _ ≡ 1 + (r + 1) * p [MOD p ^ 2] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  have hcongr : 1 + (n - 1) * p ≡ 1 [MOD p ^ 2] := (hlin (n - 1)).symm.trans hpow_p2
  have hdvd : p ^ 2 ∣ (n - 1) * p := by
    have h2 : 1 + (n - 1) * p ≡ 1 + 0 [MOD p ^ 2] := by simpa [add_zero] using hcongr
    have h3 : (n - 1) * p ≡ 0 [MOD p ^ 2] := Nat.ModEq.add_left_cancel' 1 h2
    exact Nat.dvd_of_mod_eq_zero h3
  have hp_dvd_nm1 : p ∣ n - 1 := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (n - 1) * p = (p * t) * p := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have h1 : p ∣ 1 := by
    have : n - 1 + 1 = n := by have := hc.1; omega
    exact (Nat.dvd_add_right hp_dvd_nm1).mp (by rwa [this])
  exact hp.not_dvd_one h1

private lemma carmichael_pred_dvd {n p : ℕ} (hc : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    (p - 1) ∣ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by have := hc.1; omega
  have hnsq : ¬ (p ^ 2 ∣ n) := carmichael_not_sq_dvd hc hp
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  have hcop_pm : Nat.Coprime p m := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv; rcases hdiv with ⟨t, ht⟩
    exact hnsq ⟨t, by rw [← hpm, ht]; ring⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set r := (g : ZMod p).val
  have hr_cop : Nat.Coprime r p := by
    have hu : IsUnit (r : ZMod p) := by
      have : ((r : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val (g : ZMod p)
      rw [this]; exact Units.isUnit g
    exact (ZMod.isUnit_iff_coprime r p).mp hu
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop_pm r 1
  have hcop_a_p : Nat.Coprime a p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha1]; exact hr_cop
  have hcop_a_m : Nat.Coprime a m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha2]; exact Nat.coprime_one_left m
  have hcop_a_n : Nat.Coprime a n := by rw [← hpm]; exact hcop_a_p.mul_right hcop_a_m
  have hflt : a ^ (n - 1) ≡ 1 [MOD n] := hc.2.2 a hcop_a_n
  have hmod_p : a ^ (n - 1) ≡ 1 [MOD p] := hflt.of_dvd hpn
  have ha_zmod : (a : ZMod p) = (g : ZMod p) := by
    have h1 : (a : ZMod p) = (r : ZMod p) := (ZMod.natCast_eq_natCast_iff a r p).mpr ha1
    rw [h1]; exact ZMod.natCast_zmod_val (g : ZMod p)
  have hgpow : g ^ (n - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha_zmod, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmod_p
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hgpow

private lemma prod_primeFactors_eq {n : ℕ} (hc : IsCarmichael n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    exact carmichael_not_sq_dvd hc hp (by simpa [pow_two] using hsq)
  exact Nat.prod_primeFactors_of_squarefree hsq

private lemma carmichael_card_primeFactors_ge_three {n : ℕ} (hc : IsCarmichael n) :
    3 ≤ n.primeFactors.card := by
  have hprod := prod_primeFactors_eq hc
  by_contra hlt
  have hle : n.primeFactors.card ≤ 2 := by omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    have := hc.1; omega
  · rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨p, hp_eq⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; exact Finset.mem_singleton_self p)
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hc.2.1 (hprod ▸ hp)
  · rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨p, q, hpq, hset⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
    rw [hset, Finset.prod_pair hpq] at hprod
    have hdp : p ∣ n := ⟨q, hprod.symm⟩
    have hdq : q ∣ n := ⟨p, by rw [mul_comm, hprod]⟩
    have h1 := carmichael_pred_dvd hc hp hdp
    have h2 := carmichael_pred_dvd hc hq hdq
    -- WLOG p < q or q < p
    rcases lt_or_gt_of_ne hpq with hlt_pq | hgt_pq
    · have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hnm1 : n - 1 = p * (q - 1) + (p - 1) := by
        have hsum : p * (q - 1) + (p - 1) + 1 = p * q := by
          zify [show 1 ≤ p by omega, show 1 ≤ q by omega]; ring
        omega
      have hdvd : (q - 1) ∣ (p - 1) := by
        rw [hnm1] at h2
        exact (Nat.dvd_add_right (dvd_mul_left (q - 1) p)).mp h2
      have hle_pq := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hnm1 : n - 1 = q * (p - 1) + (q - 1) := by
        have hsum : q * (p - 1) + (q - 1) + 1 = p * q := by
          zify [show 1 ≤ p by omega, show 1 ≤ q by omega]; ring
        omega
      have hdvd : (p - 1) ∣ (q - 1) := by
        rw [hnm1] at h1
        exact (Nat.dvd_add_right (dvd_mul_left (p - 1) q)).mp h1
      have hle_qp := Nat.le_of_dvd (by omega) hdvd
      omega

/-! ### Part 1: 561 is a Carmichael number ≡ 1 (mod 10) with prime factor 3 -/

private lemma isCarmichael_561 : IsCarmichael 561 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a hcop
  have h561 : (561 : ℕ) = 3 * (11 * 17) := by norm_num
  have hmod : ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ 560 → a ^ 560 ≡ 1 [MOD p] := by
    intro p hp hpd hdvd
    have hcop_ap : Nat.Coprime a p := hcop.coprime_dvd_right hpd
    have : Fact p.Prime := ⟨hp⟩
    have hnz : (a : ZMod p) ≠ 0 := by
      intro h0
      have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
      have hd1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hpa (dvd_refl p)
      rw [hcop_ap.gcd_eq_one] at hd1
      exact hp.not_dvd_one hd1
    rcases hdvd with ⟨k, hk⟩
    have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
    have hpow : (a : ZMod p) ^ 560 = 1 := by rw [hk, pow_mul, hflt, one_pow]
    exact (ZMod.natCast_eq_natCast_iff (a ^ 560) 1 p).mp (by simpa using hpow)
  have h3 : a ^ 560 ≡ 1 [MOD 3] := hmod 3 (by norm_num) (by norm_num) (by norm_num)
  have h11 : a ^ 560 ≡ 1 [MOD 11] := hmod 11 (by norm_num) (by norm_num) (by norm_num)
  have h17 : a ^ 560 ≡ 1 [MOD 17] := hmod 17 (by norm_num) (by norm_num) (by norm_num)
  have h187 : a ^ 560 ≡ 1 [MOD 11 * 17] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 11 17)).mp ⟨h11, h17⟩
  have hfull : a ^ 560 ≡ 1 [MOD 3 * (11 * 17)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 3 (11 * 17))).mp ⟨h3, h187⟩
  simpa [h561] using hfull

/-! ### Part 2: Mod 10 and Mod 30 classification -/

private lemma prod_mod10_eq_one (s : Finset ℕ) (h : ∀ p ∈ s, p % 10 = 1) :
    (∏ p ∈ s, p) % 10 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self a s),
        ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]

private lemma prime_mod30_cases {p : ℕ} (hp : p.Prime) (h10 : p % 10 = 1) :
    p % 30 = 1 ∨ p % 30 = 11 := by
  have hne3 : p ≠ 3 := by omega
  have hnd3 : ¬ (3 ∣ p) := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  omega

private lemma prod_mod30_of_mod30 (s : Finset ℕ) (h : ∀ p ∈ s, p % 30 = 1 ∨ p % 30 = 11) :
    (∏ p ∈ s, p) % 30 = if Even (s.filter (fun p => p % 30 = 11)).card then 1 else 11 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.filter_insert]
    rcases ha' with ha1 | ha11
    · rw [if_neg (by omega : ¬ a % 30 = 11)]
      split_ifs with hev
      · rw [Nat.mul_mod, ha1, ih', if_pos hev]
      · rw [Nat.mul_mod, ha1, ih', if_neg hev]
    · rw [if_pos ha11, Finset.card_insert_of_notMem (by simp [ha])]
      split_ifs with hev
      · have hnot : ¬ Even (s.filter (fun p => p % 30 = 11)).card := by
          intro h1; rcases hev with ⟨k, hk⟩; rcases h1 with ⟨j, hj⟩; omega
        rw [Nat.mul_mod, ha11, ih', if_neg hnot]
      · have hev' : Even (s.filter (fun p => p % 30 = 11)).card := by
          rcases Nat.even_or_odd (s.filter (fun p => p % 30 = 11)).card with h1 | ⟨j, hj⟩
          · exact h1
          · exact absurd ⟨j + 1, by omega⟩ hev
        rw [Nat.mul_mod, ha11, ih', if_pos hev']

private lemma prod_gt_one_of_nonempty (s : Finset ℕ) (hne : s.Nonempty) (h : ∀ p ∈ s, 2 ≤ p) :
    1 < ∏ p ∈ s, p := by
  classical
  rcases hne with ⟨a, ha⟩
  rw [← Finset.mul_prod_erase s (fun x => x) ha]
  have h1 : 2 ≤ a := h a ha
  have h2 : 1 ≤ ∏ x ∈ s.erase a, x := Finset.one_le_prod' (fun x hx => by have := h x (Finset.mem_of_mem_erase hx); omega)
  nlinarith

private lemma prove_main :
    (∀ C : ℕ, IsCarmichael C → (∀ p : ℕ, p.Prime → p ∣ C → p % 10 = 1) → C % 10 = 1) ∧
    (∃ C : ℕ, IsCarmichael C ∧ C % 10 = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ C ∧ p % 10 ≠ 1) ∧
    (∀ C : ℕ, IsCarmichael C → (∀ p : ℕ, p.Prime → p ∣ C → p % 10 = 1) →
      (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ C = (30 * a + 1) * (30 * b + 1) * (30 * c + 1)) ∨
      (∃ a b c : ℕ, C = (30 * a + 11) * (30 * b + 11) * (30 * c + 11)) ∨
      (∃ a b c : ℕ, 0 < a ∧ C = (30 * a + 1) * (30 * b + 11) * (30 * c + 11))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC h10
    rw [← prod_primeFactors_eq hC]
    exact prod_mod10_eq_one C.primeFactors (fun p hp =>
      h10 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  · exact ⟨561, isCarmichael_561, by norm_num, 3, by norm_num, by norm_num, by norm_num⟩
  · intro C hC h10
    classical
    set S := C.primeFactors
    have hprod : ∏ p ∈ S, p = C := prod_primeFactors_eq hC
    have hcard : 3 ≤ S.card := carmichael_card_primeFactors_ge_three hC
    have hS30 : ∀ p ∈ S, p % 30 = 1 ∨ p % 30 = 11 := fun p hp =>
      prime_mod30_cases (Nat.prime_of_mem_primeFactors hp)
        (h10 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have hSge2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    set S11 := S.filter (fun p => p % 30 = 11)
    by_cases h11_ge2 : 2 ≤ S11.card
    · -- Pick two distinct elements q1, q2 in S11
      obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S11.card)
      have hq1S : q1 ∈ S := (Finset.mem_filter.mp hq1).1
      have hq2S : q2 ∈ S := (Finset.mem_filter.mp hq2).1
      have hq1_11 : q1 % 30 = 11 := (Finset.mem_filter.mp hq1).2
      have hq2_11 : q2 % 30 = 11 := (Finset.mem_filter.mp hq2).2
      set R := (S.erase q1).erase q2
      have hRne : R.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hE
        have hq2_in : q2 ∈ S.erase q1 := Finset.mem_erase.mpr ⟨hne.symm, hq2S⟩
        have hc1 : (S.erase q1).card = S.card - 1 := Finset.card_erase_of_mem hq1S
        have hc2 : R.card = (S.erase q1).card - 1 := Finset.card_erase_of_mem hq2_in
        rw [hE, Finset.card_empty] at hc2; omega
      have hRprod : q1 * (q2 * ∏ p ∈ R, p) = C := by
        have hq2_in : q2 ∈ S.erase q1 := Finset.mem_erase.mpr ⟨hne.symm, hq2S⟩
        rw [Finset.mul_prod_erase (S.erase q1) (fun x => x) hq2_in, Finset.mul_prod_erase S (fun x => x) hq1S, hprod]
      set r := ∏ p ∈ R, p
      have hr_gt1 : 1 < r := prod_gt_one_of_nonempty R hRne (fun p hp =>
        hSge2 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
      have hr30 : r % 30 = 1 ∨ r % 30 = 11 := by
        have hmod := prod_mod30_of_mod30 R (fun p hp =>
          hS30 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
        split_ifs at hmod <;> [exact Or.inl hmod; exact Or.inr hmod]
      rcases hr30 with hr1 | hr11
      · right; right
        refine ⟨r / 30, q1 / 30, q2 / 30, by omega, ?_⟩
        rw [← hRprod]
        have hr_eq : r = 30 * (r / 30) + 1 := by omega
        have hq1_eq : q1 = 30 * (q1 / 30) + 11 := by omega
        have hq2_eq : q2 = 30 * (q2 / 30) + 11 := by omega
        rw [← hr_eq, ← hq1_eq, ← hq2_eq]; ring
      · right; left
        refine ⟨r / 30, q1 / 30, q2 / 30, ?_⟩
        rw [← hRprod]
        have hr_eq : r = 30 * (r / 30) + 11 := by omega
        have hq1_eq : q1 = 30 * (q1 / 30) + 11 := by omega
        have hq2_eq : q2 = 30 * (q2 / 30) + 11 := by omega
        rw [← hr_eq, ← hq1_eq, ← hq2_eq]; ring
    · -- S11.card ≤ 1, so S has at least 2 elements ≡ 1 (mod 30)
      -- In fact S11.card CANNOT be 1 because any p ≡ 1 (mod 30) forces 3 ∣ C - 1!
      have hS11_zero : S11.card = 0 := by
        by_contra hne0
        have hS11_eq1 : S11.card = 1 := by omega
        have hnot_even : ¬ Even S11.card := by rw [hS11_eq1]; decide
        have hC30 : C % 30 = 11 := by
          rw [← hprod, prod_mod30_of_mod30 S hS30, if_neg hnot_even]
        -- Pick an element p0 ∈ S \ S11 (exists since S.card ≥ 3 > 1)
        have hne_s1 : (S \ S11).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hE
          have hsub : S ⊆ S11 := Finset.sdiff_eq_empty_iff_subset.mp hE
          have := Finset.card_le_card hsub
          omega
        obtain ⟨p0, hp0⟩ := hne_s1
        have hp0S : p0 ∈ S := (Finset.mem_sdiff.mp hp0).1
        have hp0_not11 : p0 ∉ S11 := (Finset.mem_sdiff.mp hp0).2
        have hp0_1 : p0 % 30 = 1 := by
          rcases hS30 p0 hp0S with h1 | h11
          · exact h1
          · exact absurd (Finset.mem_filter.mpr ⟨hp0S, h11⟩) hp0_not11
        have hp0_pr : p0.Prime := Nat.prime_of_mem_primeFactors hp0S
        have hdvd := carmichael_pred_dvd hC hp0_pr (Nat.dvd_of_mem_primeFactors hp0S)
        have h3_dvd_p0 : 3 ∣ p0 - 1 := by omega
        have h3_dvd_C : 3 ∣ C - 1 := dvd_trans h3_dvd_p0 hdvd
        have := hC.1
        omega
      -- All elements of S are ≡ 1 (mod 30)
      have hall1 : ∀ p ∈ S, p % 30 = 1 := by
        intro p hp
        rcases hS30 p hp with h1 | h11
        · exact h1
        · have hmem : p ∈ S11 := Finset.mem_filter.mpr ⟨hp, h11⟩
          rw [Finset.card_eq_zero] at hS11_zero
          rw [hS11_zero] at hmem; simp at hmem
      obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      set R := (S.erase p1).erase p2
      have hRne : R.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hE
        have hp2_in : p2 ∈ S.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, hp2⟩
        have hc1 : (S.erase p1).card = S.card - 1 := Finset.card_erase_of_mem hp1
        have hc2 : R.card = (S.erase p1).card - 1 := Finset.card_erase_of_mem hp2_in
        rw [hE, Finset.card_empty] at hc2; omega
      have hRprod : p1 * (p2 * ∏ p ∈ R, p) = C := by
        have hp2_in : p2 ∈ S.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, hp2⟩
        rw [Finset.mul_prod_erase (S.erase p1) (fun x => x) hp2_in, Finset.mul_prod_erase S (fun x => x) hp1, hprod]
      set r := ∏ p ∈ R, p
      have hr_gt1 : 1 < r := prod_gt_one_of_nonempty R hRne (fun p hp =>
        hSge2 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
      have hr1 : r % 30 = 1 := by
        have hR11 : (R.filter (fun p => p % 30 = 11)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp
          have := hall1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
          omega
        rw [prod_mod30_of_mod30 R (fun p hp => hS30 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))),
            if_pos (by rw [hR11]; exact ⟨0, rfl⟩)]
      have hp1_gt1 : 1 < p1 := (Nat.prime_of_mem_primeFactors hp1).one_lt
      have hp2_gt1 : 1 < p2 := (Nat.prime_of_mem_primeFactors hp2).one_lt
      have hp1_1 : p1 % 30 = 1 := hall1 p1 hp1
      have hp2_1 : p2 % 30 = 1 := hall1 p2 hp2
      left
      refine ⟨p1 / 30, p2 / 30, r / 30, by omega, by omega, by omega, ?_⟩
      rw [← hRprod]
      have hp1_eq : p1 = 30 * (p1 / 30) + 1 := by omega
      have hp2_eq : p2 = 30 * (p2 / 30) + 1 := by omega
      have hr_eq : r = 30 * (r / 30) + 1 := by omega
      rw [← hp1_eq, ← hp2_eq, ← hr_eq]; ring

end OMA.P_oeis_a212843

theorem OMA.solution : type_of% @OMA.S_oeis_a212843.main :=
  OMA.P_oeis_a212843.prove_main
