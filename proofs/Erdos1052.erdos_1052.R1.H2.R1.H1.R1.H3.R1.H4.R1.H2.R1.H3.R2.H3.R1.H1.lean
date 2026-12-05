import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H3_R1

/- References:
M. V. Subbarao and L. J. Warren, Unitary perfect numbers (1966), https://doi.org/10.4153/CMB-1966-018-4
adammcarter, Lean formalization of the unitary divisor product, reductions/Erdos1052.erdos_1052.R1.lean
CataP97, Primitive prime at an odd exponent stage (2026), https://github.com/lefttosolve2/open-math-agents/pull/40529
See also reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.lean
-/

namespace Erdos1052OddBalance

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem split_two {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = padicValNat 2 n) (ha0 : a ≠ 0) :
    ∃ m : ℕ, Odd m ∧ n = 2 ^ a * m ∧
      (∀ q, q ≠ 2 → n.factorization q = m.factorization q) ∧
      (1 + 2 ^ a) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
        2 ^ (a + 1) * m := by
  have hf : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha.symm
  let m := n / 2 ^ a
  have hmul : 2 ^ a * m = n := by
    simpa only [hf] using Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : ¬ 2 ∣ m := by
    simpa only [hf] using Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne'
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hn.2.ne' hmul.symm
  have hp0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hnot : 2 ∉ m.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hfac (q : ℕ) (hq : q ≠ 2) : n.factorization q = m.factorization q := by
    rw [← hmul, Nat.factorization_mul hp0 hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq, zero_add]
  have hpf : n.primeFactors = insert 2 m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hp0 hm0, Nat.primeFactors_prime_pow ha0 Nat.prime_two,
      Finset.singleton_union]
  have hprod := prod_eq_two_mul hn
  rw [hpf, Finset.prod_insert hnot, hf] at hprod
  have heq : (∏ q ∈ m.primeFactors, (1 + q ^ n.factorization q)) =
      ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [hfac q (fun he => hnot (he ▸ hq))]
  rw [heq] at hprod
  have hbalance : 2 * n = 2 ^ (a + 1) * m := by
    rw [← hmul, pow_succ', mul_assoc]
  exact ⟨m, Nat.not_even_iff_odd.mp (fun h => hodd (even_iff_two_dvd.mp h)),
    hmul.symm, hfac, hprod.trans hbalance⟩

theorem odd_coprime_two {v : ℕ} (hv : Odd v) : v.Coprime 2 :=
  ((Nat.prime_two.coprime_iff_not_dvd).mpr
    (fun h => Nat.not_even_iff_odd.mpr hv (even_iff_two_dvd.mpr h))).symm

theorem period_of_residue {p t : ℕ} (h : 16 ^ t % p = 1) :
    (16 : ZMod p) ^ t = 1 := by
  have hc := congrArg (fun n : ℕ => (n : ZMod p)) h
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hc
  exact hc

theorem no_donor_in_seed {p t a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : Odd t) (hperiod : (16 : ZMod p) ^ t = 1) (ha : 4 ∣ a) :
    ¬ p ∣ 2 ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := ha
  intro hd
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hneg : (16 : ZMod p) ^ k = -1 := by
    rw [hk, pow_mul, show (2 : ZMod p) ^ 4 = 16 by norm_num] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have heq : (-1 : ZMod p) = 1 := calc
    (-1 : ZMod p) = (-1 : ZMod p) ^ t := by rw [ht.neg_pow, one_pow]
    _ = ((16 : ZMod p) ^ k) ^ t := by rw [hneg]
    _ = ((16 : ZMod p) ^ t) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k t]
    _ = 1 := by rw [hperiod, one_pow]
  have := hp.two_le
  let : Fact (2 < p) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one heq

theorem seed_valuation {u : ℕ} (hu : Odd u) :
    padicValNat 354689 (2 ^ (68 * u) + 1) = 1 + padicValNat 354689 u := by
  let : Fact (Nat.Prime 354689) := ⟨by norm_num⟩
  have hd : 354689 ∣ (2 : ℕ) ^ 68 + 1 := by norm_num
  have hne : ¬ 354689 ^ 2 ∣ (2 : ℕ) ^ 68 + 1 := by norm_num
  have hv : padicValNat 354689 ((2 : ℕ) ^ 68 + 1) = 1 := by
    have hn : (2 : ℕ) ^ 68 + 1 ≠ 0 := by positivity
    have hlow := (padicValNat_dvd_iff_le (p := 354689) (n := 1) hn).mp
      (by simpa only [pow_one] using hd)
    have hupp : ¬ 2 ≤ padicValNat 354689 ((2 : ℕ) ^ 68 + 1) :=
      fun h => hne ((padicValNat_dvd_iff_le hn).mpr h)
    omega
  rw [pow_mul]
  simpa only [one_pow, hv] using
    padicValNat.pow_add_pow (y := 1) (by decide : Odd (354689 : ℕ)) hd
      (by norm_num : ¬ 354689 ∣ (2 : ℕ) ^ 68) hu

theorem eight_dvd_of_seed {q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ (2 : ℕ) ^ (4 * t) + 1) : 8 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have := hq.two_le
  let : Fact (2 < q) := ⟨by omega⟩
  let z := (2 : ZMod q) ^ t
  have hz4 : z ^ 4 = -1 := by
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hzero
    dsimp only [z]
    rw [← pow_mul, Nat.mul_comm t 4]
    exact eq_neg_of_add_eq_zero_left hzero
  have hz8 : z ^ (2 ^ (2 + 1)) = 1 := by
    change z ^ (4 * 2) = 1
    rw [pow_mul, hz4]
    norm_num
  have hord : orderOf z = 8 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · change z ^ 4 ≠ 1
      rw [hz4]
      exact ZMod.neg_one_ne_one
    · exact hz8
  have hne : z ≠ 0 := by
    intro h
    rw [h] at hz8
    norm_num at hz8
  simpa only [hord] using ZMod.orderOf_dvd_card_sub_one hne

private theorem primitive_seed {p u j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (hpseed : p ∣ (2 : ℕ) ^ 68 + 1) (hu : Odd u)
    (hlarge : p ^ (j + 1) ∣ u) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ 8 * p ^ (j + 1) ∣ q - 1 ∧ q ∣ 2 ^ (68 * u) + 1 := by
  obtain ⟨q, hq, hq3, hqstage, _, hqrank⟩ :=
    Erdos1052SeedAmplification.primitive_prime (x := (2 : ℕ) ^ 68)
      (by norm_num) (by norm_num) hp hp2 hp3 hpseed j
  rw [← pow_mul] at hqstage
  have hqseed : q ∣ 2 ^ (68 * u) + 1 := by
    obtain ⟨k, hk⟩ := hlarge
    have hko := (Nat.odd_mul.mp (hk ▸ hu)).2
    have hpow := Odd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ (68 * p ^ (j + 1))) 1 hko
    rw [one_pow, ← pow_mul, mul_assoc, ← hk] at hpow
    exact hqstage.trans hpow
  have hodd : Odd (2 ^ (68 * u) + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by have := hu.pos; positivity)).add_one
  have hq2 : q ≠ 2 := fun h => Nat.not_even_iff_odd.mpr hodd
    (even_iff_two_dvd.mpr (h ▸ hqseed))
  have h8 : 8 ∣ q - 1 := eight_dvd_of_seed (t := 17 * p ^ (j + 1)) hq hq2
    (by simpa only [← Nat.mul_assoc, show (4 : ℕ) * 17 = 68 by decide] using hqstage)
  have hc : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
  exact ⟨q, hq, hq3, (hc.pow 3 _).mul_dvd_of_dvd_of_dvd h8 hqrank, hqseed⟩

end Erdos1052OddBalance

open Erdos1052OddBalance in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H3_R1.H1 := by
  intro n a hn ha ha8 ha17 hv h1553 h7793 hpar
  have ha0 : a ≠ 0 := by omega
  have ha4 : 4 ∣ a := ⟨a / 4, by omega⟩
  obtain ⟨u, hu⟩ := (by decide : Nat.Coprime 4 17).mul_dvd_of_dvd_of_dvd ha4 ha17
  change a = 68 * u at hu
  have huodd : Odd u := Nat.odd_iff.mpr (by omega)
  obtain ⟨m, hmodd, hm, hfac, hprod⟩ := split_two hn ha ha0
  have hseedodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero ha0).add_one
  have hseed : 2 ^ a + 1 ∣ m := by
    have hd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * m := ⟨_, by rw [← hprod, add_comm 1]⟩
    exact ((odd_coprime_two hseedodd).pow_right _).dvd_of_dvd_mul_left hd
  have hp1553 : Nat.Prime 1553 := by norm_num
  have hp7793 : Nat.Prime 7793 := by norm_num
  have hd1553 : ¬ 1553 ∣ 2 ^ a + 1 :=
    no_donor_in_seed hp1553 (by decide) (by decide : Odd (97 : ℕ))
      (period_of_residue (by decide +kernel)) ha4
  have hd7793 : ¬ 7793 ∣ 2 ^ a + 1 :=
    no_donor_in_seed hp7793 (by decide) (by decide : Odd (487 : ℕ))
      (period_of_residue (by decide +kernel)) ha4
  have hget {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ^ 2 ∣ n) : p ^ 2 ∣ m := by
    have hc := ((hp.coprime_iff_not_dvd).mpr (fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow 2 a
    exact hc.dvd_of_dvd_mul_left (hm ▸ hd)
  have hD : (1553 * 7793) ^ 2 ∣ m := by
    rw [mul_pow]
    exact ((by decide : Nat.Coprime 1553 7793).pow 2 2).mul_dvd_of_dvd_of_dvd
      (hget hp1553 (by decide) h1553) (hget hp7793 (by decide) h7793)
  have hcop : (2 ^ a + 1).Coprime ((1553 * 7793) ^ 2) :=
    ((hp1553.coprime_iff_not_dvd.mpr hd1553).mul_left
      (hp7793.coprime_iff_not_dvd.mpr hd7793)).symm.pow_right _
  obtain ⟨b, hb⟩ := hcop.mul_dvd_of_dvd_of_dvd hseed hD
  have hbodd : Odd b := (Nat.odd_mul.mp (hb ▸ hmodd)).2
  let : Fact (Nat.Prime 354689) := ⟨by norm_num⟩
  have he : n.factorization 354689 =
      1 + padicValNat 354689 u + padicValNat 354689 b := by
    rw [hfac _ (by decide), Nat.factorization_def _ (by norm_num : Nat.Prime 354689), hb,
      padicValNat.mul (by positivity) hbodd.pos.ne',
      padicValNat.mul (by positivity) (by positivity),
      padicValNat.eq_zero_of_not_dvd
        (by norm_num : ¬ (354689 : ℕ) ∣ (1553 * 7793) ^ 2),
      add_zero, hu, seed_valuation huodd]
  have hvb : (padicValNat 354689 u + padicValNat 354689 b) % 16 = 7 := by
    clear * - hv he
    omega
  have hbalance : (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 ^ (a + 1) * (1553 * 7793) ^ 2 * b := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 1 + 2 ^ a)
    calc
      (1 + 2 ^ a) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
          2 ^ (a + 1) * m := hprod
      _ = _ := by rw [hb, add_comm 1]; ac_rfl
  refine ⟨u, b, huodd, hbodd, hu, hm.trans (congrArg (fun z => 2 ^ a * z) hb), hvb,
    ?_, ?_⟩
  · rw [← hb]
    exact hbalance
  · rw [← hb]
    intro hlarge
    obtain ⟨q, hq, hq3, hqrank, hqseed⟩ :=
      primitive_seed (p := 354689) (j := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) huodd hlarge
    rw [← hu] at hqseed
    have hqm := hqseed.trans hseed
    have hq2 : q ≠ 2 := fun h => Nat.not_even_iff_odd.mpr hmodd
      (even_iff_two_dvd.mpr (h ▸ hqm))
    have hnq : q ∣ n := hm ▸ dvd_mul_of_dvd_right hqm _
    have hfq := Nat.mem_primeFactors.mpr ⟨hq, hnq, hn.2.ne'⟩
    have hqe := hpar q hfq hq3
    have hqp := hq.factorization_pos_of_dvd hn.2.ne' hnq
    have hqle : 2 ≤ n.factorization q := by
      clear * - hqe hqp
      omega
    have hqsq := (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr hqle
    exact ⟨q, hq, hq3, hqrank, hget hq hq2 hqsq⟩
