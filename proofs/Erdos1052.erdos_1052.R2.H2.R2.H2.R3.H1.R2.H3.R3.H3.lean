import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R3.H3 | PR 95072 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1uni2

namespace LB1uni

open Finset

theorem mem_iff_dvd {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) {q : ℕ}
    (hq : q ∈ n.primeFactors) :
    q ∣ ∏ p ∈ T, p ^ n.factorization p ↔ q ∈ T := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  constructor
  · intro h
    obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hT hp)
    have h2 : q ∣ p := hqp.prime.dvd_of_dvd_pow hdvd
    have h3 : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp').1 h2
    rw [h3]
    exact hp
  · intro h
    have hn : n ≠ 0 := (Nat.mem_primeFactors.1 hq).2.2
    have hpos : 0 < n.factorization q :=
      hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q hpos.ne'
    exact h1.trans (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) h)

theorem prod_inj {n : ℕ} {T T' : Finset ℕ} (hT : T ⊆ n.primeFactors)
    (hT' : T' ⊆ n.primeFactors)
    (h : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T', p ^ n.factorization p) : T = T' := by
  ext q
  by_cases hq : q ∈ n.primeFactors
  · rw [← mem_iff_dvd hT hq, ← mem_iff_dvd hT' hq, h]
  · constructor
    · intro h1
      exact absurd (hT h1) hq
    · intro h1
      exact absurd (hT' h1) hq

theorem prod_split {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    n = (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) *
      ∏ p ∈ T, p ^ n.factorization p := by
  rw [Finset.prod_sdiff hT]
  exact Nat.prod_primeFactors_pow_factorization hn

theorem prod_pos' {n : ℕ} (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    0 < ∏ p ∈ T, p ^ n.factorization p := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _

theorem prod_unitary {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∣ n ∧
      (∏ p ∈ T, p ^ n.factorization p).Coprime (n / ∏ p ∈ T, p ^ n.factorization p) := by
  have hsp := prod_split hn hT
  have hpos := prod_pos' (n := n) T hT
  have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hpos hsp
  refine ⟨Dvd.intro_left _ hsp.symm, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hpP : p ∈ n.primeFactors := hT hp
  have hqP : q ∈ n.primeFactors := (Finset.mem_sdiff.1 hq).1
  have hqT : q ∉ T := (Finset.mem_sdiff.1 hq).2
  have hne : p ≠ q := fun h => hqT (h ▸ hp)
  exact Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpP)
      (Nat.prime_of_mem_primeFactors hqP)).2 hne)

theorem unitary_surj {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hcop : d.Coprime (n / d)) :
    d.primeFactors ⊆ n.primeFactors ∧
      ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hd; exact zero_dvd_iff.1 hd)
  refine ⟨Nat.primeFactors_mono hd hn, ?_⟩
  have hq0 : n / d ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hd
    rw [h, zero_mul] at this
    exact hn this.symm
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
      = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hnp : ¬ p ∣ n / d := by
          intro h2
          have h3 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h2
          rw [hcop.gcd_eq_one] at h3
          exact hpp.not_dvd_one h3
        have hz : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnp
        have hf : n.factorization p = d.factorization p + (n / d).factorization p := by
          conv_lhs => rw [hnd]
          rw [Nat.factorization_mul hd0 hq0]
          rfl
        rw [hf, hz, add_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm

theorem sum_unitary {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Ico 1 (n + 1)).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij (fun T => ∏ p ∈ T, p ^ n.factorization p)
  · intro T hT
    have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.1 hT
    obtain ⟨h1, h2⟩ := prod_unitary hn0 hT'
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨prod_pos' T hT', Nat.lt_succ_of_le (Nat.le_of_dvd hn h1)⟩, h1, h2⟩
  · intro T hT T' hT' h
    exact prod_inj (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hT') h
  · intro d hd
    have hd' := Finset.mem_coe.1 hd
    rw [Finset.mem_filter, Finset.mem_Ico] at hd'
    obtain ⟨h1, h2⟩ := unitary_surj hn0 hd'.2.1 hd'.2.2
    exact ⟨d.primeFactors, Finset.mem_coe.2 (Finset.mem_powerset.2 h1), h2⟩
  · intro T hT
    rfl

theorem filter_eq_insert {n : ℕ} (hn : 0 < n) :
    (Finset.Ico 1 (n + 1)).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hd : d = n
    · exact Or.inl hd
    · exact Or.inr ⟨⟨h1, lt_of_le_of_ne (Nat.lt_succ_iff.1 h2) hd⟩, h3⟩
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
    · rw [h, Nat.div_self hn]
      exact ⟨⟨hn, Nat.lt_succ_self _⟩, dvd_refl _, Nat.coprime_one_right _⟩
    · exact ⟨⟨h1, Nat.lt_succ_of_lt h2⟩, h3⟩

theorem sum_proper_add {n : ℕ} (hn : 0 < n) :
    n + ∑ d ∈ Erdos1052.properUnitaryDivisors n, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [← sum_unitary hn, filter_eq_insert hn, Finset.sum_insert]
  intro h
  have := (Finset.mem_filter.1 h).1
  rw [Finset.mem_Ico] at this
  exact lt_irrefl _ this.2

theorem char (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ↔
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨hn, ?_⟩
    have := sum_proper_add hn
    omega
  · rintro ⟨hn, hp⟩
    refine ⟨?_, hn⟩
    have := sum_proper_add hn
    omega

theorem even_of_char {n : ℕ} (hn : 0 < n)
    (hp : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : 2 ∣ n := by
  by_contra hodd
  have hall : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp'
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp'
    have hp2 : ¬ 2 ∣ p := fun h => hodd (h.trans hpd)
    have hpodd : p % 2 = 1 := by omega
    have h1 : (p ^ n.factorization p) % 2 = 1 := by
      rw [Nat.pow_mod, hpodd]
      simp
    omega
  have hconst : ∏ _p ∈ n.primeFactors, (2 : ℕ) = 2 ^ n.primeFactors.card :=
    Finset.prod_const 2
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hp, ← hconst]
    exact Finset.prod_dvd_prod_of_dvd _ _ hall
  rcases Nat.lt_or_ge n.primeFactors.card 2 with hlt | hge
  · have hc : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases hc with h0 | h1
    · have hP : n.primeFactors = ∅ := Finset.card_eq_zero.1 h0
      rw [hP, Finset.prod_empty] at hp
      omega
    · obtain ⟨p, hP⟩ := Finset.card_eq_one.1 h1
      have hn' := Nat.prod_primeFactors_pow_factorization hn.ne'
      rw [hP, Finset.prod_singleton] at hp
      rw [hP, Finset.prod_singleton] at hn'
      have hn1 : n = 1 := by omega
      subst hn1
      simp at hP
  · have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 hge
    have h5 : 2 ^ 2 ∣ 2 * n := h4.trans hdvd
    omega

theorem key {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  obtain ⟨hn, hp⟩ := (char n).1 h
  have h2 : 2 ∣ n := even_of_char hn hp
  have h2P : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hn.ne'⟩
  have hv : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn.ne' h2
  refine ⟨hv, ?_⟩
  have hfd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hp]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2P
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    obtain ⟨k, hk⟩ := dvd_pow_self 2 hv.ne'
    omega
  have hfn : 1 + 2 ^ n.factorization 2 ∣ n := hcop.dvd_of_dvd_mul_left hfd
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd n 2
  have hpos : 0 < 2 ^ n.factorization 2 := pow_pos Nat.two_pos _
  have hdm : n / 2 ^ n.factorization 2 = m := Nat.div_eq_of_eq_mul_right hpos hm
  have hcop2 : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ n.factorization 2) :=
    Nat.Coprime.pow_right _ hcop
  have hfm : 1 + 2 ^ n.factorization 2 ∣ m := by
    apply hcop2.dvd_of_dvd_mul_left
    rw [← hm]
    exact hfn
  rw [hdm, add_comm]
  exact hfm

theorem v2_pos_dvd : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  intro n h
  rw [← Nat.factorization_def n Nat.prime_two]
  exact key h

theorem v2_lt_odd : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n < n / 2 ^ padicValNat 2 n := by
  intro n h
  obtain ⟨_, hd⟩ := v2_pos_dvd n h
  have hn : 0 < n := h.2
  have hpos : 0 < 2 ^ padicValNat 2 n := pow_pos Nat.two_pos _
  have hm : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn pow_padicValNat_dvd) hpos
  have hle := Nat.le_of_dvd hm hd
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
  omega



theorem pv_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 3 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 3 (f i) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs),
      ih hs]

theorem pv_term (p e : ℕ) :
    padicValNat 3 (1 + p ^ e) =
      if p % 3 = 2 ∧ Odd e then padicValNat 3 (p + 1) + padicValNat 3 e else 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  split_ifs with h
  · obtain ⟨h2, ho⟩ := h
    have hxy : 3 ∣ p + 1 := by omega
    have hx : ¬ 3 ∣ p := by omega
    have := padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide) hxy hx ho
    rw [one_pow] at this
    rw [add_comm]
    exact this
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · rcases e with _ | e'
      · have : p ^ 0 % 3 = 1 := by simp
        omega
      · have : p ^ (e' + 1) % 3 = 0 := by
          rw [Nat.pow_mod, h0]; simp
        omega
    · have : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, h1]; simp
      omega
    · have he : ¬ Odd e := fun ho => h ⟨h2, ho⟩
      rw [Nat.not_odd_iff_even] at he
      obtain ⟨k, hk⟩ := he
      have : p ^ e % 3 = 1 := by
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
        have : (p ^ 2) % 3 = 1 := by
          rw [Nat.pow_mod, h2]
        rw [this]; simp
      omega

theorem v3_identity (n : ℕ) (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    padicValNat 3 n =
      (∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)), padicValNat 3 (p + 1)) +
      (∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)), padicValNat 3 (n.factorization p)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := congrArg (padicValNat 3) hprod
  have hf : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by omega
  rw [pv_prod _ _ hf, padicValNat.mul (by norm_num) hpos.ne'] at h1
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [h2, zero_add] at h1
  rw [← h1, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [pv_term p (n.factorization p)]
  split_ifs <;> simp


theorem v3_step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let T := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    padicValNat 3 n =
      (∑ p ∈ T, padicValNat 3 (p + 1)) + (∑ p ∈ T, padicValNat 3 (n.factorization p)) :=
  fun n hn => v3_identity n ((char n).mp hn).1 ((char n).mp hn).2

theorem prod_eq : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  fun n hn => ((char n).mp hn).2

end LB1uni

namespace LB1k2b

theorem dvd_odd : ∀ n : ℕ, 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n ha h
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn⟩
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at ha
    omega
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + p ^ n.factorization p) h2
  rw [h] at hsplit
  set a := n.factorization 2 with ha'
  have hn2 : 2 ^ a * (n / 2 ^ a) = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  set m := n / 2 ^ a with hm
  have hdvd : (2 ^ a + 1) ∣ 2 ^ (a + 1) * m := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    have : 2 ^ (a + 1) * m = 2 * n := by
      rw [← hn2]; ring
    rw [this, ← hsplit]
    ring
  have hodd : Odd (2 ^ a + 1) := by
    apply Even.add_one
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ hodd.coprime_two_right
  exact hcop.dvd_of_dvd_mul_left hdvd

end LB1k2b

theorem pos_dvd : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  have h1 : 1 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact (LB1uni.v2_pos_dvd n hn).1
  exact ⟨h1, LB1k2b.dvd_odd n h1 (LB1uni.prod_eq n hn)⟩

theorem char2 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  fun n hn => (LB1uni.char n).mp hn

end LB1uni2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R3.H3 :=
  LB1uni2.pos_dvd
