import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib


lemma mem_udiv {n d : ℕ} :
    d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

/-- Unitary divisor-sum product formula: `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
theorem prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hpos⟩ := hn
  have h1 : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hsum]
    ring
  rw [← h1, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hdvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact hodd.pow.add_one
  exact one_le_padicValNat_of_dvd (by positivity) hdvd

/-- Exact 2-adic balance identity for unitary perfect numbers with `1 ≤ padicValNat 2 n`. -/
theorem sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]; exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

lemma card_odd_primeFactors_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsum := sum_padicValNat_two_eq hn ha1
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
          exact one_le_padicValNat_two_of_odd_prime (Nat.prime_of_mem_primeFactors hpm) hp2
  omega

/-- Fermat-seed divisibility: `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`. -/
theorem two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hdiv2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← hbal, ← Finset.mul_prod_erase _ _ h2mem, hfac2, add_comm 1 (2 ^ padicValNat 2 n)]
    exact dvd_mul_right _ _
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hdiv2n
  have hodd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_right h2p).mp hdiv
    norm_num at this
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdiv2n

/-- Every unitary perfect number is even (`1 ≤ padicValNat 2 n`). -/
theorem one_le_padicValNat_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : n ≠ 0 := hn.2.ne'
  by_contra hlt
  have hv0 : padicValNat 2 n = 0 := by omega
  have h2ndvd : ¬ 2 ∣ n := by
    intro h2
    have := one_le_padicValNat_of_dvd hne h2
    omega
  have h2not : 2 ∉ n.primeFactors := fun h => h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hsum_ge : n.primeFactors.card ≤
      ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) := by
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        exact one_le_padicValNat_two_of_odd_prime hp' hp2
  have hsum_eq : ∑ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
    rw [← padicValNat_two_prod (fun p _ => by positivity), prod_eq_two_mul hn,
      padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hne, padicValNat.self (by decide : 1 < 2), hv0]
  have hle1 : n.primeFactors.card ≤ 1 := by omega
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1) with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hprod := prod_eq_two_mul hn
    rw [hemp, Finset.prod_empty] at hprod
    have hpos := hn.2
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hprod := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hne
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1] at hp
    simp at hp




lemma sq_part (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have h4 : q ^ (k + k) % 4 = 1 := by
    have : q ^ (k + k) = (q ^ 2) ^ k := by rw [← pow_mul]; ring_nf
    rw [this, Nat.pow_mod]
    have : q ^ 2 % 4 = 1 := by
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with h | h <;> simp [Nat.pow_mod, h]
    rw [this]; simp
  have hne : 1 + q ^ (k + k) ≠ 0 := by positivity
  apply le_antisymm
  · by_contra hc
    rw [not_le] at hc
    have : 2 ^ 2 ∣ 1 + q ^ (k + k) := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).2 hc
    omega
  · have : 2 ^ 1 ∣ 1 + q ^ (k + k) := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).1 this

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  show ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) ∧ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => p % 4 = 3)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ n.factorization 2 + 1)
  intro n hn
  refine ⟨?_, ?_⟩
  · intro q hq he
    rw [Finset.mem_filter] at hq
    exact sq_part q _ (Nat.prime_of_mem_primeFactors hq.1) hq.2.1 he
  · have ha1 := one_le_padicValNat_two hn
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hsum := sum_padicValNat_two_eq hn ha1
    rw [hfac]
    set P' := n.primeFactors.erase 2 with hP'
    have e1 : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
        = P'.filter (fun p => n.factorization p = 1) := by
      ext p; simp [hP', Finset.mem_filter, Finset.mem_erase]; tauto
    have e2 : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
        = P'.filter (fun p => n.factorization p ≠ 1) := by
      ext p; simp [hP', Finset.mem_filter, Finset.mem_erase]; tauto
    rw [e1, e2, Finset.filter_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hle : ∀ p ∈ P', ((if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
        (if n.factorization p = 1 then 1 else 0) + (if n.factorization p ≠ 1 then 1 else 0))
        ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
      intro p hp
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hodd : p % 2 = 1 := by
        rcases hpp.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      have hne : 1 + p ^ n.factorization p ≠ 0 := by positivity
      have h1 := one_le_padicValNat_two_of_odd_prime (e := n.factorization p) hpp hp2
      by_cases hv : n.factorization p = 1
      · rw [hv] at h1 ⊢
        rw [pow_one] at h1 ⊢
        by_cases h4 : p % 4 = 3
        · have h22 : 2 ^ 2 ∣ 1 + p := by omega
          have h2 := (padicValNat_dvd_iff_le (by omega : 1 + p ≠ 0)).1 h22
          split_ifs <;> omega
        · split_ifs <;> omega
      · split_ifs <;> omega
    have := Finset.sum_le_sum hle
    omega
