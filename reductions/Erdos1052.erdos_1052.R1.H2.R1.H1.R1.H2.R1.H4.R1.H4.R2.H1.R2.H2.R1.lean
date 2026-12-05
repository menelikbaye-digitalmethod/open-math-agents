import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R2.H2
-- Credit: @ALavault

-- Child slice: the cases t = 3 and t = 4 are empty for every prime z with 11 <= z < 2100.
-- The lemmas up to sieve_pratt are copied from the reductions R1.H2.R1.H1.R1, R1.H2.R1.H1.R1.H2.R1 and
-- R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R2 (authors of those reductions, including adammcarter and DPS0340).

namespace OMAc_R2H1R2H2

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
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

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h
theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith

theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 4 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp


theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd


theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

/-- A shared rule for checking the forced prime chains of a fixed exceptional power.
An odd prime outside the repeated component has exactly one supplier and only once. -/
theorem sieve_chain {n z k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) (h5 : 5 ∣ n) (_h7 : 7 ∣ n) (h13 : 13 ∣ n)
    (certificate : ∀ P : Finset ℕ,
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → q ∣ 1 + z^k → q ∈ P) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → q ∣ p+1 → q ∈ P) →
      (∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p+1) →
      (∀ p ∈ P, p ≠ 13 ∧ z ≠ 13 → ¬ 7 ∣ p+1) →
      (∀ p ∈ P, ¬ 5 ∣ p+1) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → ¬ q*q ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → ¬ q*q ∣ 1 + z^k) →
      False) :
    n.factorization z % (2*k) ≠ k := by
  intro he
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by omega) simple
  obtain ⟨step, _, uniq, seed, _, sq, start, exuniq⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hdiv := one_add_pow_dvd_of_odd_mul (z:=z) he
  have ha' : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have base (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) (h2 : p ≠ 2) (hzz : p ≠ z) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp,hpd,hn.2.ne'⟩⟩, by simpa using hzz⟩
  apply certificate _
  · exact fun q hq hzz hd => start q hq hzz.1 (by simpa using hzz.2) (hd.trans hdiv)
  · exact fun q p hq hzz hp hd => step q hq hzz.1 (by simpa using hzz.2) p hp hd
  · intro p hp hne hd
    exact hne (uniq 3 (by norm_num) (by decide) (by simp; omega) p hp 5
      (base 5 (by norm_num) h5 (by decide) (by omega)) hd (by decide))
  · intro p hp hne hd
    exact hne.1 (uniq 7 (by norm_num) (by decide) (by simp; omega) p hp 13
      (base 13 (by norm_num) h13 (by decide) (Ne.symm hne.2)) hd (by decide))
  · exact seed 5 (by norm_num) (by decide) (by simp; omega) (five_dvd_two_pow_add_one ha')
  · exact fun q p hq hzz hp => sq q hq hzz.1 (by simpa using hzz.2) p hp
  · intro q hq hzz hd
    exact S_sq hP (prime_dvd_prime_pow hz) E hq hzz.1 (by simpa using hzz.2)
      (((hd.trans hdiv).mul_left _).mul_right _)


theorem sieve_prime (p a : ℕ) (fac : List ℕ) (hh : p-1 = fac.prod)
    (hp : ∀ q ∈ fac, q.Prime)
    (h0 : (a : ZMod p)^(p-1) = 1)
    (h1 : ∀ q ∈ fac, (a : ZMod p)^((p-1)/q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) h0
  intro q hq hd
  rw [hh] at hd
  obtain ⟨v, hv, hdv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hp v hv)).mp hdv
  exact h1 q hv


theorem sieve_pow {p a : ℕ} (bits : List Bool) (x y : ℕ)
    (h : (a : ZMod p)^x = (y : ℕ)) :
    (a : ZMod p) ^ (bits.foldl (fun e b => 2*e + (if b then 1 else 0)) x) =
      (bits.foldl (fun r b => (r*r*(if b then a else 1)) % p) y : ℕ) := by
  induction bits generalizing x y with
  | nil => exact h
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [pow_add, mul_comm 2, pow_mul, h, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul]
    cases b <;> simp [pow_two]

/-- Pratt's test, with all power computations reduced after each binary digit. -/
theorem sieve_pratt (p a : ℕ) (fac : List ℕ) (hp1 : 1 < p)
    (hh : p-1 = fac.prod) (primes : ∀ q ∈ fac, q.Prime)
    (check :
      let bits := fun e : ℕ => (List.range (e.log2 + 1)).reverse.map e.testBit
      let idx := fun e => (bits e).foldl (fun v b => 2*v + if b then 1 else 0) 0
      let res := fun e => (bits e).foldl (fun r b => (r*r*(if b then a else 1)) % p) 1
      idx (p-1) = p-1 ∧ res (p-1) = 1 ∧
        ∀ q ∈ fac, idx ((p-1)/q) = (p-1)/q ∧ res ((p-1)/q) < p ∧ res ((p-1)/q) ≠ 1) :
    p.Prime := by
  let bits := fun e : ℕ => (List.range (e.log2 + 1)).reverse.map e.testBit
  let idx := fun e => (bits e).foldl (fun v b => 2*v + if b then 1 else 0) 0
  let res := fun e => (bits e).foldl (fun r b => (r*r*(if b then a else 1)) % p) 1
  have powres (e : ℕ) : (a : ZMod p)^(idx e) = (res e : ℕ) :=
    sieve_pow (bits e) 0 1 (by simp)
  rcases check with ⟨hi, hr, hw⟩
  change idx (p-1) = p-1 at hi
  change res (p-1) = 1 at hr
  apply sieve_prime p a fac hh primes
  · simpa only [hi, hr, Nat.cast_one] using powres (p-1)
  · intro q hq
    obtain ⟨hi',hlt,hne⟩ := hw q hq
    change idx ((p-1)/q) = (p-1)/q at hi'
    change res ((p-1)/q) < p at hlt
    change res ((p-1)/q) ≠ 1 at hne
    have hh' := powres ((p-1)/q)
    rw [hi'] at hh'
    rw [hh']
    intro heq
    have he := congrArg ZMod.val (show (res ((p-1)/q) : ZMod p) = ((1 : ℕ) : ZMod p) by simpa using heq)
    apply hne
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] using he


theorem exists_prime_mod3_two : ∀ d : ℕ, d % 3 = 2 → ∃ q, q.Prime ∧ q ∣ d ∧ q % 3 = 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hd1 : d ≠ 1 := by omega
    have hp := Nat.minFac_prime hd1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd d
    have h3 : Nat.minFac d % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ d := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.minFac_dvd d)
      omega
    rcases (by omega : Nat.minFac d % 3 = 1 ∨ Nat.minFac d % 3 = 2) with h1 | h2
    · have hm3 : m % 3 = 2 := by
        rw [hm, Nat.mul_mod, h1] at hd; simpa using hd
      have hp2 := hp.two_le
      have hmlt : m < d := by
        have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        rw [hm]; nlinarith
      obtain ⟨q, hq, hqm, hq3⟩ := ih m hmlt hm3
      exact ⟨q, hq, hqm.trans ⟨_, by rw [hm, mul_comm]⟩, hq3⟩
    · exact ⟨_, hp, Nat.minFac_dvd d, h2⟩

/-- A divisor d that is 2 mod 3, odd, prime to 5 and to z forces a prime 2 mod 3 other than 5 into P. -/
theorem three_div {P : Finset ℕ} {z D : ℕ}
    (hmem : ∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → q ∣ D → q ∈ P)
    (three : ∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p+1) (d : ℕ)
    (h3 : d % 3 = 2) (h2 : d % 2 = 1) (h5 : d % 5 ≠ 0) (hz : d % z ≠ 0) (hd : D % d = 0) :
    False := by
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3_two d h3
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have hqz : q ≠ z := by
    rintro rfl
    exact hz (Nat.mod_eq_zero_of_dvd hqd)
  have hq5 : q ≠ 5 := by
    rintro rfl
    omega
  have hqD : q ∣ D := hqd.trans (Nat.dvd_of_mod_eq_zero hd)
  exact three q (hmem q hq ⟨hq2, hqz⟩ hqD) hq5 (by omega)


theorem pr2 : Nat.Prime 2 := by norm_num

theorem pr3 : Nat.Prime 3 := by norm_num

theorem pr5 : Nat.Prime 5 := by norm_num

theorem pr7 : Nat.Prime 7 := by norm_num

theorem pr11 : Nat.Prime 11 := by norm_num

theorem pr13 : Nat.Prime 13 := by norm_num

theorem pr17 : Nat.Prime 17 := by norm_num

theorem pr19 : Nat.Prime 19 := by norm_num

theorem pr23 : Nat.Prime 23 := by norm_num

theorem pr29 : Nat.Prime 29 := by norm_num

theorem pr31 : Nat.Prime 31 := by norm_num

theorem pr37 : Nat.Prime 37 := by norm_num

theorem pr41 : Nat.Prime 41 := by norm_num

theorem pr43 : Nat.Prime 43 := by norm_num

theorem pr47 : Nat.Prime 47 := by norm_num

theorem pr53 : Nat.Prime 53 := by norm_num

theorem pr59 : Nat.Prime 59 := by norm_num

theorem pr61 : Nat.Prime 61 := by norm_num

theorem pr67 : Nat.Prime 67 := by norm_num

theorem pr71 : Nat.Prime 71 := by norm_num

theorem pr73 : Nat.Prime 73 := by norm_num

theorem pr79 : Nat.Prime 79 := by norm_num

theorem pr83 : Nat.Prime 83 := by norm_num

theorem pr89 : Nat.Prime 89 := by norm_num

theorem pr97 : Nat.Prime 97 := by norm_num

theorem pr101 : Nat.Prime 101 := by norm_num

theorem pr103 : Nat.Prime 103 := by norm_num

theorem pr107 : Nat.Prime 107 := by norm_num

theorem pr109 : Nat.Prime 109 := by norm_num

theorem pr113 : Nat.Prime 113 := by norm_num

theorem pr127 : Nat.Prime 127 := by norm_num

theorem pr137 : Nat.Prime 137 := by norm_num

theorem pr139 : Nat.Prime 139 := by norm_num

theorem pr149 : Nat.Prime 149 := by norm_num

theorem pr151 : Nat.Prime 151 := by norm_num

theorem pr157 : Nat.Prime 157 := by norm_num

theorem pr163 : Nat.Prime 163 := by norm_num

theorem pr167 : Nat.Prime 167 := by norm_num

theorem pr173 : Nat.Prime 173 := by norm_num

theorem pr179 : Nat.Prime 179 := by norm_num

theorem pr181 : Nat.Prime 181 := by norm_num

theorem pr191 : Nat.Prime 191 := by norm_num

theorem pr193 : Nat.Prime 193 := by norm_num

theorem pr197 : Nat.Prime 197 := by norm_num

theorem pr199 : Nat.Prime 199 := by norm_num

theorem pr223 : Nat.Prime 223 := by norm_num

theorem pr227 : Nat.Prime 227 := by norm_num

theorem pr229 : Nat.Prime 229 := by norm_num

theorem pr233 : Nat.Prime 233 := by norm_num

theorem pr239 : Nat.Prime 239 := by norm_num

theorem pr241 : Nat.Prime 241 := by norm_num

theorem pr257 : Nat.Prime 257 := by norm_num

theorem pr263 : Nat.Prime 263 := by norm_num

theorem pr269 : Nat.Prime 269 := by norm_num

theorem pr271 : Nat.Prime 271 := by norm_num

theorem pr277 : Nat.Prime 277 := by norm_num

theorem pr281 : Nat.Prime 281 := by norm_num

theorem pr283 : Nat.Prime 283 := by norm_num

theorem pr307 : Nat.Prime 307 := by norm_num

theorem pr311 : Nat.Prime 311 := by norm_num

theorem pr313 : Nat.Prime 313 := by norm_num

theorem pr317 : Nat.Prime 317 := by norm_num

theorem pr331 : Nat.Prime 331 := by norm_num

theorem pr337 : Nat.Prime 337 := by norm_num

theorem pr347 : Nat.Prime 347 := by norm_num

theorem pr349 : Nat.Prime 349 := by norm_num

theorem pr353 : Nat.Prime 353 := by norm_num

theorem pr359 : Nat.Prime 359 := by norm_num

theorem pr367 : Nat.Prime 367 := by norm_num

theorem pr373 : Nat.Prime 373 := by norm_num

theorem pr379 : Nat.Prime 379 := by norm_num

theorem pr383 : Nat.Prime 383 := by norm_num

theorem pr389 : Nat.Prime 389 := by norm_num

theorem pr401 : Nat.Prime 401 := by norm_num

theorem pr409 : Nat.Prime 409 := by norm_num

theorem pr421 : Nat.Prime 421 := by norm_num

theorem pr433 : Nat.Prime 433 := by norm_num

theorem pr439 : Nat.Prime 439 := by norm_num

theorem pr449 : Nat.Prime 449 := by norm_num

theorem pr463 : Nat.Prime 463 := by norm_num

theorem pr479 : Nat.Prime 479 := by norm_num

theorem pr499 : Nat.Prime 499 := by norm_num

theorem pr503 : Nat.Prime 503 := by norm_num

theorem pr509 : Nat.Prime 509 := by norm_num

theorem pr521 : Nat.Prime 521 := by norm_num

theorem pr557 : Nat.Prime 557 := by norm_num

theorem pr563 : Nat.Prime 563 := by norm_num

theorem pr577 : Nat.Prime 577 := by norm_num

theorem pr601 : Nat.Prime 601 := by norm_num

theorem pr607 : Nat.Prime 607 := by norm_num

theorem pr617 : Nat.Prime 617 := by norm_num

theorem pr643 : Nat.Prime 643 := by norm_num

theorem pr653 : Nat.Prime 653 := by norm_num

theorem pr673 : Nat.Prime 673 := by norm_num

theorem pr701 : Nat.Prime 701 := by norm_num

theorem pr719 : Nat.Prime 719 := by norm_num

theorem pr727 : Nat.Prime 727 := by norm_num

theorem pr733 : Nat.Prime 733 := by norm_num

theorem pr769 : Nat.Prime 769 := by norm_num

theorem pr787 : Nat.Prime 787 := by norm_num

theorem pr809 : Nat.Prime 809 := by norm_num

theorem pr823 : Nat.Prime 823 := by norm_num

theorem pr829 : Nat.Prime 829 := by norm_num

theorem pr853 : Nat.Prime 853 := by norm_num

theorem pr857 : Nat.Prime 857 := by norm_num

theorem pr859 : Nat.Prime 859 := by norm_num

theorem pr877 : Nat.Prime 877 := by norm_num

theorem pr887 : Nat.Prime 887 := by norm_num

theorem pr907 : Nat.Prime 907 := by norm_num

theorem pr937 : Nat.Prime 937 := by norm_num

theorem pr941 : Nat.Prime 941 := by norm_num

theorem pr947 : Nat.Prime 947 := by norm_num

theorem pr953 : Nat.Prime 953 := by norm_num

theorem pr997 : Nat.Prime 997 := by norm_num

theorem pr1009 : Nat.Prime 1009 := by norm_num

theorem pr1013 : Nat.Prime 1013 := by norm_num

theorem pr1039 : Nat.Prime 1039 := by norm_num

theorem pr1061 : Nat.Prime 1061 := by norm_num

theorem pr1063 : Nat.Prime 1063 := by norm_num

theorem pr1093 : Nat.Prime 1093 := by norm_num

theorem pr1097 : Nat.Prime 1097 := by norm_num

theorem pr1151 : Nat.Prime 1151 := by norm_num

theorem pr1153 : Nat.Prime 1153 := by norm_num

theorem pr1217 : Nat.Prime 1217 := by norm_num

theorem pr1249 : Nat.Prime 1249 := by norm_num

theorem pr1277 : Nat.Prime 1277 := by norm_num

theorem pr1297 : Nat.Prime 1297 := by norm_num

theorem pr1367 : Nat.Prime 1367 := by norm_num

theorem pr1381 : Nat.Prime 1381 := by norm_num

theorem pr1399 : Nat.Prime 1399 := by norm_num

theorem pr1409 : Nat.Prime 1409 := by norm_num

theorem pr1451 : Nat.Prime 1451 := by norm_num

theorem pr1459 : Nat.Prime 1459 := by norm_num

theorem pr1481 : Nat.Prime 1481 := by norm_num

theorem pr1637 : Nat.Prime 1637 := by norm_num

theorem pr1657 : Nat.Prime 1657 := by norm_num

theorem pr1693 : Nat.Prime 1693 := by norm_num

theorem pr1697 : Nat.Prime 1697 := by norm_num

theorem pr1699 : Nat.Prime 1699 := by norm_num

theorem pr1741 : Nat.Prime 1741 := by norm_num

theorem pr1777 : Nat.Prime 1777 := by norm_num

theorem pr1783 : Nat.Prime 1783 := by norm_num

theorem pr1787 : Nat.Prime 1787 := by norm_num

theorem pr1811 : Nat.Prime 1811 := by norm_num

theorem pr1823 : Nat.Prime 1823 := by norm_num

theorem pr1871 : Nat.Prime 1871 := by norm_num

theorem pr2081 : Nat.Prime 2081 := by norm_num

theorem pr2207 : Nat.Prime 2207 := by norm_num

theorem pr2237 : Nat.Prime 2237 := by norm_num

theorem pr2297 : Nat.Prime 2297 := by norm_num

theorem pr2393 : Nat.Prime 2393 := by norm_num

theorem pr2503 : Nat.Prime 2503 := by norm_num

theorem pr2591 : Nat.Prime 2591 := by norm_num

theorem pr2689 : Nat.Prime 2689 := by norm_num

theorem pr2693 : Nat.Prime 2693 := by norm_num

theorem pr2729 : Nat.Prime 2729 := by norm_num

theorem pr2753 : Nat.Prime 2753 := by norm_num

theorem pr2777 : Nat.Prime 2777 := by norm_num

theorem pr2789 : Nat.Prime 2789 := by norm_num

theorem pr2797 : Nat.Prime 2797 := by norm_num

theorem pr2837 : Nat.Prime 2837 := by norm_num

theorem pr2843 : Nat.Prime 2843 := by norm_num

theorem pr2897 : Nat.Prime 2897 := by norm_num

theorem pr3083 : Nat.Prime 3083 := by norm_num

theorem pr3121 : Nat.Prime 3121 := by norm_num

theorem pr3169 : Nat.Prime 3169 := by norm_num

theorem pr3181 : Nat.Prime 3181 := by norm_num

theorem pr3203 : Nat.Prime 3203 := by norm_num

theorem pr3209 : Nat.Prime 3209 := by norm_num

theorem pr3361 : Nat.Prime 3361 := by norm_num

theorem pr3457 : Nat.Prime 3457 := by norm_num

theorem pr3469 : Nat.Prime 3469 := by norm_num

theorem pr3709 : Nat.Prime 3709 := by norm_num

theorem pr3719 : Nat.Prime 3719 := by norm_num

theorem pr3733 : Nat.Prime 3733 := by norm_num

theorem pr3769 : Nat.Prime 3769 := by norm_num

theorem pr3803 : Nat.Prime 3803 := by norm_num

theorem pr3881 : Nat.Prime 3881 := by norm_num

theorem pr3889 : Nat.Prime 3889 := by norm_num

theorem pr3907 : Nat.Prime 3907 := by norm_num

theorem pr4027 : Nat.Prime 4027 := by norm_num

theorem pr4129 : Nat.Prime 4129 := by norm_num

theorem pr4153 : Nat.Prime 4153 := by norm_num

theorem pr4159 : Nat.Prime 4159 := by norm_num

theorem pr4357 : Nat.Prime 4357 := by norm_num

theorem pr4409 : Nat.Prime 4409 := by norm_num

theorem pr4567 : Nat.Prime 4567 := by norm_num

theorem pr4801 : Nat.Prime 4801 := by norm_num

theorem pr5021 : Nat.Prime 5021 := by norm_num

theorem pr5119 : Nat.Prime 5119 := by norm_num

theorem pr5387 : Nat.Prime 5387 := by norm_num

theorem pr5657 : Nat.Prime 5657 := by norm_num

theorem pr5813 : Nat.Prime 5813 := by norm_num

theorem pr5903 : Nat.Prime 5903 := by norm_num

theorem pr6011 : Nat.Prime 6011 := by norm_num

theorem pr6833 : Nat.Prime 6833 := by norm_num

theorem pr6883 : Nat.Prime 6883 := by norm_num

theorem pr7043 : Nat.Prime 7043 := by norm_num

theorem pr7369 : Nat.Prime 7369 := by norm_num

theorem pr7507 : Nat.Prime 7507 := by norm_num

theorem pr7669 : Nat.Prime 7669 := by norm_num

theorem pr7681 : Nat.Prime 7681 := by norm_num

theorem pr7753 : Nat.Prime 7753 := by norm_num

theorem pr7841 : Nat.Prime 7841 := by norm_num

theorem pr8089 : Nat.Prime 8089 := by norm_num

theorem pr8317 : Nat.Prime 8317 := by norm_num

theorem pr8369 : Nat.Prime 8369 := by norm_num

theorem pr8537 : Nat.Prime 8537 := by norm_num

theorem pr8681 : Nat.Prime 8681 := by norm_num

theorem pr8699 : Nat.Prime 8699 := by norm_num

theorem pr8737 : Nat.Prime 8737 := by norm_num

theorem pr9277 : Nat.Prime 9277 := by norm_num

theorem pr9281 : Nat.Prime 9281 := by norm_num

theorem pr10163 : Nat.Prime 10163 := by norm_num

theorem pr10313 : Nat.Prime 10313 := by norm_num

theorem pr10531 : Nat.Prime 10531 := by norm_num

theorem pr10861 : Nat.Prime 10861 := by norm_num

theorem pr11131 : Nat.Prime 11131 := by norm_num

theorem pr13187 : Nat.Prime 13187 := by norm_num

theorem pr13217 : Nat.Prime 13217 := by norm_num

theorem pr13337 : Nat.Prime 13337 := by norm_num

theorem pr13441 : Nat.Prime 13441 := by norm_num

theorem pr13729 : Nat.Prime 13729 := by norm_num

theorem pr13873 : Nat.Prime 13873 := by norm_num

theorem pr13913 : Nat.Prime 13913 := by norm_num

theorem pr13967 : Nat.Prime 13967 := by norm_num

theorem pr14281 : Nat.Prime 14281 := by norm_num

theorem pr14879 : Nat.Prime 14879 := by norm_num

theorem pr14923 : Nat.Prime 14923 := by norm_num

theorem pr15161 : Nat.Prime 15161 := by norm_num

theorem pr15271 : Nat.Prime 15271 := by norm_num

theorem pr15319 : Nat.Prime 15319 := by norm_num

theorem pr15413 : Nat.Prime 15413 := by norm_num

theorem pr15649 : Nat.Prime 15649 := by norm_num

theorem pr17093 : Nat.Prime 17093 := by norm_num

theorem pr17623 : Nat.Prime 17623 := by norm_num

theorem pr17987 : Nat.Prime 17987 := by norm_num

theorem pr18251 : Nat.Prime 18251 := by norm_num

theorem pr18257 : Nat.Prime 18257 := by norm_num

theorem pr18749 : Nat.Prime 18749 := by norm_num

theorem pr18913 : Nat.Prime 18913 := by norm_num

theorem pr19801 : Nat.Prime 19801 := by norm_num

theorem pr19997 : Nat.Prime 19997 := by norm_num

theorem pr21407 : Nat.Prime 21407 := by norm_num

theorem pr21419 : Nat.Prime 21419 := by norm_num

theorem pr22273 : Nat.Prime 22273 := by norm_num

theorem pr23053 : Nat.Prime 23053 := by norm_num

theorem pr23977 : Nat.Prime 23977 := by norm_num

theorem pr24169 : Nat.Prime 24169 := by norm_num

theorem pr24793 : Nat.Prime 24793 := by norm_num

theorem pr25057 : Nat.Prime 25057 := by norm_num

theorem pr25153 : Nat.Prime 25153 := by norm_num

theorem pr25537 : Nat.Prime 25537 := by norm_num

theorem pr25657 : Nat.Prime 25657 := by norm_num

theorem pr26021 : Nat.Prime 26021 := by norm_num

theorem pr26209 : Nat.Prime 26209 := by norm_num

theorem pr29009 : Nat.Prime 29009 := by norm_num

theorem pr29327 : Nat.Prime 29327 := by norm_num

theorem pr30449 : Nat.Prime 30449 := by norm_num

theorem pr31247 : Nat.Prime 31247 := by norm_num

theorem pr32003 : Nat.Prime 32003 := by norm_num

theorem pr32119 : Nat.Prime 32119 := by norm_num

theorem pr34847 : Nat.Prime 34847 := by norm_num

theorem pr35251 : Nat.Prime 35251 := by norm_num

theorem pr35527 : Nat.Prime 35527 := by norm_num

theorem pr38069 : Nat.Prime 38069 := by norm_num

theorem pr38671 : Nat.Prime 38671 := by norm_num

theorem pr39079 : Nat.Prime 39079 := by norm_num

theorem pr39343 : Nat.Prime 39343 := by norm_num

theorem pr39839 : Nat.Prime 39839 := by norm_num

theorem pr40759 : Nat.Prime 40759 := by norm_num

theorem pr41809 : Nat.Prime 41809 := by norm_num

theorem pr42667 : Nat.Prime 42667 := by norm_num

theorem pr43133 : Nat.Prime 43133 := by norm_num

theorem pr43313 : Nat.Prime 43313 := by norm_num

theorem pr44449 : Nat.Prime 44449 := by norm_num

theorem pr46957 : Nat.Prime 46957 := by norm_num

theorem pr47809 : Nat.Prime 47809 := by norm_num

theorem pr47977 : Nat.Prime 47977 := by norm_num

theorem pr48533 : Nat.Prime 48533 := by norm_num

theorem pr48679 : Nat.Prime 48679 := by norm_num

theorem pr53569 : Nat.Prime 53569 := by norm_num

theorem pr54217 : Nat.Prime 54217 := by norm_num

theorem pr56597 : Nat.Prime 56597 := by norm_num

theorem pr56957 : Nat.Prime 56957 := by norm_num

theorem pr57173 : Nat.Prime 57173 := by norm_num

theorem pr60659 : Nat.Prime 60659 := by norm_num

theorem pr61729 : Nat.Prime 61729 := by norm_num

theorem pr65167 : Nat.Prime 65167 := by norm_num

theorem pr65729 : Nat.Prime 65729 := by norm_num

theorem pr66089 : Nat.Prime 66089 := by norm_num

theorem pr66791 : Nat.Prime 66791 := by norm_num

theorem pr66821 : Nat.Prime 66821 := by norm_num

theorem pr70199 : Nat.Prime 70199 := by norm_num

theorem pr72673 : Nat.Prime 72673 := by norm_num

theorem pr77543 : Nat.Prime 77543 := by norm_num

theorem pr81409 : Nat.Prime 81409 := by norm_num

theorem pr82657 : Nat.Prime 82657 := by norm_num

theorem pr82837 : Nat.Prime 82837 := by norm_num

theorem pr83641 : Nat.Prime 83641 := by norm_num

theorem pr88609 : Nat.Prime 88609 := by norm_num

theorem pr90173 : Nat.Prime 90173 := by norm_num

theorem pr94219 : Nat.Prime 94219 := by norm_num

theorem pr95393 : Nat.Prime 95393 := by norm_num

theorem pr95617 : Nat.Prime 95617 := by norm_num

theorem pr96493 : Nat.Prime 96493 := by norm_num

theorem pr99623 : Nat.Prime 99623 := by norm_num

set_option maxRecDepth 10000 in
theorem pr102673 : Nat.Prime 102673 := by
  apply sieve_pratt 102673 5 [2, 2, 2, 2, 3, 3, 23, 31] (by decide) (by decide)
  · simp [pr2, pr3, pr23, pr31]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr104173 : Nat.Prime 104173 := by
  apply sieve_pratt 104173 2 [2, 2, 3, 8681] (by decide) (by decide)
  · simp [pr2, pr3, pr8681]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr107741 : Nat.Prime 107741 := by
  apply sieve_pratt 107741 3 [2, 2, 5, 5387] (by decide) (by decide)
  · simp [pr2, pr5, pr5387]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr109397 : Nat.Prime 109397 := by
  apply sieve_pratt 109397 2 [2, 2, 7, 3907] (by decide) (by decide)
  · simp [pr2, pr7, pr3907]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr109507 : Nat.Prime 109507 := by
  apply sieve_pratt 109507 2 [2, 3, 18251] (by decide) (by decide)
  · simp [pr2, pr3, pr18251]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr109609 : Nat.Prime 109609 := by
  apply sieve_pratt 109609 14 [2, 2, 2, 3, 4567] (by decide) (by decide)
  · simp [pr2, pr3, pr4567]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr113089 : Nat.Prime 113089 := by
  apply sieve_pratt 113089 13 [2, 2, 2, 2, 2, 2, 3, 19, 31] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr31]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr115309 : Nat.Prime 115309 := by
  apply sieve_pratt 115309 2 [2, 2, 3, 3, 3203] (by decide) (by decide)
  · simp [pr2, pr3, pr3203]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr115553 : Nat.Prime 115553 := by
  apply sieve_pratt 115553 3 [2, 2, 2, 2, 2, 23, 157] (by decide) (by decide)
  · simp [pr2, pr23, pr157]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr118369 : Nat.Prime 118369 := by
  apply sieve_pratt 118369 7 [2, 2, 2, 2, 2, 3, 3, 3, 137] (by decide) (by decide)
  · simp [pr2, pr3, pr137]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr121661 : Nat.Prime 121661 := by
  apply sieve_pratt 121661 2 [2, 2, 5, 7, 11, 79] (by decide) (by decide)
  · simp [pr2, pr5, pr7, pr11, pr79]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr124577 : Nat.Prime 124577 := by
  apply sieve_pratt 124577 3 [2, 2, 2, 2, 2, 17, 229] (by decide) (by decide)
  · simp [pr2, pr17, pr229]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr130547 : Nat.Prime 130547 := by
  apply sieve_pratt 130547 2 [2, 13, 5021] (by decide) (by decide)
  · simp [pr2, pr13, pr5021]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr136273 : Nat.Prime 136273 := by
  apply sieve_pratt 136273 5 [2, 2, 2, 2, 3, 17, 167] (by decide) (by decide)
  · simp [pr2, pr3, pr17, pr167]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr144241 : Nat.Prime 144241 := by
  apply sieve_pratt 144241 13 [2, 2, 2, 2, 3, 5, 601] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr601]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr145441 : Nat.Prime 145441 := by
  apply sieve_pratt 145441 11 [2, 2, 2, 2, 2, 3, 3, 5, 101] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr101]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr147137 : Nat.Prime 147137 := by
  apply sieve_pratt 147137 3 [2, 2, 2, 2, 2, 2, 11, 11, 19] (by decide) (by decide)
  · simp [pr2, pr11, pr19]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr149551 : Nat.Prime 149551 := by
  apply sieve_pratt 149551 3 [2, 3, 5, 5, 997] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr997]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr155087 : Nat.Prime 155087 := by
  apply sieve_pratt 155087 5 [2, 77543] (by decide) (by decide)
  · simp [pr2, pr77543]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr158209 : Nat.Prime 158209 := by
  apply sieve_pratt 158209 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 103] (by decide) (by decide)
  · simp [pr2, pr3, pr103]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr164513 : Nat.Prime 164513 := by
  apply sieve_pratt 164513 3 [2, 2, 2, 2, 2, 53, 97] (by decide) (by decide)
  · simp [pr2, pr53, pr97]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr174679 : Nat.Prime 174679 := by
  apply sieve_pratt 174679 6 [2, 3, 7, 4159] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr4159]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr178513 : Nat.Prime 178513 := by
  apply sieve_pratt 178513 7 [2, 2, 2, 2, 3, 3719] (by decide) (by decide)
  · simp [pr2, pr3, pr3719]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr190787 : Nat.Prime 190787 := by
  apply sieve_pratt 190787 2 [2, 95393] (by decide) (by decide)
  · simp [pr2, pr95393]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr199247 : Nat.Prime 199247 := by
  apply sieve_pratt 199247 5 [2, 99623] (by decide) (by decide)
  · simp [pr2, pr99623]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr206177 : Nat.Prime 206177 := by
  apply sieve_pratt 206177 3 [2, 2, 2, 2, 2, 17, 379] (by decide) (by decide)
  · simp [pr2, pr17, pr379]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr218657 : Nat.Prime 218657 := by
  apply sieve_pratt 218657 3 [2, 2, 2, 2, 2, 6833] (by decide) (by decide)
  · simp [pr2, pr6833]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr231107 : Nat.Prime 231107 := by
  apply sieve_pratt 231107 2 [2, 115553] (by decide) (by decide)
  · simp [pr2, pr115553]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr232073 : Nat.Prime 232073 := by
  apply sieve_pratt 232073 3 [2, 2, 2, 29009] (by decide) (by decide)
  · simp [pr2, pr29009]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr236713 : Nat.Prime 236713 := by
  apply sieve_pratt 236713 5 [2, 2, 2, 3, 7, 1409] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr1409]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr238397 : Nat.Prime 238397 := by
  apply sieve_pratt 238397 2 [2, 2, 107, 557] (by decide) (by decide)
  · simp [pr2, pr107, pr557]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr243553 : Nat.Prime 243553 := by
  apply sieve_pratt 243553 5 [2, 2, 2, 2, 2, 3, 43, 59] (by decide) (by decide)
  · simp [pr2, pr3, pr43, pr59]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr255149 : Nat.Prime 255149 := by
  apply sieve_pratt 255149 2 [2, 2, 227, 281] (by decide) (by decide)
  · simp [pr2, pr227, pr281]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr264289 : Nat.Prime 264289 := by
  apply sieve_pratt 264289 17 [2, 2, 2, 2, 2, 3, 2753] (by decide) (by decide)
  · simp [pr2, pr3, pr2753]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr280129 : Nat.Prime 280129 := by
  apply sieve_pratt 280129 13 [2, 2, 2, 2, 2, 2, 3, 1459] (by decide) (by decide)
  · simp [pr2, pr3, pr1459]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr285281 : Nat.Prime 285281 := by
  apply sieve_pratt 285281 3 [2, 2, 2, 2, 2, 5, 1783] (by decide) (by decide)
  · simp [pr2, pr5, pr1783]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr287863 : Nat.Prime 287863 := by
  apply sieve_pratt 287863 3 [2, 3, 47977] (by decide) (by decide)
  · simp [pr2, pr3, pr47977]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr288529 : Nat.Prime 288529 := by
  apply sieve_pratt 288529 7 [2, 2, 2, 2, 3, 6011] (by decide) (by decide)
  · simp [pr2, pr3, pr6011]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr293543 : Nat.Prime 293543 := by
  apply sieve_pratt 293543 5 [2, 317, 463] (by decide) (by decide)
  · simp [pr2, pr317, pr463]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr305521 : Nat.Prime 305521 := by
  apply sieve_pratt 305521 11 [2, 2, 2, 2, 3, 5, 19, 67] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr19, pr67]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr305821 : Nat.Prime 305821 := by
  apply sieve_pratt 305821 7 [2, 2, 3, 3, 5, 1699] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr1699]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr307201 : Nat.Prime 307201 := by
  apply sieve_pratt 307201 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5] (by decide) (by decide)
  · simp [pr2, pr3, pr5]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr307301 : Nat.Prime 307301 := by
  apply sieve_pratt 307301 2 [2, 2, 5, 5, 7, 439] (by decide) (by decide)
  · simp [pr2, pr5, pr7, pr439]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr309289 : Nat.Prime 309289 := by
  apply sieve_pratt 309289 26 [2, 2, 2, 3, 7, 7, 263] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr263]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr323767 : Nat.Prime 323767 := by
  apply sieve_pratt 323767 5 [2, 3, 3, 17987] (by decide) (by decide)
  · simp [pr2, pr3, pr17987]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr339583 : Nat.Prime 339583 := by
  apply sieve_pratt 339583 5 [2, 3, 56597] (by decide) (by decide)
  · simp [pr2, pr3, pr56597]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr352511 : Nat.Prime 352511 := by
  apply sieve_pratt 352511 11 [2, 5, 35251] (by decide) (by decide)
  · simp [pr2, pr5, pr35251]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr353641 : Nat.Prime 353641 := by
  apply sieve_pratt 353641 11 [2, 2, 2, 3, 5, 7, 421] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr421]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr358153 : Nat.Prime 358153 := by
  apply sieve_pratt 358153 5 [2, 2, 2, 3, 14923] (by decide) (by decide)
  · simp [pr2, pr3, pr14923]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr369913 : Nat.Prime 369913 := by
  apply sieve_pratt 369913 7 [2, 2, 2, 3, 15413] (by decide) (by decide)
  · simp [pr2, pr3, pr15413]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr374653 : Nat.Prime 374653 := by
  apply sieve_pratt 374653 2 [2, 2, 3, 3, 3, 3469] (by decide) (by decide)
  · simp [pr2, pr3, pr3469]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr388777 : Nat.Prime 388777 := by
  apply sieve_pratt 388777 5 [2, 2, 2, 3, 97, 167] (by decide) (by decide)
  · simp [pr2, pr3, pr97, pr167]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr411361 : Nat.Prime 411361 := by
  apply sieve_pratt 411361 13 [2, 2, 2, 2, 2, 3, 5, 857] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr857]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr421741 : Nat.Prime 421741 := by
  apply sieve_pratt 421741 2 [2, 2, 3, 3, 3, 5, 11, 71] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr71]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr424001 : Nat.Prime 424001 := by
  apply sieve_pratt 424001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 53] (by decide) (by decide)
  · simp [pr2, pr5, pr53]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr433889 : Nat.Prime 433889 := by
  apply sieve_pratt 433889 12 [2, 2, 2, 2, 2, 7, 13, 149] (by decide) (by decide)
  · simp [pr2, pr7, pr13, pr149]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr437501 : Nat.Prime 437501 := by
  apply sieve_pratt 437501 3 [2, 2, 5, 5, 5, 5, 5, 5, 7] (by decide) (by decide)
  · simp [pr2, pr5, pr7]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr497291 : Nat.Prime 497291 := by
  apply sieve_pratt 497291 6 [2, 5, 223, 223] (by decide) (by decide)
  · simp [pr2, pr5, pr223]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr502057 : Nat.Prime 502057 := by
  apply sieve_pratt 502057 5 [2, 2, 2, 3, 3, 19, 367] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr367]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr510299 : Nat.Prime 510299 := by
  apply sieve_pratt 510299 2 [2, 255149] (by decide) (by decide)
  · simp [pr2, pr255149]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr561377 : Nat.Prime 561377 := by
  apply sieve_pratt 561377 3 [2, 2, 2, 2, 2, 53, 331] (by decide) (by decide)
  · simp [pr2, pr53, pr331]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr563377 : Nat.Prime 563377 := by
  apply sieve_pratt 563377 15 [2, 2, 2, 2, 3, 11, 11, 97] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr97]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr577249 : Nat.Prime 577249 := by
  apply sieve_pratt 577249 11 [2, 2, 2, 2, 2, 3, 7, 859] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr859]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr578959 : Nat.Prime 578959 := by
  apply sieve_pratt 578959 3 [2, 3, 96493] (by decide) (by decide)
  · simp [pr2, pr3, pr96493]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr582409 : Nat.Prime 582409 := by
  apply sieve_pratt 582409 17 [2, 2, 2, 3, 3, 8089] (by decide) (by decide)
  · simp [pr2, pr3, pr8089]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr618577 : Nat.Prime 618577 := by
  apply sieve_pratt 618577 5 [2, 2, 2, 2, 3, 7, 7, 263] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr263]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr644837 : Nat.Prime 644837 := by
  apply sieve_pratt 644837 2 [2, 2, 37, 4357] (by decide) (by decide)
  · simp [pr2, pr37, pr4357]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr682673 : Nat.Prime 682673 := by
  apply sieve_pratt 682673 3 [2, 2, 2, 2, 42667] (by decide) (by decide)
  · simp [pr2, pr42667]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr745543 : Nat.Prime 745543 := by
  apply sieve_pratt 745543 6 [2, 3, 3, 7, 61, 97] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr61, pr97]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr828371 : Nat.Prime 828371 := by
  apply sieve_pratt 828371 2 [2, 5, 82837] (by decide) (by decide)
  · simp [pr2, pr5, pr82837]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr996617 : Nat.Prime 996617 := by
  apply sieve_pratt 996617 3 [2, 2, 2, 124577] (by decide) (by decide)
  · simp [pr2, pr124577]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1095793 : Nat.Prime 1095793 := by
  apply sieve_pratt 1095793 7 [2, 2, 2, 2, 3, 37, 617] (by decide) (by decide)
  · simp [pr2, pr3, pr37, pr617]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1171981 : Nat.Prime 1171981 := by
  apply sieve_pratt 1171981 2 [2, 2, 3, 3, 5, 17, 383] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr383]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1188233 : Nat.Prime 1188233 := by
  apply sieve_pratt 1188233 3 [2, 2, 2, 17, 8737] (by decide) (by decide)
  · simp [pr2, pr17, pr8737]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1440301 : Nat.Prime 1440301 := by
  apply sieve_pratt 1440301 6 [2, 2, 3, 5, 5, 4801] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr4801]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1495511 : Nat.Prime 1495511 := by
  apply sieve_pratt 1495511 29 [2, 5, 149551] (by decide) (by decide)
  · simp [pr2, pr5, pr149551]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1500491 : Nat.Prime 1500491 := by
  apply sieve_pratt 1500491 10 [2, 5, 181, 829] (by decide) (by decide)
  · simp [pr2, pr5, pr181, pr829]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1526297 : Nat.Prime 1526297 := by
  apply sieve_pratt 1526297 3 [2, 2, 2, 190787] (by decide) (by decide)
  · simp [pr2, pr190787]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1581101 : Nat.Prime 1581101 := by
  apply sieve_pratt 1581101 2 [2, 2, 5, 5, 97, 163] (by decide) (by decide)
  · simp [pr2, pr5, pr97, pr163]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1762661 : Nat.Prime 1762661 := by
  apply sieve_pratt 1762661 2 [2, 2, 5, 31, 2843] (by decide) (by decide)
  · simp [pr2, pr5, pr31, pr2843]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1873513 : Nat.Prime 1873513 := by
  apply sieve_pratt 1873513 7 [2, 2, 2, 3, 3, 26021] (by decide) (by decide)
  · simp [pr2, pr3, pr26021]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1875793 : Nat.Prime 1875793 := by
  apply sieve_pratt 1875793 5 [2, 2, 2, 2, 3, 39079] (by decide) (by decide)
  · simp [pr2, pr3, pr39079]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2142577 : Nat.Prime 2142577 := by
  apply sieve_pratt 2142577 5 [2, 2, 2, 2, 3, 3, 14879] (by decide) (by decide)
  · simp [pr2, pr3, pr14879]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2332663 : Nat.Prime 2332663 := by
  apply sieve_pratt 2332663 5 [2, 3, 388777] (by decide) (by decide)
  · simp [pr2, pr3, pr388777]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2352569 : Nat.Prime 2352569 := by
  apply sieve_pratt 2352569 3 [2, 2, 2, 409, 719] (by decide) (by decide)
  · simp [pr2, pr409, pr719]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2662129 : Nat.Prime 2662129 := by
  apply sieve_pratt 2662129 13 [2, 2, 2, 2, 3, 3, 7, 19, 139] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr19, pr139]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2688377 : Nat.Prime 2688377 := by
  apply sieve_pratt 2688377 3 [2, 2, 2, 109, 3083] (by decide) (by decide)
  · simp [pr2, pr109, pr3083]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3270457 : Nat.Prime 3270457 := by
  apply sieve_pratt 3270457 5 [2, 2, 2, 3, 3, 3, 3, 7, 7, 103] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr103]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3319633 : Nat.Prime 3319633 := by
  apply sieve_pratt 3319633 5 [2, 2, 2, 2, 3, 3, 23053] (by decide) (by decide)
  · simp [pr2, pr3, pr23053]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3483803 : Nat.Prime 3483803 := by
  apply sieve_pratt 3483803 2 [2, 7, 7, 19, 1871] (by decide) (by decide)
  · simp [pr2, pr7, pr19, pr1871]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3515089 : Nat.Prime 3515089 := by
  apply sieve_pratt 3515089 11 [2, 2, 2, 2, 3, 67, 1093] (by decide) (by decide)
  · simp [pr2, pr3, pr67, pr1093]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3712249 : Nat.Prime 3712249 := by
  apply sieve_pratt 3712249 11 [2, 2, 2, 3, 3, 47, 1097] (by decide) (by decide)
  · simp [pr2, pr3, pr47, pr1097]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3855409 : Nat.Prime 3855409 := by
  apply sieve_pratt 3855409 11 [2, 2, 2, 2, 3, 31, 2591] (by decide) (by decide)
  · simp [pr2, pr3, pr31, pr2591]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3869023 : Nat.Prime 3869023 := by
  apply sieve_pratt 3869023 5 [2, 3, 644837] (by decide) (by decide)
  · simp [pr2, pr3, pr644837]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3979771 : Nat.Prime 3979771 := by
  apply sieve_pratt 3979771 2 [2, 3, 5, 53, 2503] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr53, pr2503]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4056769 : Nat.Prime 4056769 := by
  apply sieve_pratt 4056769 7 [2, 2, 2, 2, 2, 2, 3, 3, 7043] (by decide) (by decide)
  · simp [pr2, pr3, pr7043]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4507537 : Nat.Prime 4507537 := by
  apply sieve_pratt 4507537 7 [2, 2, 2, 2, 3, 11, 8537] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr8537]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5025697 : Nat.Prime 5025697 := by
  apply sieve_pratt 5025697 10 [2, 2, 2, 2, 2, 3, 13, 4027] (by decide) (by decide)
  · simp [pr2, pr3, pr13, pr4027]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5192353 : Nat.Prime 5192353 := by
  apply sieve_pratt 5192353 5 [2, 2, 2, 2, 2, 3, 3, 11, 11, 149] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr149]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5324257 : Nat.Prime 5324257 := by
  apply sieve_pratt 5324257 10 [2, 2, 2, 2, 2, 3, 3, 7, 19, 139] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr19, pr139]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5566657 : Nat.Prime 5566657 := by
  apply sieve_pratt 5566657 5 [2, 2, 2, 2, 2, 2, 3, 79, 367] (by decide) (by decide)
  · simp [pr2, pr3, pr79, pr367]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5740519 : Nat.Prime 5740519 := by
  apply sieve_pratt 5740519 3 [2, 3, 7, 31, 4409] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr31, pr4409]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5994449 : Nat.Prime 5994449 := by
  apply sieve_pratt 5994449 3 [2, 2, 2, 2, 374653] (by decide) (by decide)
  · simp [pr2, pr374653]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr6338281 : Nat.Prime 6338281 := by
  apply sieve_pratt 6338281 7 [2, 2, 2, 3, 5, 13, 17, 239] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr239]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr6524647 : Nat.Prime 6524647 := by
  apply sieve_pratt 6524647 3 [2, 3, 107, 10163] (by decide) (by decide)
  · simp [pr2, pr3, pr107, pr10163]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr6587171 : Nat.Prime 6587171 := by
  apply sieve_pratt 6587171 2 [2, 5, 43, 15319] (by decide) (by decide)
  · simp [pr2, pr5, pr43, pr15319]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8377153 : Nat.Prime 8377153 := by
  apply sieve_pratt 8377153 10 [2, 2, 2, 2, 2, 2, 3, 7, 23, 271] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr23, pr271]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8642057 : Nat.Prime 8642057 := by
  apply sieve_pratt 8642057 3 [2, 2, 2, 31, 34847] (by decide) (by decide)
  · simp [pr2, pr31, pr34847]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8684131 : Nat.Prime 8684131 := by
  apply sieve_pratt 8684131 2 [2, 3, 5, 7, 13, 3181] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr13, pr3181]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8834689 : Nat.Prime 8834689 := by
  apply sieve_pratt 8834689 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7669] (by decide) (by decide)
  · simp [pr2, pr3, pr7669]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr9485321 : Nat.Prime 9485321 := by
  apply sieve_pratt 9485321 6 [2, 2, 2, 5, 13, 17, 29, 37] (by decide) (by decide)
  · simp [pr2, pr5, pr13, pr17, pr29, pr37]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr9507161 : Nat.Prime 9507161 := by
  apply sieve_pratt 9507161 3 [2, 2, 2, 5, 13, 47, 389] (by decide) (by decide)
  · simp [pr2, pr5, pr13, pr47, pr389]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr10363069 : Nat.Prime 10363069 := by
  apply sieve_pratt 10363069 2 [2, 2, 3, 3, 287863] (by decide) (by decide)
  · simp [pr2, pr3, pr287863]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr10648513 : Nat.Prime 10648513 := by
  apply sieve_pratt 10648513 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 19, 139] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr19, pr139]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11319859 : Nat.Prime 11319859 := by
  apply sieve_pratt 11319859 10 [2, 3, 3, 3, 11, 17, 19, 59] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr17, pr19, pr59]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11616697 : Nat.Prime 11616697 := by
  apply sieve_pratt 11616697 5 [2, 2, 2, 3, 3, 3, 3, 7, 13, 197] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr13, pr197]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11892953 : Nat.Prime 11892953 := by
  apply sieve_pratt 11892953 3 [2, 2, 2, 41, 101, 359] (by decide) (by decide)
  · simp [pr2, pr41, pr101, pr359]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr12413743 : Nat.Prime 12413743 := by
  apply sieve_pratt 12413743 6 [2, 3, 11, 127, 1481] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr127, pr1481]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr12737099 : Nat.Prime 12737099 := by
  apply sieve_pratt 12737099 2 [2, 11, 578959] (by decide) (by decide)
  · simp [pr2, pr11, pr578959]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr13224619 : Nat.Prime 13224619 := by
  apply sieve_pratt 13224619 2 [2, 3, 3, 11, 66791] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr66791]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr13483201 : Nat.Prime 13483201 := by
  apply sieve_pratt 13483201 19 [2, 2, 2, 2, 2, 2, 3, 5, 5, 53, 53] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr53]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr14184133 : Nat.Prime 14184133 := by
  apply sieve_pratt 14184133 2 [2, 2, 3, 29, 40759] (by decide) (by decide)
  · simp [pr2, pr3, pr29, pr40759]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr14199121 : Nat.Prime 14199121 := by
  apply sieve_pratt 14199121 7 [2, 2, 2, 2, 3, 3, 5, 13, 37, 41] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr37, pr41]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr15499417 : Nat.Prime 15499417 := by
  apply sieve_pratt 15499417 10 [2, 2, 2, 3, 173, 3733] (by decide) (by decide)
  · simp [pr2, pr3, pr173, pr3733]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr16920269 : Nat.Prime 16920269 := by
  apply sieve_pratt 16920269 2 [2, 2, 277, 15271] (by decide) (by decide)
  · simp [pr2, pr277, pr15271]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr17029829 : Nat.Prime 17029829 := by
  apply sieve_pratt 17029829 2 [2, 2, 1097, 3881] (by decide) (by decide)
  · simp [pr2, pr1097, pr3881]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr17283613 : Nat.Prime 17283613 := by
  apply sieve_pratt 17283613 2 [2, 2, 3, 1440301] (by decide) (by decide)
  · simp [pr2, pr3, pr1440301]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr19391363 : Nat.Prime 19391363 := by
  apply sieve_pratt 19391363 2 [2, 19, 510299] (by decide) (by decide)
  · simp [pr2, pr19, pr510299]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr23461231 : Nat.Prime 23461231 := by
  apply sieve_pratt 23461231 21 [2, 3, 5, 13, 43, 1399] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr43, pr1399]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr27674161 : Nat.Prime 27674161 := by
  apply sieve_pratt 27674161 17 [2, 2, 2, 2, 3, 5, 115309] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr115309]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr27834907 : Nat.Prime 27834907 := by
  apply sieve_pratt 27834907 2 [2, 3, 11, 421741] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr421741]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr30707471 : Nat.Prime 30707471 := by
  apply sieve_pratt 30707471 7 [2, 5, 353, 8699] (by decide) (by decide)
  · simp [pr2, pr5, pr353, pr8699]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr38275637 : Nat.Prime 38275637 := by
  apply sieve_pratt 38275637 2 [2, 2, 7, 17, 191, 421] (by decide) (by decide)
  · simp [pr2, pr7, pr17, pr191, pr421]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr41549419 : Nat.Prime 41549419 := by
  apply sieve_pratt 41549419 2 [2, 3, 3, 61, 79, 479] (by decide) (by decide)
  · simp [pr2, pr3, pr61, pr79, pr479]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr42490849 : Nat.Prime 42490849 := by
  apply sieve_pratt 42490849 13 [2, 2, 2, 2, 2, 3, 499, 887] (by decide) (by decide)
  · simp [pr2, pr3, pr499, pr887]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr45979523 : Nat.Prime 45979523 := by
  apply sieve_pratt 45979523 2 [2, 379, 60659] (by decide) (by decide)
  · simp [pr2, pr379, pr60659]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr52898477 : Nat.Prime 52898477 := by
  apply sieve_pratt 52898477 2 [2, 2, 13224619] (by decide) (by decide)
  · simp [pr2, pr13224619]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr61414943 : Nat.Prime 61414943 := by
  apply sieve_pratt 61414943 5 [2, 30707471] (by decide) (by decide)
  · simp [pr2, pr30707471]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr65246471 : Nat.Prime 65246471 := by
  apply sieve_pratt 65246471 11 [2, 5, 6524647] (by decide) (by decide)
  · simp [pr2, pr5, pr6524647]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr69134453 : Nat.Prime 69134453 := by
  apply sieve_pratt 69134453 2 [2, 2, 17283613] (by decide) (by decide)
  · simp [pr2, pr17283613]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr69979891 : Nat.Prime 69979891 := by
  apply sieve_pratt 69979891 3 [2, 3, 5, 2332663] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr2332663]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr70148737 : Nat.Prime 70148737 := by
  apply sieve_pratt 70148737 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 8699] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr8699]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr76847399 : Nat.Prime 76847399 := by
  apply sieve_pratt 76847399 13 [2, 109, 352511] (by decide) (by decide)
  · simp [pr2, pr109, pr352511]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr81523681 : Nat.Prime 81523681 := by
  apply sieve_pratt 81523681 22 [2, 2, 2, 2, 2, 3, 5, 7, 19, 1277] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr19, pr1277]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr88501729 : Nat.Prime 88501729 := by
  apply sieve_pratt 88501729 11 [2, 2, 2, 2, 2, 3, 7, 17, 61, 127] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr17, pr61, pr127]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr90696577 : Nat.Prime 90696577 := by
  apply sieve_pratt 90696577 5 [2, 2, 2, 2, 2, 2, 2, 3, 19, 31, 401] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr31, pr401]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr139089959 : Nat.Prime 139089959 := by
  apply sieve_pratt 139089959 7 [2, 7, 41, 167, 1451] (by decide) (by decide)
  · simp [pr2, pr7, pr41, pr167, pr1451]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr146844953 : Nat.Prime 146844953 := by
  apply sieve_pratt 146844953 3 [2, 2, 2, 2207, 8317] (by decide) (by decide)
  · simp [pr2, pr2207, pr8317]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr169318049 : Nat.Prime 169318049 := by
  apply sieve_pratt 169318049 3 [2, 2, 2, 2, 2, 349, 15161] (by decide) (by decide)
  · simp [pr2, pr349, pr15161]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr174056957 : Nat.Prime 174056957 := by
  apply sieve_pratt 174056957 2 [2, 2, 29, 1500491] (by decide) (by decide)
  · simp [pr2, pr29, pr1500491]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr187945741 : Nat.Prime 187945741 := by
  apply sieve_pratt 187945741 6 [2, 2, 3, 3, 5, 79, 13217] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr79, pr13217]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr188295599 : Nat.Prime 188295599 := by
  apply sieve_pratt 188295599 7 [2, 2393, 39343] (by decide) (by decide)
  · simp [pr2, pr2393, pr39343]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr220246969 : Nat.Prime 220246969 := by
  apply sieve_pratt 220246969 7 [2, 2, 2, 3, 17, 193, 2797] (by decide) (by decide)
  · simp [pr2, pr3, pr17, pr193, pr2797]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr256085953 : Nat.Prime 256085953 := by
  apply sieve_pratt 256085953 10 [2, 2, 2, 2, 2, 2, 3, 19, 70199] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr70199]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr297457729 : Nat.Prime 297457729 := by
  apply sieve_pratt 297457729 23 [2, 2, 2, 2, 2, 2, 3, 167, 9277] (by decide) (by decide)
  · simp [pr2, pr3, pr167, pr9277]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr304237489 : Nat.Prime 304237489 := by
  apply sieve_pratt 304237489 7 [2, 2, 2, 2, 3, 6338281] (by decide) (by decide)
  · simp [pr2, pr3, pr6338281]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr305690377 : Nat.Prime 305690377 := by
  apply sieve_pratt 305690377 5 [2, 2, 2, 3, 12737099] (by decide) (by decide)
  · simp [pr2, pr3, pr12737099]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr329940973 : Nat.Prime 329940973 := by
  apply sieve_pratt 329940973 5 [2, 2, 3, 3, 3, 79, 38671] (by decide) (by decide)
  · simp [pr2, pr3, pr79, pr38671]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr343406989 : Nat.Prime 343406989 := by
  apply sieve_pratt 343406989 2 [2, 2, 3, 3, 19, 502057] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr502057]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr407865361 : Nat.Prime 407865361 := by
  apply sieve_pratt 407865361 11 [2, 2, 2, 2, 3, 5, 7, 17, 14281] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr14281]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr431457581 : Nat.Prime 431457581 := by
  apply sieve_pratt 431457581 10 [2, 2, 5, 197, 109507] (by decide) (by decide)
  · simp [pr2, pr5, pr197, pr109507]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr439404181 : Nat.Prime 439404181 := by
  apply sieve_pratt 439404181 2 [2, 2, 3, 5, 97, 103, 733] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr97, pr103, pr733]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr452505857 : Nat.Prime 452505857 := by
  apply sieve_pratt 452505857 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 37, 43, 101] (by decide) (by decide)
  · simp [pr2, pr11, pr37, pr43, pr101]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr505216891 : Nat.Prime 505216891 := by
  apply sieve_pratt 505216891 10 [2, 3, 3, 5, 43, 130547] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr43, pr130547]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr611380753 : Nat.Prime 611380753 := by
  apply sieve_pratt 611380753 5 [2, 2, 2, 2, 3, 12737099] (by decide) (by decide)
  · simp [pr2, pr3, pr12737099]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr627838273 : Nat.Prime 627838273 := by
  apply sieve_pratt 627838273 11 [2, 2, 2, 2, 2, 2, 3, 3, 947, 1151] (by decide) (by decide)
  · simp [pr2, pr3, pr947, pr1151]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr767351521 : Nat.Prime 767351521 := by
  apply sieve_pratt 767351521 7 [2, 2, 2, 2, 2, 3, 3, 5, 13, 179, 229] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr179, pr229]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr769078493 : Nat.Prime 769078493 := by
  apply sieve_pratt 769078493 2 [2, 2, 7, 13, 29, 41, 1777] (by decide) (by decide)
  · simp [pr2, pr7, pr13, pr29, pr41, pr1777]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr784119601 : Nat.Prime 784119601 := by
  apply sieve_pratt 784119601 13 [2, 2, 2, 2, 3, 3, 5, 5, 11, 19801] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr19801]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr819307039 : Nat.Prime 819307039 := by
  apply sieve_pratt 819307039 12 [2, 3, 11, 12413743] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr12413743]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr822740921 : Nat.Prime 822740921 := by
  apply sieve_pratt 822740921 3 [2, 2, 2, 5, 89, 231107] (by decide) (by decide)
  · simp [pr2, pr5, pr89, pr231107]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr887369321 : Nat.Prime 887369321 := by
  apply sieve_pratt 887369321 3 [2, 2, 2, 5, 127, 174679] (by decide) (by decide)
  · simp [pr2, pr5, pr127, pr174679]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1044341743 : Nat.Prime 1044341743 := by
  apply sieve_pratt 1044341743 5 [2, 3, 174056957] (by decide) (by decide)
  · simp [pr2, pr3, pr174056957]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1141723489 : Nat.Prime 1141723489 := by
  apply sieve_pratt 1141723489 19 [2, 2, 2, 2, 2, 3, 11892953] (by decide) (by decide)
  · simp [pr2, pr3, pr11892953]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1202264507 : Nat.Prime 1202264507 := by
  apply sieve_pratt 1202264507 2 [2, 31, 19391363] (by decide) (by decide)
  · simp [pr2, pr31, pr19391363]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1351728281 : Nat.Prime 1351728281 := by
  apply sieve_pratt 1351728281 3 [2, 2, 2, 5, 7, 29, 61, 2729] (by decide) (by decide)
  · simp [pr2, pr5, pr7, pr29, pr61, pr2729]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1361676769 : Nat.Prime 1361676769 := by
  apply sieve_pratt 1361676769 7 [2, 2, 2, 2, 2, 3, 14184133] (by decide) (by decide)
  · simp [pr2, pr3, pr14184133]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1444801313 : Nat.Prime 1444801313 := by
  apply sieve_pratt 1444801313 3 [2, 2, 2, 2, 2, 107, 233, 1811] (by decide) (by decide)
  · simp [pr2, pr107, pr233, pr1811]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1709413193 : Nat.Prime 1709413193 := by
  apply sieve_pratt 1709413193 3 [2, 2, 2, 313, 682673] (by decide) (by decide)
  · simp [pr2, pr313, pr682673]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1709429569 : Nat.Prime 1709429569 := by
  apply sieve_pratt 1709429569 23 [2, 2, 2, 2, 2, 2, 3, 7, 11, 43, 2689] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr11, pr43, pr2689]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1726276009 : Nat.Prime 1726276009 := by
  apply sieve_pratt 1726276009 7 [2, 2, 2, 3, 19, 19, 199247] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr199247]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1861745233 : Nat.Prime 1861745233 := by
  apply sieve_pratt 1861745233 5 [2, 2, 2, 2, 3, 2777, 13967] (by decide) (by decide)
  · simp [pr2, pr3, pr2777, pr13967]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2099396731 : Nat.Prime 2099396731 := by
  apply sieve_pratt 2099396731 2 [2, 3, 5, 69979891] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr69979891]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2492934841 : Nat.Prime 2492934841 := by
  apply sieve_pratt 2492934841 28 [2, 2, 2, 3, 3, 3, 5, 11, 223, 941] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr223, pr941]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3320045537 : Nat.Prime 3320045537 := by
  apply sieve_pratt 3320045537 3 [2, 2, 2, 2, 2, 61, 1039, 1637] (by decide) (by decide)
  · simp [pr2, pr61, pr1039, pr1637]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3452552017 : Nat.Prime 3452552017 := by
  apply sieve_pratt 3452552017 7 [2, 2, 2, 2, 3, 19, 19, 199247] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr199247]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3481187233 : Nat.Prime 3481187233 := by
  apply sieve_pratt 3481187233 7 [2, 2, 2, 2, 2, 3, 1693, 21419] (by decide) (by decide)
  · simp [pr2, pr3, pr1693, pr21419]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4235092033 : Nat.Prime 4235092033 := by
  apply sieve_pratt 4235092033 5 [2, 2, 2, 2, 2, 2, 3, 31, 139, 5119] (by decide) (by decide)
  · simp [pr2, pr3, pr31, pr139, pr5119]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr7152978793 : Nat.Prime 7152978793 := by
  apply sieve_pratt 7152978793 5 [2, 2, 2, 3, 19, 43, 53, 6883] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr43, pr53, pr6883]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8424015667 : Nat.Prime 8424015667 := by
  apply sieve_pratt 8424015667 7 [2, 3, 11, 823, 155087] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr823, pr155087]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr9831684469 : Nat.Prime 9831684469 := by
  apply sieve_pratt 9831684469 7 [2, 2, 3, 819307039] (by decide) (by decide)
  · simp [pr2, pr3, pr819307039]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr12710094097 : Nat.Prime 12710094097 := by
  apply sieve_pratt 12710094097 10 [2, 2, 2, 2, 3, 7, 173, 218657] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr173, pr218657]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr14003094817 : Nat.Prime 14003094817 := by
  apply sieve_pratt 14003094817 5 [2, 2, 2, 2, 2, 3, 3, 31, 89, 17623] (by decide) (by decide)
  · simp [pr2, pr3, pr31, pr89, pr17623]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr14246089457 : Nat.Prime 14246089457 := by
  apply sieve_pratt 14246089457 3 [2, 2, 2, 2, 29, 83, 369913] (by decide) (by decide)
  · simp [pr2, pr29, pr83, pr369913]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr16013775593 : Nat.Prime 16013775593 := by
  apply sieve_pratt 16013775593 3 [2, 2, 2, 67, 2837, 10531] (by decide) (by decide)
  · simp [pr2, pr67, pr2837, pr10531]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr18000294133 : Nat.Prime 18000294133 := by
  apply sieve_pratt 18000294133 6 [2, 2, 3, 23, 37, 1762661] (by decide) (by decide)
  · simp [pr2, pr3, pr23, pr37, pr1762661]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr24915827323 : Nat.Prime 24915827323 := by
  apply sieve_pratt 24915827323 2 [2, 3, 3, 59, 23461231] (by decide) (by decide)
  · simp [pr2, pr3, pr59, pr23461231]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr29090486069 : Nat.Prime 29090486069 := by
  apply sieve_pratt 29090486069 2 [2, 2, 7, 21407, 48533] (by decide) (by decide)
  · simp [pr2, pr7, pr21407, pr48533]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr30038530241 : Nat.Prime 30038530241 := by
  apply sieve_pratt 30038530241 3 [2, 2, 2, 2, 2, 2, 5, 79, 1188233] (by decide) (by decide)
  · simp [pr2, pr5, pr79, pr1188233]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr34091383393 : Nat.Prime 34091383393 := by
  apply sieve_pratt 34091383393 13 [2, 2, 2, 2, 2, 3, 3, 11, 1823, 5903] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr1823, pr5903]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr42142456229 : Nat.Prime 42142456229 := by
  apply sieve_pratt 42142456229 2 [2, 2, 19, 67, 127, 65167] (by decide) (by decide)
  · simp [pr2, pr19, pr67, pr127, pr65167]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr45481683073 : Nat.Prime 45481683073 := by
  apply sieve_pratt 45481683073 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 16920269] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr16920269]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr55825839073 : Nat.Prime 55825839073 := by
  apply sieve_pratt 55825839073 5 [2, 2, 2, 2, 2, 3, 3, 127, 1526297] (by decide) (by decide)
  · simp [pr2, pr3, pr127, pr1526297]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr63770766049 : Nat.Prime 63770766049 := by
  apply sieve_pratt 63770766049 17 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 11, 745543] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr745543]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr67877332801 : Nat.Prime 67877332801 := by
  apply sieve_pratt 67877332801 14 [2, 2, 2, 2, 2, 2, 3, 5, 5, 19, 101, 7369] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr19, pr101, pr7369]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr84095372813 : Nat.Prime 84095372813 := by
  apply sieve_pratt 84095372813 2 [2, 2, 11, 17, 383, 293543] (by decide) (by decide)
  · simp [pr2, pr11, pr17, pr383, pr293543]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr85826901353 : Nat.Prime 85826901353 := by
  apply sieve_pratt 85826901353 3 [2, 2, 2, 17, 97, 701, 9281] (by decide) (by decide)
  · simp [pr2, pr17, pr97, pr701, pr9281]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr116330952583 : Nat.Prime 116330952583 := by
  apply sieve_pratt 116330952583 3 [2, 3, 3, 13, 29, 563, 30449] (by decide) (by decide)
  · simp [pr2, pr3, pr13, pr29, pr563, pr30449]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr131435695777 : Nat.Prime 131435695777 := by
  apply sieve_pratt 131435695777 17 [2, 2, 2, 2, 2, 3, 7, 11, 311, 57173] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr11, pr311, pr57173]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr143446410721 : Nat.Prime 143446410721 := by
  apply sieve_pratt 143446410721 14 [2, 2, 2, 2, 2, 3, 3, 5, 17, 43, 136273] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr43, pr136273]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr216641645201 : Nat.Prime 216641645201 := by
  apply sieve_pratt 216641645201 3 [2, 2, 2, 2, 5, 5, 37, 257, 56957] (by decide) (by decide)
  · simp [pr2, pr5, pr37, pr257, pr56957]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr217381809413 : Nat.Prime 217381809413 := by
  apply sieve_pratt 217381809413 2 [2, 2, 103, 1061, 497291] (by decide) (by decide)
  · simp [pr2, pr103, pr1061, pr497291]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr234850742033 : Nat.Prime 234850742033 := by
  apply sieve_pratt 234850742033 3 [2, 2, 2, 2, 239, 61414943] (by decide) (by decide)
  · simp [pr2, pr239, pr61414943]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr250527187073 : Nat.Prime 250527187073 := by
  apply sieve_pratt 250527187073 3 [2, 2, 2, 2, 2, 2, 2, 37, 52898477] (by decide) (by decide)
  · simp [pr2, pr37, pr52898477]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr286260692257 : Nat.Prime 286260692257 := by
  apply sieve_pratt 286260692257 5 [2, 2, 2, 2, 2, 3, 3, 7, 7, 11, 19, 71, 1367] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr11, pr19, pr71, pr1367]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr297545172289 : Nat.Prime 297545172289 := by
  apply sieve_pratt 297545172289 11 [2, 2, 2, 2, 2, 2, 3, 7, 13, 17029829] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr13, pr17029829]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr356999733061 : Nat.Prime 356999733061 := by
  apply sieve_pratt 356999733061 6 [2, 2, 3, 5, 53, 307, 503, 727] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr53, pr307, pr503, pr727]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr408501522241 : Nat.Prime 408501522241 := by
  apply sieve_pratt 408501522241 13 [2, 2, 2, 2, 2, 2, 3, 5, 7, 7, 8684131] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr8684131]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr434763618827 : Nat.Prime 434763618827 := by
  apply sieve_pratt 434763618827 2 [2, 217381809413] (by decide) (by decide)
  · simp [pr2, pr217381809413]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr882421099643 : Nat.Prime 882421099643 := by
  apply sieve_pratt 882421099643 2 [2, 151, 509, 5740519] (by decide) (by decide)
  · simp [pr2, pr151, pr509, pr5740519]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1153473641609 : Nat.Prime 1153473641609 := by
  apply sieve_pratt 1153473641609 3 [2, 2, 2, 19, 23, 329940973] (by decide) (by decide)
  · simp [pr2, pr19, pr23, pr329940973]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1292767882369 : Nat.Prime 1292767882369 := by
  apply sieve_pratt 1292767882369 7 [2, 2, 2, 2, 2, 2, 2, 3, 31247, 107741] (by decide) (by decide)
  · simp [pr2, pr3, pr31247, pr107741]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1789253232577 : Nat.Prime 1789253232577 := by
  apply sieve_pratt 1789253232577 5 [2, 2, 2, 2, 2, 2, 3, 67, 139089959] (by decide) (by decide)
  · simp [pr2, pr3, pr67, pr139089959]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1998628480753 : Nat.Prime 1998628480753 := by
  apply sieve_pratt 1998628480753 5 [2, 2, 2, 2, 3, 71, 19997, 29327] (by decide) (by decide)
  · simp [pr2, pr3, pr71, pr19997, pr29327]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2127697844221 : Nat.Prime 2127697844221 := by
  apply sieve_pratt 2127697844221 6 [2, 2, 3, 3, 3, 3, 5, 13, 29, 3483803] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr29, pr3483803]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3836148153553 : Nat.Prime 3836148153553 := by
  apply sieve_pratt 3836148153553 5 [2, 2, 2, 2, 3, 3, 11, 13, 787, 236713] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr13, pr787, pr236713]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5844100138801 : Nat.Prime 5844100138801 := by
  apply sieve_pratt 5844100138801 39 [2, 2, 2, 2, 3, 5, 5, 7, 11, 17, 37, 193, 521] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr11, pr17, pr37, pr193, pr521]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr7457057188513 : Nat.Prime 7457057188513 := by
  apply sieve_pratt 7457057188513 17 [2, 2, 2, 2, 2, 3, 37, 2099396731] (by decide) (by decide)
  · simp [pr2, pr3, pr37, pr2099396731]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11905643330881 : Nat.Prime 11905643330881 := by
  apply sieve_pratt 11905643330881 7 [2, 2, 2, 2, 2, 2, 3, 5, 13, 17, 23, 97, 25153] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr23, pr97, pr25153]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr17729415768919 : Nat.Prime 17729415768919 := by
  apply sieve_pratt 17729415768919 7 [2, 3, 7, 23, 43, 13337, 32003] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr23, pr43, pr13337, pr32003]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr22321734180833 : Nat.Prime 22321734180833 := by
  apply sieve_pratt 22321734180833 3 [2, 2, 2, 2, 2, 907, 769078493] (by decide) (by decide)
  · simp [pr2, pr907, pr769078493]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr23315203713889 : Nat.Prime 23315203713889 := by
  apply sieve_pratt 23315203713889 7 [2, 2, 2, 2, 2, 3, 3, 238397, 339583] (by decide) (by decide)
  · simp [pr2, pr3, pr238397, pr339583]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr25285473737401 : Nat.Prime 25285473737401 := by
  apply sieve_pratt 25285473737401 13 [2, 2, 2, 3, 5, 5, 42142456229] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr42142456229]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr29182224184409 : Nat.Prime 29182224184409 := by
  apply sieve_pratt 29182224184409 3 [2, 2, 2, 107, 34091383393] (by decide) (by decide)
  · simp [pr2, pr107, pr34091383393]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr31129845205681 : Nat.Prime 31129845205681 := by
  apply sieve_pratt 31129845205681 19 [2, 2, 2, 2, 3, 3, 3, 5, 13, 17, 281, 232073] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr281, pr232073]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr41890299939361 : Nat.Prime 41890299939361 := by
  apply sieve_pratt 41890299939361 7 [2, 2, 2, 2, 2, 3, 3, 5, 29090486069] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr29090486069]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr49530851957501 : Nat.Prime 49530851957501 := by
  apply sieve_pratt 49530851957501 2 [2, 2, 5, 5, 5, 5, 23, 83, 2729, 3803] (by decide) (by decide)
  · simp [pr2, pr5, pr23, pr83, pr2729, pr3803]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr79387247729863 : Nat.Prime 79387247729863 := by
  apply sieve_pratt 79387247729863 19 [2, 3, 3, 347, 12710094097] (by decide) (by decide)
  · simp [pr2, pr3, pr347, pr12710094097]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr87555682126817 : Nat.Prime 87555682126817 := by
  apply sieve_pratt 87555682126817 3 [2, 2, 2, 2, 2, 43, 145441, 437501] (by decide) (by decide)
  · simp [pr2, pr43, pr145441, pr437501]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr88129440075169 : Nat.Prime 88129440075169 := by
  apply sieve_pratt 88129440075169 7 [2, 2, 2, 2, 2, 3, 3, 17, 18000294133] (by decide) (by decide)
  · simp [pr2, pr3, pr17, pr18000294133]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr142307322503233 : Nat.Prime 142307322503233 := by
  apply sieve_pratt 142307322503233 5 [2, 2, 2, 2, 2, 2, 3, 353, 43133, 48679] (by decide) (by decide)
  · simp [pr2, pr3, pr353, pr43133, pr48679]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr146537856010789 : Nat.Prime 146537856010789 := by
  apply sieve_pratt 146537856010789 2 [2, 2, 3, 11, 1063, 1044341743] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr1063, pr1044341743]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr180385374178753 : Nat.Prime 180385374178753 := by
  apply sieve_pratt 180385374178753 5 [2, 2, 2, 2, 2, 2, 3, 17, 5813, 9507161] (by decide) (by decide)
  · simp [pr2, pr3, pr17, pr5813, pr9507161]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr208558242498563 : Nat.Prime 208558242498563 := by
  apply sieve_pratt 208558242498563 5 [2, 11, 206177, 45979523] (by decide) (by decide)
  · simp [pr2, pr11, pr206177, pr45979523]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr262198292243137 : Nat.Prime 262198292243137 := by
  apply sieve_pratt 262198292243137 7 [2, 2, 2, 2, 2, 2, 3, 3709, 7841, 46957] (by decide) (by decide)
  · simp [pr2, pr3, pr3709, pr7841, pr46957]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr317548990919453 : Nat.Prime 317548990919453 := by
  apply sieve_pratt 317548990919453 2 [2, 2, 79387247729863] (by decide) (by decide)
  · simp [pr2, pr79387247729863]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr406685222923669 : Nat.Prime 406685222923669 := by
  apply sieve_pratt 406685222923669 2 [2, 2, 3, 13, 31, 84095372813] (by decide) (by decide)
  · simp [pr2, pr3, pr13, pr31, pr84095372813]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr417116484997127 : Nat.Prime 417116484997127 := by
  apply sieve_pratt 417116484997127 5 [2, 208558242498563] (by decide) (by decide)
  · simp [pr2, pr208558242498563]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr423562127828641 : Nat.Prime 423562127828641 := by
  apply sieve_pratt 423562127828641 11 [2, 2, 2, 2, 2, 3, 5, 882421099643] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr882421099643]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr479456628278267 : Nat.Prime 479456628278267 := by
  apply sieve_pratt 479456628278267 2 [2, 31, 281, 719, 38275637] (by decide) (by decide)
  · simp [pr2, pr31, pr281, pr719, pr38275637]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr803214949635937 : Nat.Prime 803214949635937 := by
  apply sieve_pratt 803214949635937 7 [2, 2, 2, 2, 2, 3, 3, 3, 47, 653, 2297, 13187] (by decide) (by decide)
  · simp [pr2, pr3, pr47, pr653, pr2297, pr13187]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1297334638579769 : Nat.Prime 1297334638579769 := by
  apply sieve_pratt 1297334638579769 3 [2, 2, 2, 373, 434763618827] (by decide) (by decide)
  · simp [pr2, pr373, pr434763618827]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2736104004752161 : Nat.Prime 2736104004752161 := by
  apply sieve_pratt 2736104004752161 29 [2, 2, 2, 2, 2, 3, 5, 7, 7, 116330952583] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr116330952583]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3632307390591673 : Nat.Prime 3632307390591673 := by
  apply sieve_pratt 3632307390591673 5 [2, 2, 2, 3, 13, 137, 7507, 11319859] (by decide) (by decide)
  · simp [pr2, pr3, pr13, pr137, pr7507, pr11319859]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11606435576277593 : Nat.Prime 11606435576277593 := by
  apply sieve_pratt 11606435576277593 3 [2, 2, 2, 6587171, 220246969] (by decide) (by decide)
  · simp [pr2, pr6587171, pr220246969]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr12215285864639311 : Nat.Prime 12215285864639311 := by
  apply sieve_pratt 12215285864639311 11 [2, 3, 5, 353, 1153473641609] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr353, pr1153473641609]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr23212871152555187 : Nat.Prime 23212871152555187 := by
  apply sieve_pratt 23212871152555187 2 [2, 11606435576277593] (by decide) (by decide)
  · simp [pr2, pr11606435576277593]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr32729019365491069 : Nat.Prime 32729019365491069 := by
  apply sieve_pratt 32729019365491069 2 [2, 2, 3, 323767, 8424015667] (by decide) (by decide)
  · simp [pr2, pr3, pr323767, pr8424015667]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr38895012499476173 : Nat.Prime 38895012499476173 := by
  apply sieve_pratt 38895012499476173 2 [2, 2, 13, 3979771, 187945741] (by decide) (by decide)
  · simp [pr2, pr13, pr3979771, pr187945741]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr378937494759885889 : Nat.Prime 378937494759885889 := by
  apply sieve_pratt 378937494759885889 17 [2, 2, 2, 2, 2, 2, 3, 109, 127, 90173, 1581101] (by decide) (by decide)
  · simp [pr2, pr3, pr109, pr127, pr90173, pr1581101]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr753732192488350417 : Nat.Prime 753732192488350417 := by
  apply sieve_pratt 753732192488350417 7 [2, 2, 2, 2, 3, 11, 10861, 131435695777] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr10861, pr131435695777]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1701909007005535589 : Nat.Prime 1701909007005535589 := by
  apply sieve_pratt 1701909007005535589 2 [2, 2, 13, 32729019365491069] (by decide) (by decide)
  · simp [pr2, pr13, pr32729019365491069]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr2125034137993661623 : Nat.Prime 2125034137993661623 := by
  apply sieve_pratt 2125034137993661623 5 [2, 3, 3, 7, 13, 1297334638579769] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr13, pr1297334638579769]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3403818014011071179 : Nat.Prime 3403818014011071179 := by
  apply sieve_pratt 3403818014011071179 2 [2, 1701909007005535589] (by decide) (by decide)
  · simp [pr2, pr1701909007005535589]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr5322960113892133441 : Nat.Prime 5322960113892133441 := by
  apply sieve_pratt 5322960113892133441 23 [2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 13, 13, 13, 17, 809, 1217, 1657] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr13, pr17, pr809, pr1217, pr1657]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr11739987604453404097 : Nat.Prime 11739987604453404097 := by
  apply sieve_pratt 11739987604453404097 10 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 17, 1039, 14246089457] (by decide) (by decide)
  · simp [pr2, pr3, pr17, pr1039, pr14246089457]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr19167292299961627333 : Nat.Prime 19167292299961627333 := by
  apply sieve_pratt 19167292299961627333 5 [2, 2, 3, 7, 19, 27834907, 431457581] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr19, pr27834907, pr431457581]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr56596504371295886017 : Nat.Prime 56596504371295886017 := by
  apply sieve_pratt 56596504371295886017 5 [2, 2, 2, 2, 2, 2, 3, 43, 1787, 3836148153553] (by decide) (by decide)
  · simp [pr2, pr3, pr43, pr1787, pr3836148153553]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr124767963752916421361 : Nat.Prime 124767963752916421361 := by
  apply sieve_pratt 124767963752916421361 11 [2, 2, 2, 2, 5, 41, 3869023, 9831684469] (by decide) (by decide)
  · simp [pr2, pr5, pr41, pr3869023, pr9831684469]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr136620642578120829137 : Nat.Prime 136620642578120829137 := by
  apply sieve_pratt 136620642578120829137 3 [2, 2, 2, 2, 269, 70148737, 452505857] (by decide) (by decide)
  · simp [pr2, pr269, pr70148737, pr452505857]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr154458987565304908081 : Nat.Prime 154458987565304908081 := by
  apply sieve_pratt 154458987565304908081 22 [2, 2, 2, 2, 3, 3, 3, 5, 7, 17, 31, 89, 18749, 11616697] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr31, pr89, pr18749, pr11616697]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr187344375361201003441 : Nat.Prime 187344375361201003441 := by
  apply sieve_pratt 187344375361201003441 7 [2, 2, 2, 2, 3, 5, 11, 17, 31, 13913, 54217, 178513] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr17, pr31, pr13913, pr54217, pr178513]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr308917975130609816161 : Nat.Prime 308917975130609816161 := by
  apply sieve_pratt 308917975130609816161 13 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 17, 31, 89, 18749, 11616697] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr31, pr89, pr18749, pr11616697]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr391522268549910113761 : Nat.Prime 391522268549910113761 := by
  apply sieve_pratt 391522268549910113761 7 [2, 2, 2, 2, 2, 3, 5, 17, 41, 3769, 83641, 3712249] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr41, pr3769, pr83641, pr3712249]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr617835950261219632321 : Nat.Prime 617835950261219632321 := by
  apply sieve_pratt 617835950261219632321 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 17, 31, 89, 18749, 11616697] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr31, pr89, pr18749, pr11616697]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1688970022366499085361 : Nat.Prime 1688970022366499085361 := by
  apply sieve_pratt 1688970022366499085361 19 [2, 2, 2, 2, 3, 5, 7, 7, 17, 41, 149, 809, 1709413193] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr41, pr149, pr809, pr1709413193]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3397217582386568060833 : Nat.Prime 3397217582386568060833 := by
  apply sieve_pratt 3397217582386568060833 7 [2, 2, 2, 2, 2, 3, 2897, 12215285864639311] (by decide) (by decide)
  · simp [pr2, pr3, pr2897, pr12215285864639311]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4632458802461936442001 : Nat.Prime 4632458802461936442001 := by
  apply sieve_pratt 4632458802461936442001 7 [2, 2, 2, 2, 3, 3, 5, 5, 5, 17, 31, 73, 139, 25657, 1875793] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr31, pr73, pr139, pr25657, pr1875793]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr6142943339981990979841 : Nat.Prime 6142943339981990979841 := by
  apply sieve_pratt 6142943339981990979841 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 13, 17, 17, 41, 197, 1351728281] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr41, pr197, pr1351728281]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr14102207757738301344667 : Nat.Prime 14102207757738301344667 := by
  apply sieve_pratt 14102207757738301344667 2 [2, 3, 19, 101, 8369, 996617, 146844953] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr101, pr8369, pr996617, pr146844953]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr125123236840173674393761 : Nat.Prime 125123236840173674393761 := by
  apply sieve_pratt 125123236840173674393761 19 [2, 2, 2, 2, 2, 3, 5, 7, 17, 421, 26209, 353641, 561377] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr421, pr26209, pr353641, pr561377]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr148222903052887857582961 : Nat.Prime 148222903052887857582961 := by
  apply sieve_pratt 148222903052887857582961 19 [2, 2, 2, 2, 3, 5, 11, 13, 17, 43, 137, 2693, 16013775593] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr13, pr17, pr43, pr137, pr2693, pr16013775593]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr269407148612898067081777 : Nat.Prime 269407148612898067081777 := by
  apply sieve_pratt 269407148612898067081777 5 [2, 2, 2, 2, 3, 3, 41, 109397, 417116484997127] (by decide) (by decide)
  · simp [pr2, pr3, pr41, pr109397, pr417116484997127]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr310244476401636693981217 : Nat.Prime 310244476401636693981217 := by
  apply sieve_pratt 310244476401636693981217 7 [2, 2, 2, 2, 2, 3, 65246471, 49530851957501] (by decide) (by decide)
  · simp [pr2, pr3, pr65246471, pr49530851957501]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr590440230397776959593681 : Nat.Prime 590440230397776959593681 := by
  apply sieve_pratt 590440230397776959593681 11 [2, 2, 2, 2, 3, 5, 7, 17, 73, 233, 2237, 3209, 169318049] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr73, pr233, pr2237, pr3209, pr169318049]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1095403448591351982886081 : Nat.Prime 1095403448591351982886081 := by
  apply sieve_pratt 1095403448591351982886081 7 [2, 2, 2, 2, 2, 2, 3, 5, 17, 19, 23, 29, 102673, 121661, 424001] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr19, pr23, pr29, pr102673, pr121661, pr424001]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4257696543602770772646001 : Nat.Prime 4257696543602770772646001 := by
  apply sieve_pratt 4257696543602770772646001 23 [2, 2, 2, 2, 3, 5, 5, 5, 17, 109, 653, 6833, 85826901353] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr109, pr653, pr6833, pr85826901353]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr6919702714312346410535393 : Nat.Prime 6919702714312346410535393 := by
  apply sieve_pratt 6919702714312346410535393 3 [2, 2, 2, 2, 2, 17093, 39839, 317548990919453] (by decide) (by decide)
  · simp [pr2, pr17093, pr39839, pr317548990919453]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr15092859525078825081684721 : Nat.Prime 15092859525078825081684721 := by
  apply sieve_pratt 15092859525078825081684721 13 [2, 2, 2, 2, 3, 3, 5, 17, 41, 383, 7753, 1171981, 8642057] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr41, pr383, pr7753, pr1171981, pr8642057]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply sieve_pratt 15939757728663263586608161 26 [2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr29, pr137, pr10313, pr234850742033]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr19195413282574356616602991 : Nat.Prime 19195413282574356616602991 := by
  apply sieve_pratt 19195413282574356616602991 11 [2, 3, 5, 11, 1495511, 38895012499476173] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr1495511, pr38895012499476173]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply sieve_pratt 31879515457326527173216321 26 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 29, 29, 137, 10313, 234850742033] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr29, pr137, pr10313, pr234850742033]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr34714989264498225976453201 : Nat.Prime 34714989264498225976453201 := by
  apply sieve_pratt 34714989264498225976453201 13 [2, 2, 2, 2, 3, 5, 5, 17, 29, 97, 157, 283, 317, 18257, 2352569] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr29, pr97, pr157, pr283, pr317, pr18257, pr2352569]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr44428591706743748841164449 : Nat.Prime 44428591706743748841164449 := by
  apply sieve_pratt 44428591706743748841164449 11 [2, 2, 2, 2, 2, 3, 23, 449, 305821, 146537856010789] (by decide) (by decide)
  · simp [pr2, pr3, pr23, pr449, pr305821, pr146537856010789]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr44588753651715539427437281 : Nat.Prime 44588753651715539427437281 := by
  apply sieve_pratt 44588753651715539427437281 7 [2, 2, 2, 2, 2, 3, 5, 17, 73, 313, 877, 307301, 887369321] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr73, pr313, pr877, pr307301, pr887369321]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr49712937585586541809314241 : Nat.Prime 49712937585586541809314241 := by
  apply sieve_pratt 49712937585586541809314241 22 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 37, 41, 109, 127, 2897, 7152978793] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr37, pr41, pr109, pr127, pr2897, pr7152978793]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr75086230851720457458598081 : Nat.Prime 75086230851720457458598081 := by
  apply sieve_pratt 75086230851720457458598081 29 [2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 13, 17, 73, 23977, 1873513, 3270457] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr13, pr17, pr73, pr23977, pr1873513, pr3270457]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr157790771387783474187901681 : Nat.Prime 157790771387783474187901681 := by
  apply sieve_pratt 157790771387783474187901681 46 [2, 2, 2, 2, 3, 3, 3, 5, 13, 17, 19, 41, 79, 24793, 216641645201] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr19, pr41, pr79, pr24793, pr216641645201]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr177208342683739494697085521 : Nat.Prime 177208342683739494697085521 := by
  apply sieve_pratt 177208342683739494697085521 13 [2, 2, 2, 2, 3, 5, 17, 347, 521, 673, 433889, 822740921] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr347, pr521, pr673, pr433889, pr822740921]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr8770812361268937485689088641 : Nat.Prime 8770812361268937485689088641 := by
  apply sieve_pratt 8770812361268937485689088641 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 97, 76847399, 29182224184409] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr97, pr76847399, pr29182224184409]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr16281063281990496662087206279 : Nat.Prime 16281063281990496662087206279 := by
  apply sieve_pratt 16281063281990496662087206279 6 [2, 3, 71, 1153, 69134453, 479456628278267] (by decide) (by decide)
  · simp [pr2, pr3, pr71, pr1153, pr69134453, pr479456628278267]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr32834086926651290589971711041 : Nat.Prime 32834086926651290589971711041 := by
  apply sieve_pratt 32834086926651290589971711041 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 66089, 19167292299961627333] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr66089, pr19167292299961627333]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr325188939908904785521061417281 : Nat.Prime 325188939908904785521061417281 := by
  apply sieve_pratt 325188939908904785521061417281 14 [2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 17, 37, 41, 113, 25057, 8377153, 14199121] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr37, pr41, pr113, pr25057, pr8377153, pr14199121]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1115626429540403686653293785289 : Nat.Prime 1115626429540403686653293785289 := by
  apply sieve_pratt 1115626429540403686653293785289 3 [2, 2, 2, 7, 257, 1741, 505216891, 88129440075169] (by decide) (by decide)
  · simp [pr2, pr7, pr257, pr1741, pr505216891, pr88129440075169]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr51353484468353978295026894083201 : Nat.Prime 51353484468353978295026894083201 := by
  apply sieve_pratt 51353484468353978295026894083201 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 66821, 24915827323, 356999733061] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr66821, pr24915827323, pr356999733061]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr176683138169948279204908638797761 : Nat.Prime 176683138169948279204908638797761 := by
  apply sieve_pratt 176683138169948279204908638797761 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 19, 1277, 3121, 81523681, 250527187073] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr19, pr1277, pr3121, pr81523681, pr250527187073]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr353366276339896558409817277595521 : Nat.Prime 353366276339896558409817277595521 := by
  apply sieve_pratt 353366276339896558409817277595521 23 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 19, 1277, 3121, 81523681, 250527187073] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr19, pr1277, pr3121, pr81523681, pr250527187073]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr4043571881790322556171751491105761 : Nat.Prime 4043571881790322556171751491105761 := by
  apply sieve_pratt 4043571881790322556171751491105761 33 [2, 2, 2, 2, 2, 3, 3, 5, 577249, 10363069, 188295599, 2492934841] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr577249, pr10363069, pr188295599, pr2492934841]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr68134087338311652398492776425866401 : Nat.Prime 68134087338311652398492776425866401 := by
  apply sieve_pratt 68134087338311652398492776425866401 11 [2, 2, 2, 2, 2, 3, 5, 5, 13, 17, 29, 79, 113, 1297, 2688377, 142307322503233] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr29, pr79, pr113, pr1297, pr2688377, pr142307322503233]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr98008070674470409639024158314365153 : Nat.Prime 98008070674470409639024158314365153 := by
  apply sieve_pratt 98008070674470409639024158314365153 5 [2, 2, 2, 2, 2, 3, 19, 25285473737401, 2125034137993661623] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr25285473737401, pr2125034137993661623]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr117134081343165144676475927692633267 : Nat.Prime 117134081343165144676475927692633267 := by
  apply sieve_pratt 117134081343165144676475927692633267 5 [2, 3, 3, 19, 307, 1115626429540403686653293785289] (by decide) (by decide)
  · simp [pr2, pr3, pr19, pr307, pr1115626429540403686653293785289]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr182992606302133822302202039519035841 : Nat.Prime 182992606302133822302202039519035841 := by
  apply sieve_pratt 182992606302133822302202039519035841 13 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 41, 83, 97, 2789, 43313, 9485321, 4235092033] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr17, pr41, pr83, pr97, pr2789, pr43313, pr9485321, pr4235092033]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr321890125642414371933129862358702881 : Nat.Prime 321890125642414371933129862358702881 := by
  apply sieve_pratt 321890125642414371933129862358702881 7 [2, 2, 2, 2, 2, 3, 5, 17, 29, 41, 43, 73, 769, 164513, 582409, 143446410721] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr29, pr41, pr43, pr73, pr769, pr164513, pr582409, pr143446410721]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3024260707038777360639558573762398401 : Nat.Prime 3024260707038777360639558573762398401 := by
  apply sieve_pratt 3024260707038777360639558573762398401 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 17, 401, 19801, 784119601, 180385374178753] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr17, pr401, pr19801, pr784119601, pr180385374178753]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr18570019804509099151160707543545584683 : Nat.Prime 18570019804509099151160707543545584683 := by
  apply sieve_pratt 18570019804509099151160707543545584683 2 [2, 3, 3, 103, 1061, 406685222923669, 23212871152555187] (by decide) (by decide)
  · simp [pr2, pr3, pr103, pr1061, pr406685222923669, pr23212871152555187]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr56224359044719269444708445292463968161 : Nat.Prime 56224359044719269444708445292463968161 := by
  apply sieve_pratt 56224359044719269444708445292463968161 11 [2, 2, 2, 2, 2, 3, 5, 117134081343165144676475927692633267] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr117134081343165144676475927692633267]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1167587076677288843798275169265879434977 : Nat.Prime 1167587076677288843798275169265879434977 := by
  apply sieve_pratt 1167587076677288843798275169265879434977 11 [2, 2, 2, 2, 2, 3, 3, 113, 35527, 358153, 828371, 3403818014011071179] (by decide) (by decide)
  · simp [pr2, pr3, pr113, pr35527, pr358153, pr828371, pr3403818014011071179]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr142318296672973394555010823533048095232577 : Nat.Prime 142318296672973394555010823533048095232577 := by
  apply sieve_pratt 142318296672973394555010823533048095232577 7 [2, 2, 2, 2, 2, 2, 3, 32119, 1202264507, 19195413282574356616602991] (by decide) (by decide)
  · simp [pr2, pr3, pr32119, pr1202264507, pr19195413282574356616602991]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1045275835844510134327294917899843250270337 : Nat.Prime 1045275835844510134327294917899843250270337 := by
  apply sieve_pratt 1045275835844510134327294917899843250270337 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 173, 41549419, 2127697844221, 3632307390591673] (by decide) (by decide)
  · simp [pr2, pr3, pr7, pr173, pr41549419, pr2127697844221, pr3632307390591673]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr137340670268189743177332632848914035541595201 : Nat.Prime 137340670268189743177332632848914035541595201 := by
  apply sieve_pratt 137340670268189743177332632848914035541595201 7 [2, 2, 2, 2, 2, 2, 3, 5, 5, 13, 17, 23, 61, 173, 1249, 4153, 3319633, 15499417, 1998628480753] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr23, pr61, pr173, pr1249, pr4153, pr3319633, pr15499417, pr1998628480753]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr169820087978821461720620325094410956611411201 : Nat.Prime 169820087978821461720620325094410956611411201 := by
  apply sieve_pratt 169820087978821461720620325094410956611411201 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 17, 19, 101, 113, 7369, 1444801313, 3320045537, 67877332801] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr19, pr101, pr113, pr7369, pr1444801313, pr3320045537, pr67877332801]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr220562984078060416488507466656249330775640641 : Nat.Prime 220562984078060416488507466656249330775640641 := by
  apply sieve_pratt 220562984078060416488507466656249330775640641 13 [2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 103, 953, 5657, 13441, 38069, 27674161, 22321734180833] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr7, pr11, pr17, pr103, pr953, pr5657, pr13441, pr38069, pr27674161, pr22321734180833]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr1884554541675097719635837710065407574841183297 : Nat.Prime 1884554541675097719635837710065407574841183297 := by
  apply sieve_pratt 1884554541675097719635837710065407574841183297 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 19, 281, 18570019804509099151160707543545584683] (by decide) (by decide)
  · simp [pr2, pr3, pr11, pr19, pr281, pr18570019804509099151160707543545584683]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr10983552195457570260986954785955861855365952457121 : Nat.Prime 10983552195457570260986954785955861855365952457121 := by
  apply sieve_pratt 10983552195457570260986954785955861855365952457121 7 [2, 2, 2, 2, 2, 3, 5, 17, 101, 241, 281, 607, 1009, 2081, 7681, 147137, 136620642578120829137] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr17, pr101, pr241, pr281, pr607, pr1009, pr2081, pr7681, pr147137, pr136620642578120829137]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr3764059536281775725352726583190853613559085003075361 : Nat.Prime 3764059536281775725352726583190853613559085003075361 := by
  apply sieve_pratt 3764059536281775725352726583190853613559085003075361 7 [2, 2, 2, 2, 2, 3, 3, 5, 13, 17, 19, 23, 97, 1381, 82657, 109609, 5994449, 42490849, 87555682126817] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr19, pr23, pr97, pr1381, pr82657, pr109609, pr5994449, pr42490849, pr87555682126817]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr27675961108278836246365933814911910609547337515848161 : Nat.Prime 27675961108278836246365933814911910609547337515848161 := by
  apply sieve_pratt 27675961108278836246365933814911910609547337515848161 14 [2, 2, 2, 2, 2, 3, 3, 5, 11, 17, 23, 43, 409, 941, 2081, 65729, 285281, 6919702714312346410535393] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr11, pr17, pr23, pr43, pr409, pr941, pr2081, pr65729, pr285281, pr6919702714312346410535393]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem pr40609718909822860125593921085059883221916065593219681 : Nat.Prime 40609718909822860125593921085059883221916065593219681 := by
  apply sieve_pratt 40609718909822860125593921085059883221916065593219681 11 [2, 2, 2, 2, 2, 3, 5, 13, 13, 17, 281, 673, 1013, 1697, 24169, 30038530241, 124767963752916421361] (by decide) (by decide)
  · simp [pr2, pr3, pr5, pr13, pr17, pr281, pr673, pr1013, pr1697, pr24169, pr30038530241, pr124767963752916421361]
  · decide +kernel



















































































































































































































































































































































































































































































































































































































































theorem dispatch8 (z : ℕ) (hz : z.Prime) (h1 : 11 ≤ z) (h2 : z < 2100) :
  ∀ P : Finset ℕ,
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → q ∣ 1 + z^8 → q ∈ P) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → q ∣ p+1 → q ∈ P) →
      (∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p+1) →
      (∀ p ∈ P, p ≠ 13 ∧ z ≠ 13 → ¬ 7 ∣ p+1) →
      (∀ p ∈ P, ¬ 5 ∣ p+1) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → ¬ q*q ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → ¬ q*q ∣ 1 + z^8) →
      False := by
  interval_cases z <;> first | (exfalso; norm_num at hz; done) | skip
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h407865361 := start 407865361 pr407865361 (by decide) (by decide)
    have h19 := step 19 407865361 pr19 (by decide) h407865361 (by decide)
    exact five 19 h19 (by decide)
  · intro P start step three seven five sq sqseed
    have h18913 := start 18913 pr18913 (by decide) (by decide)
    exact seven 18913 h18913 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h563377 := start 563377 pr563377 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 563377 hq hqz h563377 hqd) three 101 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h5844100138801 := start 5844100138801 pr5844100138801 (by decide) (by decide)
    have h343406989 := step 343406989 5844100138801 pr343406989 (by decide) h5844100138801 (by decide)
    exact five 343406989 h343406989 (by decide)
  · intro P start step three seven five sq sqseed
    have h11905643330881 := start 11905643330881 pr11905643330881 (by decide) (by decide)
    exact seven 11905643330881 h11905643330881 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h31129845205681 := start 31129845205681 pr31129845205681 (by decide) (by decide)
    have h157 := step 157 31129845205681 pr157 (by decide) h31129845205681 (by decide)
    have h79 := step 79 157 pr79 (by decide) h157 (by decide)
    exact five 79 h79 (by decide)
  · intro P start step three seven five sq sqseed
    have h337 := start 337 pr337 (by decide) (by decide)
    exact sq 13 337 pr13 (by decide) h337 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2417 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 16001 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 10433 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 14369 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1095793 := start 1095793 pr1095793 (by decide) (by decide)
    exact seven 1095793 h1095793 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 23873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h433 := start 433 pr433 (by decide) (by decide)
    exact seven 433 h433 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h142307322503233 := start 142307322503233 pr142307322503233 (by decide) (by decide)
    exact seven 142307322503233 h142307322503233 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1009 := start 1009 pr1009 (by decide) (by decide)
    exact five 1009 h1009 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h618577 := start 618577 pr618577 (by decide) (by decide)
    have h309289 := step 309289 618577 pr309289 (by decide) h618577 (by decide)
    exact five 309289 h309289 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h5322960113892133441 := start 5322960113892133441 pr5322960113892133441 (by decide) (by decide)
    have h3515089 := step 3515089 5322960113892133441 pr3515089 (by decide) h5322960113892133441 (by decide)
    exact five 3515089 h3515089 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1553 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1601 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 85889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h113089 := start 113089 pr113089 (by decide) (by decide)
    exact five 113089 h113089 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 340577 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h337 := start 337 pr337 (by decide) (by decide)
    exact sq 13 337 pr13 (by decide) h337 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h72673 := start 72673 pr72673 (by decide) (by decide)
    exact seven 72673 h72673 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 12738353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 15377 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h187344375361201003441 := start 187344375361201003441 pr187344375361201003441 (by decide) (by decide)
    exact seven 187344375361201003441 h187344375361201003441 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3832337 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h391522268549910113761 := start 391522268549910113761 pr391522268549910113761 (by decide) (by decide)
    have h37 := step 37 391522268549910113761 pr37 (by decide) h391522268549910113761 (by decide)
    have h19 := step 19 37 pr19 (by decide) h37 (by decide)
    exact five 19 h19 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h264289 := start 264289 pr264289 (by decide) (by decide)
    exact five 264289 h264289 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h617835950261219632321 := start 617835950261219632321 pr617835950261219632321 (by decide) (by decide)
    have h308917975130609816161 := step 308917975130609816161 617835950261219632321 pr308917975130609816161 (by decide) h617835950261219632321 (by decide)
    have h154458987565304908081 := step 154458987565304908081 308917975130609816161 pr154458987565304908081 (by decide) h308917975130609816161 (by decide)
    exact three_div (fun q hq hqz hqd => step q 154458987565304908081 hq hqz h154458987565304908081 hqd) three 293 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 230251457 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h61729 := start 61729 pr61729 (by decide) (by decide)
    exact five 61729 h61729 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 14657 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5009 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1688970022366499085361 := start 1688970022366499085361 pr1688970022366499085361 (by decide) (by decide)
    have h439404181 := step 439404181 1688970022366499085361 pr439404181 (by decide) h1688970022366499085361 (by decide)
    exact seven 439404181 h439404181 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3617 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4632458802461936442001 := start 4632458802461936442001 pr4632458802461936442001 (by decide) (by decide)
    have h19 := step 19 4632458802461936442001 pr19 (by decide) h4632458802461936442001 (by decide)
    exact five 19 h19 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 159805526897 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h288529 := start 288529 pr288529 (by decide) (by decide)
    exact five 288529 h288529 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h6142943339981990979841 := start 6142943339981990979841 pr6142943339981990979841 (by decide) (by decide)
    have h11131 := step 11131 6142943339981990979841 pr11131 (by decide) h6142943339981990979841 (by decide)
    exact sq 11 11131 pr11 (by decide) h11131 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 13841 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h241 := start 241 pr241 (by decide) (by decide)
    exact sq 11 241 pr11 (by decide) h241 (by decide)
  · intro P start step three seven five sq sqseed
    have h1249 := start 1249 pr1249 (by decide) (by decide)
    exact five 1249 h1249 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h304237489 := start 304237489 pr304237489 (by decide) (by decide)
    exact five 304237489 h304237489 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h241 := start 241 pr241 (by decide) (by decide)
    exact sq 11 241 pr11 (by decide) h241 (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 240257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 7592718929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 32103713 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h337 := start 337 pr337 (by decide) (by decide)
    exact sq 13 337 pr13 (by decide) h337 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 495377 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1777 := start 1777 pr1777 (by decide) (by decide)
    exact seven 1777 h1777 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 258426017 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h5025697 := start 5025697 pr5025697 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 5025697 hq hqz h5025697 hqd) three 41 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h148222903052887857582961 := start 148222903052887857582961 pr148222903052887857582961 (by decide) (by decide)
    exact seven 148222903052887857582961 h148222903052887857582961 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h2142577 := start 2142577 pr2142577 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 2142577 hq hqz h2142577 hqd) three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 16295777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 14177 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 10529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h337 := start 337 pr337 (by decide) (by decide)
    exact sq 13 337 pr13 (by decide) h337 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h590440230397776959593681 := start 590440230397776959593681 pr590440230397776959593681 (by decide) (by decide)
    have h79 := step 79 590440230397776959593681 pr79 (by decide) h590440230397776959593681 (by decide)
    exact five 79 h79 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h753732192488350417 := start 753732192488350417 pr753732192488350417 (by decide) (by decide)
    exact seven 753732192488350417 h753732192488350417 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h41809 := start 41809 pr41809 (by decide) (by decide)
    exact five 41809 h41809 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4507537 := start 4507537 pr4507537 (by decide) (by decide)
    exact seven 4507537 h4507537 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 37303841 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h243553 := start 243553 pr243553 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 243553 hq hqz h243553 hqd) three 47 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 236993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1095403448591351982886081 := start 1095403448591351982886081 pr1095403448591351982886081 (by decide) (by decide)
    have h3889 := step 3889 1095403448591351982886081 pr3889 (by decide) h1095403448591351982886081 (by decide)
    exact five 3889 h3889 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 18295290017 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3169 := start 3169 pr3169 (by decide) (by decide)
    exact five 3169 h3169 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h305521 := start 305521 pr305521 (by decide) (by decide)
    exact seven 305521 h305521 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h297457729 := start 297457729 pr297457729 (by decide) (by decide)
    exact five 297457729 h297457729 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 138059635409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 4225841 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h378937494759885889 := start 378937494759885889 pr378937494759885889 (by decide) (by decide)
    exact five 378937494759885889 h378937494759885889 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4257696543602770772646001 := start 4257696543602770772646001 pr4257696543602770772646001 (by decide) (by decide)
    exact seven 4257696543602770772646001 h4257696543602770772646001 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h611380753 := start 611380753 pr611380753 (by decide) (by decide)
    have h305690377 := step 305690377 611380753 pr305690377 (by decide) h611380753 (by decide)
    exact seven 305690377 h305690377 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1638724289 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1249 := start 1249 pr1249 (by decide) (by decide)
    exact five 1249 h1249 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 8849 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h767351521 := start 767351521 pr767351521 (by decide) (by decide)
    exact seven 767351521 h767351521 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h13873 := start 13873 pr13873 (by decide) (by decide)
    exact seven 13873 h13873 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 401 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h769 := start 769 pr769 (by decide) (by decide)
    exact seven 769 h769 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 607697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 29526449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h15092859525078825081684721 := start 15092859525078825081684721 pr15092859525078825081684721 (by decide) (by decide)
    exact seven 15092859525078825081684721 h15092859525078825081684721 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 9041 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h433 := start 433 pr433 (by decide) (by decide)
    exact seven 433 h433 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 97154822801 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 977 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 65393 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3137 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 78593 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 97 pr97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h34714989264498225976453201 := start 34714989264498225976453201 pr34714989264498225976453201 (by decide) (by decide)
    exact seven 34714989264498225976453201 h34714989264498225976453201 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 39064015937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1303073 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5994449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h44588753651715539427437281 := start 44588753651715539427437281 pr44588753651715539427437281 (by decide) (by decide)
    have h199 := step 199 44588753651715539427437281 pr199 (by decide) h44588753651715539427437281 (by decide)
    exact five 199 h199 (by decide)
  · intro P start step three seven five sq sqseed
    have h13729 := start 13729 pr13729 (by decide) (by decide)
    exact five 13729 h13729 (by decide)
  · intro P start step three seven five sq sqseed
    have h49712937585586541809314241 := start 49712937585586541809314241 pr49712937585586541809314241 (by decide) (by decide)
    have h94219 := step 94219 49712937585586541809314241 pr94219 (by decide) h49712937585586541809314241 (by decide)
    exact seven 94219 h94219 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 375233 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h269407148612898067081777 := start 269407148612898067081777 pr269407148612898067081777 (by decide) (by decide)
    exact sq 13 269407148612898067081777 pr13 (by decide) h269407148612898067081777 (by decide)
  · intro P start step three seven five sq sqseed
    have h3452552017 := start 3452552017 pr3452552017 (by decide) (by decide)
    have h1726276009 := step 1726276009 3452552017 pr1726276009 (by decide) h3452552017 (by decide)
    exact five 1726276009 h1726276009 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1861745233 := start 1861745233 pr1861745233 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 1861745233 hq hqz h1861745233 hqd) three 269 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h75086230851720457458598081 := start 75086230851720457458598081 pr75086230851720457458598081 (by decide) (by decide)
    exact seven 75086230851720457458598081 h75086230851720457458598081 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h144241 := start 144241 pr144241 (by decide) (by decide)
    exact seven 144241 h144241 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 4817 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3855409 := start 3855409 pr3855409 (by decide) (by decide)
    exact five 3855409 h3855409 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h262198292243137 := start 262198292243137 pr262198292243137 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 262198292243137 hq hqz h262198292243137 hqd) three 21383 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h433 := start 433 pr433 (by decide) (by decide)
    exact seven 433 h433 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h241 := start 241 pr241 (by decide) (by decide)
    exact sq 11 241 pr11 (by decide) h241 (by decide)
  · intro P start step three seven five sq sqseed
    have h157790771387783474187901681 := start 157790771387783474187901681 pr157790771387783474187901681 (by decide) (by decide)
    exact seven 157790771387783474187901681 h157790771387783474187901681 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 17 pr17 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h177208342683739494697085521 := start 177208342683739494697085521 pr177208342683739494697085521 (by decide) (by decide)
    have h14102207757738301344667 := step 14102207757738301344667 177208342683739494697085521 pr14102207757738301344667 (by decide) h177208342683739494697085521 (by decide)
    exact seven 14102207757738301344667 h14102207757738301344667 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 365656673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3397217582386568060833 := start 3397217582386568060833 pr3397217582386568060833 (by decide) (by decide)
    exact seven 3397217582386568060833 h3397217582386568060833 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 113 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dispatch16 (z : ℕ) (hz : z.Prime) (h1 : 11 ≤ z) (h2 : z < 2100) :
  ∀ P : Finset ℕ,
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → q ∣ 1 + z^16 → q ∈ P) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → q ∣ p+1 → q ∈ P) →
      (∀ p ∈ P, p ≠ 5 → ¬ 3 ∣ p+1) →
      (∀ p ∈ P, p ≠ 13 ∧ z ≠ 13 → ¬ 7 ∣ p+1) →
      (∀ p ∈ P, ¬ 5 ∣ p+1) →
      (∀ q p : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → p ∈ P → ¬ q*q ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 ∧ q ≠ z → ¬ q*q ∣ 1 + z^16) →
      False := by
  interval_cases z <;> first | (exfalso; norm_num at hz; done) | skip
  · intro P start step three seven five sq sqseed
    exact three_div start three 51329 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2657 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h193 := start 193 pr193 (by decide) (by decide)
    have h97 := step 97 193 pr97 (by decide) h193 (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h125123236840173674393761 := start 125123236840173674393761 pr125123236840173674393761 (by decide) (by decide)
    have h95617 := step 95617 125123236840173674393761 pr95617 (by decide) h125123236840173674393761 (by decide)
    have h47809 := step 47809 95617 pr47809 (by decide) h95617 (by decide)
    exact seven 47809 h47809 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h5566657 := start 5566657 pr5566657 (by decide) (by decide)
    have h19 := step 19 5566657 pr19 (by decide) h5566657 (by decide)
    exact five 19 h19 (by decide)
  · intro P start step three seven five sq sqseed
    have h31879515457326527173216321 := start 31879515457326527173216321 pr31879515457326527173216321 (by decide) (by decide)
    have h15939757728663263586608161 := step 15939757728663263586608161 31879515457326527173216321 pr15939757728663263586608161 (by decide) h31879515457326527173216321 (by decide)
    have h17729415768919 := step 17729415768919 15939757728663263586608161 pr17729415768919 (by decide) h15939757728663263586608161 (by decide)
    exact five 17729415768919 h17729415768919 (by decide)
  · intro P start step three seven five sq sqseed
    have h769 := start 769 pr769 (by decide) (by decide)
    exact seven 769 h769 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5441 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 136593761 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h13483201 := start 13483201 pr13483201 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 13483201 hq hqz h13483201 hqd) three 29 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 190404353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h325188939908904785521061417281 := start 325188939908904785521061417281 pr325188939908904785521061417281 (by decide) (by decide)
    exact seven 325188939908904785521061417281 h325188939908904785521061417281 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1021793 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 80486459297 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 20922017 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h7681 := start 7681 pr7681 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 7681 hq hqz h7681 hqd) three 23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h118369 := start 118369 pr118369 (by decide) (by decide)
    exact seven 118369 h118369 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h673 := start 673 pr673 (by decide) (by decide)
    have h337 := step 337 673 pr337 (by decide) h673 (by decide)
    exact sq 13 337 pr13 (by decide) h337 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1601 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h353366276339896558409817277595521 := start 353366276339896558409817277595521 pr353366276339896558409817277595521 (by decide) (by decide)
    have h176683138169948279204908638797761 := step 176683138169948279204908638797761 353366276339896558409817277595521 pr176683138169948279204908638797761 (by decide) h353366276339896558409817277595521 (by decide)
    exact three_div (fun q hq hqz hqd => step q 176683138169948279204908638797761 hq hqz h176683138169948279204908638797761 hqd) three 2207 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h68134087338311652398492776425866401 := start 68134087338311652398492776425866401 pr68134087338311652398492776425866401 (by decide) (by decide)
    exact seven 68134087338311652398492776425866401 h68134087338311652398492776425866401 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    have h182992606302133822302202039519035841 := start 182992606302133822302202039519035841 pr182992606302133822302202039519035841 (by decide) (by decide)
    have h16281063281990496662087206279 := step 16281063281990496662087206279 182992606302133822302202039519035841 pr16281063281990496662087206279 (by decide) h182992606302133822302202039519035841 (by decide)
    exact five 16281063281990496662087206279 h16281063281990496662087206279 (by decide)
  · intro P start step three seven five sq sqseed
    have h321890125642414371933129862358702881 := start 321890125642414371933129862358702881 pr321890125642414371933129862358702881 (by decide) (by decide)
    have h104173 := step 104173 321890125642414371933129862358702881 pr104173 (by decide) h321890125642414371933129862358702881 (by decide)
    exact seven 104173 h104173 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h193 := start 193 pr193 (by decide) (by decide)
    have h97 := step 97 193 pr97 (by decide) h193 (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 6113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h25537 := start 25537 pr25537 (by decide) (by decide)
    exact sq 113 25537 pr113 (by decide) h25537 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3329 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3024260707038777360639558573762398401 := start 3024260707038777360639558573762398401 pr3024260707038777360639558573762398401 (by decide) (by decide)
    exact seven 3024260707038777360639558573762398401 h3024260707038777360639558573762398401 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h423562127828641 := start 423562127828641 pr423562127828641 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 423562127828641 hq hqz h423562127828641 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h53569 := start 53569 pr53569 (by decide) (by decide)
    exact five 53569 h53569 (by decide)
  · intro P start step three seven five sq sqseed
    have h3169 := start 3169 pr3169 (by decide) (by decide)
    exact five 3169 h3169 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h769 := start 769 pr769 (by decide) (by decide)
    exact seven 769 h769 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 4673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3457 := start 3457 pr3457 (by decide) (by decide)
    exact seven 3457 h3457 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 111736413709754849 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 585857 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 36833 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h81409 := start 81409 pr81409 (by decide) (by decide)
    exact seven 81409 h81409 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 30977821093313 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1709429569 := start 1709429569 pr1709429569 (by decide) (by decide)
    exact five 1709429569 h1709429569 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 371873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 193312961 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h18913 := start 18913 pr18913 (by decide) (by decide)
    exact seven 18913 h18913 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h408501522241 := start 408501522241 pr408501522241 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 408501522241 hq hqz h408501522241 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4129 := start 4129 pr4129 (by decide) (by decide)
    exact seven 4129 h4129 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1083446885554116929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h411361 := start 411361 pr411361 (by decide) (by decide)
    exact seven 411361 h411361 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h56596504371295886017 := start 56596504371295886017 pr56596504371295886017 (by decide) (by decide)
    exact seven 56596504371295886017 h56596504371295886017 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5153 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3169 := start 3169 pr3169 (by decide) (by decide)
    exact five 3169 h3169 (by decide)
  · intro P start step three seven five sq sqseed
    have h5192353 := start 5192353 pr5192353 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 5192353 hq hqz h5192353 hqd) three 59 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h627838273 := start 627838273 pr627838273 (by decide) (by decide)
    exact seven 627838273 h627838273 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 7125761 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 6301697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h297545172289 := start 297545172289 pr297545172289 (by decide) (by decide)
    exact five 297545172289 h297545172289 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 56897201427233 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h307201 := start 307201 pr307201 (by decide) (by decide)
    exact seven 307201 h307201 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1533437457473 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1141723489 := start 1141723489 pr1141723489 (by decide) (by decide)
    exact five 1141723489 h1141723489 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 22721 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 310475489 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h769 := start 769 pr769 (by decide) (by decide)
    exact seven 769 h769 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 10529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h137340670268189743177332632848914035541595201 := start 137340670268189743177332632848914035541595201 pr137340670268189743177332632848914035541595201 (by decide) (by decide)
    exact seven 137340670268189743177332632848914035541595201 h137340670268189743177332632848914035541595201 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h169820087978821461720620325094410956611411201 := start 169820087978821461720620325094410956611411201 pr169820087978821461720620325094410956611411201 (by decide) (by decide)
    have h643 := step 643 169820087978821461720620325094410956611411201 pr643 (by decide) h169820087978821461720620325094410956611411201 (by decide)
    exact seven 643 h643 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 240382049 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h220562984078060416488507466656249330775640641 := start 220562984078060416488507466656249330775640641 pr220562984078060416488507466656249330775640641 (by decide) (by decide)
    exact sq 31 220562984078060416488507466656249330775640641 pr31 (by decide) h220562984078060416488507466656249330775640641 (by decide)
  · intro P start step three seven five sq sqseed
    have h55825839073 := start 55825839073 pr55825839073 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 55825839073 hq hqz h55825839073 hqd) three 2333 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h23315203713889 := start 23315203713889 pr23315203713889 (by decide) (by decide)
    exact five 23315203713889 h23315203713889 (by decide)
  · intro P start step three seven five sq sqseed
    have h4043571881790322556171751491105761 := start 4043571881790322556171751491105761 pr4043571881790322556171751491105761 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 4043571881790322556171751491105761 hq hqz h4043571881790322556171751491105761 hqd) three 2267 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 165857 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 378512609 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 56417 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 58049 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h88501729 := start 88501729 pr88501729 (by decide) (by decide)
    exact five 88501729 h88501729 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 8971453889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h286260692257 := start 286260692257 pr286260692257 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 286260692257 hq hqz h286260692257 hqd) three 2663 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 32993 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 15802442706594785921 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h2736104004752161 := start 2736104004752161 pr2736104004752161 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 2736104004752161 hq hqz h2736104004752161 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1789253232577 := start 1789253232577 pr1789253232577 (by decide) (by decide)
    exact seven 1789253232577 h1789253232577 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1167587076677288843798275169265879434977 := start 1167587076677288843798275169265879434977 pr1167587076677288843798275169265879434977 (by decide) (by decide)
    exact seven 1167587076677288843798275169265879434977 h1167587076677288843798275169265879434977 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4056769 := start 4056769 pr4056769 (by decide) (by decide)
    exact five 4056769 h4056769 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3329 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h142318296672973394555010823533048095232577 := start 142318296672973394555010823533048095232577 pr142318296672973394555010823533048095232577 (by decide) (by decide)
    exact seven 142318296672973394555010823533048095232577 h142318296672973394555010823533048095232577 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h7457057188513 := start 7457057188513 pr7457057188513 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 7457057188513 hq hqz h7457057188513 hqd) three 179 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 18401 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h41890299939361 := start 41890299939361 pr41890299939361 (by decide) (by decide)
    exact seven 41890299939361 h41890299939361 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 73121 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 527489 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h51353484468353978295026894083201 := start 51353484468353978295026894083201 pr51353484468353978295026894083201 (by decide) (by decide)
    exact seven 51353484468353978295026894083201 h51353484468353978295026894083201 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 6097313 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 614177 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 10529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1292767882369 := start 1292767882369 pr1292767882369 (by decide) (by decide)
    exact five 1292767882369 h1292767882369 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 25121 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2777441 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h803214949635937 := start 803214949635937 pr803214949635937 (by decide) (by decide)
    exact seven 803214949635937 h803214949635937 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3653482197400467642209 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 12161 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h310244476401636693981217 := start 310244476401636693981217 pr310244476401636693981217 (by decide) (by decide)
    exact seven 310244476401636693981217 h310244476401636693981217 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 14657 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5441 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 36929 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 15910619201 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3361 := start 3361 pr3361 (by decide) (by decide)
    exact sq 41 3361 pr41 (by decide) h3361 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 20129 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2602779004252577 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1303421777703592289 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 177953 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2081 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3655444202623937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2994113 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 215701488257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 4673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 786913196417 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 4289 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1249 := start 1249 pr1249 (by decide) (by decide)
    exact five 1249 h1249 (by decide)
  · intro P start step three seven five sq sqseed
    have h280129 := start 280129 pr280129 (by decide) (by decide)
    exact five 280129 h280129 (by decide)
  · intro P start step three seven five sq sqseed
    have h63770766049 := start 63770766049 pr63770766049 (by decide) (by decide)
    exact five 63770766049 h63770766049 (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2081 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h98008070674470409639024158314365153 := start 98008070674470409639024158314365153 pr98008070674470409639024158314365153 (by decide) (by decide)
    exact seven 98008070674470409639024158314365153 h98008070674470409639024158314365153 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h10983552195457570260986954785955861855365952457121 := start 10983552195457570260986954785955861855365952457121 pr10983552195457570260986954785955861855365952457121 (by decide) (by decide)
    have h79 := step 79 10983552195457570260986954785955861855365952457121 pr79 (by decide) h10983552195457570260986954785955861855365952457121 (by decide)
    exact five 79 h79 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1045275835844510134327294917899843250270337 := start 1045275835844510134327294917899843250270337 pr1045275835844510134327294917899843250270337 (by decide) (by decide)
    exact sq 89 1045275835844510134327294917899843250270337 pr89 (by decide) h1045275835844510134327294917899843250270337 (by decide)
  · intro P start step three seven five sq sqseed
    have h256085953 := start 256085953 pr256085953 (by decide) (by decide)
    have h853 := step 853 256085953 pr853 (by decide) h256085953 (by decide)
    exact seven 853 h853 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 337734688130619396257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h56224359044719269444708445292463968161 := start 56224359044719269444708445292463968161 pr56224359044719269444708445292463968161 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 56224359044719269444708445292463968161 hq hqz h56224359044719269444708445292463968161 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 19154081 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 207817026647174251535873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 37215809 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 133956379409057 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h11739987604453404097 := start 11739987604453404097 pr11739987604453404097 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 11739987604453404097 hq hqz h11739987604453404097 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h90696577 := start 90696577 pr90696577 (by decide) (by decide)
    exact seven 90696577 h90696577 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 9791777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 18401 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h44428591706743748841164449 := start 44428591706743748841164449 pr44428591706743748841164449 (by decide) (by decide)
    exact seven 44428591706743748841164449 h44428591706743748841164449 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h8770812361268937485689088641 := start 8770812361268937485689088641 pr8770812361268937485689088641 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 8770812361268937485689088641 hq hqz h8770812361268937485689088641 hqd) three 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 25409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1409 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h88609 := start 88609 pr88609 (by decide) (by decide)
    exact five 88609 h88609 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 192833 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h158209 := start 158209 pr158209 (by decide) (by decide)
    exact five 158209 h158209 (by decide)
  · intro P start step three seven five sq sqseed
    have h1153 := start 1153 pr1153 (by decide) (by decide)
    have h577 := step 577 1153 pr577 (by decide) h1153 (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 11777 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1884554541675097719635837710065407574841183297 := start 1884554541675097719635837710065407574841183297 pr1884554541675097719635837710065407574841183297 (by decide) (by decide)
    exact seven 1884554541675097719635837710065407574841183297 h1884554541675097719635837710065407574841183297 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h22273 := start 22273 pr22273 (by decide) (by decide)
    exact seven 22273 h22273 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1697 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 298058138424872129 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2273 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 273569 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 57382225467233 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h8834689 := start 8834689 pr8834689 (by decide) (by decide)
    exact five 8834689 h8834689 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1084377828646447073 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 21983884673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h32834086926651290589971711041 := start 32834086926651290589971711041 pr32834086926651290589971711041 (by decide) (by decide)
    exact seven 32834086926651290589971711041 h32834086926651290589971711041 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 587426404529807393 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3329 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3617 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 1217 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h15649 := start 15649 pr15649 (by decide) (by decide)
    exact five 15649 h15649 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 11681 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2244618169426678915361 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h10648513 := start 10648513 pr10648513 (by decide) (by decide)
    have h5324257 := step 5324257 10648513 pr5324257 (by decide) h10648513 (by decide)
    have h2662129 := step 2662129 5324257 pr2662129 (by decide) h5324257 (by decide)
    exact five 2662129 h2662129 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 6523639444334014529 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h14003094817 := start 14003094817 pr14003094817 (by decide) (by decide)
    exact three_div (fun q hq hqz hqd => step q 14003094817 hq hqz h14003094817 hqd) three 41 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 449 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 13099841 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3481187233 := start 3481187233 pr3481187233 (by decide) (by decide)
    exact seven 3481187233 h3481187233 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h193 := start 193 pr193 (by decide) (by decide)
    have h97 := step 97 193 pr97 (by decide) h193 (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 11910497 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5554433 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3764059536281775725352726583190853613559085003075361 := start 3764059536281775725352726583190853613559085003075361 pr3764059536281775725352726583190853613559085003075361 (by decide) (by decide)
    exact seven 3764059536281775725352726583190853613559085003075361 h3764059536281775725352726583190853613559085003075361 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 817889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 353 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 16001 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 40961 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2081 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h769 := start 769 pr769 (by decide) (by decide)
    exact seven 769 h769 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 3475883681 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 7542685889 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h4801 := start 4801 pr4801 (by decide) (by decide)
    exact seven 4801 h4801 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 95873 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact sqseed 97 pr97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 2273 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 39041 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h45481683073 := start 45481683073 pr45481683073 (by decide) (by decide)
    exact sq 17 45481683073 pr17 (by decide) h45481683073 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 40577 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 583937 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h44449 := start 44449 pr44449 (by decide) (by decide)
    exact seven 44449 h44449 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 44585571617 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h27675961108278836246365933814911910609547337515848161 := start 27675961108278836246365933814911910609547337515848161 pr27675961108278836246365933814911910609547337515848161 (by decide) (by decide)
    have h937 := step 937 27675961108278836246365933814911910609547337515848161 pr937 (by decide) h27675961108278836246365933814911910609547337515848161 (by decide)
    exact seven 937 h937 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h3457 := start 3457 pr3457 (by decide) (by decide)
    exact seven 3457 h3457 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h15649 := start 15649 pr15649 (by decide) (by decide)
    exact five 15649 h15649 (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 16001 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 25547404818729293097473 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h40609718909822860125593921085059883221916065593219681 := start 40609718909822860125593921085059883221916065593219681 pr40609718909822860125593921085059883221916065593219681 (by decide) (by decide)
    exact seven 40609718909822860125593921085059883221916065593219681 h40609718909822860125593921085059883221916065593219681 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 90977 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 100769 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 902753 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 5542095809 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h1361676769 := start 1361676769 pr1361676769 (by decide) (by decide)
    exact five 1361676769 h1361676769 (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    exact three_div start three 36853030570720289 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h97 := start 97 pr97 (by decide) (by decide)
    exact seven 97 h97 (by decide) (by decide)
  · intro P start step three seven five sq sqseed
    have h577 := start 577 pr577 (by decide) (by decide)
    exact sq 17 577 pr17 (by decide) h577 (by decide)

/-- The slice: for t = 3 and t = 4 the hypotheses of the step are contradictory. -/
theorem slice {n z t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz11 : 11 ≤ z) (hz2100 : z < 2100) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : 13 ∣ n)
    (hu : Odd u) (het : n.factorization z = 2^t*u) (ht : t = 3 ∨ t = 4) : False := by
  have h8 := sieve_chain (k := 8) hn hz hz11 hs ha h5 h7 h13 (dispatch8 z hz hz11 hz2100)
  have h16 := sieve_chain (k := 16) hn hz hz11 hs ha h5 h7 h13 (dispatch16 z hz hz11 hz2100)
  obtain ⟨j, rfl⟩ := hu
  rcases ht with rfl | rfl <;> norm_num at het h8 h16 <;> omega

end OMAc_R2H1R2H2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2_H2_R1

/-- Residual case u = 1: the repeated exponent is a pure power of two, with 5 <= t. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t q r : ℕ, 5 ≤ t → n.factorization z = 2^t →
    q.Prime → r.Prime → q < r →
    3*2^(t+1) ∣ q-1 → 3*2^(t+1) ∣ r-1 →
    q*r ∣ (1+z^(2^t))/2 →
    n.factorization q = 1 → n.factorization r = 1 → padicValNat 2 n ≤ A

/-- Residual case u >= 3: the repeated exponent has a nontrivial odd part, with 5 <= t. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ t u q r : ℕ, 5 ≤ t → Odd u → 3 ≤ u → n.factorization z = 2^t*u →
    q.Prime → r.Prime → q < r →
    3*2^(t+1) ∣ q-1 → 3*2^(t+1) ∣ r-1 →
    q*r ∣ (1+z^(n.factorization z))/2 →
    n.factorization q = 1 → n.factorization r = 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz hz11 hz2100 hs ha h20 h28 h3 h5 h7 h13 t u q r ht hts hu het hq hr hlt hq1 hr1
    hqr hfq hfr
  by_cases h4 : t ≤ 4
  · exact (OMAc_R2H1R2H2.slice hn hz hz11 hz2100 hs ha h5 h7 h13 hu het (by omega)).elim
  · have ht5 : 5 ≤ t := by omega
    by_cases hu1 : u = 1
    · subst hu1
      rw [mul_one] at het
      rw [het] at hqr
      exact (hA n hn z hz hz11 hz2100 hs ha h20 h28 h3 h5 h7 h13 t q r ht5 het hq hr hlt hq1 hr1
        hqr hfq hfr).trans (le_max_left A B)
    · have hu3 : 3 ≤ u := by
        obtain ⟨j, rfl⟩ := hu
        omega
      exact (hB n hn z hz hz11 hz2100 hs ha h20 h28 h3 h5 h7 h13 t u q r ht5 hu hu3 het hq hr hlt
        hq1 hr1 hqr hfq hfr).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R2_H2_R1
