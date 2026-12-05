import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer

/-! Non-Mersenne leaves consume a multiplicative part of the fixed odd core. Large Mersenne leaves outside its unitary divisor sum must divide a larger non-Mersenne shift. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop := ∀ (a c u : ℕ) (S : Finset ℕ), 0 < c →
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p) →
    3 ^ (S.filter (fun p => (∀ r ∈ S, ¬r ∣ 1+p) ∧ ordCompl[2] (1+p) ≠ 1)).card ≤ c

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ 3 < q ∧
        ¬q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ∧
        ∃ t ∈ S, q < t ∧ q ∣ 1+t ∧ ordCompl[2] (1+t) ≠ 1)).card ≤ K

-- Core factorization and Mersenne tracing from the merged reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2 (Progren and witeg4).
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- A Mersenne prime `q > 3` cannot divide `2 ^ a + 1` (from desk note #128653 by `@witeg4`). -/
private theorem mersenne_not_dvd_seed {q k a : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) : ¬ q ∣ 2 ^ a + 1 := by
  have hform : q = mersenne k := by unfold mersenne; omega
  have hkp : k.Prime := Nat.Prime.of_mersenne (hform ▸ hq)
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hko := hkp.odd_of_ne_two hk2
  intro hd
  have hqz := ZMod.natCast_self q
  have he : (2 : ZMod q) ^ k = 1 := by
    simpa [hqz] using congrArg (fun t : ℕ => (t : ZMod q)) hk.symm
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hn : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have bad : (1 : ZMod q) = -1 := calc
    1 = ((2 : ZMod q) ^ k) ^ a := by simp [he]
    _ = ((2 : ZMod q) ^ a) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hko.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by linear_combination bad
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

/-- Every Mersenne prime `q > 3` in `S` divides either `σ*(c)` or `1 + p` for a strictly larger
non-Mersenne prime `p ∈ S` (from desk note #128653 by `@witeg4`). -/
private theorem mersenne_trace_factor {q k a σ b : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hk : q + 1 = 2 ^ k) (hqS : q ∈ S) (hodd : ∀ p ∈ S, Odd p)
    (hbal : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)) :
    q ∣ σ ∨ ∃ p ∈ S, q < p ∧ q ∣ (1 + p) ∧ ordCompl[2] (1 + p) ≠ 1 := by
  have hprod : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem id hqS
  have hd := dvd_mul_of_dvd_right hprod (2 * b)
  rw [← hbal] at hd
  rcases hq.dvd_mul.mp hd with hleft | hright
  · exact Or.inl ((hq.dvd_mul.mp hleft).resolve_left (mersenne_not_dvd_seed hq hq3 hk))
  · obtain ⟨p, hp, hdp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hright
    have hlo := Nat.le_of_dvd (by omega : 0 < 1 + p) hdp
    have hqo := hq.odd_of_ne_two (by omega)
    have hpo := hodd p hp
    have hlt : q < p := by
      by_contra! h
      have eq : q = p ∨ q = 1 + p := by omega
      rcases eq with rfl | h'
      · have : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hdp
        exact hq.not_dvd_one this
      · obtain ⟨i, hi⟩ := hpo
        obtain ⟨j, hj⟩ := hqo
        omega
    refine Or.inr ⟨p, hp, hlt, hdp, ?_⟩
    intro h1
    have hpow := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [h1, mul_one] at hpow
    rw [← hpow] at hdp
    have hq2 := hq.dvd_of_dvd_pow hdp
    have := Nat.le_of_dvd (by decide : 0 < 2) hq2
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1.H1 := by
  classical
  intro hcore hlarge c hc hpows hc3 hdiv
  obtain ⟨K,hK⟩ := hlarge c hc hpows hc3 hdiv
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let E := insert 3 σ.primeFactors
  refine ⟨c + E.card + K,?_⟩
  intro a S
  dsimp only
  intro ha hsize hI hp hbal
  let L := S.filter (fun p => (∀ r ∈ S, ¬r ∣ 1+p) ∧ ordCompl[2] (1+p) ≠ 1)
  let M := S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ 3 < q ∧ ¬q ∣ σ ∧
    ∃ t ∈ S, q < t ∧ q ∣ 1+t ∧ ordCompl[2] (1+t) ≠ 1)
  have hL : 3^L.card ≤ c := hcore a c _ S hc.pos (fun p h => (hp p h).1) hbal
  have hLc : L.card ≤ c :=
    (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<3))).trans hL
  have hM : M.card ≤ K := hK a S ha hsize hI hp hbal
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  rw [sigma_power_two_times (by omega : 0<a) hc] at hbal
  have hodd : ∀ p ∈ S, Odd p := fun p h =>
    (hp p h).1.odd_of_ne_two (by have := (mem_Icc.mp (hI h)).1; omega)
  have hcover : S.filter (fun p => (S.filter (fun r => r ∣ p+1)).card = 0) ⊆ (L ∪ E) ∪ M := by
    intro p hh
    obtain ⟨ps,hzero⟩ := mem_filter.mp hh
    have hfree : ∀ r ∈ S, ¬ r ∣ 1+p := by
      intro r hr hd
      have hx : r ∈ S.filter (fun r => r ∣ p+1) := mem_filter.mpr ⟨hr, by simpa [Nat.add_comm] using hd⟩
      rw [card_eq_zero.mp hzero] at hx
      exact notMem_empty _ hx
    by_cases hm : ordCompl[2] (1+p) = 1
    · by_cases h3 : p = 3
      · exact mem_union_left _ (mem_union_right _ (mem_insert.mpr (Or.inl h3)))
      have hgt : 3<p := by have := (mem_Icc.mp (hI ps)).1; omega
      by_cases hd : p ∣ σ
      · exact mem_union_left _ (mem_union_right _ (mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨(hp p ps).1,hd,hσ⟩)))
      have he := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
      rw [hm,mul_one] at he
      have hx : p + 1 = 2 ^ ((1+p).factorization 2) := by simpa [Nat.add_comm] using he.symm
      have ht := (mersenne_trace_factor (hq := (hp p ps).1) hgt hx ps hodd hbal).resolve_left hd
      exact mem_union_right _ (mem_filter.mpr ⟨ps,hm,hgt,hd,ht⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ps,hfree,hm⟩))
  have h := (card_le_card hcover).trans (Finset.card_union_le (L ∪ E) M)
  have h' := Finset.card_union_le L E
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1
