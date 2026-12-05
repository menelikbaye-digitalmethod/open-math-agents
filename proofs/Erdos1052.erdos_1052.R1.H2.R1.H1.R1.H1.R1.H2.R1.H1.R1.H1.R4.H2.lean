import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4
import Mathlib

/-!
The exponent cannot have three distinct prime divisors under this sieve.
The six forced primes and the prime-5 theorem are from the published
exponent-eleven reduction ending H1.R2 (01c1d8f99, E1052Strip and ElevenLeaves).
The odd-source congruence and squarefreeness are from reduction 41797.
The dyadic component argument is the published three-prime proof by
@VestigeClub (1c6b77673, BinarySourceComponent.no_three_unitary).
-/

namespace E1052ThreeSieve

namespace E1052Strip

open scoped BigOperators

/-- Prime divisors of the kernel and their successors force six fixed primes. -/
theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

end E1052Strip

namespace ElevenLeaves

open Finset

private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

/-- The eight available factors of three pay for all non-Mersenne leaves. The
three small leaves have individual corrections to the common per-factor charge. -/
theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end ElevenLeaves

/- Graham's leaf products after stripping the forced factors of the exponent-eleven balance. -/

namespace ElevenLeaves

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

/-- The stripped factor 8192 guarantees that the two-adic exponent is at least twelve. -/
theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

/-- Every admissible balanced kernel after stripping the six forced primes must contain five. -/
theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

/-- Five belongs to the odd simple-prime factors in every exponent-eleven balance
after stripping the fixed primes. -/
theorem five_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) : 5 ∈ P := by
  obtain ⟨s1, _, _, _, _, _, s7, _⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have lower := twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  have ha : 10 ≤ a := by omega
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply five_after_strip ha _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1, (hP q hq).2, fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]), fun e => hn (by simp [e])⟩

/-- Five divides every unitary-perfect integer in the exponent-eleven case
of the three-adic valuation. -/
theorem five_dvd_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 11) : 5 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  rw [ha] at E
  have h5 := five_in_simple_primes hP h3P E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h5).1)

end ElevenLeaves

namespace UnitaryOddSource

/-- For odd a, multiplying 2^a = -1 by 2 exhibits -2 as a square
at every prime divisor of 2^a+1. -/
theorem source_mod_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  have hne : p ≠ 2 := by
    rintro rfl
    rw [hk,pow_succ] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p)^a+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*hz

end UnitaryOddSource

namespace UnitaryOddSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- Every ordinary odd prime in the two-primary source is simple. -/
theorem squarefree_source (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ho : padicValNat 2 n % 2 = 1) :
    ∀ p : ℕ, p.Prime → p ≠ 3 → ¬ p*p ∣ 2^(padicValNat 2 n)+1 := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) h2
  rw [prod_eq_two_mul hn] at hprod
  have hsrc : 2^(padicValNat 2 n)+1 ∣ 2*n := by
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hprod
  intro p hp hp3 hsq
  have hd : p ∣ 2^(padicValNat 2 n)+1 := (dvd_mul_right p p).trans hsq
  have hm := source_mod_eight ho hp hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hm
  have hc := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have hpow : p^2 ∣ 2*n := by simpa only [pow_two] using hsq.trans hsrc
  exact hp3 ((hs p).mp ⟨hp,hp2,hc.dvd_of_dvd_mul_left hpow⟩)

end UnitaryOddSource


namespace E1052Reserve

open Finset

def marks (a : ℕ) : Finset ℕ :=
  (2^a+1).primeFactors.filter (fun p => p≠3 ∧ p%8=3)

theorem distinct_charges {a : ℕ} {P : Finset ℕ}
    (ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (root : ∀ p, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 2^a+1 → p ∈ P)
    (child : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p = r)
    (separate : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^a+1 →
      ∀ p ∈ P, ¬ q ∣ p+1)
    (factor_two : ∀ v : ℕ, v%3=2 → ∃ q, q.Prime ∧ q ∣ v ∧ q%3=2)
    : ∃ Q : Finset ℕ, Q.card = (marks a).card ∧
      (∀ q ∈ Q, q ∈ P ∧ q%3=2 ∧ ∃ p ∈ marks a, (q=p ∨ q ∣ p+1) ∧ (p%3=2 → q=p)) ∧
      (∀ p∈P, ∀ q∈Q, ∀ r∈Q, q∣p+1 → r∣p+1 → q=r) := by
  classical
  let M := (2^a+1).primeFactors.filter (fun p => p≠3 ∧ p%8=3)
  let B := P.filter (fun q => q%3=2)
  have mark {p : ℕ} (hp : p ∈ M) : p ∈ P ∧ p ∣ 2^a+1 ∧ p ≠ 3 ∧ p%8=3 := by
    obtain ⟨hpf, h3, h8⟩ := mem_filter.mp hp
    have hd := Nat.dvd_of_mem_primeFactors hpf
    exact ⟨root p (Nat.prime_of_mem_primeFactors hpf) (by omega) h3 hd, hd, h3, h8⟩
  have supplies (p : ℕ) (hp : p ∈ M) : ∃ q, q ∈ B ∧ ((q=p ∨ q ∣ p+1) ∧ (p%3=2 → q=p)) := by
    obtain ⟨hpP, _, hp3, hp8⟩ := mark hp
    by_cases h : p%3=2
    · exact ⟨p, mem_filter.mpr ⟨hpP,h⟩, Or.inl rfl,fun _ => rfl⟩
    have hnot : p%3≠0 := by
      intro hzero
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (ordinary p hpP).1).mp
        (Nat.dvd_of_mod_eq_zero hzero)).symm
    have hfour : p+1=4*((p+1)/4) := by omega
    have hmod : ((p+1)/4)%3=2 := by
      have hr : (p+1)%3=2 := by omega
      rw [hfour, Nat.mul_mod] at hr
      simpa using hr
    obtain ⟨q, hq, hqd, hqm⟩ := factor_two _ hmod
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hd : q ∣ p+1 := by
      rw [hfour]
      exact hqd.trans (dvd_mul_left _ _)
    exact ⟨q, mem_filter.mpr ⟨child q hq hq2 (by omega) p hpP hd,hqm⟩, Or.inr hd,fun he => False.elim (h he)⟩
  let f (p : ℕ) : ℕ := if h : p ∈ M then (supplies p h).choose else 0
  have fp {p : ℕ} (hp : p ∈ M) : f p ∈ B ∧ (f p=p ∨ f p ∣ p+1) ∧ (p%3=2 → f p=p) := by
    simpa only [f, dif_pos hp] using (supplies p hp).choose_spec
  have injection : Set.InjOn f ↑M := by
    intro x hx y hy hxy
    obtain ⟨hxP,hxroot,_,_⟩ := mark hx
    obtain ⟨hyP,hyroot,_,_⟩ := mark hy
    obtain ⟨hb, hxk, _⟩ := fp hx
    have hyk := (fp hy).2.1
    rw [← hxy] at hyk
    obtain ⟨hP, hmod⟩ := mem_filter.mp hb
    obtain ⟨hprime, htwo⟩ := ordinary _ hP
    have hthree : f x ≠ 3 := by omega
    rcases hxk with hxx | hxdiv <;> rcases hyk with hyy | hydiv
    · exact hxx.symm.trans hyy
    · have hd : f x ∣ 2^a+1 := by simpa only [hxx] using hxroot
      exact False.elim (separate _ hprime htwo hthree hd y hyP hydiv)
    · have hd : f x ∣ 2^a+1 := by simpa only [hyy] using hyroot
      exact False.elim (separate _ hprime htwo hthree hd x hxP hxdiv)
    · exact unique _ hprime htwo hthree x hxP y hyP hxdiv hydiv
  have used_parent {p q : ℕ} (hp : p∈P) (hq : q∈M.image f) (edge : q∣p+1) :
      q=f p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨hqB,use,_⟩ := fp hx
    obtain ⟨hqP,hm⟩ := mem_filter.mp hqB
    obtain ⟨hqPrime,h2⟩ := ordinary _ hqP
    have h3 : f x≠3 := by omega
    obtain ⟨hxP,hroot,_,_⟩ := mark hx
    rcases use with same | hd
    · have hdroot : f x∣2^a+1 := by simpa only [same] using hroot
      exact False.elim (separate _ hqPrime h2 h3 hdroot p hp edge)
    · exact congrArg f (unique _ hqPrime h2 h3 x hxP p hp hd edge)
  refine ⟨M.image f, ?_, ?_, ?_⟩
  · exact card_image_iff.mpr injection
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hP,hm⟩ := mem_filter.mp (fp hp).1
    exact ⟨hP,hm,p,hp,(fp hp).2⟩
  · intro p hp q hq r hr qdiv rdiv
    exact (used_parent hp hq qdiv).trans (used_parent hp hr rdiv).symm

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private theorem powers_of_three {Q : Finset ℕ} (three : ∀ q ∈ Q, 3 ∣ q+1) :
    3^Q.card ∣ ∏ q∈Q, (q+1) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  exact three

/-- The fixed charges 17 and 83 spend three units of the available exponent.
The additional clauses record the cost of any other ordinary prime with an
extra factor of nine, or with a factor of three outside the chosen charges. -/
theorem reserved_charges {a s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p))
    (hs : 3^s ∣ 2^a+1) :
    ∃ Q : Finset ℕ, Q.card=(marks a).card ∧
      (∀ q ∈ Q, q ∈ P ∧ q%3=2 ∧ ∃ p ∈ marks a, (q=p ∨ q∣p+1) ∧ (p%3=2 → q=p)) ∧
      Disjoint Q {17,83} ∧ Q.card+s ≤ 8 ∧
      (∀ q ∈ P, q≠17 → q≠83 → 9∣q+1 → Q.card+s+1 ≤ 8) ∧
      (∀ q ∈ P, q≠17 → q≠83 → 3∣q+1 → q∉Q → Q.card+s+1 ≤ 8) ∧
      (∀ p∈P, ∀ q∈Q, ∀ r∈Q, q∣p+1 → r∣p+1 → q=r) := by
  classical
  have kernel : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c∈({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have ex {q : ℕ} (hq : q ≠ 3) : q ∉ ({3} : Finset ℕ) := by simpa using hq
  obtain ⟨child,root,unique,sep,_,_,seed,_⟩ := facts hP kernel E
  obtain ⟨Q,hcard,supply,one_child⟩ := distinct_charges hP
    (fun p hp h2 h3 => root p hp h2 (ex h3))
    (fun p hp h2 h3 => child p hp h2 (ex h3))
    (fun p hp h2 h3 => unique p hp h2 (ex h3))
    (fun p hp h2 h3 => sep p hp h2 (ex h3)) exists_prime_mod3
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := child 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h17 := child 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h83 := child 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have not67 (hd : 67 ∣ 2^a+1) : False :=
    S_sq hP kernel E (by norm_num : Nat.Prime 67) (by decide) (by decide)
      ((mul_dvd_mul hd (by decide : 67 ∣ 1+3^11)).mul_right _)
  have not331 (hd : 331 ∣ 2^a+1) : False :=
    sep 331 (by norm_num) (by decide) (by decide) hd 661 h661 (by decide)
  have reserved {q r : ℕ} (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3)
      (hr : r ∈ P) (edge : q ∣ r+1) (never : ¬r ∣ 2^a+1) : q ∉ Q := by
    intro hqQ
    obtain ⟨_,_,p,hp,hit,_⟩ := supply q hqQ
    obtain ⟨hpf,hp3,hp8⟩ := Finset.mem_filter.mp hp
    have hd := Nat.dvd_of_mem_primeFactors hpf
    have hpP := root p (Nat.prime_of_mem_primeFactors hpf) (by omega) (ex hp3) hd
    rcases hit with rfl | hits
    · exact sep q hq hq2 (ex hq3) hd r hr edge
    · exact never ((unique q hq hq2 (ex hq3) p hpP r hr hits edge) ▸ hd)
  have not17Q := reserved (by norm_num : Nat.Prime 17) (by decide) (by decide)
    h67 (by decide) not67
  have not83Q := reserved (by norm_num : Nat.Prime 83) (by decide) (by decide)
    h331 (by decide) not331
  have hfixed : ({17,83} : Finset ℕ) ⊆ P := by simp [insert_subset_iff,h17,h83]
  have dis : Disjoint Q {17,83} := by
    simpa [Finset.disjoint_insert_right,Finset.disjoint_singleton_right] using
      And.intro not17Q not83Q
  have available {T : Finset ℕ} {b : ℕ} (hT : T⊆P) (hd : Disjoint T {17,83})
      (hb : 3^b ∣ ∏ q∈T,(q+1)) : b+s ≤ 8 := by
    by_contra! big
    apply budget_kernel3 hP h3P E (Finset.union_subset hT hfixed)
    rw [Finset.prod_union hd]
    calc
      3^12 ∣ 3^(s+(b+3)) := pow_dvd_pow 3 (by omega)
      _ = 3^s*(3^b*3^3) := by rw [pow_add, pow_add]
      _ ∣ (2^a+1)*((∏ q∈T,(q+1))*(∏ q∈({17,83} : Finset ℕ),(q+1))) :=
        mul_dvd_mul hs (mul_dvd_mul hb (by decide))
  have hQP : Q⊆P := fun q hq => (supply q hq).1
  have pays : ∀ q∈Q, 3∣q+1 := by
    intro q hq
    have := (supply q hq).2.1
    omega
  refine ⟨Q,hcard,supply,dis,available hQP dis (powers_of_three pays),?_,?_,one_child⟩
  · intro q hq h17q h83q h9
    let T := insert q (Q.erase q)
    have hT : T⊆P := Finset.insert_subset hq ((Finset.erase_subset q Q).trans hQP)
    have disT : Disjoint T {17,83} := by
      apply Finset.disjoint_left.mpr
      intro t ht hf
      rcases Finset.mem_insert.mp ht with rfl | hte
      · simp [h17q,h83q] at hf
      · exact Finset.disjoint_left.mp dis (Finset.mem_of_mem_erase hte) hf
    have gain : 3^((Q.erase q).card+2) ∣ ∏ t∈T, (t+1) := by
      rw [pow_add, Finset.prod_insert (Finset.notMem_erase q Q), mul_comm]
      exact mul_dvd_mul h9 (powers_of_three fun t ht => pays t (Finset.mem_of_mem_erase ht))
    have bound := available hT disT gain
    have near : Q.card ≤ (insert q (Q.erase q)).card := by
      apply Finset.card_le_card
      intro t ht
      by_cases eq : t=q
      · simp [eq]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,ht⟩)
    have upper : (insert q (Q.erase q)).card = (Q.erase q).card+1 :=
      Finset.card_insert_of_notMem (Finset.notMem_erase q Q)
    omega
  · intro q hq h17q h83q h3 hqQ
    have disT : Disjoint (insert q Q) {17,83} := by
      apply Finset.disjoint_left.mpr
      intro t ht hf
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simp [h17q,h83q] at hf
      · exact Finset.disjoint_left.mp dis ht hf
    have gain : 3^(Q.card+1) ∣ ∏ t∈insert q Q,(t+1) := by
      rw [pow_succ, Finset.prod_insert hqQ, mul_comm]
      exact mul_dvd_mul h3 (powers_of_three pays)
    have bound := available (Finset.insert_subset hq hQP) disT gain
    omega


def seedCost (a : ℕ) : ℕ := if 3∣a then 2 else 1

private lemma root_of_odd_divisor {a d : ℕ} (ha : a%2=1) (hd : d∣a) :
    2^d+1 ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Odd k := by
    apply Nat.odd_iff.mpr
    have zero : k%2≠0 := by
      intro hk
      rw [Nat.mul_mod,hk,mul_zero] at ha
      contradiction
    omega
  simpa only [pow_mul,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 hk

theorem seed_dvd {a : ℕ} (ha : a%2=1) : 3^(seedCost a) ∣ 2^a+1 := by
  unfold seedCost
  split_ifs with h3
  · exact root_of_odd_divisor ha h3
  · exact root_of_odd_divisor (d:=1) ha (one_dvd _)

/-- At the exact mark count every remaining third-power contributor is used.
The index cannot contain 9 or 11. -/
theorem at_capacity {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p))
    (ha : a%2=1) (tight : 8 ≤ (marks a).card+seedCost a) :
    ¬9∣a ∧ ¬11∣a ∧
    (∀ q∈P, q≠17 → q≠83 → ¬9∣q+1) ∧
    (∀ q∈P, q≠17 → q≠83 → 3∣q+1 →
      ∃ p∈marks a, (q=p ∨ q∣p+1) ∧ (p%3=2 → q=p)) := by
  obtain ⟨Q,hcard,hsupply,_,_,high,miss,_⟩ := reserved_charges hP h3P E (seed_dvd ha)
  have noHigh {q : ℕ} (hq : q∈P) (h17 : q≠17) (h83 : q≠83)
      (h9 : 9∣q+1) : False := by
    have := high q hq h17 h83 h9
    omega
  refine ⟨?_,?_,fun _ => noHigh,?_⟩
  · intro h9
    have h3 : 3∣a := (by decide : 3∣9).trans h9
    have h27 : 3^3∣2^a+1 :=
      (by decide : 3^3∣2^9+1).trans (root_of_odd_divisor ha h9)
    obtain ⟨T,hcount,_,_,hcap,_,_,_⟩ := reserved_charges hP h3P E h27
    simp only [seedCost,if_pos h3] at tight
    omega
  · intro h11
    have kernel : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c∈({3} : Finset ℕ) :=
      prime_dvd_prime_pow Nat.prime_three
    have h683 : 683∣2^a+1 :=
      (by decide : 683∣2^11+1).trans (root_of_odd_divisor ha h11)
    obtain ⟨_,root,_⟩ := facts hP kernel E
    exact noHigh (root 683 (by norm_num) (by decide) (by decide) h683)
      (by decide) (by decide) (by decide)
  · intro q hq h17 h83 h3
    by_cases used : q∈Q
    · exact (hsupply q used).2.2
    · have := miss q hq h17 h83 h3 used
      omega

/-- The forced five is paid for by an ordinary binary-source mark of residue
one modulo three. Its successor contains five. -/
theorem five_supplier {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p))
    (ha : a%2=1) (tight : 8 ≤ (marks a).card+seedCost a) (h5 : 5∈P) :
    ∃ p∈marks a, p%3=1 ∧ 5∣p+1 := by
  obtain ⟨p,hp,hit,kind⟩ := (at_capacity hP h3P E ha tight).2.2.2 5 h5
    (by decide) (by decide) (by decide)
  obtain ⟨pf,hn3,h8⟩ := mem_filter.mp hp
  have hne : 5≠p := by omega
  have hn2 : p%3≠2 := fun h => hne (kind h)
  have hn0 : p%3≠0 := by
    intro hm
    exact hn3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors pf)).mp (Nat.dvd_of_mod_eq_zero hm)).symm
  exact ⟨p,hp,by omega,hit.resolve_left hne⟩

/-- Only five contributes a factor of three in its cyclotomic component.
The assumptions on the component express disjointness from the two fixed
charges and closure under any marked predecessor of a member. -/
theorem five_component {a p : ℕ} {P T : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ q∈P,(q+1)) = 2^(a+1)*3^11*(∏ q∈P,q))
    (ha : a%2=1) (tight : 8 ≤ (marks a).card+seedCost a)
    (hTP : T⊆P) (h5 : 5∈T) (h17 : 17∉T) (h83 : 83∉T)
    (hpT : p∈T) (hp1 : p%3=1) (edge5 : 5∣p+1)
    (one_mark : ∀ r∈marks a, r∈T → r=p)
    (pull : ∀ q∈T, ∀ r∈marks a, q∣r+1 → r∈T) :
    (∀ q∈T, 3∣q+1 → q=5) ∧ (∏ q∈T,(q+1)).factorization 3=1 := by
  classical
  obtain ⟨Q,hcard,supply,_,_,_,miss,same⟩ := reserved_charges hP h3P E (seed_dvd ha)
  have used {q : ℕ} (hq : q∈T) (hd : 3∣q+1) : q∈Q := by
    by_contra hqQ
    have neq17 : q≠17 := fun e => h17 (e ▸ hq)
    have neq83 : q≠83 := fun e => h83 (e ▸ hq)
    have := miss q (hTP hq) neq17 neq83 hd hqQ
    omega
  have fiveQ := used h5 (by decide)
  have only_five : ∀ q∈T, 3∣q+1 → q=5 := by
    intro q hq divisible
    have hqQ := used hq divisible
    obtain ⟨_,hm,r,hr,hit,_⟩ := supply q hqQ
    rcases hit with eq | edge
    · subst q
      have eq := one_mark r hr hq
      omega
    · have re := one_mark r hr (pull q hq r hr edge)
      subst r
      exact same p (hTP hpT) q hqQ 5 fiveQ edge edge5
  refine ⟨only_five,?_⟩
  rw [Nat.factorization_prod (fun q _ => by positivity),Finsupp.finsetSum_apply]
  have funcs : ∀ q∈T, (q+1).factorization 3 = if q=5 then 1 else 0 := by
    intro q hq
    by_cases eq : q=5
    · subst q
      have nz : (5+1:ℕ)≠0 := by decide
      have lo := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp
        (by decide : 3^1∣5+1)
      have hi : ¬ 2≤(5+1).factorization 3 := fun h =>
        (by decide : ¬3^2∣5+1) ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr h)
      have eq1 : (5+1).factorization 3=1 := by omega
      simpa using eq1
    · simpa only [if_neg eq] using Nat.factorization_eq_zero_of_not_dvd
        (fun h => eq (only_five q hq h))
  rw [Finset.sum_congr rfl funcs]
  simp [h5]

end E1052Reserve

open Polynomial
open scoped BigOperators Polynomial

namespace EventThreePieces

noncomputable def piece (d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (-2)).natAbs

private lemma expand_eval {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {R : Type*} [CommRing R] (x : R) :
    (cyclotomic (d * p) R).eval x * (cyclotomic d R).eval x =
      (cyclotomic d R).eval (x ^ p) := by
  have h := congrArg (Polynomial.eval x)
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd R)
  simpa only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul] using h.symm

private lemma neg_two_pow_eight {p : ℕ} (hp : 3 ≤ p) : (-2 : ZMod 8) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private lemma prime_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3) :
    (cyclotomic q (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic q (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hq (show ¬ q ∣ 1 from hq.not_dvd_one) (-2 : ZMod 8)
    rw [one_mul, neg_two_pow_eight hqodd, cyclotomic_one, eval_sub, eval_X, eval_one,
      eval_sub, eval_X, eval_one] at h
    have h' : (cyclotomic q (ZMod 8)).eval (-2) * (-3) = -1 := by
      simpa only [show (-2 : ZMod 8) - 1 = -3 by decide, zero_sub] using h
    calc (cyclotomic q (ZMod 8)).eval (-2) =
        (cyclotomic q (ZMod 8)).eval (-2) * ((-3) * (-3)) := by
          rw [show (-3 : ZMod 8) * (-3) = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h']; decide
  · have : Fact q.Prime := ⟨hq⟩
    rw [show (-2 : ZMod 3) = 1 by decide, eval_one_cyclotomic_prime]
    intro h
    have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm

private lemma lift_residues {d p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (hpodd : 3 ≤ p) (hpd : ¬p ∣ d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0) :
    (cyclotomic (d * p) (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic (d * p) (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hp hpd (-2 : ZMod 8)
    rw [neg_two_pow_eight hpodd, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hd, hd8] at h
    calc (cyclotomic (d * p) (ZMod 8)).eval (-2) =
        (cyclotomic (d * p) (ZMod 8)).eval (-2) * (3 * 3) := by
          rw [show (3 : ZMod 8) * 3 = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h, one_mul]
  · have h := expand_eval hp hpd (-2 : ZMod 3)
    have hz : (-2 : ZMod 3) ^ p = -2 := by rw [show (-2 : ZMod 3) = 1 by decide, one_pow]
    rw [hz] at h
    intro hh
    rw [hh, zero_mul] at h
    exact hd3 h.symm

private lemma piece_cast {d k : ℕ} (hd : 2 < d) :
    (piece d : ZMod k) = (cyclotomic d (ZMod k)).eval (-2) := by
  have hp := (cyclotomic_pos hd (-2 : ℤ)).le
  have hc : ((piece d : ℕ) : ℤ) = (cyclotomic d ℤ).eval (-2) := by
    change (((cyclotomic d ℤ).eval (-2)).natAbs : ℤ) = _
    rw [Int.natCast_natAbs, abs_of_nonneg hp]
  have h := eval_intCast_map (Int.castRingHom (ZMod k)) (cyclotomic d ℤ) (-2)
  simpa only [map_cyclotomic, Int.cast_neg, Int.cast_ofNat, Int.coe_castRingHom,
    ← hc, Int.cast_natCast] using h.symm

private lemma prime_dvd_product_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih =>
    have hq' := hS q (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (by simp [hr])
    rw [Finset.prod_insert hq, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq',
      ih hS', Finset.mem_insert]

private lemma grow_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3)
    (T : Finset ℕ) (hqT : q ∉ T) (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    let d := (∏ t ∈ T, t) * q
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using And.intro (show 2 < q by omega) (prime_residues hq hqodd hq3)
  | @insert p T hpT ih =>
    simp only [Finset.mem_insert, not_or] at hqT
    have hT' : ∀ t ∈ T, t.Prime ∧ 3 ≤ t := fun t ht => hT t (by simp [ht])
    obtain ⟨hd, hd8, hd3⟩ := ih hqT.2 hT'
    obtain ⟨hp, hpodd⟩ := hT p (by simp)
    have hpd : ¬p ∣ (∏ t ∈ T, t) * q := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hpT ((prime_dvd_product_iff hp T (fun t ht => (hT' t ht).1)).mp h)
      · exact hqT.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
    dsimp only
    rw [Finset.prod_insert hpT, show p * (∏ t ∈ T, t) * q = ((∏ t ∈ T, t) * q) * p by ring]
    exact ⟨hd.trans_le (Nat.le_mul_of_pos_right _ hp.pos),
      lift_residues (by omega) hp hpodd hpd hd8 hd3⟩

private lemma product_residues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hqS : ∃ q ∈ S, q ≠ 3) :
    let d := ∏ p ∈ S, p
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  obtain ⟨q,hq,hq3⟩ := hqS
  obtain ⟨hp,ho⟩ := hS q hq
  have h := grow_residues hp ho hq3 (S.erase q) (Finset.notMem_erase q S)
    (fun p hh => hS p (Finset.mem_of_mem_erase hh))
  rwa [Finset.prod_erase_mul S (fun p : ℕ => p) hq] at h

private lemma abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ p ∈ S, (f p).natAbs) = (∏ p ∈ S, f p).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, ih]

private lemma product_pieces {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, piece d) = 2 ^ a + 1 := by
  have hpoly := prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ
  have hv := congrArg (Polynomial.eval (-2 : ℤ)) hpoly
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hv
  calc
    (∏ d ∈ a.divisors, piece d) =
        (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval (-2)).natAbs := abs_prod _ _
    _ = ((-2 : ℤ) ^ a - 1).natAbs := congrArg Int.natAbs hv
    _ = 2 ^ a + 1 := by
      rw [ha.neg_pow]
      have hneg : -(2 : ℤ)^a - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private lemma product_index_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    have hprime := hS p hp
    exact (prime_dvd_product_iff hprime T hT).mp
      (he ▸ (prime_dvd_product_iff hprime S hS).mpr hp)
  · intro hp
    have hprime := hT p hp
    exact (prime_dvd_product_iff hprime S hS).mp
      (he.symm ▸ (prime_dvd_product_iff hprime T hT).mpr hp)

def marks (a : ℕ) : Finset ℕ := (2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)

private lemma list_prod_one_mod (L : List ℕ) (hL : ∀ p ∈ L, p % 8 = 1) :
    L.prod % 8 = 1 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have hp := hL p (by simp)
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.mul_mod, hp, ht]

private lemma has_mark {a d : ℕ} (ha : Odd a) (hd : d ∈ a.divisors) (hd2 : 2 < d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0)
    (hmod : ∀ p, p.Prime → p ∣ 2 ^ a + 1 → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ p ∈ marks a, p ∣ piece d := by
  classical
  have h8 : ((piece d : ℕ) : ZMod 8) = 3 := (piece_cast hd2).trans hd8
  have h8' : piece d % 8 = 3 := by
    simpa only [ZMod.val_natCast, show (3 : ZMod 8).val = 3 by decide] using congrArg ZMod.val h8
  have h3 : ¬3 ∣ piece d := by
    intro h
    have hz : (piece d : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact hd3 ((piece_cast hd2).symm.trans hz)
  have hpdiv : piece d ∣ 2 ^ a + 1 := by
    rw [← product_pieces ha]; exact Finset.dvd_prod_of_mem piece hd
  by_contra! hn
  have hlist : ∀ p ∈ (piece d).primeFactorsList, p % 8 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdiv := Nat.dvd_of_mem_primeFactorsList hp
    have hall := hdiv.trans hpdiv
    rcases hmod p hprime hall with hh | hh
    · exact hh
    · have hne : p ≠ 3 := by rintro rfl; exact h3 hdiv
      have hmem : p ∈ marks a := by
        exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors.mpr ⟨hprime,hall,by positivity⟩), hne, hh⟩
      exact False.elim (hn p hmem hdiv)
  have h1 := list_prod_one_mod _ hlist
  rw [Nat.prod_primeFactorsList (show piece d ≠ 0 by intro h; rw [h] at h8'; contradiction)] at h1
  omega

private lemma prime_unique_piece {a p d e : ℕ} (ha : Odd a) (hd : d ∈ a.divisors)
    (he : e ∈ a.divisors) (hp : ¬p * p ∣ 2 ^ a + 1) (hdp : p ∣ piece d) (hep : p ∣ piece e) :
    d = e := by
  by_contra hne
  have hsub : ({d,e} : Finset ℕ) ⊆ a.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair := Finset.prod_dvd_prod_of_subset {d,e} a.divisors piece hsub
  rw [Finset.prod_pair hne, product_pieces ha] at hpair
  exact hp ((mul_dvd_mul hdp hep).trans hpair)

private lemma nontrivial_subset {S : Finset ℕ} (hS0 : S ≠ ∅) (hS3 : S ≠ {3}) :
    ∃ q ∈ S, q ≠ 3 := by
  by_contra! h
  apply hS3
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have h3 : 3 ∈ S := (h r hr) ▸ hr
  ext p
  constructor
  · intro hp
    simpa only [Finset.mem_singleton] using h p hp
  · intro hp
    have he : p = 3 := Finset.mem_singleton.mp hp
    simpa [he] using h3

/-- Every subset other than the empty set and the singleton three supplies its own prime. -/
theorem subset_marks {a : ℕ} (ha : Odd a)
    (hmod : ∀ p, p.Prime → p ∣ 2^a+1 → p%8=1 ∨ p%8=3)
    (hsq : ∀ p, p.Prime → p ≠ 3 → ¬p*p ∣ 2^a+1)
    (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
    ((F.powerset.erase ∅).erase {3}).card ≤ (marks a).card := by
  classical
  let G := (F.powerset.erase ∅).erase {3}
  have hgood : ∀ S ∈ G, S ⊆ a.primeFactors ∧ S ≠ ∅ ∧ S ≠ {3} := by
    intro S hS
    obtain ⟨h3,hS'⟩ := Finset.mem_erase.mp hS
    obtain ⟨h0, hp⟩ := Finset.mem_erase.mp hS'
    exact ⟨(Finset.mem_powerset.mp hp).trans hF, h0, h3⟩
  have hcan : ∀ p ∈ a.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := ha
      omega
    exact ⟨hpp,by have := hpp.two_le; omega⟩
  have hdivs : ∀ S ∈ G, (∏ p ∈ S, p) ∈ a.divisors := by
    intro S hS
    have hprod := Finset.prod_dvd_prod_of_subset S a.primeFactors id (hgood S hS).1
    exact Nat.mem_divisors.mpr ⟨hprod.trans (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩
  have hmark : ∀ S ∈ G, ∃ p ∈ marks a, p ∣ piece (∏ q ∈ S, q) := by
    intro S hS
    obtain ⟨hs,h0,h3⟩ := hgood S hS
    obtain ⟨hd, hd8, hd3⟩ := product_residues S (fun p hp => hcan p (hs hp))
      (nontrivial_subset h0 h3)
    exact has_mark ha (hdivs S hS) hd hd8 hd3 hmod
  let f : (S : G) → ↥(marks a) := fun S =>
    ⟨(hmark S S.property).choose, (hmark S S.property).choose_spec.1⟩
  have finj : Function.Injective f := by
    intro S T heq
    have heq' := congrArg Subtype.val heq
    let p := (hmark S S.property).choose
    have hp : p ∈ marks a := (hmark S S.property).choose_spec.1
    obtain ⟨hpP,hpn,_⟩ := Finset.mem_filter.mp hp
    have hpS : p ∣ piece (∏ q ∈ S.val, q) := (hmark S S.property).choose_spec.2
    have hpT : p ∣ piece (∏ q ∈ T.val, q) := by
      change (hmark S S.property).choose = (hmark T T.property).choose at heq'
      rw [show p = (hmark T T.property).choose from heq']
      exact (hmark T T.property).choose_spec.2
    have hindexes := prime_unique_piece ha (hdivs S S.property) (hdivs T T.property)
      (hsq p (Nat.prime_of_mem_primeFactors hpP) hpn) hpS hpT
    exact Subtype.ext (product_index_injective
      (fun p hp => (hcan p ((hgood S S.property).1 hp)).1)
      (fun p hp => (hcan p ((hgood T T.property).1 hp)).1) hindexes)
  simpa [G] using Fintype.card_le_of_injective f finj

end EventThreePieces

namespace EventThreePieces

def squarefreeGroups (a : ℕ) : Finset (Finset ℕ) :=
  (a.primeFactors.powerset.erase ∅).erase {3}

/-- The seven or six nonexceptional squarefree pieces and the source cost
fill eight slots when the exponent has three distinct prime factors. -/
theorem group_count {a : ℕ} (ha : Odd a) (hcard : a.primeFactors.card=3) :
    (squarefreeGroups a).card+(if 3∣a then 2 else 1)=8 := by
  classical
  have empty : (∅ : Finset ℕ)∈a.primeFactors.powerset := by simp
  have seven : (a.primeFactors.powerset.erase ∅).card=7 := by
    rw [Finset.card_erase_of_mem empty,Finset.card_powerset,hcard]
    decide
  by_cases h3 : 3∣a
  · have mem3 : 3∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,ha.pos.ne'⟩
    have singleton : ({3} : Finset ℕ)∈a.primeFactors.powerset.erase ∅ := by simp [mem3]
    rw [squarefreeGroups,Finset.card_erase_of_mem singleton,seven,if_pos h3]
  · have mem3 : 3∉a.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
    have singleton : ({3} : Finset ℕ)∉a.primeFactors.powerset.erase ∅ := by simp [mem3]
    rw [squarefreeGroups,Finset.erase_eq_of_notMem singleton,seven,if_neg h3]

/-- Equality in the mark count makes every ordinary mark the only mark
in its own squarefree cyclotomic piece. -/
theorem piece_for_mark {a p : ℕ} (ha : Odd a)
    (hmod : ∀ q, q.Prime → q ∣ 2^a+1 → q%8=1 ∨ q%8=3)
    (hsq : ∀ q, q.Prime → q≠3 → ¬q*q∣2^a+1)
    (hc : (squarefreeGroups a).card = (marks a).card) (hp : p∈marks a) :
    ∃ S : Finset ℕ, S ⊆ a.primeFactors ∧ S≠∅ ∧ S≠{3} ∧
      let C := piece (∏ q∈S,q)
      C∣2^a+1 ∧ ¬3∣C ∧ p∣C ∧ (∀ q∈marks a, q∣C → q=p) := by
  classical
  let G := squarefreeGroups a
  have good {S : Finset ℕ} (hS : S∈G) : S⊆a.primeFactors ∧ S≠∅ ∧ S≠{3} := by
    obtain ⟨hne3,hrest⟩ := Finset.mem_erase.mp hS
    obtain ⟨hne0,hs⟩ := Finset.mem_erase.mp hrest
    exact ⟨Finset.mem_powerset.mp hs,hne0,hne3⟩
  have factors (q : ℕ) (hq : q∈a.primeFactors) : q.Prime ∧ 3≤q := by
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    have hne : q≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := ha
      omega
    exact ⟨hprime,by have := hprime.two_le; omega⟩
  have index {S : Finset ℕ} (hS : S∈G) : (∏ q∈S,q)∈a.divisors := by
    have hd := Finset.prod_dvd_prod_of_subset S a.primeFactors id (good hS).1
    exact Nat.mem_divisors.mpr ⟨hd.trans (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩
  have residue {S : Finset ℕ} (hS : S∈G) :=
    product_residues S (fun q hq => factors q ((good hS).1 hq))
      (nontrivial_subset (good hS).2.1 (good hS).2.2)
  have pick (S : G) : ∃ q∈marks a, q∣piece (∏ t∈S.val,t) := by
    obtain ⟨hd,h8,h3⟩ := residue S.property
    exact has_mark ha (index S.property) hd h8 h3 hmod
  let f (S : G) : ↥(marks a) := ⟨(pick S).choose,(pick S).choose_spec.1⟩
  have divides (S : G) : (f S).val∣piece (∏ t∈S.val,t) := (pick S).choose_spec.2
  have collision {S T : G} {q : ℕ} (hq : q∈marks a)
      (hS : q∣piece (∏ t∈S.val,t)) (hT : q∣piece (∏ t∈T.val,t)) : S=T := by
    obtain ⟨hpf,hn3,_⟩ := Finset.mem_filter.mp hq
    have e := prime_unique_piece ha (index S.property) (index T.property)
      (hsq q (Nat.prime_of_mem_primeFactors hpf) hn3) hS hT
    exact Subtype.ext (product_index_injective
      (fun t ht => (factors t ((good S.property).1 ht)).1)
      (fun t ht => (factors t ((good T.property).1 ht)).1) e)
  have inj : Function.Injective f := by
    intro S T eq
    exact collision (f S).property (divides S) (by rw [eq]; exact divides T)
  have onto : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa only [Fintype.card_coe] using hc⟩).2
  obtain ⟨S,eqS⟩ := onto ⟨p,hp⟩
  have eqp : (f S).val=p := congrArg Subtype.val eqS
  have ppiece : p∣piece (∏ t∈S.val,t) := eqp ▸ divides S
  obtain ⟨hS,hn0,hn3⟩ := good S.property
  obtain ⟨hd,_,h3⟩ := residue S.property
  refine ⟨S.val,hS,hn0,hn3,?_,?_,ppiece,?_⟩
  · rw [← product_pieces ha]
    exact Finset.dvd_prod_of_mem piece (index S.property)
  · intro hh
    have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr hh
    exact h3 ((piece_cast hd).symm.trans hz)
  · intro q hq hdiv
    obtain ⟨T,eqT⟩ := onto ⟨q,hq⟩
    have eqq : (f T).val=q := congrArg Subtype.val eqT
    have eq := collision hq (eqq ▸ divides T) hdiv
    subst T
    exact eqq.symm.trans eqp

end EventThreePieces

namespace E1052Reserve

/-- The component containing five comes from a squarefree cyclotomic index.
The count hypothesis suffices even if the exponent has repeated factors. -/
theorem five_squarefree_source {a : ℕ} {P : Finset ℕ}
    (hP : ∀ q∈P, q.Prime ∧ q≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ q∈P,(q+1)) = 2^(a+1)*3^11*(∏ q∈P,q))
    (ha : a%2=1) (hcard : a.primeFactors.card=3) (h5 : 5∈P)
    (hmod : ∀ q, q.Prime → q∣2^a+1 → q%8=1 ∨ q%8=3)
    (hsq : ∀ q, q.Prime → q≠3 → ¬q*q∣2^a+1) :
    8≤(marks a).card+seedCost a ∧
    ∃ (p : ℕ) (S : Finset ℕ), p∈marks a ∧ p%3=1 ∧ 5∣p+1 ∧
      S⊆a.primeFactors ∧ S≠∅ ∧ S≠{3} ∧
      let C := EventThreePieces.piece (∏ q∈S,q)
      C∣2^a+1 ∧ ¬3∣C ∧ p∣C ∧ (∀ q∈marks a, q∣C → q=p) := by
  have odd := Nat.odd_iff.mpr ha
  have count : (EventThreePieces.squarefreeGroups a).card+seedCost a=8 :=
    EventThreePieces.group_count odd hcard
  have lower : (EventThreePieces.squarefreeGroups a).card ≤ (marks a).card :=
    EventThreePieces.subset_marks odd hmod hsq _ (fun _ h => h)
  have tight : 8≤(marks a).card+seedCost a := by omega
  obtain ⟨Q,hcount,_,_,upper,_,_,_⟩ := reserved_charges hP h3P E (seed_dvd ha)
  have eq : (EventThreePieces.squarefreeGroups a).card=(marks a).card := by omega
  obtain ⟨p,hp,hm,hpay⟩ := five_supplier hP h3P E ha tight h5
  obtain ⟨S,hS,h0,h3,hrest⟩ := EventThreePieces.piece_for_mark odd hmod hsq eq hp
  exact ⟨tight,p,S,hp,hm,hpay,hS,h0,h3,hrest⟩

end E1052Reserve

namespace BinarySourceComponent

open Finset

/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace BinarySourceComponent

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)

/-- Actual component containing the successor prime five. Its binary source is C. -/
theorem five_forest {a C p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ q∈P,(q+1)) = 2^(a+1)*3^11*(∏ q∈P,q))
    (hCS : C∣2^a+1) (hC3 : ¬3∣C) (pP : p∈P) (pC : p∣C)
    (pFive : 5∣p+1) (h5P : 5∈P) :
    ∃ T : Finset ℕ, T⊆P ∧ 5∈T ∧ 7∈P ∧ 7∉T ∧ 17∉T ∧ 83∉T ∧ p∈T ∧
      (∀ r ∈ P, r∣2^a+1 → (r∈T ↔ r∣C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      ((∏ r∈T,(r+1)).factorization 3=1 →
        ∃ t : ℕ, C*(∏ r∈T,(r+1)) = 2^t*3*(∏ r∈T,r)) := by
  classical
  have kernel : ∀ r : ℕ, r.Prime → r∣3^11 → r∈({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have off {q : ℕ} (hq : q≠3) : q∉({3} : Finset ℕ) := by simpa using hq
  have ordinary {q : ℕ} (hq : q∈P) : q≠3 := fun e => h3P (e ▸ hq)
  obtain ⟨child,root,unique,sep,_,_,fixed,reserved⟩ := facts hP kernel E
  have hsrc : ∀ q∈P, q∣1+3^11 → ¬ q∣2^a+1 := by
    intro q hq hf hs
    exact S_sq hP kernel E (hP q hq).1 (hP q hq).2 (off (ordinary hq))
      ((mul_dvd_mul hs hf).mul_right _)
  obtain ⟨T,hTP,roots,edge,miss,incoming⟩ := component_set (P:=P) hCS
    (fun q hq => unique q (hP q hq).1 (hP q hq).2 (off (ordinary hq)))
    (fun q hq => sep q (hP q hq).1 (hP q hq).2 (off (ordinary hq))) hsrc
    (fun q hq => reserved q (hP q hq).1 (hP q hq).2 (off (ordinary hq)))
  have h67 := fixed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := fixed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := child 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h331 := child 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := child 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have n67 := miss 67 h67 (by decide)
  have n661 := miss 661 h661 (by decide)
  have n17 : 17∉T := fun h => n67 ((edge 17 h17 67 h67 (by decide)).mp h)
  have n331 : 331∉T := fun h => n661 ((edge 331 h331 661 h661 (by decide)).mp h)
  have n83 : 83∉T := fun h => n331 ((edge 83 h83 331 h331 (by decide)).mp h)
  have n7 : 7∉T := fun h => n83 ((edge 7 h7 83 h83 (by decide)).mp h)
  have pT := (roots p pP (pC.trans hCS)).mpr pC
  have h5T := (edge 5 h5P p pP pFive).mpr pT
  refine ⟨T,hTP,h5T,h7,n7,n17,n83,pT,roots,edge,?_⟩
  intro hthree
  let X := C*(∏ r∈T,(r+1))
  have hCpos : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  have hNpos : 0< ∏ r∈T,(r+1) := Finset.prod_pos (fun _ _ => by omega)
  have hX : X≠0 := (Nat.mul_pos hCpos hNpos).ne'
  have h6 : 6∣X := (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) h5T).mul_left C
  have hsub : X∣(2^a+1)*(1+3^11)*(∏ q∈P,(q+1)) :=
    (mul_dvd_mul hCS (Finset.prod_dvd_prod_of_subset T P (fun q : ℕ => q+1) hTP)).trans
      ⟨1+3^11,by ring⟩
  have supp := fun q pr h2 h3 =>
    component_primes hCS hTP (fun c cr c2 c3 => root c cr c2 (off c3))
      (fun c cr c2 c3 => child c cr c2 (off c3)) roots edge incoming (q:=q) pr h2 h3
  have hsimp : ∀ q∈T, ¬q^2∣X := by
    intro q hq hs
    exact S_sq hP kernel E (hP q (hTP hq)).1 (hP q (hTP hq)).2 (off (ordinary (hTP hq)))
      ((show q*q∣X by simpa only [pow_two] using hs).trans hsub)
  have hfac := component_factorization hX ((by decide : 2∣6).trans h6)
    ((by decide : 3∣6).trans h6)
    (fun q hq => ⟨(hP q (hTP hq)).1,(hP q (hTP hq)).2,ordinary (hTP hq)⟩)
    supp hsimp (prod_primeFactors_pow_self hX)
  have v3 : X.factorization 3=1 := by
    change (C*(∏ r∈T,(r+1))).factorization 3=1
    rw [Nat.factorization_mul hCpos.ne' hNpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hC3, zero_add, hthree]
  exact ⟨X.factorization 2,by simpa only [v3,pow_one] using hfac⟩

/-- The abundance of the ordinary simple prime factors is at most two. -/
theorem total_abundance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime)
    (E : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p)) :
    (∏ p∈P,(((p:ℚ)+1)/(p:ℚ))) ≤ 2 := by
  have coef : (2:ℕ)^a*3^11 ≤ (2^a+1)*(1+3^11) :=
    Nat.mul_le_mul (by omega) (by omega)
  have scaled := Nat.mul_le_mul_right (∏ p∈P,(p+1)) coef
  rw [E] at scaled
  have rel : (2:ℕ)^a*3^11*(∏ p∈P,(p+1)) ≤
      2^a*3^11*(2*(∏ p∈P,p)) := by
    calc _ ≤ _ := scaled
         _ = _ := by rw [pow_succ]; ring
  have small := Nat.le_of_mul_le_mul_left rel (by positivity : 0<(2:ℕ)^a*3^11)
  have denom : (0:ℚ)<∏ p∈P,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).pos)
  rw [Finset.prod_div_distrib]
  apply (div_le_iff₀ denom).mpr
  have hq : ((∏ p∈P,(p+1) : ℕ) : ℚ) ≤ ((2*(∏ p∈P,p) : ℕ) : ℚ) :=
    Nat.cast_le.mpr small
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hq

/-- Convert integer component balance to its rational abundance. -/
theorem component_ratio {C t : ℕ} {T : Finset ℕ} (pos : 0<C)
    (hT : ∀ p∈T, p.Prime)
    (balance : C*(∏ r∈T,(r+1)) = 2^t*3*(∏ r∈T,r)) :
    (∏ p∈T,(((p:ℚ)+1)/(p:ℚ))) = (3*(2:ℚ)^t)/(C:ℚ) := by
  have denom : (0:ℚ)<∏ p∈T,(p:ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (hT p hp).pos)
  have cpos : (0:ℚ)<C := by exact_mod_cast pos
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff denom.ne' cpos.ne').mpr
  have h : (∏ r∈T,(r+1))*C=3*2^t*(∏ r∈T,r) := by
    calc _ = C*(∏ r∈T,(r+1)) := by ring
         _ = _ := balance
         _ = _ := by ring
  have hq := congrArg (fun v : ℕ => (v : ℚ)) h
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using hq

end BinarySourceComponent

namespace E1052ComponentGap

private theorem seven_not_six_times_pow (f : ℕ) : ¬7 ∣ 6*2^f := by
  intro h
  have prime : Nat.Prime 7 := by decide
  rcases prime.dvd_mul.mp h with h | h
  · exact (by decide : ¬7 ∣ 6) h
  · exact (by decide : ¬7 ∣ 2) (prime.dvd_of_dvd_pow h)

/-- The two closed cyclotomic bands exclude an abundance between 6/5 and 7/4.
All inequalities are cleared of denominators. -/
theorem dyadic_gap_nat {C f t : ℕ}
    (lower : 6*C ≤ 15*2^t) (upper : 12*2^t ≤ 7*C)
    (band : (2*2^f ≤ 3*C ∧ 7*C ≤ 6*2^f) ∨
            (128*2^f ≤ 99*C ∧ 2*C ≤ 3*2^f)) : False := by
  have positive : 0 < (2:ℕ)^t := by positivity
  rcases band with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have strict : 7*C < 6*2^f := lt_of_le_of_ne hi (by
      intro eq
      apply seven_not_six_times_pow f
      rw [←eq]
      exact dvd_mul_right _ _)
    by_cases h : t+2 ≤ f
    · have m : (2:ℕ)^(t+2) ≤ 2^f := Nat.pow_le_pow_right (by decide) h
      rw [pow_add] at m
      norm_num at m
      omega
    · have m : (2:ℕ)^f ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at m
      omega
  · by_cases h : t+1 ≤ f
    · have m : (2:ℕ)^(t+1) ≤ 2^f := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at m
      omega
    · have m : (2:ℕ)^f ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- Rational component form. The closed upper endpoint is valid because a
power of two times six is never a multiple of seven. -/
theorem dyadic_gap {C f t : ℕ} (hC : 0 < C)
    (lower : (6/5:ℚ) ≤ 3*(2:ℚ)^t/C)
    (upper : 3*(2:ℚ)^t/C ≤ 7/4)
    (band : ((2/3:ℚ) ≤ (C:ℚ)/2^f ∧ (C:ℚ)/2^f ≤ 6/7) ∨
            ((128/99:ℚ) ≤ (C:ℚ)/2^f ∧ (C:ℚ)/2^f ≤ 3/2)) : False := by
  have hc : (0:ℚ)<C := by exact_mod_cast hC
  have hf : (0:ℚ)<(2:ℚ)^f := by positivity
  have xl := (div_le_div_iff₀ (by norm_num : (0:ℚ)<5) hc).mp lower
  have xu := (div_le_div_iff₀ hc (by norm_num : (0:ℚ)<4)).mp upper
  apply dyadic_gap_nat (C:=C) (f:=f) (t:=t)
  · exact_mod_cast (show (6:ℚ)*C ≤ 15*(2:ℚ)^t from by linarith)
  · exact_mod_cast (show (12:ℚ)*(2:ℚ)^t ≤ 7*C from by linarith)
  · rcases band with ⟨l,u⟩ | ⟨l,u⟩
    · left
      have ll := (div_le_div_iff₀ (by norm_num : (0:ℚ)<3) hf).mp l
      have uu := (div_le_div_iff₀ hf (by norm_num : (0:ℚ)<7)).mp u
      constructor
      · exact_mod_cast (show (2:ℚ)*(2:ℚ)^f ≤ 3*C from by linarith)
      · exact_mod_cast (show (7:ℚ)*C ≤ 6*(2:ℚ)^f from by linarith)
    · right
      have ll := (div_le_div_iff₀ (by norm_num : (0:ℚ)<99) hf).mp l
      have uu := (div_le_div_iff₀ hf (by norm_num : (0:ℚ)<2)).mp u
      constructor
      · exact_mod_cast (show (128:ℚ)*(2:ℚ)^f ≤ 99*C from by linarith)
      · exact_mod_cast (show (2:ℚ)*C ≤ 3*(2:ℚ)^f from by linarith)

open Finset

/-- In a product of factors at least one, a component containing five and omitting
seven has abundance at most 7/4 when the total abundance is at most two. -/
theorem component_interval (P S : Finset ℕ) (w : ℕ → ℚ) (sub : S⊆P)
    (five : 5∈S) (seven : 7∈P) (away : 7∉S)
    (hw : ∀ p∈P, 1≤w p) (w5 : w 5=6/5) (w7 : w 7=8/7)
    (total : ∏ p∈P,w p ≤ 2) : (6/5:ℚ) ≤ ∏ p∈S,w p ∧ (∏ p∈S,w p) ≤ 7/4 := by
  have mono {U V : Finset ℕ} (uv:U⊆V) (vp:V⊆P) :
      (∏ p∈U,w p) ≤ ∏ p∈V,w p :=
    Finset.prod_le_prod_of_subset_of_one_le uv
      (fun _ hi => zero_le_one.trans (hw _ (vp (uv hi))))
      (fun _ hi _ => hw _ (vp hi))
  have lo := mono (Finset.singleton_subset_iff.mpr five) sub
  rw [Finset.prod_singleton,w5] at lo
  have hi := (mono (Finset.insert_subset_iff.mpr ⟨seven,sub⟩) (Finset.Subset.refl P)).trans total
  rw [Finset.prod_insert away,w7] at hi
  exact ⟨lo, by linarith⟩

end E1052ComponentGap

open Polynomial
open scoped BigOperators

namespace ForestScalar

/-- The absolute value at a negative integer allows the index-one identities as well. -/
noncomputable def atNeg (b d : ℕ) := ((cyclotomic d ℤ).eval (-(b : ℤ))).natAbs

noncomputable def piece (d : ℕ) := atNeg 2 d

private lemma atNeg_one (b : ℕ) : atNeg b 1 = b + 1 := by
  unfold atNeg
  rw [cyclotomic_one, eval_sub, eval_X, eval_one,
    show -(b : ℤ) - 1 = -((b+1 : ℕ) : ℤ) by push_cast; ring,
    Int.natAbs_neg, Int.natAbs_natCast]

private lemma index_mul {p d : ℕ} (hp : p.Prime) (ho : Odd p) (hpd : ¬p ∣ d) (b : ℕ) :
    atNeg b (d*p) * atNeg b d = atNeg (b^p) d := by
  have h := congrArg (Polynomial.eval (-(b : ℤ)))
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd ℤ)
  simp only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul, ho.neg_pow] at h
  simpa only [atNeg, Int.natAbs_mul, Nat.cast_pow] using congrArg Int.natAbs h.symm

theorem single_identity {p : ℕ} (hp : p.Prime) (ho : Odd p) (b : ℕ) :
    atNeg b p * (b+1) = b^p + 1 := by
  simpa only [one_mul, atNeg_one] using index_mul hp ho hp.not_dvd_one b

theorem pair_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p ≠ q) (b : ℕ) :
    atNeg b (p*q) * (b^p+1) * (b^q+1) = (b+1) * (b^(p*q)+1) := by
  have hdiv : ¬q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  calc
    _ = (b+1) * ((atNeg b (p*q) * atNeg b p) * (b^q+1)) := by
      rw [←single_identity hp hop b]; ring
    _ = (b+1) * ((b^q)^p+1) := by rw [index_mul hq hoq hdiv, single_identity hp hop]
    _ = _ := by rw [←pow_mul, Nat.mul_comm q p]

theorem triple_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (b : ℕ) :
    (b+1)*atNeg b (p*q*r)*(b^(p*q)+1)*(b^(p*r)+1)*(b^(q*r)+1) =
      (b^(p*q*r)+1)*(b^p+1)*(b^q+1)*(b^r+1) := by
  have hdiv : ¬r ∣ p*q := by
    intro h
    rcases hr.dvd_mul.mp h with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  have h2 := pair_identity hp hq hop hoq hpq (b^r)
  rw [← index_mul hr hor hdiv b] at h2
  simp only [← pow_mul] at h2
  rw [show r*p = p*r by ring, show r*q = q*r by ring,
    show r*(p*q) = p*q*r by ring] at h2
  calc
    _ = atNeg b (p*q*r) * ((b+1)*(b^(p*q)+1)) * (b^(p*r)+1)*(b^(q*r)+1) := by ring
    _ = (atNeg b (p*q*r) * atNeg b (p*q)*(b^(p*r)+1)*(b^(q*r)+1)) *
        (b^p+1)*(b^q+1) := by rw [← pair_identity hp hq hop hoq hpq b]; ring
    _ = _ := by rw [h2]; ring

/-- The correction to the leading power of two. -/
def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

noncomputable def normalized (d : ℕ) : ℚ := (piece d : ℚ)/(2 : ℚ)^(Nat.totient d)

private lemma bump_cancel (n : ℕ) : bump n * (2:ℚ)^n = (2:ℚ)^n + 1 := by
  unfold bump
  field_simp

private lemma normalized_cancel (d : ℕ) :
    normalized d * (2:ℚ)^(Nat.totient d) = (piece d : ℚ) := by
  unfold normalized
  exact div_mul_cancel₀ _ (by positivity)

private lemma bump_pos (m : ℕ) : 0 < bump m := by unfold bump; positivity
private lemma bump_ge_one (m : ℕ) : 1 ≤ bump m := by
  unfold bump
  have h : 0 ≤ 1/(2:ℚ)^m := by positivity
  linarith
private lemma bump_anti {m n : ℕ} (h : m ≤ n) : bump n ≤ bump m := by
  unfold bump
  have h' := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^m)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

private lemma pair_phi {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p*q).totient + p + q = p*q+1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  subst p q
  simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
  ring

private lemma triple_phi {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    1+(p*q*r).totient+p*q+p*r+q*r = p*q*r+p+q+r := by
  have hcpr := (Nat.coprime_primes hp hr).mpr hpr
  have hcqr := (Nat.coprime_primes hq hr).mpr hqr
  rw [Nat.totient_mul (hcpr.mul_left hcqr), Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  subst p q r
  simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one]
  ring

theorem single_normalized {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    normalized p = (2/3) * bump p := by
  have hpow : (2:ℚ)^p = (2:ℚ)^p.totient * 2 := by
    rw [Nat.totient_prime hp, ← pow_succ, show p-1+1 = p by have := hp.pos; omega]
  have hrat : (piece p : ℚ)*3 = (2:ℚ)^p+1 := by
    exact_mod_cast single_identity hp ho 2
  apply mul_right_cancel₀ (show (2:ℚ)^p ≠ 0 by positivity)
  calc normalized p * (2:ℚ)^p = 2*(piece p : ℚ) := by
         rw [hpow, ←mul_assoc, normalized_cancel]; ring
    _ = (2/3)*((2:ℚ)^p+1) := by linarith
    _ = _ := by rw [←bump_cancel]; ring

theorem pair_normalized {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p ≠ q) :
    normalized (p*q) = ((3/2)*bump (p*q))/(bump p * bump q) := by
  have hrat : (piece (p*q) : ℚ)*((2:ℚ)^p+1)*(2^q+1)=3*(2^(p*q)+1) := by
    exact_mod_cast pair_identity hp hq hop hoq hpq 2
  have hpow : (2:ℚ)^(p*q).totient*2^p*2^q = 2^(p*q)*2 := by
    rw [←pow_add,←pow_add,pair_phi hp hq hpq,pow_succ]
  apply (eq_div_iff (ne_of_gt (mul_pos (bump_pos p) (bump_pos q)))).mpr
  apply mul_right_cancel₀ (show ((2:ℚ)^(p*q).totient*2^p*2^q) ≠ 0 by positivity)
  calc
    _ = (normalized (p*q)*2^(p*q).totient)*(bump p*2^p)*(bump q*2^q) := by ring
    _ = 3*((2:ℚ)^(p*q)+1) := by rw [normalized_cancel, bump_cancel, bump_cancel, hrat]
    _ = (3/2*bump (p*q))*((2:ℚ)^(p*q)*2) := by rw [←bump_cancel]; ring
    _ = _ := by rw [hpow]

theorem triple_normalized {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    normalized (p*q*r) =
      ((2/3)*(bump (p*q*r)*bump p*bump q*bump r))/(bump (p*q)*bump (p*r)*bump (q*r)) := by
  have hrat : 3*(piece (p*q*r) : ℚ)*((2:ℚ)^(p*q)+1)*(2^(p*r)+1)*(2^(q*r)+1) =
      (2^(p*q*r)+1)*(2^p+1)*(2^q+1)*(2^r+1) := by
    exact_mod_cast triple_identity hp hq hr hop hoq hor hpq hpr hqr 2
  let K : ℚ := (2:ℚ)^(p*q*r).totient*2^(p*q)*2^(p*r)*2^(q*r)
  have hpow : 2*K = (2:ℚ)^(p*q*r)*2^p*2^q*2^r := by
    unfold K
    calc (2:ℚ) * (2^(p*q*r).totient*2^(p*q)*2^(p*r)*2^(q*r)) =
        2^(1+(p*q*r).totient+p*q+p*r+q*r) := by simp only [pow_add, pow_one]; ring
      _ = _ := by rw [triple_phi hp hq hr hpq hpr hqr]; simp only [pow_add]
  apply (eq_div_iff (ne_of_gt (mul_pos (mul_pos (bump_pos _) (bump_pos _)) (bump_pos _)))).mpr
  apply mul_right_cancel₀ (show 3*K ≠ 0 by dsimp [K]; positivity)
  calc
    _ = 3*(normalized (p*q*r)*2^(p*q*r).totient)*(bump (p*q)*2^(p*q))*
        (bump (p*r)*2^(p*r))*(bump (q*r)*2^(q*r)) := by dsimp [K]; ring
    _ = (2^(p*q*r)+1)*(2^p+1)*(2^q+1)*(2^r+1) := by
      rw [normalized_cancel, bump_cancel, bump_cancel, bump_cancel, hrat]
    _ = (bump (p*q*r)*bump p*bump q*bump r)*((2:ℚ)^(p*q*r)*2^p*2^q*2^r) := by
      simp only [← bump_cancel]; ring
    _ = _ := by rw [←hpow]; ring

private lemma odd_prime_sizes {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    3 ≤ p ∧ (p ≠ 3 → 5 ≤ p) := by
  obtain ⟨k,hk⟩ := ho
  have := hp.two_le
  omega

private lemma bump_three {p : ℕ} (hp : 3 ≤ p) : bump p ≤ 9/8 :=
  (bump_anti hp).trans_eq (by norm_num [bump])

private lemma bump_five {p : ℕ} (hp : 5 ≤ p) : bump p ≤ 33/32 :=
  (bump_anti hp).trans_eq (by norm_num [bump])

private lemma pair_bumps {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p ≠ q) : bump p * bump q ≤ (9/8)*(33/32) := by
  have hsp := odd_prime_sizes hp hop
  have hsq := odd_prime_sizes hq hoq
  by_cases h : p = 3
  · have hq5 := hsq.2 (by omega)
    exact mul_le_mul (bump_three hsp.1) (bump_five hq5) (bump_pos _).le (by norm_num)
  · rw [mul_comm (bump p)]
    exact mul_le_mul (bump_three hsq.1) (bump_five (hsp.2 h)) (bump_pos _).le (by norm_num)

private lemma triple_bumps {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    bump p * bump q * bump r ≤ (9/8)*(33/32)^2 := by
  have hsp := odd_prime_sizes hp hop
  have hsq := odd_prime_sizes hq hoq
  have hsr := odd_prime_sizes hr hor
  have order (x y z : ℕ) (hx : 3 ≤ x) (hy : 5 ≤ y) (hz : 5 ≤ z) :
      bump x * bump y * bump z ≤ (9/8)*(33/32)^2 := by
    calc _ ≤ (9/8 : ℚ)*(33/32)*(33/32) :=
           mul_le_mul (mul_le_mul (bump_three hx) (bump_five hy) (bump_pos _).le (by norm_num))
             (bump_five hz) (bump_pos _).le (by norm_num)
         _ = _ := by ring
  by_cases h : p = 3
  · exact order p q r hsp.1 (hsq.2 (by omega)) (hsr.2 (by omega))
  by_cases h' : q = 3
  · calc _ = bump q*bump p*bump r := by ring
         _ ≤ _ := order q p r hsq.1 (hsp.2 h) (hsr.2 (by omega))
  · calc _ = bump r*bump p*bump q := by ring
         _ ≤ _ := order r p q hsr.1 (hsp.2 h) (hsq.2 h')

theorem single_range {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    2/3 ≤ normalized p ∧ normalized p ≤ 6/7 := by
  rw [single_normalized hp ho]
  have hL := bump_ge_one p
  have hU := bump_three (odd_prime_sizes hp ho).1
  constructor <;> linarith

theorem pair_range {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hpq : p ≠ q) : 128/99 ≤ normalized (p*q) ∧ normalized (p*q) ≤ 3/2 := by
  let D := bump p*bump q
  have hD : 0 < D := mul_pos (bump_pos _) (bump_pos _)
  have hDU : D ≤ (9/8)*(33/32) := pair_bumps hp hq hop hoq hpq
  have hL := bump_ge_one (p*q)
  have hU : bump (p*q) ≤ D := calc
    _ ≤ bump p := bump_anti (Nat.le_mul_of_pos_right _ hq.pos)
    _ ≤ D := le_mul_of_one_le_right (bump_pos _).le (bump_ge_one _)
  rw [pair_normalized hp hq hop hoq hpq]
  change 128/99 ≤ ((3/2)*bump (p*q))/D ∧ ((3/2)*bump (p*q))/D ≤ 3/2
  exact ⟨(le_div_iff₀ hD).mpr (by linarith), (div_le_iff₀ hD).mpr (by linarith)⟩

theorem triple_range {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hop : Odd p) (hoq : Odd q) (hor : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    2/3 ≤ normalized (p*q*r) ∧ normalized (p*q*r) ≤ 6/7 := by
  let P := bump p*bump q*bump r
  let D := bump (p*q)*bump (p*r)*bump (q*r)
  let U := bump (p*q*r)*bump p*bump q*bump r
  have hP : 0 < P := mul_pos (mul_pos (bump_pos _) (bump_pos _)) (bump_pos _)
  have hD : 0 < D := mul_pos (mul_pos (bump_pos _) (bump_pos _)) (bump_pos _)
  have hLo : D ≤ U := calc
    D ≤ bump p*bump r*bump q := mul_le_mul
      (mul_le_mul (bump_anti (Nat.le_mul_of_pos_right _ hq.pos))
        (bump_anti (Nat.le_mul_of_pos_left _ hp.pos)) (bump_pos _).le (bump_pos _).le)
      (bump_anti (Nat.le_mul_of_pos_right _ hr.pos)) (bump_pos _).le
      (mul_pos (bump_pos _) (bump_pos _)).le
    _ = P := by dsimp [P]; ring
    _ ≤ bump (p*q*r)*P := le_mul_of_one_le_left hP.le (bump_ge_one _)
    _ = U := by dsimp [P,U]; ring
  have hPQ : bump (p*q) ≤ D := calc
    _ ≤ bump (p*q)*bump (p*r) := le_mul_of_one_le_right (bump_pos _).le (bump_ge_one _)
    _ ≤ D := le_mul_of_one_le_right (mul_pos (bump_pos _) (bump_pos _)).le (bump_ge_one _)
  have hUp : U ≤ ((9/8)*(33/32)^2)*D := calc
    _ = bump (p*q*r)*P := by dsimp [P,U]; ring
    _ ≤ bump (p*q)*((9/8)*(33/32)^2) := mul_le_mul
      (bump_anti (Nat.le_mul_of_pos_right _ hr.pos))
      (triple_bumps hp hq hr hop hoq hor hpq hpr hqr) hP.le (bump_pos _).le
    _ = ((9/8)*(33/32)^2)*bump (p*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by norm_num)
  rw [triple_normalized hp hq hr hop hoq hor hpq hpr hqr]
  change 2/3 ≤ ((2/3)*U)/D ∧ ((2/3)*U)/D ≤ 6/7
  exact ⟨(le_div_iff₀ hD).mpr (by linarith), (div_le_iff₀ hD).mpr (by linarith)⟩

/-- The interval needed for a component belonging to any nonempty subset of three primes. -/
theorem subset_range (S : Finset ℕ) (hne : S.Nonempty) (hsize : S.card ≤ 3)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    let u := normalized (∏ p ∈ S, p)
    (2/3 ≤ u ∧ u ≤ 6/7) ∨ (128/99 ≤ u ∧ u ≤ 3/2) := by
  classical
  have hpos := Finset.card_pos.mpr hne
  obtain hc | hc | hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨hp,ho⟩ := hS p (by simp)
    left
    simpa using single_range hp ho
  · obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨hp,hop⟩ := hS p (by simp)
    obtain ⟨hq,hoq⟩ := hS q (by simp)
    right
    simpa [Finset.prod_pair hpq] using pair_range hp hq hop hoq hpq
  · obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hc
    obtain ⟨hp,hop⟩ := hS p (by simp)
    obtain ⟨hq,hoq⟩ := hS q (by simp)
    obtain ⟨hr,hor⟩ := hS r (by simp)
    left
    simpa [Finset.prod_insert, hpq, hpr, hqr, Nat.mul_assoc] using
      triple_range hp hq hr hop hoq hor hpq hpr hqr

end ForestScalar

namespace BinarySourceComponent

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

/-- Exactly three distinct prime factors of the odd exponent would put the
abundance of the component containing five in an impossible dyadic interval. -/
theorem exclude_three {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3P : 3∉P)
    (E : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p))
    (ho : a%2=1) (card : a.primeFactors.card=3) (h5P : 5∈P)
    (hmod : ∀ q, q.Prime → q∣2^a+1 → q%8=1 ∨ q%8=3)
    (hsq : ∀ q, q.Prime → q≠3 → ¬q*q∣2^a+1) : False := by
  classical
  obtain ⟨tight,p,S,hp,hp1,hp5,hS,hn0,_,data⟩ :=
    E1052Reserve.five_squarefree_source hP h3P E ho card h5P hmod hsq
  let d := ∏ q∈S,q
  let C := EventThreePieces.piece d
  change C∣2^a+1 ∧ ¬3∣C ∧ p∣C ∧ (∀ q∈E1052Reserve.marks a, q∣C → q=p) at data
  obtain ⟨hCS,hC3,hpC,alone⟩ := data
  have kernel : ∀ q : ℕ, q.Prime → q∣3^11 → q∈({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have root := (facts hP kernel E).2.1
  have marked {q} (hq : q∈E1052Reserve.marks a) : q∈P ∧ q∣2^a+1 := by
    obtain ⟨pf,hn3,h8⟩ := Finset.mem_filter.mp hq
    have hd := Nat.dvd_of_mem_primeFactors pf
    exact ⟨root q (Nat.prime_of_mem_primeFactors pf) (by omega) (by simpa using hn3) hd,hd⟩
  obtain ⟨T,hTP,h5,h7P,n7,n17,n83,hpT,roots,edge,balance⟩ :=
    five_forest hP h3P E hCS hC3 (marked hp).1 hpC hp5 h5P
  obtain ⟨_,one⟩ := E1052Reserve.five_component hP h3P E ho tight hTP h5 n17 n83 hpT hp1 hp5
    (fun r hr hrT => alone r hr ((roots r (hTP hrT) (marked hr).2).mp hrT))
    (fun q hq r hr hd => (edge q (hTP hq) r (marked hr).1 hd).mp hq)
  obtain ⟨t,eq⟩ := balance one
  have positive : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  let w : ℕ → ℚ := fun q => ((q:ℚ)+1)/q
  have hw : ∀ q∈P, 1≤w q := by
    intro q hq
    have hpos : (0:ℚ)<q := by exact_mod_cast (hP q hq).1.pos
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have interval := E1052ComponentGap.component_interval P T w hTP h5 h7P n7 hw
    (by norm_num [w]) (by norm_num [w]) (total_abundance (fun q hq => (hP q hq).1) E)
  have ratio : (∏ q∈T,w q) = 3*(2:ℚ)^t/C :=
    component_ratio positive (fun q hq => (hP q (hTP hq)).1) eq
  rw [ratio] at interval
  have size : S.card≤3 := (Finset.card_le_card hS).trans card.le
  have oddp : ∀ q∈S, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp (hS hq)
    exact ⟨pr,pr.odd_of_ne_two (by rintro rfl; omega)⟩
  have band := ForestScalar.subset_range S (Finset.nonempty_iff_ne_empty.mpr hn0) size oddp
  exact E1052ComponentGap.dyadic_gap (f:=Nat.totient d) positive interval.1 interval.2 band

theorem no_three_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (h5 : 5∣n) (ho : padicValNat 2 n%2=1)
    (card : (padicValNat 2 n).primeFactors.card=3) : False := by
  classical
  have hn : n≠0 := h.2.ne'
  have hsimple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hrP hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hrP
    have positive := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrP)
    have small : ¬ 2≤n.factorization r := fun hi =>
      hr3 ((hr r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) hsimple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  apply exclude_three hP (by simp) E ho card
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩⟩,by decide⟩
  · exact fun _ pr hd => UnitaryOddSource.source_mod_eight ho pr hd
  · exact UnitaryOddSource.squarefree_source n h hr ho

end BinarySourceComponent

end E1052ThreeSieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4.H2 := by
  refine ⟨0,?_⟩
  intro n perfect repeated eleven odd _ _ _ three _
  have five := E1052ThreeSieve.ElevenLeaves.five_dvd_unitary n perfect repeated eleven
  exact (E1052ThreeSieve.BinarySourceComponent.no_three_unitary n perfect repeated eleven five odd three).elim
