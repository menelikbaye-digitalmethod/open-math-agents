import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Int.NatAbs
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/- Credit: @Rexarrior. Adapted forced-five lemmas from the merged exponent-eleven reduction of @adammcarter and collaborators, and the cyclotomic product from @wtho704. The packing inequality and prime-removal argument are for the exponent-eleven branch. -/

/-!
A refinement of the exponent-eleven branch of Erdős problem 1052.
The balance forces the simple prime 5. For an odd two-adic exponent, the
three-adic budget now counts every factor with multiplicity, yielding a
uniform bound for the indicated smooth exponents. Additional finite
factor chains rule out 80 more odd-multiple classes.

The normalization and squarefree-source lemmas are from the canonical
work of @Dugongue and @adammcarter. The reserved factors in the odd budget
refine @adammcarter's distinct-prime count. The proof forcing 5 applies
the leaf product argument of Graham's unitary perfect number analysis.
-/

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


end ElevenLeaves

open scoped BigOperators

/-- Transfer each odd prime in the balance from a seed factor to its successor,
removing the primes in decreasing order. -/
theorem eleven_exists_factors_ge_of_balance {k A : ℕ} {R : Finset ℕ}
    (ds : Fin k → ℕ) (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hbal : (∏ i, ds i) * (∏ p ∈ R, (p + 1)) = A * (∏ p ∈ R, p)) :
    ∃ bs : Fin k → ℕ, (∀ i, ds i ≤ bs i) ∧ (∏ i, bs i) = A := by
  classical
  induction R using Finset.strongInductionOn generalizing ds with
  | _ R ih =>
    by_cases hne : R.Nonempty
    · let p := R.max' hne
      have hpR : p ∈ R := R.max'_mem hne
      obtain ⟨hp, hp2⟩ := hR p hpR
      have hdiv : p ∣ (∏ i, ds i) * ∏ q ∈ R, (q + 1) := by
        rw [hbal]
        exact (Finset.dvd_prod_of_mem (fun q => q) hpR).mul_left A
      have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
      have hseed : p ∣ ∏ i, ds i := by
        apply (hp.dvd_mul.mp hdiv).resolve_right
        intro h
        obtain ⟨q, hqR, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
        have hqp : q ≤ p := Finset.le_max' R q hqR
        obtain ⟨j, hj⟩ := (hR q hqR).1.odd_of_ne_two (hR q hqR).2
        have h2 : 2 ∣ q + 1 := ⟨j + 1, by omega⟩
        have hlarge := Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd h2 hq)
        have hpos := hp.two_le
        omega
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hseed
      let es := Function.update ds i (ds i / p * (p + 1))
      have hei : es i = ds i / p * (p + 1) := by simp [es]
      have he_other {j : Fin k} (hj : j ≠ i) : es j = ds j := by simp [es, hj]
      have hdivi : ds i / p * p = ds i := Nat.div_mul_cancel hi
      have hle (j : Fin k) : ds j ≤ es j := by
        by_cases hj : j = i
        · subst j
          rw [hei]
          calc
            ds i = ds i / p * p := hdivi.symm
            _ ≤ ds i / p * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_succ p)
        · rw [he_other hj]
      have hupdate : (∏ j, es j) * p = (∏ j, ds j) * (p + 1) := by
        have hrest : (∏ j ∈ Finset.univ.erase i, es j) = ∏ j ∈ Finset.univ.erase i, ds j :=
          Finset.prod_congr rfl (fun _ hj => he_other (Finset.ne_of_mem_erase hj))
        rw [← Finset.mul_prod_erase Finset.univ es (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ i), hei, hrest]
        calc
          _ = (ds i / p * p) * (∏ j ∈ Finset.univ.erase i, ds j) * (p + 1) := by ring
          _ = _ := by rw [hdivi]
      have htail : (∏ j, es j) * (∏ q ∈ R.erase p, (q + 1)) =
          A * (∏ q ∈ R.erase p, q) := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc
          _ = ((∏ j, es j) * p) * (∏ q ∈ R.erase p, (q + 1)) := by ring
          _ = (∏ j, ds j) * ∏ q ∈ R, (q + 1) := by
            rw [hupdate, mul_assoc, Finset.mul_prod_erase R (fun q => q + 1) hpR]
          _ = A * ∏ q ∈ R, q := hbal
          _ = _ := by rw [← Finset.mul_prod_erase R (fun q => q) hpR]; ring
      obtain ⟨bs, hbs, hprod⟩ := ih (R.erase p) (Finset.erase_ssubset hpR) es
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) htail
      exact ⟨bs, fun j => (hle j).trans (hbs j), hprod⟩
    · have hEmpty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst R
      exact ⟨ds, fun _ => le_rfl, by simpa using hbal⟩


namespace ElevenPackets

/- Divisor-product lemmas adapted from @wtho704's Erdos1052Mersenne,
commit 420bc34fd939a27ce9b3a7270a2b36f474537ee4, note 211040. -/
private theorem divisors_double {m : ℕ} (hm : Odd m) :
    (2 * m).divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
  ext d
  have hm0 := hm.pos.ne'
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors, mul_ne_zero (by decide : 2 ≠ 0) hm0,
    hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro h
    by_cases hd : 2 ∣ d
    · obtain ⟨c, rfl⟩ := hd
      exact Or.inr ⟨c, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h, rfl⟩
    · exact Or.inl ((Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h)
  · rintro (hd | ⟨j, hj, rfl⟩)
    · exact hd.mul_left _
    · exact Nat.mul_dvd_mul_left 2 hj

private theorem disjoint_divisors_double {m : ℕ} (hm : Odd m) :
    Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
  rw [Finset.disjoint_left]
  intro d hd hm'
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm'
  exact hm.not_two_dvd_nat ((dvd_mul_right 2 e).trans (Nat.dvd_of_mem_divisors hd))

/-- A positive integer factor in the cyclotomic decomposition. -/

private theorem cyc_product {x n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d = x ^ n - 1 := by
  have h := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hp : 1 ≤ x ^ n := Nat.pow_pos hx
  calc
    ∏ d ∈ n.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x d =
        (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      (map_prod Int.natAbsHom _ _).symm
    _ = ((x : ℤ) ^ n - 1).natAbs := congrArg Int.natAbs h
    _ = x ^ n - 1 := by
      rw [← Nat.cast_pow, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.ofNat_sub hp]
      rfl

theorem odd_cyc_product {x m : ℕ} (hx : 1 < x) (hm : Odd m) :
    ∏ d ∈ m.divisors, (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2 * d) = x ^ m + 1 := by
  have h := cyc_product (x := x) (n := 2*m) (by omega) (Nat.mul_pos (by decide) hm.pos)
  rw [divisors_double hm, Finset.prod_union (disjoint_divisors_double hm),
    Finset.prod_image (by intro d _ e _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    cyc_product (by omega) hm.pos] at h
  have hx' : 1 < x ^ m := Nat.one_lt_pow hm.pos.ne' hx
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x ^ m - 1)
  rw [h, mul_comm 2 m, pow_mul]
  simpa [Nat.mul_comm] using Nat.pow_two_sub_pow_two (x^m) 1


private theorem prime_pair_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.divisors_mul, Finset.mem_mul, hp.divisors, hq.divisors,
    Finset.mem_insert, Finset.mem_singleton]
  aesop (add simp [mul_one, one_mul])

theorem pair_identity {x p q : ℕ} (hx : 1 < x)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hd : p ≠ q) :
    (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)) * ((x^p+1)*(x^q+1)) = (x^(p*q)+1)*(x+1) := by
  have h1 := odd_cyc_product hx (show Odd 1 by decide)
  have h2 := odd_cyc_product hx hop
  have h3 := odd_cyc_product hx hoq
  have h4 := odd_cyc_product hx (hop.mul hoq)
  have hn : 1 ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hpq : p ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  have hqp : q ≠ p*q := by have := hp.two_le; have := hq.two_le; nlinarith
  simp at h1
  rw [hp.divisors] at h2
  rw [hq.divisors] at h3
  rw [prime_pair_divisors hp hq] at h4
  simp [hp.ne_one.symm, hq.ne_one.symm, hn, hpq, hqp, hd] at h2 h3 h4
  rw [← h2, ← h3, ← h4, ← h1]
  ring

/-- Above-leading and upper-relative bounds for the pair factors.
The following statement uses the inverses of the leading monomials. -/
theorem pair_relative {x : ℚ} (hx : 1000 ≤ x) {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    let y := x⁻¹
    let z := (1+y^(p*q))*(1+y)/((1+y^p)*(1+y^q))
    1 < z ∧ z < 101/100 := by
  dsimp
  have hx0 : 0 < x := by linarith
  have hy : 0 < x⁻¹ := inv_pos.mpr hx0
  have hy' : x⁻¹ ≤ 1/1000 := (inv_le_comm₀ hx0 (by norm_num)).mpr (by norm_num; linarith)
  have hxy : x⁻¹ ≤ 1 := by linarith
  have hp' := pow_le_pow_of_le_one hy.le hxy hp
  have hq' := pow_le_pow_of_le_one hy.le hxy hq
  have hpq : 1 ≤ p*q := by nlinarith
  have hbig := pow_le_pow_of_le_one hy.le hxy hpq
  rw [pow_one] at hbig
  have hpos : 0 < (1+x⁻¹^p)*(1+x⁻¹^q) := by positivity
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor
  · have hb : x⁻¹^3 ≤ x⁻¹/10 := by
      calc
        x⁻¹^3 = x⁻¹ * (x⁻¹*x⁻¹) := by ring
        _ ≤ x⁻¹ * ((1/1000)*(1/1000)) := by gcongr
        _ ≤ x⁻¹/10 := by linarith
    have hc : (1+x⁻¹^p)*(1+x⁻¹^q) ≤ (1+x⁻¹/10)*(1+x⁻¹/10) := by gcongr <;> linarith
    have hd : (x⁻¹/10)*(x⁻¹/10) ≤ x⁻¹/100 := by
      have := mul_le_mul_of_nonneg_left hxy hy.le
      nlinarith
    have := mul_nonneg (pow_nonneg hy.le (p*q)) (by linarith : 0 ≤ 1+x⁻¹)
    nlinarith
  · have hA : (1+x⁻¹^(p*q))*(1+x⁻¹) ≤ (1+1/1000:ℚ)*(1+1/1000) := by
      gcongr
      linarith
    have hB : 1 ≤ (1+x⁻¹^p)*(1+x⁻¹^q) := by
      have := pow_nonneg hy.le p
      have := pow_nonneg hy.le q
      nlinarith [mul_nonneg (pow_nonneg hy.le p) (pow_nonneg hy.le q)]
    linarith

private lemma normalize_pair {f l a b c d : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hl : 0 < l)
    (h1 : f*((a+1)*(b+1)) = (c+1)*(d+1))
    (h2 : l*a*b = c*d) :
    f/l = (1+c⁻¹)*(1+d⁻¹)/((1+a⁻¹)*(1+b⁻¹)) := by
  have hapos : 0 < 1+a⁻¹ := by positivity
  have hbpos : 0 < 1+b⁻¹ := by positivity
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne', hl.ne', hapos.ne', hbpos.ne']
  linear_combination c*d*h1 - (c+1)*(d+1)*h2

theorem pair_bounds {x p q : ℕ} (hx : 1000 ≤ x) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hd : p ≠ q) :
    let l : ℚ := (x:ℚ)^((p-1)*(q-1))
    l < ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)):ℚ) ∧ ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)):ℚ) < (101/100)*l := by
  dsimp
  have hP : 3 ≤ p := by have := hp.two_le; obtain ⟨i,hi⟩ := hop; omega
  have hQ : 3 ≤ q := by have := hq.two_le; obtain ⟨i,hi⟩ := hoq; omega
  have hx' : (1000:ℚ) ≤ x := by exact_mod_cast hx
  have pos : (0:ℚ) < x := by linarith
  have H := pair_identity (x := x) (by omega) hp hq hop hoq hd
  have H' : ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)):ℚ) * (((x:ℚ)^p+1)*((x:ℚ)^q+1)) =
      ((x:ℚ)^(p*q)+1)*(x+1:ℚ) := by exact_mod_cast H
  have hprod : (x:ℚ)^((p-1)*(q-1)) * x^p * x^q = (x:ℚ)^(p*q) * x := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    have hp' : p = p-1+1 := by omega
    have hq' : q = q-1+1 := by omega
    nlinarith [congrArg₂ Nat.mul hp' hq']
  have norm := normalize_pair (by positivity) (by positivity) (by positivity) pos
      (by positivity) H' hprod
  have E := pair_relative hx' hP hQ
  simp only [inv_pow] at E
  rw [← norm] at E
  exact ⟨by simpa using (lt_div_iff₀ (by positivity)).mp E.1,
    (div_lt_iff₀ (by positivity)).mp E.2⟩


theorem four_dvd {x p q r : ℕ} (hx : 1 < x) (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hP : 3 ≤ p) (hpq : p < q) (hqr : q < r) :
    ([(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2,(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*r)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(q*r))] : List ℕ).prod ∣
    x^(p*q*r)+1 := by
  let A : Finset ℕ := {1,p*q,p*r,q*r}
  have he : 0 < p*q*r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have a1 : 1 < p*q := by nlinarith
  have a2 : p*q < p*r := by nlinarith
  have a3 : p*r < q*r := by nlinarith
  have hsub : A ⊆ (p*q*r).divisors := by
    intro d hd
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, he.ne'⟩
    rcases hd with rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact ⟨q, by ring⟩
    · exact ⟨p, by ring⟩
  have ht := Finset.prod_dvd_prod_of_subset A _ (fun d => (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*d)) hsub
  rw [odd_cyc_product hx ((hp.mul hq).mul hr)] at ht
  have hOne : 1 ∉ ({p*q,p*r,q*r} : Finset ℕ) := by
    simp [a1.ne, (a1.trans a2).ne, ((a1.trans a2).trans a3).ne]
  have hPQ : p*q ∉ ({p*r,q*r} : Finset ℕ) := by
    simp [a2.ne, (a2.trans a3).ne]
  have hPR : p*r ∉ ({q*r} : Finset ℕ) := by
    simpa using a3.ne
  dsimp only [A] at ht
  rw [Finset.prod_insert hOne, Finset.prod_insert hPQ, Finset.prod_insert hPR,
    Finset.prod_singleton] at ht
  simpa using ht

theorem first_cyc (x : ℕ) (hx : 1 < x) : (fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2 = x+1 := by
  simpa using odd_cyc_product hx (show Odd 1 by decide)


end ElevenPackets

namespace ElevenPackets

private lemma le_scale {v j h : ℕ} (hle : v+j ≤ h) :
    (2:ℚ)^v * 2^j ≤ 2^h := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hle

private lemma ge_scale {v j h : ℕ} (hle : h ≤ v+j) :
    (2:ℚ)^h ≤ 2^v * 2^j := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hle

/-- Dyadic balance for a packet without a factor of five. The strict lower
bound records that its cyclotomic factor exceeds its leading monomial. -/
theorem charge_small {v h c : ℕ} (hc : c ≤ 3)
    (lo : (2:ℚ)^h < 2^v * 3^c)
    (hi : (2:ℚ)^v * 3^c < (7/5)*2^h) :
    c = 2 ∧ v + 3 = h := by
  interval_cases c
  · by_cases H : v ≤ h
    · have := le_scale (v := v) (j := 0) (h := h) (by omega)
      norm_num at *; linarith
    · have H' : v = (v-1)+1 := by omega
      have := ge_scale (v := v-1) (j := 0) (h := h) (by omega)
      rw [H', pow_succ] at hi
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) h]
  · by_cases H : v+2 ≤ h
    · have := le_scale H
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]
    · have := ge_scale (v := v) (j := 1) (h := h) (by omega)
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]
  · refine ⟨rfl, ?_⟩
    by_contra hn
    by_cases H : v+4 ≤ h
    · have := le_scale H
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]
    · have := ge_scale (v := v) (j := 2) (h := h) (by omega)
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]
  · by_cases H : v+5 ≤ h
    · have := le_scale H
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]
    · have := ge_scale (v := v) (j := 4) (h := h) (by omega)
      norm_num at *; linarith [pow_pos (by norm_num : (0:ℚ)<2) v]

private theorem bounded_charge {v h c : ℕ} {f M : ℚ} (hc : c ≤ 3)
    (hlo : 2^h < f) (hhi : f < (101/100)*2^h)
    (mlo : 1 ≤ M) (mhi : M ≤ 10935/8192) (bal : f*M = 2^v * 3^c) :
    c = 2 ∧ 900/808 < M := by
  have hp := pow_pos (by norm_num : (0:ℚ)<2) h
  obtain ⟨he, hv⟩ := charge_small (h := h) (v := v) hc
    (by rw [← bal]; nlinarith [mul_nonneg (le_trans hp.le hlo.le) (sub_nonneg.mpr mlo)])
    (by rw [← bal]; nlinarith [mul_nonneg (le_trans hp.le hlo.le) (sub_nonneg.mpr mhi)])
  refine ⟨he, ?_⟩
  rw [← hv, pow_add] at hhi
  rw [he] at bal
  norm_num at hhi bal
  by_contra! H
  nlinarith [mul_nonneg (le_trans hp.le hlo.le) (sub_nonneg.mpr H)]

private theorem impossible_array (v c e : Fin 5 → ℕ) (M F : Fin 5 → ℚ)
    (h : Fin 5 → ℕ) (Mlo : ∀ i, 1 ≤ M i)
    (FM : ∀ i, F i * M i = 2^(v i) * 3^(c i) * 5^(e i))
    (bounds : ∀ i : Fin 5, i ≠ 4 → 2^(h i) < F i ∧ F i < (101/100)*2^(h i))
    (cb : ∑ i, c i = 7) (eb : ∑ i, e i = 1) (mt : ∏ i, M i ≤ 10935/8192) : False := by
  have eall : e 0 + e 1 + e 2 + e 3 + e 4 = 1 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using eb
  have small {i : Fin 5} (hi : i ≠ 4) (hei : e i = 0) (hci : c i ≤ 3) :
      c i = 2 ∧ 900/808 < M i := by
    have mle : M i ≤ ∏ j, M j := by
      simpa using (Finset.prod_le_prod_of_subset_of_one_le (s := {i}) (t := Finset.univ)
        (f := M) (by simp) (by intro j _; exact (by linarith [Mlo j]))
        (by intro j _ _; exact Mlo j))
    exact bounded_charge hci (bounds i hi).1 (bounds i hi).2 (Mlo i) (mle.trans mt)
      (by simpa [hei] using FM i)
  have three {i j k : Fin 5} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hi : i ≠ 4) (hj : j ≠ 4) (hk : k ≠ 4) (ei : e i = 0) (ej : e j = 0) (ek : e k = 0) : False := by
    let s : Finset (Fin 5) := {i,j,k}
    have cs : c i+c j+c k ≤ 7 := by
      have H := Finset.sum_le_sum_of_subset_of_nonneg (s := s) (t := Finset.univ)
        (f := c) (Finset.subset_univ _) (by intros; omega)
      exact (by simpa [s,ij,ik,jk,Nat.add_assoc] using H : c i+c j+c k ≤ ∑ l, c l).trans_eq cb
    have lower {l : Fin 5} (hl : l ≠ 4) (el : e l = 0) : 2 ≤ c l := by
      by_contra! hn
      have := (small hl el (by omega)).1
      omega
    have := lower hi ei
    have := lower hj ej
    have := lower hk ek
    have l1 := (small hi ei (by omega)).2
    have l2 := (small hj ej (by omega)).2
    have l3 := (small hk ek (by omega)).2
    have hprod : (900/808:ℚ)^3 < M i*M j*M k := by
      rw [pow_succ,pow_two]
      gcongr
    have hm := Finset.prod_le_prod_of_subset_of_one_le (s := s) (t := Finset.univ)
      (f := M) (Finset.subset_univ _) (by intro l _; linarith [Mlo l]) (by intro l _ _; exact Mlo l)
    simp [s,ij,ik,jk,mul_assoc] at hm
    linarith
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 0
    · by_cases h2 : e 2 = 0
      · exact three (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h0 h1 h2
      · exact three (i:=0) (j:=1) (k:=3) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h0 h1 (by omega)
    · exact three (i:=0) (j:=2) (k:=3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h0 (by omega) (by omega)
  · exact three (i:=1) (j:=2) (k:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)

private theorem smooth_label {n b : ℕ} (hd : n ∣ 2^b*3^7*5^1) :
    n = 2^(n.factorization 2) * 3^(n.factorization 3) * 5^(n.factorization 5) := by
  obtain ⟨x,z,hx,hz,rz⟩ := Nat.dvd_mul.mp hd
  obtain ⟨u,v,hu,hv,ru⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hz
  subst x
  subst n
  have h5 : Nat.Prime 5 := by decide
  simp [Nat.factorization_mul, Nat.Prime.factorization_pow, Nat.prime_two, Nat.prime_three,
    h5, Finsupp.single_apply]

theorem impossible_growth {a : ℕ} (ha : 13 ≤ a)
    (ds bs h : Fin 5 → ℕ) (ds_prod : ∏ i, ds i = 2^a+1)
    (mon : ∀ i, ds i ≤ bs i) (bs_prod : ∏ i, bs i = 2^(a-13)*3^7*5^1)
    (bounds : ∀ i : Fin 5, i ≠ 4 →
      (2:ℚ)^(h i) < ds i ∧ (ds i:ℚ) < (101/100)*2^(h i)) : False := by
  classical
  have dpos (i : Fin 5) : 0 < ds i := by
    apply Nat.pos_of_ne_zero
    intro hz
    have H := Finset.prod_eq_zero (s := Finset.univ) (f := ds) (Finset.mem_univ i) hz
    rw [ds_prod] at H
    exact Nat.succ_ne_zero _ H
  have bpos (i : Fin 5) := (dpos i).trans_le (mon i)
  let M : Fin 5 → ℚ := fun i => (bs i:ℚ)/(ds i:ℚ)
  apply impossible_array (fun i => (bs i).factorization 2)
    (fun i => (bs i).factorization 3) (fun i => (bs i).factorization 5)
    M (fun i => (ds i:ℚ)) h
  · intro i
    apply (one_le_div (by exact_mod_cast dpos i)).mpr
    exact_mod_cast mon i
  · intro i
    have hd := Finset.dvd_prod_of_mem bs (Finset.mem_univ i)
    rw [bs_prod] at hd
    have h' := smooth_label hd
    have hn : (ds i:ℚ) ≠ 0 := by exact_mod_cast (dpos i).ne'
    dsimp [M]
    field_simp [hn]
    exact_mod_cast h'
  · exact bounds
  · rw [← Nat.factorization_prod_apply (fun i _ => (bpos i).ne'), bs_prod]
    simp [Nat.factorization_mul, Nat.Prime.factorization_pow, Nat.prime_two,
      Nat.prime_three, (by decide : Nat.Prime 5), Finsupp.single_apply]
    change ((3^7:ℕ).factorization 3 = 7)
    rw [Nat.prime_three.factorization_pow]
    simp
  · rw [← Nat.factorization_prod_apply (fun i _ => (bpos i).ne'), bs_prod]
    simp [Nat.factorization_mul, Nat.Prime.factorization_pow, Nat.prime_two,
      Nat.prime_three, (by decide : Nat.Prime 5), Finsupp.single_apply]
    change ((3^7:ℕ).factorization 5 = 0)
    rw [Nat.prime_three.factorization_pow]
    simp
  · dsimp [M]
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, bs_prod, ds_prod]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have hh : (2:ℚ)^a = 2^(a-13)*8192 := by
      rw [← show (2:ℚ)^13 = 8192 by norm_num, ← pow_add, Nat.sub_add_cancel ha]
    rw [hh]
    linarith


end ElevenPackets

namespace ElevenPackets

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)

private theorem high_growth {n : ℕ} (ds : Fin 5 → ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 3)
    (he : n.factorization 3 = 11) (ha : 13 ≤ padicValNat 2 n)
    (hd : ∏ i, ds i = 2^padicValNat 2 n+1) :
    ∃ bs : Fin 5 → ℕ, (∀ i, ds i ≤ bs i) ∧ ∏ i, bs i = 2^(padicValNat 2 n-13)*3^7*5^1 := by
  let a := padicValNat 2 n
  have hn0 := h.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hiff p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter fun r => ¬r ∈ ({3}:Finset ℕ)
  change (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p) at E
  obtain ⟨step,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have hF := E1052Strip.forced_fixed step seed
  have E' := E1052Strip.strip_eleven hF E
  let Q := P \ {7,17,67,83,331,661}
  have h5 : 5 ∈ Q := mem_sdiff.mpr ⟨ElevenLeaves.five_in_simple_primes hP (by simp [P]) E, by decide⟩
  have hplus := Finset.mul_prod_erase Q (fun p : ℕ => p+1) h5
  have hbase := Finset.mul_prod_erase Q (fun p : ℕ => p) h5
  change (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p) at E'
  rw [← hplus, ← hbase, pow_succ] at E'
  have split : (2:ℕ)^a = 8192*2^(a-13) := by
    change 2^a = 2^13 * 2^(a-13)
    rw [← pow_add]
    congr 1
    change 13 ≤ a at ha
    omega
  rw [split] at E'
  apply eleven_exists_factors_ge_of_balance (R := Q.erase 5) ds
  · intro p hp
    exact hP p (sdiff_subset (mem_of_mem_erase hp))
  · rw [hd]
    change (2^a+1)*(∏ p ∈ Q.erase 5, (p+1)) = 2^(a-13)*3^7*5^1*∏ p ∈ Q.erase 5,p
    rw [split]
    nlinarith only [E']

/-- No high-exponent candidate can have three distinct odd prime divisors
in its binary exponent. -/
theorem no_three_odd_prime_divisors {n p q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 3)
    (he : n.factorization 3 = 11) (high : padicValNat 2 n % 1048576 = 0)
    (ha : 0 < padicValNat 2 n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hP : 2 < p) (hpq : p < q) (hqr : q < r)
    (hdiv : p*q*r ∣ padicValNat 2 n) : False := by
  let a := padicValNat 2 n
  obtain ⟨k, hk⟩ := hdiv
  have hop := hp.odd_of_ne_two (by omega)
  have hoq := hq.odd_of_ne_two (by omega)
  have hor := hr.odd_of_ne_two (by omega)
  have hodd := (hop.mul hoq).mul hor
  have hd : 2^20 ∣ p*q*r*k := by
    rw [← hk]
    exact Nat.dvd_of_mod_eq_zero high
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left 20
  have hkdiv := hcop.dvd_of_dvd_mul_left hd
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply ha.ne'
    exact hk.trans (by simp [hz])
  have hk10 : 10 ≤ k := by have := Nat.le_of_dvd hk0 hkdiv; norm_num at this; omega
  let x := 2^k
  have hX : 1000 ≤ x := by
    calc
      1000 ≤ 2^10 := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk10
  have hx : 1 < x := by omega
  let ds := [(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2,(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*r)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(q*r))]
  have hd' : ds.prod ∣ 2^(padicValNat 2 n)+1 := by
    have ht := four_dvd hx hop hoq hor (by omega) hpq hqr
    simpa only [ds, x, ← pow_mul, hk, Nat.mul_comm k (p*q*r)] using ht
  have h4 : 4 ∣ padicValNat 2 n := (by decide : 4 ∣ 1048576).trans (Nat.dvd_of_mod_eq_zero high)
  obtain ⟨cof,hcof⟩ := hd'
  let F : Fin 5 → ℕ := ![(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2,(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*q)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(p*r)),(fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(q*r)),cof]
  let L : Fin 5 → ℕ := ![k,k*((p-1)*(q-1)),k*((p-1)*(r-1)),k*((q-1)*(r-1)),0]
  have denom : ∏ i, F i = 2^(padicValNat 2 n)+1 := by
    simpa [F,ds,Fin.prod_univ_succ,mul_assoc] using hcof.symm
  have ha13 : 13 ≤ padicValNat 2 n := by omega
  obtain ⟨bs,hbs,bprod⟩ := high_growth F h hiff he ha13 denom
  apply impossible_growth ha13 F bs L denom hbs bprod
  have pair {i j : ℕ} (pi : i.Prime) (pj : j.Prime) (oi : Odd i) (oj : Odd j) (ne : i ≠ j) :
      (2:ℚ)^(k*((i-1)*(j-1))) < ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(i*j)):ℚ) ∧
      ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x (2*(i*j)):ℚ) < (101/100)*2^(k*((i-1)*(j-1))) := by
    simpa only [x, Nat.cast_pow, Nat.cast_ofNat, pow_mul] using pair_bounds hX pi pj oi oj ne
  intro z hz
  fin_cases z
  · change (2:ℚ)^k < ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2:ℚ) ∧ ((fun (x d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs) x 2:ℚ) < (101/100)*2^k
    rw [first_cyc x hx]
    have X : (1000:ℚ) ≤ 2^k := by exact_mod_cast hX
    simp only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> linarith
  · exact pair hp hq hop hoq hpq.ne
  · exact pair hp hr hop hor (hpq.trans hqr).ne
  · exact pair hq hr hoq hor hqr.ne
  · exact False.elim (hz rfl)

end ElevenPackets

namespace ElevenPackets

theorem odd_factor_card_le_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 3)
    (he : n.factorization 3 = 11) (high : padicValNat 2 n % 1048576 = 0) :
    ((padicValNat 2 n).primeFactors.erase 2).card ≤ 2 := by
  let a := padicValNat 2 n
  let S := a.primeFactors.erase 2
  change S.card ≤ 2
  by_contra! hn
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := Finset.two_lt_card_iff.mp hn
  have ordered {i j k : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
      (ij : i < j) (jk : j < k) : False := by
    obtain ⟨hi2,hi'⟩ := Finset.mem_erase.mp hi
    obtain ⟨_,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨_,hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨pi,di,ha⟩ := Nat.mem_primeFactors.mp hi'
    obtain ⟨pj,dj,_⟩ := Nat.mem_primeFactors.mp hj'
    obtain ⟨pk,dk,_⟩ := Nat.mem_primeFactors.mp hk'
    have c1 := (Nat.coprime_primes pi pj).mpr ij.ne
    have c2 := (Nat.coprime_primes pi pk).mpr (ij.trans jk).ne
    have c3 := (Nat.coprime_primes pj pk).mpr jk.ne
    have hD := (c2.mul_left c3).mul_dvd_of_dvd_of_dvd (c1.mul_dvd_of_dvd_of_dvd di dj) dk
    exact no_three_odd_prime_divisors h hiff he high (Nat.pos_of_ne_zero ha) pi pj pk
      (by have := pi.two_le; omega) ij jk hD
  first
    | by_cases pq' : p < q
      · by_cases qr' : q < r
        · exact ordered hp hq hr pq' qr'
        · by_cases pr' : p < r
          · exact ordered hp hr hq pr' (by omega)
          · exact ordered hr hp hq (by omega) pq'
      · by_cases pr' : p < r
        · exact ordered hq hp hr (by omega) pr'
        · by_cases qr' : q < r
          · exact ordered hq hr hp qr' (by omega)
          · exact ordered hr hq hp (by omega) (by omega)
end ElevenPackets
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    ((padicValNat 2 n).primeFactors.erase 2).card = 0 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    ((padicValNat 2 n).primeFactors.erase 2).card = 1 → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → padicValNat 2 n % 1048576 = 0 →
    ((padicValNat 2 n).primeFactors.erase 2).card = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hs he ha
  have h := ElevenPackets.odd_factor_card_le_two hn hs he ha
  by_cases h0 : ((padicValNat 2 n).primeFactors.erase 2).card = 0
  · exact (hA n hn hs he ha h0).trans (le_max_left _ _)
  by_cases h1 : ((padicValNat 2 n).primeFactors.erase 2).card = 1
  · exact (hB n hn hs he ha h1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC n hn hs he ha (by omega)).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2
