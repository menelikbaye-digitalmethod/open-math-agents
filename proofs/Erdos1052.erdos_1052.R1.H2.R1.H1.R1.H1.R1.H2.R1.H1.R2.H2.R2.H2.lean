import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2

/-
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R2.H2.

The engine below is copied unchanged from the merged proof
proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.lean by Aleksandr Rodionov
(its header credits Rexarrior, adammcarter and Dugongue). That file proves, for every unitary perfect n
whose only repeated odd prime is 3, with v3(n) = 11 and v2(n) % 2^21 = 2^20, that v2(n) is bounded.
The statement it proved is restated here as EngineTarget (same body as the merged reduction H1 of
...R1.H4.R1, which is not in this file's import chain), the whole engine is wrapped in the namespace
E1052D4R58, and the step H2 follows by dropping the extra hypotheses.
-/

namespace E1052D4R58

def EngineTarget : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    padicValNat 2 n ≤ A

/- Credit: Rexarrior. Forced-five argument adapted from the merged exponent-eleven reduction of adammcarter and collaborators. -/

/-!
A refinement of the exponent-eleven branch of Erdős problem 1052.
The balance forces the simple prime 5. For an odd two-adic exponent, the
three-adic budget now counts every factor with multiplicity, yielding a
uniform bound for the indicated smooth exponents. Additional finite
factor chains rule out 80 more odd-multiple classes.

The normalization and squarefree-source lemmas are from the canonical
work of Dugongue and adammcarter. The reserved factors in the odd budget
refine adammcarter's distinct-prime count. The proof forcing 5 applies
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

/-!
Exact prime forests for the exponent-eleven balance. The reachability split
adapts `research/F24/Split.lean` (0f8e3ab). The normalized seven-prime
identity is from Left to Solve note #206510.
-/

namespace ElevenForest

open Finset
open scoped BigOperators

/-- The primes retained after charging 2, 3 and 5 separately. -/
def SimplePrime (p : ℕ) : Prop := p.Prime ∧ 7 ≤ p

/-- A finite set with all its odd non-3 children and exactly one source per node. -/
structure PrimeForest (D : ℕ) (V : Finset ℕ) : Prop where
  prime : ∀ p ∈ V, SimplePrime p
  child : ∀ {c p}, SimplePrime c → p ∈ V → c ∣ p + 1 → c ∈ V
  root : ∀ {c}, SimplePrime c → c ∣ D → c ∈ V
  uniqueParent : ∀ {c p q}, SimplePrime c → p ∈ V → q ∈ V →
    c ∣ p + 1 → c ∣ q + 1 → p = q
  rootNoParent : ∀ {c p}, SimplePrime c → c ∣ D → p ∈ V → ¬ c ∣ p + 1
  rootSquare : ∀ {c}, SimplePrime c → ¬ c * c ∣ D
  childSquare : ∀ {c p}, SimplePrime c → p ∈ V → ¬ c * c ∣ p + 1
  source : ∀ c ∈ V, c ∣ D ∨ ∃ p ∈ V, c ∣ p + 1


/-- Edges are directed from the source prime to its child. -/
def Edge (S : Finset ℕ) (q p : ℕ) : Prop := q ∈ S ∧ p ∈ S ∧ p ∣ q + 1

def SeedReach (D : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ r ∈ S, r ∣ D ∧ Relation.ReflTransGen (Edge S) r p

theorem Edge.double_le {S : Finset ℕ} {q p : ℕ}
    (hS : ∀ t ∈ S, SimplePrime t) (h : Edge S q p) : 2 * p ≤ q + 1 := by
  have hq7 := (hS q h.1).2
  have hp7 := (hS p h.2.1).2
  obtain ⟨j, hj⟩ := (hS q h.1).1.odd_of_ne_two (by omega)
  have he : 2 ∣ q + 1 := ⟨j + 1, by omega⟩
  have hc := (Nat.coprime_primes Nat.prime_two (hS p h.2.1).1).mpr
    (by omega)
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd he h.2.2)

theorem PrimeForest.seedReach {D : ℕ} {S : Finset ℕ} (h : PrimeForest D S)
    {p : ℕ} (hp : p ∈ S) : SeedReach D S p := by
  have aux (m : ℕ) : ∀ c ∈ S, S.sup id - c = m → SeedReach D S c := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro c hc hm
      rcases h.source c hc with hr | ⟨q, hq, hdiv⟩
      · exact ⟨c, hc, hr, .refl⟩
      have he : Edge S q c := ⟨hq, hc, hdiv⟩
      have hg := Edge.double_le h.prime he
      have hqS : q ≤ S.sup id := le_sup (f := id) hq
      have hc2 := (h.prime c hc).1.two_le
      obtain ⟨r, hrS, hr, hrq⟩ :=
        ih (S.sup id - q) (by omega) q hq rfl
      exact ⟨r, hrS, hr, hrq.tail he⟩
  exact aux _ _ hp rfl

theorem split_forests {D F C : ℕ} {S : Finset ℕ}
    (hS : PrimeForest D S) (hD : D = F * C) :
    ∃ T U : Finset ℕ, T ∪ U = S ∧ Disjoint T U ∧
      PrimeForest F T ∧ PrimeForest C U ∧
      (∀ p, p ∈ T ↔ SeedReach F S p) ∧
      (∀ p, p ∈ U ↔ SeedReach C S p) := by
  classical
  let T := S.filter (SeedReach F S)
  let U := S \ T
  have hTS : T ⊆ S := filter_subset _ _
  have hUS : U ⊆ S := sdiff_subset
  have hTm (p : ℕ) : p ∈ T ↔ p ∈ S ∧ SeedReach F S p := mem_filter
  have hUm (p : ℕ) : p ∈ U ↔ p ∈ S ∧ p ∉ T := mem_sdiff
  have hdisj : Disjoint T U := Finset.disjoint_left.mpr
    (fun {p} hpT hpU => ((hUm p).mp hpU).2 hpT)
  have hF {p : ℕ} (hp : p ∣ F) : p ∣ D := by
    rw [hD]
    exact hp.mul_right C
  have hC {p : ℕ} (hp : p ∣ C) : p ∣ D := by
    rw [hD]
    exact hp.mul_left F
  have hTroot {p : ℕ} (hp : SimplePrime p) (hd : p ∣ F) : p ∈ T := by
    have hpS := hS.root hp (hF hd)
    exact (hTm p).mpr ⟨hpS, p, hpS, hd, .refl⟩
  have hUroot {p : ℕ} (hp : SimplePrime p) (hd : p ∣ C) : p ∈ U := by
    have hpS := hS.root hp (hC hd)
    refine (hUm p).mpr ⟨hpS, ?_⟩
    intro hpT
    obtain ⟨r, _, hrF, hpath⟩ := ((hTm p).mp hpT).2
    rcases hpath.cases_tail with rfl | ⟨q, _, hq⟩
    · apply hS.rootSquare hp
      rw [hD]
      exact mul_dvd_mul hrF hd
    · exact hS.rootNoParent hp (hC hd) hq.1 hq.2.2
  have hTchild {p c : ℕ} (hc : SimplePrime c) (hp : p ∈ T) (hd : c ∣ p + 1) :
      c ∈ T := by
    have hcS := hS.child hc (hTS hp) hd
    obtain ⟨r, hrS, hrF, hpath⟩ := ((hTm p).mp hp).2
    exact (hTm c).mpr ⟨hcS, r, hrS, hrF, hpath.tail ⟨hTS hp, hcS, hd⟩⟩
  have hTparent {p c : ℕ} (hc : c ∈ T) (hp : p ∈ S) (hd : c ∣ p + 1) :
      p ∈ T := by
    obtain ⟨r, hrS, hrF, hpath⟩ := ((hTm c).mp hc).2
    rcases hpath.cases_tail with rfl | ⟨q, hqpath, hq⟩
    · exact (hS.rootNoParent (hS.prime _ hrS) (hF hrF) hp hd).elim
    · have e := hS.uniqueParent (hS.prime _ (hTS hc)) hp hq.1 hd hq.2.2
      subst p
      exact (hTm q).mpr ⟨hq.1, r, hrS, hrF, hqpath⟩
  have hUchild {p c : ℕ} (hc : SimplePrime c) (hp : p ∈ U) (hd : c ∣ p + 1) :
      c ∈ U := by
    have hcS := hS.child hc (hUS hp) hd
    exact (hUm c).mpr ⟨hcS, fun hcT => ((hUm p).mp hp).2 (hTparent hcT (hUS hp) hd)⟩
  have hTforest : PrimeForest F T := by
    refine ⟨fun p hp => hS.prime p (hTS hp), (fun hc hp hd => hTchild hc hp hd), hTroot,
      fun hc hp hq => hS.uniqueParent hc (hTS hp) (hTS hq),
      fun hc hd hp => hS.rootNoParent hc (hF hd) (hTS hp),
      fun hc hd => hS.rootSquare hc (hF hd),
      fun hc hp => hS.childSquare hc (hTS hp), ?_⟩
    intro p hp
    obtain ⟨r, hrS, hrF, hpath⟩ := ((hTm p).mp hp).2
    rcases hpath.cases_tail with rfl | ⟨q, hqpath, hq⟩
    · exact Or.inl hrF
    · exact Or.inr ⟨q, (hTm q).mpr ⟨hq.1, r, hrS, hrF, hqpath⟩, hq.2.2⟩
  have hUforest : PrimeForest C U := by
    refine ⟨fun p hp => hS.prime p (hUS hp), (fun hc hp hd => hUchild hc hp hd), hUroot,
      fun hc hp hq => hS.uniqueParent hc (hUS hp) (hUS hq),
      fun hc hd hp => hS.rootNoParent hc (hC hd) (hUS hp),
      fun hc hd => hS.rootSquare hc (hC hd),
      fun hc hp => hS.childSquare hc (hUS hp), ?_⟩
    intro p hp
    have hp' := hS.prime p (hUS hp)
    rcases hS.source p (hUS hp) with hd | ⟨q, hq, hdiv⟩
    · rw [hD] at hd
      rcases hp'.1.dvd_mul.mp hd with hf | hc
      · exact (((hUm p).mp hp).2 (hTroot hp' hf)).elim
      · exact Or.inl hc
    · exact Or.inr ⟨q, (hUm q).mpr ⟨hq, fun hqT =>
        ((hUm p).mp hp).2 (hTchild hp' hqT hdiv)⟩, hdiv⟩
  refine ⟨T, U, ?_, hdisj, hTforest, hUforest, ?_, ?_⟩
  · ext p
    simp only [mem_union, hUm]
    constructor
    · exact fun h => h.elim (fun hp => hTS hp) And.left
    · exact fun h => or_iff_not_imp_left.mpr fun hp => ⟨h, hp⟩
  · intro p
    refine ⟨fun hp => ((hTm p).mp hp).2, ?_⟩
    rintro ⟨r, hrS, hrF, hpath⟩
    have hpS : p ∈ S := by
      rcases hpath.cases_tail with rfl | ⟨q, _, hq⟩
      · exact hrS
      · exact hq.2.1
    exact (hTm p).mpr ⟨hpS, r, hrS, hrF, hpath⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨r, hr, hrd, hpath⟩ := hUforest.seedReach hp
      have hedge : Edge U ≤ Edge S := fun _ _ e => ⟨hUS e.1, hUS e.2.1, e.2.2⟩
      exact ⟨r, hUS hr, hrd, Relation.ReflTransGen.mono hedge _ _ hpath⟩
    · rintro ⟨r, hrS, hrC, hpath⟩
      induction hpath with
      | refl => exact hUroot (hS.prime r hrS) hrC
      | tail _ hq ih => exact hUchild (hS.prime _ hq.2.1) ih hq.2.2


def valuationSum (q : ℕ) (V : Finset ℕ) : ℕ :=
  ∑ p ∈ V, (p + 1).factorization q

def ratio (V : Finset ℕ) : ℚ :=
  ∏ p ∈ V, (1 + 1 / (p : ℚ))

private theorem valuation_one {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hd : q ∣ n) (hs : ¬q * q ∣ n) : n.factorization q = 1 := by
  have hpos := (hq.dvd_iff_one_le_factorization hn).mp hd
  have hlt : ¬ 2 ≤ n.factorization q := by
    intro hle
    exact hs (by simpa only [pow_two] using (hq.pow_dvd_iff_le_factorization hn).mpr hle)
  omega

private theorem prime_product_valuation {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime) (q : ℕ) :
    (∏ p ∈ V, p).factorization q = if q ∈ V then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hV p hp).ne_zero)]
  by_cases hq : q ∈ V
  · rw [if_pos hq, sum_eq_single_of_mem q hq]
    · exact (hV q hq).factorization_self
    · intro p hp hpq
      simp [Nat.Prime.factorization (hV p hp), hpq]
  · rw [if_neg hq]
    apply sum_eq_zero
    intro p hp
    have hne : p ≠ q := by rintro rfl; exact hq hp
    simp [Nat.Prime.factorization (hV p hp), hne]

private theorem PrimeForest.source_valuation {D q : ℕ} {V : Finset ℕ}
    (h : PrimeForest D V) (hD : D ≠ 0) (hq : SimplePrime q) :
    D.factorization q + valuationSum q V = if q ∈ V then 1 else 0 := by
  by_cases hd : q ∣ D
  · rw [if_pos (h.root hq hd), valuation_one hq.1 hD hd (h.rootSquare hq)]
    have hv : valuationSum q V = 0 := by
      apply sum_eq_zero
      intro p hp
      exact Nat.factorization_eq_zero_of_not_dvd (h.rootNoParent hq hd hp)
    rw [hv]
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
    by_cases hqV : q ∈ V
    · rw [if_pos hqV]
      obtain ⟨p, hp, hdv⟩ := (h.source q hqV).resolve_left hd
      unfold valuationSum
      rw [sum_eq_single_of_mem p hp]
      · exact valuation_one hq.1 (Nat.succ_ne_zero _) hdv (h.childSquare hq hp)
      · intro r hr hrp
        exact Nat.factorization_eq_zero_of_not_dvd (fun hrd =>
          hrp (h.uniqueParent hq hr hp hrd hdv))
    · rw [if_neg hqV]
      apply sum_eq_zero
      intro p hp
      exact Nat.factorization_eq_zero_of_not_dvd (fun hdv => hqV (h.child hq hp hdv))

private theorem valuation_left {D : ℕ} {V : Finset ℕ} (hD : D ≠ 0) (q : ℕ) :
    (D * ∏ p ∈ V, (p + 1)).factorization q = D.factorization q + valuationSum q V := by
  rw [Nat.factorization_mul hD (prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _),
    Finsupp.add_apply, Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _)]
  rfl

private theorem valuation_right {v c e : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime) (q : ℕ) :
    (2 ^ v * 3 ^ c * 5 ^ e * ∏ p ∈ V, p).factorization q =
      (if 2 = q then v else 0) + (if 3 = q then c else 0) +
        (if 5 = q then e else 0) + (if q ∈ V then 1 else 0) := by
  have h5 : Nat.Prime 5 := by decide
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr fun _ hp => (hV _ hp).ne_zero),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, prime_product_valuation hV, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, h5.factorization_pow, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]

/-- An exact balance with simple primes gives the source and multiplicity rules. -/
theorem primeForest_of_balance {D v c e : ℕ} {V : Finset ℕ}
    (hD : D ≠ 0) (hV : ∀ p ∈ V, SimplePrime p)
    (E : D * ∏ p ∈ V, (p + 1) = 2 ^ v * 3 ^ c * 5 ^ e * ∏ p ∈ V, p) :
    PrimeForest D V := by
  have ledger {q : ℕ} (hq : SimplePrime q) :
      D.factorization q + valuationSum q V = if q ∈ V then 1 else 0 := by
    have h := congrArg (fun n : ℕ => n.factorization q) E
    rw [valuation_left hD, valuation_right (fun p hp => (hV p hp).1)] at h
    obtain ⟨_, hq7⟩ := hq
    simpa [show 2 ≠ q by omega, show 3 ≠ q by omega, show 5 ≠ q by omega] using h
  have cap {q : ℕ} (hq : SimplePrime q) :
      D.factorization q + valuationSum q V ≤ 1 := by
    rw [ledger hq]
    split <;> omega
  have charge {q p : ℕ} (hp : p ∈ V) :
      (p + 1).factorization q ≤ valuationSum q V := by
    exact single_le_sum (f := fun t => (t + 1).factorization q) (fun _ _ => Nat.zero_le _) hp
  have pos {q n : ℕ} (hq : SimplePrime q) (hn : n ≠ 0) (hd : q ∣ n) :
      1 ≤ n.factorization q := (hq.1.dvd_iff_one_le_factorization hn).mp hd
  have square {q n : ℕ} (hq : SimplePrime q) (hn : n ≠ 0) (hd : q * q ∣ n) :
      2 ≤ n.factorization q :=
    (hq.1.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_two] using hd)
  have mem_of_charge {q : ℕ} (hq : SimplePrime q)
      (hc : 0 < D.factorization q + valuationSum q V) : q ∈ V := by
    by_contra h
    rw [ledger hq, if_neg h] at hc
    omega
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q p hq hp hd
    have hpos := pos (n := p + 1) hq (Nat.succ_ne_zero p) hd
    have hcharge := charge (q := q) hp
    exact mem_of_charge hq (by omega)
  · intro q hq hd
    have hpos := pos hq hD hd
    exact mem_of_charge hq (by omega)
  · intro q p r hq hp hr hdp hdr
    by_contra hpr
    have hr' := mem_erase.mpr ⟨Ne.symm hpr, hr⟩
    have hsum := sum_erase_add V (fun t => (t + 1).factorization q) hp
    have hcharge : (r + 1).factorization q ≤ ∑ t ∈ V.erase p, (t + 1).factorization q :=
      single_le_sum (f := fun t => (t + 1).factorization q) (fun _ _ => Nat.zero_le _) hr'
    have hcap := cap hq
    have hp' := pos (n := p + 1) hq (Nat.succ_ne_zero p) hdp
    have hr'' := pos (n := r + 1) hq (Nat.succ_ne_zero r) hdr
    unfold valuationSum at hcap
    omega
  · intro q p hq hd hp hdp
    have hroot := pos hq hD hd
    have hchild := pos (n := p + 1) hq (Nat.succ_ne_zero p) hdp
    have hcharge := charge (q := q) hp
    have hcap := cap hq
    omega
  · intro q hq hd
    have hs := square hq hD hd
    have hcap := cap hq
    omega
  · intro q p hq hp hd
    have hs := square (n := p + 1) hq (Nat.succ_ne_zero p) hd
    have hcharge := charge (q := q) hp
    have hcap := cap hq
    omega
  · intro q hq
    by_cases hd : q ∣ D
    · exact Or.inl hd
    apply Or.inr
    by_contra hnone
    have hsum : valuationSum q V = 0 := sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd fun hdp => hnone ⟨p, hp, hdp⟩
    have hledger := ledger (hV q hq)
    simp [hsum, Nat.factorization_eq_zero_of_not_dvd hd, hq] at hledger

theorem PrimeForest.balance {D : ℕ} {V : Finset ℕ} (h : PrimeForest D V)
    (hD : D ≠ 0) (h2 : ¬2 ∣ D) (h3 : ¬3 ∣ D) (h5 : ¬5 ∣ D) :
    D * ∏ p ∈ V, (p + 1) =
      2 ^ valuationSum 2 V * 3 ^ valuationSum 3 V * 5 ^ valuationSum 5 V * ∏ p ∈ V, p := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero hD (prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _))
    (mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr fun _ hp => (h.prime _ hp).1.ne_zero))
  intro q
  by_cases hq : q.Prime
  · rw [valuation_left hD, valuation_right (fun p hp => (h.prime p hp).1)]
    have small {r : ℕ} (hr : r < 7) : r ∉ V := fun hm => by
      have := (h.prime r hm).2
      omega
    by_cases he2 : q = 2
    · subst q
      simp [Nat.factorization_eq_zero_of_not_dvd h2, small (by decide : 2 < 7)]
    by_cases he3 : q = 3
    · subst q
      simp [Nat.factorization_eq_zero_of_not_dvd h3, small (by decide : 3 < 7)]
    by_cases he5 : q = 5
    · subst q
      simp [Nat.factorization_eq_zero_of_not_dvd h5, small (by decide : 5 < 7)]
    have hq7 : 7 ≤ q := by
      have hodd := hq.odd_of_ne_two he2
      obtain ⟨k, hk⟩ := hodd
      have := hq.two_le
      omega
    simpa [Ne.symm he2, Ne.symm he3, Ne.symm he5] using h.source_valuation hD ⟨hq, hq7⟩
  · simp [hq]

/-- The exact rational mass is each successor divided by its prime. -/
theorem PrimeForest.ratio_eq {D : ℕ} {V : Finset ℕ} (h : PrimeForest D V)
    (hD : D ≠ 0) (h2 : ¬2 ∣ D) (h3 : ¬3 ∣ D) (h5 : ¬5 ∣ D) :
    ratio V * (D : ℚ) =
      (2 : ℚ) ^ valuationSum 2 V * 3 ^ valuationSum 3 V * 5 ^ valuationSum 5 V := by
  have hp (p : ℕ) (hm : p ∈ V) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (h.prime p hm).1.ne_zero
  have hprod : ∏ p ∈ V, (p : ℚ) ≠ 0 := prod_ne_zero_iff.mpr hp
  have hm : ratio V = ∏ p ∈ V, (((p : ℚ) + 1) / (p : ℚ)) := by
    unfold ratio
    apply prod_congr rfl
    intro p hm
    field_simp [hp p hm]
  rw [hm, prod_div_distrib, div_mul_eq_mul_div₀, (div_eq_iff hprod), mul_comm _ (D : ℚ)]
  have hcast := congrArg (fun n : ℕ => (n : ℚ)) (h.balance hD h2 h3 h5)
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat] using hcast

abbrev StrippedBalance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2 ^ a + 1) * 8192 * ∏ p ∈ R, (p + 1) = 2 ^ a * 10935 * ∏ p ∈ R, p

abbrev ReducedBalance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2 ^ a + 1) * ∏ p ∈ R, (p + 1) = 2 ^ (a - 13) * 3 ^ 7 * 5 ^ 1 * ∏ p ∈ R, p

private theorem no_small_mem {R : Finset ℕ} (hR : ∀ p ∈ R, SimplePrime p)
    {p : ℕ} (hp : p < 7) : p ∉ R := fun hpR => (not_le_of_gt hp) (hR p hpR).2

theorem reduced_of_stripped {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, SimplePrime p) (E : StrippedBalance a R) :
    13 ≤ a ∧ ReducedBalance a R := by
  have E' : 2 ^ 13 * ((2 ^ a + 1) * ∏ p ∈ R, (p + 1)) =
      2 ^ a * 3 ^ 7 * 5 ^ 1 * ∏ p ∈ R, p := by
    convert E using 1 <;> ring
  have h2 := congrArg (fun n : ℕ => n.factorization 2) E'
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    valuation_right (fun p hp => (hR p hp).1)] at h2
  simp [no_small_mem hR (by decide : 2 < 7)] at h2
  have ha : 13 ≤ a := by omega
  refine ⟨ha, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ 13) ?_⟩
  have he : (2 : ℕ) ^ a = 2 ^ 13 * 2 ^ (a - 13) := by
    rw [← pow_add, show 13 + (a - 13) = a by omega]
  conv at E' => rhs; rw [he]
  calc
    _ = _ := E'
    _ = _ := by ring

private theorem seed_small {a : ℕ} (ha : a ≠ 0) (h4 : 4 ∣ a) :
    ¬2 ∣ 2 ^ a + 1 ∧ ¬3 ∣ 2 ^ a + 1 ∧ ¬5 ∣ 2 ^ a + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self _ ha
    omega
  · obtain ⟨k, rfl⟩ := h4
    rw [pow_mul]
    have hmod : (16 ^ k : ℕ) % 3 = 1 := by rw [Nat.pow_mod]; simp
    change ¬ 3 ∣ 16 ^ k + 1
    omega
  · obtain ⟨k, rfl⟩ := h4
    rw [pow_mul]
    have hmod : (16 ^ k : ℕ) % 5 = 1 := by rw [Nat.pow_mod]; simp
    change ¬ 5 ∣ 16 ^ k + 1
    omega

private theorem reduced_budgets {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, SimplePrime p) (E : ReducedBalance a R)
    (ha : a ≠ 0) (h4 : 4 ∣ a) :
    valuationSum 2 R = a - 13 ∧ valuationSum 3 R = 7 ∧ valuationSum 5 R = 1 := by
  obtain ⟨h2, h3, h5⟩ := seed_small ha h4
  have calcVal (q : ℕ) :
      (2 ^ a + 1).factorization q + valuationSum q R =
        (if 2 = q then a - 13 else 0) + (if 3 = q then 7 else 0) +
          (if 5 = q then 1 else 0) + (if q ∈ R then 1 else 0) := by
    have h := congrArg (fun n : ℕ => n.factorization q) E
    rw [valuation_left (Nat.succ_ne_zero _), valuation_right (fun p hp => (hR p hp).1)] at h
    exact h
  exact ⟨by simpa [Nat.factorization_eq_zero_of_not_dvd h2,
                no_small_mem hR (by decide : 2 < 7)] using calcVal 2,
    by simpa [Nat.factorization_eq_zero_of_not_dvd h3,
                no_small_mem hR (by decide : 3 < 7)] using calcVal 3,
    by simpa [Nat.factorization_eq_zero_of_not_dvd h5,
                no_small_mem hR (by decide : 5 < 7)] using calcVal 5⟩

structure SeedSplit (a D : ℕ) (R V W : Finset ℕ) : Prop where
  seed_eq : 2 ^ a + 1 = D * ((2 ^ a + 1) / D)
  union_eq : V ∪ W = R
  disjoint : Disjoint V W
  left : PrimeForest D V
  right : PrimeForest ((2 ^ a + 1) / D) W
  left_reach : ∀ p, p ∈ V ↔ SeedReach D R p
  right_reach : ∀ p, p ∈ W ↔ SeedReach ((2 ^ a + 1) / D) R p
  left_mass : ratio V * (D : ℚ) = 2 ^ valuationSum 2 V * 3 ^ valuationSum 3 V * 5 ^ valuationSum 5 V
  right_mass : ratio W * (↑((2 ^ a + 1) / D : ℕ) : ℚ) =
    2 ^ valuationSum 2 W * 3 ^ valuationSum 3 W * 5 ^ valuationSum 5 W
  two_budget : valuationSum 2 V + valuationSum 2 W = a - 13
  three_budget : valuationSum 3 V + valuationSum 3 W = 7
  five_budget : valuationSum 5 V + valuationSum 5 W = 1

theorem split_of_stripped {a D : ℕ} {R : Finset ℕ}
    (h4 : 4 ∣ a) (hR : ∀ p ∈ R, SimplePrime p)
    (E : StrippedBalance a R) (hd : D ∣ 2 ^ a + 1) :
    ∃ V W : Finset ℕ, SeedSplit a D R V W := by
  obtain ⟨ha, E'⟩ := reduced_of_stripped hR E
  have hn : (2 ^ a + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨hn2, hn3, hn5⟩ := seed_small (by omega : a ≠ 0) h4
  have hseed : 2 ^ a + 1 = D * ((2 ^ a + 1) / D) := (Nat.mul_div_cancel' hd).symm
  have hc : (2 ^ a + 1) / D ∣ 2 ^ a + 1 := ⟨D, hseed.trans (mul_comm _ _)⟩
  obtain ⟨V, W, hVW, hdisj, hV, hW, hVr, hWr⟩ :=
    split_forests (primeForest_of_balance hn hR E') hseed
  obtain ⟨b2, b3, b5⟩ := reduced_budgets hR E' (by omega) h4
  have hsum (q : ℕ) : valuationSum q V + valuationSum q W = valuationSum q R := by
    unfold valuationSum
    rw [← hVW, sum_union hdisj]
  exact ⟨V, W, hseed, hVW, hdisj, hV, hW, hVr, hWr,
    hV.ratio_eq (ne_zero_of_dvd_ne_zero hn hd) (fun h => hn2 (h.trans hd))
      (fun h => hn3 (h.trans hd)) (fun h => hn5 (h.trans hd)),
    hW.ratio_eq (ne_zero_of_dvd_ne_zero hn hc) (fun h => hn2 (h.trans hc))
      (fun h => hn3 (h.trans hc)) (fun h => hn5 (h.trans hc)),
    (hsum 2).trans b2, (hsum 3).trans b3, (hsum 5).trans b5⟩

/-- Each successor-to-prime factor contributes at least one to the mass. -/
theorem ratio_one_le (R : Finset ℕ) : 1 ≤ ratio R := by
  unfold ratio
  apply one_le_prod
  intro p _
  have h : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

private theorem ratio_union {V W : Finset ℕ} (h : Disjoint V W) :
    ratio V * ratio W = ratio (V ∪ W) := by
  simp [ratio, prod_union h]

private structure PacketPartition (ds : List ℕ) (R : Finset ℕ)
    (L : List (ℕ × Finset ℕ)) (W : Finset ℕ) : Prop where
  factors : L.map Prod.fst = ds
  pairwise : L.Pairwise (fun X Y => Disjoint X.2 Y.2)
  subset : ∀ X ∈ L, X.2 ⊆ R
  forests : ∀ X ∈ L, PrimeForest X.1 X.2
  charge : ∀ q, (L.map (fun X => valuationSum q X.2)).sum + valuationSum q W = valuationSum q R
  total_mass : (L.map (fun X => ratio X.2)).prod * ratio W = ratio R

private theorem split_list {S C : ℕ} {R : Finset ℕ}
    (ds : List ℕ) (hR : PrimeForest S R) (hseed : S = ds.prod * C) :
    ∃ (L : List (ℕ × Finset ℕ)) (W : Finset ℕ), PacketPartition ds R L W := by
  induction ds generalizing S R with
  | nil =>
    exact ⟨[], R, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons d ds ih =>
    have hseed' : S = d * (ds.prod * C) := by simpa [mul_assoc] using hseed
    obtain ⟨V, U, hVU, hd, hV, hU, _, _⟩ := split_forests hR hseed'
    obtain ⟨L, W, hL⟩ := ih hU rfl
    have hVR : V ⊆ R := hVU ▸ subset_union_left
    have hUR : U ⊆ R := hVU ▸ subset_union_right
    have hsum (q : ℕ) : valuationSum q V + valuationSum q U = valuationSum q R := by
      simp only [valuationSum, ← hVU, sum_union hd]
    refine ⟨(d, V) :: L, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hL.factors]
    · exact List.pairwise_cons.mpr ⟨fun X hx => hd.mono_right (hL.subset X hx), hL.pairwise⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hx
      · exact hVR
      · exact (hL.subset X hx).trans hUR
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hx
      · exact hV
      · exact hL.forests X hx
    · intro q
      simpa only [List.map_cons, List.sum_cons, Prod.snd, add_assoc, hL.charge q] using hsum q
    · simp only [List.map_cons, List.prod_cons, mul_assoc, hL.total_mass,
        ratio_union hd, hVU]

/-- The requested seed factors, in order, paired with their disjoint prime packets. -/
structure Packets (ds : List ℕ) (R : Finset ℕ) (L : List (ℕ × Finset ℕ)) : Prop where
  factors : L.map Prod.fst = ds
  pairwise : L.Pairwise (fun X Y => Disjoint X.2 Y.2)
  subset : ∀ X ∈ L, X.2 ⊆ R
  forests : ∀ X ∈ L, PrimeForest X.1 X.2
  mass_eq : ∀ X ∈ L, ratio X.2 * (X.1 : ℚ) =
    2 ^ valuationSum 2 X.2 * 3 ^ valuationSum 3 X.2 * 5 ^ valuationSum 5 X.2
  three_budget : (L.map (fun X => valuationSum 3 X.2)).sum ≤ 7
  five_budget : (L.map (fun X => valuationSum 5 X.2)).sum ≤ 1
  mass_bound : (L.map (fun X => ratio X.2)).prod ≤ (10935 / 8192 : ℚ)

theorem packets_of_stripped {a : ℕ} {R : Finset ℕ} (ds : List ℕ)
    (h4 : 4 ∣ a) (hR : ∀ p ∈ R, SimplePrime p) (E : StrippedBalance a R)
    (hd : ds.prod ∣ 2 ^ a + 1) :
    ∃ L : List (ℕ × Finset ℕ), Packets ds R L := by
  obtain ⟨ha, E'⟩ := reduced_of_stripped hR E
  have hn : (2 ^ a + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have ha0 : a ≠ 0 := by omega
  obtain ⟨hn2, hn3, hn5⟩ := seed_small ha0 h4
  obtain ⟨C, hC⟩ := hd
  have hforest := primeForest_of_balance hn hR E'
  obtain ⟨L, W, hL⟩ := split_list ds hforest hC
  obtain ⟨b2, b3, b5⟩ := reduced_budgets hR E' ha0 h4
  refine ⟨L, hL.factors, hL.pairwise, hL.subset, hL.forests, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have hm : X.1 ∈ ds := hL.factors ▸ List.mem_map.mpr ⟨X, hX, rfl⟩
    have hXd : X.1 ∣ 2 ^ a + 1 := by
      rw [hC]
      exact (List.dvd_prod hm).mul_right C
    exact (hL.forests X hX).ratio_eq (ne_zero_of_dvd_ne_zero hn hXd)
      (fun h => hn2 (h.trans hXd)) (fun h => hn3 (h.trans hXd)) (fun h => hn5 (h.trans hXd))
  · have h := hL.charge 3
    omega
  · have h := hL.charge 5
    omega
  · have hratio : ratio R ≤ (10935 / 8192 : ℚ) := by
      have hm := hforest.ratio_eq hn hn2 hn3 hn5
      push_cast at hm
      rw [b2, b3, b5] at hm
      have hp : (2 : ℚ) ^ a = (2 : ℚ) ^ (a - 13) * 8192 := by
        rw [← show (2 : ℚ) ^ 13 = 8192 by norm_num, ← pow_add, show a - 13 + 13 = a by omega]
      apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 8192)).2
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2 : ℚ) ^ a + 1)).1
      calc
        ratio R * 8192 * ((2 : ℚ) ^ a + 1) =
            8192 * (ratio R * ((2 : ℚ) ^ a + 1)) := by ring
        _ = 10935 * (2 : ℚ) ^ a := by rw [hm, hp]; ring
        _ ≤ 10935 * ((2 : ℚ) ^ a + 1) := by linarith
    set M := (L.map (fun X => ratio X.2)).prod
    have hM : 0 ≤ M := List.prod_nonneg (by
      intro m hm
      obtain ⟨X, _, rfl⟩ := List.mem_map.mp hm
      exact (by norm_num : (0 : ℚ) ≤ 1).trans (ratio_one_le X.2))
    calc
      M = M * 1 := (mul_one M).symm
      _ ≤ M * ratio W := mul_le_mul_of_nonneg_left (ratio_one_le W) hM
      _ = ratio R := hL.total_mass
      _ ≤ 10935 / 8192 := hratio

def fixed : Finset ℕ := {5, 7, 17, 67, 83, 331, 661}

abbrev FullBalance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p)

/-- The seven-prime cancellation from desk note #206510. -/
theorem strip_fixed {a : ℕ} {P : Finset ℕ} (hF : fixed ⊆ P) (E : FullBalance a P) :
    StrippedBalance a (P \ fixed) := by
  have hsplitF := prod_sdiff hF (f := fun p : ℕ => p + 1)
  have hsplitG := prod_sdiff hF (f := fun p : ℕ => p)
  have hF1 : (∏ p ∈ fixed, (p + 1)) = (1084670963712 : ℕ) := by decide +kernel
  have hF2 : (∏ p ∈ fixed, p) = (723934566845 : ℕ) := by decide +kernel
  unfold FullBalance at E
  rw [← hsplitF, ← hsplitG, hF1, hF2, pow_succ] at E
  apply Nat.eq_of_mul_eq_mul_left (show (0 : ℕ) < 23455479965778 by decide)
  calc
    _ = (2 ^ a + 1) * (1 + 3 ^ 11) * ((∏ p ∈ P \ fixed, (p + 1)) * 1084670963712) := by ring
    _ = (2 ^ a * 2 * 3 ^ 11) * ((∏ p ∈ P \ fixed, p) * 723934566845) := E
    _ = _ := by ring

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)

theorem stripped_of_full {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (E : FullBalance a P) :
    fixed ⊆ P ∧ (∀ p ∈ P \ fixed, SimplePrime p) ∧ StrippedBalance a (P \ fixed) := by
  obtain ⟨step, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E
  have h6 := E1052Strip.forced_fixed step seed
  have h5 := ElevenLeaves.five_in_simple_primes hP h3P E
  have hF : fixed ⊆ P := insert_subset h5 h6
  refine ⟨hF, ?_, strip_fixed hF E⟩
  intro p hp
  obtain ⟨hpP, hn⟩ := mem_sdiff.mp hp
  obtain ⟨hprime, hp2⟩ := hP p hpP
  have hp3 : p ≠ 3 := fun e => h3P (e ▸ hpP)
  have hp5 : p ≠ 5 := fun e => hn (by simp [e, fixed])
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
  have hpge := hprime.two_le
  exact ⟨hprime, by omega⟩

theorem packets_of_full {a : ℕ} {P : Finset ℕ} (ds : List ℕ) (h4 : 4 ∣ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : FullBalance a P) (hd : ds.prod ∣ 2 ^ a + 1) :
    ∃ L : List (ℕ × Finset ℕ), Packets ds (P \ fixed) L := by
  obtain ⟨_, hR, hE⟩ := stripped_of_full hP h3P E
  exact packets_of_stripped ds h4 hR hE hd

def simpleSupport (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({3} : Finset ℕ))

theorem packets_of_unitary {n : ℕ} (ds : List ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (h4 : 4 ∣ padicValNat 2 n) (hd : ds.prod ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ L : List (ℕ × Finset ℕ), Packets ds (simpleSupport n \ fixed) L := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hiff p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at hE
  exact packets_of_full ds h4 hP (by simp [simpleSupport]) hE hd

end ElevenForest


/- Dyadic transitions adapted from the exponent-five F24 work, commit 0f8e3ab. -/
namespace ElevenPackets
theorem complement_identity (x n k : ℕ) (hk : Odd k) :
    ((x^(n*k)+1)/(x^n+1)) * (x^n+1) = x^(n*k)+1 := by
  have hd : x^n+1 ∣ x^(n*k)+1 := by
    simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (x^n) 1
  exact Nat.div_mul_cancel hd

/-- Relative normalization for a geometric quotient, including a singleton factor. -/
theorem geometric_bounds {x m n Q : ℕ} (hx : 1000 ≤ x) (hn : 0 < n) (hmn : n ≤ m)
    (hQ : Q*(x^n+1) = x^m+1) :
    let l : ℚ := (x:ℚ)^(m-n)
    (99/100)*l < (Q:ℚ) ∧ (Q:ℚ) < (101/100)*l := by
  dsimp
  let N : ℚ := (x:ℚ)^n
  let M : ℚ := (x:ℚ)^m
  let l : ℚ := (x:ℚ)^(m-n)
  have hx' : (1000:ℚ) ≤ x := by exact_mod_cast hx
  have hN : (1000:ℚ) ≤ N := hx'.trans (le_self_pow₀ (by linarith) hn.ne')
  have hM : (1000:ℚ) ≤ M := hx'.trans (le_self_pow₀ (by linarith) (ne_of_gt (hn.trans_le hmn)))
  have hl : 0 < l := by dsimp [l]; positivity
  have hpos : 0 < N+1 := by linarith
  have hLead : l*N = M := by simp [l, N, M, ← pow_add, Nat.sub_add_cancel hmn]
  have hRat : (Q:ℚ)*(N+1) = M+1 := by
    dsimp [N, M]
    exact_mod_cast hQ
  change (99/100)*l < (Q:ℚ) ∧ (Q:ℚ) < (101/100)*l
  constructor
  · apply (mul_lt_mul_iff_left₀ hpos).mp
    rw [hRat]
    calc
      (99/100)*l*(N+1) = l*((99/100)*(N+1)) := by ring
      _ ≤ l*N := mul_le_mul_of_nonneg_left (by linarith) hl.le
      _ = M := hLead
      _ < M+1 := by linarith
  · apply (mul_lt_mul_iff_left₀ hpos).mp
    rw [hRat]
    calc
      M+1 < (101/100)*M := by linarith
      _ = ((101/100)*l)*N := by rw [← hLead]; ring
      _ ≤ ((101/100)*l)*(N+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem geometric_inverse_bounds {x p Q : ℕ} (hx : 1000 ≤ x) (hP : 3 ≤ p)
    (hQ : Q*(x+1) = x^p+1) :
    let A : ℚ := (x:ℚ)^(p-1)/(Q:ℚ)
    1+(99/100)/(x:ℚ) < A ∧ A < 1+1/(x:ℚ) := by
  dsimp
  let X : ℚ := x
  let C : ℚ := Q
  let L : ℚ := X^(p-1)
  have hx' : (1000:ℚ) ≤ X := by
    change (1000:ℚ) ≤ (x:ℚ)
    exact_mod_cast hx
  have hx0 : 0 < X := by linarith
  have hL : X^2 ≤ L := pow_le_pow_right₀ (by linarith) (by omega)
  have hLX : X*L = X^p := by
    rw [mul_comm, show L = X^(p-1) from rfl, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hC : C*(X+1) = X^p+1 := by
    dsimp [C, X]
    exact_mod_cast hQ
  have hC0 : 0 < C := by
    by_contra! h
    have hnon := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ X+1)
    rw [hC] at hnon
    have : 0 < X^p := pow_pos hx0 _
    linarith
  have hDen : 0 < X*L+1 := by positivity
  have hA : L/C = 1+(L-1)/(X*L+1) := by
    have hc := hC
    rw [← hLX] at hc
    calc
      L/C = (L*(X+1))/(X*L+1) := by
        apply (div_eq_div_iff hC0.ne' hDen.ne').2
        rw [← hc]
        ring
      _ = ((X*L+1)+(L-1))/(X*L+1) := by congr 1; ring
      _ = _ := by rw [add_div, div_self hDen.ne']
  change 1+(99/100)/X < L/C ∧ L/C < 1+1/X
  rw [hA]
  constructor
  · apply add_lt_add_right
    apply (div_lt_div_iff₀ hx0 hDen).mpr
    have hXL : X*X^2 ≤ X*L := mul_le_mul_of_nonneg_left hL hx0.le
    have hSmall : X + (99/100) < X*X^2/100 := by
      nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg X),
        mul_le_mul_of_nonneg_left hx' hx0.le]
    nlinarith
  · apply add_lt_add_right
    apply (div_lt_div_iff₀ hDen hx0).mpr
    nlinarith

/-- The reciprocal normalization a neutral prime-index component would realize. -/
private lemma le_scale {v j h : ℕ} (hle : v+j ≤ h) :
    (2:ℚ)^v * 2^j ≤ 2^h := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hle


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem possible_charges {v h c e : ℕ} (hc : c ≤ 7) (he : e ≤ 1)
    (hl : (99/100:ℚ)*2^h < 2^v * 3^c * 5^e)
    (hu : (2:ℚ)^v * 3^c * 5^e < (27/20)*2^h) :
    (e=0 ∧ (c=0 ∨ c=2 ∨ c=4 ∨ c=7)) ∨ (e=1 ∧ (c=0 ∨ c=3 ∨ c=5 ∨ c=7)) := by
  have h3lo : 1 ≤ (3:ℚ)^c := one_le_pow₀ (by norm_num)
  have h5lo : 1 ≤ (5:ℚ)^e := one_le_pow₀ (by norm_num)
  have h3hi : (3:ℚ)^c ≤ 3^7 := pow_le_pow_right₀ (by norm_num) hc
  have h5hi : (5:ℚ)^e ≤ 5^1 := pow_le_pow_right₀ (by norm_num) he
  have hvh : v ≤ h := by
    by_contra! H
    have hhv := le_scale (v:=h) (j:=1) (h:=v) (by omega)
    have hp := pow_pos (by norm_num : (0:ℚ)<2) h
    have H' : (2:ℚ)^v ≤ 2^v * 3^c * 5^e := by
      exact (le_mul_of_one_le_right (by positivity) h3lo).trans
        (le_mul_of_one_le_right (by positivity) h5lo)
    norm_num at hhv
    linarith
  let k := h-v
  have hk : h = v+k := by dsimp [k]; omega
  rw [hk,pow_add] at hl hu
  have hL : (99/100:ℚ)*2^k < 3^c * 5^e := by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^v)).mp
    all_goals linarith only [hl]
  have hU : 3^c * 5^e < (27/20:ℚ)*2^k := by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^v)).mp
    all_goals linarith only [hu]
  have bound : k ≤ 13 := by
    by_contra! H
    have := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 14 ≤ k by omega)
    have hh : (3:ℚ)^c * 5^e ≤ 3^7 * 5^1 := by gcongr
    norm_num at this hh
    linarith
  have check : ∀ (c : Fin 8) (e : Fin 2) (k : Fin 14),
      99*2^k.val < 100*3^c.val*5^e.val →
      20*3^c.val*5^e.val < 27*2^k.val →
      (e.val=0 ∧ (c.val=0 ∨ c.val=2 ∨ c.val=4 ∨ c.val=7)) ∨
      (e.val=1 ∧ (c.val=0 ∨ c.val=3 ∨ c.val=5 ∨ c.val=7)) := by decide
  exact check ⟨c, by omega⟩ ⟨e, by omega⟩ ⟨k, by omega⟩
    (by exact_mod_cast (show (99:ℚ)*2^k < 100*3^c*5^e by linarith only [hL]))
    (by exact_mod_cast (show (20:ℚ)*3^c*5^e < 27*2^k by linarith only [hU]))

end ElevenPackets
/-! Bounds for packets whose successor products carry no power of three. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B B_step B_anti)

private theorem eleven_mass_le_caps {D K : ℕ} {N P : Finset ℕ}
    (hD : 0 < D) (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : D * (∏ p ∈ P, (p + 1)) = K * (∏ p ∈ P, p))
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ Q ⊆ P, (∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (K : ℚ) / D ≤ ∏ q ∈ Q, β q := by
  have E' : (2 ^ (0 : ℕ) + 1) * D * (∏ p ∈ P, (p + 1)) =
      2 ^ (0 + 1 : ℕ) * K * (∏ p ∈ P, p) := by
    calc
      _ = 2 * (D * (∏ p ∈ P, (p + 1))) := by ring
      _ = _ := by rw [E]; ring
  obtain ⟨Q, hQP, hQ, hcap⟩ :=
    master_gen (fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2; omega⟩)
      hK hK0 E' β hB (fun p hp c hc hd _ hne => hstep p hp c hc hd hne)
  refine ⟨Q, hQP, hQ, ?_⟩
  have hscaled : (1 : ℚ) ≤ ((D : ℚ) / K) * ∏ q ∈ Q, β q := by
    rw [pow_zero, div_one, show (1 : ℚ) + 1 = 2 by norm_num, mul_assoc] at hcap
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℚ) < 2)).mp
    simpa only [mul_one] using hcap
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  apply (div_le_iff₀ hDq).mpr
  calc
    (K : ℚ) = (K : ℚ) * 1 := (mul_one _).symm
    _ ≤ (K : ℚ) * (((D : ℚ) / K) * ∏ q ∈ Q, β q) :=
      mul_le_mul_of_nonneg_left hscaled hKq.le
    _ = _ := by field_simp <;> ring

private theorem eleven_neutral_mass_le_caps {D v : ℕ} {P : Finset ℕ}
    (hD : 0 < D) (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p)
    (E : D * (∏ p ∈ P, (p + 1)) = 2 ^ v * (∏ p ∈ P, p))
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ Q ⊆ P, (∀ q ∈ Q, ∀ c : ℕ, c.Prime → c ≠ 2 → ¬c ∣ q + 1) ∧
      (2 : ℚ) ^ v / D ≤ ∏ q ∈ Q, β q := by
  have hK (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 ^ v) : q ∈ ({2} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨Q, hQP, hQ, hcap⟩ := eleven_mass_le_caps hD hP hK (by positivity) E β hB hstep
  exact ⟨Q, hQP, fun q hq c hc hc2 hd => hc2 (mem_singleton.mp (hQ q hq c hc hc2 hd)),
    by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcap⟩

private theorem eleven_neutral_prime_mod_three {D v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p)
    (E : D * (∏ p ∈ P, (p + 1)) = 2 ^ v * (∏ p ∈ P, p)) :
    ∀ p ∈ P, p % 3 = 1 := by
  have hP3 (p : ℕ) (hp : p ∈ P) : ¬3 ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h
    have := (hP p hp).2
    omega
  intro p hp
  have hn : ¬3 ∣ p + 1 := by
    intro hd
    have h := (dvd_prod_of_mem (fun q => q + 1) hp).mul_left D
    have hd' := hd.trans h
    rw [E] at hd'
    rcases Nat.prime_three.dvd_mul.mp hd' with hpow | hprod
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)
    · obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
      exact hP3 q hq hdiv
  have hnp := hP3 p hp
  omega

private theorem eleven_neutral_leaf_shape {L q : ℕ} (hEven : Even L) (hbig : 2 ^ L < 2 * q)
    (hmod : q % 3 = 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬c ∣ q + 1) :
    q = 2 * 2 ^ L - 1 ∨ ∃ j, q + 1 = 2 ^ (L + 3 + 2 * j) := by
  obtain ⟨k, hk⟩ : ∃ k, q + 1 = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
      (fun {c} hc hd => by by_contra h; exact hleaf c hc h hd)⟩
  have hkL : L ≤ k := by
    by_contra h
    have hk' := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : k + 1 ≤ L)
    rw [pow_succ, ← hk] at hk'
    omega
  have hOdd : Odd k := by
    by_contra hn
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hn
    have hpow : (2 ^ k : ℕ) % 3 = 1 := by
      rw [ht, pow_add, ← mul_pow, Nat.pow_mod]
      simp
    omega
  by_cases hs : k = L + 1
  · left
    rw [hs, pow_succ] at hk
    omega
  · right
    obtain ⟨l, hl⟩ := hEven
    obtain ⟨j, hj⟩ := hOdd
    have hshape : k = L + 3 + 2 * ((k - (L + 3)) / 2) := by omega
    exact ⟨_, hk.trans (congrArg (fun m : ℕ => 2 ^ m) hshape)⟩

private theorem eleven_one_sub_sum_le_prod {Q : Finset ℕ} (f : ℕ → ℚ)
    (h0 : ∀ q ∈ Q, 0 ≤ f q) (h1 : ∀ q ∈ Q, f q ≤ 1) :
    1 - (∑ q ∈ Q, f q) ≤ ∏ q ∈ Q, (1 - f q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [sum_insert hq, prod_insert hq]
    have ih' := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    have hs : (0 : ℚ) ≤ ∑ j ∈ T, f j := sum_nonneg (fun j hj => h0 j (mem_insert_of_mem hj))
    have hq0 := h0 q (mem_insert_self _ _)
    have hq1 := h1 q (mem_insert_self _ _)
    calc
      _ ≤ (1 - f q) * (1 - ∑ j ∈ T, f j) := by nlinarith [mul_nonneg hq0 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hq1)

private theorem eleven_geometric_quarter_le (J : Finset ℕ) :
    ∑ j ∈ J, (1 / 4 : ℚ) ^ j ≤ 4 / 3 := by
  have hsum (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℚ) ^ j =
      (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hsub : J ⊆ range (J.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ range (J.sup id + 1), (1 / 4 : ℚ) ^ j :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by rw [hsum]; linarith [show (0 : ℚ) ≤ (1 / 4 : ℚ) ^ (J.sup id + 1) by positivity]

private theorem eleven_tail_caps {L : ℕ} {Q : Finset ℕ} (hL : 6 ≤ L)
    (hQ : ∀ q ∈ Q, 2 ≤ q)
    (hshape : ∀ q ∈ Q, ∃ j, q + 1 = 2 ^ (L + 3 + 2 * j)) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 + (42 / 125 : ℚ) / (2 : ℚ) ^ L := by
  classical
  let Y : ℚ := 2 ^ L
  have hY : 64 ≤ Y := by
    calc (64 : ℚ) = 2 ^ (6 : ℕ) := by norm_num
         _ ≤ Y := pow_le_pow_right₀ (by norm_num) hL
  have hYpos : 0 < Y := by linarith
  let idx (q : {q // q ∈ Q}) := Classical.choose (hshape q.1 q.2)
  have hidx (q : {q // q ∈ Q}) : q.1 + 1 = 2 ^ (L + 3 + 2 * idx q) :=
    Classical.choose_spec (hshape q.1 q.2)
  have hinj : Function.Injective idx := by
    intro p q h
    apply Subtype.ext
    have hp := hidx p
    rw [h] at hp
    exact Nat.add_right_cancel (hp.trans (hidx q).symm)
  let J := Q.attach.image idx
  have hsum : (∑ q ∈ Q, (2 : ℚ) / ((q : ℚ) + 1)) ≤ 1 / (3 * Y) := by
    calc
      _ = ∑ q ∈ Q.attach, (2 : ℚ) / ((q.1 : ℚ) + 1) :=
        (sum_attach Q (fun q : ℕ => (2 : ℚ) / ((q : ℚ) + 1))).symm
      _ = ∑ q ∈ Q.attach, (1 / (4 * Y)) * (1 / 4 : ℚ) ^ idx q := by
        apply sum_congr rfl
        intro q _
        have hq : (q.1 : ℚ) + 1 = (2 : ℚ) ^ (L + 3 + 2 * idx q) := by exact_mod_cast hidx q
        rw [hq, pow_add, pow_add, pow_mul, div_pow, one_pow]
        norm_num
        dsimp only [Y]
        field_simp <;> ring
      _ = ∑ j ∈ J, (1 / (4 * Y)) * (1 / 4 : ℚ) ^ j := by
        rw [show J = Q.attach.image idx from rfl, sum_image hinj.injOn]
      _ = (1 / (4 * Y)) * ∑ j ∈ J, (1 / 4 : ℚ) ^ j := by rw [mul_sum]
      _ ≤ (1 / (4 * Y)) * (4 / 3) := mul_le_mul_of_nonneg_left (eleven_geometric_quarter_le J)
        (by positivity)
      _ = _ := by field_simp <;> ring
  have hden q (hq : q ∈ Q) : (2 : ℚ) ≤ q := by exact_mod_cast hQ q hq
  have hprod := eleven_one_sub_sum_le_prod (Q := Q) (fun q => (2 : ℚ) / ((q : ℚ) + 1))
    (fun _ _ => by positivity)
    (fun q hq => (div_le_iff₀ (by positivity)).mpr (by linarith [hden q hq]))
  have hbase : (0 : ℚ) < 1 - 1 / (3 * Y) := by
    have hb : (1 : ℚ) / (3 * Y) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hprod' : 1 - 1 / (3 * Y) ≤ ∏ q ∈ Q, (1 - 2 / ((q : ℚ) + 1)) :=
    (sub_le_sub_left hsum 1).trans hprod
  calc
    _ = 1 / (∏ q ∈ Q, (1 - 2 / ((q : ℚ) + 1))) := by
      rw [one_div, ← prod_inv_distrib]
      apply prod_congr rfl
      intro q hq
      have hpos := hden q hq
      have he : 1 - 2 / ((q : ℚ) + 1) = ((q : ℚ) - 1) / ((q : ℚ) + 1) := by
        field_simp <;> ring
      rw [he, inv_div]
    _ ≤ 1 / (1 - 1 / (3 * Y)) := one_div_le_one_div_of_le hbase hprod'
    _ = 1 + 1 / (3 * Y - 1) := by
      have ht : 1 - 1 / (3 * Y) = (3 * Y - 1) / (3 * Y) := by field_simp <;> ring
      rw [ht, one_div, inv_div]
      have hpos : (0 : ℚ) < 3 * Y - 1 := by linarith
      field_simp <;> ring
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 3 * Y - 1) hYpos]
      linarith

/-- If the first possible leaf is absent, all leaf caps come from the geometric tail. -/
theorem eleven_neutral_mass_no_first_leaf {L D v : ℕ} {P : Finset ℕ}
    (hL : 6 ≤ L) (hEven : Even L) (hD : 0 < D)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p) (hLarge : ∀ p ∈ P, 2 ^ L < 2 * p)
    (E : D * (∏ p ∈ P, (p + 1)) = 2 ^ v * (∏ p ∈ P, p))
    (hNoLeaf : 2 * 2 ^ L - 1 ∉ P) :
    (2 : ℚ) ^ v / D < 1 + (9 / 10 : ℚ) / (2 : ℚ) ^ L := by
  obtain ⟨Q, hQP, hQ, hcap⟩ := eleven_neutral_mass_le_caps hD hP E
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (fun q hq => ⟨one_add_le_B (hP q hq).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ h => (h rfl).elim)
  refine hcap.trans_lt ((eleven_tail_caps hL (fun q hq => (hP q (hQP hq)).1.two_le) ?_).trans_lt ?_)
  · intro q hq
    have hp := hQP hq
    rcases eleven_neutral_leaf_shape hEven (hLarge q hp) (eleven_neutral_prime_mod_three hP E q hp)
        (hQ q hq) with he | ht
    · exact (hNoLeaf (he ▸ hp)).elim
    · exact ht
  · have hpos : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
    have hco : (42 / 125 : ℚ) < 9 / 10 := by norm_num
    exact add_lt_add_right (div_lt_div_of_pos_right hco hpos) _


/- Append after the ElevenForest, ElevenPackets and neutral-leaf helpers. -/

namespace ElevenFixedLevel

open scoped BigOperators
open ElevenForest
open ElevenPackets (possible_charges geometric_bounds complement_identity)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

def δ : ℚ := 1 / (2 : ℚ)^220

def NarrowExclusion (c e : ℕ) (T : ℚ) : Prop :=
  ∀ (D : ℕ) (V : Finset ℕ), PrimeForest D V → Disjoint V fixed →
    valuationSum 3 V = c → valuationSum 5 V = e →
    ratio V*(D:ℚ) = 2^valuationSum 2 V*3^c*5^e →
    T*(1-δ) < ratio V → ratio V < T*(1+δ) → False

private theorem strip_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ R : Finset ℕ, (∀ p ∈ R, SimplePrime p) ∧ Disjoint R fixed ∧
      StrippedBalance (padicValNat 2 n) R := by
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
  obtain ⟨hP, hE⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at hE
  change FullBalance (padicValNat 2 n) (simpleSupport n) at hE
  obtain ⟨_, hR, hB⟩ := stripped_of_full hP (by simp [simpleSupport]) hE
  exact ⟨_, hR, Finset.disjoint_left.mpr fun p hp hp' => (Finset.mem_sdiff.mp hp).2 hp', hB⟩

private theorem joined_mass {a D : ℕ} {R V W : Finset ℕ}
    (ha : 13 ≤ a) (S : SeedSplit a D R V W) : ratio V * ratio W ≤ (10935/8192 : ℚ) := by
  have hSeed : (2:ℚ)^a+1 = (D:ℚ)*((2^a+1)/D:ℕ) := by exact_mod_cast S.seed_eq
  have hLedger : ratio V * ratio W * ((2:ℚ)^a+1) = 2^(a-13)*10935 := by
    calc
      _ = (ratio V*(D:ℚ))*(ratio W*((2^a+1)/D:ℕ)) := by rw [hSeed]; ring
      _ = (2:ℚ)^(valuationSum 2 V + valuationSum 2 W) *
          3^(valuationSum 3 V + valuationSum 3 W) * 5^(valuationSum 5 V + valuationSum 5 W) := by
        rw [S.left_mass, S.right_mass, pow_add, pow_add, pow_add]
        ring
      _ = _ := by rw [S.two_budget, S.three_budget, S.five_budget]; norm_num <;> ring
  have hPow : (2:ℚ)^a = 2^(a-13)*8192 := by
    rw [← show (2:ℚ)^13 = 8192 by norm_num, ← pow_add, show a-13+13=a by omega]
  have hDen : 0 < (2:ℚ)^a+1 := by positivity
  apply (mul_le_mul_iff_left₀ hDen).mp
  rw [hLedger, hPow]
  linarith

private theorem scalar_band {D h v c e : ℕ} {M : ℚ}
    (hM : 1 ≤ M) (hMb : M ≤ 10935/8192)
    (hLo : (99/100:ℚ)*2^h < D) (hHi : (D:ℚ) < (101/100)*2^h)
    (hEq : M * (D:ℚ) = 2^v*3^c*5^e) :
    (99/100:ℚ)*2^h < 2^v*3^c*5^e ∧ (2:ℚ)^v*3^c*5^e < (27/20)*2^h := by
  have hPow : 0 < (2:ℚ)^h := by positivity
  have hD : 0 < (D:ℚ) := (mul_pos (by norm_num) hPow).trans hLo
  rw [← hEq]
  constructor
  · exact hLo.trans_le (le_mul_of_one_le_left hD.le hM)
  · calc
      _ < M*((101/100)*2^h) := mul_lt_mul_of_pos_left hHi (by linarith)
      _ ≤ (10935/8192:ℚ)*((101/100)*2^h) := mul_le_mul_of_nonneg_right hMb (by positivity)
      _ < _ := by nlinarith only [hPow]

private theorem lock_scale {v h d : ℕ} {T : ℚ} (hT₁ : 1 ≤ T) (hT₂ : T ≤ 27/20)
    (hLo : (99/100:ℚ)*2^h < T*2^(v+d)) (hHi : T*2^(v+d) < (27/20:ℚ)*2^h) :
    v+d = h := by
  rcases lt_trichotomy (v+d) h with hlt | heq | hgt
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show v+d+1 ≤ h by omega)
    rw [pow_succ] at hp
    have hh : T*(2:ℚ)^(v+d) ≤ (27/20)*(2:ℚ)^(v+d) :=
      mul_le_mul_of_nonneg_right hT₂ (by positivity)
    have hz : 0 < (2:ℚ)^(v+d) := by positivity
    nlinarith only [hLo, hp, hh, hz]
  · exact heq
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show h+1 ≤ v+d by omega)
    rw [pow_succ] at hp
    have hh : (2:ℚ)^(v+d) ≤ T*2^(v+d) := le_mul_of_one_le_left (by positivity) hT₁
    have hz : 0 < (2:ℚ)^h := by positivity
    nlinarith only [hHi, hp, hh, hz]

private theorem exact_mass {D v h d c e : ℕ} {M T : ℚ} (hD : 0 < (D:ℚ))
    (hT₁ : 1 ≤ T) (hT₂ : T ≤ 27/20) (hn : (3:ℚ)^c*5^e = T*2^d)
    (hLo : (99/100:ℚ)*2^h < 2^v*3^c*5^e) (hHi : (2:ℚ)^v*3^c*5^e < (27/20)*2^h)
    (hB : M*(D:ℚ) = 2^v*3^c*5^e) :
    v+d=h ∧ M = T*((2:ℚ)^h/D) := by
  have hh : (2:ℚ)^v*3^c*5^e = T*2^(v+d) := by
    rw [mul_assoc, hn, pow_add]
    ring
  rw [hh] at hLo hHi hB
  have he := lock_scale hT₁ hT₂ hLo hHi
  rw [he] at hB
  exact ⟨he, by rw [← mul_div_assoc, eq_div_iff hD.ne']; exact hB⟩

private theorem band_exclusion {D h : ℕ} {V : Finset ℕ}
    (hV : PrimeForest D V) (hF : Disjoint V fixed) (hM : ratio V ≤ 10935/8192)
    (hB : ratio V*(D:ℚ) = 2^valuationSum 2 V*3^valuationSum 3 V*5^valuationSum 5 V)
    (hLo : (99/100:ℚ)*2^h < D) (hHi : (D:ℚ) < (101/100)*2^h)
    (hInvLo : 1-δ < (2:ℚ)^h/D) (hInvHi : (2:ℚ)^h/D < 1+δ)
    {c e d : ℕ} {T : ℚ} (hT₁ : 1 ≤ T) (hT₂ : T ≤ 27/20) (hn : (3:ℚ)^c*5^e = T*2^d)
    (exclude : NarrowExclusion c e T)
    (hc : valuationSum 3 V = c) (he : valuationSum 5 V = e) : False := by
  have hD : 0 < (D:ℚ) := (mul_pos (by norm_num) (by positivity)).trans hLo
  obtain ⟨hblo, hbhi⟩ := scalar_band (ratio_one_le V) hM hLo hHi hB
  rw [hc, he] at hblo hbhi hB
  obtain ⟨_, hRatio⟩ := exact_mass hD hT₁ hT₂ hn hblo hbhi hB
  apply exclude D V hV hF hc he hB
  · rw [hRatio]
    exact mul_lt_mul_of_pos_left hInvLo (by linarith)
  · rw [hRatio]
    exact mul_lt_mul_of_pos_left hInvHi (by linarith)

private theorem base_inverse {X : ℚ} (hX : 0 < X) (hX' : 1/X < δ) :
    1-δ < X/(X+1) ∧ X/(X+1) < 1+δ := by
  have hd : 0 < δ := by unfold δ; positivity
  have hdx : 1 < δ*X := (div_lt_iff₀ hX).mp hX'
  have hden : 0 < X+1 := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith [mul_pos hd hX]

private theorem prime_factors_leaf {L d : ℕ} (hd : 1 < d) (hd' : d < L+1) (hdiv : d ∣ L+1) :
    ¬ (2*2^L-1:ℕ).Prime := by
  rw [← pow_succ']
  intro hp
  have H := (Nat.prime_of_pow_sub_one_prime (by omega : L+1 ≠ 1) hp).2
  have he := (H.dvd_iff_eq hd.ne').mp hdiv
  omega

private structure Packet (D h : ℕ) (V : Finset ℕ) : Prop where
  forest : PrimeForest D V
  disj : Disjoint V fixed
  upper : ratio V ≤ 10935/8192
  balance : ratio V*(D:ℚ) = 2^valuationSum 2 V*3^valuationSum 3 V*5^valuationSum 5 V
  lo : (99/100:ℚ)*2^h < D
  hi : (D:ℚ) < (101/100)*2^h
  invLo : 1-δ < (2:ℚ)^h/D
  invHi : (2:ℚ)^h/D < 1+δ

/- Insert inside ElevenFixedLevel immediately after the Packet declaration. -/

/-- A four-three-charge packet and a complementary one-five packet cannot
both have their normalized masses if the forests are disjoint. -/
def PairExclusion : Prop :=
  ∀ (D E : ℕ) (V W : Finset ℕ), PrimeForest D V → PrimeForest E W →
    Disjoint V fixed → Disjoint W fixed → Disjoint V W →
    valuationSum 3 V = 4 → valuationSum 5 V = 0 →
    valuationSum 3 W = 3 → valuationSum 5 W = 1 →
    ratio V * (D : ℚ) = 2 ^ valuationSum 2 V * 3 ^ (4 : ℕ) * 5 ^ (0 : ℕ) →
    ratio W * (E : ℚ) = 2 ^ valuationSum 2 W * 3 ^ (3 : ℕ) * 5 ^ (1 : ℕ) →
    (81 / 64 : ℚ) * (1 - δ) < ratio V → ratio V < (81 / 64 : ℚ) * (1 + δ) →
    (135 / 128 : ℚ) * (1 - δ) < ratio W → ratio W < (135 / 128 : ℚ) * (1 + δ) →
    False

private theorem Packet.narrow_window {D h : ℕ} {V : Finset ℕ} (P : Packet D h V)
    {c e d : ℕ} {T : ℚ} (hT₁ : 1 ≤ T) (hT₂ : T ≤ 27 / 20)
    (hScale : (3 : ℚ) ^ c * 5 ^ e = T * 2 ^ d)
    (hc : valuationSum 3 V = c) (he : valuationSum 5 V = e) :
    T * (1 - δ) < ratio V ∧ ratio V < T * (1 + δ) := by
  have hD : 0 < (D : ℚ) := (mul_pos (by norm_num) (by positivity)).trans P.lo
  have hBalance := P.balance
  obtain ⟨hLo, hHi⟩ := scalar_band (ratio_one_le V) P.upper P.lo P.hi hBalance
  rw [hc, he] at hLo hHi hBalance
  obtain ⟨_, hRatio⟩ := exact_mass hD hT₁ hT₂ hScale hLo hHi hBalance
  rw [hRatio]
  exact ⟨mul_lt_mul_of_pos_left P.invLo (by linarith),
    mul_lt_mul_of_pos_left P.invHi (by linarith)⟩

private theorem Packet.pair_conflict {D E h k : ℕ} {V W : Finset ℕ}
    (P : Packet D h V) (Q : Packet E k W) (hDisjoint : Disjoint V W)
    (excludePair : PairExclusion)
    (hV₃ : valuationSum 3 V = 4) (hV₅ : valuationSum 5 V = 0)
    (hW₃ : valuationSum 3 W = 3) (hW₅ : valuationSum 5 W = 1) : False := by
  obtain ⟨hVLo, hVHi⟩ := P.narrow_window (T := 81 / 64) (d := 6)
    (by norm_num) (by norm_num) (by norm_num) hV₃ hV₅
  obtain ⟨hWLo, hWHi⟩ := Q.narrow_window (T := 135 / 128) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) hW₃ hW₅
  have hVBalance := P.balance
  have hWBalance := Q.balance
  rw [hV₃, hV₅] at hVBalance
  rw [hW₃, hW₅] at hWBalance
  exact excludePair D E V W P.forest Q.forest P.disj Q.disj hDisjoint
    hV₃ hV₅ hW₃ hW₅ hVBalance hWBalance hVLo hVHi hWLo hWHi

private theorem Packet.charges {D h : ℕ} {V : Finset ℕ} (P : Packet D h V)
    (hc : valuationSum 3 V ≤ 7) (he : valuationSum 5 V ≤ 1)
    (no₂ : NarrowExclusion 2 0 (9/8)) (no₄ : valuationSum 3 V = 4 → valuationSum 5 V = 0 → False)
    (no₅ : NarrowExclusion 0 1 (5/4)) :
    (valuationSum 5 V = 0 ∧ (valuationSum 3 V = 0 ∨ valuationSum 3 V = 7)) ∨
      (valuationSum 5 V = 1 ∧ (valuationSum 3 V = 3 ∨ valuationSum 3 V = 5 ∨ valuationSum 3 V = 7)) := by
  obtain ⟨hlo, hhi⟩ := scalar_band (ratio_one_le V) P.upper P.lo P.hi P.balance
  have hc' := possible_charges hc he hlo hhi
  have no₂' (c : valuationSum 3 V = 2) (e : valuationSum 5 V = 0) : False :=
    band_exclusion P.forest P.disj P.upper P.balance P.lo P.hi P.invLo P.invHi
      (by norm_num) (by norm_num) (d := 3) (by norm_num) no₂ c e
  have no₅' (c : valuationSum 3 V = 0) (e : valuationSum 5 V = 1) : False :=
    band_exclusion P.forest P.disj P.upper P.balance P.lo P.hi P.invLo P.invHi
      (by norm_num) (by norm_num) (d := 2) (by norm_num) no₅ c e
  rcases hc' with ⟨e,c|c|c|c⟩ | ⟨e,c|cs⟩
  · exact Or.inl ⟨e, Or.inl c⟩
  · exact (no₂' c e).elim
  · exact (no₄ c e).elim
  · exact Or.inl ⟨e, Or.inr c⟩
  · exact (no₅' c e).elim
  · exact Or.inr ⟨e, cs⟩

private theorem Packet.neutral_mass {D h : ℕ} {V : Finset ℕ} (P : Packet D h V)
    (hc : valuationSum 3 V = 0) (he : valuationSum 5 V = 0) :
    valuationSum 2 V = h ∧ ratio V = (2:ℚ)^h/D := by
  obtain ⟨hlo, hhi⟩ := scalar_band (ratio_one_le V) P.upper P.lo P.hi P.balance
  have hD : 0 < (D:ℚ) := (mul_pos (by norm_num) (by positivity)).trans P.lo
  have hB := P.balance
  rw [hc, he] at hlo hhi hB
  obtain ⟨hpow, hr⟩ := exact_mass hD (T := 1) (d := 0) (by norm_num) (by norm_num)
    (by norm_num) hlo hhi hB
  simpa using And.intro hpow hr

private theorem ratio_ge_prime {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    1+1/(p:ℚ) ≤ ratio P := by
  have h := ratio_one_le (P.erase p)
  have hpos : 0 ≤ 1+1/(p:ℚ) := by positivity
  have he : ratio P = (1+1/(p:ℚ))*ratio (P.erase p) := by
    unfold ratio
    exact (Finset.mul_prod_erase P (fun q : ℕ => 1+1/(q:ℚ)) hp).symm
  rw [he]
  exact le_mul_of_one_le_right hpos h

private theorem seed_not_small {a : ℕ} (ha : a ≠ 0) (h4 : 4 ∣ a) :
    ¬2 ∣ 2^a+1 ∧ ¬3 ∣ 2^a+1 ∧ ¬5 ∣ 2^a+1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha
    omega
  · obtain ⟨k,rfl⟩ := h4
    rw [pow_mul]
    have hmod : (16^k:ℕ)%3 = 1 := by rw [Nat.pow_mod]; simp
    change ¬3 ∣ 16^k+1
    omega
  · obtain ⟨k,rfl⟩ := h4
    rw [pow_mul]
    have hmod : (16^k:ℕ)%5 = 1 := by rw [Nat.pow_mod]; simp
    change ¬5 ∣ 16^k+1
    omega

/-- Given the three local arithmetic exclusions, every exact-level candidate
at a level whose near-leading Mersenne leaf is composite has odd multiplier one. -/
theorem no_odd_multiplier {n L u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11)
    (ha : padicValNat 2 n = L*u) (hL : 220 < L) (hFour : 4 ∣ L)
    (hOdd : Odd u) (hu : 1 < u) (hLeaf : ¬(2*2^L-1:ℕ).Prime)
    (no₂ : NarrowExclusion 2 0 (9/8)) (excludePair : PairExclusion)
    (no₅ : NarrowExclusion 0 1 (5/4)) : False := by
  let a := padicValNat 2 n
  let X : ℕ := 2^L
  let D : ℕ := X+1
  let Q : ℕ := (2^a+1)/D
  have ha' : a = L*u := ha
  have hA : (2:ℕ)^a = X^u := by rw [ha', pow_mul]
  have hQ : Q*(X+1) = X^u+1 := by
    simpa [Q, D, hA] using complement_identity X 1 u hOdd
  have hDdvd : D ∣ 2^a+1 := by
    rw [hA, ← hQ]
    exact dvd_mul_left (X+1) Q
  have hQdvd : Q ∣ 2^a+1 := by rw [hA, ← hQ]; exact dvd_mul_right _ _
  have h4 : 4 ∣ a := by rw [ha']; exact hFour.mul_right u
  have ha0 : a ≠ 0 := by rw [ha']; positivity
  have ha13 : 13 ≤ a := by have := Nat.le_mul_of_pos_right L hOdd.pos; omega
  have hX : 1000 ≤ X := by
    have hg : (2:ℕ)^10 ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 1000 ≤ (2:ℕ)^10).trans hg
  have hXQ : (1000:ℚ) ≤ (X:ℚ) := by exact_mod_cast hX
  have xpow : (X:ℚ) = (2:ℚ)^L := by simp [X]
  have hδX : (1:ℚ)/X < δ := by
    rw [δ, xpow]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) hL)
  have hU : 3 ≤ u := by obtain ⟨j,hj⟩ := hOdd; omega
  obtain ⟨R, hR, hRF, hB⟩ := strip_unitary h hiff he
  obtain ⟨V,W,S⟩ := split_of_stripped h4 hR hB hDdvd
  have hVR : V ⊆ R := S.union_eq ▸ Finset.subset_union_left
  have hWR : W ⊆ R := S.union_eq ▸ Finset.subset_union_right
  have hBoth := joined_mass ha13 S
  have hVBound : ratio V ≤ 10935/8192 :=
    (le_mul_of_one_le_right (by linarith [ratio_one_le V]) (ratio_one_le W)).trans hBoth
  have hWBound : ratio W ≤ 10935/8192 :=
    (le_mul_of_one_le_left (by linarith [ratio_one_le W]) (ratio_one_le V)).trans hBoth
  have hBs : Packet D L V := by
    refine ⟨S.left, hRF.mono_left hVR, hVBound, S.left_mass, ?_, ?_, ?_, ?_⟩
    · change (99/100:ℚ)*2^L < ((X+1:ℕ):ℚ)
      push_cast
      rw [← xpow]
      linarith
    · change (((X+1):ℕ):ℚ) < (101/100)*2^L
      push_cast
      rw [← xpow]
      linarith
    · simpa [D, ← xpow] using (base_inverse (by linarith : (0:ℚ)<X) hδX).1
    · simpa [D, ← xpow] using (base_inverse (by linarith : (0:ℚ)<X) hδX).2
  have hLead : (X:ℚ)^(u-1) = 2^(L*(u-1)) := by rw [xpow, pow_mul]
  have hGeom := ElevenPackets.geometric_inverse_bounds hX hU hQ
  have hQs : Packet Q (L*(u-1)) W := by
    refine ⟨S.right, hRF.mono_left hWR, hWBound, S.right_mass, ?_, ?_, ?_, ?_⟩
    · simpa [← hLead] using (geometric_bounds hX (show 0<1 by decide) (by omega : 1≤u)
        (show Q*(X^1+1)=X^u+1 by simpa using hQ)).1
    · simpa [← hLead] using (geometric_bounds hX (show 0<1 by decide) (by omega : 1≤u)
        (show Q*(X^1+1)=X^u+1 by simpa using hQ)).2
    · rw [← hLead]
      have hd : 0 < δ := by unfold δ; positivity
      have hsmall : 0 < (99/100:ℚ)/X := by positivity
      linarith only [hGeom.1, hsmall, hd]
    · rw [← hLead]
      linarith only [hGeom.2, hδX]
  have b3 := S.three_budget
  have b5 := S.five_budget
  have cB := hBs.charges (by omega) (by omega) no₂
    (fun hc hf => hBs.pair_conflict hQs S.disjoint excludePair hc hf (by omega) (by omega)) no₅
  have cQ := hQs.charges (by omega) (by omega) no₂
    (fun hc hf => hQs.pair_conflict hBs S.disjoint.symm excludePair hc hf (by omega) (by omega)) no₅
  have hBaseNotNeutral (hc : valuationSum 3 V = 0) (hf : valuationSum 5 V = 0) : False := by
    have hratio := (hBs.neutral_mass hc hf).2
    rw [← xpow] at hratio
    have hDpos : 0 < (D:ℚ) := by change 0 < (((X+1):ℕ):ℚ); positivity
    have heq := (eq_div_iff hDpos.ne').mp hratio
    have hlo := le_mul_of_one_le_left hDpos.le (ratio_one_le V)
    change (D:ℚ) ≤ ratio V*(D:ℚ) at hlo
    rw [heq] at hlo
    simp only [D, Nat.cast_add, Nat.cast_one] at hlo
    linarith
  have hb : ¬(valuationSum 3 V = 0 ∧ valuationSum 5 V = 0) := by
    rintro ⟨hc,hf⟩
    exact hBaseNotNeutral hc hf
  have hnc : valuationSum 3 W = 0 := by omega
  have hne : valuationSum 5 W = 0 := by omega
  obtain ⟨hv, hRatio⟩ := hQs.neutral_mass hnc hne
  have hRatio' : ratio W = (X:ℚ)^(u-1)/Q := by simpa [hLead] using hRatio
  have hMassHi : ratio W < 1+1/(X:ℚ) := by rw [hRatio']; exact hGeom.2
  have hMassLo : 1+(99/100:ℚ)/X < ratio W := by rw [hRatio']; exact hGeom.1
  have hLarge : ∀ p ∈ W, (2:ℕ)^L < 2*p := by
    intro p hp
    have hp' : (0:ℚ) < p := by exact_mod_cast (hQs.forest.prime p hp).1.pos
    have hx' : (0:ℚ) < X := by linarith
    have hg := (ratio_ge_prime hp).trans_lt hMassHi
    have hi : (1:ℚ)/p < 1/X := by linarith only [hg]
    have hxp : (X:ℚ) < p := by simpa using (div_lt_div_iff₀ hp' hx').mp hi
    have hxp' : X < p := by exact_mod_cast hxp
    change X < 2*p
    omega
  have hNoLeaf : (2*2^L-1:ℕ) ∉ W := fun hw => hLeaf ((hQs.forest.prime _ hw).1)
  have hQ0 : Q ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) hQdvd
  have ⟨hd2,hd3,hd5⟩ := seed_not_small ha0 h4
  have hBal := hQs.forest.balance hQ0 (fun h => hd2 (h.trans hQdvd))
    (fun h => hd3 (h.trans hQdvd)) (fun h => hd5 (h.trans hQdvd))
  simp [hnc, hne, hv] at hBal
  have hEven : Even L := by
    have hTwo : 2 ∣ L := (by decide : 2 ∣ 4).trans hFour
    exact even_iff_two_dvd.mpr hTwo
  have hbnd := eleven_neutral_mass_no_first_leaf (L := L) (by omega) hEven
    (Nat.pos_of_ne_zero hQ0) hQs.forest.prime hLarge hBal hNoLeaf
  rw [← hLead, ← hRatio', ← xpow] at hbnd
  have hm : (9/10:ℚ)/(X:ℚ) < (99/100)/(X:ℚ) :=
    div_lt_div_of_pos_right (by norm_num) (by linarith)
  linarith only [hMassLo, hbnd, hm]

theorem exact_level {L n : ℕ} (hL : 220 < L) (hFour : 4 ∣ L)
    (hLeaf : ¬(2*2^L-1:ℕ).Prime)
    (no₂ : NarrowExclusion 2 0 (9/8)) (excludePair : PairExclusion)
    (no₅ : NarrowExclusion 0 1 (5/4)) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % (2*L) = L) :
    padicValNat 2 n ≤ L := by
  let a := padicValNat 2 n
  let k := a/(2*L)
  have hEq : a = L*(2*k+1) := by
    calc
      a = a%(2*L) + (2*L)*k := (Nat.mod_add_div a (2*L)).symm
      _ = _ := by rw [show a%(2*L)=L from ha]; ring
  have hOdd : Odd (2*k+1) := ⟨k,rfl⟩
  by_contra! hgt
  have hk : 1 < 2*k+1 := by
    by_contra! hc
    have hz : k = 0 := by omega
    simp [hz] at hEq
    omega
  exact no_odd_multiplier h hiff he hEq hL hFour hOdd hk hLeaf no₂ excludePair no₅

theorem level_twenty {n : ℕ} (no₂ : NarrowExclusion 2 0 (9/8))
    (excludePair : PairExclusion) (no₅ : NarrowExclusion 0 1 (5/4))
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2^21 = 2^20) :
    padicValNat 2 n ≤ 2^20 := by
  exact exact_level (by decide : 220 < 2^20) (by decide : 4 ∣ 2^20)
    (prime_factors_leaf (d := 17) (by decide) (by decide) ⟨61681, by decide⟩)
    no₂ excludePair no₅ h hiff he ha

theorem level_twenty_four {n : ℕ} (no₂ : NarrowExclusion 2 0 (9/8))
    (excludePair : PairExclusion) (no₅ : NarrowExclusion 0 1 (5/4))
    (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2^25 = 2^24) :
    padicValNat 2 n ≤ 2^24 := by
  exact exact_level (by decide : 220 < 2^24) (by decide : 4 ∣ 2^24)
    (prime_factors_leaf (d := 257) (by decide) (by decide) ⟨65281, by decide⟩)
    no₂ excludePair no₅ h hiff he ha

end ElevenFixedLevel

theorem ElevenFixedLevel.conditional_solution
    (hc₂ : ElevenFixedLevel.NarrowExclusion 2 0 (9/8))
    (excludePair : ElevenFixedLevel.PairExclusion)
    (hc₅ : ElevenFixedLevel.NarrowExclusion 0 1 (5/4)) : E1052D4R58.EngineTarget := by
  exact ⟨2^20, fun _ => ElevenFixedLevel.level_twenty hc₂ excludePair hc₅⟩


namespace ElevenBand

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

/-- Binary modular exponentiation avoids ever forming the unreduced power. -/
def modPow (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let b := modPow a m (e / 2)
    (b * b * (if e % 2 = 0 then 1 else a)) % m
termination_by e
decreasing_by omega

theorem modPow_eq (a m e : ℕ) : modPow a m e = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modPow]
    by_cases he : e = 0
    · simp [he]
    · have hlt : e / 2 < e := by omega
      rw [if_neg he, ih _ hlt]
      have hodd : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
        rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]
      rw [hodd]
      have hhalf : e / 2 + e / 2 + e % 2 = e := by omega
      have hmod := Nat.mod_modEq (a ^ (e / 2)) m
      calc
        _ = (a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2)) % m :=
          (hmod.mul hmod).mul (Nat.ModEq.refl _)
        _ = _ := by rw [← pow_add, ← pow_add, hhalf]

def smallDivisors : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

/-- A necessary primality screen. Composite numbers may pass it. -/
def Screened (p : ℕ) : Prop :=
  7 < p ∧ p ∉ ({5,7,17,67,83,331,661} : Finset ℕ) ∧ (∀ d ∈ smallDivisors, p = d ∨ p % d ≠ 0) ∧
    modPow 2 p (p - 1) = 1 ∧ modPow 3 p (p - 1) = 1 ∧ modPow 5 p (p - 1) = 1

instance (p : ℕ) : Decidable (Screened p) := by
  unfold Screened
  infer_instance

theorem screened_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (h31 : 7 < p) (h61 : p ∉ ({5,7,17,67,83,331,661} : Finset ℕ)) : Screened p := by
  refine ⟨h31, h61, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hd1 : d ≠ 1 := by
      intro h
      subst d
      exact (by decide : 1 ∉ smallDivisors) hd
    by_cases he : p = d
    · exact Or.inl he
    · exact Or.inr fun hz => (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz)).elim
        hd1 (fun h => he h.symm)
  all_goals
    rw [modPow_eq]
    have aux (b : ℕ) (hb : 0 < b) (hlt : b < p) : b ^ (p - 1) % p = 1 := by
      have hnd : ¬p ∣ b := fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hb h)
      have hc : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
      have h := Nat.ModEq.pow_card_sub_one_eq_one hp hc
      calc
        _ = 1 % p := h
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    apply aux <;> omega

def kids (p : ℕ) : Finset ℕ := ((p + 1).primeFactors.erase 2).erase 3

def charge (p : ℕ) : ℕ := (p + 1).factorization 3

def used (P : Finset ℕ) : ℕ := ∑ p ∈ P, charge p

def pref (P : Finset ℕ) (X : ℕ) : Finset ℕ := P.filter (· ≤ X)

def band (P : Finset ℕ) (X : ℕ) : Finset ℕ := P.filter fun p => X < p ∧ p ≤ 2 * X

def frontier (P : Finset ℕ) : Finset ℕ := P.filter fun q => ∀ p ∈ P, ¬q ∣ p + 1

structure Support (b : ℕ) (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ 7 < p ∧ p ∉ ({5,7,17,67,83,331,661} : Finset ℕ)
  closed : ∀ p ∈ P, kids p ⊆ P
  noSquare : ∀ p ∈ P, ∀ q ∈ kids p, ¬q * q ∣ p + 1
  unique : ∀ p ∈ P, ∀ p' ∈ P, ∀ q ∈ kids p, q ∣ p' + 1 → p = p'
  budget : used P ≤ b

lemma kids_dvd {p q : ℕ} (h : q ∈ kids p) : q ∣ p + 1 :=
  Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_erase.mp h).2).2

lemma mem_kids {p q : ℕ} (hq : q.Prime) (h3 : 3 < q) (h : q ∣ p + 1) :
    q ∈ kids p := by
  exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
    Nat.mem_primeFactors.mpr ⟨hq, h, Nat.succ_ne_zero _⟩⟩⟩

/-- Factor the successor using each simple child exactly once. -/
theorem decompose (p : ℕ) (hsq : ∀ q ∈ kids p, ¬q * q ∣ p + 1) :
    p + 1 = 2 ^ (p + 1).factorization 2 * 3 ^ charge p * ∏ q ∈ kids p, q := by
  let W := insert 2 (insert 3 (kids p))
  have hsub : (p + 1).primeFactors ⊆ W := by
    intro q hq
    by_cases h2 : q = 2
    · simp [W, h2]
    by_cases h3 : q = 3
    · simp [W, h3]
    simp [W, kids, h2, h3, hq]
  have he : p + 1 = ∏ q ∈ W, q ^ (p + 1).factorization q := by
    calc
      _ = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
      _ = _ := prod_subset hsub (fun q _ hn => by
        have hz := Finsupp.notMem_support_iff.mp
          (show q ∉ (p + 1).factorization.support from hn)
        simp [hz])
  have h2 : 2 ∉ insert 3 (kids p) := by simp [kids]
  have h3 : 3 ∉ kids p := by simp [kids]
  rw [show W = insert 2 (insert 3 (kids p)) from rfl, prod_insert h2, prod_insert h3,
    ← mul_assoc] at he
  refine he.trans (congrArg (_ * ·) (prod_congr rfl ?_))
  intro q hq
  have hqm := (mem_erase.mp (mem_erase.mp hq).2).2
  have hp := Nat.prime_of_mem_primeFactors hqm
  have hp1 := hp.factorization_pos_of_dvd (Nat.succ_ne_zero p) (Nat.dvd_of_mem_primeFactors hqm)
  have hp2 : ¬2 ≤ (p + 1).factorization q := fun hh =>
    hsq q hq (by
      simpa only [pow_two] using (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hh)
  rw [show (p + 1).factorization q = 1 from
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hp2)) hp1, pow_one]

structure Choice where
  prime : ℕ
  cost : ℕ
  children : Finset ℕ
  deriving DecidableEq

def actual (p : ℕ) : Choice := ⟨p, charge p, kids p⟩

def candidate (i j : ℕ) (C : Finset ℕ) : Choice :=
  ⟨2 ^ i * 3 ^ j * (∏ q ∈ C, q) - 1, j, C⟩

/-- The finite band `(2^t, 2^(t+1)]`, with all eligible child sets. -/
def options (t rem : ℕ) (roots : Finset ℕ) : Finset Choice :=
  (((range (t + 2)).erase 0).biUnion fun i => (range (rem + 1)).biUnion fun j =>
    roots.powerset.image (candidate i j)).filter fun c =>
      2 ^ t < c.prime ∧ c.prime ≤ 2 * 2 ^ t ∧ Screened c.prime

def Fits (rem : ℕ) (D : Finset Choice) : Prop :=
  (∑ c ∈ D, c.cost) ≤ rem ∧
  ∀ c ∈ D, ∀ d ∈ D, c ≠ d → Disjoint c.children d.children

instance (rem : ℕ) (D : Finset Choice) : Decidable (Fits rem D) := by
  unfold Fits
  infer_instance

def transitions (t rem : ℕ) (roots : Finset ℕ) : Finset (Finset Choice) :=
  (options t rem roots).powerset.filter (Fits rem)

lemma prefix_union_band (P : Finset ℕ) (X : ℕ) :
    pref P X ∪ band P X = pref P (2 * X) := by
  ext p
  by_cases hm : p ∈ P <;> simp [pref, band, hm] <;> omega

lemma prefix_disjoint_band (P : Finset ℕ) (X : ℕ) :
    Disjoint (pref P X) (band P X) := by
  rw [disjoint_left]
  intro p hp hb
  exact Nat.not_lt_of_ge (mem_filter.mp hp).2 (mem_filter.mp hb).2.1

lemma band_children_frontier {P : Finset ℕ} {b : ℕ} (H : Support b P) {X p : ℕ}
    (hp : p ∈ band P X) : kids p ⊆ frontier (pref P X) := by
  intro q hq
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  have hqP := H.closed p hpP hq
  obtain ⟨hqpr, hq3, _, _⟩ := H.prime q hqP
  obtain ⟨hppr, hp3, _, _⟩ := H.prime p hpP
  have hsmall := two_mul_le hqpr (by omega) hppr (by omega) (kids_dvd hq)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hqP, by omega⟩, ?_⟩
  intro r hr hd
  obtain ⟨hrP, hro⟩ := mem_filter.mp hr
  have h := H.unique p hpP r hrP q hq hd
  omega

lemma band_cost {P : Finset ℕ} {b : ℕ} (H : Support b P) (X : ℕ) :
    used (band P X) ≤ b - used (pref P X) := by
  have hsub : pref P X ∪ band P X ⊆ P := by
    rw [prefix_union_band]
    exact filter_subset _ _
  have hle : used (pref P X ∪ band P X) ≤ used P :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hb := hle.trans H.budget
  rw [used, sum_union (prefix_disjoint_band P X)] at hb
  change used (band P X) ≤ b - used (pref P X)
  change used (pref P X) + used (band P X) ≤ b at hb
  omega

lemma actual_mem_options {P : Finset ℕ} {b : ℕ} (H : Support b P) {t p : ℕ}
    (hp : p ∈ band P (2 ^ t)) :
    actual p ∈ options t (b - used (pref P (2 ^ t))) (frontier (pref P (2 ^ t))) := by
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  obtain ⟨hppr, hp3, hp31, hp61⟩ := H.prime p hpP
  have hcost : charge p ≤ b - used (pref P (2 ^ t)) :=
    (single_le_sum (f := charge) (fun _ _ => Nat.zero_le _) hp).trans (band_cost H _)
  have hpar : p % 2 = 1 := hppr.eq_two_or_odd.resolve_left (by omega)
  have hpd : 2 ∣ p + 1 := ⟨p / 2 + 1, by omega⟩
  have hpos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have hle : 2 ^ (p + 1).factorization 2 ≤ 2 ^ (t + 1) := by
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
      (le_refl (p + 1).factorization 2)
    have hd' := Nat.le_of_dvd (Nat.succ_pos p) hd
    rw [pow_succ, Nat.mul_comm]
    have hEven : (2 * 2 ^ t) % 2 = 0 := by simp
    omega
  have hrange : (p + 1).factorization 2 < t + 2 :=
    Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hle)
  have hrepr : candidate ((p + 1).factorization 2) (charge p) (kids p) = actual p := by
    unfold candidate actual
    rw [← decompose p (H.noSquare p hpP)]
    simp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, mem_erase.mpr
    ⟨Nat.ne_of_gt hpos, mem_range.mpr hrange⟩,
    mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hcost),
    mem_image.mpr ⟨_, mem_powerset.mpr (band_children_frontier H hp), hrepr⟩⟩⟩,
    hlo, hhi, screened_of_prime hppr hp3 hp31 hp61⟩

/-- Every actual band gives one enumerated transition with disjoint child attribution. -/
theorem band_transition_complete {P : Finset ℕ} {b : ℕ} (H : Support b P) (t : ℕ) :
    (band P (2 ^ t)).image actual ∈
      transitions t (b - used (pref P (2 ^ t))) (frontier (pref P (2 ^ t))) := by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    exact actual_mem_options H hp
  · refine ⟨?_, ?_⟩
    · rw [sum_image]
      · exact band_cost H _
      · intro p _ q _ heq
        exact congrArg Choice.prime heq
    · intro c hc d hd hcd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hd
      rw [disjoint_left]
      intro q hq hq'
      exact hcd (congrArg actual (H.unique p (mem_filter.mp hp).1
        p' (mem_filter.mp hp').1 q hq (kids_dvd hq')))

/-- Update the roots by consuming attributed children and adding the new primes. -/
def growRoots (roots : Finset ℕ) (D : Finset Choice) : Finset ℕ :=
  (roots \ D.biUnion Choice.children) ∪ D.image Choice.prime

private theorem frontier_step {P : Finset ℕ} {b : ℕ} (H : Support b P) (X : ℕ) :
    (frontier (pref P X) \ (band P X).biUnion kids) ∪ band P X =
      frontier (pref P (2 * X)) := by
  rw [← prefix_union_band]
  ext q
  change (q ∈ frontier (pref P X) \ (band P X).biUnion kids ∪ band P X) ↔
    q ∈ (pref P X ∪ band P X).filter
      (fun q => ∀ p ∈ pref P X ∪ band P X, ¬q ∣ p + 1)
  simp only [mem_union, mem_sdiff, mem_biUnion, frontier, mem_filter]
  constructor
  · rintro (⟨⟨hq, hOld⟩, hNew⟩ | hq)
    · refine ⟨Or.inl hq, ?_⟩
      intro p hp hd
      rcases hp with hp | hp
      · exact hOld p hp hd
      · obtain ⟨hqpr, hq3, _, _⟩ := H.prime q (mem_filter.mp hq).1
        exact hNew ⟨p, hp, mem_kids hqpr hq3 hd⟩
    · refine ⟨Or.inr hq, ?_⟩
      intro p hp hd
      obtain ⟨hqP, hqX, _⟩ := mem_filter.mp hq
      obtain ⟨hqpr, hq3, _, _⟩ := H.prime q hqP
      have hbounded : p ∈ pref P (2 * X) := prefix_union_band P X ▸ mem_union.mpr hp
      obtain ⟨hpP, hpX⟩ := mem_filter.mp hbounded
      obtain ⟨hppr, hp3, _, _⟩ := H.prime p hpP
      have hle := two_mul_le hqpr (by omega) hppr (by omega) hd
      omega
  · rintro ⟨hq | hq, h⟩
    · refine Or.inl ⟨⟨hq, fun p hp => h p (Or.inl hp)⟩, ?_⟩
      rintro ⟨p, hp, hk⟩
      exact h p (Or.inr hp) (kids_dvd hk)
    · exact Or.inr hq

theorem grow_actual {P : Finset ℕ} {b : ℕ} (H : Support b P) (X : ℕ) :
    growRoots (frontier (pref P X)) ((band P X).image actual) =
      frontier (pref P (2 * X)) := by
  simpa [growRoots, image_biUnion, image_image, Function.comp_def, actual]
    using frontier_step H X

def factor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
def weight (P : Finset ℕ) : ℚ := ∏ p ∈ P, factor p

theorem actual_cost_step (P : Finset ℕ) (X : ℕ) :
    used (pref P (2 * X)) =
      used (pref P X) + ∑ c ∈ (band P X).image actual, c.cost := by
  rw [← prefix_union_band, used, sum_union (prefix_disjoint_band P X), sum_image]
  · rfl
  · intro p _ q _ heq
    exact congrArg Choice.prime heq

theorem actual_weight_step (P : Finset ℕ) (X : ℕ) :
    weight (pref P (2 * X)) =
      weight (pref P X) * ∏ c ∈ (band P X).image actual, factor c.prime := by
  rw [← prefix_union_band, weight, prod_union (prefix_disjoint_band P X), prod_image]
  · rfl
  · intro p _ q _ heq
    exact congrArg Choice.prime heq

def tailRatio (t n : ℕ) : ℚ :=
  let X : ℚ := 2^t
  X/(X-2) * ((X+2)/X)^n

def viable (lo hi : ℚ) : ℕ → ℕ → Finset ℕ → ℕ → ℚ → Prop
  | 0,t,O,rem,M => M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem)
  | d+1,t,O,rem,M =>
    M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem) ∧
    ∃ C ∈ transitions t rem O,
      viable lo hi d (t+1) (growRoots O C) (rem-∑ c ∈ C,c.cost)
        (M*∏ c ∈ C,factor c.prime)

instance decideViable (lo hi : ℚ) (d t : ℕ) (O : Finset ℕ) (rem : ℕ) (M : ℚ) :
    Decidable (viable lo hi d t O rem M) := by
  induction d generalizing t O rem M with
  | zero => unfold viable; infer_instance
  | succ d ih =>
    unfold viable
    letI (s : Finset Choice) := ih (t+1) (growRoots O s) (rem-∑ c ∈ s,c.cost)
      (M*∏ c ∈ s,factor c.prime)
    infer_instance

theorem viable_complete {P : Finset ℕ} {b : ℕ} (H : Support b P) {lo hi : ℚ}
    (lower : ∀ t, 3 ≤ t → weight (pref P (2^t)) ≤ hi)
    (upper : ∀ t, 3 ≤ t → lo ≤ weight (pref P (2^t)) *
      tailRatio t ((frontier (pref P (2^t))).card+(b-used (pref P (2^t))))) (d t : ℕ) (ht : 3 ≤ t) :
    viable lo hi d t (frontier (pref P (2^t))) (b-used (pref P (2^t))) (weight (pref P (2^t))) := by
  induction d generalizing t with
  | zero => exact ⟨lower _ ht,upper _ ht⟩
  | succ d ih =>
    refine ⟨lower _ ht,upper _ ht,_,band_transition_complete H t,?_⟩
    rw [grow_actual H, ← actual_weight_step, Nat.sub_sub, ← actual_cost_step]
    simpa only [pow_succ',Nat.mul_comm 2 (2^t)] using ih (t+1) (by omega)

end ElevenBand
/- Prefix path bound adapted from the checked exponent-five proof 049305f. -/
namespace ElevenBand
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound B_step B_anti one_add_le_B two_mul_le exists_child tail_bound prod_le_pow_of_card)

def pointWeight (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

def cap (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma one_le_cap {p : ℕ} (hp : 2 ≤ p) : 1 ≤ cap p :=
  le_trans (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (p : ℚ))) (one_add_le_B hp)

theorem prefix_remainder_le {P X O : Finset ℕ} {child lower leafLower : ℕ → ℕ}
    (hXP : X ⊆ P) (hP : ∀ p ∈ P, 2 ≤ p)
    (hstep : ∀ p ∈ P, child p ∈ P → 2 * child p ≤ p + 1)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, child p ∈ P → child p = child q → p = q)
    (hopen : ∀ p ∈ P \ X, child p ∈ X → child p ∈ O ∧ lower (child p) ≤ p)
    (hlower : ∀ q ∈ O, 2 ≤ lower q)
    (hleafLower : ∀ p ∈ P \ X, child p ∉ P → 2 ≤ leafLower p ∧ leafLower p ≤ p) :
    (∏ p ∈ P \ X, pointWeight p) ≤ (∏ q ∈ O, cap (lower q)) *
      ∏ p ∈ (P \ X).filter (fun p => child p ∉ P), cap (leafLower p) := by
  classical
  let Y := P \ X
  let A := Y.filter (fun p => child p ∈ X)
  let L := Y.filter (fun p => child p ∉ P)
  have hy : Y ⊆ P := sdiff_subset
  have hpath : (∏ p ∈ Y, pointWeight p) ≤ ∏ p ∈ Y.filter (fun p => child p ∉ Y), cap p :=
    path_bound child cap Y.card Y rfl
      (fun p hp => by have := hP p (hy hp); omega)
      (fun p hp hc => by have := hstep p (hy hp) (hy hc); have := hP p (hy hp); omega)
      (fun p hp q hq hc he => hinj p (hy hp) q (hy hq) (hy hc) he)
      (fun p hp => one_add_le_B (hP p (hy hp)))
      (fun p hp hc => B_step (hP (child p) (hy hc)) (hstep p (hy hp) (hy hc)))
  have hsplit : Y.filter (fun p => child p ∉ Y) = A ∪ L := by
    ext p
    simp only [A, L, mem_filter, mem_union, Y, mem_sdiff]
    by_cases hp : child p ∈ X
    · simp [hp, hXP hp]
    · simp [hp]
  have hdisj : Disjoint A L := by
    apply disjoint_left.mpr
    intro p hpA hpL
    exact (mem_filter.mp hpL).2 (hXP (mem_filter.mp hpA).2)
  have hA : ∏ p ∈ A, cap p ≤ ∏ q ∈ O, cap (lower q) := by
    have hsub : A.image child ⊆ O := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact (hopen p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
    calc
      (∏ p ∈ A, cap p) ≤ ∏ p ∈ A, cap (lower (child p)) := by
        apply prod_le_prod
        · exact fun p hp => (one_le_cap (hP p (hy (mem_filter.mp hp).1))).trans' (by norm_num)
        · intro p hp
          obtain ⟨ho, hlo⟩ := hopen p (mem_filter.mp hp).1 (mem_filter.mp hp).2
          exact B_anti (hlower _ ho) hlo
      _ = ∏ q ∈ A.image child, cap (lower q) := by
        symm
        apply prod_image
        intro p hp q hq he
        exact hinj p (hy (mem_filter.mp hp).1) q (hy (mem_filter.mp hq).1)
          (hXP (mem_filter.mp hp).2) he
      _ ≤ ∏ q ∈ O, cap (lower q) :=
        prod_le_prod_of_subset_of_one_le hsub
          (fun q hq => zero_le_one.trans (one_le_cap (hlower q (hsub hq))))
          (fun q hq _ => one_le_cap (hlower q hq))
  have hL : ∏ p ∈ L, cap p ≤ ∏ p ∈ L, cap (leafLower p) := by
    apply prod_le_prod
    · exact fun p hp => (one_le_cap (hP p (hy (mem_filter.mp hp).1))).trans' (by norm_num)
    · intro p hp
      exact B_anti (hleafLower p (mem_filter.mp hp).1 (mem_filter.mp hp).2).1
        (hleafLower p (mem_filter.mp hp).1 (mem_filter.mp hp).2).2
  rw [hsplit, prod_union hdisj] at hpath
  apply hpath.trans
  exact mul_le_mul hA hL
    (prod_nonneg (fun p hp => zero_le_one.trans (one_le_cap (hP p (hy (mem_filter.mp hp).1)))))
    (prod_nonneg (fun q hq => zero_le_one.trans (one_le_cap (hlower q hq))))



theorem mersenne_prod_le {M : Finset ℕ} {t : ℕ} (ht : 3 ≤ t)
    (hM : ∀ p ∈ M, 2^t+1 ≤ p ∧ ∃ k, p+1=2^k) :
    (∏ p ∈ M, cap p) ≤ (2:ℚ)^t / (2^t-2) := by
  let x := 2^t
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hxQ : (8:ℚ) ≤ x := by exact_mod_cast hx
  have hh := tail_bound M.card M (2*x-1) rfl (by omega) (fun p hp => by
    obtain ⟨hle,k,hk⟩ := hM p hp
    have htk : t+1 ≤ k := by
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ t by omega)
      omega
    have he := Nat.pow_le_pow_right (by decide : 0<2) htk
    rw [pow_succ] at he
    change 2*2^t-1 ≤ p
    omega) (fun p hp q hq hlt => by
      obtain ⟨_,k,hk⟩ := hM p hp
      obtain ⟨_,j,hj⟩ := hM q hq
      have hkj : k+1 ≤ j := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ k by omega)
        omega
      have he := Nat.pow_le_pow_right (by decide : 0<2) hkj
      rw [pow_succ] at he
      omega)
  apply hh.trans
  have he : ((2*x-1 : ℕ):ℚ) = 2*(x:ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*x)]
    push_cast
    ring
  rw [he, show (2:ℚ)^t = (x:ℚ) by simp [x]]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem prefix_uniform_le {P X O : Finset ℕ} {child : ℕ → ℕ} {t budget : ℕ}
    (hXP : X ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hstep : ∀ p ∈ P, child p ∈ P → 2 * child p ≤ p + 1)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, child p ∈ P → child p = child q → p = q)
    (hopen : ∀ p ∈ P \ X, child p ∈ X → child p ∈ O)
    (ht : 3 ≤ t) (hsize : ∀ p ∈ P \ X, (2^t+1) ≤ p)
    (hM : ∀ p ∈ P \ X, child p ∉ P → ¬ 3 ∣ p + 1 → ∃ k, p + 1 = 2 ^ k)
    (hbudget : ((P \ X).filter (fun p => child p ∉ P ∧ 3 ∣ p + 1)).card ≤ budget) :
    (∏ p ∈ P, pointWeight p) ≤ (∏ p ∈ X, pointWeight p) *
      (cap (2^t+1) ^ (O.card + budget) * ((2:ℚ)^t / (2^t-2))) := by
  classical
  have hlow : 2 ≤ 2^t+1 := by have := Nat.two_pow_pos t; omega
  let L := (P \ X).filter (fun p => child p ∉ P)
  let Z := L.filter (fun p => 3 ∣ p + 1)
  let M := L.filter (fun p => ¬ 3 ∣ p + 1)
  have hZcard : Z.card ≤ budget := by simpa [Z, L, filter_filter] using hbudget
  have hsplit : L = Z ∪ M := by
    ext p
    simp only [Z, M, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint Z M := by
    apply disjoint_left.mpr
    intro p hz hm
    exact (mem_filter.mp hm).2 (mem_filter.mp hz).2
  have hrem := prefix_remainder_le (lower := fun _ => (2^t+1)) (leafLower := id)
    hXP (fun p hp => (hP p hp).two_le) hstep hinj
    (fun p hp h => ⟨hopen p hp h, hsize p hp⟩) (fun _ _ => hlow)
    (fun p hp _ => ⟨(hP p (mem_sdiff.mp hp).1).two_le, le_rfl⟩)
  change (∏ p ∈ P \ X, pointWeight p) ≤ (∏ _ ∈ O, cap (2^t+1)) * ∏ p ∈ L, cap p at hrem
  have hZ : (∏ p ∈ Z, cap p) ≤ cap (2^t+1) ^ budget := by
    refine prod_le_pow_of_card (one_le_cap hlow) ?_ hZcard
    intro p hp
    have hp' := (mem_filter.mp (mem_filter.mp hp).1).1
    exact ⟨zero_le_one.trans (one_le_cap ((hP p (mem_sdiff.mp hp').1).two_le)),
      B_anti hlow (hsize p hp')⟩
  have hMb : (∏ p ∈ M, cap p) ≤ ((2:ℚ)^t / (2^t-2)) := by
    apply mersenne_prod_le ht
    intro p hp
    obtain ⟨hpL, hn3⟩ := mem_filter.mp hp
    obtain ⟨hpx, hnP⟩ := mem_filter.mp hpL
    exact ⟨hsize p hpx, hM p hpx hnP hn3⟩
  have hL := mul_le_mul hZ hMb
    (prod_nonneg fun p hp => zero_le_one.trans (one_le_cap
      (hP p (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).two_le))
    (pow_nonneg (zero_le_one.trans (one_le_cap hlow)) _)
  rw [hsplit, prod_union hdisj, prod_const] at hrem
  calc
    (∏ p ∈ P, pointWeight p) = (∏ p ∈ X, pointWeight p) * ∏ p ∈ P \ X, pointWeight p := by
      rw [mul_comm, prod_sdiff hXP]
    _ ≤ (∏ p ∈ X, pointWeight p) * (cap (2^t+1) ^ O.card * ((∏ p ∈ Z, cap p) * ∏ p ∈ M, cap p)) :=
      mul_le_mul_of_nonneg_left hrem (prod_nonneg fun p _ => by unfold pointWeight; positivity)
    _ ≤ (∏ p ∈ X, pointWeight p) * (cap (2^t+1) ^ (O.card + budget) * ((2:ℚ)^t / (2^t-2))) := by
      rw [pow_add, mul_assoc (cap (2^t+1) ^ O.card)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans (one_le_cap hlow)) _))
        (prod_nonneg fun p _ => by unfold pointWeight; positivity)

theorem Support.prefix_tail {b : ℕ} {P : Finset ℕ} (H : Support b P) (t : ℕ) (ht : 3 ≤ t) :
    weight P ≤ weight (pref P (2^t)) *
      tailRatio t ((frontier (pref P (2^t))).card + (b-used (pref P (2^t)))) := by
  classical
  let X := pref P (2^t)
  have hX : X ⊆ P := filter_subset _ _
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have hkid (p : ℕ) (hn : g p ≠ 1) : g p ∈ kids p := by
    obtain ⟨hp,h2,h3⟩ := (hg p).2.2.1 hn
    have h3' : g p ≠ 3 := by simpa using h3
    have := hp.two_le
    exact mem_kids hp (by omega) (hg p).1
  have hk (p : ℕ) (hc : g p ∈ P) : g p ∈ kids p :=
    hkid p (by have := (H.prime _ hc).2.1; omega)
  have hstep (p : ℕ) (hp : p ∈ P) (hc : g p ∈ P) : 2*g p ≤ p+1 :=
    two_mul_le (H.prime _ hc).1 (by have := (H.prime _ hc).2.1; omega)
      (H.prime _ hp).1 (by have := (H.prime _ hp).2.1; omega) (hg p).1
  have hinj (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P)
      (hc : g p ∈ P) (he : g p = g q) : p = q :=
    H.unique p hp q hq _ (hk _ hc) (he ▸ (hg q).1)
  have hopen (p : ℕ) (hp : p ∈ P \ X) (hc : g p ∈ X) : g p ∈ frontier X := by
    refine mem_filter.mpr ⟨hc,?_⟩
    intro q hq hd
    exact (mem_sdiff.mp hp).2 ((H.unique p (mem_sdiff.mp hp).1 q (hX hq) _ (hk p (hX hc)) hd) ▸ hq)
  have hsize (p : ℕ) (hp : p ∈ P \ X) : 2^t+1 ≤ p := by
    by_contra! hn
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,by omega⟩)
  have hm (p : ℕ) (hp : p ∈ P \ X) (hout : g p ∉ P) (h3 : ¬3 ∣ p+1) :
      ∃ k, p+1 = 2^k := by
    have hg1 : g p = 1 := by
      by_contra hn
      exact hout (H.closed p (mem_sdiff.mp hp).1 (hkid p hn))
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro c hcp hc2 hd
    exact h3 ((mem_singleton.mp ((hg p).2.1 hg1 c hcp hc2 hd)) ▸ hd)
  let Z := (P \ X).filter (fun p => g p ∉ P ∧ 3 ∣ p+1)
  have hz : Z ⊆ P := (filter_subset _ _).trans sdiff_subset
  have hdis : Disjoint X Z := disjoint_left.mpr fun p hxp hzp =>
    (mem_sdiff.mp (mem_filter.mp hzp).1).2 hxp
  have hledger : used (X ∪ Z) ≤ used P :=
    sum_le_sum_of_subset_of_nonneg (union_subset hX hz) (fun _ _ _ => Nat.zero_le _)
  have he : used (X ∪ Z) = used X + used Z := sum_union hdis
  have hc : Z.card ≤ used Z := by
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ used Z := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hp).2.2
  have hh := prefix_uniform_le hX (fun p hp => (H.prime p hp).1) hstep hinj hopen ht
    hsize hm (show Z.card ≤ b-used X by have := H.budget; omega)
  have hcap : cap (2^t+1) = ((2:ℚ)^t+2)/(2:ℚ)^t := by
    unfold cap
    push_cast
    ring_nf
  simpa only [weight,factor,pointWeight,tailRatio,hcap,mul_comm (_ ^ _) (_ / _),X] using hh

theorem Support.initial_viable {b : ℕ} {P : Finset ℕ} (H : Support b P) {lo hi : ℚ}
    (hl : lo ≤ weight P) (hu : weight P ≤ hi) (d : ℕ) :
    viable lo hi d 3 ∅ b 1 := by
  have hpre : pref P 8 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,h8⟩ := mem_filter.mp hp
    have h := H.prime p hp
    have he : p = 8 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 8) h.1
  have hh := viable_complete H (lo := lo) (hi := hi) (fun t _ => le_trans (by
    unfold weight
    apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    · intro p _; unfold factor; positivity
    · intro p _ _; unfold factor; linarith [show (0:ℚ) ≤ 1/p by positivity]) hu)
    (fun t ht => hl.trans (H.prefix_tail t ht)) d 3 (by decide)
  simpa [show 2^3=8 by decide,hpre,frontier,used,weight] using hh

end ElevenBand
namespace ElevenForest

open Finset
open scoped BigOperators

/-- Read the natural-number packet balance from the exact rational mass. -/
theorem balance_from_ratio {D A : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime) (hm : ratio V * (D : ℚ) = (A : ℚ)) :
    D * (∏ p ∈ V, (p + 1)) = A * (∏ p ∈ V, p) := by
  have hp (p : ℕ) (h : p ∈ V) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (hV p h).ne_zero
  have hprod : (∏ p ∈ V, (p : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hp
  have he : ratio V = (∏ p ∈ V, ((p : ℚ) + 1)) / ∏ p ∈ V, (p : ℚ) := by
    rw [← prod_div_distrib]
    unfold ratio
    apply prod_congr rfl
    intro p h
    field_simp [hp p h]
  rw [he, div_mul_eq_mul_div₀, div_eq_iff hprod, mul_comm _ (D : ℚ)] at hm
  have hcast : ((D * (∏ p ∈ V, (p + 1)) : ℕ) : ℚ) =
      ((A * (∏ p ∈ V, p) : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hm
  exact (Nat.cast_injective (R := ℚ)) hcast


theorem Packets.balance_at {ds : List ℕ} {R : Finset ℕ} {L : List (ℕ × Finset ℕ)}
    (h : Packets ds R L) (X : ℕ × Finset ℕ) (hX : X ∈ L) :
    X.1 * (∏ p ∈ X.2, (p + 1)) =
      2 ^ valuationSum 2 X.2 * 3 ^ valuationSum 3 X.2 * 5 ^ valuationSum 5 X.2 *
        (∏ p ∈ X.2, p) := by
  apply balance_from_ratio (fun p hp => ((h.forests X hX).prime p hp).1)
  push_cast
  exact h.mass_eq X hX

/-- A packet with no five-charge uses the band search's full odd successors. -/
theorem PrimeForest.toBandSupport {D b : ℕ} {V : Finset ℕ}
    (h : PrimeForest D V) (hfix : Disjoint V fixed)
    (h3 : valuationSum 3 V ≤ b) (h5 : valuationSum 5 V = 0) :
    ElevenBand.Support b V := by
  have hkids {p q : ℕ} (hp : p ∈ V) (hq : q ∈ ElevenBand.kids p) : SimplePrime q := by
    have hq3 := ne_of_mem_erase hq
    have hq2 := ne_of_mem_erase (mem_of_mem_erase hq)
    have hprime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))
    have hq5 : q ≠ 5 := by
      intro he
      subst q
      have hpos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd
        (show p + 1 ≠ 0 by omega) (ElevenBand.kids_dvd hq)
      have hle : (p + 1).factorization 5 ≤ valuationSum 5 V :=
        single_le_sum (f := fun t => (t + 1).factorization 5) (fun _ _ => Nat.zero_le _) hp
      omega
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hq2
    have hle := hprime.two_le
    exact ⟨hprime, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, h3⟩
  · intro p hp
    obtain ⟨hprime, hge⟩ := h.prime p hp
    have hnf : p ∉ fixed := fun hf => Finset.disjoint_left.mp hfix hp hf
    have hn7 : p ≠ 7 := fun e => hnf (by simp [e, fixed])
    exact ⟨hprime, by omega, by omega, hnf⟩
  · intro p hp q hq
    exact h.child (hkids hp hq) hp (ElevenBand.kids_dvd hq)
  · intro p hp q hq
    exact h.childSquare (hkids hp hq) hp
  · intro p hp p' hp' q hq hd
    exact h.uniqueParent (hkids hp hq) hp hp' (ElevenBand.kids_dvd hq) hd

end ElevenForest

theorem eleven_one_five_mass_lt {D v : ℕ} {P : Finset ℕ}
    (hD : 0 < D) (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p) (h7 : 7 ∉ P)
    (hsum : ∑ p ∈ P, (p + 1).factorization 5 ≤ 1)
    (E : D * (∏ p ∈ P, (p + 1)) = 2 ^ v * 5 * (∏ p ∈ P, p)) :
    (2 : ℚ) ^ v * 5 / D < 121 / 100 := by
  classical
  let cap (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have five : Nat.Prime 5 := by decide
  have hK (q : ℕ) (hq : q.Prime) (hd : q ∣ 2 ^ v * 5) : q ∈ ({2, 5} : Finset ℕ) := by
    rcases hq.dvd_mul.mp hd with h | h
    · have e := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      simp [e]
    · have e := (Nat.prime_dvd_prime_iff_eq hq five).mp h
      simp [e]
  obtain ⟨Q, hQP, hQ, hmass⟩ := eleven_mass_le_caps hD hP hK (by positivity) E cap
    (fun q hq => ⟨one_add_le_B (hP q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ h => (h rfl).elim)
  push_cast at hmass
  let U := Q.filter (fun q => 5 ∣ q + 1)
  let T := Q.filter (fun q => ¬ 5 ∣ q + 1)
  let J := (T.erase 31).erase 127
  have hcap1 (q : ℕ) (hq : 2 ≤ q) : (1 : ℚ) ≤ cap q := by
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    dsimp only [cap]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hU : (∏ q ∈ U, cap q) ≤ 20 / 18 := by
    by_cases hh : U.Nonempty
    · obtain ⟨q, hq⟩ := hh
      have hqP := hQP (mem_filter.mp hq).1
      have hq5 := (mem_filter.mp hq).2
      have hq2 : q ≠ 2 := by have := (hP q hqP).2; omega
      have hq19 : 19 ≤ q := by
        obtain ⟨r, hr⟩ := (hP q hqP).1.odd_of_ne_two hq2
        have hd2 : 2 ∣ q + 1 := ⟨r + 1, by omega⟩
        have hd10 : 10 ∣ q + 1 := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hd2 hq5
        by_contra hn
        have hq7 := (hP q hqP).2
        have he : q = 9 := by omega
        exact (by decide : ¬Nat.Prime 9) (he ▸ (hP q hqP).1)
      have hqpos : 1 ≤ (q + 1).factorization 5 :=
        (five.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp hq5
      have hsingle : U = {q} := eq_singleton_iff_unique_mem.mpr ⟨hq, by
        intro r hr
        by_contra hne
        have hrP := hQP (mem_filter.mp hr).1
        have hrP' : r ∈ P.erase q := mem_erase.mpr ⟨hne, hrP⟩
        have hrpos : 1 ≤ (r + 1).factorization 5 :=
          (five.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp (mem_filter.mp hr).2
        have hle : (r + 1).factorization 5 ≤ ∑ p ∈ P.erase q, (p + 1).factorization 5 :=
          single_le_sum (f := fun p => (p + 1).factorization 5) (fun _ _ => Nat.zero_le _) hrP'
        have he := sum_erase_add P (fun p => (p + 1).factorization 5) hqP
        omega⟩
      rw [hsingle, prod_singleton]
      have h := B_anti (by decide : 2 ≤ 19) hq19
      norm_num [cap] at h ⊢
      exact h
    · rw [not_nonempty_iff_eq_empty.mp hh, prod_empty]
      norm_num
  have hJ : (∏ q ∈ J, cap q) ≤ 1 + (42 / 125 : ℚ) / (2 : ℚ) ^ (8 : ℕ) := by
    apply eleven_tail_caps (by decide : 6 ≤ 8)
    · intro q hq
      exact (hP q (hQP (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hq))).1)).1.two_le
    · intro q hq
      have hqT := mem_of_mem_erase (mem_of_mem_erase hq)
      obtain ⟨hqQ, hq5⟩ := mem_filter.mp hqT
      have hqP := hQP hqQ
      have hqge := (hP q hqP).2
      have hn7 : q ≠ 7 := fun e => h7 (e ▸ hqP)
      have hq31 : q ≠ 31 := ne_of_mem_erase (mem_of_mem_erase hq)
      have hq127 : q ≠ 127 := ne_of_mem_erase hq
      have hno3 : ¬3 ∣ q := by
        intro hd
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hqP).1).mp hd
        omega
      have hno3' : ¬3 ∣ q + 1 := by
        intro hd
        have h := hQ q hqQ 3 Nat.prime_three (by decide) hd
        simpa using h
      have hmod : q % 3 = 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k, q + 1 = 2 ^ k :=
        ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun {c} hc hd => by
          by_contra hc2
          have he : c = 2 ∨ c = 5 := by simpa using hQ q hqQ c hc hc2 hd
          exact hq5 ((he.resolve_left hc2) ▸ hd))⟩
      have hOdd : Odd k := by
        by_contra hn
        obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hn
        have hpow : (2 ^ k : ℕ) % 3 = 1 := by
          rw [ht, pow_add, ← mul_pow, Nat.pow_mod]
          simp
        omega
      have hmin : 4 ≤ k := by
        by_contra hk4
        have hb := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : k ≤ 3)
        norm_num at hb
        omega
      have h5k : k ≠ 5 := by
        intro e
        rw [e] at hk
        norm_num at hk
        omega
      have h7k : k ≠ 7 := by
        intro e
        rw [e] at hk
        norm_num at hk
        omega
      have h9k : k ≠ 9 := by
        intro e
        rw [e] at hk
        norm_num at hk
        have h511 : q = 511 := by omega
        have hprime := h511 ▸ (hP q hqP).1
        have hd : 7 ∣ 511 := by decide
        rcases (show Nat.Prime 511 from hprime).eq_one_or_self_of_dvd _ hd with h | h <;> norm_num at h
      obtain ⟨j, hj⟩ := hOdd
      have hshape : k = 8 + 3 + 2 * ((k - 11) / 2) := by omega
      exact ⟨_, hk.trans (congrArg (fun i : ℕ => 2 ^ i) hshape)⟩
  have hT : (∏ q ∈ T, cap q) ≤ (32 / 30) * (128 / 126) *
      (1 + (42 / 125 : ℚ) / (2 : ℚ) ^ (8 : ℕ)) := by
    have hsub : T ⊆ insert 31 (insert 127 J) := by
      intro q hq
      by_cases h31 : q = 31
      · simp [h31]
      by_cases h127 : q = 127
      · simp [h127]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h127, mem_erase.mpr ⟨h31, hq⟩⟩))
    have hn127 : 127 ∉ J := notMem_erase _ _
    have hn31 : 31 ∉ insert 127 J := by
      simp only [mem_insert, show (31 : ℕ) ≠ 127 by decide, false_or, J, mem_erase]
      simp
    calc
      _ ≤ ∏ q ∈ insert 31 (insert 127 J), cap q := by
        apply prod_le_prod_of_subset_of_one_le hsub
        · intro q hq
          exact (by norm_num : (0 : ℚ) ≤ 1).trans (hcap1 q
            (hP q (hQP (mem_filter.mp hq).1)).1.two_le)
        · intro q hq _
          apply hcap1
          simp only [mem_insert] at hq
          rcases hq with rfl | rfl | hq
          · decide
          · decide
          · exact (hP q (hQP (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hq))).1)).1.two_le
      _ = (32 / 30) * (128 / 126) * ∏ q ∈ J, cap q := by
        have h31 : cap 31 = (32 / 30 : ℚ) := by norm_num [cap]
        have h127 : cap 127 = (128 / 126 : ℚ) := by norm_num [cap]
        rw [prod_insert hn31, prod_insert hn127, h31, h127, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by norm_num)
  have hT0 : (0 : ℚ) ≤ ∏ q ∈ T, cap q := prod_nonneg fun q hq =>
    (by norm_num : (0 : ℚ) ≤ 1).trans (hcap1 q (hP q (hQP (mem_filter.mp hq).1)).1.two_le)
  apply hmass.trans_lt
  calc
    _ = (∏ q ∈ U, cap q) * (∏ q ∈ T, cap q) :=
      (prod_filter_mul_prod_filter_not Q (fun q => 5 ∣ q + 1) cap).symm
    _ ≤ (20 / 18) * ((32 / 30) * (128 / 126) * (1 + (42 / 125 : ℚ) / 2 ^ (8 : ℕ))) :=
      mul_le_mul hU hT hT0 (by norm_num)
    _ < 121 / 100 := by norm_num


namespace ElevenFixedLevel

open Finset ElevenForest
open scoped BigOperators

/-- A packet with one factor of five and no factor of three has mass below the window. -/
theorem no_one_five : NarrowExclusion 0 1 (5 / 4) := by
  intro D V hV hdisj _ hFive hBalance hLo _
  have hLedger : ratio V * (D : ℚ) = 2 ^ valuationSum 2 V * 5 := by
    simpa only [pow_zero, mul_one, pow_one] using hBalance
  have hD : D ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at hLedger
    exact (by positivity : 0 < (2 : ℚ) ^ valuationSum 2 V * 5).ne' hLedger.symm
  have hSeven : 7 ∉ V := fun hp => Finset.disjoint_left.mp hdisj hp (by decide)
  have hBal : D * (∏ p ∈ V, (p + 1)) = 2 ^ valuationSum 2 V * 5 * (∏ p ∈ V, p) := by
    apply balance_from_ratio (fun p hp => (hV.prime p hp).1)
    push_cast
    exact hLedger
  have hMass := eleven_one_five_mass_lt (Nat.pos_of_ne_zero hD) hV.prime hSeven hFive.le hBal
  have hRatio : ratio V = (2 : ℚ) ^ valuationSum 2 V * 5 / D :=
    (eq_div_iff (by exact_mod_cast hD)).mpr hLedger
  rw [← hRatio] at hMass
  have hThreshold : (121 / 100 : ℚ) < (5 / 4) * (1 - δ) := by norm_num [δ]
  exact (not_lt_of_ge hMass.le) (hThreshold.trans hLo)

end ElevenFixedLevel


namespace ElevenBand
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le exists_child)
structure WeakSupport (b : ℕ) (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ (p ≠ 5 → 7 < p) ∧ (p ≠ 5 → p ∉ ({5,7,17,67,83,331,661} : Finset ℕ))
  closed : ∀ p ∈ P, kids p ⊆ P
  noSquare : ∀ p ∈ P, ∀ q ∈ kids p, ¬q * q ∣ p + 1
  unique : ∀ p ∈ P, ∀ p' ∈ P, ∀ q ∈ kids p, q ∣ p' + 1 → p = p'
  budget : used P ≤ b


theorem Support.weak {b : ℕ} {P : Finset ℕ} (H : Support b P) : WeakSupport b P :=
  ⟨fun p hp => ⟨(H.prime p hp).1, (H.prime p hp).2.1,
    fun _ => (H.prime p hp).2.2.1, fun _ => (H.prime p hp).2.2.2⟩,
    H.closed, H.noSquare, H.unique, H.budget⟩

lemma weak_band_children_frontier {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) {X p : ℕ}
    (hp : p ∈ band P X) : kids p ⊆ frontier (pref P X) := by
  intro q hq
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  have hqP := H.closed p hpP hq
  obtain ⟨hqpr, hq3, _, _⟩ := H.prime q hqP
  obtain ⟨hppr, hp3, _, _⟩ := H.prime p hpP
  have hsmall := two_mul_le hqpr (by omega) hppr (by omega) (kids_dvd hq)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hqP, by omega⟩, ?_⟩
  intro r hr hd
  obtain ⟨hrP, hro⟩ := mem_filter.mp hr
  have h := H.unique p hpP r hrP q hq hd
  omega

lemma weak_band_cost {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) (X : ℕ) :
    used (band P X) ≤ b - used (pref P X) := by
  have hsub : pref P X ∪ band P X ⊆ P := by
    rw [prefix_union_band]
    exact filter_subset _ _
  have hle : used (pref P X ∪ band P X) ≤ used P :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hb := hle.trans H.budget
  rw [used, sum_union (prefix_disjoint_band P X)] at hb
  change used (band P X) ≤ b - used (pref P X)
  change used (pref P X) + used (band P X) ≤ b at hb
  omega

lemma weak_actual_mem_options {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) {t p : ℕ} (ht : 3 ≤ t)
    (hp : p ∈ band P (2 ^ t)) :
    actual p ∈ options t (b - used (pref P (2 ^ t))) (frontier (pref P (2 ^ t))) := by
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  obtain ⟨hppr, hp3, hp31, hp61⟩ := H.prime p hpP
  have h8 : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hn5 : p ≠ 5 := by omega
  have hcost : charge p ≤ b - used (pref P (2 ^ t)) :=
    (single_le_sum (f := charge) (fun _ _ => Nat.zero_le _) hp).trans (weak_band_cost H _)
  have hpar : p % 2 = 1 := hppr.eq_two_or_odd.resolve_left (by omega)
  have hpd : 2 ∣ p + 1 := ⟨p / 2 + 1, by omega⟩
  have hpos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpd
  have hle : 2 ^ (p + 1).factorization 2 ≤ 2 ^ (t + 1) := by
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
      (le_refl (p + 1).factorization 2)
    have hd' := Nat.le_of_dvd (Nat.succ_pos p) hd
    rw [pow_succ, Nat.mul_comm]
    have hEven : (2 * 2 ^ t) % 2 = 0 := by simp
    omega
  have hrange : (p + 1).factorization 2 < t + 2 :=
    Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hle)
  have hrepr : candidate ((p + 1).factorization 2) (charge p) (kids p) = actual p := by
    unfold candidate actual
    rw [← decompose p (H.noSquare p hpP)]
    simp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, mem_erase.mpr
    ⟨Nat.ne_of_gt hpos, mem_range.mpr hrange⟩,
    mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hcost),
    mem_image.mpr ⟨_, mem_powerset.mpr (weak_band_children_frontier H hp), hrepr⟩⟩⟩,
    hlo, hhi, screened_of_prime hppr hp3 (hp31 hn5) (hp61 hn5)⟩

/-- Every actual band gives one enumerated transition with disjoint child attribution. -/
theorem weak_band_transition_complete {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) (t : ℕ) (ht : 3 ≤ t) :
    (band P (2 ^ t)).image actual ∈
      transitions t (b - used (pref P (2 ^ t))) (frontier (pref P (2 ^ t))) := by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    exact weak_actual_mem_options H ht hp
  · refine ⟨?_, ?_⟩
    · rw [sum_image]
      · exact weak_band_cost H _
      · intro p _ q _ heq
        exact congrArg Choice.prime heq
    · intro c hc d hd hcd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hd
      rw [disjoint_left]
      intro q hq hq'
      exact hcd (congrArg actual (H.unique p (mem_filter.mp hp).1
        p' (mem_filter.mp hp').1 q hq (kids_dvd hq')))

private theorem weak_frontier_step {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) (X : ℕ) :
    (frontier (pref P X) \ (band P X).biUnion kids) ∪ band P X =
      frontier (pref P (2 * X)) := by
  rw [← prefix_union_band]
  ext q
  change (q ∈ frontier (pref P X) \ (band P X).biUnion kids ∪ band P X) ↔
    q ∈ (pref P X ∪ band P X).filter
      (fun q => ∀ p ∈ pref P X ∪ band P X, ¬q ∣ p + 1)
  simp only [mem_union, mem_sdiff, mem_biUnion, frontier, mem_filter]
  constructor
  · rintro (⟨⟨hq, hOld⟩, hNew⟩ | hq)
    · refine ⟨Or.inl hq, ?_⟩
      intro p hp hd
      rcases hp with hp | hp
      · exact hOld p hp hd
      · obtain ⟨hqpr, hq3, _, _⟩ := H.prime q (mem_filter.mp hq).1
        exact hNew ⟨p, hp, mem_kids hqpr hq3 hd⟩
    · refine ⟨Or.inr hq, ?_⟩
      intro p hp hd
      obtain ⟨hqP, hqX, _⟩ := mem_filter.mp hq
      obtain ⟨hqpr, hq3, _, _⟩ := H.prime q hqP
      have hbounded : p ∈ pref P (2 * X) := prefix_union_band P X ▸ mem_union.mpr hp
      obtain ⟨hpP, hpX⟩ := mem_filter.mp hbounded
      obtain ⟨hppr, hp3, _, _⟩ := H.prime p hpP
      have hle := two_mul_le hqpr (by omega) hppr (by omega) hd
      omega
  · rintro ⟨hq | hq, h⟩
    · refine Or.inl ⟨⟨hq, fun p hp => h p (Or.inl hp)⟩, ?_⟩
      rintro ⟨p, hp, hk⟩
      exact h p (Or.inr hp) (kids_dvd hk)
    · exact Or.inr hq

theorem weak_grow_actual {P : Finset ℕ} {b : ℕ} (H : WeakSupport b P) (X : ℕ) :
    growRoots (frontier (pref P X)) ((band P X).image actual) =
      frontier (pref P (2 * X)) := by
  simpa [growRoots, image_biUnion, image_image, Function.comp_def, actual]
    using weak_frontier_step H X

theorem WeakSupport.prefix_tail {b : ℕ} {P : Finset ℕ} (H : WeakSupport b P) (t : ℕ) (ht : 3 ≤ t) :
    weight P ≤ weight (pref P (2^t)) *
      tailRatio t ((frontier (pref P (2^t))).card + (b-used (pref P (2^t)))) := by
  classical
  let X := pref P (2^t)
  have hX : X ⊆ P := filter_subset _ _
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have hkid (p : ℕ) (hn : g p ≠ 1) : g p ∈ kids p := by
    obtain ⟨hp,h2,h3⟩ := (hg p).2.2.1 hn
    have h3' : g p ≠ 3 := by simpa using h3
    have := hp.two_le
    exact mem_kids hp (by omega) (hg p).1
  have hk (p : ℕ) (hc : g p ∈ P) : g p ∈ kids p :=
    hkid p (by have := (H.prime _ hc).2.1; omega)
  have hstep (p : ℕ) (hp : p ∈ P) (hc : g p ∈ P) : 2*g p ≤ p+1 :=
    two_mul_le (H.prime _ hc).1 (by have := (H.prime _ hc).2.1; omega)
      (H.prime _ hp).1 (by have := (H.prime _ hp).2.1; omega) (hg p).1
  have hinj (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P)
      (hc : g p ∈ P) (he : g p = g q) : p = q :=
    H.unique p hp q hq _ (hk _ hc) (he ▸ (hg q).1)
  have hopen (p : ℕ) (hp : p ∈ P \ X) (hc : g p ∈ X) : g p ∈ frontier X := by
    refine mem_filter.mpr ⟨hc,?_⟩
    intro q hq hd
    exact (mem_sdiff.mp hp).2 ((H.unique p (mem_sdiff.mp hp).1 q (hX hq) _ (hk p (hX hc)) hd) ▸ hq)
  have hsize (p : ℕ) (hp : p ∈ P \ X) : 2^t+1 ≤ p := by
    by_contra! hn
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,by omega⟩)
  have hm (p : ℕ) (hp : p ∈ P \ X) (hout : g p ∉ P) (h3 : ¬3 ∣ p+1) :
      ∃ k, p+1 = 2^k := by
    have hg1 : g p = 1 := by
      by_contra hn
      exact hout (H.closed p (mem_sdiff.mp hp).1 (hkid p hn))
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro c hcp hc2 hd
    exact h3 ((mem_singleton.mp ((hg p).2.1 hg1 c hcp hc2 hd)) ▸ hd)
  let Z := (P \ X).filter (fun p => g p ∉ P ∧ 3 ∣ p+1)
  have hz : Z ⊆ P := (filter_subset _ _).trans sdiff_subset
  have hdis : Disjoint X Z := disjoint_left.mpr fun p hxp hzp =>
    (mem_sdiff.mp (mem_filter.mp hzp).1).2 hxp
  have hledger : used (X ∪ Z) ≤ used P :=
    sum_le_sum_of_subset_of_nonneg (union_subset hX hz) (fun _ _ _ => Nat.zero_le _)
  have he : used (X ∪ Z) = used X + used Z := sum_union hdis
  have hc : Z.card ≤ used Z := by
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ used Z := sum_le_sum fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hp).2.2
  have hh := prefix_uniform_le hX (fun p hp => (H.prime p hp).1) hstep hinj hopen ht
    hsize hm (show Z.card ≤ b-used X by have := H.budget; omega)
  have hcap : cap (2^t+1) = ((2:ℚ)^t+2)/(2:ℚ)^t := by
    unfold cap
    push_cast
    ring_nf
  simpa only [weight,factor,pointWeight,tailRatio,hcap,mul_comm (_ ^ _) (_ / _),X] using hh


def viableOutside (A : Finset ℕ) (lo hi : ℚ) : ℕ → ℕ → Finset ℕ → ℕ → ℚ → Prop
  | 0,t,O,rem,M => M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem)
  | d+1,t,O,rem,M =>
    M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem) ∧
    ∃ C ∈ transitions t rem O, (∀ c ∈ C, c.prime.Prime ∧ c.prime ∉ A) ∧
      viableOutside A lo hi d (t+1) (growRoots O C) (rem-∑ c ∈ C,c.cost)
        (M*∏ c ∈ C,factor c.prime)

theorem WeakSupport.outside_complete {P A : Finset ℕ} {b : ℕ} (H : WeakSupport b P)
    (hdis : Disjoint P A) {lo hi : ℚ} (hl : lo ≤ weight P) (hu : weight P ≤ hi)
    (d t : ℕ) (ht : 3 ≤ t) :
    viableOutside A lo hi d t (frontier (pref P (2^t)))
      (b-used (pref P (2^t))) (weight (pref P (2^t))) := by
  have hhi : ∀ t : ℕ, weight (pref P (2^t)) ≤ hi := by
    intro t
    apply le_trans _ hu
    unfold weight
    apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    · intro p _; unfold factor; positivity
    · intro p _ _; unfold factor; exact le_add_of_nonneg_right (by positivity)
  have hlo (t : ℕ) (ht : 3 ≤ t) := hl.trans (H.prefix_tail t ht)
  induction d generalizing t with
  | zero => exact ⟨hhi t,hlo t ht⟩
  | succ d ih =>
    refine ⟨hhi t,hlo t ht,_,weak_band_transition_complete H t ht,?_,?_⟩
    · intro c hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      exact ⟨(H.prime _ (mem_filter.mp hp).1).1, disjoint_left.mp hdis (mem_filter.mp hp).1⟩
    · rw [weak_grow_actual H, ← actual_weight_step, Nat.sub_sub, ← actual_cost_step]
      simpa only [pow_succ',Nat.mul_comm 2 (2^t)] using ih (t+1) (by omega)

theorem Support.outside_empty {P A : Finset ℕ} {b : ℕ} (H : Support b P)
    (hdis : Disjoint P A) {lo hi : ℚ} (hl : lo ≤ weight P) (hu : weight P ≤ hi) (d : ℕ) :
    viableOutside A lo hi d 3 ∅ b 1 := by
  have hpre : pref P 8 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,h8⟩ := mem_filter.mp hp
    have h := H.prime p hp
    have he : p=8 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 8) h.1
  simpa [show 2^3=8 by decide,hpre,frontier,used,weight] using
    H.weak.outside_complete hdis hl hu d 3 (by decide)

theorem WeakSupport.outside_five {P A : Finset ℕ} {b : ℕ} (H : WeakSupport (b+1) P)
    (hf : 5 ∈ P) (hdis : Disjoint P A) {lo hi : ℚ}
    (hl : lo ≤ weight P) (hu : weight P ≤ hi) (d : ℕ) :
    viableOutside A lo hi d 3 {5} b (6/5) := by
  have hpre : pref P 8 = {5} := by
    ext p
    rw [pref,mem_filter,mem_singleton]
    constructor
    · intro ⟨hp,h8⟩
      by_contra hn
      obtain ⟨hpr,_,h7,_⟩ := H.prime p hp
      have := h7 hn
      have he : p=8 := by omega
      subst p
      exact (by decide : ¬ Nat.Prime 8) hpr
    · rintro rfl
      exact ⟨hf,by decide⟩
  have hfr : frontier ({5}:Finset ℕ) = {5} := by decide
  have hu5 : used {5} = 1 := by
    rw [used, Finset.sum_singleton]
    change ((2*3 : ℕ).factorization 3) = 1
    rw [Nat.factorization_mul (by decide : 2≠0) (by decide : 3≠0), Finsupp.add_apply]
    simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
  have hw : weight {5} = (6/5:ℚ) := by norm_num [weight,factor]
  simpa only [show 2^3=8 by decide,hpre,hfr,hu5,hw,Nat.add_sub_cancel]
    using H.outside_complete hdis hl hu d 3 (by decide)

end ElevenBand

/- Append after Forest.lean and the band checker defining ElevenBand.WeakSupport. -/

namespace ElevenForest

open Finset
open scoped BigOperators

/-- Add 5 as a terminal vertex so every odd non-three successor divisor
appears in the band support. -/
theorem PrimeForest.toWeakSupportWithFive {D b : ℕ} {V : Finset ℕ}
    (h : PrimeForest D V) (hfix : Disjoint V fixed)
    (h3 : valuationSum 3 V ≤ b) (h5 : valuationSum 5 V ≤ 1) :
    ElevenBand.WeakSupport (b + 1) (insert 5 V) := by
  have five : Nat.Prime 5 := by decide
  have hnot5 : 5 ∉ V := fun hp => by
    have := (h.prime 5 hp).2
    omega
  have hkids5 : ElevenBand.kids 5 = ∅ := by
    change (((2 * 3 : ℕ).primeFactors.erase 2).erase 3) = ∅
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    ext q
    simp [mem_erase] <;> tauto
  have kidsPrime {p q : ℕ} (hq : q ∈ ElevenBand.kids p) : q.Prime :=
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))
  have kidsGtThree {p q : ℕ} (hq : q ∈ ElevenBand.kids p) : 3 < q := by
    have h2 := ne_of_mem_erase (mem_of_mem_erase hq)
    have h3' := ne_of_mem_erase hq
    have hmin := (kidsPrime hq).two_le
    omega
  have kidsSimple {p q : ℕ} (hq : q ∈ ElevenBand.kids p) (hn : q ≠ 5) : SimplePrime q := by
    have hqPrime := kidsPrime hq
    have hq3 := kidsGtThree hq
    obtain ⟨j, hj⟩ := hqPrime.odd_of_ne_two (by omega)
    exact ⟨hqPrime, by omega⟩
  have chargeFive {p : ℕ} (hp : p ∈ V) :
      (p + 1).factorization 5 ≤ valuationSum 5 V :=
    single_le_sum (f := fun q => (q + 1).factorization 5) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨five, by decide, by simp, by simp⟩
    obtain ⟨hprime, hge⟩ := h.prime p hp
    have hnf : p ∉ fixed := fun hf => disjoint_left.mp hfix hp hf
    have hn7 : p ≠ 7 := fun e => hnf (by simp [e, fixed])
    exact ⟨hprime, by omega, fun _ => by omega, fun _ => hnf⟩
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp
    · simp [hkids5] at hq
    by_cases hn : q = 5
    · exact mem_insert.mpr (Or.inl hn)
    · exact mem_insert_of_mem (h.child (kidsSimple hq hn) hp (ElevenBand.kids_dvd hq))
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp
    · simp [hkids5] at hq
    by_cases hn : q = 5
    · subst q
      intro hsq
      have hle : 2 ≤ (p + 1).factorization 5 :=
        (five.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by simpa only [pow_two] using hsq)
      have := chargeFive hp
      omega
    · exact h.childSquare (kidsSimple hq hn) hp
  · intro p hp r hr q hq hd
    rcases mem_insert.mp hp with rfl | hp
    · simp [hkids5] at hq
    rcases mem_insert.mp hr with rfl | hr
    · have hh := ElevenBand.mem_kids (kidsPrime hq) (kidsGtThree hq) hd
      simp [hkids5] at hh
    by_cases hn : q = 5
    · subst q
      by_contra hne
      have hp5 : 1 ≤ (p + 1).factorization 5 :=
        (five.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (ElevenBand.kids_dvd hq)
      have hr5 : 1 ≤ (r + 1).factorization 5 :=
        (five.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp hd
      have hr' : r ∈ V.erase p := mem_erase.mpr ⟨Ne.symm hne, hr⟩
      have hle : (r + 1).factorization 5 ≤ ∑ q ∈ V.erase p, (q + 1).factorization 5 :=
        single_le_sum (f := fun q => (q + 1).factorization 5) (fun _ _ => Nat.zero_le _) hr'
      have he := sum_erase_add V (fun q => (q + 1).factorization 5) hp
      unfold valuationSum at h5
      omega
    · exact h.uniqueParent (kidsSimple hq hn) hp hr (ElevenBand.kids_dvd hq) hd
  · change (∑ p ∈ insert 5 V, (p + 1).factorization 3) ≤ b + 1
    have hcharge : (5 + 1 : ℕ).factorization 3 = 1 := by
      change (2 * 3 : ℕ).factorization 3 = 1
      rw [Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0), Finsupp.add_apply]
      simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
    rw [sum_insert hnot5, hcharge]
    change 1 + valuationSum 3 V ≤ b + 1
    omega

theorem PrimeForest.ratio_insert_five {D : ℕ} {V : Finset ℕ}
    (h : PrimeForest D V) :
    ratio (insert 5 V) = (6 / 5 : ℚ) * ratio V := by
  have hnot : 5 ∉ V := fun hp => by have := (h.prime 5 hp).2; omega
  unfold ratio
  rw [prod_insert hnot]
  norm_num

end ElevenForest



/-! Computational reflection for the exact band viability predicate. -/
namespace ElevenReplay

open Finset ElevenBand

def relLo (target : ℚ) : ℚ := target * (1 - 1 / 2^220)
def relHi (target : ℚ) : ℚ := target * (1 + 1 / 2^220)

/-- Modular exponentiation with structural fuel, for kernel reduction. -/
def modLoop (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let b := modLoop a m k (e / 2)
      (b * b * (if e % 2 = 0 then 1 else a)) % m

theorem modLoop_eq (a m k e : ℕ) (h : e < 2^k) :
    modLoop a m k e = ElevenBand.modPow a m e := by
  induction k generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    subst e
    simp [modLoop, ElevenBand.modPow]
  | succ k ih =>
    by_cases he : e = 0
    · subst e
      simp [modLoop, ElevenBand.modPow]
    · have hlt : e / 2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).2
          (by simpa only [pow_succ] using h)
      rw [modLoop, if_neg he, ih _ hlt]
      conv_rhs => rw [ElevenBand.modPow, if_neg he]

/-- Binary logarithm with a small structural bound on the number of bits. -/
def logLoop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if 2 ≤ n then logLoop k (n/2)+1 else 0

theorem logLoop_eq (k n : ℕ) (hn : n < 2^(k+1)) : logLoop k n = n.log2 := by
  induction k generalizing n with
  | zero =>
    have hs : ¬2 ≤ n := by
      norm_num at hn
      omega
    rw [logLoop, Nat.log2_def n, if_neg hs]
  | succ k ih =>
    rw [logLoop, Nat.log2_def n]
    by_cases hs : 2 ≤ n
    · have hhalf : n / 2 < 2^(k+1) := (Nat.div_lt_iff_lt_mul (by decide)).2
          (by simpa only [pow_succ] using hn)
      simp only [if_pos hs, ih _ hhalf]
    · simp only [if_neg hs]

private theorem band_lt_pow (t : ℕ) : 2 * 2^t < 2^(t+2) := by
  rw [pow_add, show (2:ℕ)^2 = 4 by decide]
  have := Nat.two_pow_pos t
  omega

def fastScreen (t p : ℕ) : Bool :=
  decide (7 < p ∧ p ∉ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) &&
  decide (∀ d ∈ smallDivisors, p = d ∨ p % d ≠ 0) &&
  (modLoop 2 p (t+2) (p-1) == 1 && modLoop 3 p (t+2) (p-1) == 1 &&
    modLoop 5 p (t+2) (p-1) == 1)

theorem fastScreen_of_screened {p t : ℕ} (h : Screened p) (hband : p ≤ 2 * 2^t) :
    fastScreen t p = true := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  have hpow : p - 1 < 2^(t+2) :=
    lt_of_le_of_lt ((Nat.sub_le p 1).trans hband) (band_lt_pow t)
  simp [fastScreen, modLoop_eq _ _ _ _ hpow, ha, hb, hd, he, hf]
  exact hc

/-- The unique power of two which can give a successor in the band. -/
def binaryExponent (t m : ℕ) : ℕ := logLoop (t+1) ((2 * 2^t) / m)

theorem binaryExponent_def (t m : ℕ) :
    binaryExponent t m = ((2 * 2^t) / m).log2 :=
  logLoop_eq _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (band_lt_pow t))

theorem binaryExponent_eq {t m i : ℕ} (hi : i ≠ 0)
    (hl : 2^t < 2^i * m - 1) (hu : 2^i * m - 1 ≤ 2 * 2^t) :
    binaryExponent t m = i := by
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hl
  have hl' : 2^t < 2^i * m := by omega
  have hv : 2^i * m ≤ 2 * 2^t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pow_succ, show (2:ℕ)^k * 2 * m = 2 * (2^k * m) by ac_rfl] at hu ⊢
    omega
  have hun : 2 * 2^t < 2^(i+1) * m := by
    rw [pow_succ, show (2:ℕ)^i * 2 * m = 2 * (2^i * m) by ac_rfl]
    omega
  have hlq := (Nat.le_div_iff_mul_le hm).2 hv
  have huq := (Nat.div_lt_iff_lt_mul hm).2 hun
  rw [binaryExponent_def]
  exact (Nat.log2_eq_iff (by omega)).2 ⟨hlq, huq⟩

/-- Generate just one binary exponent per child subset and ternary charge. -/
def fastOptions (t rem : ℕ) (roots : Finset ℕ) : List Choice :=
  ((roots.sort (· ≤ ·)).sublists'.flatMap fun L =>
    let C := L.toFinset
    (List.range (rem+1)).map fun j =>
      candidate (binaryExponent t (3^j * ∏ q ∈ C, q)) j C).filter fun c =>
    decide (2^t < c.prime ∧ c.prime ≤ 2 * 2^t) && fastScreen t c.prime

theorem children_subset_of_option {c : Choice} {t rem : ℕ} {O : Finset ℕ}
    (hc : c ∈ options t rem O) : c.children ⊆ O := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hc).1
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hj
  exact mem_powerset.mp hC

theorem mem_fastOptions_of_mem_options {c : Choice} {t rem : ℕ} {O : Finset ℕ}
    (hc : c ∈ options t rem O) : c ∈ fastOptions t rem O := by
  obtain ⟨hopt, hl, hu, hscreen⟩ := mem_filter.mp hc
  obtain ⟨i, hi0, hi⟩ := mem_biUnion.mp hopt
  obtain ⟨j, hj0, hj⟩ := mem_biUnion.mp hi
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hj
  have hbin : binaryExponent t (3^j * ∏ q ∈ C, q) = i := by
    apply binaryExponent_eq (mem_erase.mp hi0).1
    · simpa only [candidate, mul_assoc] using hl
    · simpa only [candidate, mul_assoc] using hu
  let L := (O.sort (· ≤ ·)).filter fun q => decide (q ∈ C)
  have hL : L.toFinset = C := by
    ext q
    simp only [L, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(mem_powerset.mp hC) h, h⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨L, List.mem_sublists'.mpr List.filter_sublist, ?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr (mem_range.mp hj0),
      by rw [hL, hbin]⟩
  · simp [hl, hu, fastScreen_of_screened hscreen hu]

/-- Enumerate feasible subsets without traversing impossible supersets. -/
def picks : List Choice → Finset ℕ → ℕ → List (Finset Choice)
  | [], _, _ => [∅]
  | c::cs, O, rem =>
    if c.cost ≤ rem ∧ c.children ⊆ O then
      picks cs O rem ++ (picks cs (O \ c.children) (rem-c.cost)).map (insert c)
    else picks cs O rem

theorem mem_picks {D : Finset Choice} {C : List Choice} {O : Finset ℕ} {rem : ℕ}
    (hitems : ∀ c ∈ D, c ∈ C) (hkids : ∀ c ∈ D, c.children ⊆ O)
    (hfit : Fits rem D) : D ∈ picks C O rem := by
  induction C generalizing D O rem with
  | nil =>
    have hD : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hitems)
    simp [picks, hD]
  | cons c cs ih =>
    by_cases hc : c ∈ D
    · have hcost := (single_le_sum (f := Choice.cost) (fun x hx => Nat.zero_le _) hc).trans hfit.1
      rw [picks, if_pos ⟨hcost, hkids c hc⟩, List.mem_append]
      right
      apply List.mem_map.mpr
      refine ⟨D.erase c, ih ?_ ?_ ?_, insert_erase hc⟩
      · intro x hx
        exact (List.mem_cons.mp (hitems x (mem_erase.mp hx).2)).resolve_left
          (mem_erase.mp hx).1
      · intro x hx q hq
        obtain ⟨hne, hxD⟩ := mem_erase.mp hx
        refine mem_sdiff.mpr ⟨hkids x hxD hq, ?_⟩
        exact fun hh => (Finset.disjoint_left.mp (hfit.2 x hxD c hc hne)) hq hh
      · obtain ⟨hE, hDisj⟩ := hfit
        refine ⟨?_, fun x hx y hy hne => hDisj x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hne⟩
        have hs := Finset.sum_erase_add D Choice.cost hc
        omega
    · have htail : ∀ x ∈ D, x ∈ cs := by
        intro x hx
        exact (List.mem_cons.mp (hitems x hx)).resolve_left (by rintro rfl; exact hc hx)
      have hh := ih htail hkids hfit
      by_cases h : c.cost ≤ rem ∧ c.children ⊆ O
      · rw [picks, if_pos h]
        exact List.mem_append_left _ hh
      · simpa only [picks, if_neg h] using hh

def replay (lo hi : ℚ) : ℕ → ℕ → Finset ℕ → ℕ → ℚ → Bool
  | 0, t, O, rem, M => decide (M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem))
  | d+1, t, O, rem, M =>
    decide (M ≤ hi ∧ lo ≤ M * tailRatio t (O.card+rem)) &&
    (picks (fastOptions t rem O) O rem).any (fun C =>
      replay lo hi d (t+1) (growRoots O C) (rem-∑ c ∈ C, c.cost)
        (M*∏ c ∈ C, factor c.prime))

theorem replay_complete {lo hi : ℚ} {d t : ℕ} {O : Finset ℕ} {rem : ℕ} {M : ℚ} :
    viable lo hi d t O rem M → replay lo hi d t O rem M = true := by
  induction d generalizing t O rem M with
  | zero => intro h; exact decide_eq_true h
  | succ d ih =>
    intro h
    obtain ⟨hhi, hlo, C, hC, hchild⟩ := h
    obtain ⟨hsubset, hfit⟩ := mem_filter.mp hC
    have hsub := mem_powerset.mp hsubset
    have hlist : C ∈ picks (fastOptions t rem O) O rem :=
      mem_picks (fun c hc => mem_fastOptions_of_mem_options (hsub hc))
        (fun c hc => children_subset_of_option (hsub hc)) hfit
    rw [replay, decide_eq_true (And.intro hhi hlo), Bool.true_and]
    exact List.any_eq_true.mpr ⟨C, hlist, ih hchild⟩

end ElevenReplay


/-! Integer comparison for replay, avoiding normalization of intermediate ratios. -/
namespace ElevenReplay

open Finset ElevenBand

structure Window where
  loNum : ℕ
  loDen : ℕ
  hiNum : ℕ
  hiDen : ℕ

def Window.lower (w : Window) : ℚ := (w.loNum : ℚ) / w.loDen
def Window.upper (w : Window) : ℚ := (w.hiNum : ℚ) / w.hiDen

def window (n d : ℕ) : Window :=
  ⟨n * (2^220 - 1), d * 2^220, n * (2^220 + 1), d * 2^220⟩

def guard (w : Window) (t roots rem num den : ℕ) : Bool :=
  let X := 2^t
  let k := roots + rem
  decide (num*w.hiDen ≤ w.hiNum*den) &&
    decide (w.loNum * (den*(X-2)*X^k) ≤ num*X*(X+2)^k * w.loDen)

theorem guard_of_bounds (w : Window) {t roots rem num den : ℕ}
    (ht : 3 ≤ t) (hld : 0 < w.loDen) (hhd : 0 < w.hiDen) (hd : 0 < den)
    (hhi : (num : ℚ) / den ≤ w.upper)
    (hlo : w.lower ≤ (num : ℚ) / den * tailRatio t (roots+rem)) :
    guard w t roots rem num den = true := by
  let X : ℕ := 2^t
  let k := roots+rem
  have hX : 2 < X :=
    lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_right (by decide) ht)
  have hden : (0 : ℚ) < den := by exact_mod_cast hd
  have hhd' : (0 : ℚ) < w.hiDen := by exact_mod_cast hhd
  have hld' : (0 : ℚ) < w.loDen := by exact_mod_cast hld
  have hprod : 0 < den * (X-2) * X^k :=
    Nat.mul_pos (Nat.mul_pos hd (Nat.sub_pos_of_lt hX)) (Nat.pow_pos (by omega))
  have hprod' : (0 : ℚ) < (↑(den*(X-2)*X^k) : ℚ) := by exact_mod_cast hprod
  have htail :
      (num : ℚ) / den * tailRatio t k =
        (↑(num*X*(X+2)^k) : ℚ) / (↑(den*(X-2)*X^k) : ℚ) := by
    have hsub : 2 ≤ X := Nat.le_of_lt hX
    simp only [tailRatio, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hsub,
      Nat.cast_ofNat, Nat.cast_pow, X, div_pow, div_mul_div_comm, mul_assoc]
  have hhi' : num*w.hiDen ≤ w.hiNum*den := by
    exact_mod_cast (div_le_div_iff₀ hden hhd').mp hhi
  have hlo' : w.loNum * (den*(X-2)*X^k) ≤ num*X*(X+2)^k * w.loDen := by
    rw [htail] at hlo
    exact_mod_cast (div_le_div_iff₀ hld' hprod').mp hlo
  simp [guard, X, k, hhi', hlo']

def replayNat (w : Window) : ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, O, rem, num, den => guard w t O.card rem num den
  | d+1, t, O, rem, num, den =>
    guard w t O.card rem num den &&
    (picks (fastOptions t rem O) O rem).any (fun C =>
      replayNat w d (t+1) (growRoots O C) (rem-∑ c ∈ C, c.cost)
        (num * ∏ c ∈ C, (c.prime+1)) (den * ∏ c ∈ C, c.prime))

lemma mass_fraction (num den : ℕ) (C : Finset Choice)
    (h : ∀ c ∈ C, 0 < c.prime) :
    (num : ℚ) / den * ∏ c ∈ C, factor c.prime =
      (↑(num * ∏ c ∈ C, (c.prime+1)) : ℚ) / (↑(den * ∏ c ∈ C,c.prime) : ℚ) := by
  simp only [Nat.cast_mul, Nat.cast_prod, ← Finset.prod_div_distrib, ← div_mul_div_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  have hc' : (0 : ℚ) < c.prime := by exact_mod_cast h c hc
  simp only [factor, Nat.cast_add, Nat.cast_one]
  field_simp

theorem replayNat_complete (w : Window) (hld : 0 < w.loDen) (hhd : 0 < w.hiDen)
    {fuel t rem num den : ℕ} {O : Finset ℕ}
    (ht : 3 ≤ t) (hden : 0 < den)
    (h : viable w.lower w.upper fuel t O rem ((num : ℚ) / den)) :
    replayNat w fuel t O rem num den = true := by
  induction fuel generalizing t O rem num den with
  | zero =>
    exact guard_of_bounds w ht hld hhd hden h.1 h.2
  | succ fuel ih =>
    obtain ⟨hhi, hlo, C, hC, hchild⟩ := h
    obtain ⟨hsubset, hfit⟩ := mem_filter.mp hC
    have hsub := mem_powerset.mp hsubset
    have hlist : C ∈ picks (fastOptions t rem O) O rem :=
      mem_picks (fun c hc => mem_fastOptions_of_mem_options (hsub hc))
        (fun c hc => children_subset_of_option (hsub hc)) hfit
    have hpr (c : Choice) (hc : c ∈ C) : 0 < c.prime :=
      (Nat.two_pow_pos t).trans ((mem_filter.mp (hsub hc)).2.1)
    have hD : 0 < den * ∏ c ∈ C, c.prime :=
      Nat.mul_pos hden (Finset.prod_pos hpr)
    rw [mass_fraction num den C hpr] at hchild
    simp only [replayNat, guard_of_bounds w ht hld hhd hden hhi hlo, Bool.true_and]
    exact List.any_eq_true.mpr ⟨C, hlist, ih (by omega) hD hchild⟩

end ElevenReplay

namespace ElevenReplay
open Finset ElevenBand

/-- Only proper divisors reject a candidate, so the table may be enlarged freely. -/
def trialDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 173, 181, 191, 197, 211, 227, 229, 233, 241, 281, 337, 347, 349, 379, 383, 389, 401, 421, 431, 449, 593, 743, 761, 787, 911, 1103, 1201, 1223, 1289, 1447, 1499, 1531, 1873, 1889, 2707, 3671, 4099, 5197, 5821, 6563, 9241]

def trialModulus : ℕ := 43503999286347418320480418861532754025250777304232736120844965978193522230622195503822645668906433728473920387962046282655041610097754853041682992617973764908005171256962944470

def trialPass (p : ℕ) : Bool :=
  let g := Nat.gcd p trialModulus
  g == 1 || (g == p && trialDivisors.all fun d => decide (d ≤ 1 ∨ p = d ∨ p % d ≠ 0))

lemma trialPass_prime {p : ℕ} (hp : p.Prime) : trialPass p = true := by
  have hdiv := hp.eq_one_or_self_of_dvd (Nat.gcd p trialModulus) (Nat.gcd_dvd_left _ _)
  rcases hdiv with h|h
  · simp [trialPass,h]
  · simp only [trialPass,h,beq_self_eq_true,Bool.true_and,Bool.or_eq_true]
    right
    apply List.all_eq_true.mpr
    intro d _
    apply decide_eq_true
    by_cases hm : p % d = 0
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with rfl|hd
      · exact Or.inl le_rfl
      · exact Or.inr (Or.inl hd.symm)
    · exact Or.inr (Or.inr hm)

def trialOptions (A : Finset ℕ) (t rem : ℕ) (O : Finset ℕ) : List Choice :=
  ((O.sort (· ≤ ·)).sublists.flatMap fun L =>
    let C := L.toFinset
    (List.range (rem+1)).map fun j =>
      candidate (binaryExponent t (3^j * ∏ q ∈ C,q)) j C).filter fun c =>
        decide (2^t < c.prime ∧ c.prime ≤ 2*2^t ∧ c.prime ∉ A ∧
          c.prime ∉ ({5,7,17,67,83,331,661}:Finset ℕ)) && trialPass c.prime

theorem mem_trialOptions {A : Finset ℕ} {c : Choice} {t rem : ℕ} {O : Finset ℕ}
    (hc : c ∈ options t rem O) (hp : c.prime.Prime) (ha : c.prime ∉ A) :
    c ∈ trialOptions A t rem O := by
  obtain ⟨hopt, hlo, hhi, hscreen⟩ := mem_filter.mp hc
  obtain ⟨i, hi0, hi⟩ := mem_biUnion.mp hopt
  obtain ⟨j, hj0, hj⟩ := mem_biUnion.mp hi
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hj
  have hbin : binaryExponent t (3^j * ∏ q ∈ C, q) = i := by
    apply binaryExponent_eq (mem_erase.mp hi0).1
    · simpa only [candidate, mul_assoc] using hlo
    · simpa only [candidate, mul_assoc] using hhi
  let L := (O.sort (· ≤ ·)).filter fun q => decide (q ∈ C)
  have hL : L.toFinset = C := by
    ext q
    simp only [L, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(mem_powerset.mp hC) h, h⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨L, List.mem_sublists.mpr List.filter_sublist, ?_⟩, ?_⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr (mem_range.mp hj0), by rw [hL, hbin]⟩
  · simp [hlo, hhi, ha, hscreen.2.1, trialPass_prime hp]


def replayAvoid (A : Finset ℕ) (w : Window) : ℕ → ℕ → Finset ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, O, rem, num, den => guard w t O.card rem num den
  | d+1, t, O, rem, num, den =>
    guard w t O.card rem num den &&
    (picks (trialOptions A t rem O) O rem).any (fun C =>
      replayAvoid A w d (t+1) (growRoots O C) (rem-∑ c ∈ C, c.cost)
        (num * ∏ c ∈ C, (c.prime+1)) (den * ∏ c ∈ C, c.prime))

theorem replayAvoid_complete (A : Finset ℕ) (w : Window) (hld : 0 < w.loDen) (hhd : 0 < w.hiDen)
    {fuel t rem num den : ℕ} {O : Finset ℕ}
    (ht : 3 ≤ t) (hden : 0 < den)
    (h : viableOutside A w.lower w.upper fuel t O rem ((num : ℚ) / den)) :
    replayAvoid A w fuel t O rem num den = true := by
  induction fuel generalizing t O rem num den with
  | zero =>
    exact guard_of_bounds w ht hld hhd hden h.1 h.2
  | succ fuel ih =>
    obtain ⟨hhi, hlo, C, hC, hban, hchild⟩ := h
    obtain ⟨hsubset, hfit⟩ := mem_filter.mp hC
    have hsub := mem_powerset.mp hsubset
    have hlist : C ∈ picks (trialOptions A t rem O) O rem :=
      mem_picks (fun c hc => mem_trialOptions (hsub hc) (hban c hc).1 (hban c hc).2)
        (fun c hc => children_subset_of_option (hsub hc)) hfit
    have hpr (c : Choice) (hc : c ∈ C) : 0 < c.prime :=
      (Nat.two_pow_pos t).trans ((mem_filter.mp (hsub hc)).2.1)
    have hD : 0 < den * ∏ c ∈ C, c.prime :=
      Nat.mul_pos hden (Finset.prod_pos hpr)
    rw [mass_fraction num den C hpr] at hchild
    simp only [replayAvoid, guard_of_bounds w ht hld hhd hden hhi hlo, Bool.true_and]
    exact List.any_eq_true.mpr ⟨C, hlist, ih (by omega) hD hchild⟩



theorem no_avoiding_of_guard {A : Finset ℕ} (w : Window) (hld : 0 < w.loDen)
    (hhd : 0 < w.hiDen) (d : ℕ) (O : Finset ℕ) (r n m : ℕ) (hm : 0 < m)
    (hz : replayAvoid A w d 3 O r n m = false) :
    ¬ viableOutside A w.lower w.upper d 3 O r ((n:ℚ)/m) := by
  intro h
  have he := replayAvoid_complete A w hld hhd (by decide : 3 ≤ 3) hm h
  rw [hz] at he
  contradiction

end ElevenReplay

namespace ElevenReplay
open Finset ElevenBand

theorem disjoint_mass_obstruction {V W : Finset ℕ}
    (hV : Support 4 V) (hW : WeakSupport 4 (insert 5 W)) (h5 : 5 ∉ W)
    (hd : Disjoint V W)
    (hVl : (81/64:ℚ)*(1-1/2^220) < weight V)
    (hVu : weight V < (81/64:ℚ)*(1+1/2^220))
    (hWl : (135/128:ℚ)*(1-1/2^220) < weight W)
    (hWu : weight W < (135/128:ℚ)*(1+1/2^220))
    (n23 : replayAvoid {23} (window 81 64) 6 3 ∅ 4 1 1 = false)
    (n31 : replayAvoid {31} (window 81 64) 5 3 ∅ 4 1 1 = false)
    (n47 : replayAvoid {47} (window 81 64) 9 3 ∅ 4 1 1 = false)
    (nc : replayAvoid {23,31,47} (window 81 64) 29 3 {5} 3 6 5 = false) : False := by
  let w := window 81 64
  have hld : 0 < w.loDen := by decide
  have hhd : 0 < w.hiDen := by decide
  have hl : w.lower = (81/64:ℚ)*(1-1/2^220) := by norm_num [w,window,Window.lower]
  have hu : w.upper = (81/64:ℚ)*(1+1/2^220) := by norm_num [w,window,Window.upper]
  have forced {p d : ℕ} (hz : replayAvoid {p} w d 3 ∅ 4 1 1 = false) : p ∈ V := by
    by_contra hn
    have hdis : Disjoint V {p} := Finset.disjoint_singleton_right.mpr hn
    have hh := hV.outside_empty (lo:=w.lower) (hi:=w.upper) hdis (by rw [hl]; exact hVl.le) (by rw [hu]; exact hVu.le) d
    exact no_avoiding_of_guard w hld hhd d ∅ 4 1 1 (by decide) hz (by simpa using hh)
  have hA : ({23,31,47}:Finset ℕ) ⊆ V := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact forced n23
    · exact forced n31
    · exact forced n47
  have hdis : Disjoint (insert 5 W) ({23,31,47}:Finset ℕ) := by
    apply disjoint_left.mpr
    intro p hp hpa
    rcases mem_insert.mp hp with rfl | hp
    · exact (by decide : 5 ∉ ({23,31,47}:Finset ℕ)) hpa
    · exact disjoint_left.mp hd (hA hpa) hp
  have hw : weight (insert 5 W) = (6/5:ℚ)*weight W := by
    unfold weight
    rw [prod_insert h5]
    norm_num [factor]
  have whl : w.lower ≤ weight (insert 5 W) := by rw [hl,hw]; linarith
  have whu : weight (insert 5 W) ≤ w.upper := by rw [hu,hw]; linarith
  have hh := hW.outside_five (b:=3) (mem_insert_self ..) hdis whl whu 29
  exact no_avoiding_of_guard w hld hhd 29 {5} 3 6 5 (by decide) nc (by simpa using hh)

end ElevenReplay



/- Append after Band.lean, WeakBand.inc, and the integer Window and guard.
   Only the completeness proof uses Finset and Rat. -/

namespace ElevenReplay

open Finset ElevenBand
open scoped BigOperators

structure RawChoice where
  prime : ℕ
  cost : ℕ
  children : List ℕ

def RawChoice.toChoice (c : RawChoice) : Choice :=
  ⟨c.prime, c.cost, c.children.toFinset⟩

def rawCandidate (t j : ℕ) (children : List ℕ) : RawChoice :=
  let odd := 3 ^ j * children.prod
  ⟨2 ^ binaryExponent t odd * odd - 1, j, children⟩

def rawFixed : List ℕ := [5, 7, 17, 67, 83, 331, 661]

/-- Enumerate the same child masks and charges as the paired transition. -/
def rawOptions (pass : ℕ → Bool) (banned : List ℕ) (t rem : ℕ)
    (roots : List ℕ) : List RawChoice :=
  (roots.sublists.flatMap fun children =>
    (List.range (rem + 1)).map (fun j => rawCandidate t j children)).filter fun c =>
    decide (2 ^ t < c.prime ∧ c.prime ≤ 2 * 2 ^ t) &&
      !banned.contains c.prime && !rawFixed.contains c.prime && pass c.prime

theorem rawOptions_complete {pass : ℕ → Bool}
    (hpass : ∀ p : ℕ, p.Prime → pass p = true)
    {banned R : List ℕ} {c : Choice} {t rem : ℕ} (hR : R.Nodup)
    (hc : c ∈ options t rem R.toFinset) (hp : c.prime.Prime)
    (ha : c.prime ∉ banned.toFinset) :
    ∃ r ∈ rawOptions pass banned t rem R, r.toChoice = c := by
  obtain ⟨hopt, hlo, hhi, hscreen⟩ := mem_filter.mp hc
  obtain ⟨i, hi0, hi⟩ := mem_biUnion.mp hopt
  obtain ⟨j, hj0, hj⟩ := mem_biUnion.mp hi
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hj
  let L := R.filter fun q => decide (q ∈ C)
  have hL : L.toFinset = C := by
    ext q
    simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp ((mem_powerset.mp hC) h), h⟩⟩
  have hLN : L.Nodup := hR.filter _
  have hprod : L.prod = ∏ q ∈ C, q := by
    rw [← hL]
    simpa using (List.prod_toFinset (fun q : ℕ => q) hLN).symm
  have hbin : binaryExponent t (3 ^ j * ∏ q ∈ C, q) = i := by
    apply binaryExponent_eq (mem_erase.mp hi0).1
    · simpa only [candidate, mul_assoc] using hlo
    · simpa only [candidate, mul_assoc] using hhi
  have he : (rawCandidate t j L).toChoice = candidate i j C := by
    simp only [rawCandidate, RawChoice.toChoice, hprod, hbin, hL, candidate, mul_assoc]
  have hm : (rawCandidate t j L).prime = (candidate i j C).prime := congrArg Choice.prime he
  have ha' : (candidate i j C).prime ∉ banned := fun h => ha (List.mem_toFinset.mpr h)
  have hfixed : (candidate i j C).prime ∉ rawFixed := by
    simpa [rawFixed] using hscreen.2.1
  refine ⟨rawCandidate t j L, List.mem_filter.mpr ⟨?_, ?_⟩, he⟩
  · exact List.mem_flatMap.mpr ⟨L, List.mem_sublists.mpr List.filter_sublist,
      List.mem_map.mpr ⟨j, List.mem_range.mpr (mem_range.mp hj0), rfl⟩⟩
  · simp [hm, hlo, hhi, ha', hfixed, hpass _ hp]

def rawRemove (roots children : List ℕ) : List ℕ :=
  roots.filter (fun p => !children.contains p)

def rawFits (c : RawChoice) (roots : List ℕ) (rem : ℕ) : Bool :=
  decide (c.cost ≤ rem) && c.children.all roots.contains

def rawPicks : List RawChoice → List ℕ → ℕ → List (List RawChoice)
  | [], _, _ => [[]]
  | c :: rest, roots, rem =>
    if rawFits c roots rem then
      rawPicks rest roots rem ++
        (rawPicks rest (rawRemove roots c.children) (rem - c.cost)).map (c :: ·)
    else rawPicks rest roots rem

private theorem rawRemove_toFinset (R children : List ℕ) :
    (rawRemove R children).toFinset = R.toFinset \ children.toFinset := by
  ext p
  simp [rawRemove]

private theorem rawFits_of_fit {r : RawChoice} {R : List ℕ} {rem : ℕ}
    (hrem : r.toChoice.cost ≤ rem) (hchildren : r.toChoice.children ⊆ R.toFinset) :
    rawFits r R rem = true := by
  simp only [rawFits, show r.cost ≤ rem from hrem, decide_true, Bool.true_and]
  exact List.all_eq_true.mpr (fun p hp =>
    List.contains_iff_mem.mpr (List.mem_toFinset.mp (hchildren (List.mem_toFinset.mpr hp))))

/-- A Finset transition can be selected without duplicating any witness. -/
theorem rawPicks_complete {D : Finset Choice} {O : List RawChoice}
    {R : List ℕ} {rem : ℕ}
    (hitems : ∀ c ∈ D, ∃ r ∈ O, r.toChoice = c)
    (hkids : ∀ c ∈ D, c.children ⊆ R.toFinset) (hfit : Fits rem D) :
    ∃ L ∈ rawPicks O R rem, (L.map RawChoice.toChoice).Nodup ∧
      (L.map RawChoice.toChoice).toFinset = D := by
  classical
  induction O generalizing D R rem with
  | nil =>
    have hD : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by simpa using hitems)
    exact ⟨[], by simp [rawPicks], by simp, by simp [hD]⟩
  | cons r rest ih =>
    let c := r.toChoice
    by_cases hc : c ∈ D
    · have hcost := (single_le_sum (f := Choice.cost) (fun _ _ => Nat.zero_le _) hc).trans hfit.1
      have hguard := rawFits_of_fit hcost (hkids c hc)
      have htail : ∀ x ∈ D.erase c, ∃ s ∈ rest, s.toChoice = x := by
        intro x hx
        obtain ⟨hne, hxD⟩ := mem_erase.mp hx
        obtain ⟨s, hs, hEq⟩ := hitems x hxD
        refine ⟨s, (List.mem_cons.mp hs).resolve_left ?_, hEq⟩
        rintro rfl
        exact hne hEq.symm
      have hsub : ∀ x ∈ D.erase c, x.children ⊆ (rawRemove R r.children).toFinset := by
        intro x hx p hp
        obtain ⟨hne, hxD⟩ := mem_erase.mp hx
        rw [rawRemove_toFinset]
        exact mem_sdiff.mpr ⟨hkids x hxD hp, fun h =>
          disjoint_left.mp (hfit.2 x hxD c hc hne) hp h⟩
      have hfit' : Fits (rem - r.cost) (D.erase c) := by
        obtain ⟨hBudget, hDisjoint⟩ := hfit
        refine ⟨?_, fun x hx y hy hne =>
          hDisjoint x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hne⟩
        have hsum := sum_erase_add D Choice.cost hc
        change _ + r.cost = _ at hsum
        omega
      obtain ⟨L, hL, hNodup, hEq⟩ := ih htail hsub hfit'
      refine ⟨r :: L, ?_, ?_, ?_⟩
      · rw [rawPicks, if_pos hguard]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun h => ?_, hNodup⟩
        have hh := List.mem_toFinset.mpr h
        rw [hEq] at hh
        exact (ne_of_mem_erase hh) rfl
      · rw [List.map_cons, List.toFinset_cons, hEq, insert_erase hc]
    · have htail : ∀ x ∈ D, ∃ s ∈ rest, s.toChoice = x := by
        intro x hx
        obtain ⟨s, hs, hEq⟩ := hitems x hx
        refine ⟨s, (List.mem_cons.mp hs).resolve_left ?_, hEq⟩
        intro hsr
        apply hc
        change r.toChoice ∈ D
        rw [← hsr, hEq]
        exact hx
      obtain ⟨L, hL, hNodup, hEq⟩ := ih htail hkids hfit
      refine ⟨L, ?_, hNodup, hEq⟩
      by_cases hguard : rawFits r R rem = true
      · rw [rawPicks, if_pos hguard]
        exact List.mem_append_left _ hL
      · simpa only [rawPicks, if_neg hguard] using hL

def rawGrow (R : List ℕ) (L : List RawChoice) : List ℕ :=
  (rawRemove R (L.flatMap RawChoice.children) ++ L.map RawChoice.prime).dedup.insertionSort (· ≤ ·)

theorem rawGrow_nodup (R : List ℕ) (L : List RawChoice) : (rawGrow R L).Nodup :=
  (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)

theorem rawGrow_sorted (R : List ℕ) (L : List RawChoice) : (rawGrow R L).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort (· ≤ ·) _

theorem rawGrow_toFinset (R : List ℕ) (L : List RawChoice) :
    (rawGrow R L).toFinset = growRoots R.toFinset (L.map RawChoice.toChoice).toFinset := by
  ext p
  simp [rawGrow, growRoots, rawRemove, RawChoice.toChoice]

theorem rawGrow_eq_sort (R : List ℕ) (L : List RawChoice) :
    rawGrow R L = (growRoots R.toFinset (L.map RawChoice.toChoice).toFinset).sort (· ≤ ·) := by
  have h := (List.toFinset_sort (· ≤ ·) (rawGrow_nodup R L)).mpr (rawGrow_sorted R L)
  rw [rawGrow_toFinset] at h
  exact h.symm

/-- Integer arithmetic and lists alone are used below this evaluation entry point. -/
def replayListAvoid (pass : ℕ → Bool) (banned : List ℕ) (w : Window) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, R, rem, num, den => guard w t R.length rem num den
  | d + 1, t, R, rem, num, den =>
    guard w t R.length rem num den &&
      (rawPicks (rawOptions pass banned t rem R) R rem).any (fun L =>
        replayListAvoid pass banned w d (t + 1) (rawGrow R L)
          (rem - (L.map RawChoice.cost).sum)
          (num * (L.map (fun c => c.prime + 1)).prod)
          (den * (L.map RawChoice.prime).prod))

theorem replayListAvoid_complete (pass : ℕ → Bool) (banned : List ℕ)
    (hpass : ∀ p : ℕ, p.Prime → pass p = true)
    (w : Window) (hld : 0 < w.loDen) (hhd : 0 < w.hiDen)
    {fuel t rem num den : ℕ} {R : List ℕ} (hR : R.Nodup)
    (ht : 3 ≤ t) (hden : 0 < den)
    (h : viableOutside banned.toFinset w.lower w.upper fuel t R.toFinset rem
      ((num : ℚ) / den)) :
    replayListAvoid pass banned w fuel t R rem num den = true := by
  induction fuel generalizing t R rem num den with
  | zero =>
    change guard w t R.length rem num den = true
    rw [← List.toFinset_card_of_nodup hR]
    exact guard_of_bounds w ht hld hhd hden h.1 h.2
  | succ fuel ih =>
    obtain ⟨hhi, hlo, D, hD, hban, hchild⟩ := h
    obtain ⟨hsubset, hfit⟩ := mem_filter.mp hD
    have hsub := mem_powerset.mp hsubset
    obtain ⟨L, hL, hN, hEq⟩ := rawPicks_complete
      (fun c hc => rawOptions_complete hpass hR (hsub hc) (hban c hc).1 (hban c hc).2)
      (fun c hc => children_subset_of_option (hsub hc)) hfit
    have hs : (L.map RawChoice.cost).sum = ∑ c ∈ D, c.cost := by
      rw [← hEq, List.sum_toFinset Choice.cost hN, List.map_map]
      rfl
    have hp : (L.map RawChoice.prime).prod = ∏ c ∈ D, c.prime := by
      rw [← hEq, List.prod_toFinset Choice.prime hN, List.map_map]
      rfl
    have hn : (L.map (fun c => c.prime + 1)).prod = ∏ c ∈ D, (c.prime + 1) := by
      rw [← hEq, List.prod_toFinset (fun c : Choice => c.prime + 1) hN, List.map_map]
      rfl
    have hguard : guard w t R.length rem num den = true := by
      rw [← List.toFinset_card_of_nodup hR]
      exact guard_of_bounds w ht hld hhd hden hhi hlo
    have hpr (c : Choice) (hc : c ∈ D) : 0 < c.prime := (hban c hc).1.pos
    rw [mass_fraction num den D hpr] at hchild
    simp only [replayListAvoid, hguard, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨L, hL, ?_⟩
    rw [hs, hp, hn]
    apply ih (R := rawGrow R L) (rawGrow_nodup R L) (by omega)
      (Nat.mul_pos hden (Finset.prod_pos hpr))
    simpa only [rawGrow_toFinset, hEq] using hchild

theorem no_avoiding_of_list_guard {pass : ℕ → Bool} {banned R : List ℕ}
    (hpass : ∀ p : ℕ, p.Prime → pass p = true)
    (w : Window) (hld : 0 < w.loDen) (hhd : 0 < w.hiDen)
    (hR : R.Nodup) (d r num den : ℕ) (hden : 0 < den)
    (hfalse : replayListAvoid pass banned w d 3 R r num den = false) :
    ¬ viableOutside banned.toFinset w.lower w.upper d 3 R.toFinset r ((num : ℚ) / den) := by
  intro h
  have ht := replayListAvoid_complete pass banned hpass w hld hhd hR
    (by decide : 3 ≤ 3) hden h
  rw [hfalse] at ht
  contradiction

end ElevenReplay


namespace ElevenReplay
open Finset ElevenBand

theorem list_disjoint_mass_obstruction {V W : Finset ℕ}
    (hV : Support 4 V) (hW : WeakSupport 4 (insert 5 W)) (h5 : 5 ∉ W)
    (hd : Disjoint V W)
    (hVl : (81/64:ℚ)*(1-1/2^220) < weight V)
    (hVu : weight V < (81/64:ℚ)*(1+1/2^220))
    (hWl : (135/128:ℚ)*(1-1/2^220) < weight W)
    (hWu : weight W < (135/128:ℚ)*(1+1/2^220))
    (n23 : replayListAvoid trialPass [23] (window 81 64) 6 3 [] 4 1 1 = false)
    (n31 : replayListAvoid trialPass [31] (window 81 64) 5 3 [] 4 1 1 = false)
    (n47 : replayListAvoid trialPass [47] (window 81 64) 9 3 [] 4 1 1 = false)
    (nc : replayListAvoid trialPass [23,31,47] (window 81 64) 29 3 [5] 3 6 5 = false) : False := by
  let w := window 81 64
  have hld : 0 < w.loDen := by decide
  have hhd : 0 < w.hiDen := by decide
  have hl : w.lower = (81/64:ℚ)*(1-1/2^220) := by norm_num [w,window,Window.lower]
  have hu : w.upper = (81/64:ℚ)*(1+1/2^220) := by norm_num [w,window,Window.upper]
  have forced {p d : ℕ} (hz : replayListAvoid trialPass [p] w d 3 [] 4 1 1 = false) : p ∈ V := by
    by_contra hn
    have hdis : Disjoint V {p} := Finset.disjoint_singleton_right.mpr hn
    have hh := hV.outside_empty (lo:=w.lower) (hi:=w.upper) hdis (by rw [hl]; exact hVl.le) (by rw [hu]; exact hVu.le) d
    exact no_avoiding_of_list_guard (pass:=trialPass) (banned:=[p]) (R:=[]) (fun _ hp => trialPass_prime hp) w hld hhd (by decide) d 4 1 1 (by decide) hz (by simpa using hh)
  have hA : ({23,31,47}:Finset ℕ) ⊆ V := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact forced n23
    · exact forced n31
    · exact forced n47
  have hdis : Disjoint (insert 5 W) ({23,31,47}:Finset ℕ) := by
    apply disjoint_left.mpr
    intro p hp hpa
    rcases mem_insert.mp hp with rfl | hp
    · exact (by decide : 5 ∉ ({23,31,47}:Finset ℕ)) hpa
    · exact disjoint_left.mp hd (hA hpa) hp
  have hw : weight (insert 5 W) = (6/5:ℚ)*weight W := by
    unfold weight
    rw [prod_insert h5]
    norm_num [factor]
  have whl : w.lower ≤ weight (insert 5 W) := by rw [hl,hw]; linarith
  have whu : weight (insert 5 W) ≤ w.upper := by rw [hu,hw]; linarith
  have hh := hW.outside_five (b:=3) (mem_insert_self ..) hdis whl whu 29
  exact no_avoiding_of_list_guard (pass:=trialPass) (banned:=[23,31,47]) (R:=[5]) (fun _ hp => trialPass_prime hp) w hld hhd (by decide) 29 3 6 5 (by decide) nc (by simpa using hh)

end ElevenReplay

namespace ElevenFixedLevel
open ElevenForest ElevenBand ElevenReplay

theorem fixed20_of_list_replays
    (n2 : replayListAvoid trialPass [] (window 9 8) 21 3 [] 2 1 1 = false)
    (n23 : replayListAvoid trialPass [23] (window 81 64) 6 3 [] 4 1 1 = false)
    (n31 : replayListAvoid trialPass [31] (window 81 64) 5 3 [] 4 1 1 = false)
    (n47 : replayListAvoid trialPass [47] (window 81 64) 9 3 [] 4 1 1 = false)
    (nc : replayListAvoid trialPass [23,31,47] (window 81 64) 29 3 [5] 3 6 5 = false) :
    E1052D4R58.EngineTarget := by
  apply conditional_solution _ _ no_one_five
  · intro D V forest disj three five _ lo hi
    let w := window 9 8
    have hl : w.lower = (9/8:ℚ)*(1-δ) := by norm_num [w, window, Window.lower, δ]
    have hu : w.upper = (9/8:ℚ)*(1+δ) := by norm_num [w, window, Window.upper, δ]
    have hs := forest.toBandSupport disj three.le five
    have hv := hs.outside_empty (by simp : Disjoint V ∅)
      (lo := w.lower) (hi := w.upper) (by rw [hl]; exact lo.le) (by rw [hu]; exact hi.le) 21
    exact no_avoiding_of_list_guard (pass:=trialPass) (banned:=[]) (R:=[]) (fun _ hp => trialPass_prime hp) w (by decide) (by decide) (by decide) 21 2 1 1 (by decide)
      n2 (by simpa using hv)
  · intro D E V W hV hW hVfix hWfix hd cV eV cW eW _ _ hVl hVu hWl hWu
    have hs := hV.toBandSupport hVfix cV.le eV
    have hw := hW.toWeakSupportWithFive hWfix cW.le eW.le
    have h5 : 5 ∉ W := fun hp => Finset.disjoint_left.mp hWfix hp (by decide)
    exact list_disjoint_mass_obstruction hs hw h5 hd hVl hVu hWl hWu n23 n31 n47 nc

end ElevenFixedLevel

namespace ElevenReplay

open Finset ElevenBand

structure RawNode where
  roots : List ℕ
  remaining : ℕ
  numerator : ℕ
  denominator : ℕ
  deriving DecidableEq

def RawNode.next (s : RawNode) (L : List RawChoice) : RawNode :=
  ⟨rawGrow s.roots L, s.remaining-(L.map RawChoice.cost).sum,
    s.numerator*(L.map (fun c => c.prime+1)).prod, s.denominator*(L.map RawChoice.prime).prod⟩

def RawNode.allowed (A : List ℕ) (t : ℕ) (s : RawNode) : List RawNode :=
  (rawPicks (rawOptions trialPass A t s.remaining s.roots) s.roots s.remaining).map s.next

def RawNode.accepts (w : Window) (t : ℕ) (s : RawNode) : Bool :=
  guard w t s.roots.length s.remaining s.numerator s.denominator

def RawNode.covered (A : List ℕ) (w : Window) (t : ℕ)
    (s : RawNode) (next : List RawNode) : Bool :=
  (s.allowed A t).all fun z => !z.accepts w (t+1) || decide (z ∈ next)

def RawNode.rejects (A : List ℕ) (w : Window) (d t : ℕ) (s : RawNode) : Prop :=
  replayListAvoid trialPass A w d t s.roots s.remaining s.numerator s.denominator = false

theorem raw_local_nil {P : RawNode → Prop} : ∀ s ∈ ([] : List RawNode), P s := by simp

theorem raw_local_cons {P : RawNode → Prop} {s : RawNode} {l : List RawNode}
    (hs : P s) (hl : ∀ z ∈ l, P z) : ∀ z ∈ s::l,P z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hs
  · exact hl z hz

theorem RawNode.reject_of_cover (A : List ℕ) (w : Window) (d t : ℕ)
    (s : RawNode) (next : List RawNode)
    (hcover : s.covered A w t next = true)
    (hs : ∀ z ∈ next, z.rejects A w d (t+1)) : s.rejects A w (d+1) t := by
  unfold RawNode.rejects
  simp only [replayListAvoid]
  suffices h : (rawPicks (rawOptions trialPass A t s.remaining s.roots) s.roots s.remaining).any
      (fun L => replayListAvoid trialPass A w d (t+1) (rawGrow s.roots L)
        (s.remaining-(L.map RawChoice.cost).sum) (s.numerator*(L.map (fun c => c.prime+1)).prod)
        (s.denominator*(L.map RawChoice.prime).prod)) = false by simp [h]
  apply List.any_eq_false.mpr
  intro C hc htrue
  let z := s.next C
  have hz : z ∈ s.allowed A t := List.mem_map.mpr ⟨C,hc,rfl⟩
  have hcheck := List.all_eq_true.mp hcover z hz
  suffices hr : z.rejects A w d (t+1) by
    change replayListAvoid trialPass A w d (t+1) z.roots z.remaining z.numerator z.denominator = true at htrue
    rw [hr] at htrue
    contradiction
  by_cases hg : z.accepts w (t+1) = true
  · have hz' : z ∈ next := by simpa only [hg,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hcheck
    exact hs z hz'
  · have hz' : guard w (t+1) z.roots.length z.remaining z.numerator z.denominator = false :=
      Bool.eq_false_iff.mpr hg
    cases d <;> simp [RawNode.rejects,replayListAvoid,hz']



def RawNode.reachable (A : List ℕ) (w : Window) :
    ℕ → ℕ → RawNode → List RawNode
  | 0, t, s => if s.accepts w t then [s] else []
  | k+1, t, s => if s.accepts w t then
      (s.allowed A t).flatMap (RawNode.reachable A w k (t+1)) else []

theorem RawNode.cover_stride (A : List ℕ) (w : Window) (k d t : ℕ)
    (s : RawNode) (l : List RawNode)
    (hc : (s.reachable A w k t).all (fun z => decide (z ∈ l)) = true)
    (hl : ∀ z ∈ l, z.rejects A w d (t+k)) : s.rejects A w (d+k) t := by
  have every : ∀ z ∈ s.reachable A w k t, z.rejects A w d (t+k) := by
    intro z hz
    exact hl z (of_decide_eq_true (List.all_eq_true.mp hc z hz))
  clear hc hl l
  induction k generalizing t s with
  | zero =>
    by_cases h : s.accepts w t = true
    · exact every s (by simp [reachable,h])
    · have h' : guard w t s.roots.length s.remaining s.numerator s.denominator = false :=
        Bool.eq_false_iff.mpr h
      cases d <;> simp [rejects,replayListAvoid,h']
  | succ k ih =>
    by_cases h : s.accepts w t = true
    · apply RawNode.reject_of_cover A w (d+k) t s (s.allowed A t)
      · apply List.all_eq_true.mpr
        intro z hz
        simp [hz]
      · intro z hz
        apply ih (t+1) z
        intro y hy
        rw [show (t+1)+k = t+(k+1) by omega]
        exact every y (by simp only [reachable,h,if_true,List.mem_flatMap]; exact ⟨z,hz,hy⟩)
    · have h' : guard w t s.roots.length s.remaining s.numerator s.denominator = false :=
        Bool.eq_false_iff.mpr h
      simp [rejects,replayListAvoid,h']
end ElevenReplay

namespace Ban31
open ElevenReplay ElevenBand
private def banned : List ℕ := [31]
private def target := window 81 64
private def s0 : RawNode := ⟨[],4,1,1⟩
private def s13 : RawNode := ⟨[23,43,71,127],0,116785152,98095943⟩
private def s14 : RawNode := ⟨[23,43,127],2,1622016,1381633⟩
private def s16 : RawNode := ⟨[23,43,47],1,608256,511313⟩
private def s17 : RawNode := ⟨[23,43,47,127],1,77856768,64936751⟩
private def s19 : RawNode := ⟨[11,23,47,127],1,1769472,1510157⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h13 : (s13).rejects banned target 1 7 :=
  RawNode.cover_stride banned target 1 0 7 s13 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h14 : (s14).rejects banned target 1 7 :=
  RawNode.cover_stride banned target 1 0 7 s14 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h16 : (s16).rejects banned target 1 7 :=
  RawNode.cover_stride banned target 1 0 7 s16 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h17 : (s17).rejects banned target 1 7 :=
  RawNode.cover_stride banned target 1 0 7 s17 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h19 : (s19).rejects banned target 1 7 :=
  RawNode.cover_stride banned target 1 0 7 s19 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h0 : (s0).rejects banned target 5 3 :=
  RawNode.cover_stride banned target 4 1 3 s0 [s13,s14,s16,s17,s19] (by decide +kernel) (raw_local_cons h13 (raw_local_cons h14 (raw_local_cons h16 (raw_local_cons h17 (raw_local_cons h19 raw_local_nil)))))
theorem closed : replayListAvoid trialPass [31] (window 81 64) 5 3 [] 4 1 1 = false := h0
end Ban31

namespace Ban23
open ElevenReplay ElevenBand
private def banned : List ℕ := [23]
private def target := window 81 64
private def s0 : RawNode := ⟨[],4,1,1⟩
private def s15 : RawNode := ⟨[31,43,71,127],1,155713536,132216271⟩
private def s16 : RawNode := ⟨[31,43,107,127],0,233570304,199255507⟩
private def s17 : RawNode := ⟨[31,43,127],3,2162688,1862201⟩
private def s19 : RawNode := ⟨[31,43,47],2,811008,689161⟩
private def s20 : RawNode := ⟨[31,43,47,71],0,58392576,48930431⟩
private def s21 : RawNode := ⟨[31,43,47,71,127],0,7474249728,6214164737⟩
private def s22 : RawNode := ⟨[31,43,47,127],2,103809024,87523447⟩
private def s24 : RawNode := ⟨[43,47,61],2,50282496,42038821⟩
private def s25 : RawNode := ⟨[43,47,61,71],0,3620339712,2984756291⟩
private def s26 : RawNode := ⟨[43,47,61,71,127],0,463403483136,379064048957⟩
private def s28 : RawNode := ⟨[43,47,61,127],2,6436159488,5338930267⟩
private def s32 : RawNode := ⟨[31,43,53,127],0,116785152,98696653⟩
private def s34 : RawNode := ⟨[43,53,61],0,56567808,47405479⟩
private def s35 : RawNode := ⟨[43,53,61,127],0,7240679424,6020495833⟩
private def s37 : RawNode := ⟨[43,61],3,1047552,894443⟩
private def s38 : RawNode := ⟨[43,61,71],1,75423744,63505453⟩
private def s39 : RawNode := ⟨[43,61,71,127],1,9654239232,8065192531⟩
private def s40 : RawNode := ⟨[43,61,107,127],0,14481358848,12154585927⟩
private def s41 : RawNode := ⟨[43,61,127],3,134086656,113594261⟩
private def s43 : RawNode := ⟨[11,31,47,71,127],0,169869312,144515459⟩
private def s44 : RawNode := ⟨[11,31,47,127],2,2359296,2035429⟩
private def s46 : RawNode := ⟨[11,47,61],2,1142784,977647⟩
private def s47 : RawNode := ⟨[11,47,61,71],0,82280448,69412937⟩
private def s48 : RawNode := ⟨[11,47,61,71,127],0,10531897344,8815442999⟩
private def s49 : RawNode := ⟨[11,47,61,127],2,146276352,124161169⟩
private def s52 : RawNode := ⟨[11,53,61,127],0,164560896,140011531⟩
private def s54 : RawNode := ⟨[11,61,71,127],1,219414528,187562617⟩
private def s55 : RawNode := ⟨[11,61,127],3,3047424,2641727⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h15 : (s15).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s15 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h16 : (s16).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s16 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h17 : (s17).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s17 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h19 : (s19).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s19 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h20 : (s20).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s20 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h21 : (s21).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s21 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h22 : (s22).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s22 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h24 : (s24).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s24 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h25 : (s25).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s25 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h26 : (s26).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s26 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h28 : (s28).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s28 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h32 : (s32).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s32 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h34 : (s34).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s34 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h35 : (s35).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s35 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h37 : (s37).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s37 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h38 : (s38).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s38 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h39 : (s39).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s39 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h40 : (s40).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s40 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h41 : (s41).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s41 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h43 : (s43).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s43 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h44 : (s44).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s44 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h46 : (s46).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s46 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h47 : (s47).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s47 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h48 : (s48).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s48 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h49 : (s49).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s49 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h52 : (s52).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s52 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h54 : (s54).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s54 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h55 : (s55).rejects banned target 2 7 :=
  RawNode.cover_stride banned target 2 0 7 s55 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h0 : (s0).rejects banned target 6 3 :=
  RawNode.cover_stride banned target 4 2 3 s0 [s15,s16,s17,s19,s20,s21,s22,s24,s25,s26,s28,s32,s34,s35,s37,s38,s39,s40,s41,s43,s44,s46,s47,s48,s49,s52,s54,s55] (by decide +kernel) (raw_local_cons h15 (raw_local_cons h16 (raw_local_cons h17 (raw_local_cons h19 (raw_local_cons h20 (raw_local_cons h21 (raw_local_cons h22 (raw_local_cons h24 (raw_local_cons h25 (raw_local_cons h26 (raw_local_cons h28 (raw_local_cons h32 (raw_local_cons h34 (raw_local_cons h35 (raw_local_cons h37 (raw_local_cons h38 (raw_local_cons h39 (raw_local_cons h40 (raw_local_cons h41 (raw_local_cons h43 (raw_local_cons h44 (raw_local_cons h46 (raw_local_cons h47 (raw_local_cons h48 (raw_local_cons h49 (raw_local_cons h52 (raw_local_cons h54 (raw_local_cons h55 raw_local_nil))))))))))))))))))))))))))))
theorem closed : replayListAvoid trialPass [23] (window 81 64) 6 3 [] 4 1 1 = false := h0
end Ban23

namespace Ban47
open ElevenReplay ElevenBand
private def banned : List ℕ := [47]
private def target := window 81 64
private def s0 : RawNode := ⟨[],4,1,1⟩
private def s15 : RawNode := ⟨[23,43,71,127],0,116785152,98095943⟩
private def s16 : RawNode := ⟨[23,43,127],2,1622016,1381633⟩
private def s19 : RawNode := ⟨[11,23,31],2,9216,7843⟩
private def s20 : RawNode := ⟨[11,23,31,71],0,663552,556853⟩
private def s21 : RawNode := ⟨[11,23,31,71,127],0,84934656,70720331⟩
private def s22 : RawNode := ⟨[11,23,31,127],2,1179648,996061⟩
private def s24 : RawNode := ⟨[23,31,43],2,405504,337249⟩
private def s27 : RawNode := ⟨[23,31,43,71],0,29196288,23944679⟩
private def s29 : RawNode := ⟨[23,31,43,71,127],0,3737124864,3040974233⟩
private def s32 : RawNode := ⟨[23,31,43,127],2,51904512,42830623⟩
private def s38 : RawNode := ⟨[23,43,61],2,25141248,20572189⟩
private def s44 : RawNode := ⟨[23,43,61,71],0,1810169856,1460625419⟩
private def s53 : RawNode := ⟨[23,43,61,71,127],0,231701741568,185499428213⟩
private def s61 : RawNode := ⟨[43,61,127,283,733],0,17774259512430034944,14122092431291078069⟩
private def s62 : RawNode := ⟨[43,127,283,733,1951],0,34695354568263428210688,27552202333448893312619⟩
private def s65 : RawNode := ⟨[43,127,283,367,487],0,11817218858400350208,9382618027338001391⟩
private def s67 : RawNode := ⟨[43,127,283,487,733],0,8673838642065857052672,6877459014038755019603⟩
private def s78 : RawNode := ⟨[23,43,61,127],2,3218079744,2612668003⟩
private def s122 : RawNode := ⟨[11,23,61],2,571392,478423⟩
private def s123 : RawNode := ⟨[11,23,61,71],0,41140224,33968033⟩
private def s124 : RawNode := ⟨[11,23,61,71,127],0,5265948672,4313940191⟩
private def s126 : RawNode := ⟨[11,23,61,127],2,73138176,60759721⟩
private def s137 : RawNode := ⟨[31,43,71,127],1,155713536,132216271⟩
private def s138 : RawNode := ⟨[31,43,107,127],0,233570304,199255507⟩
private def s139 : RawNode := ⟨[31,43,127],3,2162688,1862201⟩
private def s141 : RawNode := ⟨[31,43,53,127],0,116785152,98696653⟩
private def s143 : RawNode := ⟨[43,53,61],0,56567808,47405479⟩
private def s144 : RawNode := ⟨[43,53,61,127],0,7240679424,6020495833⟩
private def s146 : RawNode := ⟨[43,61],3,1047552,894443⟩
private def s147 : RawNode := ⟨[43,61,71],1,75423744,63505453⟩
private def s148 : RawNode := ⟨[43,61,71,127],1,9654239232,8065192531⟩
private def s149 : RawNode := ⟨[43,61,107,127],0,14481358848,12154585927⟩
private def s150 : RawNode := ⟨[43,61,127],3,134086656,113594261⟩
private def s153 : RawNode := ⟨[11,53,61,127],0,164560896,140011531⟩
private def s155 : RawNode := ⟨[11,61,71,127],1,219414528,187562617⟩
private def s156 : RawNode := ⟨[11,61,127],3,3047424,2641727⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h61 : (s61).rejects banned target 1 11 :=
  RawNode.cover_stride banned target 1 0 11 s61 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h62 : (s62).rejects banned target 1 11 :=
  RawNode.cover_stride banned target 1 0 11 s62 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h65 : (s65).rejects banned target 1 11 :=
  RawNode.cover_stride banned target 1 0 11 s65 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h67 : (s67).rejects banned target 1 11 :=
  RawNode.cover_stride banned target 1 0 11 s67 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h15 : (s15).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s15 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h16 : (s16).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s16 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h19 : (s19).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s19 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h20 : (s20).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s20 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h21 : (s21).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s21 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h22 : (s22).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s22 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h24 : (s24).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s24 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h27 : (s27).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s27 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h29 : (s29).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s29 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h32 : (s32).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s32 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h38 : (s38).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s38 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h44 : (s44).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s44 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h53 : (s53).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s53 [s61,s62,s65,s67] (by decide +kernel) (raw_local_cons h61 (raw_local_cons h62 (raw_local_cons h65 (raw_local_cons h67 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h78 : (s78).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s78 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h122 : (s122).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s122 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h123 : (s123).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s123 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h124 : (s124).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s124 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h126 : (s126).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s126 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h137 : (s137).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s137 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h138 : (s138).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s138 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h139 : (s139).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s139 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h141 : (s141).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s141 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h143 : (s143).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s143 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h144 : (s144).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s144 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h146 : (s146).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s146 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h147 : (s147).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s147 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h148 : (s148).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s148 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h149 : (s149).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s149 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h150 : (s150).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s150 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h153 : (s153).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s153 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h155 : (s155).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s155 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h156 : (s156).rejects banned target 5 7 :=
  RawNode.cover_stride banned target 4 1 7 s156 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h0 : (s0).rejects banned target 9 3 :=
  RawNode.cover_stride banned target 4 5 3 s0 [s15,s16,s19,s20,s21,s22,s24,s27,s29,s32,s38,s44,s53,s78,s122,s123,s124,s126,s137,s138,s139,s141,s143,s144,s146,s147,s148,s149,s150,s153,s155,s156] (by decide +kernel) (raw_local_cons h15 (raw_local_cons h16 (raw_local_cons h19 (raw_local_cons h20 (raw_local_cons h21 (raw_local_cons h22 (raw_local_cons h24 (raw_local_cons h27 (raw_local_cons h29 (raw_local_cons h32 (raw_local_cons h38 (raw_local_cons h44 (raw_local_cons h53 (raw_local_cons h78 (raw_local_cons h122 (raw_local_cons h123 (raw_local_cons h124 (raw_local_cons h126 (raw_local_cons h137 (raw_local_cons h138 (raw_local_cons h139 (raw_local_cons h141 (raw_local_cons h143 (raw_local_cons h144 (raw_local_cons h146 (raw_local_cons h147 (raw_local_cons h148 (raw_local_cons h149 (raw_local_cons h150 (raw_local_cons h153 (raw_local_cons h155 (raw_local_cons h156 raw_local_nil))))))))))))))))))))))))))))))))
theorem closed : replayListAvoid trialPass [47] (window 81 64) 9 3 [] 4 1 1 = false := h0
end Ban47

namespace Two
open ElevenReplay ElevenBand
private def banned : List ℕ := []
private def target := window 9 8
private def s0 : RawNode := ⟨[],2,1,1⟩
private def s6 : RawNode := ⟨[23,47,127],0,147456,137287⟩
private def s9 : RawNode := ⟨[23,31],1,768,713⟩
private def s10 : RawNode := ⟨[23,31,127],1,98304,90551⟩
private def s15 : RawNode := ⟨[23,31,47],0,36864,33511⟩
private def s17 : RawNode := ⟨[23,31,47,127],0,4718592,4255897⟩
private def s26 : RawNode := ⟨[23,47,61],0,2285568,2044171⟩
private def s31 : RawNode := ⟨[751,1471,1951],0,4938551770742784,4405823569648741⟩
private def s34 : RawNode := ⟨[47,61,367],0,841089024,750210757⟩
private def s35 : RawNode := ⟨[47,367,1951],0,1641805774848,1463661186907⟩
private def s37 : RawNode := ⟨[47,61,733],0,617359343616,549904484881⟩
private def s38 : RawNode := ⟨[47,733,1951],0,1205085438738432,1072863650002831⟩
private def s41 : RawNode := ⟨[61,733,751],0,464254226399232,412978268145631⟩
private def s50 : RawNode := ⟨[733,751,1951],0,906224249931300864,805720601152126081⟩
private def s54 : RawNode := ⟨[733,751,1951],0,906224249931300864,805720601152126081⟩
private def s56 : RawNode := ⟨[733,751,15607],0,14144348092927743885312,12574881422181231746167⟩
private def s59 : RawNode := ⟨[733,1951,6007],0,5444595293587255590912,4839963651120821368567⟩
private def s63 : RawNode := ⟨[733,6007,15607],0,84979243342309885262954496,75537312703042659099225169⟩
private def s67 : RawNode := ⟨[733,6007,15607],0,84979243342309885262954496,75537312703042659099225169⟩
private def s70 : RawNode := ⟨[733,6007,499423],0,42440673626989772137565786210304,37725071322091673935312331577487⟩
private def s74 : RawNode := ⟨[733,6007,499423],0,42440673626989772137565786210304,37725071322091673935312331577487⟩
private def s75 : RawNode := ⟨[733,6007,15607,524287],0,44553597533452965124743886798848,39603231065140126611155466179503⟩
private def s79 : RawNode := ⟨[733,6007,15607,524287],0,44553597533452965124743886798848,39603231065140126611155466179503⟩
private def s82 : RawNode := ⟨[733,751,1951,8191],0,7423789055437216677888,6599657444037064729471⟩
private def s85 : RawNode := ⟨[733,751,8191,15607],0,115870499577264077908475904,103000853729086469232853897⟩
private def s92 : RawNode := ⟨[733,751,1951,16381],0,121616512306172483617161216,108108988590771157333464451⟩
private def s99 : RawNode := ⟨[61,367,751],0,632498946048,563408278507⟩
private def s100 : RawNode := ⟨[367,751,1951],0,1234637942685696,1099209551367157⟩
private def s104 : RawNode := ⟨[47,367,487],0,410451443712,365352638659⟩
private def s107 : RawNode := ⟨[47,487,733],0,301271359684608,267803484137047⟩
private def s111 : RawNode := ⟨[47,487,733],0,301271359684608,267803484137047⟩
private def s118 : RawNode := ⟨[47,487,733,131071],0,39488239656580939776,35101270469326887337⟩
private def s119 : RawNode := ⟨[47,487,733,131071,524287],0,20703210193069507753279488,18403139790551985781253719⟩
private def s121 : RawNode := ⟨[487,131071,137803],0,5441637377635479824891904,4837060374484653055700611⟩
private def s122 : RawNode := ⟨[487,131071,137803,524287],0,2852985177445750446432926564352,2536007872557435296614106239357⟩
private def s126 : RawNode := ⟨[367,487,751],0,308659485671424,274379831632909⟩
private def s130 : RawNode := ⟨[367,487,751],0,308659485671424,274379831632909⟩
private def s136 : RawNode := ⟨[47,487,1471],0,1641805774848,1464397088467⟩
private def s138 : RawNode := ⟨[23,487,751],0,838748602368,747628969027⟩
private def s139 : RawNode := ⟨[487,751,1471],0,1234637942685696,1099762213438717⟩
private def s141 : RawNode := ⟨[23,61],1,47616,43493⟩
private def s145 : RawNode := ⟨[23,61,127],1,6094848,5523611⟩
private def s168 : RawNode := ⟨[31,47,127],1,196608,185039⟩
private def s170 : RawNode := ⟨[47,61],1,95232,88877⟩
private def s171 : RawNode := ⟨[47,61,127],1,12189696,11287379⟩
private def s174 : RawNode := ⟨[61,71,127],0,18284544,17051147⟩
private def s175 : RawNode := ⟨[61,127],2,253952,240157⟩
private def s179 : RawNode := ⟨[11],1,12,11⟩
private def s180 : RawNode := ⟨[11,127],1,1536,1397⟩
private def s185 : RawNode := ⟨[43],1,528,473⟩
private def s195 : RawNode := ⟨[43,191],0,101376,90343⟩
private def s197 : RawNode := ⟨[11,47],0,576,517⟩
private def s200 : RawNode := ⟨[11,47,127],0,73728,65659⟩
private def s204 : RawNode := ⟨[11,47,127],0,73728,65659⟩
private def s206 : RawNode := ⟨[127,1033],0,76234752,67825747⟩
private def s210 : RawNode := ⟨[11,127,751],0,55443456,49309909⟩
private def s217 : RawNode := ⟨[11,127,6007,8191],0,2728790291644416,2426212069966333⟩
private def s219 : RawNode := ⟨[11,127,6007,16381],0,44703042557718822912,39743779918118500873⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h74 : (s74).rejects banned target 1 23 :=
  RawNode.cover_stride banned target 1 0 23 s74 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h79 : (s79).rejects banned target 1 23 :=
  RawNode.cover_stride banned target 1 0 23 s79 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h67 : (s67).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s67 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h70 : (s70).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s70 [s74] (by decide +kernel) (raw_local_cons h74 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h75 : (s75).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s75 [s79] (by decide +kernel) (raw_local_cons h79 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h118 : (s118).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s118 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h119 : (s119).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s119 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h121 : (s121).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s121 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h122 : (s122).rejects banned target 5 19 :=
  RawNode.cover_stride banned target 4 1 19 s122 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h54 : (s54).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s54 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h56 : (s56).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s56 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h59 : (s59).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s59 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h63 : (s63).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s63 [s67,s70,s75] (by decide +kernel) (raw_local_cons h67 (raw_local_cons h70 (raw_local_cons h75 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h82 : (s82).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s82 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h85 : (s85).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s85 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h92 : (s92).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s92 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h111 : (s111).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s111 [s118,s119,s121,s122] (by decide +kernel) (raw_local_cons h118 (raw_local_cons h119 (raw_local_cons h121 (raw_local_cons h122 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h130 : (s130).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s130 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h217 : (s217).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s217 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h219 : (s219).rejects banned target 9 15 :=
  RawNode.cover_stride banned target 4 5 15 s219 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h31 : (s31).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s31 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h34 : (s34).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s34 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h35 : (s35).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s35 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h37 : (s37).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s37 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h38 : (s38).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s38 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h41 : (s41).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s41 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h50 : (s50).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s50 [s54,s56,s59,s63,s82,s85,s92] (by decide +kernel) (raw_local_cons h54 (raw_local_cons h56 (raw_local_cons h59 (raw_local_cons h63 (raw_local_cons h82 (raw_local_cons h85 (raw_local_cons h92 raw_local_nil)))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h99 : (s99).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s99 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h100 : (s100).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s100 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h104 : (s104).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s104 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h107 : (s107).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s107 [s111] (by decide +kernel) (raw_local_cons h111 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h126 : (s126).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s126 [s130] (by decide +kernel) (raw_local_cons h130 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h136 : (s136).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s136 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h138 : (s138).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s138 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h139 : (s139).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s139 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h195 : (s195).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s195 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h204 : (s204).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s204 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h206 : (s206).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s206 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h210 : (s210).rejects banned target 13 11 :=
  RawNode.cover_stride banned target 4 9 11 s210 [s217,s219] (by decide +kernel) (raw_local_cons h217 (raw_local_cons h219 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h6 : (s6).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s6 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h9 : (s9).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s9 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h10 : (s10).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s10 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h15 : (s15).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s15 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h17 : (s17).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s17 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h26 : (s26).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s26 [s31,s34,s35,s37,s38,s41,s50,s99,s100,s104,s107,s126,s136,s138,s139] (by decide +kernel) (raw_local_cons h31 (raw_local_cons h34 (raw_local_cons h35 (raw_local_cons h37 (raw_local_cons h38 (raw_local_cons h41 (raw_local_cons h50 (raw_local_cons h99 (raw_local_cons h100 (raw_local_cons h104 (raw_local_cons h107 (raw_local_cons h126 (raw_local_cons h136 (raw_local_cons h138 (raw_local_cons h139 raw_local_nil)))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h141 : (s141).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s141 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h145 : (s145).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s145 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h168 : (s168).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s168 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h170 : (s170).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s170 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h171 : (s171).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s171 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h174 : (s174).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s174 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h175 : (s175).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s175 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h179 : (s179).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s179 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h180 : (s180).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s180 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h185 : (s185).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s185 [s195] (by decide +kernel) (raw_local_cons h195 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h197 : (s197).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s197 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h200 : (s200).rejects banned target 17 7 :=
  RawNode.cover_stride banned target 4 13 7 s200 [s204,s206,s210] (by decide +kernel) (raw_local_cons h204 (raw_local_cons h206 (raw_local_cons h210 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h0 : (s0).rejects banned target 21 3 :=
  RawNode.cover_stride banned target 4 17 3 s0 [s6,s9,s10,s15,s17,s26,s141,s145,s168,s170,s171,s174,s175,s179,s180,s185,s197,s200] (by decide +kernel) (raw_local_cons h6 (raw_local_cons h9 (raw_local_cons h10 (raw_local_cons h15 (raw_local_cons h17 (raw_local_cons h26 (raw_local_cons h141 (raw_local_cons h145 (raw_local_cons h168 (raw_local_cons h170 (raw_local_cons h171 (raw_local_cons h174 (raw_local_cons h175 (raw_local_cons h179 (raw_local_cons h180 (raw_local_cons h185 (raw_local_cons h197 (raw_local_cons h200 raw_local_nil))))))))))))))))))
theorem closed : replayListAvoid trialPass [] (window 9 8) 21 3 [] 2 1 1 = false := h0
end Two

namespace Complement
open ElevenReplay ElevenBand
private def banned : List ℕ := [23,31,47]
private def target := window 81 64
private def s0 : RawNode := ⟨[5],3,6,5⟩
private def s4 : RawNode := ⟨[5],3,6,5⟩
private def s5 : RawNode := ⟨[5,71],1,432,355⟩
private def s6 : RawNode := ⟨[71,79],1,34560,28045⟩
private def s19 : RawNode := ⟨[71,79,127],1,4423680,3561715⟩
private def s35 : RawNode := ⟨[127,283,313,383],0,23934259911720960,18970918782141035⟩
private def s36 : RawNode := ⟨[127,283,313,1531],0,36667286184756510720,29044476655457924585⟩
private def s52 : RawNode := ⟨[127,157,191,283],0,38111878840320,30225856800515⟩
private def s55 : RawNode := ⟨[127,191,283,313],0,11967129955860480,9460693178561195⟩
private def s62 : RawNode := ⟨[127,191,283,313,16381],0,1606004923899137092485120,1269405262121067571001345⟩
private def s66 : RawNode := ⟨[127,191,283,2503],0,29965693409474641920,23680115025938671085⟩
private def s68 : RawNode := ⟨[127,191,283,20023],0,600033044831320229806080,474146943164370011134955⟩
private def s73 : RawNode := ⟨[127,191,283,2503,8191],0,245478960410416266608640,193963822177463654857235⟩
private def s77 : RawNode := ⟨[283,2503,8191,388111,524287],0,49950663787312567060273555140771840,39468059540785497342565213584135395⟩
private def s78 : RawNode := ⟨[127,191,283,2503,8191,524287],0,128701673195656323587710648320,101692710437955887214135166445⟩
private def s80 : RawNode := ⟨[127,2503,8191,216211,524287],0,27826846164979245035546094694563840,21987082616500880330455378472239895⟩
private def s82 : RawNode := ⟨[127,2503,216211,262111],0,13911724666585998296274295754588160,10992178352111843788413578262930935⟩
private def s83 : RawNode := ⟨[127,2503,216211,524221],0,7292832128167045198869503869061714411520,5762330727922422862605954410571917676635⟩
private def s84 : RawNode := ⟨[127,2503,216211,524221,524287],0,3823544370812443793224894444502628125386997760,3021115090350263315367088020055519002929934245⟩
private def s85 : RawNode := ⟨[127,2503,216211,262111,524287],0,7293750301995039874757057972581517230080,5763056211693662244295989706737271118345⟩
private def s87 : RawNode := ⟨[127,191,283,2503,262111],0,64342981271095028473323847680,50840051394757176038284723085⟩
private def s88 : RawNode := ⟨[283,2503,388111,524221],0,13091020215932363819878826733156717035520,10343710269804494034202050646088670518135⟩
private def s89 : RawNode := ⟨[283,2503,388111,524221,524287],0,6863464806970747162396630310273268861118709760,5423072826224988763709690527085890799941444745⟩
private def s90 : RawNode := ⟨[283,2503,262111,388111,524287],0,13092668386620071577302422085057988526080,10345012554294827493957110697751312518845⟩
private def s91 : RawNode := ⟨[127,191,283,2503,524221],0,33730006327895978016342774078504960,26651422582211001579965655820341785⟩
private def s92 : RawNode := ⟨[127,191,283,2503,524221,524287],0,17684237557639926522232320336071208468480,13972994391359659385355453793079533432295⟩
private def s93 : RawNode := ⟨[127,191,283,2503,262111,524287],0,33734252964659870288222013452451840,26654778025603055553584182612065395⟩
private def s96 : RawNode := ⟨[191,2503,8191,71881],0,17645518632221542076362260480,13942313501938264974792909035⟩
private def s97 : RawNode := ⟨[191,2503,8191,71881,524287],0,9251333672650167852131816822538240,7309773718990707128839249899233045⟩
private def s103 : RawNode := ⟨[191,2503,71881,262111],0,4625102179728852836719464818933760,3654433734306540570807944180072885⟩
private def s105 : RawNode := ⟨[191,2503,71881,524221],0,2424580314861818691770751286311093534720,1915730906631909004569511306021987847585⟩
private def s107 : RawNode := ⟨[191,2503,71881,524221,524287],0,1271178364118273198271103650397470607131279360,1004392809845323676278735374100349942646796895⟩
private def s112 : RawNode := ⟨[191,2503,71881,262111,524287],0,2424885571605680796057974770989143162880,1915972099258373236247184630337872657995⟩
private def s117 : RawNode := ⟨[191,2503,8191,71881,131071],0,2312833418162541963032954205634560,1827432973012550328511081380126485⟩
private def s123 : RawNode := ⟨[191,2503,8191,71881,131071,524287],0,1212590807141602800714621494563732193280,958099351121830974084089323542374441195⟩
private def s134 : RawNode := ⟨[191,2503,71881,131071,524287,2096893],0,2665861876697804270295680784499216672821920252559360,2106363387384895517097616341394773798094098033569345⟩
private def s136 : RawNode := ⟨[191,2503,71881,524287,2096893,4194271],0,11181349825301052912381605635363098512750141101542651985920,8834658871170233105392536389838199292905930653356930222495⟩
private def s140 : RawNode := ⟨[191,2503,71881,131071,1048447,1048573],0,1333092398326536017042837254971153345609063790018560,1053308765015831540784197791659060403076801084916545⟩
private def s142 : RawNode := ⟨[191,2503,71881,1048447,1048573,4194271],0,5591352119713836873274295099082369285194419200688725688320,4417862407151716772396478055819638935873337563234002113695⟩
private def s145 : RawNode := ⟨[191,2503,71881,131071,1048573,2096893],0,2795353451496523414921023182925481623487572206907178352640,2208675776200342047049598859945342145788922657353908794685⟩
private def s148 : RawNode := ⟨[191,2503,71881,1048573,2096893,4194271],0,11724472711715226256547629747495225659908466455408984763484078080,9263784756519584838020768059901810147160250422982436394192249635⟩
private def s157 : RawNode := ⟨[191,2503,71881,131071,262111],0,606221392901420199014493692747285790720,478990283989292579156368051626333109835⟩
private def s161 : RawNode := ⟨[191,2503,71881,131071,262111],0,606221392901420199014493692747285790720,478990283989292579156368051626333109835⟩
private def s163 : RawNode := ⟨[191,2503,71881,262111,4194271],0,2542657414047425500960918489666543868014755840,2009015057418054175270758984262831798920755285⟩
private def s166 : RawNode := ⟨[127,191,283,2503,8191,131071],0,32175418298914080896927662080,25423032136622338705792648685⟩
private def s167 : RawNode := ⟨[283,2503,8191,131071,388111],0,12487665946828141765068388785192960,9866958425576632497443890673784035⟩
private def s168 : RawNode := ⟨[283,2503,8191,131071,388111,524287],0,6547133403930632789724175419411246612480,5173118032070295922187365109686210358045⟩
private def s182 : RawNode := ⟨[127,191,283,2503,8191,131071,524287],0,16869185709101065645288410096599040,13328965249813316093043910401112595⟩
private def s189 : RawNode := ⟨[127,2503,8191,131071,216211],0,6956711541244811258886523673640960,5496739201291252473918134364832535⟩
private def s190 : RawNode := ⟨[127,2503,8191,131071,216211,524287],0,3647320380536159605299097723805871636480,2881868905627386885793116911734955277545⟩
private def s196 : RawNode := ⟨[127,2503,131071,216211,262111],0,1823437575498759968689264493145379307520,1440755808789651477191156116500620581385⟩
private def s198 : RawNode := ⟨[127,2503,131071,216211,524221],0,955886092703110948306223611125657031346749440,755274450839519887024625050548071821794226085⟩
private def s200 : RawNode := ⟨[127,2503,131071,216211,524221,524287],0,501159607771128632865573364629848473650724570398720,395980576007299363008479593876696931233029411426395⟩
private def s207 : RawNode := ⟨[127,2503,131071,216211,262111,524287],0,956006439583093866464157102582204626381045760,755369540722900004022119666851760862752597495⟩
private def s211 : RawNode := ⟨[127,191,283,2503,131071,262111],0,8433563241164967572055503363112960,6663656376362217820514016939474035⟩
private def s213 : RawNode := ⟨[283,2503,131071,262111,388111],0,3273167096655017894325605521264497131520,2586238339886316720537515628396207197885⟩
private def s217 : RawNode := ⟨[283,2503,131071,388111,524221],0,1715866201742686790599157577568317215279677440,1355760448773544837556896980233488133482472585⟩
private def s222 : RawNode := ⟨[283,2503,131071,388111,524221,524287],0,899608059179269772069651128028137896164551525662720,710807578406135502248192847075674793039125104171895⟩
private def s235 : RawNode := ⟨[283,2503,131071,262111,388111,524287],0,1716082230771066021780183067532720672090357760,1355931140503977334460452456264962283157532995⟩
private def s245 : RawNode := ⟨[127,191,283,2503,131071,524221],0,4421059389409981630558080084017802117120,3493228609272978188087678474028018101735⟩
private def s248 : RawNode := ⟨[127,191,283,2503,131071,524221,524287],0,2317908385154980449122034691089525436380610560,1831454347869901915297924684112727526504337945⟩
private def s253 : RawNode := ⟨[127,191,283,2503,131071,262111,524287],0,4421616004583898518417835747239767572480,3493668410593818094463832399146023388045⟩
private def s260 : RawNode := ⟨[71,127,191,313],0,42137781534720,33430011231665⟩
private def s265 : RawNode := ⟨[5,71,127],1,55296,45085⟩
private def s269 : RawNode := ⟨[79],3,480,395⟩
private def s273 : RawNode := ⟨[79,107],0,51840,42265⟩
private def s274 : RawNode := ⟨[79,107,127],0,6635520,5367655⟩
private def s278 : RawNode := ⟨[79,127],3,61440,50165⟩
private def s289 : RawNode := ⟨[89],1,540,445⟩
private def s290 : RawNode := ⟨[89,127],1,69120,56515⟩
private def s292 : RawNode := ⟨[5,107],0,648,535⟩
private def s293 : RawNode := ⟨[5,107,127],0,82944,67945⟩
private def s294 : RawNode := ⟨[5,127],3,768,635⟩
private def s299 : RawNode := ⟨[5,53],0,324,265⟩
private def s300 : RawNode := ⟨[53,79],0,25920,20935⟩
private def s310 : RawNode := ⟨[53,79,127],0,3317760,2658745⟩
private def s321 : RawNode := ⟨[127,157,211],0,111131688960,88076245615⟩
private def s324 : RawNode := ⟨[127,157,421],0,46897572741120,37080099403915⟩
private def s332 : RawNode := ⟨[127,421,5023,16381],0,31619635675993045959966720,24990871656028353099869695⟩
private def s341 : RawNode := ⟨[5,53,127],0,41472,33655⟩
private def s345 : RawNode := ⟨[59],2,360,295⟩
private def s346 : RawNode := ⟨[59,71],0,25920,20945⟩
private def s348 : RawNode := ⟨[59,71,127],0,3317760,2660015⟩
private def s352 : RawNode := ⟨[59,127],2,46080,37465⟩
private def s357 : RawNode := ⟨[19],3,120,95⟩
private def s361 : RawNode := ⟨[19],3,120,95⟩
private def s363 : RawNode := ⟨[19,1151],1,138240,109345⟩
private def s374 : RawNode := ⟨[1151,1823],0,252149760,199335935⟩
private def s381 : RawNode := ⟨[1823,4603,8191],0,9510072279367680,7515597242421755⟩
private def s382 : RawNode := ⟨[4603,8191,29167],0,277389788244596490240,219207424769715328085⟩
private def s384 : RawNode := ⟨[1823,4603,16381],0,155794004080601333760,123112998428110768655⟩
private def s385 : RawNode := ⟨[4603,16381,29167],0,4544199511022979703111680,3590836825152706789360385⟩
private def s390 : RawNode := ⟨[1367],1,164160,129865⟩
private def s393 : RawNode := ⟨[1823],2,218880,173185⟩
private def s397 : RawNode := ⟨[607],3,72960,57665⟩
private def s401 : RawNode := ⟨[607],3,72960,57665⟩
private def s402 : RawNode := ⟨[19423],3,1417175040,1120027295⟩
private def s405 : RawNode := ⟨[607,6143],2,448266240,354236095⟩
private def s408 : RawNode := ⟨[6143,19423],2,8707123445760,6880327673185⟩
private def s416 : RawNode := ⟨[19423,24571],2,213951437309214720,169056531257828635⟩
private def s424 : RawNode := ⟨[24571,73727,131071,155383,524287],0,168435566873328409305603405676114083840,133087638985884416846320002763511294195⟩
private def s431 : RawNode := ⟨[6143,21851],0,9795513876480,7740412911845⟩
private def s432 : RawNode := ⟨[21851,24571],0,240695366972866560,190189685656943495⟩
private def s437 : RawNode := ⟨[607,24571],2,11014798049280,8703935090245⟩
private def s442 : RawNode := ⟨[6143,7283],1,3265171292160,2579901479885⟩
private def s446 : RawNode := ⟨[6143,7283],1,3265171292160,2579901479885⟩
private def s451 : RawNode := ⟨[6143,7283,524287],1,1711890126423982080,1352608807184466995⟩
private def s463 : RawNode := ⟨[6143,7283,786431,1048573],0,1411679632038219417298340413440,1115402223985037140959194156185⟩
private def s466 : RawNode := ⟨[7283,786431,1048573,1572607],0,2220018682780360161398708520899051520,1754089345254437303132415444375624295⟩
private def s477 : RawNode := ⟨[607,6143,8191],2,3672197038080,2901547854145⟩
private def s481 : RawNode := ⟨[607,6143,8191],2,3672197038080,2901547854145⟩
private def s482 : RawNode := ⟨[607,6143,8191,294911],0,1082974972894248960,855698379213756095⟩
private def s483 : RawNode := ⟨[607,6143,8191,294911,524287],0,567790782588779998740480,448631536142842541779265⟩
private def s484 : RawNode := ⟨[607,6143,8191,524287],2,1925288840700887040,1521243819806119615⟩
private def s486 : RawNode := ⟨[607,6143,196583],1,721895182533918720,570394981811386535⟩
private def s487 : RawNode := ⟨[607,6143,196583,524287],1,378480981460343177871360,299050673828946412275545⟩
private def s490 : RawNode := ⟨[607,6143,262111],2,962526910045224960,760527609597800095⟩
private def s491 : RawNode := ⟨[607,6143,262111,294911],0,283860736095257383403520,224287957874096823816545⟩
private def s492 : RawNode := ⟨[607,6143,294911,524221],0,148806042797328016042560061440,117576457564716911077933036445⟩
private def s493 : RawNode := ⟨[607,6143,294911,524221,524287],0,78017222566125510874921729492254720,61643808207232735158316277878639715⟩
private def s496 : RawNode := ⟨[607,6143,262111,294911,524287],0,148824777605910303029864693760,117591260569936601468304928415⟩
private def s499 : RawNode := ⟨[607,6143,524221],2,504577781837727918981120,398684544030968363600995⟩
private def s500 : RawNode := ⟨[607,6143,524221,524287],2,264544076084138695186773442560,209025123536364310447274865565⟩
private def s505 : RawNode := ⟨[607,6143,262111,524287],2,504641308613790903828480,398734738853201818407265⟩
private def s510 : RawNode := ⟨[607,6143,8191,73727],0,270743743223562240,213922418642548415⟩
private def s514 : RawNode := ⟨[607,6143,8191,73727,524287],0,141947695647194999685120,112156743102845780855105⟩
private def s536 : RawNode := ⟨[607,6143,73727,262111],0,70965184023814345850880,56071419072817007604065⟩
private def s541 : RawNode := ⟨[607,6143,73727,524221],0,37201510699332004010640015360,29393815377771204543210558365⟩
private def s545 : RawNode := ⟨[607,6143,73727,524221],0,37201510699332004010640015360,29393815377771204543210558365⟩
private def s548 : RawNode := ⟨[607,73727,524221,1572607],0,58503393337855104163164573275258880,46224919819790640663084726558707555⟩
private def s550 : RawNode := ⟨[607,6143,73727,262111,524287],0,37206194401477575757466173440,29397516091430010465712426655⟩
private def s554 : RawNode := ⟨[607,6143,73727,262111,524287],0,37206194401477575757466173440,29397516091430010465712426655⟩
private def s557 : RawNode := ⟨[607,73727,262111,524287,1572607],0,58510758965318847456797364081131520,46230739587995474468452622144639585⟩
private def s567 : RawNode := ⟨[607,6143,73727,262111,1048573],0,39013448088334947522309335348674560,30825441640539040364063476354913315⟩
private def s571 : RawNode := ⟨[607,6143,73727,262111,1048573],0,39013448088334947522309335348674560,30825441640539040364063476354913315⟩
private def s573 : RawNode := ⟨[607,73727,262111,1048573,100646911],0,3926583076563215689802485711616537756958720,3102485481331026787547304303043564827519965⟩
private def s577 : RawNode := ⟨[6143,8191,87407],0,320979398704496640,253615593287252015⟩
private def s578 : RawNode := ⟨[6143,8191,87407,524287],0,168285646987983134392320,132967358557793497188305⟩
private def s587 : RawNode := ⟨[6143,87407,262111],0,84132552153233023303680,66475436772114912903665⟩
private def s589 : RawNode := ⟨[6143,87407,524221],0,44104134754872121942301736960,34847819940114851757272169965⟩
private def s593 : RawNode := ⟨[6143,87407,524221,524287],0,23123268602362395068885493067284480,18270258972942995283264954174439955⟩
private def s599 : RawNode := ⟨[87407,524221,524287,1572607],0,36363837190223921384489877481556111523840,28731937152662964983429449789403494312685⟩
private def s605 : RawNode := ⟨[6143,87407,524221,1048573],0,24246458251453546046961537007534756331520,19157700262035755393158982793555026934215⟩
private def s609 : RawNode := ⟨[6143,87407,262111,524287],0,44109687503314235321839779840,34852207318941811341523811855⟩
private def s620 : RawNode := ⟨[6143,8191,87407,131071],0,42071411746995783598080,33241649427753408858065⟩
private def s625 : RawNode := ⟨[6143,8191,87407,4194271],0,176458944290895499263486197760,139424486186992717924525145615⟩
private def s628 : RawNode := ⟨[8191,87407,131071,1572607],0,66161838684619545252609392640,52276050581631005044055025455⟩
private def s631 : RawNode := ⟨[8191,87407,1572607,4194271],0,277500747463416589305752502486958080,219259922949068057157133715670168305⟩
private def s636 : RawNode := ⟨[6143,87407,131071,1048447],0,44109687503314235321839779840,34852107617579778257011675055⟩
private def s641 : RawNode := ⟨[6143,87407,1048447,4194271],0,185008027223900804411803577069076480,146179184269293954129814615344609905⟩
private def s645 : RawNode := ⟨[6143,87407,1048447,4194271],0,185008027223900804411803577069076480,146179184269293954129814615344609905⟩
private def s648 : RawNode := ⟨[87407,1048447,4194271,100646911],0,18620486635297548558364006382556558403829760,14712483349204228634141534037088187438253455⟩
private def s652 : RawNode := ⟨[87407,1048447,4194271,100646911,2147483647],0,39987190567104025143572677338307841607381390175764480,31594817399175871455068090228140774020520116853750385⟩
private def s655 : RawNode := ⟨[607,8191,110573],0,406049515288657920,320832850876375085⟩
private def s656 : RawNode := ⟨[607,8191,442291],0,179592452216051088752640,141901482446962812719735⟩
private def s657 : RawNode := ⟨[607,8191,442291,524287],0,94158167587448993219944120320,74397102527670792192391703945⟩
private def s663 : RawNode := ⟨[607,8191,110573,524287],0,212886888271659883560960,168208492887422064189395⟩
private def s669 : RawNode := ⟨[607,110573,262111],0,106430450551340704727040,84093819376057549904435⟩
private def s671 : RawNode := ⟨[607,262111,442291],0,47073336835253582975131975680,37193939465655869804782460585⟩
private def s673 : RawNode := ⟨[607,442291,524221],0,24676878782450303774389634554920960,19497844140625585724932866270329285⟩
private def s676 : RawNode := ⟨[607,442291,524221,524287],0,12937791423093304865267192721530400276480,10222466210956166462967877658272129844795⟩
private def s683 : RawNode := ⟨[607,442291,524221,1048573],0,13566231703678639055792681340786017939509739520,10719002062220940336573616379767382007746227535⟩
private def s686 : RawNode := ⟨[607,262111,442291,524287],0,24679985622681430510865993265315840,19500298940630319012339981912727895⟩
private def s692 : RawNode := ⟨[607,110573,524221],0,55793183648924926913418362880,44083746087136264868452820135⟩
private def s694 : RawNode := ⟨[607,110573,524221,524287],0,29251696668927552081582286637629440,23112534984786410899086523710118745⟩
private def s702 : RawNode := ⟨[607,110573,262111,524287],0,55800208058661315399930347520,44089296279215084666746512845⟩
private def s709 : RawNode := ⟨[607,8191,110573,131071],0,53221722067914970890240,42051882597217358766035⟩
private def s724 : RawNode := ⟨[607,8191,131071,442291],0,23539541896862248304986030080,18599169205805862825988386185⟩
private def s729 : RawNode := ⟨[607,8191,442291,4194271],0,98731241470836215922650366355701760,78009956024004562081021134512546135⟩
private def s733 : RawNode := ⟨[607,131071,442291,1048447],0,24679985622681430510865993265315840,19500243156319539462319045530504695⟩
private def s737 : RawNode := ⟨[607,442291,1048447,4194271],0,103514572657615288911670931304902798868480,81789304363499511100160365416275457602345⟩
private def s747 : RawNode := ⟨[607,1048447,14153311,33554167],0,49159340583672855712251209377323679984724731076731207680,38841950096204941668098734934369218155902962618674517265⟩
private def s748 : RawNode := ⟨[607,8191,110573,131071,524287],0,27903510219543004258102149120,22047255371247297375368192045⟩
private def s755 : RawNode := ⟨[607,8191,131071,524287,1769167],0,49365997368088457757298062954332160,39005276643383467355688018215676515⟩
private def s757 : RawNode := ⟨[607,8191,524287,1769167,4194271],0,207054420513047111894618061103592657387520,163598700672320619009408939849483752245565⟩
private def s761 : RawNode := ⟨[607,110573,131071,524287,1048447],0,29255379482659423728398682040565760,23115378752218115191312654845004115⟩
private def s764 : RawNode := ⟨[607,110573,524287,1048447,4194271],0,122705019013492906480158196919647831326720,96952162754444626221582120149410254425165⟩
private def s769 : RawNode := ⟨[607,131071,524287,1048447,1769167],0,51757681208577607358723639508343644487680,40894965280925466198669035634171395122205⟩
private def s781 : RawNode := ⟨[607,1048447,16777183,56613343,67108351],0,3299052759697947560734050309373349465366568543430206263195074560,2606659194971544665340104698279078281259501462065600426434271395⟩
private def s785 : RawNode := ⟨[607,110573,131071,524287,2096893],0,61345429704911649659536825978770098749440,48470475897874900217857166755905213714695⟩
private def s791 : RawNode := ⟨[607,110573,524287,2096893,4194271],0,257299418139279194640804842171628019622011207680,203298311414655655611651996666457316632347512345⟩
private def s795 : RawNode := ⟨[607,110573,524287,2096893,4194271],0,257299418139279194640804842171628019622011207680,203298311414655655611651996666457316632347512345⟩
private def s800 : RawNode := ⟨[607,8191,110573,131071,1048573],0,29258895324947086146935202911354880,23118156706394892350781951237201785⟩
private def s802 : RawNode := ⟨[607,8191,110573,1048573,4194271],0,122719765412356464907678207385414255247360,96963814247087611535006565397609567973735⟩
private def s807 : RawNode := ⟨[607,8191,131071,1048573,1769167],0,51763901324245986504401059064275890339840,40899879945782532515555852324466570363095⟩
private def s818 : RawNode := ⟨[131071,1048573,9943873,56613343],0,29140796735107037604962539166290044396770882304910295040,23024828434276064588976878919368280097153864045825613705⟩
private def s820 : RawNode := ⟨[1048573,9943873,56613343,67108351],0,1955590844860013837271063025185178833474128033068491407968174080,1545158268282178573335731121405467239026115609393545369305550455⟩
private def s822 : RawNode := ⟨[1048573,1769167,9943873,67108351],0,34542931165839874028127768343540682448896289063378616320,27293181896751417299906333413405162083894526585252974185⟩
private def s825 : RawNode := ⟨[607,6143,8191,131071],2,481322210175221760,380308778790639295⟩
private def s830 : RawNode := ⟨[607,6143,8191,131071,294911],0,141947695647194999685120,112157242261926225127745⟩
private def s833 : RawNode := ⟨[607,6143,8191,131071,294911,524287],0,74421473455476571994912194560,58802584073778514793550042815⟩
private def s848 : RawNode := ⟨[607,6143,8191,131071,524287],2,252351458928346666106880,199390948705807904057665⟩
private def s872 : RawNode := ⟨[607,6143,131071,196583],1,94620245365085794467840,74762240661000244528985⟩
private def s876 : RawNode := ⟨[607,6143,131071,196583,524287],1,49608259201970101009954897920,39196870869433835203367958695⟩
private def s902 : RawNode := ⟨[607,6143,131071,262111],2,126160327153447725957120,99683114317593256251745⟩
private def s906 : RawNode := ⟨[607,6143,131071,262111,294911],0,37206194401477575757466173440,29397646926515744794458369695⟩
private def s910 : RawNode := ⟨[607,6143,131071,294911,524221],0,19504305641531377718730432373063680,15410863869465010251895761019882595⟩
private def s915 : RawNode := ⟨[607,6143,131071,294911,524221,524287],0,10225873396187202961397740928008810659840,8079715585530201829935672857831186084765⟩
private def s919 : RawNode := ⟨[607,6143,131071,294911,524221,524287],0,10225873396187202961397740928008810659840,8079715585530201829935672857831186084765⟩
private def s921 : RawNode := ⟨[607,6143,294911,524221,524287,4194271],0,42890094461172892139307625637601370303868436480,33888516768637345159446124533088466690933381315⟩
private def s924 : RawNode := ⟨[607,131071,294911,524221,524287,1572607],0,16081290309831164874717778565314079714149662720,12706217287813894109169648685935328055204032355⟩
private def s926 : RawNode := ⟨[607,294911,524221,524287,1572607,4194271],0,67449305670396179561412286538697015750825934155939840,53293318689976469459161091563606654337428671989638205⟩
private def s932 : RawNode := ⟨[607,6143,131071,294911,524221,1048573],0,10722584970533600158044674795845910628831068160,8472171610666160323421138295554620286460290345⟩
private def s936 : RawNode := ⟨[607,6143,294911,524221,1048573,4194271],0,44973437909529904202082354245322219265008541913579520,35534583693640366925875901140034172783512088445613495⟩
private def s945 : RawNode := ⟨[607,131071,294911,524221,1048573,1572607],0,16862422905340903877342319941345645822184768436961280,13323396380134878387734346031557264744829457818579415⟩
private def s949 : RawNode := ⟨[607,131071,294911,524221,1048573,1572607],0,16862422905340903877342319941345645822184768436961280,13323396380134878387734346031557264744829457818579415⟩
private def s952 : RawNode := ⟨[607,294911,524221,1048573,1572607,67108351],0,1131609411904480057398853231120442953502504849306087388610560,894111160790220846186390588241201999095940690428921703194665⟩
private def s956 : RawNode := ⟨[607,6143,131071,262111,294911,524287],0,19506761250361875238730425140510720,15412804114162160291052195272282465⟩
private def s970 : RawNode := ⟨[607,6143,131071,524221],2,66136019021034673796693360640,52255981870683054385546015645⟩
private def s979 : RawNode := ⟨[607,6143,131071,524221,524287],2,34674321140500227055520768663224320,27397131967034806534634763904470115⟩
private def s1014 : RawNode := ⟨[131071,524221,786431,1048573,1572607,1864703],0,83849139843415479529855288970418643059229937182601191096320,66251279605546904384241923589279829396026490509466680687145⟩
private def s1016 : RawNode := ⟨[524221,786431,1048573,1572607,1864703,4194271],0,351686099469321930158645202580535742861322467086743062981944279040,277875820762436820198598757094732299320701424375631324272352346295⟩
private def s1035 : RawNode := ⟨[607,6143,131071,262111,524287],2,66144345602626801346606530560,52262560956228015540458630815⟩
private def s1063 : RawNode := ⟨[6143,8191,58271],1,213986265802997760,169076095008883295⟩
private def s1075 : RawNode := ⟨[6143,58271,786431,1048447],0,176438750013256941287359119360,139408519339745638502572814815⟩
private def s1078 : RawNode := ⟨[58271,786431,1048447,1572607],0,277468989780847971924031249978490880,219234813373319369328615526587772705⟩
private def s1083 : RawNode := ⟨[6143,58271,786431,2096893],0,369973356270298400643815613231267840,292324748343877251156575417375869795⟩
private def s1093 : RawNode := ⟨[58271,1572607,2096893],1,739826278505352563527004984400936960,584554710481682146697661457131286115⟩
private def s1097 : RawNode := ⟨[6143,8191,58271,524287],1,112190431325322089594880,88644398623922396085665⟩
private def s1101 : RawNode := ⟨[6143,8191,58271,524287],1,112190431325322089594880,88644398623922396085665⟩
private def s1103 : RawNode := ⟨[8191,58271,524287,2358911],0,264647354738478181010437570560,209104247002355403272832110815⟩
private def s1105 : RawNode := ⟨[6143,8191,58271,3145721],0,352919908009554854324585103360,278850546283643783736994189465⟩
private def s1108 : RawNode := ⟨[8191,58271,524287,1572607],1,176431569825652120673625047040,139402801786770727541089378655⟩
private def s1114 : RawNode := ⟨[8191,58271,1572607,3145721],0,555004670695090040349677130224762880,438522321039482199811283221311985255⟩
private def s1120 : RawNode := ⟨[6143,58271,524287,1048447],1,117625833342171294191572746240,92938953804055564408827212255⟩
private def s1128 : RawNode := ⟨[6143,58271,524287,6290681],0,739946712540596801287631226462535680,584649310855050061970885576415495655⟩
private def s1134 : RawNode := ⟨[58271,524287,6290681,25161727],0,18618337915440685671669426684556724970455040,14710786350472906230644504822004340240796185⟩
private def s1138 : RawNode := ⟨[6143,58271,6290681,16777183],0,12414222146488700005014026010507630209925120,9808768479039061363846887987583254639639865⟩
private def s1140 : RawNode := ⟨[58271,6290681,16777183,100646911],0,1249453123926099298399046234645272533066875079229440,987222248129449774610636352913260934806170564707015⟩
private def s1145 : RawNode := ⟨[6143,8191,58271,1048573],1,117639969336518284774861701120,92950122998282178630734006045⟩
private def s1149 : RawNode := ⟨[6143,8191,58271,6291437],0,740124573402605924527386351171010560,584789842985943435078009262789736665⟩
private def s1155 : RawNode := ⟨[8191,58271,6291437,25161727],0,18622813202072404764146623919077449195847680,14714322381585173550875092773786612366620455⟩
private def s1158 : RawNode := ⟨[607,6911],0,504299520,398522815⟩
private def s1159 : RawNode := ⟨[6911,19423],0,9795513876480,7740508635745⟩
private def s1162 : RawNode := ⟨[607,6911,8191],0,4131221667840,3264300377665⟩
private def s1170 : RawNode := ⟨[7283],2,531440640,419974195⟩
private def s1171 : RawNode := ⟨[29131],2,15481928724480,12234268274545⟩
private def s1174 : RawNode := ⟨[7283,8191],2,4353561722880,3440008631245⟩
private def s1181 : RawNode := ⟨[7283,8191,73727,131071,524287],0,22057536322008925391070167040,17428571679818112080601058355⟩
private def s1183 : RawNode := ⟨[7283,73727,131071,524221],0,5780817150590598767221373266821120,4567645280008374455091224064500615⟩
private def s1184 : RawNode := ⟨[7283,73727,131071,524221,524287],0,3030813062248843846468959347315111362560,2394757040919750617936412591104833936505⟩
private def s1185 : RawNode := ⟨[7283,73727,131071,262111,524287],0,5781544960434403452104183623188480,4568220351568805175558424006487405⟩
private def s1190 : RawNode := ⟨[8191,29131],2,126827960110940160,100210891436798095⟩
private def s1194 : RawNode := ⟨[8191,29131],2,126827960110940160,100210891436798095⟩
private def s1196 : RawNode := ⟨[8191,29131,294911],0,37403087372237584465920,29553294204517562994545⟩
private def s1198 : RawNode := ⟨[8191,29131,294911,524287],0,19609989872215698684468264960,15494407958603899549721014415⟩
private def s1206 : RawNode := ⟨[8191,29131,524287],2,66494377550644594606080,52539267638724562833265⟩
private def s1217 : RawNode := ⟨[29131,196583],1,24932347710449060413440,19699757671320079909385⟩
private def s1220 : RawNode := ⟨[29131,196583,524287],1,13071730716415916986041630720,10328326850223390735451733495⟩
private def s1232 : RawNode := ⟨[29131,262111],2,33243130280598747217920,26266376965390585478545⟩
private def s1235 : RawNode := ⟨[29131,262111,294911],0,9803798037311937739531223040,7746243497240302954063184495⟩
private def s1237 : RawNode := ⟨[29131,294911,524221],0,5139366614715738625692536804474880,4060743512366808854881956639153395⟩
private def s1240 : RawNode := ⟨[29131,294911,524221,524287],0,2694508243696085172587088736144525885440,2128995033868257114099496400471816004365⟩
private def s1244 : RawNode := ⟨[29131,294911,524221,524287],0,2694508243696085172587088736144525885440,2128995033868257114099496400471816004365⟩
private def s1247 : RawNode := ⟨[29131,262111,294911,524287],0,5140013665386201213583345865195520,4061254764437626714876924809330065⟩
private def s1254 : RawNode := ⟨[29131,524221],2,17426780241956036464072458240,13769386399174018110148338445⟩
private def s1258 : RawNode := ⟨[29131,524221,524287],2,9136651759494646445675620985733120,7219110287063748432915341918313715⟩
private def s1271 : RawNode := ⟨[29131,262111,524287],2,17428974288554555981388840960,13771119980053733888789922415⟩
private def s1282 : RawNode := ⟨[8191,29131,131071],2,16623594387661148651520,13134741751512563109745⟩
private def s1296 : RawNode := ⟨[29131,786431,1048447,4194271],1,57489641056924567830663059276547584163840,45423974540979269112271748888767122668015⟩
private def s1297 : RawNode := ⟨[29131,786431,4194271,6290681],0,361649050183256354210131155055910909842953338880,285747733589422009598454757571338451992351268215⟩
private def s1300 : RawNode := ⟨[29131,131071,786431,2096893],1,28741503506310221353481697185742119239680,22709360994355787345795930769045099411245⟩
private def s1302 : RawNode := ⟨[29131,786431,2096893,4194271],1,120549683394418784736710385018636969947651112960,95249214247157642546638844342613558152701977395⟩
private def s1310 : RawNode := ⟨[8191,29131,131071,294911],0,4902497468053924671117066240,3873579824680321499258007695⟩
private def s1314 : RawNode := ⟨[8191,29131,131071,294911],0,4902497468053924671117066240,3873579824680321499258007695⟩
private def s1317 : RawNode := ⟨[8191,29131,294911,4194271],0,20562407860329470738175519652577280,16246843524841756735014383192915345⟩
private def s1322 : RawNode := ⟨[8191,29131,131071,524287],2,8715551054318088304208117760,6886374348675267175118876815⟩
private def s1328 : RawNode := ⟨[8191,29131,3145721,4194271],1,114993100051931277065662172502301700259840,90858866984000402448250792619113531494665⟩
private def s1330 : RawNode := ⟨[8191,29131,524287,4194271],2,36555391751696836867867590493470720,28883320225792561529853026577726865⟩
private def s1334 : RawNode := ⟨[29131,131071,524287,589751],0,5140013665386201213583345865195520,4061246158505587491793532720523065⟩
private def s1344 : RawNode := ⟨[8191,29131,131071,524287,786431],1,6854188246749482821254998466232320,5415658265403039039795913412497265⟩
private def s1350 : RawNode := ⟨[8191,29131,131071,786431,3145721],0,21561370759941276599443916285193266135040,17036149934301913371305840535874308953065⟩
private def s1354 : RawNode := ⟨[8191,29131,786431,3145721,4194271],0,90434253660040418085302833645330130738746490880,71454229621094420497780319090242073686880890615⟩
private def s1358 : RawNode := ⟨[8191,29131,786431,3145721,4194271],0,90434253660040418085302833645330130738746490880,71454229621094420497780319090242073686880890615⟩
private def s1361 : RawNode := ⟨[8191,29131,786431,3145721,33554167],0,3034446140263611075224489611011459622269863864397987840,2397587153562548908150743956067270610915907112804442705⟩
private def s1365 : RawNode := ⟨[8191,29131,524287,786431,4194271],1,28748329846070446811670844926961165271040,22714738408490269956483845544548316168815⟩
private def s1385 : RawNode := ⟨[29131,131071,524287,1048447],2,9137802071797691046370392649236480,7219998526745537843951861040056305⟩
private def s1386 : RawNode := ⟨[131071,524287,1048447,4194863],0,38331836950109549453541490790146737438720,30286904679899367116693435658073711761215⟩
private def s1387 : RawNode := ⟨[29131,131071,524287,6290681],1,57483007012620442706963394371484238479360,45418707552226146749728937159322436793705⟩
private def s1389 : RawNode := ⟨[29131,131071,1048447,3145721],1,28744985008899576273770364305341478338560,22712100985552500052014092262786959820905⟩
private def s1391 : RawNode := ⟨[29131,131071,3145721,6290681],0,180825559785754404273034302869054141637769297920,142874582139896386579704061929760935193130486305⟩
private def s1394 : RawNode := ⟨[29131,1048447,3145721,4194271],1,120564285763247243576939373435693213034028728320,95260706512774269945661198769131724754987035255⟩
private def s1397 : RawNode := ⟨[29131,3145721,4194271,6290681],0,758431582293715696719068131563193452755329908725514240,599254716506485357236041935534200327413426597924958655⟩
private def s1402 : RawNode := ⟨[29131,524287,1048447,4194271],2,38326427371283045220442039517698389442560,30282630440771533758289816156337998428655⟩
private def s1407 : RawNode := ⟨[524287,1048447,4194271,4194863],0,160774150428409880205604375659370336730575011840,127031485978666198415900893071024485102422999265⟩
private def s1410 : RawNode := ⟨[29131,524287,4194271,6290681],1,241099366788837569473420770037273939895302225920,190498367943783112754132338988168476293169864055⟩
private def s1415 : RawNode := ⟨[29131,131071,524287,2096893],2,19161002337540147568987798123828079493120,15139564370743031086217749751866785560365⟩
private def s1426 : RawNode := ⟨[131071,524287,2096893,4194863],0,80377798909663013591834430788913952854827335680,63508398414948223611424648377365159676109404995⟩
private def s1433 : RawNode := ⟨[29131,131071,2096893,3145721],1,60275186595251468091011434289684713879256432640,47624845571898138491567985967192136539736948165⟩
private def s1443 : RawNode := ⟨[29131,131071,3145721,12581357],0,758343701071659820078591436891999092442493952846725120,599185184209919647997858321224234557399175230954359905⟩
private def s1445 : RawNode := ⟨[29131,3145721,12581357,67108351],0,50891196028499724430090781811134061079311423945509431400202240,40210329655958945419636723468986682384273498509391249485066655⟩
private def s1447 : RawNode := ⟨[29131,524287,2096893,4194271],2,80366455596279189824473590012424646631767408640,63499435792840743737021607469512054539057668915⟩
private def s1461 : RawNode := ⟨[524287,2096893,8389727,33554167],0,22623988463428834156147192370108328243667540615845395363266560,17875745273365831828443251915985214653690666445755356313016235⟩
private def s1465 : RawNode := ⟨[2096893,4194271,8389727,16777183],0,11312061656984694764095064955170502897774343972394473126625280,8937925644604546032479871799815044478357932007443283753510515⟩
private def s1468 : RawNode := ⟨[2096893,8389727,16777183,33554167],0,379566817264822821543166177476703522876407163739511513562269918167040,299904649712643586533017042509584571539249936352397186093678656566005⟩
private def s1479 : RawNode := ⟨[29131,4194271,12581357,16777183],1,16963732009499908143363593937044687026437141315169810466734080,13403443684666368459612912604630115920708732997792491955365865⟩
private def s1480 : RawNode := ⟨[29131,4194271,12581357,100663097],0,1707621817718026184426407506116935160521570547048787517654278434979840,1349232151763608060887755203972404008047547498503886403574713738983905⟩
private def s1483 : RawNode := ⟨[29131,12581357,16777183,33554167],1,569203913753737513826990116047378851992492281128948768928953731645440,449741387770390666577384424892163882832819585366339906416502780309455⟩
private def s1484 : RawNode := ⟨[29131,12581357,33554167,100663097],0,57297829352176027220642661096708670021247745759526920563674624526090627973120,45272360942045449397573906369209107477496752705231654534575341775060358682135⟩
private def s1493 : RawNode := ⟨[29131,2096893,16777183,18874367,33554167],0,853911329383386373027116769321796096091044587650016358958392137482240,674695424974242855866516428672887713839742127895435193552708847867605⟩
private def s1494 : RawNode := ⟨[29131,2096893,16777183,33554167,75497467],0,64468143264959672429250811424135682467158563842680305259937723731017014968320,50937795582043875860768080478689193970321374589295397975884249002492528856535⟩
private def s1501 : RawNode := ⟨[8191,29131,131071,1048573],2,9138900231230535125496722872074240,7220866209913470927615926018534995⟩
private def s1502 : RawNode := ⟨[8191,131071,1048573,4194863],0,38336443579580647498681684894040834703360,30290544491916252395831726265889764730685⟩
private def s1503 : RawNode := ⟨[8191,29131,131071,6291437],1,57496824192972575448884851152837012357120,45429624845099377792427158742273753337815⟩
private def s1505 : RawNode := ⟨[8191,29131,1048573,4194271],2,38331033350643759021887390834100566753280,30286269739119983621042577637686792013645⟩
private def s1508 : RawNode := ⟨[8191,1048573,4194271,4194863],0,160793471885414881545590627863898439852931153920,127046752336654071852517530356959729406734905635⟩
private def s1510 : RawNode := ⟨[8191,29131,4194271,6291437],1,241157319801507469973145162414512001493122416640,190544158028679812392821251525115277685950657865⟩
private def s1514 : RawNode := ⟨[607,8191],3,597688320,472334015⟩
private def s1516 : RawNode := ⟨[8191,19423],3,11609497927680,9174143573345⟩
private def s1518 : RawNode := ⟨[8191,19423,27647],0,320979398704496640,253637547372269215⟩
private def s1520 : RawNode := ⟨[8191,21851],1,13060685168640,10320970561765⟩
private def s1521 : RawNode := ⟨[607,8191,27647],0,16524886671360,13058618512705⟩
private def s1523 : RawNode := ⟨[607,16381],3,9791330058240,7737303499715⟩
private def s1526 : RawNode := ⟨[16381,19423],3,190186795051253760,150281645874964445⟩
private def s1537 : RawNode := ⟨[16381,19423,27647],0,5258284509577063956480,4154836663505142010915⟩
private def s1544 : RawNode := ⟨[16381,110587,155383,524287],0,47372717604078782079526064059664302080,37430930501306711239266163056890623705⟩
private def s1546 : RawNode := ⟨[16381,155383,221173],0,19984461676339188666643329033531555840,15790418590896797450484591610666810195⟩
private def s1547 : RawNode := ⟨[16381,155383,221173,524287],0,10477613443364520547657097692332192348241920,8278711191765509244922215081781669916705965⟩
private def s1549 : RawNode := ⟨[16381,19423,221173,524287],0,67430452577900688279726984067421306880,53279388297082108370428007451147615355⟩
private def s1552 : RawNode := ⟨[16381,19423,110587,131071],0,76218783150258041496431524577280,60223313231492251345407315809455⟩
private def s1553 : RawNode := ⟨[16381,19423,110587,131071,524287],0,39960593380282488060081091157572976640,31574300224199377981129565383791733585⟩
private def s1555 : RawNode := ⟨[16381,110587,131071,155383],0,11843179401019695519881516014916075520,9357679079848960490803424952420546265⟩
private def s1556 : RawNode := ⟨[16381,110587,131071,155383,524287],0,6209236841801814124727640268428319402229760,4906109491736771948841855258029710939638055⟩
private def s1560 : RawNode := ⟨[16381,131071,155383,221173],0,2619403360841130136914274423083048087060480,2069665955127434138632465907001709479068845⟩
private def s1562 : RawNode := ⟨[16381,131071,155383,221173,524287],0,1373321749248674437222511108729365115468764938240,1085098954615897062241199652984205257652567538515⟩
private def s1568 : RawNode := ⟨[16381,19423,131071,221173],0,16857613144475172069931746016855326720,13319770857348835706817772259524590715⟩
private def s1569 : RawNode := ⟨[16381,19423,131071,221173,524287],0,8838244280290599014200375255685045535375360,6983382703486849026220369364629369092195205⟩
private def s1575 : RawNode := ⟨[16381,27647,131071,155383,524287],0,56147473883258709125109779256594923520,44364251600430176682990362863896397765⟩
private def s1576 : RawNode := ⟨[16381,21851],1,213960144432660480,169067818772272465⟩
private def s1580 : RawNode := ⟨[607,16381,27647],0,270710693450219520,213913229856620605⟩
private def s1584 : RawNode := ⟨[683],1,82080,64885⟩
private def s1591 : RawNode := ⟨[683,6143,8191],0,4131221667840,3264838854005⟩
private def s1592 : RawNode := ⟨[683,8191,24571],0,101512378822164480,80220355481756855⟩
private def s1594 : RawNode := ⟨[683,6143,16381],0,67677673362554880,53481325267455905⟩
private def s1596 : RawNode := ⟨[683,16381,24571],0,1662975789864698511360,1314089643146659041755⟩
private def s1607 : RawNode := ⟨[2731],1,224242560,177200935⟩
private def s1609 : RawNode := ⟨[19,863],0,103680,81985⟩
private def s1613 : RawNode := ⟨[911],2,109440,86545⟩
private def s1627 : RawNode := ⟨[3643,6143,8191],1,20072229010145280,15864215282610155⟩
private def s1628 : RawNode := ⟨[3643,8191,24571],1,493214811237289820160,389799633709014118505⟩
private def s1630 : RawNode := ⟨[3643,6143,16381],1,328823255644199976960,259871710544436949055⟩
private def s1631 : RawNode := ⟨[3643,16381,24571],1,8079845037689281833861120,6385307799787360275230405⟩
private def s1637 : RawNode := ⟨[29],2,180,145⟩
private def s1650 : RawNode := ⟨[29,71],0,12960,10295⟩
private def s1656 : RawNode := ⟨[29,283],0,3680640,2913485⟩
private def s1659 : RawNode := ⟨[29,127],2,23040,18415⟩
private def s1677 : RawNode := ⟨[127,1381],1,3833944842240,3040111780445⟩
private def s1678 : RawNode := ⟨[1381,1523],0,5842931939573760,4630090241617735⟩
private def s1680 : RawNode := ⟨[761,1381],0,2921465969786880,2313525064918645⟩
private def s1684 : RawNode := ⟨[127,173,383],0,1539440640,1220159485⟩
private def s1685 : RawNode := ⟨[127,173,1531],0,2358423060480,1868064171535⟩
private def s1688 : RawNode := ⟨[127,383,691],0,1065292922880,843130204135⟩
private def s1690 : RawNode := ⟨[127,383,1381],0,1472234819420160,1164362811910435⟩
private def s1694 : RawNode := ⟨[127,1381,1531],0,2255463743351685120,1782639465034875985⟩
private def s1699 : RawNode := ⟨[127,1531,11047],0,24918363436549417205760,19692818170240275006295⟩
private def s1700 : RawNode := ⟨[127,1531,22093],0,550546321767122823744061440,435073431835118395714075435⟩
private def s1703 : RawNode := ⟨[127,1381,1531,8191],0,18476758985537004503040,14601599858100669193135⟩
private def s1705 : RawNode := ⟨[127,1531,8191,11047],0,204131233272212825749585920,161303873632438092576562345⟩
private def s1711 : RawNode := ⟨[127,1531,8191,22093],0,4510075467916270172111351316480,3563686480161454779293991888085⟩
private def s1723 : RawNode := ⟨[127,22093,48991,524221,524287],0,15917726669517986693963794602695094631119417633669120,12577216735914570908288823105550961886357709646487295⟩
private def s1724 : RawNode := ⟨[127,22093,48991,262111,524287],0,30364476633025677468636941224700784459865128960,23992203166058915816590375253091657690855020395⟩
private def s1727 : RawNode := ⟨[127,8191,22093,48991,131071],0,28961356817911501065037981115611632107520,22883497717865088751110906142099394013685⟩
private def s1728 : RawNode := ⟨[127,8191,22093,48991,131071,524287],0,15184091843349185070386633043141791374387445760,11997520368006333786053683648522864989252867595⟩
private def s1730 : RawNode := ⟨[127,22093,48991,131071,262111],0,7591119158256419367159235306175196114966282240,5998016470327336277642430719811814264320989035⟩
private def s1731 : RawNode := ⟨[127,22093,48991,131071,524221],0,3979431667379496673490948650673773657779854408417280,3144286192091466550801992674370469085456613192916735⟩
private def s1732 : RawNode := ⟨[127,22093,48991,131071,524221,524287],0,2086368270027061551951222486164451443490084308080278896640,1648508374793058723520324333267670125406791361074736242945⟩
private def s1735 : RawNode := ⟨[127,22093,48991,131071,262111,524287],0,3979932681243941597169181160203981220723442183045120,3144682061178508154996317074797976665198058378193045⟩
private def s1738 : RawNode := ⟨[127,1531,11047,16381],0,3344077863465390511429716541440,2642318753972968394496667773445⟩
private def s1745 : RawNode := ⟨[127,1531,11047,16381,131071,524287],0,229803280941782487591349547968560459939840,181577030475365624187882982545079258933765⟩
private def s1747 : RawNode := ⟨[127,11047,16381,131071,195967],0,85895708769987546021083046372037613322240,67869517899863958624239899979231884703365⟩
private def s1748 : RawNode := ⟨[127,11047,16381,131071,195967,524287],0,45034089359599230528301588216302856213490565120,35583105931165975275226864440411547135473125755⟩
private def s1752 : RawNode := ⟨[127,11047,16381,48991],0,163833062686896411935964672798228480,129449838075889694614786250888843995⟩
private def s1753 : RawNode := ⟨[127,11047,16381,48991,524287],0,85895708769987546021083046372037613322240,67868867255293980320502439119759351606565⟩
private def s1758 : RawNode := ⟨[127,11047,16381,48991,131071],0,21473927192496886505270761593009403330560,16967119726444938162854648690251671268645⟩
private def s1761 : RawNode := ⟨[127,11047,16381,48991,131071,524287],0,11258522339899807632075397054075714053372641280,8895640300018637294588575197865977974424081115⟩
private def s1769 : RawNode := ⟨[127,11047,16381,48991,131071,1048573],0,11805393804038100887995827390580387787801163957534720,9327728236311442563898626060951922122575782006998895⟩
private def s1771 : RawNode := ⟨[127,11047,16381,48991,1048573,4194271],0,49515032681250493487696034941144384247516363554497065123840,39123020037442230513925654227294879352978047774277262330545⟩
private def s1774 : RawNode := ⟨[127,1381,1531,16381],0,302686265701067207768801280,239188807275547062052744435⟩
private def s1777 : RawNode := ⟨[127,691,1531],0,1632028757852160,1290832342530685⟩
private def s1788 : RawNode := ⟨[127,5527,24481],0,50686653884077225867115534934343680,40058166179787741166191628391206495⟩
private def s1791 : RawNode := ⟨[127,5527,6121,8191],0,1385429072303835969120098058240,1094918863548251448931298532145⟩
private def s1793 : RawNode := ⟨[127,5527,8191,12241],0,16960422703143559933968240428974080,13402901808694145986368025331986945⟩
private def s1794 : RawNode := ⟨[127,5527,8191,24481],0,415225068618360634303410462182143426560,328116439178641387892275628152372400545⟩
private def s1797 : RawNode := ⟨[127,5527,12241,16381],0,277845644722897798838267714707453378560,219552934528218805402694622963278146045⟩
private def s1801 : RawNode := ⟨[127,5527,16381,24481],0,6802217074105983911158470191467873613905920,5374875390185324575063367064764012293327645⟩
private def s1807 : RawNode := ⟨[127,5527,6121,16381],0,22696099062481440846125446390087680,17935865903783906984943601255067245⟩
private def s1816 : RawNode := ⟨[127,8191,12241,22111],0,67841690812574239735872961715896320,53618882195049079410997540820619385⟩
private def s1817 : RawNode := ⟨[127,8191,22111,24481],0,1660900274473442537213641848728573706240,1312643855016996513060630796829583164185⟩
private def s1818 : RawNode := ⟨[127,691,8191,24481],0,75113073194348884642440387514859520,59366100810320497176094740031187335⟩
private def s1820 : RawNode := ⟨[127,691,12241,16381],0,50261513155372250151640324657643520,39723708074582740257408109817853835⟩
private def s1821 : RawNode := ⟨[127,12241,16381,22111],0,1111382578891591195353070858829813514240,878330909237098969831550716182566145685⟩
private def s1822 : RawNode := ⟨[127,16381,22111,24481],0,27208868296423935644633880765871494455623680,21502418989033419880446193082865401812514485⟩
private def s1823 : RawNode := ⟨[127,691,16381,24481],0,1230502365069823428212458428268428656640,972476097373860064241607936450879734635⟩
private def s1831 : RawNode := ⟨[127,173,191],0,769720320,608486845⟩
private def s1838 : RawNode := ⟨[127,191,8191,11071],0,69815036993863680,55179145439410045⟩
private def s1840 : RawNode := ⟨[127,191,11071,16381],0,1143709936033474805760,903889581442975947145⟩
private def s1845 : RawNode := ⟨[127,191,2767],0,2130585845760,1683683100115⟩
private def s1848 : RawNode := ⟨[127,191,2767,8191],0,17453759248465920,13791048273041965⟩
private def s1855 : RawNode := ⟨[2767,8191,131071,388111,524287],0,465506656899405707900899232317440,367814573364880305314929161864355⟩
private def s1856 : RawNode := ⟨[127,191,2767,8191,131071,524287],0,1199413202630698633128837120,947704582876755117260085805⟩
private def s1858 : RawNode := ⟨[127,191,2767,131071,262111],0,599633394943118438962298880,473793544227511192419721165⟩
private def s1859 : RawNode := ⟨[2767,131071,262111,388111],0,232724916178163583582535742914560,183884486243683596401210401069315⟩
private def s1860 : RawNode := ⟨[2767,131071,388111,524221],0,121999521008749270112804052222156472320,96396109263150058589038917658957378615⟩
private def s1861 : RawNode := ⟨[2767,131071,388111,524221,524287],0,63962884870635137328901810931449972559708160,50539226937249154767471447022661787161922505⟩
private def s1863 : RawNode := ⟨[2767,131071,262111,388111,524287],0,122014880853217028909320499581188833280,96408245639242141706401397545427953405⟩
private def s1864 : RawNode := ⟨[127,191,2767,131071,524221],0,314341017563871434309694243471360,248372525548490144801458648837465⟩
private def s1865 : RawNode := ⟨[127,191,2767,131071,524221,524287],0,164805223416527026551360975521112391680,130218486302241252547522350623048012455⟩
private def s1866 : RawNode := ⟨[127,191,2767,131071,262111,524287],0,314380593367937680126665755197440,248403795922409160540158350434355⟩
private def s1873 : RawNode := ⟨[127,191,347],0,1539440640,1220490955⟩
private def s1876 : RawNode := ⟨[29,127,191,383],0,1698693120,1347112495⟩
private def s1877 : RawNode := ⟨[29,127,191,1531],0,2602397859840,2062429229845⟩
private def s1880 : RawNode := ⟨[127,191,383,463],0,788193607680,623713085185⟩
private def s1883 : RawNode := ⟨[127,191,463,1531],0,1207512606965760,954904733418235⟩
private def s1894 : RawNode := ⟨[127,191,463,12241],0,277103850431035405636730880,219009348444200423167535935⟩
private def s1895 : RawNode := ⟨[127,191,463,24481],0,6784056466252608800798445404160,5361567859262470559564447224735⟩
private def s1898 : RawNode := ⟨[127,191,463,6121,8191],0,185430055769567231087738880,146548939882889115772019185⟩
private def s1900 : RawNode := ⟨[127,191,463,8191,12241],0,2270034742731042042976099368960,1793905573106445666165286843585⟩
private def s1903 : RawNode := ⟨[127,191,463,8191,24481],0,55574990571541371296140864750878720,43916602335218896353392387217804385⟩
private def s1908 : RawNode := ⟨[127,191,463,12241,16381],0,37187709155419930748034459862302720,29385967193056686457453563784765885⟩
private def s1917 : RawNode := ⟨[127,191,463,16381,24481],0,910429495542990744573379646348895191040,719397862853220741164920695014853630685⟩
private def s1926 : RawNode := ⟨[127,191,463,6121,16381],0,3037715173617050379679338332160,2400618184221606605461446269485⟩
private def s1931 : RawNode := ⟨[127,191,463,3061,16381],0,496196532769854684691169280,392193789286326842911525285⟩
private def s1934 : RawNode := ⟨[127,191,463],1,2052587520,1628493695⟩
private def s1935 : RawNode := ⟨[191,463,1523],0,3128143380480,2480195897485⟩
private def s1937 : RawNode := ⟨[191,463,761],0,1564071690240,1239283701895⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h652 : (s652).rejects banned target 1 31 :=
  RawNode.cover_stride banned target 1 0 31 s652 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h571 : (s571).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s571 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h573 : (s573).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s573 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h645 : (s645).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s645 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h648 : (s648).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s648 [s652] (by decide +kernel) (raw_local_cons h652 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h747 : (s747).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s747 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h781 : (s781).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s781 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h795 : (s795).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s795 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h818 : (s818).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s818 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h820 : (s820).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s820 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h822 : (s822).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s822 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h949 : (s949).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s949 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h952 : (s952).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s952 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1134 : (s1134).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1134 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1138 : (s1138).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1138 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1140 : (s1140).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1140 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1155 : (s1155).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1155 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1358 : (s1358).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1358 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1361 : (s1361).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1361 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1443 : (s1443).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1443 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1445 : (s1445).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1445 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1461 : (s1461).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1461 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1465 : (s1465).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1465 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1468 : (s1468).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1468 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1479 : (s1479).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1479 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1480 : (s1480).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1480 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1483 : (s1483).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1483 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1484 : (s1484).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1484 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1493 : (s1493).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1493 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1494 : (s1494).rejects banned target 5 27 :=
  RawNode.cover_stride banned target 4 1 27 s1494 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h134 : (s134).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s134 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h136 : (s136).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s136 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h140 : (s140).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s140 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h142 : (s142).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s142 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h145 : (s145).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s145 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h148 : (s148).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s148 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h161 : (s161).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s161 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h163 : (s163).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s163 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h463 : (s463).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s463 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h466 : (s466).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s466 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h545 : (s545).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s545 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h548 : (s548).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s548 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h554 : (s554).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s554 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h557 : (s557).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s557 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h567 : (s567).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s567 [s571,s573] (by decide +kernel) (raw_local_cons h571 (raw_local_cons h573 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h599 : (s599).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s599 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h605 : (s605).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s605 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h625 : (s625).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s625 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h628 : (s628).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s628 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h631 : (s631).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s631 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h636 : (s636).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s636 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h641 : (s641).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s641 [s645,s648] (by decide +kernel) (raw_local_cons h645 (raw_local_cons h648 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h683 : (s683).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s683 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h729 : (s729).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s729 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h733 : (s733).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s733 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h737 : (s737).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s737 [s747] (by decide +kernel) (raw_local_cons h747 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h755 : (s755).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s755 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h757 : (s757).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s757 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h761 : (s761).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s761 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h764 : (s764).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s764 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h769 : (s769).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s769 [s781] (by decide +kernel) (raw_local_cons h781 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h785 : (s785).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s785 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h791 : (s791).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s791 [s795] (by decide +kernel) (raw_local_cons h795 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h800 : (s800).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s800 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h802 : (s802).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s802 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h807 : (s807).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s807 [s818,s820,s822] (by decide +kernel) (raw_local_cons h818 (raw_local_cons h820 (raw_local_cons h822 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h919 : (s919).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s919 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h921 : (s921).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s921 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h924 : (s924).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s924 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h926 : (s926).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s926 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h932 : (s932).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s932 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h936 : (s936).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s936 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h945 : (s945).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s945 [s949,s952] (by decide +kernel) (raw_local_cons h949 (raw_local_cons h952 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1014 : (s1014).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1014 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1016 : (s1016).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1016 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1075 : (s1075).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1075 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1078 : (s1078).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1078 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1083 : (s1083).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1083 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1093 : (s1093).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1093 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1101 : (s1101).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1101 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1103 : (s1103).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1103 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1105 : (s1105).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1105 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1108 : (s1108).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1108 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1114 : (s1114).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1114 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1120 : (s1120).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1120 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1128 : (s1128).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1128 [s1134,s1138,s1140] (by decide +kernel) (raw_local_cons h1134 (raw_local_cons h1138 (raw_local_cons h1140 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1145 : (s1145).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1145 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1149 : (s1149).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1149 [s1155] (by decide +kernel) (raw_local_cons h1155 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1244 : (s1244).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1244 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1296 : (s1296).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1296 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1297 : (s1297).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1297 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1300 : (s1300).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1300 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1302 : (s1302).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1302 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1314 : (s1314).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1314 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1317 : (s1317).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1317 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1328 : (s1328).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1328 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1330 : (s1330).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1330 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1334 : (s1334).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1334 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1344 : (s1344).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1344 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1350 : (s1350).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1350 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1354 : (s1354).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1354 [s1358,s1361] (by decide +kernel) (raw_local_cons h1358 (raw_local_cons h1361 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1365 : (s1365).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1365 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1385 : (s1385).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1385 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1386 : (s1386).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1386 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1387 : (s1387).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1387 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1389 : (s1389).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1389 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1391 : (s1391).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1391 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1394 : (s1394).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1394 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1397 : (s1397).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1397 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1402 : (s1402).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1402 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1407 : (s1407).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1407 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1410 : (s1410).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1410 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1415 : (s1415).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1415 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1426 : (s1426).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1426 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1433 : (s1433).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1433 [s1443,s1445] (by decide +kernel) (raw_local_cons h1443 (raw_local_cons h1445 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1447 : (s1447).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1447 [s1461,s1465,s1468,s1479,s1480,s1483,s1484,s1493,s1494] (by decide +kernel) (raw_local_cons h1461 (raw_local_cons h1465 (raw_local_cons h1468 (raw_local_cons h1479 (raw_local_cons h1480 (raw_local_cons h1483 (raw_local_cons h1484 (raw_local_cons h1493 (raw_local_cons h1494 raw_local_nil)))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1501 : (s1501).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1501 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1502 : (s1502).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1502 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1503 : (s1503).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1503 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1505 : (s1505).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1505 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1508 : (s1508).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1508 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1510 : (s1510).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1510 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1769 : (s1769).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1769 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1771 : (s1771).rejects banned target 9 23 :=
  RawNode.cover_stride banned target 4 5 23 s1771 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h77 : (s77).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s77 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h78 : (s78).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s78 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h80 : (s80).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s80 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h82 : (s82).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s82 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h83 : (s83).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s83 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h84 : (s84).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s84 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h85 : (s85).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s85 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h87 : (s87).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s87 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h88 : (s88).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s88 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h89 : (s89).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s89 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h90 : (s90).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s90 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h91 : (s91).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s91 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h92 : (s92).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s92 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h93 : (s93).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s93 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h96 : (s96).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s96 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h97 : (s97).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s97 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h103 : (s103).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s103 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h105 : (s105).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s105 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h107 : (s107).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s107 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h112 : (s112).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s112 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h117 : (s117).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s117 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h123 : (s123).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s123 [s134,s136,s140,s142,s145,s148] (by decide +kernel) (raw_local_cons h134 (raw_local_cons h136 (raw_local_cons h140 (raw_local_cons h142 (raw_local_cons h145 (raw_local_cons h148 raw_local_nil))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h157 : (s157).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s157 [s161,s163] (by decide +kernel) (raw_local_cons h161 (raw_local_cons h163 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h166 : (s166).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s166 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h167 : (s167).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s167 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h168 : (s168).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s168 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h182 : (s182).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s182 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h189 : (s189).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s189 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h190 : (s190).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s190 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h196 : (s196).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s196 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h198 : (s198).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s198 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h200 : (s200).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s200 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h207 : (s207).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s207 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h211 : (s211).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s211 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h213 : (s213).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s213 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h217 : (s217).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s217 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h222 : (s222).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s222 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h235 : (s235).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s235 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h245 : (s245).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s245 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h248 : (s248).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s248 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h253 : (s253).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s253 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h424 : (s424).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s424 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h446 : (s446).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s446 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h451 : (s451).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s451 [s463,s466] (by decide +kernel) (raw_local_cons h463 (raw_local_cons h466 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h481 : (s481).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s481 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h482 : (s482).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s482 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h483 : (s483).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s483 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h484 : (s484).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s484 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h486 : (s486).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s486 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h487 : (s487).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s487 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h490 : (s490).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s490 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h491 : (s491).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s491 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h492 : (s492).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s492 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h493 : (s493).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s493 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h496 : (s496).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s496 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h499 : (s499).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s499 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h500 : (s500).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s500 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h505 : (s505).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s505 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h510 : (s510).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s510 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h514 : (s514).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s514 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h536 : (s536).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s536 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h541 : (s541).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s541 [s545,s548] (by decide +kernel) (raw_local_cons h545 (raw_local_cons h548 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h550 : (s550).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s550 [s554,s557,s567] (by decide +kernel) (raw_local_cons h554 (raw_local_cons h557 (raw_local_cons h567 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h577 : (s577).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s577 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h578 : (s578).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s578 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h587 : (s587).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s587 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h589 : (s589).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s589 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h593 : (s593).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s593 [s599,s605] (by decide +kernel) (raw_local_cons h599 (raw_local_cons h605 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h609 : (s609).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s609 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h620 : (s620).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s620 [s625,s628,s631,s636,s641] (by decide +kernel) (raw_local_cons h625 (raw_local_cons h628 (raw_local_cons h631 (raw_local_cons h636 (raw_local_cons h641 raw_local_nil)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h655 : (s655).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s655 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h656 : (s656).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s656 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h657 : (s657).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s657 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h663 : (s663).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s663 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h669 : (s669).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s669 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h671 : (s671).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s671 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h673 : (s673).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s673 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h676 : (s676).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s676 [s683] (by decide +kernel) (raw_local_cons h683 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h686 : (s686).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s686 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h692 : (s692).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s692 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h694 : (s694).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s694 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h702 : (s702).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s702 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h709 : (s709).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s709 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h724 : (s724).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s724 [s729,s733,s737] (by decide +kernel) (raw_local_cons h729 (raw_local_cons h733 (raw_local_cons h737 raw_local_nil)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h748 : (s748).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s748 [s755,s757,s761,s764,s769,s785,s791,s800,s802,s807] (by decide +kernel) (raw_local_cons h755 (raw_local_cons h757 (raw_local_cons h761 (raw_local_cons h764 (raw_local_cons h769 (raw_local_cons h785 (raw_local_cons h791 (raw_local_cons h800 (raw_local_cons h802 (raw_local_cons h807 raw_local_nil))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h825 : (s825).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s825 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h830 : (s830).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s830 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h833 : (s833).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s833 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h848 : (s848).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s848 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h872 : (s872).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s872 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h876 : (s876).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s876 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h902 : (s902).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s902 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h906 : (s906).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s906 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h910 : (s910).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s910 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h915 : (s915).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s915 [s919,s921,s924,s926,s932,s936,s945] (by decide +kernel) (raw_local_cons h919 (raw_local_cons h921 (raw_local_cons h924 (raw_local_cons h926 (raw_local_cons h932 (raw_local_cons h936 (raw_local_cons h945 raw_local_nil)))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h956 : (s956).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s956 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h970 : (s970).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s970 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h979 : (s979).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s979 [s1014,s1016] (by decide +kernel) (raw_local_cons h1014 (raw_local_cons h1016 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1035 : (s1035).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1035 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1063 : (s1063).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1063 [s1075,s1078,s1083,s1093] (by decide +kernel) (raw_local_cons h1075 (raw_local_cons h1078 (raw_local_cons h1083 (raw_local_cons h1093 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1097 : (s1097).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1097 [s1101,s1103,s1105,s1108,s1114,s1120,s1128,s1145,s1149] (by decide +kernel) (raw_local_cons h1101 (raw_local_cons h1103 (raw_local_cons h1105 (raw_local_cons h1108 (raw_local_cons h1114 (raw_local_cons h1120 (raw_local_cons h1128 (raw_local_cons h1145 (raw_local_cons h1149 raw_local_nil)))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1181 : (s1181).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1181 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1183 : (s1183).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1183 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1184 : (s1184).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1184 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1185 : (s1185).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1185 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1194 : (s1194).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1194 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1196 : (s1196).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1196 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1198 : (s1198).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1198 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1206 : (s1206).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1206 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1217 : (s1217).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1217 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1220 : (s1220).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1220 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1232 : (s1232).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1232 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1235 : (s1235).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1235 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1237 : (s1237).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1237 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1240 : (s1240).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1240 [s1244] (by decide +kernel) (raw_local_cons h1244 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1247 : (s1247).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1247 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1254 : (s1254).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1254 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1258 : (s1258).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1258 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1271 : (s1271).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1271 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1282 : (s1282).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1282 [s1296,s1297,s1300,s1302] (by decide +kernel) (raw_local_cons h1296 (raw_local_cons h1297 (raw_local_cons h1300 (raw_local_cons h1302 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1310 : (s1310).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1310 [s1314,s1317] (by decide +kernel) (raw_local_cons h1314 (raw_local_cons h1317 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1322 : (s1322).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1322 [s1328,s1330,s1334,s1344,s1350,s1354,s1365,s1385,s1386,s1387,s1389,s1391,s1394,s1397,s1402,s1407,s1410,s1415,s1426,s1433,s1447,s1501,s1502,s1503,s1505,s1508,s1510] (by decide +kernel) (raw_local_cons h1328 (raw_local_cons h1330 (raw_local_cons h1334 (raw_local_cons h1344 (raw_local_cons h1350 (raw_local_cons h1354 (raw_local_cons h1365 (raw_local_cons h1385 (raw_local_cons h1386 (raw_local_cons h1387 (raw_local_cons h1389 (raw_local_cons h1391 (raw_local_cons h1394 (raw_local_cons h1397 (raw_local_cons h1402 (raw_local_cons h1407 (raw_local_cons h1410 (raw_local_cons h1415 (raw_local_cons h1426 (raw_local_cons h1433 (raw_local_cons h1447 (raw_local_cons h1501 (raw_local_cons h1502 (raw_local_cons h1503 (raw_local_cons h1505 (raw_local_cons h1508 (raw_local_cons h1510 raw_local_nil)))))))))))))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1544 : (s1544).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1544 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1546 : (s1546).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1546 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1547 : (s1547).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1547 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1549 : (s1549).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1549 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1552 : (s1552).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1552 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1553 : (s1553).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1553 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1555 : (s1555).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1555 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1556 : (s1556).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1556 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1560 : (s1560).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1560 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1562 : (s1562).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1562 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1568 : (s1568).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1568 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1569 : (s1569).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1569 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1575 : (s1575).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1575 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1723 : (s1723).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1723 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1724 : (s1724).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1724 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1727 : (s1727).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1727 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1728 : (s1728).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1728 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1730 : (s1730).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1730 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1731 : (s1731).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1731 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1732 : (s1732).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1732 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1735 : (s1735).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1735 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1745 : (s1745).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1745 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1747 : (s1747).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1747 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1748 : (s1748).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1748 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1752 : (s1752).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1752 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1753 : (s1753).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1753 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1758 : (s1758).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1758 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1761 : (s1761).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1761 [s1769,s1771] (by decide +kernel) (raw_local_cons h1769 (raw_local_cons h1771 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1855 : (s1855).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1855 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1856 : (s1856).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1856 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1858 : (s1858).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1858 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1859 : (s1859).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1859 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1860 : (s1860).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1860 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1861 : (s1861).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1861 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1863 : (s1863).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1863 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1864 : (s1864).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1864 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1865 : (s1865).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1865 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1866 : (s1866).rejects banned target 13 19 :=
  RawNode.cover_stride banned target 4 9 19 s1866 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h62 : (s62).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s62 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h66 : (s66).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s66 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h68 : (s68).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s68 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h73 : (s73).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s73 [s77,s78,s80,s82,s83,s84,s85,s87,s88,s89,s90,s91,s92,s93,s96,s97,s103,s105,s107,s112,s117,s123,s157,s166,s167,s168,s182,s189,s190,s196,s198,s200,s207,s211,s213,s217,s222,s235,s245,s248,s253] (by decide +kernel) (raw_local_cons h77 (raw_local_cons h78 (raw_local_cons h80 (raw_local_cons h82 (raw_local_cons h83 (raw_local_cons h84 (raw_local_cons h85 (raw_local_cons h87 (raw_local_cons h88 (raw_local_cons h89 (raw_local_cons h90 (raw_local_cons h91 (raw_local_cons h92 (raw_local_cons h93 (raw_local_cons h96 (raw_local_cons h97 (raw_local_cons h103 (raw_local_cons h105 (raw_local_cons h107 (raw_local_cons h112 (raw_local_cons h117 (raw_local_cons h123 (raw_local_cons h157 (raw_local_cons h166 (raw_local_cons h167 (raw_local_cons h168 (raw_local_cons h182 (raw_local_cons h189 (raw_local_cons h190 (raw_local_cons h196 (raw_local_cons h198 (raw_local_cons h200 (raw_local_cons h207 (raw_local_cons h211 (raw_local_cons h213 (raw_local_cons h217 (raw_local_cons h222 (raw_local_cons h235 (raw_local_cons h245 (raw_local_cons h248 (raw_local_cons h253 raw_local_nil)))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h332 : (s332).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s332 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h381 : (s381).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s381 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h382 : (s382).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s382 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h384 : (s384).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s384 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h385 : (s385).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s385 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h401 : (s401).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s401 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h402 : (s402).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s402 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h405 : (s405).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s405 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h408 : (s408).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s408 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h416 : (s416).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s416 [s424] (by decide +kernel) (raw_local_cons h424 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h431 : (s431).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s431 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h432 : (s432).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s432 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h437 : (s437).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s437 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h442 : (s442).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s442 [s446,s451] (by decide +kernel) (raw_local_cons h446 (raw_local_cons h451 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h477 : (s477).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s477 [s481,s482,s483,s484,s486,s487,s490,s491,s492,s493,s496,s499,s500,s505,s510,s514,s536,s541,s550,s577,s578,s587,s589,s593,s609,s620,s655,s656,s657,s663,s669,s671,s673,s676,s686,s692,s694,s702,s709,s724,s748,s825,s830,s833,s848,s872,s876,s902,s906,s910,s915,s956,s970,s979,s1035,s1063,s1097] (by decide +kernel) (raw_local_cons h481 (raw_local_cons h482 (raw_local_cons h483 (raw_local_cons h484 (raw_local_cons h486 (raw_local_cons h487 (raw_local_cons h490 (raw_local_cons h491 (raw_local_cons h492 (raw_local_cons h493 (raw_local_cons h496 (raw_local_cons h499 (raw_local_cons h500 (raw_local_cons h505 (raw_local_cons h510 (raw_local_cons h514 (raw_local_cons h536 (raw_local_cons h541 (raw_local_cons h550 (raw_local_cons h577 (raw_local_cons h578 (raw_local_cons h587 (raw_local_cons h589 (raw_local_cons h593 (raw_local_cons h609 (raw_local_cons h620 (raw_local_cons h655 (raw_local_cons h656 (raw_local_cons h657 (raw_local_cons h663 (raw_local_cons h669 (raw_local_cons h671 (raw_local_cons h673 (raw_local_cons h676 (raw_local_cons h686 (raw_local_cons h692 (raw_local_cons h694 (raw_local_cons h702 (raw_local_cons h709 (raw_local_cons h724 (raw_local_cons h748 (raw_local_cons h825 (raw_local_cons h830 (raw_local_cons h833 (raw_local_cons h848 (raw_local_cons h872 (raw_local_cons h876 (raw_local_cons h902 (raw_local_cons h906 (raw_local_cons h910 (raw_local_cons h915 (raw_local_cons h956 (raw_local_cons h970 (raw_local_cons h979 (raw_local_cons h1035 (raw_local_cons h1063 (raw_local_cons h1097 raw_local_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1158 : (s1158).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1158 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1159 : (s1159).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1159 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1162 : (s1162).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1162 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1170 : (s1170).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1170 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1171 : (s1171).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1171 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1174 : (s1174).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1174 [s1181,s1183,s1184,s1185] (by decide +kernel) (raw_local_cons h1181 (raw_local_cons h1183 (raw_local_cons h1184 (raw_local_cons h1185 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1190 : (s1190).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1190 [s1194,s1196,s1198,s1206,s1217,s1220,s1232,s1235,s1237,s1240,s1247,s1254,s1258,s1271,s1282,s1310,s1322] (by decide +kernel) (raw_local_cons h1194 (raw_local_cons h1196 (raw_local_cons h1198 (raw_local_cons h1206 (raw_local_cons h1217 (raw_local_cons h1220 (raw_local_cons h1232 (raw_local_cons h1235 (raw_local_cons h1237 (raw_local_cons h1240 (raw_local_cons h1247 (raw_local_cons h1254 (raw_local_cons h1258 (raw_local_cons h1271 (raw_local_cons h1282 (raw_local_cons h1310 (raw_local_cons h1322 raw_local_nil)))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1514 : (s1514).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1514 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1516 : (s1516).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1516 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1518 : (s1518).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1518 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1520 : (s1520).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1520 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1521 : (s1521).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1521 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1523 : (s1523).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1523 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1526 : (s1526).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1526 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1537 : (s1537).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1537 [s1544,s1546,s1547,s1549,s1552,s1553,s1555,s1556,s1560,s1562,s1568,s1569,s1575] (by decide +kernel) (raw_local_cons h1544 (raw_local_cons h1546 (raw_local_cons h1547 (raw_local_cons h1549 (raw_local_cons h1552 (raw_local_cons h1553 (raw_local_cons h1555 (raw_local_cons h1556 (raw_local_cons h1560 (raw_local_cons h1562 (raw_local_cons h1568 (raw_local_cons h1569 (raw_local_cons h1575 raw_local_nil)))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1576 : (s1576).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1576 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1580 : (s1580).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1580 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1591 : (s1591).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1591 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1592 : (s1592).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1592 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1594 : (s1594).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1594 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1596 : (s1596).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1596 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1607 : (s1607).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1607 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1627 : (s1627).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1627 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1628 : (s1628).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1628 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1630 : (s1630).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1630 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1631 : (s1631).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1631 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1699 : (s1699).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1699 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1700 : (s1700).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1700 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1703 : (s1703).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1703 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1705 : (s1705).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1705 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1711 : (s1711).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1711 [s1723,s1724,s1727,s1728,s1730,s1731,s1732,s1735] (by decide +kernel) (raw_local_cons h1723 (raw_local_cons h1724 (raw_local_cons h1727 (raw_local_cons h1728 (raw_local_cons h1730 (raw_local_cons h1731 (raw_local_cons h1732 (raw_local_cons h1735 raw_local_nil))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1738 : (s1738).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1738 [s1745,s1747,s1748,s1752,s1753,s1758,s1761] (by decide +kernel) (raw_local_cons h1745 (raw_local_cons h1747 (raw_local_cons h1748 (raw_local_cons h1752 (raw_local_cons h1753 (raw_local_cons h1758 (raw_local_cons h1761 raw_local_nil)))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1774 : (s1774).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1774 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1788 : (s1788).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1788 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1791 : (s1791).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1791 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1793 : (s1793).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1793 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1794 : (s1794).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1794 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1797 : (s1797).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1797 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1801 : (s1801).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1801 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1807 : (s1807).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1807 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1816 : (s1816).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1816 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1817 : (s1817).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1817 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1818 : (s1818).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1818 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1820 : (s1820).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1820 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1821 : (s1821).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1821 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1822 : (s1822).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1822 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1823 : (s1823).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1823 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1838 : (s1838).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1838 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1840 : (s1840).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1840 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1845 : (s1845).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1845 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1848 : (s1848).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1848 [s1855,s1856,s1858,s1859,s1860,s1861,s1863,s1864,s1865,s1866] (by decide +kernel) (raw_local_cons h1855 (raw_local_cons h1856 (raw_local_cons h1858 (raw_local_cons h1859 (raw_local_cons h1860 (raw_local_cons h1861 (raw_local_cons h1863 (raw_local_cons h1864 (raw_local_cons h1865 (raw_local_cons h1866 raw_local_nil))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1894 : (s1894).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1894 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1895 : (s1895).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1895 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1898 : (s1898).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1898 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1900 : (s1900).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1900 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1903 : (s1903).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1903 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1908 : (s1908).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1908 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1917 : (s1917).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1917 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1926 : (s1926).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1926 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1931 : (s1931).rejects banned target 17 15 :=
  RawNode.cover_stride banned target 4 13 15 s1931 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h35 : (s35).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s35 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h36 : (s36).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s36 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h52 : (s52).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s52 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h55 : (s55).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s55 [s62,s66,s68,s73] (by decide +kernel) (raw_local_cons h62 (raw_local_cons h66 (raw_local_cons h68 (raw_local_cons h73 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h260 : (s260).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s260 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h321 : (s321).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s321 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h324 : (s324).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s324 [s332] (by decide +kernel) (raw_local_cons h332 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h361 : (s361).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s361 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h363 : (s363).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s363 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h374 : (s374).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s374 [s381,s382,s384,s385] (by decide +kernel) (raw_local_cons h381 (raw_local_cons h382 (raw_local_cons h384 (raw_local_cons h385 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h390 : (s390).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s390 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h393 : (s393).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s393 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h397 : (s397).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s397 [s401,s402,s405,s408,s416,s431,s432,s437,s442,s477,s1158,s1159,s1162,s1170,s1171,s1174,s1190,s1514,s1516,s1518,s1520,s1521,s1523,s1526,s1537,s1576,s1580] (by decide +kernel) (raw_local_cons h401 (raw_local_cons h402 (raw_local_cons h405 (raw_local_cons h408 (raw_local_cons h416 (raw_local_cons h431 (raw_local_cons h432 (raw_local_cons h437 (raw_local_cons h442 (raw_local_cons h477 (raw_local_cons h1158 (raw_local_cons h1159 (raw_local_cons h1162 (raw_local_cons h1170 (raw_local_cons h1171 (raw_local_cons h1174 (raw_local_cons h1190 (raw_local_cons h1514 (raw_local_cons h1516 (raw_local_cons h1518 (raw_local_cons h1520 (raw_local_cons h1521 (raw_local_cons h1523 (raw_local_cons h1526 (raw_local_cons h1537 (raw_local_cons h1576 (raw_local_cons h1580 raw_local_nil)))))))))))))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1584 : (s1584).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1584 [s1591,s1592,s1594,s1596,s1607] (by decide +kernel) (raw_local_cons h1591 (raw_local_cons h1592 (raw_local_cons h1594 (raw_local_cons h1596 (raw_local_cons h1607 raw_local_nil)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1609 : (s1609).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1609 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1613 : (s1613).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1613 [s1627,s1628,s1630,s1631] (by decide +kernel) (raw_local_cons h1627 (raw_local_cons h1628 (raw_local_cons h1630 (raw_local_cons h1631 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1656 : (s1656).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1656 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1677 : (s1677).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1677 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1678 : (s1678).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1678 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1680 : (s1680).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1680 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1684 : (s1684).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1684 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1685 : (s1685).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1685 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1688 : (s1688).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1688 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1690 : (s1690).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1690 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1694 : (s1694).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1694 [s1699,s1700,s1703,s1705,s1711,s1738,s1774] (by decide +kernel) (raw_local_cons h1699 (raw_local_cons h1700 (raw_local_cons h1703 (raw_local_cons h1705 (raw_local_cons h1711 (raw_local_cons h1738 (raw_local_cons h1774 raw_local_nil)))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1777 : (s1777).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1777 [s1788,s1791,s1793,s1794,s1797,s1801,s1807,s1816,s1817,s1818,s1820,s1821,s1822,s1823] (by decide +kernel) (raw_local_cons h1788 (raw_local_cons h1791 (raw_local_cons h1793 (raw_local_cons h1794 (raw_local_cons h1797 (raw_local_cons h1801 (raw_local_cons h1807 (raw_local_cons h1816 (raw_local_cons h1817 (raw_local_cons h1818 (raw_local_cons h1820 (raw_local_cons h1821 (raw_local_cons h1822 (raw_local_cons h1823 raw_local_nil))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1831 : (s1831).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1831 [s1838,s1840,s1845,s1848] (by decide +kernel) (raw_local_cons h1838 (raw_local_cons h1840 (raw_local_cons h1845 (raw_local_cons h1848 raw_local_nil))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1873 : (s1873).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1873 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1876 : (s1876).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1876 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1877 : (s1877).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1877 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1880 : (s1880).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1880 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1883 : (s1883).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1883 [s1894,s1895,s1898,s1900,s1903,s1908,s1917,s1926,s1931] (by decide +kernel) (raw_local_cons h1894 (raw_local_cons h1895 (raw_local_cons h1898 (raw_local_cons h1900 (raw_local_cons h1903 (raw_local_cons h1908 (raw_local_cons h1917 (raw_local_cons h1926 (raw_local_cons h1931 raw_local_nil)))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1934 : (s1934).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1934 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1935 : (s1935).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1935 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1937 : (s1937).rejects banned target 21 11 :=
  RawNode.cover_stride banned target 4 17 11 s1937 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h4 : (s4).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s4 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h5 : (s5).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s5 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h6 : (s6).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s6 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h19 : (s19).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s19 [s35,s36,s52,s55,s260] (by decide +kernel) (raw_local_cons h35 (raw_local_cons h36 (raw_local_cons h52 (raw_local_cons h55 (raw_local_cons h260 raw_local_nil)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h265 : (s265).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s265 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h269 : (s269).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s269 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h273 : (s273).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s273 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h274 : (s274).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s274 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h278 : (s278).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s278 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h289 : (s289).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s289 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h290 : (s290).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s290 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h292 : (s292).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s292 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h293 : (s293).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s293 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h294 : (s294).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s294 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h299 : (s299).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s299 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h300 : (s300).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s300 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h310 : (s310).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s310 [s321,s324] (by decide +kernel) (raw_local_cons h321 (raw_local_cons h324 raw_local_nil))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h341 : (s341).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s341 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h345 : (s345).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s345 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h346 : (s346).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s346 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h348 : (s348).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s348 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h352 : (s352).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s352 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h357 : (s357).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s357 [s361,s363,s374,s390,s393,s397,s1584,s1609,s1613] (by decide +kernel) (raw_local_cons h361 (raw_local_cons h363 (raw_local_cons h374 (raw_local_cons h390 (raw_local_cons h393 (raw_local_cons h397 (raw_local_cons h1584 (raw_local_cons h1609 (raw_local_cons h1613 raw_local_nil)))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1637 : (s1637).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s1637 [] (by decide +kernel) raw_local_nil
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1650 : (s1650).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s1650 [s1656] (by decide +kernel) (raw_local_cons h1656 raw_local_nil)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h1659 : (s1659).rejects banned target 25 7 :=
  RawNode.cover_stride banned target 4 21 7 s1659 [s1677,s1678,s1680,s1684,s1685,s1688,s1690,s1694,s1777,s1831,s1873,s1876,s1877,s1880,s1883,s1934,s1935,s1937] (by decide +kernel) (raw_local_cons h1677 (raw_local_cons h1678 (raw_local_cons h1680 (raw_local_cons h1684 (raw_local_cons h1685 (raw_local_cons h1688 (raw_local_cons h1690 (raw_local_cons h1694 (raw_local_cons h1777 (raw_local_cons h1831 (raw_local_cons h1873 (raw_local_cons h1876 (raw_local_cons h1877 (raw_local_cons h1880 (raw_local_cons h1883 (raw_local_cons h1934 (raw_local_cons h1935 (raw_local_cons h1937 raw_local_nil))))))))))))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem h0 : (s0).rejects banned target 29 3 :=
  RawNode.cover_stride banned target 4 25 3 s0 [s4,s5,s6,s19,s265,s269,s273,s274,s278,s289,s290,s292,s293,s294,s299,s300,s310,s341,s345,s346,s348,s352,s357,s1637,s1650,s1659] (by decide +kernel) (raw_local_cons h4 (raw_local_cons h5 (raw_local_cons h6 (raw_local_cons h19 (raw_local_cons h265 (raw_local_cons h269 (raw_local_cons h273 (raw_local_cons h274 (raw_local_cons h278 (raw_local_cons h289 (raw_local_cons h290 (raw_local_cons h292 (raw_local_cons h293 (raw_local_cons h294 (raw_local_cons h299 (raw_local_cons h300 (raw_local_cons h310 (raw_local_cons h341 (raw_local_cons h345 (raw_local_cons h346 (raw_local_cons h348 (raw_local_cons h352 (raw_local_cons h357 (raw_local_cons h1637 (raw_local_cons h1650 (raw_local_cons h1659 raw_local_nil))))))))))))))))))))))))))
theorem closed : replayListAvoid trialPass [23,31,47] (window 81 64) 29 3 [5] 3 6 5 = false := h0
end Complement


theorem engine : EngineTarget :=
  ElevenFixedLevel.fixed20_of_list_replays
    Two.closed Ban23.closed Ban31.closed Ban47.closed Complement.closed

end E1052D4R58

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R2.H2 := by
  obtain ⟨A, hA⟩ := E1052D4R58.engine
  exact ⟨A, fun n h1 h2 h3 h4 _ _ _ => hA n h1 h2 h3 h4⟩
