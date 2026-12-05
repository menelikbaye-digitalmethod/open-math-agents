import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Bound the binary exponent in the four-repeated-prime F6 branch after a finite sieve.
H1 isolates the sieve for all prime factors of the binary component. The product bounds
then leave just one small repeated prime whenever a second repeated prime divides the
binary component. Both exponent bounds retain the unitary-perfect hypotheses.
The parent reduction supplies the exclusions at indices 13 and 23 and the range of
the repeated primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1
open Finset

private theorem upper {t p cutoff pmin : ℕ} (lp : pmin≤p) (hp : 0<pmin) (ht : 0<cutoff)
    (bound : (1+5/(cutoff:ℚ))*((1+5/(pmin:ℚ))*((1+5/(67280421310721:ℚ))*(1+5/(137089:ℚ))))≤2501/2500)
    (mass : 2501/2500 < (1+5/(t:ℚ))*((1+5/(p:ℚ))*((1+5/(67280421310721:ℚ))*(1+5/(137089:ℚ))))) :
    t<cutoff := by
  by_contra! high
  apply (not_le_of_gt mass)
  apply le_trans _ bound
  gcongr

private theorem lower {t p : ℕ} (dt : 128≤t) (dp : 46337≤p)
    (mass : (((t:ℚ)+1)/(t-6)) * (((p:ℚ)+1)/(p-6) *
      ((((67280421310721:ℚ)+1)/(67280421310721-6))*(((137089:ℚ)+1)/(137089-6)))) ≤ 2101/2097) : 3777≤t := by
  by_contra! h
  have ht : (6:ℚ)<t := by exact_mod_cast (by omega : 6<t)
  have hp : (6:ℚ)<p := by exact_mod_cast (by omega : 6<p)
  have wt : (3777:ℚ)/3770 ≤ ((t:ℚ)+1)/(t-6) := by
    apply (le_div_iff₀ (by linarith : 0<(t:ℚ)-6)).2
    have bound : (t:ℚ) ≤ 3776 := by exact_mod_cast (by omega : t≤3776)
    linarith
  have wp : 1≤((p:ℚ)+1)/(p-6) := by
    apply (le_div_iff₀ (by linarith : 0<(p:ℚ)-6)).2
    linarith
  have low : (3777:ℚ)/3770 * (1 * ((((67280421310721:ℚ)+1)/(67280421310721-6))*(((137089:ℚ)+1)/(137089-6)))) ≤
      (((t:ℚ)+1)/(t-6)) * (((p:ℚ)+1)/(p-6) * ((((67280421310721:ℚ)+1)/(67280421310721-6))*(((137089:ℚ)+1)/(137089-6)))) := by
    exact mul_le_mul wt (mul_le_mul_of_nonneg_right wp (by norm_num)) (by norm_num)
      (div_nonneg (by positivity) (by linarith))
  exact (by norm_num : ¬(3777:ℚ)/3770 * (1 * ((((67280421310721:ℚ)+1)/(67280421310721-6))*(((137089:ℚ)+1)/(137089-6)))) ≤ 2101/2097)
    (low.trans mass)

/-- With a second direct prime p (of either residue class modulo 3), all other
repeated odd primes belong to a fixed interval or are the two fixed Fermat-branch primes. -/
private theorem classify {a p : ℕ} {S : Finset ℕ} (floor : ∀p : ℕ,p.Prime → p∣2^a+1 → 46337≤p)
    (noMid : ¬137089∣2^a+1)
    (dom : ∀z∈S,z.Prime ∧ 128≤z) (four : S.card=4) (qm : 67280421310721∈S) (mm : 137089∈S)
    (pm : p∈S) (np : p≠67280421310721) (ps : p∣2^a+1)
    (thin : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-6)) ≤ 2101/2097)
    (thick : 2501/2500 < ∏z∈S,(1+5/(z:ℚ))) :
    ∃t, S={t,p,67280421310721,137089} ∧ 3777≤t ∧ t≤19563 ∧ (10^9≤p → t≤13754) ∧
       ∀r∈S, r∣2^a+1 → r=67280421310721 ∨ r=p := by
  have pbig := floor _ (dom p pm).1 ps
  have pM : p≠137089 := fun eq => noMid (by simpa only [eq] using ps)
  let U : Finset ℕ := {p,67280421310721,137089}
  have card : U.card=3 := by simp [U,card_insert_of_notMem,np,pM]
  obtain ⟨t,tm,tu⟩ := exists_mem_notMem_of_card_lt_card (show U.card<S.card by omega)
  have nt : t≠p ∧ t≠67280421310721 ∧ t≠137089 := by simpa [U] using tu
  have sub : insert t U ⊆ S := by simpa [U,insert_subset_iff] using And.intro tm ⟨pm,qm,mm⟩
  have eq : insert t U=S := eq_of_subset_of_card_le sub (by rw [card_insert_of_notMem tu,card,four])
  have support : S={t,p,67280421310721,137089} := eq.symm
  rw [support] at thin thick
  simp only [prod_insert (by simpa using nt : t∉({p,67280421310721,137089}:Finset ℕ)),
    prod_insert (by simp [np,pM] : p∉({67280421310721,137089}:Finset ℕ)),
    prod_insert (by decide : 67280421310721∉({137089}:Finset ℕ)),prod_singleton] at thin thick
  have lo := lower (dom t tm).2 pbig thin
  have hi := upper (pmin:=46337) (cutoff:=19564) pbig (by decide) (by decide) (by norm_num) thick
  refine ⟨t,support,lo,by omega,fun high=>?_,?_⟩
  · have up := upper (pmin:=10^9) (cutoff:=13755) high (by decide) (by decide) (by norm_num) thick
    omega
  · intro r hr rd
    rw [support] at hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with e|e|e|e
    · subst r
      have enough := floor _ (dom t tm).1 rd
      omega
    · exact Or.inr e
    · exact Or.inl e
    · exact False.elim (noMid (by simpa only [e] using rd))


/-- Finite order and factor certificates exclude 31 and give a lower bound for every
prime divisor of the binary component, including composite odd orders. -/
def H1 : Prop := ∀ n a : ℕ, a=padicValNat 2 n → Erdos1052.IsUnitaryPerfect n →
    ∀S : Finset ℕ, (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,128≤p) →
    5∣n → ¬11∣n → a%128=64 → 67280421310721∈S → 137089∈S →
    2501/2500 < ∏z∈S,(1+5/(z:ℚ)) → S.card=4 → ¬3∣a → ¬13∣a → ¬23∣a →
    ¬31∣a ∧ ¬137089∣2^a+1 ∧ ∀p : ℕ,p.Prime → p∣2^a+1 → 46337≤p

/-- Bound the exponent when the fixed Fermat factor is the only repeated prime
dividing the binary component. -/
def H2 : Prop := ∃A : ℕ, ∀ n a : ℕ, a=padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S,128≤z ∧ S.card+3≤z) → ∏z∈S,(((z:ℚ)+1)/(z-2-S.card))≤2101/2097 →
    3∣n → 5∣n → 7∣n → 19∣n →
    (∀N : Finset ℕ,S⊆N → (∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) →
       ∏z∈N,(((z:ℚ)+1)/(z-2-N.card))≤2101/2097 →
       (∃z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N,z%3=2 → Even (n.factorization z)) →
    31∣n → (∀q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223∣n → 991∣n → 1783∣n → 2501/2500 < ∏z∈S,(1+5/(z:ℚ)) →
    a%128=64 → ¬3∣a → 67280421310721∈S → 8∣n.factorization 67280421310721 →
    n.factorization 67280421310721%32≠16 → n.factorization 67280421310721%128≠64 →
    Odd (n.factorization 274177) → 137089∈S → 8∣n.factorization 137089 →
    n.factorization 137089%32≠16 → n.factorization 137089%256≠128 →
    (274177∉S → ∃p∈n.primeFactors,p≠2 ∧ p≠274177 ∧ p≠137089 ∧ 137089∣1+p^n.factorization p) →
    ¬13∣a → S.card=4 → ¬23∣a → ¬31∣a →
    (∀p : ℕ,p.Prime → p∣2^a+1 → 46337≤p) → (∀p∈S,p∣2^a+1 → p=67280421310721) → a≤A

/-- With a different specified prime, only that prime and the fixed Fermat factor can
divide the binary component. The remaining prime t ranges over a fixed interval. -/
def H3 : Prop := ∃A : ℕ, ∀ n a : ℕ, a=padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    ∀ S : Finset ℕ, (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S,128≤z ∧ S.card+3≤z) → ∏z∈S,(((z:ℚ)+1)/(z-2-S.card))≤2101/2097 →
    3∣n → 5∣n → 7∣n → 19∣n →
    (∀N : Finset ℕ,S⊆N → (∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) →
       ∏z∈N,(((z:ℚ)+1)/(z-2-N.card))≤2101/2097 →
       (∃z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N,z%3=2 → Even (n.factorization z)) →
    31∣n → (∀q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223∣n → 991∣n → 1783∣n → 2501/2500 < ∏z∈S,(1+5/(z:ℚ)) →
    a%128=64 → ¬3∣a → 67280421310721∈S → 8∣n.factorization 67280421310721 →
    n.factorization 67280421310721%32≠16 → n.factorization 67280421310721%128≠64 →
    Odd (n.factorization 274177) → 137089∈S → 8∣n.factorization 137089 →
    n.factorization 137089%32≠16 → n.factorization 137089%256≠128 →
    (274177∉S → ∃p∈n.primeFactors,p≠2 ∧ p≠274177 ∧ p≠137089 ∧ 137089∣1+p^n.factorization p) →
    ¬13∣a → S.card=4 → ¬23∣a → ¬31∣a →
    ∀r : ℕ, r≠67280421310721 → r∈S → r∣2^a+1 → 46337≤r →
    (∃t,S={t,r,67280421310721,137089} ∧ 3777≤t ∧ t≤19563 ∧ (10^9≤r → t≤13754) ∧
      ∀p∈S,p∣2^a+1 → p=67280421310721 ∨ p=r) → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro sieve fixed other r
  obtain ⟨A,hA⟩ := fixed
  obtain ⟨B,hB⟩ := other
  refine ⟨max A B,?_⟩
  intro n a eq hn sq S hS dom cap h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783
    hamin thick card rs seed ha no3 qm split two e8 e32 e128 odd mm m8 m32 m256 supp no13 four no23 g31
  have no11 : ¬11∣n := fun dv =>
    (by decide : ¬((11:ℕ)=2 ∨ 11=3 ∨ 11=5 ∨ 11=7 ∨ 11=19 ∨ 11=31 ∨ 11=223 ∨ 11=991 ∨ 11=1783))
       (hlo 11 (by decide) dv (by decide))
  obtain ⟨no31,noMid,floor⟩ := sieve n a eq hn S hS (fun p hp=>(dom p hp).1)
    h5 no11 ha qm mm thick four no3 no13 no23
  by_cases present : ∃p∈S,p∣2^a+1 ∧ p≠67280421310721
  · obtain ⟨p,pm,pd,np⟩ := present
    have cap' : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-6))≤2101/2097 := by
      simpa only [four,Nat.cast_ofNat,sub_sub,show (2:ℚ)+4=6 by norm_num] using cap
    have cl := classify floor noMid (fun p hp=>⟨((hS p).mp hp).1,(dom p hp).1⟩)
      four qm mm pm np pd cap' thick
    exact (hB n a eq hn sq S hS dom cap h3 h5 h7 h19 hN h31 hlo h223 h991 h1783 thick ha no3 qm e8 e32 e128 odd mm m8 m32 m256 supp no13 four no23 no31 p np pm pd (floor p ((hS p).mp pm).1 pd) cl).trans (le_max_right A B)
  · apply (hA n a eq hn sq S hS dom cap h3 h5 h7 h19 hN h31 hlo h223 h991 h1783 thick ha no3 qm e8 e32 e128 odd mm m8 m32 m256 supp no13 four no23 no31 floor ?_).trans (le_max_left A B)
    intro p pm pd
    by_contra np
    exact present ⟨p,pm,pd,np⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1
