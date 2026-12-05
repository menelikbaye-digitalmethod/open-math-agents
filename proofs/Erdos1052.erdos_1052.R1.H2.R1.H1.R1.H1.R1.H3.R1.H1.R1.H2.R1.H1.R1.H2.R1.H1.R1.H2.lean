import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Binary components at odd prime indices and their ternary charges.
Related squarefree-index and capacity estimates appear in the ElevenSpecial (PR 45127) and LeafArithmetic (PR 49716) reductions. The family here also admits factors nontrivial modulo three. -/
namespace GoodSeed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem prime_three_mod_four (n : ℕ) (hn : n%4=3) : ∃ p, p.Prime ∧ p∣n ∧ p%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have d : p∣n := Nat.minFac_dvd _
    by_cases h : p%4=3
    · exact ⟨p,pr,d,h⟩
    have odd : ¬ 2∣p := fun h => by have := h.trans d; omega
    obtain ⟨k,hk⟩ := d
    have km : k%4=3 := by
      have v := hn
      rw [hk,Nat.mul_mod,show p%4=1 by omega] at v
      simpa using v
    have lt : k<n := by
      have pp := pr.two_le
      have kp : 0<k := by omega
      rw [hk]
      nlinarith
    obtain ⟨z,hz,dz,mz⟩ := ih k lt km
    exact ⟨z,hz,dz.trans ⟨p,hk.trans (Nat.mul_comm ..)⟩,mz⟩

theorem seed_mod_eight {p t : ℕ} (ho : Odd p) (pr : t.Prime) (nt : t ≠ 2)
    (div : t ∣ 2^p+1) : t%8=1 ∨ t%8=3 := by
  let _ : Fact t.Prime := ⟨pr⟩
  obtain ⟨j,hj⟩ := ho
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at v
  apply (ZMod.exists_sq_eq_neg_two_iff nt).mp
  refine ⟨(2:ZMod t)^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=p+1 by omega,pow_succ]
  linear_combination -2*v

theorem ternary_child {t : ℕ} (pr : t.Prime) (mod : t%8=3) (bt : 3<t) :
    (t%3=2) ∨ ∃ s : ℕ, s.Prime ∧ s%3=2 ∧ s≠2 ∧ s ∣ t+1 := by
  by_cases m : t%3=2
  · exact Or.inl m
  have d3 : ¬3 ∣ t := fun d => (Nat.ne_of_lt bt) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)
  let b := (t+1)/4
  have eq : t+1=4*b := by dsimp [b]; omega
  have bm : b%3=2 := by omega
  obtain ⟨s,ps,d,sm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b bm
  have odd : s≠2 := by rintro rfl; dsimp [b] at d; omega
  exact Or.inr ⟨s,ps,sm,odd,d.trans (eq ▸ dvd_mul_left b 4)⟩

theorem pair_div {ι : Type} [DecidableEq ι] (I : Finset ι) (F : ι → ℕ)
    {i j : ι} (hi : i∈I) (hj : j∈I) (diff : i ≠ j) {p : ℕ} (di : p∣F i) (dj : p∣F j) :
    p^2 ∣ ∏ b ∈ I, F b := by
  have sub : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  have d := prod_dvd_prod_of_subset {i,j} I F sub
  rw [prod_pair diff] at d
  exact (pow_two p ▸ mul_dvd_mul di dj).trans d

theorem budget {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ s, s.Prime → s ≠ 2 → s^2 ∣ n → s=3)
    (odd : Odd (padicValNat 2 n)) (ι : Type) (I : Finset ι) (C : ι → ℕ)
    (res : ∀ i∈I, C i%4=3 ∨ C i%3≠1) (div : (∏ i∈I,C i) ∣ 2^(padicValNat 2 n)+1) :
    I.card ≤ n.factorization 3 := by
  classical
  let a := padicValNat 2 n
  let X := n.primeFactors
  let F (p : ℕ) := 1+p^n.factorization p
  have all : ∏ p∈X,F p=2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up
  have two : 2∈X := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  have bin : F 2=2^a+1 := by dsimp [F,a]; rw [Nat.factorization_def n Nat.prime_two,add_comm]
  have shift {p : ℕ} (hp : p∈X) : F p ∣ 2*n := all ▸ dvd_prod_of_mem F hp
  have noc {p : ℕ} (pr : p.Prime) (off : p ≠ 2) : p.Coprime 2 :=
    pr.coprime_iff_not_dvd.mpr fun d => off ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
  have nsq {p : ℕ} (pr : p.Prime) (off : p ≠ 2) (ne : p ≠ 3) : ¬p^2∣2*n :=
    fun d => ne (only3 p pr off (((noc pr off).pow_left 2).dvd_of_dvd_mul_left d))
  have member {s : ℕ} (ps : s.Prime) (off : s≠2) (ds : s∣2*n) : s∈X :=
    Nat.mem_primeFactors.mpr ⟨ps,(noc ps off).dvd_of_dvd_mul_left ds,up.2.ne'⟩
  have simple {p : ℕ} (hp : p∈X) (off : p ≠ 2) (ne : p ≠ 3) : F p=p+1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have lo := pp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hi : ¬2 ≤ n.factorization p := fun h => ne (only3 p pp off ((pp.pow_dvd_iff_le_factorization up.2.ne').mpr h))
    simp [F,show n.factorization p=1 by omega,add_comm]
  have unique {s c d : ℕ} (ps : s.Prime) (off : s≠2) (ne : s≠3) (hc : c∈X) (hd : d∈X)
      (dc : s∣F c) (dd : s∣F d) : c=d := by
    by_contra diff
    exact nsq ps off ne (all ▸ pair_div X F hc hd diff dc dd)
  have select (i : ι) (hi : i∈I) : ∃ t, t.Prime ∧ t∣C i ∧ (t=3 ∨ t%3=2 ∨ t%4=3) := by
    rcases res i hi with four | three
    · obtain ⟨t,pt,dt,rem⟩ := prime_three_mod_four (C i) four
      exact ⟨t,pt,dt,Or.inr (Or.inr rem)⟩
    by_cases z : C i%3=0
    · exact ⟨3,Nat.prime_three,Nat.dvd_of_mod_eq_zero z,Or.inl rfl⟩
    obtain ⟨t,pt,dt,rem⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (C i) (by omega)
    exact ⟨t,pt,dt,Or.inr (Or.inl rem)⟩
  choose! t pt dt rem using select
  have total : (∏ i∈I,t i) ∣ F 2 := bin ▸ (prod_dvd_prod_of_dvd t C dt).trans div
  have tb (i : ι) (hi : i∈I) : t i ∣ F 2 := (dvd_prod_of_mem t hi).trans total
  let B := I.filter fun i => t i=3
  let G := I \ B
  have gi {i : ι} (hi : i∈G) : i∈I := (mem_sdiff.mp hi).1
  have gt {i : ι} (hi : i∈G) : t i ≠ 3 := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨gi hi,h⟩)
  have gtwo {i : ι} (hi : i∈G) : t i ≠ 2 := by
    intro eq
    have hd := tb i (gi hi)
    rw [eq,bin] at hd
    have h : 2∣2^a := dvd_pow_self 2 odd.pos.ne'
    omega
  have tm {i : ι} (hi : i∈G) : t i∈X := member (pt i (gi hi)) (gtwo hi) ((tb i (gi hi)).trans (shift two))
  have tinj {i j : ι} (hi : i∈G) (hj : j∈G) (eq : t i=t j) : i=j := by
    by_contra diff
    exact nsq (pt i (gi hi)) (gtwo hi) (gt hi)
      ((pair_div I t (gi hi) (gi hj) diff (dvd_refl _) (dvd_of_eq eq)).trans (total.trans (shift two)))
  have witness (i : ι) (hi : i∈G) : ∃ s c : ℕ, s.Prime ∧ s%3=2 ∧ s≠2 ∧ c∈X ∧ s∣F c ∧
      ((s=t i ∧ c=2) ∨ c=t i) := by
    have p := pt i (gi hi)
    have u := tb i (gi hi)
    rw [bin] at u
    have m := seed_mod_eight odd p (gtwo hi) u
    by_cases direct : t i%3=2
    · exact ⟨t i,2,p,direct,gtwo hi,two,tb i (gi hi),Or.inl ⟨rfl,rfl⟩⟩
    have small := ((rem i (gi hi)).resolve_left (gt hi)).resolve_left direct
    have ge := p.two_le
    have ne := gt hi
    rcases ternary_child p (by omega) (by omega) with direct | ⟨s,ps,sm,off,ds⟩
    · exact ⟨t i,2,p,direct,gtwo hi,two,tb i (gi hi),Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨s,t i,ps,sm,off,tm hi,(simple (tm hi) (gtwo hi) ne).symm ▸ ds,Or.inr rfl⟩
  choose! s c ps sm off cm sc via using witness
  have inj : Set.InjOn s G := by
    intro i hi j hj eq
    have ss := sm i hi
    have same := unique (ps i hi) (off i hi) (by omega) (cm i hi) (cm j hj) (sc i hi) (eq ▸ sc j hj)
    apply tinj hi hj
    rcases via i hi with ⟨ei,ci⟩ | ci <;> rcases via j hj with ⟨ej,cj⟩ | cj
    · exact ei.symm.trans (eq.trans ej)
    · exact False.elim ((gtwo hj) (cj.symm.trans (same.symm.trans ci)))
    · exact False.elim ((gtwo hi) (ci.symm.trans (same.trans cj)))
    · exact ci.symm.trans (same.trans cj)
  let Z := G.image s
  have src {z : ℕ} (hz : z∈Z) : z∈X ∧ z ≠ 2 ∧ 3 ∣ F z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h := sm i hi
    have inX := member (ps i hi) (off i hi) ((sc i hi).trans (shift (cm i hi)))
    exact ⟨inX,off i hi,(simple inX (off i hi) (by omega)).symm ▸ (by omega : 3∣s i+1)⟩
  have bval : 3^B.card ∣ F 2 := by
    have same : (∏ i∈B,t i)=3^B.card := by
      rw [←prod_const]
      exact prod_congr rfl fun i hi => (mem_filter.mp hi).2
    rw [←same]
    exact (prod_dvd_prod_of_subset B I t (filter_subset _ _)).trans total
  have zval : 3^Z.card ∣ ∏ z∈Z,F z := by
    rw [←prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun z hz => (src hz).2.2
  have zn : 2∉Z := fun h => (src h).2.1 rfl
  have sub : insert 2 Z ⊆ X := insert_subset two (fun _ h => (src h).1)
  have sum : B.card+Z.card=I.card := by
    rw [show Z.card=G.card from card_image_of_injOn inj,add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have done : 3^I.card ∣ 2*n := by
    rw [←sum,pow_add,←all]
    apply (mul_dvd_mul bval zval).trans
    rw [←prod_insert zn]
    exact prod_dvd_prod_of_subset _ _ _ sub
  exact (Nat.prime_three.pow_dvd_iff_le_factorization up.2.ne').mp
    (((noc Nat.prime_three (by decide)).pow_left I.card).dvd_of_dvd_mul_left done)

theorem list_budget {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ s, s.Prime → s ≠ 2 → s^2 ∣ n → s=3) (odd : Odd (padicValNat 2 n))
    (L : List ℕ) (res : ∀ x∈L, x%4=3 ∨ x%3≠1) (div : L.prod ∣ 2^(padicValNat 2 n)+1) :
    L.length ≤ n.factorization 3 := by
  have len := budget up only3 odd (Fin L.length) univ L.get
    (fun i _ => res _ (List.get_mem ..)) (by simpa only [←Fin.prod_ofFn,List.ofFn_get] using div)
  simpa using len
end GoodSeed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := fun n up only3 odd L res div =>
  GoodSeed.list_budget up only3 odd L res div
