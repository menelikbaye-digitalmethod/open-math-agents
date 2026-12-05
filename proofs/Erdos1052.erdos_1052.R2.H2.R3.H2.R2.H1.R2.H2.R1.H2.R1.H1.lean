import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Every member of the kernel-rooted forest divides its odd product.
We reuse the dyadic argument of futurum-dev x2 for PR 80398. The odd-balance, modular, and proper-target lemmas are from Rexarrior in PR 77497. -/

namespace X2KernelForest

open Finset
open scoped Classical

theorem budget (S K : Finset ℕ) (a c uc : ℕ) (sub : K ⊆ S)
    (pos : ∀ p ∈ S, 0 < p) (hu : 0 < uc)
    (dvdodd : (∏ x ∈ K, x) ∣ ordCompl[2] uc * ∏ x ∈ K, ordCompl[2] (1+x))
    (hbal : (2^a+1)*uc*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    2^(uc.factorization 2 + ∑ x ∈ K, (1+x).factorization 2) < 2*c := by
  let v := uc.factorization 2 + ∑ x ∈ K, (1+x).factorization 2
  have hodd : 0 < ordCompl[2] uc * ∏ x ∈ K, ordCompl[2] (1+x) :=
    Nat.mul_pos (Nat.ordCompl_pos _ hu.ne') (Finset.prod_pos fun x _ =>
      Nat.ordCompl_pos _ (by omega))
  have split : 2^v * (ordCompl[2] uc * ∏ x ∈ K, ordCompl[2] (1+x)) =
      uc * ∏ x ∈ K, (1+x) := by
    dsimp only [v]
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
    calc
      _ = (2 ^ uc.factorization 2 * ordCompl[2] uc) *
          ((∏ x ∈ K, 2 ^ (1+x).factorization 2) * ∏ x ∈ K, ordCompl[2] (1+x)) := by ring
      _ = _ := by
        rw [Nat.ordProj_mul_ordCompl_eq_self, ← Finset.prod_mul_distrib]
        simp only [Nat.ordProj_mul_ordCompl_eq_self]
  have hk : 2^v*(∏ x ∈ K,x) ≤ uc*∏ x ∈ K,(1+x) := by
    rw [← split]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hodd dvdodd)
  have extle : (∏ x ∈ S \ K,x) ≤ ∏ x ∈ S \ K,(1+x) :=
    Finset.prod_le_prod' fun _ _ => by omega
  have hS : 2^v*(∏ x ∈ S,x) ≤ uc*(∏ x ∈ S,(1+x)) := by
    have hh := Nat.mul_le_mul extle hk
    rw [← Finset.prod_sdiff (f:=fun x : ℕ => x) sub,
        ← Finset.prod_sdiff (f:=fun x : ℕ => 1+x) sub]
    calc
      _ = (∏ x ∈ S \ K,x) * (2^v * ∏ x ∈ K,x) := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hsp : 0 < ∏ x ∈ S, x := Finset.prod_pos pos
  have hsu : 0 < uc * ∏ x ∈ S, (1+x) :=
    Nat.mul_pos hu (Finset.prod_pos (fun x _ => by omega))
  have strict : uc*(∏ x ∈ S,(1+x)) < (2*c)*(∏ x ∈ S,x) := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2^a) hn
    nlinarith [hbal]
  exact Nat.lt_of_mul_lt_mul_right (hS.trans_lt strict)

end X2KernelForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1

private abbrev signature (q : ℕ) : Prop :=
  q % 3 = 1 ∧ q % 5 = 3 ∧ q % 8 = 7

private theorem unary_signature {q y : ℕ} (hy : y.Prime) (h : signature q)
    (hqy : q < y) (hd : ordCompl[2] (1+y) = q) : signature y := by
  obtain ⟨h3,h5,h8⟩ := h
  let v := (1+y).factorization 2
  have eq : 2^v * q = 1+y := by
    rw [← hd]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have n3 : ¬ 3 ∣ y := fun hdv => (by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hy).mp hdv
    omega)
  have n5 : ¬ 5 ∣ y := fun hdv => (by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hy).mp hdv
    omega)
  have e3 := congrArg (fun x : ℕ => x % 3) eq
  change 2^v * q % 3 = (1+y)%3 at e3
  rw [Nat.mul_mod, h3, mul_one, Nat.mod_mod, two_pow_mod_three] at e3
  have hv : v%2 ≠ 0 := by intro he; simp [he] at e3; omega
  rw [if_neg hv] at e3
  have e5 := congrArg (fun x : ℕ => x % 5) eq
  change 2^v*q%5 = (1+y)%5 at e5
  rw [Nat.mul_mod, h5] at e5
  have h1 : v%4 ≠ 1 := by
    intro hv1
    rw [(two_pow_mod_five v).1 hv1] at e5
    omega
  have hv3 : v%4 = 3 := by omega
  rw [(two_pow_mod_five v).2 hv3] at e5
  have dv : (8:ℕ) ∣ 1+y := by
    rw [← eq]
    exact ((pow_dvd_pow 2 (by omega : 3 ≤ v)) : (2:ℕ)^3 ∣ 2^v).mul_right _
  exact ⟨by omega,by omega,by omega⟩

private theorem exponent_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; have := Nat.two_pow_pos n; omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro c a S hc ha
  dsimp only
  intro hp hbal
  let uc := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let d := fun x : ℕ => ordCompl[2] (1+x)
  let edge := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ d y
  let K := S.filter (fun x => ∃ t ∈ S, t ∣ ordCompl[2] uc ∧ Relation.ReflTransGen edge x t)
  have sub : K ⊆ S := Finset.filter_subset _ _
  have budget : 2^(uc.factorization 2 + ∑ x ∈ K, (1+x).factorization 2) < 2*c := by
    apply X2KernelForest.budget S K a c uc sub (fun p hp' => (hp p hp').1.pos)
      (Finset.prod_pos (fun p _ => by positivity))
    · refine Finset.prod_primes_dvd _ (fun x hx => (hp x (sub hx)).1.prime) ?_
      intro x hx
      obtain ⟨t,ht,hd,hr⟩ := (Finset.mem_filter.mp hx).2
      rcases hr.cases_head with rfl | ⟨y, hxy, hyt⟩
      · exact hd.mul_right _
      · have hy : y ∈ K := mem_filter.mpr ⟨hxy.2.1,t,ht,hd,hyt⟩
        exact (hxy.2.2.2.trans (Finset.dvd_prod_of_mem (fun z : ℕ => ordCompl[2] (1+z)) hy)).mul_left _
    · rw [sigma_power_two_times (by omega : 0<a) hc] at hbal
      exact hbal
  refine ⟨budget, ?_⟩
  let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
  let T := E.filter (fun q => q%3=1 ∧ q%5=3 ∧ ¬ (d q%5=3 ∧ d q%8=7))
  let G := S.filter (fun q => signature q ∧ q ∉ K)
  let U := G.filter (fun q => d q ∈ G)
  let P := S.filter (fun x => ∃ y ∈ S, x ∣ d y ∧ d y ≠ x)
  have hPbound := proper_targets_bound (P:=P) hc.pos.ne' (fun p hp' => (hp p hp').1)
    (fun p hp' hd => (hp p hp').2 (hd.mul_left _)) (odd_demands_divide hbal)
    (fun x hx => mem_filter.mp hx)
  have cover : G ⊆ U.image d ∪ P := by
    intro x hx
    obtain ⟨hxS, sigx, hxK⟩ := mem_filter.mp hx
    have xp := (hp x hxS).1
    have hdx := (Finset.dvd_prod_of_mem (fun q : ℕ => q) hxS).mul_left c
    rw [← exact_odd_balance hc ha hp hbal] at hdx
    have hkernel : ¬ x ∣ ordCompl[2] uc := fun hxu =>
      hxK (mem_filter.mpr ⟨hxS,x,hxS,hxu,Relation.ReflTransGen.refl⟩)
    have hshift : x ∣ ∏ y ∈ S, d y :=
      (xp.dvd_mul.mp hdx).resolve_left (fun hxmul =>
        (xp.dvd_mul.mp hxmul).elim (seed_avoid_mod_eight_seven xp sigx.2.2) hkernel)
    obtain ⟨y,hy,hxy⟩ := (Prime.dvd_finsetProd_iff xp.prime _).mp hshift
    by_cases hdy : d y = x
    · have hlt := lt_of_dvd_ordCompl ha hp hxS hy hxy
      have hyK : y ∉ K := by
        intro hyK
        obtain ⟨z,hz,hdz,hyz⟩ := (mem_filter.mp hyK).2
        exact hxK (mem_filter.mpr ⟨hxS,z,hz,hdz,
          Relation.ReflTransGen.head (show edge x y from ⟨hxS,hy,hlt,hxy⟩) hyz⟩)
      have hg : y ∈ G := mem_filter.mpr ⟨hy,unary_signature (hp y hy).1 sigx hlt hdy,hyK⟩
      exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hg,hdy ▸ hx⟩,hdy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxS,y,hy,hxy,hdy⟩)
  have hGU : G.card ≤ U.card + P.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le (f:=d) (s:=U)) _))
  have hNU := card_sdiff_add_card_eq_card (show U ⊆ G from filter_subset _ _)
  have hOutside : T \ K ⊆ G \ U := by
    intro q hq
    obtain ⟨hqT,hqK⟩ := mem_sdiff.mp hq
    obtain ⟨hqE,q3,q5,no⟩ := mem_filter.mp hqT
    obtain ⟨hqS,_,high⟩ := mem_filter.mp hqE
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hqS,⟨q3,q5,by omega⟩,hqK⟩,?_⟩
    intro hU
    have hh : d q ∈ G := (mem_filter.mp hU).2
    have hs : signature (d q) := (mem_filter.mp hh).2.1
    exact no ⟨hs.2.1,hs.2.2⟩
  have htout := card_le_card hOutside
  have hthin : (T ∩ K).card * 5 ≤ ∑ x ∈ K, (1+x).factorization 2 := by
    calc
      _ = ∑ _ ∈ T ∩ K, 5 := by simp
      _ ≤ ∑ x ∈ T ∩ K, (1+x).factorization 2 := by
        apply sum_le_sum
        intro x hx
        have hxE : x ∈ E := (mem_filter.mp (mem_inter.mp hx).1).1
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+x ≠ 0)).mp
          (show 32 ∣ 1+x from (mem_filter.mp hxE).2.2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
  have ex := exponent_le_two_pow (uc.factorization 2 + ∑ x ∈ K, (1+x).factorization 2)
  have splitT := card_sdiff_add_card_inter T K
  change T.card ≤ _
  omega
