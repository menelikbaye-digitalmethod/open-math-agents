import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Cyclotomic factors at minus two indexed by subsets of the prime support. -/
namespace CycloPackets
open Finset Polynomial

noncomputable def packet (S : Finset ℕ) := (eval (-2 : ℤ) (cyclotomic (S.prod id) ℤ)).natAbs

theorem subset_divisors (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) :
    S.powerset.image (fun T => T.prod id) = (S.prod id).divisors := by
  classical
  have nz : S.prod id ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero
  have sq : Squarefree (S.prod id) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr diff)
    · exact fun p hp => (pr p hp).squarefree
  ext d
  constructor
  · rintro hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset T S id (mem_powerset.mp hT),nz⟩
  · intro hd
    have div := (Nat.mem_divisors.mp hd).1
    have sub := Nat.primeFactors_mono div nz
    change d.primeFactors ⊆ (∏ p ∈ S, p).primeFactors at sub
    rw [Nat.primeFactors_prod pr] at sub
    exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr sub,Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd div)⟩

theorem packet_product (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) (od : Odd (S.prod id)) :
    ∏ T ∈ S.powerset, packet T = 2^(S.prod id)+1 := by
  classical
  let f (d : ℕ) := (eval (-2:ℤ) (cyclotomic d ℤ)).natAbs
  have inj : Set.InjOn (fun T : Finset ℕ => T.prod id) S.powerset := by
    intro T hT U hU eq
    have e := congrArg Nat.primeFactors eq
    change (∏ p ∈ T, p).primeFactors=(∏ p ∈ U,p).primeFactors at e
    simpa only [Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hT) h)),
      Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hU) h))] using e
  have nz : 0 < S.prod id := prod_pos fun p hp => (pr p hp).pos
  have h := congrArg (evalRingHom (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one nz ℤ)
  simp only [map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h
  rw [od.neg_pow] at h
  have n := congrArg Int.natAbsHom h
  rw [map_prod] at n
  have val : ((-(2:ℤ)^(S.prod id)-1).natAbs) = 2^(S.prod id)+1 := by
    rw [show -(2:ℤ)^(S.prod id)-1= -((2^(S.prod id)+1:ℕ):ℤ) by push_cast; ring]
    exact Int.natAbs_neg _ |>.trans (Int.natAbs_natCast _)
  change (∏ i ∈ (S.prod id).divisors, f i) = _ at n
  calc ∏ T ∈ S.powerset, packet T = ∏ i ∈ S.powerset.image (fun T => T.prod id), f i := (prod_image (f:=f) inj).symm
       _ = _ := by rw [subset_divisors S pr]; exact n.trans val

theorem residue (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ Odd p) :
    packet S % 4=3 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S
      norm_num [packet,cyclotomic_one]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
    have odd : Odd (S.prod id) := by
      apply Nat.odd_iff.mpr
      exact Nat.ModEq.prod_one (n:=2) (f:=id) (fun q hq => Nat.odd_iff.mp (pr q hq).2)
    have big : 2 ≤ S.prod id := (pr p hp).1.two_le.trans (Nat.le_of_dvd odd.pos (dvd_prod_of_mem id hp))
    let A := S.powerset.erase S
    have proper : A.card+1=2^S.card := by
      dsimp [A]; rw [card_erase_add_one (mem_powerset.mpr (by rfl)),card_powerset]
    have poweven : 2 ∣ 2^S.card := dvd_pow_self 2 (card_pos.mpr ⟨p,hp⟩).ne'
    have oa : Odd A.card := Nat.odd_iff.mpr (by omega)
    have modprod := Nat.ModEq.prod (n:=4) (f:=packet) (g:=fun _ => 3) (s:=A) (by
      intro T hT
      obtain ⟨diff,sub⟩ := mem_erase.mp hT
      have hsub := mem_powerset.mp sub
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,diff⟩) (fun q hq => pr q (hsub hq)))
    have eqpow : (3:ℕ)^A.card ≡ 3 [MOD 4] := by
      obtain ⟨v,hv⟩ := oa
      rw [hv,pow_succ,pow_mul]
      exact (show (3^2:ℕ) ≡ 1 [MOD 4] by decide).pow v |>.mul_right 3 |>.trans (by simp [Nat.ModEq])
    simp only [prod_const] at modprod
    have other : (∏ T ∈ A, packet T)%4=3 := modprod.trans eqpow
    have eq := packet_product S (fun q hq => (pr q hq).1) odd
    rw [←mul_prod_erase S.powerset packet (mem_powerset.mpr (by rfl))] at eq
    change packet S*(∏ T ∈ A, packet T)=_ at eq
    have even : 4∣2^S.prod id := pow_dvd_pow 2 big
    have m := congrArg (fun x : ℕ => x%4) eq
    change (packet S*(∏ T ∈ A, packet T))%4=(2^S.prod id+1)%4 at m
    rw [Nat.mul_mod,other] at m
    omega

theorem lift_packet_list (L : List ℕ) (b : ℕ) (bo : Odd b) (lo : Odd L.prod)
    (A : List ℕ) (good : ∀ x∈A, x%4=3 ∨ x%3≠1) (ad : A.prod∣2^b+1) :
    ∃ K : List ℕ, K.length=A.length+(L.filter (fun p => p%3≠1)).length ∧
      (∀ x∈K, x%4=3 ∨ x%3≠1) ∧ K.prod ∣ 2^(b*L.prod)+1 := by
  induction L with
  | nil => exact ⟨A,by simp,good,by simpa using ad⟩
  | cons p L ih =>
    have both := Nat.odd_mul.mp (show Odd (p*L.prod) from lo)
    obtain ⟨K,len,gr,dv⟩ := ih both.2
    let x := 2^(b*L.prod)
    have ds : x+1 ∣ x^p+1 := by simpa using both.1.nat_add_dvd_pow_add_pow x 1
    have eq : 2^(b*(p::L).prod)+1=x^p+1 := by
      simp only [List.prod_cons,x,←pow_mul]; ring_nf
    rw [eq]
    by_cases un : p%3=1
    · exact ⟨K,by simp [un,len],gr,dv.trans ds⟩
    let z := (x^p+1)/(x+1)
    have d3 : 3 ∣ x+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one
      (Nat.odd_iff.mp (bo.mul both.2))
    have rz := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.quotient_residue both.1 d3
    change z%3=p%3 at rz
    refine ⟨z::K,by simp [un,len]; omega,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|inK
      · exact Or.inr (by omega)
      · exact gr w inK
    · have id : (x+1)*z=x^p+1 := Nat.mul_div_cancel' ds
      rw [List.prod_cons,←id,Nat.mul_comm (x+1)]
      exact mul_dvd_mul (dvd_refl z) dv

theorem mixed_family (a : ℕ) (odd : Odd a) : ∃ L : List ℕ,
    L.length = 2^a.primeFactors.card +
      ((a / a.primeFactors.prod id).primeFactorsList.filter (fun p => p%3≠1)).length ∧
    (∀ x∈L, x%4=3 ∨ x%3≠1) ∧ L.prod ∣ 2^a+1 := by
  classical
  let b := a.primeFactors.prod id
  let u := a/b
  have eq : b*u=a := Nat.mul_div_cancel' a.prod_primeFactors_dvd
  have both := Nat.odd_mul.mp (eq.symm ▸ odd)
  let T := a.primeFactors.powerset
  let A := T.toList.map packet
  have good : ∀ x∈A, x%4=3 ∨ x%3≠1 := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hx
    have sub : S⊆a.primeFactors := mem_powerset.mp (Finset.mem_toList.mp hS)
    exact Or.inl (residue S (fun p hp => ⟨Nat.prime_of_mem_primeFactors (sub hp),
      odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hp))⟩))
  have ap : A.prod=2^b+1 := (T.prod_map_toList packet).trans
    (packet_product a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) both.1)
  have ue : u.primeFactorsList.prod=u := Nat.prod_primeFactorsList both.2.pos.ne'
  obtain ⟨K,hK,hg,div⟩ := lift_packet_list u.primeFactorsList b both.1 (ue.symm ▸ both.2) A good ap.dvd
  exact ⟨K,by simpa [A,T,u,b] using hK,hg,by simpa only [ue,eq] using div⟩

end CycloPackets

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := CycloPackets.mixed_family
