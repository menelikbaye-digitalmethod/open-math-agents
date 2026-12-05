import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1
import Mathlib

/-!
# Supplier width and abundance in the 3,5,7,19 core

Credit: @leonli7cb-netizen. The merged parent #50710 compresses consecutive
minimal links. This reduction treats the width at their exits, not lengths
of dyadic runs (compare #97062). The four fixed simple components use 256/133
of the abundancy product, so other simple primes have reciprocal sum at most
5/128. This pays for all but at most five terminals <=127 (including 19).
For the remaining terminals, separate how many suppliers are active from how
many children besides the largest can share one supplier. The product of any
set of distinct odd children divides (r+1)/2; even a single nonmaximal child
above 127 forces r>=32768. No absolute bound on either residual quantity is
claimed. See also #40502 for the use of nonmaximum children in a different
branch; we apply the four-prime budget to this exact terminal count.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R2

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3 (prod_eq_two_mul_up factorization_eq_one_of_notMem)

/-- Bound the number of distinct suppliers of high terminal children, not the number of children. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p%3=1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter fun p => ¬p ∣ 2^padicValNat 2 n+1 ∧ (∀ z ∈ S, ¬p ∣ 1+z^n.factorization z) ∧
      ∃ r ∈ P, p<r ∧ p ∣ 1+r ∧ ∀ s ∈ P.erase r, ¬p ∣ 1+s
    let T := C.filter fun p => 13<p ∧ 2*(p-1)+1 ∉ C
    let U := T.filter fun p => 127<p
    (P.filter (fun r => ∃ p ∈ U, p ∣ 1+r)).card ≤ A

/-- Bound the excess width of a single large branching supplier. Unary suppliers do not contribute. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p%3=1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter fun p => ¬p ∣ 2^padicValNat 2 n+1 ∧ (∀ z ∈ S, ¬p ∣ 1+z^n.factorization z) ∧
      ∃ r ∈ P, p<r ∧ p ∣ 1+r ∧ ∀ s ∈ P.erase r, ¬p ∣ 1+s
    let T := C.filter fun p => 13<p ∧ 2*(p-1)+1 ∉ C
    let U := T.filter fun p => 127<p
    ∀ r ∈ P, 32768 ≤ r →
      let F := U.filter fun p => p ∣ 1+r
      (F.filter (fun p => ∃ q ∈ F, p<q)).card ≤ B

/-- Every subset of simple components has abundancy at most two. -/
theorem subproduct {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (D : Finset ℕ)
    (hD : ∀ p ∈ D, p ∈ n.primeFactors ∧ n.factorization p=1) :
    (∏ p ∈ D, (p+1)) ≤ 2*(∏ p ∈ D, p) := by
  let J := n.primeFactors \ D
  let f (p:ℕ) := p^n.factorization p
  have sub : D ⊆ n.primeFactors := fun p hp => (hD p hp).1
  have den : (∏ p ∈ J, f p)*(∏ p ∈ D, f p)=n :=
    (prod_sdiff (f:=f) sub).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn.2.ne')
  have num : (∏ p ∈ J, (1+f p))*(∏ p ∈ D, (1+f p))=2*n :=
    (prod_sdiff (f:=fun p => 1+f p) sub).trans (prod_eq_two_mul_up hn)
  have pos : 0 < ∏ p ∈ J, f p := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
  have inc : (∏ p ∈ J,f p) ≤ ∏ p ∈ J,(1+f p) := prod_le_prod' (fun _ _ => by omega)
  have le : (∏ p ∈ D,(1+f p)) ≤ 2*(∏ p ∈ D,f p) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ (∏ p ∈ J,(1+f p))*(∏ p ∈ D,(1+f p)) := Nat.mul_le_mul_right _ inc
      _ = 2*n := num
      _ = _ := by rw [← den]; ring
  have E (p) (hp:p∈D) : f p=p := by simp [f,(hD p hp).2]
  have d1 : (∏ p ∈ D,f p)=∏ p ∈ D,p := prod_congr rfl E
  have d2 : (∏ p ∈ D,(1+f p))=∏ p ∈ D,(p+1) := prod_congr rfl (fun p hp => by rw [E p hp,add_comm])
  rwa [d1,d2] at le

/-- Exact fixed-core budget, in integer form. -/
theorem core_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (hG : ∀ p ∈ ({3,5,7,19}:Finset ℕ), p ∈ n.primeFactors ∧ n.factorization p=1)
    (hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p=1)
    (dis : Disjoint ({3,5,7,19}:Finset ℕ) T) :
    128*(∏ p ∈ T,(p+1)) ≤ 133*(∏ p ∈ T,p) := by
  let G : Finset ℕ := {3,5,7,19}
  have h := subproduct hn (G ∪ T) (fun p hp => (mem_union.mp hp).elim (hG p) (hT p))
  have e1 : (∏ p ∈ G,(p+1))=3840 := by decide
  have e2 : (∏ p ∈ G,p)=1995 := by decide
  rw [prod_union dis,prod_union dis,e1,e2] at h
  omega

private theorem first_order (T : Finset ℕ) :
    1+(∑ p ∈ T,1/(p:ℚ)) ≤ ∏ p ∈ T,(1+1/(p:ℚ)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have nn : 0 ≤ ∑ p ∈ T,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
    have nx : 0 ≤ 1/(x:ℚ) := by positivity
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+1/(x:ℚ) by linarith)
    nlinarith [mul_nonneg nx nn]

/-- The total reciprocal mass of ordinary simple primes is at most 5/128. -/
theorem reciprocal_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (hG : ∀ p ∈ ({3,5,7,19}:Finset ℕ), p ∈ n.primeFactors ∧ n.factorization p=1)
    (hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p=1)
    (dis : Disjoint ({3,5,7,19}:Finset ℕ) T) : (∑ p ∈ T,1/(p:ℚ)) ≤ 5/128 := by
  have bd := core_budget hn hG hT dis
  have caster : ((128*(∏ p ∈ T,(p+1)):ℕ):ℚ) ≤ ((133*(∏ p ∈ T,p):ℕ):ℚ) := Nat.cast_le.mpr bd
  have B : (128:ℚ)*(∏ p ∈ T,((p:ℚ)+1)) ≤ 133*(∏ p ∈ T,(p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using caster
  have pos (p) (hp:p∈T) : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hT p hp).1).pos
  have posD : 0<∏ p ∈ T,(p:ℚ) := prod_pos pos
  have ratio : (∏ p ∈ T,(1+1/(p:ℚ))) = (∏ p ∈ T,((p:ℚ)+1))/(∏ p ∈ T,(p:ℚ)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl (fun p hp => by field_simp [ne_of_gt (pos p hp)])
  have prodB : (∏ p ∈ T,(1+1/(p:ℚ))) ≤ 133/128 := by rw [ratio,div_le_iff₀ posD]; linarith
  linarith [first_order T]

theorem small_population {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (hG : ∀ p ∈ ({3,5,7,19}:Finset ℕ), p ∈ n.primeFactors ∧ n.factorization p=1)
    (hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p=1)
    (dis : Disjoint ({3,5,7,19}:Finset ℕ) T) (lo : ∀ p ∈ T,p≤127) : T.card ≤ 4 := by
  have step : (∑ _p ∈ T,(1/127:ℚ)) ≤ ∑ p ∈ T,1/(p:ℚ) := by
    refine sum_le_sum fun p hp => ?_
    apply one_div_le_one_div_of_le
    · exact_mod_cast (Nat.prime_of_mem_primeFactors (hT p hp).1).pos
    · exact_mod_cast lo p hp
  have b := step.trans (reciprocal_budget hn hG hT dis)
  simp only [sum_const,nsmul_eq_mul] at b
  have : (T.card:ℚ)<5 := by linarith
  have count : T.card<5 := by exact_mod_cast this
  omega

/-- Distinct odd children jointly divide a single shift, including its factor two. -/
theorem child_product {r : ℕ} (T : Finset ℕ) (even : 2 ∣ r+1)
    (data : ∀ p ∈ T, p.Prime ∧ p≠2 ∧ p ∣ r+1) : 2*(∏ p ∈ T,p) ∣ r+1 := by
  have sub : T ⊆ (r+1).primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(data p hp).1,(data p hp).2.2,Nat.succ_ne_zero _⟩
  have prodD := (prod_dvd_prod_of_subset T (r+1).primeFactors id sub).trans (Nat.prod_primeFactors_dvd _)
  have cop : Nat.Coprime 2 (∏ p ∈ T,p) := Nat.coprime_prod_right_iff.mpr (fun p hp =>
    (Nat.coprime_primes Nat.prime_two (data p hp).1).mpr (Ne.symm (data p hp).2.1))
  exact cop.mul_dvd_of_dvd_of_dvd even prodD

/-- In particular, branching at two high children is impossible for a small supplier. -/
theorem quadratic_barrier {p q r : ℕ} (pp:p.Prime) (qp:q.Prime) (ep:2<p) (eq:2<q)
    (ord:p<q) (dr:2∣r+1) (dp:p∣r+1) (dq:q∣r+1) : 2*p^2 < r+1 := by
  have hd := child_product (r:=r) ({p,q}:Finset ℕ) dr (by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨pp,by omega,dp⟩
    · exact ⟨qp,by omega,dq⟩)
  rw [prod_pair ord.ne] at hd
  have h := Nat.le_of_dvd (Nat.succ_pos r) hd
  have lt := Nat.mul_lt_mul_of_pos_left ord pp.pos
  rw [pow_two]; omega

private theorem product_is_one_mod (T : Finset ℕ) {M : ℕ} (hc : ∀ p ∈ T,p ≡ 1 [MOD M]) :
    (∏ p ∈ T,p) ≡ 1 [MOD M] := by
  exact prod_induction id (fun x : ℕ => x ≡ 1 [MOD M])
    (fun a b ha hb => by simpa only [one_mul] using ha.mul hb) (Nat.ModEq.refl 1) hc

/-- Select arbitrarily many large ordinary primes without any internal shifted links. -/
theorem separated_primes (k H M : ℕ) (hM : 0<M) : ∃ T : Finset ℕ, T.card=k ∧
    (∀ p ∈ T, p.Prime ∧ H<p ∧ 3<p ∧ p ≡ 1 [MOD 3*M]) ∧
    ∀ p ∈ T, ∀ q ∈ T, p≠q → ¬p ∣ q+1 := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨T,hc,data,sep⟩ := ih
    let Q := ∏ p ∈ T,p
    have qpos : 0<Q := prod_pos (fun p hp => (data p hp).1.pos)
    obtain ⟨x,xprime,big,xmod⟩ := Nat.exists_prime_gt_modEq_one
      (max (max H 3) (T.sup id + 1)) (show (3*M)*Q≠0 by positivity)
    have hxH : H<x := (le_trans (le_max_left ..) (le_max_left ..)).trans_lt big
    have hx3 : 3<x := (le_trans (le_max_right ..) (le_max_left ..)).trans_lt big
    have below (p) (hp:p∈T) : p+1<x := by
      have le : p≤T.sup id := Finset.le_sup (f:=id) hp
      have := (le_max_right (max H 3) (T.sup id+1)).trans_lt big
      omega
    have fresh : x ∉ T := fun h => by have := below x h; omega
    have xc : x ≡ 1 [MOD 3*M] := xmod.of_dvd (dvd_mul_right (3*M) Q)
    refine ⟨insert x T,by rw [card_insert_of_notMem fresh,hc],?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact ⟨xprime,hxH,hx3,xc⟩
      · exact data p h
    · intro p hp q hq diff
      rcases mem_insert.mp hp with rfl|pm
      · rcases mem_insert.mp hq with eq|qm
        · exact (diff eq.symm).elim
        · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos q) (below q qm)
      · rcases mem_insert.mp hq with rfl|qm
        · have pM : p ∣ (3*M)*Q := (dvd_prod_of_mem id pm).trans (dvd_mul_left Q (3*M))
          have cong : q+1 ≡ 1+1 [MOD p] := (xmod.of_dvd pM).add_right 1
          exact fun dv => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by have := (data p pm).2.2.1; omega))
            ((cong.dvd_iff dvd_rfl).mp dv)
        · exact sep p pm q qm diff

/-- A genuine-prime star of arbitrary width survives the local even-multiplier,
unique-supplier, terminal and reciprocal-mass tests. Both the parent and all
children can even be chosen 1 modulo 3M for any fixed M>0, in particular in
the persistent class modulo 715. This does not construct a unitary perfect
number: it separates these local tests from the global balance equation. -/
theorem arbitrary_local_width (k H M : ℕ) (hM : 0<M) : ∃ (T : Finset ℕ) (r : ℕ), T.card=k ∧ r.Prime ∧ r ≡ 1 [MOD 3*M] ∧
    (∀ p ∈ T, p.Prime ∧ H<p ∧ p ≡ 1 [MOD 3*M] ∧ p<r ∧ p ∣ r+1 ∧
      8 ≤ (r+1)/p ∧ (r+1)/p%6=2 ∧ ∀ s ∈ insert r T, s≠r → ¬p ∣ s+1) ∧
    (∑ p ∈ insert r T,1/(p:ℚ)) ≤ 5/128 := by
  let N := 128*(k+1)
  obtain ⟨T,card,data,sep⟩ := separated_primes k (max H N) M hM
  let Q := ∏ p ∈ T,p
  have qpos : 0<Q := prod_pos (fun p hp => (data p hp).1.pos)
  have qmod : Q ≡ 1 [MOD 3*M] := product_is_one_mod T (fun p hp => (data p hp).2.2.2)
  let z := 2*Q-1
  have za : z+1=2*Q := by dsimp [z]; omega
  have mz : z ≡ 1 [MOD 3*M] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [za]; simpa using qmod.mul_left 2
  have cz3 : z.Coprime (3*M) := by rw [Nat.coprime_iff_gcd_eq_one,mz.gcd_eq,Nat.gcd_one_left]
  have czQ : z.Coprime Q := Nat.coprime_prod_right_iff.mpr (by
    intro p hp
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (data p hp).1).mpr
    intro dz
    have into : p ∣ z+1 := za ▸ (dvd_prod_of_mem id hp).trans (dvd_mul_left Q 2)
    exact (data p hp).1.not_dvd_one ((Nat.dvd_add_right dz).mp into))
  obtain ⟨r,huge,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (max H N) (8*(T.sup id+1))) (by positivity : (3*M)*Q ≠ 0) (cz3.mul_right czQ)
  have color : r ≡ 1 [MOD 3*M] := (cong.of_dvd (dvd_mul_right (3*M) Q)).trans mz
  have rmod : r%3=1 := color.of_dvd (dvd_mul_right 3 M)
  have rN : N<r := (le_trans (le_max_right H N) (le_max_left ..)).trans_lt huge
  have high (p) (hp:p∈T) : 8*p<r := by
    have lt : T.sup id +1 ≤ 8*(T.sup id+1) := by omega
    have u : p ≤ T.sup id := Finset.le_sup (f:=id) hp
    have := (le_max_right (max H N) (8*(T.sup id+1))).trans_lt huge
    omega
  have rf : r∉T := by intro h; have := high r h; omega
  have seed : Q ∣ r+1 := by
    have eq := (cong.of_dvd (dvd_mul_left Q (3*M))).add_right 1
    apply (eq.dvd_iff dvd_rfl).mpr
    rw [za]; exact dvd_mul_left Q 2
  refine ⟨T,r,card,prime,color,?_,?_⟩
  · intro p hp
    obtain ⟨pp,pl,p3,pc⟩ := data p hp
    have dv : p ∣ r+1 := (dvd_prod_of_mem id hp).trans seed
    let t := (r+1)/p
    have eq : t*p=r+1 := Nat.div_mul_cancel dv
    have pmod : p%3=1 := pc.of_dvd (dvd_mul_right 3 M)
    have p6 : p%6=1 := by have := pp.odd_of_ne_two (by omega); rw [Nat.odd_iff] at this; omega
    have r6 : r%6=1 := by have := prime.odd_of_ne_two (by have := high p hp; omega); rw [Nat.odd_iff] at this; omega
    have t6 : t%6=2 := by
      have eq6 := congrArg (fun v : ℕ => v%6) eq
      rw [Nat.mul_mod,p6,mul_one,Nat.mod_mod] at eq6
      omega
    have t8 : 8≤t := by
      by_contra! bad
      have h := Nat.mul_le_mul_right p (show t≤7 by omega)
      have := high p hp
      omega
    refine ⟨pp,(le_max_left ..).trans_lt pl,pc,by have := high p hp; omega,dv,t8,t6,?_⟩
    intro s hs hsr
    have sm := (Finset.mem_insert.mp hs).resolve_left hsr
    by_cases sp : s=p
    · subst s; exact fun d => pp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp d)
    · exact sep p hp s sm (Ne.symm sp)
  · have N0 : 0<N := by dsimp [N]; omega
    have each (p) (hp : p ∈ insert r T) : (1/(p:ℚ)) ≤ 1/(N:ℚ) := by
      have gt : N<p := (Finset.mem_insert.mp hp).elim (fun e => e ▸ rN)
        (fun h => (le_max_right H N).trans_lt (data p h).2.1)
      exact one_div_le_one_div_of_le (by exact_mod_cast N0) (by exact_mod_cast gt.le)
    have bound := Finset.sum_le_sum each
    rw [sum_const,card_insert_of_notMem rf,card,nsmul_eq_mul] at bound
    have nn : (N:ℚ) = 128*((k:ℚ)+1) := by simp [N]
    rw [nn] at bound
    have hpos : 0 < (k:ℚ)+1 := by positivity
    have hquot : ((k:ℚ)+1) * (1/(128*((k:ℚ)+1))) = 1/128 := by field_simp
    push_cast at bound
    linarith

private theorem drop_largest (T : Finset ℕ) :
    T.card ≤ (T.filter (fun p => ∃ q ∈ T,p<q)).card+1 := by
  classical
  by_cases h : T.Nonempty
  · have incl : T.erase (T.max' h) ⊆ T.filter (fun p => ∃ q ∈ T,p<q) := by
      intro p hp
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      exact mem_filter.mpr ⟨hm,T.max' h,T.max'_mem h,lt_of_le_of_ne (T.le_max' p hm) hne⟩
    have le := card_le_card incl
    rw [card_erase_of_mem (T.max'_mem h)] at le; omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨5+A*(B+1),?_⟩
  intro n hn hsf S hS hmin hprod hv h16 h3 h5 h7 h19 h13 hmod
  let P := (n.primeFactors.erase 2) \ S
  let C := P.filter fun p => ¬p ∣ 2^padicValNat 2 n+1 ∧ (∀ z ∈ S, ¬p ∣ 1+z^n.factorization z) ∧
      ∃ r ∈ P, p<r ∧ p ∣ 1+r ∧ ∀ s ∈ P.erase r, ¬p ∣ 1+s
  let T := C.filter fun p => 13<p ∧ 2*(p-1)+1 ∉ C
  let U := T.filter fun p => 127<p
  let D := P.filter fun r => ∃ p ∈ U,p∣1+r
  let F (r:ℕ) := U.filter fun p => p∣1+r
  let G : Finset ℕ := {3,5,7,19}
  change T.card ≤ 5+A*(B+1)
  have active : D.card ≤ A := ha n hn hsf S hS hmin hprod hv h16 h3 h5 h7 h19 h13 hmod
  have excess : ∀ r ∈ P, 32768 ≤ r → ((F r).filter (fun p => ∃ q ∈ F r,p<q)).card ≤ B :=
    hb n hn hsf S hS hmin hprod hv h16 h3 h5 h7 h19 h13 hmod
  have simple (p) (hp:p∈P) : p∈n.primeFactors ∧ n.factorization p=1 := by
    obtain ⟨h,notS⟩ := mem_sdiff.mp hp
    obtain ⟨n2,mem⟩ := mem_erase.mp h
    exact ⟨mem,factorization_eq_one_of_notMem hn.2 hS (Nat.prime_of_mem_primeFactors mem) n2 (Nat.dvd_of_mem_primeFactors mem) notS⟩
  have isP (p) (hp:p∈T) : p∈P := (mem_filter.mp (mem_filter.mp hp).1).1
  have core (p) (hp:p∈G) : p∈n.primeFactors ∧ n.factorization p=1 := by
    have facts : p.Prime ∧ p≠2 ∧ p∣n ∧ p<128 := by
      simp only [G,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> first | exact ⟨by decide,by decide,h3,by decide⟩ | exact ⟨by decide,by decide,h5,by decide⟩ | exact ⟨by decide,by decide,h7,by decide⟩ | exact ⟨by decide,by decide,h19,by decide⟩
    obtain ⟨pp,ne,d,lt⟩ := facts
    exact ⟨Nat.mem_primeFactors.mpr ⟨pp,d,hn.2.ne'⟩,factorization_eq_one_of_notMem hn.2 hS pp ne d (fun hs => by have := (hmin p hs).1; omega)⟩
  let W := T \ U
  have low (p) (h:p∈W) : p≤127 := by
    obtain ⟨pt,pu⟩ := mem_sdiff.mp h
    by_contra! big
    exact pu (mem_filter.mpr ⟨pt,big⟩)
  have wh : (W \ G).card ≤ 4 := small_population hn core
    (fun p hp => simple p (isP p (mem_sdiff.mp (mem_sdiff.mp hp).1).1))
    (Finset.disjoint_left.mpr (fun p hpg hpw => (mem_sdiff.mp hpw).2 hpg))
    (fun p h => low p (mem_sdiff.mp h).1)
  have cap : W ∩ G ⊆ ({19}:Finset ℕ) := by
    intro p hp
    obtain ⟨wp,gp⟩ := mem_inter.mp hp
    have gt := (mem_filter.mp (mem_sdiff.mp wp).1).2.1
    simp only [G,mem_insert,mem_singleton] at gp
    simp only [mem_singleton]
    rcases gp with rfl|rfl|rfl|rfl <;> omega
  have wcard : W.card ≤ 5 := by
    have card := card_le_card cap
    rw [card_singleton] at card
    have := card_sdiff_add_card_inter W G
    omega
  have map : U ⊆ D.biUnion F := by
    intro p hp
    have pt := (mem_filter.mp hp).1
    have pc := (mem_filter.mp pt).1
    obtain ⟨r,hr,_,dv,_⟩ := (mem_filter.mp pc).2.2.2
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,p,hp,dv⟩,mem_filter.mpr ⟨hp,dv⟩⟩
  have width (r) (hr:r∈D) : (F r).card ≤ B+1 := by
    have rp := (mem_filter.mp hr).1
    apply (drop_largest (F r)).trans
    apply Nat.add_le_add_right _ 1
    by_cases hi : 32768 ≤ r
    · exact excess r rp hi
    · suffices ((F r).filter (fun p => ∃ q ∈ F r,p<q)) = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨pf,q,qf,lt⟩ := mem_filter.mp hp
      obtain ⟨pu,pd⟩ := mem_filter.mp pf
      obtain ⟨qu,qd⟩ := mem_filter.mp qf
      have pm := mem_filter.mp pu
      have qm := mem_filter.mp qu
      have odd := (Nat.prime_of_mem_primeFactors (simple r rp).1).odd_of_ne_two (mem_erase.mp (mem_sdiff.mp rp).1).1
      have barrier := quadratic_barrier (Nat.prime_of_mem_primeFactors (simple p (isP p pm.1)).1)
        (Nat.prime_of_mem_primeFactors (simple q (isP q qm.1)).1) (by omega) (by omega) lt odd.add_one.two_dvd
        (by simpa [add_comm] using pd) (by simpa [add_comm] using qd)
      have sqv := Nat.pow_le_pow_left (show 128≤p from pm.2) 2
      omega
  have ucard : U.card ≤ A*(B+1) := calc
    _ ≤ (D.biUnion F).card := card_le_card map
    _ ≤ ∑ r ∈ D, (F r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ D, (B+1) := sum_le_sum width
    _ = D.card*(B+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ active
  have part := card_sdiff_add_card_eq_card (show U ⊆ T from filter_subset _ _)
  change W.card+U.card=T.card at part
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H2_R2
