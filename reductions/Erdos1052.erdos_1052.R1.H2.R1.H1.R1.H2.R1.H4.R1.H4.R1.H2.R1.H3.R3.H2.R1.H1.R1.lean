import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Bounded allocation implies bounded repeated exponent at 257

For a bounded allocation of the factors of 257 on the binary side, the
component stemming from 257 has bounded 2-adic weight. Its abundancy
product approaches one of finitely many rational numbers from below.
Products of a bounded number of factors 1 + 1/p have a positive gap
below every fixed rational endpoint, giving a uniform exponent bound.
-/

open Finset

namespace Erdos1052AllocationGap

private def beta (p : ℕ) : ℚ := 1 + 1/p

private theorem beta_one_le (p : ℕ) : 1 ≤ beta p := by
  unfold beta
  exact le_add_of_nonneg_right (by positivity)

private theorem power_near_one (k : ℕ) {z : ℚ} (hz : 0≤z) (h1 : z≤1) :
    (1+z)^k ≤ 1+((2:ℚ)^k-1)*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : 0 ≤ (2:ℚ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hr := mul_nonneg (mul_nonneg hc hz) (sub_nonneg.mpr h1)
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (1+((2:ℚ)^k-1)*z)*(1+z) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ _ := by nlinarith only [hr]

private theorem exists_small_power {x : ℚ} (hx : 1<x) (k : ℕ) :
    ∃ v : ℚ, 1<v ∧ v^k<x := by
  let c := (2:ℚ)^k
  have hc : 0<c := by dsimp [c]; positivity
  let ε := min 1 ((x-1)/(2*c))
  have hε : 0<ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hx) (by positivity))
  have hεlo : ε ≤ (x-1)/(2*c) := min_le_right _ _
  have hεhi : ε ≤ 1 := min_le_left _ _
  have hmul := (le_div_iff₀ (by positivity : 0<2*c)).mp hεlo
  refine ⟨1+ε,by linarith,?_⟩
  have hpow := power_near_one k hε.le hεhi
  change (1+ε)^k ≤ 1+(c-1)*ε at hpow
  linarith [hpow,hmul,hε]

/-- A bounded number of factors of the form (1+1/p) has a uniform gap
below any prescribed upper endpoint. -/
private theorem product_gap (k : ℕ) (x : ℚ) :
    ∃ y < x, ∀ S : Finset ℕ, S.card ≤ k →
      (∏ p∈S,beta p) < x → (∏ p∈S,beta p) ≤ y := by
  induction k generalizing x with
  | zero =>
    by_cases hx : 1 < x
    · refine ⟨1,hx,?_⟩
      intro S hc _
      have hS : S=∅ := card_eq_zero.mp (by omega)
      simp [hS]
    · refine ⟨x-1,by linarith,?_⟩
      intro S _ ht
      exact False.elim (hx ((one_le_prod fun p _ => beta_one_le p).trans_lt ht))
  | succ k ih =>
    by_cases hx : 1 < x
    · obtain ⟨v, hv, hvx⟩ := exists_small_power hx (k+1)
      obtain ⟨N,hN⟩ := exists_nat_one_div_lt (show 0 < v-1 by linarith)
      choose small hsmall hbound using fun p : ℕ => ih (x/beta p)
      let candidates := insert (v^(k+1)) ((Finset.range (N+1)).image (fun p => beta p * small p))
      have nonempty : candidates.Nonempty := ⟨_,mem_insert_self ..⟩
      refine ⟨candidates.max' nonempty,?_,?_⟩
      · have hm := candidates.max'_mem nonempty
        change _ ∈ insert (v^(k+1)) ((Finset.range (N+1)).image _) at hm
        rcases mem_insert.mp hm with hv'|hm'
        · exact hv' ▸ hvx
        · obtain ⟨p,_,hp⟩ := mem_image.mp hm'
          rw [←hp]
          have hpos : 0<beta p := zero_lt_one.trans_le (beta_one_le p)
          simpa only [mul_comm (beta p), div_mul_cancel₀ _ hpos.ne'] using
            mul_lt_mul_of_pos_left (hsmall p) hpos
      · intro S hc hs
        by_cases hSome : ∃ p ∈ S, p≤N
        · obtain ⟨p,hp,hpN⟩ := hSome
          have hPos : 0<beta p := zero_lt_one.trans_le (beta_one_le p)
          have hCard : (S.erase p).card≤k := by rw [card_erase_of_mem hp]; omega
          have hDiv : (∏ q∈S.erase p,beta q) < x/beta p := by
            apply (lt_div_iff₀ hPos).mpr
            rwa [prod_erase_mul S beta hp]
          have rest := hbound p (S.erase p) hCard hDiv
          have hLeft := mul_le_mul_of_nonneg_left rest hPos.le
          rw [mul_prod_erase S beta hp] at hLeft
          exact hLeft.trans (candidates.le_max' _ (mem_insert_of_mem <|
            mem_image.mpr ⟨p,mem_range.mpr (by omega),rfl⟩))
        · have each (p : ℕ) (hp : p∈S) : beta p≤v := by
            have hNp : N+1 ≤ p := by
              by_contra! bad
              exact hSome ⟨p,hp,by omega⟩
            have hcast : (N:ℚ)+1≤p := by exact_mod_cast hNp
            have hinv := one_div_le_one_div_of_le (by positivity : (0:ℚ)<N+1) hcast
            unfold beta
            linarith
          have hProd := prod_le_prod (fun p (_ : p∈S) => (beta_one_le p).trans' zero_le_one) each
          simp only [prod_const] at hProd
          exact (hProd.trans (pow_le_pow_right₀ hv.le hc)).trans
            (candidates.le_max' _ (mem_insert_self ..))
    · refine ⟨x-1,by linarith,?_⟩
      intro S _ ht
      exact False.elim (hx ((one_le_prod fun p _ => beta_one_le p).trans_lt ht))

private theorem cap_of_fixed_weights (d u : ℕ) :
    ∃ E : ℕ, ∀ (e : ℕ) (T : Finset ℕ), d≤e → T.card≤u →
      (∏ p∈T,beta p)*(1+(257:ℚ)^e) = (2:ℚ)^(u+1)*(257:ℚ)^(e-d) →
      e≤E := by
  let x : ℚ := (2:ℚ)^(u+1)/(257:ℚ)^d
  obtain ⟨y,hy,hgap⟩ := product_gap u x
  obtain ⟨E,hE⟩ := pow_unbounded_of_one_lt (y/(x-y)) (by norm_num : (1:ℚ)<257)
  refine ⟨E,?_⟩
  intro e T de hc hbal
  let B := ∏ p∈T,beta p
  let G : ℚ := (257:ℚ)^e
  have hg : 0<G := by dsimp [G]; positivity
  have hB : 1≤B := one_le_prod fun p _ => beta_one_le p
  have hmul : x*G = B*(1+G) := by
    have he : (257:ℚ)^e = 257^d*257^(e-d) := by rw [←pow_add,Nat.add_sub_of_le de]
    calc
      x*G = (2:ℚ)^(u+1)*(257:ℚ)^(e-d) := by
        dsimp only [x,G]
        rw [he]
        field_simp
      _ = _ := hbal.symm
  have hBx : B<x := by
    apply (lt_of_mul_lt_mul_right _ hg.le)
    rw [hmul]
    linarith
  have hBy := hgap T hc hBx
  have hprod : x*G ≤ y*(1+G) := hmul.trans_le
    (mul_le_mul_of_nonneg_right hBy (by linarith))
  have hle : G ≤ y/(x-y) := by
    apply (le_div_iff₀ (sub_pos.mpr hy)).mpr
    linarith only [hprod]
  by_contra! hbad
  exact (not_lt_of_ge hle) (hE.trans_le (pow_le_pow_right₀ (by norm_num) hbad.le))

private theorem card_le_weight (T : Finset ℕ) (oddPrime : ∀ p∈T, p.Prime ∧ p≠2) :
    T.card ≤ ∑p∈T,(p+1).factorization 2 := by
  have hs := sum_le_sum (s:=T) (f:=fun _ => 1) (g:=fun p => (p+1).factorization 2)
    (fun p hp => (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
      (Nat.dvd_of_mod_eq_zero (by
        have ho := Nat.odd_iff.mp ((oddPrime p hp).1.odd_of_ne_two (oddPrime p hp).2)
        omega)))
  simpa using hs

/-- The repeated exponent is bounded whenever the allocation index is bounded. -/
private theorem bound_for_allocation (D : ℕ) :
    ∃ E : ℕ, ∀ (d e : ℕ) (T : Finset ℕ), d≤D → d≤e →
      (∀ p∈T, p.Prime ∧ p≠2) → (∏ p∈T,beta p) < 2 →
      (∏ p∈T,beta p)*(1+(257:ℚ)^e) =
        (2:ℚ)^((∑p∈T,(p+1).factorization 2)+1)*(257:ℚ)^(e-d) →
      e≤E := by
  choose cap hcap using cap_of_fixed_weights
  let choices := (Finset.range (D+1)) ×ˢ (Finset.range (9*D+1))
  refine ⟨choices.sup (fun du => cap du.1 du.2),?_⟩
  intro d e T dD de hT hB2 hbal
  let u := ∑p∈T,(p+1).factorization 2
  let M : ℚ := (257:ℚ)^(e-d)
  have hm : 0<M := by dsimp [M]; positivity
  have hM : 1≤M := one_le_pow₀ (by norm_num)
  have hE : (257:ℚ)^e = 257^d*M := by dsimp [M]; rw [←pow_add,Nat.add_sub_of_le de]
  have hbalRewritten := hbal
  rw [hE] at hbalRewritten
  have hP := mul_lt_mul_of_pos_right hB2 (by positivity : 0<1+257^d*M)
  have hbal' : (∏ p∈T,beta p)*(1+257^d*M) = (2:ℚ)^(u+1)*M := hbalRewritten
  rw [hbal'] at hP
  have hu : u≤9*d := by
    have hC : (257:ℚ)^d≤512^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h512 : 1≤(512:ℚ)^d := one_le_pow₀ (by norm_num)
    have hhi : 2*(1+(257:ℚ)^d*M) ≤ (2:ℚ)^(9*d+2)*M := by
      rw [pow_add,pow_mul,show (2:ℚ)^9=512 by norm_num,show (2:ℚ)^2=4 by norm_num]
      have hC' := mul_le_mul_of_nonneg_right hC hm.le
      have h512' := mul_le_mul_of_nonneg_right h512 hm.le
      linarith
    have hp := (mul_lt_mul_iff_left₀ hm).mp (hP.trans_le hhi)
    have hup := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp hp
    omega
  have hc : T.card ≤ u := card_le_weight T hT
  have he := hcap d u e T de hc hbal
  have hdu : (d,u)∈choices := by
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  exact he.trans (Finset.le_sup (f:=fun du => cap du.1 du.2) hdu)


end Erdos1052AllocationGap

namespace Erdos1052DonorBudget

private def beta (p : ℕ) : ℚ := 1 + 1/p
private def weight (p : ℕ) : ℕ := (p+1).factorization 2
private theorem beta_nonneg (p : ℕ) : (0:ℚ) ≤ beta p := by
  unfold beta
  positivity

end Erdos1052DonorBudget

/-
The finite descendant set construction adapts BinarySourceComponent.component_set
from lefttosolve2/open-math-agents, proof of the repeated-3 branch. The
new argument bounds the abundance of the repeated-257 component.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace Erdos1052DonorBudget

private def fromRepeatedSeed (P : Finset ℕ) (e p : ℕ) : Prop :=
  ∃ q ∈ P, q ∣ 1+257^e ∧
    Relation.ReflTransGen (fun r s => r ∈ P ∧ s ∈ P ∧ s ∣ r+1) q p

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

private theorem beta_as_div (p : ℕ) (hp : 0<p) :
    beta p = ((p:ℚ)+1)/(p:ℚ) := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold beta
  field_simp

private theorem product_ratio {T : Finset ℕ} (hT : ∀ p∈T, p.Prime) :
    (∏ p∈T,beta p) = (∏ p∈T,((p:ℚ)+1))/(∏ p∈T,(p:ℚ)) := by
  rw [← Finset.prod_div_distrib]
  exact prod_congr rfl fun p hp => beta_as_div p (hT p hp).pos

private theorem beta_one_le (p : ℕ) : (1:ℚ) ≤ beta p := by
  unfold beta
  linarith [(show 0 ≤ (1:ℚ)/(p:ℚ) by positivity)]

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

private theorem full_abundance {P : Finset ℕ} {a e : ℕ} (hP : ∀p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) : ∏p∈P,beta p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have hweighted : (A+1)*(1+C)*(∏p∈P,beta p) = 2*A*C := by
    rw [product_ratio hP, ← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, beta p), hweighted]
  nlinarith

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h

private noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)

set_option maxRecDepth 768 in
private theorem balance_allocation_bound {a e D M : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (hSeed : (2^a+1).factorization 257=1)
    (hd : 1 + ∑ p∈P\repeatedDescendants P e,(p+1).factorization 257 ≤ D)
    (hcap : ∀ (d e : ℕ) (T : Finset ℕ), d≤D → d≤e →
      (∀ p∈T, p.Prime ∧ p≠2) → (∏ p∈T,beta p) < 2 →
      (∏ p∈T,beta p)*(1+(257:ℚ)^e) =
        (2:ℚ)^((∑p∈T,(p+1).factorization 2)+1)*(257:ℚ)^(e-d) →
      e≤M) : e≤M := by

  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, _, _, _, _, root, _⟩ := facts primeP core E
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣C) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrC,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrC,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣C ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrC,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrC
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrC,prev⟩,step.2.2⟩
  let X := C * ∏p∈T,(p+1)
  have hC : C≠0 := by dsimp [C]; positivity
  have hTprod : ∏p∈T,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero hC hTprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) d) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left C
  have hXdiv : X ∣ (2^a+1)*C*(∏p∈P,(p+1)) := mul_dvd_mul
    (dvd_mul_left C (2^a+1)) (prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core E pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have hC257 : ¬257∣C := by
    dsimp [C]
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hCmod : C%4=2 := by
    dsimp [C]
    rw [Nat.add_mod,Nat.pow_mod,show (257:ℕ)%4=1 by decide,one_pow]
    decide
  have hC2d : 2∣C := Nat.dvd_of_mod_eq_zero (by omega)
  have hC2 : C.factorization 2=1 := by
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization hC).mp hC2d
    have hi : ¬2 ≤ C.factorization 2 := by
      intro h
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization hC).mpr h
      change 4∣C at h4
      omega
    omega
  have fac257 := congrArg (fun x : ℕ => x.factorization 257) E
  have hPprod : ∏p∈P,(p+1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hPlain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hNo : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  change ((2^a+1)*C*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at fac257
  rw [Nat.factorization_mul (by positivity : (2^a+1)*C ≠ 0) hPprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) hC,Finsupp.add_apply,
    hSeed,Nat.factorization_eq_zero_of_not_dvd hC257,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e ≠ 0) hPlain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply, fact_pow_apply Nat.prime_two, fact_pow_apply hz,
    fact_prod_primes (fun p hp => (hP p hp).1) 257,
    if_neg hNo] at fac257
  norm_num at fac257
  have hX2 : X.factorization 2=(∑p∈T,weight p)+1 := by
    dsimp only [X,weight]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,hC2,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),add_comm]
  have hX257 : X.factorization 257=∑p∈T,(p+1).factorization 257 := by
    dsimp only [X]
    rw [Nat.factorization_mul hC hTprod,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hC257,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [hX2,hX257] at hgroup
  let d := 1 + ∑ p∈P\T,(p+1).factorization 257
  have combined := Finset.sum_sdiff (s₁:=T) (s₂:=P) (f:=fun r : ℕ => (r+1).factorization 257) sub
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  have hB : (∏ p∈T,beta p) < 2 :=
    (prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
      (fun p _ _ => beta_one_le p)).trans_lt (full_abundance (fun p hp => (hP p hp).1) E)
  have part := balance_ratio (fun p hp => (hP p (sub hp)).1) hgroup
  have balanceQ : (∏ p∈T,beta p)*(1+(257:ℚ)^e) =
      (2:ℚ)^((∑p∈T,(p+1).factorization 2)+1)*(257:ℚ)^(e-d) := by
    simpa only [C,weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      mul_comm (1+(257:ℚ)^e)] using part
  exact hcap d e T hd de (fun p hp => primeP p (sub hp)) hB balanceQ



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem seed_check_prime : Nat.Prime 346637541139803649 := by
  refine lucas_primality _ (17 : ZMod 346637541139803649)
    (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 346637541139803649 - 1 =
      [2^9, 3^2, 7^1, 107^1, 257^1, 3221^1, 121327^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
      reduce_mod_char
      decide

/-
The fact that the binary seed has exactly one factor of 257 in this
residue class is already used by @lewiszou's registered reduction.
This shorter verification uses a single successor-square obstruction.
https://github.com/lefttosolve2/open-math-agents/commit/bc11e83b9796f4ba127a6cc5d1d0c01032cf87cb
-/
private theorem binary_seed_valuation {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p)) (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have hCore (p : ℕ) (hp : p.Prime) (hd : p∣257^e) : p∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨_,root,_,_,_,square,_,_⟩ := facts hP hCore E
  have haFree : ¬257∣a := by
    rintro ⟨k,hk⟩
    have hkmod : k%16=8 := by
      simpa only [hk,Nat.mul_mod 257 k 16,show 257%16=1 by decide,one_mul,Nat.mod_mod] using ha
    have form : a=4112*(k/16)+2056 := by omega
    have face : a%(2*2056)=2056 := by rw [form]; omega
    have hsource : 1+2^2056 ∣ 2^a+1 := by
      simpa only [add_comm (2^a) 1] using one_add_pow_dvd_of_odd_mul (z:=2) face
    have hs : 346637541139803649 ∣ 1+2^2056 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      reduce_mod_char
    have hm := root _ seed_check_prime (by decide) (by decide) (hs.trans hsource)
    exact square 5 (by norm_num) (by decide) (by decide) _ hm (by decide)
  let m := a/8
  have ma : a=8*m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hmFree : ¬257∣m := fun h => haFree (ma ▸ h.mul_left 8)
  letI : Fact (Nat.Prime 257) := ⟨hz⟩
  have vl := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) hm
  have ae : 2^a+1=256^m+1^m := by rw [ma,pow_mul,one_pow]; rfl
  rw [Nat.factorization_def _ hz, ae, vl, show 256+1=257 by decide,
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd hmFree, add_zero]

/-- If the binary side supplies at most D-1 factors of 257, the repeated
exponent is bounded in terms of D, uniformly in the binary exponent. -/
private theorem bounded_repeated_exponent (D : ℕ) : ∃ M : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
    padicValNat 2 n%16=8 →
    (let e := n.factorization 257
     let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
     let T := repeatedDescendants P e
     1 + ∑ p∈P\T,(p+1).factorization 257) ≤ D →
    n.factorization 257≤M := by
  obtain ⟨M,hcap⟩ := Erdos1052AllocationGap.bound_for_allocation D
  refine ⟨M,?_⟩
  intro n hn hsimple ha hd
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := hz.factorization_pos_of_dvd hn.2.ne' hzn
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  have prs (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p hp).1,(hP p hp).2,fun h => (mem_filter.mp hp).2 (mem_singleton.mpr h)⟩
  exact balance_allocation_bound prs E he (binary_seed_valuation hP E ha) hd hcap

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

/-- At the 1783-present support, adding 607 already makes the simple
prime product exceed two. -/
private theorem no_607_with_1783 {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n)
    (h31 : 31∣n) (h223 : 223∣n) (h1783 : 1783∣n) : ¬607∣n := by
  intro h607
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  let fixed : Finset ℕ := {3,5,7,19,31,223,607,1783}
  have belongs (p : ℕ) (hp : p∈fixed) : p∣n := by
    simp only [fixed,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have certified : ∀ p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 := by decide +kernel
  have sub : fixed⊆P := by
    intro p hp
    obtain ⟨hpp,h2,hz⟩ := certified p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hpp,belongs p hp,hn.2.ne'⟩⟩,
      fun h => hz (mem_singleton.mp h)⟩
  have lower := prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
    (fun p _ _ => beta_one_le p)
  have upper := lower.trans_lt (full_abundance (fun p hp => (hP p hp).1) E)
  exact (by decide +kernel : ¬ (∏ p∈fixed,beta p) < 2) upper

end Erdos1052DonorBudget


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1

open Erdos1052DonorBudget (repeatedDescendants bounded_repeated_exponent no_607_with_1783)

private def PresentCase (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=257) ∧
    n.factorization 257 % 32 = 0 ∧ padicValNat 2 n % 16 = 8 ∧
    24 ≤ padicValNat 2 n ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ ¬13∣n ∧ 19∣n ∧ 31∣n ∧
    ¬37∣n ∧ ¬61∣n ∧ ¬127∣n ∧ ¬151∣n ∧ 223∣n ∧ 1783∣n

private noncomputable def allocationIndex (n : ℕ) : ℕ :=
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  let T := repeatedDescendants P (n.factorization 257)
  1 + ∑ p∈P\T,(p+1).factorization 257

/-- A bound for each fixed repeated exponent in the bounded-allocation case. -/
def H1 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, PresentCase n →
    ¬607∣n → allocationIndex n ≤ 177 → n.factorization 257 = e → padicValNat 2 n ≤ A

/-- A uniform bound in the remaining allocation range. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, PresentCase n →
    ¬607∣n → 178 ≤ allocationIndex n → padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1.H1 := by
  intro boundedAllocation largerAllocation
  obtain ⟨M,hM⟩ := bounded_repeated_exponent 177
  obtain ⟨A,hA⟩ := largerAllocation
  have pointwise : ∀ e : ℕ, ∃ B : ℕ, ∀ n : ℕ, PresentCase n →
      ¬607∣n → allocationIndex n ≤ 177 → n.factorization 257 = e → padicValNat 2 n ≤ B :=
    boundedAllocation
  choose localBound hLocal using pointwise
  let maxLocal := (Finset.range (M+1)).sup localBound
  refine ⟨max A maxLocal,?_⟩
  intro n hn hsimple he32 ha16 ha24 h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223 h1783
  have hc : PresentCase n :=
    ⟨hn,hsimple,he32,ha16,ha24,h3,h5,h7,h13,h19,h31,h37,h61,h127,h151,h223,h1783⟩
  have no607 := no_607_with_1783 hn hsimple h3 h5 h7 h19 h31 h223 h1783
  by_cases hd : allocationIndex n ≤ 177
  · have hIndex := hM n hn hsimple ha16
    change allocationIndex n ≤ 177 → n.factorization 257 ≤ M at hIndex
    have he := hIndex hd
    have mem : n.factorization 257∈Finset.range (M+1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup (f:=localBound) mem
    exact ((hLocal _ n hc no607 hd rfl).trans hle).trans (le_max_right _ _)
  · exact (hA n hc no607 (by omega)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R1

