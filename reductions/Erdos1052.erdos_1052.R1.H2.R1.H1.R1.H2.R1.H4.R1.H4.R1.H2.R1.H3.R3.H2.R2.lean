import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3
import Mathlib.NumberTheory.Multiplicity

/-!
# Split the 19-present branch by the sources of the repeated prime

The forced small support is separated from the asymptotic argument.
After it is established, the 607 case requires at least 177 factors of
257 from the binary-seed side. With 991 present, the only smaller possible
allocation has 43 such factors and fixed ancestry for three support groups.

The support-forcing problem is based on @jakubkrcmar's note #203182.
The grouped-product calculation and finite comparisons are recorded in
notes #242618, #244680 and #246053.
-/

open Finset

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

private theorem repeated_seed_root_large {p e : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (he : e%32=0) (hd : p ∣ 1+257^e) : 193 ≤ p := by
  have hpow : p ∣ (257^(e/32))^(2^5)+1 := by
    rw [← pow_mul, show (e/32)*2^5=e by omega, add_comm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hpow
  change p=k*64+1 at hk
  by_contra! hsmall
  have hk' : k≤2 := by omega
  interval_cases k <;> norm_num at hk <;> subst p <;> norm_num at hp

end Erdos1052DonorBudget

namespace Erdos1052DyadicCharge

private theorem binary_range {d : ℕ} (hd : 0<d) (hdmax : d≤177) :
    (2:ℚ)^(8*d) < (257:ℚ)^d ∧ (257:ℚ)^d+1 < (2:ℚ)^(8*d+1) := by
  rw [pow_succ, pow_mul, show (2:ℚ)^8=256 by norm_num]
  constructor
  · exact pow_lt_pow_left₀ (by norm_num : (256:ℚ)<257) (by norm_num) hd.ne'
  · have hf : (257/256:ℚ)^d ≤ (257/256:ℚ)^177 :=
      pow_le_pow_right₀ (by norm_num) hdmax
    have hd256 : (256:ℚ) ≤ 256^d := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤256) (show 1≤d from hd)
      simpa only [pow_one] using this
    have hinv : (1:ℚ)/256^d ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) hd256
    have hrat : (257/256:ℚ)^177 + 1/256 < 2 := by decide +kernel
    have hsum := (add_le_add hf hinv).trans_lt hrat
    rw [div_pow, ← add_div] at hsum
    have h := (div_lt_iff₀ (by positivity : (0:ℚ)<256^d)).mp hsum
    simpa only [mul_comm] using h

set_option maxHeartbeats 2000000 in
private theorem charge {B : ℚ} {d e u : ℕ} (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
    (hB1 : 1≤B) (hB2 : B<2)
    (hbal : B*(1+(257:ℚ)^e) = (2:ℚ)^(u+1)*(257:ℚ)^(e-d)) :
    u = 8*d := by
  let M : ℚ := (257:ℚ)^(e-d)
  have hM : 1≤M := one_le_pow₀ (by norm_num)
  have hMpos : 0<M := lt_of_lt_of_le zero_lt_one hM
  have he : (257:ℚ)^e = 257^d * M := by
    dsimp [M]
    rw [←pow_add, Nat.add_sub_of_le hde]
  let A := (1+(257:ℚ)^e)/M
  have hA : A = 257^d+1/M := by
    dsimp [A]
    rw [he,add_div,mul_div_cancel_right₀ _ hMpos.ne',add_comm]
  have hAlow : (2:ℚ)^(8*d) < A := by
    rw [hA]
    exact (binary_range hd hdmax).1.trans_le (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/M))
  have hAup : A < (2:ℚ)^(8*d+1) := by
    rw [hA]
    have hinv : (1:ℚ)/M ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hM
    exact (add_le_add_right hinv _).trans_lt (binary_range hd hdmax).2
  have hApos : 0<A := lt_trans (by positivity) hAlow
  have exactPower : B*A = (2:ℚ)^(u+1) := by
    dsimp [A]
    have E : B*(1+(257:ℚ)^e) = (2:ℚ)^(u+1)*M := hbal
    rw [← mul_div_assoc,E,mul_div_cancel_right₀ _ hMpos.ne']
  have low := mul_le_mul_of_nonneg_right hB1 hApos.le
  rw [one_mul,exactPower] at low
  have up := mul_lt_mul_of_pos_right hB2 hApos
  rw [exactPower] at up
  have h1 : 8*d < u+1 := by
    by_contra! h
    have hh : (2:ℚ)^(u+1) ≤ 2^(8*d) := pow_le_pow_right₀ (by norm_num) h
    exact (not_lt_of_ge (low.trans hh)) hAlow
  have h2 : u+1 < 8*d+2 := by
    by_contra! h
    have hh : (2:ℚ)^(8*d+2) ≤ 2^(u+1) := pow_le_pow_right₀ (by norm_num) h
    have hup : 2*A < (2:ℚ)^(8*d+2) := by
      rw [show 8*d+2=(8*d+1)+1 by omega, pow_succ']
      exact mul_lt_mul_of_pos_left hAup (by norm_num)
    exact (not_lt_of_ge hh) (up.trans hup)
  omega

end Erdos1052DyadicCharge

namespace Erdos1052DonorBudget

private theorem balance_ratio {T : Finset ℕ} {c d : ℕ} (hp : ∀p∈T,p.Prime)
    (h : c*(∏p∈T,(p+1)) = d*(∏p∈T,p)) :
    (c:ℚ)*(∏p∈T,beta p) = (d:ℚ) := by
  have hn : ∏p∈T,(p:ℚ) ≠0 :=
    Finset.prod_ne_zero_iff.mpr fun p hin => by exact_mod_cast (hp p hin).ne_zero
  rw [product_ratio hp, ←mul_div_assoc, div_eq_iff hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_prod]
    using congrArg (fun z : ℕ => (z:ℚ)) h

end Erdos1052DonorBudget

/- Exact finite abundance comparisons for the three fixed support groups. -/

namespace Erdos1052ChargeWindow

private def rho : ℚ := 257/256

private inductive Mode where
  | six
  | with607
  | with991

private def group0 : Mode → ℚ
  | .with607 => 1024/607
  | _ => 32/19

private def group2 : Mode → ℚ
  | .with991 => 1024/991
  | _ => 32/31

private def mass (mode : Mode) (a b c : Bool) : ℚ :=
  (if a then group0 mode else 1) * (if b then (256/223 : ℚ) else 1) *
    (if c then group2 mode else 1)

private theorem lower_index {d k : ℕ} {L : ℚ} (hL : L<rho^d)
    (hk : rho^(k-1)≤L) : k≤d := by
  by_contra! h
  have bound : d≤k-1 := by omega
  have hm := pow_le_pow_right₀ (by norm_num [rho] : 1≤rho) bound
  exact (not_lt_of_ge (hm.trans hk)) hL

private theorem upper_index {d k : ℕ} {R : ℚ} (hR : R*rho^d≤2) (hn : 0≤R)
    (hk : 2<R*rho^k) : d<k := by
  by_contra! h
  have hm := pow_le_pow_right₀ (by norm_num [rho] : 1≤rho) h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm hn).trans hR)) hk

set_option maxHeartbeats 4500000 in
private theorem classify {d : ℕ} (mode : Mode) (a b c : Bool) (hpos : 0<d) (hmax : d≤177)
    (left : mass mode a b c < rho^d)
    (right : mass mode (!a) (!b) (!c)*rho^d ≤ 2) :
    match mode with
    | .six =>
        (d=44 ∧ a=false ∧ b=true ∧ c=true) ∨
        (d=134 ∧ a=true ∧ b=false ∧ c=false) ∨
        (d=142 ∧ a=true ∧ b=false ∧ c=true)
    | .with607 => False
    | .with991 => d=44 ∧ a=false ∧ b=true ∧ c=true := by
  cases mode <;> cases a <;> cases b <;> cases c
  · -- six, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 45 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 44 by omega]
  · -- six, binary-side groups true false false
    have lo : 134 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 135 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 134 by omega]
  · -- six, binary-side groups true false true
    have lo : 142 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 142 by omega]
  · -- six, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- six, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 44 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true false false
    have lo : 135 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 135 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true false true
    have lo : 143 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with607, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false false false
    have lo : 1 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 1 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false false true
    have lo : 9 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 9 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false true false
    have lo : 36 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 36 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups false true true
    have lo : 44 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 45 := upper_index right (by decide +kernel) (by decide +kernel)
    simp [show d = 44 by omega]
  · -- with991, binary-side groups true false false
    have lo : 134 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 134 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true false true
    have lo : 143 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 143 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true true false
    have lo : 170 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 170 := upper_index right (by decide +kernel) (by decide +kernel)
    omega
  · -- with991, binary-side groups true true true
    have lo : 178 ≤ d := lower_index left (by decide +kernel)
    have hi : d < 178 := upper_index right (by decide +kernel) (by decide +kernel)
    omega

end Erdos1052ChargeWindow

namespace Erdos1052DonorBudget

open Erdos1052ChargeWindow (Mode rho mass group0 group2)

private def firstGroup : Mode → Finset ℕ
  | .with607 => {3,5,19,607}
  | _ => {3,5,19}

private def middleGroup : Finset ℕ := {7,223}

private def lastGroup : Mode → Finset ℕ
  | .with991 => {31,991}
  | _ => {31}

private theorem selected_mass_le (mode : Mode) (a b c : Bool) {S : Finset ℕ}
    (hA : a=true → firstGroup mode ⊆ S) (hB : b=true → middleGroup ⊆ S)
    (hC : c=true → lastGroup mode ⊆ S) :
    mass mode a b c ≤ ∏ p∈S,beta p := by
  classical
  let A : Finset ℕ := if a then firstGroup mode else ∅
  let B : Finset ℕ := if b then middleGroup else ∅
  let C : Finset ℕ := if c then lastGroup mode else ∅
  have select_sub (b : Bool) (G : Finset ℕ) : (if b then G else ∅) ⊆ G := by
    cases b <;> simp
  have select_target (b : Bool) (G : Finset ℕ) (h : b=true → G⊆S) :
      (if b then G else ∅) ⊆ S := by
    cases b
    · simp
    · simpa using h rfl
  have subA : A ⊆ firstGroup mode := select_sub a _
  have subB : B ⊆ middleGroup := select_sub b _
  have subC : C ⊆ lastGroup mode := select_sub c _
  have full : A∪B∪C⊆S := union_subset
    (union_subset (select_target a _ hA) (select_target b _ hB)) (select_target c _ hC)
  have dAB : Disjoint (firstGroup mode) middleGroup := by cases mode <;> decide
  have dAC : Disjoint (firstGroup mode) (lastGroup mode) := by cases mode <;> decide
  have dBC : Disjoint middleGroup (lastGroup mode) := by cases mode <;> decide
  have d : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr
    ⟨dAC.mono subA subC,dBC.mono subB subC⟩
  have g0 : ∏ p∈firstGroup mode,beta p = group0 mode := by cases mode <;> decide +kernel
  have g1 : ∏ p∈middleGroup,beta p = (256/223:ℚ) := by decide +kernel
  have g2 : ∏ p∈lastGroup mode,beta p = group2 mode := by cases mode <;> decide +kernel
  have vA : ∏ p∈A,beta p = if a then group0 mode else 1 := by cases a <;> simp [A,g0]
  have vB : ∏ p∈B,beta p = if b then (256/223:ℚ) else 1 := by cases b <;> simp [B,g1]
  have vC : ∏ p∈C,beta p = if c then group2 mode else 1 := by cases c <;> simp [C,g2]
  have h := prod_le_prod_of_subset_of_one_le full (fun p _ => beta_nonneg p)
    (fun p _ _ => beta_one_le p)
  rw [prod_union d,prod_union (dAB.mono subA subB),vA,vB,vC] at h
  exact h

private def modeExtra (mode : Mode) (P : Finset ℕ) : Prop :=
  match mode with
  | .six => True
  | .with607 => 607∈P
  | .with991 => 991∈P

private theorem selected_groups {P T : Finset ℕ} (mode : Mode)
    (sub : T⊆P)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆P)
    (extra : modeExtra mode P)
    (edge : ∀ p∈P, ∀ q∈P, q<193 → q∣p+1 → (q∈T ↔ p∈T)) :
    let a := decide (3∉T)
    let b := decide (7∉T)
    let c := decide (31∉T)
    mass mode a b c ≤ ∏ p∈P\T,beta p ∧
      mass mode (!a) (!b) (!c) ≤ ∏ p∈T,beta p := by
  classical
  let U := P\T
  have h3 := known (by decide : 3∈({3,5,7,19,31,223}:Finset ℕ))
  have h5 := known (by decide : 5∈({3,5,7,19,31,223}:Finset ℕ))
  have h7 := known (by decide : 7∈({3,5,7,19,31,223}:Finset ℕ))
  have h19 := known (by decide : 19∈({3,5,7,19,31,223}:Finset ℕ))
  have h31 := known (by decide : 31∈({3,5,7,19,31,223}:Finset ℕ))
  have h223 := known (by decide : 223∈({3,5,7,19,31,223}:Finset ℕ))
  have e35 := edge 5 h5 3 h3 (by decide) (by decide)
  have e519 := edge 19 h19 5 h5 (by decide) (by decide)
  have e7223 := edge 223 h223 7 h7 (by decide) (by decide)
  have data0 : ∀p∈firstGroup mode, p∈P ∧ (p∈T ↔ 3∈T) := by
    intro p hp
    cases mode
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
      · exact ⟨extra,(edge 607 extra 19 h19 (by decide) (by decide)).symm.trans
          (e519.symm.trans e35.symm)⟩
    · simp only [firstGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨h3,Iff.rfl⟩
      · exact ⟨h5,e35.symm⟩
      · exact ⟨h19,e519.symm.trans e35.symm⟩
  have data1 : ∀p∈middleGroup, p∈P ∧ (p∈T ↔ 7∈T) := by
    intro p hp
    simp only [middleGroup,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨h7,Iff.rfl⟩
    · exact ⟨h223,e7223.symm⟩
  have data2 : ∀p∈lastGroup mode, p∈P ∧ (p∈T ↔ 31∈T) := by
    intro p hp
    cases mode
    · simp only [lastGroup,mem_singleton] at hp
      subst p
      exact ⟨h31,Iff.rfl⟩
    · simp only [lastGroup,mem_singleton] at hp
      subst p
      exact ⟨h31,Iff.rfl⟩
    · simp only [lastGroup,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨h31,Iff.rfl⟩
      · exact ⟨extra,(edge 991 extra 31 h31 (by decide) (by decide)).symm⟩
  have outside {K : Finset ℕ} {p : ℕ} (data : ∀q∈K, q∈P ∧ (q∈T ↔ p∈T))
      (h : decide (p∉T)=true) : K⊆U := by
    intro q hq
    obtain ⟨hP,hT⟩ := data q hq
    exact mem_sdiff.mpr ⟨hP,fun hqT => (of_decide_eq_true h) (hT.mp hqT)⟩
  have inside {K : Finset ℕ} {p : ℕ} (data : ∀q∈K, q∈P ∧ (q∈T ↔ p∈T))
      (h : (!decide (p∉T))=true) : K⊆T := by
    have hp : p∈T := by
      by_contra hn
      simp [decide_eq_true hn] at h
    exact fun q hq => (data q hq).2.mpr hp
  exact ⟨selected_mass_le mode _ _ _ (outside data0) (outside data1) (outside data2),
    selected_mass_le mode _ _ _ (inside data0) (inside data1) (inside data2)⟩

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget
open Erdos1052ChargeWindow (Mode rho mass)

set_option maxHeartbeats 3000000 in
private theorem component_window {P T : Finset ℕ} {a e d : ℕ}
    (hP : ∀p∈P,p.Prime) (sub : T⊆P)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (hd : 0<d) (hdmax : d≤177) (hde : d≤e)
    (ET : (1+257^e)*(∏p∈T,(p+1)) =
      2^((∑p∈T,weight p)+1)*257^(e-d)*(∏p∈T,p)) :
    ((∏p∈P\T,beta p) < rho^d) ∧ ((∏p∈T,beta p)*rho^d ≤ 2) := by

  classical
  let U := P\T
  let A : ℚ := (2:ℚ)^a
  let M : ℚ := (257:ℚ)^(e-d)
  let J : ℚ := (257:ℚ)^d
  let K : ℚ := (256:ℚ)^d
  let B := ∏p∈T,beta p
  let F := ∏p∈U,beta p
  have hA : 0<A := by dsimp [A]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hJ : 0<J := by dsimp [J]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have eM : (257:ℚ)^e = J * M := by
    dsimp [J,M]
    rw [←pow_add,Nat.add_sub_of_le hde]
  have part : B*(1+(257:ℚ)^e) =
      (2:ℚ)^((∑p∈T,weight p)+1)*M := by
    have h := balance_ratio (fun p hp => hP p (sub hp)) ET
    simpa only [B,M,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      mul_comm (1+(257:ℚ)^e)] using h
  have hB1 : 1≤B := Finset.one_le_prod fun p _ => beta_one_le p
  have hB2 : B<2 :=
    (prod_le_prod_of_subset_of_one_le sub (fun p _ => beta_nonneg p)
      (fun p _ _ => beta_one_le p)).trans_lt (full_abundance hP E)
  have charge : (∑p∈T,weight p)=8*d :=
    Erdos1052DyadicCharge.charge hd hdmax hde hB1 hB2 part
  have partFixed : B*(1+J*M) = 2*K*M := by
    rw [charge,pow_succ',pow_mul,show (2:ℚ)^8=256 by norm_num] at part
    simpa only [eM,K] using part
  have setEq : U ∪ T = P := Finset.sdiff_union_of_subset sub
  have prodEq : ∏p∈P,beta p = F*B := by
    change ∏p∈P,beta p = (∏p∈U,beta p)*(∏p∈T,beta p)
    rw [←setEq,prod_union Finset.sdiff_disjoint]
  have all : (A+1)*(1+J*M)*(F*B) = 2*A*(J*M) := by
    have h := balance_ratio hP E
    rw [prodEq] at h
    simpa only [A,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      pow_succ',mul_assoc,eM] using h
  have exactU : K*((A+1)*F) = A*J := by
    apply mul_right_cancel₀ hM.ne'
    apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
    calc
      _ = ((A+1)*F)*(2*K*M) := by ring
      _ = (A+1)*(1+J*M)*(F*B) := by rw [← partFixed]; ring
      _ = 2*A*(J*M) := all
      _ = _ := by ring
  have Flt : F < (257/256:ℚ)^d := by
    rw [div_pow]
    change F<J/K
    by_contra! h
    have h1 := (div_le_iff₀ hK).mp h
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0≤A+1)
    nlinarith
  refine ⟨Flt,?_⟩
  have hprod : B*J*M ≤ 2*K*M := by nlinarith only [partFixed,hB1]
  have hcancel : B*J ≤ 2*K := (mul_le_mul_iff_left₀ hM).mp hprod
  rw [rho, div_pow, ← mul_div_assoc, div_le_iff₀ hK]
  exact hcancel

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

private noncomputable def repeatedDescendants (P : Finset ℕ) (e : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fromRepeatedSeed P e)

open Erdos1052ChargeWindow (Mode rho mass)

private def BinaryAllocation (P : Finset ℕ) (e : ℕ) : Prop :=
  let T := repeatedDescendants P e
  let d := 1 + ∑ p∈P\T, (p+1).factorization 257
  (d≤177 → d=44 ∨ d=134 ∨ d=142) ∧
  (607∈P → 178≤d) ∧
  (991∈P → d≤177 → d=44 ∧ 3∈T ∧ 7∉T ∧ 31∉T)

set_option maxRecDepth 768 in
private theorem balance_allocation {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) =
      2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (he32 : e%32=0)
    (hSeed : (2^a+1).factorization 257=1)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆P) : BinaryAllocation P e := by
  classical
  let C := 1+257^e
  let T := repeatedDescendants P e
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift, _, unique, _, _, _, root, _⟩ := facts primeP core E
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
  have dpos : 0<d := by dsimp [d]; omega
  have de : d≤e := by dsimp [d]; omega
  have val : (∑p∈T,(p+1).factorization 257)=e-d := by dsimp [d]; omega
  rw [val] at hgroup
  have connected (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (hsmall : q<193)
      (hd : q∣p+1) : q∈T ↔ p∈T := by
    constructor
    · intro hqT
      rcases hin hqT with hseed | ⟨r,hr,hdiv⟩
      · have bad := repeated_seed_root_large (hP q hq).1 (hP q hq).2.1 he32 hseed
        omega
      · have eq := unique q (hP q hq).1 (hP q hq).2.1 (excl (hP q hq).2.2)
          r (sub hr) p hp hdiv hd
        exact eq ▸ hr
    · intro hpT
      exact hShift hpT hq hd
  let aSide := decide (3∉T)
  let bSide := decide (7∉T)
  let cSide := decide (31∉T)
  have consider (mode : Mode) (extra : modeExtra mode P) (hmax : d≤177) :=
    let bounds := component_window (fun p hp => (hP p hp).1) sub E dpos hmax de hgroup
    let groupBounds := selected_groups mode sub known extra connected
    Erdos1052ChargeWindow.classify mode aSide bSide cSide dpos hmax
      (groupBounds.1.trans_lt bounds.1) ((mul_le_mul_of_nonneg_right groupBounds.2
        (pow_nonneg (by norm_num [rho]) d)).trans bounds.2)
  change (d≤177 → d=44 ∨ d=134 ∨ d=142) ∧
    (607∈P → 178≤d) ∧ (991∈P → d≤177 → d=44 ∧ 3∈T ∧ 7∉T ∧ 31∉T)
  refine ⟨?_,?_,?_⟩
  · intro hmax
    rcases consider .six trivial hmax with ca|cb|cc
    · exact Or.inl ca.1
    · exact Or.inr (Or.inl cb.1)
    · exact Or.inr (Or.inr cc.1)
  · intro h607
    by_contra! h
    exact consider .with607 h607 (by omega)
  · intro h991 hmax
    obtain ⟨d44,a0,b1,c1⟩ := consider .with991 h991 hmax
    have h3 : 3∈T := by
      by_contra hn
      change decide (3∉T)=false at a0
      exact (by decide : true ≠ false) ((decide_eq_true hn).symm.trans a0)
    exact ⟨d44,h3,of_decide_eq_true b1,of_decide_eq_true c1⟩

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

end Erdos1052DonorBudget

namespace Erdos1052DonorBudget

private theorem registered_allocation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he32 : n.factorization 257%32=0) (ha : padicValNat 2 n%16=8)
    (known : ({3,5,7,19,31,223}:Finset ℕ)⊆n.primeFactors) :
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r∈({257}:Finset ℕ))
    BinaryAllocation P e := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hsimple
  have hzpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := hz.factorization_pos_of_dvd hn.2.ne' hzn
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ))
  have prs (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p hp).1,(hP p hp).2,fun h => (mem_filter.mp hp).2 (mem_singleton.mpr h)⟩
  have hsix : ({3,5,7,19,31,223}:Finset ℕ)⊆P := by
    intro p hp
    have test : ∀ q∈({3,5,7,19,31,223}:Finset ℕ), q≠2 ∧ q≠257 := by decide
    obtain ⟨h2,hz⟩ := test p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h2,known hp⟩,fun h => hz (mem_singleton.mp h)⟩
  exact balance_allocation prs E he he32 (binary_seed_valuation hP E ha) hsix

end Erdos1052DonorBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2

open Erdos1052DonorBudget (repeatedDescendants registered_allocation)

private def Case (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) ∧
    n.factorization 257 % 32 = 0 ∧ padicValNat 2 n % 16 = 8 ∧
    24 ≤ padicValNat 2 n ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ ¬13∣n ∧ 19∣n

private def ForcedSupport (n : ℕ) : Prop := 31∣n ∧ 223∣n ∧ (607∣n ∨ 991∣n)

private noncomputable def simpleSupport (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257}:Finset ℕ)

private noncomputable def repeatedSide (n : ℕ) : Finset ℕ :=
  repeatedDescendants (simpleSupport n) (n.factorization 257)

private noncomputable def allocationIndex (n : ℕ) : ℕ :=
  1 + ∑ p ∈ simpleSupport n \ repeatedSide n, (p+1).factorization 257

/-- Obtain the fixed low-prime support and the two alternatives for 19 or 31. -/
private theorem fixed_membership {n : ℕ} (hn : n≠0)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n) (h223 : 223∣n) :
    ({3,5,7,19,31,223}:Finset ℕ)⊆n.primeFactors := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact Nat.mem_primeFactors.mpr ⟨by norm_num,by assumption,hn⟩

private theorem simple_mem {p n : ℕ} (hp : p.Prime) (h2 : p≠2) (h257 : p≠257)
    (hn : n≠0) (hd : p∣n) : p∈simpleSupport n :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩⟩,
    fun h => h257 (Finset.mem_singleton.mp h)⟩

def H1 : Prop := ∀ n : ℕ, Case n → ForcedSupport n

/-- Bound the exponent when at least 177 factors of 257 come from the binary side. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Case n → ForcedSupport n → 178 ≤ allocationIndex n → padicValNat 2 n ≤ A

/-- Bound the exponent in the only smaller possible allocation. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Case n →
    31∣n → 223∣n → 991∣n → ¬607∣n → allocationIndex n = 44 →
    3∈repeatedSide n → 7∉repeatedSide n → 31∉repeatedSide n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H2 := by
  intro force large small
  obtain ⟨L,hL⟩ := large
  obtain ⟨S,hS⟩ := small
  refine ⟨max L S,?_⟩
  intro n hn hs he ha h24 h3 h5 h7 h13 h19
  have hc : Case n := ⟨hn,hs,he,ha,h24,h3,h5,h7,h13,h19⟩
  have hf := force n hc
  by_cases largeIndex : 178≤allocationIndex n
  · exact (hL n hc hf largeIndex).trans (le_max_left L S)
  obtain ⟨h31,h223,hbranch⟩ := hf
  have known := fixed_membership hn.2.ne' h3 h5 h7 h19 h31 h223
  have halloc := registered_allocation hn hs he ha known
  change (allocationIndex n≤177 → allocationIndex n=44 ∨ allocationIndex n=134 ∨ allocationIndex n=142) ∧
    (607∈simpleSupport n → 178≤allocationIndex n) ∧
    (991∈simpleSupport n → allocationIndex n≤177 →
      allocationIndex n=44 ∧ 3∈repeatedSide n ∧ 7∉repeatedSide n ∧ 31∉repeatedSide n) at halloc
  have h607 : ¬607∣n := fun h => largeIndex
    (halloc.2.1 (simple_mem (by norm_num) (by decide) (by decide) hn.2.ne' h))
  have h991 := hbranch.resolve_left h607
  obtain ⟨d44,t3,o7,o31⟩ := halloc.2.2
    (simple_mem (by norm_num) (by decide) (by decide) hn.2.ne' h991) (by omega)
  exact (hS n hc h31 h223 h991 h607 d44 t3 o7 o31).trans (le_max_right L S)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2
