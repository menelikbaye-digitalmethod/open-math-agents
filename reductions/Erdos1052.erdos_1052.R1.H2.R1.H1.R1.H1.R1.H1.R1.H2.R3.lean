import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @drdedge

/-! The balanced support forced by 13, 1291 and 10663 cannot be completed
when the exponent of 2 is at least 30. The known factors 547, 137 and 23
come from 3^7+1. Cancelling the full thirteen-prime set leaves the odd
factor 3*13*1291*10663, which is squarefree. Each of these four primes
therefore supplies at most one terminal. A finite check bounds the terminal
weights, and the Graham tail bound handles the remaining Mersenne terminals.

The exact near equality is recorded in Left to Solve note #206797. Note
#210314 gives a lower bound on the first extra prime. This proof derives
the bounds it needs directly and uses the path lemmas from the ancestor. -/

namespace NearSupportCheck
open Finset

/-- The shape of a first new uncharged prime below 2^24 leaves eleven
numerical candidates. Each has an explicit proper prime divisor. -/
theorem first_new {q k u : ℕ}
    (hp : q.Prime) (big : 1130000 ≤ q) (res : q%3 = 1)
    (hu : u ∈ (({13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i)))
    (eq : q+1 = 2^k*u) : 2^24 ≤ q := by
  by_contra! small
  have pos : 0<u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [e] at eq
  have kb : k<25 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right (by decide : 0<2) h
    have t : 2^k ≤ 2^k*u := Nat.le_mul_of_pos_right _ pos
    norm_num at pow small
    omega
  let allowed := (({13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i))
  let candidates : Finset ℕ := {2097151,8388607,1703935,6815743,2643967,10575871,1364863,5459455,2148223,8592895,4435807}
  have enumeration : ∀ j : Fin 25, ∀ x ∈ allowed,
      let y := 2^(j:ℕ)*x-1
      1130000 ≤ y → y<2^24 → y%3 = 1 → y ∈ candidates := by decide +kernel
  have compos : ∀ y ∈ candidates, ¬Nat.Prime y := by
    intro y hy
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have eq' : 2^k*u-1 = q := by omega
  have enumerated := enumeration ⟨k,kb⟩ u hu
  dsimp only at enumerated
  rw [eq'] at enumerated
  exact compos q (enumerated big small res) hp

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

lemma strip_profile {a : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*∏ p ∈ P,p)
    (sub : ({5,7,11,13,17,19,23,31,43,137,547,1291,10663}:Finset ℕ) ⊆ P) :
    let Q := P \ {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
    (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏ p ∈ Q,p := by
  intro Q
  let I : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
  have e := balance
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at e
  change (2^a+1)*(1+3^7)*((∏ p ∈ Q, (p+1))*(∏p ∈ I, (p+1))) = 2^(a+1)*3^7*((∏p ∈ Q,p)*(∏p ∈ I,p)) at e
  have t : (∏p ∈ I, (p+1)) = 102213723978557722460160 := by decide +kernel
  have u : (∏p ∈ I,p) = 51130275705355694642795 := by decide +kernel
  rw [t,u] at e
  apply Nat.eq_of_mul_eq_mul_left (n:=208284359485920795) (by decide)
  linear_combination e

lemma outer_floor {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {q : ℕ} (hq : q ∈ Q) : 1130000 ≤ q := by
  have pos : 0 < ∏ p ∈ Q.erase q,p := Finset.prod_pos (fun i hi => (pr i (Finset.mem_of_mem_erase hi)).1.pos)
  have le : ∏ p ∈ Q.erase q,p ≤ ∏ p ∈ Q.erase q, (p+1) :=
    Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  rw [← Finset.mul_prod_erase Q (fun p : ℕ => p+1) hq,←Finset.mul_prod_erase Q (fun p : ℕ => p) hq,pow_succ] at E
  have v : (2^a * (1073741824*(q+1))) * (∏p ∈ Q.erase q,p) ≤ 
      (2^a * (2*536871387*q)) * (∏p ∈ Q.erase q,p) := by
    calc
      _ ≤ ((2^a+1)*1073741824*(q+1)) * (∏p ∈ Q.erase q, (p+1)) :=
        Nat.mul_le_mul (by nlinarith) le
      _ = _ := by linear_combination E
  have t := Nat.le_of_mul_le_mul_right v pos
  have u := Nat.le_of_mul_le_mul_left t (by positivity)
  omega

/-- The residual odd kernel is squarefree and is disjoint from the simple primes. -/
lemma endpoint_unique {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {c : ℕ} (hc : c ∈ ({3,13,1291,10663}:Finset ℕ)) :
    (¬ c*c ∣ ∏p ∈ Q, (p+1)) ∧ 
    (∀q ∈ Q,∀r ∈ Q,c ∣ q+1 → c ∣ r+1 → q = r) := by
  have cp : c.Prime := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> norm_num
  have bounds : c ≠ 2 ∧ c<1130000 := by
    simp only [mem_insert,mem_singleton] at hc; omega
  have co : c.Coprime ((2^(a+1))*(∏p ∈ Q,p)) :=
    (((Nat.coprime_primes cp Nat.prime_two).mpr bounds.1).pow_right _).mul_right
      (Nat.coprime_prod_right_iff.mpr (fun p hp => (Nat.coprime_primes cp (pr p hp).1).mpr
        (by have t := outer_floor pr E hp; clear * - bounds t; omega)))
  have no : ¬ c*c ∣ 536871387 := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  have sq : ¬ c*c ∣ ∏p ∈ Q, (p+1) := by
    intro d
    have all := d.trans (dvd_mul_left (∏ p ∈ Q, (p+1)) ((2^a+1)*1073741824))
    rw [E,mul_right_comm (2^(a+1))] at all
    exact no ((co.mul_left co).dvd_of_dvd_mul_left all)
  refine ⟨sq,?_⟩
  intro q hq r hr dq dr
  by_contra ne
  have sub : ({q,r}:Finset ℕ) ⊆ Q := by simp [insert_subset_iff,hq,hr]
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  rw [prod_pair ne] at both
  exact sq ((mul_dvd_mul dq dr).trans both)

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

-- If the odd part uses 3, this finite search bounds the whole path weight.
lemma charged_floor {q k u : ℕ} (hp : q.Prime) (floor : 1130000 ≤ q)
    (hu : u ∈ (({3,13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i)))
    (eq : q+1 = 2^k*u) : 4094591 ≤ q := by
  by_contra! small
  have pos : 0<u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [e] at eq
  have kb : k<22 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right (by decide : 0<2) h
    have t := Nat.le_mul_of_pos_right (2^k) pos
    norm_num at pow
    omega
  let A := (({3,13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i))
  let C : Finset ℕ := {1277951,1321983,1364863,1572863,1611167,1663427,1703935,1982975,2047295,2097151,2148223,2217903,2555903,2643967,2729727,3145727,3222335,3326855,3407871,3965951}
  have sieve : ∀ j : Fin 22, ∀ x ∈ A, let y := 2^(j:ℕ)*x-1
      1130000 ≤ y → y<4094591 → y ∈ C := by decide +kernel
  have composite : ∀ p ∈ C, ¬Nat.Prime p := by
    intro p h
    simp only [C,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have e := sieve ⟨k,kb⟩ u hu
  dsimp only at e
  rw [show 2^k*u-1 = q by omega] at e
  exact composite q (e floor small) hp

lemma leaf_arithmetic {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏p ∈ Q,(p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {q : ℕ} (hq : q ∈ Q)
    (leaf : ∀c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3,13,1291,10663}:Finset ℕ)) :
    (4094591 ≤ q) ∧ (¬3 ∣ q+1 → 2^24 ≤ q ∧ 
      ((∃k : ℕ,q+1 = 2^k) ∨ ∃c ∈ ({13,1291,10663}:Finset ℕ),c ∣ q+1)) := by
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1 ≠ 0 by omega)
  have du : u ∣ q+1 := eq ▸ dvd_mul_left _ _
  have excl : ¬2 ∣ u := odd.not_two_dvd_nat
  have inc : u.primeFactors ⊆ ({3,13,1291,10663}:Finset ℕ) := by
    intro c hc
    obtain ⟨cp,dc,_⟩ := Nat.mem_primeFactors.mp hc
    exact leaf c cp (fun e => excl (e ▸ dc)) (dc.trans du)
  have sq : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro c cp dd
    have d : c ∣ u := (dvd_mul_right _ _).trans dd
    have cu := Nat.mem_primeFactors.mpr ⟨cp,d,fun z => excl (by rw [z]; exact dvd_zero _)⟩
    exact (endpoint_unique pr E (inc cu)).1 ((dd.trans du).trans (Finset.dvd_prod_of_mem (fun p => p+1) hq))
  have shape {B : Finset ℕ} (ss : u.primeFactors ⊆ B) :
      u ∈ B.powerset.image (fun t => ∏ i ∈ t,i) :=
    mem_image.mpr ⟨_,mem_powerset.mpr ss,Nat.prod_primeFactors_of_squarefree sq⟩
  have f := outer_floor pr E hq
  refine ⟨charged_floor (pr q hq).1 f (shape inc) eq,?_⟩
  intro h3
  have inc' : u.primeFactors ⊆ ({13,1291,10663}:Finset ℕ) := by
    intro c hc
    rcases mem_insert.mp (inc hc) with e|h
    · exact (h3 (e ▸ (Nat.dvd_of_mem_primeFactors hc).trans du)).elim
    · exact h
  have q3 : q ≠ 3 := by omega
  have nd : ¬3 ∣ q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp d).symm
  refine ⟨first_new (pr q hq).1 f (by clear * - h3 nd; omega) (shape inc') eq,?_⟩
  by_cases hu : u = 1
  · exact Or.inl ⟨k,by simpa [hu] using eq⟩
  · have hc := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hu,Nat.minFac_dvd u,fun z => excl (by rw [z]; exact dvd_zero _)⟩
    exact Or.inr ⟨_,inc' hc,(Nat.minFac_dvd u).trans du⟩

lemma high_mersenne {q k : ℕ} (hp : q.Prime) (eq : q+1 = 2^k) (floor : 2^24 ≤ q) : 536870911 ≤ q := by
  have large : 25 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ 24 by omega)
    omega
  have kp : k.Prime := (Nat.prime_of_pow_sub_one_prime (by omega : k ≠ 1)
    (show (2^k-1).Prime by rwa [←eq, Nat.add_sub_cancel])).2
  have more : 29 ≤ k := by by_contra! h; interval_cases k <;> norm_num at kp
  have := Nat.pow_le_pow_right (by decide : 0<2) more
  norm_num at this
  omega

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- No completion of the residual balance can occur once the dyadic exponent
is at least 30. The three odd endpoints and the single available factor of
three bound all finite-chain contributions. -/
theorem no_residual {a : ℕ} {Q : Finset ℕ} (ha : 30 ≤ a)
    (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏p ∈ Q,(p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p) : False := by
  classical
  let N : Finset ℕ := {3,13,1291,10663}
  let F : Finset ℕ := {13,1291,10663}
  let w := fun p : ℕ => ((p:ℚ)+1)/(p-1)
  have hk : ∀c : ℕ, c.Prime → c ∣ 536871387 → c ∈ N := by
    intro c hp d
    rw [show 536871387 = 3*(13*(1291*10663)) by decide] at d
    simp only [N,mem_insert,mem_singleton]
    rcases hp.dvd_mul.mp d with h | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    rcases hp.dvd_mul.mp d with h | d
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    rcases hp.dvd_mul.mp d with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
  obtain ⟨L,sub,leaf,lower⟩ := master_gen pr hk (by decide) E w
    (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun p _ c _ _ _ ne => (ne rfl).elim)
  have geom (p) (hp : p ∈ L) := leaf_arithmetic pr E (sub hp) (leaf p hp)
  have non (p) (hp : p ∈ L) : 0 ≤ w p := B_nonneg (pr p (sub hp)).1.one_le
  let S := L.filter (fun p => 3 ∣ p+1)
  let T := L.filter (fun p => ¬3 ∣ p+1)
  let M := T.filter (fun p => ∃ k : ℕ,p+1 = 2^k)
  let B := T.filter (fun p => ¬ ∃ k : ℕ,p+1 = 2^k)
  have memS {p} (hp:p ∈ S) := (mem_filter.mp hp : p ∈ L ∧ 3 ∣ p+1)
  have memT {p} (hp:p ∈ T) := (mem_filter.mp hp : p ∈ L ∧ ¬3 ∣ p+1)
  have memM {p} (hp:p ∈ M) := (mem_filter.mp hp : p ∈ T ∧ ∃ k : ℕ,p+1 = 2^k)
  have memB {p} (hp:p ∈ B) := (mem_filter.mp hp : p ∈ T ∧ ¬∃ k : ℕ,p+1 = 2^k)
  have sizeS : S.card ≤ 1 := Finset.card_le_one.mpr (fun q hq r hr =>
    (endpoint_unique pr E (c:=3) (by decide)).2 q (sub (memS hq).1) r (sub (memS hr).1) (memS hq).2 (memS hr).2)
  have sBound : ∏p ∈ S,w p ≤ (4094592:ℚ)/4094590 := by
    have t := prod_le_pow_of_card (β:=w) (by norm_num : (1:ℚ) ≤ 4094592/4094590)
      (S:=S) (fun p hp => ⟨non p (memS hp).1,
        by simpa [w] using ((B_anti (by decide : 2 ≤ 4094591) (geom p (memS hp).1).1).trans (by norm_num : _ ≤ (4094592:ℚ)/4094590))⟩) sizeS
    simpa using t
  have suppliers (p) (hp:p ∈ B) : ∃c ∈ F,c ∣ p+1 := by
    obtain ⟨ht,nm⟩ := memB hp
    exact ((geom p (memT ht).1).2 (memT ht).2).2.resolve_left nm
  let child (p : ℕ) := if h : p ∈ B then (suppliers p h).choose else 0
  have ds (p) (h:p ∈ B) : child p ∈ F ∧ child p ∣ p+1 := by simpa [child,h] using (suppliers p h).choose_spec
  have sizeB : B.card ≤ 3 := by
    have inj := Finset.card_le_card_of_injOn (s:=B) (t:=F) child (fun q hq => (ds q hq).1) (by
      intro q hq r hr eq
      have fact : child q ∈ ({3,13,1291,10663}:Finset ℕ) := mem_insert_of_mem (ds q hq).1
      exact (endpoint_unique pr E fact).2 q (sub (memT (memB hq).1).1) r (sub (memT (memB hr).1).1)
        (ds q hq).2 (eq ▸ (ds r hr).2))
    exact inj.trans (by decide)
  have bBound : ∏p ∈ B,w p ≤ ((16777217:ℚ)/16777215)^3 := by
    apply prod_le_pow_of_card (by norm_num) _ sizeB
    intro p hp
    have t := memT (memB hp).1
    exact ⟨non p t.1,(B_anti (by decide : 2 ≤ 2^24) ((geom p t.1).2 t.2).1).trans (by norm_num)⟩
  have mBound : ∏p ∈ M,w p ≤ (536870912:ℚ)/536870908 := by
    refine (tail_bound M.card M 536870911 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro q hq
      obtain ⟨ht,k,eq⟩ := memM hq
      have t := memT ht
      exact high_mersenne (pr q (sub t.1)).1 eq ((geom q t.1).2 t.2).1
    · intro p hp q hq lt
      obtain ⟨i,hi⟩ := (memM hp).2
      obtain ⟨j,hj⟩ := (memM hq).2
      have e : i<j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have t := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
      rw [pow_succ,←hi,←hj] at t
      omega
  have split1 : (∏p ∈ S,w p)*(∏p ∈ T,w p)=∏p ∈ L,w p := prod_filter_mul_prod_filter_not .. 
  have split2 : (∏p ∈ M,w p)*(∏p ∈ B,w p)=∏p ∈ T,w p := prod_filter_mul_prod_filter_not .. 
  have sm0 : (0:ℚ) ≤ ∏p ∈ M,w p := prod_nonneg fun p hp => non p (memT (memM hp).1).1
  have sb0 : (0:ℚ) ≤ ∏p ∈ B,w p := prod_nonneg fun p hp => non p (memT (memB hp).1).1
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
  have delt := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^30) pw
  rw [←split1,←split2] at lower
  have bound := mul_le_mul sBound (mul_le_mul mBound bBound sb0 (by norm_num)) (mul_nonneg sm0 sb0) (by norm_num)
  have combined := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right delt (1:ℚ))
      (show 0 ≤ (1073741824:ℚ)/536871387 by norm_num)) bound
      (mul_nonneg (prod_nonneg (fun p hp => non p (memS hp).1)) (mul_nonneg sm0 sb0)) (by norm_num)
  have impossible := lower.trans combined
  norm_num at impossible

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem incompatible_endpoints {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (seven : n.factorization 3 = 7) (large : 30 ≤ padicValNat 2 n)
    (h13 : 13 ∣ n) (h1291 : 1291 ∣ n) (h10663 : 10663 ∣ n) : False := by
  have nn : n ≠ 0 := perfect.2.ne'
  have simple : ∀r ∈ n.primeFactors,r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2 ≤ n.factorization r := fun g => r3 ((kernel r).mp ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^n.factorization 2+1)*(1+3^7)*(∏p ∈ P,(p+1)) = 2^(n.factorization 2+1)*3^7*∏p ∈ P,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have direct {q : ℕ} (pq:q.Prime) (d:q ∣ n) (n2:q ≠ 2) (n3:q ≠ 3) : q ∈ P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pq,d,nn⟩⟩,by simpa using n3⟩
  have down {p q : ℕ} (pP:p ∈ P) (pq:q.Prime) (n2:q ≠ 2) (n3:q ≠ 3) (d:q ∣ p+1) : q ∈ P :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p13 := direct (by norm_num) h13 (by decide) (by decide)
  have p1291 := direct (by norm_num) h1291 (by decide) (by decide)
  have p10663 := direct (by norm_num) h10663 (by decide) (by decide)
  have p547 : 547 ∈ P := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p31 := down (q:=31) p10663 (by norm_num) (by decide) (by decide) (by decide)
  have p43 := down (q:=43) p10663 (by norm_num) (by decide) (by decide) (by decide)
  have p11 := down (q:=11) p43 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
  have sub : I ⊆ P := by simp [I,insert_subset_iff,p5,p7,p11,p13,p17,p19,p23,p31,p43,p137,p547,p1291,p10663]
  rw [←Nat.factorization_def n Nat.prime_two] at large
  exact no_residual large (fun p h => hp p (Finset.mem_sdiff.mp h).1) (strip_profile E sub)

end NearSupportCheck

namespace SevenFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem seed_leaves {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((K':ℚ)/K)*(∏q ∈ L, (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
  classical
  have noFeed := (facts hP hK E).2.2.2.1 s (hP s hs).1 (hP s hs).2 hsN hseed
  refine master_gen hP hK hK0 E (fun q : ℕ => if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ?_ ?_
  · intro q hq
    have hb := one_add_le_B (hP q hq).1.two_le
    by_cases he : q=s
    · simpa [he] using (show 1+1/(q:ℚ) ≤ 1+1/(q:ℚ) ∧
          1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨le_rfl,hb⟩)
    · simpa [he] using (show 1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) ∧
          ((q:ℚ)+1)/((q:ℚ)-1) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨hb,le_rfl⟩)
  · intro q hq d hd hdq _ hne
    by_cases he : d=s
    · subst d
      exact (noFeed q hq hdq).elim
    · exact (hne (by simp [he])).elim

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

/-- At any prefix, the remaining forest must supply at least this additive deficit. -/
theorem forest_gap {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1)
    (ha100 : 100 ≤ a) (hx1 : ((K':ℚ)/K)/2 ≤ 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      1-((K':ℚ)/K)/2-1/(2:ℚ)^100 ≤
        ∑q∈L,(if q=s then 1/(q:ℚ) else 2/((q:ℚ)-1)) := by
  obtain ⟨L,hLP,hshape,lower⟩ := seed_leaves hP hK hK0 E hs hsN hseed
  refine ⟨L,hLP,hshape,?_⟩
  let x : ℚ := ((K':ℚ)/K)/2
  let d : ℚ := 1/(2:ℚ)^a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hw (q) (hq:q∈L) : 1 ≤ (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) := by
    have pos : 0 ≤ 1/(q:ℚ) := by positivity
    have v : (1:ℚ) ≤ 1+1/(q:ℚ) := by linarith
    by_cases e:q=s
    · simpa [e] using v
    · simpa [e] using v.trans (one_add_le_B (hP q (hLP hq)).1.two_le)
  have hn : 1 ≤ ((1+d)*x)*(∏q∈L,(if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
    dsimp [d,x]
    linarith only [lower]
  have gap := gap_of_prod hw (mul_nonneg (by linarith : 0≤1+d) hx0) hn
  have hd : d ≤ 1/(2:ℚ)^100 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha100)
  have err := (mul_le_of_le_one_right hd0 hx1).trans hd
  have g : 1 - x - 1/(2:ℚ)^100 ≤ ∑q∈L,((if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))-1) := by
    change d*x ≤ _ at err
    linarith only [gap,err]
  convert g using 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e:q=s
  · simp [e]
  · simp only [if_neg e]
    have qt : (2:ℚ)≤q := by exact_mod_cast (hP q (hLP hq)).1.two_le
    have nz : (q:ℚ)-1≠0 := by linarith
    field_simp [nz] <;> ring

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SevenFrontier

namespace SevenFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
/-- The exact hypotheses of H3, together with a positive dyadic exponent,
    force this initial state of the search, including a large reserved prime. -/
theorem initial_state {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (seven : n.factorization 3=7) (high : 1048576∣padicValNat 2 n)
    (apos : 0 < padicValNat 2 n) :
    let a := padicValNat 2 n
    100 ≤ a ∧ ∃ (P : Finset ℕ) (s : ℕ),
      (∀p∈P,p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)) ∧
      s ∈ P ∧ s ∣ 2^a+1 ∧ s%3=2 ∧ s%2097152=1 ∧ 2097153 ≤ s ∧
      (2^a+1)*256*(∏p∈P,(p+1)) = 2^(a+1)*243*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two] at high apos ⊢
  let a := n.factorization 2
  change 1048576∣a at high
  change 0<a at apos
  obtain ⟨m,hm⟩ := high
  have large : 100≤a := by omega
  refine ⟨large,?_⟩
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^a+1)*(1+3^7)*(∏p∈Q,(p+1))=2^(a+1)*3^7*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p547 : 547∈Q := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {23,137,547}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p547,p137,p23]
  have balance : (2^a+1)*256*(∏q∈P,(q+1)) = 2^(a+1)*243*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^7)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^7*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=1814976 := by decide +kernel
    have vb : (∏q∈I,q)=1723597 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=15512373) (by decide)
    linear_combination E
  have ev : a = 2*(524288*m) := by omega
  have modThree : (2^a+1)%3=2 := by
    rw [ev,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨s,ps,ds,rs⟩ := exists_prime_mod3 _ modThree
  have s2 : s≠2 := by
    rintro rfl
    have dt : 2∣2^a := dvd_pow_self 2 (by omega)
    omega
  have ds' : s ∣ (2^m)^(2^20)+1 := by
    simpa [←pow_mul,hm,Nat.mul_comm] using ds
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt ps s2 ds'
  norm_num at hj
  have sp := ps.two_le
  have sf : 2097153 ≤ s := by clear * - sp hj; omega
  have sQ := F.2.1 s ps s2 (by simp; clear * - sf; omega) ds
  have spP : s∈P := mem_sdiff.mpr ⟨sQ,by simp [I]; clear * - sf; omega⟩
  refine ⟨P,s,?_,spP,ds,rs,by clear * - hj; omega,sf,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end SevenFrontier

namespace SevenFrontier
open Finset


/-- Across an arbitrary selection of ordinary terminals, the seed uses one
    copy of 3 before any of the selected odd parts can be charged. -/
theorem budget {a c D s : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P.erase s) (term : ∀y∈T,∀q∈P,¬q∣y+1) :
    (∏y∈T,((y+1)/2^((y+1).factorization 2))) ∣ 3^c*(∏f∈X,f) := by
  classical
  let v := ∏y∈T,((y+1)/2^((y+1).factorization 2))
  have divshift (y : ℕ) : ((y+1)/2^((y+1).factorization 2)) ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P.erase s,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd (fun q : ℕ => (q+1)/2^((q+1).factorization 2)) (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d : 3*v ∣ ∏q∈P,(q+1) := by
    rw [←Finset.mul_prod_erase P (fun q => q+1) hs]
    exact Nat.mul_dvd_mul use3 h
  have d' := d.trans (dvd_mul_left (∏q∈P,(q+1)) ((2^a+1)*D))
  rw [E] at d'
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq : q∈P) : (3*v).Coprime q := by
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three (pr q hq).1).mpr
        (by have := (pr q hq).2; omega)
    · apply Nat.coprime_prod_left_iff.mpr
      intro y hy
      exact (((pr q hq).1.coprime_iff_not_dvd).mpr
        (fun d => term y hy q hq (d.trans (divshift y)))).symm
  have rem := ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d')
  have powCop : (3*v).Coprime (2^(a+1)) :=
    ((show Nat.Coprime 3 2 by decide).mul_left cop2).pow_right _
  have odd := powCop.dvd_of_dvd_mul_left rem
  rw [pow_succ] at odd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    (by simpa [mul_left_comm,mul_comm,mul_assoc,v] using odd)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

theorem next_ordinary {a c D s y : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (least : ∀q∈P,y≤q) :
    ∃ k j : ℕ, 1≤k ∧ j≤c ∧ y+1=2^k*3^j*(∏f∈X.filter (fun f => f∣y+1),f) := by
  have only : ({y}:Finset ℕ) ⊆ P.erase s := by
    simpa only [Finset.singleton_subset_iff,Finset.mem_erase] using And.intro ordinary hy
  have d := budget pr hs use3 E only (fun z hz => by
    have eq := Finset.mem_singleton.mp hz
    exact eq ▸ least_has_no_child pr hy least)
  have odd := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := odd; omega
  apply step_shape px x2 x3 even
  simpa using d

end SevenFrontier

namespace SevenFrontier
open Finset

/-- Removing a listed prime from the balance consumes its odd successor
    divisors and introduces that prime as a fresh endpoint. -/
theorem successor_balance {a c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    (2^a+1)*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^(a+1)*(3^(c-j+1)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^(c+1) = 3^j*3^(c-j+1) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

end SevenFrontier

namespace SevenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SevenFrontier

namespace SevenFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end SevenFrontier

namespace SevenFrontier
open Finset

/-- A distinguished prime either has the exact short shape tested by the
    generator, or exceeds six times the lower bound, minus one. -/
theorem seed_alternatives {a c D s m : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (x2 : 2∉X) (x3 : 3∉X) (hs : s∈P)
    (res : s%2097152=1) (mod3 : s%3=2) (floorP : ∀q∈P,m≤q)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    6*m ≤ s+1 ∨ ∃ j : ℕ,1≤j ∧ j≤c+1 ∧
      s+1=2*3^j*(∏f∈X.filter (fun f=>f∣s+1),f) := by
  classical
  have even : 2∣s+1 := by omega
  have div3 : 3∣s+1 := by omega
  by_cases child : ∃q∈P,q∣s+1
  · left
    obtain ⟨q,hq,dq⟩ := child
    have q2 : q≠2 := by have := (pr q hq).2; omega
    have q3 : q≠3 := by have := (pr q hq).2; omega
    have cp : q.Coprime (2*3) :=
      ((Nat.coprime_primes (pr q hq).1 Nat.prime_two).mpr q2).mul_right
        ((Nat.coprime_primes (pr q hq).1 Nat.prime_three).mpr q3)
    have dd : 2*3∣s+1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even div3
    have le := Nat.le_of_dvd (Nat.succ_pos s) (cp.mul_dvd_of_dvd_of_dvd dq dd)
    have := floorP q hq
    omega
  · right
    let t := (s+1)/2^((s+1).factorization 2)
    have dt : t∣s+1 := Nat.ordCompl_dvd _ _
    have no : ¬2∣t := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero s)
    have c2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm).pow_right (a+1)
    have cP : t.Coprime (∏q∈P,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((pr q hq).1.coprime_iff_not_dvd.mpr
        (fun d => child ⟨q,hq,d.trans dt⟩)).symm
    have d := (dt.trans (Finset.dvd_prod_of_mem (fun q=>q+1) hs)).mul_left ((2^a+1)*D)
    rw [E] at d
    have oddPart := c2.dvd_of_dvd_mul_left (cP.dvd_of_dvd_mul_right d)
    obtain ⟨k,j,kp,jb,eq⟩ := step_shape px x2 x3 even oddPart
    have k1 : k=1 := by
      by_contra! other
      have le : 2≤k := by omega
      have four : 4∣s+1 := eq ▸
        (((pow_dvd_pow 2 le).mul_right (3^j)).mul_right _)
      omega
    have j1 : 1≤j := by
      by_contra! none
      have j0 : j=0 := by omega
      rw [j0,k1,pow_one,pow_zero,mul_one] at eq
      rw [eq] at div3
      have hit := (Nat.prime_three.dvd_mul.mp div3).resolve_left (by decide)
      obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hit
      have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (px f (mem_filter.mp hf).1)).mp df
      exact x3 (f3 ▸ (mem_filter.mp hf).1)
    exact ⟨j,j1,jb,by simpa [k1] using eq⟩

end SevenFrontier

namespace SevenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end SevenFrontier

namespace SevenFrontier
open Finset

/-- A rational price for each endpoint and one for each remaining factor of
    three can exclude an entire suffix of possible least primes. -/
theorem exclude_by_price {a c D s e : ℕ} {P X : Finset ℕ} {cost : ℕ → ℚ} {rate seedCap : ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x3 : 3∉X)
    (apart : ∀q∈P,q∉X) (hs : s∈P) (seed : s∣2^a+1) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (large : 100≤a) (below : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (he : 2≤e) (expFloor : ∀q∈P,∀k:ℕ,q+1=2^k → e≤k)
    (cs : 1/(s:ℚ) ≤ seedCap) (pr0 : ∀f∈X,0≤cost f) (rate0 : 0≤rate)
    (cover : ∀q∈P, q≠s → (∀r∈P,¬r∣q+1) → (¬ ∃ k : ℕ, q+1=2^k) →
      2/((q:ℚ)-1) ≤ ((((q+1)/2^((q+1).factorization 2))).factorization 3:ℚ)*rate+
        ∑f∈X.filter (fun f=>f∣((q+1)/2^((q+1).factorization 2))),cost f)
    (tooSmall : seedCap+8/(3*((2:ℚ)^e-2))+((c:ℚ)*rate+∑f∈X,cost f) <
      1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100) : False := by
  classical
  let N := insert 3 X
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1, by have := (pr q hq).2; omega⟩
  have nk (p : ℕ) (hp : p.Prime) (d : p∣3^(c+1)*(∏f∈X,f)) : p∈N := by
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq hp (px q hq)).mp dq
      exact mem_insert_of_mem (eq ▸ hq)
  have positive : 0<3^(c+1)*(∏f∈X,f) := Nat.mul_pos (by positivity) (prod_pos fun f hf => (px f hf).pos)
  have out (q) (hq:q∈P) : q∉N := by
    exact fun h => (mem_insert.mp h).elim (by have := (pr q hq).2; omega) (apart q hq)
  obtain ⟨L,sub,leaf,gap⟩ := forest_gap pp nk positive balance hs (out s hs) seed large below
  let O := L.erase s
  let M := O.filter (fun q => ∃k:ℕ,q+1=2^k)
  let T := O.filter (fun q => ¬ ∃k:ℕ,q+1=2^k)
  have oP (q) (hq:q∈O) := sub (mem_of_mem_erase hq)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈O ∧ ¬ ∃k:ℕ,q+1=2^k)
  have tP : T⊆P.erase s := fun q h => mem_erase.mpr ⟨ne_of_mem_erase (ot q h).1,oP q (ot q h).1⟩
  have term (q) (hq:q∈T) (r) (hr:r∈P) (d:r∣q+1) : False :=
    out r hr (leaf q (mem_of_mem_erase (ot q hq).1) r (pp r hr).1 (pp r hr).2 d)
  have nz (q) (_:q∈T) : ((q+1)/2^((q+1).factorization 2))≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣((q+1)/2^((q+1).factorization 2)); rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (budget pr hs use3 balance tP term)
  let W := fun q : ℕ => 2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (c:ℚ)*rate+∑f∈X,cost f := by
    apply price_bound rate0 pr0 (fun q _ => Finset.filter_subset _ X)
      (fun f hf q hq r hr dq dr => one f hf q hq r hr (mem_filter.mp dq).2 (mem_filter.mp dr).2) charge
    intro q hq
    exact cover q (oP q (ot q hq).1) (ne_of_mem_erase (ot q hq).1) (term q hq) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := oP q qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈O,W q := sum_filter_add_sum_filter_not ..
  let v (q : ℕ) : ℚ := if q=s then 1/(q:ℚ) else W q
  have so : (∑q∈O,v q)=(∑q∈O,W q) := sum_congr rfl (fun q h=> by simp [v,ne_of_mem_erase h])
  have all : (∑q∈L,v q) ≤ seedCap + ∑q∈O,W q := by
    by_cases sl : s∈L
    · rw [←Finset.add_sum_erase L v sl]
      change v s + (∑q∈O,v q) ≤ _
      rw [so]
      exact add_le_add (by simpa [v] using cs) le_rfl
    · have oeq : O=L := Finset.erase_eq_of_notMem sl
      rw [←oeq,so]
      have z : 0≤1/(s:ℚ) := by positivity
      linarith
  change _ ≤ ∑q∈L,v q at gap
  linarith only [gap,all,split,mB,tB,tooSmall]

end SevenFrontier

namespace SevenFrontier
open Finset

/-- For a terminal, identify exactly the two resource coordinates used in
    the finite enumeration and bound the dyadic exponent by the window. -/
theorem terminal_coordinates {a c D s y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
    let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have mass := budget pr hs use3 balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : ((y+1)/2^((y+1).factorization 2)) = 3^j*(∏f∈U,f) := by
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (((y+1)/2^((y+1).factorization 2))).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

end SevenFrontier



namespace SevenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f)) :
    1≤(((y+1)/2^((y+1).factorization 2))).factorization 3 ∨ ∃f∈X,f∣((y+1)/2^((y+1).factorization 2)) := by
  have nz : ((y+1)/2^((y+1).factorization 2))≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣((y+1)/2^((y+1).factorization 2)); rw [eq]; exact dvd_zero _)
  have ne : ((y+1)/2^((y+1).factorization 2))≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*((y+1)/2^((y+1).factorization 2)) = y+1 at h
    simpa [eq] using h.symm
  let f := (((y+1)/2^((y+1).factorization 2))).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣((y+1)/2^((y+1).factorization 2)) := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

/-- Finite window checks and a single price for each out-of-window resource
    suffice for the universal terminal predicate in the pruning theorem. -/
theorem terminal_price_from_window {a c D s lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((((y+1)/2^((y+1).factorization 2))).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))),price f := by
  classical
  let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
  let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
  have st : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have ledger := budget pr hs use3 balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := terminal_coordinates pr px x2 x3 hs use3 balance hy ordinary terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

end SevenFrontier

namespace SevenFrontier
open Finset

set_option maxHeartbeats 1800000 in
theorem finite_cut {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ→ℚ} {rate : ℚ}
    (he : 2 ≤ e)
    (Hmin : 2 ≤ H)
    (affordable : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (charge_base : 2/((H:ℚ)-1) ≤ rate)
    (endpoint_base : ∀f∈X,2/((H:ℚ)-1) ≤ cost f)
    (noSmallMersenne : ∀k : Fin e,let q:=2^k.val-1
    q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ))
    (noSeed : ∀j : Fin (c+2),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
    1 ≤ j.val → z ≤ q → q ≤ H → q%2097152=1 → q.Prime → False)
    (priced : ∀k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U
    1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f)
    (close : (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) + (8:ℚ)/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*rate+∑f∈X,cost f) < 1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
    {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (allBig : ∀q∈P,z ≤ q) : False := by
  classical
  have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
  have px (q) (hq:q∈X) := (endpoints q hq).1
  have x2 : 2∉X := fun hx=>by have := (endpoints 2 hx).2.1; omega
  have x3 : 3∉X := fun hx=>by have := (endpoints 3 hx).2.1; omega
  have apart (q) (hq:q∈P) : q∉X := fun qx => (Nat.not_le_of_lt (above q hq)) (endpoints q qx).2.2
  have use3 : 3∣s+1 := by clear * - seed_mod; omega
  have expBound (q) (hq:q∈P) (k:ℕ) (eq:q+1=2^k) : e ≤ k := by
    by_contra! smaller
    have test := noSmallMersenne ⟨k,smaller⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    exact test.elim (Nat.not_lt_of_ge (allBig q hq))
      (fun h=>h.elim (fun np=>np (pr q hq).1) ((primes q hq).2.2))
  have sBound : max 2097153 (min H (6*z-1)) ≤ s := by
    apply max_le seed_floor
    rcases seed_alternatives pr px x2 x3 seed_mem seed_res seed_mod allBig balance with h|⟨j,jp,jc,sh⟩
    · exact (min_le_right _ _).trans (by omega)
    · by_contra! bad
      let U := X.filter (fun f=>f∣s+1)
      have eq : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
        change s+1=2*3^j*(∏f∈U,f) at sh
        dsimp only
        rw [pow_one,←sh]; omega
      have test := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
      dsimp only at test
      dsimp only at eq
      rw [eq] at test
      exact test jp (allBig _ seed_mem) (bad.le.trans (min_le_left _ _)) seed_res (pr _ seed_mem).1
  have sPos : (0:ℚ)< (max 2097153 (min H (6*z-1)):ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<2097153) (le_max_left 2097153 (min H (6*z-1))))
  have seedCap : 1/(s:ℚ) ≤ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) :=
    one_div_le_one_div_of_le sPos (by exact_mod_cast sBound)
  have den : 0<(H:ℚ)-1 := by
    have lb : (2:ℚ) ≤ H := by exact_mod_cast Hmin
    linarith
  have cut0 : 0 ≤ 2/((H:ℚ)-1) := by positivity
  apply exclude_by_price pr px x3 apart seed_mem seed_div use3 balance large
    affordable he expBound seedCap (fun f hf=>cut0.trans (endpoint_base f hf))
    (cut0.trans charge_base) _ close
  intro y hy neq term nonM
  apply terminal_price_from_window pr px x2 x3 seed_mem use3 balance cut0
    charge_base endpoint_base _ priced hy neq term nonM (allBig y hy)
  intro q lh
  have qt : (H:ℚ)<q := by exact_mod_cast lh
  rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) den]
  linarith

theorem full_cut {b c D : ℕ} {X : Finset ℕ}
    (full : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) : False := by
  let K := 3^(c+1)*(∏f∈X,f)
  have kp : 0<K := Nat.mul_pos (by positivity) (prod_pos (fun f hf => (endpoints f hf).1.pos))
  have pp : 0<∏q∈P,q := prod_pos (fun q hq=>(primes q hq).1.pos)
  have greater : 2^a*(2*K) < (2^a+1)*D :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega : 0<2*K)).trans_le
      (Nat.mul_le_mul_left _ full)
  have lifts : (∏q∈P,q) ≤ ∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  have strict := (Nat.mul_lt_mul_of_pos_right greater pp).trans_le
    (Nat.mul_le_mul_left _ lifts)
  have bal := balance
  change (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*K*(∏q∈P,q) at bal
  rw [bal,pow_succ] at strict
  simpa only [mul_assoc,lt_self_iff_false] using strict

end SevenFrontier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    (¬1291 ∣ n) → 
    (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    1291 ∣ n → (¬10663 ∣ n) → 
    (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    1291 ∣ n → 10663 ∣ n → (¬13 ∣ n) → 
    (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A finite tree of depth at most 53. Each node supplies rational upper bounds
for the tail and a child certificate for each smaller ordinary successor. -/
def H4 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 53 3 4 256 ∅ ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

open Finset SevenFrontier

set_option maxHeartbeats 2400000 in
theorem no_positive_high (cert : H4) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (seven : n.factorization 3=7) (high : 1048576∣padicValNat 2 n)
    (positive : 0<padicValNat 2 n) : False := by
  classical
  obtain ⟨W,root,zero,step⟩ := cert
  have sound {l b c D : ℕ} {X : Finset ℕ} (w : W l b c D X) :
      ∀ {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)), False := by
    induction l generalizing b c D X with
    | zero => exact (zero b c D X w).elim
    | succ l ih =>
      intro a s P large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
      rcases step l b c D X w with full | ⟨z,H,e,cost,rate,he,hH,aff,cr,ce,me,se,tab,cl,sub⟩
      · exact full_cut full large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
      have tail : (∀q∈P,z ≤ q) → False := by
        apply finite_cut he hH aff cr ce me _ tab cl large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
        intro j U hu
        dsimp only
        intro jp lo hi res
        exact se j U hu jp ((min_le_right _ _).trans lo) (hi.trans (le_max_right _ _)) res
      have noSeed (j : Fin (c+2)) (U : Finset ℕ) (hu : U∈X.powerset) :
          let y:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
          1 ≤ j.val → b<y → y<z → y%2097152=1 → ¬y.Prime := by
        dsimp only
        intro jp lo hi res
        exact se j U hu jp ((min_le_left _ _).trans lo) ((Nat.le_pred_of_lt hi).trans (le_max_left _ _)) res
      let p := P.min' ⟨s,seed_mem⟩
      have pm : p∈P := P.min'_mem _
      have least (q) (hq:q∈P) : p ≤ q := P.min'_le q hq
      have small : p<z := by
        by_contra! h
        exact tail (fun q hq => h.trans (least q hq))
      have gt := above p pm
      have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
      have px (f) (hf:f∈X) := (endpoints f hf).1
      have no2 : 2∉X := fun h => (by have hh := (endpoints 2 h).2.1; exact (by decide : ¬3<2) hh)
      have no3 : 3∉X := fun h => (by exact (lt_irrefl _) (endpoints 3 h).2.1)
      have use3 : 3∣s+1 := by clear * - seed_mod; omega
      by_cases isSeed : p=s
      · have m (q) (hq:q∈P) : s ≤ q := isSeed ▸ least q hq
        rcases seed_alternatives pr px no2 no3 seed_mem seed_res seed_mod m balance with bad|⟨j,jp,jc,sh⟩
        · clear * - bad seed_floor; omega
        · let U := X.filter (fun f=>f∣s+1)
          have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
            change s+1=2*3^j*(∏f∈U,f) at sh
            dsimp only
            rw [pow_one,←sh]; omega
          have bad := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
          dsimp only at bad
          dsimp only at y
          rw [y,←isSeed] at bad
          exact bad jp gt small (isSeed ▸ seed_res) (pr p pm).1
      · obtain ⟨k,kp,kz,jc,us,sh⟩ := terminal_coordinates pr px no2 no3 seed_mem use3 balance
            pm isSeed (least_has_no_child pr pm least) (Nat.le_of_lt small)
        let j := (((p+1)/2^((p+1).factorization 2))).factorization 3
        let U := X.filter (fun f=>f∣((p+1)/2^((p+1).factorization 2)))
        have shape : p+1=2^k*3^j*(∏f∈U,f) := sh
        have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U=p := by dsimp only; rw [←shape]; omega
        have next := sub ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
        dsimp only at next
        dsimp only at y
        rw [y] at next
        have child := next kp gt small (pr p pm).1 (primes p pm).2.2
        have fresh : p∉X := fun h => (Nat.not_le_of_lt gt) (endpoints p h).2.2
        refine ih child (a:=a) (P:=P.erase p) (s:=s) large (fun q hq=>primes q (mem_of_mem_erase hq))
          (fun q hq => lt_of_le_of_ne (least q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm)
          ?_ (mem_erase.mpr ⟨Ne.symm isSeed,seed_mem⟩) seed_div seed_mod seed_res seed_floor ?_
        · intro f hf
          rcases mem_insert.mp hf with rfl|h
          · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
          · have hX := endpoints f (mem_sdiff.mp h).1
            exact ⟨hX.1,hX.2.1,hX.2.2.trans (Nat.le_of_lt gt)⟩
        · exact successor_balance pm fresh (mem_powerset.mp us) jc
            (fun f h => (px f h).pos) shape balance
  obtain ⟨big,P,s,pr,hs,dv,r3,r2,sf,bal⟩ := initial_state perfect rep seven high positive
  exact sound root big pr (fun q hq=>(pr q hq).2.1) (by simp) hs dv r3 r2 sf (by simpa using bal)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ cert
  refine ⟨max A (max B C),?_⟩
  intro n perf ker seven hi sieve ferm odd
  by_cases high : 1048576 ∣ padicValNat 2 n
  · exact (no_positive_high cert perf ker seven high (by omega)).elim
  by_cases p : 1291 ∣ n
  · by_cases q : 10663 ∣ n
    · have no13 : ¬13 ∣ n := fun d => NearSupportCheck.incompatible_endpoints perf ker seven (le_trans (by decide : 30 ≤ 262) hi) d p q
      exact (hC n perf ker seven hi sieve ferm odd p q no13 high).trans ((le_max_right B C).trans (le_max_right A _))
    · exact (hB n perf ker seven hi sieve ferm odd p q high).trans ((le_max_left B C).trans (le_max_right A _))
  · exact (hA n perf ker seven hi sieve ferm odd p high).trans (le_max_left A _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3
