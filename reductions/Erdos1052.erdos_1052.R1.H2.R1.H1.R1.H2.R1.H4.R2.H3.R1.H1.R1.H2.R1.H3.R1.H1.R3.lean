import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Finite obstructions on the odd binary index in the repeated-11 balance

A forced prime brings the odd ordinary factors of its successor into the support.
Iterating gives a finite test at each depth, starting from the fixed core and an
index divisor. Repeated ordinary factors, excess elevens and the excluded prime
13 certify failure without knowing the ambient support.
-/

-- Credit: @e-zl

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

/-- Every divisor of the actual odd index survives all the finite tests. -/
def H1 : Prop :=
  ∀ a e : ℕ, ∀ P : Finset ℕ, a%4=2 → (∀ r∈P, r.Prime ∧ r≠2) → 11∉P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13∉P → (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    let blocked (d : ℕ) : Prop :=
    let S : ℕ → Finset ℕ := Nat.rec
      (({3,5,7,31,43,61,127,241} : Finset ℕ) ∪ ((4^d+1).primeFactors \ {2,11}))
      (fun _ V => V ∪ V.biUnion (fun r => (r+1).primeFactors \ {2,11}))
    ∃ h : ℕ, 13 ∈ S h ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      (if q=11 then e else 1) < ((4^d+1)*∏ r ∈ S h, (r+1)).factorization q
    ∀ d : ℕ, d∣a/2 → ¬ blocked d

lemma layer_divides {a d : ℕ} (ha : a%4=2) (hd : d∣a/2) : 4^d+1 ∣ 2^a+1 := by
  obtain ⟨v,hv⟩ := hd
  have odd : Odd v := by
    by_contra no
    obtain ⟨u,h⟩ := (Nat.not_odd_iff_even.mp no)
    have mult : a/2=2*(d*u) := by rw [hv,h]; ring
    omega
  have hal : a=2*(a/2) := by omega
  have eq : a=2*d*v := hal.trans (by rw [hv]; ring)
  rw [eq,pow_mul,pow_mul,show (2:ℕ)^2=4 by decide]
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (4^d) 1

lemma right_valuation {a e q : ℕ} {P : Finset ℕ} (hP : ∀ r∈P, r.Prime ∧ r≠2)
    (zP : 11∉P) (pr : q.Prime) (n2 : q≠2) :
    (2^(a+1)*11^e*∏ r ∈ P,r).factorization q ≤ (if q=11 then e else 1) := by
  classical
  have pn : ∀ r∈P, r≠0 := fun r h => (hP r h).1.ne_zero
  have primePart : (∑ r ∈ P, r.factorization q) = if q∈P then 1 else 0 := by
    calc _ = ∑ r ∈ P, (if r=q then 1 else 0) := by
           apply sum_congr rfl
           intro r hr
           simp only [(hP r hr).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  rw [Nat.factorization_mul (by positivity : 2^(a+1)*11^e≠0) (prod_ne_zero_iff.mpr pn),
    Finsupp.add_apply,Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 11^e≠0),
    Finsupp.add_apply,Nat.factorization_prod_apply pn,primePart,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 11)]
  by_cases eq : q=11
  · subst q; simp [zP]
  · simp [Ne.symm n2,eq]
    split <;> omega

theorem finite_obstruction : H1 := by
  intro a e P ha hp zP core miss eq
  dsimp only
  intro d dv
  classical
  let seed := 4^d+1
  have sd : seed∣2^a+1 := layer_divides ha dv
  obtain ⟨close,fromSeed,_⟩ := facts hp (prime_dvd_prime_pow (by decide : Nat.Prime 11)) eq
  let S : ℕ → Finset ℕ := Nat.rec
      (({3,5,7,31,43,61,127,241} : Finset ℕ) ∪ ((4^d+1).primeFactors \ {2,11}))
      (fun _ V => V ∪ V.biUnion (fun r => (r+1).primeFactors \ {2,11}))
  have sub : ∀ h, S h ⊆ P := by
    intro h
    induction h with
    | zero =>
      intro r hr
      rcases mem_union.mp hr with rc | rb
      · exact core rc
      obtain ⟨seedR,absent⟩ := mem_sdiff.mp rb
      have n2 : r≠2 := by rintro rfl; exact absent (by simp)
      have n11 : r ∉ ({11}:Finset ℕ) := by intro h; exact absent (mem_insert_of_mem h)
      exact fromSeed r (Nat.prime_of_mem_primeFactors seedR) n2 n11 ((Nat.dvd_of_mem_primeFactors seedR).trans sd)
    | succ h ih =>
      intro r hr
      rcases mem_union.mp hr with old | new
      · exact ih old
      obtain ⟨t,ht,mem⟩ := mem_biUnion.mp new
      obtain ⟨pr,absent⟩ := mem_sdiff.mp mem
      exact close r (Nat.prime_of_mem_primeFactors pr) (by rintro rfl; exact absent (by simp))
        (fun h => absent (mem_insert_of_mem h)) t (ih ht) (Nat.dvd_of_mem_primeFactors pr)
  rintro ⟨h,bad⟩
  change 13∈S h ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ (if q=11 then e else 1) <
    (seed*∏ r ∈ S h,(r+1)).factorization q at bad
  rcases bad with bad | ⟨q,pr,n2,excess⟩
  · exact miss (sub h bad)
  have div : seed*(∏ r ∈ S h,(r+1)) ∣ 2^(a+1)*11^e*∏ r ∈ P,r := by
    rw [←eq]
    exact mul_dvd_mul (sd.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ (sub h))
  have nz : seed*(∏ r ∈ S h,(r+1))≠0 := mul_ne_zero (Nat.succ_ne_zero _) (prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))
  have pn : ∀ r∈P, r≠0 := fun r h => (hp r h).1.ne_zero
  have nz' : 2^(a+1)*11^e*∏ r ∈ P,r ≠ 0 := mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr pn)
  exact (Nat.not_lt_of_ge (((Nat.factorization_le_iff_dvd nz nz').mpr div q).trans
    (right_valuation hp zP pr n2))) excess

/-- Two rounds of successor closure exclude 137 from the odd index. -/
theorem excludes_137 {a e : ℕ} {P : Finset ℕ} (ha : a%4=2)
    (hp : ∀ r∈P, r.Prime ∧ r≠2) (five : 5∈P) (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : ¬ 137∣a/2 := by
  intro dv
  obtain ⟨close,seed,unique,_⟩ := facts hp (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have r := seed 189061 (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 189061 ∣ 4^137+1).trans (layer_divides ha dv))
  have s := close 94531 (by norm_num) (by decide) (by decide) 189061 r (by decide)
  have t := close 23633 (by norm_num) (by decide) (by decide) 94531 s (by decide)
  have clash := unique 3 (by decide) (by decide) (by decide) 5 five 23633 t (by decide) (by decide)
  omega

lemma bounded_product {n M t : ℕ} (hn : 0<n) (hm : 0<M)
    (support : ∀ q ∈ n.primeFactors, q<M)
    (mult : ∀ q ∈ n.primeFactors, n.factorization q ≤ t) : n ≤ (M^t)^M := by
  have sub : n.primeFactors ⊆ range M := fun q hq => mem_range.mpr (support q hq)
  calc
    n = ∏ q ∈ n.primeFactors, q^n.factorization q := (Nat.prod_factorization_pow_eq_self hn.ne').symm
    _ ≤ ∏ _ ∈ n.primeFactors, M^t := by
      apply prod_le_prod' 
      intro q hq
      exact (Nat.pow_le_pow_left (support q hq).le _).trans (Nat.pow_le_pow_right hm (mult q hq))
    _ = (M^t)^n.primeFactors.card := by simp
    _ ≤ (M^t)^M := Nat.pow_le_pow_right (pow_pos hm _) (by simpa using card_le_card sub)



/-- The remaining task involves integers and finite calculations only. Large
prime indices need a certificate at their first level. Each fixed prime needs
one obstructed power at any level; the depth can depend on that power. -/
def H2 : Prop :=
  ∀ e : ℕ, 194 ≤ e → (e%4=2 ∨ 8192∣e) →
    let blocked (d : ℕ) : Prop :=
    let S : ℕ → Finset ℕ := Nat.rec
      (({3,5,7,31,43,61,127,241} : Finset ℕ) ∪ ((4^d+1).primeFactors \ {2,11}))
      (fun _ V => V ∪ V.biUnion (fun r => (r+1).primeFactors \ {2,11}))
    ∃ h : ℕ, 13 ∈ S h ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      (if q=11 then e else 1) < ((4^d+1)*∏ r ∈ S h, (r+1)).factorization q
    (∃ M : ℕ, ∀ p : ℕ, p.Prime → M≤p → blocked p) ∧
    (∀ p : ℕ, p.Prime → ∃ j : ℕ, blocked (p^j))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro sound find e he cls
  obtain ⟨⟨M,large⟩,small⟩ := find e he cls
  choose J cert using (show ∀ p : ℕ, ∃ j : ℕ, p.Prime →
      (let d := p^j
       let S : ℕ → Finset ℕ := Nat.rec
         (({3,5,7,31,43,61,127,241} : Finset ℕ) ∪ ((4^d+1).primeFactors \ {2,11}))
         (fun _ V => V ∪ V.biUnion (fun r => (r+1).primeFactors \ {2,11}))
       ∃ h : ℕ, 13∈S h ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧
        (if q=11 then e else 1)<((4^d+1)*∏ r ∈ S h,(r+1)).factorization q) from by
    intro p
    by_cases pr : p.Prime
    · obtain ⟨j,ok⟩ := small p pr
      exact ⟨j,fun _ => ok⟩
    · exact ⟨0,fun h => (pr h).elim⟩)
  let A := (range (M+1)).sup J
  refine ⟨2^(2*(((M+1)^A)^(M+1)))+1,?_⟩
  intro a P ha h4 hp zP core miss eq q qp qd
  let n := a/2
  have hn : 0<n := by dsimp [n]; omega
  have survives := sound a e P h4 hp zP core miss eq
  have support (p : ℕ) (h : p ∈ n.primeFactors) : p<M+1 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    by_contra! big
    exact survives p dv (large p pr (by omega))
  have mult (p : ℕ) (h : p ∈ n.primeFactors) : n.factorization p ≤ A := by
    have pr := Nat.prime_of_mem_primeFactors h
    have bound : n.factorization p < J p := by
      by_contra! big
      exact survives _ ((pr.pow_dvd_iff_le_factorization hn.ne').mpr big) (cert p pr)
    exact bound.le.trans (le_sup (f:=J) (mem_range.mpr (support p h)))
  have lim := bounded_product hn (Nat.succ_pos M) support mult
  have aa : a≤2*(((M+1)^A)^(M+1)) := by
    have exactA : a=2*n := by dsimp [n]; omega
    rw [exactA]; exact Nat.mul_le_mul_left 2 lim
  exact (Nat.le_of_dvd (by positivity) qd).trans (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0<2) aa) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R3
