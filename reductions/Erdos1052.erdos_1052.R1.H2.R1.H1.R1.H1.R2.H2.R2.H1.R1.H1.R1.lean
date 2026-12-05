import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-! Count uncovered Mersenne heads by their ordinary suppliers. The ternary
source contributes only primes at most 3^E+1. For parents congruent to two
modulo three, it is enough to bound the number of Mersenne divisors of a
single shift: these parents spend the bounded ternary valuation, even when
many heads share one parent. The two other classes are exact Cunningham
parents and branching residue-one parents. The binary-source exclusion is
from @cbastean (1df915696b); the ternary valuation count is from the parent
by @npnelson (#57625). The shared-parent pitfall is recorded in @dongbei-vb's
note #298643. Bounding small heads by a prime count follows the distinct-
exponent observation also used by @CBaquero in #43411. -/

-- uses note #298643

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_pow_mul_pow_of_odd_primes_eq)

def H1 : Prop :=
  ∀ E : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ y∈n.primeFactors, y≠2 → y%3=2 →
    ((y+1).primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ ∃j : ℕ, p+1=2^j)).card≤M

def H2 : Prop :=
  ∀ E : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
      2*p-1∈n.primeFactors)).card≤M

def H3 : Prop :=
  ∀ E : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
      ∃y∈n.primeFactors, y%3=1 ∧ p∣y+1 ∧ ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1)).card≤M

theorem mersenne_excludes_seed {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk : p+1 = 2^k) : Odd k ∧ ∀ a : ℕ, ¬p ∣ 1 + 2^a := by
  have hpge := hp.two_le
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hkp := (Nat.prime_of_pow_sub_one_prime (a := 2) hk1
    (show (2^k - 1).Prime from (show 2^k - 1 = p by omega) ▸ hp)).2
  have ho := hkp.odd_of_ne_two hk2
  refine ⟨ho, ?_⟩
  intro a hd
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have hkmod : (2 : ZMod p)^k = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hk
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hp0, zero_add] using h.symm
  have hzero := (ZMod.natCast_eq_zero_iff (1+2^a) p).mpr hd
  push_cast at hzero
  have hamod : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_right hzero
  have hneg : (-1 : ZMod p) = 1 := calc
    _ = (-1 : ZMod p)^k := ho.neg_one_pow.symm
    _ = ((2 : ZMod p)^a)^k := by rw [hamod]
    _ = ((2 : ZMod p)^k)^a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ = 1 := by rw [hkmod, one_pow]
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -hneg
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
  omega

theorem ordinary_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) {p : ℕ} (hp : p∈n.primeFactors)
    (h2 : p≠2) (h3 : p≠3) : n.factorization p=1 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_contra ne
  exact h3 ((rep p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem ordinary_supplier {n E p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) (he : n.factorization 3≤E)
    (hp : p∈n.primeFactors) (mod3 : p%3=1) (head : p+1=2^k) (large : 3^E+1<p) :
    ∃ y∈n.primeFactors, y≠2 ∧ y≠3 ∧ p∣y+1 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ ∏r∈n.primeFactors,(1+r^n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨y,hy,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
  have h2 : y≠2 := by
    rintro rfl
    exact (mersenne_excludes_seed pr (by omega) (by omega) head).2 _ div
  have h3 : y≠3 := by
    rintro rfl
    have le := Nat.le_of_dvd (by positivity : 0<1+3^n.factorization 3) div
    have top := Nat.pow_le_pow_right (by decide : 0<3) he
    omega
  refine ⟨y,hy,h2,h3,?_⟩
  simpa only [ordinary_exponent hn rep hy h2 h3,pow_one,add_comm] using div

theorem unary_or_branch {n p y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3)
    (hp : p∈n.primeFactors) (hpmod : p%3=1)
    (notHigh : ¬ ∃z∈n.primeFactors,z%3=1 ∧ ∃j : ℕ,3≤j ∧ z+1=2^j*p)
    (hy : y∈n.primeFactors) (hymod : y%3=1) (hd : p∣y+1) :
    y=2*p-1 ∨ ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1 := by
  by_cases branch : ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1
  · exact Or.inr branch
  left
  have pr := Nat.prime_of_mem_primeFactors hp
  have p2 : p≠2 := by omega
  have y2 : y≠2 := by omega
  have simple := ordinary_exponent hn rep hy y2 (by omega)
  have shift : y+1 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    have d := dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) hy
    simpa only [simple,pow_one,add_comm] using d
  obtain ⟨j,t,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero y)
    (fun q pq q2 dv => by by_contra ne; exact branch ⟨q,pq,q2,ne,dv⟩)
  change y+1=2^j*p^t at eq
  have tpos : 0<t := by
    by_contra! off
    have h0 : t=0 := by omega
    rw [eq,h0,pow_zero,mul_one] at hd
    exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow hd))
  have t1 : t=1 := by
    by_contra off
    have sq : p^2∣y+1 := eq ▸ dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : 2≤t)) _
    have pd := (pr.pow_dvd_iff_le_factorization (by have := hn.2;omega : 2*n≠0)).mp (sq.trans shift)
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun dz => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dz)),
      ordinary_exponent hn rep hp p2 (by omega)] at pd
    omega
  rw [t1,pow_one] at eq
  have jsmall : j<3 := by
    by_contra! ge
    exact notHigh ⟨y,hy,hymod,j,ge,eq⟩
  interval_cases j
  · simp only [pow_zero,one_mul] at eq
    omega
  · norm_num at eq
    omega
  · norm_num at eq
    omega

theorem mersenne_exponents {T : Finset ℕ} (primes : ∀p∈T,p.Prime)
    (head : ∀p∈T, ∃j : ℕ, p+1=2^j) : ∃ k : ℕ → ℕ,
    (∀p∈T, p+1=2^(k p)) ∧ Set.InjOn k (T : Set ℕ) ∧ (∀j∈T.image k, j.Prime) := by
  classical
  choose! k val using head
  have inj : Set.InjOn k (T : Set ℕ) := by
    intro p hp q hq eq
    have a := val p hp
    have b := val q hq
    rw [eq] at a
    omega
  refine ⟨k,val,inj,?_⟩
  intro j hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  apply Nat.Prime.of_mersenne
  have eq : mersenne (k p) = p := by
    unfold mersenne
    have := val p hp
    omega
  rw [eq]
  exact primes p hp

/-- All heads small enough to descend from the fixed ternary source 3^E+1 use
distinct prime exponents at most 2E+2. -/
theorem small_source_head_count {E : ℕ} {T : Finset ℕ} (pr : ∀p∈T,p.Prime)
    (head : ∀p∈T, ∃j : ℕ, p+1=2^j) (size : ∀p∈T,p≤3^E+1) :
    T.card≤Nat.primeCounting (2*E+2) := by
  classical
  obtain ⟨k,val,inj,prime⟩ := mersenne_exponents pr head
  have three : 3^E≤2^(2*E) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) E
  have cap : 3^E+2≤2^(2*E+2) := by
    rw [pow_add]
    have pos : 0<2^(2*E) := by positivity
    omega
  have sub : T.image k ⊆ Nat.primesLE (2*E+2) := by
    intro j hj
    refine Nat.mem_primesLE.mpr ⟨?_,prime j hj⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [←val p hp]
    have := size p hp
    omega
  simpa only [card_image_of_injOn inj,Nat.primesLE_card_eq_primeCounting] using card_le_card sub

theorem charged_parent_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    (n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)).card≤n.factorization 3 := by
  classical
  let B := n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)
  have div : 3^B.card∣2*n := by
    rw [←prod_eq_two_mul hn,←prod_const]
    refine (prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset B n.primeFactors _ (filter_subset _ _))
    intro y hy
    obtain ⟨hm,h2,h3⟩ := mem_filter.mp hy
    rw [ordinary_exponent hn rep hm h2 (by omega),pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp div
  simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] using h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  classical
  intro localBound unaryBound branchBound E
  obtain ⟨L,hL⟩ := localBound E
  obtain ⟨U,hU⟩ := unaryBound E
  obtain ⟨R,hR⟩ := branchBound E
  refine ⟨Nat.primeCounting (2*E+2)+E*L+U+R,?_⟩
  intro n hn rep res sieve he
  let P := n.primeFactors.filter (fun p => p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
    ¬∃y∈n.primeFactors,y%3=1 ∧ ∃j : ℕ,3≤j ∧ y+1=2^j*p)
  let small := P.filter (fun p => p≤3^E+1)
  let B := n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)
  let F := fun (y : ℕ) => (y+1).primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ ∃j : ℕ,p+1=2^j)
  let un := n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧ 2*p-1∈n.primeFactors)
  let br := n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
    ∃y∈n.primeFactors,y%3=1 ∧ p∣y+1 ∧ ∃q : ℕ,q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1)
  have sc : small.card≤Nat.primeCounting (2*E+2) := by
    apply small_source_head_count
    · exact fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
    · exact fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    · exact fun _ hp => (mem_filter.mp hp).2
  have total : (B.biUnion F).card≤E*L := by
    calc
      _ ≤ ∑y∈B,(F y).card := card_biUnion_le
      _ ≤ ∑_y∈B,L := sum_le_sum fun y hy => by
        obtain ⟨hm,h2,h3⟩ := mem_filter.mp hy
        exact hL n hn rep res sieve he y hm h2 h3
      _ = B.card * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((charged_parent_count hn rep).trans he)
  have subset : P ⊆ ((small ∪ B.biUnion F) ∪ un) ∪ br := by
    intro p hp
    obtain ⟨hm,mod3,⟨k,hk⟩,no⟩ := mem_filter.mp hp
    by_cases above : 3^E+1<p
    · obtain ⟨y,hy,y2,y3,dv⟩ := ordinary_supplier hn rep he hm mod3 hk above
      by_cases charged : y%3=2
      · have inB : y∈B := mem_filter.mpr ⟨hy,y2,charged⟩
        have inF : p∈F y := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,dv,by omega⟩,above,mod3,k,hk⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨y,inB,inF⟩)))
      · have ymod : y%3=1 := by
          by_contra bad
          have div := Nat.dvd_of_mod_eq_zero (by omega : y%3=0)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hy)).mp div
          omega
        rcases unary_or_branch hn rep hm mod3 no hy ymod dv with eq|other
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,above,mod3,⟨k,hk⟩,eq ▸ hy⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hm,above,mod3,⟨k,hk⟩,y,hy,ymod,dv,other⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,by omega⟩)))
  change P.card≤_
  have uc : un.card≤U := hU n hn rep res sieve he
  have bc : br.card≤R := hR n hn rep res sieve he
  have h := (card_le_card subset).trans (card_union_le _ _)
  have h₁ := card_union_le (small ∪ B.biUnion F) un
  have h₂ := card_union_le small (B.biUnion F)
  omega

/-- A Mersenne divisor of an ordinary shift belongs to n and has a unique
ordinary shift parent. This applies before discarding any bounded children. -/
theorem unique_shift {n p y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) (pr : p.Prime) (mod3 : p%3=1)
    (hy : y∈n.primeFactors) (y2 : y≠2) (y3 : y≠3) (dv : p∣y+1) :
    p∈n.primeFactors ∧ ∀z∈n.primeFactors,z%3=1 → p∣z+1 → y=z := by
  have p2 : p≠2 := by omega
  have nd : ¬p∣2 := fun div => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp div)
  let g := fun r : ℕ => 1+r^n.factorization r
  have gy : g y=y+1 := by dsimp [g];rw [ordinary_exponent hn rep hy y2 y3,pow_one,add_comm]
  have dy : p∣g y := gy ▸ dv
  have inN : p∣n := (pr.dvd_mul.mp
    ((prod_eq_two_mul hn) ▸ (dy.trans (dvd_prod_of_mem g hy)) : p∣2*n)).resolve_left nd
  have hm := Nat.mem_primeFactors.mpr ⟨pr,inN,hn.2.ne'⟩
  refine ⟨hm,?_⟩
  intro z hz zmod zd
  by_contra ne
  have gz : g z=z+1 := by dsimp [g];rw [ordinary_exponent hn rep hz (by omega) (by omega),pow_one,add_comm]
  have dz : p∣g z := gz ▸ zd
  have subset : ({y,z}:Finset ℕ) ⊆ n.primeFactors := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hy hz
  have div : p^2∣2*n := by
    rw [←prod_eq_two_mul hn,pow_two]
    have pprod := prod_dvd_prod_of_subset ({y,z}:Finset ℕ) n.primeFactors g subset
    rw [prod_pair ne] at pprod
    exact (Nat.mul_dvd_mul dy dz).trans pprod
  have bad := (pr.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp div
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,
    ordinary_exponent hn rep hm p2 (by omega)] at bad
  omega

/-- The three supplier bounds are also necessary. In particular, counting
children at a charged parent accounts for multiplicity exactly. -/
theorem necessary (bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1) : H1 ∧ H2 ∧ H3 := by
  classical
  refine ⟨?_,?_,?_⟩ <;> intro E <;> obtain ⟨M,hM⟩ := bound E <;> refine ⟨M,?_⟩ <;>
    intro n hn rep res sieve he
  · intro y hy y2 ymod
    refine (card_le_card ?_).trans (hM n hn rep res sieve he)
    intro p hp
    obtain ⟨hm,_,mod3,head⟩ := mem_filter.mp hp
    have uniq := unique_shift hn rep (Nat.prime_of_mem_primeFactors hm) mod3 hy y2 (by omega)
      (Nat.dvd_of_mem_primeFactors hm)
    refine mem_filter.mpr ⟨uniq.1,mod3,head,?_⟩
    rintro ⟨z,hz,zm,j,_,eq⟩
    have same := uniq.2 z hz zm (eq ▸ dvd_mul_left _ _)
    omega
  · refine (card_le_card ?_).trans (hM n hn rep res sieve he)
    intro p hp
    obtain ⟨hm,_,mod3,head,cy⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hm
    have pos := pr.two_le
    let y := 2*p-1
    have y1 : y+1=2*p := by dsimp [y];omega
    have ym : y%3=1 := by dsimp [y];omega
    have dvd : p∣y+1 := by rw [y1]; exact dvd_mul_left _ _
    have uniq := unique_shift (y:=y) hn rep pr mod3 cy (by omega) (by omega) dvd
    refine mem_filter.mpr ⟨hm,mod3,head,?_⟩
    rintro ⟨z,hz,zm,j,jbig,eq⟩
    have same : y=z := uniq.2 z hz zm (eq ▸ dvd_mul_left _ _)
    have samePow : 2^j*p=2*p := eq.symm.trans (same ▸ y1)
    have mulEq := Nat.eq_of_mul_eq_mul_right pr.pos samePow
    have eight : 2^3≤2^j := Nat.pow_le_pow_right (by decide) jbig
    omega
  · refine (card_le_card ?_).trans (hM n hn rep res sieve he)
    intro p hp
    obtain ⟨hm,_,mod3,head,y,hy,ym,dv,q,qp,q2,qne,qd⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hm
    have uniq := unique_shift hn rep pr mod3 hy (by omega) (by omega) dv
    refine mem_filter.mpr ⟨hm,mod3,head,?_⟩
    rintro ⟨z,hz,zm,j,_,eq⟩
    have same := uniq.2 z hz zm (eq ▸ dvd_mul_left _ _)
    have d : q∣2^j*p := eq ▸ (same ▸ qd)
    rcases qp.dvd_mul.mp d with pow|other
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow pow))
    · exact qne ((Nat.prime_dvd_prime_iff_eq qp pr).mp other)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1
