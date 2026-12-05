import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1

/-! In the unitary divisor balance of M. V. Subbarao and L. J. Warren,
contract every chain on which the parent's shifted odd part is exactly the
preceding simple prime. The binary starting vertices cannot lie inside such
chains. The distinct endpoints either cost a fixed core divisor, enter a
genuine branching vertex, or divide the binary seed after a terminal stretch
of low shifts. The seed bounds the length of that stretch from below.
The single-parent and demand bounds are those of the merged reduction tree. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Relation
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (feeding_cover)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1 (unique_shift_parent factorization_prime_prod)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1
  (odd_demands_divide two_pow_mod_three not_dvd_seed_of_eight_dvd_shift)

private theorem count_matches {A B : Finset ℕ} {P : ℕ → ℕ → Prop}
    (hit : ∀ x ∈ A, ∃ y ∈ B, P x y)
    (unique : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ B, P x y → P z y → x = z) : A.card ≤ B.card := by
  classical
  let f (x : ℕ) := if h : x ∈ A then (hit x h).choose else 0
  have spec {x} (hx : x ∈ A) : f x ∈ B ∧ P x (f x) := by
    simpa only [f,dif_pos hx] using (hit x hx).choose_spec
  apply card_le_card_of_injOn f (fun x hx => (spec hx).1)
  intro x hx z hz eq
  exact unique x hx z hz (f x) (spec hx).1 (spec hx).2 (eq ▸ (spec hz).2)

private theorem starting_point {R : ℕ → ℕ → Prop}
    (unique : ∀ {x y z}, R x z → R y z → x = y) {i j z : ℕ}
    (hi : ∀ w, ¬ R w i) (hj : ∀ w, ¬ R w j)
    (p : ReflTransGen R i z) (q : ReflTransGen R j z) : i = j := by
  induction p with
  | refl =>
    rcases q.cases_tail with eq | ⟨w,_,edge⟩
    · exact eq
    · exact (hi w edge).elim
  | @tail y z prev edge ih =>
    rcases q.cases_tail with eq | ⟨w,other,last⟩
    · exact (hj y (eq ▸ edge)).elim
    · have eq := unique edge last
      subst w
      exact ih other

/-- In a finite increasing relation with at most one predecessor and one
successor, distinct starting points have distinct terminal points. -/
theorem chain_card {S B : Finset ℕ} {R : ℕ → ℕ → Prop} (sub : B ⊆ S)
    (steps : ∀ {x y}, R x y → x < y ∧ y ∈ S)
    (pred : ∀ {x y z}, R x z → R y z → x = y)
    (succ : ∀ {x y z}, R x y → R x z → y = z)
    (starts : ∀ p ∈ B, ∀ w, ¬R w p) :
    B.card = (S.filter (fun x => (∃ p ∈ B, ReflTransGen R p x) ∧ ∀ y, ¬R x y)).card := by
  classical
  let T := S.filter (fun x => (∃ p ∈ B, ReflTransGen R p x) ∧ ∀ y, ¬R x y)
  change B.card = T.card
  apply Nat.le_antisymm
  · apply count_matches (P:=ReflTransGen R)
    · intro p hp
      let A := S.filter (fun x => ReflTransGen R p x)
      have hA : A.Nonempty := ⟨p, mem_filter.mpr ⟨sub hp, .refl⟩⟩
      let t := A.max' hA
      have ht : t ∈ A := A.max'_mem hA
      obtain ⟨htS,path⟩ := mem_filter.mp ht
      refine ⟨t,mem_filter.mpr ⟨htS,⟨p,hp,path⟩,?_⟩,path⟩
      intro y edge
      have hy : y ∈ A := mem_filter.mpr ⟨(steps edge).2,path.tail edge⟩
      exact (not_lt_of_ge (A.le_max' y hy)) (steps edge).1
    · intro i hi j hj z _ pi pj
      exact starting_point (R:=R) (i:=i) (j:=j) (z:=z) (fun h k => pred h k)
        (starts i hi) (starts j hj) pi pj
  · apply count_matches (P:=fun t p => ReflTransGen R p t)
    · intro x hx
      exact (mem_filter.mp hx).2.1
    · intro x hx y hy p _ px py
      exact starting_point (R:=Function.swap R) (fun h k => succ h k)
        (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2 px.swap py.swap

/-- If x divides the binary seed after k successive shifts t ↦ 2t−1
starting at h congruent to seven modulo eight, then k is at least v₂(a). -/
theorem seed_run {a x h k : ℕ} (ha : a ≠ 0) (px : x.Prime) (x2 : x ≠ 2)
    (hh : 8 ∣ 1+h) (xh : x = 2^k*(h-1)+1) (seed : x ∣ 2^a+1) : a.factorization 2 ≤ k := by
  have : Fact x.Prime := ⟨px⟩
  let d := 4*(h/8)+3
  have dh : h-1=2*d := by dsimp [d]; omega
  have hd : Odd d := ⟨2*(h/8)+1,by dsimp [d]; omega⟩
  have hx : x-1=2^(k+1)*d := by rw [xh, Nat.add_sub_cancel,dh,pow_succ]; ring
  have nz : (2 : ZMod x) ≠ 0 := by
    intro z
    have dv : x ∣ 2 := (ZMod.natCast_eq_zero_iff 2 x).mp (by simpa using z)
    exact x2 ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp dv)
  have neg : (-1 : ZMod x) ≠ 1 := fun eq => nz (by linear_combination -eq)
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) x).mpr seed
  push_cast at hz
  have minus : (2 : ZMod x)^a = -1 := eq_neg_of_add_eq_zero_left hz
  by_contra! hsmall
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr
    (show k+1 ≤ a.factorization 2 by omega)
  have eq : a*d = (x-1)*m := by rw [hm,hx]; ring
  apply neg
  calc (-1 : ZMod x) = ((2 : ZMod x)^a)^d := by rw [minus,hd.neg_one_pow]
       _ = ((2 : ZMod x)^(x-1))^m := by rw [←pow_mul,←pow_mul,eq]
       _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one nz,one_pow]

/-- The quadratic characters of 2 and −2 sharpen the seed restriction. -/
theorem seed_profile {a x h k : ℕ} (ha : a ≠ 0) (px : x.Prime) (x2 : x ≠ 2)
    (hh : 8 ∣ 1+h) (xh : x = 2^k*(h-1)+1) (seed : x ∣ 2^a+1) (hk : 0<k) :
    (k=1 ∧ a.factorization 2=1 ∧ x%16=13) ∨ (2≤k ∧ a.factorization 2<k ∧ x%8=1) := by
  have : Fact x.Prime := ⟨px⟩
  have zn : (2 : ZMod x) ≠ 0 := by
    intro zero
    exact x2 ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 x).mp (by simpa using zero)))
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) x).mpr seed
  push_cast at hz
  have minus : (2 : ZMod x)^a = -1 := eq_neg_of_add_eq_zero_left hz
  by_cases one : k=1
  · subst k
    have bound := seed_run ha px x2 hh xh seed
    have mod16 : x%16=13 := by simp only [pow_one] at xh; omega
    have even : 2 ∣ a := by
      by_contra no
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp (fun e => no (even_iff_two_dvd.mp e))
      have sq : IsSquare (-2 : ZMod x) := by
        refine ⟨(2 : ZMod x)^(j+1),?_⟩
        rw [←pow_add,show j+1+(j+1)=a+1 by omega,pow_succ,minus]
        ring
      have bad := (ZMod.exists_sq_eq_neg_two_iff x2).mp sq
      omega
    have lo := (Nat.prime_two.dvd_iff_one_le_factorization ha).mp even
    exact Or.inl ⟨rfl,by omega,mod16⟩
  · have k2 : 2≤k := by omega
    let d := 4*(h/8)+3
    have dh : h-1=2*d := by dsimp [d]; omega
    have od : Odd d := ⟨2*(h/8)+1,by dsimp [d]; omega⟩
    have eq : x-1=2^(k+1)*d := by rw [xh,Nat.add_sub_cancel,dh,pow_succ]; ring
    have dv : 8 ∣ x-1 := (pow_dvd_pow 2 (show 3≤k+1 by omega)).trans (eq ▸ dvd_mul_right _ _)
    have x8 : x%8=1 := by have := px.two_le; omega
    refine Or.inr ⟨k2,?_,x8⟩
    by_contra! tooShort
    obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr tooShort
    obtain ⟨t,sq⟩ := (ZMod.exists_sq_eq_two_iff x2).mpr (Or.inl x8)
    have t0 : t ≠ 0 := fun z => zn (by simpa [z] using sq)
    have ex : 2*(a*d)=(x-1)*m := by rw [hm,eq,pow_succ]; ring
    have contradiction : (-1 : ZMod x) = 1 := calc
      _ = ((2 : ZMod x)^a)^d := by rw [minus,od.neg_one_pow]
      _ = (t^2)^(a*d) := by rw [sq,pow_two,←pow_mul]
      _ = (t^(x-1))^m := by rw [←pow_mul,←pow_mul,ex]
      _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one t0,one_pow]
    exact zn (by linear_combination -contradiction)

private theorem unary_step {x q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hx : x%3=1)
    (oddPart : ordCompl[2] (1+q) = x) : q%3=1 ∧ (8 ∣ 1+q ∨ 1+q = 2*x) := by
  let v := (1+q).factorization 2
  have eq : 2^v*x = 1+q := by rw [←oddPart]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have prime3 : ¬3 ∣ q := fun h => (by omega : q≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  have parity := congrArg (fun n : ℕ => n%3) eq
  change (2^v*x)%3 = (1+q)%3 at parity
  rw [Nat.mul_mod,two_pow_mod_three,hx,mul_one] at parity
  have vv : v%2≠0 := by intro h; rw [if_pos h] at parity; omega
  rw [if_neg vv] at parity
  refine ⟨by omega,?_⟩
  by_cases h : 3 ≤ v
  · left
    exact (pow_dvd_pow 2 h).trans (eq ▸ dvd_mul_right _ _)
  · right
    have hv : v=1 := by omega
    rw [hv,pow_one] at eq
    exact eq.symm

/-- A shifted odd part larger than its only simple child consumes a prime
of the fixed core. The simple child cannot occur twice in the same shift. -/
theorem mixed_factor {c x d : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (pr : ∀ z ∈ S, z.Prime) (hx : x ∈ S) (xc : ¬x ∣ c)
    (dvd : d ∣ c * ∏ z ∈ S, z) (xd : x ∣ d) (different : d ≠ x) :
    (∃ y ∈ S, y ≠ x ∧ y ∣ d) ∨ ∃ z ∈ c.primeFactors, z ∣ d := by
  obtain ⟨k,hk⟩ := xd
  have hk1 : k ≠ 1 := fun eq => different (by simpa [eq] using hk)
  obtain ⟨z,pz,zk⟩ := Nat.exists_prime_and_dvd hk1
  have zd : z ∣ d := hk ▸ dvd_mul_of_dvd_right zk x
  rcases pz.dvd_mul.mp (zd.trans dvd) with zc|zs
  · exact Or.inr ⟨z,Nat.mem_primeFactors.mpr ⟨pz,zc,hc⟩,zd⟩
  obtain ⟨t,ht,zt⟩ := pz.prime.exists_mem_finset_dvd zs
  have hz : z ∈ S := (Nat.prime_dvd_prime_iff_eq pz (pr t ht)).mp zt ▸ ht
  by_cases eq : z=x
  · subst z
    have x2 : x^2 ∣ c * ∏ t ∈ S,t := by
      apply dvd_trans _ dvd
      rw [sq,hk]
      exact Nat.mul_dvd_mul_left _ zk
    have nz := prod_ne_zero_iff.mpr (fun t ht => (pr t ht).ne_zero)
    have val := (pz.pow_dvd_iff_le_factorization (mul_ne_zero hc nz)).mp x2
    rw [Nat.factorization_mul hc nz,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd xc,
      factorization_prime_prod pr,if_pos hx] at val
    omega
  · exact Or.inl ⟨z,hz,eq,zd⟩

private theorem core_cost {c : ℕ} {S : Finset ℕ} {D : ℕ → ℕ} (hc : c ≠ 0)
    (pr : ∀ z ∈ S,z.Prime) (pos : ∀ z ∈ S,D z ≠ 0)
    (apart : ∀ z ∈ c.primeFactors,z ∉ S)
    (divides : (∏ z ∈ S,D z) ∣ c*∏ z ∈ S,z) :
    (S.filter (fun q => ∃ z ∈ c.primeFactors, z ∣ D q)).card ≤
      ∑ z ∈ c.primeFactors, c.factorization z := by
  let rows := fun z => S.filter (fun q => z ∣ D q)
  have sub : S.filter (fun q => ∃ z ∈ c.primeFactors, z ∣ D q) ⊆ c.primeFactors.biUnion rows := by
    intro q hq
    obtain ⟨hs,z,hz,hd⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hs,hd⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le).trans
  apply sum_le_sum
  intro z hz
  have h := demand_budget hc pr pos divides (Nat.prime_of_mem_primeFactors hz)
  change (rows z).card ≤ _ at h
  simpa only [if_neg (apart z hz),add_zero] using h


/-- The sum of the two exit counts differs from the count of starting vertices
by at most a constant depending only on the fixed powerful core. -/
theorem endpoint_estimate {a c : ℕ} {S B : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (size : ∀ q ∈ S, 3 ≤ q) (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (balance : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S,q)) (sub : B ⊆ S)
    (start : ∀ p ∈ B, 8 ∣ 1+p ∧ p%3=1 ∧ ¬(ordCompl[2] (1+p)).Prime) :
    let D := fun q : ℕ => ordCompl[2] (1+q)
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
    let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
    let A := T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      ∃ k : ℕ, x=2^k*(h-1)+1 ∧
        ((k=1 ∧ a.factorization 2=1 ∧ x%16=13) ∨ (2≤k ∧ a.factorization 2<k ∧ x%8=1)))
    let M := T.filter (fun x => ¬x ∣ 2^a+1 ∧ ∃ q ∈ S, x ∣ 1+q ∧ ∃ y ∈ S, y ≠ x ∧ y ∣ 1+q)
    A.card + M.card ≤ B.card ∧ B.card ≤ A.card + M.card + ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)).primeFactors.card +
        ∑ z ∈ c.primeFactors, c.factorization z) := by
  classical
  intro D R T A M
  let sigma := ∏ t ∈ c.primeFactors, (1+t^c.factorization t)
  let core := S.filter (fun q => ∃ z ∈ c.primeFactors, z ∣ D q)
  let lonely := T.filter (fun x => ∃ q ∈ core, x ∣ 1+q ∧ ∀ y ∈ S, y ∣ 1+q → y=x)
  have primes : ∀ q ∈ S,q.Prime := fun q hq => (hp q hq).1
  have tsub : T ⊆ S := filter_subset _ _
  have steps {x y : ℕ} (edge : R x y) : x < y ∧ y ∈ S := ⟨edge.2.2.1,edge.2.1⟩
  have parent {x y z : ℕ} (hy : R x y) (hz : R x z) : y=z := by
    apply unique_shift_parent ha hc hp balance hy.1 hy.2.1 hz.2.1
    · exact hy.2.2.2 ▸ Nat.ordCompl_dvd (1+y) 2
    · exact hz.2.2.2 ▸ Nat.ordCompl_dvd (1+z) 2
  have no_parent_into_root : ∀ p ∈ B, ∀ t, ¬R t p := by
    intro p h t edge
    have oddPrime : (D p).Prime := edge.2.2.2.symm ▸ primes t edge.1
    exact (start p h).2.2 oddPrime
  have cardeq : B.card = T.card := chain_card sub (fun h => steps h)
    (fun h k => h.2.2.2.symm.trans k.2.2.2) (fun h k => parent h k) no_parent_into_root
  have sigma0 : sigma ≠ 0 := prod_ne_zero_iff.mpr (fun t _ => by omega)
  have demand : (∏ q ∈ S,D q) ∣ c*∏ q ∈ S,q := odd_demands_divide balance
  have corecap : core.card ≤ ∑ z ∈ c.primeFactors, c.factorization z :=
    core_cost hc.pos.ne' primes (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne')
      (fun z hz hs => (hp z hs).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hz) _)) demand
  have lonelycap : lonely.card ≤ core.card := by
    apply count_matches (P:=fun x q => x ∣ 1+q ∧ ∀ y ∈ S, y ∣ 1+q → y=x)
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x hx z hz q _ h k
      exact k.2 x (tsub (mem_filter.mp hx).1) h.1
  have path_shape {p x : ℕ} (hB : p ∈ B) (path : ReflTransGen R p x) :
      x%3=1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧ ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
        ∃ k : ℕ, x=2^k*(h-1)+1 := by
    induction path with
    | refl =>
      refine ⟨(start p hB).2.1,p,sub hB,(start p hB).1,.refl,0,?_⟩
      simp only [pow_zero,one_mul]
      have := size p (sub hB)
      omega
    | @tail y z prev edge ih =>
      have z3 : 3<z := lt_of_le_of_lt (size y edge.1) (steps edge).1
      obtain ⟨mod3,high|low⟩ := unary_step (primes z edge.2.1) z3 ih.1 edge.2.2.2
      · refine ⟨mod3,z,edge.2.1,high,.refl,0,?_⟩
        simp only [pow_zero,one_mul]
        omega
      · obtain ⟨h,hs,hh,walk,k,hk⟩ := ih.2
        refine ⟨mod3,h,hs,hh,walk.tail ⟨edge,low⟩,k+1,?_⟩
        have eq : 2^(k+1)*(h-1)+1+1 = 2*y := by rw [hk,pow_succ]; ring
        omega
  have cover : T ⊆ (A ∪ M) ∪ sigma.primeFactors ∪ lonely := by
    intro x hx
    have xs := tsub hx
    have px := primes x xs
    have x3 := size x xs
    have x2 : x ≠ 2 := by omega
    have xodd : ¬2 ∣ x := px.odd_of_ne_two x2 |>.not_two_dvd_nat
    obtain ⟨⟨p,hpB,path⟩,stop⟩ := (mem_filter.mp hx).2
    have hxmod := (path_shape hpB path).1
    by_cases isSeed : x ∣ 2^a+1
    · obtain ⟨h,hs,high,walk,k,hk⟩ := (path_shape hpB path).2
      have kp : 0<k := by
        by_contra! hzero
        have k0 : k=0 := by omega
        have hsize := size h hs
        simp only [k0,pow_zero,one_mul] at hk
        have eq : x=h := by omega
        exact not_dvd_seed_of_eight_dvd_shift px (eq ▸ high) isSeed
      have xA : x ∈ A := mem_filter.mpr ⟨hx,isSeed,h,hs,high,walk,k,hk,
        seed_profile ha.ne' px x2 high hk isSeed kp⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ xA))
    by_cases isCore : x ∣ sigma
    · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨px,isCore,sigma0⟩))
    have source := feeding_cover ha hc hp balance xs
    rcases mem_union.mp source with left | right
    · rcases mem_union.mp left with s|s
      · exact (isSeed (mem_filter.mp s).2).elim
      · exact (isCore (mem_filter.mp s).2).elim
    obtain ⟨q,hq,hit⟩ := mem_biUnion.mp right
    have qs := (mem_filter.mp hq).1
    have xq := (mem_filter.mp hit).2
    have hd : x ∣ D q := Nat.dvd_ordCompl_of_dvd_not_dvd xq xodd
    have hlt : x<q := by
      have le := Nat.le_of_dvd (by omega : 0<1+q) xq
      have neq : x≠q := by rintro rfl; exact px.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr xq)
      have neq2 : x≠1+q := by
        have oq := (primes q qs).odd_of_ne_two (show q≠2 by have := size q qs; omega)
        obtain ⟨j,hj⟩ := oq
        omega
      omega
    have diff : D q ≠ x := fun eq => stop q ⟨xs,qs,hlt,eq⟩
    by_cases sibling : ∃ y ∈ S, y≠x ∧ y ∣ 1+q
    · have xM : x ∈ M := mem_filter.mpr ⟨hx,isSeed,q,qs,xq,sibling⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ xM))
    have xc : ¬x ∣ c := fun dv => (hp x xs).2 (dvd_mul_of_dvd_right dv (2^a))
    have fd := (dvd_prod_of_mem D qs).trans demand
    rcases mixed_factor hc.pos.ne' primes xs xc fd hd diff with ⟨y,ys,ne,yd⟩|coreDiv
    · exact (sibling ⟨y,ys,ne,yd.trans (Nat.ordCompl_dvd (1+q) 2)⟩).elim
    · apply mem_union_right
      refine mem_filter.mpr ⟨hx,q,mem_filter.mpr ⟨qs,coreDiv⟩,xq,?_⟩
      intro y ys dy
      exact Classical.not_not.mp (fun ne => sibling ⟨y,ys,ne,dy⟩)
  have disj : Disjoint A M := disjoint_left.mpr (fun _ ha hm => (mem_filter.mp hm).2.1 (mem_filter.mp ha).2.1)
  have below : A∪M ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have ab : (A∪M).card = A.card+M.card := card_union_of_disjoint disj
  constructor
  · rw [cardeq,←ab]
    exact card_le_card below
  · have h := card_le_card cover
    have h1 := card_union_le ((A∪M)∪sigma.primeFactors) lonely
    have h2 := card_union_le (A∪M) sigma.primeFactors
    change B.card ≤ A.card+M.card+(sigma.primeFactors.card+_) 
    omega

/-- Uniform bound on seed exits reached after a long terminal stretch of shifts t ↦ 2t−1. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
    let D := fun q : ℕ => ordCompl[2] (1+q)
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
    let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
    (T.filter (fun x => x ∣ 2^a+1 ∧ ∃ h ∈ S, 8 ∣ 1+h ∧
      Relation.ReflTransGen (fun z w => R z w ∧ 1+w=2*z) h x ∧
      ∃ k : ℕ, x=2^k*(h-1)+1 ∧
        ((k=1 ∧ a.factorization 2=1 ∧ x%16=13) ∨ (2≤k ∧ a.factorization 2<k ∧ x%8=1)))).card ≤ K

/-- Uniform bound on terminal primes with a distinct simple sibling at their next parent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
    let D := fun q : ℕ => ordCompl[2] (1+q)
    let R := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ D y = x
    let T := S.filter (fun x => (∃ p ∈ B, Relation.ReflTransGen R p x) ∧ ∀ y, ¬R x y)
    (T.filter (fun x => ¬x ∣ 2^a+1 ∧ ∃ q ∈ S, x ∣ 1+q ∧ ∃ y ∈ S, y ≠ x ∧ y ∣ 1+q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro hA hM c hc power
  obtain ⟨A,ab⟩ := hA c hc power
  obtain ⟨M,mb⟩ := hM c hc power
  refine ⟨A+M+((∏ q ∈ c.primeFactors, (1+q^c.factorization q)).primeFactors.card +
        ∑ z ∈ c.primeFactors, c.factorization z),?_⟩
  intro a S
  dsimp only
  intro ha _size bounded primeS balance
  classical
  let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
  have sub : B ⊆ S := filter_subset _ _
  have start : ∀ p ∈ B, 8 ∣ 1+p ∧ p%3=1 ∧ ¬(ordCompl[2] (1+p)).Prime := by
    intro p hpB
    obtain ⟨_,h8,_,_,_,h3,r,hr,t,ht,_,_,oddpart,_,_⟩ := mem_filter.mp hpB
    refine ⟨h8,h3,?_⟩
    rw [oddpart]
    exact Nat.not_prime_mul (primeS r hr).1.ne_one (primeS t ht).1.ne_one
  have estimate := endpoint_estimate (by omega : 0<a) hc (fun q hq => (mem_Icc.mp (bounded hq)).1)
    primeS balance sub start
  have h1 := ab a S ha _size bounded primeS balance
  have h2 := mb a S ha _size bounded primeS balance
  exact estimate.2.trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) _)

/-- Each of the two restricted counts is bounded by the original constant. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro c hc power <;> obtain ⟨K,hK⟩ := h c hc power <;>
    refine ⟨K,?_⟩ <;> intro a S <;> dsimp only <;> intro ha _size bounded primeS balance
  all_goals
    classical
    let B := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
          ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
          p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
            7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
            r % 3 = 1 ∧ r' % 3 = 1 ∧
            (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
            (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
    have sub : B ⊆ S := filter_subset _ _
    have start : ∀ p ∈ B, 8 ∣ 1+p ∧ p%3=1 ∧ ¬(ordCompl[2] (1+p)).Prime := by
      intro p hpB
      obtain ⟨_,h8,_,_,_,h3,r,hr,t,ht,_,_,oddpart,_,_⟩ := mem_filter.mp hpB
      refine ⟨h8,h3,?_⟩
      rw [oddpart]
      exact Nat.not_prime_mul (primeS r hr).1.ne_one (primeS t ht).1.ne_one
    have estimate := endpoint_estimate (by omega : 0<a) hc (fun q hq => (mem_Icc.mp (bounded hq)).1)
      primeS balance sub start
    have cap := estimate.1.trans (hK a S ha _size bounded primeS balance)
    first | exact (Nat.le_add_right _ _).trans cap | exact (Nat.le_add_left _ _).trans cap

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1_H2_R1
