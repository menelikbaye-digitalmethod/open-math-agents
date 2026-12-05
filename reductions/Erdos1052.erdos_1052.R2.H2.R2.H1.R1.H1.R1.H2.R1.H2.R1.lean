import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# Prime-index cofactors and their successor trees

Above the cutoff a > c², the quotient Q is a squarefree product of full-order
support primes, disjoint from the Fermat factor F. Each such prime has a
nontrivial odd successor part. Cancelling Q in the balance equation bounds the
number of quotient roots by the number of remaining vertices plus Ω(c).

When the core is coprime to 3, every quotient root is 1 modulo 3 and the
exponent cannot be 5 modulo 6.

Two bounds on computed forests suffice. One counts vertices from F and the
fixed core. The other counts proper descendants from Q, omitting its roots.
-/

-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1 (base_seed_dvd split_core_sum)

theorem mem_tree :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  ∀ {c x t : ℕ},
    t ∈ tree c x ↔ t = x ∨ ∃ y ∈ children c x, t ∈ tree c y := by
  intro factors children tree c x t
  conv_lhs => simp only [tree]; rw [Nat.strongRecOn_eq]
  simp [tree]

private theorem tree_subset :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  ∀ {c : ℕ} {P : ℕ → Prop} (_ : ∀ x, P x → ∀ y ∈ children c x, P y) (x : ℕ) (_ : P x),
    ∀ t ∈ tree c x, P t := by
  intro factors children tree c P step x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro t ht
    rcases mem_tree.mp ht with rfl | ⟨y,hy,ht⟩
    · exact hx
    · exact ih y (Finset.mem_filter.mp hy).2 (step x hx y hy) t ht

private theorem child_lt {p x : ℕ} (pp : p.Prime) (px : x.Prime)
    (op : 2 < p) (ox : 2 < x) (dv : x ∣ 1+p) : x < p := by
  have bp := pp.eq_two_or_odd.resolve_left (by omega)
  have bx := px.eq_two_or_odd.resolve_left (by omega)
  have le := Nat.le_of_dvd (by omega : 0 < 1+p) dv
  by_contra! h
  have e : x = p := by omega
  subst x
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp dv
  exact (by have := Nat.le_of_dvd Nat.one_pos this; omega)

theorem tree_closed :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  ∀ {c x t y : ℕ} (_ : t ∈ tree c x) (_ : y ∈ children c t),
    y ∈ tree c x := by
  intro factors children tree c x t y ht hy
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases mem_tree.mp ht with rfl | ⟨z,hz,ht⟩
    · exact mem_tree.mpr (.inr ⟨y,hy,mem_tree.mpr (.inl rfl)⟩)
    · exact mem_tree.mpr (.inr ⟨z,hz,ih z (Finset.mem_filter.mp hz).2 ht⟩)

private theorem mem_factors :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  ∀ {c n x : ℕ} (_ : n ≠ 0),
    x ∈ factors c n ↔ x.Prime ∧ x ∣ n ∧ 2 < x ∧ ¬x ∣ c := by
  intro factors c n x hn
  simp only [factors, Finset.mem_filter, Nat.mem_primeFactors]
  tauto

private theorem mem_children :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  ∀ {c p x : ℕ},
    x ∈ children c p ↔ (x.Prime ∧ x ∣ 1+p ∧ 2 < x ∧ ¬x ∣ c) ∧ x < p := by
  intro factors children c p x
  exact Finset.mem_filter.trans (and_congr_left fun _ => mem_factors (by omega))

private theorem core_pos :
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  ∀ (c : ℕ),
    0 < core c := by
  intro core c
  exact Finset.prod_pos (fun _ _ => by omega)

private theorem seed_pos :
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  ∀ (c a : ℕ),
    0 < seed c a := by
  intro core seed c a
  exact Nat.mul_pos (Nat.succ_pos _) (core_pos c)

/-- In every balanced configuration, the simple support is uniquely determined by c and a. -/
theorem recover_support :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  ∀ {c a : ℕ} {S : Finset ℕ} (_ : ∀ x ∈ S, x.Prime ∧ 2 < x ∧ ¬x ∣ c) (_ : seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)),
    S = forest c (seed c a) := by
  intro factors children tree forest core seed c a S hs eqn
  let n := seed c a
  have from_left {x : ℕ} (px : x.Prime) (ox : 2 < x) (cx : ¬x ∣ c)
      (dv : x ∣ n * (∏ y ∈ S, (1+y))) : x ∈ S := by
    rw [show n = seed c a from rfl,eqn] at dv
    have nx : ¬x ∣ 2 := fun e => (by omega : x ≠ 2) ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp e)
    rcases px.dvd_mul.mp dv with e | e
    · rcases px.dvd_mul.mp e with e | e
      · exact (nx e).elim
      · rcases px.dvd_mul.mp e with e | e
        · exact (nx (px.dvd_of_dvd_pow e)).elim
        · exact (cx e).elim
    · obtain ⟨z,hz,dz⟩ := px.prime.exists_mem_finset_dvd e
      have ez : x = z := (Nat.prime_dvd_prime_iff_eq px (hs z hz).1).mp dz
      exact ez ▸ hz
  have roots {x : ℕ} (h : x ∈ factors c n) : x ∈ S := by
    obtain ⟨px,dx,ox,cx⟩ := (mem_factors (seed_pos c a).ne').mp h
    exact from_left px ox cx (dvd_mul_of_dvd_left dx _)
  have step (z : ℕ) (hz : z ∈ S) (x : ℕ) (hx : x ∈ children c z) : x ∈ S := by
    obtain ⟨⟨px,dx,ox,cx⟩,_⟩ := mem_children.mp hx
    exact from_left px ox cx (dvd_mul_of_dvd_right (dx.trans
      (Finset.dvd_prod_of_mem (fun y => 1+y) hz)) _)
  apply Finset.Subset.antisymm
  · intro t ht
    let bound := S.sup id
    have up (k : ℕ) : ∀ x ∈ S, bound-x = k → x ∈ forest c n := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro x hx hk
        obtain ⟨px,ox,cx⟩ := hs x hx
        have dv : x ∣ n * (∏ y ∈ S, (1+y)) := by
          rw [show n = seed c a from rfl,eqn]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hx) _
        rcases px.dvd_mul.mp dv with dx | dx
        · exact Finset.mem_biUnion.mpr ⟨x,(mem_factors (seed_pos c a).ne').mpr
            ⟨px,dx,ox,cx⟩,mem_tree.mpr (.inl rfl)⟩
        · obtain ⟨y,hy,dy⟩ := px.prime.exists_mem_finset_dvd dx
          have lt := child_lt (hs y hy).1 px (hs y hy).2.1 ox dy
          have by' : y ≤ bound := Finset.le_sup (f := id) hy
          obtain ⟨z,hz,hyt⟩ := Finset.mem_biUnion.mp (ih (bound-y) (by omega) y hy rfl)
          exact Finset.mem_biUnion.mpr ⟨z,hz,tree_closed hyt (mem_children.mpr ⟨⟨px,dy,ox,cx⟩,lt⟩)⟩
    exact up _ t ht rfl
  · intro t ht
    obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
    exact tree_subset step x (roots hx) t ht



/-- A full-order root greater than 3 has a nontrivial odd successor part.
If its successor were 2^v then the order would divide v. Even v makes
2^v - 1 divisible by 3, contradicting the primality of the root. -/
theorem successor_has_odd_factor {r a : ℕ} (rp : r.Prime) (large : 3<r)
    (ord : orderOf (2 : ZMod r) = 2*a) : 1 < ordCompl[2] (1+r) := by
  by_contra! small
  have pos := Nat.ordCompl_pos 2 (by omega : 1+r≠0)
  have trivial : ordCompl[2] (1+r)=1 := by omega
  let v := (1+r).factorization 2
  have eqn : 2^v = 1+r := by
    have prod := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
    rwa [trivial,mul_one] at prod
  have z : ((2 : ZMod r)^v) = 1 := by
    have eqz := congrArg (fun n : ℕ => (n : ZMod r)) eqn
    simpa using eqz
  have dvd := orderOf_dvd_of_pow_eq_one z
  rw [ord] at dvd
  obtain ⟨k,hk⟩ := (dvd_mul_right 2 a).trans dvd
  have mod3 := (by decide : (2^2 : ℕ) ≡ 1 [MOD 3]).pow k
  rw [←pow_mul,←hk,eqn,one_pow] at mod3
  change (1+r)%3=1 at mod3
  have dr : 3∣r := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp dr
  omega


/-- After the cutoff every cofactor prime is a simple support prime, disjoint from
the Fermat factor. In particular the entire cofactor is squarefree. -/
theorem clean_quotient {a k t c F Q : ℕ} {S : Finset ℕ}
    (A : 2^k*t=a) (tp : t.Prime) (od : Odd t) (hf : F=2^(2^k)+1)
    (eqn : F*Q=2^a+1) (hc : 0<c) (cut : c^2<a)
    (hs : ∀ r ∈ S, r.Prime) (seed : 2^a+1 ∣ c * ∏ r ∈ S, r) :
    Squarefree Q ∧ Q.Coprime F ∧ Q.primeFactors ⊆ S ∧
      ∀ r ∈ Q.primeFactors, 2*a ∣ r-1 := by
  have qpos : Q ≠ 0 := by rintro rfl; simp at eqn
  have get {r : ℕ} (rp : r.Prime) (d : r ∣ Q) :
      r ∈ S ∧ c < r ∧ ¬ r ∣ F := by
    have lb := OuterPrime.prime_bound tp od rp d (k:=k) (by simpa only [←hf,A] using eqn)
    have big : c < r := by rw [A] at lb; by_contra! h; exact cut.not_ge (lb.trans (Nat.pow_le_pow_left h 2))
    have ds : r ∣ 2^a+1 := eqn ▸ dvd_mul_of_dvd_right d F
    have mem : r ∈ S := by
      rcases rp.dvd_mul.mp (ds.trans seed) with dc | ds'
      · exact (big.not_ge (Nat.le_of_dvd hc dc)).elim
      · obtain ⟨z,hz,dz⟩ := rp.prime.exists_mem_finset_dvd ds'
        exact (Nat.prime_dvd_prime_iff_eq rp (hs z hz)).mp dz ▸ hz
    refine ⟨mem,big,fun df => OuterBlocks.once hc S hs mem big ?_⟩
    exact ((Nat.mul_dvd_mul df d).trans (dvd_of_eq eqn)).trans seed
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, Nat.coprime_of_dvd ?_, ?_, ?_⟩
  · intro r rp sq
    obtain ⟨mem,big,_⟩ := get rp ((dvd_mul_right r r).trans sq)
    exact OuterBlocks.once hc S hs mem big ((dvd_mul_of_dvd_right sq F).trans ((dvd_of_eq eqn).trans seed))
  · intro r rp dq df
    exact (get rp dq).2.2 df
  · intro r hr
    exact (get (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)).1
  · intro r hr
    obtain ⟨rp,d,_⟩ := Nat.mem_primeFactors.mp hr
    rw [← A]
    apply OuterOrder.progression tp od rp
    · rw [A,←eqn]; exact dvd_mul_of_dvd_right d F
    · rw [←hf]; exact (get rp d).2.2

/-- The size witness and squarefreeness force at least two different prime roots. -/
theorem two_roots {q Q : ℕ} (qp : q.Prime) (d : q ∣ Q) (size : q^2 ≤ Q)
    (sf : Squarefree Q) : 2 ≤ Q.primeFactors.card := by
  by_contra! few
  have qm := Nat.mem_primeFactors.mpr ⟨qp,d,sf.ne_zero⟩
  have one := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨qm,fun x hx => Finset.card_le_one_iff.mp (by omega : Q.primeFactors.card≤1) hx qm⟩
  have prod := Nat.prod_primeFactors_of_squarefree sf
  rw [one, Finset.prod_singleton] at prod
  have := qp.two_le
  rw [←prod,pow_two] at size
  nlinarith

private theorem factor_length_prod {T : Finset ℕ} {f : ℕ → ℕ}
    (pos : ∀ t ∈ T, f t ≠ 0) :
    (∏ t ∈ T, f t).primeFactorsList.length = ∑ t ∈ T, (f t).primeFactorsList.length := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have p := fun y hy => pos y (Finset.mem_insert_of_mem (b:=x) hy)
    have h := (Nat.perm_primeFactorsList_mul (pos x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr p)).length_eq
    simpa only [List.length_append,ih p] using h

/-- Cancel the cofactor against its roots in the balance equation. Every odd
successor part of a root has to fit in the core and the remaining support. -/
theorem root_budget {a c Q : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hs : ∀ x ∈ S, x.Prime)
    (sf : Squarefree Q) (sub : Q.primeFactors ⊆ S) (dvd : Q ∣ 2^a+1)
    (total : (2^a+1)*(∏ x ∈ S, ordCompl[2] (1+x)) ∣ c*∏ x ∈ S, x)
    (nontriv : ∀ x ∈ Q.primeFactors, 1 < ordCompl[2] (1+x)) :
    (∏ x ∈ Q.primeFactors, ordCompl[2] (1+x)) ∣ c*∏ x ∈ S \ Q.primeFactors, x ∧
    Q.primeFactors.card ≤ c.primeFactorsList.length + (S \ Q.primeFactors).card := by
  let T := Q.primeFactors
  let R := S \ T
  let f := fun x : ℕ => ordCompl[2] (1+x)
  have prod : (∏ x ∈ R, x)*(∏ x ∈ T, x)=∏ x ∈ S, x := Finset.prod_sdiff sub
  rw [Nat.prod_primeFactors_of_squarefree sf] at prod
  have demands : (∏ x ∈ T, f x) ∣ ∏ x ∈ S, f x := Finset.prod_dvd_prod_of_subset _ _ _ sub
  have bound : Q*(∏ x ∈ T, f x) ∣ Q*(c*∏ x ∈ R, x) := by
    simpa only [←prod, mul_comm, mul_assoc, mul_left_comm] using (Nat.mul_dvd_mul dvd demands).trans total
  have divides := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero sf.ne_zero) bound
  refine ⟨divides,?_⟩
  have ps : ∀ x ∈ R, x.Prime := fun x hx => hs x (Finset.mem_sdiff.mp hx).1
  have rpos : (∏ x ∈ R, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (ps x hx).ne_zero
  have lower : T.card ≤ (∏ x ∈ T, f x).primeFactorsList.length := by
    rw [factor_length_prod (fun x hx => by have := nontriv x hx; change f x ≠ 0; dsimp [f]; omega)]
    calc
      T.card = ∑ _x ∈ T, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        have v := nontriv x hx
        have n0 : f x ≠ 0 := by dsimp [f]; omega
        by_contra! zero
        have emp : (f x).primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
        have prod := Nat.prod_primeFactorsList n0
        rw [emp,List.prod_nil] at prod
        change 1<f x at v
        omega
  obtain ⟨z,hz⟩ := divides
  have nz := mul_ne_zero hc.ne' rpos
  have zp : z ≠ 0 := by rintro rfl; simp_all
  have fpos : (∏ x ∈ T, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => by
    have h := nontriv x hx; change 1<f x at h; omega
  have cmp := (Nat.perm_primeFactorsList_mul fpos zp).length_eq
  rw [←hz,List.length_append] at cmp
  have addlen := (Nat.perm_primeFactorsList_mul hc.ne' rpos).length_eq
  rw [List.length_append,factor_length_prod (f:=fun x : ℕ => x) (fun x hx => (ps x hx).ne_zero)] at addlen
  have ones : (∑ x ∈ R, x.primeFactorsList.length) = R.card := by
    calc
      _ = ∑ _x ∈ R, 1 := Finset.sum_congr rfl fun x hx => by simp [Nat.primeFactorsList_prime (ps x hx)]
      _ = _ := by simp
  change T.card ≤ c.primeFactorsList.length + R.card
  change (c*∏ x ∈ R,x).primeFactorsList.length = c.primeFactorsList.length +
    (∑ x ∈ R, x.primeFactorsList.length) at addlen
  omega


theorem full_order {a k t x : ℕ} (ha : 0 < a) (px : x.Prime) (ox : 2 < x)
    (dx : x ∣ 2^a+1) (A : 2^k*t=a) (tp : t.Prime)
    (out : ¬x ∣ 2^(2^k)+1) : orderOf (2 : ZMod x) = 2*a := by
  let : Fact x.Prime := ⟨px⟩
  have nx : ¬x ∣ 2 := fun e => (by omega : x ≠ 2) ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp e)
  have two : (2 : ZMod x) ≠ 0 := fun h => nx ((ZMod.natCast_eq_zero_iff 2 x).mp (by exact_mod_cast h))
  have neg : (2 : ZMod x)^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ x).mpr dx
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have n1 : (-1 : ZMod x) ≠ 1 := fun h => two (by linear_combination -h)
  have ord2 : orderOf ((2 : ZMod x)^a) = 2 := by
    apply orderOf_eq_prime
    · rw [neg]; norm_num
    · rw [neg]; exact n1
  let o := orderOf (2 : ZMod x)
  let d := o.gcd a
  let m := a/d
  have dpos : 0 < d := Nat.gcd_pos_of_pos_right _ ha
  have quot : o/d = 2 := (orderOf_pow' (2 : ZMod x) ha.ne').symm.trans ord2
  have eqn : o = 2*d := by rw [←quot,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have dm : d*m = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right o a)
  have cop : (o/d).Coprime m := Nat.coprime_div_gcd_div_gcd dpos
  have odd : Odd m := Nat.coprime_two_left.mp (quot ▸ cop)
  have sq : ((2 : ZMod x)^d)^2 = 1 := by
    rw [←pow_mul,mul_comm d 2,←eqn]
    exact pow_orderOf_eq_one _
  have half : (2 : ZMod x)^d = -1 := (sq_eq_one_iff.mp sq).resolve_left (by
    intro e
    have w : o ∣ d := orderOf_dvd_of_pow_eq_one e
    have := Nat.le_of_dvd dpos w
    omega)
  have smaller : x ∣ 2^d+1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    rw [half,neg_add_cancel]
  have md : m ∣ t := (Nat.coprime_two_right.mpr odd |>.pow_right k).dvd_of_dvd_mul_left
    (A ▸ (dm ▸ dvd_mul_left m d))
  rcases (Nat.dvd_prime tp).mp md with one | all
  · rw [one,mul_one] at dm
    simpa only [dm] using eqn
  · rw [all,←A] at dm
    exact (out ((Nat.eq_of_mul_eq_mul_right tp.pos dm) ▸ smaller)).elim


/-- With 3 outside the core, the entire odd supply contains at most one factor of 3. -/
private theorem no_nine {c : ℕ} {S : Finset ℕ} (nc : ¬3∣c)
    (hs : ∀ x ∈ S, x.Prime) : ¬9 ∣ c*∏ x ∈ S,x := by
  intro d
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr nc
  have nine : 3*3 ∣ ∏ x ∈ S,x := (cop.mul_left cop).dvd_of_dvd_mul_left d
  have three := (by decide : 3∣3*3).trans nine
  obtain ⟨r,hr,dr⟩ := (by decide : Nat.Prime 3).prime.exists_mem_finset_dvd three
  have mem : 3 ∈ S := (Nat.prime_dvd_prime_iff_eq (by decide) (hs r hr)).mp dr ▸ hr
  exact OuterBlocks.once Nat.one_pos S hs mem (by decide) (by simpa only [one_mul] using nine)

/-- If the core is prime to 3, all quotient roots lie in the residue class 1 modulo
3 and exponents congruent to 5 modulo 6 are excluded. For even a the quotient
is 1 modulo 3, so a unique root in the residue class 2 is impossible. For odd a
the Fermat factor itself uses the available factor of 3. -/
theorem ternary_sieve {a k t c F Q : ℕ} {S : Finset ℕ}
    (A : 2^k*t=a) (hf : F=2^(2^k)+1)
    (eqn : F*Q=2^a+1) (nc : ¬3∣c) (hs : ∀ x ∈ S, x.Prime)
    (sf : Squarefree Q) (free : Q.Coprime F) (sub : Q.primeFactors ⊆ S)
    (total : (2^a+1)*(∏ x ∈ S, ordCompl[2] (1+x)) ∣ c*∏ x ∈ S,x) :
    (∀ r ∈ Q.primeFactors, r % 3 = 1) ∧ a % 6 ≠ 5 := by
  let f := fun x : ℕ => ordCompl[2] (1+x)
  have hit {x : ℕ} (h : x%3=2) : 3 ∣ f x := by
    apply Nat.dvd_ordCompl_of_dvd_not_dvd (by omega) (by decide)
  have no9 := no_nine nc hs
  have unique {r s : ℕ} (hr : r∈S) (hs' : s∈S) (r2 : r%3=2) (s2 : s%3=2) : r=s := by
    by_contra ne
    have rem := Finset.mem_erase.mpr ⟨Ne.symm ne,hs'⟩
    have d : 9 ∣ ∏ x ∈ S, f x := by
      rw [← Finset.mul_prod_erase S f hr]
      exact Nat.mul_dvd_mul (hit r2) ((hit s2).trans (Finset.dvd_prod_of_mem f rem))
    exact no9 ((dvd_mul_of_dvd_right d (2^a+1)).trans total)
  have product := Nat.prod_primeFactors_of_squarefree sf
  by_cases zero : k=0
  · have F3 : F=3 := by simp [hf,zero]
    have base : 3 ∣ 2^a+1 := eqn ▸ (F3 ▸ dvd_mul_right F Q)
    have ones (r : ℕ) (hr : r∈Q.primeFactors) : r%3=1 := by
      have no0 : ¬3∣r := by
        intro d
        exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
          (d.trans (Nat.dvd_of_mem_primeFactors hr)) (F3 ▸ dvd_refl F)) free
      have no2 : r%3 ≠ 2 := fun e => no9 ((Nat.mul_dvd_mul base
        ((hit e).trans (Finset.dvd_prod_of_mem f (sub hr)))).trans total)
      omega
    refine ⟨ones,?_⟩
    have m : Q ≡ 1 [MOD 3] := product ▸ (Nat.ModEq.prod_one (f:=fun x : ℕ => x) ones)
    change Q%3=1 at m
    intro five
    have decomp : a=6*(a/6)+5 := by omega
    have period : (2^6 : ℕ) ≡ 1 [MOD 9] := by decide
    have me := ((period.pow (a/6)).mul_right (2^5)).add_right 1
    rw [one_pow,one_mul,←pow_mul,←pow_add,←decomp,←eqn,F3] at me
    change (3*Q)%9=6 at me
    omega
  · have evenK : Even (2^k) := even_two.pow_of_ne_zero zero
    have evenA := A ▸ evenK.mul_right t
    have powmod {n : ℕ} (he : Even n) : 2^n+1 ≡ 2 [MOD 3] := by
      obtain ⟨z,rfl⟩ := he
      rw [←two_mul,pow_mul]
      simpa only [one_pow] using ((by decide : (2^2 : ℕ) ≡ 1 [MOD 3]).pow z).add_right 1
    have fm := powmod evenK
    rw [←hf] at fm
    have am := powmod evenA
    rw [←eqn] at am
    have qm : Q%3=1 := by
      change F%3=2 at fm
      change (F*Q)%3=2 at am
      rw [Nat.mul_mod,fm] at am
      omega
    refine ⟨?_,by obtain ⟨z,hz⟩ := evenA; omega⟩
    intro r hr
    have no0 (w : ℕ) (hw : w∈Q.primeFactors) : ¬3∣w := by
      intro dw
      have := dw.trans (Nat.dvd_of_mem_primeFactors hw)
      omega
    by_contra bad
    have r2 : r%3=2 := by have := no0 r hr; omega
    have rest : ∀ w ∈ Q.primeFactors.erase r, w ≡ 1 [MOD 3] := by
      intro w hw
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hw
      have n2 : w%3≠2 := fun e => ne (unique (sub mem) (sub hr) e r2)
      change w%3=1
      have := no0 w mem
      omega
    have m := Nat.ModEq.prod_one (f:=fun x : ℕ => x) rest
    change (∏ x ∈ Q.primeFactors.erase r,x)%3=1 at m
    rw [←Finset.mul_prod_erase Q.primeFactors (fun x : ℕ => x) hr] at product
    change r*(∏ x ∈ Q.primeFactors.erase r,x)=Q at product
    rw [←product,Nat.mul_mod,r2,m] at qm
    contradiction


/-- Bound the forest supplied by the Fermat factor and the fixed core. -/
def H1 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ,
      let F := 2^(2^padicValNat 2 a)+1
      let Q := (2^a+1)/F
      let S := forest c (seed c a)
      5 ≤ a → c^2 < a → (a.divMaxPow 2).Prime →
      seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y) →
      (¬3∣c → (∀ r ∈ Q.primeFactors, r%3=1) ∧ a%6≠5) →
      Squarefree Q → Q.Coprime F → 2 ≤ Q.primeFactors.card →
      (∀ r ∈ Q.primeFactors, orderOf (2 : ZMod r) = 2*a) →
      (∏ r ∈ Q.primeFactors, ordCompl[2] (1+r)) ∣ c*∏ x ∈ S \ Q.primeFactors, x →
      (forest c (F*core c)).card ≤ K


/-- Bound only the descendants below quotient roots, omitting the root primes. -/
def H2 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ,
      let F := 2^(2^padicValNat 2 a)+1
      let Q := (2^a+1)/F
      let S := forest c (seed c a)
      5 ≤ a → c^2 < a → (a.divMaxPow 2).Prime →
      seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y) →
      (¬3∣c → (∀ r ∈ Q.primeFactors, r%3=1) ∧ a%6≠5) →
      Squarefree Q → Q.Coprime F → 2 ≤ Q.primeFactors.card →
      (∀ r ∈ Q.primeFactors, orderOf (2 : ZMod r) = 2*a) →
      (∏ r ∈ Q.primeFactors, ordCompl[2] (1+r)) ∣ c*∏ x ∈ S \ Q.primeFactors, x →
      (forest c Q \ Q.primeFactors).card ≤ K


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  intro first second c hc powerful
  obtain ⟨J,hJ⟩ := first c hc powerful
  obtain ⟨K,hK⟩ := second c hc powerful
  let U := (1+2^(c^2))*core c+1
  refine ⟨max U (c.primeFactorsList.length + 2*(J+K)),?_⟩
  intro a S b u ha h4 sub hs balance tp witness
  have ap : 0<a := by omega
  by_cases small : a≤c^2
  · exact (card_small_a ap hc S small sub).trans (le_max_left U _)
  have cut : c^2<a := by omega
  let k := padicValNat 2 a
  let t := a.divMaxPow 2
  let F := 2^(2^k)+1
  let Q := (2^a+1)/F
  have A : 2^k*t=a := Nat.pow_padicValNat_mul_divMaxPow ..
  have od : Odd t := Nat.not_even_iff_odd.mp (fun e => Nat.not_dvd_divMaxPow
    (by decide : 1<2) ap.ne' (even_iff_two_dvd.mp e))
  have eqn : F*Q=2^a+1 := Nat.mul_div_cancel' (base_seed_dvd ap)
  have dQ : Q ∣ 2^a+1 := eqn ▸ dvd_mul_left Q F
  have primes : ∀ x ∈ S, x.Prime := fun x hx => (hs x hx).1
  have supply := OuterBlocks.seed_balance ap hc S balance
  obtain ⟨sf,free,inS,prog⟩ := clean_quotient A tp od (show F=2^(2^k)+1 from rfl)
    eqn hc.pos cut primes supply
  have big {r : ℕ} (hr : r ∈ Q.primeFactors) : 3 < r := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have dv := prog r hr
    have lb := Nat.le_of_dvd (by have := rp.two_le; omega : 0<r-1) dv
    omega
  have ords : ∀ r ∈ Q.primeFactors, orderOf (2 : ZMod r) = 2*a := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have dr := Nat.dvd_of_mem_primeFactors hr
    exact full_order ap rp (by have := big hr; omega) (dr.trans dQ) A tp
      (fun df => (Nat.not_coprime_of_dvd_of_dvd rp.one_lt dr df) free)
  obtain ⟨q,hm,_,dq,qs⟩ := witness
  have two := two_roots (primes q hm) dq qs sf
  have total := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ap hc S balance
  have sieve := fun nc => ternary_sieve A (show F=2^(2^k)+1 from rfl) eqn nc primes sf free inS total
  obtain ⟨db,nb⟩ := root_budget hc.pos primes sf inS dQ total (fun r hr =>
    successor_has_odd_factor (Nat.prime_of_mem_primeFactors hr) (big hr) (ords r hr))
  have seedEq : u = seed c a := by
    change (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = _
    rw [split_core_sum ap hc,Nat.add_comm 1 (2^a)]
  have bal : seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y) := seedEq ▸ balance
  have recover : S = forest c (seed c a) := recover_support (fun x hx =>
    ⟨primes x hx,(Finset.mem_Icc.mp (sub hx)).1,fun dx => (hs x hx).2 (dvd_mul_of_dvd_right dx _)⟩) bal
  rw [recover] at bal db
  have hj : (forest c (F*core c)).card ≤ J := hJ a ha cut tp bal sieve sf free two ords db
  have hk : (forest c Q \ Q.primeFactors).card ≤ K := hK a ha cut tp bal sieve sf free two ords db
  have cover : S \ Q.primeFactors ⊆ forest c (F*core c) ∪ (forest c Q \ Q.primeFactors) := by
    intro x hx
    obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
    rw [recover] at hx
    obtain ⟨r,hr,xt⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨rp,ds,gt,nc⟩ := (mem_factors (seed_pos c a).ne').mp hr
    have decomp : seed c a = (F*core c)*Q := by dsimp [seed]; rw [←eqn]; ring
    change r ∣ seed c a at ds
    rw [decomp] at ds
    rcases rp.dvd_mul.mp ds with e | e
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,(mem_factors
        (mul_ne_zero (by dsimp [F]; positivity) (core_pos c).ne')).mpr ⟨rp,e,gt,nc⟩,xt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨r,(mem_factors sf.ne_zero).mpr ⟨rp,e,gt,nc⟩,xt⟩,nx⟩)
  have rem := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have count := Finset.card_sdiff_add_card_eq_card inS
  apply le_trans _ (le_max_right U _)
  omega


end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
