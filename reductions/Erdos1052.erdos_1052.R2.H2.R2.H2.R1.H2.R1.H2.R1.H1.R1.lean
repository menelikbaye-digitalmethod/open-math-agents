import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Prime successor forests for a fixed odd core

For a positive seed, take its odd prime divisors outside the core, then recursively
include the odd prime divisors outside the core of each successor. Each edge descends.
The balance equation forces the whole simple support to equal this finite forest.

For a partial seed dividing the full numerator, its odd demand divides the core
times the product of its forest. Failure at an exponent excludes every odd multiple.
On removing the fixed forest, all remaining parents marked by a core prime share
its residual budget. For core 1225 only one factor of 7 remains.

The remaining two hypotheses bound a computable score at a binary root. Its least
signed exponent is either a power of two or has a nontrivial odd part. The order and
valuation restrictions and the passage from a fork to a scored root are proved below.
-/

-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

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

private theorem forest_good :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  ∀ {c n x : ℕ} (_ : n ≠ 0) (_ : x ∈ forest c n),
    x.Prime ∧ 2 < x ∧ ¬x ∣ c := by
  intro factors children tree forest c n x hn hx
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨pz,_,oz,cz⟩ := (mem_factors hn).mp hz
  apply tree_subset (P := fun t => t.Prime ∧ 2 < t ∧ ¬t ∣ c) _ z ⟨pz,oz,cz⟩ x hx
  intro _ _ y hy
  obtain ⟨⟨py,_,oy,cy⟩,_⟩ := mem_children.mp hy
  exact ⟨py,oy,cy⟩

private theorem forest_mono :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  ∀ {c n N : ℕ} (_ : n ≠ 0) (_ : N ≠ 0) (_ : n ∣ N),
    forest c n ⊆ forest c N := by
  intro factors children tree forest c n N hn hN dv
  intro t ht
  obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨px,dx,ox,cx⟩ := (mem_factors hn).mp hx
  exact Finset.mem_biUnion.mpr ⟨x,(mem_factors hN).mpr ⟨px,dx.trans dv,ox,cx⟩,ht⟩

/-- For a partial seed n, a core divisor z used by successors outside its forest
must still fit alongside the entire odd demand inside the forest. -/
theorem partial_budget :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  ∀ {c a n z : ℕ} (_ : 0 < n) (_ : n ∣ seed c a) (_ : Balanced c a) (_ : ∀ p, p.Prime → p ∣ z → p ∣ c) (_ : z.Coprime 2) (_ : z ∣ ∏ y ∈ forest c (seed c a) \ forest c n, (1+y)),
    oddDemand c n * z ∣ supply c n := by
  intro factors children tree forest core seed Balanced oddDemand supply c a n z hn seedDiv ok zc zo reserve
  let T := forest c n
  let S := forest c (seed c a)
  let D := n * ∏ t ∈ T, (1+t)
  let O := ordCompl[2] D
  have sub : T ⊆ S := forest_mono hn.ne' (seed_pos c a).ne' seedDiv
  have good (x : ℕ) (h : x ∈ S) := forest_good (seed_pos c a).ne' h
  have whole : D*z ∣ 2*(2^a*c)*(∏ y ∈ S, y) := by
    change seed c a * (∏ y ∈ S, (1+y)) = _ at ok
    rw [←ok,←Finset.prod_sdiff (f := fun y => 1+y) sub]
    calc D*z = n*(z*(∏ y ∈ T, (1+y))) := by dsimp [D]; ring
         _ ∣ _ := Nat.mul_dvd_mul seedDiv (Nat.mul_dvd_mul_right reserve _)
  have pos : 0 < D := Nat.mul_pos hn (Finset.prod_pos fun _ _ => by omega)
  have oddDiv : O ∣ D := Nat.ordCompl_dvd D 2
  have oddTwo : O.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two pos.ne')).symm
  have outside : O.Coprime (∏ y ∈ S \ T, y) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro y hy
    obtain ⟨ys,yt⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨py,oy,cy⟩ := good y ys
    apply Nat.Coprime.symm
    apply py.coprime_iff_not_dvd.mpr
    intro e
    have dy := e.trans oddDiv
    change y ∣ n * (∏ z ∈ T, (1+z)) at dy
    apply yt
    rcases py.dvd_mul.mp dy with sy | sy
    · exact Finset.mem_biUnion.mpr ⟨y,(mem_factors hn.ne').mpr
        ⟨py,sy,oy,cy⟩,mem_tree.mpr (.inl rfl)⟩
    · obtain ⟨z,hz,yz⟩ := py.prime.exists_mem_finset_dvd sy
      obtain ⟨pz,oz,_⟩ := good z (sub hz)
      obtain ⟨r,hr,zt⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨r,hr,tree_closed zt (mem_children.mpr
        ⟨⟨py,yz,oy,cy⟩,child_lt pz py oz oy yz⟩)⟩
  have zOutside : z.Coprime (∏ y ∈ S \ T, y) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro y hy
    obtain ⟨py,_,cy⟩ := good y (Finset.mem_sdiff.mp hy).1
    exact (py.coprime_iff_not_dvd.mpr (fun e => cy (zc y py e))).symm
  have total := (Nat.mul_dvd_mul_right oddDiv z).trans whole
  rw [show 2*(2^a*c)*(∏ y ∈ S, y) = 2^(a+1)*(c*(∏ y ∈ S, y)) by rw [pow_succ]; ring] at total
  have rest := ((oddTwo.mul_left zo).pow_right (a+1)).dvd_of_dvd_mul_left total
  rw [←Finset.prod_sdiff (f := fun y : ℕ => y) sub] at rest
  apply (outside.mul_left zOutside).dvd_of_dvd_mul_right
  convert rest using 1
  dsimp [supply,T]
  ring

theorem odd_multiple_sieve :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  ∀ {c d m : ℕ} (_ : Odd m) (_ : Balanced c (d*m)),
    Passes c d := by
  intro factors children tree forest core seed Balanced oddDemand supply Passes c d m odd ok
  have lift : 2^d+1 ∣ (2^(d*m)+1 : ℕ) := by
    simpa only [one_pow,←pow_mul] using odd.nat_add_dvd_pow_add_pow (2^d) 1
  unfold Passes
  simpa only [mul_one] using partial_budget (seed_pos c d)
    (Nat.mul_dvd_mul_right lift (core c)) ok
    (fun p pp e => (pp.not_dvd_one e).elim) (Nat.coprime_one_left _) (one_dvd _)

/-- All outside parents marked by w share one fixed budget, with one factor w
reserved for each distinct parent. The bound depends only on the odd core. -/
theorem outside_marks :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  ∀ {c a w : ℕ} (_ : Odd c) (_ : w ∈ c.primeFactors) (_ : Balanced c a),
    w^(((forest c (seed c a) \ forest c (core c)).filter fun t => w ∣ 1+t).card) ∣ spare c := by
  intro factors children tree forest core seed Balanced oddDemand supply spare c a w hc hw ok
  let U := forest c (seed c a) \ forest c (core c)
  let M := U.filter fun t => w ∣ 1+t
  have wc := Nat.dvd_of_mem_primeFactors hw
  have wo : w.Coprime 2 := Nat.coprime_two_right.mpr (hc.of_dvd_nat wc)
  have shifts : w^M.card ∣ ∏ y ∈ U, (1+y) := by
    calc w^M.card = ∏ _y ∈ M, w := by simp
         _ ∣ ∏ y ∈ M, (1+y) := Finset.prod_dvd_prod_of_dvd _ _
           (fun _ h => (Finset.mem_filter.mp h).2)
         _ ∣ _ := Finset.prod_dvd_prod_of_subset M U _ (Finset.filter_subset ..)
  have reserve := partial_budget (core_pos c) (show core c ∣ seed c a from dvd_mul_left _ _) ok
    (fun p pp h => (pp.dvd_of_dvd_pow h).trans wc) (wo.pow_left M.card) shifts
  exact (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans reserve)).mpr reserve

/-- A failed test on the fixed numerator excludes every exponent a. -/
theorem core_fits :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  ∀ {c a : ℕ} (_ : Balanced c a),
    oddDemand c (core c) ∣ supply c (core c) := by
  intro factors children tree forest core seed Balanced oddDemand supply c a ok
  simpa only [mul_one] using partial_budget (core_pos c) (show core c ∣ seed c a from dvd_mul_left _ _)
    ok (fun p pp e => (pp.not_dvd_one e).elim) (Nat.coprime_one_left _) (one_dvd _)

/-- A simple binary root has an exact signed half-period d. The exponent is an
odd multiple d*m, and the root prime divides neither m nor the smaller seed twice. -/
theorem root_period {a x : ℕ} (ha : 0 < a) (px : x.Prime) (ox : 2 < x)
    (dx : x ∣ 2^a+1) (simple : ¬x^2 ∣ 2^a+1) :
    ∃ d m : ℕ, 0 < d ∧ Odd m ∧ a = d*m ∧ orderOf (2 : ZMod x) = 2*d ∧
      2*d ∣ x-1 ∧ x ∣ 2^d+1 ∧ ¬x^2 ∣ 2^d+1 ∧ ¬x ∣ m := by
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
  have lifts : 2^d+1 ∣ (2^a+1 : ℕ) := by
    simpa only [one_pow,←pow_mul,dm] using odd.nat_add_dvd_pow_add_pow (2^d) 1
  refine ⟨d,m,dpos,odd,dm.symm,eqn,eqn ▸ ZMod.orderOf_dvd_card_sub_one two,
    smaller,fun h => simple (h.trans lifts),?_⟩
  intro xm
  have v := padicValNat.pow_add_pow (p:=x) (x:=2^d) (y:=1)
    (px.odd_of_ne_two (by omega)) smaller (fun e => nx (px.dvd_of_dvd_pow e)) odd
  rw [one_pow,←pow_mul,dm] at v
  have v₁ := one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) smaller
  change 1 ≤ padicValNat x (2^d+1) at v₁
  have v₂ := one_le_padicValNat_of_dvd odd.pos.ne' xm
  apply simple
  apply (px.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
  rw [Nat.factorization_def _ px]
  change 2 ≤ padicValNat x (2^a+1)
  omega

/-- The fixed core 49 already demands more than its squarefree support can supply. -/
theorem no_balance_49 :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  ∀ (a : ℕ),
    ¬Balanced 49 a := by
  intro factors children tree forest core seed Balanced a
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  intro ok
  exact (by decide +kernel : ¬oddDemand 49 (core 49) ∣ supply 49 (core 49)) (core_fits ok)

/-- For 5²·7² the fixed forest spends the full 5-budget and leaves one factor of 7. -/
theorem spare_1225 :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  spare 1225 = 7 := by
  intro factors children tree forest core oddDemand supply spare
  decide +kernel

set_option maxRecDepth 6000 in
/-- The core and exponent of the fifth known unitary perfect number pass the exact test. -/
theorem balance_625_18 :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  Balanced 625 18 := by
  intro factors children tree forest core seed Balanced
  unfold Balanced; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Each listed level fails on its own partial forest, excluding every odd multiple. -/
theorem excluded_625 :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let excluded625 : Finset ℕ := {3,4,5,7,8,11,14,22}
  ∀ {d m : ℕ} (_ : d ∈ excluded625) (_ : Odd m),
    ¬Balanced 625 (d*m) := by
  intro factors children tree forest core seed Balanced excluded625 d m h hm
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  intro ok
  have pass := odd_multiple_sieve hm ok
  unfold Passes at pass
  have no : ∀ e ∈ excluded625, ¬oddDemand 625 (seed 625 e) ∣ supply 625 (seed 625 e) := by
    decide +kernel
  exact no d h pass

private theorem score_ge :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  let runnerUp (P : Finset ℕ) : ℕ := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  ∀ {c x t q p r : ℕ} (_ : t ∈ tree c x) (_ : 1 < Nat.gcd (spare c) (1+t)) (_ : q ∈ children c t) (_ : p ∈ children c q) (_ : r ∈ children c q) (_ : p ≠ r),
    min p r ≤ forkScore c x := by
  intro factors children tree forest core oddDemand supply spare runnerUp forkScore c x t q p r ht mark hq hp hr ne
  have h₁ := Finset.le_sup (f := min p) (Finset.mem_erase.mpr ⟨ne.symm,hr⟩)
  have h₂ := Finset.le_sup (f := fun s => ((children c q).erase s).sup (min s)) hp
  have h₃ := Finset.le_sup (f := fun z => runnerUp (children c z)) hq
  have h₄ := Finset.le_sup (s := (tree c x).filter fun t => 1 < (spare c).gcd (1+t)) (f := fun u => (children c u).sup fun z => runnerUp (children c z))
    (Finset.mem_filter.mpr ⟨ht,mark⟩)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Roots at a pure power-of-two signed exponent. -/
def H1 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) : ℕ := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
    ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ c : ℕ, Odd c → 1 < c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    oddDemand c (core c) ∣ supply c (core c) → 1 < spare c →
    ∃ B : ℕ, ∀ k : ℕ, ∀ x ∈ factors c (2^(2^k)+1),
      AdmissibleRoot c (2^k) x → forkScore c x ≤ B

/-- Roots with a nontrivial odd part j in the least signed exponent. -/
def H2 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) : ℕ := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
    ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ c : ℕ, Odd c → 1 < c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    oddDemand c (core c) ∣ supply c (core c) → 1 < spare c →
    ∃ B : ℕ, ∀ k j : ℕ, Odd j → 1 < j → ∀ x ∈ factors c (2^(2^k*j)+1),
      AdmissibleRoot c (2^k*j) x → forkScore c x ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) : Finset ℕ := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) : Finset ℕ := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ :=
    ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) : ℕ := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) : ℕ := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) : ℕ := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
    ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  intro h₁ h₂ c hc hc1 hpow
  have deferBound (P : ℕ → Prop)
      (h : oddDemand c (core c) ∣ supply c (core c) → 1 < spare c → ∃ B, P B) :
      ∃ B, (oddDemand c (core c) ∣ supply c (core c) ∧ 1 < spare c) → P B := by
    by_cases live : oddDemand c (core c) ∣ supply c (core c) ∧ 1 < spare c
    · obtain ⟨B,hB⟩ := h live.1 live.2
      exact ⟨B,fun _ => hB⟩
    · exact ⟨0,fun l => (live l).elim⟩
  obtain ⟨B₁,one⟩ := deferBound _ (h₁ c hc hc1 hpow)
  obtain ⟨B₂,many⟩ := deferBound _ (h₂ c hc hc1 hpow)
  let fixedBound := (forest c (core c)).sup id
  refine ⟨max fixedBound (max B₁ B₂),?_⟩
  intro a S b u ha _ hsub hS eqn t q p r w ht hq hp hr hw ne _ pq rq qt _ _ _ _ _ dt dq
  have hu : u = seed c a :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.sigma_power_two_times (by omega) hc
  have hs (x : ℕ) (hx : x ∈ S) : x.Prime ∧ 2 < x ∧ ¬x ∣ c :=
    ⟨(hS x hx).1,(Finset.mem_Icc.mp (hsub hx)).1,
      fun d => (hS x hx).2 (dvd_mul_of_dvd_right d _)⟩
  have bal := eqn
  rw [hu] at bal
  have supp : S = forest c (seed c a) := recover_support hs bal
  have ok : Balanced c a := by
    unfold Balanced
    rw [←supp]
    exact bal
  obtain ⟨x,hx,tx⟩ := Finset.mem_biUnion.mp (supp ▸ ht : t ∈ forest c (seed c a))
  obtain ⟨xp,xd,xo,xc⟩ := (mem_factors (seed_pos c a).ne').mp hx
  have edge {z y : ℕ} (hz : z ∈ S) (zy : z < y) (h : z ∣ 1+y) : z ∈ children c y :=
    mem_children.mpr ⟨⟨(hs _ hz).1,h,(hs _ hz).2.1,(hs _ hz).2.2⟩,zy⟩
  have qw : q*w ∣ 1+t := (dvd_mul_left (q*w) 2).trans dt
  by_cases inside : t ∈ forest c (core c)
  · have bound : t ≤ fixedBound := Finset.le_sup (f := id) inside
    exact (min_le_left _ _).trans (pq.le.trans (qt.le.trans (bound.trans (le_max_left ..))))
  have wshift := (dvd_mul_left w q).trans qw
  have member : t ∈ (forest c (seed c a) \ forest c (core c)).filter (fun y => w ∣ 1+y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨supp ▸ ht,inside⟩,wshift⟩
  have wspare := (dvd_pow_self w (Finset.card_pos.mpr ⟨t,member⟩).ne').trans (outside_marks hc hw ok)
  have fits := core_fits ok
  have Cpos : 0 < supply c (core c) := Nat.mul_pos hc.pos (Finset.prod_pos
    (fun y hy => (forest_good (core_pos c).ne' hy).1.pos))
  have Opos : 0 < oddDemand c (core c) := Nat.ordCompl_pos 2
    (Nat.mul_pos (core_pos c) (Finset.prod_pos (fun t _ => by omega : ∀ t ∈ forest c (core c), 0 < 1+t))).ne'
  have live := And.intro fits ((Nat.prime_of_mem_primeFactors hw).one_lt.trans_le
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Cpos fits) Opos) wspare))
  have wg := Nat.dvd_gcd wspare wshift
  have mark : 1 < Nat.gcd (spare c) (1+t) :=
    (Nat.prime_of_mem_primeFactors hw).one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) wg)
  have low := score_ge tx mark (edge hq qt ((dvd_mul_right q w).trans qw))
    (edge hp pq ((dvd_mul_right p r).trans dq)) (edge hr rq ((dvd_mul_left r p).trans dq)) ne
  have fixed : ¬x ∣ core c := fun h => inside (Finset.mem_biUnion.mpr
    ⟨x,(mem_factors (core_pos c).ne').mpr ⟨xp,h,xo,xc⟩,tx⟩)
  have root : x ∣ 2^a+1 := (xp.dvd_mul.mp xd).resolve_right fixed
  have nx : ¬x ∣ 2 := fun e => (by omega : x ≠ 2) ((Nat.prime_dvd_prime_iff_eq xp Nat.prime_two).mp e)
  have simple : ¬x^2 ∣ 2^a+1 := by
    intro sq
    have bad : x*x ∣ (2*b)*(∏ y ∈ S, y) := by
      rw [←eqn,hu]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa [pow_two] using sq) _) _
    have db := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.dvd_c_of_sq_dvd_c_mul_prod
      (fun y hy => (hS y hy).1) xp bad
    rcases xp.dvd_mul.mp db with h | h
    · exact nx h
    · rcases xp.dvd_mul.mp h with h | h
      · exact nx (xp.dvd_of_dvd_pow h)
      · exact xc h
  obtain ⟨d,m,dp,om,dm,order,modulus,small,square,avoid⟩ :=
    root_period (by omega) xp xo root simple
  have adm : AdmissibleRoot c d x :=
    ⟨odd_multiple_sieve om (dm ▸ ok),order,modulus,square,m,om,avoid,dm ▸ ha,dm ▸ ok⟩
  have fx := (mem_factors (c:=c) (Nat.succ_ne_zero (2^d))).mpr ⟨xp,small,xo,xc⟩
  let k := d.factorization 2
  let j := ordCompl[2] d
  have kj : 2^k*j = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have oddj : Odd j := by
    have nd : ¬2 ∣ j := Nat.not_dvd_ordCompl Nat.prime_two dp.ne'
    exact Nat.not_even_iff_odd.mp (fun e => nd (even_iff_two_dvd.mp e))
  have bound : forkScore c x ≤ max B₁ B₂ := by
    by_cases ej : j = 1
    · have kd : 2^k = d := by simpa only [ej,mul_one] using kj
      exact (one live k x (kd.symm ▸ fx) (kd.symm ▸ adm)).trans (le_max_left ..)
    · exact (many live k j oddj (by have := oddj.pos; omega) x (kj.symm ▸ fx)
        (kj.symm ▸ adm)).trans (le_max_right ..)
  exact low.trans (bound.trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
