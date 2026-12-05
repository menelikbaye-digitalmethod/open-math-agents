import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# The compulsory Fermat factor and a marked primitive tree

At signed period `2^k*j` with odd `j>1`, the primitive prime `x` cannot divide
`F = 2^(2^k)+1`. Balance makes its entire tree disjoint from the forest of `F*core c`:
an intersection would demand two copies of a simple prime.

When `k=0`, `F=3`; otherwise some prime divisor of `F` is two modulo three.
It either spends a core prime directly, spends three through its successor, or
places the unique simple three outside the primitive tree. In the last case every
node of the primitive tree is one modulo three (`H1`). In the first two cases
the expenditure and a marked node's prime must fit together in `spare c` (`H2`).
In particular, if three is already in the core or its fixed forest and the reserve
is prime, the entire score is zero. This applies to `c=9`, whose reserve is three.

The other configurations still require a uniform bound on the smaller child of a fork.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1 (mem_tree tree_closed)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1 (dvd_c_of_sq_dvd_c_mul_prod)

theorem factor_mem :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  ∀ {c n x : ℕ} (_ : n ≠ 0),
    x ∈ factors c n ↔ x.Prime ∧ x ∣ n ∧ 2 < x ∧ ¬x ∣ c := by
  intro factors c n x hn
  simp only [factors, Finset.mem_filter, Nat.mem_primeFactors]
  tauto

theorem child_mem :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  ∀ {c n x : ℕ},
    x ∈ children c n ↔ (x.Prime ∧ x ∣ 1+n ∧ 2 < x ∧ ¬x ∣ c) ∧ x<n := by
  intro factors children c n x
  exact Finset.mem_filter.trans (and_congr_left fun _ => factor_mem (by omega))

theorem tree_induct :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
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
    · exact ih y (child_mem.mp hy).2 (step x hx y hy) t ht

theorem forest_prime :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  ∀ {c n t : ℕ} (_ : n ≠ 0) (_ : t ∈ forest c n),
    t.Prime ∧ 2<t ∧ ¬t ∣ c := by
  intro factors children tree forest c n t hn ht
  obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨px,_,ox,nc⟩ := (factor_mem hn).mp hx
  apply tree_induct (P := fun y => y.Prime ∧ 2<y ∧ ¬y∣c) _ x ⟨px,ox,nc⟩ t ht
  intro _ _ y hy
  obtain ⟨⟨py,_,oy,cy⟩,_⟩ := child_mem.mp hy
  exact ⟨py,oy,cy⟩

theorem forest_increases :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  ∀ {c u n : ℕ} (_ : n ≠ 0) (_ : u ∣ n),
    forest c u ⊆ forest c n := by
  intro factors children tree forest c u n hn h t ht
  obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨px,d,ox,cx⟩ := (factor_mem (fun e => hn (zero_dvd_iff.mp (e ▸ h)))).mp hx
  exact Finset.mem_biUnion.mpr ⟨x,(factor_mem hn).mpr ⟨px,d.trans h,ox,cx⟩,ht⟩

theorem tree_source :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  ∀ {c x t : ℕ} (_ : t ∈ tree c x),
    t=x ∨ ∃ y ∈ tree c x, t ∈ children c y := by
  intro factors children tree c x t ht
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases mem_tree.mp ht with rfl | ⟨z,hz,ht⟩
    · exact .inl rfl
    · rcases ih z (child_mem.mp hz).2 ht with rfl | ⟨y,hy,ty⟩
      · exact .inr ⟨x,mem_tree.mpr (.inl rfl),hz⟩
      · exact .inr ⟨y,mem_tree.mpr (.inr ⟨z,hz,hy⟩),ty⟩

theorem forest_charge :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  ∀ {c n t : ℕ} (_ : n ≠ 0) (_ : t ∈ forest c n),
    t ∣ n * ∏ y ∈ forest c n, (1+y) := by
  intro factors children tree forest c n t hn ht
  obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
  rcases tree_source ht with rfl | ⟨y,hy,ty⟩
  · exact dvd_mul_of_dvd_left ((factor_mem hn).mp hx).2.1 _
  · have mem : y ∈ forest c n := Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
    exact dvd_mul_of_dvd_right (((child_mem.mp ty).1.2.1).trans
      (Finset.dvd_prod_of_mem (fun z => 1+z) mem)) _

theorem core_positive :
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  ∀ (c : ℕ),
    0 < core c := by
  intro core c
  exact Finset.prod_pos (fun _ _ => by omega)

theorem seed_positive :
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  ∀ (c a : ℕ),
    0 < seed c a := by
  intro core seed c a
  exact Nat.mul_pos (Nat.succ_pos _) (core_positive _)

theorem reserve_dvd_core :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  ∀ {c n : ℕ} (_ : n ≠ 0) (_ : oddDemand c n ∣ supply c n),
    supply c n / oddDemand c n ∣ c := by
  intro factors children tree forest oddDemand supply c n hn fit
  let T := forest c n
  let D := n * ∏ y ∈ T, (1+y)
  let P := ∏ y ∈ T, y
  have pos : 0 < P := Finset.prod_pos fun y hy => (forest_prime hn hy).1.pos
  have individually (y : ℕ) (hy : y∈T) : y ∣ oddDemand c n := by
    obtain ⟨py,oy,_⟩ := forest_prime hn hy
    have cop : y.Coprime 2 := (Nat.coprime_primes py Nat.prime_two).mpr (by omega)
    apply (cop.pow_right (D.factorization 2)).dvd_of_dvd_mul_left
    change y ∣ 2^D.factorization 2 * ordCompl[2] D
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact forest_charge hn hy
  have all : P ∣ oddDemand c n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro u hu v hv hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (forest_prime hn hu).1 (forest_prime hn hv).1).mpr hne)
    · exact individually
  obtain ⟨g,hg⟩ := all
  refine ⟨g,?_⟩
  apply Nat.eq_of_mul_eq_mul_right pos
  have eq := Nat.div_mul_cancel fit
  rw [hg] at eq
  change _ = c*P at eq
  calc c*P = _ := eq.symm
       _ = _ := by rw [hg]; ring

theorem no_double_charge :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  ∀ {c a n p : ℕ} (_ : Balanced c a) (_ : p.Prime) (_ : 2<p) (_ : ¬p∣c) (_ : p*p ∣ n)
    (_ : n ∣ seed c a * ∏ y ∈ forest c (seed c a), (1+y)),
    False := by
  intro factors children tree forest core seed Balanced c a n p h pp po npc dv total
  have square := (dv.trans total)
  change seed c a * _ = _ at h
  rw [h] at square
  have ct := dvd_c_of_sq_dvd_c_mul_prod (fun y hy => (forest_prime (seed_positive _ _).ne' hy).1) pp square
  have no2 : ¬p∣2 := fun hp => (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hp)
  rcases pp.dvd_mul.mp ct with d | d
  · exact no2 d
  · rcases pp.dvd_mul.mp d with d | d
    · exact no2 (pp.dvd_of_dvd_pow d)
    · exact npc d

/-- A root paid by the quotient cannot share any descendant with the forest of the divisor. -/
theorem fresh_tree :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  ∀ {c a n x : ℕ} (_ : Balanced c a) (_ : x.Prime) (_ : 2<x) (_ : ¬x∣c) (_ : n*x ∣ seed c a),
    ∀ t ∈ tree c x, t ∈ forest c (seed c a) ∧ t ∉ forest c n := by
  intro factors children tree forest core seed Balanced c a n x h hx ox nc part
  let T := forest c n
  let S := forest c (seed c a)
  have ndiv := (dvd_mul_right n x).trans part
  have n0 : n ≠ 0 := fun e => (seed_positive _ _).ne' (zero_dvd_iff.mp (e ▸ ndiv))
  have sub : T ⊆ S := forest_increases (seed_positive _ _).ne' ndiv
  have divx := (dvd_mul_left x n).trans part
  have root : x∈S := Finset.mem_biUnion.mpr ⟨x,(factor_mem (seed_positive _ _).ne').mpr
    ⟨hx,divx,ox,nc⟩,mem_tree.mpr (.inl rfl)⟩
  have prodDiv : (∏ y ∈ T, (1+y)) ∣ ∏ y ∈ S, (1+y) :=
    Finset.prod_dvd_prod_of_subset _ _ _ sub
  apply tree_induct (P := fun t => t ∈ S ∧ t ∉ T) _ x
  · refine ⟨root,fun xt => ?_⟩
    have both := Nat.mul_dvd_mul (forest_charge n0 xt) (dvd_refl x)
    apply no_double_charge h hx ox nc both
    calc (n * ∏ y ∈ T, (1+y)) * x = (n*x) * ∏ y ∈ T, (1+y) := by ring
         _ ∣ _ := Nat.mul_dvd_mul part prodDiv
  · intro s hs y hy
    obtain ⟨r,hr,sr⟩ := Finset.mem_biUnion.mp hs.1
    refine ⟨Finset.mem_biUnion.mpr ⟨r,hr,tree_closed sr hy⟩,fun yt => ?_⟩
    obtain ⟨⟨py,yd,oy,cy⟩,_⟩ := child_mem.mp hy
    have both := Nat.mul_dvd_mul (forest_charge n0 yt) yd
    apply no_double_charge h py oy cy both
    have div : (∏ z ∈ T, (1+z)) * (1+s) ∣ ∏ z ∈ S, (1+z) := by
      rw [← Finset.prod_sdiff (f := fun z => 1+z) sub, mul_comm]
      exact Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun z => 1+z) (Finset.mem_sdiff.mpr hs)) _
    rw [mul_assoc]
    exact Nat.mul_dvd_mul ndiv div

theorem core_charge :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  ∀ {c a z : ℕ} (_ : Balanced c a) (_ : oddDemand c (core c) ∣ supply c (core c))
    (_ : ∀ p, p.Prime → p∣z → p∣c) (_ : z.Coprime 2)
    (_ : z ∣ (2^a+1) * ∏ t ∈ forest c (seed c a) \ forest c (core c), (1+t)),
    z ∣ spare c := by
  intro factors children tree forest core seed Balanced oddDemand supply spare c a z h fit cz oz dz
  let T := forest c (core c)
  let S := forest c (seed c a)
  let D := core c * ∏ t ∈ T, (1+t)
  let O := oddDemand c (core c)
  have sub : T ⊆ S := forest_increases (seed_positive _ _).ne' (dvd_mul_left _ _)
  have op : 0<O := Nat.ordCompl_pos 2 (Nat.mul_pos (core_positive c)
    (Finset.prod_pos (fun y _ => by omega : ∀ y∈T, 0<1+y))).ne'
  have eq : O*spare c = c*∏ y ∈ T, y := by rw [mul_comm]; exact Nat.div_mul_cancel fit
  have total : O*z ∣ O * (2^(a+1) * (spare c * ∏ y ∈ S\T, y)) := by
    calc O*z ∣ D * ((2^a+1) * ∏ y ∈ S\T, (1+y)) := Nat.mul_dvd_mul (Nat.ordCompl_dvd D 2) dz
         _ = seed c a * ∏ y ∈ S, (1+y) := by
           rw [← Finset.prod_sdiff (f:=fun y=>1+y) sub]; dsimp [D,seed]; ring
         _ = 2*(2^a*c)*(∏ y ∈ S, y) := h
         _ = _ := by
           rw [← Finset.prod_sdiff (f:=fun y : ℕ => y) sub, pow_succ]
           linear_combination (2 * 2 ^ a * ∏ y ∈ S \ T, y) * -eq
  have cp : z.Coprime (∏ y ∈ S\T, y) := Nat.coprime_prod_right_iff.mpr (by
    intro y hy
    obtain ⟨py,_,cy⟩ := forest_prime (seed_positive _ _).ne' (Finset.mem_sdiff.mp hy).1
    exact (py.coprime_iff_not_dvd.mpr (fun e => cy (cz _ py e))).symm)
  exact cp.dvd_of_dvd_mul_right ((oz.pow_right (a+1)).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left op).mp total))

theorem binary_lift (u : ℕ) {j : ℕ} (hj : Odd j) :
    2^u+1 ∣ (2^(u*j)+1 : ℕ) := by
  simpa only [one_pow,←pow_mul] using hj.nat_add_dvd_pow_add_pow (2^u) 1

theorem primitive_avoids {x b j : ℕ} (hb : 0<b) (hj : 1<j)
    (period : orderOf (2 : ZMod x) = 2*(b*j)) : ¬x ∣ 2^b+1 := by
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ x).mpr d
  push_cast at z
  have minus : (2 : ZMod x)^b = -1 := eq_neg_of_add_eq_zero_left z
  have sq : (2 : ZMod x)^(2*b) = 1 := by rw [mul_comm, pow_mul, minus]; norm_num
  have divides := orderOf_dvd_of_pow_eq_one sq
  rw [period] at divides
  have le := Nat.le_of_dvd (by omega : 0<2*b) divides
  nlinarith [Nat.mul_lt_mul_of_pos_left hj hb]

theorem prime_residue_two {n : ℕ} (hn : n%3=2) : ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  have prodOne (L : List ℕ) (h : ∀ p∈L, p%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons p L ih =>
      rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]
  by_contra! no
  have one := prodOne n.primeFactorsList (by
    intro p hp
    have dv := Nat.dvd_of_mem_primeFactorsList hp
    have np := no p (Nat.prime_of_mem_primeFactorsList hp) dv
    have nz : ¬3∣p := fun e => (show ¬3∣n by omega) (e.trans dv)
    omega)
  rw [Nat.prod_primeFactorsList (by omega)] at one
  omega

theorem fermat_witness (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ 2<r ∧ r∣2^(2^k)+1 ∧ (r=3 ∨ r%3=2) := by
  cases k with
  | zero => exact ⟨3, Nat.prime_three, by decide, by decide, Or.inl rfl⟩
  | succ k =>
    have mod4 (i : ℕ) : 4^i%3=1 := by
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih]
    have eq : (2:ℕ)^(2^(k+1)) = 4^(2^k) := by rw [pow_succ (2:ℕ) k, mul_comm (2^k), pow_mul]; rfl
    obtain ⟨p,pp,d,rem⟩ := prime_residue_two (n:=2^(2^(k+1))+1) (by rw [eq]; have := mod4 (2^k); omega)
    have h2 : ¬2∣2^(2^(k+1))+1 := by
      have hd := dvd_pow_self 2 (pow_ne_zero (k+1) (by decide : 2≠0))
      omega
    exact ⟨p,pp,by have := pp.two_le; by_contra! low; exact h2 (by rwa [show p=2 by omega] at d),d,.inr rem⟩

theorem marked_split :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
      ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ {c k j x t w : ℕ} (_ : Odd c) (_ : oddDemand c (core c) ∣ supply c (core c)) (_ : Odd j)
    (_ : 1<j) (_ : x ∈ factors c (2^(2^k*j)+1)) (_ : AdmissibleRoot c (2^k*j) x)
    (_ : t ∈ tree c x) (_ : w∣spare c) (_ : w∣1+t),
    (¬3∣c ∧ 3∉forest c (core c) ∧ ∀ s∈tree c x, s%3=1) ∨
      ∃ v : ℕ, v.Prime ∧ v∣c ∧ (v=3 ∨ (v%3=2 ∧ v∣2^(2^k)+1)) ∧ v*w∣spare c := by
  intro factors children tree forest core seed Balanced oddDemand supply spare Passes AdmissibleRoot c k j x t w hc fit oj j1 hx adm ht ws wt
  let b := 2^k
  let F := 2^b+1
  obtain ⟨px,xd,ox,cx⟩ := (factor_mem (Nat.succ_ne_zero _)).mp hx
  obtain ⟨_,order,_,_,m,om,_,_,bal⟩ := adm
  let a := (b*j)*m
  let T := forest c (core c)
  let S := forest c (seed c a)
  let L := forest c (F*core c)
  let U := S\T
  have larger := binary_lift (b*j) om
  have fd : F∣2^a+1 := (binary_lift b oj).trans larger
  have cop : x.Coprime F := px.coprime_iff_not_dvd.mpr
    (primitive_avoids (by positivity : 0<b) j1 order)
  have split : (F*core c)*x ∣ seed c a := by
    calc _ = (F*x)*core c := by ring
         _ ∣ _ := Nat.mul_dvd_mul_right (cop.symm.mul_dvd_of_dvd_of_dvd fd (xd.trans larger)) _
  have separated (s : ℕ) (hs : s ∈ tree c x) : s∈S ∧ s∉L :=
    fresh_tree bal px ox cx split s hs
  have fresh {y : ℕ} (py : y.Prime) (oy : 2<y) (cy : ¬y∣c) (dy : y∣2^a+1) :
      ∀ z∈tree c y, z∈S ∧ z∉T := by
    apply fresh_tree bal py oy cy
    rw [mul_comm (core c) y]
    exact Nat.mul_dvd_mul_right dy _
  have tu : t∈U := Finset.mem_sdiff.mpr (fresh px ox cx (xd.trans larger) t ht)
  have wc := ws.trans (reserve_dvd_core (core_positive c).ne' fit)
  have pair {v : ℕ} (vc : v∣c) (hd : v*w ∣ (2^a+1) * ∏ z∈U, (1+z)) : v*w ∣ spare c :=
    core_charge bal fit (fun p pp dv => (pp.dvd_mul.mp dv).elim (fun d => d.trans vc) (fun d => d.trans wc))
      (Nat.coprime_two_right.mpr ((hc.of_dvd_nat vc).mul (hc.of_dvd_nat wc))) hd
  have clean (c3 : ¬3∣c) (inL : 3∈L) (outT : 3∉T) :
      ¬3∣c ∧ 3∉T ∧ ∀ s∈tree c x, s%3=1 := by
    refine ⟨c3,outT,?_⟩
    intro s hs
    obtain ⟨sin,sout⟩ := separated s hs
    obtain ⟨ps,os,_⟩ := forest_prime (seed_positive c a).ne' sin
    have ne : s≠3 := fun eq => sout (eq ▸ inL)
    have n3 : ¬3∣s := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ps).mp d).symm
    have ns : ¬3∣1+s := by
      intro d
      have child : 3∈children c s := child_mem.mpr ⟨⟨Nat.prime_three,d,by decide,c3⟩,by omega⟩
      exact (separated 3 (tree_closed hs child)).2 inL
    omega
  obtain ⟨r,pr,ro,rf,res⟩ := fermat_witness k
  by_cases rc : r∣c
  · exact .inr ⟨r,pr,rc,res.imp_right (fun e => ⟨e,rf⟩),pair rc (Nat.mul_dvd_mul
      (rf.trans fd) (wt.trans (Finset.dvd_prod_of_mem (fun y => 1+y) tu)))⟩
  have rL : r∈factors c (F*core c) := (factor_mem (Nat.mul_pos (Nat.succ_pos _) (core_positive _)).ne').mpr
    ⟨pr,dvd_mul_of_dvd_left rf _,ro,rc⟩
  have subtree (s : ℕ) (hs : s∈tree c r) : s∈L ∧ s∈U :=
    ⟨Finset.mem_biUnion.mpr ⟨r,rL,hs⟩,Finset.mem_sdiff.mpr (fresh pr ro rc (rf.trans fd) s hs)⟩
  have root := subtree r (mem_tree.mpr (.inl rfl))
  rcases res with rfl | rmod
  · exact .inl (clean rc root.1 (Finset.mem_sdiff.mp root.2).2)
  have shift : 3∣1+r := by omega
  by_cases c3 : 3∣c
  · have ne : t≠r := fun eq => (separated t ht).2 (eq ▸ root.1)
    have two : 3*w ∣ ∏ z∈U, (1+z) := by
      rw [← Finset.mul_prod_erase U _ root.2]
      exact Nat.mul_dvd_mul shift (wt.trans (Finset.dvd_prod_of_mem (fun y=>1+y) (Finset.mem_erase.mpr ⟨ne,tu⟩)))
    exact .inr ⟨3,Nat.prime_three,c3,.inl rfl,pair c3 (dvd_mul_of_dvd_right two _)⟩
  · have child : 3∈children c r := child_mem.mpr ⟨⟨Nat.prime_three,shift,by decide,c3⟩,by omega⟩
    have slot := subtree 3 (mem_tree.mpr (.inr ⟨3,child,mem_tree.mpr (.inl rfl)⟩))
    exact .inl (clean c3 slot.1 (Finset.mem_sdiff.mp slot.2).2)

/-- Prime reserve and an already present three preclude even one marked node. -/
theorem no_marks_of_prime_reserve :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
      ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ {c k j x : ℕ} (_ : Odd c) (_ : oddDemand c (core c) ∣ supply c (core c)) (_ : (spare c).Prime)
    (_ : 3∣c ∨ 3∈forest c (core c)) (_ : Odd j) (_ : 1<j) (_ : x∈factors c (2^(2^k*j)+1))
    (_ : AdmissibleRoot c (2^k*j) x),
    forkScore c x = 0 := by
  intro factors children tree forest core seed Balanced oddDemand supply spare Passes runnerUp forkScore AdmissibleRoot c k j x hc fit sp three oj j1 hx adm
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro t ht
  obtain ⟨tx,mark⟩ := Finset.mem_filter.mp ht
  obtain ⟨w,pw,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt mark)
  rcases marked_split hc fit oj j1 hx adm tx (d.trans (Nat.gcd_dvd_left ..))
      (d.trans (Nat.gcd_dvd_right ..)) with ⟨c3,t3,_⟩ | ⟨v,pv,_,_,cost⟩
  · exact (three.elim c3 t3).elim
  · have eqw := (Nat.prime_dvd_prime_iff_eq pw sp).mp ((dvd_mul_left w v).trans cost)
    have le := Nat.le_of_dvd sp.pos cost
    nlinarith [pv.two_le, pw.two_le, Nat.mul_le_mul_right w pv.two_le]

theorem nine_reserve :
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  oddDemand 9 (core 9) ∣ supply 9 (core 9) ∧ spare 9 = 3 := by
  intro factors children tree forest core oddDemand supply spare
  decide +kernel

/-- Three first occurs outside the fixed core forest; the scored primitive tree has only
    primes congruent to one modulo three. -/
def H1 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
      ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ c : ℕ, Odd c → 1<c → (∀ s∈c.primeFactors, 2≤c.factorization s) →
    oddDemand c (core c) ∣ supply c (core c) → 1<spare c →
    ∃ B : ℕ, ∀ k j : ℕ, Odd j → 1<j → ∀ x∈factors c (2^(2^k*j)+1),
      AdmissibleRoot c (2^k*j) x → ¬3∣c → 3∉forest c (core c) →
      (∀ s∈tree c x, s%3=1) → forkScore c x ≤ B

/-- A core prime `v` has already been spent by the Fermat factor or one of its successors.
    The prime `w` marking the scored node must fit after this expenditure, even when `w=v`. -/
def H2 : Prop :=
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let seed (c a : ℕ) := (2^a+1)*core c
  let Balanced (c a : ℕ) : Prop :=
    let S := forest c (seed c a)
    seed c a * (∏ y ∈ S, (1+y)) = 2*(2^a*c)*(∏ y ∈ S, y)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  let Passes (c d : ℕ) : Prop := oddDemand c (seed c d) ∣ supply c (seed c d)
  let runnerUp (P : Finset ℕ) := P.sup fun p => (P.erase p).sup (min p)
  let AdmissibleRoot (c d x : ℕ) : Prop :=
    Passes c d ∧ orderOf (2 : ZMod x) = 2*d ∧ 2*d ∣ x-1 ∧ ¬x^2 ∣ 2^d+1 ∧
      ∃ m : ℕ, Odd m ∧ ¬x ∣ m ∧ 5 ≤ d*m ∧ Balanced c (d*m)
  ∀ c : ℕ, Odd c → 1<c → (∀ s∈c.primeFactors, 2≤c.factorization s) →
    oddDemand c (core c) ∣ supply c (core c) → 1<spare c →
    ∃ B : ℕ, ∀ k j : ℕ, Odd j → 1<j → ∀ x∈factors c (2^(2^k*j)+1),
      AdmissibleRoot c (2^k*j) x → ∀ t∈tree c x, ∀ v w : ℕ, v.Prime → w.Prime →
        v∣c → (v=3 ∨ (v%3=2 ∧ v∣2^(2^k)+1)) → v*w∣spare c → w∣1+t →
        (children c t).sup (fun q => runnerUp (children c q)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  let factors (c n : ℕ) : Finset ℕ := n.primeFactors.filter fun x => 2 < x ∧ ¬x ∣ c
  let children (c p : ℕ) := (factors c (1+p)).filter (· < p)
  let tree (c p : ℕ) : Finset ℕ := Nat.strongRecOn (motive := fun _ => Finset ℕ) p fun r rec =>
    insert r ((children c r).attach.biUnion fun y => rec y.val (Finset.mem_filter.mp y.property).2)
  let forest (c n : ℕ) := (factors c n).biUnion (tree c)
  let core (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let oddDemand (c n : ℕ) : ℕ := ordCompl[2] (n * ∏ t ∈ forest c n, (1+t))
  let supply (c n : ℕ) := c * ∏ y ∈ forest c n, y
  let spare (c : ℕ) := supply c (core c) / oddDemand c (core c)
  let runnerUp (P : Finset ℕ) := P.sup fun p => (P.erase p).sup (min p)
  let forkScore (c x : ℕ) : ℕ :=
    ((tree c x).filter fun t => 1 < Nat.gcd (spare c) (1+t)).sup fun t =>
      (children c t).sup fun q => runnerUp (children c q)
  intro h₁ h₂ c hc c1 powerful fit live
  obtain ⟨L,hl⟩ := h₁ c hc c1 powerful fit live
  obtain ⟨R,hr⟩ := h₂ c hc c1 powerful fit live
  refine ⟨max L R,?_⟩
  intro k j oj j1 x hx adm
  change forkScore c x ≤ _
  apply Finset.sup_le
  intro t ht
  obtain ⟨tx,mark⟩ := Finset.mem_filter.mp ht
  obtain ⟨w,pw,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt mark)
  have wt := d.trans (Nat.gcd_dvd_right ..)
  rcases marked_split hc fit oj j1 hx adm tx (d.trans (Nat.gcd_dvd_left ..)) wt with
    ⟨c3,no3,all1⟩ | ⟨v,pv,vc,source,cost⟩
  · have local_le := Finset.le_sup (s := (tree c x).filter fun s => 1 < (spare c).gcd (1+s))
      (f := fun s => (children c s).sup fun q => runnerUp (children c q)) ht
    exact local_le.trans ((hl k j oj j1 x hx adm c3 no3 all1).trans (le_max_left L R))
  · exact (hr k j oj j1 x hx adm t tx v w pv pw vc source cost wt).trans (le_max_right L R)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
