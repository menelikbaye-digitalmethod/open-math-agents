import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3
/-!
The prime divisors of the shorter binary seed and those first appearing
at the full index have different constraints. For the inherited primes,
only multiplicity *beyond their multiplicity in the full seed* counts.
For the new primes, only their output into primes outside the seed counts;
the full prime power under study divides the order of -2 modulo each such
new prime. One of these two products must be at least 2^(a/4).

We prove the inequality by projecting the full unitary-divisor product
onto the primes outside the seed. A single global factor of two accounts
for all internal prime powers. Lifting the exponent bounds the inherited
portion, and the dyadic budget proved in the parent reduction supplies
the lower bound. The two remaining hypotheses ask for uniform bounds
on the indicated high-mass configurations.
-/

open Finset
open scoped Classical
-- Credit: @sarrazola
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private theorem primary_dvd (U : Finset ℕ) {x : ℕ} (nz : x≠0) :
    (∏ q∈U,q^x.factorization q) ∣ x := by
  let K := U ∩ x.primeFactors
  have eq : (∏ q∈U,q^x.factorization q) = ∏ q∈K,q^x.factorization q := by
    symm
    apply prod_subset inter_subset_left
    intro q hq miss
    have fact : x.factorization q=0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun mem => miss (mem_inter.mpr ⟨hq,mem⟩)
    simp [fact]
  rw [eq]
  nth_rw 2 [Nat.prod_primeFactors_pow_factorization nz]
  exact prod_dvd_prod_of_subset _ _ _ inter_subset_right

private theorem dyadic_primary (U : Finset ℕ) {x : ℕ} (nz : x≠0)
    (pr : ∀ q∈U,q.Prime ∧ q≠2) :
    (2^x.factorization 2)*(∏ q∈U,q^x.factorization q) ∣ x := by
  have cop : Nat.Coprime (2^x.factorization 2) (∏ q∈U,q^x.factorization q) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    exact ((Nat.coprime_primes Nat.prime_two (pr r hr).1).mpr (Ne.symm (pr r hr).2)).pow_right _
  exact cop.mul_dvd_of_dvd_of_dvd ((Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr le_rfl) (primary_dvd U nz)

/-- Dyadic mass leaving any set of odd prime divisors must be covered by
primary mass entering it. The entire cut loses a factor of at most two. -/
theorem global_cut {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (sub : U⊆n.primeFactors) (od : ∀q∈U,q≠2) :
    let x := fun b => 1+b^n.factorization b
    let g := fun b => ∏ q∈U,q^(x b).factorization q
    2^(∑q∈U,(x q).factorization 2) ≤ 2*∏ b∈n.primeFactors\U,g b := by
  let d := fun b => b^n.factorization b
  let x := fun b => 1+d b
  let g := fun b => ∏ q∈U,q^(x b).factorization q
  let W := n.primeFactors\U
  have pos (b) : 0 < x b := by dsimp [x]; omega
  have pr (q) (hq:q∈U) := Nat.prime_of_mem_primeFactors (sub hq)
  have eq (q) (hq:q∈U) : (∑ b∈n.primeFactors,(x b).factorization q)=n.factorization q := by
    rw [←Nat.factorization_prod_apply (fun b (_:b∈n.primeFactors) => (pos b).ne')]
    change (∏b∈n.primeFactors, (1+b^n.factorization b)).factorization q=_
    rw [prod_eq_two_mul hn,Nat.factorization_mul (by decide : 2≠0) hn.2.ne']
    simp [Nat.prime_two.factorization,od q hq]
  have cons : (∏b∈n.primeFactors,g b) = ∏q∈U,d q := by
    dsimp only [g,d]
    rw [prod_comm]
    exact prod_congr rfl (fun q hq => by rw [prod_pow_eq_pow_sum,eq q hq])
  have supply : (∏b∈W,g b)*(∏b∈U,g b)=∏q∈U,d q := (prod_sdiff sub).trans cons
  have outside : (∏b∈W,d b) ≤ ∏b∈W,x b := prod_le_prod' (fun b _ => Nat.le_add_left _ _)
  have fill : (∏b∈n.primeFactors,d b)=n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have dp (b) (hb:b∈W) : 0<d b := pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hb).1).pos _
  have inside : (∏q∈U,x q) ≤ 2*∏q∈U,d q := by
    apply Nat.le_of_mul_le_mul_left _ (prod_pos dp)
    calc
      (∏b∈W,d b)*(∏q∈U,x q) ≤ (∏b∈W,x b)*(∏q∈U,x q) := Nat.mul_le_mul_right _ outside
      _ = ∏b∈n.primeFactors,x b := prod_sdiff sub
      _ = 2*n := prod_eq_two_mul hn
      _ = (∏b∈W,d b)*(2*∏q∈U,d q) := by rw [←fill,←prod_sdiff sub]; ring
  have cost (q) (hq:q∈U) : 2^(x q).factorization 2*g q ≤ x q :=
    Nat.le_of_dvd (pos q) (dyadic_primary U (pos q).ne' (fun b hb => ⟨pr b hb,od b hb⟩))
  have use := (prod_le_prod' cost).trans inside
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,←supply,←mul_assoc] at use
  exact Nat.le_of_mul_le_mul_right use (prod_pos (fun b _ =>
    prod_pos (fun q hq => pow_pos (pr q hq).pos _)))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

/-- Only primes in the binary seed can supply primary mass into the set of
all off-seed odd primes. Inherited seed primes are charged only for multiplicities beyond
those in the shorter seed. -/
theorem inherited_input {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let a := padicValNat 2 n
    let U := (n.primeFactors.erase 2).filter (fun q => ¬q∣2^a+1)
    let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
    let x := fun b => 1+b^n.factorization b
    let g := fun b => ∏ q∈U,q^(x b).factorization q
    let G := fun b => b∣2^u+1
    2^(∑ q∈U,(x q).factorization 2) ≤ 2*(2^u+1)*(∏ b∈A.filter G,b^(n.factorization b-(2^u+1).factorization b))*(∏ b∈A.filter (fun b => ¬G b),g b) := by
  let a := padicValNat 2 n
  let U := (n.primeFactors.erase 2).filter (fun q => ¬q∣2^a+1)
  let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
  let W := n.primeFactors\U
  let x := fun b => 1+b^n.factorization b
  let g := fun b => ∏ q∈U,q^(x b).factorization q
  let G := fun b => b∣2^u+1
  let T := A.filter G
  have sub : U⊆n.primeFactors := (filter_subset ..).trans (erase_subset ..)
  have od (q) (hq:q∈U) : q≠2 := (mem_erase.mp (mem_filter.mp hq).1).1
  have tot := global_cut hn U sub od
  change 2^(∑ q∈U,(x q).factorization 2) ≤ 2*∏ b∈W,g b at tot
  have aset : A⊆W := by
    intro b hb
    obtain ⟨mb,sb⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨(mem_erase.mp mb).2, fun h => (mem_filter.mp h).2 sb⟩
  have one : g 2=1 := by
    apply prod_eq_one
    intro q hq
    have off := (mem_filter.mp hq).2
    have no : ¬q∣x 2 := by simpa only [x, fact2_eq, Nat.add_comm, a] using off
    rw [Nat.factorization_eq_zero_of_not_dvd no,pow_zero]
  have red : (∏ b∈A,g b)=∏ b∈W,g b := by
    apply prod_subset aset
    intro b hb miss
    have eq : b=2 := by
      by_contra ne
      have ⟨bn,nu⟩ := mem_sdiff.mp hb
      have bm := mem_erase.mpr ⟨ne,bn⟩
      by_cases h : b∣2^a+1
      · exact miss (mem_filter.mpr ⟨bm,h⟩)
      · exact nu (mem_filter.mpr ⟨bm,h⟩)
    exact eq ▸ one
  have small (b) (hb:b∈T) : g b≤b^n.factorization b := by
    obtain ⟨ba,dv⟩ := mem_filter.mp hb
    obtain ⟨bn,_⟩ := mem_filter.mp ba
    have ⟨ne,m⟩ := mem_erase.mp bn
    have prime := Nat.prime_of_mem_primeFactors m
    have op := prime.odd_of_ne_two ne
    have xp : 0<x b := by dsimp [x]; omega
    have d := dyadic_primary U xp.ne' (fun q hq => ⟨Nat.prime_of_mem_primeFactors (sub hq),od q hq⟩)
    have val : 0<(x b).factorization 2 := Nat.prime_two.factorization_pos_of_dvd xp.ne'
      (Even.two_dvd (by simpa [x,add_comm] using (op.pow (n:=n.factorization b)).add_one))
    have bound := Nat.le_of_dvd xp ((mul_dvd_mul (dvd_pow_self 2 val.ne') (dvd_refl (g b))).trans d)
    change 2*g b ≤ 1+b^n.factorization b at bound
    omega
  have roots : T⊆(2^u+1).primeFactors := by
    intro b hb
    obtain ⟨ba,dv⟩ := mem_filter.mp hb
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp ba).1).2,dv,Nat.succ_ne_zero _⟩
  let v := fun b => n.factorization b
  let m := fun b => (2^u+1).factorization b
  let e := fun b => v b-m b
  have split (b : ℕ) : b^v b = b^(min (v b) (m b))*b^e b := by
    rw [←pow_add]; congr 1; dsimp [e]; omega
  have upper (b) (hb:b∈T) : b^(min (v b) (m b)) ≤ b^m b :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (roots hb)).pos (min_le_right ..)
  have dt := Nat.le_of_dvd (Nat.succ_pos (2^u)) (primary_dvd T (Nat.succ_ne_zero (2^u)))
  have ub : (∏b∈T,g b) ≤ (2^u+1)*(∏b∈T,b^e b) := calc
    _ ≤ ∏b∈T,b^v b := prod_le_prod' small
    _ = (∏b∈T,b^(min (v b) (m b)))*(∏b∈T,b^e b) := by simp only [split,prod_mul_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ ((prod_le_prod' upper).trans dt)
  rw [←red,←prod_filter_mul_prod_filter_not A G g] at tot
  change 2^(∑q∈U,(x q).factorization 2) ≤ 2*(2^u+1)*(∏b∈T,b^e b)*(∏b∈A.filter (fun b => ¬G b),g b)
  have ans := tot.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ub))
  simpa only [mul_assoc] using ans


/-- An inherited prime gains only its valuation in p on passage from the
shorter seed to the full binary seed. -/
private theorem inherited_valuation {a b p : ℕ} (bpr : b.Prime) (b2 : b≠2)
    (podd : Odd p) (pa : p∣a) (old : b∣2^(a/p)+1) :
    (2^a+1).factorization b=(2^(a/p)+1).factorization b + p.factorization b := by
  let inst : Fact b.Prime := ⟨bpr⟩
  have nz : ¬b∣2^(a/p) := fun d =>
    b2 ((Nat.prime_dvd_prime_iff_eq bpr Nat.prime_two).mp (bpr.dvd_of_dvd_pow d))
  have lift := padicValNat.pow_add_pow (bpr.odd_of_ne_two b2) old nz podd
  rw [←pow_mul,one_pow,Nat.div_mul_cancel pa] at lift
  simpa only [Nat.factorization_def _ bpr] using lift

private theorem old_surplus {n a p : ℕ} (podd : Odd p) (pa : p∣a) (T : Finset ℕ)
    (tr : ∀ b∈T,b.Prime ∧ b≠2 ∧ b∣2^(a/p)+1) (pos : 0<p) :
    (∏ b∈T,b^(n.factorization b-(2^(a/p)+1).factorization b)) ≤
      p*∏b∈T,b^(n.factorization b-(2^a+1).factorization b) := by
  have point (b) (hb:b∈T) : b^(n.factorization b-(2^(a/p)+1).factorization b) ≤
      b^p.factorization b*b^(n.factorization b-(2^a+1).factorization b) := by
    have get := inherited_valuation (tr b hb).1 (tr b hb).2.1 podd pa (tr b hb).2.2
    rw [←pow_add]
    exact Nat.pow_le_pow_right (tr b hb).1.pos (by omega)
  have pr := prod_le_prod' point
  rw [prod_mul_distrib] at pr
  exact pr.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd pos (primary_dvd T pos.ne')))

private theorem two_pow_coarse {a : ℕ} (big : 257≤a) : a ≤ 2^(a/24) := by
  have ind (j : ℕ) : 24*(j+8+1) ≤ 2^(j+8) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+8=j+8+1 by omega,pow_succ]
      omega
  have h : 8 ≤ a/24 := by omega
  have e : a/24-8+8=a/24 := Nat.sub_add_cancel h
  have b := ind (a/24-8)
  rw [e] at b
  omega

/-- One quarter of a dyadic exponent must occur in at least one of the two
remaining factors. The factor p absorbs the possible single lift. -/
private theorem dichotomy {a p E R P : ℕ} (ha : 257≤a) (p0 : 7≤p) (pa : p≤a)
    (budget : 3*a ≤ 44+4*E)
    (mass : 2^E ≤ 2*(2^(a/p)+1)*p*R*P) :
    2^(a/4) ≤ R ∨ 2^(a/4) ≤ P := by
  by_contra! small
  have div : a/p ≤ a/7 := Nat.div_le_div_left p0 (by decide)
  have le1 : 2^(a/p)+1 ≤ 2^(a/p+1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n:=a/p); omega
  have c := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 le1)
    (pa.trans (two_pow_coarse ha))) small.1.le) small.2.le
  have e : 2*2^(a/p+1)*2^(a/24)*2^(a/4)*2^(a/4) =
      2^(1+(a/p+1)+a/24+a/4+a/4) := by
    simp only [pow_add,pow_one]
  have m := mass.trans (c.trans e.le)
  have v := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp m
  omega
private theorem order_component {a p d k : ℕ} (prime : p.Prime) (pow : p^k∣a)
    (da : d∣a) (outside : ¬d∣a/p) : p^k∣d := by
  obtain ⟨c,hc⟩ := da
  have miss : ¬p∣c := by
    rintro ⟨l,rfl⟩
    apply outside
    rw [hc,show d*(p*l)=d*l*p by ring,Nat.mul_div_cancel _ prime.pos]
    exact dvd_mul_right _ _
  have cop : Nat.Coprime (p^k) c := (prime.coprime_iff_not_dvd.mpr miss).pow_left _
  exact cop.dvd_of_dvd_mul_right (hc ▸ pow)

theorem outside_subseed_order {b p a k : ℕ} (pb : b.Prime) (pp : p.Prime) (b2 : b≠2)
    (ao : Odd a) (pow : p^k∣a) (pk : 0<k) (seed : b∣2^a+1)
    (off : ¬b∣2^(a/p)+1) :
    letI : Fact b.Prime := ⟨pb⟩
    p^k∣orderOf (-2:ZMod b) ∧ p^k∣b-1 := by
  let inst : Fact b.Prime := ⟨pb⟩
  have pa : p∣a := (dvd_pow_self _ pk.ne').trans pow
  have oddDiv : Odd (a/p) := by
    have e := Nat.div_mul_cancel pa
    obtain ⟨h,_⟩ := Nat.odd_mul.mp (e ▸ ao)
    exact h
  have seed' (m : ℕ) (o : Odd m) : b∣2^m+1 ↔ (-2:ZMod b)^m=1 := by
    rw [←ZMod.natCast_eq_zero_iff]; push_cast; rw [o.neg_pow]; constructor <;>
      intro eq <;> linear_combination -eq
  have d := orderOf_dvd_of_pow_eq_one ((seed' a ao).mp seed)
  have nd : ¬orderOf (-2:ZMod b) ∣ a/p := fun h =>
    off ((seed' _ oddDiv).mpr (orderOf_dvd_iff_pow_eq_one.mp h))
  have q := order_component pp pow d nd
  have neq : (-2:ZMod b)≠0 := by
    intro h; have z : ((2:ℕ):ZMod b)=0 := by push_cast; linear_combination -h
    exact b2 ((Nat.prime_dvd_prime_iff_eq pb Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))
  exact ⟨q,q.trans (ZMod.orderOf_dvd_card_sub_one neq)⟩
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3 (external_budget)

/-- Exponentially large factors are forced in the inherited surplus or in
the contribution of roots with the full p-power in their order. -/
theorem forced_sources {n p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (three : n.factorization 3=1)
    (am : padicValNat 2 n%2=1) (hp : p.Prime) (res : p%3=1)
    (div : p^k∣padicValNat 2 n) (big : 256<p^k) :
    let a := padicValNat 2 n
    let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
    let U := (n.primeFactors.erase 2).filter (fun q => ¬q∣2^a+1)
    let R := ∏ b∈A.filter (fun b => b∣2^(a/p)+1), b^(n.factorization b-(2^a+1).factorization b)
    let P := ∏ b∈A.filter (fun b => ¬b∣2^(a/p)+1 ∧ p^k∣b-1),
      (∏ q∈U, q^(1+b^n.factorization b).factorization q)
    2^(a/4) ≤ R ∨ 2^(a/4) ≤ P := by
  let a := padicValNat 2 n
  let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
  let U := (n.primeFactors.erase 2).filter (fun q => ¬q∣2^a+1)
  let T := A.filter (fun b => b∣2^(a/p)+1)
  let V := A.filter (fun b => ¬b∣2^(a/p)+1)
  let d := fun b => n.factorization b
  let z := fun b => 1+b^d b
  let g := fun b => ∏ q∈U,q^(z b).factorization q
  let E := ∑q∈U,(z q).factorization 2
  let R := ∏b∈T,b^(d b-(2^a+1).factorization b)
  let P := ∏b∈V,g b
  have kp : 0<k := by
    cases k with
    | zero => simp at big
    | succ j => omega
  have pa : p∣a := (dvd_pow_self _ kp.ne').trans div
  have ao : Odd a := Nat.odd_iff.mpr am
  have bound := Nat.le_of_dvd ao.pos div
  have p7 : 7 ≤ p := by
    have p2 := hp.two_le
    by_contra! lo
    interval_cases p <;> contradiction
  have lift := old_surplus (n:=n) (hp.odd_of_ne_two (by omega)) pa T (fun b hb => by
    obtain ⟨ba,dv⟩ := mem_filter.mp hb
    obtain ⟨bo,_⟩ := mem_filter.mp ba
    obtain ⟨ne,bn⟩ := mem_erase.mp bo
    exact ⟨Nat.prime_of_mem_primeFactors bn,ne,dv⟩) hp.pos
  have mass := inherited_input (u:=a/p) hn
  change 2^E ≤ 2*(2^(a/p)+1)*(∏b∈T,b^(d b-(2^(a/p)+1).factorization b))*P at mass
  have bigger := mass.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lift))
  have full : 2^E ≤ 2*(2^(a/p)+1)*p*R*P := by simpa only [mul_assoc, R, d] using bigger
  have budget : 3*a ≤ 44+4*E := external_budget hn hs three am
  have split := dichotomy (by omega) p7 (Nat.le_of_dvd ao.pos pa) budget full
  have vset : A.filter (fun b => ¬b∣2^(a/p)+1 ∧ p^k∣b-1)=V := by
    ext b
    simp only [V,mem_filter]
    constructor
    · rintro ⟨ba,off,_⟩; exact ⟨ba,off⟩
    · rintro ⟨ba,off⟩
      obtain ⟨bm,seed⟩ := mem_filter.mp ba
      obtain ⟨b2,bn⟩ := mem_erase.mp bm
      have res := outside_subseed_order (Nat.prime_of_mem_primeFactors bn) hp b2 ao div kp seed off
      exact ⟨ba,off,res.2⟩
  change 2^(a/4) ≤ R ∨ 2^(a/4) ≤ ∏ b∈ A.filter (fun b => ¬b∣2^(a/p)+1 ∧ p^k∣b-1),g b
  rw [vset]
  exact split

/-- Bound the prime power when inherited seed primes collectively recur
with exponentially large surplus beyond the binary source. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    ∀ q ∈ n.primeFactors, ¬q ∣ 2^padicValNat 2 n+1 → q%24=7 →
    Odd (n.factorization q) → 2^((p^k).sqrt/2+1) ∣ q+1 →
    (∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b) →
    let a := padicValNat 2 n
    let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
    let R := ∏ b∈A.filter (fun b => b∣2^(a/p)+1), b^(n.factorization b-(2^a+1).factorization b)
    2^(a/4) ≤ R → p^k ≤ B

/-- With a small inherited surplus, bound the prime power when new-order
seed primes send a large primary product outside the seed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    ∀ q ∈ n.primeFactors, ¬q ∣ 2^padicValNat 2 n+1 → q%24=7 →
    Odd (n.factorization q) → 2^((p^k).sqrt/2+1) ∣ q+1 →
    (∃ b ∈ n.primeFactors, b≠2 ∧ b≠q ∧ q ∣ 1+b^n.factorization b) →
    let a := padicValNat 2 n
    let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
    let R := ∏ b∈A.filter (fun b => b∣2^(a/p)+1), b^(n.factorization b-(2^a+1).factorization b)
    let U := (n.primeFactors.erase 2).filter (fun r => ¬r∣2^a+1)
    let P := ∏ b∈A.filter (fun b => ¬b∣2^(a/p)+1 ∧ p^k∣b-1),
      (∏ r∈U,r^(1+b^n.factorization b).factorization r)
    R < 2^(a/4) → 2^(a/4) ≤ P → p^k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C,?_⟩
  intro n hn S hs card bad three am p k hp res div big q qn off qr qo exp src
  have small := hB n hn S hs card bad three am p k hp res div big q qn off qr qo exp src
  have large := hC n hn S hs card bad three am p k hp res div big q qn off qr qo exp src
  let a := padicValNat 2 n
  let A := (n.primeFactors.erase 2).filter (fun b => b∣2^a+1)
  let R := ∏ b∈A.filter (fun b => b∣2^(a/p)+1), b^(n.factorization b-(2^a+1).factorization b)
  by_cases old : 2^(a/4) ≤ R
  · exact (small old).trans (Nat.le_max_left ..)
  · have needed := (forced_sources hn hs three am hp res div big).resolve_left old
    exact (large (Nat.lt_of_not_ge old) needed).trans (Nat.le_max_right ..)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H2_R1
