import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The largest prime-power divisor of an odd binary exponent

Write `a` for the exponent of two in a unitary perfect number. For a largest
prime power `d = l^(k+1)` dividing `a`, consider the integer
`C = (2^d+1)/(2^(l^k)+1)`. If each prime two modulo three occurs in `C` to even
valuation, then `C` is a norm `x²+xy+y²` and `l` is not two modulo three.
Otherwise a prime `r` has binary order `2d`. In particular, `r>d`, so `r`
cannot divide `a`. Lifting the exponent preserves its odd valuation in
`2^a+1`. Odd valuation of `r` in the perfect number then uses part of the
three-adic budget; even valuation requires a second, nonbinary source.

The three hypotheses ask for uniform bounds only in these cases. They remain
open. Once `d` is bounded by `B`, the entire exponent divides `B!`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2 (two_pow_add_one_dvd_two_mul)

private theorem reduce_form (a b c x y : ℤ) (ha : 0 < a) (disc : 4*a*c - b^2 = 3)
    (prim : IsCoprime x y) : ∃ u v : ℤ, IsCoprime u v ∧
      a*x^2+b*x*y+c*y^2 = u^2+u*v+v^2 := by
  let k := (b+a)/(2*a)
  let s := b-2*a*k
  let t := a*k^2-b*k+c
  let z := x+k*y
  have eq : a*x^2+b*x*y+c*y^2 = a*z^2+s*z*y+t*y^2 := by dsimp [s,t,z]; ring
  have ds : 4*a*t-s^2=3 := by dsimp [s,t]; linear_combination disc
  have bound : -a ≤ s ∧ s ≤ a := by
    have rem := Int.emod_add_mul_ediv (b+a) (2*a)
    have lo := Int.emod_nonneg (b+a) (by omega : 2*a ≠ 0)
    have hi := Int.emod_lt_of_pos (b+a) (by omega : 0 < 2*a)
    dsimp [s,k]
    omega
  have tp : 0 < t := by
    by_contra! ht
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le ht, sq_nonneg s]
  have pz : IsCoprime z y := by
    obtain ⟨l,h,e⟩ := prim
    refine ⟨l,h-l*k,?_⟩
    dsimp [z]
    linear_combination e
  by_cases lt : t < a
  · obtain ⟨u,v,p,rep⟩ := reduce_form t s a y z tp (by linear_combination ds) pz.symm
    exact ⟨u,v,p,by rw [eq,←rep]; ring⟩
  · have small : a=1 := by
      by_contra! ne
      have big : 2 ≤ a := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ a+s) (by omega : 0 ≤ a-s),
        mul_nonneg ha.le (show 0 ≤ t-a by omega), sq_nonneg (a-2)]
    have cases : s = -1 ∨ s = 0 ∨ s = 1 := by omega
    rw [small] at ds eq
    rcases cases with hs | hs | hs
    · rw [hs] at ds eq
      norm_num at ds
      have ht : t=1 := by omega
      exact ⟨-z,y,pz.neg_left,by rw [small,eq,ht]; ring⟩
    · rw [hs] at ds
      norm_num at ds
      omega
    · rw [hs] at ds eq
      norm_num at ds
      have ht : t=1 := by omega
      exact ⟨z,y,pz,by rw [small,eq,ht]; ring⟩
termination_by a.natAbs
decreasing_by exact Int.natAbs_lt_natAbs_of_nonneg_of_lt tp.le lt

/-- A cube-root congruence yields a primitive *equality* of size `m`,
including when `m` has repeated prime factors. -/
theorem primitive_of_root {m a : ℕ} (hm : 0 < m) (root : m ∣ a^2+a+1) :
    ∃ u v : ℤ, IsCoprime u v ∧ (m : ℤ)=u^2+u*v+v^2 := by
  obtain ⟨c,e⟩ := root
  have ez : (a : ℤ)^2+a+1 = (m : ℤ)*c := by exact_mod_cast e
  obtain ⟨u,v,p,rep⟩ := reduce_form (m : ℤ) (2*a+1) c 1 0 (by exact_mod_cast hm)
    (by linear_combination -4*ez) ⟨1,0,by norm_num⟩
  exact ⟨u,v,p,by simpa using rep⟩

private theorem prime_representation {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ x y : ℤ, (p : ℤ) = x^2+x*y+y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; have := hp.two_le; omega
  obtain ⟨g,order⟩ := exists_prime_orderOf_dvd_card 3 dvd
  have full : (g : ZMod p)^3 = 1 := by
    rw [←order,←Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  have neq : (g : ZMod p) ≠ 1 := by
    intro eq
    have one : g = 1 := Units.ext eq
    simp [one] at order
  have root : (g : ZMod p)^2+g+1=0 := by
    apply (mul_eq_zero.mp (show ((g : ZMod p)-1)*((g : ZMod p)^2+g+1)=0 by linear_combination full)).resolve_left
    exact sub_ne_zero.mpr neq
  have divides : p ∣ (g : ZMod p).val^2+(g : ZMod p).val+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using root
  obtain ⟨x,y,_,eq⟩ := primitive_of_root hp.pos divides
  exact ⟨x,y,eq⟩

private theorem norm_mul {m n : ℕ} (hm : ∃ x y : ℤ, (m : ℤ)=x^2+x*y+y^2)
    (hn : ∃ x y : ℤ, (n : ℤ)=x^2+x*y+y^2) : ∃ x y : ℤ, (↑(m*n) : ℤ)=x^2+x*y+y^2 := by
  obtain ⟨x,y,mEq⟩ := hm
  obtain ⟨u,v,nEq⟩ := hn
  refine ⟨x*u-y*v,x*v+y*u+y*v,?_⟩
  rw [Nat.cast_mul,mEq,nEq]
  ring

private theorem norm_pow {m : ℕ} (hm : ∃ x y : ℤ, (m : ℤ)=x^2+x*y+y^2) (k : ℕ) :
    ∃ x y : ℤ, (↑(m^k) : ℤ)=x^2+x*y+y^2 := by
  induction k with
  | zero => exact ⟨1,0,by norm_num⟩
  | succ k ih => rw [pow_succ]; exact norm_mul ih hm

theorem norm_of_even_valuations {m : ℕ} (hm : m ≠ 0)
    (good : ∀ p ∈ m.primeFactors, p%3=2 → Even (m.factorization p)) :
    ∃ x y : ℤ, (m : ℤ)=x^2+x*y+y^2 := by
  have factor (p : ℕ) (mem : p ∈ m.primeFactors) :
      ∃ x y : ℤ, (↑(p^m.factorization p) : ℤ)=x^2+x*y+y^2 := by
    have hp := Nat.prime_of_mem_primeFactors mem
    by_cases bad : p%3=2
    · obtain ⟨k,hk⟩ := good p mem bad
      refine ⟨(p : ℤ)^k,0,?_⟩
      simp [hk,pow_add,pow_two]
    apply norm_pow
    by_cases equal : p=3
    · exact ⟨1,1,by rw [equal]; norm_num⟩
    have nd : ¬3 ∣ p := fun h => equal ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    exact prime_representation hp (by omega)
  have build (S : Finset ℕ) :
      S ⊆ m.primeFactors → ∃ x y : ℤ, (↑(∏ p ∈ S, p^m.factorization p) : ℤ)=x^2+x*y+y^2 := by
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1,0,by simp⟩
    | insert p S notmem ih =>
      intro sub
      rw [Finset.prod_insert notmem]
      exact norm_mul (factor p (sub (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans sub))
  simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hm] using
    build m.primeFactors (Finset.Subset.rfl)

/-- An integer congruent to two modulo three has a prime of that class to odd multiplicity. -/
theorem odd_factor {m : ℕ} (hm : m % 3 = 2) :
    ∃ r ∈ m.primeFactors, r % 3 = 2 ∧ Odd (m.factorization r) := by
  by_contra! fail
  have two : (m : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff' _ 2 3).mpr hm
  have one (r : ℕ) (hr : r ∈ m.primeFactors) : (r : ZMod 3) ^ m.factorization r = 1 := by
    have ndiv : ¬3 ∣ r := fun h => (by omega : ¬3 ∣ m) (h.trans (Nat.dvd_of_mem_primeFactors hr))
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h | h
    · rw [(ZMod.natCast_eq_natCast_iff' _ 1 3).mpr h]
      simp
    · have neg : (r : ZMod 3) = -1 := ((ZMod.natCast_eq_natCast_iff' _ 2 3).mpr h).trans (by decide)
      rw [neg]
      exact (Nat.not_odd_iff_even.mp (fail r hr h)).neg_one_pow
  have prod := congrArg (fun a : ℕ => (a : ZMod 3)) (prod_primeFactors_pow_self (by omega : m ≠ 0))
  push_cast at prod
  rw [Finset.prod_eq_one one, two] at prod
  exact (by decide : (1 : ZMod 3) ≠ 2) prod

/-- The signed geometric quotient reduces to the odd exponent modulo every divisor of `b+1`. -/
private lemma cast_quotient {m b l c : ℕ} (odd : Odd l) (hc : (b+1)*c = b^l+1)
    (hb : (b : ZMod m) = -1) : (c : ZMod m) = l := by
  have eq := geom_sum_mul (-(b : ℤ)) l
  rw [odd.neg_pow] at eq
  have hcZ : ((b : ℤ)+1)*c = (b : ℤ)^l+1 := by exact_mod_cast hc
  have sum : (c : ℤ) = ∑ i ∈ Finset.range l, (-(b : ℤ))^i := by
    apply mul_left_cancel₀ (by positivity : (b : ℤ)+1 ≠ 0)
    linear_combination hcZ + eq
  have cast := congrArg (fun a : ℤ => (a : ZMod m)) sum
  push_cast at cast
  simpa [hb] using cast

/-- A prime two modulo three in a layer has the full binary order. Its valuation
in the larger seed is exactly its layer valuation, including when `l = 3`. -/
theorem marked_layer_order {l r : ℕ} (hl : l.Prime) (odd : Odd l) (hr : r.Prime)
    (res : r % 3 = 2) (k : ℕ) (factor : r ∣ (2^(l^(k+1))+1)/(2^(l^k)+1)) :
    let seed := 2^(l^(k+1))+1
    r ∣ seed ∧ orderOf (2 : ZMod r) = 2*l^(k+1) ∧
      seed.factorization r = (seed/(2^(l^k)+1)).factorization r := by
  let b : ℕ := 2^(l^k)
  let c := (b^l+1)/(b+1)
  have div : b+1 ∣ b^l+1 := by simpa using odd.nat_add_dvd_pow_add_pow b 1
  have hc : (b+1)*c = b^l+1 := Nat.mul_div_cancel' div
  have seed : b^l+1 = 2^(l^(k+1))+1 := by simp only [b, pow_succ l k, pow_mul]
  have dc : r ∣ c := by simpa only [c,seed,b] using factor
  have seedDiv : r ∣ b^l+1 := hc ▸ dc.trans (dvd_mul_left c (b+1))
  have oddIndex : Odd (l^(k+1)) := odd.pow
  have modSeed := (ZMod.natCast_eq_zero_iff _ _).mpr (seed ▸ seedDiv)
  push_cast at modSeed
  have r2 : r ≠ 2 := by
    rintro rfl
    have h := (Nat.modEq_zero_iff_dvd.mpr (seed ▸ seedDiv) : 2^(l^(k+1))+1 ≡ 0 [MOD 2])
    have e : 2 ∣ 2^(l^(k+1)) := dvd_pow_self _ (pow_ne_zero _ hl.ne_zero)
    omega
  have rl : r ≠ l := by
    rintro rfl
    let : Fact r.Prime := ⟨hr⟩
    rw [ZMod.pow_card_pow] at modSeed
    have d : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp (by push_cast; linear_combination modSeed)
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d
    omega
  let : Fact r.Prime := ⟨hr⟩
  let : Fact l.Prime := ⟨hl⟩
  have bneg : (b : ZMod r) ≠ -1 := by
    intro h
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dc
    rw [cast_quotient odd hc h] at zero
    exact rl ((Nat.prime_dvd_prime_iff_eq hr hl).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have step : orderOf (-2 : ZMod r) = l^(k+1) := by
    apply orderOf_eq_prime_pow
    · rw [(odd.pow (n := k)).neg_pow]
      intro h
      apply bneg
      simp only [b, Nat.cast_pow, Nat.cast_ofNat]
      linear_combination -h
    · rw [oddIndex.neg_pow]
      linear_combination -modSeed
  have negOrder : orderOf (-1 : ZMod r) = 2 := (CharP.orderOf_eq_two_iff r r2).mpr rfl
  have cop : (orderOf (-1 : ZMod r)).Coprime (orderOf (-2 : ZMod r)) := by
    rw [negOrder, step]
    exact oddIndex.coprime_two_left
  have full := (Commute.all (-1 : ZMod r) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  refine ⟨seed ▸ seedDiv,by simpa [negOrder,step] using full,?_⟩
  have nd : ¬ r ∣ b+1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at z
    exact bneg (eq_neg_of_add_eq_zero_left z)
  have c0 : c ≠ 0 := by intro h; rw [h,mul_zero] at hc; omega
  change (2^(l^(k+1))+1).factorization r = _
  rw [←seed]
  change (b^l+1).factorization r = c.factorization r
  rw [←hc,Nat.factorization_mul (Nat.succ_ne_zero b) c0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add]

/-- Every layer at a prime `l ≡ 2 (mod 3)` above three has a prime of exact
order `2*l^(k+1)` that is itself two modulo three and has odd layer valuation. -/
theorem layer_witness {l : ℕ} (hl : l.Prime) (large : 3 < l) (hl3 : l % 3 = 2) (k : ℕ) :
    let seed := 2^(l^(k+1)) + 1
    let layer := seed / (2^(l^k)+1)
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ seed ∧
      orderOf (2 : ZMod r) = 2*l^(k+1) ∧ Odd (layer.factorization r) ∧
      Odd (seed.factorization r) := by
  let b : ℕ := 2^(l^k)
  let seed : ℕ := 2^(l^(k+1))+1
  let c := seed/(b+1)
  have odd := hl.odd_of_ne_two (by omega)
  have eq : seed = b^l+1 := by simp only [seed,b,pow_succ l k,pow_mul]
  have hc : (b+1)*c = b^l+1 := by
    rw [←eq]
    exact Nat.mul_div_cancel' (by rw [eq]; simpa using odd.nat_add_dvd_pow_add_pow b 1)
  have b3 : (b : ZMod 3) = -1 := by
    simp only [b, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ZMod 3) = -1 by decide, (odd.pow (n := k)).neg_one_pow]
  have c3 : c % 3 = 2 :=
    (ZMod.natCast_eq_natCast_iff' _ 2 3).mp
      ((cast_quotient odd hc b3).trans ((ZMod.natCast_eq_natCast_iff' _ 2 3).mpr hl3))
  obtain ⟨r, mem, res, oddVal⟩ := odd_factor c3
  have hr := Nat.prime_of_mem_primeFactors mem
  obtain ⟨dvd,order,valuation⟩ := marked_layer_order hl odd hr res k (Nat.dvd_of_mem_primeFactors mem)
  exact ⟨r,hr,res,dvd,order,oddVal,valuation.symm ▸ oddVal⟩

/-- Lifting the exponent gives the precise cost of an odd-exponent component. -/
lemma component_cost {p e : ℕ} (res : p % 3 = 2) (odd : Odd e) :
    (1+p^e).factorization 3 = (p+1).factorization 3 + e.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cost := padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide)
    (by omega) (by omega) odd
  simpa only [Nat.factorization_def _ Nat.prime_three, one_pow, add_comm 1] using cost

/-- The binary component uses exactly `1+v₃(a)`, with `a=v₂(n)`, before
any odd component makes its contribution to `v₃(n)`. -/
theorem three_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (padicValNat 2 n)) :
    1 + (padicValNat 2 n).factorization 3 +
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 3 = n.factorization 3 := by
  have hpos : 0 < padicValNat 2 n := odd.pos
  have twoDiv : 2 ∣ n := by
    have h := (padicValNat_dvd_iff_le (p := 2) hn.2.ne').mpr (by omega : 1 ≤ padicValNat 2 n)
    simpa using h
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoDiv,hn.2.ne'⟩
  have eq := congrArg (fun m : ℕ => m.factorization 3) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity), Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply] at eq
  have twoAtThree : Nat.factorization 2 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [twoAtThree, zero_add, ← Finset.add_sum_erase _ _ twoMem] at eq
  have first := component_cost (p := 2) (by decide) odd
  have v3 : Nat.factorization (2+1) 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
  rwa [Nat.factorization_def n Nat.prime_two,first,v3] at eq

/-- The contribution of a single odd-exponent prime is in addition to the binary contribution. -/
theorem odd_source_cost {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (mem : r ∈ n.primeFactors.erase 2)
    (bad : r%3=2) (e : Odd (n.factorization r)) :
    1 + (padicValNat 2 n).factorization 3 + (r+1).factorization 3 +
      (n.factorization r).factorization 3 ≤ n.factorization 3 := by
  have le := Finset.single_le_sum (f := fun p => (1+p^n.factorization p).factorization 3)
    (fun p _ => Nat.zero_le _) mem
  rw [component_cost bad e] at le
  have balance := three_balance hn odd
  omega

private lemma valuation_balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (hr : r.Prime) (ne : r ≠ 2) :
    (2^(padicValNat 2 n)+1).factorization r +
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization r = n.factorization r := by
  have twoDiv : 2 ∣ n := by
    simpa using (padicValNat_dvd_iff_le (p := 2) hn.2.ne').mpr odd.pos
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoDiv,hn.2.ne'⟩
  have nd : ¬r ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have eq := congrArg (fun m : ℕ => m.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,
    ←Finset.add_sum_erase _ _ twoMem,Nat.factorization_def n Nat.prime_two] at eq
  simpa only [add_comm 1 (2^padicValNat 2 n)] using eq

/-- A prime outside the exponent retains its valuation when the binary seed is enlarged. -/
lemma transferred_valuation {a d r : ℕ} (odd : Odd a) (div : d ∣ a)
    (hr : r.Prime) (ne : r ≠ 2) (out : ¬r ∣ a) (marked : Odd ((2^d+1).factorization r)) :
    Odd ((2^a+1).factorization r) := by
  obtain ⟨m,hm⟩ := div
  have om := (Nat.odd_mul.mp (hm ▸ odd)).2
  have nm : ¬r ∣ m := fun h => out (hm ▸ h.trans (dvd_mul_left m d))
  have two : ¬r ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  let : Fact r.Prime := ⟨hr⟩
  have dvd := Nat.dvd_of_factorization_pos marked.pos.ne'
  have eq := padicValNat.pow_add_pow (p := r) (x := 2^d) (y := 1) (hr.odd_of_ne_two ne)
    dvd (fun h => two (hr.dvd_of_dvd_pow h)) om
  rw [one_pow,←pow_mul,←hm,padicValNat.eq_zero_of_not_dvd nm,add_zero] at eq
  simpa only [Nat.factorization_def _ hr,eq] using marked

/-- An even total valuation and an odd binary valuation require another odd source. -/
lemma other_source {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (mem : r ∈ n.primeFactors.erase 2)
    (binary : Odd ((2^(padicValNat 2 n)+1).factorization r)) (even : Even (n.factorization r)) :
    ∃ s ∈ n.primeFactors.erase 2, s ≠ r ∧ Odd ((1+s^n.factorization s).factorization r) := by
  have hr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase mem)
  have bal := valuation_balance hn odd hr (Finset.ne_of_mem_erase mem)
  have existsOdd : ∃ s ∈ n.primeFactors.erase 2, Odd ((1+s^n.factorization s).factorization r) := by
    by_contra! fail
    have allEven : Even (∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization r) :=
      Finset.even_sum _ fun p hp => Nat.not_odd_iff_even.mp (fail p hp)
    exact (Nat.not_even_iff_odd.mpr (bal ▸ binary.add_even allEven)) even
  obtain ⟨s,sm,sOdd⟩ := existsOdd
  refine ⟨s,sm,?_,sOdd⟩
  rintro rfl
  have positive := hr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase mem))
  have h1 := Nat.dvd_of_factorization_pos sOdd.pos.ne'
  have h2 := dvd_pow_self s positive.ne'
  exact hr.not_dvd_one ((Nat.dvd_add_iff_left h2).mpr h1)

/-- Bounding all individual prime-power divisors bounds the whole exponent. -/
theorem dvd_factorial_of_bounded_components {a B : ℕ} (ha : 0<a)
    (bounds : ∀ d ∈ a.divisors, IsPrimePow d → d ≤ B) : a ∣ B.factorial := by
  apply (Nat.factorization_le_iff_dvd ha.ne' (Nat.factorial_pos B).ne').mp
  intro p
  by_cases zero : a.factorization p = 0
  · simp [zero]
  have mem : p ∈ a.primeFactors := (Nat.support_factorization a) ▸ Finsupp.mem_support_iff.mpr zero
  have hp := Nat.prime_of_mem_primeFactors mem
  have dvd := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl (a.factorization p))
  have bound := bounds (p^a.factorization p) (Nat.mem_divisors.mpr ⟨dvd,ha.ne'⟩)
    ((isPrimePow_nat_iff _).mpr ⟨p,_,hp,Nat.pos_of_ne_zero zero,rfl⟩)
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_pos B).ne').mp
    (Nat.dvd_factorial (pow_pos hp.pos _) bound)

/-- For a maximal prime-power index the layer is a quadratic norm, or a prime
outside the exponent witnesses the full order and has odd full-seed valuation. -/
theorem largest_layer {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (odd : Odd (padicValNat 2 n))
    (hl : l.Prime) (k : ℕ) (div : l^(k+1) ∣ padicValNat 2 n)
    (maximal : ∀ s ∈ (padicValNat 2 n).divisors, IsPrimePow s → s ≤ l^(k+1)) :
    let a := padicValNat 2 n
    let d := l^(k+1)
    let C := (2^d+1)/(2^(l^k)+1)
    (l%3 ≠ 2 ∧ ∃ x y : ℤ, (C : ℤ) = x^2+x*y+y^2) ∨
    ∃ r ∈ n.primeFactors.erase 2, r%3=2 ∧ ¬r ∣ a ∧ orderOf (2 : ZMod r)=2*d ∧
      Odd ((2^a+1).factorization r) := by
  let a := padicValNat 2 n
  let d := l^(k+1)
  let C := (2^d+1)/(2^(l^k)+1)
  have ld : l ∣ a := (dvd_pow_self l (by omega : k+1≠0)).trans div
  have l2 : l≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr ld)
  have lo := hl.odd_of_ne_two l2
  have prev : 2^(l^k)+1 ∣ 2^d+1 := by
    simp only [d,pow_succ l k,pow_mul]
    simpa using lo.nat_add_dvd_pow_add_pow (2^(l^k)) 1
  have cpos : 0 < C := Nat.div_pos (Nat.le_of_dvd (by positivity) prev) (by positivity)
  by_cases good : ∀ r ∈ C.primeFactors, r%3=2 → Even (C.factorization r)
  · left
    refine ⟨?_,norm_of_even_valuations cpos.ne' good⟩
    intro bad
    have large : 3<l := by have := hl.two_le; omega
    obtain ⟨r,hr,res,_,_,layer,_⟩ := layer_witness hl large bad k
    have mem := Nat.mem_primeFactors.mpr ⟨hr,Nat.dvd_of_factorization_pos layer.pos.ne',cpos.ne'⟩
    exact (Nat.not_even_iff_odd.mpr layer) (good r mem res)
  right
  push Not at good
  obtain ⟨r,mem,bad,notEven⟩ := good
  have hr := Nat.prime_of_mem_primeFactors mem
  obtain ⟨seedDiv,order,veq⟩ := marked_layer_order hl lo hr bad k (Nat.dvd_of_mem_primeFactors mem)
  have marked : Odd ((2^d+1).factorization r) := veq ▸ Nat.not_even_iff_odd.mp notEven
  have r2 : r≠2 := by
    rintro rfl
    have powEven : 2 ∣ 2^d := dvd_pow_self _ (pow_ne_zero _ hl.ne_zero)
    change 2 ∣ 2^d+1 at seedDiv
    omega
  have two : ¬r ∣ 2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  let : Fact r.Prime := ⟨hr⟩
  have nz : (2 : ZMod r) ≠ 0 := fun z => two ((ZMod.natCast_eq_zero_iff 2 r).mp z)
  have ordDiv := ZMod.orderOf_dvd_card_sub_one nz
  rw [order] at ordDiv
  have bound := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) ordDiv
  have out : ¬r ∣ a := by
    intro rd
    have small := maximal r (Nat.mem_divisors.mpr ⟨rd,odd.pos.ne'⟩) hr.isPrimePow
    omega
  have binary := transferred_valuation odd div hr r2 out marked
  have full := Nat.dvd_of_factorization_pos binary.pos.ne'
  have rn := (hr.dvd_mul.mp (full.trans (two_pow_add_one_dvd_two_mul hn))).resolve_left two
  exact ⟨r,Finset.mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨hr,rn,hn.2.ne'⟩⟩,bad,out,order,binary⟩

/-- Bound a largest prime-power divisor of the binary exponent when its
geometric quotient is represented by the quadratic form of discriminant `-3`. -/
def H1 : Prop := ∃ B : ℕ, ∀ n l k : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → Odd (padicValNat 2 n) → l.Prime → l % 3 ≠ 2 →
    let a := padicValNat 2 n
    let d := l ^ (k + 1)
    d ∣ a → (∀ s ∈ a.divisors, IsPrimePow s → s ≤ d) →
    (∃ x y : ℤ, (((2 ^ d + 1) / (2 ^ (l ^ k) + 1) : ℕ) : ℤ) = x ^ 2 + x * y + y ^ 2) →
    d ≤ B

/-- Bound the half-order of an odd-exponent prime outside the binary
exponent when it has odd binary valuation and uses the stated three-adic budget. -/
def H2 : Prop := ∃ B : ℕ, ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → Odd (padicValNat 2 n) →
    r ∈ n.primeFactors.erase 2 → r % 3 = 2 →
    let a := padicValNat 2 n
    let d := orderOf (2 : ZMod r) / 2
    ¬ r ∣ a → Odd ((2 ^ a + 1).factorization r) → IsPrimePow d → d ∣ a →
    (∀ s ∈ a.divisors, IsPrimePow s → s ≤ d) → Odd (n.factorization r) →
    1 + a.factorization 3 + (r+1).factorization 3 + (n.factorization r).factorization 3 ≤
      n.factorization 3 → d ≤ B

/-- For even-exponent primes only, bound the half-order when a distinct odd
component also supplies the same prime to odd valuation. -/
def H3 : Prop := ∃ B : ℕ, ∀ n r p : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → Odd (padicValNat 2 n) →
    r ∈ n.primeFactors.erase 2 → r % 3 = 2 →
    let a := padicValNat 2 n
    let d := orderOf (2 : ZMod r) / 2
    ¬ r ∣ a → Odd ((2 ^ a + 1).factorization r) → IsPrimePow d → d ∣ a →
    (∀ s ∈ a.divisors, IsPrimePow s → s ≤ d) → Even (n.factorization r) →
    p ∈ n.primeFactors.erase 2 → p ≠ r → Odd ((1 + p ^ n.factorization p).factorization r) →
    d ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3.H3 := by
  rintro ⟨B₁,normBound⟩ ⟨B₂,oddBound⟩ ⟨B₃,evenBound⟩
  let B := max B₁ (max B₂ B₃)
  refine ⟨B.factorial,?_⟩
  intro n hn nonsquare odd _ _
  dsimp only
  intro _ _ _ _ _ _ _
  let a := padicValNat 2 n
  let D := a.divisors.filter IsPrimePow
  by_cases one : a = 1
  · change a ≤ B.factorial
    rw [one]
    exact Nat.factorial_pos B
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
  have nonempty : D.Nonempty :=
    ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pd,odd.pos.ne'⟩,hp.isPrimePow⟩⟩
  let d := D.max' nonempty
  obtain ⟨mem,power⟩ := Finset.mem_filter.mp (D.max'_mem nonempty)
  have div : d ∣ a := Nat.dvd_of_mem_divisors mem
  have largest (s : ℕ) (hs : s ∈ a.divisors) (pp : IsPrimePow s) : s ≤ d :=
    Finset.le_max' D s (Finset.mem_filter.mpr ⟨hs,pp⟩)
  obtain ⟨l,j,hl,hj,shape⟩ := (isPrimePow_nat_iff d).mp power
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have alt := largest_layer hn odd hl k (by simpa only [shape] using div)
    (by simpa only [shape] using largest)
  have bound : d ≤ B := by
    rcases alt with ⟨notBad,form⟩ | ⟨r,rm,bad,out,order,marked⟩
    · have h := normBound n l k hn nonsquare odd hl notBad (by simpa only [shape] using div)
        (by simpa only [shape] using largest) form
      rw [shape] at h
      exact h.trans (le_max_left _ _)
    · have half : orderOf (2 : ZMod r) / 2 = d := by rw [order,shape,Nat.mul_div_cancel_left _ (by decide : 0<2)]
      rcases Nat.even_or_odd (n.factorization r) with even | isOdd
      · obtain ⟨s,sm,ne,other⟩ := other_source hn odd rm marked even
        have h := evenBound n r s hn nonsquare odd rm bad out marked
        rw [half] at h
        exact (h power div largest even sm ne other).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have cost := odd_source_cost hn odd rm bad isOdd
        have h := oddBound n r hn nonsquare odd rm bad out marked
        rw [half] at h
        exact (h power div largest isOdd cost).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact Nat.le_of_dvd (Nat.factorial_pos _) (dvd_factorial_of_bounded_components odd.pos
    (fun s hs pp => (largest s hs pp).trans bound))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R3_H3_R2
