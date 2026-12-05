import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! For a twice-odd exponent a=2m, the norms of the Gaussian integers
(1+i)^t-1 and (-1-i)^t-1 give compatible divisors at every odd t dividing m.
An index prime equal to five or seven modulo eight forces two factors equal
to two modulo three each time it occurs, including repetitions of five.
The remaining hypotheses bound imprimitive roots in the other residue classes.
The three-adic support count follows FixedCoreBudget in R2.H2.R5. -/

open scoped BigOperators Classical
namespace GaussianSeedLayers

/-- On reduction modulo three, scaling both coordinates by a power of sixteen
does not change the norm of the translated Gaussian integer. -/
private lemma norm_period {z : GaussianInt} (hz : z^8 = 16) (t : ℕ) :
    (z^t - 1).norm.natAbs % 3 = (z^(t%8) - 1).norm.natAbs % 3 := by
  let v := z ^ (t % 8)
  let k := (16 : ℤ) ^ (t / 8)
  have factor : z^t = (k : GaussianInt) * v := by
    calc
      z^t = z^(8*(t/8) + t%8) := by rw [Nat.div_add_mod]
      _ = (z^8)^(t/8) * v := by rw [pow_add, pow_mul]
      _ = (k : GaussianInt) * v := by simp [hz, k]
  have hk : k ≡ 1 [ZMOD 3] := by
    simpa [k] using ((show (16 : ℤ) ≡ 1 [ZMOD 3] by decide).pow (t/8))
  have re : k * v.re - 1 ≡ v.re - 1 [ZMOD 3] := by
    simpa using ((hk.mul_right v.re).sub_right 1)
  have im : k * v.im ≡ v.im [ZMOD 3] := by simpa using hk.mul_right v.im
  have congr : (z^t - 1).norm ≡ (v-1).norm [ZMOD 3] := by
    rw [factor]
    simpa [Zsqrtd.norm_def] using (re.mul re).add (im.mul im)
  have heq : ((z^t - 1).norm.natAbs : ℤ) % 3 = ((v-1).norm.natAbs : ℤ) % 3 := by
    simpa only [Int.ModEq, GaussianInt.abs_natCast_norm] using congr
  exact_mod_cast heq

private lemma norm_divides {u v : GaussianInt} (h : u ∣ v) :
    u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨w, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- Two positive divisor sequences split the full seed at every odd index. Their
residues distinguish the two signs even when the same index prime is repeated. -/
theorem oriented_factors : ∃ A B : ℕ → ℕ,
    A 1 = 1 ∧ B 1 = 5 ∧
    (∀ s t : ℕ, s ∣ t → A s ∣ A t ∧ B s ∣ B t) ∧
    ∀ t : ℕ, Odd t → A t * B t = 4^t+1 ∧
      (if t%8 = 1 ∨ t%8 = 3 then A t % 3 = 1 ∧ B t % 3 = 2
       else A t % 3 = 2 ∧ B t % 3 = 1) := by
  let z : GaussianInt := ⟨1, 1⟩
  let A := fun n : ℕ => (z^n-1).norm.natAbs
  let B := fun n : ℕ => ((-z)^n-1).norm.natAbs
  have z8 : z^8 = 16 := by decide
  have nz8 : (-z)^8 = 16 := by decide
  refine ⟨A,B,by decide,by decide,?_,?_⟩
  · intro s t h
    exact ⟨norm_divides (dvd_pow_sub_one_of_dvd (r := z) h),
      norm_divides (dvd_pow_sub_one_of_dvd (r := -z) h)⟩
  intro t ht
  constructor
  · obtain ⟨n,hn⟩ := ht
    have z4 : z^4 = ((-4:ℤ) : GaussianInt) := by decide
    have z2 : z^2 = (⟨0,2⟩ : GaussianInt) := by decide
    have zsq : z^(2*t) = (((-4 : ℤ)^n : ℤ) : GaussianInt) * (⟨0,2⟩ : GaussianInt) := by
      rw [show 2*t = 4*n+2 by omega, pow_add, pow_mul, z4, z2] <;>
        push_cast <;> rfl
    have combined : (z^t-1)*((-z)^t-1) = 1-z^(2*t) := by
      rw [(show Odd t from ⟨n,hn⟩).neg_pow, show 2*t=t*2 by omega, pow_mul]
      ring
    have hnrm : ((z^t-1)*((-z)^t-1)).norm = (4 : ℤ)^t+1 := by
      rw [combined, zsq, Zsqrtd.norm_def]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
        Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      have hs : ((-4:ℤ)^n)^2 = 16^n := by
        rw [← pow_mul, Nat.mul_comm, pow_mul] <;> norm_num
      have ht4 : (4:ℤ)^t = 16^n*4 := by
        rw [show t=2*n+1 by omega, pow_succ, pow_mul] <;> norm_num
      change (1-(((-4:ℤ)^n)*0+(-1)*0*2))*(1-(((-4:ℤ)^n)*0+(-1)*0*2)) -
        (-1)*(0-(((-4:ℤ)^n)*2+0*0))*(0-(((-4:ℤ)^n)*2+0*0)) = (4:ℤ)^t+1
      rw [ht4]
      nlinarith [hs]
    change (z^t-1).norm.natAbs * ((-z)^t-1).norm.natAbs = _
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, hnrm]
    exact_mod_cast (Int.natAbs_of_nonneg (by positivity : 0 ≤ (4:ℤ)^t+1))
  · obtain ⟨n, hn⟩ := ht
    have cases8 : t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 := by omega
    rcases cases8 with h|h|h|h <;>
      simp only [A,B,norm_period z8 t,norm_period nz8 t,h] <;> decide

end GaussianSeedLayers

namespace GaussianSeedLayers

private lemma count_mul (P : ℕ → Bool) {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    (r*s).primeFactorsList.countP P =
      r.primeFactorsList.countP P + s.primeFactorsList.countP P := by
  simpa only [List.countP_append] using (Nat.perm_primeFactorsList_mul hr hs).countP_eq P

private lemma factor_one_of_two {n : ℕ} (h : n % 3 = 2) :
    1 ≤ n.primeFactorsList.countP (fun p => p % 3 == 2) := by
  have obs : ∀ xs : List ℕ, xs.countP (fun p => p%3 == 2) = 0 → xs.prod % 3 ≠ 2 := by
    intro xs
    induction xs with
    | nil => decide
    | cons x xs ih =>
      intro hn
      by_cases hx : x%3 = 2
      · simp [List.countP_cons,hx] at hn
      · have hz : xs.countP (fun p => p%3 == 2) = 0 := by
          simpa [List.countP_cons, hx] using hn
        have tail := ih hz
        rw [List.prod_cons, Nat.mul_mod]
        rcases (show x%3=0 ∨ x%3=1 by omega) with h0|h1
        · simp [h0]
        · simpa [h1] using tail
  by_contra! bad
  have hx := obs n.primeFactorsList (by omega)
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at hx
  exact hx h

private lemma quotient_switch {x q : ℕ}
    (h : (x % 3 = 1 ∧ (x*q)%3 = 2) ∨ (x % 3 = 2 ∧ (x*q)%3 = 1)) : q%3=2 := by
  rw [Nat.mul_mod] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha] at hb <;> omega

/-- Two bad-residue prime factors are required at each repeated sign switch. -/
theorem seed_multiplicity {m : ℕ} (hm : Odd m) :
    1 + 2 * (m.primeFactorsList.countP (fun l => decide (l%8=5 ∨ l%8=7))) ≤
      (4^m+1).primeFactorsList.countP (fun p => p%3 == 2) := by
  obtain ⟨A,B,a1,b1,divs,prop⟩ := oriented_factors
  let W := fun n : ℕ => n.primeFactorsList.countP (fun p => p%3 == 2)
  have wm {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : W (x*y) = W x + W y :=
    count_mul _ hx hy
  have step (t l : ℕ) (ht : Odd t) (hl : Odd l) :
      W (4^t+1) + (if l%8=5 ∨ l%8=7 then 2 else 0) ≤ W (4^(l*t)+1) := by
    obtain ⟨ab,res⟩ := prop t ht
    obtain ⟨AB,RES⟩ := prop (l*t) (hl.mul ht)
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := divs t (l*t) (dvd_mul_left _ _)
    have full : 4^(l*t)+1 = (4^t+1)*(x*y) := by
      rw [←AB,hx,hy,←ab]; ring
    have xy : x*y ≠ 0 := by
      intro h
      rw [h,mul_zero] at full
      exact Nat.succ_ne_zero _ full
    have split := wm (x := 4^t+1) (y := x*y) (Nat.succ_ne_zero _) xy
    have pair := wm (x := x) (y := y) (mul_ne_zero_iff.mp xy).1 (mul_ne_zero_iff.mp xy).2
    rw [full,split,pair]
    by_cases hk : l%8=5 ∨ l%8=7
    · rw [if_pos hk]
      have tr : t%8=1 ∨ t%8=3 ∨ t%8=5 ∨ t%8=7 := by
        obtain ⟨s,hs⟩ := ht; omega
      have switch : (x%3=2 ∧ y%3=2) := by
        rw [Nat.mul_mod l t 8] at RES
        rcases hk with hk|hk <;> rcases tr with hr|hr|hr|hr <;>
          norm_num [hk,hr,hx,hy] at res RES <;>
          constructor <;> first | exact quotient_switch (x := A t) (by tauto) | exact quotient_switch (x := B t) (by tauto)
      have hxw : 1 ≤ W x := factor_one_of_two switch.1
      have hyw : 1 ≤ W y := factor_one_of_two switch.2
      omega
    · rw [if_neg hk]; omega
  have lc (xs : List ℕ) (hxs : ∀ p ∈ xs, Odd p) :
      Odd xs.prod ∧
      1 + 2 * xs.countP (fun l => decide (l%8=5 ∨ l%8=7)) ≤ W (4^xs.prod+1) := by
    induction xs with
    | nil =>
      refine ⟨by decide, ?_⟩
      change 1 ≤ W 5
      exact factor_one_of_two (by decide : 5 % 3 = 2)
    | cons l xs ih =>
      have hodd := hxs l (by simp)
      obtain ⟨ht,hh⟩ := ih (fun p hp => hxs p (by simp [hp]))
      have hs := step xs.prod l ht hodd
      refine ⟨hodd.mul ht,?_⟩
      simp only [List.countP_cons, List.prod_cons]
      by_cases h : l%8=5 ∨ l%8=7 <;> simp [h] at hh hs ⊢ <;> omega
  have positive : m ≠ 0 := hm.pos.ne'
  have h := lc m.primeFactorsList (fun p hp => by
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    obtain ⟨r,hr⟩ := hd
    rw [hr] at hm
    exact (Nat.odd_mul.mp hm).1)
  simpa only [Nat.prod_primeFactorsList positive] using h.2

end GaussianSeedLayers

namespace GaussianSeedLayers

theorem seed_dvd_u {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2 ^ a + 1 ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
  have hb : 2 ^ a * c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨z, hz⟩ := hc; omega
  have h2b : 2 ∈ (2 ^ a * c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _, hb⟩
  have hval : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  simpa only [hval, Nat.add_comm 1 (2 ^ a)] using Finset.dvd_prod_of_mem
    (fun p : ℕ => 1 + p ^ (2 ^ a * c).factorization p) h2b

private theorem prime_product_val (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem power_budget {a c u j : ℕ} {S T : Finset ℕ} (hc : c ≠ 0)
    (hthree : 3 ^ j ∣ 2 ^ a + 1)
    (hp : ∀ p ∈ S, p.Prime) (hs : 2 ^ a + 1 ∣ u)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p)
    (hTS : T ⊆ S) (ht : ∀ p ∈ T, p % 3 = 2) :
    T.card + j ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hpow : 3 ^ T.card ∣ ∏ p ∈ T, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hpT => by
      have hh := ht p hpT
      omega)
  have hus : 3 ^ (T.card + j) ∣ u * ∏ p ∈ S, (1 + p) := by
    rw [pow_add, mul_comm (3 ^ T.card) (3 ^ j)]
    exact mul_dvd_mul (hthree.trans hs)
      (hpow.trans (Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) hTS))
  rw [E, show 2 * (2 ^ a * c) * (∏ p ∈ S, p) =
    2 ^ (a + 1) * (c * ∏ p ∈ S, p) by rw [pow_succ]; ac_rfl] at hus
  have hS : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hpS => (hp p hpS).ne_zero)
  have htwo : ¬ 3 ∣ 2 ^ (a + 1) := fun hh =>
    (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc hS))).mp hus
  rw [Nat.factorization_mul (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc hS),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo, zero_add,
    Nat.factorization_mul hc hS, Finsupp.add_apply, prime_product_val S hp 3] at hval
  exact hval


end GaussianSeedLayers

namespace GaussianSeedLayers

private lemma weight_support (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactorsList.countP (fun p => p%3 == 2) =
      (S.filter (fun p => p%3=2)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have old : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have nz : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (old q hq).ne_zero)
    rw [Finset.prod_insert hn,count_mul _ hp.ne_zero nz,Nat.primeFactorsList_prime hp,ih old]
    by_cases h : p%3=2 <;> simp [Finset.filter_insert,h,hn,List.countP_cons,Nat.add_comm]

theorem seed_weight_upper {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1 + p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    (2^a+1).primeFactorsList.countP (fun p => p%3 == 2) ≤
      c.primeFactorsList.countP (fun p => p%3 == 2) +
        (S.filter (fun p => p%3=2)).card := by
  have primeS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have oddS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p h
    refine ⟨(hp p h).1,?_⟩
    intro eq
    subst p
    exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have e := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq ha hc oddS bal
  have divides : 2^a+1 ∣ c*(∏ p ∈ S,p) := by
    rw [←e]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have nz : ∏ p ∈ S,p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (primeS p h).ne_zero)
  obtain ⟨v,hv⟩ := divides
  have vn : v ≠ 0 := fun eq => (mul_ne_zero hc.pos.ne' nz) (by simpa [eq] using hv)
  have eq := congrArg (fun x : ℕ => x.primeFactorsList.countP (fun p => p%3 == 2)) hv
  rw [count_mul _ hc.pos.ne' nz, weight_support S primeS,count_mul _ (by positivity) vn] at eq
  omega

/-- A prime half-exponent leaves only five at proper odd-index divisors. -/
theorem prime_half {m d p : ℕ} (hm : m.Prime) (hp : p.Prime)
    (hd : d ∣ 2*m) (hlt : d < 2*m) (ho : Odd (2*m/d)) (hit : p ∣ 2^d+1) : p=5 := by
  have de := Nat.mul_div_cancel' hd
  have dvdm : 2*m/d ∣ m := ho.coprime_two_right.dvd_of_dvd_mul_left
    (show 2*m/d ∣ 2*m from ⟨d,by simpa [mul_comm] using de.symm⟩)
  obtain h1|he := (Nat.dvd_prime hm).mp dvdm
  · rw [h1,mul_one] at de; omega
  · rw [he] at de
    have h2 : d=2 := Nat.eq_of_mul_eq_mul_right hm.pos de
    rw [h2] at hit
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hit).resolve_left hp.ne_one

end GaussianSeedLayers

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2

/-- Bound proper-order roots outside residue two for exponents which are not twice odd. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1 + p)) = (2*b)*(∏ p ∈ S,p) →
      (¬∃ m : ℕ, Odd m ∧ a=2*m) → (S.filter (fun p => p%3 ≠ 2 ∧ ∃ d : ℕ, d ∣ a ∧ d<a ∧ Odd (a/d) ∧ p ∣ 2^d+1)).card ≤ K

/-- For a twice-odd exponent, only composite half-indices with the proved prime-multiplicity allowance remain. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1 + p)) = (2*b)*(∏ p ∈ S,p) →
      ∀ m : ℕ, Odd m → a=2*m → ¬m.Prime →
      1 + 2*m.primeFactorsList.countP (fun l => decide (l%8=5 ∨ l%8=7)) ≤
        c.primeFactorsList.countP (fun p => p%3 == 2) + c.factorization 3 +
          (if 3 ∈ S then 1 else 0) →
      (S.filter (fun p => p%3 ≠ 2 ∧ ∃ d : ℕ, d ∣ a ∧ d<a ∧ Odd (a/d) ∧ p ∣ 2^d+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2.H2 := by
  intro h1 h2 c hc core
  obtain ⟨K1,hK1⟩ := h1 c hc core
  obtain ⟨K2,hK2⟩ := h2 c hc core
  refine ⟨max K1 K2 + (c.factorization 3 + 1), ?_⟩
  intro a S b u ha hao hcard hS hp eq
  let E := S.filter (fun p => p%3=2)
  let G := S.filter (fun p => p%3 ≠ 2 ∧ ∃ d : ℕ, d ∣ a ∧ d<a ∧ Odd (a/d) ∧ p ∣ 2^d+1)
  have he := GaussianSeedLayers.power_budget (a:=a) (S:=S) (T:=E) (j:=0)
    hc.pos.ne' (by simp) (fun p h => (hp p h).1)
    (GaussianSeedLayers.seed_dvd_u (by omega) hc) eq
    (Finset.filter_subset _ _) (fun p h => (Finset.mem_filter.mp h).2)
  have ecard : E.card ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) := by simpa using he
  have gc : G.card ≤ max K1 K2 := by
    by_cases twice : ∃ m : ℕ, Odd m ∧ a=2*m
    · obtain ⟨m,hm,hval⟩ := twice
      by_cases prime : m.Prime
      · have empty : G = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p h
          obtain ⟨hs,hres,d,hd,hlt,hod,hit⟩ := Finset.mem_filter.mp h
          rw [hval] at hd hlt hod
          have h5 := GaussianSeedLayers.prime_half prime (hp p hs).1 hd hlt hod hit
          exact hres (by simp [h5])
        simp [empty]
      · have lower := GaussianSeedLayers.seed_multiplicity hm
        have upper := GaussianSeedLayers.seed_weight_upper (by omega : 0<a) hc hp eq
        have idpow : 2^a+1 = 4^m+1 := by rw [hval,pow_mul] <;> norm_num
        rw [idpow] at upper
        have H : 1 + 2*m.primeFactorsList.countP (fun l => decide (l%8=5 ∨ l%8=7)) ≤
            c.primeFactorsList.countP (fun p => p%3 == 2) + c.factorization 3 +
            (if 3 ∈ S then 1 else 0) := by
          change _ ≤ _ + E.card at upper
          omega
        exact (hK2 a S ha hao hcard hS hp eq m hm hval prime H).trans (le_max_right _ _)
    · exact (hK1 a S ha hao hcard hS hp eq twice).trans (le_max_left _ _)
  refine le_trans (b := (G ∪ E).card) ?_ ?_
  · apply Finset.card_le_card
    intro p h
    obtain ⟨hs,d,hd,hlt,ho,_,_,_,hit⟩ := Finset.mem_filter.mp h
    by_cases hr : p%3=2
    · exact Finset.mem_union_right G (Finset.mem_filter.mpr ⟨hs,hr⟩)
    · exact Finset.mem_union_left E (Finset.mem_filter.mpr ⟨hs,hr,d,hd,hlt,ho,hit⟩)
  · have hu := Finset.card_union_le G E
    split_ifs at ecard <;> omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R2
