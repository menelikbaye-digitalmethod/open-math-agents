import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2

/-!
# Binary exponents of balanced supports with fixed squareful odd core

Write a = 4l+2 and let c be the fixed odd core. A prime cube or prime fifth power never balances.
We bound a for every prime-square, prime-fourth-power and prime-fifth-power
core. The fourth-power case forces the repeated prime to be 5 and a = 18. Exactly two distinct direct starting primes can occur; Wall's example attains both, 7 and 19.
For any c coprime to 15, write U = ∏(1+p^e) and L = ∏(p−1)^e over p^e ∥ c.
If 249U < 250L, we prove 2^a < 249U. These also bound the number of
distinct pairs q, 2q−1 in the support with 2q−1 dividing 2^a+1.

We also exclude every nontrivial squareful core with at most 2^s divisors
whose prime factors are all at least 700s for some positive s.

We strip finite certificates of forced ordinary primes from arbitrary squareful
cores. Exceeding the capacity of any odd prime forbids a balance. A reduced
dyadic weight or abundance gap bounds the exponent independently of the
support. Three further tests cancel charges from fixed powers of 3 and 5.
The mixed core 225 never balances for a ≡ 2 mod 4.

The parent exponent reduction is due to dogaozden. The multiplicative
weight is from TexanJimBo's PR 59230, and the component and Mersenne-leaf
arguments build on futurum-dev's PR 65946, VestigeClub's PR 46557 and
adammcarter. We reuse the square, cube and fifth-power arguments in PR
70038. The known c = 5^4 example is due to Charles R. Wall (1975).
-/

namespace Erdos1052.AurifeuilleTower

lemma cast_F (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n - 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

lemma cast_G (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n + 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

/-- Norms preserve divisibility in the Gaussian integers. -/
lemma norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

theorem factor_dvd {n m : ℕ} (h : n ∣ m) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) :=
  norm_dvd (dvd_pow_sub_one_of_dvd h)

theorem other_factor_dvd (n k : ℕ) (hk : Odd k) : (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^(n * k)+1).norm.natAbs) := by
  apply norm_dvd
  simpa [pow_mul] using hk.add_dvd_pow_add_pow ((⟨1,1⟩ : GaussianInt) ^ n) (1 : GaussianInt)

theorem factor_pair {n : ℕ} (hn : Odd n) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) = 4 ^ n + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hshape : n = 2 * k + 1 := by omega
  have h4 : (⟨1,1⟩ : GaussianInt) ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
  have h2 : (⟨1,1⟩ : GaussianInt) ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
  have hprod : ((⟨1,1⟩ : GaussianInt) ^ n - 1) * ((⟨1,1⟩ : GaussianInt) ^ n + 1) = (⟨1,1⟩ : GaussianInt) ^ (4 * k) * (⟨1,1⟩ : GaussianInt) ^ 2 - 1 := by
    rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
    ring
  apply Int.ofNat_injective
  change (((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
  rw [hshape, pow_add, pow_mul]
  simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
  ring_nf
  rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
  have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
    change (((-4 : ℤ) : GaussianInt)^k).re = _
    rw [← Int.cast_pow, Zsqrtd.re_intCast]
  have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
    change (((-4 : ℤ) : GaussianInt)^k).im = _
    rw [← Int.cast_pow, Zsqrtd.im_intCast]
  rw [hreal, himag]
  ring

private lemma coordinates_of_odd_power (j : ℕ) :
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = -(2 : ℤ)^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
      show (⟨1,1⟩ : GaussianInt)^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
    simp only [mul_zero, neg_one_mul, zero_add, add_zero]
    rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp

/-- The two coherent Gaussian factors have the two opposite deviations from 2^m+1. -/
theorem opposite_deviations {m j : ℕ} (e : m=2*j+1) :
    ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) = 2^m+1+2^(j+1)) ∨
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) = 2^m+1+2^(j+1)) := by
  let x := (⟨1,1⟩ : GaussianInt)^m
  have hn : x.norm = (2:ℤ)^m := by
    change (Zsqrtd.normMonoidHom ((⟨1,1⟩ : GaussianInt)^m)) = _
    rw [map_pow, show Zsqrtd.normMonoidHom (⟨1,1⟩ : GaussianInt) = 2 by decide]
  have hf : ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) : ℤ) = x.norm + 1 - 2*x.re := by
    rw [cast_F]; change (x-1).norm = _
    simp [Zsqrtd.norm]
    ring
  have hg : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) : ℤ) = x.norm + 1 + 2*x.re := by
    rw [cast_G]; change (x+1).norm = _
    simp [Zsqrtd.norm]
    ring
  have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
    dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
  rw [hn] at hf hg
  push_cast at hf hg
  rcases signs with h | h
  · left; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith
  · right; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith

end Erdos1052.AurifeuilleTower

/- The following dyadic weight calculations are from @TexanJimBo, PR #59230, registered reduction
Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2. -/
namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight
namespace OMA.GaussianWeight
open Finset
open Erdos1052.AurifeuilleTower

private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]

end OMA.GaussianWeight

/- Primality obstruction for the chain 2^u(2^ℓ−1)+1. -/

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

namespace Erdos1052.GaussianChainObstruction

set_option maxRecDepth 8192 in
/-- Among the final six terms of the lower-conjugate chain, one is composite.
For odd l its penultimate term already has divisor 3. -/
theorem composite_near_top {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ l+1 ∧ l ≤ v+4 ∧ (Odd l → l ≤ v) ∧
      ¬(2^v*(2^l-1)+1).Prime := by
  by_cases small : l < 6
  · have tab : ∀ i : Fin 6, 2 ≤ i.val → ∃ v : Fin 7, 1 ≤ v.val ∧ v.val ≤ i.val+1 ∧
        i.val ≤ v.val+4 ∧ (Odd i.val → i.val ≤ v.val) ∧
        ¬(2^v.val*(2^i.val-1)+1).Prime := by decide
    obtain ⟨v,h⟩ := tab ⟨l,small⟩ hl
    exact ⟨v.val,h⟩
  by_cases twenty : 20 ∣ l
  · exact ⟨l,by omega,by omega,by omega,fun _ => le_rfl,
      multiple_of_five (by omega) ((by decide : 5∣20).trans twenty)⟩
  let k (r : ℕ) := if r%2=1 then 1 else if r=4 then 2 else if r=8 ∨ r=16 then 5 else 0
  let q (r : ℕ) := if r%2=1 then 3 else if r%4=2 then 5 else if r=12 then 41 else 11
  have tab : ∀ r : Fin 20, r.val≠0 → k r.val ≤ 5 ∧ 2 ≤ q r.val ∧ q r.val ≤ 41 ∧
      (r.val%2=1 → k r.val=1) ∧ (2 : ZMod (q r.val))^20=1 ∧
      (2 : ZMod (q r.val))^((r.val+21-k r.val)%20)*((2 : ZMod (q r.val))^r.val-1)+1=0 := by
    decide
  let r := l%20
  obtain ⟨kl,ql,qh,ko,period,zero⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩
    (fun h => twenty (Nat.dvd_of_mod_eq_zero h))
  change k r ≤ 5 at kl
  change 2 ≤ q r at ql
  change q r ≤ 41 at qh
  change r%2=1 → k r=1 at ko
  let v := l+1-k r
  have vm : v%20=(r+21-k r)%20 := by dsimp [v,r] at *; omega
  have reduce (i : ℕ) : (2:ZMod (q r))^i=(2:ZMod (q r))^(i%20) := by
    calc
      _ = (2:ZMod (q r))^(i%20+20*(i/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have dv : q r ∣ 2^v*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,reduce v,reduce l,vm]
    exact zero
  have pos : 2^6 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have lo := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos v)
  refine ⟨v,by simp only [v]; omega,by simp only [v]; omega,by simp only [v]; omega,?_,
    Nat.not_prime_of_dvd_of_lt dv ql (by norm_num at pos; omega)⟩
  intro odd
  have parity := Nat.odd_iff.mp odd
  have kr := ko (by dsimp [r]; omega)
  simp only [v]; omega

end Erdos1052.GaussianChainObstruction

/- Lower-conjugate descent from local divisibility and zero shift excess alone. -/
namespace OMA.LocalChainDescent
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)

/-- A prime in the core occurs strictly above each known composite, provided the
lower conjugate and the shifted simple primes in this descending chain are tight. -/
theorem above_composite {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1))
    {v : ℕ} (vpos : 1≤v) (vle : v≤l+1) (comp : ¬(2^v*(2^l-1)+1).Prime) :
    ∃ p∈c.primeFactors, ∃ u, v<u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  change ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 at cap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  have vlt : v<l+1 := lt_of_le_of_ne vle (fun eq => comp (eq ▸ root_pr))
  by_contra missing
  have off (u : ℕ) (hu : v<u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    exact dvd_mul_right ..
  have chain (u : ℕ) (hu : v≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (v<u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift (u+1) (by omega) (by omega) prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ (by omega)) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ (by omega)) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  exact comp (chain v le_rfl vle).1

/-- The near-top obstruction in its local form. -/
theorem local_witness {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1)) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ l≤u+3 ∧ (Odd l → u=l+1) ∧ p=2^u*(2^l-1)+1 := by
  obtain ⟨v,lo,hi,gap,odd,comp⟩ := Erdos1052.GaussianChainObstruction.composite_near_top hl
  obtain ⟨p,hp,u,uv,ul,repr⟩ := above_composite hl hc entry cap shift lo hi comp
  exact ⟨p,hp,u,by omega,ul,by omega,fun o => by have := odd o; omega,repr⟩

theorem entry_of_product {k c z : ℕ} {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (pz : z.Prime) (oz : Odd z) (src : z∣2^k*c*(∏p∈S,p)) : z∣c ∨ z∈S := by
  rcases pz.dvd_mul.mp src with hd | hd
  · rcases pz.dvd_mul.mp hd with ht | ht
    · have hz := pz.dvd_of_dvd_pow ht
      have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
      exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
    · exact Or.inl ht
  · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)

/-- Local descent inside a full flat balance. -/
theorem flat_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (prime : ∀p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by have := Nat.two_pow_pos l; omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have inc : R (l+1)∣(2^(4*l+2)+1)*U := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dv : z∣R (l+1)*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    apply entry_of_product prime pz oz
    rw [←flat]; exact dv.trans (Nat.mul_dvd_mul inc (dvd_refl _))
  obtain ⟨p,hp,u,lo,hi,_,_,repr⟩ := local_witness hl hc entry cap (fun _ _ _ h => shift _ h)
  exact ⟨p,hp,u,lo,hi,repr⟩

/-- A closed simple-prime component with a single tight lower root cannot
balance a power of two after l=1. -/
theorem pure_impossible {l : ℕ} (hl : 2≤l) {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (flat : (2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))=2^(2*l+1)*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) : False := by
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (dv : z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))) : z∣1 ∨ z∈S := by
    apply entry_of_product prime pz oz
    rwa [mul_one,←flat]
  obtain ⟨p,hp,_⟩ := local_witness hl (by decide : 0<1) entry cap (fun _ _ _ h => shift _ h)
  simp at hp

end OMA.LocalChainDescent

/- A finite prime-chain test for cores with no spare dyadic weight. -/
namespace OMA.TightCore
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime shift_bound le_weight_power)

-- Rounding bounds for the multiplicative seed, in the form of the merged PR 59230.
private theorem no_slack {a c U : ℕ} {S : Finset ℕ} (hc : 0<c) (hU : 0<U)
    (prime : ∀ p∈S, p.Prime) (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) : ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum ≤ a+1 ∧ ∀ p∈S, ((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p := by
  classical
  have budget := OMA.GaussianWeight.weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hc.ne' hU.ne' prime flat
  have seed : a+1 ≤ ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum := by
    have h := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 2^a+1≠0 by positivity)
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum≤a by omega)
    omega
  have cost : (∑p∈S,(((1+p).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 p))+(∑p∈S,Nat.clog 2 p)=∑p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p)
  refine ⟨by omega,fun p h => ?_⟩
  have one := Finset.single_le_sum (fun q (_ : q∈S) => Nat.zero_le (((1+q).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 q)) h
  have lower := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p
  omega

/-- If the allowed dyadic weight is exhausted, every admissible binary
exponent a=4l+2 with l≥2 gives a prime divisor of the fixed odd core of
the specific form 2^u(2^l−1)+1. This also applies after moving any
known finite set of simple primes into the fixed factors c and U. -/
theorem tight_core_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (hU : 0<U)
    (prime : ∀ p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  obtain ⟨seedcap,shift⟩ := no_slack hc hU prime flat tight
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have cap : ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 := by
    let G := 2^(2*l+1)+2^(l+1)+1
    have gt : 2^(2*l+1)<G := by dsimp [G]; omega
    have upper := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show G≠0 by omega)
    have bound : 2*l+2≤(G.primeFactorsList.map (Nat.clog 2)).sum := by
      by_contra! h
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show (G.primeFactorsList.map (Nat.clog 2)).sum≤2*l+1 by omega)
      omega
    have h := weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show R (l+1)≠0 by have := start (l+1); omega) (show G≠0 by omega)
    change ((R (l+1)*(2^(2*l+1)+2^(l+1)+1)).primeFactorsList.map (Nat.clog 2)).sum = ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum+(G.primeFactorsList.map (Nat.clog 2)).sum at h
    rw [pair] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (src : z ∣ (2^(4*l+2)+1)*U*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    rw [flat] at src
    rcases pz.dvd_mul.mp src with hd | hd
    · rcases pz.dvd_mul.mp hd with ht | ht
      · have hz := pz.dvd_of_dvd_pow ht
        have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
        exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
      · exact Or.inl ht
    · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  by_contra missing
  have off (u : ℕ) (hu : 2≤u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    rw [←pair]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have chain (u : ℕ) (hu : 1≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (2≤u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift _ prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ hu) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ hu) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  have bad := Erdos1052.GaussianChainObstruction.all_prime_iff.mp (fun u h1 h2 => (chain u h1 h2).1)
  omega

end OMA.TightCore

namespace OMA.TightCore
open Finset
open OMA.GaussianWeight

/-- All exponents a=2 mod 4 belong to a list determined by the fixed core
alone. The list contains at most two entries plus its distinct prime count. -/
theorem finite_exponent_list {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    a∈({2,6} : Finset ℕ) ∪ c.primeFactors.image
      (fun p => 4*Nat.log 2 (ordCompl[2] (p-1)+1)+2) := by
  classical
  let l := a/4
  have eq : a=4*l+2 := by dsimp [l]; omega
  by_cases small : l<2
  · apply Finset.mem_union_left
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · obtain ⟨p,hp,u,hu,_,he⟩ := tight_core_witness (l:=l) (by omega) hc hU prime (eq ▸ flat) tight
    have pos : 1 ≤ 2^l := Nat.one_le_pow l 2 (by decide)
    have evenPow : 2 ∣ 2^l := dvd_pow_self 2 (by omega)
    have nd : ¬2 ∣ 2^l-1 := by omega
    have op : ordCompl[2] (p-1)=2^l-1 := by
      rw [he,Nat.add_sub_cancel,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two nd]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨p,hp,by rw [op,Nat.sub_add_cancel pos,Nat.log_pow (by decide)]; omega⟩

/-- A simple numerical bound on the binary exponent in the same family. -/
theorem binary_exponent_cap {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) : a ≤ max 6 (4*Nat.log 2 (c+1)+2) := by
  have h := finite_exponent_list ha hc hU prime flat tight
  rcases Finset.mem_union.mp h with sm | bg
  · apply le_trans _ (le_max_left ..)
    simp only [Finset.mem_insert,Finset.mem_singleton] at sm
    omega
  · obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp bg
    apply le_trans _ (le_max_right ..)
    have hp := Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors pm)
    have pos := (Nat.prime_of_mem_primeFactors pm).two_le
    have odd_le := Nat.le_of_dvd (show 0<p-1 by omega) (Nat.ordCompl_dvd (p-1) 2)
    have hlog := Nat.log_mono_right (b:=2) (show ordCompl[2] (p-1)+1 ≤ c+1 by omega)
    omega

/-- Count direct roots with no restriction on order, multiplicative index,
distance to a dyadic endpoint, or the primality of any auxiliary cofactor. -/
theorem uncut_direct_count {a c U : ℕ} (ha : a%4=2) {S : Finset ℕ}
    (hc : 0<c) (hU : 0<U) (prime : ∀ p∈S,p.Prime)
    (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) :
    (S.filter (fun q => 2*q-1∈S ∧ 2*q-1∣2^a+1)).card ≤ max 6 (4*Nat.log 2 (c+1)+2) := by
  classical
  let T := S.filter (fun q => 2*q-1∈S ∧ 2*q-1∣2^a+1)
  have inc : Set.MapsTo (fun q : ℕ => 2*q-1) (T : Set ℕ) (2^a+1).primeFactors := by
    intro q h
    obtain ⟨_,hs,hd⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨prime _ hs,hd,by positivity⟩
  have count := Finset.card_le_card_of_injOn (s:=T) (t:=(2^a+1).primeFactors) (fun q : ℕ => 2*q-1) inc
    (fun q h r g e => by
      change 2*q-1=2*r-1 at e
      have := (prime _ (Finset.mem_filter.mp h).1).two_le
      have := (prime _ (Finset.mem_filter.mp g).1).two_le
      omega)
  have primprod := Nat.prod_primeFactors_dvd (2^a+1)
  have source := Nat.le_of_dvd (show 0<2^a+1 by positivity) primprod
  have lower : 2^(2^a+1).primeFactors.card ≤ ∏p∈(2^a+1).primeFactors,p := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' fun p h => (Nat.prime_of_mem_primeFactors h).two_le
  have pos : 2 ≤ 2^a := Nat.le_self_pow (by omega : a≠0) _
  have Nle : (2^a+1).primeFactors.card ≤ a := by
    by_contra! bad
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ (2^a+1).primeFactors.card by omega)
    rw [pow_succ] at lo
    omega
  exact count.trans (Nle.trans (binary_exponent_cap ha hc hU prime flat tight))

end OMA.TightCore

/- The dyadic component estimate is adapted from futurum-dev's proof in PR
65946. The forest traversal and balance are due to adammcarter; the component
construction and tail bound follow VestigeClub's PR 46557. We use the common
budget for a list of disjoint factors in dyadic intervals. -/
namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

end OMA.LayerBudget

/- The seed reachability relation is the construction of futurum-dev (PR 65946).
A component's complete nonordinary output divides the global exceptional budget.
The bound by total abundance suffices to determine its allocation for core 121. -/

namespace OMA.ElevenComponent
open Finset OMA.LayerBudget

/-- A component rooted at one factor of the left-hand seed. Its odd exception
is charged with at most the multiplicity of the global prime-power core. -/
theorem component_divisor {C D k p s : ℕ} {P : Finset ℕ}
    (pp : p.Prime) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠p)
    (balance : C*D*(∏q∈P,(q+1))=2^k*p^s*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t v : ℕ, v ≤ s ∧
      C*(∏q∈T,(q+1))=2^t*p^v*(∏q∈T,q) ∧
      C≤2^t*p^v ∧ 2^t*p^v*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣p^s) : q∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow dvd))
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉({p}:Finset ℕ) := by simpa using (ordinary q h).2.2
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*p^s*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*p^s*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*p^s*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,w,du,dw,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  obtain ⟨v,vs,rv⟩ := (Nat.dvd_prime_pow pp).mp dw
  rw [rt,rv] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*p^v*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,v,vs,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*p^v*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower

theorem gaussian_margins {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) :
    31*2^m ≤ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ≤ 33*2^m := by
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hp : 64≤(2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) large
  have mul := Nat.mul_le_mul_left (2^(l+1)) hp
  rw [←split] at mul
  have pos : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
  rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega

end OMA.ElevenComponent
namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent

/- Detaching the shifted prime-square core in the one-unit rounding case. -/

namespace OMA.SquareFirst
open Finset Erdos1052.AurifeuilleTower

/-- The core seed output must be dyadic. Its total output lies in
`(p², 5p²/4]`, which excludes both positive exceptional valuations. -/
theorem allocation {p b t v : ℕ} (low : 2^b<p) (high : p^2+1≤2*(2^b)^2)
    (vl : v≤2) (lo : p^2<2^t*p^v) (hi : 4*(2^t*p^v)≤5*p^2) :
    v=0 ∧ t=2*b+1 := by
  have dp : 0<(2:ℕ)^b := by positivity
  have pp : 0<p := by omega
  interval_cases v
  · norm_num at lo hi
    have k : (2:ℕ)^(2*b)=(2^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
    have K : (2:ℕ)^(2*b)<2^t := by rw [k]; exact (Nat.pow_lt_pow_left low (by decide : 2≠0)).trans lo
    have K' : 2^t<(2:ℕ)^(2*b+2) := by rw [pow_add,k]; norm_num; omega
    constructor
    · rfl
    · have a : 2*b<t := by
        by_contra! h
        exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) h)) K
      have c : t<2*b+2 := by
        by_contra! h
        exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) h)) K'
      omega
  · norm_num at lo hi
    have ratio : 5*p<8*2^b := by
      by_contra! h
      have sq := Nat.pow_le_pow_left h 2
      nlinarith only [sq,high]
    have pt : p<2^t := by rw [pow_two] at lo; exact Nat.lt_of_mul_lt_mul_right lo
    have bt : b<t := by
      by_contra! h
      have le := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have large := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1≤t)
    rw [pow_succ] at large
    have gap : 5*p<4*2^t := by omega
    have bad := Nat.mul_lt_mul_of_pos_right gap pp
    nlinarith only [bad,hi]
  · have tp : t≠0 := by rintro rfl; simp at lo
    have big : 2≤(2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤t)
    have bad := Nat.mul_le_mul_right (p^2) big
    nlinarith only [bad,hi,show 0<p^2 by positivity]

/-- Once 5 and 3 have been removed, the complete component generated by
`1+p²` absorbs neither copy of `p`. Cancel this component from the balance. -/
theorem detach {m p b : ℕ} {P : Finset ℕ} (pp : p.Prime) (oddm : Odd m) (mi : 2 ≤ m)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠p)
    (lo : 2^b<p) (hi : p^2+1≤2*(2^b)^2)
    (reduced : (p^2+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*p^2*(∏q∈P,q)) :
    ∃ Q ⊆ P, 2^(2*b+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈Q,(q+1))=2^(2*m-2)*p^2*(∏q∈Q,q) := by
  classical
  obtain ⟨T,sub,t,v,vl,eq,hlow,hhigh⟩ := OMA.ElevenComponent.component_divisor pp ordinary reduced
  have D : (2:ℕ)^(2*m) ≤ 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) := by
    have dv : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
      have h := other_factor_dvd 1 m oddm
      change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
      simpa using h
    have pair := factor_pair oddm
    rw [show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at pair
    have scale : 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
      calc _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*5) := by ring
           _ = _ := by rw [Nat.div_mul_cancel dv]
    omega
  have parent : (2:ℕ)^(2*m-2)*4=2^(2*m) := by
    change 2^(2*m-2)*2^2=_
    rw [←pow_add]; congr 1; omega
  have pos : 0<∏q∈P,q := Finset.prod_pos (fun q h => (ordinary q h).1.pos)
  have cap : 4*(2^t*p^v)≤5*p^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0<(2:ℕ)^(2*m) by positivity) pos)
    calc _ = (4*(2^t*p^v*(∏q∈P,q)))*2^(2*m) := by ring
         _ ≤ (4*((p^2+1)*(∏q∈P,(q+1))))*(5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))) :=
           Nat.mul_le_mul (Nat.mul_le_mul_left 4 hhigh) D
         _ = 5*4*((p^2+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))) := by ring
         _ = _ := by rw [reduced,←parent]; ring
  obtain ⟨rfl,rfl⟩ := allocation lo hi vl (by omega) cap
  simp only [pow_zero,mul_one] at eq
  refine ⟨P\T,Finset.sdiff_subset,?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at reduced
  have Tpos := Finset.prod_pos (s:=T) (fun q h => (ordinary q (sub h)).1.pos)
  apply Nat.eq_of_mul_eq_mul_left Tpos
  calc _ = ((p^2+1)*(∏q∈T,(q+1)))*(((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P\T,(q+1))) := by rw [eq]; ring
       _ = _ := by linear_combination reduced

end OMA.SquareFirst

/- Core 25 has an existing exponent cutoff in the project (aroth01).
This proof instead uses the Gaussian component and the 32/29 Mersenne-leaf
estimate of futurum-dev (PR 65946). -/

namespace OMA.FiveSquare
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget
open OMA.GaussianWeight (le_weight_power)

/-- No pure component omitting seven has abundance strictly between
32/29 and 4/3. The two alternatives distinguish membership of three. -/
theorem pure_gap {C t : ℕ} {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ q≠2) (off7 : 7∉Q)
    (E : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    29*(∏q∈Q,(q+1))≤32*(∏q∈Q,q) ∨ 4*(∏q∈Q,q)≤3*(∏q∈Q,(q+1)) := by
  classical
  by_cases three : 3∈Q
  · right
    rw [←mul_prod_erase Q (fun q=>q+1) three,←mul_prod_erase Q (fun q=>q) three]
    have h := Finset.prod_le_prod' (s:=Q.erase 3) (fun q _ => Nat.le_succ q)
    change (∏q∈Q.erase 3,q)≤∏q∈Q.erase 3,(q+1) at h
    omega
  left
  have fact : C*1*(∏q∈Q,(q+1))=2^t*1*(∏q∈Q,q) := by simpa using E
  have empty (q : ℕ) (p : q.Prime) (d : q∣1) : q∈(∅:Finset ℕ) := (p.not_dvd_one d).elim
  obtain ⟨step,_,unique,_,_,_,_,_⟩ := Generic.facts pr empty fact
  obtain ⟨L,sub,leaves,path⟩ := forest_leaves Q pr
    (fun r h q pq n2 d => step q pq n2 (by simp) r h d)
    (fun q h => unique q (pr q h).1 (pr q h).2 (by simp))
  have cap := leaf_bound (b:=3) (by decide) (by decide) L (by
    intro q h
    obtain ⟨pq,e,shape⟩ := leaves q h
    refine ⟨pq,?_,e,shape⟩
    by_contra! small
    have more := mersenne_small pq shape (by norm_num at small; omega)
    have hq := sub h
    have n3 : q≠3 := fun eq => three (eq ▸ hq)
    have n7 : q≠7 := fun eq => off7 (eq ▸ hq)
    norm_num at small
    omega)
  have h := path.trans cap
  rw [abundance (fun q h => (pr q h).1)] at h
  have pos : 0<((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos (fun q h => (pr q h).1.pos)
  have cap' : ((∏q∈Q,(q+1) : ℕ):ℚ)/((∏q∈Q,q : ℕ):ℚ) ≤ 32/29 := by norm_num at h ⊢; exact h
  have hh := (div_le_div_iff₀ pos (by norm_num : (0:ℚ)<29)).mp cap'
  exact_mod_cast (by linarith : (29:ℚ)*((∏q∈Q,(q+1) : ℕ):ℚ)≤32*((∏q∈Q,q : ℕ):ℚ))

private theorem reduced {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*26*(∏q∈S,(q+1))=2^(2*m+1)*5^2*(∏q∈S,q)) :
    ∃ P, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠5) ∧ 7∉P ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))=2^(2*m-4)*5*(∏q∈P,q) := by
  classical
  have om : Odd m := ⟨l,by omega⟩
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m om
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa using h
  have ker (q : ℕ) (pq : q.Prime) (d : q∣5^2) : q∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 5)).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,_,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have h13 := fixed 13 (by decide) (by decide) (by decide) (by decide)
  have h7 := step 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let B : Finset ℕ := {7,13}
  have sub : B⊆S := by
    intro q h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine ⟨S\B,fun q h=>⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2,
    fun eq=>off (eq ▸ sdiff_subset h)⟩,by simp [B],?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=112 := by decide
  have ps : ∏q∈B,q=91 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-4)*32 := by
    rw [show 2*m+1=(2*m-4)+5 by omega,pow_add]; rfl
  rw [pb,ps,←factor_pair om,eg,ep] at flat
  nlinarith only [flat]

end OMA.FiveSquare

namespace OMA.FiveSquare
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget
open OMA.GaussianWeight (le_weight_power)

private theorem alloc {m t v K : ℕ} (vle : v≤1)
    (low : 31*2^m≤160*K) (high : 160*K≤33*2^m) (lo : K≤2^t*5^v) (hi : 16*(2^t*5^v)≤25*K) :
    (v=0 ∧ m=t+2) ∨ (v=1 ∧ m=t+4) := by
  have pos : 0<(2:ℕ)^m := by positivity
  interval_cases v
  · left
    refine ⟨rfl,?_⟩
    norm_num at lo hi
    by_contra ne
    rcases lt_or_gt_of_ne ne with small|big
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ t+1)
      rw [pow_succ] at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t+3 ≤ m)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · right
    refine ⟨rfl,?_⟩
    norm_num at lo hi
    by_contra ne
    rcases lt_or_gt_of_ne ne with small|big
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ t+3)
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t+5 ≤ m)
      rw [pow_add] at ex
      norm_num at ex
      omega

theorem lower_pure_false {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) {Q : Finset ℕ}
    (prime : ∀q∈Q,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^m*(∏q∈Q,q)) : False := by
  have small := (OMA.ElevenComponent.gaussian_margins idx large).1
  have pos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component prime (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have amt := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at amt
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩
    · exact h
    · have positive : 0<(2:ℕ)^(l+1) := by positivity
      omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  apply OMA.LocalChainDescent.pure_impossible (by omega : 2≤l) prime _ w.le shift
  simpa only [Nat.add_comm 1] using eq

/-- Direct Gaussian proof of a uniform bound for the normalized five-square balance. -/
theorem bound {m : ℕ} (oddm : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*26*(∏q∈S,(q+1))=2^(2*m+1)*5^2*(∏q∈S,q)) : m≤11 := by
  classical
  obtain ⟨l,rep⟩ := oddm
  have idx : m=2*l+1 := by omega
  by_contra! big
  have large : 6≤l := by omega
  obtain ⟨P,ord,off7,red⟩ := reduced idx large pr off flat
  let K := (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5
  have Gfive : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m (show Odd m from ⟨l,by omega⟩)
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa using h
  have shape : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*K := (Nat.mul_div_cancel' Gfive).symm
  have two : 2^(2*m-4)*16=2^(2*m) := by
    change (2:ℕ)^(2*m-4)*2^4=_
    rw [←pow_add]; congr 1; omega
  have MM : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K) := by
    have h := factor_pair (show Odd m from ⟨l,by omega⟩)
    rw [shape,show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at h
    nlinarith only [h]
  have ppos := Finset.prod_pos (s:=P) (fun q h=>(ord q h).1.pos)
  have tot : 16*(∏q∈P,(q+1))≤25*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K))*(16*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ MM
         _ = 5*16*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))) := by dsimp [K]; ring
         _ = _ := by rw [red,←two]; ring
  have flipped : K*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs))*(∏q∈P,(q+1))=2^(2*m-4)*5^1*(∏q∈P,q) := by
    rw [pow_one,Nat.mul_comm K]; exact red
  obtain ⟨T,sub,t,v,vl,eq,lo,hi⟩ := OMA.ElevenComponent.component_divisor (by decide : Nat.Prime 5) ord flipped
  have cap : 16*(2^t*5^v)≤25*K := by
    apply Nat.le_of_mul_le_mul_right _ ppos
    calc _ = 16*(2^t*5^v*(∏q∈P,q)) := by ring
         _ ≤ 16*(K*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = K*(16*(∏q∈P,(q+1))) := by ring
         _ ≤ K*(25*(∏q∈P,q)) := Nat.mul_le_mul_left _ tot
         _ = _ := by ring
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have up := Nat.mul_le_mul_left (2^(l+1)) (Nat.pow_le_pow_right (by decide : 0<2) large)
  change 2^(l+1)*64≤2^(l+1)*2^l at up
  rw [←split] at up
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  have gm : 31*2^m≤160*K ∧ 160*K≤33*2^m := by
    rcases opposite_deviations idx with ⟨_,h⟩|⟨h,_⟩ <;> omega
  obtain ⟨rfl,et⟩ | ⟨rfl,et⟩ := alloc vl gm.1 gm.2 lo cap
  · simp only [pow_zero,mul_one] at eq
    have offT : 7∉T := fun h=>off7 (sub h)
    have gap := pure_gap (fun q h=>⟨(ord q (sub h)).1,(ord q (sub h)).2.1⟩) offT eq
    have tp := Finset.prod_pos (s:=T) (fun q h=>(ord q (sub h)).1.pos)
    have rel : (2:ℕ)^m=4*2^t := by rw [et,pow_add]; ring
    have lb := gm.1
    have ub := gm.2
    rw [rel] at lb ub
    rcases gap with small|big
    · have h : 29*2^t≤32*K := by
        apply Nat.le_of_mul_le_mul_right _ tp
        calc _ = K*(29*(∏q∈T,(q+1))) := by rw [Nat.mul_assoc,←eq]; ring
             _ ≤ K*(32*(∏q∈T,q)) := Nat.mul_le_mul_left _ small
             _ = _ := by ring
      omega
    · have h : 4*K≤3*2^t := by
        apply Nat.le_of_mul_le_mul_right _ tp
        calc _ = K*(4*(∏q∈T,q)) := by ring
             _ ≤ K*(3*(∏q∈T,(q+1))) := Nat.mul_le_mul_left _ big
             _ = _ := by rw [Nat.mul_assoc,←eq]; ring
      omega
  · simp only [pow_one] at eq
    have ex : (2:ℕ)^(2*m-4)=2^t*2^m := by rw [←pow_add]; congr 1; omega
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flipped
    rw [ex,pow_one] at flipped
    have tp : 0<(2^t*5)*(∏q∈T,q) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun q h=>(ord q (sub h)).1.pos))
    apply lower_pure_false idx large (fun q h => (ord q (Finset.sdiff_subset (t:=T) h)).1)
    apply Nat.eq_of_mul_eq_mul_left tp
    calc _ = (K*(∏q∈T,(q+1)))*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P\T,(q+1))) := by rw [eq]
         _ = _ := by linear_combination flipped

end OMA.FiveSquare

namespace OMA.FiveSquare
open Finset OMA.LayerBudget

/-- Removing the six remaining odd indices gives full exclusion. The
small-exponent contradictions are also covered by the earlier aroth01 result. -/
theorem exclude {m : ℕ} (oddm : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*26*(∏q∈S,(q+1))=2^(2*m+1)*5^2*(∏q∈S,q)) : False := by
  classical
  have cap := bound oddm pr off flat
  obtain ⟨l,rep⟩ := oddm
  have ker (q : ℕ) (pq : q.Prime) (d : q∣5^2) : q∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 5)).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,seed,uni,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have h13 := fixed 13 (by decide) (by decide) (by decide) (by decide)
  have h7 := step 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have no13 (d : 13∣4^m+1) : False := Generic.S_sq pr ker flat (by decide : Nat.Prime 13) (by decide) (by decide)
    ((Nat.mul_dvd_mul d (by decide : 13∣26)).mul_right _)
  have hl : l≤5 := by omega
  interval_cases l <;> subst m
  · have dvd : 16 ∣ (4^(2*0+1)+1)*26*(∏q∈S,(q+1)) := Nat.mul_dvd_mul
      (by decide : 2∣(4^(2*0+1)+1)*26) (Finset.dvd_prod_of_mem (fun q : ℕ=>q+1) h7)
    rw [flat,Nat.mul_assoc] at dvd
    have cop : Nat.Coprime 16 (5^2*(∏q∈S,q)) := by
      refine Nat.Coprime.mul_right (by decide) (Nat.Coprime.prod_right fun q h => ?_)
      exact ((Nat.coprime_primes Nat.prime_two (pr q h).1).mpr (Ne.symm (pr q h).2)).pow_left 4
    exact (by decide : ¬16∣8) (cop.dvd_of_dvd_mul_right dvd)
  · exact no13 (by decide)
  · have h41 := seed 41 (by decide) (by decide) (by decide) (by decide)
    have bad := uni 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide)
    omega
  · have h29 := seed 29 (by decide) (by decide) (by decide) (by decide)
    have h113 := seed 113 (by decide) (by decide) (by decide) (by decide)
    have bad := uni 3 (by decide) (by decide) (by decide) 29 h29 113 h113 (by decide) (by decide)
    omega
  · exact no13 (by decide)
  · have h2113 := seed 2113 (by norm_num1) (by decide) (by decide) (by decide)
    have bad := uni 7 (by decide) (by decide) (by decide) 13 h13 2113 h2113 (by decide) (by decide)
    omega

end OMA.FiveSquare

/- Forced removal of five and three from the simple support of a square-core
balance, and the dyadic interval for the unique exceptional prime. -/
namespace OMA.SquareStart
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

theorem forced_pair {p m : ℕ} (om : Odd m) (mi : 2 ≤ m) (pp : p.Prime) (p3 : p≠3) (p5 : p≠5)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime) (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^2+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^2*(∏q∈S,q)) :
    ∃ P⊆S, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠p) ∧
      (p^2+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*p^2*(∏q∈P,q) := by
  classical
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have d := other_factor_dvd (n:=1) (k:=m) om
    have g1 : (((⟨1,1⟩ : GaussianInt)^1+1).norm.natAbs)=5 := by decide
    simpa only [g1,one_mul] using d
  have pair := factor_pair om
  have force (q : ℕ) (pq : q.Prime) (n2 : q≠2) (diff : q≠p)
      (hd : q∣(4^m+1)*(p^2+1)*(∏x∈S,(x+1))) : q∈S := by
    rw [flat] at hd
    rcases pq.dvd_mul.mp hd with h | h
    · rcases pq.dvd_mul.mp h with h | h
      · exact (n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h))).elim
      · exact (diff ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow h))).elim
    · obtain ⟨t,ht,d⟩ := (pq.prime.dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pq (pr t ht)).mp d]
  have h5 : 5∈S := force 5 (by decide) (by decide) (Ne.symm p5)
    (((pair ▸ five.mul_left ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs))).mul_right _).mul_right _)
  have h3 : 3∈S := force 3 (by decide) (by decide) (Ne.symm p3)
    (((by decide : 3∣5+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) h5)).mul_left _)
  let B : Finset ℕ := {3,5}
  have sub : B⊆S := by
    intro x h
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine ⟨S\B,Finset.sdiff_subset,fun q h => ⟨pr q (Finset.sdiff_subset h),
    off2 q (Finset.sdiff_subset h),fun e => offp (e ▸ Finset.sdiff_subset h)⟩,?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=24 := by decide
  have ps : ∏q∈B,q=15 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-2)*8 := by
    rw [show 2*m+1=(2*m-2)+3 by omega,pow_add]; rfl
  rw [pb,ps,←pair,eg,ep] at flat
  nlinarith only [flat]

/-- Any square core whose divisor sum has lost dyadic weight lies below
twice the previous dyadic square. -/
theorem interval {p : ℕ} (pp : p.Prime) (loss : ((p^2+1).primeFactorsList.map (Nat.clog 2)).sum<((p^2).primeFactorsList.map (Nat.clog 2)).sum) :
    let b := Nat.clog 2 p-1
    2^b<p ∧ p^2+1 ≤ 2*(2^b)^2 := by
  let b := Nat.clog 2 p-1
  have kpos : 0<Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using pp.one_lt)
  have wk : ((p^2).primeFactorsList.map (Nat.clog 2)).sum=2*Nat.clog 2 p := by
    rw [pow_two,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) pp.ne_zero pp.ne_zero,weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) pp]; omega
  have h := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (show p^2+1≠0 by positivity)
  refine ⟨Nat.pow_pred_clog_lt_self (by decide) pp.one_lt,h.trans ?_⟩
  rw [←pow_mul, ←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  omega

end OMA.SquareStart

/- After the fixed-source component has spent its dyadic allocation, the
remaining Gaussian component cannot absorb either copy of the exceptional prime. -/
namespace OMA.SquareComponentFinish
open Finset OMA.GaussianWeight Erdos1052.AurifeuilleTower

private theorem below_impossible {m l A0 t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤A0+2^(l+1)) (lo : A0≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

/-- Integer allocation with an explicit tolerance valid for all sizes of the exceptional prime. -/
theorem allocation {l m b p A0 t v : ℕ} (idx : m=2*l+1) (lg : 6≤l) (span : 2*b+1≤l)
    (pbig : 2^b<p) (psq : p^2+1≤2^(2*b+1)) (vl : v≤2)
    (gap : 2^m+1≤A0+2^(l+1)) (close : 32*A0≤33*2^m)
    (lo : A0≤2^t*p^v) (hi : 8*(2^b)^2*(2^t*p^v) ≤ 5*p^2*A0) : v=0 ∧ t=m := by
  let A := 2^b
  have pp : 0<p := lt_of_le_of_lt (Nat.zero_le _) pbig
  have ap : 0<A := by dsimp [A]; positivity
  have denom : 2^(2*b+1)=2*A^2 := by rw [pow_succ,pow_mul']; dsimp [A]; ring
  rw [denom] at psq
  have p3 : 2*p≤3*A := by
    by_contra! no
    have := Nat.pow_lt_pow_left no (by decide : 2≠0)
    nlinarith only [this,psq]
  have weight : 256*A^2*(2^t*p^v)≤165*p^2*2^m := calc
    _ = 32*(8*(2^b)^2*(2^t*p^v)) := by dsimp [A]; ring
    _ ≤ 32*(5*p^2*A0) := Nat.mul_le_mul_left _ hi
    _ = 5*p^2*(32*A0) := by ring
    _ ≤ 5*p^2*(33*2^m) := Nat.mul_le_mul_left _ close
    _ = _ := by ring
  interval_cases v
  · simp only [pow_zero,mul_one] at lo weight
    have tt := below_impossible (d:=1) idx (by omega) gap (by simpa using lo : A0≤2^t*1) (by decide)
    refine ⟨rfl,le_antisymm ?_ (by omega)⟩
    by_contra! greater
    have raised := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1≤t)
    rw [pow_succ] at raised
    have xs := Nat.mul_le_mul_right (165*2^m) psq
    have ys := Nat.mul_le_mul_left (256*A^2) raised
    have pos : 0<A^2*2^m := by positivity
    nlinarith only [weight,xs,ys,pos]
  · simp only [pow_one] at lo weight
    have small : p<2^(b+1) := by rw [pow_succ]; change p<A*2; omega
    have tt := below_impossible idx (show b+1≤l by omega) gap lo small
    have raised := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤t+b)
    rw [pow_add] at raised
    change 2^m≤2^t*A at raised
    have upper := Nat.mul_le_mul_left (165*p^2) raised
    have bad := Nat.mul_lt_mul_of_pos_right (show 165*p<256*A by omega) (show 0<p*2^t*A by positivity)
    exfalso
    nlinarith only [weight,upper,bad]
  · have small : p^2<2^(2*b+1) := by omega
    have tt := below_impossible idx span gap lo small
    have raised := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤t+2*b)
    rw [pow_add,pow_mul'] at raised
    change 2^m≤2^t*A^2 at raised
    have upper := Nat.mul_le_mul_left (165*p^2) raised
    have pos : 0<A^2*2^t*p^2 := by positivity
    exfalso
    nlinarith only [weight,upper,pos]

/-- The residual identity after removing the fixed-source component and the
3,5 branch is impossible once 2b+1≤l and l≥6. -/
theorem reduced_impossible {l m b p : ℕ} (idx : m=2*l+1) (lg : 6≤l) (span : 2*b+1≤l)
    (prime : p.Prime) (pbig : 2^b<p) (psq : p^2+1≤2^(2*b+1)) {P : Finset ℕ}
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠p)
    (reduced : 2^(2*b+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*p^2*(∏q∈P,q)) : False := by
  have odd : Odd m := ⟨l,by omega⟩
  have g5 : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have d := other_factor_dvd (n:=1) (k:=m) odd
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at d; simpa only [one_mul] using d
  have feq := factor_pair odd
  rw [show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at feq
  have cmp : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) := by
    have e : 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
      calc _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*5) := by ring
           _ = _ := by rw [Nat.div_mul_cancel g5]
    omega
  have bpow : 2^(2*b+1)=2*(2^b)^2 := by rw [pow_succ,pow_mul']; ring
  have cut : 2^(2*m-2)*4=2^(2*m) := by
    change 2^(2*m-2)*2^2=_
    rw [←pow_add]; congr 1; omega
  have whole : 8*(2^b)^2*(∏q∈P,(q+1))≤5*p^2*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)))*(8*(2^b)^2*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ cmp
         _ = 20*(2^(2*b+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))) := by rw [bpow]; ring
         _ = _ := by rw [reduced,←cut]; ring
  have perm : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(2^(2*b+1)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*p^2*(∏q∈P,q) := by
    rw [←reduced]; ring
  obtain ⟨T,ts,t,v,vl,eq,lo,hi⟩ := OMA.ElevenComponent.component_divisor prime ordinary perm
  have rem : 8*(2^b)^2*(2^t*p^v)≤5*p^2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by
    have positive : 0<∏q∈P,q := Finset.prod_pos (fun q h => (ordinary q h).1.pos)
    apply Nat.le_of_mul_le_mul_right _ positive
    calc _ = 8*(2^b)^2*(2^t*p^v*(∏q∈P,q)) := by ring
         _ ≤ 8*(2^b)^2*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(8*(2^b)^2*(∏q∈P,(q+1))) := by ring
         _ ≤ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(5*p^2*(∏q∈P,q)) := Nat.mul_le_mul_left _ whole
         _ = _ := by ring
  obtain ⟨lower,upper⟩ := OMA.ElevenComponent.gaussian_margins idx lg
  have positive_l := Nat.two_pow_pos l
  have delta : 2^m+1 ≤ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1) := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  obtain ⟨rfl,rfl⟩ := allocation idx lg span pbig psq vl delta upper lo rem
  simp only [pow_zero,mul_one] at eq
  have tp (q : ℕ) (h : q∈T) := (ordinary q (ts h)).1
  have zpos : 0<(2:ℕ)^t := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^t<2*(((⟨1,1⟩ : GaussianInt)^t-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^t-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^t-1).norm.natAbs)+2^(l+1)=2^t+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^t=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^t-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift

end OMA.SquareComponentFinish

/- Uniform exponent bounds for a single repeated odd prime of exponent two. -/
namespace OMA.SquareCore
open Finset OMA.GaussianWeight
open Erdos1052.AurifeuilleTower

theorem three_impossible {m : ℕ} (om : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime)
    (flat : (4^m+1)*(3^2+1)*(∏q∈S,(q+1))=2^(2*m+1)*3^2*(∏q∈S,q)) : False := by
  classical
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have d : 5^2∣2^(2*m+1)*3^2*(∏q∈S,q) := flat ▸ (Nat.mul_dvd_mul five (by decide : 5∣3^2+1)).mul_right _
  have cop : (5^2).Coprime (2^(2*m+1)*3^2) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right ((by decide : Nat.Coprime 5 2).pow_right _) (by decide)
  have spr : Squarefree (∏q∈S,q) := by
    clear d flat
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q T nq ih =>
      rw [Finset.prod_insert nq]
      have qpr := pr q (Finset.mem_insert_self ..)
      have diff : q.Coprime (∏r∈T,r) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
        (Nat.coprime_primes qpr (pr r (Finset.mem_insert_of_mem hr))).mpr (fun eq => nq (eq ▸ hr)))
      exact (Nat.squarefree_mul diff).mpr ⟨qpr.squarefree,ih (fun r h => pr r (Finset.mem_insert_of_mem h))⟩
  exact ((Nat.squarefree_iff_prime_squarefree.mp spr) 5 (by decide)) (cop.dvd_of_dvd_mul_left d)

/-- With a prime-square odd core (p≥7), the entire exponent is bounded using
only p, including an unrestricted prime odd index. -/
theorem large_prime {m p : ℕ} (om : Odd m) (pp : p.Prime) (p7 : 7≤p) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime) (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^2+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^2*(∏q∈S,q)) :
    2*m ≤ max (4*Nat.log 2 (p^2+1)+2) (max 22 (8*Nat.clog 2 p+2)) := by
  obtain ⟨l,hl⟩ := om
  have idx : m=2*l+1 := by omega
  have oddm : Odd m := ⟨l,by omega⟩
  by_cases tight : ((p^2).primeFactorsList.map (Nat.clog 2)).sum ≤ ((p^2+1).primeFactorsList.map (Nat.clog 2)).sum
  · have conv : 2^(2*m)=4^m := by rw [pow_mul]; rfl
    have pos : 0<p^2 := pow_pos pp.pos _
    have cap := OMA.TightCore.binary_exponent_cap (a:=2*m) (by omega) pos (by positivity : 0<p^2+1) pr
      (by simpa only [conv,Nat.add_comm 1] using flat) tight
    omega
  let b := Nat.clog 2 p-1
  have ⟨lo,hi⟩ := OMA.SquareStart.interval pp (Nat.lt_of_not_ge tight)
  by_cases lg : 6≤l
  · by_cases span : 2*b+1≤l
    · obtain ⟨P,_,ord,eq⟩ := OMA.SquareStart.forced_pair oddm (by omega) pp (by omega) (by omega) pr off2 offp flat
      obtain ⟨Q,sub,qeq⟩ := OMA.SquareFirst.detach pp oddm (by omega) ord lo hi eq
      have pw : 2^(2*b+1)=2*(2^b)^2 := by rw [pow_succ,pow_mul']; ring
      exact False.elim (OMA.SquareComponentFinish.reduced_impossible idx lg span pp lo (pw ▸ hi)
        (fun q h => ord q (sub h)) qeq)
    · dsimp only [b] at span
      omega
  · omega

/-- Uniform logarithmic bound for every odd prime-square core, including
both possible Gaussian signs and every prime or composite index. -/
theorem exponent_bound {m p : ℕ} (om : Odd m) (pp : p.Prime) (op : Odd p) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime) (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^2+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^2*(∏q∈S,q)) :
    2*m ≤ 8*Nat.clog 2 p+2 := by
  by_cases h3 : p=3
  · subst p; exact (three_impossible om pr flat).elim
  by_cases h5 : p=5
  · subst p; exact (OMA.FiveSquare.exclude om (fun q h => ⟨pr q h,off2 q h⟩) offp flat).elim
  have lg : 7≤p := by have := pp.two_le; have := Nat.odd_iff.mp op; omega
  have res := large_prime om pp lg pr off2 offp flat
  have ne : ¬ p=2^Nat.clog 2 p := by
    intro e
    have kp : 0<Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using pp.one_lt)
    have d := dvd_pow_self 2 kp.ne'
    rw [←e] at d
    have := Nat.odd_iff.mp op
    omega
  have major := Nat.le_pow_clog (by decide : 1<2) p
  have up : p<2^Nat.clog 2 p := by omega
  have su := Nat.pow_lt_pow_left up (by decide : 2≠0)
  have sq : p^2+1≤2^(2*Nat.clog 2 p) := by rw [Nat.mul_comm 2 _,pow_mul]; omega
  have hlog := Nat.log_mono_right (b:=2) sq
  rw [Nat.log_pow (by decide : 1<2)] at hlog
  have k3 : 2<Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by norm_num; omega)
  omega

end OMA.SquareCore

/- Tight core balance when all odd prime divisors of the nominal fixed core
already occur in the support of the shifts. -/
namespace OMA.ReinsertedCore
open Finset OMA.GaussianWeight

-- Rounding bounds for the multiplicative seed, in the form of the merged PR 59230.
private theorem no_slack {a c U : ℕ} {S : Finset ℕ} (hc : 0<c) (hU : 0<U)
    (prime : ∀ p∈S, p.Prime) (flat : (2^a+1)*U*(∏p∈S,(1+p))=2^(a+1)*c*(∏p∈S,p))
    (tight : (c.primeFactorsList.map (Nat.clog 2)).sum ≤ (U.primeFactorsList.map (Nat.clog 2)).sum) : ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum ≤ a+1 ∧ ∀ p∈S, ((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p := by
  classical
  have budget := OMA.GaussianWeight.weight_balance (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) hc.ne' hU.ne' prime flat
  have seed : a+1 ≤ ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum := by
    have h := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show 2^a+1≠0 by positivity)
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show ((2^a+1).primeFactorsList.map (Nat.clog 2)).sum≤a by omega)
    omega
  have cost : (∑p∈S,(((1+p).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 p))+(∑p∈S,Nat.clog 2 p)=∑p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p)
  refine ⟨by omega,fun p h => ?_⟩
  have one := Finset.single_le_sum (fun q (_ : q∈S) => Nat.zero_le (((1+q).primeFactorsList.map (Nat.clog 2)).sum-Nat.clog 2 q)) h
  have lower := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) p
  omega

/-- All represented core factors permit the lower-prime chain to continue;
the only binary exponents left are two and six. -/
theorem short {a c V : ℕ} (ha : a%4=2) (hc : 0<c) (hV : 0<V) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime) (covered : ∀q,q.Prime → q∣c → q∈S)
    (flat : (2^a+1)*V*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) (tight : (c.primeFactorsList.map (Nat.clog 2)).sum≤(V.primeFactorsList.map (Nat.clog 2)).sum) :
    a=2 ∨ a=6 := by
  classical
  let l := a/4
  have rep : a=4*l+2 := by dsimp [l]; omega
  by_contra! hsmall
  have hl : 2≤l := by omega
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  obtain ⟨seedcap,shift⟩ := no_slack hc hV pr flat tight
  rw [rep] at flat seedcap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have cap : ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 := by
    let G := 2^(2*l+1)+2^(l+1)+1
    have gt : 2^(2*l+1)<G := by dsimp [G]; omega
    have upper := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show G≠0 by omega)
    have bound : 2*l+2≤(G.primeFactorsList.map (Nat.clog 2)).sum := by
      by_contra! h
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show (G.primeFactorsList.map (Nat.clog 2)).sum≤2*l+1 by omega)
      omega
    have h := weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (show R (l+1)≠0 by have := start (l+1); omega) (show G≠0 by omega)
    change ((R (l+1)*(2^(2*l+1)+2^(l+1)+1)).primeFactorsList.map (Nat.clog 2)).sum = ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum+(G.primeFactorsList.map (Nat.clog 2)).sum at h
    rw [pair] at h
    omega
  have rr : R (l+1)∣(2^(4*l+2)+1)*V := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dvd : z∣R (l+1)*(∏q∈S,(1+q))) :
      z∣1 ∨ z∈S := by
    right
    have all := dvd.trans (Nat.mul_dvd_mul rr (dvd_refl (∏q∈S,(1+q))))
    rw [flat] at all
    rcases pz.dvd_mul.mp all with first|ps
    · rcases pz.dvd_mul.mp first with pw|dv
      · have two := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp (pz.dvd_of_dvd_pow pw)
        exact ((Nat.not_even_iff_odd.mpr oz) (two ▸ (by decide))).elim
      · exact covered z pz dv
    · obtain ⟨q,hq,d⟩ := (pz.prime.dvd_finsetProd_iff _).mp ps
      exact ((Nat.prime_dvd_prime_iff_eq pz (pr q hq)).mp d).symm ▸ hq
  obtain ⟨q,hq,_⟩ := OMA.LocalChainDescent.local_witness hl (by decide : 0<1)
    entry cap (fun _ _ _ h => shift _ h)
  simp at hq

end OMA.ReinsertedCore

/- Allocation of an arbitrary fixed odd factor. The reachability construction
is adapted from futurum-dev's component theorem (upstream PR 65946). -/
namespace OMA.GeneralComponent
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower

/-- The part of the exceptional core contained in any component divides c. -/
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

/-- A lower Gaussian margin prevents the allocation from rounding down to
a smaller dyadic multiple of d. -/
theorem no_lower {m l H t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤H+2^(l+1)) (lo : H≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

theorem allocation_at {m l H t d c U : ℕ} (idx : m=2*l+1) (lg : 6≤l) (hc : 0<c) (cu : c≤U)
    (span : 16*c^2≤2^l) (div : d∣c)
    (avoid : 1<d → 5*c*2^(Nat.log 2 d)<4*U*d)
    (low : 2^m+1 ≤ H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^t*d) (hi : 4*U*(2^t*d)≤5*c*H) : d=1 ∧ t=m := by
  have dn : d≠0 := fun e => by simp [e] at div; omega
  have dc := Nat.le_of_dvd hc div
  let k := Nat.log 2 d
  have ph : 2^k≤d := Nat.pow_log_le_self 2 dn
  have strict : d<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : 2^(k+1) ≤ 2^l := by
    rw [pow_succ]
    have cc := Nat.mul_le_mul_left c (show 1≤c by omega)
    nlinarith only [ph,dc,span,cc]
  have kl : k+1≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have tt := no_lower idx kl low lo strict
  have compare := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤t+k)
  rw [pow_add] at compare
  have frac : 2^m ≤ 2^t*c := compare.trans (Nat.mul_le_mul_left _ (ph.trans dc))
  have split : 2^m=2^l*2^(l+1) := by rw [←pow_add]; congr 1; omega
  have tp := Nat.two_pow_pos (l+1)
  have comp : 5*c*(2^(l+1)+1)<2^t := by
    by_contra! neg
    rw [split] at frac
    have h := Nat.mul_le_mul_right c neg
    have z := Nat.mul_le_mul_right (2^(l+1)) span
    have cb : c^2≤c^2*2^(l+1) := Nat.le_mul_of_pos_right _ tp
    have cp : 0<c^2 := by positivity
    nlinarith only [frac,h,z,cb,cp]
  have one : d=1 := by
    by_contra ne
    have raw := avoid (by omega)
    change 5*c*2^k<4*U*d at raw
    have lower := Nat.mul_le_mul_left (2^t) (show 5*c*2^k+1≤4*U*d by omega)
    have weight := Nat.mul_le_mul_left (5*c) compare
    have top := Nat.mul_le_mul_left (5*c) high
    nlinarith only [lower,weight,top,hi,comp]
  subst d
  simp only [mul_one] at lo hi
  have mt := no_lower (d:=1) idx (by omega) low (by simpa using lo : H≤2^t*1) (by decide)
  refine ⟨rfl,le_antisymm ?_ (by omega)⟩
  by_contra! gt
  have twice := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1≤t)
  rw [pow_succ] at twice
  have fixed := Nat.mul_le_mul_right (4*2^t) cu
  have scaled := Nat.mul_le_mul_left (4*c) twice
  have top := Nat.mul_le_mul_left (5*c) high
  have lp : 64≤2^l := Nat.pow_le_pow_right (by decide : 0<2) lg
  have x := Nat.mul_le_mul_right (2^(l+1)) lp
  rw [←split] at x
  have wide := Nat.mul_le_mul_left c x
  have cp := Nat.le_mul_of_pos_right c tp
  nlinarith only [fixed,scaled,top,hi,wide,cp,hc]

theorem allocation {m l H t d c U : ℕ} (idx : m=2*l+1) (lg : 6≤l) (hc : 0<c) (cu : c≤U)
    (span : 16*c^2≤2^l) (div : d∣c)
    (avoid : ∀ x, x∣c → 1<x → 5*c*2^(Nat.log 2 x)<4*U*x)
    (low : 2^m+1 ≤ H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^t*d) (hi : 4*U*(2^t*d)≤5*c*H) : d=1 ∧ t=m :=
  allocation_at idx lg hc cu span div (avoid d div) low high lo hi

/-- The remaining product of simple abundances admits a fixed rational bound. -/
theorem residual_abundance {m l c U : ℕ} (idx : m=2*l+1) {P : Finset ℕ}
    (balance : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q)) :
    4*U*(∏q∈P,(q+1))≤5*c*(∏q∈P,q) := by
  have odd : Odd m := ⟨l,by omega⟩
  have g5 : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have d := other_factor_dvd (n:=1) (k:=m) odd
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at d; simpa only [one_mul] using d
  have pair := factor_pair odd
  rw [show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at pair
  have cmp : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) := by
    have e : 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
      calc _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*5) := by ring
           _ = _ := by rw [Nat.div_mul_cancel g5]
    omega
  have cut : 2^(2*m-2)*4=2^(2*m) := by
    change 2^(2*m-2)*2^2=_
    rw [←pow_add]; congr 1; omega
  have whole : 4*U*(∏q∈P,(q+1))≤5*c*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)))*(4*U*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ cmp
         _ = 20*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))) := by ring
         _ = _ := by rw [balance,←cut]; ring
  exact whole

/-- A Gaussian component whose only output is exactly 2^m is impossible. -/
theorem F_pure_impossible {m l : ℕ} (idx : m=2*l+1) (lg : 6≤l) {T : Finset ℕ}
    (tp : ∀q∈T,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) : False := by
  have lower := (OMA.ElevenComponent.gaussian_margins idx lg).1
  have pos_l := Nat.two_pow_pos l
  have zpos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift

/-- The normalized divisor condition excludes every sufficiently large odd
index in the balance after the compulsory primes 3 and 5 have been removed. -/
theorem residual_impossible {m l c U : ℕ} (idx : m=2*l+1) (lg : 6≤l) (hc : 0<c) (cu : c≤U)
    (span : 16*c^2≤2^l) (avoid : ∀d, d∣c → 1<d → 5*c*2^(Nat.log 2 d)<4*U*d)
    {P : Finset ℕ} (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q)) : False := by
  have whole := residual_abundance idx balance
  have perm : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U)*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q) := by rw [←balance]; ring
  obtain ⟨T,ts,t,d,div,eq,lo,hi⟩ := component_divisor hc ordinary perm
  have rem : 4*U*(2^t*d)≤5*c*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by
    have positive : 0<∏q∈P,q := Finset.prod_pos (fun q h => (ordinary q h).1.pos)
    apply Nat.le_of_mul_le_mul_right _ positive
    calc _ = 4*U*(2^t*d*(∏q∈P,q)) := by ring
         _ ≤ 4*U*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(4*U*(∏q∈P,(q+1))) := by ring
         _ ≤ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(5*c*(∏q∈P,q)) := Nat.mul_le_mul_left _ whole
         _ = _ := by ring
  have positive_l := Nat.two_pow_pos l
  have low : 2^m+1≤(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1) := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have high : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤2^m+2^(l+1)+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  obtain ⟨rfl,rfl⟩ := allocation idx lg hc cu span div avoid low high lo rem
  rw [mul_one] at eq
  exact F_pure_impossible idx lg (fun q h => (ordinary q (ts h)).1) eq

/-- Extract the compulsory simple prime 5 and its successor 3. -/
theorem strip {m l c U : ℕ} (idx : m=2*l+1) (cop : c.Coprime 15) {S : Finset ℕ}
    (ordinary : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    ∃P⊆S, (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q) := by
  classical
  have odd : Odd m := ⟨l,by omega⟩
  have g5 : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have d := other_factor_dvd (n:=1) (k:=m) odd
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at d; simpa only [one_mul] using d
  have pair := factor_pair odd
  have force {q : ℕ} (pq : q.Prime) (two : q≠2) (clean : ¬q∣c)
      (hd : q∣(4^m+1)*U*(∏q∈S,(q+1))) : q∈S := by
    rw [flat] at hd
    rcases pq.dvd_mul.mp hd with f | g
    · rcases pq.dvd_mul.mp f with h | h
      · exact (two ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h))).elim
      · exact (clean h).elim
    · obtain ⟨r,hr,dd⟩ := (pq.prime.dvd_finsetProd_iff _).mp g
      rwa [(Nat.prime_dvd_prime_iff_eq pq (ordinary r hr).1).mp dd]
  have off3 : ¬3∣c := fun h => by have := Nat.dvd_gcd h (by decide : 3∣15); rw [cop.gcd_eq_one] at this; omega
  have off5 : ¬5∣c := fun h => by have := Nat.dvd_gcd h (by decide : 5∣15); rw [cop.gcd_eq_one] at this; omega
  have s5 := force (q:=5) (by decide) (by decide) off5 (((pair ▸ g5.mul_left ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs))).mul_right _).mul_right _)
  have s3 := force (q:=3) (by decide) (by decide) off3
    (((by decide : 3∣5+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) s5)).mul_left _)
  let B : Finset ℕ := {3,5}
  have sub : B ⊆ S := by
    intro x h; simp only [B,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  refine ⟨S\B,Finset.sdiff_subset,?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  change (4^m+1)*U*((∏q∈S\B,(q+1))*(∏q∈B,(q+1)))=2^(2*m+1)*c*((∏q∈S\B,q)*(∏q∈B,q)) at flat
  have pb : (∏q∈B,(q+1))=24 := by decide
  have ps : (∏q∈B,q)=15 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' g5).symm
  have ep : 2^(2*m+1)=2^(2*m-2)*8 := by rw [show 2*m+1=(2*m-2)+3 by omega,pow_add]; rfl
  rw [pb,ps,←pair,eg,ep] at flat
  nlinarith only [flat]

/-- A uniform exponent bound for any fixed core satisfying the normalized
divisor condition. The shifts at 3 and 5 are extracted from the full balance. -/
theorem flat_bound {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    (avoid : ∀d, d∣c → 1<d → 5*c*2^(Nat.log 2 d)<4*U*d) {S : Finset ℕ}
    (ordinary : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    l < max 6 (Nat.clog 2 (16*c^2)) := by
  classical
  by_contra! capFail
  have lg : 6≤l := le_trans (le_max_left ..) capFail
  have span := (Nat.le_pow_clog (by decide : 1<2) (16*c^2)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) ((le_max_right ..).trans capFail))
  obtain ⟨P,sub,eq⟩ := strip idx cop ordinary flat
  exact residual_impossible idx lg hc cu span avoid (fun q h => ordinary q (sub h)) eq

end OMA.GeneralComponent

/- Test fixed-source allocations before the variable Gaussian component. -/
namespace OMA.GeneralComponent
open Finset Erdos1052.AurifeuilleTower

/-- Detaching the component rooted at U gives a smaller exceptional divisor
and a dyadic fixed source. Both outputs satisfy fixed finite bounds. -/
theorem detach_fixed {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) {P : Finset ℕ}
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q)) :
    ∃e, e∣c ∧ ∃s, U≤2^s*e ∧ 4*(2^s*e)≤5*c ∧ c/e≤2^s ∧ ∃Q⊆P,
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*2^s*(∏q∈Q,(q+1))=2^(2*m-2)*(c/e)*(∏q∈Q,q) := by
  classical
  have perm : U*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q) := by rw [←balance]; ring
  obtain ⟨T,ts,s,e,ed,eq,lo,hi⟩ := component_divisor hc ordinary perm
  have whole := residual_abundance idx balance
  have ppos : 0<∏q∈P,q := Finset.prod_pos fun q h => (ordinary q h).1.pos
  have tpos : 0<∏q∈T,q := Finset.prod_pos fun q h => (ordinary q (ts h)).1.pos
  have ep := Nat.pos_of_dvd_of_pos ed hc
  have up : 0<U := hc.trans_le cu
  have upper : 4*(2^s*e)≤5*c := by
    apply Nat.le_of_mul_le_mul_right _ ppos
    calc _ = 4*(2^s*e*(∏q∈P,q)) := by ring
         _ ≤ 4*(U*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = 4*U*(∏q∈P,(q+1)) := by ring
         _ ≤ _ := whole
  have ce : c/e*e=c := Nat.div_mul_cancel ed
  have small : c/e≤2^s := Nat.le_of_mul_le_mul_right (by rw [ce]; exact cu.trans lo : c/e*e ≤ 2^s*e) ep
  refine ⟨e,ed,s,lo,upper,small,P\T,Finset.sdiff_subset,?_⟩
  rw [←Finset.prod_sdiff ts (f:=fun q : ℕ => q+1),←Finset.prod_sdiff ts (f:=fun q : ℕ => q)] at balance
  apply Nat.eq_of_mul_eq_mul_left (show 0<e*(∏q∈T,q) from Nat.mul_pos ep tpos)
  calc
    _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(2^s*e*(∏q∈T,q))*(∏q∈P\T,(q+1)) := by ring
    _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*((∏q∈P\T,(q+1))*(∏q∈T,(q+1))) := by rw [←eq]; ring
    _ = 2^(2*m-2)*c*((∏q∈P\T,q)*(∏q∈T,q)) := balance
    _ = _ := by nth_rw 1 [←ce]; ring

/-- Two successive component tests give an exponent cutoff. The finite test
ranges only over reachable fixed-output sizes and divisors of what remains. -/
theorem two_component_bound {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    (avoid : ∀e, e∣c → ∀s : ℕ, U≤2^s*e → 4*(2^s*e)≤5*c →
      ∀d, d∣c/e → 1<d → 5*(c/e)*2^(Nat.log 2 d)<4*2^s*d)
    {S : Finset ℕ} (ordinary : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    l < max 6 (Nat.clog 2 (16*c^2)) := by
  by_contra! large
  have lg : 6≤l := le_trans (le_max_left ..) large
  have span := (Nat.le_pow_clog (by decide : 1<2) (16*c^2)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) ((le_max_right ..).trans large))
  obtain ⟨P,ps,red⟩ := strip idx cop ordinary flat
  have op q (h : q∈P) := ordinary q (ps h)
  obtain ⟨e,ed,s,lo,hi,small,Q,qp,eq⟩ := detach_fixed idx hc cu op red
  have ep := Nat.pos_of_dvd_of_pos ed hc
  have hce : 0<c/e := Nat.div_pos (Nat.le_of_dvd hc ed) ep
  have size : 16*(c/e)^2 ≤ 2^l := by
    apply le_trans _ span
    gcongr; exact Nat.div_le_self ..
  have dvc : c/e ∣ c := ⟨e,(Nat.div_mul_cancel ed).symm⟩
  exact residual_impossible idx lg hce small size (avoid e ed s lo hi)
    (fun q h => ⟨(op q (qp h)).1,(op q (qp h)).2.1,fun d => (op q (qp h)).2.2 (d.trans dvc)⟩) eq

end OMA.GeneralComponent

/- Moving one copy of each repeated odd prime into the shifted support.
This eliminates the entire large-exponent class when the remaining factors
satisfy the dyadic weight inequality. -/
namespace OMA.CoreTransfer
open Finset OMA.GaussianWeight

theorem short_of_transfer {a c U : ℕ} (ha : a%4=2) (hc : 0<c) (hU : 0<U) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (attach : (∏p∈c.primeFactors,(1+p))∣U)
    (tight : ((c/(∏p∈c.primeFactors,p)).primeFactorsList.map (Nat.clog 2)).sum ≤ ((U/(∏p∈c.primeFactors,(1+p))).primeFactorsList.map (Nat.clog 2)).sum) :
    a=2 ∨ a=6 := by
  classical
  let P := c.primeFactors
  let R := ∏p∈P,p
  let V := ∏p∈P,(1+p)
  have RD : R∣c := Nat.prod_primeFactors_dvd c
  have rpos : 0<c/R := Nat.div_pos (Nat.le_of_dvd hc RD) (Nat.pos_of_dvd_of_pos RD hc)
  have vpos : 0<U/V := Nat.div_pos (Nat.le_of_dvd hU attach) (Nat.pos_of_dvd_of_pos attach hU)
  have dis : Disjoint S P := Finset.disjoint_left.mpr (fun q hS hP => (ord q hS).2 (Nat.dvd_of_mem_primeFactors hP))
  have joined (q : ℕ) (hq : q∈S∪P) : q.Prime := by
    rcases Finset.mem_union.mp hq with h|h
    · exact (ord q h).1
    · exact Nat.prime_of_mem_primeFactors h
  have cover (q : ℕ) (pq : q.Prime) (d : q∣c/R) : q∈S∪P := by
    exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pq,d.trans (Nat.div_dvd_of_dvd RD),hc.ne'⟩)
  apply OMA.ReinsertedCore.short ha rpos vpos joined cover _ tight
  rw [Finset.prod_union dis,Finset.prod_union dis]
  change (2^a+1)*(U/V)*((∏q∈S,(1+q))*V)=2^(a+1)*(c/R)*((∏q∈S,q)*R)
  calc _ = (2^a+1)*((U/V)*V)*(∏q∈S,(1+q)) := by ring
       _ = 2^(a+1)*c*(∏q∈S,q) := by rwa [Nat.div_mul_cancel attach]
       _ = _ := by nth_rw 1 [←Nat.div_mul_cancel RD]; ring

/-- Odd local multiplicities guarantee that all the shifts can be transferred. -/
theorem odd_multiplicities {a c : ℕ} (ha : a%4=2) (hc : 0<c) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ ¬q∣c)
    (oddExp : ∀p∈c.primeFactors, Odd (c.factorization p))
    (flat : (2^a+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (tight : ((c/(∏p∈c.primeFactors,p)).primeFactorsList.map (Nat.clog 2)).sum ≤
      (((∏p∈c.primeFactors,(1+p^c.factorization p))/(∏p∈c.primeFactors,(1+p))).primeFactorsList.map (Nat.clog 2)).sum) :
    a=2 ∨ a=6 := by
  have div : (∏p∈c.primeFactors,(1+p)) ∣ ∏p∈c.primeFactors,(1+p^c.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    simpa only [one_pow,Nat.add_comm 1] using (oddExp p hp).nat_add_dvd_pow_add_pow p 1
  exact short_of_transfer ha hc (Finset.prod_pos fun _ _ => by omega) ord flat div tight

end OMA.CoreTransfer

/- For an odd prime-power core the shift p+1 forces the prime toward the top
of its dyadic interval. In degree three this exhausts the rounding budget.
The compulsory 5 and 3 cancellation extends the square-core argument. -/

namespace OMA.CubicCore
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

theorem forced_pair {p m e : ℕ} (om : Odd m) (mi : 2 ≤ m) (pp : p.Prime) (p3 : p≠3) (p5 : p≠5)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime) (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) :
    ∃ P⊆S, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠p) ∧
      (p^e+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))=2^(2*m-2)*p^e*(∏q∈P,q) := by
  classical
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have d := other_factor_dvd (n:=1) (k:=m) om
    have g1 : (((⟨1,1⟩ : GaussianInt)^1+1).norm.natAbs)=5 := by decide
    simpa only [g1,one_mul] using d
  have pair := factor_pair om
  have force (q : ℕ) (pq : q.Prime) (n2 : q≠2) (diff : q≠p)
      (hd : q∣(4^m+1)*(p^e+1)*(∏x∈S,(x+1))) : q∈S := by
    rw [flat] at hd
    rcases pq.dvd_mul.mp hd with h | h
    · rcases pq.dvd_mul.mp h with h | h
      · exact (n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h))).elim
      · exact (diff ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow h))).elim
    · obtain ⟨t,ht,d⟩ := (pq.prime.dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq pq (pr t ht)).mp d]
  have h5 : 5∈S := force 5 (by decide) (by decide) (Ne.symm p5)
    (((pair ▸ five.mul_left ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs))).mul_right _).mul_right _)
  have h3 : 3∈S := force 3 (by decide) (by decide) (Ne.symm p3)
    (((by decide : 3∣5+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) h5)).mul_left _)
  let B : Finset ℕ := {3,5}
  have sub : B⊆S := by
    intro x h
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine ⟨S\B,Finset.sdiff_subset,fun q h => ⟨pr q (Finset.sdiff_subset h),
    off2 q (Finset.sdiff_subset h),fun e => offp (e ▸ Finset.sdiff_subset h)⟩,?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=24 := by decide
  have ps : ∏q∈B,q=15 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-2)*8 := by
    rw [show 2*m+1=(2*m-2)+3 by omega,pow_add]; rfl
  rw [pb,ps,←pair,eg,ep] at flat
  nlinarith only [flat]

/-- An odd exponent of an odd core prime forces p+1 to have a pure
component. Its available abundance is at most five quarters. -/
theorem shifted_core_cap {p m e : ℕ} (oe : Odd e) (om : Odd m) (mi : 2 ≤ m)
    (pp : p.Prime) (p7 : 7≤p) {S : Finset ℕ} (pr : ∀q∈S,q.Prime)
    (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) :
    4*2^(Nat.clog 2 p)≤5*(p+1) := by
  classical
  obtain ⟨P,_,ord,red⟩ := forced_pair om mi pp (by omega) (by omega) pr off2 offp flat
  have share : p+1 ∣ p^e+1 := by simpa using oe.nat_add_dvd_pow_add_pow p 1
  obtain ⟨K,hK⟩ := share
  have pcap : (p+1)*(K*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)))*(∏q∈P,(q+1)) = 2^(2*m-2)*p^e*(∏q∈P,q) := by
    rw [hK] at red; simpa only [Nat.mul_assoc] using red
  obtain ⟨T,sub,t,v,vl,_,lo,hi⟩ := OMA.ElevenComponent.component_divisor pp ord pcap
  have odd5 : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m om
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa only [one_mul] using h
  have full : 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))=2^(2*m)+1 := by
    have fp := factor_pair om
    rw [show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at fp
    calc _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) := by ring
         _ = _ := by rw [Nat.mul_div_cancel' odd5,fp]
  have split : (2:ℕ)^(2*m-2)*4=2^(2*m) := by
    change (2:ℕ)^(2*m-2)*2^2=_
    rw [←pow_add]; congr 1; omega
  have nz : 0<(2:ℕ)^(2*m)*p^e := by positivity
  have whole : 4*(∏q∈P,(q+1))≤5*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ nz
    have margin : 2^(2*m)*p^e ≤ (p^e+1)*(5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))) := by
      rw [full,Nat.mul_comm (2^(2*m))]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    calc _ ≤ ((p^e+1)*(5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))))*(4*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ margin
         _ = 5*4*((p^e+1)*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))*(∏q∈P,(q+1))) := by ring
         _ = _ := by rw [red,←split]; ring
  have pos := Finset.prod_pos (s:=P) (fun q h=>(ord q h).1.pos)
  have cap : 4*(2^t*p^v)≤5*(p+1) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc _ = 4*(2^t*p^v*(∏q∈P,q)) := by ring
         _ ≤ 4*((p+1)*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = (p+1)*(4*(∏q∈P,(q+1))) := by ring
         _ ≤ (p+1)*(5*(∏q∈P,q)) := Nat.mul_le_mul_left _ whole
         _ = _ := by ring
  have v0 : v=0 := by
    by_contra ne
    obtain ⟨d,de⟩ := (dvd_pow_self p ne).mul_left (2^t)
    change 2^t*p^v=p*d at de
    have d2 : 2≤d := by
      by_contra! h
      interval_cases d <;> simp_all
    have up := Nat.mul_le_mul_left p d2
    omega
  rw [v0,pow_zero,mul_one] at lo cap
  have cl := Nat.clog_le_of_le_pow ((by omega : p≤p+1).trans lo)
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) cl)).trans cap

/-- In degree three the dyadic bound for p+1 forces the two factors of
1+p³ together to have at least the weight of p³. -/
theorem cubic_quadratic_tight {p : ℕ} (pp : p.Prime) (p7 : 7≤p)
    (bound : 4*2^(Nat.clog 2 p)≤5*(p+1)) : ((p^2).primeFactorsList.map (Nat.clog 2)).sum≤((p*(p-1)+1).primeFactorsList.map (Nat.clog 2)).sum := by
  classical
  by_cases little : p≤11
  · interval_cases p <;> first | exact (by decide +kernel) | exact absurd pp (by decide)
  have large : 12≤p := by omega
  let k := Nat.clog 2 p
  have kp : 0<k := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using pp.one_lt)
  let b := k-1
  have bk : k=b+1 := by dsimp [b]; omega
  let A := (2:ℕ)^b
  have Ab : 2^k=2*A := by rw [bk,pow_succ]; dsimp [A]; ring
  change 4*2^k≤5*(p+1) at bound
  rw [Ab] at bound
  let V := p*(p-1)+1
  have hv : V+p=p^2+1 := by
    have h := congrArg (fun z : ℕ => p*z) (Nat.sub_add_cancel (by omega : 1≤p))
    dsimp [V]
    simp only [Nat.mul_add,Nat.mul_one] at h
    nlinarith only [h]
  have vlarge : 2*A^2<V := by
    have sq := Nat.pow_le_pow_left bound 2
    have maj := Nat.mul_le_mul_left (7*p) large
    nlinarith only [sq,hv,maj,large]
  have U2 : 2*b+2≤(V.primeFactorsList.map (Nat.clog 2)).sum := by
    have w := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by omega : V≠0)
    by_contra! neg
    have small := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (V.primeFactorsList.map (Nat.clog 2)).sum≤2*b+1)
    have hpow : (2:ℕ)^(2*b+1)=2*A^2 := by rw [pow_succ,pow_mul']; dsimp [A]; ring
    omega
  have wp : ((p^2).primeFactorsList.map (Nat.clog 2)).sum=2*k := by
    rw [pow_two,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) pp.ne_zero pp.ne_zero,weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) pp]
    dsimp [k]; omega
  change ((p^2).primeFactorsList.map (Nat.clog 2)).sum≤(V.primeFactorsList.map (Nat.clog 2)).sum
  omega

theorem cubic_factor {p : ℕ} (pos : 0<p) : p^3+1=(p+1)*(p*(p-1)+1) := by
  have h := congrArg (fun z : ℕ=>p*z) (Nat.sub_add_cancel (by omega : 1≤p))
  have hh := congrArg (fun z : ℕ=>p*z) h
  nlinarith only [h,hh]

theorem cubic_tight {p : ℕ} (pp : p.Prime) (p7 : 7≤p)
    (bound : 4*2^(Nat.clog 2 p)≤5*(p+1)) : ((p^3).primeFactorsList.map (Nat.clog 2)).sum≤((p^3+1).primeFactorsList.map (Nat.clog 2)).sum := by
  have quad := cubic_quadratic_tight pp p7 bound
  have up := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by omega : p+1≠0)
  have first := Nat.clog_le_of_le_pow ((by omega : p≤p+1).trans up)
  rw [cubic_factor pp.pos,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by omega) (by positivity),
    pow_succ,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (pow_ne_zero 2 pp.ne_zero) pp.ne_zero,
    weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) pp]
  omega

theorem short {m p : ℕ} (om : Odd m) (pp : p.Prime) (p7 : 7≤p) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime) (off2 : ∀q∈S,q≠2) (offp : p∉S)
    (flat : (4^m+1)*(p^3+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^3*(∏q∈S,q)) :
    m=1 ∨ m=3 := by
  classical
  by_cases mi : 2 ≤ m
  · have cap := shifted_core_cap (by decide : Odd 3) om mi pp p7 pr off2 offp flat
    have tight := cubic_quadratic_tight pp p7 cap
    let Q := insert p S
    have prime (q : ℕ) (h : q∈Q) : q.Prime := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact pp
      · exact pr q h
    have covered (q : ℕ) (pq : q.Prime) (dv : q∣p^2) : q∈Q :=
      ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow dv)).symm ▸ Finset.mem_insert_self _ _
    have conv : 2^(2*m)=4^m := by rw [pow_mul]; rfl
    have re : (2^(2*m)+1)*(p*(p-1)+1)*(∏q∈Q,(1+q))=2^(2*m+1)*p^2*(∏q∈Q,q) := by
      dsimp only [Q]
      rw [Finset.prod_insert offp,Finset.prod_insert offp,conv]
      simp only [Nat.add_comm 1]
      rw [cubic_factor pp.pos] at flat
      linear_combination flat
    obtain ⟨l,eq⟩ := om
    have small := OMA.ReinsertedCore.short (by omega : (2*m)%4=2) (by positivity) (by positivity)
      prime covered re tight
    omega
  · obtain ⟨l,eq⟩ := om
    omega

end OMA.CubicCore

/- The exceptional cubic cores three and five in binary exponent class two modulo four. -/

namespace OMA.CubicSmall
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget
open OMA.GaussianWeight (le_weight_power)

private theorem reduced {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*28*(∏q∈S,(q+1))=2^(2*m+1)*3^3*(∏q∈S,q)) :
    ∃ P, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) ∧ 7∉P ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))=2^(2*m-5)*3^2*(∏q∈P,q) := by
  classical
  have om : Odd m := ⟨l,by omega⟩
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m om
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa only [one_mul] using h
  have ker (q : ℕ) (pq : q.Prime) (d : q∣3^3) : q∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨_,seed,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have h5 := seed 5 (by decide) (by decide) (by decide) (by simpa using om.nat_add_dvd_pow_add_pow 4 1)
  have h7 := fixed 7 (by decide) (by decide) (by decide) (by decide)
  let B : Finset ℕ := {5,7}
  have sub : B⊆S := by
    intro q h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  refine ⟨S\B,fun q h=>⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2,
    fun eq=>off (eq ▸ sdiff_subset h)⟩,by simp [B],?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=48 := by decide
  have ps : ∏q∈B,q=35 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-5)*64 := by
    rw [show 2*m+1=(2*m-5)+6 by omega,pow_add]; rfl
  rw [pb,ps,←factor_pair om,eg,ep] at flat
  nlinarith only [flat]

private theorem alloc {m t v K : ℕ} (vle : v≤2)
    (low : 31*2^m≤160*K) (high : 160*K≤33*2^m) (lo : K≤2^t*3^v) (hi : 32*(2^t*3^v)≤45*K) :
    (v=0 ∧ m=t+2) ∨ (v=2 ∧ m=t+5) := by
  have pos : 0<(2:ℕ)^m := by positivity
  interval_cases v
  · left
    refine ⟨rfl,?_⟩
    norm_num at lo hi
    by_contra ne
    rcases lt_or_gt_of_ne ne with small|big
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ t+1)
      rw [pow_succ] at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t+3 ≤ m)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · norm_num at lo hi
    by_cases h : t+4 ≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ t+3)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · right
    refine ⟨rfl,?_⟩
    norm_num at lo hi
    by_contra ne
    rcases lt_or_gt_of_ne ne with small|big
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m ≤ t+4)
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t+6 ≤ m)
      rw [pow_add] at ex
      norm_num at ex
      omega

theorem lower_pure_false {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) {Q : Finset ℕ}
    (prime : ∀q∈Q,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^m*(∏q∈Q,q)) : False := by
  have small := (OMA.ElevenComponent.gaussian_margins idx large).1
  have pos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component prime (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have amt := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at amt
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩
    · exact h
    · have positive : 0<(2:ℕ)^(l+1) := by positivity
      omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  apply OMA.LocalChainDescent.pure_impossible (by omega : 2≤l) prime _ w.le shift
  simpa only [Nat.add_comm 1] using eq

theorem bound {m : ℕ} (oddm : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*28*(∏q∈S,(q+1))=2^(2*m+1)*3^3*(∏q∈S,q)) : m≤11 := by
  classical
  obtain ⟨l,rep⟩ := oddm
  have idx : m=2*l+1 := by omega
  by_contra! big
  have large : 6≤l := by omega
  obtain ⟨P,ord,off7,red⟩ := reduced idx large pr off flat
  let K := (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5
  have Gfive : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m (show Odd m from ⟨l,by omega⟩)
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa only [one_mul] using h
  have shape : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*K := (Nat.mul_div_cancel' Gfive).symm
  have two : 2^(2*m-5)*32=2^(2*m) := by
    change (2:ℕ)^(2*m-5)*2^5=_
    rw [←pow_add]; congr 1; omega
  have MM : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K) := by
    have h := factor_pair (show Odd m from ⟨l,by omega⟩)
    rw [shape,show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at h
    nlinarith only [h]
  have ppos := Finset.prod_pos (s:=P) (fun q h=>(ord q h).1.pos)
  have tot : 32*(∏q∈P,(q+1))≤45*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K))*(32*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ MM
         _ = 5*32*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))) := by dsimp [K]; ring
         _ = _ := by rw [red,←two]; ring
  have flipped : K*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs))*(∏q∈P,(q+1))=2^(2*m-5)*3^2*(∏q∈P,q) := by
    rw [Nat.mul_comm K]; exact red
  obtain ⟨T,sub,t,v,vl,eq,lo,hi⟩ := OMA.ElevenComponent.component_divisor Nat.prime_three ord flipped
  have cap : 32*(2^t*3^v)≤45*K := by
    apply Nat.le_of_mul_le_mul_right _ ppos
    calc _ = 32*(2^t*3^v*(∏q∈P,q)) := by ring
         _ ≤ 32*(K*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ hi
         _ = K*(32*(∏q∈P,(q+1))) := by ring
         _ ≤ K*(45*(∏q∈P,q)) := Nat.mul_le_mul_left _ tot
         _ = _ := by ring
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have up := Nat.mul_le_mul_left (2^(l+1)) (Nat.pow_le_pow_right (by decide : 0<2) large)
  change 2^(l+1)*64≤2^(l+1)*2^l at up
  rw [←split] at up
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  have gm : 31*2^m≤160*K ∧ 160*K≤33*2^m := by
    rcases opposite_deviations idx with ⟨_,h⟩|⟨h,_⟩ <;> omega
  obtain ⟨rfl,et⟩ | ⟨rfl,et⟩ := alloc vl gm.1 gm.2 lo cap
  · simp only [pow_zero,mul_one] at eq
    have offT : 7∉T := fun h=>off7 (sub h)
    have gap := OMA.FiveSquare.pure_gap (fun q h=>⟨(ord q (sub h)).1,(ord q (sub h)).2.1⟩) offT eq
    have tp := Finset.prod_pos (s:=T) (fun q h=>(ord q (sub h)).1.pos)
    have rel : (2:ℕ)^m=4*2^t := by rw [et,pow_add]; ring
    have lb := gm.1
    have ub := gm.2
    rw [rel] at lb ub
    rcases gap with small|big
    · have h : 29*2^t≤32*K := by
        apply Nat.le_of_mul_le_mul_right _ tp
        calc _ = K*(29*(∏q∈T,(q+1))) := by rw [Nat.mul_assoc,←eq]; ring
             _ ≤ K*(32*(∏q∈T,q)) := Nat.mul_le_mul_left _ small
             _ = _ := by ring
      omega
    · have h : 4*K≤3*2^t := by
        apply Nat.le_of_mul_le_mul_right _ tp
        calc _ = K*(4*(∏q∈T,q)) := by ring
             _ ≤ K*(3*(∏q∈T,(q+1))) := Nat.mul_le_mul_left _ big
             _ = _ := by rw [Nat.mul_assoc,←eq]; ring
      omega
  · have ex : (2:ℕ)^(2*m-5)=2^t*2^m := by rw [←pow_add]; congr 1; omega
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flipped
    rw [ex] at flipped
    have tp : 0<(2^t*3^2)*(∏q∈T,q) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun q h=>(ord q (sub h)).1.pos))
    apply lower_pure_false idx large (fun q h => (ord q (Finset.sdiff_subset (t:=T) h)).1)
    apply Nat.eq_of_mul_eq_mul_left tp
    calc _ = (K*(∏q∈T,(q+1)))*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P\T,(q+1))) := by rw [eq]
         _ = _ := by linear_combination flipped

end OMA.CubicSmall

namespace OMA.CubicSmall
open Finset OMA.LayerBudget

/-- No normalized cubic core 27 occurs in the two-mod-four residue class. -/
theorem three_impossible {m : ℕ} (oddm : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*28*(∏q∈S,(q+1))=2^(2*m+1)*3^3*(∏q∈S,q)) : False := by
  classical
  have cap := bound oddm pr off flat
  have ker (q : ℕ) (pq : q.Prime) (d : q∣3^3) : q∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨_,seed,_,noshift,sq,_,fixed,noshift'⟩ := Generic.facts pr ker flat
  have seven := fixed 7 (by decide) (by decide) (by decide) (by decide)
  have n7 := noshift' 7 (by decide) (by decide) (by decide) (by decide)
  have n5 := noshift 5 (by decide) (by decide) (by decide) (by simpa using oddm.nat_add_dvd_pow_add_pow 4 1)
  obtain ⟨l,rep⟩ := oddm
  have hl : l≤5 := by omega
  interval_cases l <;> subst m
  · have dvd : 16 ∣ (4^(2*0+1)+1)*28*(∏q∈S,(q+1)) := Nat.mul_dvd_mul
      (by decide : 2∣(4^(2*0+1)+1)*28) (Finset.dvd_prod_of_mem (fun q : ℕ=>q+1) seven)
    rw [flat,Nat.mul_assoc] at dvd
    have cop : Nat.Coprime 16 (3^3*(∏q∈S,q)) := by
      refine Nat.Coprime.mul_right (by decide) (Nat.Coprime.prod_right fun q h => ?_)
      exact ((Nat.coprime_primes Nat.prime_two (pr q h).1).mpr (Ne.symm (pr q h).2)).pow_left 4
    exact (by decide : ¬16∣8) (cop.dvd_of_dvd_mul_right dvd)
  · exact n7 13 (seed 13 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact sq 5 (by decide) (by decide) (by decide) (by decide)
  · exact n5 29 (seed 29 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact n7 13 (seed 13 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · exact n7 2113 (seed 2113 (by norm_num1) (by decide) (by decide) (by decide)) (by decide)

/-- The cubic core 125 is impossible at every binary exponent: its shift 126
already contains two copies of the ordinary prime three. -/
theorem five_impossible {a : ℕ} {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (2^a+1)*126*(∏q∈S,(q+1))=2^(a+1)*5^3*(∏q∈S,q)) : False := by
  have ker (q : ℕ) (pq : q.Prime) (d : q∣5^3) : q∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 5)).mp (pq.dvd_of_dvd_pow d))
  apply Generic.S_sq pr ker flat Nat.prime_three (by decide) (by decide)
  exact ((by decide : 3*3∣126).mul_left _).mul_right _

end OMA.CubicSmall

/- Exhaust the two binary exponents left by the reinserted cubic core. -/
namespace OMA.CubicConclusion
open Finset OMA.LayerBudget

private theorem too_even {m p t V : ℕ} {S A : Finset ℕ} (pp : p.Prime) (np : p≠2)
    (ord : ∀q∈S,q.Prime ∧ q≠2) (sub : A⊆S) (power : 2^t∣V*(∏q∈A,(q+1))) (size : 2*m+1<t)
    (flat : (4^m+1)*V*(∏q∈S,(q+1))=2^(2*m+1)*p^3*(∏q∈S,q)) : False := by
  have bigger := power.trans (Nat.mul_dvd_mul_left V (Finset.prod_dvd_prod_of_subset A S (fun q : ℕ=>q+1) sub))
  have full : 2^t∣(4^m+1)*V*(∏q∈S,(q+1)) := by rw [Nat.mul_assoc]; exact bigger.mul_left _
  rw [flat,Nat.mul_assoc] at full
  have cop : Nat.Coprime (2^t) (p^3*(∏q∈S,q)) := by
    apply Nat.Coprime.pow_left
    refine Nat.Coprime.mul_right (((Nat.coprime_primes Nat.prime_two pp).mpr np.symm).pow_right 3) ?_
    exact Nat.Coprime.prod_right (fun q h => (Nat.coprime_primes Nat.prime_two (ord q h).1).mpr (ord q h).2.symm)
  have hd := cop.dvd_of_dvd_mul_right full
  have le := Nat.le_of_dvd (show 0<(2:ℕ)^(2*m+1) by positivity) hd
  exact (Nat.not_lt_of_ge le) (Nat.pow_lt_pow_right (by decide : 1<2) size)

/-- The fixed shifted prime factors use more twos than the balance allows
at binary exponents two or six. -/
theorem small {m p : ℕ} (allow : m=1 ∨ m=3) (pp : p.Prime) (p7 : 7≤p) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^3+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^3*(∏q∈S,q)) : False := by
  classical
  have ker (q : ℕ) (pq : q.Prime) (d : q∣p^3) : q∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨child,root,_,_,_,_,fixed,_⟩ := Generic.facts ord ker flat
  have om : Odd m := by rcases allow with rfl|rfl <;> decide
  have five := root 5 (by decide) (by decide) (by simp; omega) (by simpa using om.nat_add_dvd_pow_add_pow 4 1)
  have three := child 3 (by decide) (by decide) (by simp; omega) 5 five (by decide)
  have two : 2∣p^3+1 := even_iff_two_dvd.mp (Odd.add_odd ((pp.odd_of_ne_two (by omega)).pow : Odd (p^3)) (by decide))
  rcases allow with rfl|rfl
  · let A : Finset ℕ := {3,5}
    have sub : A⊆S := by
      intro q h
      simp only [A,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    have d := Nat.mul_dvd_mul two (by decide : 8∣∏q∈A,(q+1))
    exact too_even (t:=4) pp (by omega) ord sub d (by decide) flat
  by_cases se : p=7
  · subst p
    have fort := fixed 43 (by decide) (by decide) (by decide) (by decide)
    let A : Finset ℕ := {3,5,43}
    have sub : A⊆S := by
      intro q h
      simp only [A,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> assumption
    exact too_even pp (by decide) ord sub (by decide : 2^8∣(7^3+1)*(∏q∈A,(q+1))) (by decide) flat
  by_cases th : p=13
  · subst p
    have sev := fixed 7 (by decide) (by decide) (by decide) (by decide)
    have other := fixed 157 (by norm_num1) (by decide) (by decide) (by decide)
    let A : Finset ℕ := {3,5,7,157}
    have sub : A⊆S := by
      intro q h
      simp only [A,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> assumption
    exact too_even pp (by decide) ord sub (by decide : 2^8∣(13^3+1)*(∏q∈A,(q+1))) (by decide) flat
  have thirteen := root 13 (by decide) (by decide) (by simp; omega) (by decide)
  have seven := child 7 (by decide) (by decide) (by simp; omega) 13 thirteen (by decide)
  let A : Finset ℕ := {3,5,7,13}
  have sub : A⊆S := by
    intro q h
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have d := Nat.mul_dvd_mul two (by decide : 128∣∏q∈A,(q+1))
  exact too_even (t:=8) pp (by omega) ord sub d (by decide) flat

/-- No odd prime cube can be the sole repeated odd core of a balance with
binary exponent two modulo four. -/
theorem impossible {p m : ℕ} (pp : p.Prime) (oddp : p≠2) (om : Odd m) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime) (odd : ∀q∈S,q≠2) (off : p∉S)
    (flat : (4^m+1)*(p^3+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^3*(∏q∈S,q)) : False := by
  have ord q (h : q∈S) := And.intro (pr q h) (odd q h)
  by_cases big : 7≤p
  · exact small (OMA.CubicCore.short om pp big pr odd off flat) pp big ord flat
  have small : p=3 ∨ p=5 := by
    interval_cases p <;> first | exact absurd pp (by decide) | omega
  rcases small with rfl|rfl
  · exact OMA.CubicSmall.three_impossible om ord off flat
  · apply OMA.CubicSmall.five_impossible (a:=2*m) ord
    rw [show (2:ℕ)^(2*m)=4^m by rw [pow_mul]; rfl]
    exact flat

end OMA.CubicConclusion

/- An effective divisor test for the complete direct count, for cores of
arbitrary multiplicity and with arbitrary dyadic weight surplus. -/
namespace OMA.GeneralDirectCap
open Finset
theorem unitary_ge {c : ℕ} (hc : 0<c) : c≤∏p∈c.primeFactors,(1+p^c.factorization p) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
       _ ≤ _ := Finset.prod_le_prod' fun p _ => by omega

theorem cap {a c U : ℕ} (ha : a%4=2) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    (passes : ∀e,e∣c → ∀s : ℕ,U≤2^s*e → 4*(2^s*e)≤5*c →
      ∀d,d∣c/e → 1<d → 5*(c/e)*2^Nat.log 2 d < 4*2^s*d)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    a ≤ 4*max 6 (Nat.clog 2 (16*c^2))+2 := by
  let l := a/4
  let m := 2*l+1
  have idx : a=2*m := by dsimp [m,l]; omega
  have four : 4^m=2^a := by rw [idx,pow_mul]; rfl
  have h := OMA.GeneralComponent.two_component_bound (m:=m) (l:=l) rfl hc cu cop passes ord
    (by simpa only [four,←idx,Nat.add_comm 1] using flat)
  dsimp [m] at idx
  omega

end OMA.GeneralDirectCap

/- A fixed charge for direct seed trees containing a shift of even
2-adic valuation. The prime-residue descent is adapted from adammcarter
(Erdos1052.erdos_1052.R1.H2.R1.H1.R1). The demand bound and odd-part
divisibility are from the parent reduction. -/

/- The prefix tail splits the forest along ordinary primes. The path estimate is
due to futurum-dev (PR 65946), and the geometric estimate for Mersenne
leaves to VestigeClub (PR 46557). -/
namespace OMA.FrozenForest
open Finset OMA.LayerBudget

private theorem  beta_one {x : ℕ} (x2 : 2≤x) : 1≤(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) x := by
  have h : (2:ℚ)≤x := by exact_mod_cast x2
  apply (le_div_iff₀ (by linarith : (0:ℚ)<x-1)).mpr
  linarith

/-- External terminals are charged only once to each allowed external
child. Each charge uses its own lower bound for the parent. -/
theorem tail_factors {X A : Finset ℕ} {b : ℕ} (odd : Odd b) (b3 : 3≤b) (h : ℕ→ℕ)
    (pr : ∀q∈X,q.Prime ∧ q≠2)
    (closed : ∀q∈X,∀r,r.Prime → r≠2 → r∣q+1 → r∈X ∨ r∈A)
    (unique : ∀r∈X∪A,∀q∈X,∀s∈X,r∣q+1 → r∣s+1 → q=s)
    (floor : ∀r∈A,2≤h r) (cut : ∀q∈X,∀r∈A,r∣q+1 → h r≤q)
    (large : ∀q∈X,(∃e,q+1=2^e) → 2^b<q) :
    (∏q∈X,(1+1/(q:ℚ)))≤(∏r∈A,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) (h r))*((4:ℚ)*2^b/(4*2^b-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p hp).1.pos)
    (fun p hp hc=>by
      have ge := two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (pr _ hc).1.two_le
      omega)
    (fun p hp q hq hc he=>unique _ (mem_union_left _ hc) p hp q hq (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc=>B_step (pr _ hc).1.two_le
      (two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have qx := lx ql
    have one : g q=1 := by
      by_contra ne
      exact nq (mem_filter.mpr ⟨ql,ne⟩)
    have power := two_pow_of_no_odd_prime (M:=q+1) (fun r rp n2 dv=>
      Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))
    exact ⟨(pr q qx).1,large q qx power,power⟩)
  have child (q : ℕ) (qn : q∈N) : g q∈A := by
    obtain ⟨ql,ne⟩ := mem_filter.mp qn
    obtain ⟨px,n2,_⟩ := (hg q).2.2.1 ne
    exact (closed q (lx ql) (g q) px n2 (hg q).1).resolve_left (mem_filter.mp ql).2
  have inj : Set.InjOn g N := by
    intro q hq s hs eq
    exact unique _ (mem_union_right _ (child q hq)) q (lx (nl hq)) s (lx (nl hs)) (hg q).1 (eq ▸ (hg s).1)
  have sub : N.image g⊆A := by
    intro r h
    obtain ⟨q,qn,rfl⟩ := mem_image.mp h
    exact child q qn
  have extra : (∏q∈N,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) q)≤∏r∈A,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) (h r) := calc
    _ ≤ ∏q∈N,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) (h (g q)) := prod_le_prod
      (fun q hq=>(zero_le_one.trans (beta_one (pr q (lx (nl hq))).1.two_le)))
      (fun q hq=>B_anti (floor _ (child q hq)) (cut q (lx (nl hq)) _ (child q hq) (hg q).1))
    _ = ∏r∈N.image g,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) (h r) := (prod_image (f:=fun r=>(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) (h r)) inj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le sub (fun r hr=>zero_le_one.trans (beta_one (floor r (sub hr)))) (fun r hr _=>beta_one (floor r hr))
  apply path.trans
  rw [←prod_sdiff nl (f:=(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
  exact mul_le_mul extra leaf (prod_nonneg (fun q hq=>zero_le_one.trans
    (beta_one (pr q (lx (mem_sdiff.mp hq).1)).1.two_le)))
    (prod_nonneg (fun r hr=>zero_le_one.trans (beta_one (floor r hr))))

/-- For an initial segment of a divisor-closed pure forest, a large
vertex crossing the cut can use only a small prime without a small parent. -/
theorem pure_prefix_tail {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r)
    {b B : ℕ} (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B) :
    let R:=Q.filter (fun q=>q≤B)
    let L:=R.filter (fun r=>∀q∈R,¬r∣q+1)
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈R,(1+1/(q:ℚ)))*
      ((fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) B^L.card*((4:ℚ)*2^b/(4*2^b-3))) := by
  classical
  intro R L
  let X := Q\R
  have sub : R⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have ls : L⊆R := filter_subset ..
  have wide : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨hq,no⟩ := mem_sdiff.mp h
    by_contra! le
    exact no (mem_filter.mpr ⟨hq,le⟩)
  have closure (q : ℕ) (hq : q∈X) (r : ℕ) (rr : r.Prime) (n2 : r≠2) (dv : r∣q+1) : r∈X∨r∈L := by
    have rq := closed q (xs hq) r rr n2 dv
    by_cases low : r∈R
    · right; apply mem_filter.mpr; refine ⟨low,?_⟩
      intro s hs hd
      have eq := unique r rq q (xs hq) s (sub hs) dv hd
      exact (mem_sdiff.mp hq).2 (eq ▸ hs)
    · exact Or.inl (mem_sdiff.mpr ⟨rq,low⟩)
  have result := tail_factors odd b3 (fun _=>B) (fun q h=>pr q (xs h)) closure
    (fun r h q hq s hs=>unique r (by rcases mem_union.mp h with hx|hl; exact xs hx; exact sub (ls hl)) q (xs hq) s (xs hs))
    (fun _ _=>wide) (fun q hq _ _ _=>(above q hq).le) (fun q hq _=>size.trans_lt (above q hq))
  have fixed : (∏_∈L,(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) B)=(fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) B^L.card := prod_const _
  rw [fixed] at result
  rw [←prod_sdiff sub (f:=fun q : ℕ=>(1+1/(q:ℚ))),mul_comm]
  exact mul_le_mul_of_nonneg_left result (prod_nonneg (fun _ _=>by positivity))

end OMA.FrozenForest

namespace OMA.PureGap
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) : (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

theorem exceed {Q P : Finset ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → r∣q+1 → r∈Q) ∧
      (∀r∈Q, ∀q∈Q, ∀y∈Q, r∣q+1 → r∣y+1 → q=y) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → ¬r*r∣q+1) ∧
      lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b : ℕ} (pref : (Q.filter (fun r=>r≤b))=P) (gt : hi<(∏q∈P,(1+1/(q:ℚ)))) : False := by
  have sub : P ⊆ Q := pref ▸ Finset.filter_subset _ _
  exact (not_lt_of_ge (le_trans (grow sub) mod.2.2.2.2.2)) gt

/-- Recursive search only needs to generate a new prime from subsets of the
currently unused roots, whose odd multiplicities in its shift are all one. -/
private theorem next_form {Q P : Finset ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → r∣q+1 → r∈Q) ∧
      (∀r∈Q, ∀q∈Q, ∀y∈Q, r∣q+1 → r∣y+1 → q=y) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → ¬r*r∣q+1) ∧
      lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b q : ℕ} (pref : (Q.filter (fun r=>r≤b))=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) :
    ∃ I∈((P.filter (fun r=>∀q∈P,¬r∣q+1))).powerset, ∃j, j≤Nat.log 2 (q+1) ∧ q+1=2^j*(∏r∈I,r) := by
  classical
  have pos : q+1≠0 := by omega
  let I := (q+1).primeFactors.erase 2
  have inc : I⊆(P.filter (fun r=>∀q∈P,¬r∣q+1)) := by
    intro r h
    obtain ⟨not2,rm⟩ := Finset.mem_erase.mp h
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
    have inQ := mod.2.1 q qm r rp not2 rd
    have lt := OMA.LayerBudget.two_mul_le rp not2 (mod.1 q qm).1 (mod.1 q qm).2 rd
    have rlt : r<q := by have := rp.two_le; omega
    have bound : r≤b := by by_contra! bg; have := first r inQ bg; omega
    refine Finset.mem_filter.mpr ⟨pref ▸ Finset.mem_filter.mpr ⟨inQ,bound⟩,?_⟩
    intro t ht dv
    have htq := Finset.mem_filter.mp (pref.symm ▸ ht : t∈(Q.filter (fun r=>r≤b)))
    have eq := mod.2.2.1 r inQ q qm t htq.1 rd dv
    omega
  have p2 := (mod.1 q qm).1.odd_of_ne_two (mod.1 q qm).2
  have two : 2∈(q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by have := Nat.odd_iff.mp p2; omega,pos⟩
  let j := (q+1).factorization 2
  have jlo : 2^j∣q+1 := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr le_rfl
  have prod : (∏r∈(q+1).primeFactors,r^(q+1).factorization r)=q+1 := Nat.prod_factorization_pow_eq_self pos
  rw [←Finset.mul_prod_erase _ (fun r=>r^(q+1).factorization r) two] at prod
  refine ⟨I,Finset.mem_powerset.mpr inc,j,Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (by omega) jlo),?_⟩
  rw [←prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r h
  obtain ⟨not2,rm⟩ := Finset.mem_erase.mp h
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have vl := rp.factorization_pos_of_dvd pos rd
  have lim : ¬2≤(q+1).factorization r := fun big => (mod.2.2.2.1 q qm r rp not2) (by simpa only [pow_two] using (rp.pow_dvd_iff_le_factorization pos).mpr big)
  rw [show (q+1).factorization r=1 by omega,pow_one]

/-- Proper divisors certify all rejected candidates in a finite window. -/
theorem checked_factors {A R D : Finset ℕ} {b B J : ℕ}
    (h : (∀ I∈A.powerset, ∀ j∈Finset.range (J+1), let q := 2^j*(∏r∈I,r)-1
    b<q → q≤B → q∉R → ∃ r∈D, 1<r ∧ r<q ∧ q%r=0)) : (∀ I∈A.powerset, ∀ j∈Finset.range (J+1), let q := 2^j*(∏r∈I,r)-1
    b<q → q≤B → q∉R → ¬q.Prime) := by
  intro I hi j hj q bq qB qr
  obtain ⟨r,_,r1,rq,rd⟩ := h I hi j hj bq qB qr
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero rd) r1 rq

theorem branch {Q P A R : Finset ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → r∣q+1 → r∈Q) ∧
      (∀r∈Q, ∀q∈Q, ∀y∈Q, r∣q+1 → r∣y+1 → q=y) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → ¬r*r∣q+1) ∧
      lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b B J n : ℕ} (pref : (Q.filter (fun r=>r≤b))=P)
    (aEq : (P.filter (fun r=>∀q∈P,¬r∣q+1))=A) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J) (small : (∏q∈P,(1+1/(q:ℚ)))*((((B:ℚ)+1)/((B:ℚ)-1))^A.card * (4*(2:ℚ)^n/(4*(2:ℚ)^n-3))) < lo)
    (checked : (∀ I∈A.powerset, ∀ j∈Finset.range (J+1), let q := 2^j*(∏r∈I,r)-1
    b<q → q≤B → q∉R → ¬q.Prime)) : ∃q∈R, (Q.filter (fun r=>r≤q))=insert q P := by
  classical
  have non : (Q.filter (fun q => b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : (Q.filter (fun r=>r≤B))=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q => b<q ∧ q≤B) := Finset.mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h => ⟨h.1,h.2.trans rise⟩
    have h := OMA.FrozenForest.pure_prefix_tail mod.1 mod.2.1 mod.2.2.1 (B:=B) on nmin cut
    dsimp only at h
    rw [same,aEq] at h
    exact (not_lt_of_ge (mod.2.2.2.2.1.trans h)) small
  let q := (Q.filter (fun q => b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := Finset.mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,j,jl,shape⟩ := next_form mod pref inQ bq first
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    have jl' := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*(∏r∈I,r)-1=q := by omega
    have checked' := checked I im j (Finset.mem_range.mpr (by omega))
    dsimp only at checked'; rw [s] at checked'
    exact checked' bq qB nmem (mod.1 q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [Finset.mem_filter,Finset.mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩

theorem initial {Q : Finset ℕ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → r∣q+1 → r∈Q) ∧
      (∀r∈Q, ∀q∈Q, ∀y∈Q, r∣q+1 → r∣y+1 → q=y) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → ¬r*r∣q+1) ∧
      (118920711/100000000 : ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(118920712/100000000 : ℚ))) : (Q.filter (fun r=>r≤6))=∅ := by
  have off3 : 3∉Q := by
    intro h
    have sub : ({3}:Finset ℕ)⊆Q := Finset.singleton_subset_iff.mpr h
    have hi := (grow sub).trans mod.2.2.2.2.2
    norm_num at hi
  have off5 : 5∉Q := fun h => off3 (mod.2.1 5 h 3 (by decide) (by decide) (by decide))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,odd⟩ := mod.1 q mem
  change q≤6 at bound
  interval_cases q <;> contradiction

end OMA.PureGap

/- The charged forest argument extends the prefix search of OMA.PureGap.
The path estimate is due to futurum-dev (PR 65946), and the Mersenne-leaf
estimate to VestigeClub (PR 46557). Each charged terminal uses one of the
available factors of three. Forty-two finite prefixes certify the gaps. -/
namespace OMA.ThreeCharged
open Finset OMA.LayerBudget

theorem tail {charge : ℕ} {Q : Finset ℕ} {b B J : ℕ} (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B)
    (pr : ∀q∈Q,q.Prime ∧ q≠2) (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠charge → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) (budget : (∑q∈Q,(q+1).factorization charge)≤J) (chargePrime : charge.Prime := by decide) :
    let R:=(Q.filter (fun r=>r≤B))
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈R,(1+1/(q:ℚ)))*(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (((R.filter (fun r=>∀q∈R,¬r∣q+1))).card+(J-(∑q∈R,(q+1).factorization charge))) := by
  classical
  intro R
  let X := Q\R
  have sub : R⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨qs,no⟩ := mem_sdiff.mp h
    by_contra! le; exact no (mem_filter.mpr ⟨qs,le⟩)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  let D := N.filter (fun q=>g q=charge)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have dn : D⊆N := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p (xs hp)).1.pos)
    (fun p hp hc=>by
      have le := two_mul_le (pr _ (xs hc)).1 (pr _ (xs hc)).2 (pr p (xs hp)).1 (pr p (xs hp)).2 (hg p).1
      have := (pr _ (xs hc)).1.two_le; omega)
    (fun p hp q hq hc he=>unique _ (xs hc) p (xs hp) q (xs hq) (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p (xs hp)).1.two_le)
    (fun p hp hc=>B_step (pr _ (xs hc)).1.two_le
      (two_mul_le (pr _ (xs hc)).1 (pr _ (xs hc)).2 (pr p (xs hp)).1 (pr p (xs hp)).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have one : g q=1 := by by_contra ne; exact nq (mem_filter.mpr ⟨ql,ne⟩)
    exact ⟨(pr q (xs (lx ql))).1,size.trans_lt (above q (lx ql)),
      two_pow_of_no_odd_prime (fun r rp n2 dv=>Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))⟩)
  have child (q : ℕ) (hq : q∈N\D) : g q∈(R.filter (fun r=>∀q∈R,¬r∣q+1)) := by
    obtain ⟨qn,nd⟩ := mem_sdiff.mp hq
    have ne3 : g q≠charge := fun eq=>nd (mem_filter.mpr ⟨qn,eq⟩)
    obtain ⟨ql,ne1⟩ := mem_filter.mp qn
    obtain ⟨px,n2,_⟩ := (hg q).2.2.1 ne1
    have inQ := closed q (xs (lx ql)) (g q) px n2 ne3 (hg q).1
    have small : g q∈R := by
      by_contra no
      exact (mem_filter.mp ql).2 (mem_sdiff.mpr ⟨inQ,no⟩)
    refine mem_filter.mpr ⟨small,?_⟩
    intro s hs dv
    have eq := unique _ inQ q (xs (lx ql)) s (sub hs) (hg q).1 dv
    exact (mem_sdiff.mp (lx ql)).2 (eq ▸ hs)
  have cross : (N\D).card≤((R.filter (fun r=>∀q∈R,¬r∣q+1))).card := Finset.card_le_card_of_injOn g child (by
    intro q hq s hs he
    exact unique _ (sub (mem_filter.mp (child q hq)).1) q (xs (lx (nl (mem_sdiff.mp hq).1))) s
      (xs (lx (nl (mem_sdiff.mp hs).1))) (hg q).1 (he ▸ (hg s).1))
  have paid : D.card≤ (∑q∈X,(q+1).factorization charge) := calc
    _ = ∑ _q∈D,1 := by simp
    _ ≤ ∑q∈D,(q+1).factorization charge := sum_le_sum (fun q h=>by
      obtain ⟨_,g3⟩ := mem_filter.mp h
      exact chargePrime.factorization_pos_of_dvd (by omega) (g3 ▸ (hg q).1))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (dn.trans (nl.trans lx)) (fun _ _ _=>Nat.zero_le _)
  have total : (∑q∈X,(q+1).factorization charge)+(∑q∈R,(q+1).factorization charge)=(∑q∈Q,(q+1).factorization charge) := Finset.sum_sdiff sub
  have cards := Finset.card_sdiff_add_card_eq_card dn
  have count : N.card≤((R.filter (fun r=>∀q∈R,¬r∣q+1))).card+(J-(∑q∈R,(q+1).factorization charge)) := by omega
  have b2 : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have base : 1≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := by
    have k : (2:ℚ)≤B := by exact_mod_cast b2
    apply (le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mpr; linarith
  have pos (q : ℕ) (hq : q∈X) : 0≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := by
    have k : (1:ℚ)<q := by exact_mod_cast (pr q (xs hq)).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have top : (∏q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q)≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^(((R.filter (fun r=>∀q∈R,¬r∣q+1))).card+(J-(∑q∈R,(q+1).factorization charge))) := calc
    _ ≤ ∏_q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := prod_le_prod (fun q h=>pos q (lx (nl h)))
      (fun q h=>B_anti b2 (above q (lx (nl h))).le)
    _ = (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^N.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ base count
  have all : (∏q∈X,(1+1/(q:ℚ)))≤(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (((R.filter (fun r=>∀q∈R,¬r∣q+1))).card+(J-(∑q∈R,(q+1).factorization charge))) := by
    apply path.trans
    rw [←prod_sdiff nl (f:=(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
    exact mul_le_mul top leaf (prod_nonneg (fun q h=>pos q (lx (mem_sdiff.mp h).1)))
      (pow_nonneg (zero_le_one.trans base) _)
  rw [←prod_sdiff sub (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm]
  exact mul_le_mul_of_nonneg_left all (prod_nonneg (fun _ _=>by positivity))

end OMA.ThreeCharged

namespace OMA.ThreeCharged
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) : (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

theorem exceed {charge : ℕ} {offPrimes : Finset ℕ} {Q P : Finset ℕ} {J : ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉offPrimes) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization charge)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b : ℕ} (pref : (Q.filter (fun r=>r≤b))=P) (gt : hi<(∏q∈P,(1+1/(q:ℚ)))) : False := by
  have sub : P ⊆ Q := pref ▸ Finset.filter_subset _ _
  exact (not_lt_of_ge (le_trans (grow sub) mod.2.2.2.2.2.2.2)) gt

private theorem next_form {charge : ℕ} {offPrimes : Finset ℕ} {Q P : Finset ℕ} {J : ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉offPrimes) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization charge)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b q : ℕ} (pref : (Q.filter (fun r=>r≤b))=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) (chargePrime : charge.Prime := by decide) (chargeOdd : charge≠2 := by decide) :
    ∃ I∈((P.filter (fun r=>∀q∈P,¬r∣q+1))).powerset, ∃i≤J-(∑q∈P,(q+1).factorization charge), ∃j, j≤Nat.log 2 (q+1) ∧ q+1=2^j*charge^i*(∏r∈I,r) := by
  classical
  have pos : q+1≠0 := by omega
  let T := (q+1).primeFactors.erase 2
  let I := T.erase charge
  have inc : I⊆(P.filter (fun r=>∀q∈P,¬r∣q+1)) := by
    intro r h
    obtain ⟨not3,hT⟩ := Finset.mem_erase.mp h
    obtain ⟨not2,rm⟩ := Finset.mem_erase.mp hT
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
    have inQ := mod.2.2.1 q qm r rp not2 not3 rd
    have lt := OMA.LayerBudget.two_mul_le rp not2 (mod.1 q qm).1 (mod.1 q qm).2 rd
    have rlt : r<q := by have := rp.two_le; omega
    have bound : r≤b := by by_contra! bg; have := first r inQ bg; omega
    refine Finset.mem_filter.mpr ⟨pref ▸ Finset.mem_filter.mpr ⟨inQ,bound⟩,?_⟩
    intro t ht dv
    have htq := Finset.mem_filter.mp (pref.symm ▸ ht : t∈(Q.filter (fun r=>r≤b)))
    have eq := mod.2.2.2.1 r inQ q qm t htq.1 rd dv
    omega
  have p2 := (mod.1 q qm).1.odd_of_ne_two (mod.1 q qm).2
  have two : 2∈(q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by have := Nat.odd_iff.mp p2; omega,pos⟩
  let j := (q+1).factorization 2
  have jlo : 2^j∣q+1 := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr le_rfl
  have prod : (∏r∈(q+1).primeFactors,r^(q+1).factorization r)=q+1 := Nat.prod_factorization_pow_eq_self pos
  rw [←Finset.mul_prod_erase _ (fun r=>r^(q+1).factorization r) two] at prod
  let i := (q+1).factorization charge
  have pc : P⊆Q := pref ▸ filter_subset _ _
  have fresh : q∉P := fun h=>by have z := (mem_filter.mp (pref.symm ▸ h : q∈(Q.filter (fun r=>r≤b)))).2; omega
  have budget : i≤J-(∑q∈P,(q+1).factorization charge) := by
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset qm pc)
      (f:=fun x : ℕ=>(x+1).factorization charge) (fun _ _ _=>Nat.zero_le _)
    rw [Finset.sum_insert fresh] at inc
    change i+(∑q∈P,(q+1).factorization charge)≤ (∑q∈Q,(q+1).factorization charge) at inc
    have bs := mod.2.2.2.2.2.1; omega
  have three : (∏r∈T,r^(q+1).factorization r)=charge^i*(∏r∈I,r^(q+1).factorization r) := by
    by_cases ot : charge∈T
    · exact (Finset.mul_prod_erase T (fun r=>r^(q+1).factorization r) ot).symm
    · have off : ¬charge∣q+1 := fun dv=>ot (mem_erase.mpr ⟨chargeOdd,Nat.mem_primeFactors.mpr ⟨chargePrime,dv,pos⟩⟩)
      dsimp [i,I]
      rw [Nat.factorization_eq_zero_of_not_dvd off,erase_eq_of_notMem ot,pow_zero,one_mul]
  change 2^j*(∏r∈T,r^(q+1).factorization r)=q+1 at prod
  rw [three,←mul_assoc] at prod
  refine ⟨I,Finset.mem_powerset.mpr inc,i,budget,j,Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (by omega) jlo),?_⟩
  rw [←prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r h
  obtain ⟨not3,hT⟩ := Finset.mem_erase.mp h
  obtain ⟨not2,rm⟩ := Finset.mem_erase.mp hT
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have vl := rp.factorization_pos_of_dvd pos rd
  have lim : ¬2≤(q+1).factorization r := fun big => (mod.2.2.2.2.1 q qm r rp not2 not3) (by simpa only [pow_two] using (rp.pow_dvd_iff_le_factorization pos).mpr big)
  rw [show (q+1).factorization r=1 by omega,pow_one]

theorem checked_factors {charge : ℕ} {offPrimes : Finset ℕ} {A R D : Finset ℕ} {b B J rem : ℕ}
    (h : (∀ I∈A.powerset, ∀ i∈Finset.range (rem+1), ∀ j∈Finset.range (J+1), let q := 2^j*charge^i*(∏r∈I,r)-1
    b<q → q≤B → q∉offPrimes → q∉R → ∃ r∈D, 1<r ∧ r<q ∧ q%r=0)) : (∀ I∈A.powerset, ∀ i∈Finset.range (rem+1), ∀ j∈Finset.range (J+1), let q := 2^j*charge^i*(∏r∈I,r)-1
    b<q → q≤B → q∉offPrimes → q∉R → ¬q.Prime) := by
  intro I hi i ii j hj q bq qB off qr
  obtain ⟨r,_,r1,rq,rd⟩ := h I hi i ii j hj bq qB off qr
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero rd) r1 rq

theorem branch {charge : ℕ} {offPrimes : Finset ℕ} {Q P A R : Finset ℕ} {K : ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉offPrimes) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠charge → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization charge)≤K ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) {b B J n rem : ℕ} (pref : (Q.filter (fun r=>r≤b))=P)
    (aEq : (P.filter (fun r=>∀q∈P,¬r∣q+1))=A) (left : K-(∑q∈P,(q+1).factorization charge)=rem) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J) (small : (∏q∈P,(1+1/(q:ℚ)))*((((B:ℚ)+1)/((B:ℚ)-1))^(A.card+rem)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3))) < lo)
    (checked : (∀ I∈A.powerset, ∀ i∈Finset.range (rem+1), ∀ j∈Finset.range (J+1), let q := 2^j*charge^i*(∏r∈I,r)-1
    b<q → q≤B → q∉offPrimes → q∉R → ¬q.Prime)) (chargePrime : charge.Prime := by decide) (chargeOdd : charge≠2 := by decide) : ∃q∈R, (Q.filter (fun r=>r≤q))=insert q P := by
  classical
  have non : (Q.filter (fun q => b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : (Q.filter (fun r=>r≤B))=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q => b<q ∧ q≤B) := Finset.mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h => ⟨h.1,h.2.trans rise⟩
    have h := tail on nmin cut mod.1 mod.2.2.1 mod.2.2.2.1 mod.2.2.2.2.2.1 chargePrime
    dsimp only at h
    rw [same,aEq,left] at h
    exact (not_lt_of_ge (mod.2.2.2.2.2.2.1.trans h)) small
  let q := (Q.filter (fun q => b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := Finset.mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,i,il,j,jl,shape⟩ := next_form mod pref inQ bq first chargePrime chargeOdd
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    have jl' := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*charge^i*(∏r∈I,r)-1=q := by omega
    have checked' := checked I im i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega))
    dsimp only at checked'; rw [s] at checked'
    exact checked' bq qB (mod.2.1 q inQ) nmem (mod.1 q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [Finset.mem_filter,Finset.mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩

theorem initial {Q : Finset ℕ} {J : ℕ} {lo hi : ℚ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi)) : (Q.filter (fun r=>r≤5))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,n2⟩ := mod.1 q mem
  have off := mod.2.1 q mem
  change q≤5 at bound
  interval_cases q <;> contradiction

end OMA.ThreeCharged

namespace OMA.ThreeCharged
open Finset
section
variable {Q : Finset ℕ}
variable (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤1 ∧ (1499999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1500001/1000000:ℚ)))
include m
private theorem threehalves7 (pref : (Q.filter (fun r=>r≤23))=({23,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,23} : Finset ℕ)) (B:=31) (J:=5) (n:=3) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem threehalves6 (pref : (Q.filter (fun r=>r≤23))=({23,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,23} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({5} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem threehalves5 (pref : (Q.filter (fun r=>r≤13))=({13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (R:=({23} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact threehalves6 m added

private theorem threehalves4 (pref : (Q.filter (fun r=>r≤43))=({43,13,11,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,43} : Finset ℕ)) (B:=63) (J:=6) (n:=5) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem threehalves3 (pref : (Q.filter (fun r=>r≤13))=({13,11,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,13} : Finset ℕ)) (B:=46) (J:=5) (n:=5) (R:=({43} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact threehalves4 m added

private theorem threehalves2 (pref : (Q.filter (fun r=>r≤11))=({11,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,11} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (R:=({13} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact threehalves3 m added

private theorem threehalves1 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7} : Finset ℕ)) (B:=24) (J:=4) (n:=3) (R:=({11,13,23} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact threehalves2 m added
  · exact threehalves5 m added
  · exact threehalves7 m added

private theorem threehalves0 (pref : (Q.filter (fun r=>r≤5))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=8) (J:=3) (n:=3) (R:=({7} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact threehalves1 m added

end

theorem threehalves {Q : Finset ℕ} (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤1 ∧ (1499999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1500001/1000000:ℚ))) : False := threehalves0 m (initial m)
section
variable {Q : Finset ℕ}
variable (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤2 ∧ (1124999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1125001/1000000:ℚ)))
include m
private theorem nineeighths27 (pref : (Q.filter (fun r=>r≤127))=({127,47,23} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,47,127} : Finset ℕ)) (B:=149) (J:=7) (n:=7) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths26 (pref : (Q.filter (fun r=>r≤47))=({47,23} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,47} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (R:=({127} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths27 m added

private theorem nineeighths25 (pref : (Q.filter (fun r=>r≤23))=({23} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23} : Finset ℕ)) (B:=78) (J:=6) (n:=5) (R:=({47} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths26 m added

private theorem nineeighths24 (pref : (Q.filter (fun r=>r≤17))=({17} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({17} : Finset ℕ)) (B:=55) (J:=5) (n:=5) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths23 (pref : (Q.filter (fun r=>r≤131))=({131,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({131} : Finset ℕ)) (B:=131) (J:=7) (n:=7) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths22 (pref : (Q.filter (fun r=>r≤263))=({263,127,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({127,263} : Finset ℕ)) (B:=302) (J:=8) (n:=7) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths21 (pref : (Q.filter (fun r=>r≤191))=({191,127,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,191} : Finset ℕ)) (B:=508) (J:=8) (n:=7) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths20 (pref : (Q.filter (fun r=>r≤131))=({131,127,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({127,131} : Finset ℕ)) (B:=424) (J:=8) (n:=7) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths19 (pref : (Q.filter (fun r=>r≤127))=({127,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127} : Finset ℕ)) (B:=352) (J:=8) (n:=7) (R:=({131,191,263} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact nineeighths20 m added
  · exact nineeighths21 m added
  · exact nineeighths22 m added

private theorem nineeighths18 (pref : (Q.filter (fun r=>r≤1033))=({1033,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({127,1033} : Finset ℕ)) (B:=7404) (J:=12) (n:=11) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,17,23} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths17 (pref : (Q.filter (fun r=>r≤16381))=({16381,8191,751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,751,16381} : Finset ℕ)) (B:=29759) (J:=14) (n:=13) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths16 (pref : (Q.filter (fun r=>r≤8191))=({8191,751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,751,8191} : Finset ℕ)) (B:=24252) (J:=14) (n:=13) (R:=({16381} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths17 m added

private theorem nineeighths15 (pref : (Q.filter (fun r=>r≤16381))=({16381,8191,6007,751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,6007,16381} : Finset ℕ)) (B:=46773) (J:=15) (n:=15) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,181} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths14 (pref : (Q.filter (fun r=>r≤8191))=({8191,6007,751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,6007,8191} : Finset ℕ)) (B:=34470) (J:=15) (n:=15) (R:=({16381} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,41} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths15 m added

private theorem nineeighths13 (pref : (Q.filter (fun r=>r≤6007))=({6007,751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,6007} : Finset ℕ)) (B:=21017) (J:=14) (n:=13) (R:=({8191} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,41} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths14 m added

private theorem nineeighths12 (pref : (Q.filter (fun r=>r≤751))=({751,127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,751} : Finset ℕ)) (B:=13276) (J:=13) (n:=13) (R:=({6007,8191} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,17,19,23,37} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact nineeighths13 m added
  · exact nineeighths16 m added

private theorem nineeighths11 (pref : (Q.filter (fun r=>r≤127))=({127,47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,47,127} : Finset ℕ)) (B:=3980) (J:=11) (n:=11) (R:=({751,1033} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11,19,23,31} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact nineeighths12 m added
  · exact nineeighths18 m added

private theorem nineeighths10 (pref : (Q.filter (fun r=>r≤47))=({47,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,47} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (R:=({127} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact nineeighths11 m added

private theorem nineeighths9 (pref : (Q.filter (fun r=>r≤383))=({383,43,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({43,383} : Finset ℕ)) (B:=1079) (J:=10) (n:=9) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths8 (pref : (Q.filter (fun r=>r≤257))=({257,43,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({257} : Finset ℕ)) (B:=823) (J:=9) (n:=9) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths7 (pref : (Q.filter (fun r=>r≤191))=({191,43,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({43,191} : Finset ℕ)) (B:=2048) (J:=11) (n:=11) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,23} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem nineeighths6 (pref : (Q.filter (fun r=>r≤127))=({127,43,11} : Finset ℕ)) : False := by
  exact exceed m pref (by decide +kernel)
private theorem nineeighths5 (pref : (Q.filter (fun r=>r≤47))=({47,43,11} : Finset ℕ)) : False := by
  exact exceed m pref (by decide +kernel)
private theorem nineeighths4 (pref : (Q.filter (fun r=>r≤43))=({43,11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({43} : Finset ℕ)) (B:=634) (J:=9) (n:=9) (R:=({47,127,191,257,383} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact nineeighths5 m added
  · exact nineeighths6 m added
  · exact nineeighths7 m added
  · exact nineeighths8 m added
  · exact nineeighths9 m added

private theorem nineeighths3 (pref : (Q.filter (fun r=>r≤23))=({23,11} : Finset ℕ)) : False := by
  exact exceed m pref (by decide +kernel)
private theorem nineeighths2 (pref : (Q.filter (fun r=>r≤11))=({11} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11} : Finset ℕ)) (B:=161) (J:=7) (n:=7) (R:=({23,43,47,127,131} : Finset ℕ)) (rem:=1) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact nineeighths3 m added
  · exact nineeighths4 m added
  · exact nineeighths10 m added
  · exact nineeighths19 m added
  · exact nineeighths23 m added

private theorem nineeighths1 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  exact exceed m pref (by decide +kernel)
private theorem nineeighths0 (pref : (Q.filter (fun r=>r≤5))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=43) (J:=5) (n:=5) (R:=({7,11,17,23} : Finset ℕ)) (rem:=2) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact nineeighths1 m added
  · exact nineeighths2 m added
  · exact nineeighths24 m added
  · exact nineeighths25 m added

end

theorem nineeighths {Q : Finset ℕ} (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤2 ∧ (1124999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1125001/1000000:ℚ))) : False := nineeighths0 m (initial m)
section
variable {Q : Finset ℕ}
variable (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤0 ∧ (1249999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1250001/1000000:ℚ)))
include m
private theorem fivefourths5 (pref : (Q.filter (fun r=>r≤127))=({127,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,127} : Finset ℕ)) (B:=646) (J:=9) (n:=9) (R:=(∅ : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem fivefourths4 (pref : (Q.filter (fun r=>r≤127))=({127,103,13,7} : Finset ℕ)) : False := by
  exact exceed m pref (by decide +kernel)
private theorem fivefourths3 (pref : (Q.filter (fun r=>r≤103))=({103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({103} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (R:=({127} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact fivefourths4 m added

private theorem fivefourths2 (pref : (Q.filter (fun r=>r≤13))=({13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13} : Finset ℕ)) (B:=208) (J:=7) (n:=7) (R:=({103,127} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact fivefourths3 m added
  · exact fivefourths5 m added

private theorem fivefourths1 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (R:=({13} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact fivefourths2 m added

private theorem fivefourths0 (pref : (Q.filter (fun r=>r≤5))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=8) (J:=3) (n:=3) (R:=({7} : Finset ℕ)) (rem:=0) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact fivefourths1 m added

end

theorem fivefourths {Q : Finset ℕ} (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤0 ∧ (1249999/1000000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(1250001/1000000:ℚ))) : False := fivefourths0 m (initial m)
end OMA.ThreeCharged

namespace OMA.ThreeQuinticGaps
open Finset OMA.ThreeCharged

private theorem used_bound {C t j : ℕ} {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ q≠3) (flat : C*(∏q∈Q,(q+1))=2^t*3^j*(∏q∈Q,q)) :
    (∑q∈Q,(q+1).factorization 3)≤j := by
  have qp : (∏q∈Q,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈Q,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) (by positivity)) qp) flat.symm
  have right : ¬3∣(∏q∈Q,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q qs).1).mp dv).symm
  have n2 : ¬3∣2^t := fun d=>(by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)
  have v := congrArg (fun n : ℕ=>n.factorization 3) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*3^j≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) (by positivity : 3^j≠0),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,
    Nat.factorization_pow_self Nat.prime_three,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈Q)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem model {C t j J : ℕ} {Q : Finset ℕ} {lo hi : ℚ}
    (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) (no5 : 5∉Q) (no31 : 31∉Q) (no61 : 61∉Q)
    (flat : C*(∏q∈Q,(q+1))=2^t*3^j*(∏q∈Q,q)) (jj : j≤J)
    (low : lo≤(∏q∈Q,(1+1/(q:ℚ)))) (high : (∏q∈Q,(1+1/(q:ℚ)))≤hi) : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,31,61}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi) := by
  have pair q (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈Q,(q+1))=2^t*3^j*(∏q∈Q,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣3^j) : r∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rr Nat.prime_three).mp (rr.dvd_of_dvd_pow dv))
  obtain ⟨cl,_,un,_,_,simple,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker eq
  refine ⟨pair,?_,(fun q qs r rr n2 n3=>cl r rr n2 (by simpa using n3) q qs),
    (fun r rs=>un r (pr r rs).1 (pr r rs).2.1 (by simpa using (pr r rs).2.2)),
    (fun q qs r rr n2 n3=>simple r rr n2 (by simpa using n3) q qs),
    (used_bound (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩) flat).trans jj,low,high⟩
  intro q qs h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (pr 3 qs).2.2 rfl
  · exact no5 qs
  · exact no31 qs
  · exact no61 qs

/-- An absolute radius of one millionth is excluded at each of the
three rational limits, with the indicated bound on the charge to three. -/
theorem gaps {C t j : ℕ} {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (no5 : 5∉Q) (no31 : 31∉Q) (no61 : 61∉Q)
    (flat : C*(∏q∈Q,(q+1))=2^t*3^j*(∏q∈Q,q)) :
    (j≤1 → |(∏q∈Q,(1+1/(q:ℚ)))-3/2|≤1/1000000 → False) ∧
    (j≤2 → |(∏q∈Q,(1+1/(q:ℚ)))-9/8|≤1/1000000 → False) ∧
    (j=0 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/1000000 → False) := by
  constructor
  · intro j1 close
    obtain ⟨l,u⟩ := abs_le.mp close
    exact threehalves (model pr no5 no31 no61 flat j1 (by linarith) (by linarith))
  constructor
  · intro j2 close
    obtain ⟨l,u⟩ := abs_le.mp close
    exact nineeighths (model pr no5 no31 no61 flat j2 (by linarith) (by linarith))
  · intro j0 close
    obtain ⟨l,u⟩ := abs_le.mp close
    exact fivefourths (model pr no5 no31 no61 flat j0.le (by linarith) (by linarith))

end OMA.ThreeQuinticGaps

/- The fifth-power cores 3⁵ and 5⁵ in the two-modulo-four binary class. -/
namespace OMA.ThreeQuintic
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget
open OMA.GaussianWeight (le_weight_power)

private theorem reduced {m l : ℕ} (idx : m=2*l+1) (large : 30≤l) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*244*(∏q∈S,(q+1))=2^(2*m+1)*3^5*(∏q∈S,q)) :
    ∃ P, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∉P ∧ 31∉P ∧ 61∉P ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))=2^(2*m-8)*3^4*(∏q∈P,q) := by
  classical
  have om : Odd m := ⟨l,by omega⟩
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m om
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa only [one_mul] using h
  have ker (q : ℕ) (pq : q.Prime) (d : q∣3^5) : q∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,seed,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have h5 := seed 5 (by decide) (by decide) (by decide) (by simpa using om.nat_add_dvd_pow_add_pow 4 1)
  have h61 := fixed 61 (by decide) (by decide) (by decide) (by decide)
  have h31 := step 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
  let B : Finset ℕ := {5,31,61}
  have sub : B⊆S := by
    intro q h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  refine ⟨S\B,fun q h=>⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2,
    fun eq=>off (eq ▸ sdiff_subset h)⟩,by simp [B],by simp [B],by simp [B],?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=11904 := by decide
  have ps : ∏q∈B,q=9455 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-8)*512 := by
    rw [show 2*m+1=(2*m-8)+9 by omega,pow_add]; rfl
  rw [pb,ps,←factor_pair om,eg,ep] at flat
  nlinarith only [flat]

private theorem alloc {m t j C : ℕ} (jl : j≤4) (lo : 99*2^m≤100*C) (hi : 100*C≤101*2^m)
    (lower : C ≤ 2^t*3^j) (upper : 256*(2^t*3^j) ≤ 405*C) :
    (j=0 ∧ t=m) ∨ (j=1 ∧ m=t+1) ∨ (j=2 ∧ m=t+3) ∨ (j=4 ∧ m=t+6) := by
  have pos : 0<(2:ℕ)^m := by positivity
  interval_cases j <;> norm_num at lower upper
  · left
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+1≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at ex
      omega
  · right; left
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+2≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+0 by omega)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · right; right; left
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+4≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+2 by omega)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · by_cases h : t+5≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+4 by omega)
      rw [pow_add] at ex
      norm_num at ex
      omega
  · right; right; right
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+7≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex
      norm_num at ex
      omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+5 by omega)
      rw [pow_add] at ex
      norm_num at ex
      omega
theorem five {m : ℕ} {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(5^5+1)*(∏q∈S,(q+1))=2^(2*m+1)*5^5*(∏q∈S,q)) : False := by
  have ker (q : ℕ) (pq : q.Prime) (d : q∣5^5) : q∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 5)).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨_,_,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have s := fixed 521 (by norm_num1) (by decide) (by decide) (by decide)
  apply Generic.S_sq pr ker flat Nat.prime_three (by decide) (by decide)
  exact (((by decide : 3*3∣521+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ=>q+1) s)).mul_left _)

/-- The two conjugates differ from 2^m by at most 2^(l+1)+1. -/
private theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

private theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]

/-- The large 3⁵ case reduces to three short rational gaps, with at most
two outstanding copies of the exceptional prime three in the tested component. -/
theorem bound_with_gaps
    (gap : ∀{C t j : ℕ} {Q : Finset ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) →
      5∉Q → 31∉Q → 61∉Q → C*(∏q∈Q,(q+1))=2^t*3^j*(∏q∈Q,q) →
      ((j≤1 ∧ |(∏q∈Q,(1+1/(q:ℚ)))-3/2|≤1/1000000) ∨
       (j≤2 ∧ |(∏q∈Q,(1+1/(q:ℚ)))-9/8|≤1/1000000) ∨
       (j=0 ∧ |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/1000000)) → False)
    {m l : ℕ} (idx : m=2*l+1) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*244*(∏q∈S,(q+1))=2^(2*m+1)*3^5*(∏q∈S,q)) : l<30 := by
  classical
  by_contra! lg
  obtain ⟨P,ord,o5,o31,o61,red⟩ := reduced idx lg pr off flat
  have om : Odd m := ⟨l,by omega⟩
  have dvs := other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at dvs
  rw [one_mul] at dvs
  let K := (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5
  have gs : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*K := (Nat.mul_div_cancel' dvs).symm
  have pair := factor_pair om
  rw [gs,show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at pair
  have expo : 2^(2*m-8)*256=(2:ℕ)^(2*m) := by
    change 2^(2*m-8)*2^8=(2:ℕ)^(2*m); rw [←pow_add]; congr 1; omega
  have pos : 0<(2:ℕ)^m := by positivity
  have ppos := Finset.prod_pos (s:=P) (fun q h=>(ord q h).1.pos)
  have MM : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K) := by nlinarith only [pair]
  have whole : 256*(∏q∈P,(q+1))≤405*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K))*(256*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ MM
         _ = 5*256*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))) := by dsimp [K]; ring
         _ = _ := by rw [red,←expo]; ring
  obtain ⟨T,ts,t,j,j4,eq,lb,ub⟩ := OMA.ElevenComponent.component_divisor Nat.prime_three ord red
  have cap : 256*(2^t*3^j)≤405*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by
    apply Nat.le_of_mul_le_mul_right _ ppos
    calc _ = 256*(2^t*3^j*(∏q∈P,q)) := by ring
         _ ≤ 256*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ ub
         _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(256*(∏q∈P,(q+1))) := by ring
         _ ≤ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(405*(∏q∈P,q)) := Nat.mul_le_mul_left _ whole
         _ = _ := by ring
  obtain ⟨⟨fl,fu⟩,⟨gl,gu⟩⟩ := margins idx lg
  have tp := Finset.prod_pos (s:=T) (fun q h=>(ord q (ts h)).1.pos)
  have fg : 0<(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by omega
  have tpr q (h : q∈T) := (ord q (ts h)).1
  have tgap := gap (fun q h=>ord q (ts h)) (fun h=>o5 (ts h)) (fun h=>o31 (ts h)) (fun h=>o61 (ts h)) eq
  obtain ⟨rfl,et⟩ | ⟨rfl,et⟩ | ⟨rfl,et⟩ | ⟨rfl,et⟩ :=
    alloc (m:=m) j4 (by omega) (by omega) lb cap
  · exact OMA.CubicSmall.lower_pure_false idx (by omega) tpr (by simpa only [et,pow_zero,mul_one] using eq)
  · apply tgap; left; refine ⟨by decide,?_⟩
    apply window (C:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) (X:=2^m) (k:=2) (b:=3) tpr fg (by decide) (by decide) fl fu
    rw [show (2:ℕ)^m=2^t*2 by rw [et,pow_succ]]; linear_combination 2*eq
  · apply tgap; right; left; refine ⟨by decide,?_⟩
    apply window (C:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) (X:=2^m) (k:=8) (b:=9) tpr fg (by decide) (by decide) fl fu
    rw [show (2:ℕ)^m=2^t*8 by rw [et,pow_add]; rfl]; linear_combination 8*eq
  · let R := P\T
    have rs : R⊆P := Finset.sdiff_subset
    have rp q (h : q∈R) := (ord q (rs h)).1
    have h : 2^(2*m-8)=(2:ℕ)^t*2^(m-2) := by rw [←pow_add]; congr 1; omega
    rw [←Finset.prod_sdiff ts (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff ts (f:=fun q : ℕ=>q),h] at red
    have comp : K*(∏q∈R,(q+1))=2^(m-2)*(∏q∈R,q) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^t*3^4*(∏q∈T,q) by positivity)
      calc _ = ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1)))*(K*(∏q∈R,(q+1))) := by rw [eq]
           _ = _ := by dsimp only [R,K]; linear_combination red
    apply gap (C:=K) (t:=m-2) (j:=0) (fun q h=>ord q (rs h))
      (fun h=>o5 (rs h)) (fun h=>o31 (rs h)) (fun h=>o61 (rs h)) (by simpa only [pow_zero,mul_one] using comp)
    right; right; refine ⟨rfl,?_⟩
    apply window (C:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)) (X:=2^m) (k:=4) (b:=5) rp (by omega) (by decide) (by decide) gl gu
    have hh : (2:ℕ)^m=4*2^(m-2) := by
      change (2:ℕ)^m=2^2*2^(m-2); rw [←pow_add]; congr 1; omega
    rw [gs,hh]; linear_combination 20*comp

/-- For c=3⁵ every two-modulo-four balance has a=4l+2 with l<30. -/
theorem cut {m l : ℕ} (idx : m=2*l+1) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*244*(∏q∈S,(q+1))=2^(2*m+1)*3^5*(∏q∈S,q)) : l<30 := by
  apply bound_with_gaps _ idx pr off flat
  intro C t j Q ord h5 h31 h61 eq h
  obtain ⟨one,two,zero⟩ := OMA.ThreeQuinticGaps.gaps ord h5 h31 h61 eq
  rcases h with ⟨jl,win⟩ | ⟨jl,win⟩ | ⟨jl,win⟩
  · exact one jl win
  · exact two jl win
  · exact zero jl win

end OMA.ThreeQuintic

/- Small fixed fifth-power cores in the binary residue class two modulo four. -/

/- Fixed divisors exclude fifth-power cores at primes below two hundred. -/

namespace OMA.QuinticExamples
open Finset OMA.LayerBudget

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
/-- Each odd index from five to fifty-nine either repeats the prime five
in the binary seed or has a divisor whose shifts also require five.
This obstruction is uniform in both the exponent of three and the fixed source. -/
theorem binary_collision {m l U e : ℕ} (idx : m=2*l+1) (lo : 2≤l) (hi : l<30)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*3^e*(∏q∈S,q)) : False := by
  have ker (q : ℕ) (pq : q.Prime) (d : q∣3^e) : q∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,seed,_,sep,sq,_,_,_⟩ := Generic.facts pr ker flat
  have odd : Odd m := ⟨l,by omega⟩
  have five : 5∣4^m+1 := by simpa using odd.nat_add_dvd_pow_add_pow 4 1
  have root {q : ℕ} (pq : q.Prime) (big : 5≤q) (dv : q∣4^m+1) : q∈S :=
    seed q pq (by omega) (by simp;omega) dv
  have edge {q r : ℕ} (qr : r.Prime) (big : 5≤r) (hq : q∈S) (dv : r∣q+1) : r∈S :=
    step r qr (by omega) (by simp;omega) q hq dv
  have endpath {q : ℕ} (hq : q∈S) (d : 5∣q+1) : False := sep 5 (by decide) (by decide) (by decide) five q hq d
  let roots : List ℕ := [29,37,397,157,26317,229,277,107367629,5581,149,10169,173,3761,409,15358129,157649]
  have cert : (List.range 30).all (fun l=>decide (l<2) || decide (25∣4^(2*l+1)+1) ||
       roots.any (fun q=>decide (q∣4^(2*l+1)+1)))=true := by decide +kernel
  have result := List.all_eq_true.mp cert l (List.mem_range.mpr hi)
  rw [←idx] at result
  simp only [show ¬l<2 by omega,decide_false,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at result
  rcases result with sq5|⟨q,hq,dv⟩
  · exact sq 5 (by decide) (by decide) (by decide) sq5
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact endpath (root (q:=29) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (edge (r:=19) (by norm_num1) (by decide) (root (q:=37) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (edge (r:=199) (by norm_num1) (by decide) (root (q:=397) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (edge (r:=79) (by norm_num1) (by decide) (root (q:=157) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (edge (r:=13159) (by norm_num1) (by decide) (root (q:=26317) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (root (q:=229) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (edge (r:=139) (by norm_num1) (by decide) (root (q:=277) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (root (q:=107367629) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (edge (r:=349) (by norm_num1) (by decide) (edge (r:=2791) (by norm_num1) (by decide) (root (q:=5581) (by norm_num1) (by decide) dv) (by decide)) (by decide)) (by decide)
  · exact endpath (root (q:=149) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (root (q:=10169) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (edge (r:=29) (by norm_num1) (by decide) (root (q:=173) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (edge (r:=19) (by norm_num1) (by decide) (root (q:=3761) (by norm_num1) (by decide) dv) (by decide)) (by decide)
  · exact endpath (root (q:=409) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (root (q:=15358129) (by norm_num1) (by decide) dv) (by decide)
  · exact endpath (root (q:=157649) (by norm_num1) (by decide) dv) (by decide)

/-- For the two remaining indices the shifts 61 to 31 already demand eight twos. -/
theorem three_small {m l : ℕ} (idx : m=2*l+1) (hi : l<30)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*244*(∏q∈S,(q+1))=2^(2*m+1)*3^5*(∏q∈S,q)) : False := by
  by_cases large : 2≤l
  · exact binary_collision idx large hi pr flat
  have ker (q : ℕ) (pq : q.Prime) (d : q∣3^5) : q∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,_,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have s := fixed 61 (by decide) (by decide) (by decide) (by decide)
  have t := step 31 (by decide) (by decide) (by decide) 61 s (by decide)
  let A : Finset ℕ := {31,61}
  have sub : A⊆S := by
    intro q h
    simp only [A, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have db : 256∣244*(∏q∈A,(q+1)) := by decide
  have dvd := db.trans (Nat.mul_dvd_mul_left 244 (prod_dvd_prod_of_subset A S (fun q : ℕ=>q+1) sub))
  have full : 256∣(4^m+1)*244*(∏q∈S,(q+1)) := by rw [Nat.mul_assoc]; exact dvd.mul_left _
  rw [flat,Nat.mul_assoc] at full
  have co : Nat.Coprime (2^8) (3^5*(∏q∈S,q)) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (by decide) (Nat.Coprime.prod_right (fun q h=>
      (Nat.coprime_primes Nat.prime_two (pr q h).1).mpr (pr q h).2.symm))
  have dv := co.dvd_of_dvd_mul_right full
  have upper := Nat.le_of_dvd (Nat.two_pow_pos (2*m+1)) dv
  exact (Nat.not_lt_of_ge upper) (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))

/-- No balance with fifth-power core 3 exists in this binary residue class. -/
theorem three {m : ℕ} (om : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*(3^5+1)*(∏q∈S,(q+1))=2^(2*m+1)*3^5*(∏q∈S,q)) : False := by
  obtain ⟨l,eq⟩ := om
  have idx : m=2*l+1 := by omega
  exact three_small idx (OMA.ThreeQuintic.cut idx pr off flat) pr flat

end OMA.QuinticExamples

/- All admissible next primes are generated from the unused shifted divisors.
Fourteen finite prefixes suffice for the interval from 249/200 to 5/4. -/
namespace OMA.QuarterGap
open Finset
open OMA.PureGap (exceed branch checked_factors)

section Certificate
variable {Q : Finset ℕ}
variable (model : ((∀q∈Q,q.Prime ∧ q≠2) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → r∣q+1 → r∈Q) ∧
      (∀r∈Q, ∀q∈Q, ∀y∈Q, r∣q+1 → r∣y+1 → q=y) ∧
      (∀q∈Q, ∀r, r.Prime → r≠2 → ¬r*r∣q+1) ∧
      (249/200:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(5/4:ℚ)))
include model

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case13 (pref : (Q.filter (fun r=>r≤127))=({127,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,31,127} : Finset ℕ)) (B:=150) (J:=7) (n:=7) (R:=(∅ : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case12 (pref : (Q.filter (fun r=>r≤223))=({223,127,61,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({61,127,223} : Finset ℕ)) (B:=310) (J:=8) (n:=7) (R:=(∅ : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case11 (pref : (Q.filter (fun r=>r≤127))=({127,61,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,61,127} : Finset ℕ)) (B:=252) (J:=7) (n:=7) (R:=({223} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact case12 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case10 (pref : (Q.filter (fun r=>r≤61))=({61,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,61} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (R:=({127} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact case11 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case9 (pref : (Q.filter (fun r=>r≤31))=({31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,31} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (R:=({61,127} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact case10 model added
  · exact case13 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case8 (pref : (Q.filter (fun r=>r≤1663))=({1663,127,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({127,1663} : Finset ℕ)) (B:=2048) (J:=11) (n:=11) (R:=(∅ : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,23} : Finset ℕ)) (by decide +kernel))
  simp at mem

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case7 (pref : (Q.filter (fun r=>r≤127))=({127,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,127} : Finset ℕ)) (B:=1829) (J:=10) (n:=9) (R:=({1663} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact case8 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case6 (pref : (Q.filter (fun r=>r≤823))=({823,103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({823} : Finset ℕ)) (B:=7885) (J:=12) (n:=11) (R:=(∅ : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,23,29} : Finset ℕ)) (by decide +kernel))
  simp at mem

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case5 (pref : (Q.filter (fun r=>r≤127))=({127,103,13,7} : Finset ℕ)) : False := by
  exact exceed model pref (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case4 (pref : (Q.filter (fun r=>r≤103))=({103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({103} : Finset ℕ)) (B:=2048) (J:=11) (n:=11) (R:=({127,823} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,23} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact case5 model added
  · exact case6 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case3 (pref : (Q.filter (fun r=>r≤31))=({31,13,7} : Finset ℕ)) : False := by
  exact exceed model pref (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case2 (pref : (Q.filter (fun r=>r≤13))=({13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13} : Finset ℕ)) (B:=356) (J:=8) (n:=7) (R:=({31,103,127} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact case3 model added
  · exact case4 model added
  · exact case7 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case1 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7} : Finset ℕ)) (B:=33) (J:=5) (n:=5) (R:=({13,31} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact case2 model added
  · exact case9 model added

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem case0 (pref : (Q.filter (fun r=>r≤6))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=8) (J:=3) (n:=3) (R:=({7} : Finset ℕ)) model pref
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact case1 model added

private theorem impossible : False := by
  apply case0 model
  have off3 : 3∉Q := by
    intro h
    have grow : (∏q∈({3}:Finset ℕ),(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr h)
        (fun q _=>by positivity) (fun q _ _=>le_add_of_nonneg_right (by positivity))
    have bound := grow.trans model.2.2.2.2.2
    norm_num at bound
  have off5 : 5∉Q := fun h=>off3 (model.2.1 5 h 3 (by decide) (by decide) (by decide))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,odd⟩ := model.1 q mem
  change q≤6 at bound
  interval_cases q <;> contradiction

end Certificate

/-- A simple pure forest with abundance at most five fourths has abundance strictly
below 249/200. The estimate applies without assumptions on particular primes. -/
theorem below {Q : Finset ℕ} (prime : ∀q∈Q,q.Prime ∧ q≠2)
    (closed : ∀q∈Q,∀r,r.Prime → r≠2 → r∣q+1 → r∈Q)
    (unique : ∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s)
    (simple : ∀q∈Q,∀r,r.Prime → r≠2 → ¬r*r∣q+1)
    (upper : (∏q∈Q,(1+1/(q:ℚ)))≤5/4) : (∏q∈Q,(1+1/(q:ℚ)))<249/200 := by
  by_contra! lower
  exact impossible ⟨prime,closed,unique,simple,lower,upper⟩

end OMA.QuarterGap

/- Remove the ancestors of all odd core primes. The unaffected forest is
pure and the cost of removing the ancestors is bounded separately at each
core prime, with its exact multiplicity in the flat equation. The path
potential is from futurum-dev's forest bound (PR 65946). -/
namespace OMA.CoreTailSplit
open Finset OMA.LayerBudget

private theorem used_bound {C c t r : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ ¬q∣c) (rp : r.Prime) (r2 : r≠2) (rc : r∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    (∑q∈P,(q+1).factorization r)≤c.factorization r := by
  have qp : (∏q∈P,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈P,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hc.ne') qp) flat.symm
  have right : ¬r∣(∏q∈P,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 (((Nat.prime_dvd_prime_iff_eq rp (pr q qs).1).mp dv) ▸ rc)
  have n2 : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have v := congrArg (fun n : ℕ=>n.factorization r) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*c≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈P)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem factor_one {n : ℕ} (hn : 2≤n) :
    1≤(n:ℚ)/((n:ℚ)-1) := by
  have h : (2:ℚ)≤n := by exact_mod_cast hn
  apply (le_div_iff₀ (by linarith : (0:ℚ)<n-1)).mpr
  linarith

/-- The greatest of k distinct odd primes whose shift is divisible by r
has shift at least 2rk, because the positive shift quotients are distinct. -/
private theorem max_shift {r x : ℕ} (rp : r.Prime) (r2 : r≠2) (D : Finset ℕ)
    (pr : ∀q∈D,q.Prime ∧ q≠2 ∧ r∣q+1) (ub : ∀q∈D,q≤x) (xm : x∈D) :
    2*(r*D.card)≤x+1 := by
  classical
  let f (q : ℕ) := (q+1)/(2*r)
  have hm (q : ℕ) (h : q∈D) : (2*r)*f q=q+1 := by
    obtain ⟨qp,q2,d⟩ := pr q h
    apply Nat.mul_div_cancel'
    exact (rp.odd_of_ne_two r2).coprime_two_left.mul_dvd_of_dvd_of_dvd
      (by have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega) d
  have fp (q : ℕ) (h : q∈D) : 0<f q := by
    have eq := hm q h
    by_contra! hz
    rw [show f q=0 by omega,mul_zero] at eq
    omega
  have count : D.card≤(range (f x)).card := card_le_card_of_injOn (fun q=>f q-1) (by
    intro q h
    have hle : f q≤f x := Nat.div_le_div_right (by have := ub q h; omega)
    have := fp q h
    exact mem_range.mpr (show f q-1<f x by omega)) (by
    intro p hp q hq eq
    change f p-1=f q-1 at eq
    have := fp p hp; have := fp q hq
    have e : f p=f q := by omega
    have ep := hm p hp; have eq := hm q hq
    rw [e] at ep; omega)
  rw [card_range] at count
  calc
    2*(r*D.card) = (2*r)*D.card := (mul_assoc ..).symm
    _ ≤ (2*r)*f x := Nat.mul_le_mul_left (2*r) count
    _ = x+1 := hm x xm

private theorem ranked_fiber {r : ℕ} (rp : r.Prime) (r2 : r≠2) (D : Finset ℕ)
    (pr : ∀q∈D,q.Prime ∧ q≠2 ∧ r∣q+1) :
    (∏q∈D,(((q:ℚ)+1)/(q-1:ℚ)))≤
      ∏i∈range D.card,(((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)) := by
  classical
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert x D hmax ih =>
    have nm : x∉D := fun h=>(Nat.lt_irrefl x) (hmax x h)
    have xm : x∈insert x D := mem_insert_self x D
    have hxc := max_shift rp r2 (insert x D) pr (fun q h=>by
      rcases mem_insert.mp h with rfl | h
      · exact le_rfl
      · exact (hmax q h).le) xm
    have z : 2≤r*(D.card+1) := by
      have h := Nat.mul_le_mul_left r (show 1≤D.card+1 by omega)
      have := rp.two_le; simpa using this.trans (by simpa using h)
    have q1 : (1:ℚ)<x := by exact_mod_cast (pr x xm).1.one_lt
    have rk : (1:ℚ)<(r*(D.card+1):ℕ) := by exact_mod_cast (show 1<r*(D.card+1) by omega)
    rw [card_insert_of_notMem nm] at hxc
    have le : (2:ℚ)*(r*(D.card+1):ℕ)≤x+1 := by exact_mod_cast hxc
    have top : ((x:ℚ)+1)/(x-1:ℚ)≤((r*(D.card+1):ℕ):ℚ)/(((r*(D.card+1):ℕ):ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have nonneg (q : ℕ) (h : q∈D) : 0≤((q:ℚ)+1)/(q-1:ℚ) := by
      have pos : (1:ℚ)<q := by exact_mod_cast (pr q (mem_insert_of_mem h)).1.one_lt
      exact div_nonneg (by positivity) (by linarith)
    rw [prod_insert nm,card_insert_of_notMem nm,prod_range_succ,mul_comm (((x:ℚ)+1)/(x-1:ℚ))]
    exact mul_le_mul (ih fun q h=>pr q (mem_insert_of_mem h)) top (by
      exact div_nonneg (by positivity) (by linarith)) (le_trans (prod_nonneg nonneg) (ih fun q h=>pr q (mem_insert_of_mem h)))

private theorem ranked_terminal_bound {c : ℕ} {P L : Finset ℕ} {g : ℕ→ℕ}
    (sub : L⊆P) (pr : ∀q∈P,q.Prime ∧ q≠2)
    (endpt : ∀q∈L,g q∈c.primeFactors ∧ g q≠2 ∧ g q∣q+1)
    (budget : ∀r∈c.primeFactors,r≠2 → (∑q∈P,(q+1).factorization r)≤c.factorization r) :
    (∏q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤∏r∈c.primeFactors,∏i∈range (c.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)) := by
  classical
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
  rw [←prod_fiberwise_of_maps_to (fun q h=>(endpt q h).1) β]
  apply prod_le_prod
  · intro r hr; apply prod_nonneg
    intro q h
    have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub (mem_filter.mp h).1)).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  intro r hr
  let D := L.filter (g · = r)
  have rp := Nat.prime_of_mem_primeFactors hr
  have one (i : ℕ) : 1≤((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1) := by
    apply factor_one
    simpa using (show 2≤r*1 from by simpa using rp.two_le).trans (Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
  by_cases n2 : r=2
  · have empty : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro q h; obtain ⟨hL,eq⟩ := mem_filter.mp h; exact (endpt q hL).2.1 (eq.trans n2))
    change (∏q∈D,β q)≤_
    rw [empty,prod_empty]
    exact one_le_prod (fun i _=>one i)
  have cond (q : ℕ) (h : q∈D) : q.Prime ∧ q≠2 ∧ r∣q+1 := by
    obtain ⟨hl,eq⟩ := mem_filter.mp h
    exact ⟨(pr q (sub hl)).1,(pr q (sub hl)).2,eq ▸ (endpt q hl).2.2⟩
  have paid : D.card≤c.factorization r := calc
    _ = ∑_q∈D,1 := by simp
    _ ≤ ∑q∈D,(q+1).factorization r := sum_le_sum (fun q h=>rp.factorization_pos_of_dvd (by omega) (cond q h).2.2)
    _ ≤ ∑q∈P,(q+1).factorization r := sum_le_sum_of_subset_of_nonneg
      (show D⊆P from (filter_subset ..).trans sub) (by intros; omega)
    _ ≤ _ := budget r hr n2
  apply (ranked_fiber rp n2 D cond).trans
  exact prod_le_prod_of_subset_of_one_le (range_mono paid)
    (fun i _=>zero_le_one.trans (one i)) (fun i _ _=>one i)

/-- Deleting exactly the ordinary primes reached above a core prime leaves
a closed forest with simple, uniquely supplied odd children. -/
theorem split_ranked {C c t : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∀p∈Q,∀r,r.Prime → r≠2 → r∣p+1 → r∈Q) ∧
      (∀r∈Q,∀p∈Q,∀s∈Q,r∣p+1 → r∣s+1 → p=s) ∧
      (∀p∈Q,∀r,r.Prime → r≠2 → ¬r*r∣p+1) ∧
      (∏q∈P,(1+1/(q:ℚ))) ≤ (∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,∏i∈range (c.factorization r),
          (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)) := by
  classical
  have pair q (h : q∈P) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣c) : r∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rr,dv,hc.ne'⟩
  obtain ⟨cl,_,un,_,_,sq,_,_⟩ := Generic.facts pair ker eq
  let E (r p : ℕ) := r.Prime ∧ r≠2 ∧ r∣p+1 ∧ p∈P
  let Bad (p : ℕ) := ∃r∈c.primeFactors,r≠2 ∧ Relation.ReflTransGen E r p
  let Q := P.filter (fun q=>¬Bad q)
  let X := P\Q
  have sub : Q⊆P := filter_subset ..
  have xs : X⊆P := sdiff_subset
  have off (p : ℕ) (h : p∈P) : p∉c.primeFactors := fun hm=>(pr p h).2.2 (Nat.dvd_of_mem_primeFactors hm)
  have closed (p : ℕ) (hp : p∈Q) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈Q := by
    have edge : E r p := ⟨rp,r2,d,sub hp⟩
    have good : ¬Bad r := fun ⟨u,um,u2,pat⟩=>(mem_filter.mp hp).2 ⟨u,um,u2,pat.tail edge⟩
    have outside : r∉c.primeFactors := fun rm=>good ⟨r,rm,r2,Relation.ReflTransGen.refl⟩
    exact mem_filter.mpr ⟨cl r rp r2 outside p (sub hp) d,good⟩
  refine ⟨Q,sub,closed,(fun r hr p hp s hs=>un r (pr r (sub hr)).1 (pr r (sub hr)).2.1
    (off r (sub hr)) p (sub hp) s (sub hs)),?_,?_⟩
  · intro p hp r rp r2 dv
    have rm := closed p hp r rp r2 ((dvd_mul_right r r).trans dv)
    exact sq r rp r2 (off r (sub rm)) p (sub hp) dv
  have child (q : ℕ) (hq : q∈X) : ∃u,u.Prime ∧ u≠2 ∧ u∣q+1 ∧ (u∈c.primeFactors ∨ u∈X) := by
    have bad : Bad q := by by_contra no; exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨xs hq,no⟩)
    obtain ⟨r,rc,n2,path⟩ := bad
    rcases path.cases_tail with eq|⟨u,ru,edge⟩
    · exact (off q (xs hq) (eq.symm ▸ rc)).elim
    refine ⟨u,edge.1,edge.2.1,edge.2.2.1,?_⟩
    by_cases uc : u∈c.primeFactors
    · exact Or.inl uc
    refine Or.inr (mem_sdiff.mpr ⟨cl u edge.1 edge.2.1 uc q (xs hq) edge.2.2.1,?_⟩)
    exact fun h=>(mem_filter.mp h).2 ⟨r,rc,n2,ru⟩
  let g (q : ℕ) := if h : q∈X then (child q h).choose else 1
  have dg (q : ℕ) (h : q∈X) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 ∧ (g q∈c.primeFactors ∨ g q∈X) := by
    simpa only [g,dif_pos h] using (child q h).choose_spec
  let L := X.filter (fun q=>g q∉X)
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
  have lx : L⊆X := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,β q := path_bound g β X.card X rfl
    (fun q h=>(pr q (xs h)).1.pos)
    (fun q h hch=>by
      have two := two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1
      have := (dg q h).1.two_le; omega)
    (fun q h s hs hch eq=>un _ (dg q h).1 (dg q h).2.1 (off _ (xs hch))
      q (xs h) s (xs hs) (dg q h).2.2.1 (eq ▸ (dg s hs).2.2.1))
    (fun q h=>one_add_le_B (pr q (xs h)).1.two_le)
    (fun q h _=>B_step (dg q h).1.two_le
      (two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1))
  have bound := ranked_terminal_bound (g:=g) (c:=c) (lx.trans xs) pair (fun q h=>by
    have spec := dg q (lx h)
    exact ⟨spec.2.2.2.resolve_right (mem_filter.mp h).2,spec.2.1,spec.2.2.1⟩)
    (fun r h n2=>used_bound hc (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩)
      (Nat.prime_of_mem_primeFactors h) n2 (Nat.dvd_of_mem_primeFactors h) flat)
  rw [←prod_sdiff sub (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm (∏_∈P\Q,_)]
  exact mul_le_mul_of_nonneg_left (path.trans bound) (prod_nonneg (fun _ _=>by positivity))

/-- Deleting exactly the ordinary primes reached above a core prime leaves
a closed forest with simple, uniquely supplied odd children. -/
theorem split {C c t : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∀p∈Q,∀r,r.Prime → r≠2 → r∣p+1 → r∈Q) ∧
      (∀r∈Q,∀p∈Q,∀s∈Q,r∣p+1 → r∣s+1 → p=s) ∧
      (∀p∈Q,∀r,r.Prime → r≠2 → ¬r*r∣p+1) ∧
      (∏q∈P,(1+1/(q:ℚ))) ≤ (∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  obtain ⟨Q,sub,cl,un,sq,upper⟩ := split_ranked hc pr flat
  refine ⟨Q,sub,cl,un,sq,upper.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun _ _=>by positivity)))⟩
  apply prod_le_prod
  · intro r hr
    apply prod_nonneg
    intro i _
    have two := (Nat.prime_of_mem_primeFactors hr).two_le
    have rk : 2≤r*(i+1) := two.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
    exact zero_le_one.trans (factor_one rk)
  intro r hr
  have rp := Nat.prime_of_mem_primeFactors hr
  have r1 : (1:ℚ)<r := by exact_mod_cast rp.one_lt
  calc
    _ ≤ ∏_i∈range (c.factorization r),(r:ℚ)/(r-1:ℚ) := by
      apply prod_le_prod
      · intro i _
        exact zero_le_one.trans (factor_one (rp.two_le.trans (by
          simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))))
      intro i _
      have h : r≤r*(i+1) := by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega)
      have le : (r:ℚ)≤(r*(i+1):ℕ) := by exact_mod_cast h
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    _ = _ := by rw [prod_const,card_range]

end OMA.CoreTailSplit

/- Transfer a gap in pure forest abundance to a uniform binary-exponent bound. -/
namespace OMA.CoreGapArithmetic
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget

/-- The cost of all exceptional prime occurrences is c divided by the
product of (p−1)^v_p(c) over its prime factors. -/
theorem cost {c : ℕ} (hc : 0<c) :
    (∏p∈c.primeFactors,((p:ℚ)/(p-1:ℚ))^(c.factorization p)) =
      (c:ℚ)/(∏p∈c.primeFactors,(p-1)^(c.factorization p) : ℕ) := by
  have prod : (∏p∈c.primeFactors,p^(c.factorization p))=c := Nat.prod_factorization_pow_eq_self hc.ne'
  calc _ = ∏p∈c.primeFactors,(((p^c.factorization p : ℕ):ℚ)/(((p-1)^c.factorization p : ℕ):ℚ)) := by
         apply Finset.prod_congr rfl
         intro p hp
         have le := (Nat.prime_of_mem_primeFactors hp).one_le
         rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_sub le,Nat.cast_one,div_pow]
       _ = _ := by rw [Finset.prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod,prod]

/-- Exact abundance after stripping the compulsory primes three and five. -/
theorem abundance_identity {m l c U : ℕ} (idx : m=2*l+1) {P : Finset ℕ} (pr : ∀q∈P,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U*(∏q∈P,(q+1))=2^(2*m-2)*c*(∏q∈P,q)) :
    (∏q∈P,(1+1/(q:ℚ)))*(4*(U:ℚ))*((4^m:ℕ)+1)=(5*(c:ℚ))*(4^m:ℕ) := by
  have om : Odd m := ⟨l,by omega⟩
  have dv := other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at dv
  rw [one_mul] at dv
  have pair := factor_pair om
  have fac : 5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5))=4^m+1 := by
    calc _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*5) := by ring
         _ = _ := by rw [Nat.div_mul_cancel dv]; exact pair
  have pow : 4*2^(2*m-2)=(4:ℕ)^m := by
    change 2^2*2^(2*m-2)=(2^2)^m; rw [←pow_add,←pow_mul]; congr 1; omega
  have ints : (∏q∈P,(q+1))*(4*U)*(4^m+1)=5*c*4^m*(∏q∈P,q) := by
    rw [←fac,←pow]; linear_combination 20*eq
  have pos : (0:ℚ)<(∏q∈P,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have h : ((∏q∈P,(q+1) : ℕ):ℚ)*(4*U)*((4^m:ℕ)+1)=5*c*(4^m:ℕ)*((∏q∈P,q : ℕ):ℚ) := by exact_mod_cast ints
  rw [OMA.LayerBudget.abundance pr]
  field_simp; linear_combination h

/-- When the pure part misses the interval [249/200, 5/4], the complete
balance gives an explicit numerical inequality on the binary exponent. -/
theorem transfer {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    250*(∏p∈c.primeFactors,(p-1)^(c.factorization p))*4^m < 249*U*(4^m+1) := by
  classical
  obtain ⟨P,ps,red⟩ := OMA.GeneralComponent.strip idx cop ord flat
  have op q (h : q∈P) := ord q (ps h)
  obtain ⟨Q,qs,cl,un,si,cap⟩ := OMA.CoreTailSplit.split (C:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U) hc op red
  let A := ∏q∈P,(1+1/(q:ℚ))
  let B := ∏q∈Q,(1+1/(q:ℚ))
  let L := ∏p∈c.primeFactors,(p-1)^(c.factorization p)
  have lp : 0<L := Finset.prod_pos (fun p hp=>pow_pos (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega) _)
  have mass := abundance_identity idx (fun q h=>(op q h).1) red
  change A*(4*(U:ℚ))*((4^m:ℕ)+1)=5*(c:ℚ)*(4^m:ℕ) at mass
  have monot : B≤A := by
    apply Finset.prod_le_prod_of_subset_of_one_le qs
    · intro q hs; positivity
    · intro q h _; exact le_add_of_nonneg_right (by positivity)
  have up : 0<(U:ℚ) := by exact_mod_cast hc.trans_le cu
  have comp : (c:ℚ)≤U := by exact_mod_cast cu
  have cu4 := mul_le_mul_of_nonneg_right comp (show (0:ℚ)≤(4^m:ℕ) by positivity)
  have high : A≤5/4 := by
    by_contra! fail
    have bad := mul_lt_mul_of_pos_right fail (show (0:ℚ)<4*U*((4^m:ℕ)+1) by positivity)
    nlinarith only [bad,mass,cu4,up]
  have small := OMA.QuarterGap.below (fun q h=>⟨(op q (qs h)).1,(op q (qs h)).2.1⟩) cl un si (monot.trans high)
  change B<249/200 at small
  rw [cost hc] at cap
  change A≤B*((c:ℚ)/L) at cap
  have cpos : (0:ℚ)<c := by exact_mod_cast hc
  have lpos : (0:ℚ)<L := by exact_mod_cast lp
  have rel := cap.trans_lt (mul_lt_mul_of_pos_right small (div_pos cpos lpos))
  have num : A*L<249/200*(c:ℚ) := by
    rw [mul_div_assoc',lt_div_iff₀ lpos] at rel; exact rel
  have cmp := mul_lt_mul_of_pos_right num (show (0:ℚ)<4*U*((4^m:ℕ)+1) by positivity)
  have mh := congrArg (fun z : ℚ=>z*L) mass
  have result : (c:ℚ)*(250*L*(4^m:ℕ))<c*(249*U*((4^m:ℕ)+1)) := by nlinarith only [cmp,mh]
  exact_mod_cast (lt_of_mul_lt_mul_left result cpos.le)

/-- An integer test on the core bounds 4^m independently of the simple support. -/
theorem cap {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    (level : 249*U < 250*(∏p∈c.primeFactors,(p-1)^(c.factorization p)))
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : 4^m<249*U := by
  have h := transfer idx hc cu cop ord flat
  have k := Nat.mul_le_mul_right (4^m) (show 249*U+1≤250*(∏p∈c.primeFactors,(p-1)^(c.factorization p)) by omega)
  rw [Nat.add_mul,one_mul] at k
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- A stronger integer test leaves only the two smallest odd indices. -/
theorem small_index {m l c U : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U) (cop : c.Coprime 15)
    (level : 997*U ≤ 1000*(∏p∈c.primeFactors,(p-1)^(c.factorization p)))
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : m=1 ∨ m=3 := by
  have h := transfer idx hc cu cop ord flat
  have k := Nat.mul_le_mul_right (4^m) level
  have upos := hc.trans_le cu
  have r : U*4^m < U*996 := by nlinarith only [h,k]
  have sz := Nat.lt_of_mul_lt_mul_left r
  by_contra! bad
  have b := Nat.pow_le_pow_right (by decide : 0<4) (show 5≤ m by omega)
  norm_num at b
  omega

private theorem bernoulli (p e : ℕ) (ep : e≤p) : p^e*(p-e)≤p*(p-1)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have prev := ih (by omega)
    have a := Nat.sub_add_cancel (show e+1≤p by omega)
    have b := Nat.sub_add_cancel (show e≤p by omega)
    have c := Nat.sub_add_cancel (show 1≤p by omega)
    have cmp : p*(p-(e+1)) ≤ (p-e)*(p-1) := by nlinarith only [a,b,c]
    calc p^(e+1)*(p-(e+1)) = p^e*(p*(p-(e+1))) := by rw [pow_succ]; ring
         _ ≤ p^e*((p-e)*(p-1)) := Nat.mul_le_mul_left _ cmp
         _ = (p^e*(p-e))*(p-1) := by ring
         _ ≤ (p*(p-1)^e)*(p-1) := Nat.mul_le_mul_right _ prev
         _ = _ := by rw [pow_succ]; ring

/-- For any exponent e≥2 a prime-power core with p≥500e forces m=1 or m=3. -/
theorem prime_power_small {p e m l : ℕ} (pp : p.Prime) (ep : 2≤e) (large : 500*e≤p) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) : m=1 ∨ m=3 := by
  have hp : 1000≤p := by omega
  have cop : p.Coprime 15 := pp.coprime_iff_not_dvd.mpr (fun d=>by have := Nat.le_of_dvd (by decide : 0<15) d; omega)
  apply small_index idx (pow_pos pp.pos e) (by omega : p^e≤p^e+1) (cop.pow_left e) _ _ flat
  · rw [Nat.primeFactors_prime_pow (by omega : e≠0) pp,Finset.prod_singleton,Nat.factorization_pow_self pp]
    have b := bernoulli p e (by omega)
    have v := Nat.sub_add_cancel (by omega : e≤p)
    have floor : 499*p≤500*(p-e) := by omega
    have floor' := Nat.mul_le_mul_left (p^e) floor
    have supply : 499*p^e≤500*(p-1)^e := by
      apply Nat.le_of_mul_le_mul_left (show p*(499*p^e)≤p*(500*(p-1)^e) from ?_) pp.pos
      nlinarith only [b,floor']
    have pe := Nat.le_self_pow (by omega : e≠0) p
    omega
  · intro q h
    refine ⟨(ord q h).1,(ord q h).2.1,fun dv => (ord q h).2.2 ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq (ord q h).1 pp).mp ((ord q h).1.dvd_of_dvd_pow dv)

/-- A prime-power balancing core above thirteen cannot occur at m=1 or 3.
The compulsory ordinary shifts overspend the available power of two. -/
theorem short_impossible {p e m : ℕ} (pp : p.Prime) (big : 13<p) (small : m=1 ∨ m=3)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) : False := by
  classical
  have prime q (h : q∈S) : q.Prime ∧ q≠2 := ⟨(ord q h).1,(ord q h).2.1⟩
  have ker (q : ℕ) (qp : q.Prime) (d : q∣p^e) : q∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow d))
  obtain ⟨step,seed,_,_,_,_,_,_⟩ := Generic.facts prime ker flat
  have op := pp.odd_of_ne_two (by omega)
  have ev : 2∣p^e+1 := by have := Nat.odd_iff.mp (op.pow (n:=e)); omega
  have odd : Nat.Coprime 2 (p^e*(∏q∈S,q)) :=
    Nat.Coprime.mul_right (((Nat.coprime_primes Nat.prime_two pp).mpr (by omega)).pow_right e)
      (Nat.Coprime.prod_right fun q h=>(Nat.coprime_primes Nat.prime_two (prime q h).1).mpr (prime q h).2.symm)
  have h5 := seed 5 (by decide) (by decide) (by simp; omega) (by rcases small with rfl|rfl <;> decide)
  have h3 := step 3 (by decide) (by decide) (by simp; omega) 5 h5 (by decide)
  rcases small with rfl | rfl
  · let T : Finset ℕ := {3,5}
    have sub : T⊆S := by intro q h; simp only [T,Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
    have div : 8∣∏q∈S,(q+1) := (by decide : 8∣∏q∈T,(q+1)).trans (Finset.prod_dvd_prod_of_subset T S (fun q : ℕ=>q+1) sub)
    have dv := (Nat.mul_dvd_mul (ev.mul_left (4^1+1)) div)
    rw [flat,Nat.mul_assoc] at dv
    exact (by decide : ¬16∣2^(2*1+1)) ((odd.pow_left 4).dvd_of_dvd_mul_right dv)
  · have h13 := seed 13 (by decide) (by decide) (by simp; omega) (by decide)
    have h7 := step 7 (by decide) (by decide) (by simp; omega) 13 h13 (by decide)
    let T : Finset ℕ := {3,5,7,13}
    have sub : T⊆S := by intro q h; simp only [T,Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> assumption
    have div : 128∣∏q∈S,(q+1) := (by decide : 128∣∏q∈T,(q+1)).trans (Finset.prod_dvd_prod_of_subset T S (fun q : ℕ=>q+1) sub)
    have dv := (Nat.mul_dvd_mul (ev.mul_left (4^3+1)) div)
    rw [flat,Nat.mul_assoc] at dv
    exact (by decide : ¬256∣2^(2*3+1)) ((odd.pow_left 8).dvd_of_dvd_mul_right dv)

/-- No prime-power core p^e with e≥2 and p≥500e admits a balanced support
in the direct residue class. This excludes arbitrarily large e. -/
theorem large_prime_impossible {p e m l : ℕ} (pp : p.Prime) (ep : 2≤e) (large : 500*e≤p) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) : False :=
  short_impossible pp (by omega) (prime_power_small pp ep large idx ord flat) ord flat

end OMA.CoreGapArithmetic

/- The 625 calculation uses the common charged-prefix estimate at the prime five.
Every forbidden successor is checked by a proper divisor witness. -/
namespace OMA.FiveCharged
open Finset
open OMA.ThreeCharged (exceed checked_factors branch)

private theorem initial_two {Q : Finset ℕ} (prime : ∀q∈Q,q.Prime∧q≠2) : (Q.filter (fun r=>r≤2))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,n2⟩ := prime q mem
  change q≤2 at bound
  have := pr.two_le
  omega

section
variable {Q : Finset ℕ}
variable (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤0 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ)))
include mod

private theorem pure10 (pref : (Q.filter (fun r=>r≤127))=({127,61,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,61,127} : Finset ℕ)) (B:=216) (J:=7) (n:=7) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem pure9 (pref : (Q.filter (fun r=>r≤61))=({61,31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,61} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (rem:=0) (R:=({127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact pure10 mod added

private theorem pure8 (pref : (Q.filter (fun r=>r≤31))=({31,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,31} : Finset ℕ)) (B:=118) (J:=6) (n:=5) (rem:=0) (R:=({61} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact pure9 mod added

private theorem pure7 (pref : (Q.filter (fun r=>r≤127))=({127,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,127} : Finset ℕ)) (B:=655) (J:=9) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem pure6 (pref : (Q.filter (fun r=>r≤127))=({127,103,13,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem pure5 (pref : (Q.filter (fun r=>r≤103))=({103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({103} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (rem:=0) (R:=({127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact pure6 mod added

private theorem pure4 (pref : (Q.filter (fun r=>r≤31))=({31,13,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem pure3 (pref : (Q.filter (fun r=>r≤13))=({13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13} : Finset ℕ)) (B:=210) (J:=7) (n:=7) (rem:=0) (R:=({31,103,127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact pure4 mod added
  · exact pure5 mod added
  · exact pure7 mod added

private theorem pure2 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (rem:=0) (R:=({13,31} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact pure3 mod added
  · exact pure8 mod added

private theorem pure1 (pref : (Q.filter (fun r=>r≤3))=({3} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem pure0 (pref : (Q.filter (fun r=>r≤2))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=8) (J:=3) (n:=3) (rem:=0) (R:=({3,7} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact pure1 mod added
  · exact pure2 mod added

end

theorem pure {Q : Finset ℕ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤0 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ))) : False := pure0 mod (initial_two mod.1)

section
variable {Q : Finset ℕ}
variable (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,7} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ)))
include mod

private theorem seven1 (pref : (Q.filter (fun r=>r≤3))=({3} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem seven0 (pref : (Q.filter (fun r=>r≤2))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=17) (J:=4) (n:=3) (rem:=1) (R:=({3} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact seven1 mod added

end

theorem seven {Q : Finset ℕ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,7} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ))) : False := seven0 mod (initial_two mod.1)

section
variable {Q : Finset ℕ}
variable (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,31} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ)))
include mod

private theorem thirtyone20 (pref : (Q.filter (fun r=>r≤223))=({223,127,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({19,127,223} : Finset ℕ)) (B:=300) (J:=8) (n:=7) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone19 (pref : (Q.filter (fun r=>r≤223))=({223,151,127,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({127,151,223} : Finset ℕ)) (B:=447) (J:=8) (n:=7) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone18 (pref : (Q.filter (fun r=>r≤151))=({151,127,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,127,151} : Finset ℕ)) (B:=335) (J:=8) (n:=7) (rem:=0) (R:=({223} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact thirtyone19 mod added

private theorem thirtyone17 (pref : (Q.filter (fun r=>r≤127))=({127,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,19,127} : Finset ℕ)) (B:=245) (J:=7) (n:=7) (rem:=0) (R:=({151,223} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone18 mod added
  · exact thirtyone20 mod added

private theorem thirtyone16 (pref : (Q.filter (fun r=>r≤223))=({223,37,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({37,223} : Finset ℕ)) (B:=711) (J:=9) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone15 (pref : (Q.filter (fun r=>r≤1777))=({1777,127,37,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({37,1777} : Finset ℕ)) (B:=2048) (J:=11) (n:=11) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({23} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone14 (pref : (Q.filter (fun r=>r≤223))=({223,127,37,19,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem thirtyone13 (pref : (Q.filter (fun r=>r≤127))=({127,37,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,37,127} : Finset ℕ)) (B:=2048) (J:=11) (n:=11) (rem:=0) (R:=({223,1777} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11,23} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone14 mod added
  · exact thirtyone15 mod added

private theorem thirtyone12 (pref : (Q.filter (fun r=>r≤73))=({73,37,19,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem thirtyone11 (pref : (Q.filter (fun r=>r≤37))=({37,19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,37} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (rem:=0) (R:=({73,127,223} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact thirtyone12 mod added
  · exact thirtyone13 mod added
  · exact thirtyone16 mod added

private theorem thirtyone10 (pref : (Q.filter (fun r=>r≤19))=({19,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7,19} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (rem:=0) (R:=({37,127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone11 mod added
  · exact thirtyone17 mod added

private theorem thirtyone9 (pref : (Q.filter (fun r=>r≤127))=({127,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13,127} : Finset ℕ)) (B:=982) (J:=9) (n:=9) (rem:=1) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone8 (pref : (Q.filter (fun r=>r≤1279))=({1279,823,103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({823,1279} : Finset ℕ)) (B:=1739) (J:=10) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({5} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem thirtyone7 (pref : (Q.filter (fun r=>r≤823))=({823,103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({823} : Finset ℕ)) (B:=1298) (J:=10) (n:=9) (rem:=1) (R:=({1279} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact thirtyone8 mod added

private theorem thirtyone6 (pref : (Q.filter (fun r=>r≤127))=({127,103,13,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem thirtyone5 (pref : (Q.filter (fun r=>r≤103))=({103,13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({103} : Finset ℕ)) (B:=932) (J:=9) (n:=9) (rem:=1) (R:=({127,823} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone6 mod added
  · exact thirtyone7 mod added

private theorem thirtyone4 (pref : (Q.filter (fun r=>r≤19))=({19,13,7} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem thirtyone3 (pref : (Q.filter (fun r=>r≤13))=({13,7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({13} : Finset ℕ)) (B:=419) (J:=8) (n:=7) (rem:=1) (R:=({19,103,127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact thirtyone4 mod added
  · exact thirtyone5 mod added
  · exact thirtyone9 mod added

private theorem thirtyone2 (pref : (Q.filter (fun r=>r≤7))=({7} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({7} : Finset ℕ)) (B:=61) (J:=5) (n:=5) (rem:=1) (R:=({13,19} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone3 mod added
  · exact thirtyone10 mod added

private theorem thirtyone1 (pref : (Q.filter (fun r=>r≤3))=({3} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem thirtyone0 (pref : (Q.filter (fun r=>r≤2))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=17) (J:=4) (n:=3) (rem:=1) (R:=({3,7} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact thirtyone1 mod added
  · exact thirtyone2 mod added

end

theorem thirtyone {Q : Finset ℕ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,31} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(12501/10000:ℚ))) : False := thirtyone0 mod (initial_two mod.1)

section
variable {Q : Finset ℕ}
variable (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,7,31} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (1953/1250:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(7813/5000:ℚ)))
include mod

private theorem incompatible24 (pref : (Q.filter (fun r=>r≤29))=({29,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({29} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible23 (pref : (Q.filter (fun r=>r≤23))=({23,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23} : Finset ℕ)) (B:=44) (J:=5) (n:=5) (rem:=1) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible22 (pref : (Q.filter (fun r=>r≤47))=({47,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({19,47} : Finset ℕ)) (B:=65) (J:=6) (n:=5) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible21 (pref : (Q.filter (fun r=>r≤127))=({127,73,47,37,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({47,73,127} : Finset ℕ)) (B:=187) (J:=7) (n:=7) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({5,11} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible20 (pref : (Q.filter (fun r=>r≤73))=({73,47,37,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({47,73} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (rem:=0) (R:=({127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible21 mod added

private theorem incompatible19 (pref : (Q.filter (fun r=>r≤47))=({47,37,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({37,47} : Finset ℕ)) (B:=112) (J:=6) (n:=5) (rem:=0) (R:=({73} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible20 mod added

private theorem incompatible18 (pref : (Q.filter (fun r=>r≤37))=({37,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({3,37} : Finset ℕ)) (B:=71) (J:=6) (n:=5) (rem:=0) (R:=({47} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible19 mod added

private theorem incompatible17 (pref : (Q.filter (fun r=>r≤127))=({127,37,23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,37,127} : Finset ℕ)) (B:=247) (J:=7) (n:=7) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible16 (pref : (Q.filter (fun r=>r≤367))=({367,127,73,37,23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({73,127,367} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible15 (pref : (Q.filter (fun r=>r≤127))=({127,73,37,23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,73,127} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (rem:=0) (R:=({367} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible16 mod added

private theorem incompatible14 (pref : (Q.filter (fun r=>r≤73))=({73,37,23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,73} : Finset ℕ)) (B:=216) (J:=7) (n:=7) (rem:=0) (R:=({127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible15 mod added

private theorem incompatible13 (pref : (Q.filter (fun r=>r≤37))=({37,23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({23,37} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (rem:=0) (R:=({73,127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact incompatible14 mod added
  · exact incompatible17 mod added

private theorem incompatible12 (pref : (Q.filter (fun r=>r≤23))=({23,19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({19,23} : Finset ℕ)) (B:=98) (J:=6) (n:=5) (rem:=0) (R:=({37} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,7} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible13 mod added

private theorem incompatible11 (pref : (Q.filter (fun r=>r≤19))=({19,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({3,19} : Finset ℕ)) (B:=48) (J:=5) (n:=5) (rem:=0) (R:=({23,37,47} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=(∅ : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact incompatible12 mod added
  · exact incompatible18 mod added
  · exact incompatible22 mod added

private theorem incompatible10 (pref : (Q.filter (fun r=>r≤127))=({127,43,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({43,127} : Finset ℕ)) (B:=173) (J:=7) (n:=7) (rem:=1) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible9 (pref : (Q.filter (fun r=>r≤43))=({43,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({43} : Finset ℕ)) (B:=128) (J:=7) (n:=7) (rem:=1) (R:=({127} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible10 mod added

private theorem incompatible8 (pref : (Q.filter (fun r=>r≤151))=({151,19,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,151} : Finset ℕ)) (B:=512) (J:=9) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible7 (pref : (Q.filter (fun r=>r≤151))=({151,127,19,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,127,151} : Finset ℕ)) (B:=1387) (J:=10) (n:=9) (rem:=0) (R:=(∅ : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({3,5,7,11,17,19} : Finset ℕ)) (by decide +kernel))
  simp at mem

private theorem incompatible6 (pref : (Q.filter (fun r=>r≤127))=({127,19,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,19,127} : Finset ℕ)) (B:=550) (J:=9) (n:=9) (rem:=0) (R:=({151} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5,7,11} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible7 mod added

private theorem incompatible5 (pref : (Q.filter (fun r=>r≤43))=({43,19,11,3} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem incompatible4 (pref : (Q.filter (fun r=>r≤37))=({37,19,11,3} : Finset ℕ)) : False := by
  exact exceed mod pref (by decide +kernel)

private theorem incompatible3 (pref : (Q.filter (fun r=>r≤19))=({19,11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11,19} : Finset ℕ)) (B:=279) (J:=8) (n:=7) (rem:=0) (R:=({37,43,127,151} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3,5} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact incompatible4 mod added
  · exact incompatible5 mod added
  · exact incompatible6 mod added
  · exact incompatible8 mod added

private theorem incompatible2 (pref : (Q.filter (fun r=>r≤11))=({11,3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({11} : Finset ℕ)) (B:=84) (J:=6) (n:=5) (rem:=1) (R:=({19,43} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact incompatible3 mod added
  · exact incompatible9 mod added

private theorem incompatible1 (pref : (Q.filter (fun r=>r≤3))=({3} : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=({3} : Finset ℕ)) (B:=32) (J:=5) (n:=5) (rem:=1) (R:=({11,19,23,29} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2,3} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact incompatible2 mod added
  · exact incompatible11 mod added
  · exact incompatible23 mod added
  · exact incompatible24 mod added

private theorem incompatible0 (pref : (Q.filter (fun r=>r≤2))=(∅ : Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := branch (A:=(∅ : Finset ℕ)) (B:=8) (J:=3) (n:=3) (rem:=1) (R:=({3} : Finset ℕ)) mod pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (checked_factors (D:=({2} : Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact incompatible1 mod added

end

theorem incompatible {Q : Finset ℕ} (mod : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({5,79,157,313,7,31} : Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤1 ∧ (1953/1250:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(7813/5000:ℚ))) : False := incompatible0 mod (initial_two mod.1)

end OMA.FiveCharged

namespace OMA.FiveQuarticGaps
open Finset

private theorem used_bound {C t j : ℕ} {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ q≠5) (flat : C*(∏q∈Q,(q+1))=2^t*5^j*(∏q∈Q,q)) :
    (∑q∈Q,(q+1).factorization 5)≤j := by
  have qp : (∏q∈Q,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈Q,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) (by positivity)) qp) flat.symm
  have right : ¬5∣(∏q∈Q,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (pr q qs).1).mp dv).symm
  have n2 : ¬5∣2^t := fun d=>(by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow d)
  have v := congrArg (fun n : ℕ=>n.factorization 5) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*5^j≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) (by positivity : 5^j≠0),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,
    Nat.factorization_pow_self Nat.prime_five,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈Q)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem model {C t j J : ℕ} {Q O : Finset ℕ} {lo hi : ℚ}
    (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5) (off : ∀q∈Q,q∉O)
    (flat : C*(∏q∈Q,(q+1))=2^t*5^j*(∏q∈Q,q)) (jj : j≤J)
    (low : lo≤(∏q∈Q,(1+1/(q:ℚ)))) (high : (∏q∈Q,(1+1/(q:ℚ)))≤hi) : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉O) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠5 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 5)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi) := by
  have pair q (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈Q,(q+1))=2^t*5^j*(∏q∈Q,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣5^j) : r∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rr Nat.prime_five).mp (rr.dvd_of_dvd_pow dv))
  obtain ⟨cl,_,un,_,_,simple,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker eq
  exact ⟨pair,off,(fun q qs r rr n2 n3=>cl r rr n2 (by simpa using n3) q qs),
    (fun r rs=>un r (pr r rs).1 (pr r rs).2.1 (by simpa using (pr r rs).2.2)),
    (fun q qs r rr n2 n3=>simple r rr n2 (by simpa using n3) q qs),
    (used_bound (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩) flat).trans jj,low,high⟩

/-- A radius of one ten-thousandth suffices at both limiting abundances. -/
theorem gaps {C t j : ℕ} {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5)
    (off79 : 79∉Q) (off157 : 157∉Q) (off313 : 313∉Q)
    (flat : C*(∏q∈Q,(q+1))=2^t*5^j*(∏q∈Q,q)) :
    (j=0 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → False) ∧
    (j=1 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → 7∈Q ∧ 31∈Q) ∧
    (j=1 → 7∉Q → 31∉Q → |(∏q∈Q,(1+1/(q:ℚ)))-25/16|≤1/10000 → False) := by
  have excluded (q : ℕ) (h : q∈Q) : q≠5 ∧ q≠79 ∧ q≠157 ∧ q≠313 :=
    ⟨(pr q h).2.2,fun eq=>off79 (eq ▸ h),fun eq=>off157 (eq ▸ h),fun eq=>off313 (eq ▸ h)⟩
  change (j=0 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → False) ∧
    (j=1 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → 7∈Q ∧ 31∈Q) ∧
    (j=1 → 7∉Q → 31∉Q → |(∏q∈Q,(1+1/(q:ℚ)))-25/16|≤1/10000 → False)
  have quarter (near : |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000) :
      (12499/10000:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤12501/10000 := by
    obtain ⟨l,u⟩ := abs_le.mp near
    constructor
    · linarith only [l]
    · linarith only [u]
  refine ⟨?_,?_,?_⟩
  · intro eq near
    obtain ⟨zl,zu⟩ := quarter near
    have off (q : ℕ) (h : q∈Q) : q∉({5,79,157,313}:Finset ℕ) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using excluded q h
    exact OMA.FiveCharged.pure (model pr off flat eq.le zl zu)
  · intro eq near
    obtain ⟨zl,zu⟩ := quarter near
    constructor
    · by_contra no
      have off (q : ℕ) (h : q∈Q) : q∉({5,79,157,313,7}:Finset ℕ) := by
        obtain ⟨a,b,c,d⟩ := excluded q h
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨a,b,c,d,fun v=>no (v ▸ h)⟩
      exact OMA.FiveCharged.seven (model pr off flat eq.le zl zu)
    · by_contra no
      have off (q : ℕ) (h : q∈Q) : q∉({5,79,157,313,31}:Finset ℕ) := by
        obtain ⟨a,b,c,d⟩ := excluded q h
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨a,b,c,d,fun v=>no (v ▸ h)⟩
      exact OMA.FiveCharged.thirtyone (model pr off flat eq.le zl zu)
  · intro eq n7 n31 near
    obtain ⟨l,u⟩ := abs_le.mp near
    have zl : (1953/1250:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) := by linarith only [l]
    have zu : (∏q∈Q,(1+1/(q:ℚ)))≤(7813/5000:ℚ) := by linarith only [u]
    have off (q : ℕ) (h : q∈Q) : q∉({5,79,157,313,7,31}:Finset ℕ) := by
      obtain ⟨a,b,c,d⟩ := excluded q h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨a,b,c,d,fun v=>n7 (v ▸ h),fun v=>n31 (v ▸ h)⟩
    exact OMA.FiveCharged.incompatible (model pr off flat eq.le zl zu)

end OMA.FiveQuarticGaps

/- The 625 core splits into the components generated by the two Gaussian factors. -/
namespace OMA.FiveQuartic
open Finset Erdos1052.AurifeuilleTower OMA.LayerBudget

private theorem reduced {m l : ℕ} (idx : m=2*l+1) (large : 30≤l) {S : Finset ℕ}
    (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*(5^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) :
    ∃ P, (∀q∈P,q.Prime ∧ q≠2 ∧ q≠5) ∧ 79∉P ∧ 157∉P ∧ 313∉P ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))=2^(2*m-6)*5^2*(∏q∈P,q) := by
  classical
  have om : Odd m := ⟨l,by omega⟩
  have five : 5∣(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) := by
    have h := other_factor_dvd 1 m om
    change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at h
    simpa only [one_mul] using h
  have ker (q : ℕ) (pq : q.Prime) (d : q∣5^4) : q∈({5}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_five).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,_,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have h313 := fixed 313 (by norm_num1) (by decide) (by decide) (by decide)
  have h157 := step 157 (by norm_num1) (by decide) (by decide) 313 h313 (by decide)
  have h79 := step 79 (by norm_num1) (by decide) (by decide) 157 h157 (by decide)
  let B : Finset ℕ := {79,157,313}
  have sub : B⊆S := by
    intro q h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  refine ⟨S\B,fun q h=>⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2,
    fun eq=>off (eq ▸ sdiff_subset h)⟩,by simp [B],by simp [B],by simp [B],?_⟩
  rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at flat
  have pb : ∏q∈B,(q+1)=3968960 := by decide
  have ps : ∏q∈B,q=3882139 := by decide
  have eg : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5) := (Nat.mul_div_cancel' five).symm
  have ep : 2^(2*m+1)=2^(2*m-6)*128 := by
    rw [show 2*m+1=(2*m-6)+7 by omega,pow_add]; rfl
  rw [pb,ps,←factor_pair om,eg,ep] at flat
  nlinarith only [flat]

private theorem alloc {m t j C : ℕ} (jl : j≤2) (lo : 99*2^m≤100*C) (hi : 100*C≤101*2^m)
    (lower : C ≤ 2^t*5^j) (upper : 64*(2^t*5^j) ≤ 125*C) :
    (j=0 ∧ t=m) ∨ (j=1 ∧ m=t+2) ∨ (j=2 ∧ m=t+4) := by
  have pos : 0<(2:ℕ)^m := by positivity
  interval_cases j <;> norm_num at lower upper
  · left
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+1≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex; norm_num at ex; omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at ex; omega
  · right; left
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+3≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex; norm_num at ex; omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+1 by omega)
      rw [pow_add] at ex; norm_num at ex; omega
  · right; right
    refine ⟨rfl,?_⟩
    by_contra ne
    by_cases h : t+5≤ m
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [pow_add] at ex; norm_num at ex; omega
    · have ex := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+3 by omega)
      rw [pow_add] at ex; norm_num at ex; omega

/-- The two conjugates differ from 2^m by at most 2^(l+1)+1. -/
private theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

private theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/10000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]

/-- A balanced fourth-power core at five forces a binary exponent below 122. -/
theorem bound_with_gaps (gap : ∀{C t j : ℕ} {Q : Finset ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5) →
    79∉Q → 157∉Q → 313∉Q → C*(∏q∈Q,(q+1))=2^t*5^j*(∏q∈Q,q) →
    (j=0 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → False) ∧
    (j=1 → |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 → 7∈Q ∧ 31∈Q) ∧
    (j=1 → 7∉Q → 31∉Q → |(∏q∈Q,(1+1/(q:ℚ)))-25/16|≤1/10000 → False))
    {m l : ℕ} (idx : m=2*l+1) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*(5^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) : l<30 := by
  classical
  by_contra! lg
  obtain ⟨P,ord,o79,o157,o313,red⟩ := reduced idx lg pr off flat
  have om : Odd m := ⟨l,by omega⟩
  have dvs := other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at dvs
  rw [one_mul] at dvs
  let K := (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5
  have gs : (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)=5*K := (Nat.mul_div_cancel' dvs).symm
  have pair := factor_pair om
  rw [gs,show (4:ℕ)^m=2^(2*m) by rw [pow_mul]; norm_num] at pair
  have expo : 2^(2*m-6)*64=(2:ℕ)^(2*m) := by
    change 2^(2*m-6)*2^6=(2:ℕ)^(2*m); rw [←pow_add]; congr 1; omega
  have pos : 0<(2:ℕ)^m := by positivity
  have ppos := Finset.prod_pos (s:=P) (fun q h=>(ord q h).1.pos)
  have MM : 2^(2*m)≤5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K) := by nlinarith only [pair]
  have whole : 64*(∏q∈P,(q+1))≤125*(∏q∈P,q) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(2*m) by positivity)
    calc _ ≤ (5*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*K))*(64*(∏q∈P,(q+1))) := Nat.mul_le_mul_right _ MM
         _ = 5*64*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P,(q+1))) := by dsimp [K]; ring
         _ = _ := by rw [red,←expo]; ring
  obtain ⟨T,ts,t,j,j2,eq,lb,ub⟩ := OMA.ElevenComponent.component_divisor Nat.prime_five ord red
  have cap : 64*(2^t*5^j)≤125*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by
    apply Nat.le_of_mul_le_mul_right _ ppos
    calc _ = 64*(2^t*5^j*(∏q∈P,q)) := by ring
         _ ≤ 64*((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈P,(q+1))) := Nat.mul_le_mul_left _ ub
         _ = (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(64*(∏q∈P,(q+1))) := by ring
         _ ≤ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(125*(∏q∈P,q)) := Nat.mul_le_mul_left _ whole
         _ = _ := by ring
  obtain ⟨⟨fl,fu⟩,⟨gl,gu⟩⟩ := margins idx lg
  have tp := Finset.prod_pos (s:=T) (fun q h=>(ord q (ts h)).1.pos)
  have fg : 0<(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) := by omega
  have tpr q (h : q∈T) := (ord q (ts h)).1
  let R := P\T
  have rs : R⊆P := Finset.sdiff_subset
  have rp q (h : q∈R) := (ord q (rs h)).1
  have tgap := gap (fun q h=>ord q (ts h)) (fun h=>o79 (ts h)) (fun h=>o157 (ts h)) (fun h=>o313 (ts h)) eq
  have complement (v h : ℕ) (ex : 2^(2*m-6)=(2:ℕ)^t*2^h) (js : j+v=2) :
      K*(∏q∈R,(q+1))=2^h*5^v*(∏q∈R,q) := by
    have ff : (5:ℕ)^2=5^j*5^v := by rw [←pow_add,js]
    rw [←Finset.prod_sdiff ts (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff ts (f:=fun q : ℕ=>q),ex,ff] at red
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^t*5^j*(∏q∈T,q) by positivity)
    calc _ = ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1)))*(K*(∏q∈R,(q+1))) := by rw [eq]
         _ = _ := by dsimp only [R,K]; linear_combination red
  obtain ⟨rfl,et⟩ | ⟨rfl,et⟩ | ⟨rfl,et⟩ := alloc (m:=m) j2 (by omega) (by omega) lb cap
  · exact OMA.GeneralComponent.F_pure_impossible idx (by omega) tpr (by simpa only [et,pow_zero,mul_one] using eq)
  · have near := window (C:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) (X:=2^m) (k:=4) (b:=5) tpr fg (by decide) (by decide) fl fu (by
      rw [show (2:ℕ)^m=2^t*4 by rw [et,pow_add]; rfl]; linear_combination 4*eq)
    obtain ⟨sev,th⟩ := tgap.2.1 rfl near
    have comp := complement 1 (m-4) (by rw [←pow_add]; congr 1; omega) rfl
    have g := gap (fun q h=>ord q (rs h)) (fun h=>o79 (rs h)) (fun h=>o157 (rs h)) (fun h=>o313 (rs h)) comp
    apply g.2.2 rfl (fun hr=>(mem_sdiff.mp hr).2 sev) (fun hr=>(mem_sdiff.mp hr).2 th)
    have ex : (2:ℕ)^m=16*2^(m-4) := by change (2:ℕ)^m=2^4*2^(m-4); rw [←pow_add]; congr 1; omega
    apply window (C:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)) (X:=2^m) (b:=25) (k:=16) rp (by omega) (by decide) (by decide) gl gu
    rw [gs,ex]; linear_combination 80*comp
  · have comp := complement 0 (m-2) (by rw [←pow_add]; congr 1; omega) rfl
    have g := gap (fun q h=>ord q (rs h)) (fun h=>o79 (rs h)) (fun h=>o157 (rs h)) (fun h=>o313 (rs h)) comp
    apply g.1 rfl
    have ex : (2:ℕ)^m=4*2^(m-2) := by change (2:ℕ)^m=2^2*2^(m-2); rw [←pow_add]; congr 1; omega
    apply window (C:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)) (X:=2^m) (k:=4) (b:=5) rp (by omega) (by decide) (by decide) gl gu
    rw [gs,ex]; linear_combination 20*comp

theorem cut {m l : ℕ} (idx : m=2*l+1) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*(5^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) : l<30 := by
  apply bound_with_gaps _ idx pr off flat
  exact fun pr o79 o157 o313 eq => OMA.FiveQuarticGaps.gaps pr o79 o157 o313 eq
end OMA.FiveQuartic

/- Proper prime divisors of shifts propagate through the ordinary part. The
five supplied by the binary factor already supplies three, so any independent
path to five or to three gives a double demand. -/
namespace OMA.QuarticFinite
open Finset OMA.LayerBudget

private theorem path_end {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (r : ℕ) (xs : List ℕ) (ent : r∣p^4+1)
    (ok : ∀q∈r::xs,q.Prime ∧ q≠2 ∧ q≠p)
    (edge : (r::xs).IsChain (fun q w : ℕ => w∣q+1))
    (bad : let y := (r::xs).getLastD 0; 5∣y+1 ∨ (y≠5 ∧ 3∣y+1)) : False := by
  have ker (q : ℕ) (qr : q.Prime) (d : q∣p^4) : q∈({p}:Finset ℕ) := mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq qr pp).mp (qr.dvd_of_dvd_pow d))
  obtain ⟨step,seed,unique,noshift,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have fseed : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have off5 : 5∉({p}:Finset ℕ) := by simp; omega
  have off3 : 3∉({p}:Finset ℕ) := by simp; omega
  have f := seed 5 (by decide) (by decide) off5 fseed
  have start := fixed r (ok r (by simp)).1 (ok r (by simp)).2.1 (by simpa using (ok r (by simp)).2.2) ent
  clear ent fixed
  induction xs generalizing r with
  | nil =>
    change 5∣r+1 ∨ (r≠5 ∧ 3∣r+1) at bad
    rcases bad with d|⟨ne,d⟩
    · exact noshift 5 (by decide) (by decide) off5 fseed r start d
    · exact ne (unique 3 (by decide) (by decide) off3 r start 5 f d (by decide))
  | cons s xs ih =>
    obtain ⟨d,edges⟩ := List.isChain_cons_cons.mp edge
    have tail (q) (h : q∈s::xs) := ok q (List.mem_cons_of_mem _ h)
    obtain ⟨sp,ne,other⟩ := tail s (by simp)
    have ss := step s sp ne (by simpa using other) r start d
    exact ih s tail edges (by simpa using bad) ss

/-- Removing the forced ordinary prime 41 converts the 3^4 equation
exactly to the previously excluded 3^3 equation. -/
theorem three {m : ℕ} (om : Odd m) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 3∉S)
    (flat : (4^m+1)*(3^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*3^4*(∏q∈S,q)) : False := by
  classical
  have ker (q : ℕ) (qr : q.Prime) (d : q∣3^4) : q∈({3}:Finset ℕ) := mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq qr Nat.prime_three).mp (qr.dvd_of_dvd_pow d))
  obtain ⟨_,_,_,_,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have f := fixed 41 (by decide) (by decide) (by decide) (by decide)
  apply OMA.CubicSmall.three_impossible om (S:=S.erase 41) (fun q h=>pr q (mem_of_mem_erase h)) (fun h=>off (mem_of_mem_erase h))
  rw [←mul_prod_erase S (fun q : ℕ=>q+1) f,←mul_prod_erase S (fun q : ℕ=>q) f] at flat
  nlinarith only [flat]
/- Lucas certificates for the larger ordinary primes use the list criterion from
the registered Erdős 1052 primality certificates in the five-adic branch. -/
private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private theorem fold_member {α : Type*} {P : α → Prop} (L : List α)
    (h : L.foldr (fun x rest => P x ∧ rest) True) : ∀x∈L,P x := by
  induction L with
  | nil => simp
  | cons a s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact h.1
    · exact ih h.2 x hs

/-- A single Lucas certificate checks the remaining modular powers at every
prime factor after the corresponding smaller primality proofs are supplied. -/
private theorem lucas_factors {n : ℕ} (g : ℕ) (f : List (ℕ×ℕ))
    (pr : f.foldr (fun x rest=>x.1.Prime ∧ rest) True)
    (prod : n-1=(f.map fun x=>x.1^x.2).prod := by decide +kernel)
    (unit : (g:ZMod n)^(n-1)=1 := by reduce_mod_char)
    (test : f.foldr (fun x rest=>((g:ZMod n)^((n-1)/x.1)≠1) ∧ rest) True := by
      repeat' first | apply And.intro | exact True.intro | (reduce_mod_char; decide +kernel)) : n.Prime :=
  prime_of_lucas_list n g f prod unit fun x hx=>⟨fold_member f pr x hx,fold_member f test x hx⟩

private theorem pq2 : Nat.Prime 2 := by norm_num1
private theorem pq3 : Nat.Prime 3 := by norm_num1
private theorem pq5 : Nat.Prime 5 := by norm_num1
private theorem pq7 : Nat.Prime 7 := by norm_num1
private theorem pq11 : Nat.Prime 11 := by norm_num1
private theorem pq13 : Nat.Prime 13 := by norm_num1
private theorem pq17 : Nat.Prime 17 := by norm_num1
private theorem pq19 : Nat.Prime 19 := by norm_num1
private theorem pq23 : Nat.Prime 23 := by norm_num1
private theorem pq29 : Nat.Prime 29 := by norm_num1
private theorem pq37 : Nat.Prime 37 := by norm_num1
private theorem pq41 : Nat.Prime 41 := by norm_num1
private theorem pq73 : Nat.Prime 73 := by norm_num1
private theorem pq113 : Nat.Prime 113 := by norm_num1
private theorem pq137 : Nat.Prime 137 := by norm_num1

set_option maxRecDepth 40000 in
private theorem pq301993 : Nat.Prime 301993 :=
  lucas_factors 5 [(2,3),(3,1),(12583,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq303073 : Nat.Prime 303073 :=
  lucas_factors 5 [(2,5),(3,1),(7,1),(11,1),(41,1)] ⟨pq2,pq3,pq7,pq11,pq41,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq337021 : Nat.Prime 337021 :=
  lucas_factors 10 [(2,2),(3,1),(5,1),(41,1),(137,1)] ⟨pq2,pq3,pq5,pq41,pq137,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq353641 : Nat.Prime 353641 :=
  lucas_factors 11 [(2,3),(3,1),(5,1),(7,1),(421,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq389569 : Nat.Prime 389569 :=
  lucas_factors 7 [(2,6),(3,1),(2029,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq461393 : Nat.Prime 461393 :=
  lucas_factors 3 [(2,4),(28837,1)] ⟨pq2,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq563081 : Nat.Prime 563081 :=
  lucas_factors 6 [(2,3),(5,1),(7,1),(2011,1)] ⟨pq2,pq5,pq7,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq597769 : Nat.Prime 597769 :=
  lucas_factors 19 [(2,3),(3,1),(24907,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq686009 : Nat.Prime 686009 :=
  lucas_factors 3 [(2,3),(85751,1)] ⟨pq2,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq696617 : Nat.Prime 696617 :=
  lucas_factors 3 [(2,3),(19,1),(4583,1)] ⟨pq2,pq19,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq735949 : Nat.Prime 735949 :=
  lucas_factors 2 [(2,2),(3,2),(20443,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq769387 : Nat.Prime 769387 :=
  lucas_factors 3 [(2,1),(3,1),(17,1),(19,1),(397,1)] ⟨pq2,pq3,pq17,pq19,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq779353 : Nat.Prime 779353 :=
  lucas_factors 10 [(2,3),(3,1),(7,1),(4639,1)] ⟨pq2,pq3,pq7,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq790459 : Nat.Prime 790459 :=
  lucas_factors 3 [(2,1),(3,1),(131743,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1156429 : Nat.Prime 1156429 :=
  lucas_factors 2 [(2,2),(3,2),(7,1),(13,1),(353,1)] ⟨pq2,pq3,pq7,pq13,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1718551 : Nat.Prime 1718551 :=
  lucas_factors 6 [(2,1),(3,3),(5,2),(19,1),(67,1)] ⟨pq2,pq3,pq5,pq19,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1750267 : Nat.Prime 1750267 :=
  lucas_factors 3 [(2,1),(3,2),(7,1),(29,1),(479,1)] ⟨pq2,pq3,pq7,pq29,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1768321 : Nat.Prime 1768321 :=
  lucas_factors 37 [(2,7),(3,2),(5,1),(307,1)] ⟨pq2,pq3,pq5,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1817177 : Nat.Prime 1817177 :=
  lucas_factors 3 [(2,3),(227147,1)] ⟨pq2,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1841443 : Nat.Prime 1841443 :=
  lucas_factors 2 [(2,1),(3,1),(19,1),(29,1),(557,1)] ⟨pq2,pq3,pq19,pq29,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1868257 : Nat.Prime 1868257 :=
  lucas_factors 5 [(2,5),(3,2),(13,1),(499,1)] ⟨pq2,pq3,pq13,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1873513 : Nat.Prime 1873513 :=
  lucas_factors 7 [(2,3),(3,2),(26021,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq2080423 : Nat.Prime 2080423 :=
  lucas_factors 3 [(2,1),(3,2),(41,1),(2819,1)] ⟨pq2,pq3,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq6922921 : Nat.Prime 6922921 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(31,1),(1861,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq10771417 : Nat.Prime 10771417 :=
  lucas_factors 7 [(2,3),(3,2),(149603,1)] ⟨pq2,pq3,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq11384189 : Nat.Prime 11384189 :=
  lucas_factors 2 [(2,2),(53,1),(53699,1)] ⟨pq2,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq12705841 : Nat.Prime 12705841 :=
  lucas_factors 13 [(2,4),(3,2),(5,1),(7,1),(2521,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq14199121 : Nat.Prime 14199121 :=
  lucas_factors 7 [(2,4),(3,2),(5,1),(13,1),(37,1),(41,1)] ⟨pq2,pq3,pq5,pq13,pq37,pq41,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq16718809 : Nat.Prime 16718809 :=
  lucas_factors 22 [(2,3),(3,1),(696617,1)] ⟨pq2,pq3,pq696617,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq17981947 : Nat.Prime 17981947 :=
  lucas_factors 2 [(2,1),(3,3),(53,1),(61,1),(103,1)] ⟨pq2,pq3,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq28137721 : Nat.Prime 28137721 :=
  lucas_factors 21 [(2,3),(3,1),(5,1),(13,1),(17,1),(1061,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq30513097 : Nat.Prime 30513097 :=
  lucas_factors 7 [(2,3),(3,2),(17,1),(97,1),(257,1)] ⟨pq2,pq3,pq17,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq40429537 : Nat.Prime 40429537 :=
  lucas_factors 5 [(2,5),(3,1),(7,1),(17,1),(3539,1)] ⟨pq2,pq3,pq7,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq44838169 : Nat.Prime 44838169 :=
  lucas_factors 7 [(2,3),(3,1),(1868257,1)] ⟨pq2,pq3,pq1868257,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq56008543 : Nat.Prime 56008543 :=
  lucas_factors 3 [(2,1),(3,1),(19,1),(23,1),(41,1),(521,1)] ⟨pq2,pq3,pq19,pq23,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq56275441 : Nat.Prime 56275441 :=
  lucas_factors 7 [(2,4),(3,1),(5,1),(13,1),(17,1),(1061,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq81523681 : Nat.Prime 81523681 :=
  lucas_factors 22 [(2,5),(3,1),(5,1),(7,1),(19,1),(1277,1)] ⟨pq2,pq3,pq5,pq7,pq19,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq101178751 : Nat.Prime 101178751 :=
  lucas_factors 7 [(2,1),(3,1),(5,4),(26981,1)] ⟨pq2,pq3,pq5,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq144746363 : Nat.Prime 144746363 :=
  lucas_factors 2 [(2,1),(967,1),(74843,1)] ⟨pq2,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq202357501 : Nat.Prime 202357501 :=
  lucas_factors 2 [(2,2),(3,1),(5,4),(26981,1)] ⟨pq2,pq3,pq5,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq404715001 : Nat.Prime 404715001 :=
  lucas_factors 19 [(2,3),(3,1),(5,4),(26981,1)] ⟨pq2,pq3,pq5,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq432599183 : Nat.Prime 432599183 :=
  lucas_factors 5 [(2,1),(19,1),(11384189,1)] ⟨pq2,pq19,pq11384189,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq589932817 : Nat.Prime 589932817 :=
  lucas_factors 7 [(2,4),(3,1),(11,1),(79,1),(14143,1)] ⟨pq2,pq3,pq11,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq784119601 : Nat.Prime 784119601 :=
  lucas_factors 13 [(2,4),(3,2),(5,2),(11,1),(19801,1)] ⟨pq2,pq3,pq5,pq11,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1736956357 : Nat.Prime 1736956357 :=
  lucas_factors 6 [(2,2),(3,1),(144746363,1)] ⟨pq2,pq3,pq144746363,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1984563001 : Nat.Prime 1984563001 :=
  lucas_factors 29 [(2,3),(3,2),(5,3),(7,1),(17,2),(109,1)] ⟨pq2,pq3,pq5,pq7,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq2157833641 : Nat.Prime 2157833641 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(17981947,1)] ⟨pq2,pq3,pq5,pq17981947,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq3473912713 : Nat.Prime 3473912713 :=
  lucas_factors 5 [(2,3),(3,1),(144746363,1)] ⟨pq2,pq3,pq144746363,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq3852708091 : Nat.Prime 3852708091 :=
  lucas_factors 7 [(2,1),(3,1),(5,1),(7,1),(11,1),(19,1),(41,1),(2141,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq19,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq4315667281 : Nat.Prime 4315667281 :=
  lucas_factors 22 [(2,4),(3,1),(5,1),(17981947,1)] ⟨pq2,pq3,pq5,pq17981947,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq4798962481 : Nat.Prime 4798962481 :=
  lucas_factors 14 [(2,4),(3,1),(5,1),(13,1),(97,1),(101,1),(157,1)] ⟨pq2,pq3,pq5,pq13,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq5049019561 : Nat.Prime 5049019561 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(13,1),(53,1),(79,1),(773,1)] ⟨pq2,pq3,pq5,pq13,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq6256405153 : Nat.Prime 6256405153 :=
  lucas_factors 7 [(2,5),(3,2),(757,1),(28697,1)] ⟨pq2,pq3,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq6448958881 : Nat.Prime 6448958881 :=
  lucas_factors 33 [(2,5),(3,1),(5,1),(7,1),(13,2),(41,1),(277,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq6722971513 : Nat.Prime 6722971513 :=
  lucas_factors 5 [(2,3),(3,1),(163,1),(1718551,1)] ⟨pq2,pq3,by norm_num1,pq1718551,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq6921586927 : Nat.Prime 6921586927 :=
  lucas_factors 5 [(2,1),(3,2),(23,1),(16718809,1)] ⟨pq2,pq3,pq23,pq16718809,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq7705416181 : Nat.Prime 7705416181 :=
  lucas_factors 24 [(2,2),(3,1),(5,1),(7,1),(11,1),(19,1),(41,1),(2141,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq19,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq7763701441 : Nat.Prime 7763701441 :=
  lucas_factors 14 [(2,6),(3,1),(5,1),(11,1),(17,1),(59,1),(733,1)] ⟨pq2,pq3,pq5,pq11,pq17,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq11488517041 : Nat.Prime 11488517041 :=
  lucas_factors 38 [(2,4),(3,1),(5,1),(7,1),(11,1),(13,1),(17,1),(29,1),(97,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq13,pq17,pq29,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq13843173853 : Nat.Prime 13843173853 :=
  lucas_factors 2 [(2,2),(3,2),(23,1),(16718809,1)] ⟨pq2,pq3,pq23,pq16718809,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq15410832361 : Nat.Prime 15410832361 :=
  lucas_factors 13 [(2,3),(3,1),(5,1),(7,1),(11,1),(19,1),(41,1),(2141,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq19,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq16003388521 : Nat.Prime 16003388521 :=
  lucas_factors 11 [(2,3),(3,2),(5,1),(7,1),(251,1),(25301,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq16867864003 : Nat.Prime 16867864003 :=
  lucas_factors 2 [(2,1),(3,1),(11,1),(15619,1),(16363,1)] ⟨pq2,pq3,pq11,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq16969333201 : Nat.Prime 16969333201 :=
  lucas_factors 13 [(2,4),(3,1),(5,2),(19,1),(101,1),(7369,1)] ⟨pq2,pq3,pq5,pq19,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq17253574561 : Nat.Prime 17253574561 :=
  lucas_factors 7 [(2,5),(3,3),(5,1),(43,1),(293,1),(317,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq20321481601 : Nat.Prime 20321481601 :=
  lucas_factors 13 [(2,7),(3,2),(5,2),(7,1),(100801,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq22977034081 : Nat.Prime 22977034081 :=
  lucas_factors 31 [(2,5),(3,1),(5,1),(7,1),(11,1),(13,1),(17,1),(29,1),(97,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq13,pq17,pq29,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq26321586241 : Nat.Prime 26321586241 :=
  lucas_factors 13 [(2,6),(3,1),(5,1),(89,1),(239,1),(1289,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq28124567281 : Nat.Prime 28124567281 :=
  lucas_factors 11 [(2,4),(3,5),(5,1),(37,1),(61,1),(641,1)] ⟨pq2,pq3,pq5,pq37,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq32006777041 : Nat.Prime 32006777041 :=
  lucas_factors 11 [(2,4),(3,2),(5,1),(7,1),(251,1),(25301,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq33938666401 : Nat.Prime 33938666401 :=
  lucas_factors 29 [(2,5),(3,1),(5,2),(19,1),(101,1),(7369,1)] ⟨pq2,pq3,pq5,pq19,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq37409056921 : Nat.Prime 37409056921 :=
  lucas_factors 7 [(2,3),(3,2),(5,1),(17,1),(29,1),(131,1),(1609,1)] ⟨pq2,pq3,pq5,pq17,pq29,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq38506913083 : Nat.Prime 38506913083 :=
  lucas_factors 2 [(2,1),(3,3),(11,1),(41,1),(67,1),(23599,1)] ⟨pq2,pq3,pq11,pq41,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq67877332801 : Nat.Prime 67877332801 :=
  lucas_factors 14 [(2,6),(3,1),(5,2),(19,1),(101,1),(7369,1)] ⟨pq2,pq3,pq5,pq19,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq70601170681 : Nat.Prime 70601170681 :=
  lucas_factors 7 [(2,3),(3,2),(5,1),(17,1),(53,1),(307,1),(709,1)] ⟨pq2,pq3,pq5,pq17,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq85470037801 : Nat.Prime 85470037801 :=
  lucas_factors 26 [(2,3),(3,1),(5,2),(7,1),(23,1),(107,1),(8269,1)] ⟨pq2,pq3,pq5,pq7,pq23,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq105032736121 : Nat.Prime 105032736121 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(13,2),(113,1),(45833,1)] ⟨pq2,pq3,pq5,pq13,pq113,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq108149228461 : Nat.Prime 108149228461 :=
  lucas_factors 26 [(2,2),(3,4),(5,1),(7,1),(13,1),(29,1),(41,1),(617,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq29,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq110745390823 : Nat.Prime 110745390823 :=
  lucas_factors 3 [(2,1),(3,1),(11,1),(31,1),(1291,1),(41927,1)] ⟨pq2,pq3,pq11,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq120737471401 : Nat.Prime 120737471401 :=
  lucas_factors 11 [(2,3),(3,3),(5,2),(7,1),(13,1),(17,1),(97,1),(149,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq17,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq133624337761 : Nat.Prime 133624337761 :=
  lucas_factors 11 [(2,5),(3,2),(5,1),(53,1),(359,1),(4877,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq167690566321 : Nat.Prime 167690566321 :=
  lucas_factors 13 [(2,4),(3,1),(5,1),(17,1),(19,1),(127,1),(17033,1)] ⟨pq2,pq3,pq5,pq17,pq19,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq174853916161 : Nat.Prime 174853916161 :=
  lucas_factors 13 [(2,9),(3,1),(5,1),(7,1),(11,1),(17,1),(17393,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq216298456921 : Nat.Prime 216298456921 :=
  lucas_factors 11 [(2,3),(3,4),(5,1),(7,1),(13,1),(29,1),(41,1),(617,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq29,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq227165634841 : Nat.Prime 227165634841 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(41,1),(137,1),(337021,1)] ⟨pq2,pq3,pq5,pq41,pq137,pq337021,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq236150096041 : Nat.Prime 236150096041 :=
  lucas_factors 13 [(2,3),(3,2),(5,1),(17,2),(23,1),(29,1),(41,1),(83,1)] ⟨pq2,pq3,pq5,pq17,pq23,pq29,pq41,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq269707666801 : Nat.Prime 269707666801 :=
  lucas_factors 7 [(2,4),(3,1),(5,2),(11,1),(13,1),(37,1),(107,1),(397,1)] ⟨pq2,pq3,pq5,pq11,pq13,pq37,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq303957468361 : Nat.Prime 303957468361 :=
  lucas_factors 11 [(2,3),(3,2),(5,1),(7,2),(13,1),(17,1),(77969,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq17,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq356641641361 : Nat.Prime 356641641361 :=
  lucas_factors 21 [(2,4),(3,3),(5,1),(17,1),(23,1),(37,1),(101,1),(113,1)] ⟨pq2,pq3,pq5,pq17,pq23,pq37,by norm_num1,pq113,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq494026946041 : Nat.Prime 494026946041 :=
  lucas_factors 13 [(2,3),(3,1),(5,1),(83,1),(499,1),(99401,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq526511408281 : Nat.Prime 526511408281 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(11,1),(13,2),(23,1),(89,1),(1153,1)] ⟨pq2,pq3,pq5,pq11,pq13,pq23,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq539096783161 : Nat.Prime 539096783161 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(13,1),(17,1),(509,1),(39937,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq605441180401 : Nat.Prime 605441180401 :=
  lucas_factors 26 [(2,4),(3,1),(5,2),(7,1),(73,1),(131,1),(7537,1)] ⟨pq2,pq3,pq5,pq7,pq73,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq698052650881 : Nat.Prime 698052650881 :=
  lucas_factors 14 [(2,7),(3,1),(5,1),(13,1),(17,1),(61,1),(149,1),(181,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq795223177321 : Nat.Prime 795223177321 :=
  lucas_factors 14 [(2,3),(3,1),(5,1),(11,1),(13,1),(17,1),(89,1),(109,1),(281,1)] ⟨pq2,pq3,pq5,pq11,pq13,pq17,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq914721449881 : Nat.Prime 914721449881 :=
  lucas_factors 11 [(2,3),(3,1),(5,1),(7,1),(83,1),(97,1),(135257,1)] ⟨pq2,pq3,pq5,pq7,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1256240888281 : Nat.Prime 1256240888281 :=
  lucas_factors 39 [(2,3),(3,2),(5,1),(7,1),(17,1),(29,1),(37,1),(27329,1)] ⟨pq2,pq3,pq5,pq7,pq17,pq29,pq37,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1550435471521 : Nat.Prime 1550435471521 :=
  lucas_factors 11 [(2,5),(3,1),(5,1),(13,1),(17,1),(83,1),(293,1),(601,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq1818631539961 : Nat.Prime 1818631539961 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(17,1),(23,1),(691,1),(56093,1)] ⟨pq2,pq3,pq5,pq17,pq23,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq2418436052761 : Nat.Prime 2418436052761 :=
  lucas_factors 29 [(2,3),(3,1),(5,1),(7,1),(13,1),(17,2),(19,1),(53,1),(761,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq17,pq19,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq2484329722201 : Nat.Prime 2484329722201 :=
  lucas_factors 11 [(2,3),(3,2),(5,2),(83,1),(109,1),(373,1),(409,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq3014713114561 : Nat.Prime 3014713114561 :=
  lucas_factors 17 [(2,6),(3,3),(5,1),(7,2),(29,1),(41,1),(53,1),(113,1)] ⟨pq2,pq3,pq5,pq7,pq29,pq41,by norm_num1,pq113,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq3045613188841 : Nat.Prime 3045613188841 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(131,1),(157,1),(541,1),(2281,1)] ⟨pq2,pq3,pq5,by norm_num1,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq5121667335721 : Nat.Prime 5121667335721 :=
  lucas_factors 7 [(2,3),(3,1),(5,1),(13,2),(17,1),(149,1),(179,1),(557,1)] ⟨pq2,pq3,pq5,pq13,pq17,by norm_num1,by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
private theorem pq5522257821121 : Nat.Prime 5522257821121 :=
  lucas_factors 29 [(2,6),(3,1),(5,1),(17,1),(19,1),(113,1),(173,1),(911,1)] ⟨pq2,pq3,pq5,pq17,pq19,pq113,by norm_num1,by norm_num1,trivial⟩

private theorem compact_path {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (r : ℕ) (xs : List ℕ)
    (hp : (r::xs).foldr (fun q rest => q.Prime ∧ rest) True)
    (ok : r∣p^4+1 ∧ (∀q∈r::xs, q≠2 ∧ q≠p) ∧
      (r::xs).IsChain (fun q y=>y∣q+1) ∧
      (let y := (r::xs).getLastD 0; 5∣y+1 ∨ (y≠5 ∧ 3∣y+1)) := by decide +kernel) : False := by
  exact path_end pp p7 om pr flat r xs ok.1 (fun q h=>⟨fold_member _ hp q h,ok.2.1 q h⟩) ok.2.2.1 ok.2.2.2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock0 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 1201 [601,43,11] ⟨by norm_num1,by norm_num1,by norm_num1,pq11,trivial⟩
  · exact row 7321 [523,131] ⟨by norm_num1,by norm_num1,by norm_num1,trivial⟩
  · exact row 14281 [37,19] ⟨by norm_num1,pq37,pq19,trivial⟩
  · exact row 41761 [19] ⟨by norm_num1,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 139921 [43,11] ⟨by norm_num1,by norm_num1,pq11,trivial⟩
  · exact row 353641 [151,19] ⟨pq353641,by norm_num1,pq19,trivial⟩
  · exact row 409 [] ⟨by norm_num1,trivial⟩
  · exact row 89 [] ⟨by norm_num1,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 25153 [12577,19] ⟨by norm_num1,by norm_num1,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 6922921 [37,19] ⟨pq6922921,pq37,pq19,trivial⟩
  · exact row 10753 [19] ⟨by norm_num1,pq19,trivial⟩
  · exact row 12705841 [50023,37,19] ⟨pq12705841,by norm_num1,pq37,pq19,trivial⟩
  · exact row 14199121 [144889] ⟨pq14199121,by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock1 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 281 [] ⟨by norm_num1,trivial⟩
  · exact row 233 [] ⟨by norm_num1,trivial⟩
  · exact row 89 [] ⟨by norm_num1,trivial⟩
  · exact row 56275441 [28137721,67,17] ⟨pq56275441,pq28137721,by norm_num1,pq17,trivial⟩
  · exact row 4201 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 81523681 [8821,11] ⟨pq81523681,by norm_num1,pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 617 [] ⟨by norm_num1,trivial⟩
  · exact row 7001 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 601 [43,11] ⟨by norm_num1,by norm_num1,pq11,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 769 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 301993 [11] ⟨pq301993,pq11,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock2 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 257 [] ⟨by norm_num1,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 784119601 [56008543,1750267,347] ⟨pq784119601,pq56008543,pq1750267,by norm_num1,trivial⟩
  · exact row 241 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 977 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 809 [] ⟨by norm_num1,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 1984563001 [1327,83] ⟨pq1984563001,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 30593 [] ⟨by norm_num1,trivial⟩
  · exact row 241 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 569 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 353 [] ⟨by norm_num1,trivial⟩
  · exact row 25673 [] ⟨by norm_num1,trivial⟩
  · exact row 33937 [71] ⟨by norm_num1,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock3 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 2897 [] ⟨by norm_num1,trivial⟩
  · exact row 4798962481 [8929] ⟨pq4798962481,by norm_num1,trivial⟩
  · exact row 5049019561 [1789] ⟨pq5049019561,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 6448958881 [37,19] ⟨pq6448958881,pq37,pq19,trivial⟩
  · exact row 10771417 [769387,192347] ⟨pq10771417,pq769387,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 7763701441 [283,71] ⟨pq7763701441,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 39089 [] ⟨by norm_num1,trivial⟩
  · exact row 54217 [27109] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 2657 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1489 [] ⟨by norm_num1,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 3769 [] ⟨by norm_num1,trivial⟩
  · exact row 15410832361 [7705416181,3852708091,6619] ⟨pq15410832361,pq7705416181,pq3852708091,by norm_num1,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 17253574561 [79] ⟨pq17253574561,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock4 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 977 [] ⟨by norm_num1,trivial⟩
  · exact row 81649 [] ⟨by norm_num1,trivial⟩
  · exact row 20321481601 [199] ⟨pq20321481601,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 22977034081 [11488517041,39937,19] ⟨pq22977034081,pq11488517041,by norm_num1,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 26321586241 [1841443,11] ⟨pq26321586241,pq1841443,pq11,trivial⟩
  · exact row 28124567281 [631,79] ⟨pq28124567281,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 401 [] ⟨by norm_num1,trivial⟩
  · exact row 32006777041 [16003388521,11] ⟨pq32006777041,pq16003388521,pq11,trivial⟩
  · exact row 6353 [] ⟨by norm_num1,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 37409056921 [30513097,11] ⟨pq37409056921,pq30513097,pq11,trivial⟩
  · exact row 449 [] ⟨by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 25657 [12829] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock5 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 4153 [67,17] ⟨by norm_num1,by norm_num1,pq17,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 67877332801 [33938666401,16969333201,137] ⟨pq67877332801,pq33938666401,pq16969333201,pq137,trivial⟩
  · exact row 70601170681 [349] ⟨pq70601170681,by norm_num1,trivial⟩
  · exact row 953 [] ⟨by norm_num1,trivial⟩
  · exact row 26113 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 81569 [] ⟨by norm_num1,trivial⟩
  · exact row 85470037801 [67,17] ⟨pq85470037801,by norm_num1,pq17,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 59417 [] ⟨by norm_num1,trivial⟩
  · exact row 105032736121 [164299] ⟨pq105032736121,by norm_num1,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock6 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 69497 [] ⟨by norm_num1,trivial⟩
  · exact row 120737471401 [19] ⟨pq120737471401,pq19,trivial⟩
  · exact row 2377 [29] ⟨by norm_num1,pq29,trivial⟩
  · exact row 133624337761 [1867,467] ⟨pq133624337761,by norm_num1,by norm_num1,trivial⟩
  · exact row 521 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 2273 [] ⟨by norm_num1,trivial⟩
  · exact row 313 [157,79] ⟨by norm_num1,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 167690566321 [27793,1069] ⟨pq167690566321,by norm_num1,by norm_num1,trivial⟩
  · exact row 174853916161 [3511,439] ⟨pq174853916161,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 409 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 216298456921 [108149228461,11] ⟨pq216298456921,pq108149228461,pq11,trivial⟩
  · exact row 227165634841 [3709] ⟨pq227165634841,by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock7 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 34033 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 236150096041 [16867864003,19] ⟨pq236150096041,pq16867864003,pq19,trivial⟩
  · exact row 93553 [29] ⟨by norm_num1,pq29,trivial⟩
  · exact row 89 [] ⟨by norm_num1,trivial⟩
  · exact row 269707666801 [19] ⟨pq269707666801,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 7057 [3529] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 1553 [] ⟨by norm_num1,trivial⟩
  · exact row 303957468361 [43,11] ⟨pq303957468361,by norm_num1,pq11,trivial⟩
  · exact row 1289 [] ⟨by norm_num1,trivial⟩
  · exact row 24097 [12049] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 929 [] ⟨by norm_num1,trivial⟩
  · exact row 356641641361 [283,71] ⟨pq356641641361,by norm_num1,by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 132961 [19] ⟨by norm_num1,pq19,trivial⟩
  · exact row 929 [] ⟨by norm_num1,trivial⟩
  · exact row 3449 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock8 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 31649 [] ⟨by norm_num1,trivial⟩
  · exact row 89 [] ⟨by norm_num1,trivial⟩
  · exact row 494026946041 [44838169] ⟨pq494026946041,pq44838169,trivial⟩
  · exact row 461393 [] ⟨pq461393,trivial⟩
  · exact row 526511408281 [4315667281,2157833641,23] ⟨pq526511408281,pq4315667281,pq2157833641,pq23,trivial⟩
  · exact row 539096783161 [38506913083,19] ⟨pq539096783161,pq38506913083,pq19,trivial⟩
  · exact row 3209 [] ⟨by norm_num1,trivial⟩
  · exact row 89 [] ⟨by norm_num1,trivial⟩
  · exact row 1993 [997,499] ⟨by norm_num1,by norm_num1,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 605441180401 [37,19] ⟨pq605441180401,pq37,pq19,trivial⟩
  · exact row 68281 [34141,43,11] ⟨by norm_num1,by norm_num1,by norm_num1,pq11,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 698052650881 [2080423,19] ⟨pq698052650881,pq2080423,pq19,trivial⟩
  · exact row 1433 [] ⟨by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock9 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 953 [] ⟨by norm_num1,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 795223177321 [19] ⟨pq795223177321,pq19,trivial⟩
  · exact row 353 [] ⟨by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 233 [] ⟨by norm_num1,trivial⟩
  · exact row 914721449881 [499] ⟨pq914721449881,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 929 [] ⟨by norm_num1,trivial⟩
  · exact row 1601 [] ⟨by norm_num1,trivial⟩
  · exact row 457 [229] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 241 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 779353 [47] ⟨pq779353,by norm_num1,trivial⟩
  · exact row 137 [] ⟨pq137,trivial⟩
  · exact row 597769 [] ⟨pq597769,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 3473912713 [1736956357,1156429] ⟨pq3473912713,pq1736956357,pq1156429,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock10 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1256240888281 [379] ⟨pq1256240888281,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 2393 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 257 [] ⟨by norm_num1,trivial⟩
  · exact row 1297 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 15737 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1297 [11] ⟨by norm_num1,pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 2441 [] ⟨by norm_num1,trivial⟩
  · exact row 13001 [] ⟨by norm_num1,trivial⟩
  · exact row 1550435471521 [110745390823,13843173853,6921586927,432599183] ⟨pq1550435471521,pq110745390823,pq13843173853,pq6921586927,pq432599183,trivial⟩
  · exact row 40429537 [23] ⟨pq40429537,pq23,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 617 [] ⟨by norm_num1,trivial⟩
  · exact row 1818631539961 [735949] ⟨pq1818631539961,pq735949,trivial⟩
  · exact row 28433 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock11 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 3217 [1609] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 155201 [] ⟨by norm_num1,trivial⟩
  · exact row 17929 [] ⟨by norm_num1,trivial⟩
  · exact row 6256405153 [26449] ⟨pq6256405153,by norm_num1,trivial⟩
  · exact row 449 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 6722971513 [19] ⟨pq6722971513,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 2418436052761 [2239] ⟨pq2418436052761,by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1721 [] ⟨by norm_num1,trivial⟩
  · exact row 2484329722201 [37,19] ⟨pq2484329722201,pq37,pq19,trivial⟩
  · exact row 201209 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock12 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1657 [829] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 401 [] ⟨by norm_num1,trivial⟩
  · exact row 3014713114561 [139] ⟨pq3014713114561,by norm_num1,trivial⟩
  · exact row 3045613188841 [43,11] ⟨pq3045613188841,by norm_num1,pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 281 [] ⟨by norm_num1,trivial⟩
  · exact row 21169 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 1817177 [] ⟨pq1817177,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 233 [] ⟨by norm_num1,trivial⟩
  · exact row 457 [229] ⟨by norm_num1,by norm_num1,trivial⟩
  · exact row 15217 [1087,17] ⟨by norm_num1,by norm_num1,pq17,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 3001 [19] ⟨by norm_num1,pq19,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock13 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 37537 [137] ⟨by norm_num1,pq137,trivial⟩
  · exact row 303073 [151537,17] ⟨pq303073,by norm_num1,pq17,trivial⟩
  · exact row 18257 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 36713 [] ⟨by norm_num1,trivial⟩
  · exact row 60257 [] ⟨by norm_num1,trivial⟩
  · exact row 389569 [] ⟨pq389569,trivial⟩
  · exact row 3457 [19] ⟨by norm_num1,pq19,trivial⟩
  · exact row 109609 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 5121667335721 [37,19] ⟨pq5121667335721,pq37,pq19,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 5522257821121 [1768321,617] ⟨pq5522257821121,pq1768321,by norm_num1,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem graphBlock14 {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q))
    (member : p∈([1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999] : List ℕ)) : False := by
  have row := @compact_path p m S pp p7 om pr flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 563081 [] ⟨pq563081,trivial⟩
  · exact row 1873513 [19] ⟨pq1873513,pq19,trivial⟩
  · exact row 313 [157,79] ⟨by norm_num1,by norm_num1,by norm_num1,trivial⟩
  · exact row 113 [] ⟨pq113,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 54673 [27337,13669] ⟨by norm_num1,by norm_num1,by norm_num1,trivial⟩
  · exact row 281 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 686009 [] ⟨pq686009,trivial⟩
  · exact row 589932817 [213589] ⟨pq589932817,by norm_num1,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 131849 [] ⟨by norm_num1,trivial⟩
  · exact row 404715001 [202357501,101178751,790459] ⟨pq404715001,pq202357501,pq101178751,pq790459,trivial⟩
  · exact row 409 [] ⟨by norm_num1,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 73 [37,19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 569 [] ⟨by norm_num1,trivial⟩

set_option maxRecDepth 10000 in
private theorem coverBlock0 : (List.range' 7 82).all (fun p => decide (p∈([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock1 : (List.range' 89 104).all (fun p => decide (p∈([89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock2 : (List.range' 193 118).all (fun p => decide (p∈([193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock3 : (List.range' 311 122).all (fun p => decide (p∈([311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock4 : (List.range' 433 136).all (fun p => decide (p∈([433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock5 : (List.range' 569 114).all (fun p => decide (p∈([569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock6 : (List.range' 683 144).all (fun p => decide (p∈([683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock7 : (List.range' 827 144).all (fun p => decide (p∈([827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock8 : (List.range' 971 126).all (fun p => decide (p∈([971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock9 : (List.range' 1097 152).all (fun p => decide (p∈([1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock10 : (List.range' 1249 174).all (fun p => decide (p∈([1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock11 : (List.range' 1423 126).all (fun p => decide (p∈([1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock12 : (List.range' 1549 144).all (fun p => decide (p∈([1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock13 : (List.range' 1693 168).all (fun p => decide (p∈([1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem coverBlock14 : (List.range' 1861 139).all (fun p => decide (p∈([1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999] : List ℕ)) ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true := by decide +kernel

/-- Every ordinary prime path in this entire finite range collides with the seed
supply at three or five, independently of the binary exponent. -/
theorem small_impossible {p m : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (sm : p<2000) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) : False := by
  have use (n m : ℕ) (L : List ℕ) (lo : n≤p) (hi : p<n+m)
      (cert : (List.range' n m).all (fun p => decide (p∈L) ||
        ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).any (fun d=>1<d && d<p && p%d==0))=true) : p∈L := by
    have loc : p∈List.range' n m := List.mem_range'.mpr ⟨p-n,by omega,by simp; omega⟩
    have found := List.all_eq_true.mp cert p loc
    rcases Bool.or_eq_true_iff.mp found with here|bad
    · exact of_decide_eq_true here
    · obtain ⟨d,_,ev⟩ := List.any_eq_true.mp bad
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ev
      rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero ev.2) with h|h <;> omega
  by_cases hi0 : p<89
  · exact graphBlock0 pp p7 om pr flat (use 7 82 _ (by omega) (by omega) coverBlock0)
  by_cases hi1 : p<193
  · exact graphBlock1 pp p7 om pr flat (use 89 104 _ (by omega) (by omega) coverBlock1)
  by_cases hi2 : p<311
  · exact graphBlock2 pp p7 om pr flat (use 193 118 _ (by omega) (by omega) coverBlock2)
  by_cases hi3 : p<433
  · exact graphBlock3 pp p7 om pr flat (use 311 122 _ (by omega) (by omega) coverBlock3)
  by_cases hi4 : p<569
  · exact graphBlock4 pp p7 om pr flat (use 433 136 _ (by omega) (by omega) coverBlock4)
  by_cases hi5 : p<683
  · exact graphBlock5 pp p7 om pr flat (use 569 114 _ (by omega) (by omega) coverBlock5)
  by_cases hi6 : p<827
  · exact graphBlock6 pp p7 om pr flat (use 683 144 _ (by omega) (by omega) coverBlock6)
  by_cases hi7 : p<971
  · exact graphBlock7 pp p7 om pr flat (use 827 144 _ (by omega) (by omega) coverBlock7)
  by_cases hi8 : p<1097
  · exact graphBlock8 pp p7 om pr flat (use 971 126 _ (by omega) (by omega) coverBlock8)
  by_cases hi9 : p<1249
  · exact graphBlock9 pp p7 om pr flat (use 1097 152 _ (by omega) (by omega) coverBlock9)
  by_cases hi10 : p<1423
  · exact graphBlock10 pp p7 om pr flat (use 1249 174 _ (by omega) (by omega) coverBlock10)
  by_cases hi11 : p<1549
  · exact graphBlock11 pp p7 om pr flat (use 1423 126 _ (by omega) (by omega) coverBlock11)
  by_cases hi12 : p<1693
  · exact graphBlock12 pp p7 om pr flat (use 1549 144 _ (by omega) (by omega) coverBlock12)
  by_cases hi13 : p<1861
  · exact graphBlock13 pp p7 om pr flat (use 1693 168 _ (by omega) (by omega) coverBlock13)
  exact graphBlock14 pp p7 om pr flat (use 1861 139 _ (by omega) (by omega) coverBlock14)

end OMA.QuarticFinite

/- The finite divisor paths and the uniform large-prime estimate leave the
single possible fourth-power core 625. -/
namespace OMA.QuarticBound
open Finset

/-- Every balanced odd prime fourth-power core in this binary class is 625. -/
theorem only_five {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) : p=5 := by
  have pair q (h : q∈S) := And.intro (ord q h).1 (ord q h).2.1
  have off : p∉S := fun h=>(ord p h).2.2 rfl
  have om : Odd m := ⟨l,by omega⟩
  by_contra five
  by_cases big : 2000≤p
  · exact OMA.CoreGapArithmetic.large_prime_impossible pp (by decide : 2≤4) big idx ord flat
  by_cases three : p=3
  · subst p
    exact OMA.QuarticFinite.three om pair off flat
  have p7 : 7≤p := by
    by_contra! sm
    interval_cases p <;> norm_num at *
  exact OMA.QuarticFinite.small_impossible pp p7 (by omega) om pair flat

/-- The Gaussian component bounds at 625 give an absolute bound on its index. -/
theorem absolute {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) : l<30 := by
  obtain rfl := only_five pp p2 idx ord flat
  exact OMA.FiveQuartic.cut idx (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩)
    (fun h=>(ord 5 h).2.2 rfl) flat

/-- The bound in the uniform prime-power format. -/
theorem bound {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) :
    l < max 30 (Nat.clog 2 (16*(p^4)^2)) :=
  (absolute pp p2 idx ord flat).trans_le (le_max_left ..)

/-- The binary exponent is at most 118 for all odd prime fourth-power cores. -/
theorem exponent {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) : 2*m≤118 := by
  have h := absolute pp p2 idx ord flat
  omega

end OMA.QuarticBound

/- Exact fourth-power direct successors. Wall's known unitary perfect number
has binary exponent 18 and realizes both values. -/
namespace OMA.QuarticExact
open Finset OMA.LayerBudget

/-- A finite ordinary prime subtree cannot consume more twos than the binary budget. -/
private theorem binary_budget {m : ℕ} {A S : Finset ℕ}
    (pr : ∀q∈S,q.Prime ∧ q≠2) (sub : A⊆S) (spent : 2^(2*m+2)∣626*(∏q∈A,(q+1)))
    (flat : (4^m+1)*626*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) : False := by
  have dv := spent.trans (Nat.mul_dvd_mul_left 626 (prod_dvd_prod_of_subset A S (fun q : ℕ=>q+1) sub))
  have full : 2^(2*m+2)∣(4^m+1)*626*(∏q∈S,(q+1)) := by rw [Nat.mul_assoc]; exact dv.mul_left _
  rw [flat,Nat.mul_assoc] at full
  have cop : Nat.Coprime (2^(2*m+2)) (5^4*(∏q∈S,q)) := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.mul_right (by decide) (Nat.Coprime.prod_right (fun q h=>
      (Nat.coprime_primes Nat.prime_two (pr q h).1).mpr (pr q h).2.symm))
  have lower := Nat.le_of_dvd (Nat.two_pow_pos (2*m+1)) (cop.dvd_of_dvd_mul_right full)
  exact (Nat.not_lt_of_ge lower) (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))

private theorem five_budget {m : ℕ} {A S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (off : 5∉S) (sub : A⊆S) (spent : 5^5∣(4^m+1)*(∏q∈A,(q+1)))
    (flat : (4^m+1)*626*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) : False := by
  have dv := spent.trans (Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset A S (fun q : ℕ=>q+1) sub))
  have full := dv.mul_left 626
  have eq : 626*((4^m+1)*(∏q∈S,(q+1)))=5^4*(2^(2*m+1)*(∏q∈S,q)) := by linear_combination flat
  rw [eq] at full
  have cop : Nat.Coprime (5^5) (2^(2*m+1)*(∏q∈S,q)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 5 2).pow_right _)
    exact Nat.Coprime.prod_right (fun q h=>(Nat.coprime_primes Nat.prime_five (pr q h).1).mpr (fun e=>off (e.symm ▸ h)))
  exact (by decide : ¬5^5∣5^4) (cop.dvd_of_dvd_mul_right full)

set_option maxRecDepth 30000 in
/-- The finite binary index remaining at 625 is precisely nine. -/
private theorem small_index {m l : ℕ} (idx : m=2*l+1) (hi : l<30)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2) (off : 5∉S)
    (flat : (4^m+1)*626*(∏q∈S,(q+1))=2^(2*m+1)*5^4*(∏q∈S,q)) : m=9 := by
  have ker (q : ℕ) (qp : q.Prime) (dv : q∣5^4) : q∈({5}:Finset ℕ) := mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp (qp.dvd_of_dvd_pow dv))
  obtain ⟨step,seed,unique,sep,sq,edgeSq,fixed,_⟩ := Generic.facts pr ker flat
  have born {q : ℕ} (pq : q.Prime) (ok : q≠2 ∧ q≠5) (dv : q∣4^m+1) : q∈S :=
    seed q pq ok.1 (by simpa using ok.2) dv
  have edge {q r : ℕ} (rp : r.Prime) (ok : r≠2 ∧ r≠5) (qs : q∈S) (dv : r∣q+1) : r∈S :=
    step r rp ok.1 (by simpa using ok.2) q qs dv
  have collision {r x y : ℕ} (rp : r.Prime) (ok : r≠2 ∧ r≠5) (xy : x≠y)
      (xs : x∈S) (ys : y∈S) (dx : r∣x+1) (dy : r∣y+1) : False :=
    xy (unique r rp ok.1 (by simpa using ok.2) x xs y ys dx dy)
  have repeatEdge {r x : ℕ} (rp : r.Prime) (ok : r≠2 ∧ r≠5) (xs : x∈S) (dx : r*r∣x+1) : False :=
    edgeSq r rp ok.1 (by simpa using ok.2) x xs dx
  have repeatRoot {r : ℕ} (rp : r.Prime) (ok : r≠2 ∧ r≠5) (dx : r*r∣4^m+1) : False :=
    sq r rp ok.1 (by simpa using ok.2) dx
  have crossing {r x : ℕ} (rp : r.Prime) (ok : r≠2 ∧ r≠5) (dx : r∣4^m+1) (xs : x∈S) (dv : r∣x+1) : False :=
    sep r rp ok.1 (by simpa using ok.2) dx x xs dv
  have fixed313 := fixed 313 (by norm_num1) (by decide) (by decide) (by decide)
  have fixed157 := edge (r:=157) (by norm_num1) (by decide) fixed313 (by decide)
  have fixed79 := edge (r:=79) (by norm_num1) (by decide) fixed157 (by decide)
  subst m
  interval_cases l
  · exfalso
    apply binary_budget pr (A:={79}) _ (by decide) flat
    intro x h
    simp only [mem_singleton] at h
    rw [h]; exact fixed79
  · exfalso
    have m13 := born (q:=13) (by norm_num1) (by decide) (by decide)
    apply binary_budget pr (A:={79,157,313,13}) _ (by decide) flat
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  · exfalso
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    have m3 := edge (r:=3) (by norm_num1) (by decide) m41 (by decide)
    have m7 := edge (r:=7) (by norm_num1) (by decide) m41 (by decide)
    apply binary_budget pr (A:={79,157,313,41,3,7}) _ (by decide) flat
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exfalso
    have m29 := born (q:=29) (by norm_num1) (by decide) (by decide)
    have m113 := born (q:=113) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m29 m113 (by decide) (by decide)
  · rfl
  · exfalso
    have m2113 := born (q:=2113) (by norm_num1) (by decide) (by decide)
    have m151 := edge (r:=151) (by norm_num1) (by decide) m2113 (by decide)
    have m19 := edge (r:=19) (by norm_num1) (by decide) m151 (by decide)
    have m397 := born (q:=397) (by norm_num1) (by decide) (by decide)
    have m199 := edge (r:=199) (by norm_num1) (by decide) m397 (by decide)
    apply five_budget pr off (A:={79,19,199}) _ (by decide) flat
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  · exfalso
    have m53 := born (q:=53) (by norm_num1) (by decide) (by decide)
    exact repeatEdge (r:=3) (by norm_num1) (by decide) m53 (by decide)
  · exfalso
    have m13 := born (q:=13) (by norm_num1) (by decide) (by decide)
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    exact collision (r:=7) (by norm_num1) (by decide) (by decide) m13 m41 (by decide) (by decide)
  · exfalso
    have m137 := born (q:=137) (by norm_num1) (by decide) (by decide)
    have m23 := edge (r:=23) (by norm_num1) (by decide) m137 (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m137 m23 (by decide) (by decide)
  · exfalso
    have m457 := born (q:=457) (by norm_num1) (by decide) (by decide)
    exact crossing (r:=229) (by norm_num1) (by decide) (by decide) m457 (by decide)
  · exfalso
    have m29 := born (q:=29) (by norm_num1) (by decide) (by decide)
    have m113 := born (q:=113) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m29 m113 (by decide) (by decide)
  · exfalso
    have m1013 := born (q:=1013) (by norm_num1) (by decide) (by decide)
    exact repeatEdge (r:=13) (by norm_num1) (by decide) m1013 (by decide)
  · exfalso
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    have m101 := born (q:=101) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m41 m101 (by decide) (by decide)
  · exfalso
    have m246241 := born (q:=246241) (by norm_num1) (by decide) (by decide)
    have m123121 := edge (r:=123121) (by norm_num1) (by decide) m246241 (by decide)
    have m61561 := edge (r:=61561) (by norm_num1) (by decide) m123121 (by decide)
    have m30781 := edge (r:=30781) (by norm_num1) (by decide) m61561 (by decide)
    have m15391 := edge (r:=15391) (by norm_num1) (by decide) m30781 (by decide)
    exact crossing (r:=13) (by norm_num1) (by decide) (by decide) m15391 (by decide)
  · exfalso
    have m107367629 := born (q:=107367629) (by norm_num1) (by decide) (by decide)
    have m8501 := edge (r:=8501) (by norm_num1) (by decide) m107367629 (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m107367629 m8501 (by decide) (by decide)
  · exfalso
    have m5581 := born (q:=5581) (by norm_num1) (by decide) (by decide)
    have m2791 := edge (r:=2791) (by norm_num1) (by decide) m5581 (by decide)
    have m349 := edge (r:=349) (by norm_num1) (by decide) m2791 (by decide)
    have m8681 := born (q:=8681) (by norm_num1) (by decide) (by decide)
    have m1447 := edge (r:=1447) (by norm_num1) (by decide) m8681 (by decide)
    have m181 := edge (r:=181) (by norm_num1) (by decide) m1447 (by decide)
    exact collision (r:=7) (by norm_num1) (by decide) (by decide) m349 m181 (by decide) (by decide)
  · exfalso
    have m13 := born (q:=13) (by norm_num1) (by decide) (by decide)
    have m2113 := born (q:=2113) (by norm_num1) (by decide) (by decide)
    exact collision (r:=7) (by norm_num1) (by decide) (by decide) m13 m2113 (by decide) (by decide)
  · exfalso
    have m29 := born (q:=29) (by norm_num1) (by decide) (by decide)
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m29 m41 (by decide) (by decide)
  · exfalso
    have m149 := born (q:=149) (by norm_num1) (by decide) (by decide)
    have m593 := born (q:=593) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m149 m593 (by decide) (by decide)
  · exfalso
    exact repeatRoot (r:=13) (by norm_num1) (by decide) (by decide)
  · exfalso
    have m10169 := born (q:=10169) (by norm_num1) (by decide) (by decide)
    exact repeatEdge (r:=3) (by norm_num1) (by decide) m10169 (by decide)
  · exfalso
    have m173 := born (q:=173) (by norm_num1) (by decide) (by decide)
    have m29 := edge (r:=29) (by norm_num1) (by decide) m173 (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m173 m29 (by decide) (by decide)
  · exfalso
    have m13 := born (q:=13) (by norm_num1) (by decide) (by decide)
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    exact collision (r:=7) (by norm_num1) (by decide) (by decide) m13 m41 (by decide) (by decide)
  · exfalso
    have m3761 := born (q:=3761) (by norm_num1) (by decide) (by decide)
    exact repeatEdge (r:=3) (by norm_num1) (by decide) m3761 (by decide)
  · exfalso
    have m29 := born (q:=29) (by norm_num1) (by decide) (by decide)
    have m113 := born (q:=113) (by norm_num1) (by decide) (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m29 m113 (by decide) (by decide)
  · exfalso
    have m137 := born (q:=137) (by norm_num1) (by decide) (by decide)
    have m23 := edge (r:=23) (by norm_num1) (by decide) m137 (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m137 m23 (by decide) (by decide)
  · exfalso
    have m15358129 := born (q:=15358129) (by norm_num1) (by decide) (by decide)
    have m1535813 := edge (r:=1535813) (by norm_num1) (by decide) m15358129 (by decide)
    exact repeatEdge (r:=3) (by norm_num1) (by decide) m1535813 (by decide)
  · exfalso
    have m41 := born (q:=41) (by norm_num1) (by decide) (by decide)
    have m2113 := born (q:=2113) (by norm_num1) (by decide) (by decide)
    exact collision (r:=7) (by norm_num1) (by decide) (by decide) m41 m2113 (by decide) (by decide)
  · exfalso
    have m457 := born (q:=457) (by norm_num1) (by decide) (by decide)
    exact crossing (r:=229) (by norm_num1) (by decide) (by decide) m457 (by decide)
  · exfalso
    have m1181 := born (q:=1181) (by norm_num1) (by decide) (by decide)
    have m197 := edge (r:=197) (by norm_num1) (by decide) m1181 (by decide)
    exact collision (r:=3) (by norm_num1) (by decide) (by decide) m1181 m197 (by decide) (by decide)

/-- A quartic core in this binary class forces the exponent of two to equal eighteen. -/
theorem exponent_eq {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) :
    p=5 ∧ m=9 := by
  obtain rfl := OMA.QuarticBound.only_five pp p2 idx ord flat
  exact ⟨rfl,small_index idx (OMA.QuarticBound.absolute pp p2 idx ord flat)
    (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) (fun h=>(ord 5 h).2.2 rfl) flat⟩

/-- A direct prime successor in the simple support can arise only from seven or nineteen. -/
theorem direct_subset {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) :
    S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣4^m+1) ⊆ {7,19} := by
  obtain ⟨rfl,rfl⟩ := exponent_eq pp p2 idx ord flat
  intro q h
  obtain ⟨qs,ts,dv⟩ := Finset.mem_filter.mp h
  have tp := (ord _ ts).1
  have tq := (ord q qs).1
  have fac : (4:ℕ)^9+1=5*13*37*109 := by decide
  have lim : 2*q-1∣5*13*37*109 := fac ▸ dv
  rcases tp.dvd_mul.mp lim with re|hh
  · rcases tp.dvd_mul.mp re with re|hh
    · rcases tp.dvd_mul.mp re with a|b
      · have e := (Nat.prime_dvd_prime_iff_eq tp Nat.prime_five).mp a
        exact ((ord _ ts).2.2 e).elim
      · have e := (Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 13)).mp b
        exact Finset.mem_insert.mpr (Or.inl (by omega))
    · have e := (Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 37)).mp hh
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
  · have e := (Nat.prime_dvd_prime_iff_eq tp (by decide : Nat.Prime 109)).mp hh
    have eq : q=55 := by omega
    exact ((by decide : ¬Nat.Prime 55) (eq ▸ tq)).elim

theorem direct_count {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) :
    (S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣4^m+1)).card ≤ 2 := by
  exact (Finset.card_le_card (direct_subset pp p2 idx ord flat)).trans (by decide)

set_option maxRecDepth 8192 in
/-- The simple odd support of Wall's unitary perfect number attains the bound. -/
theorem wall_attains :
    ∃S : Finset ℕ, (∀q∈S,q.Prime ∧ q≠2 ∧ q≠5) ∧
    (4^9+1)*(5^4+1)*(∏q∈S,(q+1))=2^19*5^4*(∏q∈S,q) ∧
    (S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣4^9+1))=({7,19}:Finset ℕ) := by
  refine ⟨{3,7,11,13,19,37,79,109,157,313},?_,by decide,by decide⟩
  intro q h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

end OMA.QuarticExact

/- Squareful cores whose least prime is large compared with their total
prime multiplicity cannot support a balance in the two-mod-four class. -/
namespace OMA.CoreGapArithmetic
open Finset OMA.LayerBudget

/-- Compare each shifted prime power with a common factor, then apply
Bernoulli's inequality once to the sum of the exponents. -/
private theorem product_level {P : Finset ℕ} {e : ℕ→ℕ} {E : ℕ} (count : ∑p∈P,e p=E)
    (positive : 0<E) {z : ℚ} (pos : 0≤z)
    (base : ∀p∈P, 2≤p)
    (upper : ∀p∈P, (p:ℚ)^(e p)+1≤((p:ℚ)+z)^(e p))
    (size : ∀p∈P, 1000*(E:ℚ)*(1+z)≤3*((p:ℚ)+z)) :
    997*(∏p∈P,(p^(e p)+1))≤1000*(∏p∈P,(p-1)^(e p)) := by
  let u : ℚ := 3/(1000*(E:ℚ))
  have ep : (1:ℚ)≤E := by exact_mod_cast positive
  have den : 0<1000*(E:ℚ) := by positivity
  have un : 0≤u := by dsimp [u]; positivity
  have ul : u≤1 := (div_le_iff₀ den).mpr (by linarith)
  have bern := one_add_mul_le_pow (by linarith : -(2:ℚ)≤ -u) E
  have eu : (E:ℚ)*u=3/1000 := by dsimp [u]; field_simp
  have blo : (997/1000:ℚ)≤(1-u)^E := by
    rw [show (1:ℚ)+ -u=1-u by ring] at bern
    linarith
  have ind (p : ℕ) (h : p∈P) : (1-u)^(e p)*((p:ℚ)^(e p)+1)≤((p:ℚ)-1)^(e p) := by
    have loss : 1+z ≤ u*((p:ℚ)+z) := by
      dsimp [u]
      rw [div_mul_eq_mul_div,le_div_iff₀ den]
      nlinarith only [size p h]
    have step : (1-u)*((p:ℚ)+z)≤(p:ℚ)-1 := by linarith
    calc _ ≤ (1-u)^(e p)*((p:ℚ)+z)^(e p) := mul_le_mul_of_nonneg_left (upper p h) (pow_nonneg (by linarith) _)
         _ = ((1-u)*((p:ℚ)+z))^(e p) := (mul_pow ..).symm
         _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) step _
  have all := Finset.prod_le_prod (s:=P) (fun p (_ : p∈P) =>
    mul_nonneg (pow_nonneg (show 0≤1-u by linarith) (e p)) (show 0≤(p:ℚ)^(e p)+1 by positivity)) ind
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,count] at all
  have lhs := (mul_le_mul_of_nonneg_right blo (show 0≤∏p∈P,((p:ℚ)^(e p)+1) by positivity)).trans all
  have casts : ((∏p∈P,(p-1)^(e p) : ℕ):ℚ)=∏p∈P,((p:ℚ)-1)^(e p) := by
    push_cast
    apply Finset.prod_congr rfl
    intro p h
    rw [Nat.cast_sub (show 1≤p by have := base p h; omega),Nat.cast_one]
  have num : (997:ℚ)*((∏p∈P,(p^(e p)+1) : ℕ):ℚ)≤1000*((∏p∈P,(p-1)^(e p) : ℕ):ℚ) := by
    rw [casts]
    push_cast
    linarith only [lhs]
  exact_mod_cast num

/-- All odd components are large relative to their total multiplicity.
This version also permits exponent one. -/
theorem mixed_level {c E : ℕ} (count : ∑p∈c.primeFactors,c.factorization p=E) (positive : 0<E)
    (large : ∀p∈c.primeFactors,2000*E≤3*(p+1)) :
    997*(∏p∈c.primeFactors,(p^(c.factorization p)+1))≤1000*(∏p∈c.primeFactors,(p-1)^(c.factorization p)) := by
  apply product_level count positive (z:=1) (by norm_num) (fun p h=>(Nat.prime_of_mem_primeFactors h).two_le)
  · intro p h
    have ep := ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd (Nat.mem_primeFactors.mp h).2.2 (Nat.dvd_of_mem_primeFactors h)).ne'
    have inc := Nat.pow_lt_pow_left (show p<p+1 by omega) ep
    exact_mod_cast (show p^(c.factorization p)+1≤(p+1)^(c.factorization p) from inc)
  · intro p h
    have num : (2000:ℚ)*E≤3*((p:ℚ)+1) := by exact_mod_cast large p h
    nlinarith only [num]

/-- Multiplicity at least two permits the stronger cutoff 334 times the
total multiplicity, uniformly in the number of distinct core primes. -/
theorem squareful_mixed_level {c E : ℕ} (count : ∑p∈c.primeFactors,c.factorization p=E) (positive : 0<E)
    (sq : ∀p∈c.primeFactors,2≤c.factorization p) (large : ∀p∈c.primeFactors,334*E≤p) :
    997*(∏p∈c.primeFactors,(p^(c.factorization p)+1))≤1000*(∏p∈c.primeFactors,(p-1)^(c.factorization p)) := by
  apply product_level count positive (z:=1/1000) (by norm_num) (fun p h=>(Nat.prime_of_mem_primeFactors h).two_le)
  · intro p h
    have sum := Finset.single_le_sum (f:=c.factorization) (fun _ _=>Nat.zero_le _) h
    rw [count] at sum
    have ge := sq p h
    have big : (500:ℚ)≤p := by exact_mod_cast (show 500≤p by have := large p h; omega)
    have base : (p:ℚ)^2+1≤((p:ℚ)+1/1000)^2 := by nlinarith only [big]
    let d := c.factorization p-2
    have repr : c.factorization p=2+d := by dsimp [d]; omega
    have rest : (1:ℚ)≤(p:ℚ)^d := one_le_pow₀ (by linarith)
    have step := mul_le_mul base (pow_le_pow_left₀ (by positivity) (show (p:ℚ)≤p+1/1000 by linarith) d)
      (show 0≤(p:ℚ)^d by positivity) (sq_nonneg _)
    rw [repr,pow_add,pow_add]
    nlinarith only [step,rest]
  · intro p h
    have num : (334:ℚ)*E≤p := by exact_mod_cast large p h
    nlinarith only [num,Nat.cast_nonneg (α:=ℚ) E]

/-- The short indices are impossible once the core is nontrivial and all
its primes exceed thirteen. The compulsory shifts use more twos than are
available from the right side. -/
private theorem mixed_short {m c U : ℕ} (hc : 0<c) (high : ∀p∈c.primeFactors,15<p)
    (ev : 2∣U) (small : m=1 ∨ m=3) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : False := by
  classical
  have prime q (h : q∈S) : q.Prime ∧ q≠2 := ⟨(ord q h).1,(ord q h).2.1⟩
  have ker (q : ℕ) (qp : q.Prime) (d : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,d,hc.ne'⟩
  obtain ⟨step,seed,_,_,_,_,_,_⟩ := Generic.facts prime ker flat
  have off (q : ℕ) (sm : q≤15) : q∉c.primeFactors := fun h=>sm.not_gt (high q h)
  have odd : Nat.Coprime 2 (c*(∏q∈S,q)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun d=>off 2 (by decide) (ker 2 Nat.prime_two d))).mul_right
      (Nat.Coprime.prod_right fun q h=>(Nat.coprime_primes Nat.prime_two (prime q h).1).mpr (prime q h).2.symm)
  have h5 := seed 5 (by decide) (by decide) (off 5 (by decide)) (by rcases small with rfl|rfl <;> decide)
  have h3 := step 3 (by decide) (by decide) (off 3 (by decide)) 5 h5 (by decide)
  rcases small with rfl | rfl
  · let T : Finset ℕ := {3,5}
    have sub : T⊆S := by intro q h; simp only [T,Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
    have div : 8∣∏q∈S,(q+1) := (by decide : 8∣∏q∈T,(q+1)).trans (Finset.prod_dvd_prod_of_subset T S (fun q : ℕ=>q+1) sub)
    have dv := Nat.mul_dvd_mul (ev.mul_left (4^1+1)) div
    rw [flat,Nat.mul_assoc] at dv
    exact (by decide : ¬16∣2^(2*1+1)) ((odd.pow_left 4).dvd_of_dvd_mul_right dv)
  · have h13 := seed 13 (by decide) (by decide) (off 13 (by decide)) (by decide)
    have h7 := step 7 (by decide) (by decide) (off 7 (by decide)) 13 h13 (by decide)
    let T : Finset ℕ := {3,5,7,13}
    have sub : T⊆S := by intro q h; simp only [T,Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> assumption
    have div : 128∣∏q∈S,(q+1) := (by decide : 128∣∏q∈T,(q+1)).trans (Finset.prod_dvd_prod_of_subset T S (fun q : ℕ=>q+1) sub)
    have dv := Nat.mul_dvd_mul (ev.mul_left (4^3+1)) div
    rw [flat,Nat.mul_assoc] at dv
    exact (by decide : ¬256∣2^(2*3+1)) ((odd.pow_left 8).dvd_of_dvd_mul_right dv)

private theorem exclude_of_level {c m l : ℕ} (core : 1<c) (idx : m=2*l+1)
    (high : ∀p∈c.primeFactors,15<p)
    (level : 997*(∏p∈c.primeFactors,(p^(c.factorization p)+1))≤1000*(∏p∈c.primeFactors,(p-1)^(c.factorization p)))
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*(∏p∈c.primeFactors,(p^(c.factorization p)+1))*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : False := by
  have hc : 0<c := by omega
  have cu : c≤∏p∈c.primeFactors,(p^(c.factorization p)+1) := calc
    c = ∏p∈c.primeFactors,p^(c.factorization p) := (Nat.prod_factorization_pow_eq_self hc.ne').symm
    _ ≤ _ := Finset.prod_le_prod' (fun _ _=>Nat.le_succ _)
  have cop : c.Coprime 15 := by
    by_contra no
    obtain ⟨p,rp,dc,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact (Nat.le_of_dvd (by decide : 0<15) df).not_gt (high p (Nat.mem_primeFactors.mpr ⟨rp,dc,hc.ne'⟩))
  have mp := Nat.minFac_prime core.ne'
  have mm : c.minFac∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨mp,Nat.minFac_dvd _,hc.ne'⟩
  have op := mp.odd_of_ne_two (by have := high _ mm; omega)
  have even : 2∣c.minFac^(c.factorization c.minFac)+1 := by have := Nat.odd_iff.mp (op.pow (n:=c.factorization c.minFac)); omega
  exact mixed_short hc high (even.trans (dvd_prod_of_mem (fun p => p^(c.factorization p)+1) mm))
    (small_index idx hc cu cop level ord flat) ord flat

/-- No balance in the two-mod-four binary residue class has a squareful core whose
each prime is at least 334 times the total prime multiplicity. -/
theorem separated_squareful_impossible {c m l E : ℕ} (core : 1<c) (idx : m=2*l+1)
    (count : ∑p∈c.primeFactors,c.factorization p=E)
    (squareful : ∀p∈c.primeFactors,2≤c.factorization p) (large : ∀p∈c.primeFactors,334*E≤p)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*(∏p∈c.primeFactors,(p^(c.factorization p)+1))*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : False := by
  have mm : c.minFac∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime core.ne',Nat.minFac_dvd _,by omega⟩
  have sm := Finset.single_le_sum (f:=c.factorization) (fun _ _=>Nat.zero_le _) mm
  rw [count] at sm
  have ep : 0<E := by have := squareful _ mm; omega
  exact exclude_of_level core idx (fun p h=>by have := large p h; omega)
    (squareful_mixed_level count ep squareful large) ord flat

/-- Without a multiplicity restriction the bound uses 2000 E ≤ 3(p+1). -/
theorem separated_impossible {c m l E : ℕ} (core : 1<c) (idx : m=2*l+1)
    (count : ∑p∈c.primeFactors,c.factorization p=E) (large : ∀p∈c.primeFactors,2000*E≤3*(p+1))
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*(∏p∈c.primeFactors,(p^(c.factorization p)+1))*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : False := by
  have mp := Nat.minFac_prime core.ne'
  have mm : c.minFac∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨mp,Nat.minFac_dvd _,by omega⟩
  have sm := Finset.single_le_sum (f:=c.factorization) (fun _ _=>Nat.zero_le _) mm
  rw [count] at sm
  have ep : 0<E := (mp.factorization_pos_of_dvd (by omega : c≠0) (Nat.minFac_dvd _)).trans_le sm
  exact exclude_of_level core idx (fun p h=>by have := large p h; omega)
    (mixed_level count ep large) ord flat

end OMA.CoreGapArithmetic

/- Telescoping bounds for individual core losses and their joint product. -/
namespace OMA.CoreTailSplit
open Finset

private theorem rank_factor_pow {r k : ℕ} (hr : 2≤r) (hk : 2*k≤r) (i : ℕ) :
    (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))^k ≤ ((i:ℚ)+1+1)/((i:ℚ)+1) := by
  let j : ℚ := (i:ℚ)+1
  let x : ℚ := (r*(i+1):ℕ)
  have j1 : 1≤j := by dsimp [j]; linarith [Nat.cast_nonneg (α:=ℚ) i]
  have j0 : 0<j := by linarith
  have r2 : (2:ℚ)≤r := by exact_mod_cast hr
  have kr : (2:ℚ)*k≤r := by exact_mod_cast hk
  have eq : x=r*j := by simp [x,j]
  have x2 : 2≤x := by rw [eq]; nlinarith [mul_nonneg (sub_nonneg.mpr r2) j0.le]
  have x0 : 0<x := by linarith
  have kl : (k:ℚ)*(j+1)≤x := calc
    _ ≤ k*(2*j) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by rw [eq]; nlinarith [mul_nonneg (sub_nonneg.mpr kr) j0.le]
  have recip : 1/x≤1 := (div_le_iff₀ x0).mpr (by linarith)
  have bern := one_add_mul_le_pow (by linarith : -(2:ℚ)≤-(1/x)) k
  have step : j/(j+1)≤ ((x-1)/x)^k := calc
    _ ≤ 1+(k:ℚ)*(-(1/x)) := by
      rw [div_le_iff₀ (by linarith : (0:ℚ)<j+1)]
      field_simp
      nlinarith
    _ ≤ _ := by
      have dd : 1+ -(1/x)=(x-1)/x := by field_simp; ring
      rwa [dd] at bern
  change (x/(x-1))^k≤(j+1)/j
  calc
    _ = 1/(((x-1)/x)^k) := by rw [one_div,←inv_pow,inv_div]
    _ ≤ 1/(j/(j+1)) := one_div_le_one_div_of_le (div_pos j0 (by linarith)) step
    _ = _ := by simp

/-- Raising the loss for an exponent e to any power k ≤ r/2 costs at most e+1.
The bound applies uniformly in both the size and multiplicity of a core prime. -/
theorem ranked_power_bound {r k : ℕ} (hr : 2≤r) (hk : 2*k≤r) (e : ℕ) :
    (∏i∈range e,(((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))^k≤(e:ℚ)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ,mul_pow]
    have pos : 1<((r*(e+1):ℕ):ℚ) := by
      exact_mod_cast (show 1<r*(e+1) from hr.trans (by simpa using Nat.mul_le_mul_left r (show 1≤e+1 by omega)))
    calc
      _ ≤ ((e:ℚ)+1)*(((e:ℚ)+1+1)/((e:ℚ)+1)) :=
        mul_le_mul ih (rank_factor_pow hr hk e) (pow_nonneg (div_nonneg (by positivity) (by linarith)) _) (by positivity)
      _ = _ := by push_cast; field_simp

/-- A lower bound on every core prime converts the entire ranked multiplier
into a bound from the prime exponents alone. -/
theorem ranked_product_power_bound {c k : ℕ} (hk : ∀r∈c.primeFactors,2*k≤r) :
    (∏r∈c.primeFactors,∏i∈range (c.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))^k ≤
      ∏r∈c.primeFactors,(((c.factorization r:ℕ):ℚ)+1) := by
  rw [←Finset.prod_pow]
  apply prod_le_prod
  · intro r hr
    apply pow_nonneg
    apply prod_nonneg
    intro i _
    have two := (Nat.prime_of_mem_primeFactors hr).two_le
    have big : 2≤r*(i+1) := two.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
    have bg : (1:ℚ)<(r*(i+1):ℕ) := by exact_mod_cast (show 1<r*(i+1) by omega)
    exact div_nonneg (by positivity) (by linarith)
  exact fun r hr=>ranked_power_bound (Nat.prime_of_mem_primeFactors hr).two_le (hk r hr) _

end OMA.CoreTailSplit

/- A uniform bound for the unitary divisor sum of a squareful core with large prime factors. -/
namespace OMA.SquarefulUnitaryRatio
open Finset

/-- The product of (1+1/p^e) over distinct integers exceeding b is at most
(b+1)/b when each exponent is at least two. This integral form also covers b=0. -/
theorem product_bound (P : Finset ℕ) (e : ℕ → ℕ) (b : ℕ)
    (large : ∀p∈P,b<p) (squareful : ∀p∈P,2≤e p) :
    b*(∏p∈P,(1+p^(e p))) ≤ (b+1)*(∏p∈P,p^(e p)) := by
  induction P using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert a P least ih =>
    have floor := large a (Finset.mem_insert_self a P)
    have ap : 0<a := by omega
    have ae := squareful a (Finset.mem_insert_self a P)
    have far := ih a least (fun p h=>squareful p (Finset.mem_insert_of_mem h))
    have powge : a^2≤a^(e a) := Nat.pow_le_pow_right ap ae
    have margin : b*(a+1)<a^2 := by
      nlinarith only [Nat.mul_le_mul_right (a+1) (show b+1≤a by omega)]
    have improve : b*(a+1)+1≤(b+1)*a := by nlinarith only [floor]
    have first : b*(1+a^(e a))*(a+1) ≤ (b+1)*a*a^(e a) := by
      nlinarith only [Nat.mul_le_mul_right (a^(e a)) improve,margin,powge]
    have fresh : a∉P := fun h=>(Nat.lt_irrefl a) (least a h)
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
    apply Nat.le_of_mul_le_mul_left _ ap
    calc a*(b*((1+a^(e a))*(∏p∈P,(1+p^(e p))))) = b*(1+a^(e a))*(a*(∏p∈P,(1+p^(e p)))) := by ring
         _ ≤ b*(1+a^(e a))*((a+1)*(∏p∈P,p^(e p))) := Nat.mul_le_mul_left _ far
         _ = (b*(1+a^(e a))*(a+1))*(∏p∈P,p^(e p)) := by ring
         _ ≤ ((b+1)*a*a^(e a))*(∏p∈P,p^(e p)) := Nat.mul_le_mul_right _ first
         _ = a*((b+1)*(a^(e a)*(∏p∈P,p^(e p)))) := by ring

/-- A squareful core whose prime divisors are all at least 1001 has
unitary divisor sum at most 1001/1000 times the core. -/
theorem bound {c : ℕ} (hc : 0<c)
    (squareful : ∀p∈c.primeFactors,2≤c.factorization p)
    (large : ∀p∈c.primeFactors,1001≤p) :
    1000*(∏p∈c.primeFactors,(1+p^c.factorization p)) ≤ 1001*c := by
  have h := product_bound c.primeFactors (fun p=>c.factorization p) 1000 large squareful
  have prod : (∏p∈c.primeFactors,p^c.factorization p)=c := Nat.prod_factorization_pow_eq_self hc.ne'
  exact h.trans_eq (congrArg (1001*·) prod)

end OMA.SquarefulUnitaryRatio

namespace OMA.CoreGapArithmetic
open Finset

/-- The total number of divisors of the core controls the product of the
ranked branch costs. The exponent m must consequently be 1 or 3. -/
theorem ranked_small_index {m l c U s : ℕ} (idx : m=2*l+1) (hc : 0<c) (cu : c≤U)
    (cop : c.Coprime 15) (sp : 0<s) (large : ∀p∈c.primeFactors,700*s≤p)
    (tau : (∏p∈c.primeFactors,(c.factorization p+1))≤2^s) (ratio : 1000*U≤1001*c)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) : m=1 ∨ m=3 := by
  classical
  obtain ⟨P,ps,red⟩ := OMA.GeneralComponent.strip idx cop ord flat
  have op q (h : q∈P) := ord q (ps h)
  obtain ⟨Q,qs,cl,un,si,cap⟩ := OMA.CoreTailSplit.split_ranked (C:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*U) hc op red
  let A := ∏q∈P,(1+1/(q:ℚ))
  let B := ∏q∈Q,(1+1/(q:ℚ))
  have mass := abundance_identity idx (fun q h=>(op q h).1) red
  change A*(4*(U:ℚ))*((4^m:ℕ)+1)=5*(c:ℚ)*(4^m:ℕ) at mass
  have monot : B≤A := by
    apply Finset.prod_le_prod_of_subset_of_one_le qs
    · intro q hs; positivity
    · intro q h _; exact le_add_of_nonneg_right (by positivity)
  have up : 0<(U:ℚ) := by exact_mod_cast hc.trans_le cu
  have comp : (c:ℚ)≤U := by exact_mod_cast cu
  have cu4 := mul_le_mul_of_nonneg_right comp (show (0:ℚ)≤(4^m:ℕ) by positivity)
  have high : A≤5/4 := by
    by_contra! fail
    have bad := mul_lt_mul_of_pos_right fail (show (0:ℚ)<4*U*((4^m:ℕ)+1) by positivity)
    nlinarith only [bad,mass,cu4,up]
  have small := OMA.QuarterGap.below (fun q h=>⟨(op q (qs h)).1,(op q (qs h)).2.1⟩) cl un si (monot.trans high)
  change B<249/200 at small
  let D : ℚ := ∏r∈c.primeFactors,∏i∈range (c.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
  have cost : D^(350*s)≤∏r∈c.primeFactors,(((c.factorization r:ℕ):ℚ)+1) :=
    OMA.CoreTailSplit.ranked_product_power_bound (fun r h=>by have := large r h; omega)
  have tau' : (∏r∈c.primeFactors,(((c.factorization r:ℕ):ℚ)+1))≤(2:ℚ)^s := by exact_mod_cast tau
  have two : (2:ℚ)≤(501/500:ℚ)^350 := by decide +kernel
  have exp : (2:ℚ)^s≤(501/500:ℚ)^(350*s) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) two s
  have bound : D≤501/500 := le_of_pow_le_pow_left₀ (by positivity : 350*s≠0) (by norm_num) (cost.trans (tau'.trans exp))
  change A≤B*D at cap
  have bpos : 0≤B := by dsimp [B]; positivity
  have aq := cap.trans (mul_le_mul_of_nonneg_left bound bpos)
  have smallA : A < (249/200:ℚ)*(501/500) := aq.trans_lt (mul_lt_mul_of_pos_right small (by norm_num))
  have scalar := mul_lt_mul_of_pos_right smallA (show (0:ℚ)<4*U*((4^m:ℕ)+1) by positivity)
  have rc : (1000:ℚ)*U ≤ 1001*c := by exact_mod_cast ratio
  have replace := mul_le_mul_of_nonneg_right rc (show (0:ℚ)≤((4^m:ℕ):ℚ)+1 by positivity)
  have cp : (0:ℚ)<c := by exact_mod_cast hc
  have low : (4:ℕ)^m<1024 := by
    by_contra! far
    have scale := mul_le_mul_of_nonneg_left (show (1024:ℚ)≤((4^m:ℕ):ℚ) by exact_mod_cast far) cp.le
    nlinarith only [scalar,mass,replace,scale,cp]
  by_contra! no
  have big := Nat.pow_le_pow_right (by decide : 0<4) (show 5 ≤ m by omega)
  norm_num at big
  omega

/-- For a repeated core prime p with exponent e the lower bound on p needed
to forbid a balance grows only logarithmically in e. -/
theorem logarithmic_prime_power_impossible {p e m l s : ℕ} (pp : p.Prime)
    (ep : 2≤e) (sp : 0<s) (far : 700*s≤p) (divisors : e+1≤2^s) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) : False := by
  have s2 : 2 ≤ s := by
    by_contra! h
    rw [show s=1 by omega,pow_one] at divisors
    omega
  have high : 1001≤p := by omega
  have en : e≠0 := by omega
  have ps := Nat.primeFactors_prime_pow en pp
  have cop : (p^e).Coprime 15 := by
    apply Nat.Coprime.pow_left
    exact (pp.coprime_iff_not_dvd).mpr (fun d=>by have := Nat.le_of_dvd (by decide : 0<15) d; omega)
  have pe : p≤p^e := Nat.le_self_pow en p
  obtain small := ranked_small_index (c:=p^e) (U:=p^e+1) idx (pow_pos pp.pos _) (by omega) cop sp
    (by simpa only [ps,mem_singleton,forall_eq] using far)
    (by simpa only [ps,prod_singleton,Nat.factorization_pow_self pp] using divisors)
    (by omega) (fun q h=>⟨(ord q h).1,(ord q h).2.1,fun d=>(ord q h).2.2
      ((Nat.prime_dvd_prime_iff_eq (ord q h).1 pp).mp ((ord q h).1.dvd_of_dvd_pow d))⟩) flat
  exact short_impossible pp (by omega) small ord flat

end OMA.CoreGapArithmetic

namespace OMA.CoreGapArithmetic
open Finset

/-- A nontrivial squareful core with at most 2^s divisors cannot balance if
each prime divisor is at least 700s. -/
theorem ranked_squareful_impossible {c m l s : ℕ} (core : 1<c) (idx : m=2*l+1)
    (squareful : ∀p∈c.primeFactors,2≤c.factorization p)
    (sp : 0<s) (large : ∀p∈c.primeFactors,700*s≤p)
    (tau : (∏p∈c.primeFactors,(c.factorization p+1))≤2^s)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=
      2^(2*m+1)*c*(∏q∈S,q)) : False := by
  have hc : 0<c := by omega
  have high (p : ℕ) (h : p∈c.primeFactors) : 15<p := by have := large p h; omega
  have cop : c.Coprime 15 := by
    by_contra no
    obtain ⟨p,rp,dc,df⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact (Nat.le_of_dvd (by decide : 0<15) df).not_gt (high p (Nat.mem_primeFactors.mpr ⟨rp,dc,hc.ne'⟩))
  have rp := Nat.minFac_prime core.ne'
  have mm : c.minFac∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,Nat.minFac_dvd _,hc.ne'⟩
  have op := rp.odd_of_ne_two (by have := high _ mm; omega)
  have ev : 2∣1+c.minFac^(c.factorization c.minFac) := by
    have := Nat.odd_iff.mp (op.pow (n:=c.factorization c.minFac)); omega
  have first := Finset.single_le_prod' (f:=fun p=>c.factorization p+1)
    (fun p (_ : p∈c.primeFactors)=>show 1≤c.factorization p+1 by omega) mm
  have s2 : 2 ≤ s := by
    by_contra! h
    have pos := squareful _ mm
    rw [show s=1 by omega,pow_one] at tau
    omega
  have ratio := OMA.SquarefulUnitaryRatio.bound hc squareful (fun p h=>by have := large p h; omega)
  have short := ranked_small_index idx hc (OMA.GeneralDirectCap.unitary_ge hc) cop sp large tau ratio ord flat
  exact mixed_short hc high (ev.trans (dvd_prod_of_mem (fun p=>1+p^c.factorization p) mm)) short ord flat

end OMA.CoreGapArithmetic

/- Proper prime divisors of shifts propagate through the ordinary part. The
five supplied by the binary factor already supplies three, so any independent
path to five or to three gives a double demand. -/
namespace OMA.QuinticZero
open Finset OMA.LayerBudget

private theorem path_end {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (r : ℕ) (xs : List ℕ) (ent : r∣p^5+1)
    (ok : ∀q∈r::xs,q.Prime ∧ q≠2 ∧ q≠p)
    (edge : (r::xs).IsChain (fun q w : ℕ => w∣q+1))
    (bad : let y := (r::xs).getLastD 0; 5∣y+1 ∨ (y≠5 ∧ 3∣y+1)) : False := by
  have ker (q : ℕ) (qr : q.Prime) (d : q∣p^e) : q∈({p}:Finset ℕ) := mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq qr pp).mp (qr.dvd_of_dvd_pow d))
  obtain ⟨step,seed,unique,noshift,_,_,fixed,_⟩ := Generic.facts pr ker flat
  have fseed : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have off5 : 5∉({p}:Finset ℕ) := by simp; omega
  have off3 : 3∉({p}:Finset ℕ) := by simp; omega
  have f := seed 5 (by decide) (by decide) off5 fseed
  have start := fixed r (ok r (by simp)).1 (ok r (by simp)).2.1 (by simpa using (ok r (by simp)).2.2) (ent.trans divU)
  clear ent fixed
  induction xs generalizing r with
  | nil =>
    change 5∣r+1 ∨ (r≠5 ∧ 3∣r+1) at bad
    rcases bad with d|⟨ne,d⟩
    · exact noshift 5 (by decide) (by decide) off5 fseed r start d
    · exact ne (unique 3 (by decide) (by decide) off3 r start 5 f d (by decide))
  | cons s xs ih =>
    obtain ⟨d,edges⟩ := List.isChain_cons_cons.mp edge
    have tail (q) (h : q∈s::xs) := ok q (List.mem_cons_of_mem _ h)
    obtain ⟨sp,ne,other⟩ := tail s (by simp)
    have ss := step s sp ne (by simpa using other) r start d
    exact ih s tail edges (by simpa using bad) ss

/- Lucas certificates for the larger ordinary primes use the list criterion from
the registered Erdős 1052 primality certificates in the five-adic branch. -/
private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]


private theorem fold_member {α : Type*} {P : α → Prop} (L : List α)
    (h : L.foldr (fun x rest => P x ∧ rest) True) : ∀x∈L,P x := by
  induction L with
  | nil => simp
  | cons a s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact h.1
    · exact ih h.2 x hs

/-- A single Lucas certificate checks the remaining modular powers at every
prime factor after the corresponding smaller primality proofs are supplied. -/
private theorem lucas_factors {n : ℕ} (g : ℕ) (f : List (ℕ×ℕ))
    (pr : f.foldr (fun x rest=>x.1.Prime ∧ rest) True)
    (prod : n-1=(f.map fun x=>x.1^x.2).prod := by decide +kernel)
    (unit : (g:ZMod n)^(n-1)=1 := by reduce_mod_char)
    (test : f.foldr (fun x rest=>((g:ZMod n)^((n-1)/x.1)≠1) ∧ rest) True := by
      repeat' first | apply And.intro | exact True.intro | (reduce_mod_char; decide +kernel)) : n.Prime :=
  prime_of_lucas_list n g f prod unit fun x hx=>⟨fold_member f pr x hx,fold_member f test x hx⟩

private theorem pq2 : Nat.Prime 2 := by norm_num1
private theorem pq3 : Nat.Prime 3 := by norm_num1
private theorem pq5 : Nat.Prime 5 := by norm_num1
private theorem pq7 : Nat.Prime 7 := by norm_num1
private theorem pq11 : Nat.Prime 11 := by norm_num1
private theorem pq17 : Nat.Prime 17 := by norm_num1
private theorem pq19 : Nat.Prime 19 := by norm_num1
private theorem pq23 : Nat.Prime 23 := by norm_num1
private theorem pq29 : Nat.Prime 29 := by norm_num1
private theorem pq31 : Nat.Prime 31 := by norm_num1
private theorem pq37 : Nat.Prime 37 := by norm_num1
private theorem pq41 : Nat.Prime 41 := by norm_num1
private theorem pq47 : Nat.Prime 47 := by norm_num1
private theorem pq53 : Nat.Prime 53 := by norm_num1
private theorem pq59 : Nat.Prime 59 := by norm_num1
private theorem pq67 : Nat.Prime 67 := by norm_num1
private theorem pq71 : Nat.Prime 71 := by norm_num1
private theorem pq73 : Nat.Prime 73 := by norm_num1
private theorem pq79 : Nat.Prime 79 := by norm_num1
private theorem pq83 : Nat.Prime 83 := by norm_num1
private theorem pq89 : Nat.Prime 89 := by norm_num1
private theorem pq101 : Nat.Prime 101 := by norm_num1
private theorem pq107 : Nat.Prime 107 := by norm_num1
private theorem pq113 : Nat.Prime 113 := by norm_num1
private theorem pq131 : Nat.Prime 131 := by norm_num1
private theorem pq137 : Nat.Prime 137 := by norm_num1
private theorem pq151 : Nat.Prime 151 := by norm_num1
private theorem pq157 : Nat.Prime 157 := by norm_num1
private theorem pq163 : Nat.Prime 163 := by norm_num1
private theorem pq199 : Nat.Prime 199 := by norm_num1
private theorem pq223 : Nat.Prime 223 := by norm_num1
private theorem pq227 : Nat.Prime 227 := by norm_num1
private theorem pq229 : Nat.Prime 229 := by norm_num1
private theorem pq281 : Nat.Prime 281 := by norm_num1
private theorem pq293 : Nat.Prime 293 := by norm_num1
private theorem pq331 : Nat.Prime 331 := by norm_num1
private theorem pq487 : Nat.Prime 487 := by norm_num1
private theorem pq503 : Nat.Prime 503 := by norm_num1
private theorem pq521 : Nat.Prime 521 := by norm_num1
private theorem pq547 : Nat.Prime 547 := by norm_num1
private theorem pq587 : Nat.Prime 587 := by norm_num1
private theorem pq607 : Nat.Prime 607 := by norm_num1
private theorem pq617 : Nat.Prime 617 := by norm_num1
private theorem pq619 : Nat.Prime 619 := by norm_num1
private theorem pq641 : Nat.Prime 641 := by norm_num1
private theorem pq661 : Nat.Prime 661 := by norm_num1
private theorem pq811 : Nat.Prime 811 := by norm_num1
private theorem pq937 : Nat.Prime 937 := by norm_num1
private theorem pq983 : Nat.Prime 983 := by norm_num1
private theorem pq1009 : Nat.Prime 1009 := by norm_num1
private theorem pq1021 : Nat.Prime 1021 := by norm_num1
private theorem pq1069 : Nat.Prime 1069 := by norm_num1
private theorem pq1171 : Nat.Prime 1171 := by norm_num1
private theorem pq1237 : Nat.Prime 1237 := by norm_num1
private theorem pq1483 : Nat.Prime 1483 := by norm_num1
private theorem pq1567 : Nat.Prime 1567 := by norm_num1
private theorem pq3931 : Nat.Prime 3931 := by norm_num1
private theorem pq4973 : Nat.Prime 4973 := by norm_num1
private theorem pq6803 : Nat.Prime 6803 := by norm_num1
private theorem pq8501 : Nat.Prime 8501 := by norm_num1
private theorem pq27211 : Nat.Prime 27211 := by norm_num1
private theorem pq32999 : Nat.Prime 32999 := by norm_num1
private theorem pq81667 : Nat.Prime 81667 := by norm_num1
private theorem pq281791 : Nat.Prime 281791 := lucas_factors 12 [(2,1),(3,2),(5,1),(31,1),(101,1)] ⟨pq2,pq3,pq5,pq31,pq101,trivial⟩
private theorem pq989971 : Nat.Prime 989971 := lucas_factors 2 [(2,1),(3,1),(5,1),(32999,1)] ⟨pq2,pq3,pq5,pq32999,trivial⟩
private theorem pq2239331 : Nat.Prime 2239331 := lucas_factors 2 [(2,1),(5,1),(151,1),(1483,1)] ⟨pq2,pq5,pq151,pq1483,trivial⟩
private theorem pq2461933381 : Nat.Prime 2461933381 := lucas_factors 2 [(2,2),(3,1),(5,1),(37,1),(223,1),(4973,1)] ⟨pq2,pq3,pq5,pq37,pq223,pq4973,trivial⟩
private theorem pq28066934971 : Nat.Prime 28066934971 := lucas_factors 2 [(2,1),(3,5),(5,1),(37,1),(487,1),(641,1)] ⟨pq2,pq3,pq5,pq37,pq487,pq641,trivial⟩
private theorem pq56133869941 : Nat.Prime 56133869941 := lucas_factors 11 [(2,2),(3,5),(5,1),(37,1),(487,1),(641,1)] ⟨pq2,pq3,pq5,pq37,pq487,pq641,trivial⟩
private theorem pq467137615771 : Nat.Prime 467137615771 := lucas_factors 2 [(2,1),(3,2),(5,1),(7,2),(107,1),(989971,1)] ⟨pq2,pq3,pq5,pq7,pq107,pq989971,trivial⟩
private theorem pq6025580931781 : Nat.Prime 6025580931781 := lucas_factors 6 [(2,2),(3,3),(5,1),(29,1),(41,1),(53,1),(113,1),(1567,1)] ⟨pq2,pq3,pq5,pq29,pq41,pq53,pq113,pq1567,trivial⟩

private theorem compact_path {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (p7 : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (r : ℕ) (xs : List ℕ)
    (hp : (r::xs).foldr (fun q rest => q.Prime ∧ rest) True)
    (ok : r∣p^5+1 ∧ (∀q∈r::xs, q≠2 ∧ q≠p) ∧
      (r::xs).IsChain (fun q y=>y∣q+1) ∧
      (let y := (r::xs).getLastD 0; 5∣y+1 ∨ (y≠5 ∧ 3∣y+1)) := by decide +kernel) : False := by
  exact path_end pp p7 om pr divU flat r xs ok.1 (fun q h=>⟨fold_member _ hp q h,ok.2.1 q h⟩) ok.2.2.1 ok.2.2.2

private theorem graph0 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([7, 13, 31, 37, 43, 61, 67, 73, 97, 103] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 19 [] ⟨pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 3931 [983] ⟨pq3931,pq983,trivial⟩
  · exact row 1171 [293] ⟨pq1171,pq293,trivial⟩
private theorem graph1 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([127, 151, 157, 163, 181, 193, 211, 223, 241] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 79 [] ⟨pq79,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 331 [83] ⟨pq331,pq83,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 2461933381 [81667, 17] ⟨pq2461933381,pq81667,pq17,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph2 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([271, 277, 283, 307, 313, 331, 337, 367, 373] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 157 [79] ⟨pq157,pq79,trivial⟩
  · exact row 83 [] ⟨pq83,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 23 [] ⟨pq23,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph3 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([397, 421, 433, 457, 463, 487] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 199 [] ⟨pq199,trivial⟩
  · exact row 71 [] ⟨pq71,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 29 [] ⟨pq29,trivial⟩
  · exact row 56133869941 [28066934971, 131] ⟨pq56133869941,pq28066934971,pq131,trivial⟩
private theorem graph4 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([523, 541, 547, 571, 577, 601, 607, 613] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph5 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([631, 643, 661, 673, 691, 727, 733] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 79 [] ⟨pq79,trivial⟩
  · exact row 23 [] ⟨pq23,trivial⟩
  · exact row 331 [83] ⟨pq331,pq83,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 151 [19] ⟨pq151,pq19,trivial⟩
  · exact row 71 [] ⟨pq71,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph6 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([751, 757, 787, 811, 823, 853] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 47 [] ⟨pq47,trivial⟩
  · exact row 281 [] ⟨pq281,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 281791 [17] ⟨pq281791,pq17,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph7 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([877, 883, 907, 937, 967, 991, 997] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 227 [] ⟨pq227,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 8501 [] ⟨pq8501,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph8 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 73 [37, 19] ⟨pq73,pq37,pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 547 [137] ⟨pq547,pq137,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 281 [] ⟨pq281,trivial⟩
private theorem graph9 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1153, 1171, 1201, 1213, 1231, 1237] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 71 [] ⟨pq71,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 607 [19] ⟨pq607,pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 619 [] ⟨pq619,trivial⟩
private theorem graph10 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1291, 1297, 1303, 1321, 1327] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 163 [41] ⟨pq163,pq41,trivial⟩
  · exact row 661 [331, 83] ⟨pq661,pq331,pq83,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph11 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1381, 1423, 1447, 1453, 1471, 1483] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 89 [] ⟨pq89,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 1021 [73, 37, 19] ⟨pq1021,pq73,pq37,pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 53 [] ⟨pq53,trivial⟩
private theorem graph12 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1531, 1543, 1567, 1597, 1621] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 2239331 [] ⟨pq2239331,trivial⟩
  · exact row 6025580931781 [151, 19] ⟨pq6025580931781,pq151,pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 811 [29] ⟨pq811,pq29,trivial⟩
private theorem graph13 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1627, 1657, 1663, 1693, 1723, 1741, 1747] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 67 [17] ⟨pq67,pq17,trivial⟩
  · exact row 19 [] ⟨pq19,trivial⟩
private theorem graph14 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 27211 [6803] ⟨pq27211,pq6803,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 229 [] ⟨pq229,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 937 [67, 17] ⟨pq937,pq67,pq17,trivial⟩
private theorem graph15 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([1933, 1951, 1987, 1993] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 467137615771 [59] ⟨pq467137615771,pq59,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph16 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([2011, 2017, 2053, 2083, 2113] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact row 503 [] ⟨pq503,trivial⟩
  · exact row 1009 [] ⟨pq1009,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 521 [] ⟨pq521,trivial⟩
  · exact row 151 [19] ⟨pq151,pq19,trivial⟩
private theorem graph17 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([2131, 2137, 2143, 2161, 2203, 2221] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 1069 [] ⟨pq1069,trivial⟩
  · exact row 67 [17] ⟨pq67,pq17,trivial⟩
  · exact row 23 [] ⟨pq23,trivial⟩
  · exact row 19 [] ⟨pq19,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph18 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 163 [41] ⟨pq163,pq41,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 37 [19] ⟨pq37,pq19,trivial⟩
  · exact row 17 [] ⟨pq17,trivial⟩
  · exact row 41 [] ⟨pq41,trivial⟩
  · exact row 587 [] ⟨pq587,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
private theorem graph19 {p m e U : ℕ} {S : Finset ℕ} (pp : p.Prime) (big : 7≤p) (om : Odd m)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q))
    (member : p∈([2377, 2383, 2437, 2467, 2473] : List ℕ)) : False := by
  have row := @compact_path p m e U S pp big om pr divU flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact row 29 [] ⟨pq29,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 11 [] ⟨pq11,trivial⟩
  · exact row 617 [] ⟨pq617,trivial⟩
  · exact row 1237 [619] ⟨pq1237,pq619,trivial⟩
set_option maxRecDepth 6000 in
private theorem cover0 : (List.range' 7 118).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([7, 13, 31, 37, 43, 61, 67, 73, 97, 103] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover1 : (List.range' 125 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([127, 151, 157, 163, 181, 193, 211, 223, 241] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover2 : (List.range' 250 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([271, 277, 283, 307, 313, 331, 337, 367, 373] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover3 : (List.range' 375 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([397, 421, 433, 457, 463, 487] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover4 : (List.range' 500 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([523, 541, 547, 571, 577, 601, 607, 613] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover5 : (List.range' 625 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([631, 643, 661, 673, 691, 727, 733] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover6 : (List.range' 750 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([751, 757, 787, 811, 823, 853] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover7 : (List.range' 875 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([877, 883, 907, 937, 967, 991, 997] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover8 : (List.range' 1000 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover9 : (List.range' 1125 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1153, 1171, 1201, 1213, 1231, 1237] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover10 : (List.range' 1250 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1291, 1297, 1303, 1321, 1327] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover11 : (List.range' 1375 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1381, 1423, 1447, 1453, 1471, 1483] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover12 : (List.range' 1500 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1531, 1543, 1567, 1597, 1621] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover13 : (List.range' 1625 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1627, 1657, 1663, 1693, 1723, 1741, 1747] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover14 : (List.range' 1750 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover15 : (List.range' 1875 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([1933, 1951, 1987, 1993] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover16 : (List.range' 2000 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([2011, 2017, 2053, 2083, 2113] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover17 : (List.range' 2125 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([2131, 2137, 2143, 2161, 2203, 2221] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover18 : (List.range' 2250 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371] : List ℕ)))=true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem cover19 : (List.range' 2375 125).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈([2377, 2383, 2437, 2467, 2473] : List ℕ)))=true := by decide +kernel
/-- Every fixed fifth-power source from seven to 2499 repeats a demand on
three or five, directly or along a path of at most four ordinary primes. -/
theorem source_multiple_impossible {m p e U : ℕ} (om : Odd m) (pp : p.Prime) (big : 7≤p) (cap : p<2500)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (divU : p^5+1∣U)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) : False := by
  have ker (q : ℕ) (pq : q.Prime) (d : q∣p^e) : q∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow d))
  obtain ⟨step,binary,uniq,sep,_,_,fixed,apart⟩ := Generic.facts pr ker flat
  have b5 : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have h5 := binary 5 (by decide) (by decide) (by simp;omega) b5
  have use (b k : ℕ) (L : List ℕ) (lo : b≤p) (hi : p<b+k)
      (cert : (List.range' b k).all (fun n=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any (fun d=>1<d && d<n && n%d==0) || decide (3∣n^5+1) || decide (5∣n^5+1) || decide (n∈L))=true) : p∈L := by
    have loc : p∈List.range' b k := List.mem_range'.mpr ⟨p-b,by omega,by simp;omega⟩
    have ev := List.all_eq_true.mp cert p loc
    simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ev
    rcases ev with ((⟨d,_,ok⟩|d)|d)|h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero ok.2) with h|h <;> omega
    · exact (apart 3 (by decide) (by decide) (by simp;omega) (d.trans divU) 5 h5 (by decide)).elim
    · have sq := Generic.S_sq pr ker flat (by decide : Nat.Prime 5) (by decide) (by simp;omega)
      exact (sq ((Nat.mul_dvd_mul b5 (d.trans divU)).mul_right _)).elim
    · exact h
  by_cases hi0 : p<125
  · exact graph0 pp big om pr divU flat (use 7 118 _ (by omega) (by omega) cover0)
  by_cases hi1 : p<250
  · exact graph1 pp big om pr divU flat (use 125 125 _ (by omega) (by omega) cover1)
  by_cases hi2 : p<375
  · exact graph2 pp big om pr divU flat (use 250 125 _ (by omega) (by omega) cover2)
  by_cases hi3 : p<500
  · exact graph3 pp big om pr divU flat (use 375 125 _ (by omega) (by omega) cover3)
  by_cases hi4 : p<625
  · exact graph4 pp big om pr divU flat (use 500 125 _ (by omega) (by omega) cover4)
  by_cases hi5 : p<750
  · exact graph5 pp big om pr divU flat (use 625 125 _ (by omega) (by omega) cover5)
  by_cases hi6 : p<875
  · exact graph6 pp big om pr divU flat (use 750 125 _ (by omega) (by omega) cover6)
  by_cases hi7 : p<1000
  · exact graph7 pp big om pr divU flat (use 875 125 _ (by omega) (by omega) cover7)
  by_cases hi8 : p<1125
  · exact graph8 pp big om pr divU flat (use 1000 125 _ (by omega) (by omega) cover8)
  by_cases hi9 : p<1250
  · exact graph9 pp big om pr divU flat (use 1125 125 _ (by omega) (by omega) cover9)
  by_cases hi10 : p<1375
  · exact graph10 pp big om pr divU flat (use 1250 125 _ (by omega) (by omega) cover10)
  by_cases hi11 : p<1500
  · exact graph11 pp big om pr divU flat (use 1375 125 _ (by omega) (by omega) cover11)
  by_cases hi12 : p<1625
  · exact graph12 pp big om pr divU flat (use 1500 125 _ (by omega) (by omega) cover12)
  by_cases hi13 : p<1750
  · exact graph13 pp big om pr divU flat (use 1625 125 _ (by omega) (by omega) cover13)
  by_cases hi14 : p<1875
  · exact graph14 pp big om pr divU flat (use 1750 125 _ (by omega) (by omega) cover14)
  by_cases hi15 : p<2000
  · exact graph15 pp big om pr divU flat (use 1875 125 _ (by omega) (by omega) cover15)
  by_cases hi16 : p<2125
  · exact graph16 pp big om pr divU flat (use 2000 125 _ (by omega) (by omega) cover16)
  by_cases hi17 : p<2250
  · exact graph17 pp big om pr divU flat (use 2125 125 _ (by omega) (by omega) cover17)
  by_cases hi18 : p<2375
  · exact graph18 pp big om pr divU flat (use 2250 125 _ (by omega) (by omega) cover18)
  exact graph19 pp big om pr divU flat (use 2375 125 _ (by omega) (by omega) cover19)
/-- The finite path contradictions apply to every odd multiple of exponent five. -/
theorem odd_multiple_impossible {m p t : ℕ} (om : Odd m) (pp : p.Prime) (big : 7≤p)
    (cap : p<2500) (ot : Odd t) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^(5*t)+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^(5*t)*(∏q∈S,q)) : False := by
  have divU : p^5+1∣p^(5*t)+1 := by simpa [pow_mul] using ot.nat_add_dvd_pow_add_pow (p^5) 1
  exact source_multiple_impossible om pp big cap pr divU flat

/-- No fixed fifth-power source from seven through 2499 balances in this class. -/
theorem small_impossible {m p : ℕ} (om : Odd m) (pp : p.Prime) (big : 7≤p) (cap : p<2500)
    {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : (4^m+1)*(p^5+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^5*(∏q∈S,q)) : False :=
  source_multiple_impossible om pp big cap pr dvd_rfl flat

/-- No prime fifth-power core balances when the binary exponent is two modulo four. -/
theorem impossible {p m l : ℕ} (pp : p.Prime) (np : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ordinary : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^5+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^5*(∏q∈S,q)) : False := by
  have om : Odd m := ⟨l,by omega⟩
  have pr (q) (hq : q∈S) : q.Prime ∧ q≠2 := ⟨(ordinary q hq).1,(ordinary q hq).2.1⟩
  by_cases low : p<7
  · have split : p=3 ∨ p=5 := by
      interval_cases p <;> norm_num at *
    rcases split with rfl|rfl
    · exact OMA.QuinticExamples.three om pr (fun h=>(ordinary 3 h).2.2 rfl) flat
    · exact OMA.ThreeQuintic.five pr flat
  by_cases cap : p<2500
  · exact small_impossible om pp (by omega) cap pr flat
  · exact OMA.CoreGapArithmetic.large_prime_impossible pp (by decide) (by omega) idx ordinary flat

end OMA.QuinticZero

namespace OMA.QuarticExact
open Finset

/-- Every direct starting prime is at most nineteen, so in particular none
survives the registered lower cutoff 1663. -/
theorem high_empty {p m l : ℕ} (pp : p.Prime) (p2 : p≠2) (idx : m=2*l+1)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^4+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^4*(∏q∈S,q)) :
    S.filter (fun q=>19<q ∧ 2*q-1∈S ∧ 2*q-1∣4^m+1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨qs,large,ts,dv⟩ := mem_filter.mp h
  have inside := direct_subset pp p2 idx ord flat (mem_filter.mpr ⟨qs,ts,dv⟩)
  simp only [mem_insert,mem_singleton] at inside
  omega

end OMA.QuarticExact


/- Cancel fixed charges on the prime three, then apply the disjoint ranked-forest estimate. Mersenne-leaf contributions use futurum-dev’s geometric bound (PR 65946). -/
namespace OMA.ThreeCoreRank
open Finset OMA.LayerBudget

private theorem mersenne_leaves (L : Finset ℕ) (defn : ∀ q∈L, q.Prime ∧ q≠3 ∧ ∃ e, q+1=2^e) :
    (∏q∈L,(fun p : ℕ=>((p:ℚ)+1)/((p:ℚ)-1)) q) ≤ 128/87 := by
  have late := leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,nq,e,eq⟩ := defn q mem
    refine ⟨pr,?_,e,eq⟩
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  by_cases seven : 7∈L
  · rw [←mul_prod_erase L (fun p : ℕ=>((p:ℚ)+1)/((p:ℚ)-1)) seven]
    norm_num at late ⊢
    linarith
  · rw [erase_eq_of_notMem seven] at late
    norm_num at late ⊢
    linarith

private theorem pure_cap {T : Finset ℕ} (pr : ∀q∈T,q.Prime ∧ q≠2 ∧ q≠3)
    (cl : ∀q∈T,∀r,r.Prime → r≠2 → r∣q+1 → r∈T)
    (un : ∀r∈T,∀q∈T,∀s∈T,r∣q+1 → r∣s+1 → q=s) :
    (∏q∈T,(1+1/(q:ℚ)))≤128/87 := by
  obtain ⟨L,sub,leaves,cost⟩ := forest_leaves T (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩) cl un
  exact cost.trans (mersenne_leaves L (fun q h=>⟨(leaves q h).1,(pr q (sub h)).2.2,(leaves q h).2⟩))

/-- Strip the forced ordinary prime 5 and cancel d common to the remaining
core and its unitary sum. Only the prime powers in g can pay for impure
paths in the residual three-free forest. -/
theorem transfer {c U d g m : ℕ} (om : Odd m) (hc : 0<c) (cd : c=3*d*g) (ud : d∣U)
    (off5 : ¬5∣c) {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    (5*(c:ℚ))*((4^m:ℕ):ℚ) ≤ (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*(3*U)*(((4^m:ℕ):ℚ)+1) := by
  classical
  have pair q (h : q∈S) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (dv : r∣c) : r∈c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp,dv,hc.ne'⟩
  obtain ⟨_,seed,_,_,_,_,_,_⟩ := Generic.facts pair ker flat
  have ds : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have f := seed 5 (by decide) (by decide) (fun z=>off5 (Nat.dvd_of_mem_primeFactors z)) ds
  let P := S.erase 5
  have ps : P⊆S := erase_subset ..
  have pow : (2:ℕ)^(2*m)=4^m := by rw [pow_mul]; rfl
  have ep : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow,mul_comm]
  have mass : (3*U)*(4^m+1)*(∏q∈P,(q+1))=5*c*4^m*(∏q∈P,q) := by
    rw [←mul_prod_erase S (fun q : ℕ=>q+1) f,←mul_prod_erase S (fun q : ℕ=>q) f,ep] at flat
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    dsimp only [P]; linear_combination flat
  have dp : 0<d := by by_contra! no; rw [show d=0 by omega] at cd; simp at cd; omega
  have gp : 0<g := by by_contra! no; rw [show g=0 by omega] at cd; simp at cd; omega
  obtain ⟨H,hH⟩ := ds
  obtain ⟨V,hV⟩ := ud
  have bal : (H*V)*(∏q∈P,(q+1))=2^(2*m)*g*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<15*d by positivity)
    rw [cd,hV,hH] at mass
    rw [pow]; linear_combination mass
  have gd : g∣c := by rw [cd]; exact dvd_mul_left ..
  have three : 3∣c := by rw [cd,mul_assoc]; exact dvd_mul_right ..
  obtain ⟨Q,qs,cl,un,_,bound⟩ := OMA.CoreTailSplit.split_ranked gp (fun q h=>⟨(ord q (ps h)).1,
    (ord q (ps h)).2.1,fun dv=>(ord q (ps h)).2.2 (dv.trans gd)⟩) bal
  have localcap := pure_cap (fun q h=>⟨(ord q (ps (qs h))).1,(ord q (ps (qs h))).2.1,
    fun e=>(ord q (ps (qs h))).2.2 (e ▸ three)⟩) cl un
  let D : ℚ := ∏r∈g.primeFactors,∏i∈range (g.factorization r),(((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
  have dpos : 0≤D := by
    apply prod_nonneg; intro r hr; apply prod_nonneg; intro i _
    have two := (Nat.prime_of_mem_primeFactors hr).two_le
    have rk : 2≤r*(i+1) := two.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
    have one : (1:ℚ)<(r*(i+1):ℕ) := by exact_mod_cast (show 1<r*(i+1) by omega)
    exact div_nonneg (by positivity) (by linarith)
  have cap := bound.trans (mul_le_mul_of_nonneg_right localcap dpos)
  have den : (0:ℚ)<(∏q∈P,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(ord q (ps h)).1.pos)
  have eq : ((3:ℚ)*U)*(((4^m:ℕ):ℚ)+1)*((∏q∈P,(q+1):ℕ):ℚ)=5*c*((4^m:ℕ):ℚ)*((∏q∈P,q : ℕ):ℚ) := by
    exact_mod_cast mass
  rw [abundance (fun q h=>(ord q (ps h)).1)] at cap
  have raw := (div_le_iff₀ den).mp cap
  have product := mul_le_mul_of_nonneg_left raw (show 0≤(3*(U:ℚ))*(((4^m:ℕ):ℚ)+1) by positivity)
  apply (mul_le_mul_iff_left₀ den).mp
  nlinarith only [eq,product]

end OMA.ThreeCoreRank

/- The exact rank transfer gives an a-independent bound whenever its rational coefficient is below 5c. -/
namespace OMA.ThreeCoreRank
open Finset

theorem cap {c U d g m : ℕ} (om : Odd m) (hc : 0<c) (cd : c=3*d*g) (ud : d∣U)
    (off5 : ¬5∣c) {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    let K := (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*(3*U)
    K<5*c → ((4^m:ℕ):ℚ)≤K/(5*c-K) := by
  intro K less
  have t := transfer om hc cd ud off5 ord flat
  change (5*(c:ℚ))*((4^m:ℕ):ℚ)≤K*(((4^m:ℕ):ℚ)+1) at t
  exact (le_div_iff₀ (by linarith : (0:ℚ)<5*c-K)).mpr (by linarith)

end OMA.ThreeCoreRank

/- Convert the exact residual charge into a bound on the binary exponent. -/
namespace OMA.ThreeCoreRank
open Finset

private theorem canonical_decomposition {c : ℕ} (hc : 0<c) (three : 3∣c) :
    c=3*3^(c.factorization 3-1)*ordCompl[3] c := by
  have h := Nat.prime_three.factorization_pos_of_dvd hc.ne' three
  have he : c.factorization 3-1+1=c.factorization 3 := by omega
  rw [←pow_succ',he]
  exact (Nat.ordProj_mul_ordCompl_eq_self c 3).symm

/-- Extract the full three-part of the core. Cancellation pays for every
copy except the one furnished by the forced shift of five. -/
theorem canonical_cap {c U m : ℕ} (om : Odd m) (hc : 0<c) (three : 3∣c) (off5 : ¬5∣c)
    (cancel : 3^(c.factorization 3-1)∣U) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    let g := ordCompl[3] c
    let K := (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*(3*U)
    K<5*c → 2*m≤2*⌈K/(5*c-K)⌉₊ := by
  intro g K less
  have bound := cap om hc (canonical_decomposition hc three) cancel off5 ord flat less
  change ((4^m:ℕ):ℚ)≤K/(5*c-K) at bound
  have ex : (4:ℕ)^m≤⌈K/(5*c-K)⌉₊ := Nat.cast_le.mp (bound.trans (Nat.le_ceil _))
  have low : m<4^m := Nat.lt_pow_self (by decide)
  omega

end OMA.ThreeCoreRank

namespace OMA.ThreeCoreRank
open Finset OMA.LayerBudget

/-- Remove ordinary three and cancel the fixed factor of five in the binary source. -/
theorem five_transfer {c U d g m : ℕ} (om : Odd m) (hc : 0<c) (cd : c=5*d*g) (ud : 3*d∣U)
    (off3 : ¬3∣c) {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    (3*(c:ℚ))*((4^m:ℕ):ℚ) ≤ (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*(2*U)*(((4^m:ℕ):ℚ)+1) := by
  classical
  have pair q (h : q∈S) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (dv : r∣c) : r∈c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp,dv,hc.ne'⟩
  obtain ⟨_,_,_,_,_,_,fixed,_⟩ := Generic.facts pair ker flat
  have ds : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have f := fixed 3 (by decide) (by decide) (fun z=>off3 (Nat.dvd_of_mem_primeFactors z)) ((dvd_mul_right 3 d).trans ud)
  let P := S.erase 3
  have ps : P⊆S := erase_subset ..
  have pow : (2:ℕ)^(2*m)=4^m := by rw [pow_mul]; rfl
  have ep : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow,mul_comm]
  have mass : (2*U)*(4^m+1)*(∏q∈P,(q+1))=3*c*4^m*(∏q∈P,q) := by
    rw [←mul_prod_erase S (fun q : ℕ=>q+1) f,←mul_prod_erase S (fun q : ℕ=>q) f,ep] at flat
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    dsimp only [P]; linear_combination flat
  have dp : 0<d := by by_contra! no; rw [show d=0 by omega] at cd; simp at cd; omega
  have gp : 0<g := by by_contra! no; rw [show g=0 by omega] at cd; simp at cd; omega
  obtain ⟨H,hH⟩ := ds
  obtain ⟨V,hV⟩ := ud
  have bal : (2*H*V)*(∏q∈P,(q+1))=2^(2*m)*g*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<15*d by positivity)
    rw [cd,hV,hH] at mass
    rw [pow]; linear_combination mass
  have gd : g∣c := by rw [cd]; exact dvd_mul_left ..
  obtain ⟨Q,qs,cl,un,_,bound⟩ := OMA.CoreTailSplit.split_ranked gp (fun q h=>⟨(ord q (ps h)).1,
    (ord q (ps h)).2.1,fun dv=>(ord q (ps h)).2.2 (dv.trans gd)⟩) bal
  have localcap := pure_cap (fun q h=>⟨(ord q (ps (qs h))).1,(ord q (ps (qs h))).2.1,
    (mem_erase.mp (qs h)).1⟩) cl un
  let D : ℚ := ∏r∈g.primeFactors,∏i∈range (g.factorization r),(((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
  have dpos : 0≤D := by
    apply prod_nonneg; intro r hr; apply prod_nonneg; intro i _
    have two := (Nat.prime_of_mem_primeFactors hr).two_le
    have rk : 2≤r*(i+1) := two.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
    have one : (1:ℚ)<(r*(i+1):ℕ) := by exact_mod_cast (show 1<r*(i+1) by omega)
    exact div_nonneg (by positivity) (by linarith)
  have cap := bound.trans (mul_le_mul_of_nonneg_right localcap dpos)
  have den : (0:ℚ)<(∏q∈P,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(ord q (ps h)).1.pos)
  have eq : ((2:ℚ)*U)*(((4^m:ℕ):ℚ)+1)*((∏q∈P,(q+1):ℕ):ℚ)=3*c*((4^m:ℕ):ℚ)*((∏q∈P,q : ℕ):ℚ) := by
    exact_mod_cast mass
  rw [abundance (fun q h=>(ord q (ps h)).1)] at cap
  have raw := (div_le_iff₀ den).mp cap
  have product := mul_le_mul_of_nonneg_left raw (show 0≤(2*(U:ℚ))*(((4^m:ℕ):ℚ)+1) by positivity)
  apply (mul_le_mul_iff_left₀ den).mp
  nlinarith only [eq,product]


private theorem five_decomposition {c : ℕ} (hc : 0<c) (five : 5∣c) :
    c=5*5^(c.factorization 5-1)*ordCompl[5] c := by
  have h := (by decide : Nat.Prime 5).factorization_pos_of_dvd hc.ne' five
  have he : c.factorization 5-1+1=c.factorization 5 := by omega
  rw [←pow_succ',he]
  exact (Nat.ordProj_mul_ordCompl_eq_self c 5).symm

/-- Extract the full five-part after cancelling the fixed divisor of the binary source. -/
theorem five_canonical_cap {c U m : ℕ} (om : Odd m) (hc : 0<c) (five : 5∣c) (off3 : ¬3∣c)
    (cancel : 3*5^(c.factorization 5-1)∣U) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    let g := ordCompl[5] c
    let K := (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*(2*U)
    K<3*c → 2*m≤2*⌈K/(3*c-K)⌉₊ := by
  intro g K less
  have big := five_transfer om hc (five_decomposition hc five) cancel off3 ord flat
  change (3*(c:ℚ))*((4^m:ℕ):ℚ)≤K*(((4^m:ℕ):ℚ)+1) at big
  have bound : ((4^m:ℕ):ℚ)≤K/(3*c-K) := (le_div_iff₀ (by linarith : (0:ℚ)<3*c-K)).mpr (by linarith)
  change ((4^m:ℕ):ℚ)≤K/(3*c-K) at bound
  have ex : (4:ℕ)^m≤⌈K/(3*c-K)⌉₊ := Nat.cast_le.mp (bound.trans (Nat.le_ceil _))
  have low : m<4^m := Nat.lt_pow_self (by decide)
  omega

end OMA.ThreeCoreRank

namespace OMA.ThreeCoreRank
open Finset OMA.LayerBudget

/-- The binary source contains five at odd indices. Cancel every fixed
charge in the core before applying the three-free forest estimate. -/
theorem common_fixed_cap {c U m : ℕ} (om : Odd m) (hc : 0<c) (three : 3∣c)
    {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    let g := c/c.gcd (5*U)
    let K := (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*U
    K<2*c → 2*m≤2*⌈K/(2*c-K)⌉₊ := by
  classical
  intro g K less
  let d := c.gcd (5*U)
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ hc
  have cd : d*g=c := by dsimp [d,g]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gd : g∣c := cd ▸ dvd_mul_left ..
  have gp : 0<g := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at cd
    exact hc.ne' cd.symm
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨v,hv⟩ : d∣(4^m+1)*U := by
    exact (Nat.gcd_dvd_right c (5*U)).trans (Nat.mul_dvd_mul_right five U)
  have bal : v*(∏q∈S,(q+1))=2^(2*m+1)*g*(∏q∈S,q) := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [hv,←cd] at flat
    linear_combination flat
  obtain ⟨Q,qs,cl,un,_,bound⟩ := OMA.CoreTailSplit.split_ranked gp (fun q h=>⟨(ord q h).1,
    (ord q h).2.1,fun dv=>(ord q h).2.2 (dv.trans gd)⟩) bal
  have localcap := pure_cap (fun q h=>⟨(ord q (qs h)).1,(ord q (qs h)).2.1,
    fun e=>(ord q (qs h)).2.2 (e ▸ three)⟩) cl un
  let D : ℚ := ∏r∈g.primeFactors,∏i∈range (g.factorization r),
    (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
  have dpos : 0≤D := by
    apply prod_nonneg; intro r hr; apply prod_nonneg; intro i _
    have two := (Nat.prime_of_mem_primeFactors hr).two_le
    have rk : 2≤r*(i+1) := two.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ i+1 by omega))
    have one : (1:ℚ)<(r*(i+1):ℕ) := by exact_mod_cast (show 1<r*(i+1) by omega)
    exact div_nonneg (by positivity) (by linarith)
  have cap := bound.trans (mul_le_mul_of_nonneg_right localcap dpos)
  have den : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(ord q h).1.pos)
  have pow : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul,mul_comm]; rfl
  rw [pow] at flat
  have mass : ((((4^m:ℕ):ℚ)+1)*U)*((∏q∈S,(q+1):ℕ):ℚ)=2*((4^m:ℕ):ℚ)*c*((∏q∈S,q:ℕ):ℚ) := by
    exact_mod_cast flat
  rw [abundance (fun q h=>(ord q h).1)] at cap
  have raw := (div_le_iff₀ den).mp cap
  have prod := mul_le_mul_of_nonneg_left raw (show 0≤(((4^m:ℕ):ℚ)+1)*U by positivity)
  have big : (2*(c:ℚ))*((4^m:ℕ):ℚ)≤K*(((4^m:ℕ):ℚ)+1) := by
    apply (mul_le_mul_iff_left₀ den).mp
    change 2*c*((4^m:ℕ):ℚ)*_≤(128/87*D*U)*_*_
    nlinarith only [mass,prod]
  have bound : ((4^m:ℕ):ℚ)≤K/(2*c-K) := (le_div_iff₀ (by linarith : (0:ℚ)<2*c-K)).mpr (by linarith)
  have ex : (4:ℕ)^m≤⌈K/(2*c-K)⌉₊ := Nat.cast_le.mp (bound.trans (Nat.le_ceil _))
  have low : m<4^m := Nat.lt_pow_self (by decide)
  omega
end OMA.ThreeCoreRank
namespace OMA.SmallCoreCancellation
open Finset

/-- A single bound for the three computable tests, uniform in the support and index. -/
theorem bounded {c U : ℕ} (hc : 0<c) :
    let D (g : ℕ) : ℚ := ∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
    let K₃ := (128/87:ℚ)*D (ordCompl[3] c)*(3*U)
    let K₅ := (128/87:ℚ)*D (ordCompl[5] c)*(2*U)
    let K := (128/87:ℚ)*D (c/c.gcd (5*U))*U
    ∃A:ℕ, ∀m, Odd m → ∀S : Finset ℕ, (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
      (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) →
      ((3∣c ∧ ¬5∣c ∧ 3^(c.factorization 3-1)∣U ∧ K₃<5*c) ∨
       (5∣c ∧ ¬3∣c ∧ 3*5^(c.factorization 5-1)∣U ∧ K₅<3*c) ∨
       (3∣c ∧ K<2*c)) → 2*m≤A := by
  intro D K₃ K₅ K
  refine ⟨2*⌈K₃/(5*c-K₃)⌉₊+2*⌈K₅/(3*c-K₅)⌉₊+2*⌈K/(2*c-K)⌉₊,?_⟩
  intro m om S ord flat test
  rcases test with ⟨three,five,can,t⟩|⟨five,three,can,t⟩|⟨three,t⟩
  · have b : 2*m≤2*⌈K₃/(5*c-K₃)⌉₊ := OMA.ThreeCoreRank.canonical_cap om hc three five can ord flat t
    omega
  · have b : 2*m≤2*⌈K₅/(3*c-K₅)⌉₊ := OMA.ThreeCoreRank.five_canonical_cap om hc five three can ord flat t
    omega
  · have b : 2*m≤2*⌈K/(2*c-K)⌉₊ := OMA.ThreeCoreRank.common_fixed_cap om hc three ord flat t
    omega

end OMA.SmallCoreCancellation

/- Strip a fixed, checkable set of ordinary primes before estimating the
remaining core. The same certificate applies to every admissible exponent. -/
namespace OMA.ResidualClosure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  obtain ⟨step,seed,_⟩ := OMA.LayerBudget.Generic.facts (N:=c.primeFactors) ord
    (fun p pp d=>Nat.mem_primeFactors.mpr ⟨pp,d,hc.ne'⟩) eq
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact seed q qp q2 qc d
  · apply step q qp q2 qc y _ d
    by_contra ys
    exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,ys⟩))

/-- Reduce the exact balance by the common divisor of the two fixed products.
The remaining ordinary primes avoid every prime of the reduced core. -/
theorem normalize {V k U c : ℕ} (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (sub : T⊆S) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let g := N.gcd D
    let X := N/g
    let h := D/g
    0<h ∧ h≤X ∧ (∀q∈S\T,q.Prime ∧ q≠2 ∧ ¬q∣h) ∧
      V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) := by
  classical
  intro N D g X h
  have dp : 0<D := Nat.mul_pos hc (Finset.prod_pos (fun q t=>(ord q (sub t)).1.pos))
  have nd : D≤N := Nat.mul_le_mul cu (Finset.prod_le_prod' (fun q _=>Nat.le_succ q))
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g∣D := Nat.gcd_dvd_right ..
  have gn : g∣N := Nat.gcd_dvd_left ..
  have dh : h*g=D := Nat.div_mul_cancel gd
  have nx : X*g=N := Nat.div_mul_cancel gn
  refine ⟨Nat.div_pos (Nat.le_of_dvd dp gd) gp,Nat.div_le_div_right nd,?_,?_⟩
  · intro q mem
    obtain ⟨qs,qt⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨pp,q2,qc⟩ := ord q qs
    refine ⟨pp,q2,fun div=>?_⟩
    have dd : q∣D := div.trans (dh ▸ dvd_mul_right h g)
    rcases pp.dvd_mul.mp dd with bad | d
    · exact qc bad
    · obtain ⟨r,rt,qr⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (ord r (sub rt)).1).mp qr
      exact qt (eq ▸ rt)
  · apply Nat.eq_of_mul_eq_mul_right gp
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ=>q)] at flat
    calc _ = V*(X*g)*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(h*g)*(∏q∈S\T,q) := by rw [nx,dh]; dsimp [N,D]; linear_combination flat
         _ = _ := by ring

/-- Once fixed forced primes have been removed, a ratio at least two is
impossible. Either of two further integer tests bounds the binary exponent. -/
theorem bound {a c U : ℕ} (ha : a%4=2) (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let X := N/N.gcd D
    let h := D/N.gcd D
    (2*h≤X ∨ (h.primeFactorsList.map (Nat.clog 2)).sum≤(X.primeFactorsList.map (Nat.clog 2)).sum ∨
      (h.Coprime 15 ∧ 249*X<250*(∏p∈h.primeFactors,(p-1)^h.factorization p))) →
      a ≤ max (max 6 (4*Nat.log 2 (h+1)+2)) (249*X) := by
  classical
  intro N D X h test
  let l := a/4
  let m := 2*l+1
  have me : 2*m=a := by dsimp [m,l]; omega
  have power : 4^m=2^a := by rw [←me,pow_mul]; rfl
  have odd : Odd m := ⟨l,rfl⟩
  have seed : 5∣2^a+1 := by rw [←power]; simpa using odd.nat_add_dvd_pow_add_pow 4 1
  have sub := support hc (fun q qs=>⟨(ord q qs).1,(ord q qs).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,nt,off,root⟩ := cert q qt
    exact ⟨p,nt,off,root.imp (fun d=>d.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨hp,hx,ordinary,bal⟩ := normalize hc cu ord flat sub
  change 0<h at hp
  change h≤X at hx
  change (2^a+1)*X*(∏q∈S\T,(q+1))=2^(a+1)*h*(∏q∈S\T,q) at bal
  rcases test with heavy | tight | ⟨cop,gap⟩
  · have rp : 0<∏q∈S\T,q := Finset.prod_pos (fun q t=>(ordinary q t).1.pos)
    have lo : ∏q∈S\T,q ≤ ∏q∈S\T,(q+1) := Finset.prod_le_prod' (fun q _=>Nat.le_succ q)
    have n := Nat.mul_le_mul (Nat.mul_le_mul_left (2^a+1) heavy) lo
    rw [bal,pow_succ] at n
    nlinarith only [n,Nat.mul_pos hp rp]
  · have lim := OMA.TightCore.binary_exponent_cap ha hp (hp.trans_le hx) (fun q t=>(ordinary q t).1)
        (by simpa only [Nat.add_comm 1] using bal) tight
    exact lim.trans (le_max_left ..)
  · have cap := OMA.CoreGapArithmetic.cap (m:=m) (l:=l) rfl hp hx cop gap ordinary
        (by simpa only [power,me] using bal)
    rw [power] at cap
    exact (Nat.lt_two_pow_self (n:=a)).le.trans (cap.le.trans (le_max_right ..))

end OMA.ResidualClosure

/- A finite certificate of obligatory ordinary primes gives a necessary valuation inequality at every odd prime. -/
namespace OMA.ResidualClosure
open Finset

theorem capacity {B V k U c : ℕ} (hc : 0<c) (bp : 0<B) (up : 0<U) (vb : B∣V)
    {S T : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣B*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    {r : ℕ} (pr : r.Prime) (nt : r≠2) :
    (B*U*(∏q∈T,(q+1))).factorization r ≤ c.factorization r + (if r∣c then 0 else 1) := by
  classical
  have sub := support hc (fun q qs=>⟨(ord q qs).1,(ord q qs).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,s⟩:=cert q qt
    exact ⟨p,n2,off,s.imp (fun d=>d.trans (Nat.mul_dvd_mul_right vb U)) id⟩)
  have dv : B*U*(∏q∈T,(q+1))∣2^k*c*(∏q∈S,q) := by
    rw [←flat,←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_right vb U) (dvd_mul_left ..)
  have pn : (∏q∈S,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q mem=>(ord q mem).1.ne_zero)
  have sn : 0<∏q∈T,(q+1) := Finset.prod_pos (fun q _=>by omega)
  have kn : (2^k:ℕ)≠0 := by positivity
  have v := ((Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos bp up) sn).ne'
    (mul_ne_zero (mul_ne_zero kn hc.ne') pn)).mpr dv) r
  have hv : (∏q∈S,q).factorization r=if r∈S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q h=>(ord q h).1.ne_zero),Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q h=>by rw [(ord q h).1.factorization,Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have nod : ¬r∣2^k := fun d=>nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  simp only [Nat.factorization_mul (mul_ne_zero kn hc.ne') pn,Nat.factorization_mul kn hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,zero_add,hv] at v
  by_cases h : r∣c
  · have out : r∉S := fun mem=>(ord r mem).2.2 h
    simpa only [if_pos h,if_neg out,add_zero] using v
  · simp only [if_neg h]
    split_ifs at v <;> omega

end OMA.ResidualClosure

/- Choose a fixed closure certificate before the binary exponent or support. -/
namespace OMA.ResidualClosure
open Finset

theorem uniform {U c : ℕ} (hc : 0<c) (cu : c≤U) :
    ∃K : ℕ, ∀ a (S : Finset ℕ), a%4=2 →
      (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
      (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) →
      (¬∀ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
        (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) →
        let N:=U*(∏q∈T,(q+1))
        let D:=c*(∏q∈T,q)
        let X:=N/N.gcd D
        let h:=D/N.gcd D
        X<2*h ∧ (X.primeFactorsList.map (Nat.clog 2)).sum<(h.primeFactorsList.map (Nat.clog 2)).sum ∧
        (¬h.Coprime 15 ∨ 250*(∏p∈h.primeFactors,(p-1)^h.factorization p)≤249*X) ∧
        ∀ r : ℕ, r.Prime → r≠2 → (5*N).factorization r≤c.factorization r+(if r∣c then 0 else 1)) → a≤K := by
  classical
  let cert (T : Finset ℕ) := ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)
  let good (T : Finset ℕ) :=
    let N:=U*(∏q∈T,(q+1))
    let D:=c*(∏q∈T,q)
    let X:=N/N.gcd D
    let h:=D/N.gcd D
    X<2*h ∧ (X.primeFactorsList.map (Nat.clog 2)).sum<(h.primeFactorsList.map (Nat.clog 2)).sum ∧
      (¬h.Coprime 15 ∨ 250*(∏p∈h.primeFactors,(p-1)^h.factorization p)≤249*X) ∧
      ∀ r : ℕ, r.Prime → r≠2 → (5*N).factorization r≤c.factorization r+(if r∣c then 0 else 1)
  by_cases all : ∀T, cert T → good T
  · exact ⟨0, fun _ _ _ _ _ bad=>(bad all).elim⟩
  push Not at all
  obtain ⟨T,ct,bad⟩ := all
  let N:=U*(∏q∈T,(q+1))
  let D:=c*(∏q∈T,q)
  let X:=N/N.gcd D
  let h:=D/N.gcd D
  refine ⟨max (max 6 (4*Nat.log 2 (h+1)+2)) (249*X),?_⟩
  intro a S ar ord flat _
  let l:=a/4
  have odd : Odd (2*l+1) := ⟨l,rfl⟩
  have pf : 4^(2*l+1)=2^a := by
    rw [show a=2*(2*l+1) by dsimp [l]; omega,pow_mul]; rfl
  have seed : 5∣2^a+1 := by rw [←pf]; simpa using odd.nat_add_dvd_pow_add_pow 4 1
  have cap (r : ℕ) (rp : r.Prime) (r2 : r≠2) : (5*N).factorization r≤c.factorization r+(if r∣c then 0 else 1) := by
    simpa only [N,mul_assoc] using capacity hc (by decide : 0<5) (hc.trans_le cu) seed ord flat ct rp r2
  apply bound ar hc cu ord flat ct
  by_contra! no
  apply bad
  exact ⟨by omega,by omega,by by_cases cop : h.Coprime 15; exact Or.inr (by grind); exact Or.inl cop,cap⟩

end OMA.ResidualClosure

/- Reuse a forced-prime certificate to separate the remaining odd core from the ordinary forest. -/
namespace OMA.ResidualClosure
open Finset

theorem extract {c U B a X d : ℕ} {S T F : Finset ℕ}
    (hc : 0<c) (cu : c≤U) (bp : 0<B) (seed : B∣2^a+1)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q))
    (ct : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣B*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    (cf : ∀q∈F,q∣c ∨ q∈T)
    (num : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); N/N.gcd D=X)
    (den : let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); D/N.gcd D=B*d) :
    ∃ Q : Finset ℕ, ∃ C : ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d) ∧ (∀q∈Q,q∉F) ∧
      C*(∏q∈Q,(q+1))=2^(a+1)*d*(∏q∈Q,q) ∧
      (∏q∈Q,(1+1/(q:ℚ)))*((2^a:ℕ)+1:ℚ)*X=(2^a:ℕ)*(2*B*d:ℕ) := by
  classical
  have sub := support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨qp,n2,off,force⟩ := ct q qt
    exact ⟨qp,n2,off,force.imp (fun h=>h.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨_,_,ord',eq⟩ := normalize hc cu ord flat sub
  dsimp only at num den
  rw [den] at ord'
  rw [num,den] at eq
  let Q:=S\T
  obtain ⟨z,hz⟩:=seed
  refine ⟨Q,z*X,fun q h=>⟨(ord' q h).1,(ord' q h).2.1,fun dv=>(ord' q h).2.2 (dvd_mul_of_dvd_right dv _)⟩,?_,?_,?_⟩
  · intro q h inF
    rcases cf q inF with dv|mem
    · exact (ord q (mem_sdiff.mp h).1).2.2 dv
    · exact (mem_sdiff.mp h).2 mem
  · apply Nat.eq_of_mul_eq_mul_left bp
    rw [hz] at eq
    dsimp only [Q]
    linear_combination eq
  · have pq : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(ord' q h).1.pos)
    have raw : ((2^a:ℕ)+1:ℚ)*X*(∏q∈Q,(q+1):ℕ)=(2^a:ℕ)*(2*B*d:ℕ)*(∏q∈Q,q:ℕ) := by
      have eq' : (2^a+1)*X*(∏q∈Q,(q+1))=2^a*(2*B*d)*(∏q∈Q,q) := by
        rw [pow_succ] at eq
        dsimp only [Q]; linear_combination eq
      exact_mod_cast eq'
    rw [OMA.LayerBudget.abundance (T:=Q) (fun q h=>(ord' q h).1)]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff pq.ne']
    linear_combination raw

end OMA.ResidualClosure

/- Recover the ordinary-prime forest with one exceptional prime of arbitrary multiplicity. -/
namespace OMA.ResidualGaps
open Finset
private theorem used_bound {p C t j : ℕ} (pp : p.Prime) (p2 : p≠2) {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime ∧ q≠p) (flat : C*(∏q∈Q,(q+1))=2^t*p^j*(∏q∈Q,q)) :
    (∑q∈Q,(q+1).factorization p)≤j := by
  have qp : (∏q∈Q,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈Q,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) (pow_ne_zero j pp.ne_zero)) qp) flat.symm
  have right : ¬p∣(∏q∈Q,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 ((Nat.prime_dvd_prime_iff_eq pp (pr q qs).1).mp dv).symm
  have n2 : ¬p∣2^t := fun d=>(fun x=>p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp x)) (pp.dvd_of_dvd_pow d)
  have v := congrArg (fun n : ℕ=>n.factorization p) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (mul_ne_zero (by positivity : (2:ℕ)^t≠0) (pow_ne_zero j pp.ne_zero)) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) (pow_ne_zero j pp.ne_zero),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,
    Nat.factorization_pow_self pp,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈Q)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

theorem model {p C t j J : ℕ} (pp : p.Prime) (p2 : p≠2) {Q O : Finset ℕ} {lo hi : ℚ}
    (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠p) (off : ∀q∈Q,q∉O)
    (flat : C*(∏q∈Q,(q+1))=2^t*p^j*(∏q∈Q,q)) (jj : j≤J)
    (low : lo≤(∏q∈Q,(1+1/(q:ℚ)))) (high : (∏q∈Q,(1+1/(q:ℚ)))≤hi) : ((∀q∈Q,q.Prime ∧ q≠2) ∧ (∀q∈Q,q∉O) ∧
      (∀q∈Q,∀r,r.Prime → r≠2 → r≠p → r∣q+1 → r∈Q) ∧
      (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
      (∀q∈Q,∀r,r.Prime → r≠2 → r≠p → ¬r*r∣q+1) ∧
      (∑q∈Q,(q+1).factorization p)≤J ∧ lo≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤hi) := by
  have pair q (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈Q,(q+1))=2^t*p^j*(∏q∈Q,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣p^j) : r∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rr pp).mp (rr.dvd_of_dvd_pow dv))
  obtain ⟨cl,_,un,_,_,simple,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker eq
  exact ⟨pair,off,(fun q qs r rr n2 n3=>cl r rr n2 (by simpa using n3) q qs),
    (fun r rs=>un r (pr r rs).1 (pr r rs).2.1 (by simpa using (pr r rs).2.2)),
    (fun q qs r rr n2 n3=>simple r rr n2 (by simpa using n3) q qs),
    (used_bound pp p2 (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩) flat).trans jj,low,high⟩



end OMA.ResidualGaps

namespace OMA.ResidualGaps
open Finset
section
variable {Q : Finset ℕ}
variable (m : ((∀q∈Q,q.Prime ∧ q≠2) ∧
    (∀q∈Q,q∉({3,5,7,13}:Finset ℕ)) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → r∣q+1 → r∈Q) ∧
    (∀r∈Q,∀q∈Q,∀s∈Q,r∣q+1 → r∣s+1 → q=s) ∧
    (∀q∈Q,∀r,r.Prime → r≠2 → r≠3 → ¬r*r∣q+1) ∧
    (∑q∈Q,(q+1).factorization 3)≤2 ∧ (18/13:ℚ)≤(∏q∈Q,(1+1/(q:ℚ))) ∧ (∏q∈Q,(1+1/(q:ℚ)))≤(45/32:ℚ)))
include m
private theorem twoTwentyFive5 (pref : Q.filter (·≤17)=({17}:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=({17}:Finset ℕ)) (B:=17) (J:=4) (n:=3) (rem:=0) (R:=(∅:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=(∅:Finset ℕ)) (by decide +kernel))
  simp at mem
private theorem twoTwentyFive4 (pref : Q.filter (·≤43)=({43,31,23,11}:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=({23,31,43}:Finset ℕ)) (B:=52) (J:=5) (n:=5) (rem:=0) (R:=(∅:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=({3}:Finset ℕ)) (by decide +kernel))
  simp at mem
private theorem twoTwentyFive3 (pref : Q.filter (·≤31)=({31,23,11}:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=({11,23,31}:Finset ℕ)) (B:=43) (J:=5) (n:=5) (rem:=0) (R:=({43}:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=(∅:Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact twoTwentyFive4 m added
private theorem twoTwentyFive2 (pref : Q.filter (·≤23)=({23,11}:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=({11,23}:Finset ℕ)) (B:=32) (J:=5) (n:=5) (rem:=0) (R:=({31}:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=(∅:Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact twoTwentyFive3 m added
private theorem twoTwentyFive1 (pref : Q.filter (·≤11)=({11}:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=({11}:Finset ℕ)) (B:=29) (J:=4) (n:=3) (rem:=1) (R:=({23}:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=({3}:Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_singleton] at mem
  subst q
  exact twoTwentyFive2 m added
private theorem twoTwentyFive0 (pref : Q.filter (·≤2)=(∅:Finset ℕ)) : False := by
  obtain ⟨q,mem,added⟩ := OMA.ThreeCharged.branch (A:=(∅:Finset ℕ)) (B:=18) (J:=4) (n:=3) (rem:=2) (R:=({11,17}:Finset ℕ)) m pref
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (OMA.ThreeCharged.checked_factors (D:=({2,3}:Finset ℕ)) (by decide +kernel))
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact twoTwentyFive1 m added
  · exact twoTwentyFive5 m added
theorem twoTwentyFive : False := by
  apply twoTwentyFive0 m
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp h
  have p := (m.1 q mem).1.two_le
  have d := (m.1 q mem).2
  change q≤2 at le
  omega
end
end OMA.ResidualGaps

/- The mixed core 225 cannot balance at a binary exponent congruent to two modulo four. -/
namespace OMA.ResidualGaps
open Finset

theorem binary_five {a : ℕ} (ar : a%4=2) : 5∣2^a+1 := by
  let l:=a/4
  have odd : Odd (2*l+1) := ⟨l,rfl⟩
  rw [show a=2*(2*l+1) by dsimp [l]; omega,pow_mul]
  simpa using odd.nat_add_dvd_pow_add_pow 4 1

theorem core225 {a : ℕ} {S : Finset ℕ} (ar : a%4=2)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣225)
    (flat : (2^a+1)*260*(∏q∈S,(q+1))=2^(a+1)*225*(∏q∈S,q)) : False := by
  have seed:=binary_five ar
  let T : Finset ℕ:={7,13}
  let F : Finset ℕ:={3,5,7,13}
  have ct (q : ℕ) (qt : q∈T) : q.Prime ∧ q≠2 ∧ ¬q∣225 ∧ (q∣5*260 ∨ ∃r∈T,q<r ∧ q∣r+1) := by
    simp only [T,mem_insert,mem_singleton] at qt
    rcases qt with rfl|rfl
    · exact ⟨by decide,by decide,by decide,Or.inr ⟨13,by decide,by decide,by decide⟩⟩
    · exact ⟨by decide,by decide,by decide,Or.inl (by decide)⟩
  have cf (q : ℕ) (qF : q∈F) : q∣225 ∨ q∈T := by
    simp only [F,mem_insert,mem_singleton] at qF
    rcases qF with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨Q,C,qs,off,bal,ratio⟩ := OMA.ResidualClosure.extract (X:=64) (d:=3^2)
    (by decide : 0<225) (by decide : 225≤260) (by decide) seed ord flat ct cf
    (by decide +kernel) (by decide +kernel)
  by_cases big : 6≤a
  · have two : (64:ℚ)≤((2^a:ℕ):ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) big
    let A := ∏q∈Q,(1+1/(q:ℚ))
    change A*((2^a:ℕ)+1:ℚ)*64=(2^a:ℕ)*(2*5*3^2:ℕ) at ratio
    norm_num only [show 2*5*3^2=90 by decide,Nat.cast_ofNat] at ratio
    have pos : (0:ℚ)<((2^a:ℕ):ℚ)+1 := by positivity
    have pr (q : ℕ) (h : q∈Q) : q.Prime ∧ q≠2 ∧ q≠3 :=
      ⟨(qs q h).1,(qs q h).2.1,fun e=>(qs q h).2.2 (e ▸ (by decide : 3∣3^2))⟩
    apply twoTwentyFive
    apply model (C:=C) (t:=a+1) (j:=2) Nat.prime_three (by decide) pr off bal le_rfl
    · change (18/13:ℚ)≤A
      by_contra! small
      nlinarith only [ratio,two,mul_lt_mul_of_pos_right small pos]
    · change A≤(45/32:ℚ)
      by_contra! large
      nlinarith only [ratio,mul_lt_mul_of_pos_right large pos]
  · have small : a=2 := by omega
    subst a
    have norm := OMA.ResidualClosure.normalize (T:=T) (by decide : 0<225) (by decide : 225≤260) ord flat
    have sub := OMA.ResidualClosure.support (T:=T) (by decide : 0<225)
      (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat ct
    obtain ⟨_,_,_,eq⟩:=norm sub
    rw [show (260*(∏q∈T,(q+1)))/(260*(∏q∈T,(q+1))).gcd (225*(∏q∈T,q))=64 by decide +kernel,
        show (225*(∏q∈T,q))/(260*(∏q∈T,(q+1))).gcd (225*(∏q∈T,q))=45 by decide +kernel] at eq
    change (2^2+1)*64*(∏q∈S\T,(q+1))=2^(2+1)*45*(∏q∈S\T,q) at eq
    -- The reduced support is fixed by normalization.
    have oddQ : Odd (∏q∈S\T,q) := Finset.prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
      (fun q h=>(ord q (mem_sdiff.mp h).1).1.odd_of_ne_two (ord q (mem_sdiff.mp h).1).2.1)
    obtain ⟨k,eqk⟩:=oddQ
    rw [eqk] at eq
    omega

end OMA.ResidualGaps

/- A core with both 3 and 5 whose fixed ordinary closure meets every odd multiplicity budget. -/
namespace OMA.SmallCoreCancellation
open Finset

theorem both_residual_example :
    let c : ℕ := 119965006472625
    let U : ℕ := 122919330794400
    let g := c/c.gcd (5*U)
    let K := (128/87:ℚ)*(∏r∈g.primeFactors,∏i∈range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1)))*U
    c=3^4*5^3*17^2*29^3*41^2 ∧ Odd c ∧ (∀p∈c.primeFactors,2≤c.factorization p) ∧
    U=(∏p∈c.primeFactors,(1+p^c.factorization p)) ∧
    5*U*(7+1)*(271+1)=2^12*(3^4*5^3*7*17*29^3*41*271) ∧
    K/(2*c)=60704/71775 ∧
    (¬∃p e : ℕ, p.Prime ∧ 2≤e ∧ e≤5 ∧ c=p^e) ∧
    (¬(1<c ∧ ∃s : ℕ, 0<s ∧ (∀p∈c.primeFactors,700*s≤p) ∧
      (∏p∈c.primeFactors,(c.factorization p+1))≤2^s)) ∧
    (∀m, Odd m → ∀S : Finset ℕ, (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
      (4^m+1)*U*(∏q∈S,(q+1))≠2^(2*m+1)*c*(∏q∈S,q)) := by
  intro c U g K
  have dp : 3∣c := by decide +kernel
  have fp : 5∣c := by decide +kernel
  have pc : 0<c := by decide +kernel
  have test : K<2*c := by decide +kernel
  have bound : 2*⌈K/(2*c-K)⌉₊=12 := by decide +kernel
  have op : Odd c := by decide +kernel
  refine ⟨by decide +kernel,op,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · rintro ⟨p,e,pp,_,_,eq⟩
    rw [eq] at dp fp
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dp)
    have five : Nat.Prime 5 := by decide
    have k := (Nat.prime_dvd_prime_iff_eq five pp).mp (five.dvd_of_dvd_pow fp)
    omega
  · rintro ⟨_,s,sp,large,_⟩
    have := large 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dp,pc.ne'⟩)
    omega
  · intro m om S ord flat
    have lim : 2*m≤2*⌈K/(2*c-K)⌉₊ := OMA.ThreeCoreRank.common_fixed_cap om pc dp ord flat test
    rw [bound] at lim
    have pair q (h : q∈S) := And.intro (ord q h).1 (ord q h).2.1
    have ker (r : ℕ) (rp : r.Prime) (dv : r∣c) : r∈c.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨rp,dv,pc.ne'⟩
    obtain ⟨_,_,_,_,_,_,fixed,_⟩ := OMA.LayerBudget.Generic.facts pair ker flat
    have seven := fixed 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have large := fixed 271 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
    have sub : ({7,271}:Finset ℕ)⊆S := by simpa only [insert_subset_iff,singleton_subset_iff] using (show 7∈S ∧ 271∈S from ⟨seven,large⟩)
    have div := prod_dvd_prod_of_subset {7,271} S (fun z : ℕ=>z+1) sub
    rw [prod_pair (by decide : (7:ℕ)≠271)] at div
    have full := Nat.mul_dvd_mul ((show 32∣U by decide +kernel).mul_left (4^m+1)) ((show 128∣(7+1)*(271+1) by decide).trans div)
    rw [flat,mul_assoc] at full
    have co : Nat.Coprime 2 (c*(∏q∈S,q)) := op.coprime_two_left.mul_right
      (Nat.Coprime.prod_right fun q h=>(Nat.coprime_primes Nat.prime_two (ord q h).1).mpr (ord q h).2.1.symm)
    have dv := (co.pow_left 12).dvd_of_dvd_mul_right full
    have le := Nat.le_of_dvd (show 0<2^(2*m+1) by positivity) dv
    have lt : 2*m+1<12 := by obtain ⟨k,h⟩:=om; omega
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) lt)) le
end OMA.SmallCoreCancellation


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1

-- The odd core factorization below is from Denyven’s reduction in PR 45259.
/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

/-- The Gaussian bounds apply to each of the four possible local exponents. -/
private theorem prime_power_cut {p e m l : ℕ} (pp : p.Prime) (op : Odd p) (el : 2≤e) (eu : e≤5)
    (idx : m=2*l+1) {S : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠p)
    (flat : (4^m+1)*(p^e+1)*(∏q∈S,(q+1))=2^(2*m+1)*p^e*(∏q∈S,q)) :
    2*m≤8*Nat.clog 2 p+4*max 30 (Nat.clog 2 (16*(p^e)^2))+2 := by
  have om : Odd m := ⟨l,idx⟩
  have np : p≠2 := by have := Nat.odd_iff.mp op; omega
  have pair q (h : q∈S) := And.intro (ord q h).1 (ord q h).2.1
  have off : p∉S := fun h=>(ord p h).2.2 rfl
  interval_cases e
  · have lim := OMA.SquareCore.exponent_bound om pp op (fun q h=>(ord q h).1) (fun q h=>(ord q h).2.1) off flat
    omega
  · exact (OMA.CubicConclusion.impossible pp np om (fun q h=>(ord q h).1) (fun q h=>(ord q h).2.1) off flat).elim
  · have lim := OMA.QuarticBound.bound pp np idx ord flat
    omega
  · exact (OMA.QuinticZero.impossible pp np idx ord flat).elim

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      a % 4 ≠ 2 → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let L := ∏ p ∈ c.primeFactors, (p - 1) ^ c.factorization p
    let f (g : ℕ) : ℚ := ∏r∈g.primeFactors,∏i∈Finset.range (g.factorization r),
      (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
    let K₃ := (128/87:ℚ)*f (ordCompl[3] c)*(3*U)
    let K₅ := (128/87:ℚ)*f (ordCompl[5] c)*(2*U)
    let K := (128/87:ℚ)*f (c/c.gcd (5*U))*U
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      (250*L ≤ 249*U ∨ 3∣c ∨ 5∣c) →
      (¬∃ p e : ℕ, p.Prime ∧ 2≤e ∧ e≤5 ∧ c=p^e) →
      (¬(1<c ∧ ∃s : ℕ, 0<s ∧ (∀p∈c.primeFactors,700*s≤p) ∧
          (∏p∈c.primeFactors,(c.factorization p+1))≤2^s)) →
      (∀ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
        (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) →
        let N:=U*(∏q∈T,(q+1))
        let D:=c*(∏q∈T,q)
        let X:=N/N.gcd D
        let h:=D/N.gcd D
        X<2*h ∧ (X.primeFactorsList.map (Nat.clog 2)).sum<(h.primeFactorsList.map (Nat.clog 2)).sum ∧
        (¬h.Coprime 15 ∨ 250*(∏p∈h.primeFactors,(p-1)^h.factorization p)≤249*X) ∧
        ∀ r : ℕ,r.Prime → r≠2 → (5*N).factorization r≤c.factorization r+(if r∣c then 0 else 1)) →
      (¬((3∣c ∧ ¬5∣c ∧ 3^(c.factorization 3-1)∣U ∧ K₃<5*c) ∨
       (5∣c ∧ ¬3∣c ∧ 3*5^(c.factorization 5-1)∣U ∧ K₅<3*c) ∨
       (3∣c ∧ K<2*c))) → c≠225 → (¬∃ p t : ℕ,p.Prime ∧ 7≤p ∧ p<2500 ∧ Odd t ∧ c=p^(5*t)) →
      a % 4 = 2 → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro non2 residual c hc squareful
  obtain ⟨A,hA⟩ := non2 c hc squareful
  obtain ⟨B,hB⟩ := residual c hc squareful
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let L := ∏ p ∈ c.primeFactors, (p-1) ^ c.factorization p
  let D := 8*Nat.clog 2 c+4*max 30 (Nat.clog 2 (16*c^2))+2
  let f (g : ℕ) : ℚ := ∏r∈g.primeFactors,∏i∈Finset.range (g.factorization r),
    (((r*(i+1):ℕ):ℚ)/(((r*(i+1):ℕ):ℚ)-1))
  let K₃ := (128/87:ℚ)*f (ordCompl[3] c)*(3*U)
  let K₅ := (128/87:ℚ)*f (ordCompl[5] c)*(2*U)
  let K := (128/87:ℚ)*f (c/c.gcd (5*U))*U
  obtain ⟨K0,hK⟩:=OMA.ResidualClosure.uniform (U:=U) hc.pos (OMA.GeneralDirectCap.unitary_ge hc.pos)
  obtain ⟨E,hE⟩:=OMA.SmallCoreCancellation.bounded (U:=U) hc.pos
  refine ⟨A+B+D+2*(249*U)+K0+E,?_⟩
  intro a S b u ha hsz hsub hp hbal
  by_cases ar : a%4=2
  · let l := a/4
    let m := 2*l+1
    have ax : a=2*m := by dsimp [m,l]; omega
    have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
    have oc (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c :=
      ⟨(hp q h).1,by have := (Finset.mem_Icc.mp (hsub h)).1; omega,
       fun d=>(hp q h).2 (dvd_mul_of_dvd_right d _)⟩
    have flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
      change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
        2*(2^a*c)*(∏q∈S,q) at hbal
      rw [split_core (a:=a) (by omega) hc] at hbal
      rw [←pow,←ax,pow_succ]
      simpa only [U,Nat.add_comm 1,mul_assoc, mul_comm, mul_left_comm] using hbal
    have flat' : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by rw [pow,ax]; exact flat
    by_cases closed : ∀ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
        (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) →
        let N:=U*(∏q∈T,(q+1))
        let D:=c*(∏q∈T,q)
        let X:=N/N.gcd D
        let h:=D/N.gcd D
        X<2*h ∧ (X.primeFactorsList.map (Nat.clog 2)).sum<(h.primeFactorsList.map (Nat.clog 2)).sum ∧
        (¬h.Coprime 15 ∨ 250*(∏p∈h.primeFactors,(p-1)^h.factorization p)≤249*X) ∧
        ∀ r : ℕ,r.Prime → r≠2 → (5*N).factorization r≤c.factorization r+(if r∣c then 0 else 1)
    swap
    · have lim:=hK a S ar oc flat' closed
      omega
    by_cases sc : (3∣c ∧ ¬5∣c ∧ 3^(c.factorization 3-1)∣U ∧ K₃<5*c) ∨
       (5∣c ∧ ¬3∣c ∧ 3*5^(c.factorization 5-1)∣U ∧ K₅<3*c) ∨
       (3∣c ∧ K<2*c)
    · have lim:=hE m ⟨l,rfl⟩ S oc flat sc
      omega
    by_cases smallCore : c=225
    · have val : U=260 := by dsimp [U]; rw [smallCore]; decide +kernel
      rw [val,smallCore] at flat'
      exact (OMA.ResidualGaps.core225 ar (smallCore ▸ oc) flat').elim
    by_cases fifth : ∃ p t : ℕ,p.Prime ∧ 7≤p ∧ p<2500 ∧ Odd t ∧ c=p^(5*t)
    · obtain ⟨p,t,pp,big,top,odd,powc⟩:=fifth
      have nz : 5*t≠0 := Nat.mul_ne_zero (by decide) odd.pos.ne'
      have val : U=p^(5*t)+1 := by
        dsimp [U]; rw [powc,Nat.primeFactors_prime_pow nz pp,Finset.prod_singleton,
          Nat.factorization_pow_self pp,Nat.add_comm]
      rw [val,powc] at flat
      exact (OMA.QuinticZero.odd_multiple_impossible ⟨l,rfl⟩ pp big top odd
        (fun q mem=>⟨(oc q mem).1,(oc q mem).2.1⟩) flat).elim
    by_cases power : ∃p e : ℕ,p.Prime ∧ 2≤e ∧ e≤5 ∧ c=p^e
    · obtain ⟨p,e,pp,el,eu,ec⟩ := power
      have pd : p∣c := ec ▸ dvd_pow_self p (by omega)
      have ordinary (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ q≠p :=
        ⟨(oc q h).1,(oc q h).2.1,fun eq=>(oc q h).2.2 (eq ▸ pd)⟩
      have uval : U=p^e+1 := by
        dsimp [U]; rw [ec,Nat.primeFactors_prime_pow (show e≠0 by omega) pp,Finset.prod_singleton,
          Nat.factorization_pow_self pp,Nat.add_comm]
      rw [uval,ec] at flat
      have cut := prime_power_cut pp (hc.of_dvd_nat pd) el eu (show m=2*l+1 from rfl) ordinary flat
      rw [←ec] at cut
      have lg := Nat.clog_mono_right 2 (Nat.le_of_dvd hc.pos pd)
      dsimp only [D]; omega
    by_cases ranked : 1<c ∧ ∃s : ℕ, 0<s ∧ (∀p∈c.primeFactors,700*s≤p) ∧
        (∏p∈c.primeFactors,(c.factorization p+1))≤2^s
    · obtain ⟨core,s,sp,large,tau⟩ := ranked
      exact (OMA.CoreGapArithmetic.ranked_squareful_impossible core (show m=2*l+1 from rfl)
        squareful sp large tau oc flat).elim
    by_cases rest : 250*L≤249*U ∨ 3∣c ∨ 5∣c
    · have lim := hB a S rest power ranked closed sc smallCore fifth ar ha hsz hsub hp hbal
      omega
    have c3 : ¬3∣c := fun h=>rest (Or.inr (Or.inl h))
    have c5 : ¬5∣c := fun h=>rest (Or.inr (Or.inr h))
    have cop : c.Coprime 15 := by
      change c.Coprime (3*5)
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr c3).symm.mul_right
        (Nat.prime_five.coprime_iff_not_dvd.mpr c5).symm
    have lim := OMA.CoreGapArithmetic.cap (m:=m) (l:=l) rfl hc.pos (OMA.GeneralDirectCap.unitary_ge hc.pos)
      cop (show 249*U<250*L by omega) oc flat
    have lower := (Nat.lt_two_pow_self (n:=m)).trans_le (Nat.pow_le_pow_left (by decide : 2≤4) m)
    omega
  · have lim := hA a S ar ha hsz hsub hp hbal
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R1
