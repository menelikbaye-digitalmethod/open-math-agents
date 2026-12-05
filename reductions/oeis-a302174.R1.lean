import OMAStatements.S_oeis_a302174
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Prime exponents in the generalized Fermat equation for A302174

Source: https://oeis.org/A302174. The two explicit upper bounds were given by
M. F. Hasler in 2018. The lower-bound restrictions below follow by normalizing
the equation to a coprime additive triple A+B=C.

For any prime p dividing C there are integers t ≥ 0 and j ≥ 1 such that
v_p(x)=(n+1)t and 2t+v_p(C)=(n+2)j. For primes occurring just once in B one
always has p^(n+2) dividing x. These bounds rule out large classes of primitive
triples in each parity. When n is even and v_2(C)=2, a subthreshold solution
has A=a^n, B=d^((n+2)/2)b^(n+1), C=4c^(n+2) with d in {1,3,5,7}. For n=6, either d=3 or d=5 with a in {3,7}.
-/

namespace OMA.R_oeis_a302174_R1

open OMA.S_oeis_a302174

/-- For odd exponents the two summands are equal; their sum is another power of two. -/
theorem odd_witness (k : ℕ) :
    (2^(2*(k+1)^2))^(2*k+1) + (2^((2*k+1)*(k+1)))^(2*k+2) =
    (2^(2*k^2+2*k+1))^(2*k+3) := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  have he : (2*k+1)*(k+1)*(2*k+2) = 2*(k+1)^2*(2*k+1) := by ring
  have hf : (2*k^2+2*k+1)*(2*k+3) = 2*(k+1)^2*(2*k+1)+1 := by ring
  rw [he,hf,pow_succ]
  omega

/-- For positive even exponents the two summands have ratio one to three. -/
theorem even_witness (k : ℕ) :
    (2^((k+1)*(2*k+3))*3^(2*k+4))^(2*k+2) +
    (2^(2*(k+1)^2)*3^(2*k+3))^(2*k+3) =
    (2^(2*k^2+3*k+2)*3^(2*k+2))^(2*k+4) := by
  simp only [mul_pow,← pow_mul]
  have h₂ : 2*(k+1)^2*(2*k+3) = (k+1)*(2*k+3)*(2*k+2) := by ring
  have h₃ : (2*k+3)*(2*k+3) = (2*k+4)*(2*k+2)+1 := by ring
  have hz₂ : (2*k^2+3*k+2)*(2*k+4) = (k+1)*(2*k+3)*(2*k+2)+2 := by ring
  have hz₃ : (2*k+2)*(2*k+4) = (2*k+4)*(2*k+2) := by ring
  rw [h₂,h₃,hz₂,hz₃,pow_add,pow_succ]
  ring

theorem candidate_mem (n : ℕ) (hn : 0 < n) :
    (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) ∈
    {x : ℕ | 0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ x^n+y^(n+1)=z^(n+2)} := by
  by_cases ho : n%2=1
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k+1 := ⟨n/2,by omega⟩
    rw [if_pos ho,hk]
    have hh : ((2*k+1+1)^2)/2=2*(k+1)^2 := by
      rw [show (2*k+1+1)^2=(2*(k+1)^2)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hh]
    exact ⟨by positivity,2^((2*k+1)*(k+1)),2^(2*k^2+2*k+1),by positivity,by positivity,odd_witness k⟩
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k+2 := ⟨n/2-1,by omega⟩
    rw [if_neg ho,hk]
    have hh : (2*k+2)*(2*k+2+1)/2=(k+1)*(2*k+3) := by
      rw [show (2*k+2)*(2*k+2+1)=((k+1)*(2*k+3))*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hh]
    exact ⟨by positivity,2^(2*(k+1)^2)*3^(2*k+3),2^(2*k^2+3*k+2)*3^(2*k+2),by positivity,by positivity,even_witness k⟩

theorem candidate_upper (n : ℕ) (hn : 0 < n) :
    a n ≤ (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) :=
  Nat.sInf_le (candidate_mem n hn)

theorem eq_of_lower (n : ℕ) (hn : 0 < n)
    (lower : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x^n+y^(n+1)=z^(n+2) →
      (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) ≤ x) :
    a n = if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2) := by
  apply le_antisymm (candidate_upper n hn)
  have hm := Nat.sInf_mem (Set.nonempty_of_mem (candidate_mem n hn))
  obtain ⟨hx,y,z,hy,hz,he⟩ := hm
  exact lower (a n) y z hx hy hz he

/-- Remove the common scale from the two summands. -/
theorem primitive_triple {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ n + y ^ (n+1) = z ^ (n+2)) :
    ∃ g A B : ℕ, 0 < g ∧ 0 < A ∧ 0 < B ∧ A.Coprime B ∧
      x ^ n = A*g ∧ y ^ (n+1) = B*g ∧ z ^ (n+2) = (A+B)*g := by
  have hx' : 0 < x ^ n := pow_pos hx _
  have hy' : 0 < y ^ (n+1) := pow_pos hy _
  obtain ⟨g,A,B,hg,hAB,hA,hB⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (y ^ (n+1)) hx')
  refine ⟨g,A,B,hg,?_,?_,hAB,hA,hB,?_⟩
  · by_contra! h0
    rw [show A = 0 by omega, zero_mul] at hA
    omega
  · by_contra! h0
    rw [show B = 0 by omega, zero_mul] at hB
    omega
  · rw [← h, hA, hB, add_mul]

/-- A prime of the normalized right hand side controls a whole power dividing x. -/
theorem denominator_valuation {n x y z g A B p : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x ^ n = A*g) (h2 : y ^ (n+1) = B*g) (h3 : z ^ (n+2) = (A+B)*g)
    (hp : p.Prime) (hpC : p ∣ A+B) :
    ∃ t j : ℕ, 0 < j ∧ 2*t + (A+B).factorization p = (n+2)*j ∧
      p ^ ((n+1)*t) ∣ x := by
  have hAC : A.Coprime (A+B) := Nat.coprime_self_add_right.mpr hab
  have hBC : B.Coprime (A+B) := Nat.coprime_add_self_right.mpr hab.symm
  have hpa : ¬p ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpC hAC
  have hpb : ¬p ∣ B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpC hBC
  have hC : 0 < A+B := by omega
  have fx := congrArg (fun m : ℕ => m.factorization p) h1
  have fy := congrArg (fun m : ℕ => m.factorization p) h2
  have fz := congrArg (fun m : ℕ => m.factorization p) h3
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hC.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_eq_zero_of_not_dvd hpb,
    zero_add] at fx fy fz
  have hdiv : n+1 ∣ x.factorization p := by
    apply (show (n+1).Coprime n by simp).dvd_of_dvd_mul_left
    exact ⟨y.factorization p,fx.trans fy.symm⟩
  obtain ⟨t,ht⟩ := hdiv
  have eqn : (n+2) * z.factorization p =
      (n+2)*((n-1)*t) + (2*t + (A+B).factorization p) := by
    rw [fz, ← fx, ht]
    have hsub : n-1+1 = n := by omega
    conv_lhs => rw [← hsub]
    conv_rhs => pattern n+2; rw [← hsub]
    ring
  have hd : n+2 ∣ 2*t + (A+B).factorization p := by
    have u : n+2 ∣ (n+2)*((n-1)*t) + (2*t + (A+B).factorization p) := ⟨_,eqn.symm⟩
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr u
  obtain ⟨j,hj⟩ := hd
  have hcpos : 0 < (A+B).factorization p := (Nat.Prime.factorization_pos_of_dvd hp hC.ne' hpC)
  refine ⟨t,j,?_,hj,?_⟩
  · by_contra! hz
    rw [show j=0 by omega, mul_zero] at hj
    omega
  · rw [← ht]
    exact hp.pow_dvd_iff_le_factorization hx.ne' |>.mpr le_rfl

/-- For an odd index, an exponent one or a small positive even exponent is impossible below
the predicted minimum. An odd prime also excludes a third of the exponent range. -/
theorem odd_local_bound {n p t j c x : ℕ} (ho : n % 2 = 1)
    (hp : 2 ≤ p) (hj : 0 < j) (hc : 2*t+c = (n+2)*j) (hd : p^((n+1)*t) ≤ x)
    (hcase : c = 1 ∨ (c % 2 = 0 ∧ c ≤ n+1) ∨ (3 ≤ p ∧ 3*c ≤ n+4)) :
    2^((n+1)^2/2) ≤ x := by
  let K := (n+1)^2/2
  have hK : 2*K ≤ (n+1)^2 := by dsimp [K]; omega
  have hnJ : n+2 ≤ (n+2)*j := by simpa using Nat.mul_le_mul_left (n+2) hj
  have large (ht : n+1 ≤ 2*t) : 2^K ≤ x := by
    have e := Nat.mul_le_mul_left (n+1) ht
    have hle : K ≤ (n+1)*t := by nlinarith [e,hK]
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans
      (Nat.pow_le_pow_left hp _)).trans hd
  rcases hcase with h|⟨he,hle⟩|⟨hp3,hle⟩
  · exact large (by omega)
  · have hj2 : j % 2 = 0 := by
      have hmod := congrArg (· % 2) hc
      simpa [Nat.add_mod, Nat.mul_mod, ho, he] using hmod.symm
    have htw : 2 ≤ j := by omega
    have h2 := Nat.mul_le_mul_left (n+2) htw
    apply large
    omega
  · have ht : n+1 ≤ 3*t := by omega
    have ht' := Nat.mul_le_mul_left (n+1) ht
    have he : 2*K ≤ 3*((n+1)*t) := by nlinarith [ht',hK]
    have hb : (2^K)^3 ≤ (3^((n+1)*t))^3 := calc
      (2^K)^3 = (2^3)^K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (3^2)^K := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
      _ = 3^(2*K) := (pow_mul _ _ _).symm
      _ ≤ 3^(3*((n+1)*t)) := Nat.pow_le_pow_right (by decide) he
      _ = (3^((n+1)*t))^3 := by rw [← pow_mul, Nat.mul_comm]
    exact (((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hb).trans
      (Nat.pow_le_pow_left hp3 _)).trans hd

private theorem absorb_three {r m k p : ℕ} (hbase : 2 ≤ p) (hpow : 2^r*3 ≤ p^r)
    (hk : r*m ≤ k) : 2^k*3^m ≤ p^k := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
  calc
    2^k*3^m = (2^r*3)^m*2^s := by rw [hs,pow_add,pow_mul,mul_pow]; ring
    _ ≤ (p^r)^m*p^s := Nat.mul_le_mul (Nat.pow_le_pow_left hpow m) (Nat.pow_le_pow_left hbase s)
    _ = p^k := by rw [hs,pow_add,pow_mul]

theorem even_local_bound {n p t j x : ℕ} (hn : 6 ≤ n) (he : n % 2 = 0) (hp : 3 ≤ p)
    (hcase : 8 ≤ n ∨ 5 ≤ p) (hc : 2*t+2=(n+2)*j) (hd : p^((n+1)*t) ≤ x) :
    2^(n*(n+1)/2)*3^(n+2) ≤ x := by
  have nde : 2 * (n/2) = n := by omega
  have hj : 0 < j := by
    by_contra h
    have eq : j=0 := by omega
    simp [eq] at hc
  have hnt : n+2 ≤ 2*t+2 := hc ▸ Nat.le_mul_of_pos_right _ hj
  have kform : n*(n+1)/2=(n/2)*(n+1) := by
    have hh : n*(n+1)=2*((n/2)*(n+1)) := by rw [← Nat.mul_assoc,nde]
    rw [hh]
    omega
  rw [kform]
  apply le_trans _ hd
  apply le_trans _ (Nat.pow_le_pow_of_le (by omega : 1 < p) (Nat.mul_le_mul_left (n+1) (by omega : n/2 ≤ t)))
  rw [Nat.mul_comm (n+1) (n/2)]
  rcases hcase with hn8|hp5
  · apply absorb_three (r:=3) (by omega)
    · exact (by decide : 2^3*3 ≤ 3^3).trans (Nat.pow_le_pow_left hp 3)
    · exact (show 3*(n+2) ≤ 4*(n+1) by omega).trans (Nat.mul_le_mul_right (n+1) (by omega : 4 ≤ n/2))
  · apply absorb_three (r:=2) (by omega)
    · exact (by decide : 2^2*3 ≤ 5^2).trans (Nat.pow_le_pow_left hp5 2)
    · exact (show 2*(n+2) ≤ 3*(n+1) by omega).trans (Nat.mul_le_mul_right (n+1) (by omega : 3 ≤ n/2))

theorem even_two_primes_bound {q k m x : ℕ} (hpos : 0 < x) (hq : q.Prime) (hne : 2 ≠ q)
    (h2 : 2^k ∣ x) (hodd : q^m ∣ x) : 2^k*3^m ≤ x := by
  have cop := (Nat.coprime_primes Nat.prime_two hq).mpr hne
  have both := (Nat.Coprime.pow k m cop).mul_dvd_of_dvd_of_dvd h2 hodd
  have threshold : 3 ≤ q := by have h := hq.two_le; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left threshold m)).trans (Nat.le_of_dvd hpos both)

/-- A prime appearing exactly once in the normalized second summand forces a full power in x. -/
theorem summand_prime_power {n x y z g A B q : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hq : q.Prime) (hval : B.factorization q=1) : q^(n+2) ∣ x := by
  have hqb : q ∣ B := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hqa : ¬q ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqb hab
  have hqsum : ¬q ∣ A+B := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqb h (Nat.coprime_add_self_right.mpr hab.symm)
  have hsum : 0 < A+B := by omega
  have fx := congrArg (fun v : ℕ => v.factorization q) h1
  have fy := congrArg (fun v : ℕ => v.factorization q) h2
  have fz := congrArg (fun v : ℕ => v.factorization q) h3
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hsum.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hqa,
    Nat.factorization_eq_zero_of_not_dvd hqsum, hval, zero_add] at fx fy fz
  rw [← fx] at fy fz
  let u := x.factorization q
  change (n+1)*(y.factorization q) = 1+n*u at fy
  change (n+2)*(z.factorization q) = n*u at fz
  have nz : u ≠ 0 := by
    intro h
    have hd : n+1 ∣ 1 := ⟨_, by simpa [h] using fy.symm⟩
    have := Nat.dvd_one.mp hd
    omega
  have one : u ≠ 1 := by
    intro h
    have hd : n+2 ∣ n := ⟨_, by simpa [h] using fz.symm⟩
    have := Nat.le_of_dvd hn hd
    omega
  have eq : u-1+1=u := by omega
  have hmul : n+1 ∣ (n+1)+n*(u-1) := by
    refine ⟨y.factorization q,?_⟩
    rw [fy,← eq]
    rw [Nat.add_sub_cancel]
    ring
  have hdiv : n+1 ∣ u-1 := (show (n+1).Coprime n by simp).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_right (dvd_refl (n+1))).mpr hmul)
  apply (hq.pow_dvd_iff_le_factorization hx.ne').mpr
  change n+2 ≤ u
  have := Nat.le_of_dvd (by omega : 0 < u-1) hdiv
  omega

private theorem no_seventh_plus_one {b d : ℕ} (he : b^7+1=9*d^8) : False := by
  have hpos : 0 < d := by
    by_contra h
    simp [show d=0 by omega] at he
  by_cases hd : d%2=1
  · have table : ∀ i j : Fin 16, (j.val%2=1) →
        ((i.val^7)%16+1)%16 ≠ (9*((j.val^8)%16))%16 := by decide +kernel
    have hm := congrArg (·%16) he
    change (b^7+1)%16=(9*d^8)%16 at hm
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod b,Nat.pow_mod d] at hm
    exact table ⟨b%16,by omega⟩ ⟨d%16,by omega⟩ (by change d%16%2=1; omega) (by simpa using hm)
  let t := 3*d^4
  have ht : 3 ≤ t := by
    have hp := Nat.pow_pos hpos (n:=4)
    dsimp [t]; omega
  have te : t%2=0 := by
    dsimp [t]
    rw [Nat.mul_mod,Nat.pow_mod d]
    simp [show d%2=0 by omega]
  let a := t-1
  have at1 : a+1=t := by dsimp [a]; omega
  have oa : Odd a := ⟨a/2, by omega⟩
  have hc : a.Coprime (t+1) := by
    rw [show t+1=a+2 by omega]
    exact Nat.coprime_self_add_right.mpr oa.coprime_two_right
  have sq : t^2=9*d^8 := by dsimp [t]; ring
  have pr : a*(t+1)=b^7 := by
    have key : a*(t+1)+1=t^2 := by rw [←at1]; ring
    omega
  have unit1 : IsUnit (gcd a (t+1)) := by rw [gcd_eq_nat_gcd,hc.gcd_eq_one]; exact isUnit_one
  have unit2 : IsUnit (gcd (t+1) a) := by rw [gcd_comm]; exact unit1
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow unit1 pr
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow unit2 ((Nat.mul_comm (t+1) a).trans pr)
  have hwpos : 1 ≤ w := by
    by_contra h
    simp [show w=0 by omega] at hw
    omega
  have hvw : w+1 ≤ v := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : v ≤ w) 7
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hwpos
  have gap : w^7+3 ≤ (w+1)^7 := by rw [hl]; ring_nf; omega
  have := Nat.pow_le_pow_left hvw 7
  omega

/-- At index six, a normalized sum with 3-adic valuation two still gives the conjectured bound. -/
theorem even_six_three {x y z g A B : ℕ} (hx : 0 < x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^6=A*g) (h2 : y^7=B*g) (h3 : z^8=(A+B)*g)
    (hval : (A+B).factorization 3=2) : 2^21*3^8 ≤ x := by
  have hp : Nat.Prime 3 := by decide
  have hpc : 3 ∣ A+B := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨t,j,hj,ht,hdiv⟩ := denominator_valuation (n:=6) (by decide) hx hg hA hB hab h1 h2 h3 hp hpc
  rw [hval] at ht
  have ht3 : 3 ≤ t := by omega
  have dvs : 3^21 ∣ x := dvd_trans (pow_dvd_pow (3:ℕ) (show 21 ≤ (6+1)*t by omega)) hdiv
  obtain ⟨u,hu⟩ := dvs
  by_cases hu2 : 2 ≤ u
  · have hh := Nat.mul_le_mul_left (3^21) hu2
    rw [hu]
    exact (by decide : 2^21*3^8 ≤ 3^21*2).trans hh
  have x3 : x = 3^21 := by
    have : u=1 := by
      by_contra hz
      have h0 : u=0 := by omega
      simp [h0] at hu
      omega
    simpa [this] using hu
  have hqa : ¬3 ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpc (Nat.coprime_self_add_right.mpr hab)
  have hqb : ¬3 ∣ B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpc (Nat.coprime_add_self_right.mpr hab.symm)
  have hC : 0 < A+B := by omega
  have fx := congrArg (fun m : ℕ => m.factorization 3) h1
  have fy := congrArg (fun m : ℕ => m.factorization 3) h2
  have fz := congrArg (fun m : ℕ => m.factorization 3) h3
  simp only [x3,Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hC.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hqa,Nat.factorization_eq_zero_of_not_dvd hqb,hval,zero_add] at fx fy fz
  have hypos : 0 < y := by by_contra h; simp [show y=0 by omega] at h2; omega
  have hzpos : 0 < z := by by_contra h; simp [show z=0 by omega] at h3; omega
  obtain ⟨b,hby⟩ := (hp.pow_dvd_iff_le_factorization hypos.ne').mpr (show 18 ≤ y.factorization 3 by omega)
  obtain ⟨d,hdz⟩ := (hp.pow_dvd_iff_le_factorization hzpos.ne').mpr (show 16 ≤ z.factorization 3 by omega)
  have total : x^6+y^7=z^8 := by rw [h1,h2,←Nat.add_mul,←h3]
  rw [x3,hby,hdz,mul_pow,mul_pow] at total
  norm_num at total
  exfalso
  exact no_seventh_plus_one (b:=b) (d:=d) (by omega)

private theorem half_exponent_dvd {n u : ℕ} (he : n%2=0) (h : n+2 ∣ n*u) :
    (n+2)/2 ∣ u := by
  have hboth : n+2 ∣ n*u+2*u := by rw [← Nat.add_mul]; exact dvd_mul_right _ _
  have htwo := (Nat.dvd_add_iff_right h).mpr hboth
  have hh : n+2=2*((n+2)/2) := by omega
  rw [hh] at htwo
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) htwo

/-- The exponent in the normalized second summand is congruent to the exponent in x. -/
theorem bprime_residue {n x y z g A B q : ℕ} (he : n%2=0)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hq : q.Prime) (hqb : q ∣ B) :
    B.factorization q % (n+1) = x.factorization q % (n+1) ∧ (n+2)/2 ∣ x.factorization q := by
  have hqa : ¬q ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqb hab
  have hqc : ¬q ∣ A+B := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqb h (Nat.coprime_add_self_right.mpr hab.symm)
  have hC : A+B≠0 := by omega
  have fx := congrArg (fun v : ℕ => v.factorization q) h1
  have fy := congrArg (fun v : ℕ => v.factorization q) h2
  have fz := congrArg (fun v : ℕ => v.factorization q) h3
  simp only [Nat.factorization_pow,Nat.factorization_mul hA.ne' hg.ne',Nat.factorization_mul hB.ne' hg.ne',
    Nat.factorization_mul hC hg.ne',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hqa,Nat.factorization_eq_zero_of_not_dvd hqc,zero_add] at fx fy fz
  rw [←fx] at fy fz
  have veq : B.factorization q + (n+1)*x.factorization q = x.factorization q +(n+1)*y.factorization q := by
    rw [fy]; ring
  have vmod := congrArg (·%(n+1)) veq
  exact ⟨by simpa using vmod,half_exponent_dvd he ⟨_,fz.symm⟩⟩

private theorem residue_cost {n k x q u b : ℕ} (hn : 1 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hbin : 2^k ∣ x) (hq : q.Prime) (hne : 2≠q)
    (hpow : q^u ∣ x) (hr : b%(n+1)=u%(n+1)) (hhalf : (n+2)/2 ∣ u) :
    b%(n+1)=0 ∨ (b%(n+1)=(n+2)/2 ∧ q < 9 ∧ q^((n+2)/2) ∣ x) := by
  let s := (n+2)/2
  have hs : 2*s=n+2 := by dsimp [s]; omega
  have hq3 : 3 ≤ q := by have:=hq.two_le; omega
  have prod (r : ℕ) (hr : r ≤ u) : 2^k*q^r ≤ x := by
    have cp := (Nat.coprime_primes Nat.prime_two hq).mpr hne
    exact Nat.le_of_dvd hx ((Nat.Coprime.pow k r cp).mul_dvd_of_dvd_of_dvd hbin
      ((pow_dvd_pow q hr).trans hpow))
  have ul : u < n+2 := by
    by_contra h
    have lo := prod (n+2) (by omega)
    have cmp := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left hq3 (n+2))
    omega
  obtain ⟨z,hz⟩ := hhalf
  change u=s*z at hz
  by_cases zero : z=0
  · left; simpa [hz,zero] using hr
  have one : z=1 := by
    by_contra h
    have lo := Nat.mul_le_mul_left s (by omega : 2 ≤ z)
    rw [Nat.mul_comm s 2,hs,←hz] at lo
    omega
  have us : u=s := by simpa [one] using hz
  have qsmall : q < 9 := by
    by_contra h
    have cmp := Nat.pow_le_pow_left (by omega : 9 ≤ q) s
    have id : 9^s=3^(n+2) := by rw [←hs,pow_mul]; rfl
    rw [id] at cmp
    have := Nat.mul_le_mul_left (2^k) cmp
    have := prod s (by omega)
    omega
  exact Or.inr ⟨hr.trans (by rw [us,Nat.mod_eq_of_lt (by omega)]),qsmall,by simpa only [us] using hpow⟩

/-- Below the proposed bound, a nonzero exponent residue at an odd prime of B
has the only possible half-index value and costs that entire prime power in x. -/
theorem bprime_small {n k x y z g A B q : ℕ} (hn : 1 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hbin : 2^k∣x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hq : q.Prime) (hne : 2≠q) :
    B.factorization q%(n+1)=0 ∨
    (B.factorization q%(n+1)=(n+2)/2 ∧ q < 9 ∧ q^((n+2)/2) ∣ x) := by
  by_cases hb : q∣B
  · obtain ⟨hr,hh⟩ := bprime_residue he hg hA hB hab h1 h2 h3 hq hb
    exact residue_cost hn he hx hbad hbin hq hne ((hq.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl) hr hh
  · left; simp [Nat.factorization_eq_zero_of_not_dvd hb]

/-- Two distinct odd primes cannot both incur a half-index power below the bound. -/
theorem half_cost_unique {n k x p q : ℕ} (he : n%2=0) (hx : 0 < x) (hbad : x < 2^k*3^(n+2))
    (hbin : 2^k∣x) (hp : p.Prime) (hq : q.Prime) (hp2 : 2≠p) (hq2 : 2≠q)
    (hpx : p^((n+2)/2)∣x) (hqx : q^((n+2)/2)∣x) : p=q := by
  by_contra neq
  let s := (n+2)/2
  have hh : 2*s=n+2 := by dsimp [s]; omega
  have cop := (Nat.coprime_primes hp hq).mpr neq
  have pq : (p*q)^s∣x := by rw [mul_pow]; exact (Nat.Coprime.pow s s cop).mul_dvd_of_dvd_of_dvd hpx hqx
  have cp : Nat.Coprime 2 (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr hp2,(Nat.coprime_primes Nat.prime_two hq).mpr hq2⟩
  have lo := Nat.le_of_dvd hx ((Nat.Coprime.pow k s cp).mul_dvd_of_dvd_of_dvd hbin pq)
  have cmp : 9 ≤ p*q := Nat.mul_le_mul (by have:=hp.two_le; omega : 3 ≤ p) (by have:=hq.two_le; omega : 3 ≤ q)
  have c := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left cmp s)
  have id : 9^s=3^(n+2) := by rw [←hh,pow_mul]; rfl
  rw [id] at c
  omega

private theorem no_gap_two {u v n : ℕ} (hn : 2 ≤ n) (hu : 0 < u) (he : u^n+2=v^n) : False := by
  have hv : u+1 ≤ v := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : v ≤ u) n
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a : u^2+3 ≤ (u+1)^2 := by nlinarith
  have b := Nat.pow_le_pow_left (by omega : u ≤ u+1) k
  have c := Nat.mul_le_mul a b
  rw [Nat.add_mul] at c
  have hp := Nat.pow_pos hu (n:=k)
  have hlast := Nat.pow_le_pow_left hv (2+k)
  rw [pow_add] at he
  rw [pow_add,pow_add] at hlast
  rw [pow_add] at he
  omega

private theorem even_square_quot {n x z C : ℕ} (he : n%2=0) (hx : 0 < x) (h : z^(n+2)=C*x^n) :
    ∃ t, C=t^2 := by
  let u := x^(n/2)
  let w := z^((n+2)/2)
  have hu : 0 < u := pow_pos hx _
  have xx : x^n=u^2 := by dsimp [u]; rw [←pow_mul]; congr 1; omega
  have zz : z^(n+2)=w^2 := by dsimp [w]; rw [←pow_mul]; congr 1; omega
  rw [xx,zz] at h
  have dw : u^2 ∣ w^2 := ⟨C, h.trans (Nat.mul_comm _ _)⟩
  obtain ⟨r,hr⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dw
  refine ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) ?_⟩
  simpa [hr,mul_pow,Nat.mul_comm] using h.symm

private theorem no_even_square_succ_pow {v t n : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (he : t%2=0)
    (eq : v^n+1=t^2) : False := by
  let a := t-1
  have at1 : a+1=t := by dsimp [a]; omega
  have oa : Odd a := ⟨a/2,by omega⟩
  have hc : a.Coprime (t+1) := by rw [show t+1=a+2 by omega]; exact Nat.coprime_self_add_right.mpr oa.coprime_two_right
  have prod : a*(t+1)=v^n := by
    have key : a*(t+1)+1=t^2 := by rw [←at1]; ring
    omega
  have unit1 : IsUnit (gcd a (t+1)) := by rw [gcd_eq_nat_gcd,hc.gcd_eq_one]; exact isUnit_one
  have unit2 : IsUnit (gcd (t+1) a) := by rw [gcd_comm]; exact unit1
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow unit1 prod
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow unit2 ((Nat.mul_comm (t+1) a).trans prod)
  have rp : 0 < r := by
    by_contra hh
    have := show r=0 by omega
    simp [this,show n≠0 by omega] at hr
    omega
  apply no_gap_two (u:=r) (v:=s) hn rp
  omega

private theorem three_support_bound {n k x y z g A B : ℕ} (hn : 2 ≤ n) (he : n%2=0)
    (hx : 0 < x) (_hB : 0 < B) (hab : A.Coprime B)
    (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (h2C : 2∣A+B) (h3C : 3∣A+B) (hbin : 2^k∣x) (htri : 3^(n+1)∣x) :
    2^k*3^(n+2) ≤ x := by
  by_contra hbad
  have both := (Nat.Coprime.pow k (n+1) (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd hbin htri
  obtain ⟨r,hr⟩ := both
  have lt : r < 3 := by
    by_contra h
    have hh := Nat.mul_le_mul_left (2^k*3^(n+1)) (by omega : 3 ≤ r)
    rw [←hr] at hh
    rw [pow_succ 3 (n+1),←Nat.mul_assoc] at hbad
    omega
  have rpos : 0 < r := by by_contra h; simp [show r=0 by omega] at hr; omega
  have cs (v : ℕ) (hv : v.Coprime (A+B)) : v.Coprime x := by
    have c2 := hv.coprime_dvd_right h2C
    have c3 := hv.coprime_dvd_right h3C
    have cr : v.Coprime r := by
      rcases (show r=1 ∨ r=2 by omega) with h|h
      · simp [h]
      · simpa [h] using c2
    rw [hr]
    exact ((c2.pow_right _).mul_right (c3.pow_right _)).mul_right cr
  have hAc := cs A (Nat.coprime_self_add_right.mpr hab)
  have hBc := cs B (Nat.coprime_add_self_right.mpr hab.symm)
  have ha : A=1 := (hAc.pow_right n).eq_one_of_dvd ⟨g,h1⟩
  have xg : x^n=g := by simpa [ha] using h1
  have hBg : B.Coprime g := xg ▸ hBc.pow_right n
  have hbunit : IsUnit (gcd B g) := by rw [gcd_eq_nat_gcd,hBg.gcd_eq_one]; exact isUnit_one
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow hbunit h2.symm
  obtain ⟨t,ht⟩ := even_square_quot he hx (by simpa [xg] using h3)
  have eq : b^(n+1)+1=t^2 := by omega
  have tpos : 2 ≤ t := by
    by_contra h
    rcases (show t=0 ∨ t=1 by omega) with htt|htt <;> simp [htt] at ht <;> omega
  have et : t%2=0 := by
    have ez := Nat.mod_eq_zero_of_dvd h2C
    rw [ht,Nat.pow_mod] at ez
    by_contra h; simp [show t%2=1 by omega] at ez
  exact no_even_square_succ_pow (by omega : 2 ≤ n+1) tpos et eq

/-- When the normalized sum is even, an odd prime common to it and x forces the full bound. -/
theorem common_odd_sum_bound {n k x y z g A B q : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (h2C : 2∣A+B) (hbin : 2^k∣x) (hq : q.Prime) (hne : 2≠q) (hqc : q∣A+B) (hqx : q∣x) :
    2^k*3^(n+2) ≤ x := by
  have hqa : ¬q∣A := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqc (Nat.coprime_self_add_right.mpr hab)
  have hqb : ¬q∣B := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqc (Nat.coprime_add_self_right.mpr hab.symm)
  have fx := congrArg (fun v : ℕ => v.factorization q) h1
  have fy := congrArg (fun v : ℕ => v.factorization q) h2
  simp only [Nat.factorization_pow,Nat.factorization_mul hA.ne' hg.ne',Nat.factorization_mul hB.ne' hg.ne',
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hqa,
    Nat.factorization_eq_zero_of_not_dvd hqb,zero_add] at fx fy
  have hd : n+1∣x.factorization q := (show (n+1).Coprime n by simp).dvd_of_dvd_mul_left
    ⟨y.factorization q,fx.trans fy.symm⟩
  have powdiv := (hq.pow_dvd_iff_le_factorization hx.ne').mpr
    (Nat.le_of_dvd (hq.factorization_pos_of_dvd hx.ne' hqx) hd)
  by_cases hq3 : q=3
  · subst q; exact three_support_bound hn he hx hB hab h1 h2 h3 h2C hqc hbin powdiv
  have h5 : 5 ≤ q := by
    by_contra h
    have eq : q=4 := by have:=hq.two_le; omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ hq)
  have cp := Nat.Coprime.pow k (n+1) ((Nat.coprime_primes Nat.prime_two hq).mpr hne)
  have lo := Nat.le_of_dvd hx (cp.mul_dvd_of_dvd_of_dvd hbin powdiv)
  apply le_trans _ lo
  apply Nat.mul_le_mul_left
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  calc 3^(n+2) = 3^4*3^r := by rw [show n+2=4+r by omega,pow_add]
       _ ≤ q^3*q^r := Nat.mul_le_mul ((by decide : 3^4 ≤ 5^3).trans (Nat.pow_le_pow_left h5 3))
           (Nat.pow_le_pow_left (by omega) r)
       _ = q^(n+1) := by rw [show n+1=3+r by omega,pow_add]

private theorem floor_root (B m : ℕ) : ∃ b : ℕ, 0 < b ∧ ∀p, b.factorization p = B.factorization p/m := by
  let f := B.factorization.mapRange (· / m) (Nat.zero_div m)
  let b := f.prod (· ^ ·)
  refine ⟨b,?_,?_⟩
  · apply Finset.prod_pos
    intro q hq
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hq)).pos _
  · intro p
    have prime (q) (h : q∈f.support) : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange h)
    dsimp [b]
    rw [Nat.prod_pow_factorization_eq_self prime]
    simp [f]

private theorem A_shape {n k x y z g A B : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hx2 : 2^k∣x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hc2 : 2∣A+B) : ∃ a : ℕ, A=a^n ∧ a∣x := by
  have hsum : 0 < A+B := by omega
  have hcop : A.Coprime g := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpg
    have hneq : (2:ℕ)≠p := fun eq => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa (eq ▸ hc2) (Nat.coprime_self_add_right.mpr hab)
    have hpb : ¬p∣B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa h hab
    have hpc : ¬p∣A+B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa h (Nat.coprime_self_add_right.mpr hab)
    have fx := congrArg (fun v : ℕ => v.factorization p) h1
    have fy := congrArg (fun v : ℕ => v.factorization p) h2
    have fz := congrArg (fun v : ℕ => v.factorization p) h3
    simp only [Nat.factorization_pow,Nat.factorization_mul hA.ne' hg.ne',Nat.factorization_mul hB.ne' hg.ne',
      Nat.factorization_mul hsum.ne' hg.ne',Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hpb,Nat.factorization_eq_zero_of_not_dvd hpc,zero_add] at fx fy fz
    have both := (show (n+1).Coprime (n+2) by simp [show n+2=n+1+1 by omega]).mul_dvd_of_dvd_of_dvd
      (show n+1∣g.factorization p from ⟨_,fy.symm⟩) (show n+2∣g.factorization p from ⟨_,fz.symm⟩)
    have vg := Nat.le_of_dvd (hp.factorization_pos_of_dvd hg.ne' hpg) both
    have vx : n+2 ≤ x.factorization p := by
      by_contra h
      have ub := Nat.mul_le_mul_left n (by omega : x.factorization p ≤ n+1)
      nlinarith
    have dvd := (hp.pow_dvd_iff_le_factorization hx.ne').mpr vx
    have bin := ((Nat.Coprime.pow k (n+2) ((Nat.coprime_primes Nat.prime_two hp).mpr hneq)).mul_dvd_of_dvd_of_dvd hx2 dvd)
    have cmp := Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (by have:=hp.two_le; omega : 3 ≤ p) (n+2))
    exact (not_le_of_gt hbad) (cmp.trans (Nat.le_of_dvd hx bin))
  have unit : IsUnit (gcd A g) := by rw [gcd_eq_nat_gcd,hcop.gcd_eq_one]; exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow unit h1.symm
  exact ⟨a,ha,(Nat.pow_dvd_pow_iff (by omega : n≠0)).mp ⟨g,ha ▸ h1⟩⟩

private theorem C_shape {n k x y z g A B : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hx2 : 2^k∣x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hv2 : (A+B).factorization 2=2) : ∃ c : ℕ, A+B=4*c^(n+2) := by
  have hC : 0 < A+B := by omega
  have twoC : 2∣A+B := by by_contra hf; have := Nat.factorization_eq_zero_of_not_dvd hf; omega
  obtain ⟨c,cp,cf⟩ := floor_root (A+B) (n+2)
  refine ⟨c, Nat.eq_of_factorization_eq hC.ne' (by positivity) ?_⟩
  intro q
  rw [Nat.factorization_mul (by decide : (4:ℕ)≠0) (pow_ne_zero _ cp.ne'),Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,cf]
  by_cases hq2 : q=2
  · subst q
    rw [show (Nat.factorization 4) 2=2 by decide +kernel]
    change (A+B).factorization 2=2+(n+2)*((A+B).factorization 2/(n+2))
    change (A+B).factorization 2=2 at hv2
    rw [hv2,Nat.div_eq_of_lt (by omega)]
    simp
  have four : Nat.factorization 4 q=0 := by
    rw [show (4:ℕ)=2^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.Prime.factorization Nat.prime_two]
    simp [hq2]
  rw [four,zero_add]
  by_cases hq : Nat.Prime q
  · by_cases hqc : q∣A+B
    · have hqx : ¬q∣x := fun h => (not_le_of_gt hbad)
        (common_odd_sum_bound hn he hx hg hA hB hab h1 h2 h3 twoC hx2 hq (Ne.symm hq2) hqc h)
      have hqa : ¬q∣A := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqc (Nat.coprime_self_add_right.mpr hab)
      have fx := congrArg (fun v : ℕ => v.factorization q) h1
      have fz := congrArg (fun v : ℕ => v.factorization q) h3
      simp only [Nat.factorization_pow,Nat.factorization_mul hA.ne' hg.ne',Nat.factorization_mul hC.ne' hg.ne',
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hqx,
        Nat.factorization_eq_zero_of_not_dvd hqa,zero_add,mul_zero] at fx fz
      have hd : n+2∣(A+B).factorization q := ⟨z.factorization q,by omega⟩
      exact (Nat.mul_div_cancel' hd).symm
    · simp [Nat.factorization_eq_zero_of_not_dvd hqc]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

private theorem B_shape {n k x y z g A B : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hx2 : 2^k∣x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hc2 : 2∣A+B) : ∃ d b : ℕ, (d=1 ∨ d=3 ∨ d=5 ∨ d=7) ∧ B=d^((n+2)/2)*b^(n+1) ∧ d^((n+2)/2) ∣ x := by
  let s := (n+2)/2
  let m := n+1
  obtain ⟨b, bp, bf⟩ := floor_root B m
  have assemble (d : ℕ) (dp : 0 < d) (h : ∀p, s*d.factorization p=B.factorization p%m) : B=d^s*b^m := by
    apply Nat.eq_of_factorization_eq hB.ne' (by positivity)
    intro p
    rw [Nat.factorization_mul (pow_ne_zero _ dp.ne') (pow_ne_zero _ bp.ne'),
      Nat.factorization_pow,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,h,bf,Nat.mod_add_div]
  have zero2 : B.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => Nat.not_coprime_of_dvd_of_dvd Nat.prime_two.one_lt h hc2 (Nat.coprime_add_self_right.mpr hab.symm))
  have cost (p : ℕ) (hp : p.Prime) (h2p : 2≠p) (hr : B.factorization p%m≠0) :
      B.factorization p%m=s ∧ p < 9 ∧ p^s∣x :=
    (bprime_small (by omega) he hx hbad hx2 hg hA hB hab h1 h2 h3 hp h2p).resolve_left hr
  by_cases ex : ∃ p : ℕ, B.factorization p%m≠0
  · obtain ⟨p,hr⟩ := ex
    have hp : p.Prime := by by_contra hf; simp [Nat.factorization_eq_zero_of_not_prime _ hf] at hr
    have h2p : 2≠p := by rintro rfl; simp [zero2] at hr
    obtain ⟨hpr,pl,px⟩ := cost p hp h2p hr
    have ps : p=3 ∨ p=5 ∨ p=7 := by
      have h4 : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
      have h6 : p≠6 := fun eq => (by decide : ¬Nat.Prime 6) (eq ▸ hp)
      have h8 : p≠8 := fun eq => (by decide : ¬Nat.Prime 8) (eq ▸ hp)
      have := hp.two_le
      omega
    refine ⟨p,b, Or.inr ps,assemble p hp.pos ?_,px⟩
    intro q
    by_cases eq : q=p
    · subst q; rw [hp.factorization_self,Nat.mul_one,hpr]
    rw [hp.factorization,Finsupp.single_eq_of_ne eq,Nat.mul_zero]
    by_contra hf
    have hrq : B.factorization q%m≠0 := Ne.symm hf
    have hq : q.Prime := by by_contra h; simp [Nat.factorization_eq_zero_of_not_prime _ h] at hrq
    have h2q : 2≠q := by rintro rfl; simp [zero2] at hrq
    exact eq (half_cost_unique he hx hbad hx2 hq hp h2q h2p (cost q hq h2q hrq).2.2 px)
  · refine ⟨1,b,Or.inl rfl,assemble 1 (by decide) ?_,by simp⟩
    intro q
    have hq : B.factorization q%m=0 := by by_contra hf; exact ex ⟨q,hf⟩
    simp [hq]

/-- Every subthreshold solution with a normalized denominator of 2-adic valuation two
has the stated perfect-power shapes and one of four possible coefficients. -/
theorem even_twos_shape {n k x y z g A B : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hx : 0 < x)
    (hbad : x < 2^k*3^(n+2)) (hx2 : 2^k∣x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hv2 : (A+B).factorization 2=2) : ∃ a b c d : ℕ,
    (d=1 ∨ d=3 ∨ d=5 ∨ d=7) ∧ A=a^n ∧ B=d^((n+2)/2)*b^(n+1) ∧ A+B=4*c^(n+2) ∧
    a*d^((n+2)/2) < 3^(n+2) := by
  have hc2 : 2∣A+B := by by_contra hf; have := Nat.factorization_eq_zero_of_not_dvd hf; omega
  obtain ⟨a,aa,ax⟩ := A_shape (by omega) hx hbad hx2 hg hA hB hab h1 h2 h3 hc2
  obtain ⟨d,b,ds,bb,dx⟩ := B_shape hn he hx hbad hx2 hg hA hB hab h1 h2 h3 hc2
  obtain ⟨c,cc⟩ := C_shape hn he hx hbad hx2 hg hA hB hab h1 h2 h3 hv2
  let s := (n+2)/2
  have da : a∣A := aa ▸ dvd_pow_self a (by omega : n≠0)
  have db : d^s∣B := ⟨_,bb⟩
  have acop : a.Coprime (d^s) := (hab.coprime_dvd_left da).coprime_dvd_right db
  have abdiv := acop.mul_dvd_of_dvd_of_dvd ax dx
  have a2 : a.Coprime 2 := (((Nat.coprime_self_add_right.mpr hab).coprime_dvd_right hc2).coprime_dvd_left da)
  have b2 : (d^s).Coprime 2 := (((Nat.coprime_add_self_right.mpr hab.symm).coprime_dvd_right hc2).coprime_dvd_left db)
  have prod := ((a2.symm.mul_right b2.symm).pow_left k).mul_dvd_of_dvd_of_dvd hx2 abdiv
  have lt := (Nat.le_of_dvd hx prod).trans_lt hbad
  exact ⟨a,b,c,d,ds,aa,bb,cc, Nat.lt_of_mul_lt_mul_left lt⟩

/-- In the pure-power case the normalized numerator root is at least three. -/
theorem pure_root_three {n a b c : ℕ} (hn : 2 ≤ n) (he : n%2=0)
    (ha : 0 < a^n) (hab : (a^n).Coprime (b^(n+1)))
    (eq : a^n+b^(n+1)=4*c^(n+2)) : 3 ≤ a := by
  by_contra h
  have az : a≠0 := by intro hz; simp [hz,show n≠0 by omega] at ha
  rcases (show a=1 ∨ a=2 by omega) with h1|h2
  · subst a
    let t := 2*c^((n+2)/2)
    have sq : b^(n+1)+1=t^2 := by
      have e : (n+2)/2*2=n+2 := by omega
      dsimp only [t]
      rw [mul_pow,←pow_mul,e]
      simpa only [one_pow,Nat.add_comm,show (2:ℕ)^2=4 by decide] using eq
    have cp : 0 < c := by
      by_contra hh
      simp [show c=0 by omega] at eq
    have tp := Nat.pow_pos cp (n:=(n+2)/2)
    exact no_even_square_succ_pow (by omega : 2 ≤ n+1) (by dsimp [t]; omega)
      (by dsimp [t]; omega) sq
  · subst a
    have h2A := dvd_pow_self 2 (by omega : n≠0)
    have h2C : 2∣2^n+b^(n+1) := eq ▸ ⟨2*c^(n+2),by ring⟩
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h2A
      ((Nat.dvd_add_iff_right h2A).mpr h2C) hab

set_option maxHeartbeats 3000000 in
private theorem small_sevens {r v : ℕ} (hr : 0 < r) (hv : r < v) (hs : v < 78) :
    (r^7+v^7).sqrt^2 ≠ r^7+v^7 := by
  have table : ∀ i j : Fin 78, 0 < i.val → i.val < j.val →
      (i.val^7+j.val^7).sqrt^2 ≠ i.val^7+j.val^7 := by
    intro i
    fin_cases i <;> decide +kernel
  exact table ⟨r,by omega⟩ ⟨v,hs⟩ hr hv

/-- At index six the coefficient one in the normalized power equation is impossible. -/
theorem six_no_one {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : (a^6).Coprime (b^7))
    (heq : a^6+b^7=4*c^8) (hsize : a < 3^8) : False := by
  let t := 2*c^4
  let u := a^3
  have ut : u^2 + b^7 = t^2 := by dsimp [u,t]; nlinarith only [heq]
  have up : 0 < u := pow_pos ha _
  have bp := pow_pos hb 7
  have ult : u < t := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : t ≤ u) 2
    omega
  let l := t-u
  let h := t+u
  have lhs : l+u=t := by dsimp [l]; omega
  have hin : h=l+2*u := by dsimp [h]; omega
  have factors : l*h=b^7 := by rw [hin]; nlinarith only [ut,lhs,congrArg (·^2) lhs]
  have ldiv : l∣b^7 := ⟨h,factors.symm⟩
  have no_two : ¬ 2 ∣ b^7 := by
    intro ht
    have ht' : 2 ∣ a^6+b^7 := heq ▸ ⟨2*c^8,by ring⟩
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ((Nat.dvd_add_iff_left ht).mpr ht') ht hc
  have cop : l.Coprime h := by
    apply Nat.coprime_of_dvd
    intro p hp pl ph
    have pb := dvd_trans pl ldiv
    have ptwo : ¬p∣2 := by
      intro h'
      rcases (Nat.dvd_prime Nat.prime_two).mp h' with he|he
      · exact hp.ne_one he
      · exact no_two (he ▸ pb)
    have pdiff := (Nat.dvd_add_iff_right pl).mpr (hin ▸ ph)
    have pu := (hp.dvd_mul.mp pdiff).resolve_left ptwo
    have pa : p∣a^6 := (show u^2=a^6 by dsimp [u];ring) ▸ pu.trans (dvd_pow_self _ (by decide : 2≠0))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt pa pb hc
  have unitl : IsUnit (gcd l h) := by rw [gcd_eq_nat_gcd,cop.gcd_eq_one]; exact isUnit_one
  have unith : IsUnit (gcd h l) := by rw [gcd_comm]; exact unitl
  obtain ⟨r,rr⟩ := exists_eq_pow_of_mul_eq_pow unitl factors
  obtain ⟨v,vv⟩ := exists_eq_pow_of_mul_eq_pow unith ((Nat.mul_comm _ _).trans factors)
  have lp : 0 < l := by omega
  have rp : 0 < r := by by_contra hh; simp [show r=0 by omega] at rr; omega
  have rv : r < v := by
    by_contra hh
    have := Nat.pow_le_pow_left (by omega : v ≤ r) 7
    omega
  have delta : v^7=r^7+2*a^3 := by dsimp [u] at hin; omega
  have ah := Nat.pow_le_pow_left (show a ≤ 6560 by norm_num at hsize; omega) 3
  have diff : r^7+7*r^6 ≤ (r+1)^7 := by ring_nf; omega
  have mon := Nat.pow_le_pow_left (by omega : r+1 ≤ v) 7
  have rb : r < 70 := by
    by_contra hh
    have low := Nat.pow_le_pow_left (by omega : 70 ≤ r) 6
    norm_num at low ah
    omega
  have vb : v < 78 := by
    by_contra hh
    have low := Nat.pow_le_pow_left (by omega : 78 ≤ v) 7
    have high := Nat.pow_le_pow_left (by omega : r ≤ 69) 7
    norm_num at low high ah
    omega
  have sq : r^7+v^7=(2*c^2)^2 := by rw [←rr,←vv,hin]; dsimp [t] at lhs; nlinarith only [lhs]
  apply small_sevens rp rv vb
  rw [sq,Nat.sqrt_eq']

private theorem odd_power_root {n a B c : ℕ} (hn : n≠0)
    (hc : (a^n).Coprime B) (eq : a^n+B=4*c) : ¬2∣a := by
  intro h
  have ha := h.trans (dvd_pow_self _ hn)
  have hs : 2∣a^n+B := eq ▸ ⟨2*c,by ring⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ha ((Nat.dvd_add_iff_right ha).mpr hs) hc

private theorem six_no_seven {a b c : ℕ} (hp : 0 < a) (hs : a*7^4 < 3^8)
    (hc : (a^6).Coprime (7^4*b^7)) (eq : a^6+7^4*b^7=4*c^8) : False := by
  have odd := odd_power_root (by decide : 6≠0) hc eq
  have ne : a≠2 := fun h => odd (by rw [h])
  norm_num at hs
  obtain rfl : a=1 := by omega
  have test : ∀ i j : Fin 29, (1+7^4*((i.val^7)%29))%29 ≠ (4*((j.val^8)%29))%29 := by
    decide +kernel
  have key := congrArg (·%29) eq
  change (1^6+7^4*b^7)%29=(4*c^8)%29 at key
  rw [Nat.add_mod,Nat.mul_mod (7^4),Nat.mul_mod 4,Nat.pow_mod b,Nat.pow_mod c] at key
  apply test ⟨b%29,by omega⟩ ⟨c%29,by omega⟩
  simpa [Nat.add_mod,Nat.mul_mod] using key

private theorem six_five_roots {a b c : ℕ} (hs : a*5^4 < 3^8)
    (hc : (a^6).Coprime (5^4*b^7)) (eq : a^6+5^4*b^7=4*c^8) : a=3 ∨ a=7 := by
  have odd := odd_power_root (by decide : 6≠0) hc eq
  norm_num at hs
  have key := congrArg (·%5) eq
  change (a^6+5^4*b^7)%5=(4*c^8)%5 at key
  rw [Nat.add_mod,Nat.mul_mod (5^4),Nat.mul_mod 4,Nat.pow_mod c] at key
  norm_num at key
  have ne : a≠5 := by
    rintro rfl
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) (dvd_pow_self _ (by decide : 6≠0))
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 4≠0)) _) hc
  have test : ∀ i : Fin 11, ∀ j : Fin 5, ¬2∣i.val → i.val≠5 → i.val^6%5=4*j.val^8%5 →
      i.val=3 ∨ i.val=7 := by decide +kernel
  apply test ⟨a,by omega⟩ ⟨c%5,by omega⟩ odd ne
  exact key

/-- For even n the normalized numerator A has even valuation at each prime. -/
theorem numerator_even {n x z g A B p : ℕ} (he : n % 2 = 0)
    (hg : 0 < g) (hA : 0 < A) (hab : A.Coprime B)
    (h1 : x ^ n = A*g) (h3 : z ^ (n+2) = (A+B)*g)
    (hp : p.Prime) (hpA : p ∣ A) : A.factorization p % 2 = 0 := by
  have hAC := Nat.coprime_self_add_right.mpr hab
  have hpc : ¬p ∣ A+B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpA h hAC
  have fx := congrArg (fun m : ℕ => m.factorization p) h1
  have fz := congrArg (fun m : ℕ => m.factorization p) h3
  have hC : A+B ≠ 0 := by omega
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hC hg.ne', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpc, zero_add] at fx fz
  have hg2 := congrArg (· % 2) fz.symm
  have ha2 := congrArg (· % 2) fx.symm
  simp [Nat.mul_mod, he] at hg2
  simpa [Nat.mul_mod, Nat.add_mod, he, hg2] using ha2

/-- Odd indices. It suffices to consider normalized sums for which every prime occurs
at least three times. Even exponents through n+1 and small exponents at odd primes
are excluded as well. -/
def H1 : Prop := ∀ n x y z g A B : ℕ, 4 < n → n % 2 = 1 →
    0 < x → 0 < y → 0 < z → 0 < g → 0 < A → 0 < B → A.Coprime B →
    x ^ n = A*g → y ^ (n+1) = B*g → z ^ (n+2) = (A+B)*g →
    (∀ p : ℕ, p.Prime → p ∣ A+B →
      3 ≤ (A+B).factorization p ∧
      ((A+B).factorization p % 2 = 0 → n+1 < (A+B).factorization p) ∧
      (3 ≤ p → n+4 < 3*((A+B).factorization p))) →
    2^((n+1)^2/2) ≤ x

/-- Even indices. Both normalized outer terms have even prime exponents.
No odd prime has exponent two in the normalized sum. When 2 has exponent two,
the additive triple has the following constrained perfect-power shape. -/
def H2 : Prop := ∀ n x y z g A B : ℕ, 4 < n → n % 2 = 0 →
    0 < x → 0 < y → 0 < z → 0 < g → 0 < A → 0 < B → A.Coprime B →
    x ^ n = A*g → y ^ (n+1) = B*g → z ^ (n+2) = (A+B)*g →
    (∀ p : ℕ, p.Prime → p ∣ A → A.factorization p % 2 = 0) →
    (∀ p : ℕ, p.Prime → p ∣ A+B →
      (A+B).factorization p % 2 = 0 ∧
      (3 ≤ p → (A+B).factorization p ≠ 2)) →
    ((A+B).factorization 2 = 2 → ∃ a b c d : ℕ,
      (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7) ∧ A = a^n ∧ B = d^((n+2)/2)*b^(n+1) ∧
      A+B = 4*c^(n+2) ∧ a*d^((n+2)/2) < 3^(n+2) ∧ (d=1 → 3 ≤ a) ∧
      (n=6 → d=3 ∨ (d=5 ∧ (a=3 ∨ a=7)))) →
    2^(n*(n+1)/2)*3^(n+2) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302174.main := by
  intro hodd heven n hn
  apply eq_of_lower n (by omega)
  intro x y z hx hy hz heq
  obtain ⟨g,A,B,hg,hA,hB,hab,h1,h2,h3⟩ := primitive_triple hx hy heq
  by_cases ho : n % 2 = 1
  · rw [if_pos ho]
    by_contra! hbad
    apply (Nat.not_le_of_gt hbad)
    apply hodd n x y z g A B hn ho hx hy hz hg hA hB hab h1 h2 h3
    intro p hp hpc
    let c := (A+B).factorization p
    have hcpos : 0 < c := hp.factorization_pos_of_dvd (by omega) hpc
    obtain ⟨t,j,hj,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab h1 h2 h3 hp hpc
    have exclude (hh : c=1 ∨ (c%2=0 ∧ c ≤ n+1) ∨ (3 ≤ p ∧ 3*c ≤ n+4)) : False :=
      (Nat.not_le_of_gt hbad) (odd_local_bound ho hp.two_le hj hv
        (Nat.le_of_dvd hx hd) hh)
    change 3 ≤ c ∧ (c%2 = 0 → n+1 < c) ∧ (3 ≤ p → n+4 < 3*c)
    refine ⟨?_,?_,?_⟩
    · by_contra! hs
      rcases (show c=1 ∨ c=2 by omega) with hc|hc
      · exact exclude (Or.inl hc)
      · exact exclude (Or.inr (Or.inl (by omega)))
    · intro hpar
      by_contra! hs
      exact exclude (Or.inr (Or.inl ⟨hpar,hs⟩))
    · intro hp3
      by_contra! hs
      exact exclude (Or.inr (Or.inr ⟨hp3,hs⟩))
  · rw [if_neg ho]
    have he : n%2=0 := by omega
    by_contra! hbad
    apply (Nat.not_le_of_gt hbad)
    apply heven n x y z g A B hn he hx hy hz hg hA hB hab h1 h2 h3
    · intro p hp hpA
      exact numerator_even he hg hA hab h1 h3 hp hpA
    · intro p hp hpC
      obtain ⟨t,j,_,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab h1 h2 h3 hp hpC
      constructor
      · have hm := congrArg (· % 2) hv
        simpa [Nat.add_mod, Nat.mul_mod, he] using hm
      · intro hp3 htwo
        rw [htwo] at hv
        by_cases hs : 8 ≤ n ∨ 5 ≤ p
        · exact (Nat.not_le_of_gt hbad) (even_local_bound
            (by omega) he hp3 hs hv (Nat.le_of_dvd hx hd))
        · have hn6 : n = 6 := by omega
          have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
          have hp' : p = 3 := by omega
          subst n
          subst p
          exact (Nat.not_le_of_gt hbad) (even_six_three hx hg hA hB hab h1 h2 h3 htwo)
    · intro htwo
      have hd2 : 2 ∣ A+B := by
        by_contra h
        rw [Nat.factorization_eq_zero_of_not_dvd h] at htwo
        omega
      obtain ⟨t,j,hj,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab
        h1 h2 h3 Nat.prime_two hd2
      rw [htwo] at hv
      have ht := Nat.le_mul_of_pos_right (n+2) hj
      have ht' : n ≤ 2*t := by omega
      have hmul := Nat.mul_le_mul_right (n+1) ht'
      have hK : n*(n+1)/2 ≤ (n+1)*t := by
        have hh : n*(n+1) ≤ 2*((n+1)*t) := by nlinarith [hmul]
        omega
      have hd' := dvd_trans (Nat.pow_dvd_pow 2 hK) hd
      obtain ⟨a,b,c,d,hs,ha,hb,hc,hu⟩ := even_twos_shape (by omega) he hx hbad hd' hg hA hB hab h1 h2 h3 htwo
      refine ⟨a,b,c,d,hs,ha,hb,hc,hu,?_,?_⟩
      · rintro rfl
        simp only [one_pow,one_mul] at hb
        rw [ha,hb] at hc hab
        exact pure_root_three (by omega) he (ha ▸ hA) hab hc
      · rintro rfl
        rw [ha,hb] at hc hab
        rw [ha] at hA
        rw [hb] at hB
        have ap : 0 < a := by by_contra h; simp [show a=0 by omega] at hA
        rcases hs with rfl|rfl|rfl|rfl
        · simp only [one_pow,one_mul,mul_one] at hB hab hc hu
          have bp : 0 < b := by by_contra h; simp [show b=0 by omega] at hB
          exact (six_no_one ap bp hab hc hu).elim
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl,six_five_roots hu hab hc⟩
        · exact (six_no_seven ap hu hab hc).elim

end OMA.R_oeis_a302174_R1
