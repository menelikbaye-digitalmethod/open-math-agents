import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
# Bounding only prime factors of odd multiplicity in the binary shift

Write `a = v₂(n)` and `F = 2^a+1`. The largest prime `r` of odd
multiplicity in `F` cannot have `r² ∣ a`: a square index produces a larger
prime of odd multiplicity. If `r ∣ a`, every new divisor of the geometric
quotient is greater than `r` and therefore has even valuation; the quotient
is exactly `r` times a square. Modulo three this forces `r ≡ 1 mod 3`.
This leaves the three bounds below. Primes of even multiplicity in `F`
need no bound. Once the squarefree part of `F` is bounded, negative Pell
descent bounds its power-of-two coordinate.

Credit: @meteorite6. The Pell contraction and bounded-root lemmas are from
@Aryan-Poonacha (PR 58763); the square-index argument is from @sobrien032
(PR 67581). The geometric quotient argument also uses the same prime-order
calculation as Alfred Melson's `fresh_prime` in the sibling reduction ending
in `H4.R1.H3.R3`. The dyadic congruence
generalizes @sobrien032's square-root argument (PR 52948).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R2

-- Multiplication by the inverse square of u + v sqrt D strictly contracts
-- the absolute first coordinate, and preserves divisibility by 2*u.
theorem contract {D u v x y : ℤ} (hD : 1 < D)
    (hu : 0 < u) (hv : 0 ≤ v) (hux : u < x) (hy : 0 ≤ y)
    (h₁ : D * v^2 = u^2 + 1) (h₂ : D * y^2 = x^2 + 1)
    (hd : 2*u ∣ x) :
    ∃ X Y : ℤ, |X| < x ∧ 2*u ∣ X ∧ D*Y^2 = X^2+1 := by
  let X := (2*u^2+1)*x - 2*D*u*v*y
  let Y := (2*u^2+1)*y - 2*u*v*x
  have hx : 0 < x := lt_trans hu hux
  have hleft : (u*x)^2 < (D*v*y)^2 := by
    calc
      (u*x)^2 < (u^2+1)*(x^2+1) := by nlinarith [sq_nonneg u, sq_nonneg x]
      _ = (D*v*y)^2 := by rw [← h₁, ← h₂]; ring
  have hlt : u*x < D*v*y := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ D*v*y by positivity) hh]
  have hright : (D*u*v*y)^2 < ((u^2+1)*x)^2 := by
    calc
      (D*u*v*y)^2 = u^2*(D*v^2)*(D*y^2) := by ring
      _ = u^2*(u^2+1)*(x^2+1) := by rw [h₁,h₂]
      _ < ((u^2+1)*x)^2 := by
        have hp : 0 < (u^2+1)*(x-u)*(x+u) := by
          exact mul_pos (mul_pos (by positivity) (by omega)) (by omega)
        nlinarith only [hp]
  have hgt : D*u*v*y < (u^2+1)*x := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ (u^2+1)*x by positivity) hh]
  refine ⟨X,Y, abs_lt.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · dsimp [X]
    linarith only [hgt]
  · dsimp [X]
    nlinarith only [mul_pos hu (sub_pos.mpr hlt)]
  · obtain ⟨k,hk⟩ := hd
    exact ⟨(2*u^2+1)*k - D*v*y, by dsimp [X]; rw [hk]; ring⟩
  · dsimp [X,Y]
    linear_combination ((2*u^2+1)^2-4*D*u^2*v^2)*h₂ - 4*u^2*h₁

private theorem no_multiple (D u v : ℕ) (hD : 1 < D) (hu : 0 < u)
    (h₁ : D*v^2 = u^2+1) (x : ℕ) :
    ∀ y : ℕ, 2*u ∣ x → D*y^2 = x^2+1 → False := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hd h₂
    have hx : x ≠ 0 := by
      rintro rfl
      have hem : D ∣ 1 := ⟨y^2, by simpa using h₂.symm⟩
      have := Nat.le_of_dvd (by decide : 0 < 1) hem
      omega
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
    obtain ⟨X,Y,hX,hdiv,hn⟩ := contract (D := (D:ℤ)) (u := (u:ℤ)) (v := (v:ℤ))
      (x := (x:ℤ)) (y := (y:ℤ)) (by exact_mod_cast hD) (by exact_mod_cast hu)
      (by positivity) (by exact_mod_cast (show u < x by omega)) (by positivity)
      (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast hd)
    have habs : (X.natAbs : ℤ) = |X| := Int.natCast_natAbs X
    have hx' : X.natAbs < x := by exact_mod_cast (habs ▸ hX : (X.natAbs : ℤ) < x)
    apply ih X.natAbs hx' Y.natAbs
    · simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
    · have hxx : (X.natAbs : ℤ)^2 = X^2 := by rw [Int.natCast_natAbs, sq_abs]
      have hyy : (Y.natAbs : ℤ)^2 = Y^2 := by rw [Int.natCast_natAbs, sq_abs]
      exact_mod_cast (show (D:ℤ)*(Y.natAbs : ℤ)^2 = (X.natAbs : ℤ)^2+1 by rw [hxx,hyy]; exact hn)

private theorem same_exponent {D j k v y : ℕ}
    (hj : D*v^2 = (2^j)^2+1) (hk : D*y^2 = (2^k)^2+1) : j = k := by
  have hD : 1 < D := by
    by_contra! h
    interval_cases D
    · simp at hj
    · simp only [one_mul] at hj
      have hp : 0 < (2:ℕ)^j := by positivity
      rcases le_or_gt v (2^j) with hl | hl
      · nlinarith [Nat.pow_le_pow_left hl 2]
      · have hz : 2^j+1 ≤ v := by omega
        nlinarith [Nat.pow_le_pow_left hz 2]
  have imp (a b t s : ℕ) (h : a < b) (h₁ : D*t^2=(2^a)^2+1)
      (h₂ : D*s^2=(2^b)^2+1) : False := by
    apply no_multiple D (2^a) t hD (by positivity) h₁ (2^b) s _ h₂
    rw [mul_comm, ← pow_succ]
    exact pow_dvd_pow 2 h
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (imp j k v y h hj hk)
  · exact h
  · exact False.elim (imp k j y v h hk hj)

theorem bounded_roots (B : ℕ) : ∃ M : ℕ, ∀ D ≤ B, ∀ k y : ℕ,
    D*y^2 = (2^k)^2+1 → k ≤ M := by
  induction B with
  | zero =>
    refine ⟨0, ?_⟩
    intro D h k y hk
    have hz : D = 0 := by omega
    simp [hz] at hk
  | succ B ih =>
    obtain ⟨M, hm⟩ := ih
    by_cases h : ∃ t z : ℕ, (B+1)*z^2=(2^t)^2+1
    · obtain ⟨t,z,hz⟩ := h
      refine ⟨max M t, ?_⟩
      intro D hD k y hy
      rcases Nat.lt_or_eq_of_le hD with hl | rfl
      · exact (hm D (by omega) k y hy).trans (le_max_left ..)
      · exact (same_exponent hy hz).le.trans (le_max_right ..)
    · refine ⟨M, ?_⟩
      intro D hD k y hy
      rcases Nat.lt_or_eq_of_le hD with hl | rfl
      · exact hm D (by omega) k y hy
      · exact (h ⟨k,y,hy⟩).elim

theorem split_square (s B : ℕ) (hs : s ≠ 0)
    (good : ∀ q ∈ s.primeFactors, s.factorization q % 2 = 1 → q ≤ B) :
    ∃ D ≤ B.factorial, ∃ y : ℕ, D*y^2 = s := by
  classical
  let P := s.primeFactors
  let O := P.filter (fun q => s.factorization q % 2 = 1)
  let D := ∏ q ∈ O, q
  let y := ∏ q ∈ P, q^(s.factorization q/2)
  have hsO : O ⊆ Finset.Ico 1 (B+1) := by
    intro q hq
    obtain ⟨hq1,ho⟩ := Finset.mem_filter.mp hq
    have hp := (Nat.prime_of_mem_primeFactors hq1).pos
    exact Finset.mem_Ico.mpr ⟨hp, by have := good q hq1 ho; omega⟩
  have fac : (∏ q ∈ Finset.Ico 1 (B+1), q) = B.factorial := by
    exact Finset.prod_Ico_id_eq_factorial B
  have hd : D ∣ B.factorial := by
    rw [← fac]
    exact Finset.prod_dvd_prod_of_subset O _ id hsO
  refine ⟨D, Nat.le_of_dvd (Nat.factorial_pos _) hd, y, ?_⟩
  have rep : (∏ q ∈ P, q^s.factorization q) = s := Nat.prod_factorization_pow_eq_self hs
  have hprod : D = ∏ q ∈ P, (if s.factorization q % 2 = 1 then q else 1) := by
    dsimp [D,O]
    rw [Finset.prod_filter]
  rw [hprod]
  dsimp [y]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ rep
  apply Finset.prod_congr rfl
  intro q _
  rw [← pow_mul]
  split_ifs with ho
  · rw [← pow_succ']
    congr 1
    omega
  · rw [one_mul]
    congr 1
    omega

private lemma square_from_even {c : ℕ} (hc : c ≠ 0)
    (even : ∀ r ∈ c.primeFactors, c.factorization r % 2 = 0) :
    ∃ y : ℕ, y^2 = c := by
  refine ⟨∏ r ∈ c.primeFactors, r^(c.factorization r/2),?_⟩
  rw [←Finset.prod_pow]
  apply Eq.trans _ (Nat.prod_factorization_pow_eq_self hc)
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [←pow_mul]
  congr 1
  have := even r hr
  omega

private lemma cofactor_val {b t c r : ℕ} (bpos : 0 < b) (tc : Odd t) (hr : r.Prime)
    (hrd : r ∣ 2^b+1) (hc : 2^(b*t)+1=(2^b+1)*c) : c.factorization r=t.factorization r := by
  let _ : Fact r.Prime := ⟨hr⟩
  have nd : ¬ r ∣ 2^b := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hrd)
  have nr2 : r ≠ 2 := by rintro rfl; exact nd (dvd_pow_self 2 bpos.ne')
  have cc : c ≠ 0 := by intro z; simp [z] at hc
  have lte := padicValNat.pow_add_pow (p:=r) (x:=2^b) (y:=1) (hr.odd_of_ne_two nr2) hrd nd tc
  rw [one_pow,←pow_mul] at lte
  have fact : (2^(b*t)+1).factorization r = (2^b+1).factorization r+t.factorization r := by
    simpa only [Nat.factorization_def _ hr] using lte
  rw [hc,Nat.factorization_mul (Nat.succ_ne_zero _) cc,Finsupp.add_apply] at fact
  exact Nat.add_left_cancel fact

/-- Distinct binary exponents a square index apart have an odd-valuation prime
in the larger sum that does not divide the smaller sum. -/
theorem fresh {b t : ℕ} (bpos : 0 < b) (beven : 2 ∣ b) (tpos : 1 < t) (tc : Odd t) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ 2^b+1 ∧ (2^(b*t^2)+1).factorization r % 2 = 1 := by
  obtain ⟨m,rfl⟩ := beven
  let B : ℕ := 2^(2*m)+1
  let A : ℕ := 2^((2*m)*t^2)+1
  have hd : B ∣ A := by
    simpa only [B,A,pow_mul,one_pow] using (tc.pow (n:=2)).nat_add_dvd_pow_add_pow (2^(2*m)) 1
  obtain ⟨c,hc⟩ := hd
  have cc : c ≠ 0 := by intro z; simp [A,z] at hc
  have nonsq (y : ℕ) (sq : y^2=c) : False := by
    have first : B*1^2=(2^m)^2+1 := by simp [B,←pow_mul,Nat.mul_comm]
    have second : B*y^2=(2^(m*t^2))^2+1 := by
      rw [sq,←hc,←pow_mul]
      dsimp only [A]
      congr 2
      ring
    have mp : 0 < m := by omega
    have gt : 1 < t^2 := one_lt_pow₀ tpos (by decide)
    have above : m < m*t^2 := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left gt mp
    exact above.ne (same_exponent first second)
  obtain ⟨r,hr,ho⟩ : ∃ r ∈ c.primeFactors, c.factorization r % 2 = 1 := by
    by_contra! none
    obtain ⟨y,hy⟩ := square_from_even cc (fun s hs => by have := none s hs; omega)
    exact nonsq y hy
  have rp := Nat.prime_of_mem_primeFactors hr
  have new : ¬ r ∣ B := by
    intro rd
    have vc := cofactor_val bpos (tc.pow (n:=2)) rp rd hc
    rw [Nat.factorization_pow,Finsupp.smul_apply] at vc
    change c.factorization r = 2 * t.factorization r at vc
    omega
  refine ⟨r,rp,new,?_⟩
  change A.factorization r % 2 = 1
  rw [hc,Nat.factorization_mul (show B ≠ 0 by dsimp [B]; positivity) cc,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd new,zero_add]
  exact ho

private lemma order_lift {b q r : ℕ} (qp : q.Prime) (qo : Odd q)
    (rp : r.Prime) (new : ¬ r ∣ 2^b+1) (div : r ∣ 2^(b*q^2)+1) :
    q ∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  let x := -((2:ZMod r)^b)
  have powzero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at powzero
  have ee : (2:ZMod r)^(b*q^2) = -1 := by linear_combination powzero
  have root : x^(q^2) = 1 := by
    dsimp only [x]
    rw [(qo.pow (n:=2)).neg_pow,←pow_mul,ee,neg_neg]
  have one : x ≠ 1 := by
    intro hx
    apply new
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change -((2:ZMod r)^b)=1 at hx
    linear_combination -hx
  have xn : x ≠ 0 := by
    intro z
    rw [z,zero_pow (pow_ne_zero 2 qp.ne_zero)] at root
    exact zero_ne_one root
  obtain ⟨j,hj,ho⟩ := (Nat.dvd_prime_pow qp).mp (orderOf_dvd_of_pow_eq_one root)
  have jo : j ≠ 0 := by
    intro z
    rw [z,pow_zero] at ho
    exact one (orderOf_eq_one_iff.mp ho)
  have xd := ZMod.orderOf_dvd_card_sub_one xn
  rw [ho] at xd
  exact (dvd_pow_self q jo).trans xd

/-- An odd prime whose square divides the exponent has a larger prime of
odd multiplicity in the shift. This uses the `fresh` square-index step. -/
theorem larger_marked {a p : ℕ} (ha : 0<a) (even : Even a)
    (prime : p.Prime) (odd : Odd p) (sqDiv : p^2 ∣ a) :
    ∃ s, s.Prime ∧ p<s ∧ Odd ((2^a+1).factorization s) := by
  let b := a/p^2
  have split : b*p^2=a := Nat.div_mul_cancel sqDiv
  have pos : 0<b := Nat.div_pos (Nat.le_of_dvd ha sqDiv) (pow_pos prime.pos _)
  have baseEven : 2 ∣ b := even_iff_two_dvd.mp
    ((Nat.even_mul.mp (split ▸ even)).resolve_right (Nat.not_even_iff_odd.mpr odd.pow))
  obtain ⟨s,sp,new,mark⟩ := fresh pos baseEven prime.one_lt odd
  rw [split] at mark
  have val : Odd ((2^a+1).factorization s) := Nat.odd_iff.mpr mark
  have sd := Nat.dvd_of_factorization_pos val.pos.ne'
  have jump := order_lift prime odd sp new (split ▸ sd)
  have lim := Nat.le_of_dvd (by have := sp.two_le; omega : 0<s-1) jump
  exact ⟨s,sp,lim.trans_lt (Nat.sub_lt sp.pos (by decide)),val⟩

/-- At an odd prime dividing `x^e+1`, the valuation in the shifted power is the
valuation in `x^(p-1)-1` plus the valuation in `e`. -/
theorem shifted_power {p x e : ℕ} (prime : p.Prime) (ne : p ≠ 2)
    (big : 1 < x) (epos : 0 < e) (div : p ∣ x^e+1) :
    (x^e+1).factorization p = (x^(p-1)-1).factorization p + e.factorization p := by
  let : Fact p.Prime := ⟨prime⟩
  have odd := prime.odd_of_ne_two ne
  have notTwo : ¬p ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notBase : ¬p ∣ x := by
    intro h
    exact prime.not_dvd_one ((Nat.dvd_add_right (dvd_pow h epos.ne')).mp div)
  have baseNZ : (x : ZMod p) ≠ 0 := fun h => notBase ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have pm : 0 < p-1 := by have := prime.two_le; omega
  have notPm : ¬p ∣ p-1 := fun h => by have := Nat.le_of_dvd pm h; omega
  have flt : p ∣ x^(p-1)-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < x))]
    rw [ZMod.pow_card_sub_one_eq_one baseNZ,sub_self])
  have yBig : 1 < x^e := one_lt_pow₀ big epos.ne'
  have factor : (x^e+1)*(x^e-1) = x^(2*e)-1 := by
    rw [Nat.mul_comm 2 e,pow_mul]
    zify [yBig.le, Nat.one_le_pow _ _ (by omega : 0 < x^e)]
    ring
  have notOther : ¬p ∣ x^e-1 := by
    intro h
    have lhs := Nat.dvd_sub div h
    have diff : x^e+1-(x^e-1)=2 := by omega
    exact notTwo (diff ▸ lhs)
  have vpair : padicValNat p (x^(2*e)-1) = padicValNat p (x^e+1) := by
    rw [←factor,padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd notOther,add_zero]
  have pairDiv : p ∣ x^(2*e)-1 := factor ▸ div.trans (dvd_mul_right _ _)
  have liftA := padicValNat.pow_sub_pow odd (one_lt_pow₀ big (by omega : 2*e≠0)) pairDiv
    (fun h => notBase (prime.dvd_of_dvd_pow h)) pm.ne'
  have liftB := padicValNat.pow_sub_pow odd (one_lt_pow₀ big pm.ne') flt
    (fun h => notBase (prime.dvd_of_dvd_pow h)) (by omega : 2*e≠0)
  rw [one_pow,←pow_mul,vpair,padicValNat.eq_zero_of_not_dvd notPm,add_zero] at liftA
  rw [one_pow,←pow_mul,Nat.mul_comm (p-1) (2*e),padicValNat.mul (by decide) epos.ne',
    padicValNat.eq_zero_of_not_dvd notTwo,zero_add] at liftB
  simpa only [Nat.factorization_def _ prime] using liftA.symm.trans liftB

/-- A prime newly occurring in `x^p+1` has order `p` for `-x`. -/
private theorem new_gt {x p s : ℕ} (pp : p.Prime) (odd : Odd p) (sp : s.Prime)
    (fresh : ¬s∣x+1) (div : s∣x^p+1) : p<s := by
  let : Fact s.Prime := ⟨sp⟩
  let y := -(x : ZMod s)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have hy : y^p=1 := by dsimp [y]; rw [odd.neg_pow]; linear_combination -z
  have y1 : y≠1 := by
    intro h
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    dsimp [y] at h
    linear_combination -h
  have ynz : y≠0 := by intro eq; rw [eq,zero_pow pp.ne_zero] at hy; exact zero_ne_one hy
  have ord := ((Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one hy)).resolve_left
    (fun eq => y1 (orderOf_eq_one_iff.mp eq))
  have d := ZMod.orderOf_dvd_card_sub_one ynz
  rw [ord] at d
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt sp.one_lt) d).trans_lt (Nat.sub_lt sp.pos (by decide))

/-- If `p` divides the exponent and the shift, and bounds all primes of odd
multiplicity in the shift, its geometric quotient is exactly `p` times a
square. Reduction modulo three then forces `p ≡ 1 mod 3`. -/
theorem square_exception {a p : ℕ} (ha : 0<a) (even : Even a) (pp : p.Prime) (ne : p≠2)
    (pa : p∣a) (seed : p∣2^a+1)
    (maximal : ∀ s, s.Prime → Odd ((2^a+1).factorization s) → s≤p) :
    p%3=1 ∧ ∃ y : ℕ, (2^(a/p)+1)*p*y^2=2^a+1 := by
  let : Fact p.Prime := ⟨pp⟩
  let b := a/p
  let x := 2^b
  have split : b*p=a := Nat.div_mul_cancel pa
  have bpos : 0<b := Nat.div_pos (Nat.le_of_dvd ha pa) pp.pos
  have xBig : 1<x := one_lt_pow₀ (by decide) bpos.ne'
  have eq : x^p=2^a := by rw [←split,pow_mul]
  have odd := pp.odd_of_ne_two ne
  have pold : p∣x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr (eq ▸ seed : p∣x^p+1)
    push_cast at z
    rw [ZMod.pow_card] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact z
  let Q := (x^p+1)/(x+1)
  have divisible : x+1∣x^p+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  have eqQ : (x+1)*Q=x^p+1 := Nat.mul_div_cancel' divisible
  have q0 : Q≠0 := by intro zero; rw [zero,mul_zero] at eqQ; omega
  have oldVal (s : ℕ) (sp : s.Prime) (sd : s∣x+1) : Q.factorization s=p.factorization s := by
    have s2 : s≠2 := by rintro rfl; have : 2∣x := dvd_pow_self 2 bpos.ne'; omega
    have full := shifted_power sp s2 xBig pp.pos (sd.trans divisible)
    have first := shifted_power (p := s) (e := 1) sp s2 xBig (by decide) (by simpa using sd)
    rw [pow_one,Nat.factorization_one,Finsupp.zero_apply,add_zero] at first
    rw [←eqQ,Nat.factorization_mul (Nat.succ_ne_zero _) q0,Finsupp.add_apply,first] at full
    exact Nat.add_left_cancel full
  have pv := oldVal p pp pold
  rw [Nat.Prime.factorization_self pp] at pv
  have pd : p∣Q := Nat.dvd_of_factorization_pos (by omega : Q.factorization p≠0)
  let R := Q/p
  have eqR : p*R=Q := Nat.mul_div_cancel' pd
  have r0 : R≠0 := by intro zero; rw [zero,mul_zero] at eqR; exact q0 eqR.symm
  have allEven (s : ℕ) (smem : s∈R.primeFactors) : R.factorization s % 2 = 0 := by
    have sp := Nat.prime_of_mem_primeFactors smem
    have pos := sp.factorization_pos_of_dvd r0 (Nat.dvd_of_mem_primeFactors smem)
    have sQ : s∣Q := (Nat.dvd_of_mem_primeFactors smem).trans (eqR ▸ dvd_mul_left R p)
    have sf : s∣x^p+1 := sQ.trans (eqQ ▸ dvd_mul_left Q (x+1))
    by_cases sold : s∣x+1
    · have v := oldVal s sp sold
      rw [←eqR,Nat.factorization_mul pp.ne_zero r0,Finsupp.add_apply] at v
      omega
    · have neq : s≠p := fun h => sold (h.symm ▸ pold)
      have nd : ¬s∣p := fun h => neq ((Nat.prime_dvd_prime_iff_eq sp pp).mp h)
      have vf : (2^a+1).factorization s=R.factorization s := by
        rw [←eq,←eqQ,Nat.factorization_mul (Nat.succ_ne_zero _) q0,Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd sold,zero_add,←eqR,Nat.factorization_mul pp.ne_zero r0,
          Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
      by_contra ho
      have mark : Odd ((2^a+1).factorization s) := by rw [vf,Nat.odd_iff]; omega
      exact (new_gt pp odd sp sold sf).not_ge (maximal s sp mark)
  let y := ∏ s ∈ R.primeFactors, s^(R.factorization s/2)
  have square : y^2=R := by
    dsimp only [y]
    rw [←Finset.prod_pow]
    refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self r0)
    apply Finset.prod_congr rfl
    intro s smem
    rw [←pow_mul]
    congr 1
    have := allEven s smem
    omega
  have result : (x+1)*p*y^2=2^a+1 := by rw [mul_assoc,square,eqR,eqQ,eq]
  refine ⟨?_,y,result⟩
  have beven := (Nat.even_mul.mp (split ▸ even)).resolve_right (Nat.not_even_iff_odd.mpr odd)
  have residue (k : ℕ) (hk : Even k) : 2^k%3=1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even (by decide) (Nat.even_iff.mp hk)
  have xmod : x%3=1 := residue b beven
  have amod := residue a even
  have h := congrArg (fun t : ℕ => t%3) result
  change ((x+1)*p*y^2)%3=(2^a+1)%3 at h
  rw [Nat.mul_mod,Nat.mul_mod (x+1),Nat.add_mod x,xmod,Nat.add_mod (2^a),amod,
    Nat.pow_mod y] at h
  have table : ∀ i j : Fin 3, ((2*i.val)%3*(j.val^2%3))%3=2 → i.val=1 := by decide
  exact table ⟨p%3,Nat.mod_lt _ (by decide)⟩ ⟨y%3,Nat.mod_lt _ (by decide)⟩ h

private theorem two_order {r t : ℕ} (pr : r.Prime) (h2 : r≠2) (y : ZMod r)
    (hy : y^(2^t) = -1) : 2^(t+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨pr⟩
  let : Fact (2<r) := ⟨by have := pr.two_le; omega⟩
  have nonzero : y≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  have notOne : y^(2^t)≠1 := hy ▸ ZMod.neg_one_ne_one
  have full : y^(2^(t+1))=1 := by rw [pow_succ,pow_mul,hy]; norm_num
  have ord := orderOf_eq_prime_pow notOne full
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero

/-- The extra factor of two comes from the fact that two is a square modulo
every possible prime `r`, since the order already forces `r ≡ 1 mod 8`. -/
theorem dyadic_divisor {r a t : ℕ} (pr : r.Prime) (h2 : r≠2) (large : 2≤t)
    (dyadic : 2^t ∣ a) (div : r ∣ 2^a+1) : 2^(t+2) ∣ r-1 := by
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨w,hw⟩ := dyadic
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have eq := eq_neg_of_add_eq_zero_left z
  have hpow : ((2 : ZMod r)^w)^(2^t)=-1 := by
    rwa [←pow_mul,Nat.mul_comm w,←hw]
  have first := two_order pr h2 _ hpow
  have eight : 8 ∣ r-1 := (pow_dvd_pow 2 (by omega : 3≤t+1)).trans first
  have r8 : r%8=1 := by have := pr.one_lt; omega
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inl r8)
  have higher : (u^w)^(2^(t+1))=-1 := by
    rw [hu,←sq] at hpow
    rw [←pow_mul,←pow_mul] at hpow
    rw [←pow_mul,pow_succ]
    convert hpow using 2
    ring
  exact two_order pr h2 _ higher

private theorem excludes {a r d k : ℕ} (pr : r.Prime) (ne : r≠2) (hd : d∣a)
    (odd : Odd k) (returns : (2 : ZMod r)^(d*k)=1) : ¬r ∣ 2^a+1 := by
  let : Fact r.Prime := ⟨pr⟩
  let : Fact (2<r) := ⟨by have := pr.two_le; omega⟩
  rintro h
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  have neg := eq_neg_of_add_eq_zero_left z
  obtain ⟨w,rfl⟩ := hd
  have power : ((2 : ZMod r)^(d*w))^k = 1 := by
    rw [←pow_mul,show d*w*k=d*k*w by ring,pow_mul,returns,one_pow]
  rw [neg,odd.neg_one_pow] at power
  exact ZMod.neg_one_ne_one power

/-- Lower bounds for primes two modulo three dividing a binary shift with
`32`, `64` or `128` dividing the exponent. -/
theorem lower_bounds {a r : ℕ} (pr : r.Prime) (ne : r≠2) (res : r%3=2) (div : r∣2^a+1) :
    (32∣a → 641≤r) ∧ (64∣a → 3329≤r) ∧ (128∣a → 13313≤r) := by
  have rpos := pr.one_lt
  have ex257 (ha : 16∣a) : r≠257 := by
    rintro rfl
    exact excludes (k := 1) pr ne ha (by decide) (by decide +kernel) div
  refine ⟨fun ha => ?_,fun ha => ?_,fun ha => ?_⟩
  · have h : 128∣r-1 := dyadic_divisor (t := 5) pr ne (by decide) ha div
    have no := ex257 ((by decide : 16∣32).trans ha)
    omega
  · have h : 256∣r-1 := dyadic_divisor (t := 6) pr ne (by decide) ha div
    have no := ex257 ((by decide : 16∣64).trans ha)
    by_contra! small
    have cand : r=1025 ∨ r=1793 ∨ r=2561 := by omega
    rcases cand with rfl | rfl | rfl <;> norm_num at pr
  · have h : 512∣r-1 := dyadic_divisor (t := 7) pr ne (by decide) ha div
    have ex11777 : r≠11777 := by
      rintro rfl
      exact excludes (k := 23) pr ne ha (by decide) (by decide +kernel) div
    by_contra! small
    have cand : r=1025 ∨ r=2561 ∨ r=4097 ∨ r=5633 ∨ r=7169 ∨ r=8705 ∨ r=10241 := by omega
    rcases cand with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at pr

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact2_eq fact_pos pmod_two_odd)

private lemma inert_even {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3∣n) (mem : p∈n.primeFactors) (res : p%3=2) : Even (n.factorization p) := by
  by_contra ho
  have rem := pmod_two_odd (e := n.factorization p) res (by
    rw [Nat.even_iff] at ho; omega)
  exact h3 (dvd_of_dvd_two_mul (by decide : Nat.Coprime 3 2)
    (dvd_two_mul_of_src hn mem (by omega : 3∣1+p^n.factorization p)))

/-- Each odd valuation at an inert prime of the binary shift is matched by
an odd valuation in another component. Its two LTE terms have opposite parity. -/
theorem donor {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3∣n)
    (rp : r.Prime) (ne : r≠2) (res : r%3=2) (mark : Odd ((2^(padicValNat 2 n)+1).factorization r)) :
    r^2∣n ∧ ∃ q ∈ n.primeFactors.erase 2, q≠r ∧
      Odd ((q^n.factorization q+1).factorization r) ∧
      Odd ((q^(r-1)-1).factorization r + (n.factorization q).factorization r) ∧
      (n.factorization q=1 → q%(6*r)=4*r-1 ∧ 4*r-1≤q) := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have seed := Nat.dvd_of_factorization_pos mark.pos.ne'
  have rn := dvd_of_dvd_two_mul (cop2 rp ne) (dvd_two_mul_of_src hn two (by rwa [fact2_eq,add_comm]))
  have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  have even := inert_even hn h3 rm res
  have pos := fact_pos rm
  have exp : 2 ≤ n.factorization r := by rw [Nat.even_iff] at even; omega
  refine ⟨(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr exp,?_⟩
  have nd : ¬r∣2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  have bal := congrArg (fun t : ℕ => t.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add,
    ←Finset.add_sum_erase _ _ two,fact2_eq] at bal
  have existsOdd : ∃ q ∈ n.primeFactors.erase 2, Odd ((1+q^n.factorization q).factorization r) := by
    by_contra! fail
    have ev := Finset.even_sum _ (fun q hq => Nat.not_odd_iff_even.mp (fail q hq))
    have mk : Odd ((1+2^(padicValNat 2 n)).factorization r) := by rwa [add_comm]
    exact (Nat.not_even_iff_odd.mpr (bal ▸ mk.add_even ev)) even
  obtain ⟨q,qm,odd⟩ := existsOdd
  have qmem := Finset.mem_of_mem_erase qm
  have qp := Nat.prime_of_mem_primeFactors qmem
  have q2 := Finset.ne_of_mem_erase qm
  have qexp := fact_pos qmem
  rw [add_comm] at odd
  have qs := Nat.dvd_of_factorization_pos odd.pos.ne'
  have qr : q≠r := by
    rintro rfl
    exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q (by omega : n.factorization q≠0))).mp qs)
  refine ⟨q,qm,qr,odd,by rwa [←shifted_power rp ne qp.one_lt (by omega) qs],?_⟩
  intro simple
  have q3 : q%3=1 := by
    have notZero : q%3≠0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors qmem))
    have notTwo : q%3≠2 := by
      intro h
      have e := inert_even hn h3 qmem h
      rw [simple] at e
      exact (by decide : ¬Even 1) e
    omega
  rw [simple,pow_one] at qs
  obtain ⟨k,hk⟩ := qs
  have qOdd := qp.odd_of_ne_two q2
  have rOdd := rp.odd_of_ne_two ne
  have kEven : Even k := by
    have e : Even (r*k) := hk ▸ qOdd.add_odd (by decide : Odd 1)
    exact (Nat.even_mul.mp e).resolve_left (Nat.not_even_iff_odd.mpr rOdd)
  have k4 : k%6=4 := by
    have h := congrArg (fun t : ℕ => t%3) hk
    change (q+1)%3 = (r*k)%3 at h
    rw [Nat.mul_mod,res] at h
    rw [Nat.even_iff] at kEven
    omega
  have form : k=6*(k/6)+4 := by omega
  have bound : 4*r ≤ q+1 := by
    rw [hk,mul_comm]
    exact Nat.mul_le_mul_left r (by omega : 4≤k)
  refine ⟨?_,by omega⟩
  have eq : q = (4*r-1)+(6*r)*(k/6) := by
    have h := calc
      q+1 = r*k := hk
      _ = r*(6*(k/6)+4) := congrArg (r*·) form
      _ = 4*r+(6*r)*(k/6) := by ring
    have := rp.two_le
    omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := rp.two_le; omega)]

/-- Bound split primes outside the exponent with odd base-two Fermat valuation. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → let a := padicValNat 2 n
    128 ≤ a → 32 ∣ a → ∀ r : ℕ, r.Prime → r%3=1 → r ∣ 2^a+1 → ¬r ∣ a →
      2^(a.factorization 2+2) ∣ r-1 → Odd ((2^(r-1)-1).factorization r) → r ≤ B

/-- Bound split Wieferich primes that divide the exponent exactly once
and whose geometric quotient is that prime times a square. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → let a := padicValNat 2 n
    128 ≤ a → 32 ∣ a → ∀ r : ℕ, r.Prime → r%3=1 → r ∣ 2^a+1 → a.factorization r=1 →
      2^(a.factorization 2+2) ∣ r-1 → r^2 ∣ 2^(r-1)-1 →
      Even ((2^(r-1)-1).factorization r) →
      (∃ y : ℕ, (2^(a/r)+1)*r*y^2=2^a+1) → r ≤ B

/-- Bound repeated inert primes outside the exponent which have odd valuation
in the binary shift and in a specified odd component. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → let a := padicValNat 2 n
    128 ≤ a → 32 ∣ a → ∀ r ∈ S, r%3=2 → r ∣ 2^a+1 → ¬r ∣ a →
      2^(a.factorization 2+2) ∣ r-1 → Odd ((2^(r-1)-1).factorization r) →
      641 ≤ r → (64 ∣ a → 3329 ≤ r) → (128 ∣ a → 13313 ≤ r) →
      (∃ q ∈ n.primeFactors.erase 2, q ≠ r ∧
        Odd ((q^n.factorization q+1).factorization r) ∧
        Odd ((q^(r-1)-1).factorization r + (n.factorization q).factorization r) ∧
        (n.factorization q=1 → q%(6*r)=4*r-1 ∧ 4*r-1 ≤ q)) → r ≤ B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
  rintro ⟨U,splitOutside⟩ ⟨V,wieferich⟩ ⟨W,inert⟩
  let B := U+V+W
  obtain ⟨M,rootBound⟩ := bounded_roots B.factorial
  refine ⟨2*M,?_⟩
  intro n hn S hS many bad coprime high _simple _inertEven _marked _count _sources dyadic _F5 _F6
  let a := padicValNat 2 n
  let F := 2^a+1
  change 128 ≤ a at high
  change 32 ∣ a at dyadic
  have apos : 0<a := by omega
  have even : Even a := even_iff_two_dvd.mpr ((by decide : 2∣32).trans dyadic)
  have tlarge : 5 ≤ a.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization apos.ne').mp dyadic
  have f0 : F≠0 := Nat.succ_ne_zero _
  have good (p : ℕ) (hp : p∈F.primeFactors) (parity : F.factorization p % 2 = 1) : p≤B := by
    let T := F.primeFactors.filter (fun s => Odd (F.factorization s))
    have pmem : p∈T := Finset.mem_filter.mpr ⟨hp,Nat.odd_iff.mpr parity⟩
    let r := T.max' ⟨p,pmem⟩
    have rmem : r∈T := Finset.max'_mem _ _
    obtain ⟨rm,mark⟩ := Finset.mem_filter.mp rmem
    have rp : r.Prime := Nat.prime_of_mem_primeFactors rm
    have rd : r∣2^a+1 := Nat.dvd_of_mem_primeFactors rm
    have r2 : r≠2 := by
      rintro h
      rw [h] at rd
      have := dvd_pow_self 2 apos.ne'
      omega
    have maximal (s : ℕ) (sp : s.Prime) (sm : Odd ((2^a+1).factorization s)) : s≤r := by
      have sF := Nat.dvd_of_factorization_pos sm.pos.ne'
      exact Finset.le_max' T s (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,sF,f0⟩,sm⟩)
    have step := dyadic_divisor rp r2 (by omega : 2≤a.factorization 2) (Nat.ordProj_dvd a 2) rd
    have lift := shifted_power rp r2 (by decide : 1<2) apos rd
    have exceptional := fun hd : r∣a => square_exception apos even rp r2 hd rd maximal
    change Odd ((2^a+1).factorization r) at mark
    have rnot3 : r%3≠0 := by
      intro zero
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero zero)
      have rem := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even
        (q := 2) (e := a) (by decide) (Nat.even_iff.mp even)
      rw [←eq] at rd
      omega
    have rBound : r ≤ B := by
      by_cases res : r%3=2
      · have out : ¬r∣a := by
          intro divides
          have := (exceptional divides).1
          omega
        have fm : Odd ((2^(r-1)-1).factorization r) := by
          rwa [lift,Nat.factorization_eq_zero_of_not_dvd out,add_zero] at mark
        have ⟨squared,donor⟩ := donor hn coprime rp r2 res mark
        have ⟨low32,low64,low128⟩ := lower_bounds rp r2 res rd
        have lim := inert n hn S hS many bad coprime high dyadic r ((hS r).mpr ⟨rp,r2,squared⟩)
          res rd out step fm (low32 dyadic) low64 low128 donor
        dsimp [B]
        omega
      · have one : r%3=1 := by omega
        by_cases divides : r∣a
        · have once : a.factorization r=1 := by
            have pos := rp.factorization_pos_of_dvd apos.ne' divides
            by_contra fail
            have sqDiv := (rp.pow_dvd_iff_le_factorization apos.ne').mpr (by omega : 2≤a.factorization r)
            obtain ⟨s,sp,big,sm⟩ := larger_marked apos even rp (rp.odd_of_ne_two r2) sqDiv
            exact big.not_ge (maximal s sp sm)
          have ev : Even ((2^(r-1)-1).factorization r) := by
            rw [lift,once,Nat.odd_iff] at mark
            rw [Nat.even_iff]
            omega
          let : Fact r.Prime := ⟨rp⟩
          have nz : (2 : ZMod r)≠0 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 r).mp h))
          have fdiv : r∣2^(r-1)-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
            push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := r-1))]
            rw [ZMod.pow_card_sub_one_eq_one nz,sub_self])
          have fpos : 0<2^(r-1)-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by have := rp.two_le; omega))
          have pos := rp.factorization_pos_of_dvd fpos.ne' fdiv
          have square := (rp.pow_dvd_iff_le_factorization fpos.ne').mpr (by
            rw [Nat.even_iff] at ev; omega : 2≤(2^(r-1)-1).factorization r)
          have lim := wieferich n hn S hS many bad coprime high dyadic r rp one rd once step square ev
            (exceptional divides).2
          dsimp [B]
          omega
        · have fm : Odd ((2^(r-1)-1).factorization r) := by
            rwa [lift,Nat.factorization_eq_zero_of_not_dvd divides,add_zero] at mark
          have lim := splitOutside n hn S hS many bad coprime high dyadic r rp one rd divides step fm
          dsimp [B]
          omega
    exact (Finset.le_max' T p pmem).trans rBound
  obtain ⟨D,hD,y,eq⟩ := split_square F B f0 good
  obtain ⟨k,hk⟩ := even
  have rewriteF : F=(2^k)^2+1 := by simp only [F,hk,←pow_mul,Nat.mul_two]
  have bound := rootBound D hD k y (eq.trans rewriteF)
  change a≤2*M
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R2
