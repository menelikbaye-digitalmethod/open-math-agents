import OMAStatements.S_oeis_a308324
import Mathlib

/-!
# Collisions of odd prime powers minus their bases

Suppose p > q and p^k-p = q^l-q is positive. The powers differ by p-q.
Consecutive d-th powers, for d at least two, are separated by at least
the larger base. This forces k < l and rules out a common divisor of the
exponents. Each prime base also divides the other base raised to its
exponent minus one, minus one. Factoring a difference of squares excludes
every square on the larger base. Factoring a difference of sixth powers
settles the cubic case when the smaller base has exponent one modulo six,
following Nimish's argument (https://math.stackexchange.com/a/4551611).
More generally, each factorization l-1=s*m bounds the larger prime by
(q^s+1)^totient(m). This excludes every quartic with l=210s+1 and, for
each fixed k, an entire progression of smaller-base exponents.
The cutoff 2184 is the exceptional value stated in OEIS A308324.
-/

namespace OMA.R_oeis_a308324_R1

/-- Identify both representations of every positive collision through 2184. -/
def H1 : Prop := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  1 < k → 1 < l → p^k-p = q^l-q → p^k-p ≤ 2184 →
  p = 13 ∧ q = 3 ∧ k = 3 ∧ l = 7

/-- The remaining near-powers have ordered, coprime exponents and satisfy both
prime divisibility conditions. They survive the cubic, quartic and general
cyclotomic bounds on the smaller-base exponent. -/
def H2 : Prop := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
  3 ≤ k → k < l → (k = 3 → l % 6 ≠ 1) → (k = 4 → l % 210 ≠ 1) →
  (∀ m s : ℕ, 0 < m → 0 < s → l = s*m+1 → q^l < (q^s+1)^(m.totient*k)) →
  Nat.Coprime k l → q ∣ p^(k-1)-1 → p ∣ q^(l-1)-1 →
  2184 < p^k-p → p^k ≠ q^l + (p-q)

theorem power_gap {a b d : ℕ} (hba : b < a) (hd : 2 ≤ d) :
    b^d+a ≤ a^d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have he : e ≠ 0 := by omega
  have hab := Nat.pow_le_pow_left hba.le e
  have ha : a ≤ a^e := Nat.le_self_pow he a
  calc
    b^(e+1)+a ≤ a^e*b + a^e := by
      rw [pow_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) ha
    _ = a^e*(b+1) := by ring
    _ ≤ a^e*a := Nat.mul_le_mul_left _ hba
    _ = a^(e+1) := (pow_succ _ _).symm

private theorem coprime_exponents {p q k l : ℕ} (hq : 0 < q) (hpq : q < p)
    (hk : 1 < k) (he : p^k = q^l + (p-q)) : Nat.Coprime k l := by
  by_contra hn
  change k.gcd l ≠ 1 at hn
  let d := k.gcd l
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left l (by omega)
  have hd : 2 ≤ d := by change 2 ≤ k.gcd l; dsimp [d] at hdpos; omega
  obtain ⟨u,hu⟩ : d ∣ k := Nat.gcd_dvd_left k l
  obtain ⟨v,hv⟩ : d ∣ l := Nat.gcd_dvd_right k l
  have hun : u ≠ 0 := by intro h; rw [h,Nat.mul_zero] at hu; omega
  have hpu : p ≤ p^u := Nat.le_self_pow hun p
  have he' : (p^u)^d = (q^v)^d + (p-q) := by
    simpa only [← pow_mul, Nat.mul_comm u d, Nat.mul_comm v d, ← hu, ← hv] using he
  have hvu : q^v < p^u := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h d
    omega
  have gap := power_gap hvu hd
  omega

private theorem base_congruence {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 0 < k) (hl : 0 < l) (he : p^k-p = q^l-q) :
    p ∣ q^(l-1)-1 := by
  have divides : p ∣ p^k-p := Nat.dvd_sub (dvd_pow_self p (by omega)) (dvd_refl _)
  have split : q^l-q = q*(q^(l-1)-1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← pow_succ', Nat.sub_add_cancel hl]
  rw [he,split] at divides
  exact (hp.dvd_mul.mp divides).resolve_left
    (fun h => hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))

/-- A square on the larger base would force a prime to divide one of two
strictly smaller consecutive neighbors of a power of the smaller base. -/
theorem no_square_collision {p q l : ℕ} (hp : p.Prime) (hq : 3 ≤ q)
    (hl : 2 < l) (cop : Nat.Coprime 2 l)
    (divides : p ∣ q^(l-1)-1) (he : p^2 = q^l+(p-q)) : False := by
  have odd : l % 2 = 1 := by
    by_contra h
    have dl : 2 ∣ l := by omega
    have dg := Nat.dvd_gcd (dvd_refl 2) dl
    rw [show Nat.gcd 2 l = 1 from cop] at dg
    omega
  let s := l / 2
  have ls : l = s*2+1 := by dsimp [s]; omega
  let x := q^s
  have hx : 3 ≤ x := hq.trans (Nat.le_self_pow (by dsimp [s]; omega) _)
  have hxq : q^l = x^2*q := by rw [ls,pow_succ,pow_mul]
  have dd : p ∣ x^2-1 := by simpa only [ls,Nat.add_sub_cancel,pow_mul] using divides
  have fact : (x-1)*(x+1)+1 = x^2 := by
    obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    rw [hy,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [show x^2-1=(x-1)*(x+1) by omega] at dd
  have small : (x+1)^2 < 3*x^2 := by
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hx
    rw [hy]
    ring_nf
    omega
  have pqpow : x+1 < p := by
    by_contra! hn
    have h1 := Nat.pow_le_pow_left hn 2
    have h2 := Nat.mul_le_mul_left (x^2) hq
    rw [hxq] at he
    omega
  rcases hp.dvd_mul.mp dd with h | h
  · have := Nat.le_of_dvd (by omega : 0 < x-1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < x+1) h
    omega

/-- When the larger base has exponent three and the smaller base has exponent
one modulo six, the only positive collision has value 2184. -/
theorem cubic_one_mod_six {p q l : ℕ} (hp : p.Prime) (hq : 3 ≤ q)
    (hl : 3 < l) (residue : l % 6 = 1)
    (divides : p ∣ q^(l-1)-1) (he : p^3 = q^l+(p-q)) :
    p = 13 ∧ q = 3 ∧ l = 7 := by
  let s := l / 6
  have hs : 1 ≤ s := by dsimp [s]; omega
  have ls : l = s*6+1 := by dsimp [s]; omega
  let x := q^s
  have hqx : q ≤ x := Nat.le_self_pow (by omega) q
  have hx : 3 ≤ x := hq.trans hqx
  have hxq : q^l = x^6*q := by rw [ls,pow_succ,pow_mul]
  by_cases four : 4 ≤ x
  · have dd : p ∣ x^6-1 := by simpa only [ls,Nat.add_sub_cancel,pow_mul] using divides
    have fact : (x-1)*(x+1)*(x*(x-1)+1)*(x^2+x+1)+1 = x^6 := by
      obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      rw [hy,Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
    rw [show x^6-1=(x-1)*(x+1)*(x*(x-1)+1)*(x^2+x+1) by omega] at dd
    have small : (x^2+x+1)^3 < 3*x^6 := by
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le four
      rw [hy]
      ring_nf
      omega
    have pqpow : x^2+x+1 < p := by
      by_contra! hn
      have h1 := Nat.pow_le_pow_left hn 3
      have h2 := Nat.mul_le_mul_left (x^6) hq
      rw [hxq] at he
      omega
    have mid : x*(x-1) ≤ x^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left x (Nat.sub_le x 1)
    rcases hp.dvd_mul.mp dd with d | d
    · rcases hp.dvd_mul.mp d with d | d
      · rcases hp.dvd_mul.mp d with d | d
        · have := Nat.le_of_dvd (by omega : 0 < x-1) d
          omega
        · have := Nat.le_of_dvd (by omega : 0 < x+1) d
          omega
      · have := Nat.le_of_dvd (by omega : 0 < x*(x-1)+1) d
        omega
    · have := Nat.le_of_dvd (by omega : 0 < x^2+x+1) d
      omega
  · have eq : q = 3 := by omega
    have es : s = 1 := by
      by_contra en
      have lower := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ s by omega)
      change q ≤ q^s at hqx
      change ¬4 ≤ q^s at four
      rw [eq] at four
      norm_num at lower
      omega
    have el : l = 7 := by omega
    rw [eq,el] at he
    norm_num at he
    have ep : p = 13 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lo | hi
      · have gap := power_gap lo (by decide : 2 ≤ 3)
        norm_num at gap
        omega
      · have gap := power_gap hi (by decide : 2 ≤ 3)
        norm_num at gap
        omega
    exact ⟨ep,eq,el⟩


open Polynomial

/-- A prime factor of a difference of powers divides an individual positive
cyclotomic value. Its degree is at most the totient of the exponent. -/
theorem factor_bound {p x m : ℕ} (hp : p.Prime) (hx : 1 < x) (hm : 0 < m)
    (divides : p ∣ x^m-1) : p ≤ (x+1)^m.totient := by
  have fac := congrArg (eval (x : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hm ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at fac
  have hxm : 1 ≤ x^m := Nat.one_le_pow _ _ (by omega)
  have pd : (p : ℤ) ∣ (x : ℤ)^m-1 := by
    have castDiv : (p:ℤ) ∣ ((x^m-1:ℕ):ℤ) := by exact_mod_cast divides
    simpa only [Nat.cast_sub hxm, Nat.cast_pow, Nat.cast_one] using castDiv
  rw [← fac] at pd
  have primeInt : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  obtain ⟨d,hd,dv⟩ := (primeInt.dvd_finsetProd_iff _).mp pd
  have ix : 1 < (x:ℤ) := by exact_mod_cast hx
  have ir := Int.le_of_dvd (cyclotomic_pos' d ix) dv
  have rr : (p:ℝ) ≤ ((eval (x:ℤ) (cyclotomic d ℤ) : ℤ) : ℝ) := by exact_mod_cast ir
  have evalReal : eval (x:ℝ) (cyclotomic d ℝ) = ((eval (x:ℤ) (cyclotomic d ℤ) : ℤ) : ℝ) := by
    simpa using cyclotomic.eval_apply (x:ℤ) d (Int.castRingHom ℝ)
  rw [← evalReal] at rr
  have dx : d.totient ≤ m.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  have raw := rr.trans (cyclotomic_eval_le_add_one_pow_totient (by exact_mod_cast hx : 1 < (x:ℝ)) d)
  have pn : p ≤ (x+1)^d.totient := by exact_mod_cast raw
  exact pn.trans (Nat.pow_le_pow_right (by omega) dx)

/-- Every factorization of the smaller exponent minus one gives an upper bound
on the near power. This can remove whole arithmetic progressions of exponents. -/
theorem collision_totient_bound {p q k l : ℕ} (hp : p.Prime) (hq : 1 < q)
    (hpq : q < p) (divides : p ∣ q^(l-1)-1) (he : p^k=q^l+(p-q))
    {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (hl : l=s*m+1) :
    q^l < (q^s+1)^(m.totient*k) := by
  have hx : 1 < q^s := hq.trans_le (Nat.le_self_pow hs.ne' q)
  have pd : p ∣ (q^s)^m-1 := by simpa only [hl,Nat.add_sub_cancel,pow_mul] using divides
  have up := Nat.pow_le_pow_left (factor_bound hp hx hm pd) k
  rw [← pow_mul] at up
  omega

/-- For a fourth power, the totient bound rules out exponents 210s+1 on the
smaller prime. The two small values of q^s use consecutive fourth powers. -/
theorem quartic_one_mod_210 {p q l : ℕ} (hp : p.Prime) (hq : 3 ≤ q)
    (oq : Odd q) (hpq : q < p) (hl : 4 < l) (res : l % 210 = 1)
    (divides : p ∣ q^(l-1)-1) (he : p^4 = q^l+(p-q)) : False := by
  let s := l/210
  have hs : 0 < s := by dsimp [s]; omega
  have ls : l = s*210+1 := by dsimp [s]; omega
  let x := q^s
  have qx : q ≤ x := Nat.le_self_pow hs.ne' q
  have hx : 3 ≤ x := hq.trans qx
  by_cases seven : 7 ≤ x
  · have small : (x+1)^12 ≤ x^13 := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le seven
      rw [hz]
      ring_nf
      omega
    have cb := collision_totient_bound hp (by omega : 1 < q) hpq divides he
      (by decide : 0 < 210) hs ls
    have phi : (210:ℕ).totient = 48 := by decide
    change q^l < (x+1)^((210:ℕ).totient*4) at cb
    rw [phi,show 48*4=12*16 by decide,pow_mul] at cb
    have ub := Nat.pow_le_pow_left small 16
    rw [← pow_mul x 13 16] at ub
    have powle := Nat.pow_le_pow_right (show 0 < x by omega) (by decide : 13*16 ≤ 210)
    have xl : x^210 ≤ q^l := by
      change (q^s)^210 ≤ q^l
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have es : s = 1 := by
      by_contra ne
      have low := (Nat.pow_le_pow_left hq 2).trans
        (Nat.pow_le_pow_right (show 0 < q by omega) (show 2 ≤ s by omega))
      change ¬7 ≤ q^s at seven
      norm_num at low
      omega
    have el : l = 211 := by omega
    have oddQ := Nat.odd_iff.mp oq
    have cases : q = 3 ∨ q = 5 := by omega
    have gapTest (n r : ℕ) (heq : p^4=n+(p-q)) (lo : r^4 ≤ n)
        (hi : n+(r+1) < (r+1)^4) : False := by
      by_cases h : p ≤ r
      · have := Nat.pow_le_pow_left h 4
        omega
      by_cases e : p = r+1
      · rw [e] at heq
        omega
      have a := OMA.R_oeis_a308324_R1.power_gap (show r+1 < p by omega) (by decide : 2 ≤ 4)
      omega
    rw [el] at he
    rcases cases with rfl | rfl
    · exact gapTest (3^211) 14728081762054908699246000 he (by decide) (by decide)
    · exact gapTest (5^211) 7424508840796728836899743533924133491 he (by decide) (by decide)

/-- If d divides N!, passing from (N!)² to (N!)²/d divides the
totient by d as well. Both integers contain the same prime factors. -/
private theorem factorial_square_totient {n d : ℕ} (hp : 0 < d) (hn : d ≤ n) :
    (n.factorial^2).totient = d * (n.factorial^2 / d).totient := by
  obtain ⟨a,ha⟩ := Nat.dvd_factorial hp hn
  have form : n.factorial^2 = d*(d*a^2) := by rw [ha]; ring
  have quotient : n.factorial^2 / d = d*a^2 := by rw [form,Nat.mul_div_cancel_left _ hp]
  have gg := Nat.totient_gcd_mul_totient_mul d (d*a^2)
  rw [Nat.gcd_eq_left (dvd_mul_right d (a^2)),← form,← quotient] at gg
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hp)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using gg

/-- Summing those identities over the divisors up to N gives a harmonic
lower bound on (N!)² divided by its totient. -/
private theorem factorial_harmonic (n : ℕ) :
    ((n.factorial^2).totient : ℚ)*harmonic n ≤ (n.factorial^2 : ℕ) := by
  let m := n.factorial^2
  have pos : 0 < m := Nat.pow_pos (Nat.factorial_pos n)
  have sub : Finset.Icc 1 n ⊆ m.divisors := by
    intro d hd
    obtain ⟨dpos,dup⟩ := Finset.mem_Icc.mp hd
    apply Nat.mem_divisors.mpr
    exact ⟨(Nat.dvd_factorial dpos dup).trans (dvd_pow_self _ (by decide : 2 ≠ 0)),pos.ne'⟩
  have partialSum : ∑ d ∈ Finset.Icc 1 n, (m/d).totient ≤ m := calc
    _ ≤ ∑ d ∈ m.divisors, (m/d).totient := Finset.sum_le_sum_of_subset sub
    _ = m := by rw [Nat.sum_div_divisors, Nat.sum_totient]
  change (m.totient : ℚ)*harmonic n ≤ (m:ℚ)
  rw [harmonic_eq_sum_Icc,Finset.mul_sum]
  calc
    _ = ∑ d ∈ Finset.Icc 1 n, ((m/d).totient : ℚ) := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨dpos,dup⟩ := Finset.mem_Icc.mp hd
      have e : m.totient = d*(m/d).totient := factorial_square_totient dpos dup
      have dn : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [e,Nat.cast_mul]
      field_simp
    _ ≤ (m:ℚ) := by exact_mod_cast partialSum

/-- Effective existence: the square of N! works whenever the Nth harmonic
number is at least r. -/
theorem exists_small_totient (r : ℕ) : ∃ m : ℕ, 0 < m ∧ m.totient*r ≤ m := by
  let n := ⌊Real.exp (r:ℝ)⌋₊
  have hr := log_le_harmonic_floor (Real.exp (r:ℝ)) (Real.exp_pos _).le
  rw [Real.log_exp] at hr
  have bound : (r:ℚ) ≤ harmonic n := by exact_mod_cast hr
  refine ⟨n.factorial^2,Nat.pow_pos (Nat.factorial_pos n),?_⟩
  have total := (mul_le_mul_of_nonneg_left bound
    (by positivity : 0 ≤ ((n.factorial^2).totient : ℚ))).trans (factorial_harmonic n)
  exact_mod_cast total

/-- For each fixed exponent on the larger prime there is a whole arithmetic
progression of exponents on the smaller prime for which no collision occurs. -/
theorem excluded_exponent_progression (k : ℕ) (hk : 2 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ ∀ p q s : ℕ, p.Prime → q.Prime → q < p → 0 < s →
      p^k-p ≠ q^(s*m+1)-q := by
  obtain ⟨m,hm,small⟩ := exists_small_totient (2*k)
  refine ⟨m,hm,?_⟩
  intro p q s hp hq hpq hs equal
  have pp : p ≤ p^k := Nat.le_self_pow (by omega) p
  have qq : q ≤ q^(s*m+1) := Nat.le_self_pow (by omega) q
  have he : p^k=q^(s*m+1)+(p-q) := by omega
  have divides := base_congruence hp hq hpq.ne' (by omega) (by omega) equal
  have bound := collision_totient_bound hp hq.one_lt hpq divides he hm hs rfl
  let x := q^s
  have hx : 2 ≤ x := hq.two_le.trans (Nat.le_self_pow hs.ne' q)
  have square : x+1 ≤ x^2 := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hx
    rw [hz]
    ring_nf
    omega
  have hu : 2*(m.totient*k) ≤ m := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using small
  have top : (x+1)^(m.totient*k) ≤ q^(s*m+1) := calc
    _ ≤ (x^2)^(m.totient*k) := Nat.pow_le_pow_left square _
    _ = x^(2*(m.totient*k)) := (pow_mul _ _ _).symm
    _ ≤ x^m := Nat.pow_le_pow_right (by omega) hu
    _ ≤ q^(s*m+1) := by
      change (q^s)^m ≤ q^(s*m+1)
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq.pos (by omega)
  exact (not_lt_of_ge top) bound


private theorem ordered {p q k l : ℕ} (small : H1) (large : H2)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hpq : q < p)
    (hk : 1 < k) (hl : 1 < l) (he : p^k-p = q^l-q) : p^k-p = 2184 := by
  by_cases bound : p^k-p ≤ 2184
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := small p q k l hp hq op oq hpq hk hl he bound
    decide
  have pl : p ≤ p^k := Nat.le_self_pow (by omega) p
  have ql : q ≤ q^l := Nat.le_self_pow (by omega) q
  have eqn : p^k = q^l+(p-q) := by omega
  have hkl : k < l := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right hq.pos h
    have hgap := power_gap hpq hk
    have hqpos := hq.pos
    omega
  have cop := coprime_exponents hq.pos hpq hk eqn
  have dq := base_congruence hq hp hpq.ne (by omega) (by omega) he.symm
  have dp := base_congruence hp hq hpq.ne' (by omega) (by omega) he
  have hq3 : 3 ≤ q := by
    obtain ⟨v,hv⟩ := oq
    have := hq.two_le
    omega
  have k3 : 3 ≤ k := by
    by_contra! h
    obtain rfl : k = 2 := by omega
    exact no_square_collision hp hq3 hkl cop dp eqn
  have cubic : k = 3 → l % 6 ≠ 1 := by
    rintro rfl res
    obtain ⟨rfl,rfl,rfl⟩ := cubic_one_mod_six hp hq3 hkl res dp eqn
    exact bound (by decide)
  have quartic : k = 4 → l % 210 ≠ 1 := by
    rintro rfl res
    exact quartic_one_mod_210 hp hq3 oq hpq hkl res dp eqn
  exact (large p q k l hp hq op oq hpq k3 hkl cubic quartic
    (fun _ _ hm hs ls => collision_totient_bound hp hq.one_lt hpq dp eqn hm hs ls)
    cop dq dp (by omega) eqn).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308324.main := by
  intro small large p k q l hp op hk hq oq hl distinct he
  by_cases ek : k = 1
  · exact Or.inl (by simp [ek])
  by_cases el : l = 1
  · exact Or.inl (by simpa [el] using he)
  refine Or.inr ?_
  rcases lt_trichotomy q p with h | rfl | h
  · exact ordered small large hp hq op oq h (by omega) (by omega) he
  · have pl : q ≤ q^k := Nat.le_self_pow (by omega) q
    have ql : q ≤ q^l := Nat.le_self_pow (by omega) q
    have eqn : q^k = q^l := by omega
    have hkl : k = l := (Nat.pow_right_injective hq.two_le) eqn
    exact (distinct (by rw [hkl])).elim
  · exact he.trans (ordered small large hq hp oq op h (by omega) (by omega) he.symm)

end OMA.R_oeis_a308324_R1
