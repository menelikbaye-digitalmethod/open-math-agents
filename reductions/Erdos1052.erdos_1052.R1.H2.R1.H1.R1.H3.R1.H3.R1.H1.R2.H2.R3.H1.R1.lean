import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.LucasPrimality

/-!
# Odd-valuation prime divisors in the binary exponent 68 modulo 136 branch

Write P = 2879347902817. The factorization of 2^68 + 1 forces 17, 354689 and P
to divide n. If precisely three odd primes divide n to exponent at least two,
they are these three primes. The exponents of 17 and 354689 are multiples of
256 and 32. The three expressions p^e + 1 then have distinct prime divisors
outside this set, each appearing exactly once in n and in its own expression.

The squarefree-part sieve first rules out a square using the negative Pell
equation for discriminant 2. An odd multiplier in the exponent reduces each
candidate prime to a period dividing 128. The finite tables list the possible
sets of divisors in each residue class. Local square tests rule out every
nonempty squarefree part supported on a listed set.

The binary seed, Lucas certificate and odd-successor paths adapt
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R3`.
The order argument uses the supplier lemma from
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1.H2.R1.H3.R1`.
The square-part identity is from
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H4.R1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3_H1_R1

open Pell
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src fact2_eq fact_pos)

private theorem binaryPow {p : ℕ} (a : ZMod p) (e : ℕ) : a^e = npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem periodTests {p a d : ℕ}
    (factors : List ℕ) (hf : d.primeFactorsList = factors)
    (checks : ∀ r ∈ factors, npowBinRec (d / r) (a : ZMod p) ≠ 1) :
    ∀ r : ℕ, r.Prime → r ∣ d → d ≠ 0 → (a : ZMod p)^(d/r) ≠ 1 := by
  intro r hr hd hn
  rw [binaryPow]
  apply checks
  rw [← hf]
  exact Nat.mem_primeFactorsList'.2 ⟨hr, hd, hn⟩

/-- Wall's third prime divisor of 2^68 + 1, certified by Lucas' criterion with witness 15. -/
private theorem thirdPrime : Nat.Prime 2879347902817 := by
  apply lucas_primality _ 15
  · rw [binaryPow]
    decide +kernel
  · intro r hr hd
    exact periodTests (a:=15) [2, 2, 2, 2, 2, 3, 7, 11, 17, 19, 1205951]
      (by decide +kernel) (by decide +kernel) r hr hd (by decide)


private theorem square_part {N : ℕ} (nz : N ≠ 0) :
    let S := N.primeFactors.filter (fun p => N.factorization p % 2=1)
    let y := ∏ p∈N.primeFactors, p^(N.factorization p/2)
    N = (∏ p∈S, p) * y^2 := by
  dsimp only
  rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul]
  split_ifs with h
  · rw [← pow_succ']; congr 1;omega
  · rw [one_mul];congr 1;omega


private theorem eval_pell {p : ℕ} (r : ZMod p) (hr : r * r = 2)
    (b : Solution₁ 2) (m : ℕ) :
    ((b^m).x : ZMod p) + r * ((b^m).y : ZMod p) = ((b.x : ZMod p) + r * b.y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul, pow_succ, ← ih]
    push_cast
    linear_combination -(↑(b ^ m).y * ↑b.y) * hr

/-- A modular certificate that a multiple of p cannot be the first coordinate
of a solution of the negative Pell equation with discriminant 2. -/
theorem pell_obstruction {p X Y k : ℕ} (hX : 0 < X) (hpX : p ∣ X)
    (r : ZMod p) (hr : r * r = 2) (hk : (3 + 2 * r)^k = -1)
    (hne : (-1 : ZMod p) ≠ 1) : X^2 + 1 ≠ 2 * Y^2 := by
  intro h
  let b : Solution₁ 2 := Solution₁.mk 3 2 (by norm_num)
  have fund : IsFundamental b := by
    refine ⟨by decide, by decide, ?_⟩
    intro v hv
    change 3 ≤ v.x
    by_contra! hlt
    have hv2 : v.x = 2 := by omega
    have eqn := v.prop
    rw [hv2] at eqn
    omega
  have hz : (X:ℤ)^2 + 1 = 2 * (Y:ℤ)^2 := by exact_mod_cast h
  let a : Solution₁ 2 := Solution₁.mk (2 * (X:ℤ)^2 + 1) (2 * (X:ℤ) * Y) (by
    linear_combination 4 * (X:ℤ)^2 * hz)
  obtain ⟨m, hm⟩ := fund.eq_pow_of_nonneg (a := a) (by dsimp [a]; positivity)
    (by dsimp [a]; positivity)
  have odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ho
    · have hp := congrArg Solution₁.x hm
      rw [hj, pow_add, Solution₁.x_mul] at hp
      change 2 * (X:ℤ)^2 + 1 = _ at hp
      have rel := (b^j).prop
      have eqn : (b^j).x^2 = (X:ℤ)^2 + 1 := by nlinarith only [hp, rel]
      have pos := Solution₁.x_pow_pos (a := b) (by decide) j
      have x0 : (0:ℤ) < X := by exact_mod_cast hX
      by_cases le : (b^j).x ≤ X
      · nlinarith [sq_nonneg ((X:ℤ)-(b^j).x), mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ (X:ℤ) + (b^j).x by linarith)]
      · have step : (X:ℤ) + 1 ≤ (b^j).x := by omega
        nlinarith [mul_nonneg (sub_nonneg.mpr step) (show 0 ≤ (b^j).x + ((X:ℤ) + 1) by linarith)]
    · exact ho
  have xz := (ZMod.natCast_eq_zero_iff X p).mpr hpX
  have eqn := eval_pell r hr b m
  rw [← hm] at eqn
  simp only [a, b, Solution₁.x_mk, Solution₁.y_mk] at eqn
  push_cast at eqn
  have he : (3 + 2 * r)^m = 1 := by simpa [xz, mul_comm] using eqn.symm
  have hh : ((3 + 2 * r)^k)^m = 1 := by rw [← pow_mul, mul_comm k m, pow_mul, he, one_pow]
  rw [hk, odd.neg_one_pow] at hh
  exact hne hh

/-- For an even exponent, test the squarefree part of the odd half of the successor.
The odd multiplier M preserves a value of minus one. Its purpose is to leave
only a power-of-two period at every candidate prime. -/
private theorem escape_sieve {P e M : ℕ} (Ppos : 0 < P) (epos : 0 < e)
    (ev : Even e) (p4 : P % 4 = 1) (Mrodd : Odd M)
    (nonsq : ∀ X Y : ℕ, 0 < X → P ∣ X → X^2 + 1 ≠ 2 * Y^2)
    (F K : Finset ℕ)
    (period : ∀ q ∈ F, npowBinRec 128 (npowBinRec M (P : ZMod q)) = 1)
    (localPeriod : ∀ l ∈ K, (P : ZMod l)^2 = 1)
    (test : ∀ j : Fin 64,
      ∀ W ∈ (F.filter (fun q => npowBinRec (2 * j.val) (npowBinRec M (P : ZMod q)) = -1)).powerset,
        (∀ l ∈ K, ∃ u : Fin l, (2 * (∏ q ∈ W, q) * u.val^2) % l = 2 % l) → W = ∅)
    (Kpos : ∀ l ∈ K, 0 < l) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∉ F ∧ r ∣ P^e + 1 ∧ (P^e + 1).factorization r % 2 = 1 := by
  let N := (P^e + 1)/2
  have Pmod : (P : ZMod 4) = 1 := by rw [← ZMod.natCast_mod P 4, p4]; decide
  have powmod : P^e % 4 = 1 := by
    have h : ((P^e : ℕ) : ZMod 4) = 1 := by push_cast; rw [Pmod, one_pow]
    exact congrArg ZMod.val h
  have twice : P^e + 1 = 2 * N := by dsimp [N]; omega
  have Nodd : ¬ 2 ∣ N := by dsimp [N]; omega
  have Npos : 0 < N := by have := Nat.pow_pos Ppos (n := e); omega
  let W := N.primeFactors.filter (fun q => N.factorization q % 2 = 1)
  let y := ∏ p ∈ N.primeFactors, p^(N.factorization p/2)
  have splitN : N = (∏ q ∈ W, q) * y^2 := square_part Npos.ne'
  have Wne : W ≠ ∅ := by
    intro empty
    rw [empty, Finset.prod_empty, one_mul] at splitN
    obtain ⟨m, hm⟩ := ev
    have hmpos : 0 < m := by omega
    apply nonsq (P^m) y (Nat.pow_pos Ppos) (dvd_pow_self _ hmpos.ne')
    rw [← pow_mul, show m * 2=e by omega, twice, splitN]
  have rpower (q) (hq : q ∈ W) : q ∣ P^e + 1 := by
    rw [twice]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) 2
  let j : Fin 64 := ⟨(e % 128)/2, by omega⟩
  have hj : 2 * j.val = e % 128 := by
    obtain ⟨t, ht⟩ := ev
    dsimp [j]; omega
  by_contra! hnone
  apply Wne
  apply test j W
  · apply Finset.mem_powerset.mpr
    intro q hq
    obtain ⟨hqN, hpar⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hqN
    have q2 : q ≠ 2 := fun eq => Nodd (eq ▸ Nat.dvd_of_mem_primeFactors hqN)
    have f0 : (2:ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd; exact q2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left pr.ne_one))
    have hfact : (P^e + 1).factorization q % 2 = 1 := by
      rw [twice, Nat.factorization_mul (by decide) Npos.ne', Finsupp.add_apply, f0, zero_add, hpar]
    have hqF : q ∈ F := by
      by_contra hh
      exact (by have := hnone q pr q2 hh (rpower q hq); omega : False)
    refine Finset.mem_filter.mpr ⟨hqF, ?_⟩
    have he0 := (ZMod.natCast_eq_zero_iff _ q).mpr (rpower q hq)
    push_cast at he0
    have hneg : (P : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left he0
    have hper : ((P : ZMod q)^M)^128 = 1 := by simpa only [binaryPow] using period q hqF
    have heM : ((P : ZMod q)^M)^e = -1 := by
      rw [← pow_mul, mul_comm M e, pow_mul, hneg, Mrodd.neg_one_pow]
    rw [← binaryPow, ← binaryPow, hj]
    calc _ = ((P : ZMod q)^M)^e := by
               conv_rhs => rw [← Nat.mod_add_div e 128, pow_add, pow_mul, hper, one_pow, mul_one]
         _ = _ := heM
  · intro l hl
    let u : Fin l := ⟨y % l, Nat.mod_lt _ (Kpos l hl)⟩
    refine ⟨u, ?_⟩
    have hP : (P:ZMod l)^e = 1 := by
      obtain ⟨m, hm⟩ := ev
      rw [show e=2 * m by omega, pow_mul, localPeriod l hl, one_pow]
    have hcast : ((P:ZMod l)^e + 1) = 2 * ((∏ q ∈ W, q:ℕ) : ZMod l) * (y:ZMod l)^2 := by
      have heq := congrArg (fun v : ℕ => (v : ZMod l))
        (show P^e + 1 = 2 * (∏ q ∈ W, q) * y^2 by rw [twice, splitN]; ring)
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using heq
    rw [hP] at hcast
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    simp only [u, ZMod.natCast_mod]
    simpa only [one_add_one_eq_two, Nat.cast_prod] using hcast.symm


/-- An even positive exponent of 354689 forces a prime above 127
outside the entire binary seed, to an odd valuation in the successor. -/
theorem escape_354689 {e : ℕ} (he : 0 < e) (ev : Even e) :
    ∃ r, r.Prime ∧ 128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      r ∣ 354689^e + 1 ∧ (354689^e + 1).factorization r % 2 = 1 := by
  let F : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 2879347902817}
  let K : Finset ℕ := {3, 5, 7, 17}
  let rows : List (Finset ℕ) := [∅, {29, 41, 61}, {89, 113}, {2879347902817}, {97}]
  have rowCheck : ∀ j : Fin 64, (F.filter (fun q =>
      npowBinRec (2 * j.val) (npowBinRec 381465788700480509025 (354689 : ZMod q)) = -1)) ∈ rows := by
    decide +kernel
  have residueCheck : ∀ R ∈ rows, ∀ W ∈ R.powerset,
      (∀ l ∈ K, ∃ u : Fin l, (2 * (∏ q ∈ W, q) * u.val^2) % l = 2 % l) → W = ∅ := by
    decide +kernel
  obtain ⟨r, pr, r2, rF, hd, hv⟩ := escape_sieve (P:=354689) (M:=381465788700480509025)
    (by decide) he ev (by decide) (by decide)
    (fun X Y hX hpX => pell_obstruction (k:=44336) hX hpX (337163 : ZMod 354689) (by decide)
      (by rw [binaryPow]; decide +kernel) (by decide) (Y:=Y))
    F K (by decide +kernel) (by decide +kernel)
    (fun j W hW => residueCheck _ (rowCheck j) W hW) (by decide)
  have nr : r ≠ 354689 := by
    intro eq
    have hpow : r ∣ r^e := dvd_pow_self _ he.ne'
    rw [← eq] at hd
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hd)
  have small : ∀ z : Fin 128, z.val.Prime → z.val ≠ 2 → z.val ∈ F := by decide +kernel
  have bound : 128 ≤ r := by
    by_contra! h
    exact rF (small ⟨r, h⟩ pr r2)
  refine ⟨r, pr, bound, ?_, ?_, hd, hv⟩
  · exact nr
  · exact fun h => rF (h ▸ (show 2879347902817 ∈ F by decide))

/-- An even positive exponent of 2879347902817 forces a prime above 127
outside the entire binary seed, to an odd valuation in the successor. -/
theorem escape_2879347902817 {e : ℕ} (he : 0 < e) (ev : Even e) :
    ∃ r, r.Prime ∧ 128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      r ∣ 2879347902817^e + 1 ∧ (2879347902817^e + 1).factorization r % 2 = 1 := by
  let F : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 354689}
  let K : Finset ℕ := {3, 7, 11, 17, 19}
  let rows : List (Finset ℕ) := [∅, {5, 37, 61, 101, 109}, {41, 73, 89}, {97, 113}, {354689}]
  have rowCheck : ∀ j : Fin 64, (F.filter (fun q =>
      npowBinRec (2 * j.val) (npowBinRec 2713688138336175 (2879347902817 : ZMod q)) = -1)) ∈ rows := by
    decide +kernel
  have residueCheck : ∀ R ∈ rows, ∀ W ∈ R.powerset,
      (∀ l ∈ K, ∃ u : Fin l, (2 * (∏ q ∈ W, q) * u.val^2) % l = 2 % l) → W = ∅ := by
    decide +kernel
  obtain ⟨r, pr, r2, rF, hd, hv⟩ := escape_sieve (P:=2879347902817) (M:=2713688138336175)
    (by decide) he ev (by decide) (by decide)
    (fun X Y hX hpX => pell_obstruction (k:=89979621963) hX hpX (149753551282 : ZMod 2879347902817) (by decide)
      (by rw [binaryPow]; decide +kernel) (by decide) (Y:=Y))
    F K (by decide +kernel) (by decide +kernel)
    (fun j W hW => residueCheck _ (rowCheck j) W hW) (by decide)
  have nr : r ≠ 2879347902817 := by
    intro eq
    have hpow : r ∣ r^e := dvd_pow_self _ he.ne'
    rw [← eq] at hd
    exact pr.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hd)
  have small : ∀ z : Fin 128, z.val.Prime → z.val ≠ 2 → z.val ∈ F := by decide +kernel
  have bound : 128 ≤ r := by
    by_contra! h
    exact rF (small ⟨r, h⟩ pr r2)
  refine ⟨r, pr, bound, ?_, ?_, hd, hv⟩
  · exact fun h => rF (h ▸ (show 354689 ∈ F by decide))
  · exact nr
/-- An even positive exponent of 289 corresponds to a multiple-of-four exponent of 17. -/
theorem escape_289 {e : ℕ} (he : 0 < e) (ev : Even e) :
    ∃ r, r.Prime ∧ 128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      r ∣ 289^e + 1 ∧ (289^e + 1).factorization r % 2 = 1 := by
  let F : Finset ℕ := {3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 354689, 2879347902817}
  let K : Finset ℕ := {3, 5}
  let rows : List (Finset ℕ) := [∅, {41, 73}, {113}, {97}]
  have rowCheck : ∀ j : Fin 64, (F.filter (fun q =>
      npowBinRec (2 * j.val) (npowBinRec 62178923558178322971075 (289 : ZMod q)) = -1)) ∈ rows := by
    decide +kernel
  have residueCheck : ∀ R ∈ rows, ∀ W ∈ R.powerset,
      (∀ l ∈ K, ∃ u : Fin l, (2 * (∏ q ∈ W, q) * u.val^2) % l = 2 % l) → W = ∅ := by
    decide +kernel
  obtain ⟨r, pr, r2, rF, hd, hv⟩ := escape_sieve (P:=289) (M:=62178923558178322971075)
    (by decide) he ev (by decide) (by decide)
    (fun X Y hX hpX => pell_obstruction (k:=4) hX ((show 17 ∣ 289 by decide).trans hpX)
      (6 : ZMod 17) (by decide) (by decide) (by decide) (Y:=Y))
    F K (by decide +kernel) (by decide +kernel)
    (fun j W hW => residueCheck _ (rowCheck j) W hW) (by decide)
  have nr : r ≠ 17 := by
    intro eq
    have hpow : 17 ∣ 289^e := dvd_pow (by decide) he.ne'
    apply (by decide : ¬17 ∣ 1)
    exact (Nat.dvd_add_iff_right hpow).mpr (eq ▸ hd)
  have small : ∀ z : Fin 128, z.val.Prime → z.val ≠ 2 → z.val ≠ 17 → z.val ∈ F := by decide +kernel
  have bound : 128 ≤ r := by
    by_contra! h
    exact rF (small ⟨r, h⟩ pr r2 nr)
  refine ⟨r, pr, bound, ?_, ?_, hd, hv⟩
  · exact fun h => rF (h ▸ (show 354689 ∈ F by decide))
  · exact fun h => rF (h ▸ (show 2879347902817 ∈ F by decide))


private theorem twoMem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors :=
  Nat.prime_two.mem_primeFactors (two_dvd_of_isUnitaryPerfect hn) hn.2.ne'

private theorem nextMem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (h : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors :=
  hq.mem_primeFactors ((cop2 hq h2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp h)) hn.2.ne'

private theorem oddStep {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p % 2 = 1)
    (hq : q.Prime) (h2 : q ≠ 2) (h : q ∣ 1 + p) : q ∈ n.primeFactors :=
  nextMem hn hp hq h2 (h.trans (by
    simpa only [pow_one] using (one_add_pow_dvd_of_odd_mul (z := p) (e0 := 1) he)))

private theorem squareMem {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (he : n.factorization p % 2 = 0) : p ∈ S := by
  have hpos := fact_pos hp
  have prime := Nat.prime_of_mem_primeFactors hp
  exact (hS p).2 ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩

private theorem thirdMem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h17 : 17 ∣ padicValNat 2 n) :
    2879347902817 ∈ n.primeFactors := by
  apply nextMem hn (twoMem hn) thirdPrime (by decide)
  rw [fact2_eq]
  exact (show 2879347902817 ∣ 1 + (2:ℕ)^68 by decide).trans
    (one_add_pow_dvd_of_odd_mul (by omega))


private lemma minus_one_ne_one {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) :
    (-1 : ZMod r) ≠ 1 := by
  intro h
  have z : (2 : ZMod r) = 0 := by linear_combination -h
  have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using z)
  exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)

private lemma pow_eq_minus_one {r x e : ℕ} (rd : r ∣ 1 + x^e) :
    (x : ZMod r)^e = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ r).mpr rd
  push_cast at z
  linear_combination z

/-- Any power-plus-one supplier determines a two-power divisor of r−1. -/
theorem supplier_order_two {r x e : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (rd : r ∣ 1 + x^e) : 2^(e.factorization 2 + 1) ∣ r - 1 := by
  let : Fact r.Prime := ⟨rp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let d := ordCompl[2] e
  let k := e.factorization 2
  let z : ZMod r := (x : ZMod r)^d
  have kd : 2^k * d = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have neg : z^(2^k) = -1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm d, kd]
    exact pow_eq_minus_one rd
  have up : z^(2^(k + 1)) = 1 := by rw [pow_succ, pow_mul, neg, neg_one_sq]
  have plain := minus_one_ne_one rp r2
  have order : orderOf z = 2^(k + 1) :=
    orderOf_eq_prime_pow (fun h => plain (neg.symm.trans h)) up
  have nonzero : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : (2 : ℕ)^k ≠ 0)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one nonzero


private theorem odd_cuts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h17 : 17 ∈ S) (h354 : 354689 ∈ S)
    {q : ℕ} (hq1 : n.factorization q = 1) (uniq : ∀ t ∈ n.primeFactors, t % 3=2 → n.factorization t % 2=1 → t=q)
    (root : 2879347902817 ∈ n.primeFactors) (odd : n.factorization 2879347902817 % 2 = 1) :
    4 ≤ S.card ∧
    (455341 ∈ S ∨ 227671 ∈ S ∨ 149 ∈ S ∨ 191 ∈ S) ∧
    (3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S)) := by
  let L : Finset ℕ := {455341, 227671, 149, 191}
  let R : Finset ℕ := {3161749, 5}
  have l := oddStep hn root odd (q:=455341) (by norm_num) (by decide) (by decide)
  have r := oddStep hn root odd (q:=3161749) (by norm_num) (by decide) (by decide)
  have left : 455341 ∈ S ∨ 227671 ∈ S ∨ 149 ∈ S ∨ 191 ∈ S := by
    by_cases le : n.factorization 455341 % 2 = 0
    · exact Or.inl (squareMem hn hS l (by decide) le)
    have m := oddStep hn l (by omega) (q:=227671) (by norm_num) (by decide) (by decide)
    by_cases me : n.factorization 227671 % 2 = 0
    · exact Or.inr (Or.inl (squareMem hn hS m (by decide) me))
    have a := oddStep hn m (by omega) (q:=149) (by norm_num) (by decide) (by decide)
    have b := oddStep hn m (by omega) (q:=191) (by norm_num) (by decide) (by decide)
    by_cases ae : n.factorization 149 % 2 = 0
    · exact Or.inr (Or.inr (Or.inl (squareMem hn hS a (by decide) ae)))
    have aq := uniq _ a (by decide) (by omega)
    have be : n.factorization 191 % 2 = 0 := by
      by_contra hh
      have := uniq _ b (by decide) (by omega)
      omega
    exact Or.inr (Or.inr (Or.inr (squareMem hn hS b (by decide) be)))
  have right : 3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S) := by
    by_cases re : n.factorization 3161749 % 2 = 0
    · exact Or.inl (squareMem hn hS r (by decide) re)
    have h125 : 125 ∣ 1 + 3161749 ^ n.factorization 3161749 :=
      (show 125 ∣ 1 + 3161749 ^ 1 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=1) (by omega))
    have hd : 5^3 ∣ n := (by decide : Nat.Coprime 125 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn r h125)
    have prime : Nat.Prime 5 := by decide
    have low := (prime.pow_dvd_iff_le_factorization hn.2.ne').1 hd
    have five : 5 ∈ S := (hS 5).mpr ⟨prime, by decide, (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have hev := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3.even_fact_of_mem_S_mod3 hn hS hq1 uniq five (by decide)
    obtain ⟨m, hm⟩ := hev
    exact Or.inr ⟨(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega), five⟩
  refine ⟨?_, left, right⟩
  have lhit : ∃ x ∈ L, x ∈ S := by
    rcases left with h|h|h|h
    · exact ⟨455341, by decide, h⟩
    · exact ⟨227671, by decide, h⟩
    · exact ⟨149, by decide, h⟩
    · exact ⟨191, by decide, h⟩
  have rhit : ∃ y ∈ R, y ∈ S := by
    rcases right with h|⟨_, h⟩
    · exact ⟨3161749, by decide, h⟩
    · exact ⟨5, by decide, h⟩
  obtain ⟨x, hx, xs⟩ := lhit
  obtain ⟨y, hy, ys⟩ := rhit
  have xne : ∀ x ∈ L, ∀ y ∈ R, x ≠ 17 ∧ x ≠ 354689 ∧ x ≠ y := by decide
  have yne : ∀ y ∈ R, y ≠ 17 ∧ y ≠ 354689 := by decide
  obtain ⟨x17, x354, xy⟩ := xne x hx y hy
  obtain ⟨y17, y354⟩ := yne y hy
  let T : Finset ℕ := {x, y, 17, 354689}
  have ht : T ⊆ S := Finset.insert_subset xs (Finset.insert_subset ys (Finset.insert_subset h17 (Finset.singleton_subset_iff.mpr h354)))
  calc 4 = T.card := by simp [T, x17, x354, xy, y17, y354]
       _ ≤ _ := Finset.card_le_card ht


/-- With exactly three repeated odd primes, every other odd divisor is simple.
Chains of factors of p + 1 then exclude seven valuation classes at 17 and four at 354689. -/
theorem three_exponents {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hcore : S = {17, 354689, 2879347902817})
    {q : ℕ} (uniq : ∀ t ∈ n.primeFactors, t % 3=2 → n.factorization t % 2=1 → t=q)
    (h17pf : 17 ∈ n.primeFactors) (h354pf : 354689 ∈ n.primeFactors)
    (ev17 : Even (n.factorization 17)) (ev354 : Even (n.factorization 354689)) :
    256 ∣ n.factorization 17 ∧ 32 ∣ n.factorization 354689 := by
  let core : Finset ℕ := {17, 354689, 2879347902817}
  change S = core at hcore
  have simple {p : ℕ} (mem : p ∈ n.primeFactors) (odd : p ≠ 2) (out : p ∉ core) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors mem
    have pos := fact_pos mem
    by_contra hh
    have sq := (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact out (hcore ▸ (hS p).mpr ⟨pr, odd, sq⟩)
  have edge {p r : ℕ} (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (out : p ∉ core)
      (pr : r.Prime) (r2 : r ≠ 2) (d : r ∣ 1 + p) : r ∈ n.primeFactors := by
    apply nextMem hn pm pr r2
    simpa [simple pm p2 out] using d
  have double {x y : ℕ} (xm : x ∈ n.primeFactors) (x2 : x ≠ 2) (xo : x ∉ core)
      (ym : y ∈ n.primeFactors) (y2 : y ≠ 2) (yo : y ∉ core)
      (xm3 : x % 3=2) (ym3 : y % 3=2) (ne : x ≠ y) : False := by
    exact ne ((uniq _ xm xm3 (by rw [simple xm x2 xo])).trans
      (uniq _ ym ym3 (by rw [simple ym y2 yo])).symm)
  have square {p r : ℕ} (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (po : p ∉ core)
      (pr : r.Prime) (r2 : r ≠ 2) (out : r ∉ core) (dv : r * r ∣ 1 + p) : False := by
    have hd := dvd_two_mul_of_src hn pm (show r * r ∣ 1 + p^n.factorization p by simpa [simple pm p2 po] using dv)
    have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq hn.2.ne' pr r2 hd
    exact out (hcore ▸ (hS r).mpr ⟨pr, r2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr low⟩)
  have meet {p t r : ℕ} (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (po : p ∉ core)
      (tm : t ∈ n.primeFactors) (t2 : t ≠ 2) (to' : t ∉ core) (ne : p ≠ t)
      (pr : r.Prime) (r2 : r ≠ 2) (out : r ∉ core) (dp : r ∣ 1 + p) (dt : r ∣ 1 + t) : False := by
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src hn pm tm ne
      (show r ∣ 1 + p^n.factorization p by simpa [simple pm p2 po] using dp)
      (show r ∣ 1 + t^n.factorization t by simpa [simple tm t2 to'] using dt)
    have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq hn.2.ne' pr r2 hd
    exact out (hcore ▸ (hS r).mpr ⟨pr, r2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr low⟩)
  have exclude17_1 (he : n.factorization 17 % 4 = 2) : False := by
    have h5 := nextMem hn h17pf (q:=5) (by norm_num) (by decide)
      ((show 5 ∣ 1 + (17:ℕ)^2 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 2) = 2)))
    have h29 := nextMem hn h17pf (q:=29) (by norm_num) (by decide)
      ((show 29 ∣ 1 + (17:ℕ)^2 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 2) = 2)))
    exact double h5 (by decide) (by decide) h29 (by decide) (by decide) (by decide) (by decide) (by decide)
  have exclude17_2 (he : n.factorization 17 % 8 = 4) : False := by
    have h41761 := nextMem hn h17pf (q:=41761) (by norm_num) (by decide)
      ((show 41761 ∣ 1 + (17:ℕ)^4 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 4) = 4)))
    have h19 := edge (r:=19) h41761 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h157 := edge (r:=157) h41761 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h79 := edge (r:=79) h157 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact meet (r:=5) h19 (by decide) (by decide) h79 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have exclude17_3 (he : n.factorization 17 % 16 = 8) : False := by
    have h18913 := nextMem hn h17pf (q:=18913) (by norm_num) (by decide)
      ((show 18913 ∣ 1 + (17:ℕ)^8 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 8) = 8)))
    exact square (r:=7) h18913 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  have exclude17_4 (he : n.factorization 17 % 32 = 16) : False := by
    have h257 := nextMem hn h17pf (q:=257) (by norm_num) (by decide)
      ((show 257 ∣ 1 + (17:ℕ)^16 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 16) = 16)))
    have h43 := edge (r:=43) h257 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h11 := edge (r:=11) h43 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact double h257 (by decide) (by decide) h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have exclude17_5 (he : n.factorization 17 % 64 = 32) : False := by
    have h1409 := nextMem hn h17pf (q:=1409) (by norm_num) (by decide)
      ((show 1409 ∣ 1 + (17:ℕ)^32 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 32) = 32)))
    have h5 := edge (r:=5) h1409 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact double h1409 (by decide) (by decide) h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have exclude17_6 (he : n.factorization 17 % 128 = 64) : False := by
    have h769 := nextMem hn h17pf (q:=769) (by norm_num) (by decide)
      ((show 769 ∣ 1 + (17:ℕ)^64 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 64) = 64)))
    have h5 := edge (r:=5) h769 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    have h11 := edge (r:=11) h769 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact double h11 (by decide) (by decide) h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have exclude17_7 (he : n.factorization 17 % 256 = 128) : False := by
    have h3329 := nextMem hn h17pf (q:=3329) (by norm_num) (by decide)
      ((show 3329 ∣ 1 + (17:ℕ)^128 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 17 % (2 * 128) = 128)))
    exact square (r:=3) h3329 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  have exclude354689_1 (he : n.factorization 354689 % 4 = 2) : False := by
    have h23609 := nextMem hn h354pf (q:=23609) (by norm_num) (by decide)
      ((show 23609 ∣ 1 + (354689:ℕ)^2 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 354689 % (2 * 2) = 2)))
    have h5 := edge (r:=5) h23609 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact double h23609 (by decide) (by decide) h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have exclude354689_2 (he : n.factorization 354689 % 8 = 4) : False := by
    have h46633 := nextMem hn h354pf (q:=46633) (by norm_num) (by decide)
      ((show 46633 ∣ 1 + (354689:ℕ)^4 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 354689 % (2 * 4) = 4)))
    have h3331 := edge (r:=3331) h46633 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact square (r:=7) h3331 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  have exclude354689_3 (he : n.factorization 354689 % 16 = 8) : False := by
    have h7793 := nextMem hn h354pf (q:=7793) (by norm_num) (by decide)
      ((show 7793 ∣ 1 + (354689:ℕ)^8 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 354689 % (2 * 8) = 8)))
    exact square (r:=3) h7793 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  have exclude354689_4 (he : n.factorization 354689 % 32 = 16) : False := by
    have h23873 := nextMem hn h354pf (q:=23873) (by norm_num) (by decide)
      ((show 23873 ∣ 1 + (354689:ℕ)^16 by decide).trans (one_add_pow_dvd_of_odd_mul (by omega : n.factorization 354689 % (2 * 16) = 16)))
    have h23 := edge (r:=23) h23873 (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact double h23873 (by decide) (by decide) h23 (by decide) (by decide) (by decide) (by decide) (by decide)
  have liftDiv {e m : ℕ} (mpos : 0 < m) (hm : m ∣ e) (avoid : e % (2 * m) ≠ m) : 2 * m ∣ e := by
    obtain ⟨j, hj⟩ := hm
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, by rw [hj, hi];ring⟩
    · exfalso
      apply avoid
      have he : e = 2 * m * i + m := by rw [hj, hi];ring
      rw [he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h17v1 : 4 ∣ n.factorization 17 := liftDiv (m:=2) (by decide) ev17.two_dvd exclude17_1
  have h17v2 : 8 ∣ n.factorization 17 := liftDiv (m:=4) (by decide) h17v1 exclude17_2
  have h17v3 : 16 ∣ n.factorization 17 := liftDiv (m:=8) (by decide) h17v2 exclude17_3
  have h17v4 : 32 ∣ n.factorization 17 := liftDiv (m:=16) (by decide) h17v3 exclude17_4
  have h17v5 : 64 ∣ n.factorization 17 := liftDiv (m:=32) (by decide) h17v4 exclude17_5
  have h17v6 : 128 ∣ n.factorization 17 := liftDiv (m:=64) (by decide) h17v5 exclude17_6
  have h17v7 : 256 ∣ n.factorization 17 := liftDiv (m:=128) (by decide) h17v6 exclude17_7
  have h354689v1 : 4 ∣ n.factorization 354689 := liftDiv (m:=2) (by decide) ev354.two_dvd exclude354689_1
  have h354689v2 : 8 ∣ n.factorization 354689 := liftDiv (m:=4) (by decide) h354689v1 exclude354689_2
  have h354689v3 : 16 ∣ n.factorization 354689 := liftDiv (m:=8) (by decide) h354689v2 exclude354689_3
  have h354689v4 : 32 ∣ n.factorization 354689 := liftDiv (m:=16) (by decide) h354689v3 exclude354689_4
  exact ⟨h17v7, h354689v4⟩

/-- In the three-prime case the odd-valuation witnesses in the three successors
are distinct. Each is simple, so it can receive only one copy from the entire
unitary-divisor product. -/
theorem triple_witnesses {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (core : S = {17, 354689, 2879347902817}) (h17 : 256 ∣ n.factorization 17)
    (ev354 : Even (n.factorization 354689)) (evP : Even (n.factorization 2879347902817)) :
    ∃ f : ℕ → ℕ, Set.InjOn f (S : Set ℕ) ∧ ∀ p ∈ S,
      f p ∈ n.primeFactors ∧ 128 ≤ f p ∧ f p ∉ S ∧ n.factorization (f p) = 1 ∧
      (p^n.factorization p + 1).factorization (f p) = 1 ∧
      2^((n.factorization p).factorization 2 + 1) ∣ f p - 1 := by
  classical
  have mem {p} (hp : p ∈ S) : p ∈ n.primeFactors :=
    ((hS p).mp hp).1.mem_primeFactors ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS p).mp hp).2.2) hn.2.ne'
  have pick (p) (hp : p ∈ S) : ∃ r, r.Prime ∧ 128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      r ∣ p^n.factorization p + 1 ∧ (p^n.factorization p + 1).factorization r % 2 = 1 := by
    have pos := fact_pos (mem hp)
    rw [core] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · obtain ⟨k, hk⟩ := h17
      have half : 0 < 128 * k := by omega
      have even : Even (128 * k) := ⟨64 * k, by omega⟩
      have alt := escape_289 half even
      have he : 289^(128 * k) = 17^n.factorization 17 := by
        rw [show (289:ℕ)=17^2 by decide, ← pow_mul, hk]; congr 1;omega
      rwa [he] at alt
    · exact escape_354689 pos ev354
    · exact escape_2879347902817 pos evP
  let f p := if hp : p ∈ S then (pick p hp).choose else 0
  have spec (p) (hp : p ∈ S) := (pick p hp).choose_spec
  have chosen (p) (hp : p ∈ S) : f p = (pick p hp).choose := dif_pos hp
  have props (p) (hp : p ∈ S) :
      (f p).Prime ∧ 128 ≤ f p ∧ f p ∉ S ∧ f p ∣ 1 + p^n.factorization p := by
    rw [chosen p hp]
    obtain ⟨pr, big, ne1, ne2, dv, -⟩ := spec p hp
    refine ⟨pr, big, ?_, by simpa only [add_comm] using dv⟩
    rw [core];simp [ne1, ne2, show (pick p hp).choose ≠ 17 by omega]
  have expone {r} (hr : r ∈ n.primeFactors) (r2 : r ≠ 2) (out : r ∉ S) :
      n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := fact_pos hr
    by_contra hh
    exact out ((hS r).mpr ⟨pr, r2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  refine ⟨f, ?_, ?_⟩
  · intro p hp z hz eq
    by_contra ne
    obtain ⟨pr, big, out, dp⟩ := props p hp
    have dz := (props z hz).2.2.2
    rw [← eq] at dz
    have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src hn (mem hp) (mem hz) ne dp dz
    have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq hn.2.ne' pr (by omega) dbl
    exact out ((hS _).mpr ⟨pr, by omega, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr low⟩)
  · intro p hp
    obtain ⟨pr, big, out, dv⟩ := props p hp
    have rm := nextMem hn (mem hp) pr (by omega) dv
    have one := expone rm (by omega) out
    have ord := supplier_order_two pr (by omega) dv
    refine ⟨rm, big, out, one, ?_, ord⟩
    have val := (spec p hp).2.2.2.2.2
    rw [← chosen p hp] at val
    by_contra hx
    have hs : (f p)^2 ∣ p^n.factorization p + 1 :=
      (pr.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have hs' := dvd_two_mul_of_src hn (mem hp) (show f p * f p ∣ 1 + p^n.factorization p by simpa [sq, add_comm] using hs)
    have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq hn.2.ne' pr (by omega) hs'
    omega

private theorem witness_sizes {e d r t : ℕ} (hr : r.Prime) (tp : t.Prime) (ht : 128 ≤ t)
    (e0 : 0 < e) (d0 : 0 < d) (ed : 256 ∣ e) (dd : 32 ∣ d)
    (ro : 2^(e.factorization 2 + 1) ∣ r - 1) (to' : 2^(d.factorization 2 + 1) ∣ t - 1) :
    7681 ≤ r ∧ 193 ≤ t := by
  have low (e k : ℕ) (ep : 0 < e) (dv : 2^k ∣ e) :
      2^(k + 1) ∣ 2^(e.factorization 2 + 1) := by
    have le := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp dv
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨j, hj⟩ := (low e 8 e0 ed).trans ro
  obtain ⟨u, hu⟩ := (low d 5 d0 dd).trans to'
  norm_num at hj hu
  have tbound : 193 ≤ t := by
    by_contra! hh
    have et : t = 129 := by omega
    rw [et] at tp
    norm_num at tp
  refine ⟨?_, tbound⟩
  have small : ∀ i : Fin 15, ¬ (512 * i.val + 1).Prime  := by
    intro i
    fin_cases i <;> norm_num
  by_contra! hlt
  have hp := hr.two_le
  have hJ : j < 15 := by omega
  exact small ⟨j, hJ⟩ (by rwa [show 512 * j + 1=r by omega])

/-- Exactly three repeated odd primes, with an injective choice of simple prime divisors. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → padicValNat 2 n % 136 = 68 →
    17 ∈ S → 354689 ∈ S → Even (n.factorization 17) → Even (n.factorization 354689) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S = {17, 354689, 2879347902817} → 256 ∣ n.factorization 17 → 32 ∣ n.factorization 354689 →
    Even (n.factorization 2879347902817) →
    (∃ f : ℕ → ℕ, 7681 ≤ f 17 ∧ 193 ≤ f 354689 ∧ Set.InjOn f (S : Set ℕ) ∧ ∀ p ∈ S,
      f p ∈ n.primeFactors ∧ 128 ≤ f p ∧ f p ∉ S ∧ n.factorization (f p) = 1 ∧
      (p^n.factorization p + 1).factorization (f p) = 1 ∧
      2^((n.factorization p).factorization 2 + 1) ∣ f p - 1) →
    padicValNat 2 n ≤ A

/-- At least four repeated odd primes and an even exponent at the third binary prime. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → padicValNat 2 n % 136 = 68 →
    17 ∈ S → 354689 ∈ S → Even (n.factorization 17) → Even (n.factorization 354689) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    2879347902817 ∈ S → 4 ≤ S.card → Even (n.factorization 2879347902817) →
    (∃ r ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
      128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      128 ≤ t ∧ t ≠ 354689 ∧ t ≠ 2879347902817 ∧
      (354689^n.factorization 354689 + 1).factorization r % 2 = 1 ∧
      (2879347902817^n.factorization 2879347902817 + 1).factorization t % 2 = 1 ∧
      2^((n.factorization 354689).factorization 2 + 1) ∣ r - 1 ∧
      2^((n.factorization 2879347902817).factorization 2 + 1) ∣ t - 1 ∧
      (r=t → r ∈ S ∧ 4 ≤ S.card)) →
    padicValNat 2 n ≤ A

/-- An odd exponent at the third binary prime forces two disjoint sets to meet S. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    n.factorization 3 = 1 → padicValNat 2 n % 136 = 68 →
    17 ∈ S → 354689 ∈ S → Even (n.factorization 17) → Even (n.factorization 354689) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    2879347902817 ∈ n.primeFactors → Odd (n.factorization 2879347902817) →
    4 ≤ S.card → (455341 ∈ S ∨ 227671 ∈ S ∨ 149 ∈ S ∨ 191 ∈ S) →
    (3161749 ∈ S ∨ (5^4 ∣ n ∧ 5 ∈ S)) →
    (∃ r ∈ n.primeFactors, 128 ≤ r ∧ r ≠ 354689 ∧ r ≠ 2879347902817 ∧
      (354689^n.factorization 354689 + 1).factorization r % 2 = 1 ∧
      2^((n.factorization 354689).factorization 2 + 1) ∣ r - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3.H1 := by
  rintro ⟨D, threeCase⟩ ⟨A, evenCase⟩ ⟨B, oddCase⟩
  refine ⟨max D (max A B), ?_⟩
  intro n hn S hS hcount _hproduct h3 ha h17 h354 e17 e354 unique src
  have root := thirdMem hn (by omega) (by omega)
  have h354pf : 354689 ∈ n.primeFactors :=
    (hS 354689).mp h354 |>.1.mem_primeFactors
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS 354689).mp h354).2.2) hn.2.ne'
  obtain ⟨r, rp, rl, rne, rnp, rd, rv⟩ := escape_354689 (fact_pos h354pf) e354
  have rs : r ∣ 1 + 354689^n.factorization 354689 := by rwa [add_comm]
  have rmem := nextMem hn h354pf rp (by omega) rs
  have rorder := supplier_order_two rp (by omega) rs
  rcases Nat.even_or_odd (n.factorization 2879347902817) with evenP|oddP
  · have rootS := squareMem hn hS root (by decide) (Nat.even_iff.mp evenP)
    let core : Finset ℕ := {17, 354689, 2879347902817}
    have coreS : core ⊆ S := Finset.insert_subset h17 (Finset.insert_subset h354 (Finset.singleton_subset_iff.mpr rootS))
    obtain ⟨t, tp, tl, tne, tnp, td, tv⟩ := escape_2879347902817 (fact_pos root) evenP
    have ts : t ∣ 1 + 2879347902817^n.factorization 2879347902817 := by rwa [add_comm]
    have tmem := nextMem hn root tp (by omega) ts
    have torder := supplier_order_two tp (by omega) ts
    have collision (eq : r = t) : r ∈ S ∧ 4 ≤ S.card := by
      subst t
      have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src hn h354pf root (by decide) rs ts
      have rr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.le_fact_of_sq hn.2.ne' rp (by omega) dbl
      have rS := (hS r).mpr ⟨rp, by omega, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr rr⟩
      have rout : r ∉ core := by simp [core, rne, rnp, show r ≠ 17 by omega]
      refine ⟨rS, ?_⟩
      calc 4 = (insert r core).card := by rw [Finset.card_insert_of_notMem rout]; decide
           _ ≤ S.card := Finset.card_le_card (Finset.insert_subset rS coreS)
    by_cases small : S.card ≤ 3
    · have eqcore : S = core := (Finset.eq_of_subset_of_card_le coreS
          (small.trans (show 3 ≤ core.card by decide))).symm
      have keep := unique
      obtain ⟨q, _, _, _, _, uniq, _⟩ := unique
      have h17pf : 17 ∈ n.primeFactors := ((hS 17).mp h17).1.mem_primeFactors
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS 17).mp h17).2.2) hn.2.ne'
      obtain ⟨v17, v354⟩ := three_exponents hn hS eqcore uniq h17pf h354pf e17 e354
      obtain ⟨f, inj, wit⟩ := triple_witnesses hn hS eqcore v17 e354 evenP
      have r17 := wit 17 h17
      have r354 := wit 354689 h354
      obtain ⟨lo17, lo354⟩ := witness_sizes (Nat.prime_of_mem_primeFactors r17.1)
        (Nat.prime_of_mem_primeFactors r354.1) r354.2.1
        (fact_pos h17pf) (fact_pos h354pf) v17 v354 r17.2.2.2.2.2 r354.2.2.2.2.2
      exact (threeCase n hn S hS hcount h3 ha h17 h354 e17 e354 keep src eqcore v17 v354 evenP ⟨f, lo17, lo354, inj, wit⟩).trans (le_max_left _ _)
    exact (evenCase n hn S hS hcount h3 ha h17 h354 e17 e354 unique src rootS (by omega) evenP
      ⟨r, rmem, t, tmem, rl, rne, rnp, tl, tne, tnp, rv, tv, rorder, torder, collision⟩).trans ((le_max_left A B).trans (le_max_right _ _))
  · have keep := unique
    obtain ⟨q, _, _, _, hq1, uniq, _⟩ := unique
    obtain ⟨four, left, right⟩ := odd_cuts hn hS h17 h354 hq1 uniq root (Nat.odd_iff.mp oddP)
    apply ((le_max_right A B).trans (le_max_right D _)).trans'
    exact oddCase n hn S hS hcount h3 ha h17 h354 e17 e354
      keep src root oddP four left right ⟨r, rmem, rl, rne, rnp, rv, rorder⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3_H1_R1
