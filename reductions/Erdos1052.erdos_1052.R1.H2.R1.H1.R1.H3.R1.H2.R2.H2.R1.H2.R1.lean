import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
The second repeated exponent is divisible by 1024, 512, or 256 in the three
fixed-prime branches. Explicit divisors of the shifted prime powers force
a forbidden residue or a square of a simple prime. Large prime witnesses
are certified by Mathlib's Lucas primality theorem. A few candidate factors
came from FactorDB and all divisibility and primality checks below are in Lean.
-/

-- Credit: @Qwer2077

namespace OMA.ExceptionalYCertificates
private theorem lucas_list (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hne : ∀ x ∈ fs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
  subst hqx
  exact hne x hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_64871 : Nat.Prime 64871 := by
  refine lucas_list 64871 7 [(2, 1), (5, 1), (13, 1), (499, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_15569041 : Nat.Prime 15569041 := by
  refine lucas_list 15569041 13 [(2, 4), (3, 1), (5, 1), (64871, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (first | exact prime_64871 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_4228979 : Nat.Prime 4228979 := by
  refine lucas_list 4228979 6 [(2, 1), (13, 1), (311, 1), (523, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_101495497 : Nat.Prime 101495497 := by
  refine lucas_list 101495497 5 [(2, 3), (3, 1), (4228979, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (first | exact prime_4228979 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_10206606161 : Nat.Prime 10206606161 := by
  refine lucas_list 10206606161 3 [(2, 4), (5, 1), (31, 1), (647, 1), (6361, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_50123 : Nat.Prime 50123 := by
  refine lucas_list 50123 2 [(2, 1), (19, 1), (1319, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_359987 : Nat.Prime 359987 := by
  refine lucas_list 359987 2 [(2, 1), (11, 1), (16363, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_11236109 : Nat.Prime 11236109 := by
  refine lucas_list 11236109 2 [(2, 2), (13, 1), (29, 1), (7451, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_604210525367 : Nat.Prime 604210525367 := by
  refine lucas_list 604210525367 5 [(2, 1), (7, 1), (23, 1), (167, 1), (11236109, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_11236109 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_5756335303327029774232177 : Nat.Prime 5756335303327029774232177 := by
  refine lucas_list 5756335303327029774232177 5 [(2, 4), (3, 1), (11, 1), (50123, 1), (359987, 1), (604210525367, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_50123 | exact prime_359987 | exact prime_604210525367 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_88153947312014217055645884838561730504889386039097617619385407998770535521 : Nat.Prime 88153947312014217055645884838561730504889386039097617619385407998770535521 := by
  refine lucas_list 88153947312014217055645884838561730504889386039097617619385407998770535521 7 [(2, 5), (3, 1), (5, 1), (11, 1), (17, 1), (29, 2), (37, 2), (113, 1), (257, 1), (331, 1), (829, 1), (1153, 1), (15569041, 1), (101495497, 1), (10206606161, 1), (5756335303327029774232177, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_15569041 | exact prime_101495497 | exact prime_10206606161 | exact prime_5756335303327029774232177 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_100621057 : Nat.Prime 100621057 := by
  refine lucas_list 100621057 5 [(2, 8), (3, 1), (37, 1), (3541, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_184111 : Nat.Prime 184111 := by
  refine lucas_list 184111 6 [(2, 1), (3, 1), (5, 1), (17, 1), (19, 2)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_453390275713 : Nat.Prime 453390275713 := by
  refine lucas_list 453390275713 5 [(2, 7), (3, 1), (11, 2), (53, 1), (184111, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_184111 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_226695137857 : Nat.Prime 226695137857 := by
  refine lucas_list 226695137857 5 [(2, 6), (3, 1), (11, 2), (53, 1), (184111, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> (first | exact prime_184111 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_2698751641 : Nat.Prime 2698751641 := by
  refine lucas_list 2698751641 7 [(2, 3), (3, 1), (5, 1), (13, 1), (19, 1), (83, 1), (1097, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem prime_16192509847 : Nat.Prime 16192509847 := by
  refine lucas_list 16192509847 3 [(2, 1), (3, 1), (2698751641, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (first | exact prime_2698751641 | norm_num)
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

theorem prime_786433 : Nat.Prime 786433 := by
  refine lucas_list 786433 10 [(2, 18), (3, 1)] (by norm_num) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · norm_num; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

end OMA.ExceptionalYCertificates
namespace OMA.ExceptionalYLevels

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.ExceptionalYCertificates

private theorem shift_divides_twice {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) : 1 + r ^ n.factorization r ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hr

private theorem forced_prime {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (two : q ≠ 2) (hd : q ∣ 2*n) : q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_mul.mp hd).resolve_left (fun h =>
    two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)), hn⟩

private theorem forced_simple_shift {n y r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hr : r ∈ n.primeFactors) (two : r ≠ 2) (simple : r ∉ ({5,y} : Finset ℕ)) :
    r+1 ∣ 2*n := by
  have hp := Nat.prime_of_mem_primeFactors hr
  have pos := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hs : n.factorization r = 1 := by
    by_contra hn
    exact simple ((rep r).mpr ⟨hp, two, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  simpa only [hs, pow_one, Nat.add_comm 1 r] using shift_divides_twice h hr

private theorem not_residue_two {n y q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 →
      p ∉ ({5,y} : Finset ℕ) → p % 3 = 1)
    (cop : q.Coprime (30*y)) (qd : q ∣ 2*n) (bad : q%3 = 2) : False := by
  have qnz : q ≠ 0 := by omega
  have all (p : ℕ) (hp : p ∈ q.primeFactors) : p % 3 = 1 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have clean : ¬ p ∣ 30*y := by
      intro hdiv
      have hg := Nat.dvd_gcd hd hdiv
      change Nat.gcd q (30*y) = 1 at cop
      rw [cop] at hg
      exact prime.ne_one (Nat.dvd_one.mp hg)
    have ntwo : p ≠ 2 := by
      intro e
      subst p
      exact clean (dvd_mul_of_dvd_left (by decide : 2 ∣ 30) y)
    have nthree : p ≠ 3 := by
      intro e
      subst p
      exact clean (dvd_mul_of_dvd_left (by decide : 3 ∣ 30) y)
    have not_rep : p ∉ ({5,y} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl)
      · exact clean (dvd_mul_of_dvd_left (by decide : 5 ∣ 30) y)
      · exact clean (dvd_mul_left _ _)
    exact residues p (forced_prime h.2.ne' prime ntwo (hd.trans qd)) ntwo nthree not_rep
  have cast_prod := congrArg (Nat.cast : ℕ → ZMod 3) (prod_primeFactors_pow_self qnz)
  push_cast at cast_prod
  have q_mod : (q : ZMod 3) = 1 := by
    rw [← cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have peq : (p : ZMod 3) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff' p 1 3).mpr
      (by simpa using all p hp)
    rw [peq, Nat.cast_one, one_pow]
  have := (ZMod.natCast_eq_natCast_iff' q 1 3).mp (by simpa using q_mod)
  omega

-- Evaluate the modular powers without expanding the large integer y^(2^k).
private theorem pow_two_pow_mod (y q k : ℕ) :
    (y^(2^k)) % q = Nat.rec (y % q) (fun _ r => (r*r) % q) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, ih]

private theorem power_level_divisor (y q k e : ℕ) (he : e % 2^(k+1) = 2^k)
    (test : (Nat.rec (y % q) (fun _ r => (r*r) % q) k + 1) % q = 0) :
    q ∣ 1+y^e := by
  have first : q ∣ 1+y^(2^k) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_comm 1, ← Nat.mod_add_mod, pow_two_pow_mod]
    exact test
  exact first.trans (one_add_pow_dvd_of_odd_mul (by simpa [pow_succ, Nat.mul_comm] using he))

private theorem forbidden_level {n y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hy : y ∈ n.primeFactors)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 →
      p ∉ ({5,y} : Finset ℕ) → p % 3 = 1)
    (k q : ℕ) (cop : q.Coprime (30*y)) (bad : q%3 = 2)
    (test : (Nat.rec (y % q) (fun _ r => (r*r) % q) k + 1) % q = 0) :
    n.factorization y % 2^(k+1) ≠ 2^k := by
  intro he
  exact not_residue_two h residues cop
    ((power_level_divisor y q k _ he test).trans (shift_divides_twice h hy)) bad

private theorem y_mem {n y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    y ∈ n.primeFactors := by
  obtain ⟨prime, _, dvs⟩ := (rep y).mp (by simp)
  exact Nat.mem_primeFactors.mpr ⟨prime, (dvd_pow_self y (by decide : 2 ≠ 0)).trans dvs, h.2.ne'⟩

private theorem prime_from_level {n y q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hy : y ∈ n.primeFactors) (hq : q.Prime) (two : q ≠ 2)
    (he : n.factorization y % 2^(k+1) = 2^k)
    (test : (Nat.rec (y % q) (fun _ r => (r*r) % q) k + 1) % q = 0) :
    q ∈ n.primeFactors :=
  forced_prime h.2.ne' hq two
    ((power_level_divisor y q k _ he test).trans (shift_divides_twice h hy))

private theorem prime_from_simple_shift {n y r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hr : r ∈ n.primeFactors) (r_two : r ≠ 2) (simple : r ∉ ({5,y} : Finset ℕ))
    (hq : q.Prime) (q_two : q ≠ 2) (hd : q ∣ r+1) :
    q ∈ n.primeFactors :=
  forced_prime h.2.ne' hq q_two (hd.trans (forced_simple_shift h rep hr r_two simple))

private theorem no_simple_square {n y q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q.Prime) (two : q ≠ 2) (simple : q ∉ ({5,y} : Finset ℕ)) :
    ¬ q^2 ∣ 2*n := by
  intro hd
  have hfac := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2 ≠ 0) h.2.ne')).mp hd
  have clean : ¬ q ∣ 2 := fun he =>
    two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp he)
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) h.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd clean, zero_add] at hfac
  exact simple ((rep q).mpr ⟨hq, two, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr hfac⟩)

-- Double a known divisor when the only other possible residue is excluded.
private theorem double_zero {m k : ℕ} (hk : 0 < k) (h : m % k = 0)
    (excluded : m % (2*k) ≠ k) : m % (2*k) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show k * (2*s) = 2*k*s by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply excluded
    rw [show k * (2*s+1) = 2*k*s+k by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exponent_683 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,683} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 →
      p ∉ ({5,683} : Finset ℕ) → p % 3 = 1)
    (even : Even (n.factorization 683)) :
    1024 ∣ n.factorization 683 ∧ n.factorization 683 % 32768 ≠ 16384 ∧
      n.factorization 683 % 65536 ≠ 32768 := by
  have hy := y_mem h rep
  have fl := forbidden_level h hy residues
  have k1 := fl 1 46649 (by decide) (by decide) (by decide)
  have k2 := fl 2 41 (by decide) (by decide) (by decide)
  have k3 := fl 3 17 (by decide) (by decide) (by decide)
  have k4 := fl 4 58049 (by decide) (by decide) (by decide)
  have k5 := fl 5 257 (by decide) (by decide) (by decide)
  have k6 := fl 6 641 (by decide) (by decide) (by decide)
  have k7 := fl 7 169582337 (by decide) (by decide) (by decide)
  have k8 := fl 8 4811777 (by decide) (by decide) (by decide)
  have k9 := fl 9 13313 (by decide) (by decide) (by decide)
  have k15 : n.factorization 683 % 65536 ≠ 32768 := by
    intro he
    have root := prime_from_level (k := 15) h hy prime_786433
      (by decide) he (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 11 (30*683))
      ((by decide : 11 ∣ 786433+1).trans (forced_simple_shift h rep root (by decide) (by decide)))
      (by decide)
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ?_, fl 14 65537 (by decide) (by decide) (by decide), k15⟩
  have even_mod : n.factorization 683 % 2 = 0 := by
    obtain ⟨b,hb⟩ := even
    omega
  have level2 : n.factorization 683 % 4 = 0 :=
    double_zero (m := n.factorization 683) (k := 2)
      (by decide) even_mod k1
  have level3 : n.factorization 683 % 8 = 0 :=
    double_zero (m := n.factorization 683) (k := 4)
      (by decide) level2 k2
  have level4 : n.factorization 683 % 16 = 0 :=
    double_zero (m := n.factorization 683) (k := 8)
      (by decide) level3 k3
  have level5 : n.factorization 683 % 32 = 0 :=
    double_zero (m := n.factorization 683) (k := 16)
      (by decide) level4 k4
  have level6 : n.factorization 683 % 64 = 0 :=
    double_zero (m := n.factorization 683) (k := 32)
      (by decide) level5 k5
  have level7 : n.factorization 683 % 128 = 0 :=
    double_zero (m := n.factorization 683) (k := 64)
      (by decide) level6 k6
  have level8 : n.factorization 683 % 256 = 0 :=
    double_zero (m := n.factorization 683) (k := 128)
      (by decide) level7 k7
  have level9 : n.factorization 683 % 512 = 0 :=
    double_zero (m := n.factorization 683) (k := 256)
      (by decide) level8 k8
  have level10 : n.factorization 683 % 1024 = 0 :=
    double_zero (m := n.factorization 683) (k := 512)
      (by decide) level9 k9
  exact level10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exponent_43691 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,43691} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 →
      p ∉ ({5,43691} : Finset ℕ) → p % 3 = 1)
    (even : Even (n.factorization 43691)) :
    512 ∣ n.factorization 43691 ∧ n.factorization 43691 % 65536 ≠ 32768 := by
  have hy := y_mem h rep
  have fl := forbidden_level h hy residues
  have k1 := fl 1 29 (by decide) (by decide) (by decide)
  have k2 : n.factorization 43691 % 8 ≠ 4 := by
    intro he
    have p1 := prime_from_level (k := 2) h hy (by norm_num : Nat.Prime 1153)
      (by decide) he (by decide)
    have p2 := prime_from_simple_shift h rep p1 (by decide) (by decide)
      (by norm_num : Nat.Prime 577) (by decide) (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 17 (30*43691))
      ((by decide : 17 ∣ 577+1).trans (forced_simple_shift h rep p2 (by decide) (by decide)))
      (by decide)
  have k3 := fl 3 113 (by decide) (by decide) (by decide)
  have k4 : n.factorization 43691 % 32 ≠ 16 := by
    intro he
    let q : ℕ := 88153947312014217055645884838561730504889386039097617619385407998770535521
    have hq : q.Prime := prime_88153947312014217055645884838561730504889386039097617619385407998770535521
    have root := prime_from_level (k := 4) h hy hq (by decide) he (by decide)
    have bad : 7^2 ∣ 2*n :=
      (by decide : 7^2 ∣ q+1).trans (forced_simple_shift h rep root (by decide) (by decide))
    exact no_simple_square h rep (by norm_num : Nat.Prime 7) (by decide) (by decide) bad
  have k5 := fl 5 129852161 (by decide) (by decide) (by decide)
  have k6 := fl 6 45953 (by decide) (by decide) (by decide)
  have k7 := fl 7 7937 (by decide) (by decide) (by decide)
  have k8 : n.factorization 43691 % 512 ≠ 256 := by
    intro he
    have root := prime_from_level (k := 8) h hy (by norm_num : Nat.Prime 7681)
      (by decide) he (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 23 (30*43691))
      ((by decide : 23 ∣ 7681+1).trans (forced_simple_shift h rep root (by decide) (by decide)))
      (by decide)
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ?_, fl 15 65537 (by decide) (by decide) (by decide)⟩
  have even_mod : n.factorization 43691 % 2 = 0 := by
    obtain ⟨b,hb⟩ := even
    omega
  have level2 : n.factorization 43691 % 4 = 0 :=
    double_zero (m := n.factorization 43691) (k := 2)
      (by decide) even_mod k1
  have level3 : n.factorization 43691 % 8 = 0 :=
    double_zero (m := n.factorization 43691) (k := 4)
      (by decide) level2 k2
  have level4 : n.factorization 43691 % 16 = 0 :=
    double_zero (m := n.factorization 43691) (k := 8)
      (by decide) level3 k3
  have level5 : n.factorization 43691 % 32 = 0 :=
    double_zero (m := n.factorization 43691) (k := 16)
      (by decide) level4 k4
  have level6 : n.factorization 43691 % 64 = 0 :=
    double_zero (m := n.factorization 43691) (k := 32)
      (by decide) level5 k5
  have level7 : n.factorization 43691 % 128 = 0 :=
    double_zero (m := n.factorization 43691) (k := 64)
      (by decide) level6 k6
  have level8 : n.factorization 43691 % 256 = 0 :=
    double_zero (m := n.factorization 43691) (k := 128)
      (by decide) level7 k7
  have level9 : n.factorization 43691 % 512 = 0 :=
    double_zero (m := n.factorization 43691) (k := 256)
      (by decide) level8 k8
  exact level9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exponent_2796203 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ ({5,2796203} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 →
      p ∉ ({5,2796203} : Finset ℕ) → p % 3 = 1)
    (even : Even (n.factorization 2796203)) :
    256 ∣ n.factorization 2796203 ∧ n.factorization 2796203 % 4096 ≠ 2048 ∧
      n.factorization 2796203 % 8192 ≠ 4096 ∧ n.factorization 2796203 % 16384 ≠ 8192 := by
  have hy := y_mem h rep
  have fl := forbidden_level h hy residues
  have k1 := fl 1 781875121721 (by decide) (by decide) (by decide)
  have k2 := fl 2 17 (by decide) (by decide) (by decide)
  have k3 := fl 3 401 (by decide) (by decide) (by decide)
  have k4 : n.factorization 2796203 % 32 ≠ 16 := by
    intro he
    have p1 := prime_from_level (k := 4) h hy (by norm_num : Nat.Prime 1923841)
      (by decide) he (by decide)
    have p2 := prime_from_simple_shift h rep p1 (by decide) (by decide)
      (by norm_num : Nat.Prime 13177) (by decide) (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 11 (30*2796203))
      ((by decide : 11 ∣ 13177+1).trans (forced_simple_shift h rep p2 (by decide) (by decide)))
      (by decide)
  have k5 : n.factorization 2796203 % 64 ≠ 32 := by
    intro he
    have root := prime_from_level (k := 5) h hy prime_100621057 (by decide) he (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 71 (30*2796203))
      ((by decide : 71 ∣ 100621057+1).trans (forced_simple_shift h rep root (by decide) (by decide)))
      (by decide)
  have k6 : n.factorization 2796203 % 128 ≠ 64 := by
    intro he
    have p1 := prime_from_level (k := 6) h hy prime_453390275713
      (by decide) he (by decide)
    have p2 := prime_from_simple_shift h rep p1 (by decide) (by decide)
      prime_226695137857 (by decide) (by decide)
    have p3 := prime_from_simple_shift h rep p2 (by decide) (by decide)
      prime_16192509847 (by decide) (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 1559 (30*2796203))
      ((by decide : 1559 ∣ 16192509847+1).trans
        (forced_simple_shift h rep p3 (by decide) (by decide))) (by decide)
  have k7 := fl 7 257 (by decide) (by decide) (by decide)
  have k11 : n.factorization 2796203 % 4096 ≠ 2048 := by
    intro he
    have root := prime_from_level (k := 11) h hy (by norm_num : Nat.Prime 12289)
      (by decide) he (by decide)
    exact not_residue_two h residues (by decide : Nat.Coprime 1229 (30*2796203))
      ((by decide : 1229 ∣ 12289+1).trans (forced_simple_shift h rep root (by decide) (by decide)))
      (by decide)
  refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ?_, k11,
    fl 12 65537 (by decide) (by decide) (by decide),
    fl 13 114689 (by decide) (by decide) (by decide)⟩
  have even_mod : n.factorization 2796203 % 2 = 0 := by
    obtain ⟨b,hb⟩ := even
    omega
  have level2 : n.factorization 2796203 % 4 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 2)
      (by decide) even_mod k1
  have level3 : n.factorization 2796203 % 8 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 4)
      (by decide) level2 k2
  have level4 : n.factorization 2796203 % 16 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 8)
      (by decide) level3 k3
  have level5 : n.factorization 2796203 % 32 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 16)
      (by decide) level4 k4
  have level6 : n.factorization 2796203 % 64 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 32)
      (by decide) level5 k5
  have level7 : n.factorization 2796203 % 128 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 64)
      (by decide) level6 k6
  have level8 : n.factorization 2796203 % 256 = 0 :=
    double_zero (m := n.factorization 2796203) (k := 128)
      (by decide) level7 k7
  exact level8

end OMA.ExceptionalYLevels

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H2_R1

/-- The remaining uniform bound for the pair d = 11 and y = 683. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    d = 11 → y = 683 →
    (n.factorization 5 = 2 ∨ 4 ∣ n.factorization 5) →
    (1024 ∣ n.factorization y ∧ n.factorization y % 32768 ≠ 16384 ∧
      n.factorization y % 65536 ≠ 32768) → a ≤ A

/-- The remaining uniform bound for the pair d = 17 and y = 43691. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    d = 17 → y = 43691 →
    (n.factorization 5 = 2 ∨ 4 ∣ n.factorization 5) →
    (512 ∣ n.factorization y ∧ n.factorization y % 65536 ≠ 32768) → a ≤ A

/-- The remaining uniform bound for the pair d = 23 and y = 2796203. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    d = 23 → y = 2796203 →
    (n.factorization 5 = 2 ∨ 4 ∣ n.factorization 5) →
    (256 ∣ n.factorization y ∧ n.factorization y % 4096 ≠ 2048 ∧
      n.factorization y % 8192 ≠ 4096 ∧ n.factorization y % 16384 ≠ 8192) → a ≤ A

open OMA.ExceptionalYLevels

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨A1,b1⟩ ⟨A2,b2⟩ ⟨A3,b3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n a d m y perfect aval support threes split modA primeD modD ndvdD modM factors
    lower clean primeY modY size orderY seedY even5 evenY cutoff residues supplier5
    coprime quotient oddY supplierY pair
  have d_ne_five : d ≠ 5 := by rcases pair with ⟨d11,_⟩ | ⟨d17,_⟩ | ⟨d23,_⟩ <;> omega
  have five : n.factorization 5 = 2 ∨ 4 ∣ n.factorization 5 := by
    by_cases multiple : 4 ∣ n.factorization 5
    · exact Or.inr multiple
    · left
      have hm : n.factorization 5 % 4 = 2 := by
        have hm := Nat.dvd_iff_mod_eq_zero.not.mp multiple
        obtain ⟨k,hk⟩ := even5
        omega
      by_contra hnot
      have hlarge : 6 ≤ n.factorization 5 := by omega
      exact d_ne_five (cutoff hlarge hm).1
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (b1 n a 11 m 683 perfect aval support threes split modA primeD modD ndvdD modM
      factors lower clean primeY modY size orderY seedY even5 evenY cutoff residues supplier5
      coprime quotient oddY supplierY rfl rfl five (exponent_683 perfect support residues evenY)).trans
        (le_max_left _ _)
  · exact (b2 n a 17 m 43691 perfect aval support threes split modA primeD modD ndvdD modM
      factors lower clean primeY modY size orderY seedY even5 evenY cutoff residues supplier5
      coprime quotient oddY supplierY rfl rfl five (exponent_43691 perfect support residues evenY)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · exact (b3 n a 23 m 2796203 perfect aval support threes split modA primeD modD ndvdD modM
      factors lower clean primeY modY size orderY seedY even5 evenY cutoff residues supplier5
      coprime quotient oddY supplierY rfl rfl five (exponent_2796203 perfect support residues evenY)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H2_R1
