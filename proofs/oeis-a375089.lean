import OMAStatements.S_oeis_a375089

/-!
The record conjecture fails at j = 3: compare a(1440) with a(1500).
Any modulus with period 3000 divides gcd(F(3000), F(3001) - 1), which has
exactly 515396075520 divisors. At period 2880, the modulus 858241 has
that exact period. It can be multiplied by any divisor of
gcd(F(2880), F(2881) - 1) / 858241; all these moduli still have period 2880.
This quotient has 41 pairwise coprime factors greater than one, so it
already yields at least 2199023255552 distinct moduli.

Candidate factors were read from the TKoz Fibonacci factor table
(https://fdb.tkoz.me/tables/fibonacci). The Lean proof checks the products,
coprimality and period residues and certifies all primes used for the
upper bound by Lucas tests with explicit recursive factorizations.
-/

namespace PisanoPeriodWork

open OMA.S_oeis_a375089

def Returns (m k : ℕ) : Prop :=
  Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m]

theorem returnsModDvd {d m k : ℕ} (h : d ∣ m) (hk : Returns m k) : Returns d k :=
  ⟨hk.1.of_dvd h, hk.2.of_dvd h⟩

theorem returnAtPisano {m k : ℕ} (hk : 0 < k) (h : Returns m k) :
    0 < pisano m ∧ Returns m (pisano m) := by
  exact Nat.sInf_mem (s := {a : ℕ | 0 < a ∧ Returns m a}) ⟨k, hk, h⟩

theorem pisanoLeOfReturn {m k : ℕ} (hk : 0 < k) (h : Returns m k) : pisano m ≤ k :=
  Nat.sInf_le (s := {a : ℕ | 0 < a ∧ Returns m a}) ⟨hk, h⟩

private theorem shift {m p : ℕ} (h : Returns m p) (k : ℕ) :
    Nat.fib (p + k) ≡ Nat.fib k [MOD m] ∧
      Nat.fib (p + (k + 1)) ≡ Nat.fib (k + 1) [MOD m] := by
  induction k with
  | zero => simpa only [Returns, Nat.add_zero, Nat.zero_add, Nat.fib_zero, Nat.fib_one] using h
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hh : Nat.fib (p + k + 2) ≡ Nat.fib (k + 2) [MOD m] := by
        rw [Nat.fib_add_two, Nat.fib_add_two]
        simpa only [Nat.add_assoc] using ih.1.add ih.2
      simpa only [Nat.add_assoc] using hh

private theorem shiftReturns {m p k : ℕ} (h : Returns m p) :
    Returns m (p + k) ↔ Returns m k := by
  have h' := shift h k
  have h₁ : Nat.fib (p + k + 1) ≡ Nat.fib (k + 1) [MOD m] := by
    simpa only [Nat.add_assoc] using h'.2
  constructor
  · intro hpk
    exact ⟨h'.1.symm.trans hpk.1, h₁.symm.trans hpk.2⟩
  · intro hk
    exact ⟨h'.1.trans hk.1, h₁.trans hk.2⟩

theorem returnsOfDvd {m p k : ℕ} (hp : Returns m p) (hk : p ∣ k) : Returns m k := by
  obtain ⟨a, rfl⟩ := hk
  induction a with
  | zero => simp [Returns, Nat.ModEq]
  | succ a ih =>
      rw [Nat.mul_succ, Nat.add_comm]
      exact (shiftReturns hp).mpr ih

theorem pisanoDvdOfReturn {m k : ℕ} (hk : 0 < k) (h : Returns m k) : pisano m ∣ k := by
  obtain ⟨hp0, hp⟩ := returnAtPisano hk h
  have go (u : ℕ) (hu : Returns m u) : pisano m ∣ u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases hu0 : u = 0
      · simp [hu0]
      have hpu := pisanoLeOfReturn (Nat.pos_of_ne_zero hu0) hu
      have hs : Returns m (u - pisano m) := by
        apply (shiftReturns hp).mp
        simpa only [Nat.add_sub_of_le hpu] using hu
      have hd := ih (u - pisano m) (by omega) hs
      have hadd := Nat.dvd_add (dvd_refl (pisano m)) hd
      simpa only [Nat.add_sub_of_le hpu] using hadd
  exact go k h

theorem pisanoEqLift {d m k : ℕ} (hd : d ∣ m) (hkd : pisano d = k)
    (hk : 0 < k) (hm : Returns m k) : pisano m = k := by
  have hp := returnAtPisano hk hm
  have hle := pisanoLeOfReturn hk hm
  have hdvd : k ∣ pisano m := hkd ▸ pisanoDvdOfReturn hp.1 (returnsModDvd hd hp.2)
  exact Nat.le_antisymm hle (Nat.le_of_dvd hp.1 hdvd)

theorem returnsIffDvdGcd (m k : ℕ) :
    Returns m k ↔ m ∣ Nat.gcd (Nat.fib k) (Nat.fib (k + 1) - 1) := by
  have h₁ : 1 ≤ Nat.fib (k + 1) := by
    exact Nat.fib_pos.mpr (by omega)
  rw [Returns, Nat.modEq_zero_iff_dvd, Nat.dvd_gcd_iff]
  rw [← (Nat.modEq_iff_dvd' h₁)]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

set_option maxRecDepth 14000 in
private theorem divisorCases : ∀ p : Fin 2881,
    0 < p.val → p.val ∣ 2880 →
      p.val = 2880 ∨ p.val ∣ 1440 ∨ p.val ∣ 960 ∨ p.val ∣ 576 := by
  decide +kernel

theorem period858241 : pisano 858241 = 2880 := by
  have hret : Returns 858241 2880 := by norm_num [Returns, Nat.ModEq]
  have h₁ : ¬ Returns 858241 1440 := by norm_num [Returns, Nat.ModEq]
  have h₂ : ¬ Returns 858241 960 := by norm_num [Returns, Nat.ModEq]
  have h₃ : ¬ Returns 858241 576 := by norm_num [Returns, Nat.ModEq]
  obtain ⟨hp, hpr⟩ := returnAtPisano (by decide) hret
  have hle := pisanoLeOfReturn (by decide) hret
  have hd := pisanoDvdOfReturn (by decide) hret
  rcases divisorCases ⟨pisano 858241, by omega⟩ hp hd with hc | hc | hc | hc
  · exact hc
  · exact (h₁ (returnsOfDvd hpr hc)).elim
  · exact (h₂ (returnsOfDvd hpr hc)).elim
  · exact (h₃ (returnsOfDvd hpr hc)).elim

end PisanoPeriodWork
namespace PisanoCountWork

private def powmod (p a n : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
    (fun b _ t => if b then (t * t % p * a) % p else t * t % p) n

private theorem cast_powmod (p a n : ℕ) :
    ((powmod p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp [powmod, Nat.binaryRec_zero, ZMod.natCast_mod]
  | bit b n h ih =>
    unfold powmod
    rw [Nat.binaryRec_eq _ _ (Or.inr h)]
    change ((if b then (powmod p a n * powmod p a n % p * a) % p
      else powmod p a n * powmod p a n % p : ℕ) : ZMod p) = _
    cases b
    · simp only [Bool.false_eq_true, if_false, ZMod.natCast_mod, Nat.cast_mul, ih]
      change (a : ZMod p) ^ n * (a : ZMod p) ^ n = (a : ZMod p) ^ (2 * n)
      rw [two_mul, pow_add]
    · simp only [if_true, ZMod.natCast_mod, Nat.cast_mul, ih]
      change (a : ZMod p) ^ n * (a : ZMod p) ^ n * (a : ZMod p) = (a : ZMod p) ^ (2 * n + 1)
      rw [pow_succ, two_mul, pow_add]

private theorem dvd_prod_list {q : ℕ} (hq : q.Prime) {xs : List ℕ}
    (h : q ∣ xs.prod) : ∃ y ∈ xs, q ∣ y := by
  induction xs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, hy, hq⟩ := ih h
      exact ⟨y, by simp [hy], hq⟩

private theorem cert_prime (p a : ℕ) (ps : List (ℕ × ℕ)) (hp : 1 < p)
    (hprod : (ps.map fun z => z.1 ^ z.2).prod = p - 1)
    (hpr : ∀ pe ∈ ps, pe.1.Prime)
    (hpow : powmod p a (p - 1) = 1)
    (hres : ps.all (fun z => powmod p a ((p - 1) / z.1) != 1) = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_powmod, hpow, Nat.cast_one]
  · intro q hq hd H
    rw [← hprod] at hd
    obtain ⟨y, hy, hydiv⟩ := dvd_prod_list hq hd
    obtain ⟨⟨r, e⟩, hre, rfl⟩ := List.mem_map.mp hy
    have hqr := hq.dvd_of_dvd_pow hydiv
    have hr : r.Prime := hpr _ hre
    have eq : r = q := (hr.dvd_iff_eq hq.ne_one).mp hqr
    subst r
    have htest := List.all_eq_true.mp hres _ hre
    have hcast : ((powmod p a ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_powmod, Nat.cast_one, H]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : powmod p a ((p - 1) / q) < p := by
      unfold powmod
      rw [Nat.binaryRec]
      split
      · exact Nat.mod_lt _ (by omega)
      · dsimp only
        split <;> exact Nat.mod_lt _ (by omega)
    change powmod p a ((p - 1) / q) % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at hmod
    simp [hmod] at htest

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate2 : Nat.Prime 2 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate3 : Nat.Prime 3 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate5 : Nat.Prime 5 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate11 : Nat.Prime 11 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate31 : Nat.Prime 31 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate41 : Nat.Prime 41 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate61 : Nat.Prime 61 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate101 : Nat.Prime 101 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate151 : Nat.Prime 151 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate251 : Nat.Prime 251 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate401 : Nat.Prime 401 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate601 : Nat.Prime 601 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate751 : Nat.Prime 751 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate2251 : Nat.Prime 2251 := by
  apply cert_prime 2251 7 [(2, 1), (3, 2), (5, 3)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate7 : Nat.Prime 7 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate2521 : Nat.Prime 2521 := by
  apply cert_prime 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate3001 : Nat.Prime 3001 := by
  apply cert_prime 3001 14 [(2, 3), (3, 1), (5, 3)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate9001 : Nat.Prime 9001 := by
  apply cert_prime 9001 7 [(2, 3), (3, 2), (5, 3)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate12301 : Nat.Prime 12301 := by
  apply cert_prime 12301 2 [(2, 2), (3, 1), (5, 2), (41, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate41]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate18451 : Nat.Prime 18451 := by
  apply cert_prime 18451 3 [(2, 1), (3, 2), (5, 2), (41, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate41]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate113 : Nat.Prime 113 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate169501 : Nat.Prime 169501 := by
  apply cert_prime 169501 2 [(2, 2), (3, 1), (5, 3), (113, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate113]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate317 : Nat.Prime 317 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate570601 : Nat.Prime 570601 := by
  apply cert_prime 570601 14 [(2, 3), (3, 2), (5, 2), (317, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate317]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate73 : Nat.Prime 73 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate112128001 : Nat.Prime 112128001 := by
  apply cert_prime 112128001 7 [(2, 12), (3, 1), (5, 3), (73, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate73]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate230686501 : Nat.Prime 230686501 := by
  apply cert_prime 230686501 7 [(2, 2), (3, 1), (5, 3), (11, 2), (31, 1), (41, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate11, certificate31, certificate41]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate127 : Nat.Prime 127 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate37 : Nat.Prime 37 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate10657 : Nat.Prime 10657 := by
  apply cert_prime 10657 7 [(2, 5), (3, 2), (37, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate37]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1353439001 : Nat.Prime 1353439001 := by
  apply cert_prime 1353439001 7 [(2, 3), (5, 3), (127, 1), (10657, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate127, certificate10657]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate521 : Nat.Prime 521 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate28143378001 : Nat.Prime 28143378001 := by
  apply cert_prime 28143378001 19 [(2, 4), (3, 2), (5, 3), (521, 1), (3001, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate521, certificate3001]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate13 : Nat.Prime 13 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate53 : Nat.Prime 53 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate181 : Nat.Prime 181 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate249419 : Nat.Prime 249419 := by
  apply cert_prime 249419 2 [(2, 1), (13, 1), (53, 1), (181, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate13, certificate53, certificate181]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate4988381 : Nat.Prime 4988381 := by
  apply cert_prime 4988381 3 [(2, 2), (5, 1), (249419, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate249419]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate329233146001 : Nat.Prime 329233146001 := by
  apply cert_prime 329233146001 13 [(2, 4), (3, 1), (5, 3), (11, 1), (4988381, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate11, certificate4988381]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1153 : Nat.Prime 1153 := by
  apply cert_prime 1153 5 [(2, 7), (3, 2)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate25367 : Nat.Prime 25367 := by
  apply cert_prime 25367 5 [(2, 1), (11, 1), (1153, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate11, certificate1153]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate673 : Nat.Prime 673 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate2693 : Nat.Prime 2693 := by
  apply cert_prime 2693 2 [(2, 2), (673, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate673]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate53861 : Nat.Prime 53861 := by
  apply cert_prime 53861 2 [(2, 2), (5, 1), (2693, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate2693]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate5465167948001 : Nat.Prime 5465167948001 := by
  apply cert_prime 5465167948001 3 [(2, 5), (5, 3), (25367, 1), (53861, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate25367, certificate53861]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate97 : Nat.Prime 97 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate43 : Nat.Prime 43 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate349 : Nat.Prime 349 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate8377 : Nat.Prime 8377 := by
  apply cert_prime 8377 5 [(2, 3), (3, 1), (349, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate349]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate50263 : Nat.Prime 50263 := by
  apply cert_prime 50263 3 [(2, 1), (3, 1), (8377, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate8377]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate8645237 : Nat.Prime 8645237 := by
  apply cert_prime 8645237 2 [(2, 2), (43, 1), (50263, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate43, certificate50263]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate41510105455501 : Nat.Prime 41510105455501 := by
  apply cert_prime 41510105455501 10 [(2, 2), (3, 2), (5, 3), (11, 1), (97, 1), (8645237, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate11, certificate97, certificate8645237]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate109 : Nat.Prime 109 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1091 : Nat.Prime 1091 := by
  apply cert_prime 1091 2 [(2, 1), (5, 1), (109, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate109]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate149 : Nat.Prime 149 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate997 : Nat.Prime 997 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate33275873 : Nat.Prime 33275873 := by
  apply cert_prime 33275873 3 [(2, 5), (7, 1), (149, 1), (997, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate7, certificate149, certificate997]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate66551747 : Nat.Prime 66551747 := by
  apply cert_prime 66551747 2 [(2, 1), (33275873, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate33275873]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate87129547172401 : Nat.Prime 87129547172401 := by
  apply cert_prime 87129547172401 11 [(2, 4), (3, 1), (5, 2), (1091, 1), (66551747, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate1091, certificate66551747]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate859 : Nat.Prime 859 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate587 : Nat.Prime 587 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate6883 : Nat.Prime 6883 := by
  apply cert_prime 6883 2 [(2, 1), (3, 1), (31, 1), (37, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate31, certificate37]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate363628891 : Nat.Prime 363628891 := by
  apply cert_prime 363628891 2 [(2, 1), (3, 2), (5, 1), (587, 1), (6883, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate587, certificate6883]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate468535826053501 : Nat.Prime 468535826053501 := by
  apply cert_prime 468535826053501 2 [(2, 2), (3, 1), (5, 3), (859, 1), (363628891, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate859, certificate363628891]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate137 : Nat.Prime 137 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate281 : Nat.Prime 281 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate29 : Nat.Prime 29 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate163 : Nat.Prime 163 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate9781 : Nat.Prime 9781 := by
  apply cert_prime 9781 6 [(2, 2), (3, 1), (5, 1), (163, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate163]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate297831451 : Nat.Prime 297831451 := by
  apply cert_prime 297831451 3 [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (9781, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7, certificate29, certificate9781]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate6025725916633 : Nat.Prime 6025725916633 := by
  apply cert_prime 6025725916633 5 [(2, 3), (3, 2), (281, 1), (297831451, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate281, certificate297831451]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate6604195604629769 : Nat.Prime 6604195604629769 := by
  apply cert_prime 6604195604629769 3 [(2, 3), (137, 1), (6025725916633, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate137, certificate6025725916633]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate9906293406944653501 : Nat.Prime 9906293406944653501 := by
  apply cert_prime 9906293406944653501 2 [(2, 2), (3, 1), (5, 3), (6604195604629769, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate6604195604629769]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate17 : Nat.Prime 17 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate71 : Nat.Prime 71 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1279 : Nat.Prime 1279 := by
  apply cert_prime 1279 3 [(2, 1), (3, 2), (71, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate71]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate43487 : Nat.Prime 43487 := by
  apply cert_prime 43487 5 [(2, 1), (17, 1), (1279, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate17, certificate1279]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate467 : Nat.Prime 467 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate12421267 : Nat.Prime 12421267 := by
  apply cert_prime 12421267 2 [(2, 1), (3, 1), (11, 1), (13, 1), (31, 1), (467, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate11, certificate13, certificate31, certificate467]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate2617 : Nat.Prime 2617 := by
  apply cert_prime 2617 5 [(2, 3), (3, 1), (109, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate109]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate78511 : Nat.Prime 78511 := by
  apply cert_prime 78511 3 [(2, 1), (3, 1), (5, 1), (2617, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate2617]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate84817574770589638001 : Nat.Prime 84817574770589638001 := by
  apply cert_prime 84817574770589638001 3 [(2, 4), (5, 3), (43487, 1), (12421267, 1), (78511, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate43487, certificate12421267, certificate78511]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate23 : Nat.Prime 23 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate233 : Nat.Prime 233 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate158414167964045700001 : Nat.Prime 158414167964045700001 := by
  apply cert_prime 158414167964045700001 34 [(2, 5), (3, 2), (5, 5), (7, 1), (23, 1), (233, 1), (521, 1), (3001, 2)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7, certificate23, certificate233, certificate521, certificate3001]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate792081397330050024751 : Nat.Prime 792081397330050024751 := by
  apply cert_prime 792081397330050024751 3 [(2, 1), (3, 1), (5, 3), (7, 1), (23, 1), (41, 1), (233, 1), (401, 1), (3001, 1), (570601, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7, certificate23, certificate41, certificate233, certificate401, certificate3001, certificate570601]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate967 : Nat.Prime 967 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate3433 : Nat.Prime 3433 := by
  apply cert_prime 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate11, certificate13]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate150582090961 : Nat.Prime 150582090961 := by
  apply cert_prime 150582090961 43 [(2, 4), (3, 4), (5, 1), (7, 1), (967, 1), (3433, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7, certificate967, certificate3433]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate79 : Nat.Prime 79 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate54881 : Nat.Prime 54881 := by
  apply cert_prime 54881 3 [(2, 5), (5, 1), (7, 3)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate7]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate4526365357 : Nat.Prime 4526365357 := by
  apply cert_prime 4526365357 2 [(2, 2), (3, 2), (29, 1), (79, 1), (54881, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate29, certificate79, certificate54881]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate5282319089306322595096751 : Nat.Prime 5282319089306322595096751 := by
  apply cert_prime 5282319089306322595096751 7 [(2, 1), (5, 3), (31, 1), (150582090961, 1), (4526365357, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate5, certificate31, certificate150582090961, certificate4526365357]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate31693914535837935570580506001 : Nat.Prime 31693914535837935570580506001 := by
  apply cert_prime 31693914535837935570580506001 11 [(2, 4), (3, 1), (5, 3), (5282319089306322595096751, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate5282319089306322595096751]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate139 : Nat.Prime 139 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate563 : Nat.Prime 563 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate109201 : Nat.Prime 109201 := by
  apply cert_prime 109201 17 [(2, 4), (3, 1), (5, 2), (7, 1), (13, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7, certificate13]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate368880979 : Nat.Prime 368880979 := by
  apply cert_prime 368880979 2 [(2, 1), (3, 1), (563, 1), (109201, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate563, certificate109201]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate170423012299 : Nat.Prime 170423012299 := by
  apply cert_prime 170423012299 10 [(2, 1), (3, 1), (7, 1), (11, 1), (368880979, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate7, certificate11, certificate368880979]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate107 : Nat.Prime 107 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1051 : Nat.Prime 1051 := by
  apply cert_prime 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate7]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate409 : Nat.Prime 409 := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate41719 : Nat.Prime 41719 := by
  apply cert_prime 41719 6 [(2, 1), (3, 1), (17, 1), (409, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate17, certificate409]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate10513189 : Nat.Prime 10513189 := by
  apply cert_prime 10513189 6 [(2, 2), (3, 2), (7, 1), (41719, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate7, certificate41719]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1514466928207 : Nat.Prime 1514466928207 := by
  apply cert_prime 1514466928207 3 [(2, 1), (3, 2), (53, 1), (151, 1), (10513189, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate53, certificate151, certificate10513189]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate27260404707727 : Nat.Prime 27260404707727 := by
  apply cert_prime 27260404707727 3 [(2, 1), (3, 2), (1514466928207, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate1514466928207]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate1140411879584670148909 : Nat.Prime 1140411879584670148909 := by
  apply cert_prime 1140411879584670148909 2 [(2, 2), (3, 1), (31, 1), (107, 1), (1051, 1), (27260404707727, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate31, certificate107, certificate1051, certificate27260404707727]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate85903773078929704927324487446851623 : Nat.Prime 85903773078929704927324487446851623 := by
  apply cert_prime 85903773078929704927324487446851623 5 [(2, 1), (13, 1), (17, 1), (170423012299, 1), (1140411879584670148909, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate13, certificate17, certificate170423012299, certificate1140411879584670148909]
  · decide
  · decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem certificate37720432662731112363293109762399994510923001 : Nat.Prime 37720432662731112363293109762399994510923001 := by
  apply cert_prime 37720432662731112363293109762399994510923001 17 [(2, 3), (3, 5), (5, 3), (13, 1), (139, 1), (85903773078929704927324487446851623, 1)]
  · decide
  · decide
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      true_and, certificate2, certificate3, certificate5, certificate13, certificate139, certificate85903773078929704927324487446851623]
  · decide
  · decide

private def factorsHigh : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 3), (11, 1), (31, 1), (41, 1), (61, 1), (101, 1), (151, 1), (251, 1), (401, 1), (601, 1), (751, 1), (2251, 1), (2521, 1), (3001, 1), (9001, 1), (12301, 1), (18451, 1), (169501, 1), (570601, 1), (112128001, 1), (230686501, 1), (1353439001, 1), (28143378001, 1), (329233146001, 1), (5465167948001, 1), (41510105455501, 1), (87129547172401, 1), (468535826053501, 1), (9906293406944653501, 1), (84817574770589638001, 1), (158414167964045700001, 1), (792081397330050024751, 1), (31693914535837935570580506001, 1), (37720432662731112363293109762399994510923001, 1)]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem factorsHigh_prime : ∀ pe ∈ factorsHigh, pe.1.Prime := by
  simp only [factorsHigh, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    true_and, certificate2, certificate3, certificate5, certificate11, certificate31, certificate41, certificate61, certificate101, certificate151, certificate251, certificate401, certificate601, certificate751, certificate2251, certificate2521, certificate3001, certificate9001, certificate12301, certificate18451, certificate169501, certificate570601, certificate112128001, certificate230686501, certificate1353439001, certificate28143378001, certificate329233146001, certificate5465167948001, certificate41510105455501, certificate87129547172401, certificate468535826053501, certificate9906293406944653501, certificate84817574770589638001, certificate158414167964045700001, certificate792081397330050024751, certificate31693914535837935570580506001, certificate37720432662731112363293109762399994510923001]
private def blocksLow : List ℕ := [128, 27, 5, 7, 11, 17, 19, 23, 31, 41, 47, 61, 107, 181, 241, 541, 769, 1103, 1601, 2161, 2207, 2521, 3041, 3167, 8641, 20641, 103681, 109441, 5208481, 281490241, 10749957121, 10783342081, 23725145626561, 23735900452321, 13373763765986881, 362660972372910721, 1999653272832963841, 115561578124838522881, 33364102626696976997761, 2563987147105929622138082038024801, 17173718030064788332433726155286401]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem coprime_prod (x : ℕ) (xs : List ℕ) (h : ∀ d ∈ xs, x.Coprime d) :
    x.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    exact (h b (by simp)).mul_right (ih fun d hd => h d (by simp [hd]))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem card_prod (xs : List ℕ) (h : xs.Pairwise Nat.Coprime) :
    xs.prod.divisors.card = (xs.map fun x => x.divisors.card).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [List.prod_cons, List.map_cons, (coprime_prod x xs h1).card_divisors_mul, ih h2]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem card_factors (xs : List (ℕ × ℕ)) (h : ∀ pe ∈ xs, pe.1.Prime)
    (hp : (xs.map fun z : ℕ × ℕ => z.1 ^ z.2).Pairwise Nat.Coprime) :
    (xs.map fun z : ℕ × ℕ => z.1 ^ z.2).prod.divisors.card = (xs.map fun z : ℕ × ℕ => z.2 + 1).prod := by
  rw [card_prod _ hp, List.map_map]
  congr 1
  apply List.map_congr_left
  intro pe hpe
  dsimp only [Function.comp_apply]
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (h pe hpe)]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem two_le_card {n : ℕ} (h : 1 < n) : 2 ≤ n.divisors.card := by
  have h₁ : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have hn : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsubset : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, h₁, hn]
  simpa [show 1 ≠ n by omega] using Finset.card_le_card hsubset

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
private theorem two_pow_le_prod (xs : List ℕ) (h : ∀ x ∈ xs, 1 < x)
    (hp : xs.Pairwise Nat.Coprime) : 2 ^ xs.length ≤ xs.prod.divisors.card := by
  rw [card_prod _ hp]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (two_le_card (h _ (by simp)))
      (ih (fun y hy => h y (by simp [hy])) (List.pairwise_cons.mp hp).2)

private def factorProductHigh : ℕ := (factorsHigh.map fun z : ℕ × ℕ => z.1 ^ z.2).prod
def blockProductLow : ℕ := blocksLow.prod

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem highGcd : Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1) = factorProductHigh := by
  rw [← Nat.fastFib_eq, ← Nat.fastFib_eq]
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem lowGcd : 858241 * blockProductLow = Nat.gcd (Nat.fib 2880) (Nat.fib 2881 - 1) := by
  rw [← Nat.fastFib_eq, ← Nat.fastFib_eq]
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem highDivisorCount :
    (Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1)).divisors.card = 515396075520 := by
  rw [highGcd, factorProductHigh, card_factors _ factorsHigh_prime (by decide)]
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem lowDivisorCount : 2199023255552 ≤ blockProductLow.divisors.card := by
  change 2 ^ blocksLow.length ≤ blocksLow.prod.divisors.card
  exact two_pow_le_prod blocksLow (by simp [blocksLow]) (by decide)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem highGcd_ne_zero : Nat.gcd (Nat.fib 3000) (Nat.fib 3001 - 1) ≠ 0 := by
  rw [highGcd]
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 10000 in
theorem lowGcd_ne_zero : Nat.gcd (Nat.fib 2880) (Nat.fib 2881 - 1) ≠ 0 := by
  rw [← lowGcd]
  decide
end PisanoCountWork
namespace PisanoCounterexample

open OMA.S_oeis_a375089 PisanoPeriodWork PisanoCountWork

private theorem belongsToGcd (n : ℕ) (hn : 0 < n)
    (hG : Nat.gcd (Nat.fib (2 * n)) (Nat.fib (2 * n + 1) - 1) ≠ 0) :
    {m : ℕ | 0 < m ∧ pisano m = 2 * n} ⊆
      ((Nat.gcd (Nat.fib (2 * n)) (Nat.fib (2 * n + 1) - 1)).divisors : Set ℕ) := by
  intro m hm
  change 0 < m ∧ pisano m = 2 * n at hm
  have hne : {t : ℕ | 0 < t ∧ Returns m t}.Nonempty := by
    by_contra h
    have hzero := hm.2
    change sInf {t : ℕ | 0 < t ∧ Returns m t} = 2 * n at hzero
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hzero
    omega
  obtain ⟨t, ht0, ht⟩ := hne
  have hr := (returnAtPisano ht0 ht).2
  rw [hm.2] at hr
  exact Nat.mem_divisors.mpr ⟨(returnsIffDvdGcd _ _).mp hr, hG⟩

private theorem highBound : a 1500 ≤ 515396075520 := by
  have hG : Nat.gcd (Nat.fib (2 * 1500)) (Nat.fib (2 * 1500 + 1) - 1) ≠ 0 := by
    simpa only [show 2 * (1500 : ℕ) = 3000 by decide,
      show (3000 : ℕ) + 1 = 3001 by decide] using highGcd_ne_zero
  have h := Set.ncard_le_ncard (belongsToGcd 1500 (by decide) hG)
    (Nat.gcd (Nat.fib (2 * 1500)) (Nat.fib (2 * 1500 + 1) - 1)).divisors.finite_toSet
  simpa only [a, Set.ncard_coe_finset, show 2 * (1500 : ℕ) = 3000 by decide,
    show (3000 : ℕ) + 1 = 3001 by decide, highDivisorCount] using h

private theorem lowBound : 2199023255552 ≤ a 1440 := by
  let I : Set ℕ := blockProductLow.divisors
  let f (d : ℕ) := 858241 * d
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by decide) h
  have hsubset : f '' I ⊆ {m : ℕ | 0 < m ∧ pisano m = 2 * 1440} := by
    rintro m ⟨d, hd, rfl⟩
    have hmem := Nat.mem_divisors.mp hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hmem.1 (Nat.pos_of_ne_zero hmem.2)
    change 0 < 858241 * d ∧ pisano (858241 * d) = 2880
    refine ⟨Nat.mul_pos (by decide) hpos, pisanoEqLift (dvd_mul_right _ _) period858241
      (by decide) ((returnsIffDvdGcd _ _).mpr ?_)⟩
    rw [← lowGcd]
    exact Nat.mul_dvd_mul_left _ hmem.1
  have hG : Nat.gcd (Nat.fib (2 * 1440)) (Nat.fib (2 * 1440 + 1) - 1) ≠ 0 := by
    simpa only [show 2 * (1440 : ℕ) = 2880 by decide,
      show (2880 : ℕ) + 1 = 2881 by decide] using lowGcd_ne_zero
  have hfin : {m : ℕ | 0 < m ∧ pisano m = 2 * 1440}.Finite :=
    (Nat.gcd (Nat.fib (2 * 1440)) (Nat.fib (2 * 1440 + 1) - 1)).divisors.finite_toSet.subset
      (belongsToGcd 1440 (by decide) hG)
  have hcount := Set.ncard_le_ncard hsubset hfin
  rw [Set.ncard_image_of_injective _ hinj] at hcount
  exact le_trans lowDivisorCount (by simpa only [I, Set.ncard_coe_finset, a] using hcount)

theorem disproof : ¬ (
    (∀ j : ℕ, ∀ m : ℕ, 1 ≤ m → m < 12 * 5 ^ j → a m < a (12 * 5 ^ j)) ∧
    (∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = k)) := by
  intro h
  have hm := h.1 3 1440 (by decide) (by decide)
  change a 1440 < a 1500 at hm
  have hl := lowBound
  have hh := highBound
  omega

end PisanoCounterexample


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375089.main) :=
  PisanoCounterexample.disproof
