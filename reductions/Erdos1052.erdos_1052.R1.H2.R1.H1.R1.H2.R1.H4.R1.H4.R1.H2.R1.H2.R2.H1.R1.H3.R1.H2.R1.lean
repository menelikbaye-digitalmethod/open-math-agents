import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Congruence obstructions for the remaining repeated-41 branch. -/
namespace Erdos1052.Local
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open scoped BigOperators

theorem exponent_obstruction41 {a e p q : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ x ∈ P, x)
    (hres : ∀ x ∈ P, x ≠ 3 → x ≠ 5 → x ≠ 41 → x % 3 = 1 ∧ x % 5 ≠ 4)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ 1 + 41 ^ e)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hq41 : q ≠ 41)
    (hreach : p = q ∨ q ∣ p+1 ∨ ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ 41 ∧ r ∣ p+1 ∧ q ∣ r+1)
    (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  have hz : Nat.Prime 41 := by decide
  have hK : ∀ x : ℕ, x.Prime → x ∣ 41 ^ e → x ∈ ({41} : Finset ℕ) := by
    intro x hx hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hx hz).mp (hx.dvd_of_dvd_pow hd))
  obtain ⟨hchild, -, -, -, -, -, hseed, -⟩ := facts hP hK E
  have hpm := hseed p hp hp2 (by simpa using hp41) hd
  have hqm : q ∈ P := by
    rcases hreach with rfl | hh | ⟨r,hr,hr2,hr41,hrd,hqr⟩
    · exact hpm
    · exact hchild q hq hq2 (by simpa using hq41) p hpm hh
    · have hrm := hchild r hr hr2 (by simpa using hr41) p hpm hrd
      exact hchild q hq hq2 (by simpa using hq41) r hrm hqr
  rcases hbad with hbad | hbad
  · exact hbad (hres q hqm hq3 hq5 hq41).1
  · exact (hres q hqm hq3 hq5 hq41).2 hbad

theorem dvd_core_of_odd_multiple41 {p k t : ℕ} (ht : Odd t)
    (hh : (41 : ZMod p) ^ (2^k : ℕ) = -1) : p ∣ 1 + 41 ^ (2^k*t) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul, hh, ht.neg_one_pow]
  simp

theorem square_step41 {p k r s : ℕ} (h : (41 : ZMod p) ^ (2^k : ℕ) = r)
    (hs : (r : ZMod p)^2 = s) : (41 : ZMod p) ^ (2^(k+1) : ℕ) = s := by
  rw [pow_succ, pow_mul, h, hs]

/-- If every prime factor were 1 mod 3, so would their product. -/
theorem core41_prime_factor_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  classical
  by_contra! no
  have hn0 : n ≠ 0 := by omega
  have residues : ∀ q ∈ n.primeFactorsList, q % 3 = 1 := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactorsList hq
    have hdvd := Nat.dvd_of_mem_primeFactorsList hq
    have ht := no q hprime hdvd
    have h0 : q % 3 ≠ 0 := by
      intro hz
      exact (by omega : ¬ n % 3 = 0)
        (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hz).trans hdvd))
    omega
  have step : ∀ l : List ℕ, (∀ q ∈ l, q%3=1) → l.prod%3=1 := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro h
      rw [List.prod_cons, Nat.mul_mod, h q (by simp),
        ih (fun r hmem => h r (by simp [hmem]))]
  have h := step n.primeFactorsList residues
  rw [Nat.prod_primeFactorsList hn0] at h
  omega

theorem composite_mod3_obstruction41 {a e n : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ x ∈ P, x)
    (hres : ∀ x ∈ P, x ≠ 3 → x ≠ 5 → x ≠ 41 → x % 3 = 1 ∧ x % 5 ≠ 4)
    (hd : n ∣ 1 + 41^e) (hmod : n % 3 = 2)
    (h2 : ¬ 2 ∣ n) (h5 : ¬ 5 ∣ n) (h41 : ¬ 41 ∣ n) : False := by
  obtain ⟨q, hq, hqd, hqmod⟩ :=
    core41_prime_factor_two_mod_three hmod
  have hq2 : q ≠ 2 := by rintro rfl; exact h2 hqd
  have hq3 : q ≠ 3 := by omega
  have hq5 : q ≠ 5 := by rintro rfl; exact h5 hqd
  have hq41 : q ≠ 41 := by rintro rfl; exact h41 hqd
  exact exponent_obstruction41 hP E hres hq hq2 hq41 (hqd.trans hd)
    hq hq2 hq3 hq5 hq41 (Or.inl rfl) (Or.inl (by omega))

theorem cast_pow_zero41 (p b : ℕ) : (b : ZMod p) ^ (0 : ℕ) = ((1 : ℕ) : ZMod p) := by simp

theorem cast_pow_bit41 {p b k r s v : ℕ} (h : (b : ZMod p)^k = (r : ℕ))
    (hr : (r*r*b^v)%p = s%p) : (b : ZMod p)^(2*k+v) = (s : ℕ) := by
  rw [pow_add, mul_comm 2 k, pow_mul, h, pow_two]
  norm_cast
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hr

theorem cast_neg41 {p r : ℕ} (h : (r+1)%p = 0) : (r : ZMod p) = -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  exact_mod_cast (ZMod.natCast_eq_natCast_iff' (r+1) 0 p).mpr (by simpa using h)

theorem cast_ne_one41 {p r : ℕ} (h : r%p ≠ 1%p) : (r : ZMod p) ≠ 1 := by
  intro he
  apply h
  exact (ZMod.natCast_eq_natCast_iff' r 1 p).mp (by simpa using he)

theorem cast_pow_fold41 {p b : ℕ} (bits : List ℕ) {k r : ℕ}
    (h : (b : ZMod p)^k = (r : ℕ)) :
    (b : ZMod p)^(bits.foldl (fun n v => 2*n+v) k) =
      ((bits.foldl (fun x v => (x*x*b^v)%p) r : ℕ) : ZMod p) := by
  induction bits generalizing k r with
  | nil => simpa using h
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (cast_pow_bit41 h (by rw [Nat.mod_mod]))


set_option maxRecDepth 24000 in
theorem cpow_218416129_19_150528 : (19 : ZMod 218416129)^150528 = (142229392 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 19)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 150528 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*19^v)%218416129) 1 = 142229392 := by decide +kernel
  exact (congrArg (fun z : ℕ => (19 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))

set_option maxRecDepth 24000 in
theorem cpow_218416129_19_31202304 : (19 : ZMod 218416129)^31202304 = (216884797 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 19)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 31202304 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*19^v)%218416129) 1 = 216884797 := by decide +kernel
  exact (congrArg (fun z : ℕ => (19 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))

set_option maxRecDepth 24000 in
theorem cpow_218416129_19_72805376 : (19 : ZMod 218416129)^72805376 = (37728584 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 19)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 72805376 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*19^v)%218416129) 1 = 37728584 := by decide +kernel
  exact (congrArg (fun z : ℕ => (19 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))

set_option maxRecDepth 24000 in
theorem cpow_218416129_19_109208064 : (19 : ZMod 218416129)^109208064 = (218416128 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 19)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 109208064 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*19^v)%218416129) 1 = 218416128 := by decide +kernel
  exact (congrArg (fun z : ℕ => (19 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))

set_option maxRecDepth 24000 in
theorem cpow_218416129_19_218416128 : (19 : ZMod 218416129)^218416128 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 19)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 218416128 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*19^v)%218416129) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (19 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cp_218416129 : Nat.Prime 218416129 := by
  refine lucas_primality 218416129 19 (by simpa using cpow_218416129_19_218416128) ?_
  intro q hq hd
  change q ∣ ((2^10) * ((3^1) * ((7^2) * ((1451^1))))) at hd
  rcases hq.dvd_mul.mp hd with hd0 | hr0
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd0)
    subst q
    rw [show (218416129 - 1 : ℕ) / 2 = 109208064 by decide, cpow_218416129_19_109208064]
    exact cast_ne_one41 (r := 218416128) (by decide +kernel)
  ·
    rcases hq.dvd_mul.mp hr0 with hd1 | hr1
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd1)
      subst q
      rw [show (218416129 - 1 : ℕ) / 3 = 72805376 by decide, cpow_218416129_19_72805376]
      exact cast_ne_one41 (r := 37728584) (by decide +kernel)
    ·
      rcases hq.dvd_mul.mp hr1 with hd2 | hr2
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd2)
        subst q
        rw [show (218416129 - 1 : ℕ) / 7 = 31202304 by decide, cpow_218416129_19_31202304]
        exact cast_ne_one41 (r := 216884797) (by decide +kernel)
      ·
        have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 1451)).mp (hq.dvd_of_dvd_pow hr2)
        subst q
        rw [show (218416129 - 1 : ℕ) / 1451 = 150528 by decide, cpow_218416129_19_150528]
        exact cast_ne_one41 (r := 142229392) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_1085276161_11_47185920 : (11 : ZMod 1085276161)^47185920 = (793273923 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 11)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 47185920 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*11^v)%1085276161) 1 = 793273923 := by decide +kernel
  exact (congrArg (fun z : ℕ => (11 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))

set_option maxRecDepth 24000 in
theorem cpow_1085276161_11_217055232 : (11 : ZMod 1085276161)^217055232 = (873267059 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 11)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 217055232 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*11^v)%1085276161) 1 = 873267059 := by decide +kernel
  exact (congrArg (fun z : ℕ => (11 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))

set_option maxRecDepth 24000 in
theorem cpow_1085276161_11_361758720 : (11 : ZMod 1085276161)^361758720 = (81246806 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 11)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 361758720 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*11^v)%1085276161) 1 = 81246806 := by decide +kernel
  exact (congrArg (fun z : ℕ => (11 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))

set_option maxRecDepth 24000 in
theorem cpow_1085276161_11_542638080 : (11 : ZMod 1085276161)^542638080 = (1085276160 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 11)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 542638080 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*11^v)%1085276161) 1 = 1085276160 := by decide +kernel
  exact (congrArg (fun z : ℕ => (11 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))

set_option maxRecDepth 24000 in
theorem cpow_1085276161_11_1085276160 : (11 : ZMod 1085276161)^1085276160 = (1 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 11)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1085276160 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*11^v)%1085276161) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (11 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cp_1085276161 : Nat.Prime 1085276161 := by
  refine lucas_primality 1085276161 11 (by simpa using cpow_1085276161_11_1085276160) ?_
  intro q hq hd
  change q ∣ ((2^20) * ((3^2) * ((5^1) * ((23^1))))) at hd
  rcases hq.dvd_mul.mp hd with hd0 | hr0
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd0)
    subst q
    rw [show (1085276161 - 1 : ℕ) / 2 = 542638080 by decide, cpow_1085276161_11_542638080]
    exact cast_ne_one41 (r := 1085276160) (by decide +kernel)
  ·
    rcases hq.dvd_mul.mp hr0 with hd1 | hr1
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd1)
      subst q
      rw [show (1085276161 - 1 : ℕ) / 3 = 361758720 by decide, cpow_1085276161_11_361758720]
      exact cast_ne_one41 (r := 81246806) (by decide +kernel)
    ·
      rcases hq.dvd_mul.mp hr1 with hd2 | hr2
      · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hd2)
        subst q
        rw [show (1085276161 - 1 : ℕ) / 5 = 217055232 by decide, cpow_1085276161_11_217055232]
        exact cast_ne_one41 (r := 873267059) (by decide +kernel)
      ·
        have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hr2)
        subst q
        rw [show (1085276161 - 1 : ℕ) / 23 = 47185920 by decide, cpow_1085276161_11_47185920]
        exact cast_ne_one41 (r := 793273923) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_8159233_5_98304 : (5 : ZMod 8159233)^98304 = (7527689 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8159233 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 98304 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%8159233) 1 = 7527689 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 8159233)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8159233)) hr))

set_option maxRecDepth 24000 in
theorem cpow_8159233_5_2719744 : (5 : ZMod 8159233)^2719744 = (752382 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8159233 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 2719744 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%8159233) 1 = 752382 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 8159233)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8159233)) hr))

set_option maxRecDepth 24000 in
theorem cpow_8159233_5_4079616 : (5 : ZMod 8159233)^4079616 = (8159232 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8159233 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4079616 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%8159233) 1 = 8159232 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 8159233)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8159233)) hr))

set_option maxRecDepth 24000 in
theorem cpow_8159233_5_8159232 : (5 : ZMod 8159233)^8159232 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8159233 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 8159232 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%8159233) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 8159233)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8159233)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cp_8159233 : Nat.Prime 8159233 := by
  refine lucas_primality 8159233 5 (by simpa using cpow_8159233_5_8159232) ?_
  intro q hq hd
  change q ∣ ((2^15) * ((3^1) * ((83^1)))) at hd
  rcases hq.dvd_mul.mp hd with hd0 | hr0
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd0)
    subst q
    rw [show (8159233 - 1 : ℕ) / 2 = 4079616 by decide, cpow_8159233_5_4079616]
    exact cast_ne_one41 (r := 8159232) (by decide +kernel)
  ·
    rcases hq.dvd_mul.mp hr0 with hd1 | hr1
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd1)
      subst q
      rw [show (8159233 - 1 : ℕ) / 3 = 2719744 by decide, cpow_8159233_5_2719744]
      exact cast_ne_one41 (r := 752382) (by decide +kernel)
    ·
      have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 83)).mp (hq.dvd_of_dvd_pow hr1)
      subst q
      rw [show (8159233 - 1 : ℕ) / 83 = 98304 by decide, cpow_8159233_5_98304]
      exact cast_ne_one41 (r := 7527689) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_4079617_5_49152 : (5 : ZMod 4079617)^49152 = (3673220 : ℕ) := by
  let bits : List ℕ := [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 4079617 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 49152 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%4079617) 1 = 3673220 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 4079617)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 4079617)) hr))

set_option maxRecDepth 24000 in
theorem cpow_4079617_5_1359872 : (5 : ZMod 4079617)^1359872 = (3924854 : ℕ) := by
  let bits : List ℕ := [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 4079617 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1359872 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%4079617) 1 = 3924854 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 4079617)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 4079617)) hr))

set_option maxRecDepth 24000 in
theorem cpow_4079617_5_2039808 : (5 : ZMod 4079617)^2039808 = (4079616 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 4079617 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 2039808 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%4079617) 1 = 4079616 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 4079617)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 4079617)) hr))

set_option maxRecDepth 24000 in
theorem cpow_4079617_5_4079616 : (5 : ZMod 4079617)^4079616 = (1 : ℕ) := by
  let bits : List ℕ := [1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 4079617 5)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4079616 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*5^v)%4079617) 1 = 1 := by decide +kernel
  exact (congrArg (fun z : ℕ => (5 : ZMod 4079617)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 4079617)) hr))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cp_4079617 : Nat.Prime 4079617 := by
  refine lucas_primality 4079617 5 (by simpa using cpow_4079617_5_4079616) ?_
  intro q hq hd
  change q ∣ ((2^14) * ((3^1) * ((83^1)))) at hd
  rcases hq.dvd_mul.mp hd with hd0 | hr0
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd0)
    subst q
    rw [show (4079617 - 1 : ℕ) / 2 = 2039808 by decide, cpow_4079617_5_2039808]
    exact cast_ne_one41 (r := 4079616) (by decide +kernel)
  ·
    rcases hq.dvd_mul.mp hr0 with hd1 | hr1
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd1)
      subst q
      rw [show (4079617 - 1 : ℕ) / 3 = 1359872 by decide, cpow_4079617_5_1359872]
      exact cast_ne_one41 (r := 3924854) (by decide +kernel)
    ·
      have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 83)).mp (hq.dvd_of_dvd_pow hr1)
      subst q
      rw [show (4079617 - 1 : ℕ) / 83 = 49152 by decide, cpow_4079617_5_49152]
      exact cast_ne_one41 (r := 3673220) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_120577_41_64 : (41 : ZMod 120577)^64 = (120576 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 120577 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 64 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%120577) 1 = 120576 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 120577)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 120577)) hr))
theorem cn_6 : (41 : ZMod 120577) ^ (2^6 : ℕ) = -1 := by
  rw [show (2^6 : ℕ) = 64 by decide, cpow_120577_41_64]
  exact cast_neg41 (r := 120576) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_257_41_128 : (41 : ZMod 257)^128 = (256 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 257 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 128 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%257) 1 = 256 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 257)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 257)) hr))
theorem cn_7 : (41 : ZMod 257) ^ (2^7 : ℕ) = -1 := by
  rw [show (2^7 : ℕ) = 128 by decide, cpow_257_41_128]
  exact cast_neg41 (r := 256) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_59393_41_256 : (41 : ZMod 59393)^256 = (59392 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 59393 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 256 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%59393) 1 = 59392 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 59393)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 59393)) hr))
theorem cn_8 : (41 : ZMod 59393) ^ (2^8 : ℕ) = -1 := by
  rw [show (2^8 : ℕ) = 256 by decide, cpow_59393_41_256]
  exact cast_neg41 (r := 59392) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_218416129_41_512 : (41 : ZMod 218416129)^512 = (218416128 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 218416129 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 512 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%218416129) 1 = 218416128 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 218416129)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 218416129)) hr))
theorem cn_9 : (41 : ZMod 218416129) ^ (2^9 : ℕ) = -1 := by
  rw [show (2^9 : ℕ) = 512 by decide, cpow_218416129_41_512]
  exact cast_neg41 (r := 218416128) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_133121_41_1024 : (41 : ZMod 133121)^1024 = (133120 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 133121 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1024 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%133121) 1 = 133120 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 133121)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 133121)) hr))
theorem cn_10 : (41 : ZMod 133121) ^ (2^10 : ℕ) = -1 := by
  rw [show (2^10 : ℕ) = 1024 by decide, cpow_133121_41_1024]
  exact cast_neg41 (r := 133120) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_12289_41_2048 : (41 : ZMod 12289)^2048 = (12288 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 12289 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 2048 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%12289) 1 = 12288 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 12289)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 12289)) hr))
theorem cn_11 : (41 : ZMod 12289) ^ (2^11 : ℕ) = -1 := by
  rw [show (2^11 : ℕ) = 2048 by decide, cpow_12289_41_2048]
  exact cast_neg41 (r := 12288) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_3391489_41_4096 : (41 : ZMod 3391489)^4096 = (3391488 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 3391489 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4096 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%3391489) 1 = 3391488 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 3391489)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 3391489)) hr))
theorem cn_12 : (41 : ZMod 3391489) ^ (2^12 : ℕ) = -1 := by
  rw [show (2^12 : ℕ) = 4096 by decide, cpow_3391489_41_4096]
  exact cast_neg41 (r := 3391488) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_30668259329_41_8192 : (41 : ZMod 30668259329)^8192 = (30668259328 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 30668259329 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 8192 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%30668259329) 1 = 30668259328 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 30668259329)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 30668259329)) hr))
theorem cn_13 : (41 : ZMod 30668259329) ^ (2^13 : ℕ) = -1 := by
  rw [show (2^13 : ℕ) = 8192 by decide, cpow_30668259329_41_8192]
  exact cast_neg41 (r := 30668259328) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_8159233_41_16384 : (41 : ZMod 8159233)^16384 = (8159232 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8159233 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 16384 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%8159233) 1 = 8159232 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 8159233)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8159233)) hr))
theorem cn_14 : (41 : ZMod 8159233) ^ (2^14 : ℕ) = -1 := by
  rw [show (2^14 : ℕ) = 16384 by decide, cpow_8159233_41_16384]
  exact cast_neg41 (r := 8159232) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_65537_41_32768 : (41 : ZMod 65537)^32768 = (65536 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 65537 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 32768 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%65537) 1 = 65536 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 65537)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 65537)) hr))
theorem cn_15 : (41 : ZMod 65537) ^ (2^15 : ℕ) = -1 := by
  rw [show (2^15 : ℕ) = 32768 by decide, cpow_65537_41_32768]
  exact cast_neg41 (r := 65536) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_21342453761_41_131072 : (41 : ZMod 21342453761)^131072 = (21342453760 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 21342453761 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 131072 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%21342453761) 1 = 21342453760 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 21342453761)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 21342453761)) hr))
theorem cn_17 : (41 : ZMod 21342453761) ^ (2^17 : ℕ) = -1 := by
  rw [show (2^17 : ℕ) = 131072 by decide, cpow_21342453761_41_131072]
  exact cast_neg41 (r := 21342453760) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_7340033_41_262144 : (41 : ZMod 7340033)^262144 = (7340032 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 7340033 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 262144 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%7340033) 1 = 7340032 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 7340033)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 7340033)) hr))
theorem cn_18 : (41 : ZMod 7340033) ^ (2^18 : ℕ) = -1 := by
  rw [show (2^18 : ℕ) = 262144 by decide, cpow_7340033_41_262144]
  exact cast_neg41 (r := 7340032) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_1085276161_41_524288 : (41 : ZMod 1085276161)^524288 = (1085276160 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 1085276161 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 524288 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%1085276161) 1 = 1085276160 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 1085276161)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 1085276161)) hr))
theorem cn_19 : (41 : ZMod 1085276161) ^ (2^19 : ℕ) = -1 := by
  rw [show (2^19 : ℕ) = 524288 by decide, cpow_1085276161_41_524288]
  exact cast_neg41 (r := 1085276160) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_34896609281_41_268435456 : (41 : ZMod 34896609281)^268435456 = (34896609280 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 34896609281 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 268435456 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%34896609281) 1 = 34896609280 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 34896609281)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 34896609281)) hr))
theorem cn_28 : (41 : ZMod 34896609281) ^ (2^28 : ℕ) = -1 := by
  rw [show (2^28 : ℕ) = 268435456 by decide, cpow_34896609281_41_268435456]
  exact cast_neg41 (r := 34896609280) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_60266981097473_41_2147483648 : (41 : ZMod 60266981097473)^2147483648 = (60266981097472 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 60266981097473 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 2147483648 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%60266981097473) 1 = 60266981097472 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 60266981097473)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 60266981097473)) hr))
theorem cn_31 : (41 : ZMod 60266981097473) ^ (2^31 : ℕ) = -1 := by
  rw [show (2^31 : ℕ) = 2147483648 by decide, cpow_60266981097473_41_2147483648]
  exact cast_neg41 (r := 60266981097472) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_21498063663136769_41_68719476736 : (41 : ZMod 21498063663136769)^68719476736 = (21498063663136768 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 21498063663136769 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 68719476736 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%21498063663136769) 1 = 21498063663136768 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 21498063663136769)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 21498063663136769)) hr))
theorem cn_36 : (41 : ZMod 21498063663136769) ^ (2^36 : ℕ) = -1 := by
  rw [show (2^36 : ℕ) = 68719476736 by decide, cpow_21498063663136769_41_68719476736]
  exact cast_neg41 (r := 21498063663136768) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_8702634533847041_41_549755813888 : (41 : ZMod 8702634533847041)^549755813888 = (8702634533847040 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 8702634533847041 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 549755813888 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%8702634533847041) 1 = 8702634533847040 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 8702634533847041)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 8702634533847041)) hr))
theorem cn_39 : (41 : ZMod 8702634533847041) ^ (2^39 : ℕ) = -1 := by
  rw [show (2^39 : ℕ) = 549755813888 by decide, cpow_8702634533847041_41_549755813888]
  exact cast_neg41 (r := 8702634533847040) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_6705015420224536577_41_35184372088832 : (41 : ZMod 6705015420224536577)^35184372088832 = (6705015420224536576 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 6705015420224536577 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 35184372088832 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%6705015420224536577) 1 = 6705015420224536576 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 6705015420224536577)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 6705015420224536577)) hr))
theorem cn_45 : (41 : ZMod 6705015420224536577) ^ (2^45 : ℕ) = -1 := by
  rw [show (2^45 : ℕ) = 35184372088832 by decide, cpow_6705015420224536577_41_35184372088832]
  exact cast_neg41 (r := 6705015420224536576) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_180143985094819841_41_4503599627370496 : (41 : ZMod 180143985094819841)^4503599627370496 = (180143985094819840 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 180143985094819841 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4503599627370496 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%180143985094819841) 1 = 180143985094819840 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 180143985094819841)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 180143985094819841)) hr))
theorem cn_52 : (41 : ZMod 180143985094819841) ^ (2^52 : ℕ) = -1 := by
  rw [show (2^52 : ℕ) = 4503599627370496 by decide, cpow_180143985094819841_41_4503599627370496]
  exact cast_neg41 (r := 180143985094819840) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_219055085875300925441_41_1152921504606846976 : (41 : ZMod 219055085875300925441)^1152921504606846976 = (219055085875300925440 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 219055085875300925441 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 1152921504606846976 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%219055085875300925441) 1 = 219055085875300925440 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 219055085875300925441)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 219055085875300925441)) hr))
theorem cn_60 : (41 : ZMod 219055085875300925441) ^ (2^60 : ℕ) = -1 := by
  rw [show (2^60 : ℕ) = 1152921504606846976 by decide, cpow_219055085875300925441_41_1152921504606846976]
  exact cast_neg41 (r := 219055085875300925440) (by decide +kernel)

set_option maxRecDepth 24000 in
theorem cpow_47168324596475323482113_41_4611686018427387904 : (41 : ZMod 47168324596475323482113)^4611686018427387904 = (47168324596475323482112 : ℕ) := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 47168324596475323482113 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 4611686018427387904 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%47168324596475323482113) 1 = 47168324596475323482112 := by decide +kernel
  exact (congrArg (fun z : ℕ => (41 : ZMod 47168324596475323482113)^z) hk).symm.trans (h.trans (congrArg (fun z : ℕ => (z : ZMod 47168324596475323482113)) hr))
theorem cn_62 : (41 : ZMod 47168324596475323482113) ^ (2^62 : ℕ) = -1 := by
  rw [show (2^62 : ℕ) = 4611686018427387904 by decide, cpow_47168324596475323482113_41_4611686018427387904]
  exact cast_neg41 (r := 47168324596475323482112) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem twenty_one_core_obstructions41 {a e k t : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ x ∈ P, x)
    (hres : ∀ x ∈ P, x ≠ 3 → x ≠ 5 → x ≠ 41 → x % 3 = 1 ∧ x % 5 ≠ 4)
    (he : e = 2^k*t) (ht : Odd t) (hk : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 28 ∨ k = 31 ∨ k = 36 ∨ k = 39 ∨ k = 45 ∨ k = 52 ∨ k = 60 ∨ k = 62) : False := by
  subst e
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exponent_obstruction41 (p := 120577) (q := 60289) hP E hres (by norm_num) (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_6) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl (by decide +kernel))) (Or.inr (by decide +kernel))
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_7) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_8) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact exponent_obstruction41 (p := 218416129) (q := 218416129) hP E hres cp_218416129 (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_9) cp_218416129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Or.inr (by decide +kernel))
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_10) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact exponent_obstruction41 (p := 12289) (q := 12289) hP E hres (by norm_num) (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_11) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Or.inr (by decide +kernel))
  · exact exponent_obstruction41 (p := 3391489) (q := 3391489) hP E hres (by norm_num) (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_12) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Or.inr (by decide +kernel))
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_13) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact exponent_obstruction41 (p := 8159233) (q := 257) hP E hres cp_8159233 (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_14) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨4079617, cp_4079617, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩)) (Or.inl (by decide +kernel))
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_15) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_17) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_18) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact exponent_obstruction41 (p := 1085276161) (q := 19) hP E hres cp_1085276161 (by decide +kernel) (by decide +kernel)
      (dvd_core_of_odd_multiple41 ht cn_19) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl (by decide +kernel))) (Or.inr (by decide +kernel))
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_28) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_31) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_36) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_39) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_45) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_52) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_60) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact composite_mod3_obstruction41 hP E hres (dvd_core_of_odd_multiple41 ht cn_62) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1052.Local

/-! Private reduction draft for the remaining repeated-41 branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
open Erdos1052
open Erdos1052.Local (twenty_one_core_obstructions41)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1 (fac_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 41 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    ¬ 3 ∣ padicValNat 2 n →
    (padicValNat 2 (n.factorization 41) = 5 ∨
      padicValNat 2 (n.factorization 41) = 16) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 41 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    ¬ 3 ∣ padicValNat 2 n →
    (let t := padicValNat 2 (n.factorization 41)
     20 ≤ t ∧ t ≠ 28 ∧ t ≠ 31 ∧ t ≠ 36 ∧ t ≠ 39 ∧ t ≠ 45 ∧ t ≠ 52 ∧ t ≠ 60 ∧ t ≠ 62) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS h32 h20 h28 h4 h3n h5n hr h3a
  have h41data := (hS 41).mpr rfl
  have h41p : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h41data.1, (dvd_pow_self 41 (by decide : 2 ≠ 0)).trans h41data.2.2, hn.2.ne'⟩
  have hval : 2 ≤ n.factorization 41 :=
    (h41data.1.pow_dvd_iff_le_factorization hn.2.ne').mp h41data.2.2
  obtain ⟨hP, E⟩ := kernel_balance_one hn h41p (by decide) (fun p hp hp2 hp41 =>
    fac_one hn.2.ne' hS hp hp2 hp41)
  let e := n.factorization 41
  let k := padicValNat 2 e
  have he0 : e ≠ 0 := by dsimp [e]; omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk5 : 5 ≤ k := (padicValNat_dvd_iff_le he0).mp
    (Nat.dvd_of_mod_eq_zero h32 : 2^5 ∣ e)
  obtain ⟨t, hEt⟩ := (pow_padicValNat_dvd : 2^k ∣ e)
  have hOt : Odd t := by
    rw [← Nat.not_even_iff_odd]
    intro hbad
    obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hbad
    apply (pow_succ_padicValNat_not_dvd he0 : ¬ 2^(k+1) ∣ e)
    refine ⟨d, ?_⟩
    exact hEt.trans (by rw [hd, pow_succ, mul_assoc])
  have hBad : ¬ (k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
    k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 28 ∨ k = 31 ∨ k = 36 ∨
    k = 39 ∨ k = 45 ∨ k = 52 ∨ k = 60 ∨ k = 62) := by
    intro hk
    exact twenty_one_core_obstructions41 hP E (fun p hp hp3 hp5 hp41 =>
      hr p (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1) (hP p hp).2 hp3 hp5 hp41)
      hEt hOt hk
  by_cases hLo : k < 20
  · exact (hA n hn hS h32 h20 h28 h4 h3n h5n hr h3a (by change k = 5 ∨ k = 16; omega)).trans (le_max_left _ _)
  · have hh : 20 ≤ k ∧ k ≠ 28 ∧ k ≠ 31 ∧ k ≠ 36 ∧ k ≠ 39 ∧ k ≠ 45 ∧ k ≠ 52 ∧ k ≠ 60 ∧ k ≠ 62 := by omega
    exact (hB n hn hS h32 h20 h28 h4 h3n h5n hr h3a hh).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

