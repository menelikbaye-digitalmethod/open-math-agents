import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ReduceModChar

/-!
An exponent reduction for the sole repeated odd prime 11 with the forced
prime core in this target. The full bound on the exponent of 2 remains
in the two explicitly stated hypotheses.

The second hypothesis is further restricted by 241 dividing n. The new
finite transition bounds and rational tail estimates prove that divisibility
whenever the exponent of 2 is at least 14 and that of 11 is at least 4,
without a distinct-supplier assumption on the primes 7 and 43.

Credit: AlfredMelson for this exact-target integration. The higher exponent
obstructions reuse and adapt the certified argument by @przygodaas-cyber,
Core1052.unitary_11_dvd512, merged in PR42756 at commit
043cddbe6a0495224a6e49c535b3b488d5d93497. The 7321, 523, 131 shift chain
is also present in earlier work in this reduction tree; the compulsory
prime 5 here makes its last step contradictory. The common prime-factor
and unitary-perfect identities are those in the imported merged reductions.
-/

/-!
Exponent restrictions for the sole repeated odd prime 11.
The previously known 7321 → 523 → 131 closure chain is used here with
the compulsory prime 5. All finite arithmetic below is checked by the Lean kernel.
-/

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_four_mod_eight {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 8 ≠ 4 := by
  intro residue
  obtain ⟨child, _, _, _, _, _, core, _⟩ :=
    facts hp (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) balance
  have d : 7321 ∣ 1+11^e :=
    (show 7321 ∣ 1+11^4 by decide).trans
      (one_add_pow_dvd_of_odd_mul (z:=11) (e0:=4) residue)
  have h7321 : 7321 ∈ P := core 7321 (by norm_num) (by decide) (by decide) d
  have h523 : 523 ∈ P := child 523 (by norm_num) (by decide) (by decide)
    7321 h7321 (by decide)
  have h131 : 131 ∈ P := child 131 (by norm_num) (by decide) (by decide)
    523 h523 (by decide)
  have impossible := three 131 h131 (by decide)
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_obstruction {a e r s : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (prime : r.Prime) (r2 : r ≠ 2) (r11 : r ≠ 11) (r5 : r ≠ 5)
    (hit : r ∣ 1+11^s) (shift : 3 ∣ r+1) : e % (2*s) ≠ s := by
  intro residue
  have core := (facts hp (prime_dvd_prime_pow (show Nat.Prime 11 by decide))
    balance).2.2.2.2.2.2.1
  have d := hit.trans (one_add_pow_dvd_of_odd_mul (z:=11) residue)
  have mem := core r prime r2 (by simpa using r11) d
  exact r5 (three r mem shift)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_eight_mod_sixteen {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 16 ≠ 8 := by
  exact exponent_obstruction (r:=17) (s:=8) hp balance three (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_sixteen_mod_thirtytwo {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 32 ≠ 16 := by
  exact exponent_obstruction (r:=51329) (s:=16) hp balance three (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_thirtytwo_mod_sixtyfour {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 64 ≠ 32 := by
  exact exponent_obstruction (r:=257) (s:=32) hp balance three (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_dichotomy {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (even : Even e) : e % 4 = 2 ∨ 64 ∣ e := by
  have h8 := exponent_not_four_mod_eight hp balance three
  have h16 := exponent_not_eight_mod_sixteen hp balance three
  have h32 := exponent_not_sixteen_mod_thirtytwo hp balance three
  have h64 := exponent_not_thirtytwo_mod_sixtyfour hp balance three
  have h2 : e % 2 = 0 := Nat.even_iff.mp even
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

end No13ElevenCompletion

/-!
The 64-exponent Lucas certificate below is from @przygodaas-cyber,
merged commit 043cddbe6a0495224a6e49c535b3b488d5d93497, `Core1052.chain_11_64`.
The smaller 256-exponent certificate uses the same prime as its
`Core1052.unitary_11_dvd512`.
-/

namespace No13ElevenCompletion

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem num_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : (c : ZMod p) ≠ 1 := by
  intro eq
  apply h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using eq)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_156901 : Nat.Prime 156901 := by
  refine lucas_primality 156901 (6 : ZMod 156901) ?_ (fun q hq hd => ?_)
  · rw [show 156901-1 = 156900 from by decide]
    reduce_mod_char
  · have eq : 156901-1 = [2^2, 3^1, 5^2, 523^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 2 = 78450 from by decide]
      have val : (6 : ZMod 156901) ^ 78450 = ((156900 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 3 = 52300 from by decide]
      have val : (6 : ZMod 156901) ^ 52300 = ((78974 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 5 = 31380 from by decide]
      have val : (6 : ZMod 156901) ^ 31380 = ((54551 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 523)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (156901-1) / 523 = 300 from by decide]
      have val : (6 : ZMod 156901) ^ 300 = ((124679 : ℕ) : ZMod 156901) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_46146251 : Nat.Prime 46146251 := by
  refine lucas_primality 46146251 (6 : ZMod 46146251) ?_ (fun q hq hd => ?_)
  · rw [show 46146251-1 = 46146250 from by decide]
    reduce_mod_char
  · have eq : 46146251-1 = [2^1, 5^4, 19^1, 29^1, 67^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 2 = 23073125 from by decide]
      have val : (6 : ZMod 46146251) ^ 23073125 = ((46146250 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 5 = 9229250 from by decide]
      have val : (6 : ZMod 46146251) ^ 9229250 = ((35257773 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 19 = 2428750 from by decide]
      have val : (6 : ZMod 46146251) ^ 2428750 = ((8443714 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 29 = 1591250 from by decide]
      have val : (6 : ZMod 46146251) ^ 1591250 = ((9858143 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46146251-1) / 67 = 688750 from by decide]
      have val : (6 : ZMod 46146251) ^ 688750 = ((21239450 : ℕ) : ZMod 46146251) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_316955440822738177 : Nat.Prime 316955440822738177 := by
  refine lucas_primality 316955440822738177 (5 : ZMod 316955440822738177) ?_ (fun q hq hd => ?_)
  · rw [show 316955440822738177-1 = 316955440822738176 from by decide]
    reduce_mod_char
  · have eq : 316955440822738177-1 = [2^8, 3^2, 19^1, 156901^1, 46146251^1].prod := by decide
    rw [eq] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 2 = 158477720411369088 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 158477720411369088 = ((316955440822738176 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 3 = 105651813607579392 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 105651813607579392 = ((114895156567427293 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 19 = 16681865306459904 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 16681865306459904 = ((13061122014418244 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime_156901).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 156901 = 2020098283776 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 2020098283776 = ((137081535830275410 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime_46146251).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (316955440822738177-1) / 46146251 = 6868498176 from by decide]
      have val : (5 : ZMod 316955440822738177) ^ 6868498176 = ((20192064351579514 : ℕ) : ZMod 316955440822738177) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact num_ne_one (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem chain_11_64 : Nat.Prime 316955440822738177 ∧ 316955440822738177 ∣ 11^64+1 ∧
    Nat.Prime 251 ∧ 251 ∣ 316955440822738177+1 ∧ 9 ∣ 251+1 := by
  exact ⟨prime_316955440822738177, by decide +kernel, by norm_num, by decide +kernel, by decide⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_7417 : Nat.Prime 7417 := by
  refine lucas_primality 7417 (5 : ZMod 7417) ?_ (fun q hq hd => ?_)
  · rw [show 7417-1=7416 by decide]
    reduce_mod_char
  · have hF : 7417-1=[2^3, 3^2, 103^1].prod := by decide
    rw [hF] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (7417-1)/2=3708 by decide]
      have hr : (5 : ZMod 7417)^3708 = ((7416 : ℕ) : ZMod 7417) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (7417-1)/3=2472 by decide]
      have hr : (5 : ZMod 7417)^2472 = ((2312 : ℕ) : ZMod 7417) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (7417-1)/103=72 by decide]
      have hr : (5 : ZMod 7417)^72 = ((2138 : ℕ) : ZMod 7417) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_29669 : Nat.Prime 29669 := by
  refine lucas_primality 29669 (2 : ZMod 29669) ?_ (fun q hq hd => ?_)
  · rw [show 29669-1=29668 by decide]
    reduce_mod_char
  · have hF : 29669-1=[2^2, 7417^1].prod := by decide
    rw [hF] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (29669-1)/2=14834 by decide]
      have hr : (2 : ZMod 29669)^14834 = ((29668 : ℕ) : ZMod 29669) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)
    · have he := (Nat.prime_dvd_prime_iff_eq hq prime_7417).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (29669-1)/7417=4 by decide]
      have hr : (2 : ZMod 29669)^4 = ((16 : ℕ) : ZMod 29669) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem prime_15190529 : Nat.Prime 15190529 := by
  refine lucas_primality 15190529 (3 : ZMod 15190529) ?_ (fun q hq hd => ?_)
  · rw [show 15190529-1=15190528 by decide]
    reduce_mod_char
  · have hF : 15190529-1=[2^9, 29669^1].prod := by decide
    rw [hF] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (15190529-1)/2=7595264 by decide]
      have hr : (3 : ZMod 15190529)^7595264 = ((15190528 : ℕ) : ZMod 15190529) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)
    · have he := (Nat.prime_dvd_prime_iff_eq hq prime_29669).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (15190529-1)/29669=512 by decide]
      have hr : (3 : ZMod 15190529)^512 = ((13897567 : ℕ) : ZMod 15190529) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact num_ne_one (by decide)

end No13ElevenCompletion

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_sixtyfour_mod_128 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 128 ≠ 64 := by
  intro residue
  obtain ⟨child, _, _, _, _, _, core, _⟩ :=
    facts hp (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) balance
  obtain ⟨prime, hit, prime251, shift251, _⟩ := chain_11_64
  have hbase : 316955440822738177 ∣ 1+11^64 := by
    simpa only [Nat.add_comm] using hit
  have hq : 316955440822738177 ∣ 1+11^e :=
    hbase.trans (one_add_pow_dvd_of_odd_mul (z:=11) (e0:=64) residue)
  have mem : 316955440822738177 ∈ P := core _ prime (by decide) (by decide) hq
  have h251 : 251 ∈ P := child 251 prime251 (by decide) (by decide) _ mem shift251
  have impossible := three 251 h251 (by decide)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_not_128_mod_256 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5) : e % 256 ≠ 128 := by
  intro residue
  obtain ⟨child, _, _, _, _, _, core, _⟩ :=
    facts hp (prime_dvd_prime_pow (show Nat.Prime 11 by decide)) balance
  have hit : 15361 ∣ 1+11^e := (show 15361 ∣ 1+11^128 by decide +kernel).trans
    (one_add_pow_dvd_of_odd_mul (z:=11) (e0:=128) residue)
  have p15361 : 15361 ∈ P := core 15361 (by norm_num) (by decide) (by decide) hit
  have p7681 : 7681 ∈ P := child 7681 (by norm_num) (by decide) (by decide) 15361 p15361 (by decide)
  have p23 : 23 ∈ P := child 23 (by norm_num) (by decide) (by decide) 7681 p7681 (by decide)
  have impossible := three 23 p23 (by decide)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exponent_dichotomy_512 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*11^e*(∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p+1 → p=5)
    (even : Even e) : e % 4 = 2 ∨ 512 ∣ e := by
  rcases exponent_dichotomy hp balance three even with h | h
  · exact Or.inl h
  · right
    have h128 := exponent_not_sixtyfour_mod_128 hp balance three
    have h256 := exponent_not_128_mod_256 hp balance three
    have h512 : e % 512 ≠ 256 :=
      exponent_obstruction (r:=15190529) (s:=256) hp balance three prime_15190529
        (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
    omega

end No13ElevenCompletion

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

/- A Mersenne prime larger than 3 has an odd exponent. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem mersenne_odd_form {p k : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hk : p+1 = 2^k) : ∃ i : ℕ, k=2*i+1 ∧ p+1=2*4^i := by
  rcases Nat.even_or_odd k with even | odd
  · obtain ⟨i, hi⟩ := even
    have he : k = 2*i := by omega
    have hpow : 2^k % 3 = 1 := by
      rw [he, pow_mul]
      norm_num [Nat.pow_mod]
    have hd : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  · obtain ⟨i, hi⟩ := odd
    refine ⟨i, hi, ?_⟩
    rw [hk, hi, pow_succ, pow_mul]
    norm_num [Nat.mul_comm]

/- The existing geometric product bound, specialized to odd dyadic exponents.
The conclusion is `2^s/(2^s-3)` when `s=2*k₀+1`. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem odd_dyadic_tail {Q : Finset ℕ} {β : ℕ → ℚ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (shape : ∀ p ∈ Q, ∃ i : ℕ, k₀ ≤ i ∧ p+1=2*4^i)
    (weights : ∀ p ∈ Q, 0 ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) :
    ∏ p ∈ Q, β p ≤ (2*(4:ℚ)^k₀)/(2*(4:ℚ)^k₀-3) := by
  classical
  let f (p : ℕ) := if h : p ∈ Q then (shape p h).choose else 0
  have hf (p : ℕ) (hp : p ∈ Q) : k₀ ≤ f p ∧ p+1=2*4^(f p) := by
    simpa [f, hp] using (shape p hp).choose_spec
  have inj : Set.InjOn f ↑Q := by
    intro p hp q hq he
    have h1 := (hf p hp).2
    have h2 := (hf q hq).2
    rw [he] at h1
    omega
  let T := Q.image f
  have hlow : 4 ≤ 2*4^k₀ := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 4) hk₀
    norm_num at h
    omega
  have bound := geom_bound (z:=4) (c:=2) (v:=2) (by decide)
    T.card T k₀ rfl hlow (by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (hf p hp).1)
  have same (p : ℕ) (hp : p ∈ Q) :
      ((p:ℚ)+1)/((p:ℚ)-1) =
        (2*(4:ℚ)^(f p))/(2*(4:ℚ)^(f p)-2) := by
    have he : (p:ℚ)+1 = 2*(4:ℚ)^(f p) := by exact_mod_cast (hf p hp).2
    rw [show (p:ℚ)-1 = ((p:ℚ)+1)-2 by ring, he]
  calc
    ∏ p ∈ Q, β p ≤ ∏ p ∈ Q, ((p:ℚ)+1)/((p:ℚ)-1) :=
      Finset.prod_le_prod (fun p hp => (weights p hp).1)
        (fun p hp => (weights p hp).2)
    _ = ∏ p ∈ Q, (2*(4:ℚ)^(f p))/(2*(4:ℚ)^(f p)-2) :=
      Finset.prod_congr rfl same
    _ = ∏ i ∈ T, (2*(4:ℚ)^i)/(2*(4:ℚ)^i-2) := by
      dsimp only [T]
      rw [Finset.prod_image inj]
    _ ≤ (2*(4:ℚ)^k₀)/(2*(4:ℚ)^k₀-3) := by
      norm_num only at bound
      exact bound

end No13ElevenCompletion

namespace E1052Force241
open scoped BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem factor_false {q d : ℕ} (hp : q.Prime) (hd : 1 < d) (hu : d < q)
    (hmod : q % d = 0) : False := by
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
  omega

/- The remaining pure-11 terminals up to one million. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem pure11_short {q k j : ℕ} (hp : q.Prime) (h3 : q % 3 = 1) (h5 : q % 5 ≠ 4)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hshift : q+1 = 2^k * 11^j)
    (hle : q ≤ 1000000) : q ∈ ({43,241,967,5323,117127} : Finset ℕ) := by
  have hkpos : 0 < 2^k := by positivity
  have hjpos : 0 < 11^j := by positivity
  have hkl : 2^k ≤ q+1 := by
    rw [hshift]
    simpa using Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt hjpos)
  have hjl : 11^j ≤ q+1 := by
    rw [hshift, Nat.mul_comm]
    simpa using Nat.mul_le_mul_left (11^j) (Nat.succ_le_of_lt hkpos)
  have ksmall : k < 20 := by
    by_contra! hs
    have hh := (Nat.pow_le_pow_right (by decide : 0<2) hs).trans hkl
    change 1048576 ≤ q+1 at hh
    omega
  have jsmall : j < 6 := by
    by_contra! hs
    have hh := (Nat.pow_le_pow_right (by decide : 0<11) hs).trans hjl
    change 1771561 ≤ q+1 at hh
    omega
  have tab : ∀ j : Fin 6, ∀ k : Fin 20, let q := 2^k.val*11^j.val-1
      1≤k.val → 1≤j.val → q≤1000000 → q%3=1 → q%5≠4 →
      q∈({43,241,967,5323,117127} : Finset ℕ) ∨
      ∃ d ∈ ({5,7,17,19,23,41,229,257} : Finset ℕ), 1<d ∧ d<q ∧ q%d=0 := by decide +kernel
  have v := tab ⟨j,jsmall⟩ ⟨k,ksmall⟩
  dsimp only at v
  have heq : 2^k * 11^j - 1 = q := by omega
  rw [heq] at v
  rcases v hk hj hle h3 h5 with ok|⟨d,_,hd,hu,hw⟩
  · exact ok
  · exact False.elim (factor_false hp hd hu hw)

/- Each large pure-11 terminal belongs to one of six boxes for zleaf_box_bound. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem pure11_box {q k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hshift : q+1 = 2^k * 11^j) (hlarge : 1000000 < q) :
    (j=1 ∧ 17≤k) ∨ (j=2 ∧ 14≤k) ∨ (j=3 ∧ 10≤k) ∨
      (j=4 ∧ 7≤k) ∨ (j=5 ∧ 3≤k) ∨ 6≤j := by
  by_cases h : 6 ≤ j
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have jsmall : j < 6 := by omega
  have kb : k < 17 ∨ 17 ≤ k := by omega
  rcases kb with ks|kl
  · have tab : ∀ j : Fin 6, ∀ k : Fin 17, 1 ≤ j.val → 1 ≤ k.val →
        1000001 < 2^k.val*11^j.val →
        (j.val=1 ∧ 17≤k.val) ∨ (j.val=2 ∧ 14≤k.val) ∨ (j.val=3 ∧ 10≤k.val) ∨
          (j.val=4 ∧ 7≤k.val) ∨ (j.val=5 ∧ 3≤k.val) ∨ 6≤j.val := by decide +kernel
    have hprod : 1000001 < 2^k*11^j := by omega
    exact tab ⟨j,jsmall⟩ ⟨k,ks⟩ hj hk hprod
  · omega


/- An exceptional upward edge: 307 or 967 may use multiplier two; other small multipliers fail. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem short_edge {p q m : ℕ} (hset : p ∈ ({223,307,613,487,967,1933} : Finset ℕ))
    (hp : q.Prime) (hmod : m%6=2) (h5 : ¬5∣m) (h13 : ¬13∣m) (he : q+1=m*p) :
    (p=307 ∧ m=2) ∨ (p=967 ∧ m=2) ∨ (fun p : ℕ => if p=487 then 32 else 8) p ≤ m := by
  by_cases big : 32 ≤ m
  · right; right; try dsimp only; split_ifs <;> omega
  have tab : ∀ p ∈ ({223,307,613,487,967,1933} : Finset ℕ), ∀ m : Fin 32,
      let q := m.val*p-1
      m.val%6=2 → ¬5∣m.val → ¬13∣m.val →
      (p=307 ∧ m.val=2) ∨ (p=967 ∧ m.val=2) ∨ (fun p : ℕ => if p=487 then 32 else 8) p ≤ m.val ∨
        ∃ d ∈ ({5,7,17} : Finset ℕ), 1<d ∧ d<q ∧ q%d=0 := by decide +kernel
  have v := tab p hset ⟨m,by omega⟩
  dsimp only at v
  have heq : m*p-1=q := by omega
  rw [heq] at v
  rcases v hmod h5 h13 with ok|ok|ok|⟨d,_,hd,hu,hw⟩
  · exact Or.inl ok
  · exact Or.inr (Or.inl ok)
  · exact Or.inr (Or.inr ok)
  · exact False.elim (factor_false hp hd hu hw)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem path_comparisons :
    (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) ≤ ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) ∧ (((400:ℚ)+1)/((400:ℚ)-1)) ≤ ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) ∧
    (((1001:ℚ)+1)/((1001:ℚ)-1)) ≤ ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) ∧ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (8*307-1) ≤ (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) ∧
    (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (8*967-1) ≤ (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) := by
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem pure11_boxes_product : (fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 17 1*(fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 14 2*(fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 10 3*
    (fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 7 4*(fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 3 5*(fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) 1 6 ≤ 45000/44999 := by norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem final_margin :
    (fun p : ℕ => 1+1/(p:ℚ)) (2^14)*((1+1/(3:ℚ))*(1+1/(5:ℚ))*(1+1/(7:ℚ))*(1+1/(31:ℚ))*(1+1/(43:ℚ))*(1+1/(61:ℚ))*(1+1/(127:ℚ)))*(fun p : ℕ => 1+1/(p:ℚ)) (11^4)*
      (((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1)))*(((5503:ℚ)+1)/((5503:ℚ)-1))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1)))*(((15000:ℚ)+1)/((15000:ℚ)-1))*(((8191:ℚ)+1)/((8191:ℚ)-1))*(fun s : ℕ => (2:ℚ)^s/(2^s-3)) 17*
        ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)))*(((5323:ℚ)+1)/((5323:ℚ)-1))*(((117127:ℚ)+1)/((117127:ℚ)-1))*(45000/44999)) < 2 := by
  norm_num

end E1052Force241

namespace E1052Force241
open scoped BigOperators
open Finset

/- Aggregate the pure-eleven paths, with the registered zleaf_box_bound specialized to z=11
    supplied by hbox. These are paths after the seven fixed simple components were peeled. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem pure11_product_bound (S : Finset ℕ) (β : ℕ → ℚ) (k j : ℕ → ℕ)
    (hform : ∀ q ∈ S, 1 ≤ k q ∧ 1 ≤ j q ∧ q+1=2^(k q)*11^(j q))
    (hprime : ∀ q ∈ S, q.Prime) (h3 : ∀ q ∈ S, q%3=1) (h5 : ∀ q ∈ S, q%5≠4)
    (h43 : 43∉S) (h241 : 241∉S)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q)
    (h967 : 967∈S → β 967 ≤ ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))))
    (hbox : ∀ (k0 j0 : ℕ), 1 ≤ k0 → 1 ≤ j0 → ∀ (T : Finset ℕ), T ⊆ S →
      (∀ q ∈ T, ∃ k' j' : ℕ, k0 ≤ k' ∧ j0 ≤ j' ∧ q+1=2^k'*11^j') →
      (∏ q ∈ T, β q) ≤ (fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) k0 j0) :
    (∏ q ∈ S, β q) ≤ ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)))*(((5323:ℚ)+1)/((5323:ℚ)-1))*(((117127:ℚ)+1)/((117127:ℚ)-1))*(45000/44999) := by
  classical
  let N := S.filter (fun q => q ≤ 1000000)
  let X := S.filter (fun q => ¬ q ≤ 1000000)
  let U : Finset ℕ := {967,5323,117127}
  let G : ℕ → ℚ := fun q => if q=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q
  have ns : N ⊆ S := filter_subset _ _
  have xs : X ⊆ S := filter_subset _ _
  have nsub : N ⊆ U := by
    intro q hq
    have mem := ns hq
    obtain ⟨hk,hj,hs⟩ := hform q mem
    have v := pure11_short (hprime q mem) (h3 q mem) (h5 q mem) hk hj hs (mem_filter.mp hq).2
    simp only [U, mem_insert, mem_singleton] at v ⊢
    rcases v with rfl|rfl|h
    · exact False.elim (h43 mem)
    · exact False.elim (h241 mem)
    · exact h
  have g1 (q : ℕ) (hq : q∈U) : 1 ≤ G q := by
    simp only [U, mem_insert, mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num [G]
  have near : (∏ q ∈ N, β q) ≤ ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)))*(((5323:ℚ)+1)/((5323:ℚ)-1))*(((117127:ℚ)+1)/((117127:ℚ)-1)) := calc
    _ ≤ ∏ q ∈ N, G q := Finset.prod_le_prod (fun q hq => (hβ q (ns hq)).1) (by
      intro q hq
      by_cases hh : q=967
      · subst q; simpa [G] using h967 (ns hq)
      · simpa [G, hh] using (hβ q (ns hq)).2)
    _ ≤ ∏ q ∈ U, G q := Finset.prod_le_prod_of_subset_of_one_le nsub
      (fun q hq => (show (0:ℚ) ≤ 1 by decide).trans (g1 q (nsub hq)))
      (fun q hq _ => g1 q hq)
    _ = _ := by norm_num [U, G, Finset.prod_insert]
  let J : Finset ℕ := {1,2,3,4,5,6}
  let key : ℕ → ℕ := fun q => min (j q) 6
  have maps (q : ℕ) (hq : q∈X) : key q∈J := by
    have h := (hform q (xs hq)).2.1
    simp only [J, mem_insert, mem_singleton, key]
    omega
  have far : (∏ q ∈ X, β q) ≤ 45000/44999 := calc
    _ = ∏ t ∈ J, ∏ q ∈ X.filter (fun q => key q=t), β q :=
      (Finset.prod_fiberwise_of_maps_to maps β).symm
    _ ≤ ∏ t ∈ J, (fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) ((fun j : ℕ => if j=1 then 17 else if j=2 then 14 else if j=3 then 10 else if j=4 then 7 else if j=5 then 3 else 1) t) t := by
      apply Finset.prod_le_prod
      · intro t ht
        exact Finset.prod_nonneg (fun q hq => (hβ q (xs (mem_filter.mp hq).1)).1)
      · intro t ht
        have ht1 : 1 ≤ t := by simp only [J, mem_insert, mem_singleton] at ht; omega
        have hk0 : 1 ≤ (fun j : ℕ => if j=1 then 17 else if j=2 then 14 else if j=3 then 10 else if j=4 then 7 else if j=5 then 3 else 1) t := by try dsimp only; split_ifs <;> omega
        apply hbox _ _ hk0 ht1 _ ((filter_subset _ _).trans xs)
        intro q hq
        obtain ⟨hx,heq⟩ := mem_filter.mp hq
        obtain ⟨hk,hj,hs⟩ := hform q (xs hx)
        have high : 1000000 < q := by have := (mem_filter.mp hx).2; omega
        have disj := pure11_box hk hj hs high
        refine ⟨k q,j q,?_,?_,hs⟩
        · rw [←heq]
          rcases disj with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|h1
          all_goals first
            | rw [show key q = min (j q) 6 from rfl, h1]; exact h2
            | rw [show key q = min (j q) 6 from rfl, Nat.min_eq_right h1]; exact hk
        · rw [←heq]; exact Nat.min_le_left _ _
    _ ≤ _ := by norm_num [J, Finset.prod_insert]
  have eq : (∏ q ∈ N, β q)*(∏ q ∈ X, β q)=∏ q ∈ S, β q :=
    Finset.prod_filter_mul_prod_filter_not S _ β
  rw [←eq]
  exact mul_le_mul near far (Finset.prod_nonneg (fun q hq => (hβ q (xs hq)).1))
    (by norm_num)
end E1052Force241

namespace E1052Force241
open Finset





set_option synthInstance.maxSize 8192 in
/- Least-child restrictions strengthen the endpoint table into a transition table. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem least_small_cut {c q : ℕ} (hc : c ∈ ({7,31,43,61,127} : Finset ℕ)) (hp : q.Prime) (hq13 : q≠13)
    (h3 : q%3=1) (h5 : q%5≠4) (hd : c∣q+1) (h13 : ¬13∣q+1)
    (h7sq : ¬49∣q+1) (h43sq : ¬1849∣q+1)
    (least : ∀ r : ℕ, r.Prime → r≠2 → r∉({11}:Finset ℕ) → r∣q+1 → c≤r) :
    (c=7 ∧ (q=223 ∨ q=307)) ∨ (c=31 ∧ q=61) ∨ (c=61 ∧ q=487) ∨ (fun c : ℕ => if c=7 then 400 else if c=31 then 991 else
  if c=43 then 5503 else if c=61 then 1001 else 15000) c ≤ q := by
  obtain ⟨m,hm⟩ := hd
  by_cases big : 128 ≤ m
  · have ht : (fun c : ℕ => if c=7 then 400 else if c=31 then 991 else
  if c=43 then 5503 else if c=61 then 1001 else 15000) c ≤ c*128-1 := by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide
    have hh := Nat.mul_le_mul_left c big
    right; right; right; omega
  have tab : ∀ c ∈ ({7,31,43,61,127} : Finset ℕ), ∀ m : Fin 128, let q := c*m.val-1
      q≠13 → q%3=1 → q%5≠4 → ¬13∣c*m.val → ¬49∣c*m.val → ¬1849∣c*m.val →
      (∀ r ∈ ({7,17,19,23,29,31,37,41,43,47,53,59,71,83,89,101,107,113} : Finset ℕ), r<c → ¬r∣c*m.val) →
      (c=7 ∧ (q=223 ∨ q=307)) ∨ (c=31 ∧ q=61) ∨ (c=61 ∧ q=487) ∨
        (fun c : ℕ => if c=7 then 400 else if c=31 then 991 else
  if c=43 then 5503 else if c=61 then 1001 else 15000) c ≤ q ∨ ∃ d ∈ ({2,5,7,11,13,17,31,37} : Finset ℕ),
          1<d ∧ d<q ∧ q%d=0 := by decide +kernel
  have vals : ∀ r ∈ ({7,17,19,23,29,31,37,41,43,47,53,59,71,83,89,101,107,113} : Finset ℕ), r.Prime ∧ r≠2 ∧ r∉({11}:Finset ℕ) := by decide +kernel
  have v := tab c hc ⟨m,by omega⟩
  dsimp only at v
  rw [←hm] at v
  simp only [Nat.add_sub_cancel] at v
  have cut := v hq13 h3 h5 h13 h7sq h43sq (fun r hr lt dvd => by
    obtain ⟨pr,ne,na⟩ := vals r hr
    exact (not_le.mpr lt) (least r pr ne na dvd))
  rcases cut with h|h|h|h|⟨d,_,dl,du,dv⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero dv)
    omega




set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem generic {p : ℕ} (h : p∉({3,5,7,31,43,61,127,223,241,307,487,613,967,1933} : Finset ℕ)) : (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) p=(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  simp only [mem_insert, mem_singleton, not_or] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem c_anti {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) : (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) v ≤ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) u := by
  have h2 : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hle : (u:ℚ) ≤ v := by exact_mod_cast huv
  try dsimp only
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem master_weights {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h241 : 241∉P)
    (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) p ∧ (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) p ≤ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  by_cases mem : p∈({3,5,7,31,43,61,127,223,241,307,487,613,967,1933} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim (h241 hp) | norm_num
  · rw [generic mem]
    refine ⟨?_,le_rfl⟩
    have h2 : (2:ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    try dsimp only
    rw [le_div_iff₀ (by linarith)]
    field_simp
    nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem master_transitions {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h241 : 241∉P)
    (three : ∀ p ∈ P, 3∣p+1 → p=5) (five : ∀ p ∈ P, ¬5∣p+1)
    (h13 : 13∉P) (z13 : ∀ p ∈ P, ¬13∣p+1) (z49 : ∀ p ∈ P, ¬49∣p+1)
    (z1849 : ∀ p ∈ P, ¬1849∣p+1)
    (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (hd : c∣p+1)
    (least : ∀ r : ℕ, r.Prime → r≠2 → r∉({11}:Finset ℕ) → r∣p+1 → c≤r)
    (different : (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) c≠(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) c) : (1+1/(c:ℚ))*(fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) p ≤ (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) c := by
  have mem : c∈({3,5,7,31,43,61,127,223,241,307,487,613,967,1933} : Finset ℕ) := by by_contra n; exact different (generic n)
  have pp := (hP p hp).1
  have hpw := (master_weights hP h241 p hp).2
  have hZ : p≠13 := by rintro rfl; exact h13 hp
  have p5 : p%5≠4 := by
    intro h
    exact five p hp (Nat.dvd_of_mod_eq_zero (by omega))
  have p3 (lar : 7 ≤ c) : p%3=1 := by
    have hcpos := Nat.le_of_dvd (Nat.succ_pos p) hd
    by_cases pd : 3∣p
    · have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp pd
      omega
    · have hm : p%3≠0 := fun he => pd (Nat.dvd_of_mod_eq_zero he)
      by_contra bad
      have h5p := three p hp (Nat.dvd_of_mod_eq_zero (by omega))
      omega
  have cut (hc' : c∈({7,31,43,61,127} : Finset ℕ)) := least_small_cut hc' pp hZ (p3 (by
    simp only [mem_insert, mem_singleton] at hc'; omega)) p5 hd (z13 p hp) (z49 p hp) (z1849 p hp) least
  have heavy (hc' : c∈({223,307,613,487,967,1933} : Finset ℕ)) :
      (c=307 ∧ p=613) ∨ (c=967 ∧ p=1933) ∨ (fun p : ℕ => if p=487 then 32 else 8) c*c-1 ≤ p := by
    obtain ⟨m,hm⟩ := hd
    have hc6 : c%6=1 := by
      simp only [mem_insert, mem_singleton] at hc'
      rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hlar : 7 ≤ c := by simp only [mem_insert, mem_singleton] at hc'; omega
    have hp2 := Nat.odd_iff.mp (pp.odd_of_ne_two (hP p hp).2)
    have hp6 : p%6=1 := by have := p3 hlar; omega
    have hrem := congrArg (fun x : ℕ => x%6) hm
    rw [Nat.mul_mod,hc6,Nat.one_mul,Nat.mod_mod] at hrem
    have m6 : m%6=2 := by omega
    have h5 : ¬5∣m := fun hh => five p hp (hm ▸ dvd_mul_of_dvd_right hh c)
    have h13' : ¬13∣m := fun hh => z13 p hp (hm ▸ dvd_mul_of_dvd_right hh c)
    rcases short_edge hc' pp m6 h5 h13' (hm.trans (Nat.mul_comm _ _)) with h|h|h
    · left; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,by omega⟩
    · right; left; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,by omega⟩
    · right
      have := Nat.mul_le_mul_right c h
      rw [Nat.mul_comm c m] at hm
      omega
  have far (N : ℕ) (hN : 2 ≤ N) (ge : N ≤ p)
      (hh : (1+1/(c:ℚ))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) N ≤ (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) c) :
      (1+1/(c:ℚ))*(fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) p ≤ (fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) c :=
    (mul_le_mul_of_nonneg_left (hpw.trans (c_anti hN ge)) (by positivity)).trans hh
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain rfl := three p hp hd; norm_num
  · exact False.elim (five p hp hd)
  · have h := cut (by decide)
    have hz : (p=223 ∨ p=307) ∨ 400 ≤ p := by simpa using h
    rcases hz with (rfl|rfl)|ge
    · norm_num
    · norm_num
    · exact far 400 (by decide) ge (by norm_num)
  · have h := cut (by decide)
    have hz : (p=61) ∨ 991 ≤ p := by simpa using h
    rcases hz with rfl|ge
    · norm_num
    · exact far 991 (by decide) ge (by norm_num)
  · have h := cut (by decide)
    have hz : 5503 ≤ p := by simpa using h
    exact far 5503 (by decide) hz (by norm_num)
  · have h := cut (by decide)
    have hz : (p=487) ∨ 1001 ≤ p := by simpa using h
    rcases hz with rfl|ge
    · norm_num
    · exact far 1001 (by decide) ge (by norm_num)
  · have h := cut (by decide)
    have hz : 15000 ≤ p := by simpa using h
    exact far 15000 (by decide) hz (by norm_num)
  · have h := heavy (by decide)
    have hz : 1783 ≤ p := by simpa using h
    exact far 1783 (by decide) hz (by norm_num)
  · exact False.elim (h241 hc)
  · have h := heavy (by decide)
    have hz : (p=613) ∨ 2455 ≤ p := by simpa using h
    rcases hz with rfl|ge
    · norm_num
    · exact far 2455 (by decide) ge (by norm_num)
  · have h := heavy (by decide)
    have hz : 15583 ≤ p := by simpa using h
    exact far 15583 (by decide) hz (by norm_num)
  · have h := heavy (by decide)
    have hz : 4903 ≤ p := by simpa using h
    exact far 4903 (by decide) hz (by norm_num)
  · have h := heavy (by decide)
    have hz : (p=1933) ∨ 7735 ≤ p := by simpa using h
    rcases hz with rfl|ge
    · norm_num
    · exact far 7735 (by decide) ge (by norm_num)
  · have h := heavy (by decide)
    have hz : 15463 ≤ p := by simpa using h
    exact far 15463 (by decide) hz (by norm_num)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem exists_master_weight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h241 : 241∉P)
    (three : ∀ p ∈ P, 3∣p+1 → p=5) (five : ∀ p ∈ P, ¬5∣p+1)
    (h13 : 13∉P) (z13 : ∀ p ∈ P, ¬13∣p+1) (z49 : ∀ p ∈ P, ¬49∣p+1)
    (z1849 : ∀ p ∈ P, ¬1849∣p+1) :
    ∃ β : ℕ → ℚ, (∀ p∈P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p) ∧
      (∀ p∈P, ∀ c∈P, c∣p+1 →
        (∀ r : ℕ, r.Prime → r≠2 → r∉({11}:Finset ℕ) → r∣p+1 → c≤r) →
        β c ≠ (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) c → (1+1/(c:ℚ))*β p ≤ β c) ∧
      β 3=8/5 ∧ β 7=(1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) ∧ β 31=(1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) ∧
      β 43=(1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) ∧ β 127=(1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) ∧
      β 8191=(((8191:ℚ)+1)/((8191:ℚ)-1)) ∧ β 967=((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) := by
  refine ⟨(fun p : ℕ =>
  if p=3 then (8/5:ℚ) else if p=5 then 6/5 else if p=7 then (1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else
  if p=31 then (1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=43 then (1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)) else
  if p=61 then (1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=127 then (1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)) else
  if p=223 then ((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))) else if p=241 then 1 else if p=307 then (1+1/(307:ℚ))*(1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=487 then ((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))) else if p=613 then (1+1/(613:ℚ))*(((4903:ℚ)+1)/((4903:ℚ)-1)) else
  if p=967 then ((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1))) else if p=1933 then (1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)) else (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p), master_weights hP h241,
    master_transitions hP h241 three five h13 z13 z49 z1849, ?_⟩
  norm_num

end E1052Force241

namespace E1052Force241

open Finset
open scoped BigOperators
open No13ElevenCompletion (mersenne_odd_form odd_dyadic_tail)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem product_peel_one (S : Finset ℕ) (β : ℕ → ℚ) (x : ℕ) (b : ℚ)
    (hβ : ∀ q∈S, 0≤β q) (hb1 : 1≤b) (hb : β x≤b) :
    (∏ q∈S,β q) ≤ b*(∏ q∈S.erase x,β q) := by
  classical
  have hn := Finset.prod_nonneg (s:=S.erase x)
    (fun q hq => hβ q (Finset.mem_of_mem_erase hq))
  by_cases h : x∈S
  · rw [← Finset.mul_prod_erase _ _ h]
    exact mul_le_mul_of_nonneg_right hb hn
  · rw [Finset.erase_eq_of_notMem h]
    have hn' : 0≤∏ q∈S,β q := Finset.prod_nonneg hβ
    simpa using mul_le_mul_of_nonneg_right hb1 hn'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem mersenne_cap (V : Finset ℕ) (β : ℕ → ℚ)
    (hP : ∀ p∈V, p.Prime)
    (hshape : ∀ p∈V, ∃ k : ℕ, p+1=2^k)
    (hβ : ∀ p∈V, 0≤β p ∧ β p≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)
    (b3 : β 3=8/5) (b7 : β 7=(1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))))
    (b31 : β 31=(1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))))
    (b127 : β 127=(1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1))) (b8191 : β 8191=(((8191:ℚ)+1)/((8191:ℚ)-1))) :
    (∏ p∈V,β p) ≤
      (8/5)*((1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))))*((1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))))*
        ((1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)))*(((8191:ℚ)+1)/((8191:ℚ)-1))*(fun s : ℕ => (2:ℚ)^s/(2^s-3)) 17 := by
  classical
  let K : Finset ℕ := {3,7,31,127,8191}
  let A := V.filter (·∈K)
  let B := V.filter (·∉K)
  have hAK : A⊆K := fun p h => (mem_filter.mp h).2
  have hBV : B⊆V := filter_subset _ _
  have h1 (p : ℕ) (h : p∈K) : 1≤β p := by
    simp only [K, mem_insert, mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [b3, b7, b31, b127, b8191]
  have hsmall : (∏ p∈A,β p) ≤
      (8/5)*((1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))))*((1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))))*((1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)))*(((8191:ℚ)+1)/((8191:ℚ)-1)) := by
    calc
      _ ≤ ∏ p∈K,β p := Finset.prod_le_prod_of_subset_of_one_le hAK
        (fun p h => le_trans (by decide : (0:ℚ)≤1) (h1 p (hAK h)))
        (fun p h _ => h1 p h)
      _ = _ := by
        norm_num [K, Finset.prod_insert, b3, b7, b31, b127, b8191]
        <;> ring
  have hlarge : (∏ p∈B,β p) ≤ (fun s : ℕ => (2:ℚ)^s/(2^s-3)) 17 := by
    have shape (p : ℕ) (hp : p∈B) : ∃ i : ℕ, 8 ≤ i ∧ p+1=2*4^i := by
      have pn := (mem_filter.mp hp).2
      have pV := hBV hp
      obtain ⟨k,hk⟩ := hshape p pV
      have p3 : 3<p := by
        have h2 := (hP p pV).two_le
        have n2 : p≠2 := by
          rintro rfl
          cases k with
          | zero => norm_num at hk
          | succ n =>
            rw [pow_succ] at hk
            omega
        have n3 : p≠3 := by
          rintro rfl
          exact pn (by decide)
        omega
      obtain ⟨i,_,hp4⟩ := mersenne_odd_form (hP p pV) p3 hk
      refine ⟨i, ?_, hp4⟩
      by_contra! hi
      have hEq : p = 2*4^i-1 := by omega
      have pp := hP p pV
      rw [hEq] at pn pp
      interval_cases i <;> first | exact pn (by decide) | norm_num at pp
    have ht := odd_dyadic_tail (Q:=B) (β:=β) (k₀:=8) (by decide) shape
      (fun p h => hβ p (hBV h))
    norm_num at ht ⊢
    exact ht
  have hp : ∏ p∈V,β p = (∏ p∈A,β p)*(∏ p∈B,β p) :=
    (Finset.prod_filter_mul_prod_filter_not V (·∈K) β).symm
  rw [hp]
  have ha0 : 0 ≤ (∏ p∈A,β p) :=
    Finset.prod_nonneg fun p h => (hβ p (Finset.mem_filter.mp h).1).1
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p h => (hβ p (hBV h)).1) (ha0.trans hsmall)


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
private theorem ratI_pow_le {p m n : ℕ} (hp : 0<p) (hmn : m≤ n) :
    (fun p : ℕ => 1+1/(p:ℚ)) (p^n) ≤ (fun p : ℕ => 1+1/(p:ℚ)) (p^m) := by
  try dsimp only
  have hpos : (0:ℚ) < ((p^m : ℕ):ℚ) := by exact_mod_cast (pow_pos hp m)
  have hle : ((p^m : ℕ):ℚ) ≤ ((p^n : ℕ):ℚ) := by exact_mod_cast (Nat.pow_le_pow_right hp hmn)
  exact add_le_add_right (one_div_le_one_div_of_le hpos hle) 1

end E1052Force241

namespace E1052Force241

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen prime_dvd_prime_pow two_pow_of_no_odd_prime zleaf_form)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem forced_241 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏ q∈P,(q+1)) = 2^(a+1)*11^e*(∏ q∈P,q))
    (three : ∀ p∈P,3∣p+1 → p=5) (five : ∀ p∈P,¬5∣p+1)
    (h13 : 13∉P) (ha : 14≤a) (he : 4≤e)
    (hbox : ∀ (k0 j0 : ℕ), 1≤k0 → 1≤j0 → ∀ (T : Finset ℕ) (β : ℕ→ℚ),
      (∀ q∈T,0≤β q ∧ β q≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q) →
      (∀ q∈T,∃ k j : ℕ,k0≤k ∧ j0≤j ∧ q+1=2^k*11^j) →
      (∏ q∈T,β q) ≤ (fun k j : ℕ => (2:ℚ)^(k-1)*11^j/((2:ℚ)^(k-1)*11^j-3)) k0 j0) :
    241∈P := by
  classical
  by_contra no241
  have p11 : Nat.Prime 11 := by norm_num
  have hK := prime_dvd_prime_pow (e:=e) p11
  obtain ⟨child,_,_,_,_,square,_,_⟩ := facts hP hK E
  have no13 (p : ℕ) (hp : p∈P) (d : 13∣p+1) : False :=
    h13 (child 13 (by norm_num) (by decide) (by decide) p hp d)
  have no49 := square 7 (by norm_num) (by decide) (by decide)
  have no1849 := square 43 (by norm_num) (by decide) (by decide)
  obtain ⟨β,bw,bt,b3,b7,b31,b43,b127,b8191,b967⟩ :=
    exists_master_weight hP no241 three five h13 no13 no49 no1849
  obtain ⟨L,hLP,hEnd,global⟩ := master_gen hP hK (pow_pos p11.pos e) E β bw bt
  let M := L.filter (fun p => ¬11∣p+1)
  let U := L.filter (fun p => 11∣p+1)
  have mL : M⊆L := filter_subset _ _
  have uL : U⊆L := filter_subset _ _
  have pos (q : ℕ) (h : q∈L) : 0≤β q :=
    le_trans (by positivity) (bw q (hLP h)).1
  have wL (q : ℕ) (h : q∈L) : 0≤β q ∧ β q≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q :=
    ⟨pos q h,(bw q (hLP h)).2⟩
  have hm (q : ℕ) (h : q∈M) : ∃ k : ℕ,q+1=2^k := by
    have he := (mem_filter.mp h).2
    exact two_pow_of_no_odd_prime (fun r hr hr2 hd =>
      he ((mem_singleton.mp (hEnd q (mL h) r hr hr2 hd)) ▸ hd))
  have mcap := mersenne_cap M β (fun q h => (hP q (hLP (mL h))).1) hm
    (fun q h => wL q (mL h)) b3 b7 b31 b127 b8191
  let S := U.erase 43
  have sU : S⊆U := fun _ h => mem_of_mem_erase h
  have sL : S⊆L := sU.trans uL
  have sP : S⊆P := sL.trans hLP
  have hshape (q : ℕ) (h : q∈S) : ∃ k j : ℕ,1≤k ∧ 1≤j ∧ q+1=2^k*11^j := by
    apply zleaf_form p11 (by decide) (hP q (sP h)).1 (hP q (sP h)).2 (hEnd q (sL h))
    rintro ⟨k,hk⟩
    have d := (mem_filter.mp (sU h)).2
    rw [hk] at d
    exact (by decide : ¬11∣2) (p11.dvd_of_dvd_pow d)
  let k : ℕ→ℕ := fun q => if h:q∈S then (hshape q h).choose else 0
  let j : ℕ→ℕ := fun q => if h:q∈S then ((hshape q h).choose_spec).choose else 0
  have sh (q : ℕ) (hq : q∈S) : 1≤k q ∧ 1≤j q ∧ q+1=2^(k q)*11^(j q) := by
    simpa [k, j, hq] using ((hshape q hq).choose_spec).choose_spec
  have h3 (q : ℕ) (hq : q∈S) : q%3=1 := by
    have hqP := sP hq
    have n3 : q≠3 := by
      rintro rfl
      exact (by decide : ¬11∣3+1) ((mem_filter.mp (sU hq)).2)
    have n5 : q≠5 := by
      rintro rfl
      exact (by decide : ¬11∣5+1) ((mem_filter.mp (sU hq)).2)
    by_contra h
    rcases (show q%3=0 ∨ q%3=2 by omega) with hz|ht
    · exact n3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP q hqP).1).mp
        (Nat.dvd_of_mod_eq_zero hz)).symm
    · exact n5 (three q hqP (Nat.dvd_of_mod_eq_zero (by omega)))
  have h5 (q : ℕ) (hq : q∈S) : q%5≠4 :=
    fun h => five q (sP hq) (Nat.dvd_of_mod_eq_zero (by omega))
  have purecap := pure11_product_bound S β k j sh
    (fun q h => (hP q (sP h)).1) h3 h5 (by simp [S])
    (fun h => no241 (sP h)) (fun q h => wL q (sL h))
    (fun _ => le_of_eq b967)
    (fun i l hi hl T ht hform =>
      hbox i l hi hl T β (fun q h => wL q (sL (ht h))) hform)
  have ucap : (∏ p∈U,β p) ≤ ((1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)))*
      (((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)))*(((5323:ℚ)+1)/((5323:ℚ)-1))*(((117127:ℚ)+1)/((117127:ℚ)-1))*(45000/44999)) :=
    (product_peel_one U β 43 ((1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)))
      (fun q h => pos q (uL h)) (by norm_num) (le_of_eq b43)).trans
      (mul_le_mul_of_nonneg_left purecap (by norm_num))
  have split : (∏ p∈L,β p) = (∏ p∈U,β p)*(∏ p∈M,β p) :=
    (prod_filter_mul_prod_filter_not L (fun p => 11∣p+1) β).symm
  rw [split] at global
  have ratio : (((1+11^e : ℕ):ℚ)/((11^e : ℕ):ℚ)) = (fun p : ℕ => 1+1/(p:ℚ)) (11^e) := by
    try dsimp only
    push_cast
    field_simp
    <;> ring
  rw [ratio] at global
  have hb : (1+1/(2:ℚ)^a)≤(fun p : ℕ => 1+1/(p:ℚ)) (2^14) := by
    simpa using ratI_pow_le (p:=2) (by decide) ha
  have hc := ratI_pow_le (p:=11) (by decide) he
  have hp := mul_le_mul ucap mcap
    (prod_nonneg fun q h => pos q (mL h)) (by norm_num)
  have hf := mul_le_mul hb hc (by try dsimp only; positivity) (by norm_num)
  have final := mul_le_mul hf hp
    (mul_nonneg (prod_nonneg fun q h => pos q (uL h)) (prod_nonneg fun q h => pos q (mL h)))
    (by norm_num)
  have endlt : (fun p : ℕ => 1+1/(p:ℚ)) (2^14)*(fun p : ℕ => 1+1/(p:ℚ)) (11^4)*
      (((1+1/(43:ℚ))*(((5503:ℚ)+1)/((5503:ℚ)-1)))*(((1+1/(967:ℚ))*(1+1/(1933:ℚ))*(((15463:ℚ)+1)/((15463:ℚ)-1)))*(((5323:ℚ)+1)/((5323:ℚ)-1))*(((117127:ℚ)+1)/((117127:ℚ)-1))*(45000/44999)) *
        ((8/5)*((1+1/(7:ℚ))*((1+1/(223:ℚ))*(((1783:ℚ)+1)/((1783:ℚ)-1))))*((1+1/(31:ℚ))*(1+1/(61:ℚ))*((1+1/(487:ℚ))*(((15583:ℚ)+1)/((15583:ℚ)-1))))*
        ((1+1/(127:ℚ))*(((15000:ℚ)+1)/((15000:ℚ)-1)))*(((8191:ℚ)+1)/((8191:ℚ)-1))*(fun s : ℕ => (2:ℚ)^s/(2^s-3)) 17)) < 2 := by
    norm_num
  exact (not_lt_of_ge (global.trans final)) endlt

end E1052Force241

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (zleaf_box_bound)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem physical_forced_241 {n : ℕ}
    (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (binary : padicValNat 2 n % 4 = 2)
    (five : 5 ∣ n) (noThirteen : ¬ 13 ∣ n)
    (large : 14 ≤ padicValNat 2 n) (exponent : 4 ≤ n.factorization 11) :
    241 ∣ n := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨divz, simple⟩ := simple_of_unique_repeated unitary.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨hz, divz, unitary.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one unitary zpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at primes
  have dvd_of_mem {q : ℕ} (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have inFive : 5 ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, unitary.2.ne'⟩⟩, by decide⟩
  obtain ⟨_, _, exclusive, seed, _, _, _, _⟩ :=
    facts primes (prime_dvd_prime_pow hz) balance
  have three (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    exclusive 3 Nat.prime_three (by decide) (by decide) p hp 5 inFive hd (by decide)
  have noFive := seed 5 Nat.prime_five (by decide) (by decide)
    (five_dvd_two_pow_add_one binary)
  have no13 : 13 ∉ P := fun h => noThirteen (dvd_of_mem h)
  apply dvd_of_mem
  apply E1052Force241.forced_241 primes balance three noFive no13 large exponent
  intro k0 j0 hk hj S β hβ hform
  exact zleaf_box_bound hz (by decide) hk hj S β hβ hform

end No13ElevenCompletion

namespace No13ElevenCompletion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

/- The exponent sieve applies to the original unitary-perfect setting. -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem physical_exponent_dichotomy_512 {n : ℕ}
    (unitary : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11)
    (even : Even (n.factorization 11)) (five : 5 ∣ n) :
    n.factorization 11 % 4 = 2 ∨ 512 ∣ n.factorization 11 := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨divz, simple⟩ := simple_of_unique_repeated unitary.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨hz, divz, unitary.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one unitary zpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({11} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at primes
  have inFive : 5 ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, unitary.2.ne'⟩⟩, by decide⟩
  have exclusive := (facts primes (prime_dvd_prime_pow hz) balance).2.2.1
  have three (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    exclusive 3 Nat.prime_three (by decide) (by decide) p hp 5 inFive hd (by decide)
  exact exponent_dichotomy_512 primes balance three even

end No13ElevenCompletion

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H1_R1

/- The remaining exponent class with exactly one factor of 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1+11^n.factorization 11 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    n.factorization 11 % 4 = 2 → 31 ∣ n → 43 ∣ n → 61 ∣ n →
    127 ∣ n → padicValNat 2 n ≤ A

/- The remaining high-power class, after seven explicit obstructions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1+11^n.factorization 11 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    512 ∣ n.factorization 11 → 31 ∣ n → 43 ∣ n → 61 ∣ n →
    127 ∣ n → 241 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 13 (max A B), ?_⟩
  intro n unitary unique a20 a28 a4 no3 d3 d5 d7 no13 even d31 d43 d61 d127
  rcases No13ElevenCompletion.physical_exponent_dichotomy_512 unitary unique even d5
    with low | high
  · exact (hA n unitary unique a20 a28 a4 no3 d3 d5 d7 no13 low d31 d43 d61 d127).trans
      ((Nat.le_max_left A B).trans (Nat.le_max_right 13 (max A B)))
  · by_cases large : 14 ≤ padicValNat 2 n
    · have hz : Nat.Prime 11 := by norm_num
      have e2 : 2 ≤ n.factorization 11 :=
        (hz.pow_dvd_iff_le_factorization unitary.2.ne').mp ((unique 11).mpr rfl).2.2
      have positive : 0 < n.factorization 11 :=
        lt_of_lt_of_le (by decide : 0 < 2) e2
      have e512 : 512 ≤ n.factorization 11 := Nat.le_of_dvd positive high
      have e4 : 4 ≤ n.factorization 11 := (by decide : 4 ≤ 512).trans e512
      have extra := No13ElevenCompletion.physical_forced_241 unitary unique a4 d5 no13
        large e4
      exact (hB n unitary unique a20 a28 a4 no3 d3 d5 d7 no13 high d31 d43 d61 d127 extra).trans
        ((Nat.le_max_right A B).trans (Nat.le_max_right 13 (max A B)))
    · exact (Nat.le_of_lt_succ (lt_of_not_ge large)).trans (Nat.le_max_left 13 (max A B))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H1_R1
