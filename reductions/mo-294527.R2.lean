import OMAStatements.S_mo_294527
import Mathlib

/-!
# First visits and least prime factors of consecutive Mersenne concatenations

Credit: @i-kacba. Source: Peter's MathOverflow question 294527 and the statement
by @thematthewdunlop-cpu, who recorded the two residue-six classes on the
problem desk. @Venkat-RJ supplied small-prime filters
in PR #112570. The use of irrational logarithms to prescribe digits of powers
is classical (Diaconis, Ann. Probab. 5, 1977, doi:10.1214/aop/1176995891).

We realize any prescribed congruence classes for the exponent and the true
decimal length. Thus every finite list of prime divisors, and the exact least
factor at an independent grid point, recur in arbitrarily late composite
terms. Two off-diagonal Lucas certificates exhibit large recurring least
factors in both residue-six classes. The unknown condition is a lower bound
on the first exponent visiting a modular rectangle for a prime above ten to
the twenty-eighth power. The proper-cofactor gap gives its converse.
-/


namespace OMA.R_mo_294527_R2

namespace MersenneLengthRotation

theorem irrational_logb_ten_two : Irrational (Real.logb 10 2) := by
  rintro ⟨q, hq⟩
  have hα : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hq
  have hnumR : 0 < (q.num : ℝ) :=
    (div_pos_iff_of_pos_right hden).mp (by rw [hq]; exact hα)
  have hnum : 0 < q.num := by exact_mod_cast hnumR
  have hnumCast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hnumNat : q.num.toNat ≠ 0 := by omega
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [Real.logb] at hq
  have hcross := (div_eq_div_iff hden.ne' hlog.ne').mp hq
  have hpR : (10 : ℝ) ^ q.num.toNat = (2 : ℝ) ^ q.den := by
    apply Real.log_injOn_pos (by change 0 < (10 : ℝ) ^ q.num.toNat; positivity)
      (by change 0 < (2 : ℝ) ^ q.den; positivity)
    rw [Real.log_pow, Real.log_pow, hnumCast]
    linarith only [hcross]
  have hp : (10 : ℕ) ^ q.num.toNat = 2 ^ q.den := by exact_mod_cast hpR
  have hd : 5 ∣ (10 : ℕ) ^ q.num.toNat :=
    (by decide : 5 ∣ (10 : ℕ)).trans (dvd_pow_self 10 hnumNat)
  rw [hp] at hd
  exact (by decide : ¬5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

private theorem exists_nat_mul_add_int_in_interval {δ a b : ℝ}
    (hδ : 0 < δ) (hgap : δ < b - a) :
    ∃ j : ℕ, ∃ z : ℤ, a < (j : ℝ) * δ + z ∧ (j : ℝ) * δ + z < b := by
  let z := ⌊a⌋
  let x := (a - z) / δ
  let j := ⌊x⌋₊ + 1
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (Int.floor_le _)) hδ.le
  have hj : x < (j : ℝ) := by simpa [j] using Nat.lt_floor_add_one x
  have hj' : (j : ℝ) - 1 ≤ x := by
    dsimp only [j]
    push_cast
    linarith only [Nat.floor_le hx]
  have hlo := (div_lt_iff₀ hδ).mp hj
  have hhi := (le_div_iff₀ hδ).mp hj'
  refine ⟨j, z, by linarith only [hlo], ?_⟩
  linarith only [hhi, hgap]

/-- Nonnegative multiples of an irrational real, translated by integers, hit every open interval. -/
theorem exists_nat_rotate_in_interval {β a b : ℝ} (hβ : Irrational β) (hab : a < b) :
    ∃ k : ℕ, ∃ z : ℤ, a < (k : ℝ) * β + z ∧ (k : ℝ) * β + z < b := by
  have hd : Dense (AddSubgroup.closure ({β, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hβ)
  obtain ⟨δ, ⟨hδ, hgap⟩, hmem⟩ := hd.inter_open_nonempty (Set.Ioo 0 (b - a))
    isOpen_Ioo (Set.nonempty_Ioo.mpr (sub_pos.mpr hab))
  obtain ⟨q, s, hqs⟩ := AddSubgroup.mem_closure_pair.mp hmem
  have hqs' : (q : ℝ) * β + (s : ℝ) = δ := by
    simpa [zsmul_eq_mul] using hqs
  -- Reflect the target interval if the small step uses a negative coefficient of β.
  by_cases hq : 0 ≤ q
  · obtain ⟨j, z, hlo, hhi⟩ := exists_nat_mul_add_int_in_interval hδ hgap
    have hcast : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq
    have heq : ((j * q.toNat : ℕ) : ℝ) * β + (((j : ℤ) * s + z : ℤ) : ℝ) =
        (j : ℝ) * δ + z := by
      push_cast
      rw [hcast, ← hqs']
      ring
    exact ⟨j * q.toNat, (j : ℤ) * s + z, heq ▸ hlo, heq ▸ hhi⟩
  · obtain ⟨j, z, hlo, hhi⟩ := exists_nat_mul_add_int_in_interval (a := -b) (b := -a)
      hδ (by linarith only [hgap])
    have hcast : ((-q).toNat : ℝ) = -(q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -q by omega)
    have heq : ((j * (-q).toNat : ℕ) : ℝ) * β + ((-((j : ℤ) * s + z) : ℤ) : ℝ) =
        -((j : ℝ) * δ + z) := by
      push_cast
      rw [hcast, ← hqs']
      ring
    refine ⟨j * (-q).toNat, -((j : ℤ) * s + z), ?_, ?_⟩
    · rw [heq]; linarith only [hhi]
    · rw [heq]; linarith only [hlo]

private theorem log_mersenne_eq_of_between {t q : ℕ}
    (hlo : (q : ℝ) < (t : ℝ) * Real.logb 10 2)
    (hhi : (t : ℝ) * Real.logb 10 2 < (q : ℝ) + 1) :
    Nat.log 10 (2 ^ t - 1) = q := by
  have hbase : (1 : ℝ) < 10 := by norm_num
  have hpow : 0 < (2 : ℝ) ^ t := by positivity
  have hloR : (10 : ℝ) ^ q < (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast]
    apply (Real.lt_logb_iff_rpow_lt hbase hpow).mp
    rwa [Real.logb_pow]
  have hhiR : (2 : ℝ) ^ t < (10 : ℝ) ^ (q + 1) := by
    rw [← Real.rpow_natCast (10 : ℝ) (q + 1)]
    apply (Real.logb_lt_iff_lt_rpow hbase hpow).mp
    rw [Real.logb_pow, Nat.cast_add, Nat.cast_one]
    exact hhi
  have hloN : 10 ^ q < (2 : ℕ) ^ t := by exact_mod_cast hloR
  have hhiN : 2 ^ t < (10 : ℕ) ^ (q + 1) := by exact_mod_cast hhiR
  -- The strict lower inequality of natural numbers survives subtracting one.
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) ((Nat.sub_le _ _).trans_lt hhiN)

/-- The exponent and the true decimal length can be prescribed independently modulo positive
integers, above any given exponent threshold. -/
theorem exists_mersenne_length_modEq (m D r s N : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ t : ℕ, N < t ∧ t ≡ r [MOD m] ∧ (Nat.log 10 (2 ^ t - 1) + 1) ≡ s [MOD D] := by
  let α := Real.logb 10 2
  let t₀ := r + m * (N + 1)
  let y : ℝ := (t₀ : ℝ) * α / D
  let β : ℝ := (m : ℝ) * α / D
  let a : ℤ := (s : ℤ) + D - 1
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hβ : Irrational β :=
    irrational_div_natCast_iff.mpr ⟨hD.ne',
      irrational_natCast_mul_iff.mpr ⟨hm.ne', irrational_logb_ten_two⟩⟩
  have hab : ((a : ℝ) + 1 / 4) / D - y < ((a : ℝ) + 3 / 4) / D - y := by
    apply sub_lt_sub_right ((div_lt_div_iff_of_pos_right hD').mpr (by linarith))
  obtain ⟨k, ell, hlo, hhi⟩ := exists_nat_rotate_in_interval hβ hab
  let t := t₀ + m * k
  let q : ℤ := a - (D : ℤ) * ell
  have ht : (t : ℝ) * α = (D : ℝ) * (y + (k : ℝ) * β) := by
    dsimp only [t, y, β]
    push_cast
    field_simp
  have hq : (q : ℝ) = (a : ℝ) - (D : ℝ) * (ell : ℝ) := by
    simp [q]
  have hl := (div_lt_iff₀ hD').mp (show ((a : ℝ) + 1 / 4) / D <
    y + (k : ℝ) * β + ell by linarith only [hlo])
  have hu := (lt_div_iff₀ hD').mp (show y + (k : ℝ) * β + ell <
    ((a : ℝ) + 3 / 4) / D by linarith only [hhi])
  have hlow : (q : ℝ) < (t : ℝ) * α := by nlinarith only [ht, hq, hl]
  have hupp : (t : ℝ) * α < (q : ℝ) + 1 := by nlinarith only [ht, hq, hu]
  have hα : 0 < α := Real.logb_pos (by norm_num) (by norm_num)
  have hqt : 0 ≤ q := by
    have hqreal : (-1 : ℝ) < (q : ℝ) :=
      by linarith only [hupp, mul_nonneg (Nat.cast_nonneg t) hα.le]
    have hqi : (-1 : ℤ) < q := by exact_mod_cast hqreal
    omega
  have hcast : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hqt
  have hlength : Nat.log 10 (2 ^ t - 1) = q.toNat := by
    apply log_mersenne_eq_of_between <;> rw [hcast]
    · exact hlow
    · exact hupp
  refine ⟨t, ?_, ?_, ?_⟩
  · have hmul : N + 1 ≤ m * (N + 1) := by simpa using Nat.mul_le_mul_right (N + 1) hm
    dsimp [t, t₀]
    omega
  · change (r + m * (N + 1) + m * k) % m = r % m
    simp [Nat.add_mod]
  · rw [hlength, Nat.modEq_iff_dvd, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hqt]
    refine ⟨ell - 1, ?_⟩
    dsimp [q, a]
    ring

end MersenneLengthRotation

namespace MersenneResidueTransfer

private theorem cast_concat (q t d : ℕ) :
    (((2^(t+1)-1)*10^d+(2^t-1) : ℕ) : ZMod q) =
      ((2 : ZMod q) ^ (t + 1) - 1) * 10 ^ d + (2 ^ t - 1) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_ofNat, Nat.cast_one]

private theorem pow_eq_of_modEq {R : Type*} [Monoid R] {x : R} {L i j : ℕ}
    (hx : x ^ L = 1) (h : i ≡ j [MOD L]) : x ^ i = x ^ j := by
  rw [pow_eq_pow_mod i hx, pow_eq_pow_mod j hx, show i % L = j % L from h]

/-- The prime-by-prime periodicity, including the two prime factors of ten. -/
theorem concat_modEq_of_prime_periods {a b t d q : ℕ}
    (hq : q.Prime) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hd : 0 < d)
    (hM : t ≡ a [MOD q - 1]) (hD : d ≡ b [MOD q - 1]) :
    ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) ≡ ((2^(a+1)-1)*10^b+(2^a-1) : ℕ) [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [cast_concat, cast_concat]
  by_cases hq2 : q = 2
  · subst q
    have h₂ : (2 : ZMod 2) = 0 := by decide
    have h₁₀ : (10 : ZMod 2) = 0 := by decide
    simp [h₂, h₁₀, zero_pow ha.ne', zero_pow ht.ne', zero_pow hb.ne', zero_pow hd.ne']
  · let _ : Fact q.Prime := ⟨hq⟩
    have h₂ : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
      exact hq2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hq.ne_one)
    have hpow := pow_eq_of_modEq (ZMod.pow_card_sub_one_eq_one h₂) hM
    by_cases hq5 : q = 5
    · subst q
      have h₁₀ : (10 : ZMod 5) = 0 :=
        (ZMod.natCast_eq_zero_iff 10 5).mpr (by decide)
      simp [h₁₀, zero_pow hb.ne', zero_pow hd.ne', hpow]
    · have h₅ : (5 : ZMod q) ≠ 0 := by
        intro hz
        have hdiv : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hz
        exact hq5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdiv).resolve_left hq.ne_one)
      have h₁₀ : (10 : ZMod q) ≠ 0 := by
        rw [show (10 : ZMod q) = 2 * 5 by norm_num]
        exact mul_ne_zero h₂ h₅
      have hpow₁₀ := pow_eq_of_modEq (ZMod.pow_card_sub_one_eq_one h₁₀) hD
      simp only [pow_succ _ t, pow_succ _ a, hpow, hpow₁₀]

private theorem prime_of_factorization (p g : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun (q, e) => q ^ e)).prod = p - 1)
    (hg : (g : ZMod p) ^ (p - 1) = 1)
    (hfac : ∀ q ∈ factors.map Prod.fst, q.Prime ∧ (g : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (g : ZMod p) hg ?_
  intro q hq hqd he
  rw [← hprod] at hqd
  obtain ⟨k, hk, hqk⟩ := (hq.prime.dvd_prod_iff).mp hqd
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hk
  have hqr : q ∣ r := hq.prime.dvd_of_dvd_pow hqk
  obtain ⟨hrPrime, htest⟩ := hfac r (List.mem_map.mpr ⟨(r, e), hr, rfl⟩)
  obtain rfl := ((Nat.dvd_prime hrPrime).mp hqr).resolve_left hq.ne_one
  exact htest he

/-- A seed in the branch `a % 3 = 1, b % 6 = 4`. -/
theorem seed_right : (((2^(1+1)-1)*10^28+(2^1-1) : ℕ)).Prime ∧ ((2^(1+1)-1)*10^28+(2^1-1) : ℕ) % 7 = 6 := by
  constructor
  · change Nat.Prime 30000000000000000000000000001
    refine prime_of_factorization _ 17 [(2, 28), (3, 1), (5, 28)] ?_ ?_ ?_
    · norm_num [List.map_cons, List.prod_cons]
    · reduce_mod_char
    · intro q hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · norm_num

private theorem prime_97687 : Nat.Prime 97687 := by
  refine prime_of_factorization _ 5
    [(2, 1), (3, 6), (67, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num,
        by reduce_mod_char; decide⟩

private theorem prime_586123 : Nat.Prime 586123 := by
  refine prime_of_factorization _ 2
    [(2, 1), (3, 1), (97687, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by first | exact prime_97687 | norm_num,
        by reduce_mod_char; decide⟩

private theorem prime_4346933 : Nat.Prime 4346933 := by
  refine prime_of_factorization _ 2
    [(2, 2), (239, 1), (4547, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num,
        by reduce_mod_char; decide⟩

private theorem prime_12535360060934281 : Nat.Prime 12535360060934281 := by
  refine prime_of_factorization _ 19
    [(2, 3), (3, 1), (5, 1), (41, 1), (586123, 1), (4346933, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact prime_586123 | exact prime_4346933 | norm_num,
        by reduce_mod_char; decide⟩

private theorem prime_7035806047978878842644253137 : Nat.Prime 7035806047978878842644253137 := by
  refine prime_of_factorization _ 5
    [(2, 4), (3, 2), (103, 1), (5413, 1), (6991, 1), (12535360060934281, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact prime_12535360060934281 | norm_num,
        by reduce_mod_char; decide⟩

private theorem prime_127000000000000000000000000000000063 : Nat.Prime 127000000000000000000000000000000063 := by
  refine prime_of_factorization _ 17
    [(2, 1), (3, 5), (13, 1), (2857, 1), (7035806047978878842644253137, 1)] ?_ ?_ ?_
  · norm_num [List.map_cons, List.prod_cons]
  · reduce_mod_char
  · intro q hq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact prime_7035806047978878842644253137 | norm_num,
        by reduce_mod_char; decide⟩

/-- A seed in the branch `a % 3 = 0, b % 6 = 3`. -/
theorem seed_left : (((2^(6+1)-1)*10^33+(2^6-1) : ℕ)).Prime ∧ ((2^(6+1)-1)*10^33+(2^6-1) : ℕ) % 7 = 6 := by
  exact ⟨prime_127000000000000000000000000000000063, by norm_num⟩

end MersenneResidueTransfer

namespace MersenneReplay

open MersenneResidueTransfer

private theorem index_lt_grid (t d : ℕ) (hd : 0 < d) : t < ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) := by
  have hpow := t.lt_two_pow_self
  have hten : 2 ≤ 10^d := by
    calc
      2 ≤ 10^1 := by decide
      _ ≤ 10^d := Nat.pow_le_pow_right (by decide) hd
  have hleft : t + 1 ≤ 2^(t+1)-1 := by rw [pow_succ]; omega
  calc
    t < t + 1 := Nat.lt_succ_self _
    _ ≤ (2^(t+1)-1)*10^d := hleft.trans (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ _ := Nat.le_add_right _ _

/-- Every least prime factor on the unrestricted positive exponent/shift grid
occurs at arbitrarily large genuine exponents, with the same residue modulo seven.
The constructed concatenations are composite even when the seed itself is prime. -/
theorem recur_minFac (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (N B : ℕ) :
    ∃ t > N, let d := Nat.log 10 (2^t-1) + 1
             t ≡ a [MOD 3] ∧ d ≡ b [MOD 6] ∧
             ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) ≡ ((2^(a+1)-1)*10^b+(2^a-1) : ℕ) [MOD 7] ∧
             (((2^(t+1)-1)*10^d+(2^t-1) : ℕ)).minFac = (((2^(a+1)-1)*10^b+(2^a-1) : ℕ)).minFac ∧ ¬ (((2^(t+1)-1)*10^d+(2^t-1) : ℕ)).Prime ∧
             ∀ q ≤ B, q.Prime → (q ∣ ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) ↔ q ∣ ((2^(a+1)-1)*10^b+(2^a-1) : ℕ)) := by
  let C := ((2^(a+1)-1)*10^b+(2^a-1) : ℕ)
  have hC : 1 < C := lt_of_le_of_lt ha (index_lt_grid a b hb)
  let L := 6 * (max B C).factorial
  have hL : 0 < L := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨t, ht, htL, hdL⟩ :=
    MersenneLengthRotation.exists_mersenne_length_modEq L L a b (max N C) hL hL
  let d := Nat.log 10 (2^t-1) + 1
  have htC : C < t := (le_max_right N C).trans_lt ht
  have ht0 : 0 < t := by omega
  have hd0 : 0 < d := Nat.succ_pos _
  have hz : C < ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) := htC.trans (index_lt_grid t d hd0)
  have h6 : 6 ∣ L := dvd_mul_right _ _
  have h7 := concat_modEq_of_prime_periods (q := 7) (by decide) ha hb ht0 hd0
    (htL.of_dvd h6) (hdL.of_dvd h6)
  have transfer (q : ℕ) (hq : q.Prime) (hle : q ≤ max B C) :
      q ∣ ((2^(t+1)-1)*10^d+(2^t-1) : ℕ) ↔ q ∣ C := by
    have hper : q-1 ∣ L :=
      (Nat.dvd_factorial (by have := hq.two_le; omega) (by omega)).trans (dvd_mul_left _ _)
    have he := concat_modEq_of_prime_periods hq ha hb ht0 hd0
      (htL.of_dvd hper) (hdL.of_dvd hper)
    constructor
    · exact fun h => Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    · exact fun h => Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have hq := Nat.minFac_prime (n := C) (by omega)
  have hqC := Nat.minFac_le (n := C) (by omega)
  have hup := Nat.minFac_le_of_dvd hq.two_le ((transfer _ hq (hqC.trans (le_max_right B C))).2 (Nat.minFac_dvd C))
  have hr := Nat.minFac_prime (n := ((2^(t+1)-1)*10^d+(2^t-1) : ℕ)) (by omega)
  have hlo := Nat.minFac_le_of_dvd hr.two_le ((transfer _ hr (hup.trans (hqC.trans (le_max_right B C)))).1 (Nat.minFac_dvd _))
  have heq := le_antisymm hup hlo
  refine ⟨t, (le_max_left N C).trans_lt ht, htL.of_dvd ((by decide : 3 ∣ 6).trans h6),
    hdL.of_dvd h6, h7, heq, ?_, fun q h hbq => transfer q hbq (h.trans (le_max_left B C))⟩
  intro hprime
  change (((2^(t+1)-1)*10^d+(2^t-1) : ℕ)).Prime at hprime
  exact (hup.trans_lt (hqC.trans_lt hz)).ne hprime.minFac_eq

end MersenneReplay

namespace MersenneTrueFactors

open MersenneResidueTransfer OMA.S_mo_294527

private theorem grid_at (t : ℕ) :
    concatenation (t+1) = ((2^(t+1)-1)*10^(Nat.log 10 (2^t-1)+1)+(2^t-1) : ℕ) := by
  simp only [concatenation, Nat.add_sub_cancel]

/-- A prime from the independent exponent and shift grid recurs as the exact
least prime factor of arbitrarily late composite terms of the true sequence. -/
theorem actual_seed (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hprime : (((2^(a+1)-1)*10^b+(2^a-1) : ℕ)).Prime) (hres : ((2^(a+1)-1)*10^b+(2^a-1) : ℕ) % 7 = 6) (N : ℕ) :
    ∃ t > N, t ≡ a [MOD 3] ∧ Nat.log 10 (2^t-1)+1 ≡ b [MOD 6] ∧
      concatenation (t+1) % 7 = 6 ∧
      (concatenation (t+1)).minFac = ((2^(a+1)-1)*10^b+(2^a-1) : ℕ) ∧ ¬ (concatenation (t+1)).Prime := by
  obtain ⟨t,ht,h3,h6,h7,hmin,hcomp,_⟩ :=
    MersenneReplay.recur_minFac a b ha hb N 0
  refine ⟨t,ht,h3,h6,?_⟩
  rw [grid_at]
  exact ⟨Eq.trans h7 hres, hmin.trans hprime.minFac_eq, hcomp⟩

/-- Both residue-six branches contain infinitely many composite terms whose
least prime factor is prescribed by an explicit Lucas certificate. -/
theorem large_least_factors (N : ℕ) :
    (∃ t > N, t % 3 = 0 ∧ (Nat.log 10 (2^t-1)+1) % 6 = 3 ∧
      concatenation (t+1) % 7 = 6 ∧
      (concatenation (t+1)).minFac = 127*10^33+63 ∧ ¬ (concatenation (t+1)).Prime) ∧
    (∃ t > N, t % 3 = 1 ∧ (Nat.log 10 (2^t-1)+1) % 6 = 4 ∧
      concatenation (t+1) % 7 = 6 ∧
      (concatenation (t+1)).minFac = 3*10^28+1 ∧ ¬ (concatenation (t+1)).Prime) := by
  exact ⟨actual_seed 6 33 (by decide) (by decide) seed_left.1 seed_left.2 N,
    actual_seed 1 28 (by decide) (by decide) seed_right.1 seed_right.2 N⟩

/-- A finite list covers the residue-six terms past any threshold exactly when
it covers the whole two-dimensional positive grid in that residue class. -/
theorem finite_cover_iff (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (N : ℕ) :
    (∀ t > N, concatenation (t+1) % 7 = 6 → ∃ q ∈ S, q ∣ concatenation (t+1)) ↔
    (∀ a b : ℕ, 0 < a → 0 < b → ((2^(a+1)-1)*10^b+(2^a-1) : ℕ) % 7 = 6 → ∃ q ∈ S, q ∣ ((2^(a+1)-1)*10^b+(2^a-1) : ℕ)) := by
  constructor
  · intro cover a b ha hb hres
    obtain ⟨t,ht,_,_,h7,_,_,hdiv⟩ :=
      MersenneReplay.recur_minFac a b ha hb N (S.sup id)
    obtain ⟨q,hq,hqt⟩ := cover t ht (by rw [grid_at]; exact Eq.trans h7 hres)
    exact ⟨q,hq,(hdiv q (Finset.le_sup (f := id) hq) (hS q hq)).1 (by simpa only [grid_at] using hqt)⟩
  · intro cover t ht hres
    rw [grid_at] at hres ⊢
    exact cover t _ (by omega) (Nat.succ_pos _) hres

end MersenneTrueFactors

namespace MersenneSieveEndpoint

open OMA.S_mo_294527

theorem concatenation_strictMono : StrictMono concatenation := by
  intro m n hmn
  have hleft : (2 : ℕ) ^ m - 1 < 2 ^ n - 1 := by
    have hp := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hmn
    have hm : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_two_pow
    omega
  have hright : (2 : ℕ) ^ (m - 1) - 1 ≤ 2 ^ (n - 1) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.sub_le_sub_right hmn.le 1)) 1
  have hshift : (10 : ℕ) ^ (Nat.log 10 (2 ^ (m - 1) - 1) + 1) ≤
      10 ^ (Nat.log 10 (2 ^ (n - 1) - 1) + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ))
      (Nat.add_le_add_right (Nat.log_mono_right hright) 1)
  exact add_lt_add_of_lt_of_le
    ((Nat.mul_lt_mul_of_pos_right hleft (by positivity)).trans_le
      (Nat.mul_le_mul_left _ hshift)) hright

/-- Every genuine residue-six term of value at most `10^28` is composite. -/
theorem not_prime_of_le_cutoff {n : ℕ} (_hn : 1 ≤ n) (h6 : concatenation n % 7 = 6)
    (hval : concatenation n ≤ 10^28) : ¬ (concatenation n).Prime := by
  have h47 : 10^28 < concatenation 47 := by decide
  have hindex : n < 47 := by
    by_contra! hn
    exact (h47.trans_le (concatenation_strictMono.monotone hn)).not_ge hval
  let witness : ℕ → ℕ
    | 10 => 19
    | 11 => 479
    | 14 => 11
    | 28 => 233
    | 32 => 131
    | _ => 1
  have certificates : ∀ k : Fin 47, concatenation k.val % 7 = 6 →
      2 ≤ witness k.val ∧ witness k.val < concatenation k.val ∧
        witness k.val ∣ concatenation k.val := by decide +kernel
  obtain ⟨hlo, hhi, hdvd⟩ := certificates ⟨n, hindex⟩ h6
  exact Nat.not_prime_of_dvd_of_lt hdvd hlo hhi

end MersenneSieveEndpoint

namespace MersenneEntry

open OMA.S_mo_294527

/-- The width of the decimal shift bounds the value within a factor of ten. -/
theorem value_band (t : ℕ) (ht : 0 < t) :
    2*(2^t)^2 ≤ concatenation (t+1) ∧ concatenation (t+1) < 20*(2^t)^2 := by
  let x : ℕ := 2^t
  let d := Nat.log 10 (x-1)+1
  have hx : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht
  have hd10 : x ≤ 10^d := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (x-1)
    change x - 1 < 10^d at h
    omega
  have hneq : x ≠ 10^d := by
    intro heq
    have h5 : 5 ∣ 10^d := (by decide : 5 ∣ 10).trans (dvd_pow_self 10 (Nat.succ_ne_zero _))
    rw [← heq] at h5
    have h5pow : 5 ∣ (2 : ℕ)^t := h5
    exact (by decide : ¬5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5pow)
  have hlow : x+1 ≤ 10^d := by omega
  have hupp : 10^d ≤ 10*(x-1) := by
    dsimp only [d]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
  have hC : concatenation (t+1) = (2*x-1)*10^d+(x-1) := by
    simp only [concatenation, Nat.add_sub_cancel, pow_succ' 2 t, x, d]
  rw [hC]
  let y := x - 1
  have hxy : x = y + 1 := by dsimp only [y]; omega
  have hleft : 2*x - 1 = 2*y + 1 := by omega
  change 2*x^2 ≤ (2*x-1)*10^d+y ∧ (2*x-1)*10^d+y < 20*x^2
  constructor
  · calc
      2*x^2 ≤ (2*x-1)*(x+1)+y := by
        rw [hleft, hxy]
        nlinarith only [Nat.zero_le y]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hlow) _
  · calc
      (2*x-1)*10^d+y ≤ (2*x)*(10*y)+y :=
        Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le _ _) hupp) _
      _ < 20*x^2 := by
        rw [hxy]
        nlinarith only [Nat.zero_le y]

private theorem two_not_dvd_concatenation (t : ℕ) (ht : 0 < t) :
    ¬ 2 ∣ concatenation (t+1) := by
  let x : ℕ := 2^t
  let d := Nat.log 10 (x-1)+1
  have hshift : 2 ∣ (10 : ℕ)^d :=
    (by decide : 2 ∣ (10 : ℕ)).trans (dvd_pow_self 10 (Nat.succ_ne_zero _))
  have hleft : 2 ∣ (2^(t+1)-1)*10^d := hshift.trans (dvd_mul_left _ _)
  intro hC
  have hright : 2 ∣ x-1 := (Nat.dvd_add_right hleft).mp (by
    simpa only [concatenation, Nat.add_sub_cancel, x, d] using hC)
  have hx : 2 ∣ x := dvd_pow_self 2 ht.ne'
  have hdiff : x - (x-1) = 1 := by
    have hx1 : 1 ≤ x := Nat.one_le_two_pow
    omega
  have hone := Nat.dvd_sub hx hright
  rw [hdiff] at hone
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) hone

/-- In the residue-six class a proper prime divisor also equal to six modulo
seven has odd cofactor at least fifteen. This gives the sharp distinction needed
at a rectangle's first visit using only the binary size of its exponent. -/
theorem factor_band {t p : ℕ} (ht : 0 < t) (hp : p.Prime) (hp7 : p%7=6)
    (hC7 : concatenation (t+1)%7=6) (hdiv : p ∣ concatenation (t+1)) :
    ¬ (concatenation (t+1)).Prime ↔ p < 2*(2^t)^2 := by
  have hband := value_band t ht
  constructor
  · intro hcomp
    obtain ⟨k, hk⟩ := hdiv
    have hk7 : k % 7 = 1 := by
      rw [hk, Nat.mul_mod, hp7] at hC7
      have hm := Nat.mod_lt k (by decide : 0 < 7)
      omega
    have hk1 : k ≠ 1 := by
      intro he
      rw [he, mul_one] at hk
      exact hcomp (hk.symm ▸ hp)
    have hk2 : k % 2 ≠ 0 := by
      intro h
      apply two_not_dvd_concatenation t ht
      rw [hk]
      exact (Nat.dvd_of_mod_eq_zero h).trans (dvd_mul_left k p)
    have hk15 : 15 ≤ k := by omega
    by_contra! hn
    apply hband.2.not_ge
    calc
      20*(2^t)^2 ≤ 30*(2^t)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = (2*(2^t)^2)*15 := by ring
      _ ≤ _ := by rw [hk]; exact Nat.mul_le_mul hn hk15
  · intro h hprime
    obtain he | he := (Nat.dvd_prime hprime).mp hdiv
    · exact hp.ne_one he
    · omega

end MersenneEntry

open OMA.S_mo_294527

/-- A possible prime counterexample of value p must occur at one of two
consecutive exponents determined by p alone. -/
theorem two_possible_exponents (t : ℕ) (ht : 0 < t) :
    let j := Nat.log 4 (concatenation (t+1)/2)
    j = t ∨ j = t+1 := by
  have hb := MersenneEntry.value_band t ht
  have he : (2^t : ℕ)^2 = 4^t := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  rw [he] at hb
  have hlo : 4^t ≤ concatenation (t+1)/2 := by omega
  have hhi : concatenation (t+1)/2 < 4^(t+2) := by
    rw [pow_add]
    have hpow : 0 < (4:ℕ)^t := by positivity
    norm_num
    omega
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 4) hlo
  have hh := Nat.log_lt_of_lt_pow' (by omega : t+2 ≠ 0) hhi
  dsimp only
  omega

/-- Finite initial range, verified by the five proper-divisor certificates below. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → concatenation n % 7 = 6 → concatenation n ≤ 10^28 →
    ¬ (concatenation n).Prime

/-- The first positive exponent in a congruence rectangle meeting both modular
tests must be large relative to the prime. The shift b is independent of a. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 7 = 6 → 10^28 < p → ∀ a b : ℕ, 0 < a → 0 < b →
    let A := (2^(a+1)-1)*10^b+(2^a-1)
    A % 7 = 6 → p ∣ A →
    let L := 6*(p-1)
    let first := sInf {t : ℕ | 0 < t ∧ t ≡ a [MOD L] ∧
                      Nat.log 10 (2^t-1)+1 ≡ b [MOD L]}
    p < 2*(2^first)^2

theorem small_values : H1 := fun _ hn h6 hsmall =>
  MersenneSieveEndpoint.not_prime_of_le_cutoff hn h6 hsmall

/-- The converse shows the first-entry bound is necessary for compositeness. -/
theorem first_entry_bound_of_compositeness
    (hc : ∀ n : ℕ, 1 ≤ n → concatenation n % 7 = 6 → ¬ (concatenation n).Prime) : H2 := by
  intro p hp hp7 _ a b ha hb
  dsimp only
  intro hA hdiv
  let L := 6*(p-1)
  let S := {t : ℕ | 0 < t ∧ t ≡ a [MOD L] ∧ Nat.log 10 (2^t-1)+1 ≡ b [MOD L]}
  have hL : 0 < L := Nat.mul_pos (by decide) (by have := hp.two_le; omega)
  obtain ⟨t,ht,hta,hdb⟩ :=
    MersenneLengthRotation.exists_mersenne_length_modEq L L a b 0 hL hL
  have hfirst : sInf S ∈ S := Nat.sInf_mem ⟨t,ht,hta,hdb⟩
  obtain ⟨hk,hka,hkb⟩ := hfirst
  let k := sInf S
  let d := Nat.log 10 (2^k-1)+1
  have hd : 0 < d := Nat.succ_pos _
  have h7 := MersenneResidueTransfer.concat_modEq_of_prime_periods (q := 7)
    (by decide) ha hb hk hd (hka.of_dvd (dvd_mul_right 6 _)) (hkb.of_dvd (dvd_mul_right 6 _))
  have he := MersenneResidueTransfer.concat_modEq_of_prime_periods hp ha hb hk hd
    (hka.of_dvd (dvd_mul_left (p-1) _)) (hkb.of_dvd (dvd_mul_left (p-1) _))
  have hgrid : concatenation (k+1) = ((2^(k+1)-1)*10^d+(2^k-1) : ℕ) := by
    simp only [concatenation, Nat.add_sub_cancel, d]
  have hk7 : concatenation (k+1)%7=6 := by
    rw [hgrid]
    exact Eq.trans h7 hA
  have hkdiv : p ∣ concatenation (k+1) := by
    rw [hgrid]
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  exact (MersenneEntry.factor_band hk hp hp7 hk7 hkdiv).1 (hc (k+1) (by omega) hk7)

theorem main : H1 → H2 → type_of% @OMA.S_mo_294527.main := by
  intro hsmall hfirst n hn h6 prime
  by_cases hlim : concatenation n ≤ 10^28
  · exact (hsmall n hn h6 hlim) prime
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have ht : 0 < t := by
    by_contra! ht
    have he : t=0 := by omega
    subst t
    exact (by decide : concatenation 1 % 7 ≠ 6) h6
  let d := Nat.log 10 (2^t-1)+1
  let p := concatenation (t+1)
  let L := 6*(p-1)
  have grid : (2^(t+1)-1)*10^d+(2^t-1) = p := by
    simp only [p, concatenation, Nat.add_sub_cancel, d]
  have hb := hfirst p prime h6 (Nat.lt_of_not_ge hlim) t d ht (Nat.succ_pos _)
    (grid ▸ h6) (grid ▸ dvd_refl p)
  let S := {k : ℕ | 0 < k ∧ k ≡ t [MOD L] ∧ Nat.log 10 (2^k-1)+1 ≡ d [MOD L]}
  have hseen : sInf S ≤ t := Nat.sInf_le (show t ∈ S from ⟨ht, rfl, rfl⟩)
  change p < 2*(2^(sInf S))^2 at hb
  have hle := Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) hseen) 2)
  exact (not_lt_of_ge (MersenneEntry.value_band t ht).1) (hb.trans_le hle)


end OMA.R_mo_294527_R2
