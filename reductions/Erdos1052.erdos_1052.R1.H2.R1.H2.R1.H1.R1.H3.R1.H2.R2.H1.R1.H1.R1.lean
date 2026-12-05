import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-!
# Repeated binary primes in the low range

The quadratic-residue criterion for 2 strengthens the witness congruence to
64 dividing r - 1. In the low range, modular order certificates leave only
4673, 5441, and 5953, imposing respective factors 73, 17, and 31 on the binary
exponent. The case 2753 is excluded by a third forced repeated prime and the
admissibility budget.

The mod-64 observation appears in @thematthewdunlop-cpu's parent-step note
#246904. The factor 1755145793 of 2^688 + 1 appears in the factor table at
https://furano.uijin.com/math/pdf/20250718.pdf and is verified below.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H1
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup adm_ge_2100)

private theorem root_power {p a : ℕ} (root : p ∣ 2^a+1) :
    (2 : ZMod p)^a = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr root
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

private theorem two_nonzero {p : ℕ} (large : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro zero
  have divides : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) divides)

private theorem neg_one_different {p : ℕ} (large : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro equal
  apply two_nonzero large
  linear_combination -equal

theorem mod64_of_base2 {p a : ℕ} (prime : p.Prime) (phase : a % 32 = 16)
    (root : p ∣ 2^a+1) (multiple : 32 ∣ p-1) : 64 ∣ p-1 := by
  have large : 2 < p := by
    have := prime.two_le
    omega
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl (by omega))
  have xNonzero : x ≠ 0 := fun zero => two_nonzero large (by simpa [zero] using hx)
  have twiceHalf : 2 * ((p-1)/2) = p-1 := by omega
  have halfPower : (2 : ZMod p)^((p-1)/2) = 1 := by
    rw [hx, ← sq, ← pow_mul, twiceHalf, ZMod.pow_card_sub_one_eq_one xNonzero]
  have aSplit : a = 16 * (a/16) := by omega
  have halfSplit : (p-1)/2 = 16 * ((p-1)/32) := by omega
  by_contra missing
  have oddK : Odd ((p-1)/32) := ⟨(p-1)/64, by omega⟩
  have product : a * ((p-1)/32) = ((p-1)/2) * (a/16) := by
    calc
      _ = (16 * (a/16)) * ((p-1)/32) := congrArg (· * ((p-1)/32)) aSplit
      _ = (16 * ((p-1)/32)) * (a/16) := by ac_rfl
      _ = _ := congrArg (· * (a/16)) halfSplit.symm
  have left : (2 : ZMod p)^(a * ((p-1)/32)) = -1 := by
    rw [pow_mul, root_power root, oddK.neg_one_pow]
  have right : (2 : ZMod p)^(((p-1)/2)*(a/16)) = 1 := by rw [pow_mul, halfPower, one_pow]
  exact neg_one_different large (left.symm.trans (product ▸ right))

private theorem excludes_root_of_odd_power {p a t : ℕ} (large : 2 < p) (phase : a % 32 = 16)
    (oddT : Odd t) (fixed : (2 : ZMod p)^(16*t) = 1) : ¬ p ∣ 2^a+1 := by
  intro root
  have split : a = 16 * (a/16) := by omega
  have product : a * t = (16*t) * (a/16) := by
    calc
      _ = (16 * (a/16)) * t := congrArg (· * t) split
      _ = (16*t) * (a/16) := by ac_rfl
  have left : (2 : ZMod p)^(a*t) = -1 := by
    rw [pow_mul, root_power root, oddT.neg_one_pow]
  have right : (2 : ZMod p)^((16*t)*(a/16)) = 1 := by rw [pow_mul, fixed, one_pow]
  exact neg_one_different large (left.symm.trans (product ▸ right))

private theorem half_power_eq_one {p a : ℕ} (phase : a % 32 = 16) (root : p ∣ 2^a+1) :
    ((2 : ZMod p)^32)^(a/16) = 1 := by
  have split : 32 * (a/16) = a * 2 := by omega
  rw [← pow_mul, split, pow_mul, root_power root]
  norm_num

private theorem excludes_root_of_half_power_neg {p a t : ℕ}
    (large : 2 < p) (phase : a % 32 = 16) (negative : ((2 : ZMod p)^32)^t = -1) :
    ¬ p ∣ 2^a+1 := by
  intro root
  have oddK : Odd (a/16) := ⟨a/32, by omega⟩
  let g : ZMod p := (2 : ZMod p)^32
  have left : g^(t*(a/16)) = -1 := by rw [pow_mul, negative, oddK.neg_one_pow]
  have right : g^(t*(a/16)) = 1 := by
    rw [mul_comm, pow_mul, half_power_eq_one phase root, one_pow]
  exact neg_one_different large (left.symm.trans right)

private theorem half_order_divides_exponent {p a d : ℕ} (phase : a % 32 = 16)
    (root : p ∣ 2^a+1) (order : orderOf ((2 : ZMod p)^32) = d) : d ∣ a := by
  have quotient := orderOf_dvd_of_pow_eq_one (half_power_eq_one phase root)
  rw [order] at quotient
  exact quotient.trans (show a/16 ∣ a from ⟨16, by omega⟩)

private theorem seven_of_root_2689 {a : ℕ} (phase : a % 32 = 16) (root : 2689 ∣ 2^a+1) :
    7 ∣ a := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply half_order_divides_exponent phase root
  apply orderOf_eq_prime
  · reduce_mod_char
  · reduce_mod_char; decide

theorem forty_three_of_root_2753 {a : ℕ} (phase : a % 32 = 16) (root : 2753 ∣ 2^a+1) :
    43 ∣ a := by
  let _ : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  apply half_order_divides_exponent phase root
  apply orderOf_eq_prime
  · reduce_mod_char
  · reduce_mod_char; decide

theorem base2_root_eq_2753_or_ge_4673 {p a : ℕ} (prime : p.Prime) (large : 2100 ≤ p)
    (phase : a % 32 = 16) (noSeven : ¬ 7 ∣ a) (root : p ∣ 2^a+1) (multiple : 32 ∣ p-1) :
    p = 2753 ∨ 4673 ≤ p := by
  by_contra! small
  obtain ⟨k, hk⟩ := mod64_of_base2 prime phase root multiple
  have low : 33 ≤ k := by omega
  have high : k ≤ 72 := by omega
  have eq : p = 64 * k + 1 := by omega
  rw [eq] at prime root
  interval_cases k
  all_goals
    first
    | exact small.1 eq
    | exact noSeven (seven_of_root_2689 phase root)
    | exact excludes_root_of_odd_power (p := 2113) (t := 33) (by decide) phase (by decide)
        (by reduce_mod_char) root
    | exact excludes_root_of_odd_power (p := 3137) (t := 49) (by decide) phase (by decide)
        (by reduce_mod_char) root
    | exact excludes_root_of_half_power_neg (p := 3329) (t := 26) (by decide) phase
        (by reduce_mod_char) root
    | exact excludes_root_of_half_power_neg (p := 3457) (t := 27) (by decide) phase
        (by reduce_mod_char) root
    | exact excludes_root_of_odd_power (p := 4289) (t := 67) (by decide) phase (by decide)
        (by reduce_mod_char) root
    | exact excludes_root_of_odd_power (p := 4481) (t := 35) (by decide) phase (by decide)
        (by reduce_mod_char) root
    | norm_num at prime

set_option maxRecDepth 60000 in
private theorem large_binary_prime : Nat.Prime 1755145793 := by
  refine lucas_primality _ (3 : ZMod 1755145793) (by reduce_mod_char) (fun q qp divides => ?_)
  have factors : 1755145793 - 1 = ([2^6, 43, 637771] : List ℕ).prod := by norm_num
  rw [factors] at divides
  obtain ⟨p, member, hit⟩ := (Prime.dvd_prod_iff qp.prime).mp divides
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow hit)]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp hit]
    reduce_mod_char; decide
  · rw [(Nat.prime_dvd_prime_iff_eq qp (by norm_num)).mp hit]
    reduce_mod_char; decide

private theorem large_binary_root_of_2753 {a : ℕ} (phase : a % 32 = 16)
    (root : 2753 ∣ 2^a+1) : 1755145793 ∣ 2^a+1 := by
  have h16 : 16 ∣ a := ⟨a/16, by omega⟩
  have h43 := forty_three_of_root_2753 phase root
  have h688 : 688 ∣ a := (show Nat.Coprime 16 43 by decide).mul_dvd_of_dvd_of_dvd h16 h43
  obtain ⟨k, hk⟩ := h688
  have oddK : Odd k := ⟨k/2, by omega⟩
  have step : 2^688+1 ∣ 2^a+1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using oddK.nat_add_dvd_pow_add_pow (2^688) 1
  have certificate : (2 : ZMod 1755145793)^688 + 1 = 0 := by reduce_mod_char
  have zero : ((2^688+1 : ℕ) : ZMod 1755145793) = 0 := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact certificate
  exact ((ZMod.natCast_eq_zero_iff _ _).mp zero).trans step

private theorem card_at_most_two_of_2753 {S : Finset ℕ} (member : 2753 ∈ S)
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 2 := by
  let f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have denominator (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have sz : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp only [f]
    rw [le_div_iff₀ (denominator z hz)]
    have nonnegative := Nat.cast_nonneg (α := ℚ) S.card
    linarith
  have single : f 2753 ≤ ∏ z ∈ S, f z := by
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_one_le (f := f) (Finset.singleton_subset_iff.mpr member)
        (fun z hz => zero_le_one.trans (one z (Finset.singleton_subset_iff.mpr member hz)))
        (fun z hz _ => one z hz)
  have value := single.trans budget
  dsimp only [f] at value
  rw [div_le_iff₀ (denominator 2753 member)] at value
  by_contra! tooMany
  have lower : (3 : ℚ) ≤ S.card := by exact_mod_cast tooMany
  norm_num at value
  linarith

theorem no_2753_root_in_core {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (two : 2 ∣ n) (five : 5 ∣ n) (phase : padicValNat 2 n % 32 = 16)
    (fermat : 65537 ∈ S) (member : 2753 ∈ S) : ¬ 2753 ∣ 2^padicValNat 2 n+1 := by
  intro root
  have bound := card_at_most_two_of_2753 member (fun z hz => (size z hz).2) budget
  obtain ⟨_, minS, K, K', P, simple, kernel, _, balance, membership⟩ :=
    core_setup h hS size budget two
  have no3 : 3 ∉ S := fun hs => by have := minS 3 hs; omega
  have no5 : 5 ∉ S := fun hs => by have := minS 5 hs; omega
  have fiveP := (membership 5).mpr ⟨by norm_num, by decide, five, no5⟩
  have largeS : 1755145793 ∈ S := by
    by_contra outside
    obtain ⟨_, ofSeed, unique, _⟩ := facts simple kernel balance
    have largeP := ofSeed 1755145793 large_binary_prime (by decide) outside
      (large_binary_root_of_2753 phase root)
    have eq := unique 3 Nat.prime_three (by decide) no3 5 fiveP 1755145793 largeP
      (by decide) (by decide)
    exact (by decide : 5 ≠ 1755145793) eq
  have subset : ({2753,65537,1755145793} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, member, fermat, largeS]
  have cards := Finset.card_le_card subset
  have three : ({2753,65537,1755145793} : Finset ℕ).card = 3 := by decide
  rw [three] at cards
  exact (Nat.not_succ_le_self 2) (cards.trans bound)

theorem base2_core_ge_4673 {n : ℕ} {S : Finset ℕ} {r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (two : 2 ∣ n) (five : 5 ∣ n) (phase : padicValNat 2 n % 32 = 16)
    (fermat : 65537 ∈ S) (noSeven : ¬ 7 ∣ padicValNat 2 n)
    (member : r ∈ S) (root : r ∣ 2^padicValNat 2 n+1) (multiple : 32 ∣ r-1) : 4673 ≤ r := by
  have admissible (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    ⟨((hS z).mp hz).1, size z hz⟩
  rcases base2_root_eq_2753_or_ge_4673 (admissible r member).1
      (adm_ge_2100 admissible budget r member) phase noSeven root multiple with equal | lower
  · subst r
    exact (no_2753_root_in_core h hS size budget two five phase fermat member root).elim
  · exact lower

theorem small_root_classes {p a : ℕ} (prime : p.Prime) (large : 4673 ≤ p) (small : p < 6000)
    (phase : a % 32 = 16) (root : p ∣ 2^a+1) (multiple : 32 ∣ p-1) :
    (p = 4673 ∧ 73 ∣ a) ∨ (p = 5441 ∧ 17 ∣ a) ∨ (p = 5953 ∧ 31 ∣ a) := by
  obtain ⟨k, hk⟩ := mod64_of_base2 prime phase root multiple
  have low : 73 ≤ k := by omega
  have high : k ≤ 93 := by omega
  have eq : p = 64 * k + 1 := by omega
  subst p
  interval_cases k
  all_goals
    first
    | left
      refine ⟨rfl, half_order_divides_exponent phase root ?_⟩
      let _ : Fact (Nat.Prime 73) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
    | right; left
      refine ⟨rfl, half_order_divides_exponent phase root ?_⟩
      let _ : Fact (Nat.Prime 17) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
    | right; right
      refine ⟨rfl, half_order_divides_exponent phase root ?_⟩
      let _ : Fact (Nat.Prime 31) := ⟨by norm_num⟩
      exact orderOf_eq_prime (by reduce_mod_char) (by reduce_mod_char; decide)
    | exact (excludes_root_of_odd_power (p := 4801) (t := 75) (by decide) phase (by decide)
        (by reduce_mod_char) root).elim
    | exact (excludes_root_of_odd_power (p := 4993) (t := 39) (by decide) phase (by decide)
        (by reduce_mod_char) root).elim
    | exact (excludes_root_of_odd_power (p := 5569) (t := 87) (by decide) phase (by decide)
        (by reduce_mod_char) root).elim
    | norm_num at prime

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    4673 ∈ S → 4673 ∣ 2 ^ padicValNat 2 n + 1 → 73 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    5441 ∈ S → 5441 ∣ 2 ^ padicValNat 2 n + 1 → 17 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    5953 ∈ S → 5953 ∣ 2 ^ padicValNat 2 n + 1 → 31 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ 6000 ≤ r ∧ r < 2000000 ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧ 64 ∣ r - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H1 := by

  rintro ⟨A₁, bound₁⟩ ⟨A₂, bound₂⟩ ⟨A₃, bound₃⟩ ⟨A₄, bound₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
    h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80 witness
  obtain ⟨r, member, notFermat, upper, root, multiple⟩ := witness
  have two : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have fermat : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, fermatSq⟩
  have prime := ((hS r).mp member).1
  by_cases lower : 6000 ≤ r
  · have mod64 := mod64_of_base2 prime phase root multiple
    exact (bound₄ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      ⟨r, member, notFermat, lower, upper, root, mod64⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have ge := base2_core_ge_4673 hn hS size budget two h5 phase fermat not7 member root multiple
  rcases small_root_classes prime ge (lt_of_not_ge lower) phase root multiple with h | h | h
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₁ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans (le_max_left _ _)
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₂ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨rfl, divides⟩ := h
    exact (bound₃ n hn nonsquare S hS size budget h4 h3 h5 h7 h19 parity h16 not32 h31 smallPrimes
      h607 h223 h3967 h48 thick cardLow cardHigh phase fermatSq not3 not7 h80
      member root divides).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1
