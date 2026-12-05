import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

-- Reduction LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three.R2 of the
-- Lander-Parkin-Selfridge (5, 3, 1) conjecture x₁⁵ + x₂⁵ + x₃⁵ ≠ y⁵.
-- Credit: @eoin-or

/-!
# Arithmetic descent, cyclotomic factorization, and 5-adic Hensel splitting for `x₁⁵ + x₂⁵ + x₃⁵ = y⁵`

We establish six unconditional arithmetic obstructions for positive integer solutions of
`x₁⁵ + x₂⁵ + x₃⁵ = y⁵` and split the conjecture cleanly into the classical **First Case**
(`5 ∤ x₁ x₂ x₃ y`, `H1`) and **Second Case** (`5 ∣ x₁ x₂ x₃ y`, `H2`) of fifth-power Diophantine
analysis (self-contained and independent of `R1`):

1. **Primitive ordered descent (`primitive_ordered_descent`, `no_prime_dvd_three`)**: any positive
   counterexample descends by `gcd(x₁, x₂, x₃, y)` to a primitive ordered solution
   `0 < x₁ ≤ x₂ ≤ x₃ < y` with `gcd(x₁, x₂, x₃, y) = 1`, in which no prime divides three of the
   four terms.
2. **Quintic symmetric surplus modulo `30` (`quintic_sum_three_identity`, `surplus_pos_and_dvd_thirty`)**:
   `(x₁ + x₂ + x₃)⁵ - (x₁⁵ + x₂⁵ + x₃⁵) = 5(x₁ + x₂)(x₁ + x₃)(x₂ + x₃)(x₁² + x₂² + x₃² + x₁x₂ + x₁x₃ + x₂x₃)`,
   forcing `y < x₁ + x₂ + x₃`, `30 ∣ (x₁ + x₂ + x₃ - y)`, and
   `30 ∣ (x₁ + x₂)(x₁ + x₃)(x₂ + x₃)(x₁² + x₂² + x₃² + x₁x₂ + x₁x₃ + x₂x₃)`.
3. **Even divisibility at `{5, 11, 41, 71, 101}` and pair-cancellation modulo `25` and `11`
   (`even_divisibility_five_primes`, `pair_cancel_25_and_11`)**: working modulo `25` and modulo
   `11, 41, 71, 101`, every solution has an even divisibility pattern at all five primes and
   satisfies `25 ∣ xᵢ⁵ + xⱼ⁵` for some pair and `11 ∣ xₖ⁵ + xₗ⁵` for some pair.
4. **Euler's cyclotomic prime-divisor law (`euler_cyclotomic_five_sub`, `euler_cyclotomic_five_add`)**:
   every prime divisor `q` of `(y⁵ - x⁵) / (y - x)` (for `x < y` not both divisible by `q`) or of
   `(a⁵ + b⁵) / (a + b)` (for `a, b` not both divisible by `q`) satisfies `q = 5 ∨ q % 5 = 1`.
5. **5-adic Hensel lifting in the Second Case (`dvd_625_sub_of_dvd_3125_pow5_sub`,
   `dvd_625_add_of_dvd_3125_pow5_add`, `second_case_625_obstruction`)**: when `5` divides any of
   `x₁, x₂, x₃, y`, primitivity and mod-`25` obstruction force **exact two-of-four** `5`-divisibility,
   so `5⁵ = 3125` divides the fifth-power sum or difference of the two `5`-coprime terms; factoring
   out the unit-valued cyclotomic cofactor lifts this to `625 ∣ xᵢ + xⱼ` (if `5 ∣ y`) or
   `625 ∣ y - xₖ` (if `¬ 5 ∣ y`), forcing `312 < y` purely algebraically.
6. **Kernel-verified exclusion for `y ≤ 100` (`finite_check_le_100`, `gt_100_of_ordered_solution`)**:
   eliminates all ordered solutions with `y ≤ 100`.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2

-- 1. Quintic symmetric identity and modulo-30 surplus

lemma quintic_sum_three_identity (a b c : ℕ) :
    (a + b + c) ^ 5 = a ^ 5 + b ^ 5 + c ^ 5 +
      5 * (a + b) * (a + c) * (b + c) * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) := by
  ring

lemma pow_five_mod_thirty (n : ℕ) : n ^ 5 % 30 = n % 30 := by
  have h1 : n ^ 5 % 30 = (n % 30) ^ 5 % 30 := Nat.pow_mod n 5 30
  have h2 : ∀ r < 30, r ^ 5 % 30 = r := by decide +kernel
  rw [h1, h2 (n % 30) (Nat.mod_lt n (by decide))]

lemma surplus_pos_and_dvd_thirty {x₁ x₂ x₃ y : ℕ}
    (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    y < x₁ + x₂ + x₃ ∧
      30 ∣ (x₁ + x₂ + x₃ - y) ∧
      30 ∣ (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
        (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
  let P : ℕ := (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
    (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hsum5 : (x₁ + x₂ + x₃) ^ 5 = y ^ 5 + 5 * P := by
    have hq := quintic_sum_three_identity x₁ x₂ x₃
    dsimp [P]
    linarith
  have hy_lt : y < x₁ + x₂ + x₃ := by
    by_contra! hle
    have hpow : (x₁ + x₂ + x₃) ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left hle 5
    omega
  have hmod30 : (x₁ + x₂ + x₃) % 30 = y % 30 := by
    have hm : (x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5) % 30 = y ^ 5 % 30 := congrArg (· % 30) heq
    have lhs_mod : (x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5) % 30 = (x₁ + x₂ + x₃) % 30 := by
      have h1 : x₁ ^ 5 ≡ x₁ [MOD 30] := pow_five_mod_thirty x₁
      have h2 : x₂ ^ 5 ≡ x₂ [MOD 30] := pow_five_mod_thirty x₂
      have h3 : x₃ ^ 5 ≡ x₃ [MOD 30] := pow_five_mod_thirty x₃
      exact (h1.add h2).add h3
    rw [lhs_mod, pow_five_mod_thirty] at hm
    exact hm
  have hdvd_s : 30 ∣ (x₁ + x₂ + x₃ - y) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨t, ht⟩ := hdvd_s
  have hxy : x₁ + x₂ + x₃ = y + 30 * t := by omega
  rw [hxy] at hsum5
  let K : ℕ := t * (y ^ 4 + 60 * t * y ^ 3 + 1800 * t ^ 2 * y ^ 2 +
    27000 * t ^ 3 * y + 162000 * t ^ 4)
  have hexp : (y + 30 * t) ^ 5 = y ^ 5 + 5 * (30 * K) := by dsimp [K]; ring
  have hP_eq : P = 30 * K := by omega
  exact ⟨hy_lt, ⟨t, ht⟩, ⟨K, hP_eq⟩⟩

-- 2. Even-divisibility obstructions at {5, 11, 41, 71, 101} and pair-cancellation mod 25 & 11

lemma bool_beq_iff_iff {b₁ b₂ b₃ b₄ : Bool} (h : (b₁ == b₂) = (b₃ == b₄)) :
    (b₁ = true ↔ b₂ = true) ↔ (b₃ = true ↔ b₄ = true) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp_all

lemma mod_odd_pattern_obstruction (m p : ℕ) (V : List ℕ) (hm : 0 < m) (hpm : p ∣ m)
    (hV : (List.range m).all (fun r => V.any (Nat.beq (r ^ 5 % m))) = true)
    (hz : (List.range m).all (fun r => (Nat.beq (r % p) 0) == (Nat.beq (r ^ 5 % m) 0)) = true)
    (hok : V.all (fun a => V.all (fun b => V.all (fun c =>
      let d := (a + b + c) % m
      !(V.any (Nat.beq d)) ||
        ((Nat.beq a 0 == Nat.beq b 0) == (Nat.beq c 0 == Nat.beq d 0))))) = true) :
    ∀ x₁ x₂ x₃ y : ℕ, ¬ ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y)) →
      x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5 := by
  intro x₁ x₂ x₃ y hpat heq
  have e : ∀ x : ℕ, x ^ 5 % m = (x % m) ^ 5 % m := fun x => Nat.pow_mod x 5 m
  have hmemV : ∀ x : ℕ, x ^ 5 % m ∈ V := fun x => by
    rw [e x]
    have hr := List.all_eq_true.mp hV (x % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    obtain ⟨w, hwV, hweq⟩ := List.any_eq_true.mp hr
    have hw : ((x % m) ^ 5 % m) = w := Nat.beq_eq.mp hweq
    exact hw ▸ hwV
  have hz' : ∀ x : ℕ, (p ∣ x ↔ x ^ 5 % m = 0) := fun x => by
    rw [← Nat.dvd_mod_iff hpm, Nat.dvd_iff_mod_eq_zero, e x]
    have hr := List.all_eq_true.mp hz (x % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hbeq : Nat.beq (x % m % p) 0 = Nat.beq ((x % m) ^ 5 % m) 0 := beq_iff_eq.mp hr
    constructor <;> intro h0
    · exact Nat.beq_eq.mp (hbeq ▸ Nat.beq_eq.mpr h0)
    · exact Nat.beq_eq.mp (hbeq.symm ▸ Nat.beq_eq.mpr h0)
  have h1 : x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m ≡ x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 [MOD m] :=
    ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _)
  have hmod : (x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m) % m = y ^ 5 % m := by
    unfold Nat.ModEq at h1
    rw [h1, heq]
  have ha := List.all_eq_true.mp hok _ (hmemV x₁)
  have hb := List.all_eq_true.mp ha _ (hmemV x₂)
  have hc := List.all_eq_true.mp hb _ (hmemV x₃)
  have hd_any : V.any (Nat.beq ((x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m) % m)) = true := by
    rw [hmod]
    exact List.any_eq_true.mpr ⟨y ^ 5 % m, hmemV y, Nat.beq_eq.mpr rfl⟩
  dsimp only at hc
  rw [hd_any] at hc
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hc
  rw [hz' x₁, hz' x₂, hz' x₃, hz' y, ← hmod] at hpat
  simp only [← Nat.beq_eq] at hpat
  exact hpat (bool_beq_iff_iff hc)

lemma even_divisibility_five_primes {x₁ x₂ x₃ y : ℕ}
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    ∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y)) := by
  intro p hp
  by_contra hodd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact mod_odd_pattern_obstruction 25 5 [0, 1, 7, 18, 24]
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x₁ x₂ x₃ y hodd heq
  · exact mod_odd_pattern_obstruction 11 11 [0, 1, 10]
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x₁ x₂ x₃ y hodd heq
  · exact mod_odd_pattern_obstruction 41 41 [0, 1, 3, 9, 14, 27, 32, 38, 40]
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x₁ x₂ x₃ y hodd heq
  · exact mod_odd_pattern_obstruction 71 71
      [0, 1, 20, 23, 26, 30, 32, 34, 37, 39, 41, 45, 48, 51, 70]
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x₁ x₂ x₃ y hodd heq
  · exact mod_odd_pattern_obstruction 101 101
      [0, 1, 6, 10, 14, 17, 32, 36, 39, 41, 44, 57, 60, 62, 65, 69, 84, 87, 91, 95, 100]
      (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x₁ x₂ x₃ y hodd heq

lemma mod_pair_cancel (m : ℕ) (V : List ℕ) (hm : 0 < m)
    (hV : (List.range m).all (fun r => V.any (Nat.beq (r ^ 5 % m))) = true)
    (hpair : V.all (fun a => V.all (fun b => V.all (fun c =>
      !(V.any (Nat.beq ((a + b + c) % m))) ||
        Nat.beq ((a + b) % m) 0 || Nat.beq ((a + c) % m) 0 || Nat.beq ((b + c) % m) 0))) = true)
    {x₁ x₂ x₃ y : ℕ} (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    m ∣ x₁ ^ 5 + x₂ ^ 5 ∨ m ∣ x₁ ^ 5 + x₃ ^ 5 ∨ m ∣ x₂ ^ 5 + x₃ ^ 5 := by
  have hmemV : ∀ x : ℕ, x ^ 5 % m ∈ V := fun x => by
    rw [Nat.pow_mod x 5 m]
    have hr := List.all_eq_true.mp hV (x % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    obtain ⟨w, hwV, hweq⟩ := List.any_eq_true.mp hr
    have hw : ((x % m) ^ 5 % m) = w := Nat.beq_eq.mp hweq
    exact hw ▸ hwV
  have h1 : x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m ≡ x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 [MOD m] :=
    ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _)
  have hmod : (x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m) % m = y ^ 5 % m := by
    unfold Nat.ModEq at h1
    rw [h1, heq]
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hpair _ (hmemV x₁)) _ (hmemV x₂)) _ (hmemV x₃)
  have hd_any : V.any (Nat.beq ((x₁ ^ 5 % m + x₂ ^ 5 % m + x₃ ^ 5 % m) % m)) = true := by
    rw [hmod]
    exact List.any_eq_true.mpr ⟨y ^ 5 % m, hmemV y, Nat.beq_eq.mpr rfl⟩
  rw [hd_any] at hc
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at hc
  have hdvd_of_mod : ∀ u v : ℕ, (u % m + v % m) % m = 0 → m ∣ u + v := by
    intro u v huv
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    exact huv
  rcases hc with (h12 | h13) | h23
  · exact Or.inl (hdvd_of_mod _ _ h12)
  · exact Or.inr (Or.inl (hdvd_of_mod _ _ h13))
  · exact Or.inr (Or.inr (hdvd_of_mod _ _ h23))

lemma pair_cancel_25_and_11 {x₁ x₂ x₃ y : ℕ}
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    (25 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 25 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 25 ∣ x₂ ^ 5 + x₃ ^ 5) ∧
      (11 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 11 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 11 ∣ x₂ ^ 5 + x₃ ^ 5) := by
  refine ⟨?_, ?_⟩
  · exact mod_pair_cancel 25 [0, 1, 7, 18, 24] (by norm_num) (by decide +kernel)
      (by decide +kernel) heq
  · exact mod_pair_cancel 11 [0, 1, 10] (by norm_num) (by decide +kernel)
      (by decide +kernel) heq

lemma dvd_five_pow_add_iff_dvd_add (a b : ℕ) : 5 ∣ a ^ 5 + b ^ 5 ↔ 5 ∣ a + b := by
  have hpow : ∀ n : ℕ, n ^ 5 % 5 = n % 5 := fun n => by
    have h1 : n ^ 5 % 5 = (n % 5) ^ 5 % 5 := Nat.pow_mod n 5 5
    have h2 : ∀ r < 5, r ^ 5 % 5 = r := by decide +kernel
    rw [h1, h2 (n % 5) (Nat.mod_lt n (by decide))]
  have hmod : (a ^ 5 + b ^ 5) % 5 = (a + b) % 5 := by
    have ha : a ^ 5 ≡ a [MOD 5] := hpow a
    have hb : b ^ 5 ≡ b [MOD 5] := hpow b
    exact ha.add hb
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

lemma pair_cancel_five {x₁ x₂ x₃ y : ℕ}
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    5 ∣ x₁ + x₂ ∨ 5 ∣ x₁ + x₃ ∨ 5 ∣ x₂ + x₃ := by
  rcases (pair_cancel_25_and_11 heq).1 with h12 | h13 | h23
  · exact Or.inl ((dvd_five_pow_add_iff_dvd_add _ _).mp (dvd_trans ⟨5, rfl⟩ h12))
  · exact Or.inr (Or.inl ((dvd_five_pow_add_iff_dvd_add _ _).mp (dvd_trans ⟨5, rfl⟩ h13)))
  · exact Or.inr (Or.inr ((dvd_five_pow_add_iff_dvd_add _ _).mp (dvd_trans ⟨5, rfl⟩ h23)))

-- 3. Euler's cyclotomic prime-divisor theorem for fifth-power cofactors

lemma zmod_fifth_cyclotomic_prime {q : ℕ} (hq : q.Prime) (u : ZMod q)
    (hcyc : 1 + u + u ^ 2 + u ^ 3 + u ^ 4 = 0) :
    q = 5 ∨ q % 5 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hu1 : u = 1
  · left
    rw [hu1] at hcyc
    norm_num at hcyc
    have hq5 : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by exact_mod_cast hcyc)
    exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq5
  · right
    have hu5 : u ^ 5 = 1 := by
      have hsub : u ^ 5 - 1 = (u - 1) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) := by ring
      have hz : u ^ 5 - 1 = 0 := by rw [hsub, hcyc, mul_zero]
      exact sub_eq_zero.mp hz
    have hu0 : u ≠ 0 := by
      rintro rfl
      norm_num at hu5
    let uu : (ZMod q)ˣ := Units.mk0 u hu0
    have huu5 : uu ^ 5 = 1 := Units.ext (by simp [uu, hu5])
    have huu1 : uu ≠ 1 := fun h => hu1 (congrArg Units.val h)
    have hdvd5 : orderOf uu ∣ 5 := orderOf_dvd_of_pow_eq_one huu5
    rcases (Nat.dvd_prime (by decide)).mp hdvd5 with hord1 | hord5
    · exact (huu1 (orderOf_eq_one_iff.mp hord1)).elim
    · have hcard : orderOf uu ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      rw [hord5, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hcard
      have hq2 := hq.two_le
      omega

theorem euler_cyclotomic_five_sub {a b q : ℕ} (hq : q.Prime) (hba : b < a)
    (hcop : ¬ (q ∣ a ∧ q ∣ b))
    (hdvd : q ∣ (a ^ 5 - b ^ 5) / (a - b)) :
    q = 5 ∨ q % 5 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hfac : (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) =
      a ^ 5 - b ^ 5 := by
    zify [le_of_lt hba, Nat.pow_le_pow_left (le_of_lt hba) 5]
    ring
  have hdiv_eq : (a ^ 5 - b ^ 5) / (a - b) =
      a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 := by
    rw [← hfac]
    exact Nat.mul_div_right _ (by omega)
  rw [hdiv_eq] at hdvd
  have hnb : ¬ q ∣ b := by
    intro hb
    apply hcop
    refine ⟨?_, hb⟩
    have hrew : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 =
        a ^ 4 + b * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    rw [hrew] at hdvd
    exact hq.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left hb _)).mp hdvd)
  have hb0 : (b : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff b q).not.mpr hnb
  have h0 : ((a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  let u : ZMod q := (a : ZMod q) * (b : ZMod q)⁻¹
  have hcyc : 1 + u + u ^ 2 + u ^ 3 + u ^ 4 = 0 := by
    dsimp [u]
    push_cast at h0
    field_simp [hb0]
    linear_combination h0
  exact zmod_fifth_cyclotomic_prime hq u hcyc

theorem euler_cyclotomic_five_add {a b q : ℕ} (hq : q.Prime)
    (hcop : ¬ (q ∣ a ∧ q ∣ b))
    (hdvd : q ∣ (a ^ 5 + b ^ 5) / (a + b)) :
    q = 5 ∨ q % 5 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hab_pos : 0 < a + b := by
    by_contra! hz
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    exact hcop ⟨ha0 ▸ dvd_zero q, hb0 ▸ dvd_zero q⟩
  let C : ℤ := (a : ℤ) ^ 4 - (a : ℤ) ^ 3 * b + (a : ℤ) ^ 2 * b ^ 2 -
    a * (b : ℤ) ^ 3 + (b : ℤ) ^ 4
  have hfacZ : ((a + b : ℕ) : ℤ) * C = ((a ^ 5 + b ^ 5 : ℕ) : ℤ) := by
    dsimp [C]; ring
  have hdvd_ab : a + b ∣ a ^ 5 + b ^ 5 := Int.ofNat_dvd.mp ⟨C, hfacZ.symm⟩
  have hdivZ : (((a ^ 5 + b ^ 5) / (a + b) : ℕ) : ℤ) = C := by
    apply mul_left_cancel₀ (by exact_mod_cast hab_pos.ne' : ((a + b : ℕ) : ℤ) ≠ 0)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd_ab, hfacZ]
  have hCZ : (q : ℤ) ∣ C := by
    rw [← hdivZ]
    exact Int.ofNat_dvd.mpr hdvd
  have h0 : (C : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd C q).mpr hCZ
  have hnb : ¬ q ∣ b := by
    intro hb
    apply hcop
    refine ⟨?_, hb⟩
    have hbZ : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hb
    have ha4 : (a : ZMod q) ^ 4 = 0 := by
      dsimp [C] at h0
      push_cast at h0
      rw [hbZ] at h0
      simpa using h0
    have ha0 : (a : ZMod q) = 0 := eq_zero_of_pow_eq_zero ha4
    exact (ZMod.natCast_eq_zero_iff a q).mp ha0
  have hb0 : (b : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff b q).not.mpr hnb
  let u : ZMod q := -(a : ZMod q) * (b : ZMod q)⁻¹
  have hcyc : 1 + u + u ^ 2 + u ^ 3 + u ^ 4 = 0 := by
    dsimp [u]
    dsimp [C] at h0
    push_cast at h0
    field_simp [hb0]
    linear_combination h0
  exact zmod_fifth_cyclotomic_prime hq u hcyc

-- 4. 5-adic Hensel lifting (3125 -> 625) in the Second Case

lemma dvd_625_sub_of_dvd_3125_pow5_sub {a b : ℕ} (hba : b ≤ a) (hb5 : ¬ 5 ∣ b)
    (hdvd : 3125 ∣ a ^ 5 - b ^ 5) :
    625 ∣ a - b := by
  have hp5 : Nat.Prime 5 := by decide
  have hdvd5_sub : 5 ∣ a - b := by
    have hpow : ∀ n : ℕ, n ^ 5 % 5 = n % 5 := fun n => by
      have h1 : n ^ 5 % 5 = (n % 5) ^ 5 % 5 := Nat.pow_mod n 5 5
      have h2 : ∀ r < 5, r ^ 5 % 5 = r := by decide +kernel
      rw [h1, h2 (n % 5) (Nat.mod_lt n (by decide))]
    have hab5 : 5 ∣ a ^ 5 - b ^ 5 := dvd_trans ⟨625, rfl⟩ hdvd
    have hle5 : b ^ 5 ≤ a ^ 5 := Nat.pow_le_pow_left hba 5
    have hmod0 : (a ^ 5 - b ^ 5) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hab5
    have heq_mod : a ^ 5 % 5 = b ^ 5 % 5 := by omega
    rw [hpow a, hpow b] at heq_mod
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨k, hk⟩ := hdvd5_sub
  have ha_eq : a = b + 5 * k := by omega
  let M : ℕ := b ^ 4 + 10 * k * b ^ 3 + 50 * k ^ 2 * b ^ 2 + 125 * k ^ 3 * b + 125 * k ^ 4
  have hexp : a ^ 5 - b ^ 5 = 25 * (k * M) := by
    rw [ha_eq]
    have h1 : (b + 5 * k) ^ 5 = b ^ 5 + 25 * (k * M) := by dsimp [M]; ring
    omega
  rw [hexp] at hdvd
  have h125_kM : 125 ∣ k * M := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 25)
    simpa [← mul_assoc] using hdvd
  have hnot5_M : ¬ 5 ∣ M := by
    intro h5M
    have hrew : M = b ^ 4 + 5 * (2 * k * b ^ 3 + 10 * k ^ 2 * b ^ 2 +
        25 * k ^ 3 * b + 25 * k ^ 4) := by dsimp [M]; ring
    rw [hrew] at h5M
    have hb4 : 5 ∣ b ^ 4 := (Nat.dvd_add_left (dvd_mul_right 5 _)).mp h5M
    exact hb5 (hp5.dvd_of_dvd_pow hb4)
  have hcop : Nat.Coprime 125 M := by
    have hc5 : Nat.Coprime 5 M := hp5.coprime_iff_not_dvd.mpr hnot5_M
    simpa using hc5.pow_left 3
  have h125_k : 125 ∣ k := hcop.dvd_of_dvd_mul_right h125_kM
  obtain ⟨m, rfl⟩ := h125_k
  exact ⟨m, by omega⟩

lemma dvd_625_add_of_dvd_3125_pow5_add {a b : ℕ} (hb5 : ¬ 5 ∣ b)
    (hdvd : 3125 ∣ a ^ 5 + b ^ 5) :
    625 ∣ a + b := by
  have hp5 : Nat.Prime 5 := by decide
  have hdvd5_add : 5 ∣ a + b :=
    (dvd_five_pow_add_iff_dvd_add a b).mp (dvd_trans ⟨625, rfl⟩ hdvd)
  obtain ⟨k, hk⟩ := hdvd5_add
  let MZ : ℤ := (b : ℤ) ^ 4 - 10 * k * (b : ℤ) ^ 3 + 50 * (k : ℤ) ^ 2 * b ^ 2 -
    125 * (k : ℤ) ^ 3 * b + 125 * (k : ℤ) ^ 4
  have hexpZ : ((a ^ 5 + b ^ 5 : ℕ) : ℤ) = 25 * (k : ℤ) * MZ := by
    have haZ : (a : ℤ) = 5 * (k : ℤ) - b := by omega
    push_cast
    rw [haZ]
    dsimp [MZ]
    ring
  have hdvdZ : (3125 : ℤ) ∣ 25 * (k : ℤ) * MZ := by
    rw [← hexpZ]
    exact Int.ofNat_dvd.mpr hdvd
  have h125Z : (125 : ℤ) ∣ (k : ℤ) * MZ := by
    obtain ⟨w, hw⟩ := hdvdZ
    exact ⟨w, by linarith⟩
  have h125_nat : 125 ∣ k * MZ.natAbs := by
    have habs := Int.natAbs_dvd_natAbs.mpr h125Z
    simpa [Int.natAbs_mul] using habs
  have hnot5_MZ : ¬ 5 ∣ MZ.natAbs := by
    intro h5M
    have h5MZ : (5 : ℤ) ∣ MZ := Int.ofNat_dvd_left.mpr h5M
    have h5b4 : (5 : ℤ) ∣ (b : ℤ) ^ 4 := by
      obtain ⟨u, hu⟩ := h5MZ
      refine ⟨u + 2 * k * b ^ 3 - 10 * k ^ 2 * b ^ 2 + 25 * k ^ 3 * b - 25 * k ^ 4, ?_⟩
      dsimp [MZ] at hu
      linarith
    have hb4 : 5 ∣ b ^ 4 := Int.ofNat_dvd.mp (by simpa using h5b4)
    exact hb5 (hp5.dvd_of_dvd_pow hb4)
  have hcop : Nat.Coprime 125 MZ.natAbs := by
    have hc5 : Nat.Coprime 5 MZ.natAbs := hp5.coprime_iff_not_dvd.mpr hnot5_MZ
    simpa using hc5.pow_left 3
  have h125_k : 125 ∣ k := hcop.dvd_of_dvd_mul_right h125_nat
  obtain ⟨m, rfl⟩ := h125_k
  exact ⟨m, by omega⟩

-- 5. Kernel-verified finite exclusion for y <= 100

lemma finite_check_le_100 :
    (List.range 7).all (fun t =>
      Nat.beq t 0 ||
      (List.range 101).all (fun y =>
        Nat.ble y (15 * t + 1) ||
        let S := y + 30 * t
        let y5 := y ^ 5
        let diff5 := S ^ 5 - y5
        (List.range' ((S + 2) / 3) (y - (S + 2) / 3)).all (fun x₃ =>
          !Nat.beq (diff5 % (S - x₃)) 0 ||
          let x3_5 := x₃ ^ 5
          Nat.ble (3 * x3_5 + 1) y5 ||
          let x2_min := (S - x₃ + 1) / 2
          let x2_lim := min x₃ (S - x₃ - 1)
          Nat.ble (x2_lim + 1) x2_min ||
          (List.range' x2_min (x2_lim + 1 - x2_min)).all (fun x₂ =>
            !Nat.beq (diff5 % (S - x₂)) 0 ||
            !Nat.beq (diff5 % (x₂ + x₃)) 0 ||
            let x2_5 := x₂ ^ 5
            Nat.ble (x3_5 + 2 * x2_5 + 1) y5 ||
            Nat.ble y5 (x3_5 + x2_5) ||
            !Nat.beq ((S - x₂ - x₃) ^ 5 + x2_5 + x3_5) y5)))) = true := by
  decide +kernel

lemma gt_100_of_ordered_solution {x₁ x₂ x₃ y : ℕ}
    (h₁ : 0 < x₁) (h₁₂ : x₁ ≤ x₂) (h₂₃ : x₂ ≤ x₃) (h₃y : x₃ < y)
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    100 < y := by
  by_contra! hy100
  have ne_beq : ∀ u v : ℕ, u ≠ v → Nat.beq u v = false :=
    fun u v h => Bool.eq_false_iff.mpr (fun ht => h (Nat.beq_eq.mp ht))
  have gt_ble : ∀ u v : ℕ, v < u → Nat.ble u v = false :=
    fun u v h => Bool.eq_false_iff.mpr (fun ht => Nat.not_le_of_gt h (Nat.ble_eq.mp ht))
  obtain ⟨hy_lt, ⟨t, ht⟩, _⟩ :=
    surplus_pos_and_dvd_thirty h₁ (lt_of_lt_of_le h₁ h₁₂)
      (lt_of_lt_of_le h₁ (le_trans h₁₂ h₂₃)) heq
  have hS : y + 30 * t = x₁ + x₂ + x₃ := by omega
  have ht_pos : 0 < t := by omega
  have ht_lt7 : t < 7 := by omega
  have hy5_le : y ^ 5 ≤ 3 * x₃ ^ 5 := by
    have h1 : x₁ ^ 5 ≤ x₃ ^ 5 := Nat.pow_le_pow_left (le_trans h₁₂ h₂₃) 5
    have h2 : x₂ ^ 5 ≤ x₃ ^ 5 := Nat.pow_le_pow_left h₂₃ 5
    omega
  have hx2_lo : y ^ 5 ≤ x₃ ^ 5 + 2 * x₂ ^ 5 := by
    have h1 : x₁ ^ 5 ≤ x₂ ^ 5 := Nat.pow_le_pow_left h₁₂ 5
    omega
  have hx2_hi : x₃ ^ 5 + x₂ ^ 5 < y ^ 5 := by
    have h1 : 0 < x₁ ^ 5 := by positivity
    omega
  let Q : ℕ := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃
  have hdiff5 : (y + 30 * t) ^ 5 - y ^ 5 =
      5 * (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) * Q := by
    have hq := quintic_sum_three_identity x₁ x₂ x₃
    rw [hS]
    dsimp [Q]
    omega
  have hd_x3 : ((y + 30 * t) ^ 5 - y ^ 5) % (y + 30 * t - x₃) = 0 := by
    have hsub : y + 30 * t - x₃ = x₁ + x₂ := by omega
    rw [hsub, hdiff5, Nat.mod_eq_zero_of_dvd]
    exact ⟨5 * (x₁ + x₃) * (x₂ + x₃) * Q, by ring⟩
  have hd_x2 : ((y + 30 * t) ^ 5 - y ^ 5) % (y + 30 * t - x₂) = 0 := by
    have hsub : y + 30 * t - x₂ = x₁ + x₃ := by omega
    rw [hsub, hdiff5, Nat.mod_eq_zero_of_dvd]
    exact ⟨5 * (x₁ + x₂) * (x₂ + x₃) * Q, by ring⟩
  have hd_23 : ((y + 30 * t) ^ 5 - y ^ 5) % (x₂ + x₃) = 0 := by
    rw [hdiff5, Nat.mod_eq_zero_of_dvd]
    exact ⟨5 * (x₁ + x₂) * (x₁ + x₃) * Q, by ring⟩
  have h1 := List.all_eq_true.mp finite_check_le_100 t (List.mem_range.mpr ht_lt7)
  rw [ne_beq t 0 (by omega), Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr (by omega))
  rw [gt_ble y (15 * t + 1) (by omega), Bool.false_or] at h2
  have hx3_mem : x₃ ∈ List.range' ((y + 30 * t + 2) / 3) (y - (y + 30 * t + 2) / 3) :=
    List.mem_range'.mpr ⟨x₃ - (y + 30 * t + 2) / 3, by omega, by omega⟩
  have h3 := List.all_eq_true.mp h2 x₃ hx3_mem
  dsimp only at h3
  rw [Nat.beq_eq.mpr hd_x3, Bool.not_true, Bool.false_or,
    gt_ble (3 * x₃ ^ 5 + 1) (y ^ 5) (by omega), Bool.false_or,
    gt_ble (min x₃ (y + 30 * t - x₃ - 1) + 1) ((y + 30 * t - x₃ + 1) / 2) (by omega),
    Bool.false_or] at h3
  have hx2_mem : x₂ ∈ List.range' ((y + 30 * t - x₃ + 1) / 2)
      (min x₃ (y + 30 * t - x₃ - 1) + 1 - (y + 30 * t - x₃ + 1) / 2) :=
    List.mem_range'.mpr ⟨x₂ - (y + 30 * t - x₃ + 1) / 2, by omega, by omega⟩
  have h4 := List.all_eq_true.mp h3 x₂ hx2_mem
  have hx1_eq : y + 30 * t - x₂ - x₃ = x₁ := by omega
  rw [Nat.beq_eq.mpr hd_x2, Bool.not_true, Bool.false_or,
    Nat.beq_eq.mpr hd_23, Bool.not_true, Bool.false_or,
    gt_ble (x₃ ^ 5 + 2 * x₂ ^ 5 + 1) (y ^ 5) (by omega), Bool.false_or,
    gt_ble (y ^ 5) (x₃ ^ 5 + x₂ ^ 5) (by omega), Bool.false_or,
    hx1_eq, Bool.not_eq_true'] at h4
  exact Bool.false_ne_true (h4 ▸ Nat.beq_eq.mpr heq)

-- 6. Primitive ordered descent and Second-Case 625 structure

lemma no_prime_dvd_three {x₁ x₂ x₃ y p : ℕ} (hp : p.Prime)
    (hprim : Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1)
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5) :
    ¬ (p ∣ x₁ ∧ p ∣ x₂ ∧ p ∣ x₃) ∧
      ¬ (p ∣ x₁ ∧ p ∣ x₂ ∧ p ∣ y) ∧
      ¬ (p ∣ x₁ ∧ p ∣ x₃ ∧ p ∣ y) ∧
      ¬ (p ∣ x₂ ∧ p ∣ x₃ ∧ p ∣ y) := by
  have hall_not : ¬ (p ∣ x₁ ∧ p ∣ x₂ ∧ p ∣ x₃ ∧ p ∣ y) := by
    rintro ⟨h1, h2, h3, hy⟩
    have hd : p ∣ Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) :=
      Nat.dvd_gcd h1 (Nat.dvd_gcd h2 (Nat.dvd_gcd h3 hy))
    rw [hprim] at hd
    exact hp.not_dvd_one hd
  have hdvd_pow5 {z : ℕ} (hz : p ∣ z) : p ∣ z ^ 5 := dvd_pow hz (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have hy5 : p ∣ y ^ 5 := by
      rw [← heq]
      exact dvd_add (dvd_add (hdvd_pow5 h1) (hdvd_pow5 h2)) (hdvd_pow5 h3)
    exact hall_not ⟨h1, h2, h3, hp.dvd_of_dvd_pow hy5⟩
  · rintro ⟨h1, h2, hy⟩
    have h3_eq : x₃ ^ 5 = y ^ 5 - (x₁ ^ 5 + x₂ ^ 5) := by omega
    have h35 : p ∣ x₃ ^ 5 := by
      rw [h3_eq]
      exact Nat.dvd_sub (hdvd_pow5 hy) (dvd_add (hdvd_pow5 h1) (hdvd_pow5 h2))
    exact hall_not ⟨h1, h2, hp.dvd_of_dvd_pow h35, hy⟩
  · rintro ⟨h1, h3, hy⟩
    have h2_eq : x₂ ^ 5 = y ^ 5 - (x₁ ^ 5 + x₃ ^ 5) := by omega
    have h25 : p ∣ x₂ ^ 5 := by
      rw [h2_eq]
      exact Nat.dvd_sub (hdvd_pow5 hy) (dvd_add (hdvd_pow5 h1) (hdvd_pow5 h3))
    exact hall_not ⟨h1, hp.dvd_of_dvd_pow h25, h3, hy⟩
  · rintro ⟨h2, h3, hy⟩
    have h1_eq : x₁ ^ 5 = y ^ 5 - (x₂ ^ 5 + x₃ ^ 5) := by omega
    have h15 : p ∣ x₁ ^ 5 := by
      rw [h1_eq]
      exact Nat.dvd_sub (hdvd_pow5 hy) (dvd_add (hdvd_pow5 h2) (hdvd_pow5 h3))
    exact hall_not ⟨hp.dvd_of_dvd_pow h15, h2, h3, hy⟩

lemma even_two_of_four_cases {P₁ P₂ P₃ P₄ : Prop}
    (heven : (P₁ ↔ P₂) ↔ (P₃ ↔ P₄))
    (hsome : P₁ ∨ P₂ ∨ P₃ ∨ P₄)
    (hnot123 : ¬ (P₁ ∧ P₂ ∧ P₃)) :
    (P₃ ∧ P₄ ∧ ¬ P₁ ∧ ¬ P₂) ∨
    (P₂ ∧ P₄ ∧ ¬ P₁ ∧ ¬ P₃) ∨
    (P₁ ∧ P₄ ∧ ¬ P₂ ∧ ¬ P₃) ∨
    (P₁ ∧ P₂ ∧ ¬ P₃ ∧ ¬ P₄) ∨
    (P₁ ∧ P₃ ∧ ¬ P₂ ∧ ¬ P₄) ∨
    (P₂ ∧ P₃ ∧ ¬ P₁ ∧ ¬ P₄) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> by_cases h4 : P₄ <;> simp_all

lemma second_case_625_obstruction {x₁ x₂ x₃ y : ℕ}
    (h₁ : 0 < x₁) (h₁₂ : x₁ ≤ x₂) (h₂₃ : x₂ ≤ x₃) (h₃y : x₃ < y)
    (hprim : Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1)
    (heq : x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5)
    (hdiv5 : 5 ∣ x₁ ∨ 5 ∣ x₂ ∨ 5 ∣ x₃ ∨ 5 ∣ y) :
    312 < y ∧
      ((5 ∣ x₃ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₂ ∧ 625 ∣ x₁ + x₂) ∨
       (5 ∣ x₂ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₁ + x₃) ∨
       (5 ∣ x₁ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₂ + x₃) ∨
       (5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₃) ∨
       (5 ∣ x₁ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₂) ∨
       (5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₁)) := by
  have heven5 : ((5 ∣ x₁ ↔ 5 ∣ x₂) ↔ (5 ∣ x₃ ↔ 5 ∣ y)) :=
    even_divisibility_five_primes heq 5 (by simp)
  obtain ⟨hn123, -, -, -⟩ :=
    no_prime_dvd_three (by decide : Nat.Prime 5) hprim heq
  have hdvd3125 {z : ℕ} (hz : 5 ∣ z) : 3125 ∣ z ^ 5 := by
    obtain ⟨w, rfl⟩ := hz
    exact ⟨w ^ 5, by ring⟩
  have hbound_add {u v : ℕ} (hu0 : 0 < u) (huy : u < y) (hvy : v < y)
      (hd : 625 ∣ u + v) : 312 < y := by
    obtain ⟨m, hm⟩ := hd
    omega
  have hbound_sub {u : ℕ} (hu0 : 0 < u) (huy : u < y) (hd : 625 ∣ y - u) : 312 < y := by
    obtain ⟨m, hm⟩ := hd
    omega
  rcases even_two_of_four_cases heven5 hdiv5 hn123 with
      ⟨h3, hy, hn1, hn2⟩ | ⟨h2, hy, hn1, hn3⟩ | ⟨h1, hy, hn2, hn3⟩ |
      ⟨h1, h2, hn3, hny⟩ | ⟨h1, h3, hn2, hny⟩ | ⟨h2, h3, hn1, hny⟩
  · have h3125 : 3125 ∣ x₁ ^ 5 + x₂ ^ 5 := by
      have hsub : x₁ ^ 5 + x₂ ^ 5 = y ^ 5 - x₃ ^ 5 := by omega
      rw [hsub]
      exact Nat.dvd_sub (hdvd3125 hy) (hdvd3125 h3)
    have h625 : 625 ∣ x₁ + x₂ := dvd_625_add_of_dvd_3125_pow5_add hn2 h3125
    exact ⟨hbound_add h₁ (lt_of_le_of_lt (le_trans h₁₂ h₂₃) h₃y) (lt_of_le_of_lt h₂₃ h₃y) h625,
      Or.inl ⟨h3, hy, hn1, hn2, h625⟩⟩
  · have h3125 : 3125 ∣ x₁ ^ 5 + x₃ ^ 5 := by
      have hsub : x₁ ^ 5 + x₃ ^ 5 = y ^ 5 - x₂ ^ 5 := by omega
      rw [hsub]
      exact Nat.dvd_sub (hdvd3125 hy) (hdvd3125 h2)
    have h625 : 625 ∣ x₁ + x₃ := dvd_625_add_of_dvd_3125_pow5_add hn3 h3125
    exact ⟨hbound_add h₁ (lt_of_le_of_lt (le_trans h₁₂ h₂₃) h₃y) h₃y h625,
      Or.inr (Or.inl ⟨h2, hy, hn1, hn3, h625⟩)⟩
  · have h3125 : 3125 ∣ x₂ ^ 5 + x₃ ^ 5 := by
      have hsub : x₂ ^ 5 + x₃ ^ 5 = y ^ 5 - x₁ ^ 5 := by omega
      rw [hsub]
      exact Nat.dvd_sub (hdvd3125 hy) (hdvd3125 h1)
    have h625 : 625 ∣ x₂ + x₃ := dvd_625_add_of_dvd_3125_pow5_add hn3 h3125
    exact ⟨hbound_add (lt_of_lt_of_le h₁ h₁₂) (lt_of_le_of_lt h₂₃ h₃y) h₃y h625,
      Or.inr (Or.inr (Or.inl ⟨h1, hy, hn2, hn3, h625⟩))⟩
  · have h3125 : 3125 ∣ y ^ 5 - x₃ ^ 5 := by
      have hsub : y ^ 5 - x₃ ^ 5 = x₁ ^ 5 + x₂ ^ 5 := by omega
      rw [hsub]
      exact dvd_add (hdvd3125 h1) (hdvd3125 h2)
    have h625 : 625 ∣ y - x₃ := dvd_625_sub_of_dvd_3125_pow5_sub (le_of_lt h₃y) hn3 h3125
    exact ⟨hbound_sub (lt_of_lt_of_le h₁ (le_trans h₁₂ h₂₃)) h₃y h625,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hn3, hny, h625⟩)))⟩
  · have h3125 : 3125 ∣ y ^ 5 - x₂ ^ 5 := by
      have hsub : y ^ 5 - x₂ ^ 5 = x₁ ^ 5 + x₃ ^ 5 := by omega
      rw [hsub]
      exact dvd_add (hdvd3125 h1) (hdvd3125 h3)
    have h625 : 625 ∣ y - x₂ :=
      dvd_625_sub_of_dvd_3125_pow5_sub (le_of_lt (lt_of_le_of_lt h₂₃ h₃y)) hn2 h3125
    exact ⟨hbound_sub (lt_of_lt_of_le h₁ h₁₂) (lt_of_le_of_lt h₂₃ h₃y) h625,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, hn2, hny, h625⟩))))⟩
  · have h3125 : 3125 ∣ y ^ 5 - x₁ ^ 5 := by
      have hsub : y ^ 5 - x₁ ^ 5 = x₂ ^ 5 + x₃ ^ 5 := by omega
      rw [hsub]
      exact dvd_add (hdvd3125 h2) (hdvd3125 h3)
    have h625 : 625 ∣ y - x₁ := dvd_625_sub_of_dvd_3125_pow5_sub
      (le_of_lt (lt_of_le_of_lt (le_trans h₁₂ h₂₃) h₃y)) hn1 h3125
    exact ⟨hbound_sub h₁ (lt_of_le_of_lt (le_trans h₁₂ h₂₃) h₃y) h625,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3, hn1, hny, h625⟩))))⟩

lemma primitive_ordered_descent {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (_hd : 0 < d)
    (heq : a ^ 5 + b ^ 5 + c ^ 5 = d ^ 5) :
    ∃ x₁ x₂ x₃ y : ℕ,
      0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ < y ∧
      Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 ∧
      x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y ^ 5 := by
  let g : ℕ := Nat.gcd a (Nat.gcd b (Nat.gcd c d))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgc : g ∣ c :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgd : g ∣ d :=
    dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let a' : ℕ := a / g
  let b' : ℕ := b / g
  let c' : ℕ := c / g
  let y : ℕ := d / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' hga).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' hgb).symm
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' hgc).symm
  have hd_eq : d = g * y := (Nat.mul_div_cancel' hgd).symm
  have ha'_pos : 0 < a' := Nat.pos_of_mul_pos_left (ha_eq ▸ ha)
  have hb'_pos : 0 < b' := Nat.pos_of_mul_pos_left (hb_eq ▸ hb)
  have hc'_pos : 0 < c' := Nat.pos_of_mul_pos_left (hc_eq ▸ hc)
  have heq' : a' ^ 5 + b' ^ 5 + c' ^ 5 = y ^ 5 := by
    have hg5_pos : 0 < g ^ 5 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hg5_pos
    calc g ^ 5 * (a' ^ 5 + b' ^ 5 + c' ^ 5)
        = (g * a') ^ 5 + (g * b') ^ 5 + (g * c') ^ 5 := by ring
      _ = a ^ 5 + b ^ 5 + c ^ 5 := by rw [← ha_eq, ← hb_eq, ← hc_eq]
      _ = d ^ 5 := heq
      _ = (g * y) ^ 5 := by rw [hd_eq]
      _ = g ^ 5 * y ^ 5 := by ring
  have hprim' : Nat.gcd a' (Nat.gcd b' (Nat.gcd c' y)) = 1 := by
    let h : ℕ := Nat.gcd a' (Nat.gcd b' (Nat.gcd c' y))
    have hgh_dvd : g * h ∣ g := by
      refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
      · rw [ha_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
      · rw [hb_eq]
        exact Nat.mul_dvd_mul_left g (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · rw [hc_eq]
        exact Nat.mul_dvd_mul_left g
          (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
      · rw [hd_eq]
        exact Nat.mul_dvd_mul_left g
          (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    have hh1 : h ∣ 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left hg_pos
      simpa using hgh_dvd
    exact Nat.eq_one_of_dvd_one hh1
  have hpack : ∀ u v w : ℕ, 0 < u → u ≤ v → v ≤ w →
      Nat.gcd u (Nat.gcd v (Nat.gcd w y)) = 1 → u ^ 5 + v ^ 5 + w ^ 5 = y ^ 5 →
      ∃ x₁ x₂ x₃ y' : ℕ,
        0 < x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ < y' ∧
        Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y')) = 1 ∧
        x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 = y' ^ 5 := by
    intro u v w hu huv hvw hgp heqw
    have hwy : w < y := by
      by_contra! hyw
      have hy5 : y ^ 5 ≤ w ^ 5 := Nat.pow_le_pow_left hyw 5
      have hu5 : 0 < u ^ 5 := by positivity
      omega
    exact ⟨u, v, w, y, hu, huv, hvw, hwy, hgp, heqw⟩
  have hgcd_perm : ∀ u v w : ℕ,
      (∀ e : ℕ, e ∣ u ∧ e ∣ v ∧ e ∣ w ↔ e ∣ a' ∧ e ∣ b' ∧ e ∣ c') →
      Nat.gcd u (Nat.gcd v (Nat.gcd w y)) = 1 := by
    intro u v w hiff
    apply Nat.eq_one_of_dvd_one
    rw [← hprim']
    simp only [Nat.dvd_gcd_iff]
    have h := hiff (Nat.gcd u (Nat.gcd v (Nat.gcd w y)))
    have hself : Nat.gcd u (Nat.gcd v (Nat.gcd w y)) ∣
        Nat.gcd u (Nat.gcd v (Nat.gcd w y)) := dvd_rfl
    simp only [Nat.dvd_gcd_iff] at hself
    tauto
  rcases le_total a' b' with hab | hba
  · rcases le_total b' c' with hbc | hcb
    · exact hpack a' b' c' ha'_pos hab hbc hprim' heq'
    · rcases le_total a' c' with hac | hca
      · exact hpack a' c' b' ha'_pos hac hcb (hgcd_perm _ _ _ (by intro e; tauto)) (by linarith)
      · exact hpack c' a' b' hc'_pos hca hab (hgcd_perm _ _ _ (by intro e; tauto)) (by linarith)
  · rcases le_total a' c' with hac | hca
    · exact hpack b' a' c' hb'_pos hba hac (hgcd_perm _ _ _ (by intro e; tauto)) (by linarith)
    · rcases le_total b' c' with hbc | hcb
      · exact hpack b' c' a' hb'_pos hbc hca (hgcd_perm _ _ _ (by intro e; tauto)) (by linarith)
      · exact hpack c' b' a' hc'_pos hcb hba (hgcd_perm _ _ _ (by intro e; tauto)) (by linarith)

/-- **First Case (`5`-coprime)** of `x₁⁵ + x₂⁵ + x₃⁵ = y⁵`: no primitive ordered positive
counterexample `0 < x₁ ≤ x₂ ≤ x₃ < y` with `100 < y`, `5 ∤ x₁ x₂ x₃ y`, modulo-`30` surplus and
symmetric-product divisibility, even divisibility at `{11, 41, 71, 101}`, modulo-`25` and
modulo-`11` pair cancellation, and cyclotomic prime-divisor restrictions (`q = 5 ∨ q % 5 = 1`). -/
def H1 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ,
    0 < x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ < y → 100 < y → y < x₁ + x₂ + x₃ →
    Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 →
    ¬ 5 ∣ x₁ → ¬ 5 ∣ x₂ → ¬ 5 ∣ x₃ → ¬ 5 ∣ y →
    30 ∣ (x₁ + x₂ + x₃ - y) →
    30 ∣ (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) →
    (∀ p ∈ ({11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y))) →
    (25 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 25 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 25 ∣ x₂ ^ 5 + x₃ ^ 5) →
    (11 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 11 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 11 ∣ x₂ ^ 5 + x₃ ^ 5) →
    (∀ a b q : ℕ, q.Prime → b < a → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 - b ^ 5) / (a - b) → q = 5 ∨ q % 5 = 1) →
    (∀ a b q : ℕ, q.Prime → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 + b ^ 5) / (a + b) → q = 5 ∨ q % 5 = 1) →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

/-- **Second Case (`5`-ramified)** of `x₁⁵ + x₂⁵ + x₃⁵ = y⁵`: no primitive ordered positive
counterexample `0 < x₁ ≤ x₂ ≤ x₃ < y` with `312 < y`, exact two-of-four `5`-divisibility and
5-adic Hensel `625`-divisibility on the complementary `5`-coprime pair, modulo-`30` surplus and
symmetric-product divisibility, even divisibility at `{5, 11, 41, 71, 101}`, modulo-`11` pair
cancellation, and cyclotomic prime-divisor restrictions (`q = 5 ∨ q % 5 = 1`). -/
def H2 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ,
    0 < x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ < y → 312 < y → y < x₁ + x₂ + x₃ →
    Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 →
    ((5 ∣ x₃ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₂ ∧ 625 ∣ x₁ + x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₁ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₂ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₁)) →
    30 ∣ (x₁ + x₂ + x₃ - y) →
    30 ∣ (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) →
    (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y))) →
    (11 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 11 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 11 ∣ x₂ ^ 5 + x₃ ^ 5) →
    (∀ a b q : ℕ, q.Prime → b < a → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 - b ^ 5) / (a - b) → q = 5 ∨ q % 5 = 1) →
    (∀ a b q : ℕ, q.Prime → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 + b ^ 5) / (a + b) → q = 5 ∨ q % 5 = 1) →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

theorem main : H1 → H2 → type_of% @LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three := by
  intro hFirst hSecond a b c d ha hb hc hd heq
  obtain ⟨x₁, x₂, x₃, y, h₁, h₁₂, h₂₃, h₃y, hprim, heq'⟩ :=
    primitive_ordered_descent ha hb hc hd heq
  obtain ⟨hy_lt, hdvd30_sub, hdvd30_prod⟩ :=
    surplus_pos_and_dvd_thirty h₁ (lt_of_lt_of_le h₁ h₁₂)
      (lt_of_lt_of_le h₁ (le_trans h₁₂ h₂₃)) heq'
  have heven := even_divisibility_five_primes heq'
  obtain ⟨hp25, hp11⟩ := pair_cancel_25_and_11 heq'
  by_cases hdiv5 : 5 ∣ x₁ ∨ 5 ∣ x₂ ∨ 5 ∣ x₃ ∨ 5 ∣ y
  · obtain ⟨hy312, h625_cases⟩ :=
      second_case_625_obstruction h₁ h₁₂ h₂₃ h₃y hprim heq' hdiv5
    exact hSecond x₁ x₂ x₃ y h₁ h₁₂ h₂₃ h₃y hy312 hy_lt hprim h625_cases
      hdvd30_sub hdvd30_prod heven hp11
      (fun u v q hq hvu hcop hd => euler_cyclotomic_five_sub hq hvu hcop hd)
      (fun u v q hq hcop hd => euler_cyclotomic_five_add hq hcop hd) heq'
  · push Not at hdiv5
    obtain ⟨hn1, hn2, hn3, hny⟩ := hdiv5
    have hy100 := gt_100_of_ordered_solution h₁ h₁₂ h₂₃ h₃y heq'
    have heven4 : ∀ p ∈ ({11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y)) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact heven _ (by simp)
    exact hFirst x₁ x₂ x₃ y h₁ h₁₂ h₂₃ h₃y hy100 hy_lt hprim hn1 hn2 hn3 hny
      hdvd30_sub hdvd30_prod heven4 hp25 hp11
      (fun u v q hq hvu hcop hd => euler_cyclotomic_five_sub hq hvu hcop hd)
      (fun u v q hq hcop hd => euler_cyclotomic_five_add hq hcop hd) heq'

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2
