import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1

/-!
The binary component supplies 41 and the square of 5 supplies 13. The case
split uses the exponents of 13 and 41. When both are one, their components
force a repeated 7. Removing these known factors from the Euler product
gives a different lower bound on the remaining factors in each case.
At binary exponent ten the corresponding valuation budgets give incompatible
upper bounds. The next exponent allowed by the residue is thirty.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 5 = 2 → 13 ∣ n →
    5 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q ^ n.factorization q) →
    41 ∣ n → 3 ≤ n.factorization 13 →
    (43264 / 23079 : ℚ) ≤
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({13, 41} : Finset ℕ),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    30 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 5 = 2 → 13 ∣ n →
    5 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q ^ n.factorization q) →
    41 ∣ n → n.factorization 13 = 1 → 2 ≤ n.factorization 41 →
    (10496 / 5887 : ℚ) ≤
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({13, 41} : Finset ℕ),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    30 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (20 / 13 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    n.factorization 5 = 2 → 13 ∣ n →
    5 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n →
    (∀ q ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + q ^ n.factorization q) →
    41 ∣ n → n.factorization 13 = 1 → n.factorization 41 = 1 → 3 ≤ n.factorization 7 →
    (224 / 129 : ℚ) ≤
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({7, 13, 41} : Finset ℕ),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    30 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

lemma seed_dvd_component {z d e : ℕ} (h : e % (2 * d) = d) :
    1 + z ^ d ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = d * (2 * t + 1) := ⟨e / (2 * d), by
    have he := Nat.div_add_mod e (2 * d)
    rw [h] at he
    linarith⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ d) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

lemma component_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hp

lemma two_components_dvd_two_mul {n p q u v : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hu : u ∣ 1 + p ^ n.factorization p) (hv : v ∣ 1 + q ^ n.factorization q) :
    u * v ∣ 2 * n := by
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  let C : ℕ → ℕ := fun z => 1 + z ^ n.factorization z
  have hprod : (∏ z ∈ ({p, q} : Finset ℕ), C z) ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ C hsub
  rw [Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hprod
  exact (mul_dvd_mul hu hv).trans hprod

/-- The residues force both 13 and 41. If their exponents are one, their factors
in the unitary divisor sum each supply a factor of 7. -/
theorem seed_41_13_collision {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 20 = 10) (hb : n.factorization 5 % 4 = 2) :
    13 ∣ n ∧ 41 ∣ n ∧ (13 ^ 2 ∣ n ∨ 41 ^ 2 ∣ n ∨ 7 ^ 2 ∣ n) := by
  have hn0 := hn.2.ne'
  have hp2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hp5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have haSeed : 1 + 2 ^ 10 ∣ 1 + 2 ^ n.factorization 2 :=
    seed_dvd_component (by simpa using ha)
  have hbSeed : 1 + 5 ^ 2 ∣ 1 + 5 ^ n.factorization 5 :=
    seed_dvd_component (by simpa using hb)
  have h13 : 13 ∣ n := (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left
    ((by norm_num : 13 ∣ 1 + 5 ^ 2).trans
      (hbSeed.trans (component_dvd_two_mul hn hp5)))
  have h41 : 41 ∣ n := (by decide : Nat.Coprime 41 2).dvd_of_dvd_mul_left
    ((by norm_num : 41 ∣ 1 + 2 ^ 10).trans
      (haSeed.trans (component_dvd_two_mul hn hp2)))
  refine ⟨h13, h41, ?_⟩
  by_cases h13sq : 13 ^ 2 ∣ n
  · exact Or.inl h13sq
  by_cases h41sq : 41 ^ 2 ∣ n
  · exact Or.inr (Or.inl h41sq)
  have h13p : Nat.Prime 13 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h13e : n.factorization 13 = 1 := by
    have hlo := (h13p.dvd_iff_one_le_factorization hn0).mp h13
    have hhi := mt (h13p.pow_dvd_iff_le_factorization hn0).mpr h13sq
    omega
  have h41e : n.factorization 41 = 1 := by
    have hlo := (h41p.dvd_iff_one_le_factorization hn0).mp h41
    have hhi := mt (h41p.pow_dvd_iff_le_factorization hn0).mpr h41sq
    omega
  have h49 : 7 * 7 ∣ 2 * n := two_components_dvd_two_mul hn
    (Nat.mem_primeFactors.mpr ⟨h13p, h13, hn0⟩)
    (Nat.mem_primeFactors.mpr ⟨h41p, h41, hn0⟩) (by decide)
    (by rw [h13e]; norm_num) (by rw [h41e]; norm_num)
  exact Or.inr (Or.inr ((by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left
    (by simpa only [pow_two] using h49)))

/-- When the exponent of 5 is exactly two, the same branch forces at least
three factors of 7. Exponent two for 7 would give two sources of 25. -/
theorem seed_41_13_collision_five_exact {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 20 = 10) (hb : n.factorization 5 = 2) :
    13 ^ 2 ∣ n ∨ 41 ^ 2 ∣ n ∨ 7 ^ 3 ∣ n := by
  obtain ⟨_, _, h13 | h41 | h7⟩ := seed_41_13_collision hn ha (by omega)
  · exact Or.inl h13
  · exact Or.inr (Or.inl h41)
  by_cases h7cube : 7 ^ 3 ∣ n
  · exact Or.inr (Or.inr h7cube)
  have hn0 := hn.2.ne'
  have h7p : Nat.Prime 7 := by norm_num
  have h7e : n.factorization 7 = 2 := by
    have hlo := (h7p.pow_dvd_iff_le_factorization hn0).mp h7
    have hhi := mt (h7p.pow_dvd_iff_le_factorization hn0).mpr h7cube
    omega
  have hp2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hp7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h7p, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have haSeed : 1 + 2 ^ 10 ∣ 1 + 2 ^ n.factorization 2 :=
    seed_dvd_component (by simpa using ha)
  have h625 : 25 * 25 ∣ 2 * n := two_components_dvd_two_mul hn hp2 hp7 (by decide)
    ((by norm_num : 25 ∣ 1 + 2 ^ 10).trans haSeed) (by rw [h7e]; norm_num)
  have h5pow : 5 ^ 4 ∣ n := (by decide : Nat.Coprime (5 ^ 4) 2).dvd_of_dvd_mul_left
    (by simpa using h625)
  have h5p : Nat.Prime 5 := by norm_num
  have h5lo := (h5p.pow_dvd_iff_le_factorization hn0).mp h5pow
  omega


/-- Raising an exponent decreases its factor in the abundancy product. -/
lemma euler_factor_le {p e d : ℕ} (hp : 1 ≤ p) (hd : d ≤ e) :
    (1 : ℚ) + ((p : ℚ) ^ e)⁻¹ ≤ 1 + ((p : ℚ) ^ d)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans_le hp'
  apply add_le_add_right
  exact (inv_le_inv₀ (pow_pos hp0 _) (pow_pos hp0 _)).mpr (pow_le_pow_right₀ hp' hd)

/-- Remove a set of known odd components and bound their factors using exponent lower bounds. -/
lemma residual_euler_bound {n : ℕ} (ha : 10 ≤ padicValNat 2 n)
    (hb : n.factorization 5 = 2)
    (eq : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2)
    {K : Finset ℕ} {e : ℕ → ℕ} (sub : K ⊆ (n.primeFactors.erase 2).erase 5)
    (low : ∀ p ∈ K, e p ≤ n.factorization p) :
    2 / (((1 : ℚ) + ((2 : ℚ) ^ 10)⁻¹) * (1 + ((5 : ℚ) ^ 2)⁻¹) *
      (∏ p ∈ K, (1 + ((p : ℚ) ^ e p)⁻¹))) ≤
        ∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ K, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  let S := (n.primeFactors.erase 2).erase 5
  let F (p : ℕ) := (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹
  let G (p : ℕ) := (1 : ℚ) + ((p : ℚ) ^ e p)⁻¹
  let A := ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * F 5
  let B := ((1 : ℚ) + ((2 : ℚ) ^ 10)⁻¹) * (1 + ((5 : ℚ) ^ 2)⁻¹)
  let T := ∏ p ∈ S \ K, F p
  have hA : A ≤ B := by
    change ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (1 + ((5 : ℚ) ^ n.factorization 5)⁻¹) ≤ B
    rw [hb]
    exact mul_le_mul_of_nonneg_right (euler_factor_le (by decide : 1 ≤ 2) ha) (by positivity)
  have hK : (∏ p ∈ K, F p) ≤ ∏ p ∈ K, G p := by
    apply Finset.prod_le_prod (fun p _ => by dsimp [F]; positivity)
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (sub hp)))
    exact euler_factor_le (by have := prime.two_le; omega) (low p hp)
  have hsplit : T * (∏ p ∈ K, F p) = ∏ p ∈ S, F p := Finset.prod_sdiff sub
  have hB : 0 < B * ∏ p ∈ K, G p := mul_pos (by dsimp [B]; positivity)
    (Finset.prod_pos (fun p _ => by dsimp [G]; positivity))
  change 2 / (B * ∏ p ∈ K, G p) ≤ T
  apply (div_le_iff₀ hB).mpr
  calc
    (2 : ℚ) = A * (∏ p ∈ S, F p) := eq.symm
    _ = (A * ∏ p ∈ K, F p) * T := by rw [← hsplit]; ring
    _ ≤ (B * ∏ p ∈ K, G p) * T := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul hA hK (Finset.prod_nonneg (fun p _ => by dsimp [F]; positivity))
          (by dsimp [B]; positivity)
      · exact Finset.prod_nonneg (fun p _ => by dsimp [F]; positivity)
    _ = _ := mul_comm _ _

private theorem ten_caps {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 10) (h5 : 5 ∣ n)
    (hno : ∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p) :
    (({13, 41} : Finset ℕ) ⊆ (n.primeFactors.erase 2).erase 5 →
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({13, 41} : Finset ℕ),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤ 2304 / 1309) ∧
    (({7, 13, 41} : Finset ℕ) ⊆ (n.primeFactors.erase 2).erase 5 →
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({7, 13, 41} : Finset ℕ),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤ 165888 / 98923) := by
  /- The exponent of 2 supplied by the component associated with p. -/
  let ten_weight (n p : ℕ) : ℕ := (1 + p ^ n.factorization p).factorization 2

  have ten_weight_pos {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
      0 < ten_weight n p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hpodd := (Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne
    have hpow : Odd (p ^ n.factorization p) := hpodd.pow
    have hdiv : 2 ∣ 1 + p ^ n.factorization p :=
      even_iff_two_dvd.mp (odd_one.add_odd hpow)
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hdiv

  /- The product identity supplies eleven factors of 2. Every removed odd prime
  already uses at least one of them. -/
  have ten_remaining_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : padicValNat 2 n = 10) {K : Finset ℕ} (hK : K ⊆ n.primeFactors.erase 2) :
      (∑ p ∈ (n.primeFactors.erase 2) \ K, ten_weight n p) + K.card ≤ 11 := by
    have balance := congrArg (fun m : ℕ => m.factorization 2)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 at balance
    rw [Nat.factorization_prod_apply (fun p _ => by positivity),
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_same,
      Nat.factorization_def n Nat.prime_two, ha] at balance
    have total : (∑ p ∈ n.primeFactors, ten_weight n p) = 11 := balance
    have oddTotal : (∑ p ∈ n.primeFactors.erase 2, ten_weight n p) ≤ 11 := by
      calc
        _ ≤ ∑ p ∈ n.primeFactors, ten_weight n p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = 11 := total
    have used : K.card ≤ ∑ p ∈ K, ten_weight n p := by
      calc
        K.card = ∑ p ∈ K, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ K, ten_weight n p :=
          Finset.sum_le_sum (fun p hp => ten_weight_pos (hK hp))
    calc
      _ ≤ (∑ p ∈ (n.primeFactors.erase 2) \ K, ten_weight n p) +
          (∑ p ∈ K, ten_weight n p) := Nat.add_le_add_left used _
      _ = ∑ p ∈ n.primeFactors.erase 2, ten_weight n p := Finset.sum_sdiff hK
      _ ≤ 11 := oddTotal

  let tenWeight (p e : ℕ) : ℕ := (1 + p ^ e).factorization 2

  let tenFactor (p e : ℕ) : ℚ := 1 + ((p : ℚ) ^ e)⁻¹

  let tenBase : ℚ := 24 / 23

  let tenExtra (p : ℕ) : ℚ :=
    if p = 3 then tenFactor 3 1 / tenBase ^ 2 else
    if p = 7 then tenFactor 7 1 / tenBase ^ 3 else
    if p = 11 then tenFactor 11 1 / tenBase ^ 2 else
    if p = 17 then tenFactor 17 1 / tenBase else 1

  have ten_weight_eq {x k : ℕ} (hx : x ≠ 0) (hd : 2 ^ k ∣ x)
      (hnd : ¬ 2 ^ (k + 1) ∣ x) : x.factorization 2 = k := by
    have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hd
    have hhi := mt (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr hnd
    omega

  have ten_extra_ge_one (p : ℕ) : 1 ≤ tenExtra p := by
    dsimp only [tenExtra]
    split_ifs <;> norm_num [tenFactor, tenBase]

  have ten_special_factor {p e k : ℕ} (hp : p.Prime) (he : 1 ≤ e)
      (hpos : 1 ≤ tenWeight p e) (hw : tenWeight p 1 = k)
      (hb : tenFactor p 2 ≤ tenBase * (tenFactor p 1 / tenBase ^ k)) :
      tenFactor p e ≤ tenBase ^ tenWeight p e * (tenFactor p 1 / tenBase ^ k) := by
    by_cases h : e = 1
    · subst e
      rw [hw, mul_comm, div_mul_cancel₀ _ (by norm_num [tenBase])]
    have hw' : tenBase ≤ tenBase ^ tenWeight p e := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num [tenBase] : 1 ≤ tenBase) hpos)
    calc
      tenFactor p e ≤ tenFactor p 2 := euler_factor_le (by have := hp.two_le; omega) (by omega)
      _ ≤ tenBase * (tenFactor p 1 / tenBase ^ k) := hb
      _ ≤ _ := mul_le_mul_of_nonneg_right hw' (by dsimp only [tenFactor, tenBase]; positivity)

  have ten_factor_le_base_pow {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
      (h5 : p ≠ 5) (h13 : p ≠ 13) (he : 1 ≤ e) (hwpos : 1 ≤ tenWeight p e)
      (hno : ¬ 5 ∣ 1 + p ^ e) :
      tenFactor p e ≤ tenBase ^ tenWeight p e * tenExtra p := by
    by_cases h3 : p = 3
    · subst p
      simp only [tenExtra, if_true]
      apply ten_special_factor hp he hwpos
      · apply ten_weight_eq <;> decide
      · norm_num [tenBase, tenFactor]
    by_cases h7 : p = 7
    · subst p
      simp only [tenExtra, show (7 : ℕ) ≠ 3 by decide, if_false, if_true]
      apply ten_special_factor hp he hwpos
      · apply ten_weight_eq <;> decide
      · norm_num [tenBase, tenFactor]
    by_cases h11 : p = 11
    · subst p
      simp only [tenExtra, show (11 : ℕ) ≠ 3 by decide, show (11 : ℕ) ≠ 7 by decide,
        if_false, if_true]
      apply ten_special_factor hp he hwpos
      · apply ten_weight_eq <;> decide
      · norm_num [tenBase, tenFactor]
    by_cases h17 : p = 17
    · subst p
      simp only [tenExtra, show (17 : ℕ) ≠ 3 by decide, show (17 : ℕ) ≠ 7 by decide,
        show (17 : ℕ) ≠ 11 by decide, if_false, if_true]
      have h := ten_special_factor hp he hwpos (k := 1)
        (by apply ten_weight_eq <;> decide) (by norm_num [tenBase, tenFactor])
      simpa only [pow_one] using h
    simp only [tenExtra, h3, h7, h11, h17, if_false, mul_one]
    have hw : tenBase ≤ tenBase ^ tenWeight p e := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num [tenBase] : 1 ≤ tenBase) hwpos)
    apply le_trans ?_ hw
    by_cases h19 : p = 19
    · subst p
      have hne : e ≠ 1 := by
        intro heq
        exact hno (by rw [heq]; decide)
      exact (euler_factor_le (by decide : 1 ≤ 19) (by omega : 2 ≤ e)).trans
        (by norm_num [tenBase, tenFactor] : tenFactor 19 2 ≤ tenBase)
    have h23 : 23 ≤ p := by
      by_contra! hn
      have hlo := hp.two_le
      interval_cases p <;> (first | omega | norm_num at hp)
    have hq : (23 : ℚ) ≤ p := by exact_mod_cast h23
    have h0 : (0 : ℚ) < p := by linarith
    have hi : ((p : ℚ)⁻¹) ≤ (23 : ℚ)⁻¹ :=
      (inv_le_inv₀ h0 (by norm_num)).mpr hq
    calc
      tenFactor p e ≤ tenFactor p 1 := euler_factor_le (by omega) he
      _ ≤ tenBase := by
        simp only [tenFactor, pow_one]
        norm_num [tenBase] at hi ⊢
        linarith

  have ten_residual_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : padicValNat 2 n = 10) (h5 : 5 ∣ n) {K : Finset ℕ}
      (sub : K ⊆ (n.primeFactors.erase 2).erase 5) :
      (∑ p ∈ ((n.primeFactors.erase 2).erase 5) \ K, tenWeight p (n.factorization p))
        + K.card ≤ 10 := by
    let P := n.primeFactors.erase 2
    have m5 : 5 ∈ P := Finset.mem_erase.mpr
      ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn.2.ne'⟩⟩
    have h5K : 5 ∉ K := fun hm => (Finset.mem_erase.mp (sub hm)).1 rfl
    have hsub : insert 5 K ⊆ P :=
      Finset.insert_subset m5 (fun _ hm => Finset.mem_of_mem_erase (sub hm))
    have heq : P \ insert 5 K = P.erase 5 \ K := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    have h := ten_remaining_weight hn ha hsub
    rw [heq, Finset.card_insert_of_notMem h5K] at h
    change (∑ p ∈ P.erase 5 \ K, ten_weight n p) + K.card ≤ 10
    omega

  have ten_residual_product {n : ℕ} {S E : Finset ℕ} {B : ℕ}
      (hsub : S ⊆ (n.primeFactors.erase 2).erase 5)
      (h13 : 13 ∉ S)
      (hno : ∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p)
      (hw : (∑ p ∈ S, tenWeight p (n.factorization p)) ≤ B)
      (hsupp : ∀ p ∈ S, p ∉ E → tenExtra p = 1) :
      (∏ p ∈ S, tenFactor p (n.factorization p)) ≤ tenBase ^ B * ∏ p ∈ E, tenExtra p := by
    have hpos : ∀ p : ℕ, 0 ≤ tenExtra p := fun p => zero_le_one.trans (ten_extra_ge_one p)
    have hextra : (∏ p ∈ S, tenExtra p) ≤ ∏ p ∈ E, tenExtra p := by
      calc
        _ ≤ ∏ p ∈ S ∩ E, tenExtra p := by
          refine Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_left
            (fun p _ => hpos p) ?_
          intro p hp hnot
          exact (hsupp p hp (fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩))).le
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p _ => hpos p) (fun p _ _ => ten_extra_ge_one p)
    calc
      (∏ p ∈ S, tenFactor p (n.factorization p)) ≤
          ∏ p ∈ S, tenBase ^ tenWeight p (n.factorization p) * tenExtra p := by
        refine Finset.prod_le_prod (fun p _ => by dsimp only [tenFactor]; positivity) ?_
        intro p hp
        obtain ⟨h5, hm⟩ := Finset.mem_erase.mp (hsub hp)
        obtain ⟨h2, hprimeFacts⟩ := Finset.mem_erase.mp hm
        obtain ⟨prime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hprimeFacts
        exact ten_factor_le_base_pow prime h2 h5 (fun eq => h13 (eq ▸ hp))
          ((prime.dvd_iff_one_le_factorization hn0).mp hdvd) (ten_weight_pos hm) (hno p hm)
      _ = tenBase ^ (∑ p ∈ S, tenWeight p (n.factorization p)) * ∏ p ∈ S, tenExtra p := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num [tenBase]) hw) hextra
        (Finset.prod_nonneg (fun p _ => hpos p)) (by dsimp only [tenBase]; positivity)

  have ten_pair_cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : padicValNat 2 n = 10) (h5 : 5 ∣ n)
      (hno : ∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p)
      (sub : ({13, 41} : Finset ℕ) ⊆ (n.primeFactors.erase 2).erase 5) :
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({13, 41} : Finset ℕ),
        tenFactor p (n.factorization p)) ≤ 2304 / 1309 := by
    have hw := ten_residual_weight hn ha h5 sub
    have hw' : (∑ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({13, 41} : Finset ℕ),
        tenWeight p (n.factorization p)) ≤ 8 := by
      have hcard : ({13, 41} : Finset ℕ).card = 2 := by decide
      omega
    have h := ten_residual_product (E := ({3, 7, 11, 17} : Finset ℕ))
      Finset.sdiff_subset (by simp) hno hw' (by
        intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [tenExtra, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2])
    convert h using 1
    norm_num [tenBase, tenExtra, tenFactor,
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({7, 11, 17} : Finset ℕ)),
      Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      Finset.prod_pair (by decide : (11 : ℕ) ≠ 17)]

  have ten_triple_cap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (ha : padicValNat 2 n = 10) (h5 : 5 ∣ n)
      (hno : ∀ p ∈ n.primeFactors.erase 2, ¬ 5 ∣ 1 + p ^ n.factorization p)
      (sub : ({7, 13, 41} : Finset ℕ) ⊆ (n.primeFactors.erase 2).erase 5) :
      (∏ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({7, 13, 41} : Finset ℕ),
        tenFactor p (n.factorization p)) ≤ 165888 / 98923 := by
    have hw := ten_residual_weight hn ha h5 sub
    have hw' : (∑ p ∈ ((n.primeFactors.erase 2).erase 5) \ ({7, 13, 41} : Finset ℕ),
        tenWeight p (n.factorization p)) ≤ 7 := by
      have hcard : ({7, 13, 41} : Finset ℕ).card = 3 := by decide
      omega
    have h := ten_residual_product (E := ({3, 11, 17} : Finset ℕ))
      Finset.sdiff_subset (by simp) hno hw' (by
        intro p hm hp
        have hp7 := (Finset.mem_sdiff.mp hm).2
        have h7 : p ≠ 7 := by
          intro eq
          exact hp7 (by simp [eq])
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [tenExtra, hp.1, h7, hp.2.1, hp.2.2])
    convert h using 1
    norm_num [tenBase, tenExtra, tenFactor,
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      Finset.prod_pair (by decide : (11 : ℕ) ≠ 17)]
  exact ⟨ten_pair_cap hn ha h5 hno, ten_triple_cap hn ha h5 hno⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns ha h5 he hseed hprod hsubset hcard hweight h5exact _ ha5 ha25 hno
  let S := (n.primeFactors.erase 2).erase 5
  let F (p : ℕ) := (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹
  have ha20 : padicValNat 2 n % 20 = 10 := by
    have h4 : padicValNat 2 n % 20 % 4 = 2 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 20)]
    have h5mod : padicValNat 2 n % 20 % 5 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20)]
      exact Nat.mod_eq_zero_of_dvd ha5
    omega
  have ha10 : 10 ≤ padicValNat 2 n := by omega
  have geThirty (impossibleAtTen : padicValNat 2 n = 10 → False) :
      30 ≤ padicValNat 2 n := by
    by_contra! halt
    exact impossibleAtTen (by omega)
  have he20 : n.factorization 2 % 20 = 10 := by rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨h13, h41, _⟩ := seed_41_13_collision hn he20 (by omega)
  have hn0 := hn.2.ne'
  have p13 : Nat.Prime 13 := by norm_num
  have p41 : Nat.Prime 41 := by norm_num
  have e13pos := (p13.dvd_iff_one_le_factorization hn0).mp h13
  have e41pos := (p41.dvd_iff_one_le_factorization hn0).mp h41
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2) (h5 : p ≠ 5) : p ∈ S :=
    Finset.mem_erase.mpr ⟨h5, Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩⟩⟩
  have m13 := mem 13 p13 h13 (by decide) (by decide)
  have m41 := mem 41 p41 h41 (by decide) (by decide)
  have sub : ({13, 41} : Finset ℕ) ⊆ S :=
    Finset.insert_subset m13 (Finset.singleton_subset_iff.mpr m41)
  have h13not2 : n.factorization 13 ≠ 2 := by
    intro eq
    exact hno 13 (Finset.mem_of_mem_erase m13) (by rw [eq]; norm_num)
  by_cases h13large : 3 ≤ n.factorization 13
  · have lower : ∀ p ∈ ({13, 41} : Finset ℕ),
        (if p = 13 then 3 else 1) ≤ n.factorization p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simpa using h13large
      · simpa using e41pos
    have res : (43264 / 23079 : ℚ) ≤ ∏ p ∈ S \ ({13, 41} : Finset ℕ), F p := by
      convert residual_euler_bound ha10 h5exact hprod sub lower using 1
      norm_num [Finset.prod_pair (by decide : (13 : ℕ) ≠ 41)]
    have ha30 := geThirty (fun hten =>
      (by norm_num : ¬ (43264 / 23079 : ℚ) ≤ 2304 / 1309)
        (res.trans ((ten_caps hn hten h5 hno).1 sub)))
    exact (hA n hn hns ha h5 he hseed hprod hsubset hcard hweight
      h5exact h13 ha5 ha25 hno h41 h13large res ha30).trans (le_max_left _ _)
  have e13one : n.factorization 13 = 1 := by omega
  by_cases h41large : 2 ≤ n.factorization 41
  · have lower : ∀ p ∈ ({13, 41} : Finset ℕ),
        (if p = 41 then 2 else 1) ≤ n.factorization p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simpa using e13pos
      · simpa using h41large
    have res : (10496 / 5887 : ℚ) ≤ ∏ p ∈ S \ ({13, 41} : Finset ℕ), F p := by
      convert residual_euler_bound ha10 h5exact hprod sub lower using 1
      norm_num [Finset.prod_pair (by decide : (13 : ℕ) ≠ 41)]
    have ha30 := geThirty (fun hten =>
      (by norm_num : ¬ (10496 / 5887 : ℚ) ≤ 2304 / 1309)
        (res.trans ((ten_caps hn hten h5 hno).1 sub)))
    exact (hB n hn hns ha h5 he hseed hprod hsubset hcard hweight
      h5exact h13 ha5 ha25 hno h41 e13one h41large res ha30).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  have e41one : n.factorization 41 = 1 := by omega
  have cube : 7 ^ 3 ∣ n := by
    rcases seed_41_13_collision_five_exact hn he20 h5exact with h | h | h
    · have lo := (p13.pow_dvd_iff_le_factorization hn0).mp h
      omega
    · have lo := (p41.pow_dvd_iff_le_factorization hn0).mp h
      omega
    · exact h
  have p7 : Nat.Prime 7 := by norm_num
  have e7 : 3 ≤ n.factorization 7 := (p7.pow_dvd_iff_le_factorization hn0).mp cube
  have h7 : 7 ∣ n := (p7.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have sub7 : ({7, 13, 41} : Finset ℕ) ⊆ S :=
    Finset.insert_subset (mem 7 p7 h7 (by decide) (by decide)) sub
  have lower : ∀ p ∈ ({7, 13, 41} : Finset ℕ),
      (if p = 7 then 3 else 1) ≤ n.factorization p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa using e7
    · simpa using e13pos
    · simpa using e41pos
  have res : (224 / 129 : ℚ) ≤ ∏ p ∈ S \ ({7, 13, 41} : Finset ℕ), F p := by
    convert residual_euler_bound ha10 h5exact hprod sub7 lower using 1
    norm_num [Finset.prod_insert (by decide : (7 : ℕ) ∉ ({13, 41} : Finset ℕ)),
      Finset.prod_pair (by decide : (13 : ℕ) ≠ 41)]
  have ha30 := geThirty (fun hten =>
    (by norm_num : ¬ (224 / 129 : ℚ) ≤ 165888 / 98923)
      (res.trans ((ten_caps hn hten h5 hno).2 sub7)))
  exact (hC n hn hns ha h5 he hseed hprod hsubset hcard hweight
    h5exact h13 ha5 ha25 hno h41 e13one e41one e7 res ha30).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H3_R1_H1_R1
