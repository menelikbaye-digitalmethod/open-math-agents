import OMAStatements.S_mo_315679
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Reduction `mo-315679.R1` of Zhi-Wei Sun's "Chen primes and permutations" conjecture (MO 315679)

Credit: @mwiederrecht

We prove unconditionally in Lean:
1. Exact evaluations `Nat.nth Nat.Prime i` for `i = 0, ..., 7` (`2, 3, 5, 7, 11, 13, 17, 19`).
2. **Forced fixed point (`prime_products_fixes_zero`):** Every admissible permutation `σ`
   on `Fin n` (`n ≥ 1`) necessarily fixes `0` (`σ 0 = 0`), because for every `j ≥ 1`,
   `2 * p_j - 2 = 2 * (p_j - 1) ≥ 4` is even and composite.
3. **Mod-3 non-interaction theorem (`prime_products_mod_three_obstruction`):** For primes
   `p_i, p_j ≥ 5` with `p_i % 3 ≠ p_j % 3`, `3 ∣ (p_i * p_j - 2)` and `p_i * p_j - 2 ≥ 23`,
   so `p_i * p_j - 2` is never prime. Thus primes `≡ 1 (mod 3)` and primes `≡ 2 (mod 3)`
   never pair directly.
4. **Sign-toggle theorem (`both_signs_of_fixed_1_3`):** Because `3 * 3 - 2 = 7`,
   `7 * 7 - 2 = 47`, and `3 * 7 - 2 = 19` are all prime, any admissible permutation `σ`
   on `Fin n` (`n ≥ 4`) fixing `1` (`p_1 = 3`) and `3` (`p_3 = 7`) immediately yields
   **both** an even (`sign = 1`) and an odd (`sign = -1`) admissible permutation via
   `{σ, Equiv.swap 1 3 * σ}`.
5. **Complete unconditional resolution of all small cases `n = 1, ..., 8`** (both signs
   for `n ≥ 3`), explicitly bypassing the unique `n = 7, 8` obstruction on
   `A₂ = {5, 11, 17}` via `3 ↔ 11, 5 ↔ 17` and sign toggle `7 ↔ 13`.

This reduces `OMA.S_mo_315679.main` to two completely independent, **sign-free**
half-size permutation existence problems for `n ≥ 9` along the mod-3 components:
- `H1`: Admissible permutation of `{i : Fin n // 7 < p_i ∧ p_i % 3 = 1}`.
- `H2`: Admissible permutation of `{i : Fin n // 3 < p_i ∧ p_i % 3 = 2}`.
-/

namespace OMA.R_mo_315679_R1

open OMA.S_mo_315679

/-- Sign-free permutation existence on the `1 mod 3` prime class (`p > 7`) for `n ≥ 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ σ : Equiv.Perm {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1},
      ∀ i, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime (σ i).val.val - 2)

/-- Sign-free permutation existence on the `2 mod 3` prime class (`p > 3`) for `n ≥ 9`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ σ : Equiv.Perm {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2},
      ∀ i, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime (σ i).val.val - 2)

/-! ### Part 1: Exact small prime values and basic properties of `Nat.nth Nat.Prime` -/

lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_6 : Nat.nth Nat.Prime 6 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma nth_prime_7 : Nat.nth Nat.Prime 7 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← hc]
  exact Nat.nth_count (by decide)

lemma setOf_prime_infinite : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp, by omega⟩

lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite setOf_prime_infinite k

lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono setOf_prime_infinite

/-! ### Part 2: Forced fixed point `σ 0 = 0` and mod-3 non-interaction obstruction -/

lemma prime_products_fixes_zero {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hσ : PrimeProductsMinusTwo σ) :
    σ ⟨0, hn⟩ = ⟨0, hn⟩ := by
  by_contra hne
  have hpos : 0 < (σ ⟨0, hn⟩).val := by
    by_contra h0
    apply hne
    ext; dsimp; omega
  have hgt2 : 2 < Nat.nth Nat.Prime (σ ⟨0, hn⟩).val := by
    rw [← nth_prime_0]
    exact nth_prime_strictMono hpos
  have hp := hσ ⟨0, hn⟩
  dsimp only at hp
  rw [nth_prime_0] at hp
  have h2dvd : 2 ∣ 2 * Nat.nth Nat.Prime (σ ⟨0, hn⟩).val - 2 := by
    refine ⟨Nat.nth Nat.Prime (σ ⟨0, hn⟩).val - 1, ?_⟩
    omega
  have heq2 : 2 = 2 * Nat.nth Nat.Prime (σ ⟨0, hn⟩).val - 2 :=
    ((Nat.dvd_prime hp).mp h2dvd).resolve_left (by decide)
  omega

lemma prime_products_mod_three_obstruction {p q : ℕ}
    (hp : 5 ≤ p) (hq : 5 ≤ q)
    (h1 : p % 3 = 1) (h2 : q % 3 = 2) :
    ¬ Nat.Prime (p * q - 2) := by
  intro hpr
  have hmul : (p * q) % 3 = 2 := by
    rw [Nat.mul_mod, h1, h2]
  have hge : 25 ≤ p * q := Nat.mul_le_mul hp hq
  have h3dvd : 3 ∣ p * q - 2 := by omega
  have heq3 : 3 = p * q - 2 :=
    ((Nat.dvd_prime hpr).mp h3dvd).resolve_left (by decide)
  omega

/-! ### Part 3: Sign-toggle theorem via the `{3, 7}` prime clique -/

lemma both_signs_of_fixed_1_3 {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : PrimeProductsMinusTwo σ)
    (hfix1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (hfix3 : σ ⟨3, by omega⟩ = ⟨3, by omega⟩) :
    (∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = 1 ∧ PrimeProductsMinusTwo τ) ∧
    (∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = -1 ∧ PrimeProductsMinusTwo τ) := by
  set a : Fin n := ⟨1, by omega⟩
  set b : Fin n := ⟨3, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  set τ : Equiv.Perm (Fin n) := Equiv.swap a b * σ
  have hτ : PrimeProductsMinusTwo τ := by
    intro i
    change Nat.Prime (Nat.nth Nat.Prime i.val * Nat.nth Nat.Prime (Equiv.swap a b (σ i)).val - 2)
    by_cases hi1 : i = a
    · subst hi1
      rw [hfix1, Equiv.swap_apply_left]
      dsimp only [a, b]
      rw [nth_prime_1, nth_prime_3]
      decide
    · by_cases hi3 : i = b
      · subst hi3
        rw [hfix3, Equiv.swap_apply_right]
        dsimp only [a, b]
        rw [nth_prime_3, nth_prime_1]
        decide
      · have hne1 : σ i ≠ a := fun h => hi1 (σ.injective (h.trans hfix1.symm))
        have hne3 : σ i ≠ b := fun h => hi3 (σ.injective (h.trans hfix3.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne3]
        exact hσ i
  have hsign_τ : Equiv.Perm.sign τ = -Equiv.Perm.sign σ := by
    simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · exact ⟨⟨σ, hpos, hσ⟩, ⟨τ, by rw [hsign_τ, hpos], hτ⟩⟩
  · exact ⟨⟨τ, by rw [hsign_τ, hneg]; decide, hτ⟩, ⟨σ, hneg, hσ⟩⟩

/-! ### Part 4: Complete unconditional resolution of `n = 1, ..., 8` -/

lemma small_prime_pair_ok (i j : ℕ)
    (h : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨
         (i = 5 ∧ j = 5) ∨ (i = 7 ∧ j = 7) ∨
         (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
         (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
         (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)) :
    Nat.Prime (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [nth_prime_0]; norm_num
  · rw [nth_prime_1]; norm_num
  · rw [nth_prime_2]; norm_num
  · rw [nth_prime_3]; norm_num
  · rw [nth_prime_5]; norm_num
  · rw [nth_prime_7]; norm_num
  · rw [nth_prime_1, nth_prime_2]; norm_num
  · rw [nth_prime_2, nth_prime_1]; norm_num
  · rw [nth_prime_1, nth_prime_3]; norm_num
  · rw [nth_prime_3, nth_prime_1]; norm_num
  · rw [nth_prime_2, nth_prime_4]; norm_num
  · rw [nth_prime_4, nth_prime_2]; norm_num
  · rw [nth_prime_1, nth_prime_4]; norm_num
  · rw [nth_prime_4, nth_prime_1]; norm_num
  · rw [nth_prime_2, nth_prime_6]; norm_num
  · rw [nth_prime_6, nth_prime_2]; norm_num
  · rw [nth_prime_3, nth_prime_5]; norm_num
  · rw [nth_prime_5, nth_prime_3]; norm_num

lemma small_cases_even (n : ℕ) (hn : 0 < n) (hn8 : n ≤ 8) :
    ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, map_one _, fun i => small_prime_pair_ok _ _ (by fin_cases i; decide)⟩
  · refine ⟨1, map_one _, fun i => small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨1, map_one _, fun i => small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨1, map_one _, fun i => small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨Equiv.swap 1 3 * Equiv.swap 2 4, ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  · refine ⟨Equiv.swap 1 3 * Equiv.swap 2 4, ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  · refine ⟨Equiv.swap 1 4 * Equiv.swap 2 6, ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide
  · refine ⟨Equiv.swap 1 4 * Equiv.swap 2 6, ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide

lemma small_cases_odd (n : ℕ) (hn : 2 < n) (hn8 : n ≤ 8) :
    ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ := by
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Equiv.swap 1 2, Equiv.Perm.sign_swap (by decide), fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨Equiv.swap 1 2, Equiv.Perm.sign_swap (by decide), fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨Equiv.swap 2 4, Equiv.Perm.sign_swap (by decide), fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨Equiv.swap 2 4, Equiv.Perm.sign_swap (by decide), fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
  · refine ⟨Equiv.swap 1 4 * (Equiv.swap 2 6 * Equiv.swap 3 5), ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  · refine ⟨Equiv.swap 1 4 * (Equiv.swap 2 6 * Equiv.swap 3 5), ?_, fun i =>
        small_prime_pair_ok _ _ (by fin_cases i <;> decide)⟩
    rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide

/-! ### Part 5: Disjoint mod-3 assembly and proof of `OMA.S_mo_315679.main` -/

lemma assemble_from_mod_three {n : ℕ} (hn : 9 ≤ n)
    (h1 : ∃ σ : Equiv.Perm
        {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1},
      ∀ i, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime (σ i).val.val - 2))
    (h2 : ∃ σ : Equiv.Perm
        {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2},
      ∀ i, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime (σ i).val.val - 2)) :
    (∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = 1 ∧ PrimeProductsMinusTwo τ) ∧
    (∃ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ = -1 ∧ PrimeProductsMinusTwo τ) := by
  classical
  rcases h1 with ⟨σ₁, hσ₁⟩
  rcases h2 with ⟨σ₂, hσ₂⟩
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if hi1 : 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1 then
          (σ₁ ⟨i, hi1⟩).val
        else if hi2 : 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2 then
          (σ₂ ⟨i, hi2⟩).val
        else i
      invFun := fun j =>
        if hj1 : 7 < Nat.nth Nat.Prime j.val ∧ Nat.nth Nat.Prime j.val % 3 = 1 then
          (σ₁.symm ⟨j, hj1⟩).val
        else if hj2 : 3 < Nat.nth Nat.Prime j.val ∧ Nat.nth Nat.Prime j.val % 3 = 2 then
          (σ₂.symm ⟨j, hj2⟩).val
        else j
      left_inv := fun i => by
        dsimp only
        by_cases hi1 : 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1
        · rw [dif_pos hi1]
          have hmem := (σ₁ ⟨i, hi1⟩).property
          rw [dif_pos hmem]
          exact congrArg Subtype.val (Equiv.symm_apply_apply σ₁ ⟨i, hi1⟩)
        · rw [dif_neg hi1]
          by_cases hi2 : 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2
          · rw [dif_pos hi2]
            have hmem := (σ₂ ⟨i, hi2⟩).property
            have hnot1 : ¬ (7 < Nat.nth Nat.Prime (σ₂ ⟨i, hi2⟩).val.val ∧
                Nat.nth Nat.Prime (σ₂ ⟨i, hi2⟩).val.val % 3 = 1) := by omega
            rw [dif_neg hnot1, dif_pos hmem]
            exact congrArg Subtype.val (Equiv.symm_apply_apply σ₂ ⟨i, hi2⟩)
          · rw [dif_neg hi2, dif_neg hi1, dif_neg hi2]
      right_inv := fun j => by
        dsimp only
        by_cases hj1 : 7 < Nat.nth Nat.Prime j.val ∧ Nat.nth Nat.Prime j.val % 3 = 1
        · rw [dif_pos hj1]
          have hmem := (σ₁.symm ⟨j, hj1⟩).property
          rw [dif_pos hmem]
          exact congrArg Subtype.val (Equiv.apply_symm_apply σ₁ ⟨j, hj1⟩)
        · rw [dif_neg hj1]
          by_cases hj2 : 3 < Nat.nth Nat.Prime j.val ∧ Nat.nth Nat.Prime j.val % 3 = 2
          · rw [dif_pos hj2]
            have hmem := (σ₂.symm ⟨j, hj2⟩).property
            have hnot1 : ¬ (7 < Nat.nth Nat.Prime (σ₂.symm ⟨j, hj2⟩).val.val ∧
                Nat.nth Nat.Prime (σ₂.symm ⟨j, hj2⟩).val.val % 3 = 1) := by omega
            rw [dif_neg hnot1, dif_pos hmem]
            exact congrArg Subtype.val (Equiv.apply_symm_apply σ₂ ⟨j, hj2⟩)
          · rw [dif_neg hj2, dif_neg hj1, dif_neg hj2] }
  have hσ : PrimeProductsMinusTwo σ := by
    intro i
    dsimp only [σ, Equiv.coe_fn_mk]
    by_cases hi1 : 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1
    · rw [dif_pos hi1]
      exact hσ₁ ⟨i, hi1⟩
    · rw [dif_neg hi1]
      by_cases hi2 : 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2
      · rw [dif_pos hi2]
        exact hσ₂ ⟨i, hi2⟩
      · rw [dif_neg hi2]
        have hlt4 : i.val < 4 := by
          by_contra hge4
          have hgt7 : 7 < Nat.nth Nat.Prime i.val := by
            rw [← nth_prime_3]
            exact nth_prime_strictMono (by omega)
          have hpr := nth_prime_prime i.val
          have hne3 : Nat.nth Nat.Prime i.val % 3 ≠ 0 := by
            intro h0
            have h3dvd : 3 ∣ Nat.nth Nat.Prime i.val := Nat.dvd_of_mod_eq_zero h0
            have heq3 : 3 = Nat.nth Nat.Prime i.val :=
              ((Nat.dvd_prime hpr).mp h3dvd).resolve_left (by decide)
            omega
          have hmod : Nat.nth Nat.Prime i.val % 3 = 1 ∨ Nat.nth Nat.Prime i.val % 3 = 2 := by omega
          rcases hmod with hm1 | hm2
          · exact hi1 ⟨hgt7, hm1⟩
          · exact hi2 ⟨by omega, hm2⟩
        have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
        rcases hcases with h0 | h1' | h2' | h3'
        · rw [h0, nth_prime_0]; decide
        · rw [h1', nth_prime_1]; decide
        · exfalso; apply hi2; rw [h2', nth_prime_2]; decide
        · rw [h3', nth_prime_3]; decide
  have hfix1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    dsimp only [σ, Equiv.coe_fn_mk]
    have hnot1 : ¬ (7 < Nat.nth Nat.Prime 1 ∧ Nat.nth Nat.Prime 1 % 3 = 1) := by
      rw [nth_prime_1]; omega
    have hnot2 : ¬ (3 < Nat.nth Nat.Prime 1 ∧ Nat.nth Nat.Prime 1 % 3 = 2) := by
      rw [nth_prime_1]; omega
    rw [dif_neg hnot1, dif_neg hnot2]
  have hfix3 : σ ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
    dsimp only [σ, Equiv.coe_fn_mk]
    have hnot1 : ¬ (7 < Nat.nth Nat.Prime 3 ∧ Nat.nth Nat.Prime 3 % 3 = 1) := by
      rw [nth_prime_3]; omega
    have hnot2 : ¬ (3 < Nat.nth Nat.Prime 3 ∧ Nat.nth Nat.Prime 3 % 3 = 2) := by
      rw [nth_prime_3]; omega
    rw [dif_neg hnot1, dif_neg hnot2]
  exact both_signs_of_fixed_1_3 (by omega) σ hσ hfix1 hfix3

theorem main : H1 → H2 → type_of% @OMA.S_mo_315679.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases hn9 : 9 ≤ n
    · exact (assemble_from_mod_three hn9 (h1 n hn9) (h2 n hn9)).1
    · exact small_cases_even n hn (by omega)
  · intro n hn
    by_cases hn9 : 9 ≤ n
    · exact (assemble_from_mod_three hn9 (h1 n hn9) (h2 n hn9)).2
    · exact small_cases_odd n hn (by omega)

end OMA.R_mo_315679_R1
