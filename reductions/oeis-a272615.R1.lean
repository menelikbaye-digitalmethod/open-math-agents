import OMAStatements.S_oeis_a272615

/-!
# Binary block reduction for digits descending in bases 2, 3, and 4 (OEIS A272615)

Reduces `OMA.S_oeis_a272615.main` by:
1. Proving the exact binary characterization:
   `DigitsDescending 2 n → ∃ a b : ℕ, b ≤ a ∧ n = 2 ^ a - 2 ^ b`.
2. Completely verifying all `n ≤ 240` (`{0, 1, 2, 3, 4, 8, 12, 63, 240}`).
3. Splitting `n ≥ 241` into Mersenne numbers `2 ^ a - 1` (`H1`, `b = 0`) and
   shifted differences `2 ^ a - 2 ^ b` (`H2`, `1 ≤ b`).
-/

namespace OMA.R_oeis_a272615_R1

open OMA.S_oeis_a272615

private instance (b n : ℕ) : Decidable (DigitsDescending b n) :=
  inferInstanceAs (Decidable ((Nat.digits b n).reverse.Pairwise (· ≥ ·)))

private lemma all_digits_one_eq_pow_sub_one :
    ∀ m : ℕ, (∀ d ∈ Nat.digits 2 m, 1 ≤ d) → ∃ k : ℕ, m = 2 ^ k - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, by decide⟩
    · have hdig : Nat.digits 2 m = (m % 2) :: Nat.digits 2 (m / 2) :=
        Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm0)
      have hm_mod : 1 ≤ m % 2 := by
        apply hm; rw [hdig]; simp
      have hm_lt : m % 2 < 2 := Nat.mod_lt m (by decide)
      have hm1 : m % 2 = 1 := by omega
      have htail : ∀ d ∈ Nat.digits 2 (m / 2), 1 ≤ d := by
        intro d hd; apply hm; rw [hdig]; exact List.mem_cons_of_mem _ hd
      obtain ⟨k, hk⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide)) htail
      refine ⟨k + 1, ?_⟩
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hdiv : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      rw [hdiv, hm1, hk, pow_succ']
      omega

private lemma digitsDescending_two_eq_pow_sub_pow :
    ∀ n : ℕ, DigitsDescending 2 n → ∃ a b : ℕ, b ≤ a ∧ n = 2 ^ a - 2 ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨0, 0, le_rfl, by decide⟩
    · unfold DigitsDescending at hn
      rw [List.pairwise_reverse] at hn
      have hdig : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
        Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn0)
      rw [hdig, List.pairwise_cons] at hn
      rcases hn with ⟨hhead, htail⟩
      by_cases hmod : n % 2 = 0
      · have hdesc : DigitsDescending 2 (n / 2) := by
          unfold DigitsDescending
          rw [List.pairwise_reverse]
          exact htail
        obtain ⟨a, b, hba, hab⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)) hdesc
        refine ⟨a + 1, b + 1, by omega, ?_⟩
        have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        have hpow_le : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hba
        rw [hdiv, hmod, hab, pow_succ', pow_succ']
        omega
      · have hn_lt : n % 2 < 2 := Nat.mod_lt n (by decide)
        have hn1 : n % 2 = 1 := by omega
        have hall1 : ∀ d ∈ Nat.digits 2 (n / 2), 1 ≤ d := by
          intro d hd
          have := hhead d hd
          omega
        obtain ⟨k, hk⟩ := all_digits_one_eq_pow_sub_one (n / 2) hall1
        refine ⟨k + 1, 0, Nat.zero_le _, ?_⟩
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        rw [hdiv, hn1, hk, pow_succ', pow_zero]
        omega

/-- Mersenne tail (`b = 0`): no `2 ^ a - 1 ≥ 241` has descending digits in bases 3 and 4. -/
def H1 : Prop :=
  ∀ a : ℕ, 241 ≤ 2 ^ a - 1 → ¬ (DigitsDescending 3 (2 ^ a - 1) ∧ DigitsDescending 4 (2 ^ a - 1))

/-- Shifted-difference tail (`1 ≤ b`): no `2 ^ a - 2 ^ b ≥ 241` has descending digits in bases 3 and 4. -/
def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ b → b ≤ a → 241 ≤ 2 ^ a - 2 ^ b →
    ¬ (DigitsDescending 3 (2 ^ a - 2 ^ b) ∧ DigitsDescending 4 (2 ^ a - 2 ^ b))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272615.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd2, hd3, hd4⟩
    by_cases hn : n ≤ 240
    · have hfin : n ∈ (Finset.range 241).filter
          (fun m => DigitsDescending 2 m ∧ DigitsDescending 3 m ∧ DigitsDescending 4 m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd2, hd3, hd4⟩
      have heq : (Finset.range 241).filter
          (fun m => DigitsDescending 2 m ∧ DigitsDescending 3 m ∧ DigitsDescending 4 m) =
          {0, 1, 2, 3, 4, 8, 12, 63, 240} := by decide
      rw [heq] at hfin
      simpa [Finset.mem_insert, Finset.mem_singleton] using hfin
    · have hn241 : 241 ≤ n := by omega
      obtain ⟨a, b, hba, rfl⟩ := digitsDescending_two_eq_pow_sub_pow n hd2
      exfalso
      by_cases hb : b = 0
      · subst hb
        rw [pow_zero] at hn241 hd3 hd4
        exact h1 a hn241 ⟨hd3, hd4⟩
      · exact h2 a b (by omega) hba hn241 ⟨hd3, hd4⟩
  · intro hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩

end OMA.R_oeis_a272615_R1
