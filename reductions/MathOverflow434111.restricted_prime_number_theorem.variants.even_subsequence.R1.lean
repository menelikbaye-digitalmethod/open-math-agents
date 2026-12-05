import FormalConjectures.Mathoverflow.«434111»
import Mathlib.Data.Nat.Prime.Nth

/-! Reduce the even-subsequence conjecture to prime counts in the two nonzero classes modulo 3. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1

open Filter Asymptotics MathOverflow434111

private theorem five_le_sum (k : ℕ) (hk : 1 ≤ k) : 5 ≤ S (2 * k) := by
  have hsubset : Finset.range 2 ⊆ Finset.range (2 * k) :=
    Finset.range_subset_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := Nat.nth Nat.Prime) hsubset
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] at hsum
  exact hsum

private theorem prime_residue {k : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime (S (2 * k))) :
    S (2 * k) % 3 = 1 ∨ S (2 * k) % 3 = 2 := by
  have hdiv : ¬ 3 ∣ S (2 * k) := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h
    · omega
    · have := five_le_sum k hk
      omega
  have hmod := Nat.mod_lt (S (2 * k)) (by decide : 0 < 3)
  rw [Nat.dvd_iff_mod_eq_zero] at hdiv
  omega

private theorem card_split (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k)))).card =
      ((Finset.Icc 1 m).filter
        (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 1)).card +
      ((Finset.Icc 1 m).filter
        (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 2)).card := by
  let a := (Finset.Icc 1 m).filter
    (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 1)
  let b := (Finset.Icc 1 m).filter
    (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 2)
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro k ha hb
    have h₁ := (Finset.mem_filter.mp ha).2.2
    have h₂ := (Finset.mem_filter.mp hb).2.2
    omega
  have hu : (Finset.Icc 1 m).filter (fun k => Nat.Prime (S (2 * k))) = a ∪ b := by
    ext k
    simp only [a, b, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hk, hp⟩
      rcases prime_residue (Finset.mem_Icc.mp hk).1 hp with h | h
      · exact Or.inl ⟨hk, hp, h⟩
      · exact Or.inr ⟨hk, hp, h⟩
    · rintro (⟨hk, hp, _⟩ | ⟨hk, hp, _⟩) <;> exact ⟨hk, hp⟩
  rw [hu, Finset.card_union_of_disjoint hd]

def H1 : Prop :=
  (fun m : ℕ =>
    (((Finset.Icc 1 m).filter
      (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 1)).card : ℝ)) ~[atTop]
    (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

def H2 : Prop :=
  (fun m : ℕ =>
    (((Finset.Icc 1 m).filter
      (fun k => Nat.Prime (S (2 * k)) ∧ S (2 * k) % 3 = 2)).card : ℝ)) ~[atTop]
    (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

theorem main : H1 → H2 →
    type_of% @MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  have hn : 0 ≤ fun m : ℕ => (m : ℝ) / (2 * Real.log m) := by
    intro m
    exact div_nonneg (Nat.cast_nonneg m)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg m))
  refine (h₁.add_add_of_nonneg hn hn h₂).congr_left ?_ |>.congr_right ?_
  · exact Filter.Eventually.of_forall fun m => by
      simp only [Pi.add_apply, card_split m, Nat.cast_add]
  · exact Filter.Eventually.of_forall fun m => by
      simp only [Pi.add_apply]
      rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1
