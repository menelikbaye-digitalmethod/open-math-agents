import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1

/-! Abel summation for the moving-threshold odd moment in #70698. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R2

open Finset Filter
open scoped BigOperators Classical

private def oddMoment (w : ℕ) : ℕ :=
  ∑ j ∈ range 19, if j % 2 = 0 then 0 else w.choose j

private noncomputable def weight (N n : ℕ) : ℕ :=
  ((range 18).filter fun i => ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2).card

private noncomputable def fixedSum (N : ℕ) : ℕ :=
  ∑ n ∈ (range N).filter (fun n => 18 ≤ n), oddMoment (weight N n)

private noncomputable def movingTerm (n : ℕ) : ℕ :=
  if 18 ≤ n then oddMoment (weight n n) else 0

private noncomputable def partialSum (f : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ range X, f n

private noncomputable def logSum (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ range X, f n / ((n : ℝ) + 1)

private noncomputable def harmonic (X : ℕ) : ℝ := ∑ n ∈ range X, (1 : ℝ) / (n + 1)

private theorem fixed_le_moving (N : ℕ) :
    fixedSum N ≤ ∑ n ∈ range N, movingTerm n := by
  rw [fixedSum, Finset.sum_filter]
  apply sum_le_sum
  intro n hn
  by_cases h18 : 18 ≤ n
  · simp only [h18, if_true, movingTerm]
    have hweight : weight N n ≤ weight n n := by
      apply card_le_card
      intro i hi
      obtain ⟨hi, p, hpr, hd, hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, p, hpr, hd, (mem_range.mp hn).trans hp⟩
    apply sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact Nat.choose_le_choose j hweight
  · simp [h18, movingTerm]

private theorem abel (f : ℕ → ℝ) (X : ℕ) :
    logSum f X = partialSum f X / ((X : ℝ) + 1) +
      ∑ j ∈ range X, partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  induction X with
  | zero => simp [logSum, partialSum]
  | succ X ih =>
    have hlog : logSum f (X + 1) = logSum f X + f X / ((X : ℝ) + 1) := by
      exact sum_range_succ _ _
    have hpre : partialSum f (X + 1) = partialSum f X + f X := by
      exact sum_range_succ _ _
    rw [hlog, ih, sum_range_succ, hpre]
    push_cast
    have h1 : (X : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (X : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

private theorem log_lower_of_eventual_prefix {f : ℕ → ℝ} {b : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hb : 0 ≤ b) {L X : ℕ} (hX : L ≤ X)
    (hpre : ∀ n ≥ L, b * (n : ℝ) ≤ partialSum f n) :
    b * harmonic X ≤ logSum f X + b * L := by
  have hcon (n : ℕ) : partialSum (fun _ => b) n = b * n := by
    simp [partialSum, mul_comm]
  have hhead : partialSum (fun _ => b) X / ((X : ℝ) + 1) ≤
      partialSum f X / ((X : ℝ) + 1) :=
    div_le_div_of_nonneg_right ((hcon X).trans_le (hpre X hX)) (by positivity)
  have hterm (j : ℕ) :
      partialSum (fun _ => b) (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
        partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) +
          (if j < L then b else 0) := by
    by_cases hj : j < L
    · rw [if_pos hj, hcon, Nat.cast_add, Nat.cast_one]
      have hle : b * ((j : ℝ) + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ b := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hj1 : 0 ≤ (j : ℝ) + 1 := by positivity
        have hj2 : 1 ≤ (j : ℝ) + 2 := by
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          linarith
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hj1 hj2) hb
      have hf0 : 0 ≤ partialSum f (j + 1) := by
        exact sum_nonneg (fun n _ => hf n)
      have hpos : 0 ≤ partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
        positivity
      exact hle.trans (le_add_of_nonneg_left hpos)
    · rw [if_neg hj, add_zero, hcon]
      exact div_le_div_of_nonneg_right (hpre _ (by omega)) (by positivity)
  have hbudget : (∑ j ∈ range X, if j < L then b else 0) ≤ b * L := by
    calc
      _ = ∑ j ∈ (range X).filter (fun j => j < L), b := by rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ range L, b := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact mem_range.mpr (mem_filter.mp hj).2
        · intro j hj hmem
          exact hb
      _ = _ := by simp [mul_comm]
  have hterms :
      (∑ j ∈ range X, partialSum (fun _ => b) (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) ≤
        (∑ j ∈ range X, partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) + b * L := by
    calc
      _ ≤ ∑ j ∈ range X, (partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) +
        (if j < L then b else 0)) := sum_le_sum (fun j _ => hterm j)
      _ = (∑ j ∈ range X, partialSum f (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) +
        (∑ j ∈ range X, if j < L then b else 0) := sum_add_distrib
      _ ≤ _ := add_le_add (le_refl _) hbudget
  calc
    _ = logSum (fun _ => b) X := by
      unfold harmonic logSum
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro n _
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := by
      simp only [abel]
      linarith only [hhead, hterms]

/-- A strict upper logarithmic average forces arbitrarily large ordinary
averages below the advertised larger constant. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℝ) (a b : ℝ), 0 ≤ b → a < b → (∀ n, 0 ≤ f n) →
    (∀ L : ℕ, ∃ X ≥ L, logSum f X ≤ a * harmonic X) →
    ∀ L : ℕ, ∃ N ≥ L, partialSum f N ≤ b * N

/-- The odd moment with the threshold moving with the endpoint, and a
logarithmic upper bound with a strict margin below the original constant. -/
def H2 : Prop :=
  ∃ a : ℝ, a < 6538450134949500 / 1000000000000 ∧
    ∀ L : ℕ, ∃ X ≥ L,
      logSum (fun n => (movingTerm n : ℝ)) X ≤ a * harmonic X

theorem logarithmic_transfer : H1 := by
  intro f a b hb hab hf hlog L
  by_contra! hbad
  have ht : Tendsto harmonic atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hgap := sub_pos.mpr hab
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_atTop.1 ht) ((b * (L : ℝ) + 1) / (b - a)))
  obtain ⟨X, hX, hodd⟩ := hlog (max K L)
  have hlarge := hK X ((le_max_left K L).trans hX)
  have hlo := log_lower_of_eventual_prefix hf hb ((le_max_right K L).trans hX)
    (fun n hn => (hbad n hn).le)
  have hcontr := (div_le_iff₀ hgap).mp hlarge
  rw [mul_sub, mul_comm (harmonic X) b, mul_comm (harmonic X) a] at hcontr
  linarith only [hlo, hodd, hcontr]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1.H2 := by
  intro htransfer hlog L
  obtain ⟨a, ha, hlog⟩ := hlog
  let f : ℕ → ℝ := fun n => (movingTerm n : ℝ)
  obtain ⟨N, hN, hprefix⟩ := htransfer f a (6538450134949500 / 1000000000000)
    (by positivity) ha (fun _ => Nat.cast_nonneg _) hlog L
  refine ⟨N, hN, ?_⟩
  change 1000000000000 * fixedSum N ≤ 6538450134949500 * N
  have hnat : (fixedSum N : ℝ) ≤ ((∑ n ∈ range N, movingTerm n : ℕ) : ℝ) := by
    exact_mod_cast fixed_le_moving N
  have hfixed : (fixedSum N : ℝ) ≤ partialSum f N := by
    simpa only [partialSum, f, Nat.cast_sum] using hnat
  have hscaled : (1000000000000 : ℝ) * (fixedSum N : ℝ) ≤
      6538450134949500 * (N : ℝ) := by
    have h := hfixed.trans hprefix
    linarith
  exact_mod_cast hscaled

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R2
