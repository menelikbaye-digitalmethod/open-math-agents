import OMAStatements.S_mo_253627
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace LatinSubmatrix

/-- Some subset of a prescribed size has sum at most its proportional share of the total. -/
lemma exists_subset_card_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k ∧
      (s.card : ℝ) * (∑ x ∈ t, f x) ≤ (k : ℝ) * (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on_min_value f generalizing k with
  | empty =>
      have hk0 : k = 0 := by simpa using hk
      subst k
      exact ⟨∅, by simp⟩
  | insert a s ha hmin ih =>
      cases k with
      | zero => exact ⟨∅, by simp⟩
      | succ k =>
          have hk' : k ≤ s.card := by simpa [Finset.card_insert_of_notMem ha] using hk
          by_cases hz : s.card = 0
          · have hs : s = ∅ := Finset.card_eq_zero.mp hz
            subst s
            have hk0 : k = 0 := by simpa using hk'
            subst k
            exact ⟨{a}, by simp⟩
          · obtain ⟨t, hts, htk, ht⟩ := ih k hk'
            have hat : a ∉ t := fun h => ha (hts h)
            refine ⟨insert a t, Finset.insert_subset_insert _ hts,
              by simp [Finset.card_insert_of_notMem hat, htk], ?_⟩
            have hminsum : (s.card : ℝ) * f a ≤ ∑ x ∈ s, f x := by
              simpa only [nsmul_eq_mul] using s.card_nsmul_le_sum f (f a) hmin
            have hnk : (0 : ℝ) ≤ (s.card : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk')
            have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
            have h1 := mul_nonneg hnk (sub_nonneg.mpr hminsum)
            have h2 := mul_nonneg (show (0 : ℝ) ≤ (s.card : ℝ) + 1 by linarith)
              (sub_nonneg.mpr ht)
            simp only [Finset.card_insert_of_notMem ha, Finset.sum_insert hat,
              Finset.sum_insert ha, Nat.cast_succ]
            apply (mul_le_mul_iff_right₀ hpos).mp
            nlinarith only [h1, h2]

end LatinSubmatrix

open scoped BigOperators

namespace LatinSubmatrix

lemma sum_symbols (n : ℕ) :
    (∑ i : Fin n, ((i.val : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma latin_column_sum {n : ℕ} (A : Fin n → Fin n → Fin n)
    (hc : ∀ j, Function.Bijective (fun i => A i j)) (j : Fin n) :
    (∑ i : Fin n, (((A i j).val : ℝ) + 1)) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [← sum_symbols]
  exact (hc j).sum_comp (fun k : Fin n => (k.val : ℝ) + 1)

lemma small_columns {n m : ℕ} (hmn : m ≤ n)
    (A : Fin n → Fin n → Fin n) (hr : ∀ i, Function.Bijective (A i))
    (i₀ : Fin n) :
    ∃ C : Finset (Fin n), C.card = m ∧
      (∑ j ∈ C, (((A i₀ j).val : ℝ) + 1)) =
        (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  let e : Fin n ≃ Fin n := Equiv.ofBijective (A i₀) (hr i₀)
  let c : Fin m ↪ Fin n := (Fin.castLEEmb hmn).trans e.symm.toEmbedding
  refine ⟨Finset.univ.map c, ?_, ?_⟩
  · simp
  · simp only [Finset.sum_map]
    have he (i : Fin m) : A i₀ (c i) = Fin.castLE hmn i :=
      e.apply_symm_apply (Fin.castLE hmn i)
    simp_rw [he]
    exact sum_symbols m

lemma latin_selected_columns_sum {n m : ℕ}
    (A : Fin n → Fin n → Fin n)
    (hc : ∀ j, Function.Bijective (fun i => A i j))
    (C : Finset (Fin n)) (hC : C.card = m) :
    (∑ i : Fin n, ∑ j ∈ C, (((A i j).val : ℝ) + 1)) =
      (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  rw [Finset.sum_comm]
  simp_rw [latin_column_sum A hc]
  simp [hC]

end LatinSubmatrix

namespace LatinSubmatrix

lemma bound_algebra (N M S : ℝ) (hN : 1 < N)
    (havg : (N - 1) * S ≤ (M - 1) * (M * N * (N + 1) / 2 - M * (M + 1) / 2)) :
    M * (M + 1) / 2 + S ≤
      M ^ 2 * (N + 1) / 2 - M * (N - M) ^ 2 / (2 * (N - 1)) := by
  have hpos : 0 < N - 1 := sub_pos.mpr hN
  apply (mul_le_mul_iff_right₀ hpos).mp
  have hcancel : (N - 1) * (M * (N - M) ^ 2 / (2 * (N - 1))) =
      M * (N - M) ^ 2 / 2 := by
    field_simp [ne_of_gt hpos]
  rw [mul_sub, hcancel]
  nlinarith only [havg]

end LatinSubmatrix

open scoped BigOperators

namespace LatinSubmatrix

theorem latin_submatrix_bound (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (A : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Bijective (A i))
    (hc : ∀ j, Function.Bijective (fun i => A i j)) :
    ∃ R C : Finset (Fin n), R.card = m ∧ C.card = m ∧
      (∑ i ∈ R, ∑ j ∈ C, (((A i j).val : ℝ) + 1)) ≤
        (m : ℝ) ^ 2 * ((n : ℝ) + 1) / 2 -
          (m : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 / (2 * ((n : ℝ) - 1)) := by
  classical
  have hn : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨C, hC, hrow⟩ := small_columns hmn.le A hr i₀
  let f : Fin n → ℝ := fun i => ∑ j ∈ C, (((A i j).val : ℝ) + 1)
  have hf₀ : f i₀ = (m : ℝ) * ((m : ℝ) + 1) / 2 := hrow
  have htotal : (∑ i : Fin n, f i) =
      (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) :=
    latin_selected_columns_sum A hc C hC
  let s : Finset (Fin n) := Finset.univ.erase i₀
  have hscard : s.card = n - 1 := by simp [s]
  have hks : m - 1 ≤ s.card := by rw [hscard]; omega
  obtain ⟨T, hTs, hTcard, hTsum⟩ := exists_subset_card_sum_le s f (m - 1) hks
  have hi₀ : i₀ ∉ T := by
    intro hi
    have := hTs hi
    simp [s] at this
  have hrest : (∑ i ∈ s, f i) =
      (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) -
        (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i₀)
    change (∑ i ∈ s, f i) + f i₀ = ∑ i : Fin n, f i at h
    rw [hf₀, htotal] at h
    linarith
  have havg : ((n : ℝ) - 1) * (∑ i ∈ T, f i) ≤
      ((m : ℝ) - 1) *
        ((m : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / 2 -
          (m : ℝ) * ((m : ℝ) + 1) / 2) := by
    rw [hscard, hrest, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hm] at hTsum
    norm_num only [Nat.cast_one] at hTsum
    convert hTsum using 1
    ring
  refine ⟨insert i₀ T, C, ?_, hC, ?_⟩
  · rw [Finset.card_insert_of_notMem hi₀, hTcard]
    omega
  · change (∑ i ∈ insert i₀ T, f i) ≤ _
    rw [Finset.sum_insert hi₀, hf₀]
    exact bound_algebra (n : ℝ) (m : ℝ) (∑ i ∈ T, f i)
      (by exact_mod_cast (show 1 < n by omega)) havg


end LatinSubmatrix

theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  exact LatinSubmatrix.latin_submatrix_bound
