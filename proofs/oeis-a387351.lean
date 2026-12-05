import OMAStatements.S_oeis_a387351
import Mathlib.Tactic

open OMA.S_oeis_a387351

private lemma phiSq : phi ^ 2 = phi + 1 := by
  unfold phi; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma phiBnd : (1618 : ℝ) / 1000 < phi ∧ phi < 1619 / 1000 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have := Real.sqrt_nonneg 5
  unfold phi; constructor <;> nlinarith

private lemma hit_iff (n m : ℤ) (h0 : 0 ≤ (n : ℝ) * phi - m) (h1 : (n : ℝ) * phi - m < 1) :
    hit n ↔ phi / 2 ≤ (n : ℝ) * phi - m := by
  obtain ⟨pl, pu⟩ := phiBnd
  have fm : ⌊(n : ℝ) * phi⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have key : ((m : ℝ) + n) * phi = 2 * m + n + ((n : ℝ) * phi - m) * (2 - phi) := by
    linear_combination (n : ℝ) * phiSq
  unfold hit difference; dsimp only; rw [fm]
  by_cases ha : (n : ℝ) * phi - m < phi / 2
  · have fa : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n - 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [fa]
    have fl : ⌊((m + n - 1 : ℤ) : ℝ) * phi + 1 / 2⌋ < 2 * m + n :=
      Int.floor_lt.mpr (by push_cast; nlinarith [phiSq])
    exact ⟨by omega, fun h => by linarith⟩
  · have fa : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have f : ⌊((m + n : ℤ) : ℝ) * phi + 1 / 2⌋ = 2 * m + n :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> nlinarith [phiSq])
    rw [fa, f]; exact ⟨fun _ => le_of_not_gt ha, fun _ => by omega⟩

private lemma hit_skip (n : ℤ) (hn : hit n) :
    (∀ e ∈ ({1, 2, 4, 6, 7} : Finset ℤ), ¬ hit (n + e)) ∧
    (hit (n + 3) ∨ hit (n + 5) ∨ hit (n + 8)) := by
  obtain ⟨pl, pu⟩ := phiBnd
  set m := ⌊(n : ℝ) * phi⌋
  have h0 : 0 ≤ (n : ℝ) * phi - m := sub_nonneg.mpr (Int.floor_le _)
  have h1 : (n : ℝ) * phi - m < 1 := Int.fract_lt_one _
  have hl := (hit_iff n m h0 h1).mp hn
  have step (i j : ℤ) (a : 0 ≤ (n : ℝ) * phi - m + i * phi - j)
      (b : (n : ℝ) * phi - m + i * phi - j < 1) :
      hit (n + i) ↔ phi / 2 ≤ (n : ℝ) * phi - m + i * phi - j := by
    have eq : ((n + i : ℤ) : ℝ) * phi - (m + j : ℤ) = (n : ℝ) * phi - m + i * phi - j := by
      push_cast; ring
    rw [← eq]; exact hit_iff (n + i) (m + j) (by linarith) (by linarith)
  constructor
  · intro e he; fin_cases he
    · rw [step 1 2 (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
    · rw [step 2 4 (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
    · rw [step 4 7 (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
    · rw [step 6 10 (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
    · rw [step 7 12 (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
  · by_cases c : phi / 2 ≤ (n : ℝ) * phi - m + 3 * phi - 5
    · exact Or.inl ((step 3 5 (by norm_num; linarith) (by norm_num; linarith)).2 (by simpa using c))
    · by_cases b : (n : ℝ) * phi - m + 5 * phi < 9
      · exact Or.inr (Or.inl ((step 5 8 (by norm_num; linarith) (by norm_num; linarith)).2 (by norm_num; linarith)))
      · exact Or.inr (Or.inr ((step 8 13 (by norm_num; linarith) (by norm_num; linarith)).2 (by norm_num; linarith)))

theorem OMA.solution : type_of% @OMA.S_oeis_a387351.main := by
  obtain ⟨pl, pu⟩ := phiBnd
  have mk (n m : ℤ) (a : phi / 2 ≤ (n : ℝ) * phi - m) (b : (n : ℝ) * phi - m < 1) : hit n :=
    (hit_iff n m (by linarith) b).2 a
  have no (n m : ℤ) (a : 0 ≤ (n : ℝ) * phi - m) (b : (n : ℝ) * phi - m < phi / 2) : ¬ hit n :=
    fun h => absurd ((hit_iff n m a (by linarith)).1 h) (not_le.mpr b)
  have h3 : hit 3 := mk 3 4 (by norm_num; linarith) (by norm_num; linarith)
  have h8 : hit 8 := mk 8 12 (by norm_num; linarith) (by norm_num; linarith)
  have h21 : hit 21 := mk 21 33 (by norm_num; linarith) (by norm_num; linarith)
  have eq : gaps = ({3, 5, 8} : Set ℤ) := by
    ext d; constructor
    · rintro ⟨n, _, hn, hd, hf, hmin⟩
      obtain ⟨hsk, hsn⟩ := hit_skip n hn
      have hle : d ≤ 8 := by
        by_contra! h8
        rcases hsn with h | h | h
        · exact hmin 3 (by omega) (by omega) h
        · exact hmin 5 (by omega) (by omega) h
        · exact hmin 8 (by omega) h8 h
      interval_cases d <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨21, by omega, h21, by omega, mk 24 38 (by norm_num; linarith) (by norm_num; linarith),
          fun e h1 h2 => (hit_skip 21 h21).1 e (by interval_cases e <;> decide)⟩
      · refine ⟨3, by omega, h3, by omega, h8, fun e h1 h2 => ?_⟩
        by_cases he : e = 3
        · subst he; exact no 6 9 (by norm_num; linarith) (by norm_num; linarith)
        · exact (hit_skip 3 h3).1 e (by interval_cases e <;> simp_all)
      · refine ⟨8, by omega, h8, by omega, mk 16 25 (by norm_num; linarith) (by norm_num; linarith), fun e h1 h2 => ?_⟩
        rcases (show e = 3 ∨ e = 5 ∨ e ∈ ({1, 2, 4, 6, 7} : Finset ℤ) by interval_cases e <;> decide) with rfl | rfl | he
        · exact no 11 17 (by norm_num; linarith) (by norm_num; linarith)
        · exact no 13 21 (by norm_num; linarith) (by norm_num; linarith)
        · exact (hit_skip 8 h8).1 e he
  rw [eq]; simp
