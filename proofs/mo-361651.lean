import OMAStatements.S_mo_361651
import Mathlib

namespace Aux361651

open MeasureTheory OMA.S_mo_361651
open scoped ENNReal

lemma unif_eq (n : ℕ) (hn : 0 < n) (S : Set ℝ) :
    unif n S = ENNReal.ofReal n * volume (Set.Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ S) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold unif
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]

lemma unif_le (n : ℕ) (hn : 0 < n) (S T : Set ℝ) (x : ℝ)
    (h : Set.Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ S ⊆ T) (hT : volume T ≤ ENNReal.ofReal x) :
    unif n S ≤ ENNReal.ofReal (n * x) := by
  have hn' : (0 : ℝ) ≤ n := by positivity
  rw [unif_eq n hn, ENNReal.ofReal_mul hn']
  gcongr
  exact (measure_mono h).trans hT

lemma le_unif (n : ℕ) (hn : 0 < n) (S T : Set ℝ) (x : ℝ)
    (h : T ⊆ Set.Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ S) (hT : ENNReal.ofReal x ≤ volume T) :
    ENNReal.ofReal (n * x) ≤ unif n S := by
  have hn' : (0 : ℝ) ≤ n := by positivity
  rw [unif_eq n hn, ENNReal.ofReal_mul hn']
  gcongr
  exact hT.trans (measure_mono h)

lemma unif_zero (n : ℕ) (S : Set ℝ) (a : ℝ)
    (h : (1 : ℝ) / n ≤ a) (hS : S ⊆ Set.Ici a) : unif n S = 0 := by
  have : Set.Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ S = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, h1⟩, h2⟩
    have := hS h2
    simp only [Set.mem_Ici] at this
    linarith
  unfold unif
  rw [ProbabilityTheory.cond_apply measurableSet_Ioo, this]
  simp

lemma key (N : Set ℕ) (p q : ℕ) (a b c d : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpN : p ∈ N) (hqN : q ∈ N) (hb : b = 1 / q) (hd : d = 1 / p)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hN : ∀ n ∈ N, n = p ∨ n = q ∨ (1 : ℝ) / n ≤ a)
    (h1 : q * (b - a) ≤ p * (c - a)) (h2 : q * (b - a) ≤ p * (b - a + (d - c)))
    (hpq : (p : ℝ) < q) : FailsCondition5 N := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨Set.Ico a c, Set.Ico a b ∪ Set.Ico c d, measurableSet_Ico,
    measurableSet_Ico.union measurableSet_Ico, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro x (hx | hx)
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA : upper N (Set.Ico a c) ≤ ENNReal.ofReal (p * (c - a)) := by
    unfold upper
    refine iSup₂_le fun n hn => ?_
    rcases hN n hn with rfl | rfl | h
    · exact unif_le n hp _ _ _ Set.inter_subset_right (by rw [Real.volume_Ico])
    · refine (unif_le n hq _ (Set.Ico a b) (b - a) ?_ (by rw [Real.volume_Ico])).trans
        (ENNReal.ofReal_le_ofReal h1)
      rintro x ⟨⟨-, hx1⟩, hx2⟩
      exact ⟨hx2.1, by rw [hb]; exact hx1⟩
    · rw [unif_zero n _ a h (fun x hx => hx.1)]
      exact bot_le
  have hB : upper N (Set.Ico a b ∪ Set.Ico c d) ≤ ENNReal.ofReal (p * (b - a + (d - c))) := by
    unfold upper
    refine iSup₂_le fun n hn => ?_
    rcases hN n hn with rfl | rfl | h
    · refine unif_le n hp _ _ _ Set.inter_subset_right ?_
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Ico, Real.volume_Ico, ENNReal.ofReal_add (by linarith) (by linarith)]
    · refine (unif_le n hq _ (Set.Ico a b) (b - a) ?_ (by rw [Real.volume_Ico])).trans
        (ENNReal.ofReal_le_ofReal h2)
      rintro x ⟨⟨-, hx1⟩, hx2 | hx2⟩
      · exact hx2
      · exfalso
        rw [← hb] at hx1
        linarith [hx2.1]
    · rw [unif_zero n _ a h ?_]
      · exact bot_le
      · rintro x (hx | hx)
        · exact hx.1
        · exact le_trans (by linarith) hx.1
  have hU : ENNReal.ofReal (p * (d - a)) ≤
      upper N (Set.Ico a c ∪ (Set.Ico a b ∪ Set.Ico c d)) := by
    unfold upper
    refine le_trans ?_ (le_iSup₂ (f := fun n (_ : n ∈ N) => unif n _) p hpN)
    refine le_unif p hp _ (Set.Ioo a d) _ ?_ (by rw [Real.volume_Ioo])
    intro x hx
    refine ⟨⟨by linarith [hx.1], by rw [← hd]; exact hx.2⟩, ?_⟩
    rcases lt_or_ge x c with h | h
    · exact Or.inl ⟨hx.1.le, h⟩
    · exact Or.inr (Or.inr ⟨h, hx.2⟩)
  have hI : ENNReal.ofReal (q * (b - a)) ≤
      upper N (Set.Ico a c ∩ (Set.Ico a b ∪ Set.Ico c d)) := by
    unfold upper
    refine le_trans ?_ (le_iSup₂ (f := fun n (_ : n ∈ N) => unif n _) q hqN)
    refine le_unif q hq _ (Set.Ioo a b) _ ?_ (by rw [Real.volume_Ioo])
    intro x hx
    refine ⟨⟨by linarith [hx.1], by rw [← hb]; exact hx.2⟩, ?_⟩
    exact ⟨⟨hx.1.le, by linarith [hx.2]⟩, Or.inl ⟨hx.1.le, hx.2⟩⟩
  refine lt_of_lt_of_le (lt_of_le_of_lt (add_le_add hA hB) ?_) (add_le_add hU hI)
  have e1 : (0 : ℝ) ≤ p * (c - a) := by nlinarith
  have e2 : (0 : ℝ) ≤ p * (b - a + (d - c)) := by nlinarith
  have e3 : (0 : ℝ) ≤ p * (d - a) := by nlinarith
  have e4 : (0 : ℝ) ≤ q * (b - a) := by nlinarith
  rw [← ENNReal.ofReal_add e1 e2, ← ENNReal.ofReal_add e3 e4]
  rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
  nlinarith

end Aux361651

theorem OMA.solution : type_of% @OMA.S_mo_361651.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine Aux361651.key _ 1 3 (1/5) (1/3) (2/3) 1 (by norm_num) (by norm_num)
      (by simp) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
      (by norm_num)
    rintro n ⟨k, rfl⟩
    rcases k with _ | _ | k
    · simp
    · simp
    · right; right
      refine one_div_le_one_div_of_le (by norm_num) ?_
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · refine Aux361651.key _ 2 4 (1/6) (1/4) (3/8) (1/2) (by norm_num) (by norm_num)
      (by simp) (by simp; decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
      (by norm_num)
    rintro n ⟨hn, k, rfl⟩
    rcases k with _ | _ | _ | k
    · simp at hn
    · simp
    · simp
    · right; right
      refine one_div_le_one_div_of_le (by norm_num) ?_
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · refine Aux361651.key _ 1 2 (1/3) (1/2) (3/4) 1 (by norm_num) (by norm_num)
      (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num)
      (by norm_num)
    intro n hn
    rcases n with _ | _ | _ | k
    · simp at hn
    · simp
    · simp
    · right; right
      refine one_div_le_one_div_of_le (by norm_num) ?_
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
