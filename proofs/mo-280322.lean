import OMAStatements.S_mo_280322
import Mathlib

namespace OMA.W255_280322

open OMA.S_mo_280322

def fac (m : ℤ) : ℚ := 1 - 1 / (m : ℚ) ^ 2

def P : ℤ → List Bool → ℚ
  | _, [] => 1
  | m, b :: t => fac (m + stepSize b) * P (m + stepSize b) t

lemma fac_nonneg (m : ℤ) (hm : 1 ≤ m) : 0 ≤ fac m := by
  unfold fac
  have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h2 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
  have : 1 / (m : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h2
  linarith

lemma fac_mono (m k : ℤ) (hm : 1 ≤ m) (hk : m ≤ k) : fac m ≤ fac k := by
  unfold fac
  have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h2 : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have : 1 / (k : ℚ) ^ 2 ≤ 1 / (m : ℚ) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  linarith

lemma P_nonneg : ∀ (s : List Bool) (m : ℤ), (s.length : ℤ) < m → 0 ≤ P m s
  | [], _, _ => by simp [P]
  | b :: t, m, h => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have hs : -1 ≤ stepSize b := by cases b <;> simp [stepSize]
    simp only [P]
    apply mul_nonneg
    · apply fac_nonneg; have := (Nat.cast_nonneg t.length : (0:ℤ) ≤ _); omega
    · apply P_nonneg; omega

lemma key (a : ℚ) : ∀ (s : List Bool) (m k : ℤ), (s.length : ℤ) < m →
    average (fun r => (r - a) ^ 2) m k s =
      (fraction m k - a) ^ 2 + fraction m k * (1 - fraction m k) * (1 - P m s)
  | [], m, k, _ => by simp [average, P]
  | b :: t, m, k, h => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have ht0 : (0 : ℤ) ≤ t.length := Nat.cast_nonneg _
    have hs : -1 ≤ stepSize b := by cases b <;> simp [stepSize]
    have h1 := key a t (m + stepSize b) (k + stepSize b) (by omega)
    have h2 := key a t (m + stepSize b) k (by omega)
    simp only [average]
    rw [h1, h2]
    simp only [P]
    have hm : (m : ℚ) ≠ 0 := by
      have : (0 : ℤ) < m := by omega
      exact_mod_cast this.ne'
    cases b
    · have hm' : ((m : ℚ) - 1) ≠ 0 := by
        have : (1 : ℤ) < m := by omega
        have : (1 : ℚ) < (m : ℚ) := by exact_mod_cast this
        linarith
      have hm2 : ((m : ℚ) + -1) ≠ 0 := by rw [← sub_eq_add_neg]; exact hm'
      simp only [stepSize, fraction, fac, Bool.false_eq_true, if_false]
      push_cast
      field_simp
      ring
    · have hm' : ((m : ℚ) + 1) ≠ 0 := by
        have : (0 : ℤ) < m := by omega
        have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast this
        linarith
      simp only [stepSize, fraction, fac, if_true]
      push_cast
      field_simp
      ring

def R (r a : ℕ) : List Bool := List.replicate r false ++ List.replicate a true

lemma S : ∀ (r a : ℕ) (m : ℤ), ((r + a + 1 : ℕ) : ℤ) < m →
    P m (R r (a + 1)) ≤ fac (m + 1) * P (m + 1) (R r a)
  | 0, a, m, _ => by
    simp [R, List.replicate_succ, P, stepSize]
  | r + 1, a, m, h => by
    push_cast at h
    have hr : (0 : ℤ) ≤ r := Nat.cast_nonneg _
    have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have ih := S r a (m - 1) (by push_cast; omega)
    have e1 : P m (R (r + 1) (a + 1)) = fac (m - 1) * P (m - 1) (R r (a + 1)) := by
      simp [R, List.replicate_succ, P, stepSize, sub_eq_add_neg]
    have e2 : P (m + 1) (R (r + 1) a) = fac m * P m (R r a) := by
      simp [R, List.replicate_succ, P, stepSize]
    rw [e1, e2]
    have em : m - 1 + 1 = m := by ring
    rw [em] at ih
    have hlen : ((R r a).length : ℤ) < m := by simp [R]; omega
    have hP := P_nonneg (R r a) m hlen
    have hf0 : 0 ≤ fac (m - 1) := fac_nonneg _ (by omega)
    have hf1 : 0 ≤ fac m := fac_nonneg _ (by omega)
    have hfm : fac (m - 1) ≤ fac (m + 1) := fac_mono _ _ (by omega) (by omega)
    calc fac (m - 1) * P (m - 1) (R r (a + 1)) ≤ fac (m - 1) * (fac m * P m (R r a)) :=
          mul_le_mul_of_nonneg_left ih hf0
      _ ≤ fac (m + 1) * (fac m * P m (R r a)) :=
          mul_le_mul_of_nonneg_right hfm (mul_nonneg hf1 hP)

lemma Q : ∀ (s : List Bool) (m : ℤ), (s.length : ℤ) < m →
    P m (R (s.count false) (s.count true)) ≤ P m s
  | [], _, _ => by simp [R, P]
  | b :: t, m, h => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have ht0 : (0 : ℤ) ≤ t.length := Nat.cast_nonneg _
    have hct : t.count false + t.count true = t.length := by
      have := List.length_eq_countP_add_countP (fun x : Bool => x == false) (l := t)
      simp only [List.count] at *
      rw [this]
      congr 1
      apply List.countP_congr
      intro x _
      cases x <;> simp
    cases b
    · have ih := Q t (m - 1) (by omega)
      simp only [List.count_cons_self, List.count_cons, P, stepSize]
      simp only [Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
      have e : R (t.count false + 1) (t.count true) =
          false :: R (t.count false) (t.count true) := by
        simp [R, List.replicate_succ]
      simp only [Bool.true_eq_false, beq_iff_eq, reduceCtorEq, if_false, add_zero]
      rw [e]
      simp only [P, stepSize, Bool.false_eq_true, if_false]
      have hf : 0 ≤ fac (m + -1) := fac_nonneg _ (by omega)
      exact mul_le_mul_of_nonneg_left (by simpa [sub_eq_add_neg] using ih) hf
    · have ih := Q t (m + 1) (by omega)
      simp only [List.count_cons, P, stepSize, if_true]
      simp only [Bool.true_eq_false, beq_iff_eq, reduceCtorEq, if_false, add_zero,
        beq_self_eq_true, if_true]
      have hS := S (t.count false) (t.count true) m (by push_cast; omega)
      have hf : 0 ≤ fac (m + 1) := fac_nonneg _ (by omega)
      exact hS.trans (mul_le_mul_of_nonneg_left ih hf)

end OMA.W255_280322

open OMA.S_mo_280322 OMA.W255_280322 in
theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  intro n c s hc hlen
  simp only
  have hl : ((s.length : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hlen
  have hrf : (removalsFirst s).length = s.length := by
    have := List.length_eq_countP_add_countP (fun x : Bool => x == false) (l := s)
    simp only [removalsFirst, List.length_append, List.length_replicate, List.count]
    rw [this]
    congr 1
    apply List.countP_congr
    intro x _
    cases x <;> simp
  rw [key _ s _ _ hl, key _ (removalsFirst s) _ _ (by rw [hrf]; exact hl)]
  have hq := Q s n hl
  have hR : R (s.count false) (s.count true) = removalsFirst s := rfl
  rw [hR] at hq
  have hp : 0 ≤ fraction n c * (1 - fraction n c) := by
    unfold fraction
    have hn : (0 : ℚ) < (n : ℤ) := by
      have : (0 : ℤ) < n := lt_of_le_of_lt (Nat.cast_nonneg _) hl
      exact_mod_cast this
    have hc' : ((c : ℤ) : ℚ) ≤ ((n : ℤ) : ℚ) := by exact_mod_cast hc
    have hc0 : (0 : ℚ) ≤ ((c : ℤ) : ℚ) := by positivity
    apply mul_nonneg (div_nonneg hc0 hn.le)
    rw [sub_nonneg, div_le_one hn]; exact hc'
  nlinarith
