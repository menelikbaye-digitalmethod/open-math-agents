import OMAStatements.S_oeis_a271064
import Mathlib

open OMA.S_oeis_a271064

namespace A271064Aux
lemma step_gen (code t : ℕ) (f g : ℤ → ℤ → Bool)
    (hf : ∀ i j, cell code t i j = f i j)
    (h : ∀ (i j : ℤ), g i j = code.testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat +
      (f (i - 1) j).toNat + (f i (j + 1)).toNat + (f i (j - 1)).toNat))) :
    ∀ i j, cell code (t + 1) i j = g i j := by
  intro i j
  show code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat +
      (cell code t i (j - 1)).toNat)) = g i j
  rw [hf, hf, hf, hf, hf]
  exact (h i j).symm

lemma win (g : ℤ → ℕ) (r : ℕ) (hg : ∀ x : ℤ, (x < -(r : ℤ) ∨ (r : ℤ) < x) → g x = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * (r + m) + 1), g ((i : ℤ) - ((r + m : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (2 * r + 1), g ((i : ℤ) - (r : ℤ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (r + (k + 1)) + 1 = (2 * (r + k) + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', ← ih]
    have e1 : g (((2 * (r + k) + 1 + 1 : ℕ) : ℤ) - ((r + (k + 1) : ℕ) : ℤ)) = 0 :=
      hg _ (by push_cast; omega)
    have e2 : g (((0 : ℕ) : ℤ) - ((r + (k + 1) : ℕ) : ℤ)) = 0 := hg _ (by push_cast; omega)
    rw [e1, e2, add_zero, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    push_cast
    ring

lemma win2 (F : ℤ → ℤ → ℕ) (r : ℕ)
    (hF : ∀ x y : ℤ, (x < -(r : ℤ) ∨ (r : ℤ) < x ∨ y < -(r : ℤ) ∨ (r : ℤ) < y) → F x y = 0)
    (m : ℕ) :
    ∑ i ∈ Finset.range (2 * (r + m) + 1), ∑ j ∈ Finset.range (2 * (r + m) + 1),
        F ((i : ℤ) - ((r + m : ℕ) : ℤ)) ((j : ℤ) - ((r + m : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (2 * r + 1), ∑ j ∈ Finset.range (2 * r + 1),
        F ((i : ℤ) - (r : ℤ)) ((j : ℤ) - (r : ℤ)) := by
  have h1 : ∀ x : ℤ, ∑ j ∈ Finset.range (2 * (r + m) + 1), F x ((j : ℤ) - ((r + m : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range (2 * r + 1), F x ((j : ℤ) - (r : ℤ)) := fun x =>
    win (F x) r (fun y hy => hF x y (by omega)) m
  simp only [h1]
  exact win (fun x => ∑ j ∈ Finset.range (2 * r + 1), F x ((j : ℤ) - (r : ℤ))) r
    (fun x hx => Finset.sum_eq_zero (fun j _ => hF x _ (by omega))) m

lemma compl2 (p : ℤ → ℤ → Bool) (t : ℕ) :
    (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 1 else 0)) +
      (∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 0 else 1)) =
      (2 * t + 1) * (2 * t + 1) := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ i ∈ Finset.range (2 * t + 1),
      (∑ j ∈ Finset.range (2 * t + 1), (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 1 else 0)) +
      (∑ j ∈ Finset.range (2 * t + 1), (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 0 else 1))
      = 2 * t + 1 := by
    intro i _
    rw [← Finset.sum_add_distrib]
    have h2 : ∀ j ∈ Finset.range (2 * t + 1),
        (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 1 else 0) +
        (if p ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 0 else 1) = 1 := by
      intro j _
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl h2]
    simp
  rw [Finset.sum_congr rfl h]
  simp
def p0 (i j : ℤ) : Bool :=
  decide ((i = 0 ∧ j = 0))
def p1 (i j : ℤ) : Bool :=
  decide (¬((i = 0 ∧ j = 0)))

lemma far0 (i j : ℤ) (h : i < -0 ∨ 0 < i ∨ j < -0 ∨ 0 < j) : p0 i j = false := by
  simp only [p0, decide_eq_false_iff_not]
  omega

lemma far1 (i j : ℤ) (h : i < -0 ∨ 0 < i ∨ j < -0 ∨ 0 < j) : p1 i j = true := by
  simp only [p1, decide_eq_true_eq]
  omega

def box1 : List ℤ := [-1, 0, 1]

lemma mem_box1 (x : ℤ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : x ∈ box1 := by
  unfold box1
  simp
  omega

lemma trbox_0_1 : ∀ i ∈ box1, ∀ j ∈ box1, p1 i j =
    Nat.testBit 261 ((p0 i j).toNat + 2 * ((p0 (i + 1) j).toNat + (p0 (i - 1) j).toNat + (p0 i (j + 1)).toNat + (p0 i (j - 1)).toNat)) := by
  decide

lemma tr_0_1 (i j : ℤ) : p1 i j =
    Nat.testBit 261 ((p0 i j).toNat + 2 * ((p0 (i + 1) j).toNat + (p0 (i - 1) j).toNat + (p0 i (j + 1)).toNat + (p0 i (j - 1)).toNat)) := by
  by_cases h : (-1 ≤ i ∧ i ≤ 1) ∧ (-1 ≤ j ∧ j ≤ 1)
  · exact trbox_0_1 i (mem_box1 i h.1.1 h.1.2) j (mem_box1 j h.2.1 h.2.2)
  · rw [far1 i j (by omega), far0 i j (by omega), far0 (i + 1) j (by omega), far0 (i - 1) j (by omega),
      far0 i (j + 1) (by omega), far0 i (j - 1) (by omega)]
    decide

lemma trbox_1_0 : ∀ i ∈ box1, ∀ j ∈ box1, p0 i j =
    Nat.testBit 261 ((p1 i j).toNat + 2 * ((p1 (i + 1) j).toNat + (p1 (i - 1) j).toNat + (p1 i (j + 1)).toNat + (p1 i (j - 1)).toNat)) := by
  decide

lemma tr_1_0 (i j : ℤ) : p0 i j =
    Nat.testBit 261 ((p1 i j).toNat + 2 * ((p1 (i + 1) j).toNat + (p1 (i - 1) j).toNat + (p1 i (j + 1)).toNat + (p1 i (j - 1)).toNat)) := by
  by_cases h : (-1 ≤ i ∧ i ≤ 1) ∧ (-1 ≤ j ∧ j ≤ 1)
  · exact trbox_1_0 i (mem_box1 i h.1.1 h.1.2) j (mem_box1 j h.2.1 h.2.2)
  · rw [far0 i j (by omega), far1 i j (by omega), far1 (i + 1) j (by omega), far1 (i - 1) j (by omega),
      far1 i (j + 1) (by omega), far1 i (j - 1) (by omega)]
    decide

lemma c0 : ∀ i j, cell 261 0 i j = p0 i j := by
  intro i j
  rfl

lemma c1 : ∀ i j, cell 261 1 i j = p1 i j :=
  step_gen 261 0 p0 p1 c0 tr_0_1

lemma cPer (n : ℕ) : (∀ i j, cell 261 (2 * n + 0) i j = p0 i j) ∧
    (∀ i j, cell 261 (2 * n + 0 + 1) i j = p1 i j) := by
  induction n with
  | zero => exact ⟨c0, c1⟩
  | succ k ih =>
    have h1 : ∀ i j, cell 261 (2 * (k + 1) + 0) i j = p0 i j :=
      step_gen 261 (2 * k + 0 + 1) p1 p0 ih.2 tr_1_0
    exact ⟨h1, step_gen 261 (2 * (k + 1) + 0) p0 p1 h1 tr_0_1⟩

lemma cA (t : ℕ) (ht : 0 ≤ t) (hp : t % 2 = 0) : ∀ i j, cell 261 t i j = p0 i j := by
  obtain ⟨n, rfl⟩ : ∃ n, t = 2 * n + 0 := ⟨(t - 0) / 2, by omega⟩
  exact (cPer n).1

lemma cB (t : ℕ) (ht : 0 ≤ t) (hp : t % 2 = 1) : ∀ i j, cell 261 t i j = p1 i j := by
  obtain ⟨n, rfl⟩ : ∃ n, t = 2 * n + 0 + 1 := ⟨(t - 0 - 1) / 2, by omega⟩
  exact (cPer n).2

lemma cntbox0 : ∑ i ∈ Finset.range (2 * 0 + 1), ∑ j ∈ Finset.range (2 * 0 + 1),
    (if p0 ((i : ℤ) - ((0 : ℕ) : ℤ)) ((j : ℤ) - ((0 : ℕ) : ℤ)) then 1 else 0) = 1 := by
  decide

lemma cnt0 (t : ℕ) (ht : 0 ≤ t) : ((∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if p0 ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 1 else 0) : ℕ) : ℤ) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = 0 + m := ⟨t - 0, by omega⟩
  have h2 := win2 (fun x y => if p0 x y then 1 else 0) 0
    (by intro x y hxy; simp [p0]; omega) m
  rw [h2, cntbox0]
  norm_num

lemma cntbox1 : ∑ i ∈ Finset.range (2 * 0 + 1), ∑ j ∈ Finset.range (2 * 0 + 1),
    (if p1 ((i : ℤ) - ((0 : ℕ) : ℤ)) ((j : ℤ) - ((0 : ℕ) : ℤ)) then 0 else 1) = 1 := by
  decide

lemma cnt1 (t : ℕ) (ht : 0 ≤ t) : ((∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if p1 ((i : ℤ) - (t : ℤ)) ((j : ℤ) - (t : ℤ)) then 1 else 0) : ℕ) : ℤ) =
    (2 * (t : ℤ) + 1) ^ 2 - 1 := by
  have h1 := compl2 p1 t
  obtain ⟨m, rfl⟩ : ∃ m, t = 0 + m := ⟨t - 0, by omega⟩
  have h2 := win2 (fun x y => if p1 x y then 0 else 1) 0
    (by intro x y hxy; simp [p1]; omega) m
  rw [cntbox1] at h2
  rw [h2] at h1
  have h3 := congrArg (fun z : ℕ => (z : ℤ)) h1
  simp only [Nat.cast_add, Nat.cast_mul] at h3
  push_cast at h3 ⊢
  linarith

lemma onA (t : ℕ) (ht : 0 ≤ t) (hp : t % 2 = 0) : (onCount 261 t : ℤ) = 1 := by
  unfold onCount
  simp only [cA t ht hp]
  exact cnt0 t (by omega)

lemma onB (t : ℕ) (ht : 0 ≤ t) (hp : t % 2 = 1) : (onCount 261 t : ℤ) = (2 * (t : ℤ) + 1) ^ 2 - 1 := by
  unfold onCount
  simp only [cB t ht hp]
  exact cnt1 t (by omega)

lemma onQ (t : ℕ) (ht : 0 ≤ t) : (onCount 261 t : ℚ) = (1 + (-1 : ℚ) ^ t) / 2 * (1) + (1 - (-1 : ℚ) ^ t) / 2 * ((2 * (t : ℚ) + 1) ^ 2 - 1) := by
  rcases Nat.even_or_odd t with h | h
  · have h1 := onA t ht (Nat.even_iff.mp h)
    have h2 : ((onCount 261 t : ℤ) : ℚ) = 1 := by rw [h1]; push_cast; ring
    rw [h.neg_one_pow]
    have h3 : (onCount 261 t : ℚ) = 1 := by exact_mod_cast h2
    rw [h3]; ring
  · have h1 := onB t ht (Nat.odd_iff.mp h)
    have h2 : ((onCount 261 t : ℤ) : ℚ) = (2 * (t : ℚ) + 1) ^ 2 - 1 := by rw [h1]; push_cast; ring
    rw [h.neg_one_pow]
    have h3 : (onCount 261 t : ℚ) = (2 * (t : ℚ) + 1) ^ 2 - 1 := by exact_mod_cast h2
    rw [h3]; ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

lemma oq0 : (onCount 261 0 : ℚ) = 1 := by
  rw [onQ 0 (by norm_num)]; norm_num

lemma oq1 : (onCount 261 1 : ℚ) = 8 := by
  rw [onQ 1 (by norm_num)]; norm_num

lemma oq2 : (onCount 261 2 : ℚ) = 1 := by
  rw [onQ 2 (by norm_num)]; norm_num

lemma oq3 : (onCount 261 3 : ℚ) = 48 := by
  rw [onQ 3 (by norm_num)]; norm_num

lemma oq4 : (onCount 261 4 : ℚ) = 1 := by
  rw [onQ 4 (by norm_num)]; norm_num

lemma oq5 : (onCount 261 5 : ℚ) = 120 := by
  rw [onQ 5 (by norm_num)]; norm_num

lemma oq6 : (onCount 261 6 : ℚ) = 1 := by
  rw [onQ 6 (by norm_num)]; norm_num

lemma oq7 : (onCount 261 7 : ℚ) = 224 := by
  rw [onQ 7 (by norm_num)]; norm_num

lemma e0 : (a 0 : ℚ) = 7 := by
  unfold a; push_cast; rw [oq1, oq0]; norm_num

lemma e1 : (a 1 : ℚ) = (-7) := by
  unfold a; push_cast; rw [oq2, oq1]; norm_num

lemma e2 : (a 2 : ℚ) = 47 := by
  unfold a; push_cast; rw [oq3, oq2]; norm_num

lemma e3 : (a 3 : ℚ) = (-47) := by
  unfold a; push_cast; rw [oq4, oq3]; norm_num

lemma e4 : (a 4 : ℚ) = 119 := by
  unfold a; push_cast; rw [oq5, oq4]; norm_num

lemma e5 : (a 5 : ℚ) = (-119) := by
  unfold a; push_cast; rw [oq6, oq5]; norm_num

lemma aQ (n : ℕ) (hn : 0 ≤ n) : (a n : ℚ) = ((1 + (-(-1 : ℚ) ^ n)) / 2 * (1) + (1 - (-(-1 : ℚ) ^ n)) / 2 * ((2 * ((n : ℚ) + 1) + 1) ^ 2 - 1)) - ((1 + (-1 : ℚ) ^ n) / 2 * (1) + (1 - (-1 : ℚ) ^ n) / 2 * ((2 * (n : ℚ) + 1) ^ 2 - 1)) := by
  unfold a; push_cast; rw [onQ (n + 1) (by omega), onQ n (by omega)]; push_cast; ring

end A271064Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a271064 A271064Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271064.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    rw [aQ (m + 5) (by omega), aQ (m + 4) (by omega), aQ (m + 3) (by omega), aQ (m + 2) (by omega), aQ (m + 1) (by omega), aQ (m) (by omega)]
    push_cast
    ring
  · have hD : ((X - 1) ^ 2 * (X + 1) ^ 3 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 1 * PowerSeries.X ^ 1 + PowerSeries.C (-2) * PowerSeries.X ^ 2 + PowerSeries.C (-2) * PowerSeries.X ^ 3 + PowerSeries.C 1 * PowerSeries.X ^ 4 + PowerSeries.C 1 * PowerSeries.X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (-X ^ 4 + 26 * X ^ 2 + 7 : PowerSeries ℚ) =
        PowerSeries.C 7 * PowerSeries.X ^ 0 + PowerSeries.C 26 * PowerSeries.X ^ 2 + PowerSeries.C (-1) * PowerSeries.X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | n
    · norm_num [e0]
    · norm_num [e0, e1]
    · norm_num [e0, e1, e2]
    · norm_num [e0, e1, e2, e3]
    · norm_num [e0, e1, e2, e3, e4]
    · have f0 := aQ (n) (by omega)
      have f1 := aQ (n + 1) (by omega)
      have f2 := aQ (n + 2) (by omega)
      have f3 := aQ (n + 3) (by omega)
      have f4 := aQ (n + 4) (by omega)
      have f5 := aQ (n + 5) (by omega)
      simp [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega, show n + 5 - 5 = n by omega, f0, f1, f2, f3, f4, f5]
      ring
