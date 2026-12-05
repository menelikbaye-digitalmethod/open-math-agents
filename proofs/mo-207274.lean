import OMAStatements.S_mo_207274
import Mathlib

namespace OMA.P207274

open Finset OMA.S_mo_207274

/-- clamp of `u` into `[c, d]`. -/
noncomputable def clamp (c d u : ℝ) : ℝ := max c (min d u)

theorem clamp_sub (c d e f : ℝ) (hcd : c ≤ d) (hef : e ≤ f) :
    clamp c d f - clamp c d e = max 0 (min d f - max c e) := by
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem pref_mono (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {i j : ℕ} (h : i ≤ j) : pref a i ≤ pref a j := by
  unfold pref
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => ha k)

theorem pref_succ (a : ℕ → ℝ) (i : ℕ) : pref a (i + 1) = pref a i + a i := by
  unfold pref
  rw [Finset.sum_range_succ]

theorem pref_zero (a : ℕ → ℝ) : pref a 0 = 0 := by
  simp [pref]

/-- transported moment between `i` and `j` in the north-west corner coupling. -/
noncomputable def tr (a b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  clamp (pref a i) (pref a (i + 1)) (pref b (j + 1)) - clamp (pref a i) (pref a (i + 1)) (pref b j)

theorem tr_eq (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : ℕ) :
    tr a b i j = max 0 (min (pref a (i + 1)) (pref b (j + 1)) - max (pref a i) (pref b j)) := by
  unfold tr
  exact clamp_sub _ _ _ _ (pref_mono a ha (by omega)) (pref_mono b hb (by omega))

theorem tr_symm (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : ℕ) :
    tr a b i j = tr b a j i := by
  rw [tr_eq a b ha hb, tr_eq b a hb ha, min_comm, max_comm (pref b j)]

theorem tr_nonneg (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : ℕ) :
    0 ≤ tr a b i j := by
  rw [tr_eq a b ha hb]
  exact le_max_left _ _

theorem tr_pos (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : ℕ)
    (h : 0 < tr a b i j) : pref b j < pref a (i + 1) := by
  rw [tr_eq a b ha hb] at h
  by_contra hc
  push_neg at hc
  have : min (pref a (i + 1)) (pref b (j + 1)) - max (pref a i) (pref b j) ≤ 0 := by
    have := min_le_left (pref a (i + 1)) (pref b (j + 1))
    have := le_max_right (pref a i) (pref b j)
    linarith
  rw [max_eq_left this] at h
  exact lt_irrefl _ h

theorem tr_sum (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (m n : ℕ)
    (htot : pref a m = pref b n) (i : ℕ) (hi : i < m) :
    ∑ j ∈ range n, tr a b i j = a i := by
  unfold tr
  rw [Finset.sum_range_sub (fun j => clamp (pref a i) (pref a (i + 1)) (pref b j)) n]
  rw [pref_zero]
  unfold clamp
  have h1 : pref a (i + 1) ≤ pref b n := htot ▸ pref_mono a ha (by omega)
  have h2 : 0 ≤ pref a i := by simpa [pref_zero] using pref_mono a ha (Nat.zero_le i)
  have h3 := pref_succ a i
  have h4 := ha i
  rw [min_eq_left h1, max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left h2]
  linarith

theorem sum_ite_I (s : Finset (ℕ × ℕ)) (I : ℕ × ℕ → ℕ) (m : ℕ) (hI : ∀ k ∈ s, I k < m)
    (w : ℕ → ℝ) (p : ℕ × ℕ → ℝ) (i : ℕ) (hi : i ≤ m) :
    ∑ i' ∈ range i, w i' * ∑ k ∈ s, (if I k = i' then p k else 0) =
      ∑ k ∈ s.filter (fun k => I k < i), w (I k) * p k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem forward (m n : ℕ) (x y f g : ℕ → ℝ)
    (hx : ∀ i, x i < 0) (hy : ∀ j, 0 < y j)
    (hxmono : ∀ i < m, ∀ k < m, i ≤ k → x i ≤ x k)
    (hymono : ∀ j < n, ∀ k < n, j ≤ k → y j ≤ y k)
    (D : ℝ) (hD : 0 ≤ D) (h : Pieces m n x y f g D) :
    pref (fun i => -x i * f i) m = pref (fun j => y j * g j) n ∧
      diameter m n x y (fun i => -x i * f i) (fun j => y j * g j) ≤ D := by
  obtain ⟨s, I, J, p, q, hs, hfs, hgs⟩ := h
  -- prefix identities
  have hA : ∀ i ≤ m, pref (fun i => -x i * f i) i =
      ∑ k ∈ s.filter (fun k => I k < i), y (J k) * q k := by
    intro i hi
    unfold pref
    rw [show ∑ i' ∈ range i, -x i' * f i' =
        ∑ i' ∈ range i, -x i' * ∑ k ∈ s, (if I k = i' then p k else 0) from
        Finset.sum_congr rfl (fun i' hi' => by rw [hfs i' (by simp at hi'; omega)]),
      sum_ite_I s I m (fun k hk => (hs k hk).1) (fun i => -x i) p i hi]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := (hs k (Finset.mem_filter.1 hk).1).2.2.2.2.1
    linarith
  have hB : ∀ j ≤ n, pref (fun j => y j * g j) j =
      ∑ k ∈ s.filter (fun k => J k < j), y (J k) * q k := by
    intro j hj
    unfold pref
    rw [show ∑ j' ∈ range j, y j' * g j' =
        ∑ j' ∈ range j, y j' * ∑ k ∈ s, (if J k = j' then q k else 0) from
        Finset.sum_congr rfl (fun j' hj' => by rw [hgs j' (by simp at hj'; omega)])]
    exact sum_ite_I s J n (fun k hk => (hs k hk).2.1) y q j hj
  have hsA : s.filter (fun k => I k < m) = s :=
    Finset.filter_true_of_mem (fun k hk => (hs k hk).1)
  have hsB : s.filter (fun k => J k < n) = s :=
    Finset.filter_true_of_mem (fun k hk => (hs k hk).2.1)
  refine ⟨by rw [hA m le_rfl, hB n le_rfl, hsA, hsB], ?_⟩
  unfold diameter
  apply Finset.max'_le
  intro t ht
  unfold thresholds at ht
  rw [Finset.mem_insert, Finset.mem_image] at ht
  rcases ht with rfl | ⟨⟨i, j⟩, hij, rfl⟩
  · exact hD
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
  obtain ⟨⟨hi, hj⟩, hlt⟩ := hij
  simp only at hlt ⊢
  by_contra hc
  push_neg at hc
  rw [hA (i + 1) (by omega), hB j (by omega)] at hlt
  have hsub : s.filter (fun k => I k < i + 1) ⊆ s.filter (fun k => J k < j) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    by_contra hJ
    push_neg at hJ
    obtain ⟨hIm, hJn, -, -, -, hDk⟩ := hs k hk.1
    have e1 := hxmono (I k) hIm i hi (by omega)
    have e2 := hymono j hj (J k) hJn hJ
    linarith
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun k => y (J k) * q k)
    (fun k hk _ => mul_nonneg (hy _).le (hs k (Finset.mem_filter.1 hk).1).2.2.2.1)
  linarith

theorem backward (m n : ℕ) (x y f g : ℕ → ℝ)
    (hx : ∀ i, x i < 0) (hy : ∀ j, 0 < y j)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (D : ℝ)
    (htot : pref (fun i => -x i * f i) m = pref (fun j => y j * g j) n)
    (hdiam : diameter m n x y (fun i => -x i * f i) (fun j => y j * g j) ≤ D) :
    Pieces m n x y f g D := by
  set a : ℕ → ℝ := fun i => -x i * f i with ha_def
  set b : ℕ → ℝ := fun j => y j * g j with hb_def
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (by linarith [hx i]) (hf i)
  have hb : ∀ j, 0 ≤ b j := fun j => mul_nonneg (hy j).le (hg j)
  refine ⟨((range m) ×ˢ (range n)).filter (fun k => 0 < tr a b k.1 k.2), Prod.fst, Prod.snd,
    fun k => tr a b k.1 k.2 / (-x k.1), fun k => tr a b k.1 k.2 / y k.2, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
    obtain ⟨⟨hi, hj⟩, hpos⟩ := hk
    have hxk := hx k.1
    have hyk := hy k.2
    refine ⟨hi, hj, div_nonneg hpos.le (by linarith), div_nonneg hpos.le hyk.le, ?_, ?_⟩
    · field_simp
      simp [hxk.ne]
    · refine le_trans ?_ hdiam
      unfold diameter
      apply Finset.le_max'
      unfold thresholds
      rw [Finset.mem_insert, Finset.mem_image]
      right
      refine ⟨k, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi, hj⟩, tr_pos a b ha hb _ _ hpos⟩
  · intro i hi
    rw [Finset.sum_filter_of_ne (fun k _ hk => by
      by_contra hc
      apply hk
      have : tr a b k.1 k.2 = 0 := le_antisymm (not_lt.1 hc) (tr_nonneg a b ha hb _ _)
      simp [this])]
    rw [Finset.sum_product]
    simp only
    rw [Finset.sum_congr rfl (fun i' _ => show (∑ j ∈ range n,
        if i' = i then tr a b i' j / -x i' else 0) =
        if i' = i then ∑ j ∈ range n, tr a b i' j / -x i' else 0 by split_ifs <;> simp)]
    · rw [Finset.sum_ite_eq' (range m) i, if_pos (Finset.mem_range.2 hi), ← Finset.sum_div,
        tr_sum a b ha hb m n htot i hi]
      have hxi := hx i
      simp only [ha_def]
      field_simp
      exact mul_div_cancel_left₀ _ hxi.ne
  · intro j hj
    rw [Finset.sum_filter_of_ne (fun k _ hk => by
      by_contra hc
      apply hk
      have : tr a b k.1 k.2 = 0 := le_antisymm (not_lt.1 hc) (tr_nonneg a b ha hb _ _)
      simp [this])]
    rw [Finset.sum_product_right]
    simp only
    rw [Finset.sum_congr rfl (fun j' _ => show (∑ i ∈ range m,
        if j' = j then tr a b i j' / y j' else 0) =
        if j' = j then ∑ i ∈ range m, tr a b i j' / y j' else 0 by split_ifs <;> simp)]
    · rw [Finset.sum_ite_eq' (range n) j, if_pos (Finset.mem_range.2 hj), ← Finset.sum_div]
      rw [Finset.sum_congr rfl (fun i _ => tr_symm a b ha hb i j),
        tr_sum b a hb ha n m htot.symm j hj]
      have hyj := hy j
      simp only [hb_def]
      field_simp

end OMA.P207274

theorem OMA.solution : type_of% @OMA.S_mo_207274.main := by
  intro m n x y f g hx hy hf hg hxmono hymono D hD
  exact ⟨OMA.P207274.forward m n x y f g hx hy hxmono hymono D hD,
    fun h => OMA.P207274.backward m n x y f g hx hy hf hg D h.1 h.2⟩
