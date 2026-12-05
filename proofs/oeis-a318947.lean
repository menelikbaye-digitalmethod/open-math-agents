import OMAStatements.S_oeis_a318947

namespace OMA.S_oeis_a318947

open PowerSeries BigOperators

private def hill (m : ℕ) : List Bool :=
  List.replicate m true ++ List.replicate m false

private def wrap (l : List Bool) : List Bool :=
  true :: (l ++ [false])

private def N (n : ℕ) : ℕ :=
  (nonDecDyckPaths n).card

/-! ### Basic `height` lemmas -/

private lemma height_nil : height [] = 0 := rfl

private lemma height_cons (b : Bool) (l : List Bool) :
    height (b :: l) = (if b then (1 : ℤ) else -1) + height l := by
  simp [height]

private lemma height_append (l1 l2 : List Bool) :
    height (l1 ++ l2) = height l1 + height l2 := by
  simp [height]

private lemma height_replicate_true (m : ℕ) :
    height (List.replicate m true) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, height_cons, if_pos rfl, ih]
      push_cast; ring

private lemma height_replicate_false (m : ℕ) :
    height (List.replicate m false) = -(m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, height_cons]
      simp [ih]

private lemma height_hill (m : ℕ) : height (hill m) = 0 := by
  simp [hill, height_append, height_replicate_true, height_replicate_false]

private lemma height_take_succ (l : List Bool) (i : ℕ) (hi : i < l.length) :
    height (l.take (i + 1)) = height (l.take i) + (if l[i] then (1 : ℤ) else -1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b t ih =>
      cases i with
      | zero => simp [height]
      | succ i =>
          simp only [List.take_succ_cons, height_cons, List.getElem_cons_succ]
          rw [ih i (by simpa using hi)]
          ring

private lemma height_take_parity (l : List Bool) (i : ℕ) (hi : i ≤ l.length) :
    ∃ k : ℤ, height (l.take i) = (i : ℤ) - 2 * k := by
  induction i with
  | zero => exact ⟨0, by simp [height]⟩
  | succ i ih =>
      obtain ⟨k, hk⟩ := ih (Nat.le_of_lt hi)
      rw [height_take_succ l i hi, hk]
      cases l[i]
      · refine ⟨k + 1, ?_⟩; simp; ring
      · refine ⟨k, ?_⟩; simp; ring

private lemma height_mod_two_zero {l : List Bool} {i : ℕ} (hi : i ≤ l.length)
    (h0 : height (l.take i) = 0) : 2 ∣ i := by
  obtain ⟨k, hk⟩ := height_take_parity l i hi
  rw [h0] at hk
  have hi2 : (i : ℤ) = 2 * k := by linarith
  have hk_nonneg : 0 ≤ k := by linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  rw [hm] at hi2
  have him : i = 2 * m := by exact_mod_cast hi2
  exact ⟨m, him⟩

private lemma height_step_abs (l : List Bool) (i : ℕ) (hi : i < l.length) :
    height (l.take (i + 1)) - height (l.take i) = 1 ∨
      height (l.take (i + 1)) - height (l.take i) = -1 := by
  rw [height_take_succ l i hi]
  cases l[i] <;> simp

/-! ### `IsDyckPath` properties -/

private lemma IsDyckPath_hill (m : ℕ) : IsDyckPath (hill m) := by
  refine ⟨fun i hi => ?_, height_hill m⟩
  by_cases him : i ≤ m
  · have htake : (hill m).take i = List.replicate i true := by
      unfold hill
      rw [List.take_append_of_le_length (by simp [him]), List.take_replicate, Nat.min_eq_left him]
    rw [htake, height_replicate_true]
    omega
  · have hm : m < i := by omega
    have hlen : (hill m).length = 2 * m := by simp [hill]; omega
    have htake : (hill m).take i = List.replicate m true ++ List.replicate (i - m) false := by
      unfold hill
      rw [List.take_append, List.take_replicate, Nat.min_eq_right (le_of_lt hm),
        List.length_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
    rw [htake, height_append, height_replicate_true, height_replicate_false]
    omega

private lemma IsDyckPath_append {l1 l2 : List Bool} (h1 : IsDyckPath l1) (h2 : IsDyckPath l2) :
    IsDyckPath (l1 ++ l2) := by
  refine ⟨fun i hi => ?_, by rw [height_append, h1.2, h2.2, add_zero]⟩
  by_cases hil : i ≤ l1.length
  · rw [List.take_append_of_le_length hil]
    exact h1.1 i hil
  · rw [List.take_append]
    have htake1 : l1.take i = l1 := List.take_of_length_le (by omega)
    rw [htake1, height_append, h1.2, zero_add]
    exact h2.1 (i - l1.length) (by simp only [List.length_append] at hi; omega)

private lemma IsDyckPath_drop {l : List Bool} {k : ℕ} (hl : IsDyckPath l) (hk : k ≤ l.length)
    (h0 : height (l.take k) = 0) : IsDyckPath (l.drop k) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hcat : l.take (k + i) = l.take k ++ (l.drop k).take i := by
      conv_lhs => rw [← List.take_append_drop k l]
      have hl_k : (l.take k).length = k := List.length_take_of_le hk
      rw [List.take_append, List.take_of_length_le (by omega), hl_k, Nat.add_sub_cancel_left]
    have hnonneg := hl.1 (k + i) (by simp only [List.length_drop] at hi; omega)
    rw [hcat, height_append, h0, zero_add] at hnonneg
    exact hnonneg
  · have hcat := List.take_append_drop k l
    have heq := congrArg height hcat
    rw [height_append, h0, zero_add, hl.2] at heq
    linarith

private lemma IsDyckPath_head_true {l : List Bool} (hl : IsDyckPath l) (hne : l ≠ []) :
    ∃ t, l = true :: t := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b t =>
      have h1 := hl.1 1 (by simp)
      cases b
      · simp [height] at h1
      · exact ⟨t, rfl⟩

private lemma IsDyckPath_last_false {l : List Bool} (hl : IsDyckPath l) (hne : l ≠ []) :
    ∃ p, l = p ++ [false] := by
  have hdl : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
  have ht : l.dropLast = l.take (l.length - 1) := List.dropLast_eq_take
  have hnonneg := hl.1 (l.length - 1) (Nat.sub_le _ _)
  rw [← ht] at hnonneg
  have hzero : height l.dropLast + height [l.getLast hne] = 0 := by
    rw [← height_append, hdl, hl.2]
  cases hlast : l.getLast hne
  · refine ⟨l.dropLast, ?_⟩
    rw [← hlast, hdl]
  · rw [hlast] at hzero
    have : height [true] = 1 := rfl
    linarith

private lemma IsDyckPath_wrap_of {l : List Bool} (hl : IsDyckPath l) :
    IsDyckPath (wrap l) ∧ ∀ i, 1 ≤ i → i < (wrap l).length → 1 ≤ height ((wrap l).take i) := by
  have hlen : (wrap l).length = l.length + 2 := by simp [wrap]
  have hpref : ∀ i, 1 ≤ i → i < (wrap l).length → 1 ≤ height ((wrap l).take i) := by
    intro i hi1 hi2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    simp only [wrap, List.take_succ_cons, height_cons]
    have hj : j ≤ l.length := by omega
    rw [List.take_append_of_le_length hj]
    have := hl.1 j hj
    simp only [↓reduceIte]
    linarith
  refine ⟨⟨fun i hi => ?_, ?_⟩, hpref⟩
  · by_cases hi0 : i = 0
    · subst hi0; simp [height]
    · by_cases hilt : i < (wrap l).length
      · have := hpref i (by omega) hilt; omega
      · have hieq : i = (wrap l).length := by omega
        subst hieq
        rw [List.take_length, wrap, height_cons, height_append, hl.2]
        simp [height_cons, height_nil]
  · simp [wrap, height_cons, height_append, hl.2, height_nil]

private lemma IsDyckPath_of_wrap {l : List Bool}
    (hdy : IsDyckPath (wrap l)) (hpos : ∀ i, 1 ≤ i → i < (wrap l).length → 1 ≤ height ((wrap l).take i)) :
    IsDyckPath l := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h := hpos (i + 1) (by omega) (by simp [wrap]; omega)
    simp only [wrap, List.take_succ_cons, height_cons, ↓reduceIte] at h
    rw [List.take_append_of_le_length hi] at h
    omega
  · have h := hdy.2
    simp only [wrap, height_cons, height_append, height_nil, Bool.false_eq_true, ↓reduceIte] at h
    linarith

/-! ### `valleys` properties -/

private lemma valleys_shift (l : List Bool) (h : ℤ) :
    valleys h l = (valleys 0 l).map (· + h) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l h with
  | _ n ih =>
      rcases l with _ | ⟨b1, _ | ⟨b2, t⟩⟩
      · simp [valleys]
      · cases b1 <;> simp [valleys]
      · cases b1 <;> cases b2
        · have h1 := ih (t.length + 1) (by simp [← hn]) (false :: t) (h - 1) rfl
          have h2 := ih (t.length + 1) (by simp [← hn]) (false :: t) (-1) rfl
          simp only [valleys, zero_sub] at h1 h2 ⊢
          rw [h1, h2, List.map_map]
          congr 1; ext x; dsimp; ring
        · have h1 := ih (t.length + 1) (by simp [← hn]) (true :: t) (h - 1) rfl
          have h2 := ih (t.length + 1) (by simp [← hn]) (true :: t) (-1) rfl
          simp only [valleys, zero_sub, List.map_cons] at h1 h2 ⊢
          congr 1
          · ring
          · rw [h1, h2, List.map_map]
            congr 1; ext x; dsimp; ring
        · have h1 := ih (t.length + 1) (by simp [← hn]) (false :: t) (h + 1) rfl
          have h2 := ih (t.length + 1) (by simp [← hn]) (false :: t) 1 rfl
          simp only [valleys, zero_add] at h1 h2 ⊢
          rw [h1, h2, List.map_map]
          congr 1; ext x; dsimp; ring
        · have h1 := ih (t.length + 1) (by simp [← hn]) (true :: t) (h + 1) rfl
          have h2 := ih (t.length + 1) (by simp [← hn]) (true :: t) 1 rfl
          simp only [valleys, zero_add] at h1 h2 ⊢
          rw [h1, h2, List.map_map]
          congr 1; ext x; dsimp; ring

private lemma valleys_append_false (l : List Bool) (h : ℤ) :
    valleys h (l ++ [false]) = valleys h l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l h with
  | _ n ih =>
      rcases l with _ | ⟨b1, _ | ⟨b2, t⟩⟩
      · simp [valleys]
      · cases b1 <;> simp [valleys]
      · cases b1 <;> cases b2
        · exact ih (t.length + 1) (by simp [← hn]) (false :: t) (h - 1) rfl
        · simp only [List.cons_append, valleys]
          congr 1
          exact ih (t.length + 1) (by simp [← hn]) (true :: t) (h - 1) rfl
        · exact ih (t.length + 1) (by simp [← hn]) (false :: t) (h + 1) rfl
        · exact ih (t.length + 1) (by simp [← hn]) (true :: t) (h + 1) rfl

private lemma valleys_wrap (l : List Bool) :
    valleys 0 (wrap l) = (valleys 0 l).map (· + 1) := by
  simp only [wrap, valleys]
  rw [valleys_append_false, valleys_shift]
  simp

private lemma valleys_nonneg (l : List Bool) (h : ℤ)
    (hl : ∀ i ≤ l.length, 0 ≤ h + height (l.take i)) :
    ∀ v ∈ valleys h l, 0 ≤ v := by
  induction hn : l.length using Nat.strong_induction_on generalizing l h with
  | _ n ih =>
      rcases l with _ | ⟨b1, _ | ⟨b2, t⟩⟩
      · simp [valleys]
      · cases b1 <;> simp [valleys]
      · have step_inv (b : Bool) (r : List Bool) (hr : b :: r = b1 :: b2 :: t) :
            ∀ i ≤ r.length, 0 ≤ (h + (if b then (1 : ℤ) else -1)) + height (r.take i) := by
          intro i hi
          have := hl (i + 1) (by rw [← hr]; simp; omega)
          rw [← hr, List.take_succ_cons, height_cons] at this
          linarith
        cases b1 <;> cases b2
        · exact ih (t.length + 1) (by simp [← hn]) (false :: t) (h - 1) (by
            simpa [sub_eq_add_neg] using step_inv false (false :: t) rfl) rfl
        · intro v hv
          simp only [valleys, List.mem_cons] at hv
          rcases hv with rfl | hv
          · have h1 := hl 1 (by simp)
            simp [height] at h1
            linarith
          · exact ih (t.length + 1) (by simp [← hn]) (true :: t) (h - 1) (by
              simpa [sub_eq_add_neg] using step_inv false (true :: t) rfl) rfl _ hv
        · exact ih (t.length + 1) (by simp [← hn]) (false :: t) (h + 1) (by
            simpa using step_inv true (false :: t) rfl) rfl
        · exact ih (t.length + 1) (by simp [← hn]) (true :: t) (h + 1) (by
            simpa using step_inv true (true :: t) rfl) rfl

private lemma valleys_replicate_true_append (m : ℕ) (r : List Bool) (h : ℤ) :
    valleys h (List.replicate m true ++ r) = valleys (h + m) r := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, valleys]
      rw [ih (h + 1)]
      congr 1; push_cast; ring

private lemma valleys_false_nil (h : ℤ) : valleys h [false] = [] := rfl
private lemma valleys_true_cons (h : ℤ) (l : List Bool) :
    valleys h (true :: l) = valleys (h + 1) l := rfl
private lemma valleys_false_false (h : ℤ) (l : List Bool) :
    valleys h (false :: false :: l) = valleys (h - 1) (false :: l) := rfl
private lemma valleys_false_true (h : ℤ) (l : List Bool) :
    valleys h (false :: true :: l) = (h - 1) :: valleys (h - 1) (true :: l) := rfl

private lemma valleys_replicate_false (m : ℕ) (h : ℤ) :
    valleys h (List.replicate m false) = [] := by
  induction m generalizing h with
  | zero => simp [valleys]
  | succ m ih =>
      rw [List.replicate_succ]
      cases m with
      | zero => exact valleys_false_nil h
      | succ m =>
          rw [List.replicate_succ, valleys_false_false, ← List.replicate_succ]
          exact ih (h - 1)

private lemma valleys_hill (m : ℕ) (h : ℤ) : valleys h (hill m) = [] := by
  rw [hill, valleys_replicate_true_append, valleys_replicate_false]

private lemma valleys_replicate_false_cons_true (k : ℕ) (t : List Bool) (h : ℤ) :
    valleys h (List.replicate k false ++ false :: true :: t) =
      (h - k - 1) :: valleys (h - k - 1) (true :: t) := by
  induction k generalizing h with
  | zero => simp [valleys_false_true]
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      cases k with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, valleys_false_false, valleys_false_true,
            Nat.cast_one]
          ring_nf
      | succ k =>
          rw [List.replicate_succ, List.cons_append, valleys_false_false, ← List.cons_append,
            ← List.replicate_succ, ih (h - 1)]
          push_cast; ring_nf

private lemma valleys_hill_append_true (m : ℕ) (hm : 1 ≤ m) (t : List Bool) :
    valleys 0 (hill m ++ (true :: t)) = 0 :: valleys 0 (true :: t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [hill, List.append_assoc, valleys_replicate_true_append, zero_add]
  have hr : List.replicate (k + 1) false = List.replicate k false ++ [false] :=
    List.replicate_succ'
  rw [hr, List.append_assoc, List.singleton_append, valleys_replicate_false_cons_true]
  push_cast
  ring_nf

private lemma valleys_append_last_false_cons_true (p t : List Bool) (h : ℤ) :
    valleys h ((p ++ [false]) ++ (true :: t)) =
      valleys h p ++ (h + height p - 1) :: valleys (h + height p - 1) (true :: t) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p h with
  | _ n ih =>
      rcases p with _ | ⟨b1, _ | ⟨b2, q⟩⟩
      · simp [valleys_false_true, valleys, height]
      · cases b1
        · rw [List.append_assoc, List.singleton_append, List.singleton_append,
            valleys_false_false, valleys_false_true, valleys_false_nil, List.nil_append,
            height_cons, height_nil]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring_nf
        · rw [List.append_assoc, List.singleton_append, List.singleton_append,
            valleys_true_cons, valleys_false_true, show valleys h [true] = [] from rfl,
            List.nil_append, height_cons, height_nil]
          simp only [↓reduceIte]
          ring_nf
      · cases b1 <;> cases b2
        · simp only [List.cons_append]
          rw [valleys_false_false, valleys_false_false]
          have := ih (q.length + 1) (by simp [← hn]) (false :: q) (h - 1) rfl
          simp only [List.cons_append] at this
          rw [this]
          have heq1 : h - 1 + height (false :: q) - 1 = h + height (false :: false :: q) - 1 := by
            simp [height_cons]; ring
          rw [heq1]
        · simp only [List.cons_append]
          rw [valleys_false_true, valleys_false_true]
          have := ih (q.length + 1) (by simp [← hn]) (true :: q) (h - 1) rfl
          simp only [List.cons_append] at this
          rw [this, List.cons_append]
          have heq1 : h - 1 + height (true :: q) - 1 = h + height (false :: true :: q) - 1 := by
            simp [height_cons]; ring
          rw [heq1]
        · simp only [List.cons_append]
          conv_lhs => rw [valleys_true_cons]
          conv_rhs =>
            arg 1
            rw [valleys_true_cons]
          have := ih (q.length + 1) (by simp [← hn]) (false :: q) (h + 1) rfl
          simp only [List.cons_append] at this
          rw [this]
          have heq1 : h + 1 + height (false :: q) - 1 = h + height (true :: false :: q) - 1 := by
            simp only [height_cons, Bool.false_eq_true, ↓reduceIte]; ring
          rw [heq1]
        · simp only [List.cons_append]
          conv_lhs => rw [valleys_true_cons]
          conv_rhs =>
            arg 1
            rw [valleys_true_cons]
          have := ih (q.length + 1) (by simp [← hn]) (true :: q) (h + 1) rfl
          simp only [List.cons_append] at this
          rw [this]
          have heq1 : h + 1 + height (true :: q) - 1 = h + height (true :: true :: q) - 1 := by
            simp [height_cons]; ring
          rw [heq1]

private lemma all_false_of_valleys_nil_head_false (l : List Bool) (h : ℤ)
    (hv : valleys h (false :: l) = []) : ∃ b, false :: l = List.replicate (b + 1) false := by
  induction l generalizing h with
  | nil => exact ⟨0, rfl⟩
  | cons b t ih =>
      cases b
      · obtain ⟨k, hk⟩ := ih (h - 1) (by simpa [valleys] using hv)
        exact ⟨k + 1, by rw [List.replicate_succ, ← hk]⟩
      · simp [valleys] at hv

private lemma split_true_false_of_valleys_nil (l : List Bool) (h : ℤ) (hv : valleys h l = []) :
    ∃ a b, l = List.replicate a true ++ List.replicate b false := by
  induction l generalizing h with
  | nil => exact ⟨0, 0, rfl⟩
  | cons x t ih =>
      cases x
      · obtain ⟨b, hb⟩ := all_false_of_valleys_nil_head_false t h hv
        exact ⟨0, b + 1, by simpa using hb⟩
      · obtain ⟨a, b, hab⟩ := ih (h + 1) (by simpa [valleys] using hv)
        exact ⟨a + 1, b, by rw [List.replicate_succ, List.cons_append, hab]⟩

private lemma eq_hill_of_valleys_nil {l : List Bool} {m : ℕ}
    (hl_len : l.length = 2 * m) (hl_dyck : IsDyckPath l) (hv : valleys 0 l = []) :
    l = hill m := by
  obtain ⟨a, b, rfl⟩ := split_true_false_of_valleys_nil l 0 hv
  have hzero := hl_dyck.2
  rw [height_append, height_replicate_true, height_replicate_false] at hzero
  have hlen : a + b = 2 * m := by simpa using hl_len
  have ha : a = m := by omega
  have hb : b = m := by omega
  subst ha hb
  rfl

private lemma pairwise_le_map_add (L : List ℤ) (c : ℤ) :
    (L.map (· + c)).Pairwise (· ≤ ·) ↔ L.Pairwise (· ≤ ·) := by
  simp only [List.pairwise_map]
  constructor <;> intro h <;> exact h.imp (fun hx => by omega)

private lemma pairwise_le_zero_cons {L : List ℤ} (hL : ∀ v ∈ L, 0 ≤ v) :
    (0 :: L).Pairwise (· ≤ ·) ↔ L.Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun v hv => hL v hv, h⟩⟩

/-! ### Decomposition of `nonDecDyckPaths n` -/

private lemma mem_nonDecDyckPaths {n : ℕ} {l : List Bool} :
    l ∈ nonDecDyckPaths n ↔ l.length = 2 * n ∧ IsDyckPath l ∧ (valleys 0 l).Pairwise (· ≤ ·) := by
  unfold nonDecDyckPaths
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hdy, hpw⟩
    exact ⟨by simp, hdy, hpw⟩
  · rintro ⟨hlen, hdy, hpw⟩
    refine ⟨⟨fun i => l.get (i.cast hlen.symm), ?_⟩, hdy, hpw⟩
    refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
    simp

private lemma hill_append_mem {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {l' : List Bool}
    (hl' : l' ∈ nonDecDyckPaths (n - m)) :
    hill m ++ l' ∈ nonDecDyckPaths n := by
  rw [mem_nonDecDyckPaths] at hl' ⊢
  rcases hl' with ⟨hlen', hdy', hpw'⟩
  have hlen : (hill m ++ l').length = 2 * n := by
    simp only [List.length_append, hill, List.length_replicate, hlen']
    omega
  have hne' : l' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'; omega
  obtain ⟨t, rfl⟩ := IsDyckPath_head_true hdy' hne'
  refine ⟨hlen, IsDyckPath_append (IsDyckPath_hill m) hdy', ?_⟩
  rw [valleys_hill_append_true m hm t]
  exact (pairwise_le_zero_cons (valleys_nonneg (true :: t) 0 (fun i hi => by simpa using hdy'.1 i hi))).2 hpw'

private lemma wrap_mem {n : ℕ} (hn : 1 ≤ n) {l'' : List Bool} (hl'' : l'' ∈ nonDecDyckPaths (n - 1)) :
    wrap l'' ∈ nonDecDyckPaths n := by
  rw [mem_nonDecDyckPaths] at hl'' ⊢
  rcases hl'' with ⟨hlen'', hdy'', hpw''⟩
  refine ⟨by simp [wrap, hlen'']; omega, (IsDyckPath_wrap_of hdy'').1, ?_⟩
  rw [valleys_wrap]
  exact (pairwise_le_map_add _ 1).2 hpw''

private lemma nonDecDyckPaths_decomp {n : ℕ} (hn : 1 ≤ n) {l : List Bool}
    (hl : l ∈ nonDecDyckPaths n) :
    (∃ m ∈ Finset.Ico 1 n, ∃ l' ∈ nonDecDyckPaths (n - m), l = hill m ++ l') ∨
      (∃ l'' ∈ nonDecDyckPaths (n - 1), l = wrap l'') := by
  rw [mem_nonDecDyckPaths] at hl
  rcases hl with ⟨hlen, hdy, hpw⟩
  let S : Finset ℕ := (Finset.Icc 1 (2 * n)).filter fun i => height (l.take i) = 0
  have h2n_mem : 2 * n ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, by rw [← hlen, List.take_length, hdy.2]⟩
  have hS_ne : S.Nonempty := ⟨2 * n, h2n_mem⟩
  let i0 := S.min' hS_ne
  have hi0_mem : i0 ∈ S := Finset.min'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi0_mem
  rcases hi0_mem with ⟨⟨hi0_1, hi0_le⟩, hi0_h⟩
  have hi0_even : 2 ∣ i0 := height_mod_two_zero (by omega) hi0_h
  obtain ⟨m, hm_eq⟩ := hi0_even
  have hm_1 : 1 ≤ m := by omega
  have hm_n : m ≤ n := by omega
  have hpos_lt : ∀ i, 1 ≤ i → i < i0 → 1 ≤ height (l.take i) := by
    intro i hi1 hi2
    have hge := hdy.1 i (by omega)
    have hne : height (l.take i) ≠ 0 := by
      intro hz
      have him : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hi1, by omega⟩, hz⟩
      have := Finset.min'_le S i him
      omega
    omega
  by_cases hmn : m = n
  · right
    rcases hmn with rfl
    have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    obtain ⟨t, ht⟩ := IsDyckPath_head_true hdy hne
    have hne_t : t ≠ [] := by
      intro ht0; rw [ht0] at ht; rw [ht] at hdy; simp [IsDyckPath, height] at hdy
    obtain ⟨l'', hl''_eq⟩ := IsDyckPath_last_false hdy hne
    have hlen_l'' : l''.length = 2 * m - 1 := by
      have := congrArg List.length hl''_eq
      simp [hlen] at this; omega
    have hhead_l'' : l'' ≠ [] := by intro h; rw [h] at hlen_l''; simp at hlen_l''; omega
    obtain ⟨r, hr⟩ : ∃ r, l'' = true :: r := by
      cases l'' with
      | nil => exact absurd rfl hhead_l''
      | cons b r =>
          have h1 : l.head? = some b := by rw [hl''_eq]; simp
          rw [ht] at h1
          simp only [List.head?_cons, Option.some.injEq] at h1
          subst h1
          exact ⟨r, rfl⟩
    have hl_wrap : l = wrap r := by rw [hl''_eq, hr]; rfl
    have hpos_r : ∀ i, 1 ≤ i → i < (wrap r).length → 1 ≤ height ((wrap r).take i) := by
      intro i hi1 hilt
      rw [← hl_wrap] at hilt ⊢
      exact hpos_lt i hi1 (by rw [hm_eq, ← hlen]; exact hilt)
    have hdy_w : IsDyckPath (wrap r) := hl_wrap ▸ hdy
    have hdy_r : IsDyckPath r := IsDyckPath_of_wrap hdy_w hpos_r
    have hlen_r : r.length = 2 * (m - 1) := by
      have := congrArg List.length hl_wrap
      simp [wrap, hlen] at this; omega
    have hpw_r : (valleys 0 r).Pairwise (· ≤ ·) := by
      rw [hl_wrap, valleys_wrap] at hpw
      exact (pairwise_le_map_add _ 1).1 hpw
    refine ⟨r, mem_nonDecDyckPaths.mpr ⟨hlen_r, hdy_r, hpw_r⟩, hl_wrap⟩
  · left
    have hmltn : m < n := by omega
    let l1 := l.take i0
    let l2 := l.drop i0
    have hl_split : l = l1 ++ l2 := (List.take_append_drop i0 l).symm
    have hl1_len : l1.length = 2 * m := by
      simp only [l1, List.length_take]
      omega
    have hl2_len : l2.length = 2 * (n - m) := by
      simp only [l2, List.length_drop, hlen, hm_eq]
      omega
    have hl1_dy : IsDyckPath l1 := by
      refine ⟨fun i hi => ?_, hi0_h⟩
      rw [List.take_take, Nat.min_eq_left (by rw [hl1_len, ← hm_eq] at hi; exact hi)]
      exact hdy.1 i (by rw [hl1_len, ← hm_eq] at hi; omega)
    have hl2_dy : IsDyckPath l2 := IsDyckPath_drop hdy (by omega) hi0_h
    have hl1_ne : l1 ≠ [] := by intro h; rw [h] at hl1_len; simp at hl1_len; omega
    have hl2_ne : l2 ≠ [] := by intro h; rw [h] at hl2_len; simp at hl2_len; omega
    obtain ⟨p, hp⟩ := IsDyckPath_last_false hl1_dy hl1_ne
    obtain ⟨t, ht⟩ := IsDyckPath_head_true hl2_dy hl2_ne
    have hv_split : valleys 0 l = valleys 0 p ++ 0 :: valleys 0 (true :: t) := by
      rw [hl_split, hp, ht, valleys_append_last_false_cons_true]
      have hp_h : height p = 1 := by
        have := hl1_dy.2
        rw [hp, height_append] at this
        have hf : height [false] = -1 := rfl
        linarith
      rw [hp_h]
      simp
    have hv_l1_eq : valleys 0 l1 = valleys 0 p := by rw [hp, valleys_append_false]
    have hv_l1_ge1 : ∀ v ∈ valleys 0 l1, 1 ≤ v := by
      have hne_p : p ≠ [] := by
        intro hp0; rw [hp0] at hp; rw [hp] at hl1_dy; simp [IsDyckPath, height] at hl1_dy
      obtain ⟨r1, hr1⟩ : ∃ r1, p = true :: r1 := by
        cases p with
        | nil => exact absurd rfl hne_p
        | cons b r1 =>
            have hb : l1.head? = some b := by rw [hp]; simp
            obtain ⟨u, hu⟩ := IsDyckPath_head_true hl1_dy hl1_ne
            rw [hu] at hb; simp at hb; subst hb; exact ⟨r1, rfl⟩
      have hl1_wrap : l1 = wrap r1 := by rw [hp, hr1]; rfl
      rw [hl1_wrap, valleys_wrap]
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      have hr1_dy : IsDyckPath r1 := by
        refine IsDyckPath_of_wrap (hl1_wrap ▸ hl1_dy) fun i hi1 hilt => ?_
        rw [← hl1_wrap] at hilt ⊢
        have hi_lt : i < i0 := by rw [hl1_len, ← hm_eq] at hilt; exact hilt
        have : (l1.take i) = l.take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]
        exact hpos_lt i hi1 hi_lt
      have hw0 := valleys_nonneg r1 0 (fun i hi => by simpa using hr1_dy.1 i hi) w hw
      omega
    have hv_l1_nil : valleys 0 l1 = [] := by
      by_contra hne_v
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne_v
      have hv1 := hv_l1_ge1 v hv
      rw [hv_l1_eq] at hv
      rw [hv_split] at hpw
      have hle : v ≤ 0 := (List.pairwise_append.1 hpw).2.2 v hv 0 (by simp)
      omega
    have hl1_hill : l1 = hill m := eq_hill_of_valleys_nil hl1_len hl1_dy hv_l1_nil
    have hpw_l2 : (valleys 0 l2).Pairwise (· ≤ ·) := by
      rw [hv_split, ← ht] at hpw
      exact ((List.pairwise_append.1 hpw).2.1).of_cons
    refine ⟨m, Finset.mem_Ico.mpr ⟨hm_1, hmltn⟩, l2,
      mem_nonDecDyckPaths.mpr ⟨hl2_len, hl2_dy, hpw_l2⟩, ?_⟩
    rw [hl_split, hl1_hill]

/-! ### Disjointness and injectivity of the decomposition -/

private lemma hill_append_inj {m : ℕ} : Function.Injective (fun l' => hill m ++ l') :=
  List.append_right_injective _

private lemma wrap_inj : Function.Injective wrap := by
  intro a b hab
  simp only [wrap, List.cons.injEq, true_and, List.append_cancel_right_eq] at hab
  exact hab

private lemma first_return_hill_append {m : ℕ} (hm : 1 ≤ m) (l' : List Bool) :
    (∀ i, 1 ≤ i → i < 2 * m → 1 ≤ height ((hill m ++ l').take i)) ∧
      height ((hill m ++ l').take (2 * m)) = 0 := by
  have hlen_hill : (hill m).length = 2 * m := by simp [hill]; omega
  refine ⟨fun i hi1 hi2 => ?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega)]
    by_cases him : i ≤ m
    · have ht : (hill m).take i = List.replicate i true := by
        unfold hill; rw [List.take_append_of_le_length (by simp [him]), List.take_replicate, Nat.min_eq_left him]
      rw [ht, height_replicate_true]; omega
    · have ht : (hill m).take i = List.replicate m true ++ List.replicate (i - m) false := by
        unfold hill; rw [List.take_append, List.take_replicate, Nat.min_eq_right (by omega),
          List.length_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
      rw [ht, height_append, height_replicate_true, height_replicate_false]; omega
  · rw [List.take_append_of_le_length (by omega), ← hlen_hill, List.take_length, height_hill]

private lemma hill_append_disj_hill_append {m1 m2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hne : m1 ≠ m2) {l1 l2 : List Bool} :
    hill m1 ++ l1 ≠ hill m2 ++ l2 := by
  intro heq
  wlog hlt : m1 < m2 generalizing m1 m2 l1 l2
  · exact this hm2 hm1 hne.symm heq.symm (by omega)
  have h0 := (first_return_hill_append hm1 l1).2
  have hpos := (first_return_hill_append hm2 l2).1 (2 * m1) (by omega) (by omega)
  rw [heq] at h0
  omega

private lemma hill_append_disj_wrap {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {l' l'' : List Bool}
    (hl'' : l'' ∈ nonDecDyckPaths (n - 1)) :
    hill m ++ l' ≠ wrap l'' := by
  intro heq
  rw [mem_nonDecDyckPaths] at hl''
  have h0 := (first_return_hill_append hm l').2
  have hpos := (IsDyckPath_wrap_of hl''.2.1).2 (2 * m) (by omega) (by simp [wrap, hl''.1]; omega)
  rw [heq] at h0
  omega

/-! ### Recurrence relations for `N`, `T n 0`, and `T n 1` -/

private lemma nonDecDyckPaths_zero : nonDecDyckPaths 0 = {[]} := by
  ext l
  rw [mem_nonDecDyckPaths, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _⟩
    exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
  · rintro rfl
    exact ⟨rfl, ⟨fun i hi => by simp [height], rfl⟩, List.Pairwise.nil⟩

private lemma N_zero : N 0 = 1 := by simp [N, nonDecDyckPaths_zero]
private lemma T_zero_zero : T 0 0 = 0 := by simp [T, nonDecDyckPaths_zero, valleys]
private lemma T_zero_one : T 0 1 = 0 := by simp [T, nonDecDyckPaths_zero, valleys]

private lemma nonDecDyckPaths_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    nonDecDyckPaths n =
      ((Finset.Ico 1 n).biUnion (fun m => (nonDecDyckPaths (n - m)).image (fun l' => hill m ++ l'))) ∪
        ((nonDecDyckPaths (n - 1)).image wrap) := by
  ext l
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hl
    rcases nonDecDyckPaths_decomp hn hl with ⟨m, hm, l', hl', rfl⟩ | ⟨l'', hl'', rfl⟩
    · exact Or.inl ⟨m, hm, l', hl', rfl⟩
    · exact Or.inr ⟨l'', hl'', rfl⟩
  · rintro (⟨m, hm, l', hl', rfl⟩ | ⟨l'', hl'', rfl⟩)
    · rw [Finset.mem_Ico] at hm
      exact hill_append_mem hm.1 hm.2 hl'
    · exact wrap_mem hn hl''

private lemma sum_nonDecDyckPaths {n : ℕ} (hn : 1 ≤ n) (f : List Bool → ℕ) :
    ∑ l ∈ nonDecDyckPaths n, f l =
      (∑ m ∈ Finset.Ico 1 n, ∑ l' ∈ nonDecDyckPaths (n - m), f (hill m ++ l')) +
        ∑ l'' ∈ nonDecDyckPaths (n - 1), f (wrap l'') := by
  rw [nonDecDyckPaths_succ_eq hn, Finset.sum_union]
  · rw [Finset.sum_biUnion]
    · refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => ?_) ?_
      · exact Finset.sum_image (fun a _ b _ hab => hill_append_inj hab)
      · exact Finset.sum_image (fun a _ b _ hab => wrap_inj hab)
    · intro m1 hm1 m2 hm2 hne
      simp only [Finset.coe_Ico, Set.mem_Ico] at hm1 hm2
      rw [Function.onFun, Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨l1, _, rfl⟩
      rcases hx2 with ⟨l2, _, heq⟩
      exact hill_append_disj_hill_append hm1.1 hm2.1 hne heq.symm
  · rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨m, hm, l', _, rfl⟩
    rcases hx2 with ⟨l'', hl'', heq⟩
    rw [Finset.mem_Ico] at hm
    exact hill_append_disj_wrap hm.1 hm.2 hl'' heq.symm

private lemma N_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    N n = ∑ m ∈ Finset.Ico 1 n, N (n - m) + N (n - 1) := by
  unfold N
  simp only [Finset.card_eq_sum_ones]
  exact sum_nonDecDyckPaths hn (fun _ => 1)

private lemma count_hill_append_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {l' : List Bool}
    (hl' : l' ∈ nonDecDyckPaths (n - m)) :
    (valleys 0 (hill m ++ l')).count 0 = (valleys 0 l').count 0 + 1 := by
  rw [mem_nonDecDyckPaths] at hl'
  have hne : l' ≠ [] := by intro h; rw [h] at hl'; simp at hl'; omega
  obtain ⟨t, rfl⟩ := IsDyckPath_head_true hl'.2.1 hne
  rw [valleys_hill_append_true m hm t, List.count_cons_self]

private lemma count_hill_append_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {l' : List Bool}
    (hl' : l' ∈ nonDecDyckPaths (n - m)) :
    (valleys 0 (hill m ++ l')).count 1 = (valleys 0 l').count 1 := by
  rw [mem_nonDecDyckPaths] at hl'
  have hne : l' ≠ [] := by intro h; rw [h] at hl'; simp at hl'; omega
  obtain ⟨t, rfl⟩ := IsDyckPath_head_true hl'.2.1 hne
  rw [valleys_hill_append_true m hm t, List.count_cons_of_ne (by decide)]

private lemma count_wrap_zero {n : ℕ} {l'' : List Bool} (hl'' : l'' ∈ nonDecDyckPaths (n - 1)) :
    (valleys 0 (wrap l'')).count 0 = 0 := by
  rw [mem_nonDecDyckPaths] at hl''
  rw [valleys_wrap, List.count_eq_zero]
  intro hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨v, hv, hv1⟩
  have hv0 := valleys_nonneg l'' 0 (fun i hi => by simpa using hl''.2.1.1 i hi) v hv
  omega

private lemma count_wrap_one (l'' : List Bool) :
    (valleys 0 (wrap l'')).count 1 = (valleys 0 l'').count 0 := by
  rw [valleys_wrap]
  induction (valleys 0 l'') with
  | nil => simp
  | cons v t ih =>
      simp only [List.map_cons, List.count_cons]
      have hiff : (v + 1 == 1) = (v == 0) := by
        cases h : (v == 0) <;> simp_all <;> omega
      rw [hiff, ih]

private lemma T0_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    T n 0 = ∑ m ∈ Finset.Ico 1 n, (T (n - m) 0 + N (n - m)) := by
  unfold T
  rw [sum_nonDecDyckPaths hn]
  have hwrap : ∑ l'' ∈ nonDecDyckPaths (n - 1), (valleys 0 (wrap l'')).count 0 = 0 :=
    Finset.sum_eq_zero fun l'' hl'' => count_wrap_zero hl''
  rw [hwrap, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hs : ∑ l' ∈ nonDecDyckPaths (n - m), (valleys 0 (hill m ++ l')).count 0 =
      ∑ l' ∈ nonDecDyckPaths (n - m), ((valleys 0 l').count 0 + 1) :=
    Finset.sum_congr rfl fun l' hl' => count_hill_append_zero hm.1 hm.2 hl'
  rw [hs, Finset.sum_add_distrib]
  simp [N, T]

private lemma T1_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    T n 1 = ∑ m ∈ Finset.Ico 1 n, T (n - m) 1 + T (n - 1) 0 := by
  unfold T
  rw [sum_nonDecDyckPaths hn]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    exact Finset.sum_congr rfl fun l' hl' => count_hill_append_one hm.1 hm.2 hl'
  · exact Finset.sum_congr rfl fun l'' _ => count_wrap_one l''

private lemma sum_Ico_reflect (f : ℕ → ℕ) (n : ℕ) :
    ∑ m ∈ Finset.Ico 1 n, f (n - m) = ∑ j ∈ Finset.Ico 1 n, f j := by
  refine Finset.sum_bij' (fun m _ => n - m) (fun j _ => n - j) ?_ ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro m hm; rw [Finset.mem_Ico] at hm; omega
  · intro j hj; rw [Finset.mem_Ico] at hj; omega
  · intro _ _; rfl

private lemma N_one : N 1 = 1 := by
  have h := N_rec_sum (le_refl 1)
  simpa [N_zero] using h

private lemma T0_one : T 1 0 = 0 := by
  have h := T0_rec_sum (le_refl 1)
  simpa using h

private lemma T1_one : T 1 1 = 0 := by
  have h := T1_rec_sum (le_refl 1)
  simpa [T_zero_zero] using h

private lemma N_rec_2 (k : ℕ) :
    (N (k + 2) : ℤ) = 3 * N (k + 1) - N k := by
  have h1 := N_rec_sum (by omega : 1 ≤ k + 2)
  have h2 := N_rec_sum (by omega : 1 ≤ k + 1)
  rw [sum_Ico_reflect] at h1 h2
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)] at h1
  have hz1 : (N (k + 2) : ℤ) = (∑ j ∈ Finset.Ico 1 (k + 1), N j : ℕ) + N (k + 1) + N (k + 1) := by
    exact_mod_cast h1
  have hz2 : (N (k + 1) : ℤ) = (∑ j ∈ Finset.Ico 1 (k + 1), N j : ℕ) + N k := by
    exact_mod_cast h2
  linarith

private lemma T0_rec_1 (k : ℕ) :
    (T (k + 2) 0 : ℤ) = 2 * T (k + 1) 0 + N (k + 1) := by
  have h1 := T0_rec_sum (by omega : 1 ≤ k + 2)
  have h2 := T0_rec_sum (by omega : 1 ≤ k + 1)
  rw [sum_Ico_reflect (fun j => T j 0 + N j)] at h1 h2
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)] at h1
  have hz1 : (T (k + 2) 0 : ℤ) =
      (∑ j ∈ Finset.Ico 1 (k + 1), (T j 0 + N j) : ℕ) + (T (k + 1) 0 + N (k + 1)) := by
    exact_mod_cast h1
  have hz2 : (T (k + 1) 0 : ℤ) = (∑ j ∈ Finset.Ico 1 (k + 1), (T j 0 + N j) : ℕ) := by
    exact_mod_cast h2
  linarith

private lemma T1_rec_1 (k : ℕ) :
    (T (k + 2) 1 : ℤ) = 2 * T (k + 1) 1 + T (k + 1) 0 - T k 0 := by
  have h1 := T1_rec_sum (by omega : 1 ≤ k + 2)
  have h2 := T1_rec_sum (by omega : 1 ≤ k + 1)
  rw [sum_Ico_reflect (fun j => T j 1)] at h1 h2
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)] at h1
  have hz1 : (T (k + 2) 1 : ℤ) =
      (∑ j ∈ Finset.Ico 1 (k + 1), T j 1 : ℕ) + T (k + 1) 1 + T (k + 1) 0 := by
    exact_mod_cast h1
  have hz2 : (T (k + 1) 1 : ℤ) = (∑ j ∈ Finset.Ico 1 (k + 1), T j 1 : ℕ) + T k 0 := by
    exact_mod_cast h2
  linarith

/-! ### Generating functions and order-4 recurrence -/

private lemma gf_N :
    (PowerSeries.mk fun n => (N n : ℤ)) * (1 - 3 * X + X ^ 2) = 1 - 2 * X := by
  let Nps : PowerSeries ℤ := PowerSeries.mk fun n => (N n : ℤ)
  have hpoly : 1 - 3 * (X : PowerSeries ℤ) + X ^ 2 =
      1 - PowerSeries.C (3 : ℤ) * X ^ 1 + X ^ 2 := by
    simp only [pow_one, map_ofNat]
  have hrhs_poly : (1 - 2 * (X : PowerSeries ℤ)) = 1 - PowerSeries.C (2 : ℤ) * X ^ 1 := by
    simp only [pow_one, map_ofNat]
  rw [hpoly, hrhs_poly]
  ext d
  have hlhs :
      PowerSeries.coeff d (Nps * (1 - PowerSeries.C (3 : ℤ) * X ^ 1 + X ^ 2)) =
        PowerSeries.coeff d Nps -
          3 * (if 1 ≤ d then PowerSeries.coeff (d - 1) Nps else 0) +
          (if 2 ≤ d then PowerSeries.coeff (d - 2) Nps else 0) := by
    rw [mul_add, mul_sub, mul_one]
    have hm1 : Nps * (PowerSeries.C (3 : ℤ) * X ^ 1) = PowerSeries.C (3 : ℤ) * (Nps * X ^ 1) := by ring
    rw [map_add, map_sub, hm1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow']
  have hrhs :
      PowerSeries.coeff d (1 - PowerSeries.C (2 : ℤ) * X ^ 1) =
        (if d = 0 then 1 else 0) - 2 * (if d = 1 then 1 else 0) := by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [hlhs, hrhs]
  rcases d with _ | _ | k
  · simp [Nps, N_zero]
  · simp [Nps, N_zero, N_one]
  · have hrec := N_rec_2 k
    simp only [Nps, PowerSeries.coeff_mk,
      show 1 ≤ k + 1 + 1 by omega, show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
      show k + 1 + 1 = k + 2 by omega]
    linarith

private lemma gf_T0 :
    (PowerSeries.mk fun n => (T n 0 : ℤ)) * (1 - 2 * X) =
      X * ((PowerSeries.mk fun n => (N n : ℤ)) - 1) := by
  let T0ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 0 : ℤ)
  let Nps : PowerSeries ℤ := PowerSeries.mk fun n => (N n : ℤ)
  have hpoly : 1 - 2 * (X : PowerSeries ℤ) = 1 - PowerSeries.C (2 : ℤ) * X ^ 1 := by
    simp only [pow_one, map_ofNat]
  rw [hpoly]
  ext d
  have hlhs :
      PowerSeries.coeff d (T0ps * (1 - PowerSeries.C (2 : ℤ) * X ^ 1)) =
        PowerSeries.coeff d T0ps - 2 * (if 1 ≤ d then PowerSeries.coeff (d - 1) T0ps else 0) := by
    rw [mul_sub, mul_one]
    have hm1 : T0ps * (PowerSeries.C (2 : ℤ) * X ^ 1) = PowerSeries.C (2 : ℤ) * (T0ps * X ^ 1) := by ring
    rw [map_sub, hm1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hrhs :
      PowerSeries.coeff d (X * (Nps - 1)) =
        if 1 ≤ d then PowerSeries.coeff (d - 1) Nps - (if d - 1 = 0 then 1 else 0) else 0 := by
    rw [show (X : PowerSeries ℤ) * (Nps - 1) = (Nps - 1) * X ^ 1 by ring,
      PowerSeries.coeff_mul_X_pow', map_sub, PowerSeries.coeff_one]
  rw [hlhs, hrhs]
  rcases d with _ | _ | k
  · simp [T0ps, T_zero_zero]
  · simp [T0ps, Nps, T_zero_zero, T0_one, N_zero]
  · have hrec := T0_rec_1 k
    simp only [T0ps, Nps, PowerSeries.coeff_mk,
      show 1 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 ≠ 0 by omega,
      show k + 1 + 1 = k + 2 by omega]
    linarith

private lemma gf_T1 :
    (PowerSeries.mk fun n => (T n 1 : ℤ)) * (1 - 2 * X) =
      X * (1 - X) * (PowerSeries.mk fun n => (T n 0 : ℤ)) := by
  let T1ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 1 : ℤ)
  let T0ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 0 : ℤ)
  have hpoly : 1 - 2 * (X : PowerSeries ℤ) = 1 - PowerSeries.C (2 : ℤ) * X ^ 1 := by
    simp only [pow_one, map_ofNat]
  have hrhs_poly : (X : PowerSeries ℤ) * (1 - X) = X ^ 1 - X ^ 2 := by ring
  rw [hpoly, hrhs_poly]
  ext d
  have hlhs :
      PowerSeries.coeff d (T1ps * (1 - PowerSeries.C (2 : ℤ) * X ^ 1)) =
        PowerSeries.coeff d T1ps - 2 * (if 1 ≤ d then PowerSeries.coeff (d - 1) T1ps else 0) := by
    rw [mul_sub, mul_one]
    have hm1 : T1ps * (PowerSeries.C (2 : ℤ) * X ^ 1) = PowerSeries.C (2 : ℤ) * (T1ps * X ^ 1) := by ring
    rw [map_sub, hm1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hrhs :
      PowerSeries.coeff d ((X ^ 1 - X ^ 2) * T0ps) =
        (if 1 ≤ d then PowerSeries.coeff (d - 1) T0ps else 0) -
          (if 2 ≤ d then PowerSeries.coeff (d - 2) T0ps else 0) := by
    rw [show (X ^ 1 - X ^ 2 : PowerSeries ℤ) * T0ps = T0ps * X ^ 1 - T0ps * X ^ 2 by ring,
      map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  rw [hlhs, hrhs]
  rcases d with _ | _ | k
  · simp [T1ps, T_zero_one]
  · simp [T1ps, T0ps, T_zero_one, T1_one, T_zero_zero]
  · have hrec := T1_rec_1 k
    simp only [T1ps, T0ps, PowerSeries.coeff_mk,
      show 1 ≤ k + 1 + 1 by omega, show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
      show k + 1 + 1 = k + 2 by omega]
    linarith

private lemma T_zero_two : T 0 2 = 0 := by simp [T, nonDecDyckPaths_zero, valleys]

private lemma count_hill_append_two {n m : ℕ} (hm : 1 ≤ m) (_hmn : m < n) {l' : List Bool}
    (hl' : l' ∈ nonDecDyckPaths (n - m)) :
    (valleys 0 (hill m ++ l')).count 2 = (valleys 0 l').count 2 := by
  rw [mem_nonDecDyckPaths] at hl'
  have hne : l' ≠ [] := by intro h; rw [h] at hl'; simp at hl'; omega
  obtain ⟨t, rfl⟩ := IsDyckPath_head_true hl'.2.1 hne
  rw [valleys_hill_append_true m hm t, List.count_cons_of_ne (by decide)]

private lemma count_wrap_two (l'' : List Bool) :
    (valleys 0 (wrap l'')).count 2 = (valleys 0 l'').count 1 := by
  rw [valleys_wrap]
  induction (valleys 0 l'') with
  | nil => simp
  | cons v t ih =>
      simp only [List.map_cons, List.count_cons]
      have hiff : (v + 1 == 2) = (v == 1) := by
        cases h : (v == 1)
        · simp_all; omega
        · simp_all
      rw [hiff, ih]

private lemma T2_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    T n 2 = ∑ m ∈ Finset.Ico 1 n, T (n - m) 2 + T (n - 1) 1 := by
  unfold T
  rw [sum_nonDecDyckPaths hn]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    exact Finset.sum_congr rfl fun l' hl' => count_hill_append_two hm.1 hm.2 hl'
  · exact Finset.sum_congr rfl fun l'' _ => count_wrap_two l''

private lemma T2_one : T 1 2 = 0 := by
  have h := T2_rec_sum (le_refl 1)
  simpa [T_zero_one] using h

private lemma T2_rec_1 (k : ℕ) :
    (T (k + 2) 2 : ℤ) = 2 * T (k + 1) 2 + T (k + 1) 1 - T k 1 := by
  have h1 := T2_rec_sum (by omega : 1 ≤ k + 2)
  have h2 := T2_rec_sum (by omega : 1 ≤ k + 1)
  rw [sum_Ico_reflect (fun j => T j 2)] at h1 h2
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)] at h1
  have hz1 : (T (k + 2) 2 : ℤ) =
      (∑ j ∈ Finset.Ico 1 (k + 1), T j 2 : ℕ) + T (k + 1) 2 + T (k + 1) 1 := by
    exact_mod_cast h1
  have hz2 : (T (k + 1) 2 : ℤ) = (∑ j ∈ Finset.Ico 1 (k + 1), T j 2 : ℕ) + T k 1 := by
    exact_mod_cast h2
  linarith

private lemma gf_T2 :
    (PowerSeries.mk fun n => (T n 2 : ℤ)) * (1 - 2 * X) =
      X * (1 - X) * (PowerSeries.mk fun n => (T n 1 : ℤ)) := by
  let T2ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 2 : ℤ)
  let T1ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 1 : ℤ)
  have hpoly : 1 - 2 * (X : PowerSeries ℤ) = 1 - PowerSeries.C (2 : ℤ) * X ^ 1 := by
    simp only [pow_one, map_ofNat]
  have hrhs_poly : (X : PowerSeries ℤ) * (1 - X) = X ^ 1 - X ^ 2 := by ring
  rw [hpoly, hrhs_poly]
  ext d
  have hlhs :
      PowerSeries.coeff d (T2ps * (1 - PowerSeries.C (2 : ℤ) * X ^ 1)) =
        PowerSeries.coeff d T2ps - 2 * (if 1 ≤ d then PowerSeries.coeff (d - 1) T2ps else 0) := by
    rw [mul_sub, mul_one]
    have hm1 : T2ps * (PowerSeries.C (2 : ℤ) * X ^ 1) = PowerSeries.C (2 : ℤ) * (T2ps * X ^ 1) := by ring
    rw [map_sub, hm1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hrhs :
      PowerSeries.coeff d ((X ^ 1 - X ^ 2) * T1ps) =
        (if 1 ≤ d then PowerSeries.coeff (d - 1) T1ps else 0) -
          (if 2 ≤ d then PowerSeries.coeff (d - 2) T1ps else 0) := by
    rw [show (X ^ 1 - X ^ 2 : PowerSeries ℤ) * T1ps = T1ps * X ^ 1 - T1ps * X ^ 2 by ring,
      map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  rw [hlhs, hrhs]
  rcases d with _ | _ | k
  · simp [T2ps, T_zero_two]
  · simp [T2ps, T1ps, T_zero_two, T2_one, T_zero_one]
  · have hrec := T2_rec_1 k
    simp only [T2ps, T1ps, PowerSeries.coeff_mk,
      show 1 ≤ k + 1 + 1 by omega, show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
      show k + 1 + 1 = k + 2 by omega]
    linarith

private lemma gf_main :
    (PowerSeries.mk fun n => (a n : ℤ)) * ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2)) =
      X ^ 4 * (1 - X) ^ 3 := by
  have ha_eq : (fun n => (a n : ℤ)) = (fun n => (T n 2 : ℤ)) := rfl
  rw [ha_eq]
  let T2ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 2 : ℤ)
  let T1ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 1 : ℤ)
  let T0ps : PowerSeries ℤ := PowerSeries.mk fun n => (T n 0 : ℤ)
  let Nps : PowerSeries ℤ := PowerSeries.mk fun n => (N n : ℤ)
  have hN1 : (Nps - 1) * (1 - 3 * X + X ^ 2) = X * (1 - X) := by
    rw [sub_mul, one_mul, gf_N]
    ring
  calc
    T2ps * ((1 - 2 * X) ^ 3 * (1 - 3 * X + X ^ 2))
        = (T2ps * (1 - 2 * X)) * (1 - 2 * X) ^ 2 * (1 - 3 * X + X ^ 2) := by ring
    _ = (X * (1 - X) * T1ps) * (1 - 2 * X) ^ 2 * (1 - 3 * X + X ^ 2) := by rw [gf_T2]
    _ = X * (1 - X) * (T1ps * (1 - 2 * X)) * (1 - 2 * X) * (1 - 3 * X + X ^ 2) := by ring
    _ = X * (1 - X) * (X * (1 - X) * T0ps) * (1 - 2 * X) * (1 - 3 * X + X ^ 2) := by rw [gf_T1]
    _ = X ^ 2 * (1 - X) ^ 2 * (T0ps * (1 - 2 * X)) * (1 - 3 * X + X ^ 2) := by ring
    _ = X ^ 2 * (1 - X) ^ 2 * (X * (Nps - 1)) * (1 - 3 * X + X ^ 2) := by rw [gf_T0]
    _ = X ^ 3 * (1 - X) ^ 2 * ((Nps - 1) * (1 - 3 * X + X ^ 2)) := by ring
    _ = X ^ 3 * (1 - X) ^ 2 * (X * (1 - X)) := by rw [hN1]
    _ = X ^ 4 * (1 - X) ^ 3 := by ring

private lemma a_rec_5 (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℤ) =
      9 * a (n - 1) - 31 * a (n - 2) + 50 * a (n - 3) - 36 * a (n - 4) + 8 * a (n - 5) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let A : PowerSeries ℤ := PowerSeries.mk fun m => (a m : ℤ)
  have hgf := congrArg (PowerSeries.coeff (k + 8)) gf_main
  have hpoly :
      (1 - 2 * (X : PowerSeries ℤ)) ^ 3 * (1 - 3 * X + X ^ 2) =
        1 - PowerSeries.C (9 : ℤ) * X ^ 1 + PowerSeries.C (31 : ℤ) * X ^ 2 -
          PowerSeries.C (50 : ℤ) * X ^ 3 + PowerSeries.C (36 : ℤ) * X ^ 4 -
          PowerSeries.C (8 : ℤ) * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hrhs_poly : (X : PowerSeries ℤ) ^ 4 * (1 - X) ^ 3 =
      X ^ 4 - PowerSeries.C (3 : ℤ) * X ^ 5 + PowerSeries.C (3 : ℤ) * X ^ 6 - X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [hpoly, hrhs_poly] at hgf
  have hlhs :
      PowerSeries.coeff (k + 8)
          (A * (1 - PowerSeries.C (9 : ℤ) * X ^ 1 + PowerSeries.C (31 : ℤ) * X ^ 2 -
            PowerSeries.C (50 : ℤ) * X ^ 3 + PowerSeries.C (36 : ℤ) * X ^ 4 -
            PowerSeries.C (8 : ℤ) * X ^ 5)) =
        (a (k + 8) : ℤ) - 9 * a (k + 7) + 31 * a (k + 6) - 50 * a (k + 5) + 36 * a (k + 4) -
          8 * a (k + 3) := by
    rw [mul_sub, mul_add, mul_sub, mul_add, mul_sub, mul_one]
    have hm1 : A * (PowerSeries.C (9 : ℤ) * X ^ 1) = PowerSeries.C (9 : ℤ) * (A * X ^ 1) := by ring
    have hm2 : A * (PowerSeries.C (31 : ℤ) * X ^ 2) = PowerSeries.C (31 : ℤ) * (A * X ^ 2) := by ring
    have hm3 : A * (PowerSeries.C (50 : ℤ) * X ^ 3) = PowerSeries.C (50 : ℤ) * (A * X ^ 3) := by ring
    have hm4 : A * (PowerSeries.C (36 : ℤ) * X ^ 4) = PowerSeries.C (36 : ℤ) * (A * X ^ 4) := by ring
    have hm5 : A * (PowerSeries.C (8 : ℤ) * X ^ 5) = PowerSeries.C (8 : ℤ) * (A * X ^ 5) := by ring
    rw [map_sub, map_add, map_sub, map_add, map_sub, hm1, hm2, hm3, hm4, hm5,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    simp only [A, PowerSeries.coeff_mk,
      show 1 ≤ k + 8 by omega, show 2 ≤ k + 8 by omega, show 3 ≤ k + 8 by omega,
      show 4 ≤ k + 8 by omega, show 5 ≤ k + 8 by omega, ↓reduceIte,
      show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega,
      show k + 8 - 5 = k + 3 by omega]
  have hrhs : PowerSeries.coeff (k + 8)
      (X ^ 4 - PowerSeries.C (3 : ℤ) * X ^ 5 + PowerSeries.C (3 : ℤ) * X ^ 6 - X ^ 7 :
        PowerSeries ℤ) = 0 := by
    rw [map_sub, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow]
    simp [show k + 8 ≠ 4 by omega, show k + 8 ≠ 5 by omega,
      show k + 8 ≠ 6 by omega, show k + 8 ≠ 7 by omega]
  rw [hlhs, hrhs] at hgf
  rw [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
    show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega,
    show k + 8 - 5 = k + 3 by omega]
  linarith

end OMA.S_oeis_a318947

/-- Generating function and order-5 recurrence for OEIS A318947 (valleys of altitude 2 on non-decreasing Dyck paths). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a318947.main :=
  ⟨OMA.S_oeis_a318947.gf_main, OMA.S_oeis_a318947.a_rec_5⟩
