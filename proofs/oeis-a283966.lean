import OMAStatements.S_oeis_a283966

namespace OMA.S_oeis_a283966

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

lemma len_flatMap (w : List ℕ) : w.length ≤ (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (sigma x).length := by rcases x with _ | x <;> simp [sigma]
    omega

lemma iter_step (k : ℕ) : ∃ t, iter (k + 1) = iter k ++ t := by
  induction k with
  | zero => exact ⟨[0, 1, 0, 1], by rw [iter_succ]; rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap sigma, ?_⟩
    rw [iter_succ (k + 1), ht, List.flatMap_append, ← iter_succ, ht]

lemma iter_mono {j k : ℕ} (h : j ≤ k) : ∃ t, iter k = iter j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨w, hw⟩ := iter_step k
    exact ⟨t ++ w, by rw [hw, ht, List.append_assoc]⟩

lemma len_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    obtain ⟨t, ht⟩ := iter_mono (Nat.zero_le k)
    have h0 : iter 0 = [1] := rfl
    rw [h0] at ht
    rw [iter_succ, ht, List.flatMap_append]
    rw [ht] at ih
    have h1 := len_flatMap t
    have h2 : ([1] : List ℕ).flatMap sigma = [1, 0, 1, 0, 1] := rfl
    rw [h2, List.length_append]
    rw [List.length_append] at ih
    simp only [List.length_cons, List.length_nil] at ih ⊢
    omega

lemma agree (K i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ (iter K).length) :
    a i = (iter K).getD (i - 1) 0 := by
  unfold a
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := iter_mono h
    have := len_iter i
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := iter_mono h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

lemma count_eq (d K m : ℕ) (hm : m ≤ (iter K).length) :
    Nat.count (fun i => 1 ≤ i ∧ a i = d) (m + 1) = ((iter K).take m).count d := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (iter K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := agree K (m + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem (iter K) 0 hlt] at hag
    by_cases h : (iter K)[m] = d
    · simp [h, hag]
    · simp [h, hag]

lemma infinite_one : (Set.ofPred (fun i => 1 ≤ i ∧ a i = 1)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hne : iter N ≠ [] := by
    intro h; have := len_iter N; rw [h] at this; simp at this
  obtain ⟨t, x, ht⟩ : ∃ t x, iter N = t ++ [x] :=
    ⟨(iter N).dropLast, (iter N).getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hlen := len_iter N
  rw [ht, List.length_append, List.length_singleton] at hlen
  have hft := len_flatMap t
  have hsucc : iter (N + 1) = t.flatMap sigma ++ sigma x := by
    rw [iter_succ, ht, List.flatMap_append, List.flatMap_singleton]
  rcases x with _ | x
  · have hT : sigma 0 = [1] := rfl
    have hmem : (t.flatMap sigma).length + 1 ∈ Set.ofPred (fun i => 1 ≤ i ∧ a i = 1) := by
      show 1 ≤ _ ∧ a _ = 1
      refine ⟨by omega, ?_⟩
      have hl : (iter (N + 1)).length = (t.flatMap sigma).length + 1 := by
        rw [hsucc, List.length_append, hT]; rfl
      rw [agree (N + 1) _ (by omega) (by omega), hsucc, Nat.add_sub_cancel,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hT]
      rfl
    have := hN hmem; omega
  · have hT : sigma (x + 1) = [1, 0, 1, 0, 1] := rfl
    have hmem : (t.flatMap sigma).length + 1 ∈ Set.ofPred (fun i => 1 ≤ i ∧ a i = 1) := by
      show 1 ≤ _ ∧ a _ = 1
      refine ⟨by omega, ?_⟩
      have hl : (iter (N + 1)).length = (t.flatMap sigma).length + 5 := by
        rw [hsucc, List.length_append, hT]; rfl
      rw [agree (N + 1) _ (by omega) (by omega), hsucc, Nat.add_sub_cancel,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hT]
      rfl
    have := hN hmem; omega

lemma infinite_zero : (Set.ofPred (fun i => 1 ≤ i ∧ a i = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hne : iter N ≠ [] := by
    intro h; have := len_iter N; rw [h] at this; simp at this
  obtain ⟨t, x, ht⟩ : ∃ t x, iter N = t ++ [x] :=
    ⟨(iter N).dropLast, (iter N).getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hlen := len_iter N
  rw [ht, List.length_append, List.length_singleton] at hlen
  have hft := len_flatMap t
  have hsucc : iter (N + 1) = t.flatMap sigma ++ sigma x := by
    rw [iter_succ, ht, List.flatMap_append, List.flatMap_singleton]
  rcases x with _ | x
  · have hT : sigma 0 = [1] := rfl
    have hsucc2 : iter (N + 2) = (t.flatMap sigma).flatMap sigma ++ [1, 0, 1, 0, 1] := by
      rw [iter_succ, hsucc, hT, List.flatMap_append]; rfl
    have hft2 := len_flatMap (t.flatMap sigma)
    have hmem : ((t.flatMap sigma).flatMap sigma).length + 1 + 1 ∈
        Set.ofPred (fun i => 1 ≤ i ∧ a i = 0) := by
      show 1 ≤ _ ∧ a _ = 0
      refine ⟨by omega, ?_⟩
      have hl : (iter (N + 2)).length = ((t.flatMap sigma).flatMap sigma).length + 5 := by
        rw [hsucc2, List.length_append]; rfl
      rw [agree (N + 2) _ (by omega) (by omega), hsucc2, Nat.add_sub_cancel,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      rfl
    have := hN hmem; omega
  · have hT : sigma (x + 1) = [1, 0, 1, 0, 1] := rfl
    have hmem : (t.flatMap sigma).length + 1 + 1 ∈
        Set.ofPred (fun i => 1 ≤ i ∧ a i = 0) := by
      show 1 ≤ _ ∧ a _ = 0
      refine ⟨by omega, ?_⟩
      have hl : (iter (N + 1)).length = (t.flatMap sigma).length + 5 := by
        rw [hsucc, List.length_append, hT]; rfl
      rw [agree (N + 1) _ (by omega) (by omega), hsucc, Nat.add_sub_cancel,
        List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, hT]
      rfl
    have := hN hmem; omega

lemma count0_add_count1 (w : List ℕ) (hw : ∀ y ∈ w, y ≤ 1) :
    w.count 0 + w.count 1 = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hx := hw x (by simp)
    have hw' := ih (fun y hy => hw y (by simp [hy]))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl <;>
      simp [List.count_cons] <;> omega

/-- `E(w) = s * count_1(w) - length(w)`. -/
noncomputable def E (w : List ℕ) : ℝ := s * (w.count 1 : ℝ) - w.length

lemma E_append (w1 w2 : List ℕ) : E (w1 ++ w2) = E w1 + E w2 := by
  unfold E
  rw [List.count_append, List.length_append]
  push_cast; ring

lemma hs_sq : Real.sqrt 17 * Real.sqrt 17 = (17 : ℝ) := Real.mul_self_sqrt (by norm_num)

lemma s_lo : (4123 / 1000 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma s_hi : Real.sqrt 17 < (4124 / 1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma r_mul_s_sub_one : r * (s - 1) = s := by
  unfold r s; nlinarith [hs_sq]

lemma E_nil : E [] = 0 := by simp [E]

lemma E_1_1 : E [1] = s * (1 : ℝ) - (1 : ℝ) := by
  unfold E
  rw [show ([1] : List ℕ).count 1 = 1 by decide,
    show ([1] : List ℕ).length = 1 by rfl]
  push_cast; ring

lemma E_1_2 : E [1, 0] = s * (1 : ℝ) - (2 : ℝ) := by
  unfold E
  rw [show ([1, 0] : List ℕ).count 1 = 1 by decide,
    show ([1, 0] : List ℕ).length = 2 by rfl]
  push_cast; ring

lemma E_1_3 : E [1, 0, 1] = s * (2 : ℝ) - (3 : ℝ) := by
  unfold E
  rw [show ([1, 0, 1] : List ℕ).count 1 = 2 by decide,
    show ([1, 0, 1] : List ℕ).length = 3 by rfl]
  push_cast; ring

lemma E_1_4 : E [1, 0, 1, 0] = s * (2 : ℝ) - (4 : ℝ) := by
  unfold E
  rw [show ([1, 0, 1, 0] : List ℕ).count 1 = 2 by decide,
    show ([1, 0, 1, 0] : List ℕ).length = 4 by rfl]
  push_cast; ring

lemma E_l0 : E [0] = -1 := by
  unfold E
  rw [show ([0] : List ℕ).count 1 = 0 by decide, show ([0] : List ℕ).length = 1 by rfl]
  push_cast; ring

lemma E_l1 : E [1] = s - 1 := by
  unfold E
  rw [show ([1] : List ℕ).count 1 = 1 by decide, show ([1] : List ℕ).length = 1 by rfl]
  push_cast; ring

lemma Etau0 : E (sigma 0) = ((3 - Real.sqrt 17) / 2) * E [0] := by
  rw [show sigma 0 = [1] from rfl, E_l0, E_l1]; unfold s; ring

lemma Etau1 : E (sigma 1) = ((3 - Real.sqrt 17) / 2) * E [1] := by
  rw [show sigma 1 = [1, 0, 1, 0, 1] from rfl, E_l1]
  unfold E
  rw [show ([1, 0, 1, 0, 1] : List ℕ).count 1 = 3 by decide,
    show ([1, 0, 1, 0, 1] : List ℕ).length = 5 by rfl]
  unfold s; push_cast
  linear_combination (1 / 4 : ℝ) * hs_sq

lemma E_flatMap (w : List ℕ) (hw : ∀ y ∈ w, y ≤ 1) :
    E (w.flatMap sigma) = ((3 - Real.sqrt 17) / 2) * E w := by
  induction w with
  | nil => simp [E]
  | cons x w ih =>
    rw [List.flatMap_cons, E_append, ih (fun y hy => hw y (by simp [hy]))]
    have hx : x ≤ 1 := hw x (by simp)
    have h2 : E (x :: w) = E [x] + E w := by rw [← E_append]; rfl
    rw [h2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · rw [Etau0]; ring
    · rw [Etau1]; ring

def Bd (e : ℝ) (x : ℕ) : Prop :=
  if x = 0 then (-7 / 20 : ℝ) ≤ e ∧ e ≤ (7 / 5 : ℝ)
  else (-7 / 5 : ℝ) ≤ e ∧ e ≤ (4 / 5 : ℝ)

lemma Bd_zero (e : ℝ) : Bd e 0 ↔ (-7 / 20 : ℝ) ≤ e ∧ e ≤ (7 / 5 : ℝ) := by simp [Bd]
lemma Bd_one (e : ℝ) : Bd e 1 ↔ (-7 / 5 : ℝ) ≤ e ∧ e ≤ (4 / 5 : ℝ) := by simp [Bd]

lemma letters_flatMap (w : List ℕ) : ∀ y ∈ w.flatMap sigma, y ≤ 1 := by
  intro y hy
  rw [List.mem_flatMap] at hy
  obtain ⟨x, _, hx⟩ := hy
  rcases x with _ | x <;> simp [sigma] at hx <;> omega

lemma letters_iter (k : ℕ) : ∀ y ∈ iter k, y ≤ 1 := by
  cases k with
  | zero => simp [iter]
  | succ k => rw [iter_succ]; exact letters_flatMap _

lemma hmu : 0 ≤ ((Real.sqrt 17 - 3) / 2 : ℝ) := by linarith [s_lo, s_hi]

lemma step (w : List ℕ) : ∀ pre : List ℕ, (∀ y ∈ pre, y ≤ 1) → (∀ y ∈ w, y ≤ 1) →
    (∀ j, j < w.length → Bd (E (pre ++ w.take j)) (w.getD j 0)) →
    ∀ L, L < (w.flatMap sigma).length →
      Bd (E (pre.flatMap sigma ++ (w.flatMap sigma).take L)) ((w.flatMap sigma).getD L 0) := by
  induction w with
  | nil => intro pre _ _ _ L hL; simp at hL
  | cons x w ih =>
    intro pre hpre hw hb L hL
    have hx : x ≤ 1 := hw x (by simp)
    have hw' : ∀ y ∈ w, y ≤ 1 := fun y hy => hw y (by simp [hy])
    have hb0 := hb 0 (by simp)
    rw [List.take_zero, List.append_nil, List.getD_cons_zero] at hb0
    have hE : ∀ v, E (pre.flatMap sigma ++ v) = ((3 - Real.sqrt 17) / 2) * E pre + E v := by
      intro v; rw [E_append, E_flatMap pre hpre]
    have hlo := s_lo
    have hhi := s_hi
    have hm := hmu
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · rw [Bd_zero] at hb0
      obtain ⟨h1, h2⟩ := hb0
      have hm1 := mul_nonneg hm (sub_nonneg.2 h1)
      have hm2 := mul_nonneg hm (sub_nonneg.2 h2)
      simp only [List.flatMap_cons, show sigma 0 = [1] from rfl, List.cons_append,
        List.nil_append] at hL ⊢
      rcases L with _ | L
      · rw [List.take_zero, List.getD_cons_zero, hE, E_nil, Bd_one]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · have hb' : ∀ j, j < w.length → Bd (E ((pre ++ [0]) ++ w.take j)) (w.getD j 0) := by
          intro j hj
          have := hb (j + 1) (by simp; omega)
          rw [List.take_succ_cons, List.getD_cons_succ] at this
          rw [List.append_assoc, List.singleton_append]
          exact this
        have hpre' : ∀ y ∈ pre ++ [0], y ≤ 1 := by
          intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hpre y hy
          · omega
        have := ih (pre ++ [0]) hpre' hw' hb' L (by simp at hL ⊢; omega)
        rw [List.flatMap_append, show [0].flatMap sigma = [1] from rfl, List.append_assoc] at this
        rw [List.take_succ_cons, List.getD_cons_succ]
        exact this
    · rw [Bd_one] at hb0
      obtain ⟨h1, h2⟩ := hb0
      have hm1 := mul_nonneg hm (sub_nonneg.2 h1)
      have hm2 := mul_nonneg hm (sub_nonneg.2 h2)
      simp only [List.flatMap_cons, show sigma 1 = [1, 0, 1, 0, 1] from rfl, List.cons_append,
        List.nil_append] at hL ⊢
      rcases L with _ | _ | _ | _ | _ | L
      · rw [List.take_zero, List.getD_cons_zero, hE, E_nil, Bd_one]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · rw [List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_zero, hE, E_1_1, Bd_zero]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · rw [List.take_succ_cons, List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hE, E_1_2, Bd_one]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hE, E_1_3, Bd_zero]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_zero, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hE, E_1_4, Bd_one]
        unfold s at *; constructor <;> nlinarith [hs_sq]
      · have hb' : ∀ j, j < w.length → Bd (E ((pre ++ [1]) ++ w.take j)) (w.getD j 0) := by
          intro j hj
          have := hb (j + 1) (by simp; omega)
          rw [List.take_succ_cons, List.getD_cons_succ] at this
          rw [List.append_assoc, List.singleton_append]
          exact this
        have hpre' : ∀ y ∈ pre ++ [1], y ≤ 1 := by
          intro y hy
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hpre y hy
          · omega
        have := ih (pre ++ [1]) hpre' hw' hb' L (by simp at hL ⊢; omega)
        rw [List.flatMap_append, show [1].flatMap sigma = [1, 0, 1, 0, 1] from rfl, List.append_assoc] at this
        rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
        exact this

lemma bound_iter (k : ℕ) :
    ∀ L, L < (iter k).length → Bd (E ((iter k).take L)) ((iter k).getD L 0) := by
  induction k with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by simp [iter] at hL; omega
    subst hL0
    rw [List.take_zero, E_nil]
    show Bd 0 1
    rw [Bd_one]
    have hlo := s_lo; have hhi := s_hi
    constructor <;> linarith
  | succ k ih =>
    intro L hL
    rw [iter_succ] at hL ⊢
    have := step (iter k) [] (by simp) (letters_iter k)
      (fun j hj => by rw [List.nil_append]; exact ih j hj) L hL
    rw [List.flatMap_nil, List.nil_append] at this
    exact this

lemma u_bounds (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℝ) < (n : ℝ) * r - (u n : ℝ) ∧ (n : ℝ) * r - (u n : ℝ) < (3 : ℝ) := by
  have hinf := infinite_zero
  have hp : 1 ≤ u n ∧ a (u n) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hc : Nat.count (fun i => 1 ≤ i ∧ a i = 0) (u n) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  obtain ⟨m, hm⟩ : ∃ m, u n = m + 1 := ⟨u n - 1, by omega⟩
  rw [hm] at hp hc
  have hlen := len_iter (m + 1)
  have h1 := count_eq 0 (m + 1) (m + 1) (by omega)
  rw [Nat.count_succ, hc, if_pos hp] at h1
  have hcount0 : ((iter (m + 1)).take (m + 1)).count 0 = n := by omega
  have hlet : ∀ y ∈ (iter (m + 1)).take (m + 1), y ≤ 1 :=
    fun y hy => letters_iter (m + 1) y (List.mem_of_mem_take hy)
  have hsum := count0_add_count1 ((iter (m + 1)).take (m + 1)) hlet
  have hlen_take : ((iter (m + 1)).take (m + 1)).length = m + 1 := by
    rw [List.length_take, min_eq_left (by omega)]
  have hcount1 : ((iter (m + 1)).take (m + 1)).count 1 + n = m + 1 := by omega
  have hag := agree (m + 1) (m + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hag
  have hw : (iter (m + 1)).getD m 0 = 0 := by rw [← hag]; exact hp.2
  have hb := bound_iter (m + 1) m (by omega)
  rw [hw, Bd_zero] at hb
  have hlt : m < (iter (m + 1)).length := by omega
  have htake : (iter (m + 1)).take (m + 1) = (iter (m + 1)).take m ++ [0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [List.getD_eq_getElem _ _ hlt] at hw
    rw [hw]
  have hE1 : E ((iter (m + 1)).take (m + 1)) = (s - 1) * ((m : ℝ) + 1) - s * (n : ℝ) := by
    unfold E
    have hcount1r : ((((iter (m + 1)).take (m + 1)).count 1 : ℕ) : ℝ) = (m : ℝ) + 1 - (n : ℝ) := by
      have : ((((iter (m + 1)).take (m + 1)).count 1 + n : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcount1
      push_cast at this; linarith
    rw [hcount1r, hlen_take]; push_cast; ring
  have hE2 : E ((iter (m + 1)).take (m + 1)) = E ((iter (m + 1)).take m) - 1 := by
    rw [htake, E_append, E_l0]; ring
  have hrel : s * ((n : ℝ) * r - ((m : ℝ) + 1)) = -r * (E ((iter (m + 1)).take m) - 1) := by
    have hmul := r_mul_s_sub_one
    linear_combination (-r) * (hE1.symm.trans hE2) + ((m : ℝ) + 1) * hmul
  have hlo := s_lo; have hhi := s_hi
  have hs_pos : 0 < s := by unfold s; linarith
  have hr_pos : 0 < r := by unfold r; linarith
  rw [hm]; push_cast
  obtain ⟨hb1, hb2⟩ := hb
  have hmul1 : (-1 : ℝ) * s < -r * (E ((iter (m + 1)).take m) - 1) := by
    unfold r s at *; nlinarith [hs_sq]
  have hmul2 : -r * (E ((iter (m + 1)).take m) - 1) < (3 : ℝ) * s := by
    unfold r s at *; nlinarith [hs_sq]
  rw [← hrel] at hmul1 hmul2
  constructor <;> nlinarith

lemma v_bounds (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℝ) < (n : ℝ) * s - (v n : ℝ) ∧ (n : ℝ) * s - (v n : ℝ) < (2 : ℝ) := by
  have hinf := infinite_one
  have hp : 1 ≤ v n ∧ a (v n) = 1 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hc : Nat.count (fun i => 1 ≤ i ∧ a i = 1) (v n) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  obtain ⟨m, hm⟩ : ∃ m, v n = m + 1 := ⟨v n - 1, by omega⟩
  rw [hm] at hp hc
  have hlen := len_iter (m + 1)
  have h1 := count_eq 1 (m + 1) (m + 1) (by omega)
  rw [Nat.count_succ, hc, if_pos hp] at h1
  have hcount : ((iter (m + 1)).take (m + 1)).count 1 = n := by omega
  have hag := agree (m + 1) (m + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hag
  have hw : (iter (m + 1)).getD m 0 = 1 := by rw [← hag]; exact hp.2
  have hb := bound_iter (m + 1) m (by omega)
  rw [hw, Bd_one] at hb
  have hlt : m < (iter (m + 1)).length := by omega
  have htake : (iter (m + 1)).take (m + 1) = (iter (m + 1)).take m ++ [1] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [List.getD_eq_getElem _ _ hlt] at hw
    rw [hw]
  have hE1 : E ((iter (m + 1)).take (m + 1)) = s * (n : ℝ) - ((m : ℝ) + 1) := by
    unfold E
    rw [hcount, List.length_take, min_eq_left (by omega)]
    push_cast; ring
  have hE2 : E ((iter (m + 1)).take (m + 1)) = E ((iter (m + 1)).take m) + (s - 1) := by
    rw [htake, E_append, E_l1]
  have hlo := s_lo; have hhi := s_hi
  rw [hm]; push_cast
  unfold s at *
  constructor <;> nlinarith

lemma main_proved : ∀ n : ℕ, 1 ≤ n →
    ((-1 : ℝ) < (n : ℝ) * r - (u n : ℝ) ∧ (n : ℝ) * r - (u n : ℝ) < (3 : ℝ)) ∧
    ((-1 : ℝ) < (n : ℝ) * s - (v n : ℝ) ∧ (n : ℝ) * s - (v n : ℝ) < (2 : ℝ)) :=
  fun n hn => ⟨u_bounds n hn, v_bounds n hn⟩

-- Control checks against listed OEIS A283966 data
lemma control_terms :
    a 1 = 1 ∧
    a 2 = 0 ∧
    a 3 = 1 ∧
    a 4 = 0 ∧
    a 5 = 1 ∧
    a 6 = 1 ∧
    a 7 = 1 ∧
    a 8 = 0 ∧
    a 9 = 1 ∧
    a 10 = 0 :=
  ⟨(by rw [agree 3 1 (by omega) (by decide)]; decide),
    (by rw [agree 3 2 (by omega) (by decide)]; decide),
    (by rw [agree 3 3 (by omega) (by decide)]; decide),
    (by rw [agree 3 4 (by omega) (by decide)]; decide),
    (by rw [agree 3 5 (by omega) (by decide)]; decide),
    (by rw [agree 3 6 (by omega) (by decide)]; decide),
    (by rw [agree 3 7 (by omega) (by decide)]; decide),
    (by rw [agree 3 8 (by omega) (by decide)]; decide),
    (by rw [agree 3 9 (by omega) (by decide)]; decide),
    (by rw [agree 3 10 (by omega) (by decide)]; decide)⟩

end OMA.S_oeis_a283966

theorem OMA.solution : type_of% @OMA.S_oeis_a283966.main := OMA.S_oeis_a283966.main_proved
