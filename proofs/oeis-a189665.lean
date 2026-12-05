import OMAStatements.S_oeis_a189665

namespace OMA.S_oeis_a189665

/-- Coding morphism `0 -> [0], 1 -> [1, 0]` linking `iterB` (A284775) to `iterA` (A189664). -/
def g1 : ℕ → List ℕ
  | 0 => [0]
  | _ => [1, 0]

lemma iterA_succ (k : ℕ) : iterA (k + 1) = (iterA k).flatMap sigma := by
  unfold iterA; rw [Function.iterate_succ_apply']

lemma iterB_succ (k : ℕ) : iterB (k + 1) = (iterB k).flatMap tau := by
  unfold iterB; rw [Function.iterate_succ_apply']

lemma g1_tau (w : List ℕ) : (w.flatMap tau).flatMap g1 = (w.flatMap g1).flatMap sigma := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_append, ih]
    congr 1
    rcases x with _ | x <;> rfl

lemma iterA_eq_flatMap_g1 (k : ℕ) : iterA k = (iterB k).flatMap g1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterA_succ, ih, ← g1_tau, ← iterB_succ]

lemma len_flatMap_sigma (w : List ℕ) : 3 * w.length = (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : (sigma x).length = 3 := by rcases x with _ | x <;> rfl
    omega

lemma len_flatMap_tau (w : List ℕ) : 2 * w.length ≤ (w.flatMap tau).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 2 ≤ (tau x).length := by rcases x with _ | x <;> simp [tau]
    omega

lemma len_tau_eq_two_mul_g1 (w : List ℕ) :
    (w.flatMap tau).length = 2 * (w.flatMap g1).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ih]
    rcases x with _ | x <;> simp [tau, g1] <;> omega

lemma iterA_step (k : ℕ) : ∃ t, iterA (k + 1) = iterA k ++ t := by
  induction k with
  | zero => exact ⟨[1, 0], by rw [iterA_succ]; rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap sigma, ?_⟩
    rw [iterA_succ (k + 1), ht, List.flatMap_append, ← iterA_succ, ht]

lemma iterA_mono {j k : ℕ} (h : j ≤ k) : ∃ t, iterA k = iterA j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := iterA_step k
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

lemma iterB_step (k : ℕ) : ∃ t, iterB (k + 1) = iterB k ++ t := by
  induction k with
  | zero => exact ⟨[1], by rw [iterB_succ]; rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap tau, ?_⟩
    rw [iterB_succ (k + 1), ht, List.flatMap_append, ← iterB_succ, ht]

lemma iterB_mono {j k : ℕ} (h : j ≤ k) : ∃ t, iterB k = iterB j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := iterB_step k
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

lemma len_iterA (k : ℕ) : k + 1 ≤ (iterA k).length := by
  induction k with
  | zero => simp [iterA]
  | succ k ih =>
    have := len_flatMap_sigma (iterA k)
    rw [iterA_succ]; omega

lemma len_iterB (k : ℕ) : k + 1 ≤ (iterB k).length := by
  induction k with
  | zero => simp [iterB]
  | succ k ih =>
    have := len_flatMap_tau (iterB k)
    rw [iterB_succ]; omega

lemma agreeA (K i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ (iterA K).length) :
    A189664 i = (iterA K).getD (i - 1) 0 := by
  unfold A189664
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := iterA_mono h
    have := len_iterA i
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := iterA_mono h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

lemma agreeB (K i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ (iterB K).length) :
    A284775 i = (iterB K).getD (i - 1) 0 := by
  unfold A284775
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := iterB_mono h
    have := len_iterB i
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := iterB_mono h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

lemma tau_flatMap_head_zero (w : List ℕ) (t : List ℕ) (ht : t.getD 0 0 = 0) :
    (w.flatMap tau ++ t).getD 0 0 = 0 := by
  cases w with
  | nil => simpa using ht
  | cons x w =>
    rw [List.flatMap_cons]
    rcases x with _ | x <;> rfl


lemma pair_correspondence (w t : List ℕ) (ht : t.getD 0 0 = 0) :
    ∀ p : ℕ, p < (w.flatMap g1).length →
      (((w.flatMap tau ++ t).getD (2 * p) 0 = 0 ∨ (w.flatMap tau ++ t).getD (2 * p + 1) 0 = 1) ∧
       (((w.flatMap tau ++ t).getD (2 * p + 1) 0 = 1 ∧ (w.flatMap tau ++ t).getD (2 * p + 2) 0 = 0) ↔
         (w.flatMap g1).getD p 0 = 0)) := by
  induction w with
  | nil => intro p hp; simp at hp
  | cons x w ih =>
    intro p hp
    have hhead : (w.flatMap tau ++ t).getD 0 0 = 0 := tau_flatMap_head_zero w t ht
    rcases x with _ | x
    · simp only [List.flatMap_cons, g1, tau, List.cons_append, List.nil_append] at hp ⊢
      rcases p with _ | p
      · simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
        rw [hhead]
        simp
      · rw [show 2 * (p + 1) + 2 = (2 * p + 2 + 1) + 1 by omega,
          show 2 * (p + 1) + 1 = (2 * p + 1 + 1) + 1 by omega,
          show 2 * (p + 1) = (2 * p + 1) + 1 by omega]
        simp only [List.getD_cons_succ]
        simp only [List.length_cons] at hp
        exact ih p (by omega)
    · simp only [List.flatMap_cons, g1, tau, List.cons_append, List.nil_append] at hp ⊢
      rcases p with _ | _ | p
      · simp
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [hhead]
        simp
      · rw [show 2 * (p + 2) + 2 = ((((2 * p + 2) + 1) + 1) + 1) + 1 by omega,
          show 2 * (p + 2) + 1 = ((((2 * p + 1) + 1) + 1) + 1) + 1 by omega,
          show 2 * (p + 2) = ((((2 * p) + 1) + 1) + 1) + 1 by omega]
        simp only [List.getD_cons_succ]
        simp only [List.length_cons] at hp
        exact ih p (by omega)

lemma iterB_letters (k : ℕ) : ∀ y ∈ iterB k, y ≤ 1 := by
  cases k with
  | zero => simp [iterB]
  | succ k =>
    rw [iterB_succ]; intro y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨x, _, hx⟩ := hy
    rcases x with _ | x <;> simp [tau] at hx <;> omega

lemma A284775_le_one (i : ℕ) (hi : 1 ≤ i) : A284775 i ≤ 1 := by
  rw [agreeB i i hi (by have := len_iterB i; omega)]
  have hlt : i - 1 < (iterB i).length := by have := len_iterB i; omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact iterB_letters i _ (List.getElem_mem hlt)

lemma A284793_eq_neg_one_iff (i : ℕ) (hi : 1 ≤ i) :
    A284793 i = -1 ↔ A284775 i = 1 ∧ A284775 (i + 1) = 0 := by
  have h1 := A284775_le_one i hi
  have h2 := A284775_le_one (i + 1) (by omega)
  unfold A284793
  omega

/-- Key bijection: `A284793 j = -1` holds iff `j = 2 * i` is even and `A189664 i = 0`. -/
lemma pred_iff (j : ℕ) (hj : 1 ≤ j) :
    (1 ≤ j ∧ A284793 j = -1) ↔ (j % 2 = 0 ∧ 1 ≤ j / 2 ∧ A189664 (j / 2) = 0) := by
  set K := j + 2
  have hlenA : j + 2 ≤ (iterA K).length := by have := len_iterA K; omega
  have hlenB1 : (iterB (K + 1)).length = 2 * (iterA K).length := by
    rw [iterB_succ, iterA_eq_flatMap_g1, len_tau_eq_two_mul_g1]
  -- `iterB (K + 2) = iterB (K + 1) ++ t2` where `t2` is a flatMap of `tau` on nonempty `t1`, so `t2` starts with `0`!
  obtain ⟨t1, ht1⟩ := iterB_step K
  have ht1_ne : t1 ≠ [] := by
    intro he; rw [he, List.append_nil] at ht1
    have h1 := len_flatMap_tau (iterB K)
    rw [← iterB_succ, ht1] at h1
    have h2 := len_iterB K
    omega
  have hB2 : iterB (K + 2) = (iterB K).flatMap tau ++ t1.flatMap tau := by
    rw [iterB_succ (K + 1), ht1, List.flatMap_append]
  have ht2_head : (t1.flatMap tau).getD 0 0 = 0 := by
    cases t1 with
    | nil => exact absurd rfl ht1_ne
    | cons y rest =>
      rw [List.flatMap_cons]
      rcases y with _ | y <;> rfl
  have ht2_len : 2 ≤ (t1.flatMap tau).length := by
    have := len_flatMap_tau t1
    have : 1 ≤ t1.length := List.length_pos_of_ne_nil ht1_ne
    omega
  have hlenB2 : j + 1 ≤ (iterB (K + 2)).length := by
    rw [hB2, List.length_append, ← iterB_succ, hlenB1]; omega
  rw [A284793_eq_neg_one_iff j hj]
  have hBj : A284775 j = ((iterB K).flatMap tau ++ t1.flatMap tau).getD (j - 1) 0 := by
    rw [agreeB (K + 2) j hj (by omega), hB2]
  have hBj1 : A284775 (j + 1) = ((iterB K).flatMap tau ++ t1.flatMap tau).getD j 0 := by
    rw [agreeB (K + 2) (j + 1) (by omega) hlenB2, Nat.add_sub_cancel, hB2]
  rw [hBj, hBj1]
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    have hp : m - 1 < ((iterB K).flatMap g1).length := by
      rw [← iterA_eq_flatMap_g1]; omega
    have hcorr := (pair_correspondence (iterB K) (t1.flatMap tau) ht2_head (m - 1) hp).2
    have hAm : A189664 m = ((iterB K).flatMap g1).getD (m - 1) 0 := by
      rw [agreeA K m hm1 (by omega), iterA_eq_flatMap_g1]
    rw [show j % 2 = 0 by omega, show j / 2 = m by omega,
      show j - 1 = 2 * (m - 1) + 1 by omega, show j = 2 * (m - 1) + 2 by omega]
    simp only [show 1 ≤ 2 * (m - 1) + 2 by omega, hm1, true_and, hAm]
    exact hcorr
  · have hp : m < ((iterB K).flatMap g1).length := by
      rw [← iterA_eq_flatMap_g1]; omega
    have hcorr := (pair_correspondence (iterB K) (t1.flatMap tau) ht2_head m hp).1
    rw [show j - 1 = 2 * m by omega, show j = 2 * m + 1 by omega]
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    constructor
    · rintro ⟨_, h1, h0⟩
      rcases hcorr with h | h <;> omega
    · rintro ⟨h, _⟩; exact absurd h hmod

lemma count_eq_double (m : ℕ) :
    Nat.count (fun j => 1 ≤ j ∧ A284793 j = -1) (2 * m) =
      Nat.count (fun i => 1 ≤ i ∧ A189664 i = 0) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.count_succ, Nat.count_succ,
      Nat.count_succ, ih]
    have hodd : ¬ (1 ≤ 2 * m + 1 ∧ A284793 (2 * m + 1) = -1) := by
      rw [pred_iff (2 * m + 1) (by omega)]; omega
    by_cases hm0 : m = 0
    · subst hm0
      have h0A : ¬ (1 ≤ (0 : ℕ) ∧ A189664 0 = 0) := by omega
      have h0B : ¬ (1 ≤ 2 * 0 ∧ A284793 (2 * 0) = -1) := by omega
      rw [if_neg hodd, if_neg h0B, if_neg h0A]
    · have heven : (1 ≤ 2 * m ∧ A284793 (2 * m) = -1) ↔ (1 ≤ m ∧ A189664 m = 0) := by
        rw [pred_iff (2 * m) (by omega)]
        simp [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
      rw [if_neg hodd, add_zero]
      by_cases h : 1 ≤ m ∧ A189664 m = 0
      · rw [if_pos h, if_pos (heven.mpr h)]
      · rw [if_neg h, if_neg (fun hb => h (heven.mp hb))]

lemma infinite_A : (Set.ofPred (fun i => 1 ≤ i ∧ A189664 i = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  have hne : iterA N ≠ [] := by
    intro h; have := len_iterA N; rw [h] at this; simp at this
  obtain ⟨t, x, ht⟩ : ∃ t x, iterA N = t ++ [x] :=
    ⟨(iterA N).dropLast, (iterA N).getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hlen := len_iterA N
  rw [ht, List.length_append, List.length_singleton] at hlen
  have hft := len_flatMap_sigma t
  have hsucc : iterA (N + 1) = t.flatMap sigma ++ sigma x := by
    rw [iterA_succ, ht, List.flatMap_append, List.flatMap_singleton]
  have h0 : (sigma x).getD 0 0 = 0 := by rcases x with _ | x <;> rfl
  have hlen_sx : (sigma x).length = 3 := by rcases x with _ | x <;> rfl
  have hmem : (t.flatMap sigma).length + 1 ∈ Set.ofPred (fun i => 1 ≤ i ∧ A189664 i = 0) := by
    show 1 ≤ _ ∧ A189664 _ = 0
    refine ⟨by omega, ?_⟩
    have hl : (iterA (N + 1)).length = (t.flatMap sigma).length + 3 := by
      rw [hsucc, List.length_append, hlen_sx]
    rw [agreeA (N + 1) _ (by omega) (by omega), hsucc, Nat.add_sub_cancel,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, h0]
  have := hN hmem; omega

lemma main_proved : ∀ n : ℕ, 1 ≤ n → 2 * a n = A284794 n := by
  intro n hn
  have hinf := infinite_A
  have hpA : 1 ≤ a n ∧ A189664 (a n) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcA : Nat.count (fun i => 1 ≤ i ∧ A189664 i = 0) (a n) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hpB : 1 ≤ 2 * a n ∧ A284793 (2 * a n) = -1 := by
    rw [pred_iff (2 * a n) (by omega)]
    exact ⟨by omega, by omega, by rw [show 2 * a n / 2 = a n by omega]; exact hpA.2⟩
  have hcB : Nat.count (fun j => 1 ≤ j ∧ A284793 j = -1) (2 * a n) = n - 1 := by
    rw [count_eq_double, hcA]
  unfold A284794
  rw [← hcB]
  exact (Nat.nth_count hpB).symm

-- Control checks against listed OEIS A189665 (1,3,4,5,7) and A284794 (2,6,8,10,14)


end OMA.S_oeis_a189665

theorem OMA.solution : type_of% @OMA.S_oeis_a189665.main := OMA.S_oeis_a189665.main_proved
