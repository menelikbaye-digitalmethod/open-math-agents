import OMAStatements.S_oeis_a284937

-- Original proof by @jleguina.

namespace OMA.S_oeis_a284937

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem len_flatMap (u : List ℕ) : 2 * u.length ≤ (u.flatMap sigma).length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 2 ≤ (sigma x).length := by rcases x with _ | x <;> simp [sigma]
    omega

theorem len_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ]
    have := len_flatMap (iter k)
    omega

theorem iter_step : ∀ k : ℕ, iter k <+: iter (k + 1)
  | 0 => ⟨[1], by decide⟩
  | k + 1 => by simpa only [iter_succ] using (iter_step k).flatMap sigma

theorem iter_mono {j k : ℕ} (h : j ≤ k) : iter j <+: iter k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih => exact ih.trans (iter_step k)

/-- Every sufficiently long iterate agrees with A284935 at the position read. -/
theorem agree (K i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ (iter K).length) :
    A284935 i = (iter K).getD (i - 1) 0 := by
  have hi := len_iter i
  rw [A284935, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rcases le_total i K with h | h
  · exact (iter_mono h).getElem (by omega)
  · exact ((iter_mono h).getElem (by omega)).symm

/-- Each complete morphism block contributes equal numbers of zeros and ones. -/
theorem key (u : List ℕ) (L : ℕ) (hL : (u.flatMap sigma).getD L 0 = 1) :
    L + 1 ≤ 2 * ((u.flatMap sigma).take (L + 1)).count 1 ∧
      2 * ((u.flatMap sigma).take (L + 1)).count 1 ≤ L + 3 := by
  induction u generalizing L with
  | nil => simp at hL
  | cons x u ih =>
    rw [List.flatMap_cons] at hL ⊢
    by_cases h : L < (sigma x).length
    · rw [List.getD_append _ _ _ _ h] at hL
      rw [List.take_append_of_le_length (by omega)]
      cases x <;> simp [sigma] at h <;> interval_cases L <;> simp_all [sigma]
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hL
      have hi := ih _ hL
      rw [List.take_append, List.take_of_length_le (by omega), List.count_append,
        show L + 1 - (sigma x).length = L - (sigma x).length + 1 by omega]
      have hb : (sigma x).length = 2 * (sigma x).count 1 := by cases x <;> simp [sigma]
      omega

theorem count_eq (K m : ℕ) (hm : m ≤ (iter K).length) :
    Nat.count (fun i => 1 ≤ i ∧ A284935 i = 1) (m + 1) = ((iter K).take m).count 1 := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (iter K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := agree K (m + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, List.getD_eq_getElem (iter K) 0 hlt] at hag
    simp [hag]

private theorem ones_flatMap (u : List ℕ) : u.length ≤ (u.flatMap sigma).count 1 := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.flatMap_cons, List.count_append, List.length_cons]
    have : 1 ≤ (sigma x).count 1 := by cases x <;> simp [sigma]
    omega

theorem infinite_ones : (Set.ofPred (fun i => 1 ≤ i ∧ A284935 i = 1)).Infinite := by
  intro hfin
  let k := hfin.toFinset.card
  have hc := Nat.count_le_card hfin ((iter (k + 1)).length + 1)
  rw [count_eq _ _ le_rfl, List.take_length, iter_succ] at hc
  exact Nat.not_succ_le_self k ((len_iter k).trans ((ones_flatMap (iter k)).trans hc))

theorem conjecture : ∀ n : ℕ, 1 ≤ n → (2 * n : ℤ) - a n ∈ ({0, 1, 2} : Set ℤ) := by
  intro n hn
  have hp : 1 ≤ a n ∧ A284935 (a n) = 1 := Nat.nth_mem_of_infinite infinite_ones (n - 1)
  have hc := Nat.count_nth_succ_of_infinite infinite_ones (n - 1)
  change Nat.count _ (a n + 1) = n - 1 + 1 at hc
  obtain ⟨m, hm⟩ : ∃ m, a n = m + 1 := ⟨a n - 1, by omega⟩
  rw [hm] at hp hc ⊢
  have hlen := len_iter (m + 1)
  have hw : (iter (m + 1)).getD m 0 = 1 := hp.2
  have hcnt := (count_eq (m + 1) (m + 1) (by omega)).symm.trans hc
  rw [iter_succ] at hw hcnt
  have hk := key (iter m) m hw
  rw [hcnt] at hk
  simp
  omega

end OMA.S_oeis_a284937

theorem OMA.solution : type_of% @OMA.S_oeis_a284937.main :=
  OMA.S_oeis_a284937.conjecture
