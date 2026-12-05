import OMAStatements.S_oeis_a257885

namespace OMA.R_oeis_a257885_R1

open OMA.S_oeis_a257885

lemma list_upper_bound (l : List ℤ) : ∃ b : ℤ, ∀ z ∈ l, z ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max a b, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_max_left .. 
    · exact (hb z hz).trans (le_max_right ..)

lemma step_admissible (A D : List ℤ) :
    -A.headD 0 < step A D ∧ step A D ∉ D ∧ A.headD 0 + step A D ∉ A := by
  unfold step
  apply Int.csInf_mem (s := {h : ℤ | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A})
  · obtain ⟨u, hu⟩ := list_upper_bound A
    obtain ⟨v, hv⟩ := list_upper_bound D
    let h := max (max (-A.headD 0) (u - A.headD 0)) v + 1
    refine ⟨h, ?_, ?_, ?_⟩
    · dsimp [h]
      omega
    · intro hm
      have := hv h hm
      dsimp [h] at this
      omega
    · intro hm
      have := hu _ hm
      dsimp [h] at this
      omega
  · exact ⟨-A.headD 0, fun _ hz => hz.1.le⟩

lemma step_minimal (A D : List ℤ) (t : ℤ)
    (ht : -A.headD 0 < t ∧ t ∉ D ∧ A.headD 0 + t ∉ A) : step A D ≤ t := by
  unfold step
  exact csInf_le ⟨-A.headD 0, fun _ hz => hz.1.le⟩ ht

lemma current_mem (a d : ℤ) (n : ℕ) :
    x a d n ∈ (state a d n).1 ∧ y a d n ∈ (state a d n).2 := by
  cases n <;> simp [x, y, state]

lemma history_mem (a d : ℤ) {i n : ℕ} (hi : i ≤ n) :
    x a d i ∈ (state a d n).1 ∧ y a d i ∈ (state a d n).2 := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact current_mem a d 0
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact current_mem a d (n + 1)
    · obtain ⟨hx, hy⟩ := ih (by omega)
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

lemma future_ne (a d : ℤ) {i j : ℕ} (hi : i < j) :
    x a d i ≠ x a d j ∧ y a d i ≠ y a d j := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨hx,hy⟩ := history_mem a d (show i ≤ j by omega)
    obtain ⟨_,hdy,hax⟩ := step_admissible (state a d j).1 (state a d j).2
    change x a d (j+1) ∉ (state a d j).1 at hax
    change y a d (j+1) ∉ (state a d j).2 at hdy
    exact ⟨fun he => hax (he ▸ hx), fun he => hdy (he ▸ hy)⟩

lemma x_injective (a d : ℤ) : Function.Injective (x a d) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact ((future_ne a d h).1 hij).elim
  · exact h
  · exact ((future_ne a d h).1 hij.symm).elim

lemma y_injective (a d : ℤ) : Function.Injective (y a d) := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact ((future_ne a d h).2 hij).elim
  · exact h
  · exact ((future_ne a d h).2 hij.symm).elim

lemma x_succ_pos (a d : ℤ) (n : ℕ) : 0 < x a d (n+1) := by
  change 0 < (state a d n).1.headD 0 + step (state a d n).1 (state a d n).2
  have := (step_admissible (state a d n).1 (state a d n).2).1
  omega

lemma y_succ_ne (a d : ℤ) (n : ℕ) : y a d (n+1) ≠ 0 := by
  intro hz
  apply (future_ne a d (Nat.lt_succ_self n)).1
  change x a d n = x a d n + y a d (n+1)
  rw [hz, add_zero]

lemma x_nonneg (a d : ℤ) (ha : 0 ≤ a) (n : ℕ) : 0 ≤ x a d n := by
  cases n with
  | zero => exact ha
  | succ n => exact (x_succ_pos a d n).le

lemma x_pos (a d : ℤ) (ha : 0 < a) (n : ℕ) : 0 < x a d n := by
  cases n with
  | zero => exact ha
  | succ n => exact x_succ_pos a d n

lemma y_ne_zero (a d : ℤ) (hd : d ≠ 0) (n : ℕ) : y a d n ≠ 0 := by
  cases n with
  | zero => exact hd
  | succ n => exact y_succ_ne a d n

lemma x_history_iff (a d : ℤ) (n : ℕ) (z : ℤ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  constructor
  · induction n with
    | zero => 
      intro hz
      exact ⟨0, Nat.le_refl _, (List.mem_singleton.mp hz).symm⟩
    | succ n ih =>
      intro hz
      rcases List.mem_cons.mp hz with he | he
      · exact ⟨n+1, Nat.le_refl _, he.symm⟩
      · obtain ⟨i, hi, h⟩ := ih he
        exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, rfl⟩
    exact (history_mem a d hi).1

lemma y_history_iff (a d : ℤ) (n : ℕ) (z : ℤ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  constructor
  · induction n with
    | zero =>
      intro hz
      exact ⟨0, Nat.le_refl _, (List.mem_singleton.mp hz).symm⟩
    | succ n ih =>
      intro hz
      rcases List.mem_cons.mp hz with he | he
      · exact ⟨n+1, Nat.le_refl _, he.symm⟩
      · obtain ⟨i, hi, h⟩ := ih he
        exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, rfl⟩
    exact (history_mem a d hi).2

lemma greedy_le (a d : ℤ) (n : ℕ) (m : ℤ) (hm : 0 < m)
    (hx : ∀ i ≤ n, x a d i ≠ m) (hy : ∀ i ≤ n, y a d i ≠ m - x a d n) :
    x a d (n+1) ≤ m := by
  have hs := step_minimal (state a d n).1 (state a d n).2 (m - x a d n)
  have hbound : step (state a d n).1 (state a d n).2 ≤ m - x a d n := by
    apply hs
    change -x a d n < m - x a d n ∧ _ ∧ x a d n + (m - x a d n) ∉ _
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      obtain ⟨i, hi, he⟩ := (y_history_iff a d n _).mp h
      exact hy i hi he
    · rw [show x a d n + (m - x a d n) = m by omega]
      intro h
      obtain ⟨i, hi, he⟩ := (x_history_iff a d n _).mp h
      exact hx i hi he
  change x a d n + step (state a d n).1 (state a d n).2 ≤ m
  omega

-- A late record vertex makes any permanently missed positive vertex admissible.
theorem greedy_hits_positive (f g : ℕ → ℤ) (hpos : ∀ n, 0 ≤ f n)
    (hinj : Function.Injective f) (hd : ∀ n, g (n + 1) = f (n + 1) - f n)
    (hgreedy : ∀ n m, 0 < m → (∀ i ≤ n, f i ≠ m) →
      (∀ i ≤ n, g i ≠ m - f n) → f (n + 1) ≤ m)
    (m : ℤ) (hm : 0 < m) : ∃ n, f n = m := by
  classical
  have eventual (b : ℤ) : ∃ k : ℕ, ∀ i, b ≥ f i → i ≤ k := by
    obtain ⟨k, hk⟩ := ((Set.finite_Icc 0 b).preimage hinj.injOn).bddAbove
    exact ⟨k, fun i hi ↦ hk (show f i ∈ Set.Icc 0 b from ⟨hpos i, hi⟩)⟩
  by_contra! hmiss
  obtain ⟨k, hk⟩ := eventual m
  let bound (i : ℕ) := max (f i) (m - g i)
  obtain ⟨j, _, hj⟩ := (Finset.range (k + 1)).exists_max_image bound (by simp)
  have early (i : ℕ) (hi : i ≤ k) : bound i ≤ bound j :=
    hj i (Finset.mem_range.mpr (by omega))
  obtain ⟨k', hk'⟩ := eventual (bound j)
  have hex : ∃ n, bound j < f n := ⟨k' + 1, by
    by_contra! h
    have := hk' (k' + 1) h
    omega⟩
  let n := Nat.find hex
  have hn : bound j < f n := Nat.find_spec hex
  have late : k < n := by
    by_contra! h
    exact hn.not_ge ((le_max_left _ _).trans (early n h))
  have fresh : ∀ i ≤ n, g i ≠ m - f n := by
    intro i hi hg
    by_cases h : i ≤ k
    · have h' : m - g i ≤ bound j := (le_max_right _ _).trans (early i h)
      omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have ht : t < n := by omega
      have hprev : f t ≤ bound j := le_of_not_gt (Nat.find_min hex ht)
      have hrecord : f t ≤ f n := hprev.trans hn.le
      change g (t+1) = m - f n at hg
      rw [hd t] at hg
      have : f (t+1) ≤ m := by omega
      exact h (hk (t+1) this)
  exact (Nat.not_succ_le_self k) (by
    have := hk (n+1) (hgreedy n m hm (fun i _ ↦ hmiss i) fresh)
    omega)

lemma difference_eq (a d : ℤ) (n : ℕ) :
    y a d (n+1) = x a d (n+1) - x a d n := by
  change y a d (n+1) = (x a d n + y a d (n+1)) - x a d n
  omega

lemma positive_vertex_hit (a d m : ℤ) (ha : 0 ≤ a) (hm : 0 < m) :
    ∃ n, x a d n = m :=
  greedy_hits_positive (x a d) (y a d) (x_nonneg a d ha) (x_injective a d)
    (difference_eq a d) (greedy_le a d) m hm

-- The remaining questions concern coverage of the two signs of differences.
def H1 : Prop := ∀ a d t : ℤ, 0 ≤ a → 0 ≤ d → 0 < t → ∃ n, y a d n = t

def H2 : Prop := ∀ a d t : ℤ, 0 ≤ a → 0 ≤ d → t < 0 → ∃ n, y a d n = t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257885.main := by
  intro hp hn a d ha
  have xhit := positive_vertex_hit a d
  have xi := (x_injective a d).injOn (s := Set.univ)
  have yi := (y_injective a d).injOn (s := Set.univ)
  have yhit (hd : 0 ≤ d) (t : ℤ) (ht : t ≠ 0) : ∃ n, y a d n = t := by
    rcases lt_or_gt_of_ne ht with neg | pos
    · exact hn a d t ha hd neg
    · exact hp a d t ha hd pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨fun n _ => x_nonneg a d ha n, xi, ?_⟩
    intro t ht
    change 0 ≤ t at ht
    rcases eq_or_lt_of_le ht with rfl | ht
    · exact ⟨0, Set.mem_univ _, h⟩
    · obtain ⟨n, e⟩ := xhit t ha ht
      exact ⟨n, Set.mem_univ _, e⟩
  · intro h
    refine ⟨fun n _ => x_pos a d h n, xi, ?_⟩
    intro t ht
    obtain ⟨n, e⟩ := xhit t ha ht
    exact ⟨n, Set.mem_univ _, e⟩
  · intro h
    refine ⟨fun _ _ => Set.mem_univ _, yi, ?_⟩
    intro t _
    by_cases ht : t = 0
    · exact ⟨0, Set.mem_univ _, h.trans ht.symm⟩
    · obtain ⟨n, e⟩ := yhit (by omega) t ht
      exact ⟨n, Set.mem_univ _, e⟩
  · intro h
    refine ⟨fun n _ => y_ne_zero a d h.ne' n, yi, ?_⟩
    intro t ht
    obtain ⟨n, e⟩ := yhit h.le t ht
    exact ⟨n, Set.mem_univ _, e⟩

end OMA.R_oeis_a257885_R1
