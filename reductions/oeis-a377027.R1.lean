import OMAStatements.S_oeis_a377027

/-!
# Reduction of OEIS A377027 to the behavior of ones

The kth one produces k for k ≥ 2. Once every positive integer is represented, the first
appearance of an index j produces another copy of a(j), at an index strictly greater than j.
Thus infinitely many ones suffice for recurrence of every value. The remaining questions are
whether ones recur and whether recurrent ones force infinitely many applications of the reset rule.

Source: https://oeis.org/A377027
Credit: @vick33
-/

namespace OMA.R_oeis_a377027_R1
open S_oeis_a377027

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

private theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_first {a : ℕ → ℕ} {n v : ℕ}
    (hn : n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}) (hfirst : ∀ i < n, i ∉ {n : ℕ | 1 ≤ n ∧ a n = v}) : count a n v = 1 := by
  unfold count
  rw [show (Finset.Icc 1 n).filter (fun i => a i = v) = {n} by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, hin⟩, hiv⟩
      exact eq_of_le_of_not_lt hin (fun h => hfirst i h ⟨hi, hiv⟩)
    · rintro rfl
      exact ⟨⟨hn.1, le_rfl⟩, hn.2⟩]
  simp

/-- At the first occurrence of index j, the next term copies the value at j. -/
theorem later_copy {a : ℕ → ℕ} (ha : IsA377027 a) {j : ℕ}
    (represented : ({n : ℕ | 1 ≤ n ∧ a n = j}).Nonempty) :
    ∃ k, j < k ∧ a k = a j := by
  classical
  let i := Nat.find represented
  have hi : i ∈ {n : ℕ | 1 ≤ n ∧ a n = j} := Nat.find_spec represented
  have hfirst : ∀ t < i, t ∉ {n : ℕ | 1 ≤ n ∧ a n = j} := fun t ht => Nat.find_min represented ht
  have hji : j ≤ i := hi.2 ▸ (term_bounds ha i hi.1).2.1
  have hnovel := (ha.2 (i + 1) (by have := hi.1; omega)).1
  rw [Nat.add_sub_cancel, hi.2] at hnovel
  exact ⟨i + 1, by omega, hnovel (count_first hi hfirst)⟩

/-- Coverage of the positive integers implies recurrence of every value. -/
theorem recurrent_of_surjective {a : ℕ → ℕ} (ha : IsA377027 a)
    (hs : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty) :
    ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite := by
  intro m hm
  obtain ⟨start, hstart⟩ := hs m hm
  have later : ∀ j ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, ∃ k ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, j < k := by
    intro j hj
    obtain ⟨k, hjk, hcopy⟩ := later_copy ha (hs j hj.1)
    exact ⟨k, ⟨by have := hj.1; omega, hcopy.trans hj.2⟩, hjk⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero => exact ⟨start, hstart, hstart.1⟩
  | succ n ih =>
    obtain ⟨j, hj, hnj⟩ := ih
    obtain ⟨k, hk, hjk⟩ := later j hj
    exact ⟨k, hk, by omega⟩

theorem count_unbounded {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite) (m : ℕ) :
    ∃ n, m ≤ count a n v := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
    refine ⟨j, ?_⟩
    have hmono : m ≤ count a (j - 1) v := hi.trans (count_mono (by omega))
    have hj1 : j - 1 + 1 = j := by have := hj.1; omega
    have hstep := count_succ a (j - 1) v
    rw [hj1, if_pos hj.2] at hstep
    omega

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

/-- The m-th occurrence of one produces m, for m ≥ 2. -/
theorem nth_occurrence {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite)
    {m : ℕ} (hm : 1 ≤ m) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m :=
  count_reaches hm (count_unbounded hinf m)

theorem surjective_of_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a)
    (hones : ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite) : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty := by
  intro m hm
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, le_rfl, ha.1⟩
  obtain ⟨n, hn, hcount⟩ := nth_occurrence hones hm
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  have hprod := (ha.2 (n + 1) (by have := hn.1; omega)).2.1
  rw [Nat.add_sub_cancel, hn.2, hcount, mul_one] at hprod
  have hle : m ≤ n := hcount ▸ count_le a n 1
  exact hprod (by omega) (by omega)

theorem recurrent_iff_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a) :
    (∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite) ↔ ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite :=
  ⟨fun h => h 1 le_rfl, fun h => recurrent_of_surjective ha (surjective_of_one_recurrent ha h)⟩

/-- Ones occur at arbitrarily large indices. -/
def H1 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite

/-- If ones recur, the reset branch is used at arbitrarily large indices. -/
def H2 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite →
    {n : ℕ | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027.main := by
  intro h1 h2 a ha
  have hones := h1 a ha
  exact ⟨h2 a ha hones, (recurrent_iff_one_recurrent ha).2 hones⟩

end OMA.R_oeis_a377027_R1
