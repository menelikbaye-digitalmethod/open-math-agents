import OMAStatements.S_oeis_a304363

open OMA.S_oeis_a304363

private theorem trajectory_succ (k t : ℕ) :
    trajectory k (t + 1) = stoppedStep (trajectory k t) :=
  Function.iterate_succ_apply' stoppedStep t k

private theorem trajectory_add (k m n : ℕ) :
    trajectory k (m + n) = trajectory (trajectory k n) m :=
  Function.iterate_add_apply stoppedStep m n k

private theorem stopped_reaches_one {k t : ℕ} (h : (collatzStep^[t]) k = 1) :
    ∃ s : ℕ, trajectory k s = 1 := by
  induction t generalizing k with
  | zero => exact ⟨0, h⟩
  | succ t ih =>
    by_cases hk : k = 1
    · exact ⟨0, hk⟩
    rw [Function.iterate_succ_apply] at h
    obtain ⟨s, hs⟩ := ih h
    have hstep : stoppedStep k = collatzStep k := if_neg hk
    refine ⟨s + 1, ?_⟩
    rw [trajectory, Function.iterate_succ_apply, hstep]
    exact hs

private theorem trajectory_pos {k : ℕ} (hk : 0 < k) (t : ℕ) :
    0 < trajectory k t := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    rw [trajectory_succ]
    unfold stoppedStep collatzStep
    split
    · omega
    · split <;> omega

private theorem no_return {k r : ℕ} (hk : 1 < k) (hit : ∃ t, trajectory k t = 1)
    (hr : 0 < r) (hreturn : trajectory k r = k) : False := by
  classical
  let t := Nat.find hit
  have ht : trajectory k t = 1 := Nat.find_spec hit
  by_cases hrt : r ≤ t
  · have hshort : trajectory k (t - r) = 1 := calc
      trajectory k (t - r) = trajectory k (t - r + r) := by
        rw [trajectory_add, hreturn]
      _ = trajectory k t := by rw [Nat.sub_add_cancel hrt]
      _ = 1 := ht
    exact Nat.find_min hit (by omega : t - r < t) hshort
  · have hsum : r - t + t = r := Nat.sub_add_cancel (by omega)
    have habsorb : trajectory 1 (r - t) = 1 :=
      Function.iterate_fixed (f := stoppedStep) (by rfl) _
    rw [← hsum, trajectory_add, ht, habsorb] at hreturn
    omega

private theorem predecessor_of_one {x : ℕ} (hx : x ≠ 1) (h : stoppedStep x = 1) :
    x = 2 := by
  by_cases he : Even x
  · have hhalf : x / 2 = 1 := by simpa only [stoppedStep, hx, collatzStep, he, if_false, if_true] using h
    obtain ⟨d, hd⟩ := he
    omega
  · have htriple : 3 * x + 1 = 1 := by
      simpa only [stoppedStep, hx, collatzStep, he, if_false] using h
    have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    omega

private theorem away_of_not_toward {k t : ℕ} (hk : 0 < k)
    (hlive : trajectory k t ≠ 1) (hstart : trajectory k t ≠ k)
    (h : ¬ directedToward k t) : directedAway k t := by
  have hpos := trajectory_pos hk t
  simp only [directedToward, trajectory_succ, stoppedStep, if_neg hlive, collatzStep] at h
  simp only [directedAway, trajectory_succ, stoppedStep, if_neg hlive, collatzStep]
  by_cases he : Even (trajectory k t)
  · simp only [if_pos he] at h ⊢
    exact Or.inr ⟨he, by omega, by omega⟩
  · simp only [if_neg he] at h ⊢
    exact Or.inl ⟨Nat.not_even_iff_odd.mp he, by omega, by omega⟩

private theorem first_break {k : ℕ} (hk : 2 < k) (hit : ∃ t, trajectory k t = 1) :
    ∃ t : ℕ, 0 < t ∧
      (∀ s : ℕ, 0 < s → s < t → directedToward k s) ∧ directedAway k t := by
  classical
  let m := Nat.find hit
  have hm : trajectory k m = 1 := Nat.find_spec hit
  have hm0 : m ≠ 0 := by
    intro he
    rw [he] at hm
    change k = 1 at hm
    omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hp_lt : p < m := by omega
  have hp1 : trajectory k (p + 1) = 1 := by
    rw [hp] at hm
    exact hm
  have hp2 : trajectory k p = 2 :=
    predecessor_of_one (Nat.find_min hit hp_lt) (by
      rw [trajectory_succ] at hp1
      exact hp1)
  have hp_pos : 0 < p := by
    by_contra! h
    have hp0 : p = 0 := by omega
    rw [hp0] at hp2
    change k = 2 at hp2
    omega
  have hp_away : ¬ directedToward k p := by
    unfold directedToward
    rw [hp2, hp1]
    omega
  have hex : ∃ t : ℕ, 0 < t ∧ ¬ directedToward k t := ⟨p, hp_pos, hp_away⟩
  let t := Nat.find hex
  obtain ⟨ht_pos, ht_fail⟩ := Nat.find_spec hex
  have ht_le : t ≤ p := Nat.find_min' hex ⟨hp_pos, hp_away⟩
  refine ⟨t, ht_pos, ?_, ?_⟩
  · intro s hs hst
    by_contra h
    exact Nat.find_min hex hst ⟨hs, h⟩
  · exact away_of_not_toward (by omega)
      (Nat.find_min hit (lt_of_le_of_lt ht_le hp_lt))
      (no_return (by omega) hit ht_pos) ht_fail

private theorem index_zero : IsTerm 0 2 := by
  constructor
  · refine ⟨by decide, by decide, ?_⟩
    intro t ht hle
    omega
  · intro j hj
    have hpos : 0 < j := hj.1
    obtain ⟨d, hd⟩ := hj.2.1
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a304363.main := by
  intro collatz
  have hit (k : ℕ) (hk : 0 < k) : ∃ t, trajectory k t = 1 := by
    obtain ⟨t, ht⟩ := collatz k hk
    exact stopped_reaches_one ht
  refine ⟨?_, ?_, index_zero, by decide⟩
  · intro k hk t ht
    exact no_return hk (hit k (by omega)) ht
  · intro k _ hk
    exact first_break hk (hit k (by omega))
