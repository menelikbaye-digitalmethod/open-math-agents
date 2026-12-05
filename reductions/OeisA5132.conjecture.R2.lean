import FormalConjectures.OEIS.«5132»

-- Credit: @perturbedmuffin

/-!
An occurrence of m+1 at index at least m forces an occurrence of m
within two more steps, unless m has already appeared. Values visited by
their own indices split the value axis into finite intervals. For each
interval of values without an early visit, only its upper boundary
needs a separate late contact, and an addition from an early successor
already supplies one. The two remaining boundary estimates distinguish
whether the early successor was a new record.
-/

namespace OMA.R_OeisA5132_conjecture_R2

open OeisA5132

private def early (m : ℕ) : Prop := ∃ t ≤ m, a t = m

private def earlyRecord (m : ℕ) : Prop :=
  ∃ t ≤ m, a t = m ∧ ∀ j < t, a j < m

private def closedExit (m : ℕ) : Prop :=
  ∀ t ≤ m + 1, a t = m + 1 → a (t + 1) ≠ a t + (t + 1)

-- The prefix membership argument also appears in the affine-contact reduction.
private theorem seen_iff (n m : ℕ) :
    m ∈ sequencePrefix n ↔ ∃ j ≤ n, a j = m := by
  induction n with
  | zero => simp [sequencePrefix, a, eq_comm]
  | succ n ih =>
    have hnext : nextTerm (sequencePrefix n) (n + 1) = a (n + 1) := by
      simp [a, sequencePrefix]
    rw [prefix_succ, List.mem_append, List.mem_singleton, ih, hnext]
    constructor
    · rintro (⟨j, hj, haj⟩ | he)
      · exact ⟨j, hj.trans (Nat.le_succ _), haj⟩
      · exact ⟨n + 1, le_rfl, he.symm⟩
    · rintro ⟨j, hj, haj⟩
      rcases lt_or_eq_of_le hj with hj' | rfl
      · exact Or.inl ⟨j, by omega, haj⟩
      · exact Or.inr haj.symm

private theorem hit_of_contact {m t : ℕ} (hm : 0 < m)
    (ht : a t = t + 1 + m) : ∃ j, a j = m := by
  by_cases hseen : m ∈ sequencePrefix t
  · obtain ⟨j, _, hj⟩ := (seen_iff t m).mp hseen
    exact ⟨j, hj⟩
  have hlt : t + 1 < a t := by omega
  have hsub : a t - (t + 1) = m := by omega
  refine ⟨t + 1, ?_⟩
  rw [a_succ, if_pos ⟨hlt, hsub.symm ▸ hseen⟩, hsub]

private theorem hit_predecessor {m t : ℕ} (hm : 0 < m) (ht : m ≤ t)
    (ha : a t = m + 1) : ∃ j, a j = m := by
  have hno : ¬ (t + 1 < a t ∧ a t - (t + 1) ∉ sequencePrefix t) := by
    intro h
    omega
  have hstep : a (t + 1) = (t + 1) + 1 + m := by
    rw [a_succ, if_neg hno, ha]
    omega
  exact hit_of_contact hm hstep

private theorem early_record_above (m : ℕ) :
    ∃ e, m < e ∧ e ≤ 2 * m + 1 ∧ earlyRecord e := by
  have hbounded : ∃ j ≤ m + 1, m < a j := by
    by_cases h : m < a m
    · exact ⟨m, by omega, h⟩
    have hno : ¬ (m + 1 < a m ∧ a m - (m + 1) ∉ sequencePrefix m) := by
      intro hall
      omega
    refine ⟨m + 1, le_rfl, ?_⟩
    rw [a_succ, if_neg hno]
    omega
  obtain ⟨j, hj, hja⟩ := hbounded
  have hex : ∃ t, m < a t := ⟨j, hja⟩
  let k := Nat.find hex
  have hk : m < a k := Nat.find_spec hex
  have hkle : k ≤ m + 1 := (Nat.find_min' hex hja).trans hj
  have hmin (u : ℕ) (hu : u < k) : a u ≤ m :=
    le_of_not_gt (Nat.find_min hex hu)
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, a_0] at hk
    omega
  obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have hprev : a t ≤ m := hmin t (by omega)
  have hadd : a (t + 1) = a t + (t + 1) := by
    by_cases htest : t + 1 < a t ∧ a t - (t + 1) ∉ sequencePrefix t
    · rw [ht, a_succ, if_pos htest] at hk
      omega
    · rw [a_succ, if_neg htest]
  have hsum : a k = a t + k := by rw [ht, hadd]
  refine ⟨a k, hk, by omega, k, by omega, rfl, ?_⟩
  intro u hu
  exact (hmin u hu).trans_lt hk

/-- Late contact at a boundary whose early successor set a record. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ¬early m → closedExit m → earlyRecord (m + 1) →
  ∃ t ≥ m, a t = t + 1 + m

/-- Late contact at a boundary whose early successor lies below a
previous record. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ¬early m → closedExit m → early (m + 1) → ¬earlyRecord (m + 1) →
  ∃ t ≥ m, a t = t + 1 + m

theorem main : H1 → H2 → type_of% @OeisA5132.conjecture := by
  intro hRecord hOther m
  have descend (u : ℕ) (hsucc : ∃ j, a j = u + 1) : ∃ j, a j = u := by
    by_cases hu : u = 0
    · exact ⟨0, a_0.trans hu.symm⟩
    have hupos : 0 < u := by omega
    by_cases he : early u
    · obtain ⟨j, _, hj⟩ := he
      exact ⟨j, hj⟩
    by_cases hExit : closedExit u
    swap
    · unfold closedExit at hExit
      push Not at hExit
      obtain ⟨t, _, ht, hadd⟩ := hExit
      exact hit_of_contact hupos (by omega : a (t + 1) = (t + 1) + 1 + u)
    by_cases hes : early (u + 1)
    · have hcontact : ∃ t ≥ u, a t = t + 1 + u := by
        by_cases hr : earlyRecord (u + 1)
        · exact hRecord u hupos he hExit hr
        · exact hOther u hupos he hExit hes hr
      obtain ⟨t, _, ht⟩ := hcontact
      exact hit_of_contact hupos ht
    · obtain ⟨j, hj⟩ := hsucc
      have hje : ¬j ≤ u + 1 := fun hj' => hes ⟨j, hj', hj⟩
      exact hit_predecessor hupos (by omega) hj
  obtain ⟨e, hme, _, t, _, ht, _⟩ := early_record_above m
  have cover (r : ℕ) (hr : r ≤ e) : ∃ j, a j = e - r := by
    induction r with
    | zero => exact ⟨t, by simpa using ht⟩
    | succ r ih =>
      have hstep : e - r = (e - (r + 1)) + 1 := by omega
      exact descend (e - (r + 1)) (hstep ▸ ih (by omega))
  simpa only [Nat.sub_sub_self hme.le] using cover (e - m) (by omega)

end OMA.R_OeisA5132_conjecture_R2
