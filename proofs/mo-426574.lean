import OMAStatements.S_mo_426574
import Mathlib

open OMA.S_mo_426574

namespace OMA.S_mo_426574

private theorem exists_absent (s : Finset ℕ) : ∃ n, n ∉ s := by
  refine ⟨s.sup id + 1, ?_⟩
  intro hm
  have h := Finset.le_sup (f := id) hm
  change s.sup id + 1 ≤ s.sup id at h
  omega

private def firstAbsent (s : Finset ℕ) : ℕ := Nat.find (exists_absent s)

private theorem absent (s : Finset ℕ) : firstAbsent s ∉ s := Nat.find_spec (exists_absent s)

private theorem present {s : Finset ℕ} {n : ℕ} (hn : n < firstAbsent s) : n ∈ s := by
  by_contra hn'
  exact (Nat.not_le_of_gt hn) (Nat.find_min' (exists_absent s) hn')

private theorem firstAbsent_eq {s : Finset ℕ} {n : ℕ} (hn : n ∉ s)
    (hl : ∀ k < n, k ∈ s) : firstAbsent s = n := by
  exact le_antisymm (Nat.find_min' (exists_absent s) hn)
    (le_of_not_gt fun h : firstAbsent s < n => absent s (hl _ h))

private def up (s : Finset ℕ) : Finset ℕ := insert (firstAbsent s) s

private theorem firstAbsent_lt_up (s : Finset ℕ) : firstAbsent s < firstAbsent (up s) := by
  by_contra h
  have hl : firstAbsent (up s) ≤ firstAbsent s := by omega
  rcases lt_or_eq_of_le hl with hlt | heq
  · exact absent (up s) (Finset.mem_insert_of_mem (present hlt))
  · apply absent (up s)
    rw [heq]
    exact Finset.mem_insert_self _ _

private theorem reached (n : ℕ) :
    ∀ s : Finset ℕ, n ∉ s → ∃ i : ℕ, (up^[i]) s = s ∪ Finset.range n := by
  suffices h : ∀ d, ∀ s : Finset ℕ, n - firstAbsent s = d →
      n ∉ s → ∃ i : ℕ, (up^[i]) s = s ∪ Finset.range n by
    intro s hn
    exact h _ s rfl hn
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s hd hn
    have hle : firstAbsent s ≤ n := Nat.find_min' (exists_absent s) hn
    rcases lt_or_eq_of_le hle with hs | hs
    · have hnext : n ∉ up s := by
        simp [up, ne_of_gt hs, hn]
      have hlt := firstAbsent_lt_up s
      have hsmaller : n - firstAbsent (up s) < d := by omega
      obtain ⟨i, hi⟩ := ih _ hsmaller (up s) rfl hnext
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, hi]
      ext k
      simp only [up, Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ((rfl | hk) | hk)
        · exact Or.inr hs
        · exact Or.inl hk
        · exact Or.inr hk
      · rintro (hk | hk)
        · exact Or.inl (Or.inr hk)
        · exact Or.inr hk
    · refine ⟨0, ?_⟩
      change s = s ∪ Finset.range n
      apply (Finset.union_eq_left.mpr ?_).symm
      intro k hk
      exact present (by simpa [hs] using Finset.mem_range.mp hk)

private theorem iter_subset (s : Finset ℕ) (i : ℕ) : s ⊆ (up^[i]) s := by
  induction i with
  | zero => exact Finset.Subset.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hk => Finset.mem_insert_of_mem (ih hk)

private theorem iter_height (s : Finset ℕ) (i : ℕ) :
    firstAbsent s + i ≤ firstAbsent ((up^[i]) s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hs := firstAbsent_lt_up ((up^[i]) s)
    omega

private def branches (s : Finset ℕ) (m : ℕ) (i : Fin (m + 1)) : Finset ℕ :=
  s \ Finset.Ico (m - i.val) m

private theorem branch_height {s : Finset ℕ} {a b : ℕ}
    (ha : a < b) (hb : b ≤ firstAbsent s) :
    firstAbsent (s \ Finset.Ico a b) = a := by
  apply firstAbsent_eq
  · intro hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_Ico.mpr ⟨le_rfl, ha⟩)
  · intro n hn
    exact Finset.mem_sdiff.mpr ⟨present (by omega), by simp [not_le_of_gt hn]⟩

private theorem branch_path {s : Finset ℕ} {m : ℕ} (hm : m ≤ firstAbsent s) :
    DownPath up s (branches s m) := by
  constructor
  · simp [branches]
  · intro i
    let a := m - (i.val + 1)
    have ha : a < m := by have := i.isLt; omega
    have ha' : a + 1 = m - i.val := by have := i.isLt; omega
    change up (s \ Finset.Ico a m) = s \ Finset.Ico (m - i.val) m
    rw [up, branch_height ha hm, ← ha']
    have hmem : a ∈ s := present (lt_of_lt_of_le ha hm)
    ext k
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico]
    by_cases hka : k = a
    · subst k
      exact iff_of_true (Or.inl rfl) ⟨hmem, by omega⟩
    · by_cases hks : k ∈ s
      · simp only [hka, hks, false_or, true_and]
        omega
      · simp [hka, hks]

private theorem separated (s : Finset ℕ) (n : ℕ) :
    (firstAbsent s < n ∧ n ∉ s) ↔ ∃ i : ℕ, 0 < i ∧ firstAbsent ((up^[i]) s) = n := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨i, hi⟩ := reached n s hn
    have hu : firstAbsent (s ∪ Finset.range n) = n := by
      apply firstAbsent_eq (by simp [hn])
      exact fun k hk => Finset.mem_union_right _ (Finset.mem_range.mpr hk)
    refine ⟨i, ?_, hi ▸ hu⟩
    by_contra hip
    have hz : i = 0 := by omega
    subst i
    change s = s ∪ Finset.range n at hi
    rw [← hi] at hu
    omega
  · rintro ⟨i, hi, h⟩
    have hlt := iter_height s i
    refine ⟨by omega, ?_⟩
    intro hn
    exact absent ((up^[i]) s) (h ▸ iter_subset s i hn)

end OMA.S_mo_426574

theorem OMA.solution : type_of% @OMA.S_mo_426574.main := by
  refine ⟨Finset ℕ, up, firstAbsent, fun s => (ZFSet.powerset^[s.card]) ∅,
    fun s => {n | firstAbsent s < n ∧ n ∉ s}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t heq
    have hh : firstAbsent s = firstAbsent t := congrArg Prod.fst heq
    have hs : {n | firstAbsent s < n ∧ n ∉ s} = {n | firstAbsent t < n ∧ n ∉ t} :=
      congrArg (fun x => x.2.2) heq
    ext n
    rcases lt_trichotomy n (firstAbsent s) with h | h | h
    · exact iff_of_true (present h) (present (by omega))
    · exact iff_of_false (h.symm ▸ absent s) ((h.trans hh).symm ▸ absent t)
    · have hmem := Set.ext_iff.mp hs n
      change (firstAbsent s < n ∧ n ∉ s) ↔ (firstAbsent t < n ∧ n ∉ t) at hmem
      rw [and_iff_right h, and_iff_right (hh ▸ h)] at hmem
      exact not_iff_not.mp hmem
  · intro s t
    let n := max (s.sup id) (t.sup id) + 1
    have hs : s ⊆ Finset.range n := by
      intro k hk
      have h := Finset.le_sup (f := id) hk
      exact Finset.mem_range.mpr (by change k ≤ s.sup id at h; dsimp [n]; omega)
    have ht : t ⊆ Finset.range n := by
      intro k hk
      have h := Finset.le_sup (f := id) hk
      exact Finset.mem_range.mpr (by change k ≤ t.sup id at h; dsimp [n]; omega)
    obtain ⟨i, hi⟩ := reached n s (fun hn => by simpa using hs hn)
    obtain ⟨j, hj⟩ := reached n t (fun hn => by simpa using ht hn)
    exact ⟨i, j, by rw [hi, hj, Finset.union_eq_right.mpr hs, Finset.union_eq_right.mpr ht]⟩
  · intro s i hi heq
    have h := iter_height s i
    rw [heq] at h
    omega
  · intro s m p hp
    have bounds : ∀ i : ℕ, ∀ hi : i ≤ m,
        firstAbsent (p ⟨i, by omega⟩) + i ≤ firstAbsent s := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [Nat.add_zero]
        change firstAbsent (p 0) ≤ firstAbsent s
        exact le_of_eq (congrArg firstAbsent hp.1)
      | succ i ih =>
        intro hi
        let j : Fin m := ⟨i, by omega⟩
        have hstep := firstAbsent_lt_up (p j.succ)
        rw [hp.2 j] at hstep
        have hstep' : firstAbsent (p ⟨i + 1, by omega⟩) <
            firstAbsent (p ⟨i, by omega⟩) := hstep
        have hprev := ih (by omega)
        omega
    have h := bounds m le_rfl
    omega
  · intro s
    exact ⟨branches s (firstAbsent s), branch_path le_rfl⟩
  · intro s
    refine ⟨fun m => branches s m.val, fun m => branch_path m.isLt.le, ?_⟩
    intro m n hmn i j hi hj
    have hmn' : m.val ≠ n.val := fun h => hmn (Fin.ext h)
    rcases lt_or_gt_of_ne hmn' with h | h
    · intro heq
      have hjBound := j.isLt
      have hn : n.val - 1 ∈ branches s m.val i := by
        apply Finset.mem_sdiff.mpr
        exact ⟨present (by have := n.isLt; omega), fun h₁ => by
          have := (Finset.mem_Ico.mp h₁).2
          omega⟩
      change branches s m.val i = branches s n.val j at heq
      rw [heq] at hn
      exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · intro heq
      have hiBound := i.isLt
      have hm : m.val - 1 ∈ branches s n.val j := by
        apply Finset.mem_sdiff.mpr
        exact ⟨present (by have := m.isLt; omega), fun h₁ => by
          have := (Finset.mem_Ico.mp h₁).2
          omega⟩
      change branches s m.val i = branches s n.val j at heq
      rw [← heq] at hm
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  · intro n
    exact ⟨Finset.range n, firstAbsent_eq (by simp) (fun k hk => Finset.mem_range.mpr hk)⟩
  · intro s
    change (ZFSet.powerset^[(up s).card]) ∅ = ((ZFSet.powerset^[s.card]) ∅).powerset
    rw [up, Finset.card_insert_of_notMem (absent s), Function.iterate_succ_apply']
  · exact separated
