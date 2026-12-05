import OMAStatements.S_mo_436062
import Mathlib

open Set

private theorem maxNonzero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : max a b ≠ 0 := by
  by_cases hab : a ≤ b
  · rwa [max_eq_right hab]
  · rwa [max_eq_left (le_of_not_ge hab)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436062.main) := by
  intro h
  -- Maximum gives a continuous semigroup operation on the usual real line.
  let addMax : AddSemigroup ℝ :=
    { add := max, add_assoc := max_assoc }
  letI : Add ℝ := addMax.toAdd
  have hcont : SeparatelyContinuousAdd ℝ := by
    constructor
    · intro a
      change Continuous (fun x : ℝ => max a x)
      exact continuous_const.max continuous_id
    · intro a
      change Continuous (fun x : ℝ => max x a)
      exact continuous_id.max continuous_const
  let S : AddSubsemigroup ℝ :=
    { carrier := {x | x ≠ 0}
      add_mem' := by
        intro a b ha hb
        change max a b ≠ 0
        exact maxNonzero ha hb }
  let E : AddSubsemigroup (ℝ × ℝ) :=
    { carrier := {q | q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ (0 ≤ q.1 ∨ 1 ≤ q.2)}
      add_mem' := by
        intro a b ha hb
        change a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ (0 ≤ a.1 ∨ 1 ≤ a.2) at ha
        change b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ (0 ≤ b.1 ∨ 1 ≤ b.2) at hb
        change max a.1 b.1 ≠ 0 ∧ max a.2 b.2 ≠ 0 ∧
          (0 ≤ max a.1 b.1 ∨ 1 ≤ max a.2 b.2)
        refine ⟨maxNonzero ha.1 hb.1, maxNonzero ha.2.1 hb.2.1, ?_⟩
        by_cases hpos : 0 ≤ max a.1 b.1
        · exact Or.inl hpos
        · exact Or.inr ((ha.2.2.resolve_left fun ha0 => hpos (ha0.trans (le_max_left _ _))).trans
            (le_max_left _ _)) }
  have hE : E ≤ S.prod S := fun _ hq => ⟨hq.1, hq.2.1⟩
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hS : (0 : ℝ) ∈ closure (S : Set ℝ) :=
    closure_mono (fun _ hx => ne_of_gt hx) h0
  have hdiag : Continuous (fun x : ℝ => (x, x)) := continuous_id.prodMk continuous_id
  have hE0 : ((0, 0) : ℝ × ℝ) ∈ closure (E : Set (ℝ × ℝ)) := by
    apply closure_mono _ (mem_closure_image hdiag.continuousAt h0)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ne_of_gt hx, ne_of_gt hx, Or.inl hx.le⟩
  let A : Set ℝ := Iio 0
  have hA : A ⊆ Prod.fst '' (E : Set (ℝ × ℝ)) := by
    intro x hx
    exact ⟨(x, 1), ⟨ne_of_lt hx, one_ne_zero, Or.inr le_rfl⟩, rfl⟩
  have hA0 : (0 : ℝ) ∈ closure A := by simp [A, closure_Iio]
  have hresult := @h ℝ inferInstance addMax hcont S 0 (max_self 0) (by intro hn; exact hn rfl)
    hS E hE hE0 A hA hA0
  have hclosed : IsClosed {q : ℝ × ℝ | 1 ≤ q.2} :=
    isClosed_le continuous_const continuous_snd
  have hsub : (A ×ˢ (S : Set ℝ)) ∩ (E : Set (ℝ × ℝ)) ⊆ {q | 1 ≤ q.2} := by
    intro q hq
    have hq0 : q.1 < 0 := hq.1.1
    have hsign : 0 ≤ q.1 ∨ 1 ≤ q.2 := hq.2.2.2
    exact hsign.resolve_left (not_le_of_gt hq0)
  have hbad := closure_minimal hsub hclosed hresult
  exact (not_le_of_gt (show (0 : ℝ) < 1 by norm_num)) hbad
