import OMAStatements.S_mo_312838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ hat
  classical
  let f : B → B := fun x => if hx : x ≠ ⊥ then Classical.choose (hat x hx) else ⊥
  have hf : ∀ x : B, x ≠ ⊥ → ⊥ < f x ∧ f x < x := by
    intro x hx
    have := Classical.choose_spec (hat x hx)
    simp only [f, dif_pos hx]
    exact this
  let c : ℕ → B := fun n => (fun x => x \ f x)^[n] ⊤
  have csucc : ∀ n, c (n + 1) = c n \ f (c n) := by
    intro n
    simp only [c, Function.iterate_succ_apply']
  have cne : ∀ n, c n ≠ ⊥ := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [csucc]
      intro h
      rw [sdiff_eq_bot_iff] at h
      exact absurd h (not_le_of_gt (hf _ ih).2)
  have canti : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    rw [csucc]
    exact sdiff_le
  let d : B := ⨅ n, c n
  refine ⟨fun n => c n ⊓ dᶜ, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    -- y = f (c n) is below a n and disjoint from a (n+1)
    have hy := hf _ (cne n)
    have hyle : f (c n) ≤ c n ⊓ dᶜ := by
      refine le_inf hy.2.le ?_
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      apply le_bot_iff.mp
      calc f (c n) ⊓ d ≤ f (c n) ⊓ c (n + 1) := inf_le_inf_left _ (iInf_le _ _)
        _ = ⊥ := by
          rw [csucc]
          exact disjoint_iff.mp disjoint_sdiff_self_right
    refine lt_of_le_of_ne (inf_le_inf_right _ (canti (Nat.le_succ n))) ?_
    intro heq
    have h1 : f (c n) ≤ c (n + 1) := le_trans hyle (heq ▸ inf_le_left)
    have h2 : f (c n) ⊓ c (n + 1) = ⊥ := by
      rw [csucc]
      exact disjoint_iff.mp disjoint_sdiff_self_right
    rw [inf_eq_left.mpr h1] at h2
    exact hy.1.ne' h2
  · intro n h
    have hy := hf _ (cne n)
    have hyle : f (c n) ≤ c n ⊓ dᶜ := by
      refine le_inf hy.2.le ?_
      rw [le_compl_iff_disjoint_right, disjoint_iff]
      apply le_bot_iff.mp
      calc f (c n) ⊓ d ≤ f (c n) ⊓ c (n + 1) := inf_le_inf_left _ (iInf_le _ _)
        _ = ⊥ := by
          rw [csucc]
          exact disjoint_iff.mp disjoint_sdiff_self_right
    exact hy.1.ne' (le_bot_iff.mp (h ▸ hyle))
  · intro x hx
    have h1 : x ≤ d := le_iInf fun n => le_trans (hx n) inf_le_left
    have h2 : x ≤ dᶜ := le_trans (hx 0) inf_le_right
    exact le_bot_iff.mp (le_trans (le_inf h1 h2) (inf_compl_self d).le)

