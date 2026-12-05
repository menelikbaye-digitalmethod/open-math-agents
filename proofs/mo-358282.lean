import OMAStatements.S_mo_358282
import Mathlib

/-- An ideal of `ZMod 4 ⊕ (ℕ → ZMod 4)` (trivial square-zero extension) that is finitely
generated and lies in the square-zero part is a finite set. -/
theorem OMA.fin_of_fg (I : Ideal (TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4))) (hI : I.FG) :
    (∀ r ∈ I, r.fst = 0) → (I : Set (TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4))).Finite := by
  induction I, hI using Submodule.fg_induction with
  | singleton x =>
    intro hx
    have hx0 : x.fst = 0 := hx x (Submodule.mem_span_singleton_self x)
    refine (Set.finite_range (fun c : ZMod 4 =>
      (TrivSqZeroExt.inl c : TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4)) * x)).subset ?_
    intro r hr
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr
    refine ⟨a.fst, ?_⟩
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hx0]
    · simp [hx0]
  | sup M₁ M₂ hM₁ hM₂ h1 h2 =>
    intro h
    have f1 := h1 (fun r hr => h r (Submodule.mem_sup_left hr))
    have f2 := h2 (fun r hr => h r (Submodule.mem_sup_right hr))
    refine (f1.add f2).subset ?_
    intro r hr
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hr
    exact Set.add_mem_add ha hb

theorem OMA.zmod4 : ∀ u v w : ZMod 4, w + v * 2 = u * 2 → w * 2 = 0 := by decide

theorem OMA.two_ne : (2 : ZMod 4) ≠ 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358282.main) := by
  intro h
  have key := h (TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4)) (TrivSqZeroExt.inl 2)
    (TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1) ?_ ?_
  · have hle : ∀ r ∈ (Ideal.span {(TrivSqZeroExt.inl 2 : TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4))} ⊓
        Ideal.span {(TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 1 :
          TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4))}), r.fst = 0 := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := Submodule.mem_inf.mp hr
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr1
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr2
      have h1 := congrArg TrivSqZeroExt.fst hb
      have h2 := congrFun (congrArg TrivSqZeroExt.snd hb) 0
      simp at h1 h2
      simp
      have := OMA.zmod4 (a.snd 0) (b.snd 0) (b.fst) h2
      rw [← h1]; exact this
    have hfin := OMA.fin_of_fg _ key hle
    refine (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (TrivSqZeroExt.inr (Pi.single k 2) :
        TrivSqZeroExt (ZMod 4) (ℕ → ZMod 4))) ?_ ?_) hfin
    · intro k l hkl
      have h3 := congrFun (congrArg TrivSqZeroExt.snd hkl) k
      simp at h3
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at h3
      exact OMA.two_ne h3
    · intro k
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · refine Ideal.mem_span_singleton'.mpr ⟨TrivSqZeroExt.inr (Pi.single k 1), ?_⟩
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · ext i
          simp [Pi.single_apply]
      · refine Ideal.mem_span_singleton'.mpr ⟨TrivSqZeroExt.inr (Pi.single k 1), ?_⟩
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · ext i
          simp [Pi.single_apply]
  · intro h0
    have := congrArg TrivSqZeroExt.fst h0
    simp at this
    exact OMA.two_ne this
  · intro h0
    have := congrArg TrivSqZeroExt.fst h0
    simp at this
    exact OMA.two_ne this
