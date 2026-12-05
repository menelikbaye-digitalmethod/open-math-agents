import OMAStatements.S_mo_483987
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483987.main) := by
  intro h
  classical
  obtain ⟨A, hBA, K, hK, f, -, -, -, -, hcomp, hfree⟩ := h
  obtain ⟨x⟩ : Nonempty K := inferInstance
  let J : Order.Ideal A :=
    { carrier := {b | ∃ s : Finset A, (∀ a ∈ s, ∃ S ∈ f a, x ∉ S) ∧ b ≤ s.sup id}
      lower' := by
        intro b c hcb hb
        obtain ⟨s, hs, hbs⟩ := hb
        exact ⟨s, hs, le_trans hcb hbs⟩
      nonempty' := ⟨⊥, ∅, by simp, bot_le⟩
      directed' := by
        intro b hb c hc
        obtain ⟨s, hs, hbs⟩ := hb
        obtain ⟨t, ht, hct⟩ := hc
        refine ⟨(s ∪ t).sup id, ⟨s ∪ t, ?_, le_rfl⟩, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_union.1 ha with ha | ha
          · exact hs a ha
          · exact ht a ha
        · rw [Finset.sup_union]; exact le_sup_of_le_left hbs
        · rw [Finset.sup_union]; exact le_sup_of_le_right hct }
  have hJmem : ∀ b, b ∈ J ↔ ∃ s : Finset A, (∀ a ∈ s, ∃ S ∈ f a, x ∉ S) ∧ b ≤ s.sup id :=
    fun b => Iff.rfl
  have htop : (⊤ : A) ∉ J := by
    rw [hJmem]
    rintro ⟨s, hs, hle⟩
    choose! g hg1 hg2 using hs
    have hcov := hcomp s.card (fun i => (s.equivFin.symm i).1)
      (fun i => g (s.equivFin.symm i).1) ?_ ?_
    · have hxmem : x ∈ ⋃ i, g (s.equivFin.symm i).1 := by
        rw [hcov]; exact Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxmem
      exact hg2 _ (s.equivFin.symm i).2 hi
    · refine top_unique (le_trans hle (Finset.sup_le fun a ha => ?_))
      refine Finset.le_sup_of_le (Finset.mem_univ (s.equivFin ⟨a, ha⟩)) ?_
      simp
    · intro i
      exact hg1 _ (s.equivFin.symm i).2
  have hJprop : J.IsProper := Order.Ideal.isProper_of_notMem htop
  obtain ⟨M, hJM, hM⟩ := Order.Ideal.IsProper.exists_le_maximal hJprop
  have := hM
  have hMprime : M.IsPrime := inferInstance
  let U : Order.PFilter A := hMprime.compl_filter.toPFilter
  have hUmem : ∀ a, a ∈ U ↔ a ∉ M := fun a => Iff.rfl
  have hMtop : (⊤ : A) ∉ M := Order.Ideal.IsProper.top_notMem inferInstance
  have hUcoatom : IsCoatom U := by
    constructor
    · intro hUtop
      have hbotU : (⊥ : A) ∈ U := by
        rw [hUtop]
        show OrderDual.toDual (⊥ : A) ∈ (⊤ : Order.Ideal Aᵒᵈ)
        trivial
      exact (hUmem _).1 hbotU (Order.Ideal.bot_mem M)
    · intro V hUV
      obtain ⟨b, hbV, hbU⟩ := SetLike.exists_of_lt hUV
      have hbM : b ∈ M := by
        by_contra hb
        exact hbU ((hUmem b).2 hb)
      have hbcM : bᶜ ∉ M := by
        intro hbc
        apply hMtop
        have := Order.Ideal.sup_mem hbM hbc
        rwa [sup_compl_eq_top] at this
      have hbcV : bᶜ ∈ V := hUV.le ((hUmem _).2 hbcM)
      have hbot : (⊥ : A) ∈ V := by
        have := Order.PFilter.inf_mem hbV hbcV
        rwa [inf_compl_eq_bot] at this
      apply le_antisymm le_top
      intro c _
      exact Order.PFilter.mem_of_le bot_le hbot
  have hfr := hfree U hUcoatom
  have hxin : x ∈ (⋂ a ∈ (U : Set A), ⋂ S ∈ f a, S) := by
    simp only [Set.mem_iInter]
    intro a ha S hS
    by_contra hxS
    have haJ : a ∈ J := by
      refine (hJmem a).2 ⟨{a}, ?_, by simp⟩
      intro a' ha'
      rw [Finset.mem_singleton] at ha'
      subst ha'
      exact ⟨S, hS, hxS⟩
    exact ((hUmem a).1 ha) (hJM haJ)
  rw [hfr] at hxin
  exact hxin
