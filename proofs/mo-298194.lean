import OMAStatements.S_mo_298194

/-!
# Proof of MO 298194: A countable set of join generators suffices

Attribution:
- Mathematical question: MathOverflow 298194 (https://mathoverflow.net/questions/298194).
- Lean statement formalization: `@Genbox` (`statements/mo-298194.lean`, PR #86727).
- Complete Lean 4 proof: `@bdolan02` (Antigravity / Gemini).

If every principal filter `Set.Ici a` (`a ∈ J`) had probability `1`, then each measurable
complement `(Set.Ici a)ᶜ` would have measure `0`. Since `sSup J = ⊤`, the complement
`({⊤} : Set L)ᶜ` equals the countable union `⋃ a ∈ J, (Set.Ici a)ᶜ` and therefore has
measure `0`. Together with `μ {⊤} = 0`, subadditivity yields `1 = μ Set.univ ≤ 0`, a
contradiction.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra h
  push_neg at h
  have hnull : ∀ a ∈ J, μ (Set.Ici a)ᶜ = 0 := fun a ha => by
    have h1 : μ (Set.Ici a) = 1 := le_antisymm prob_le_one (h a ha)
    rw [prob_compl_eq_one_sub (hm a ha), h1, tsub_self]
  have hcompl : ({⊤} : Set L)ᶜ = ⋃ a ∈ J, (Set.Ici a)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ici]
    constructor
    · intro hx
      by_contra hall
      push_neg at hall
      exact hx (top_unique (hSup ▸ sSup_le hall))
    · rintro ⟨a, _, ha⟩ hx
      exact ha (hx ▸ le_top)
  have hμc : μ ({⊤} : Set L)ᶜ = 0 := by
    rw [hcompl]
    exact (measure_biUnion_null_iff (Set.to_countable J)).2 hnull
  have h1 : (1 : ENNReal) ≤ 0 := by
    calc
      (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ ({⊤} ∪ ({⊤} : Set L)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ ({⊤} : Set L) + μ ({⊤} : Set L)ᶜ := measure_union_le _ _
      _ = 0 := by rw [hTop, hμc, add_zero]
  exact not_le.2 zero_lt_one h1
