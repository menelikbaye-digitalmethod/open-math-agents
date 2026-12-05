import OMAStatements.S_opg_faithful_cycle_covers
import Mathlib

namespace OMA.R_opg_faithful_cycle_covers_R1

open OMA.S_opg_faithful_cycle_covers

private lemma isEven_sdiff {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V)
    {C C' : Finset E} (hC : IsEven ends C) (hC' : IsEven ends C') (hsub : C' ⊆ C) :
    IsEven ends (C \ C') := by
  intro v
  have hdisj : Disjoint (C'.filter fun e => v ∈ ends e) ((C \ C').filter fun e => v ∈ ends e) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro e he hnot
    exact (Finset.mem_sdiff.mp hnot).2 he
  have hunion : C'.filter (fun e => v ∈ ends e) ∪ (C \ C').filter (fun e => v ∈ ends e) =
      C.filter (fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨he, hv⟩ | ⟨⟨he, _⟩, hv⟩)
      · exact ⟨hsub he, hv⟩
      · exact ⟨he, hv⟩
    · rintro ⟨he, hv⟩
      by_cases he' : e ∈ C'
      · exact Or.inl ⟨he', hv⟩
      · exact Or.inr ⟨⟨he, he'⟩, hv⟩
  have hcard : (C'.filter fun e => v ∈ ends e).card +
      ((C \ C').filter fun e => v ∈ ends e).card = (C.filter fun e => v ∈ ends e).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  obtain ⟨a, ha⟩ := hC v
  obtain ⟨b, hb⟩ := hC' v
  refine ⟨a - b, ?_⟩
  omega

/-- Every even edge set `C : Finset E` decomposes into a multiset of edge-disjoint cycles. -/
lemma even_set_cycle_decomposition {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) :
    ∀ (n : ℕ) (C : Finset E), C.card ≤ n → IsEven ends C →
      ∃ L : Multiset (Finset E), (∀ B ∈ L, IsCycle ends B) ∧
        ∀ e : E, (L.filter fun B => e ∈ B).card = if e ∈ C then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro C hcard _
    have hemp : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    refine ⟨0, fun B hB => (Multiset.notMem_zero B hB).elim, fun _ => by simp⟩
  | succ n ih =>
    intro C hcard hC
    by_cases hemp : C = ∅
    · subst hemp
      refine ⟨0, fun B hB => (Multiset.notMem_zero B hB).elim, fun _ => by simp⟩
    · have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      by_cases hcyc : IsCycle ends C
      · refine ⟨{C}, fun B hB => ?_, fun e => ?_⟩
        · rw [Multiset.mem_singleton.mp hB]
          exact hcyc
        · by_cases he : e ∈ C
          · simp [he, Multiset.filter_singleton]
          · simp [he, Multiset.filter_singleton]
      · simp only [IsCycle, hne, hC, true_and, not_forall] at hcyc
        obtain ⟨C', hsub, hC'ne, hC'even, hC'neq⟩ := hcyc
        have hssub : C' ⊂ C := ssubset_iff_subset_ne.mpr ⟨hsub, hC'neq⟩
        have hlt1 : C'.card < C.card := Finset.card_lt_card hssub
        have hle1 : C'.card ≤ n := by omega
        have hC'pos : 0 < C'.card := Finset.card_pos.mpr hC'ne
        have hdiff_card : (C \ C').card = C.card - C'.card := by
          rw [Finset.card_sdiff_of_subset hsub]
        have hle2 : (C \ C').card ≤ n := by omega
        have hdiff_even : IsEven ends (C \ C') := isEven_sdiff ends hC hC'even hsub
        obtain ⟨L₁, hL₁_cyc, hL₁_cnt⟩ := ih C' hle1 hC'even
        obtain ⟨L₂, hL₂_cyc, hL₂_cnt⟩ := ih (C \ C') hle2 hdiff_even
        refine ⟨L₁ + L₂, fun B hB => ?_, fun e => ?_⟩
        · rcases Multiset.mem_add.mp hB with h1 | h2
          · exact hL₁_cyc B h1
          · exact hL₂_cyc B h2
        · rw [Multiset.filter_add, Multiset.card_add, hL₁_cnt e, hL₂_cnt e]
          by_cases he : e ∈ C
          · by_cases he' : e ∈ C'
            · have he_diff : e ∉ C \ C' := fun h => (Finset.mem_sdiff.mp h).2 he'
              simp [he, he', he_diff]
            · have he_diff : e ∈ C \ C' := Finset.mem_sdiff.mpr ⟨he, he'⟩
              simp [he, he', he_diff]
          · have he' : e ∉ C' := fun h => he (hsub h)
            have he_diff : e ∉ C \ C' := fun h => he (Finset.mem_sdiff.mp h).1
            simp [he, he', he_diff]

/-- Any `{0, 2}`-weighting supported on an even edge set `C` admits a faithful cycle cover. -/
lemma zero_two_even_faithful_cover {V E : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (C : Finset E)
    (hC : IsEven ends C) (hp : ∀ e, p e = if e ∈ C then 2 else 0) :
    ∃ L : Multiset (Finset E), (∀ B ∈ L, IsCycle ends B) ∧
      ∀ e, ((L.filter fun B => e ∈ B).card : ℤ) = p e := by
  obtain ⟨L₀, hL₀_cyc, hL₀_cnt⟩ := even_set_cycle_decomposition ends C.card C le_rfl hC
  refine ⟨L₀ + L₀, fun B hB => ?_, fun e => ?_⟩
  · rcases Multiset.mem_add.mp hB with h | h <;> exact hL₀_cyc B h
  · rw [Multiset.filter_add, Multiset.card_add, hL₀_cnt e, hp e]
    by_cases he : e ∈ C <;> simp [he]

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    ¬ IsEven ends (Finset.univ.filter fun e => p e = 2) → (∀ e, p e = 2) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    (∃ e, p e ≠ 2) → (¬ (∀ e, p e = if e ∈ Finset.univ.filter (fun f => p f = 2) then 2 else 0) ∨
      ¬ IsEven ends (Finset.univ.filter fun e => p e = 2)) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

theorem main : H1 → H2 → type_of% @OMA.S_opg_faithful_cycle_covers.main := by
  intro h1 h2 V E _ _ _ _ ends hndiag p hadm heven
  let C : Finset E := Finset.univ.filter fun e => p e = 2
  by_cases hC_even : IsEven ends C
  · by_cases h02 : ∀ e, p e = if e ∈ C then 2 else 0
    · exact zero_two_even_faithful_cover ends p C hC_even h02
    · by_cases hall2 : ∀ e, p e = 2
      · exfalso
        apply h02
        intro e
        have heC : e ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hall2 e⟩
        simp [heC, hall2 e]
      · push Not at hall2
        exact h2 V E ends hndiag p hadm heven hall2 (Or.inl h02)
  · by_cases hall2 : ∀ e, p e = 2
    · exact h1 V E ends hndiag p hadm heven hC_even hall2
    · push Not at hall2
      exact h2 V E ends hndiag p hadm heven hall2 (Or.inr hC_even)

end OMA.R_opg_faithful_cycle_covers_R1
