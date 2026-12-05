import OMAReductions.R_wp_frankl_conjecture_R2
import Mathlib

/-!
Frankl's Union-Closed Sets Conjecture (`OMA.R_wp_frankl_conjecture_R2.H2`):
Sarvate–Renaud doublet theorem, small families `F.card ≤ 4`, and `3`-set vs `4`-set split.

-- Credit: @Dugongue, @dogaozden

Proves `OMA.R_wp_frankl_conjecture_R2.H2` unconditionally for:
1. all union-closed families of cardinality `F.card ≤ 4` (via the maximum member `U = ⋃_{B ∈ F} B ∈ F`), and
2. all union-closed families containing a `2`-element set `{x, y} ∈ F` (Sarvate–Renaud 1989: the union map
   `A ↦ A ∪ {x, y}` injects `{A ∈ F | x ∉ A ∧ y ∉ A}` into `{A ∈ F | x ∈ A ∧ y ∈ A}`, forcing
   `F.card ≤ freq(x) + freq(y)`),
and splits remaining `5 ≤ F.card` singleton-free, doublet-free union-closed families into those containing
a `3`-element set (`H1`) and those whose nonempty members all have size `≥ 4` or infinite (`H2`).
-/

namespace OMA.R_wp_frankl_conjecture_R2_H2_R1

private lemma exists_max_union_mem {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ S : Finset (Set α), S ⊆ F → S.Nonempty → ∃ U ∈ F, ∀ B ∈ S, B ⊆ U := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _ hne
    rcases hne with ⟨B, hB⟩
    simp at hB
  · intro A T _ ih hsub _
    have hAF : A ∈ F := hsub (Finset.mem_insert_self A T)
    by_cases hT : T.Nonempty
    · have hT_sub : T ⊆ F := (Finset.subset_insert A T).trans hsub
      obtain ⟨U₀, hU₀F, hU₀_sup⟩ := ih hT_sub hT
      refine ⟨A ∪ U₀, hU A hAF U₀ hU₀F, ?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBT
      · exact Set.subset_union_left
      · exact (hU₀_sup B hBT).trans Set.subset_union_right
    · refine ⟨A, hAF, ?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBT
      · exact Set.Subset.rfl
      · exact False.elim (hT ⟨B, hBT⟩)

private lemma small_card_frankl {α : Type} (F : Finset (Set α)) (hcard : F.card ≤ 4)
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ a : α,
      F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  classical
  have hfilt : ∀ a : α,
      (@Finset.filter _ (fun A : Set α => a ∈ A) (fun _ => Classical.propDecidable _) F) =
        F.filter (fun A : Set α => a ∈ A) :=
    fun _ => by congr
  obtain ⟨A₀, hA₀F, a₀, ha₀A₀⟩ := hne
  obtain ⟨U, hUF, hU_sup⟩ :=
    exists_max_union_mem F hU F (Finset.Subset.refl F) ⟨A₀, hA₀F⟩
  by_cases hexB : ∃ B ∈ F, B ≠ U ∧ B.Nonempty
  · obtain ⟨B, hBF, hBU_ne, a, haB⟩ := hexB
    have haU : a ∈ U := hU_sup B hBF haB
    have hsub : ({B, U} : Finset (Set α)) ⊆ F.filter (fun X : Set α => a ∈ X) :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨hBF, haB⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hUF, haU⟩)⟩
    have hpair : ({B, U} : Finset (Set α)).card = 2 := Finset.card_pair hBU_ne
    have hle := Finset.card_le_card hsub
    refine ⟨a, ?_⟩
    rw [hfilt a]
    omega
  · have hsub_two : F ⊆ ({∅, U} : Finset (Set α)) := by
      intro B hBF
      by_cases hBU : B = U
      · subst hBU
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
      · have hB_empty : B = ∅ := by
          ext z
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hz
          exact hexB ⟨B, hBF, hBU, z, hz⟩
        rw [hB_empty]
        exact Finset.mem_insert_self ∅ {U}
    have hcard_le2 : F.card ≤ 2 :=
      (Finset.card_le_card hsub_two).trans Finset.card_le_two
    have ha₀U : a₀ ∈ U := hU_sup A₀ hA₀F ha₀A₀
    have hpos : 1 ≤ (F.filter (fun X : Set α => a₀ ∈ X)).card :=
      Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hUF, ha₀U⟩⟩
    refine ⟨a₀, ?_⟩
    rw [hfilt a₀]
    omega

private lemma doublet_frankl {α : Type} (F : Finset (Set α))
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hdoublet : ∃ x y : α, x ≠ y ∧ ({x, y} : Set α) ∈ F) :
    ∃ a : α,
      F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  classical
  have hfilt : ∀ a : α,
      (@Finset.filter _ (fun A : Set α => a ∈ A) (fun _ => Classical.propDecidable _) F) =
        F.filter (fun A : Set α => a ∈ A) :=
    fun _ => by congr
  obtain ⟨x, y, _, hxyF⟩ := hdoublet
  let Fx : Finset (Set α) := F.filter (fun A : Set α => x ∈ A)
  let Fn : Finset (Set α) := F.filter (fun A : Set α => x ∉ A)
  let Fy : Finset (Set α) := F.filter (fun A : Set α => y ∈ A)
  let F₁₁ : Finset (Set α) := F.filter (fun A : Set α => x ∈ A ∧ y ∈ A)
  let F₁₀ : Finset (Set α) := F.filter (fun A : Set α => x ∈ A ∧ y ∉ A)
  let F₀₁ : Finset (Set α) := F.filter (fun A : Set α => x ∉ A ∧ y ∈ A)
  let F₀₀ : Finset (Set α) := F.filter (fun A : Set α => x ∉ A ∧ y ∉ A)
  have hdisj_x : Disjoint Fx Fn := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_x : Fx ∪ Fn = F := by
    ext A
    simp only [Fx, Fn, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ A <;> tauto
  have hF_split : Fx.card + Fn.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj_x, hunion_x]
  have hdisj_1 : Disjoint F₁₁ F₁₀ := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion_1 : F₁₁ ∪ F₁₀ = Fx := by
    ext A
    simp only [F₁₁, F₁₀, Fx, Finset.mem_union, Finset.mem_filter]
    by_cases hy : y ∈ A <;> tauto
  have hFx_card : F₁₁.card + F₁₀.card = Fx.card := by
    rw [← Finset.card_union_of_disjoint hdisj_1, hunion_1]
  have hdisj_0 : Disjoint F₀₁ F₀₀ := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion_0 : F₀₁ ∪ F₀₀ = Fn := by
    ext A
    simp only [F₀₁, F₀₀, Fn, Finset.mem_union, Finset.mem_filter]
    by_cases hy : y ∈ A <;> tauto
  have hFn_card : F₀₁.card + F₀₀.card = Fn.card := by
    rw [← Finset.card_union_of_disjoint hdisj_0, hunion_0]
  have hdisj_y : Disjoint F₁₁ F₀₁ := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hunion_y : F₁₁ ∪ F₀₁ = Fy := by
    ext A
    simp only [F₁₁, F₀₁, Fy, Finset.mem_union, Finset.mem_filter]
    by_cases hx : x ∈ A <;> tauto
  have hFy_card : F₁₁.card + F₀₁.card = Fy.card := by
    rw [← Finset.card_union_of_disjoint hdisj_y, hunion_y]
  have himg_sub : F₀₀.image (fun A : Set α => A ∪ {x, y}) ⊆ F₁₁ := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨A, hA00, rfl⟩
    have hAF : A ∈ F := (Finset.mem_filter.mp hA00).1
    refine Finset.mem_filter.mpr ⟨hU A hAF ({x, y} : Set α) hxyF, ?_, ?_⟩
    · exact Set.mem_union_right A (Set.mem_insert x {y})
    · exact Set.mem_union_right A (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hinj : Set.InjOn (fun A : Set α => A ∪ {x, y}) (F₀₀ : Set (Set α)) := by
    intro A hA B hB hAB
    dsimp only at hAB
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2 with ⟨hxA, hyA⟩
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2 with ⟨hxB, hyB⟩
    ext z
    constructor
    · intro hzA
      have hz_un : z ∈ B ∪ {x, y} := by
        rw [← hAB]
        exact Set.mem_union_left {x, y} hzA
      rcases hz_un with hzB | hz_xy
      · exact hzB
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_xy
        rcases hz_xy with rfl | rfl
        · exact False.elim (hxA hzA)
        · exact False.elim (hyA hzA)
    · intro hzB
      have hz_un : z ∈ A ∪ {x, y} := by
        rw [hAB]
        exact Set.mem_union_left {x, y} hzB
      rcases hz_un with hzA | hz_xy
      · exact hzA
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_xy
        rcases hz_xy with rfl | rfl
        · exact False.elim (hxB hzB)
        · exact False.elim (hyB hzB)
  have h00_le_11 : F₀₀.card ≤ F₁₁.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  by_cases h2x : F.card ≤ 2 * Fx.card
  · refine ⟨x, ?_⟩
    rw [hfilt x]
    exact h2x
  · refine ⟨y, ?_⟩
    rw [hfilt y]
    change F.card ≤ 2 * Fy.card
    omega

/-- Frankl's conjecture for singleton-free, doublet-free union-closed families of size `5 ≤ F.card` containing a `3`-element set. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    5 ≤ F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ x : α, ({x} : Set α) ∈ F) →
    (¬ ∃ x y : α, x ≠ y ∧ ({x, y} : Set α) ∈ F) →
    (∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

/-- Frankl's conjecture for union-closed families of size `5 ≤ F.card` containing no `1`-, `2`-, or `3`-element set. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    5 ≤ F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ x : α, ({x} : Set α) ∈ F) →
    (¬ ∃ x y : α, x ≠ y ∧ ({x, y} : Set α) ∈ F) →
    (¬ ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R2.H2 := by
  intro h1 h2 α F hU hne hno1
  by_cases hcard4 : F.card ≤ 4
  · exact small_card_frankl F hcard4 hU hne
  · by_cases h2set : ∃ x y : α, x ≠ y ∧ ({x, y} : Set α) ∈ F
    · exact doublet_frankl F hU h2set
    · by_cases h3set : ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ({x, y, z} : Set α) ∈ F
      · exact h1 α F (by omega) hU hne hno1 h2set h3set
      · exact h2 α F (by omega) hU hne hno1 h2set h3set

end OMA.R_wp_frankl_conjecture_R2_H2_R1
