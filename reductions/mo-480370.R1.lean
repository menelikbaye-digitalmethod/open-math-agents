import OMAStatements.S_mo_480370

/-!
# Minimal differences and Frankl's conjecture

For each inclusion-minimal nonempty difference of two members, use one coordinate.
A member is represented by the coordinates of the differences it contains.
This preserves unions and distinguishes members. Each coordinate occurs as a
singleton difference in the image, and its frequency is the containment count
of the corresponding difference in the original family.

The minimal-difference observation is due to @alecsadl3r-eng in the desk notes for
Fabius Wiesner's question (https://mathoverflow.net/questions/480370).
The singleton-difference condition also occurs in Marigo and Schipani,
*Remarks on Frankl's conjecture*, in their definition of a reduced family.
The construction here allows families without an empty member.
See https://www.math.uzh.ch/en/fileadmin/user/dschip/publikation/FranklConjRevised2.pdf.

Lean proof by @UlteriorAI.
-/

namespace OMA.R_mo_480370_R1

universe u

/-- A union-closed family has a representation on a finite ground set in which
each coordinate is a singleton difference and has the exact frequency of an
original nonempty difference. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ (n : ℕ) (G : Finset (Finset (Fin n))), G.card = F.card ∧
      (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) ∧
      ∀ i : Fin n,
        (∃ U ∈ G, ∃ V ∈ G, U \ V = {i}) ∧
        ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
          (G.filter (fun U => i ∈ U)).card = (F.filter (fun C => A \ B ⊆ C)).card

/-- Frankl's ordinary point-frequency bound for families containing the empty
set in which each singleton is a difference. This is the open step. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Finset (Finset (Fin n))), 1 < G.card → ∅ ∈ G →
    (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
    (∀ i : Fin n, ∃ U ∈ G, ∃ V ∈ G, U \ V = {i}) →
    ∃ i : Fin n, G.card ≤ 2 * (G.filter (fun U => i ∈ U)).card

/-- Removing a member from a difference again gives a difference. Minimality
therefore forces a member that meets the difference to contain all of it. -/
theorem minimal_difference_dichotomy {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hunion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {D : Finset α}
    (hD : Minimal (fun E : Finset α => E.Nonempty ∧ ∃ A ∈ F, ∃ B ∈ F, A \ B = E) D)
    {C : Finset α} (hC : C ∈ F) : D ⊆ C ∨ Disjoint D C := by
  by_cases hsub : D ⊆ C
  · exact Or.inl hsub
  right
  obtain ⟨A, hA, B, hB, hAB⟩ := hD.prop.2
  have hsmall : (D \ C).Nonempty ∧ ∃ X ∈ F, ∃ Y ∈ F, X \ Y = D \ C := by
    refine ⟨Finset.sdiff_nonempty.mpr hsub, A, hA, B ∪ C, hunion B hB C hC, ?_⟩
    ext x
    simp [← hAB, and_assoc, not_or]
  exact Finset.sdiff_eq_self_iff_disjoint.mp
    (Finset.Subset.antisymm Finset.sdiff_subset (hD.2 hsmall Finset.sdiff_subset))

theorem minimal_difference_representation : H1 := by
  intro m F hunion
  classical
  let isDiff (D : Finset (Fin m)) := D.Nonempty ∧ ∃ A ∈ F, ∃ B ∈ F, A \ B = D
  let blocks := ((F.product F).image (fun p => p.1 \ p.2)).filter (Minimal isDiff)
  have mem_blocks {D : Finset (Fin m)} : D ∈ blocks ↔ Minimal isDiff D := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨A, hA, B, hB, hAB⟩ := h.prop.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, hAB⟩, h⟩
  let block (i : Fin blocks.card) : Finset (Fin m) := (blocks.equivFin.symm i).val
  have hmin (i : Fin blocks.card) : Minimal isDiff (block i) :=
    mem_blocks.mp (blocks.equivFin.symm i).property
  have hinj : Function.Injective block := Subtype.val_injective.comp blocks.equivFin.symm.injective
  have index_of {D : Finset (Fin m)} (hD : Minimal isDiff D) : ∃ i, block i = D :=
    ⟨blocks.equivFin ⟨D, mem_blocks.mpr hD⟩, by simp [block]⟩
  let trace (C : Finset (Fin m)) := Finset.univ.filter (fun i : Fin blocks.card => block i ⊆ C)
  have mem_trace {i C} : i ∈ trace C ↔ block i ⊆ C := by simp [trace]
  have trace_union {A B} (hA : A ∈ F) : trace (A ∪ B) = trace A ∪ trace B := by
    ext i
    rw [Finset.mem_union, mem_trace, mem_trace, mem_trace]
    constructor
    · intro h
      rcases minimal_difference_dichotomy hunion (hmin i) hA with hsub | hdis
      · exact Or.inl hsub
      · exact Or.inr fun x hx =>
          (Finset.mem_union.mp (h hx)).resolve_left (Finset.disjoint_left.mp hdis hx)
    · rintro (h | h)
      · exact h.trans Finset.subset_union_left
      · exact h.trans Finset.subset_union_right
  have mem_trace_sdiff {i A B} (hB : B ∈ F) :
      i ∈ trace A \ trace B ↔ block i ⊆ A \ B := by
    rw [Finset.mem_sdiff, mem_trace, mem_trace]
    constructor
    · rintro ⟨ha, hb⟩
      have hd := (minimal_difference_dichotomy hunion (hmin i) hB).resolve_left hb
      exact fun x hx => Finset.mem_sdiff.mpr ⟨ha hx, Finset.disjoint_left.mp hd hx⟩
    · intro h
      obtain ⟨x, hx⟩ := (hmin i).prop.1
      exact ⟨h.trans Finset.sdiff_subset, fun hb => (Finset.mem_sdiff.mp (h hx)).2 (hb hx)⟩
  have reflects {A B} (hA : A ∈ F) (hB : B ∈ F) (h : trace A ⊆ trace B) : A ⊆ B := by
    by_contra hAB
    have hd : isDiff (A \ B) := ⟨Finset.sdiff_nonempty.mpr hAB, A, hA, B, hB, rfl⟩
    obtain ⟨D, hsub, hD⟩ := exists_minimal_le_of_wellFoundedLT isDiff (A \ B) hd
    obtain ⟨i, rfl⟩ := index_of hD
    have hi := Finset.mem_sdiff.mp ((mem_trace_sdiff hB).mpr hsub)
    exact hi.2 (h hi.1)
  have inj : Set.InjOn trace (F : Set (Finset (Fin m))) := by
    intro A hA B hB he
    exact Finset.Subset.antisymm (reflects hA hB he.le) (reflects hB hA he.ge)
  refine ⟨blocks.card, F.image trace, Finset.card_image_of_injOn inj, ?_, ?_⟩
  · intro U hU V hV
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
    rw [← trace_union hA]
    exact Finset.mem_image_of_mem _ (hunion _ hA _ hB)
  · intro i
    obtain ⟨A, hA, B, hB, hAB⟩ := (hmin i).prop.2
    have hsingle : trace A \ trace B = {i} := by
      ext j
      rw [mem_trace_sdiff hB, hAB, Finset.mem_singleton]
      constructor
      · intro hji
        exact hinj (Finset.Subset.antisymm hji ((hmin i).2 (hmin j).prop hji))
      · rintro rfl
        exact Finset.Subset.rfl
    refine ⟨⟨trace A, Finset.mem_image_of_mem _ hA, trace B, Finset.mem_image_of_mem _ hB,
      hsingle⟩, A, hA, B, hB, hAB ▸ (hmin i).prop.1, ?_⟩
    rw [Finset.filter_image, Finset.card_image_of_injOn (inj.mono (by
      intro C hC
      exact (Finset.mem_filter.mp hC).1)), hAB]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => mem_trace)

/-- Relabel the finite union of the members by an initial segment. Both the
family size and every difference-containment count survive the relabeling. -/
private theorem lift_from_fin (P : ℕ → ℕ → Prop)
    (hfin : ∀ (m : ℕ) (G : Finset (Finset (Fin m))), 1 < G.card →
      (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
      ∃ U ∈ G, ∃ V ∈ G, (U \ V).Nonempty ∧
        P G.card (G.filter (fun W => U \ V ⊆ W)).card)
    (α : Type u) [DecidableEq α] (F : Finset (Finset α)) (hcard : 1 < F.card)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      P F.card (F.filter (fun C => A \ B ⊆ C)).card := by
  classical
  let T := F.sup id
  let e : Fin T.card ↪ α := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have full : Finset.univ.map e = T := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).property
    · intro hx
      exact ⟨T.equivFin ⟨x, hx⟩, by simp [e]⟩
  let G := Finset.univ.filter (fun U : Finset (Fin T.card) => U.map e ∈ F)
  have mem_G {U} : U ∈ G ↔ U.map e ∈ F := by simp [G]
  have family : G.image (Finset.map e) = F := by
    ext C
    constructor
    · intro h
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp h
      exact mem_G.mp hU
    · intro hC
      have hs : C ⊆ Finset.univ.map e := by
        rw [full]
        exact Finset.le_sup (f := id) hC
      obtain ⟨U, _, rfl⟩ := Finset.subset_map_iff.mp hs
      exact Finset.mem_image_of_mem _ (mem_G.mpr hC)
  have hsize : G.card = F.card := by
    rw [← family, Finset.card_image_of_injOn (Finset.map_injective e).injOn]
  have hclosed : ∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G := by
    intro U hU V hV
    apply mem_G.mpr
    rw [Finset.map_union]
    exact hunion _ (mem_G.mp hU) _ (mem_G.mp hV)
  obtain ⟨A, hA, B, hB, hne, hbound⟩ :=
    hfin T.card G (hsize.symm ▸ hcard) hclosed
  refine ⟨A.map e, mem_G.mp hA, B.map e, mem_G.mp hB, ?_, ?_⟩
  · rw [← Finset.map_sdiff]
    exact Finset.map_nonempty.mpr hne
  · rw [← Finset.map_sdiff, ← family, Finset.filter_image,
        Finset.card_image_of_injOn (Finset.map_injective e).injOn,
        Finset.card_image_of_injOn (Finset.map_injective e).injOn]
    simpa only [Finset.map_subset_map] using hbound

/-- Any point-frequency guarantee on the represented families transfers with
the exact same denominator and count. -/
theorem transfer_frequency (repr : H1) (P : ℕ → ℕ → Prop)
    (points : ∀ (n : ℕ) (G : Finset (Finset (Fin n))), 1 < G.card →
      (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
      (∀ i : Fin n, ∃ U ∈ G, ∃ V ∈ G, U \ V = {i}) →
      ∃ i : Fin n, P G.card (G.filter (fun U => i ∈ U)).card)
    (α : Type u) [DecidableEq α] (F : Finset (Finset α)) (hcard : 1 < F.card)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      P F.card (F.filter (fun C => A \ B ⊆ C)).card := by
  apply lift_from_fin P _ α F hcard hunion
  intro m S hS hclosed
  obtain ⟨n, G, hsize, hunionG, hwit⟩ := repr m S hclosed
  obtain ⟨i, hi⟩ := points n G (hsize.symm ▸ hS) hunionG (fun i => (hwit i).1)
  obtain ⟨A, hA, B, hB, hne, hcount⟩ := (hwit i).2
  exact ⟨A, hA, B, hB, hne, by rwa [hsize, hcount] at hi⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_480370.main := by
  intro repr freq
  apply transfer_frequency repr (fun size count => size ≤ 2 * count)
  intro n G hcard hclosed single
  let G₀ := insert (∅ : Finset (Fin n)) G
  have incl : G ⊆ G₀ := Finset.subset_insert _ _
  have hle := Finset.card_le_card incl
  have closed₀ : ∀ U ∈ G₀, ∀ V ∈ G₀, U ∪ V ∈ G₀ := by
    intro U hU V hV
    rcases Finset.mem_insert.mp hU with rfl | hU
    · simpa using hV
    rcases Finset.mem_insert.mp hV with rfl | hV
    · simpa using incl hU
    exact incl (hclosed _ hU _ hV)
  have single₀ (i : Fin n) : ∃ U ∈ G₀, ∃ V ∈ G₀, U \ V = {i} := by
    obtain ⟨U, hU, V, hV, h⟩ := single i
    exact ⟨U, incl hU, V, incl hV, h⟩
  obtain ⟨i, hi⟩ := freq n G₀ (by omega) (Finset.mem_insert_self _ _) closed₀ single₀
  have unchanged : G₀.filter (fun U => i ∈ U) = G.filter (fun U => i ∈ U) := by
    ext U
    by_cases h : U = ∅ <;> simp [G₀, h]
  rw [unchanged] at hi
  exact ⟨i, hle.trans hi⟩

/-- Ordinary Frankl on finite ground sets implies the full difference assertion
in every universe, using the usual nonempty-support hypothesis for Frankl. -/
theorem difference_of_frankl
    (frankl : ∀ (n : ℕ) (G : Finset (Finset (Fin n))),
      (∃ U ∈ G, U.Nonempty) → (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
      ∃ i : Fin n, G.card ≤ 2 * (G.filter (fun U => i ∈ U)).card) :
    type_of% @OMA.S_mo_480370.main.{u} := by
  apply main minimal_difference_representation
  intro n G hcard _ hclosed _
  apply frankl n G _ hclosed
  by_contra h
  have empty_of_mem {U} (hU : U ∈ G) : U = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun hne => h ⟨U, hU, hne⟩)
  obtain ⟨U, hU, V, hV, hne⟩ := Finset.one_lt_card.mp hcard
  exact hne ((empty_of_mem hU).trans (empty_of_mem hV).symm)

/-- Over ordinary finite sets the two conjectures are equivalent, including
the one-member case in the usual statement of Frankl. -/
theorem difference_iff_frankl :
    (type_of% @OMA.S_mo_480370.main.{0}) ↔
      (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
        (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
        ∃ x : α, F.card ≤ 2 * (F.filter (fun C => x ∈ C)).card) := by
  constructor
  · intro difference α _ F hex hunion
    by_cases hc : 1 < F.card
    · obtain ⟨A, _, B, _, ⟨x, hx⟩, hbound⟩ := difference α F hc hunion
      have hsub : F.filter (fun C => A \ B ⊆ C) ⊆ F.filter (fun C => x ∈ C) := by
        intro C hC
        obtain ⟨hCF, hD⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hCF, hD hx⟩
      exact ⟨x, hbound.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))⟩
    · obtain ⟨A, hA, x, hx⟩ := hex
      have hpos : 0 < (F.filter (fun C => x ∈ C)).card :=
        Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hx⟩⟩
      exact ⟨x, by omega⟩
  · intro frankl
    exact difference_of_frankl (fun n => frankl (Fin n))

end OMA.R_mo_480370_R1
