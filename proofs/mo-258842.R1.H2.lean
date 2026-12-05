import OMAReductions.R_mo_258842_R1

/-! A jointly measurable evaluation of codes for a well-founded family of Borel sets. -/
-- Credit: @DTitovAI

open Set

private abbrev Code := ℕ → Bool
private abbrev Input := Code × Code

-- The even coordinates encode a unique label. The odd coordinates contain countably many codes.
private def hasLabel (c : Code) (label : ℕ) : Prop :=
  ∀ i, c (2 * i) = decide (i = label)

private def subcode (c : Code) (n : ℕ) : Code :=
  fun k => c (2 * Nat.pair n k + 1)

private def node (label : ℕ) (children : ℕ → Code) : Code :=
  fun i => if i % 2 = 0 then decide (i / 2 = label) else
    children (Nat.unpair (i / 2)).1 (Nat.unpair (i / 2)).2

private theorem node_label (label tag : ℕ) (children : ℕ → Code) :
    hasLabel (node label children) tag ↔ label = tag := by
  have heven (i : ℕ) : node label children (2 * i) = decide (i = label) := by
    simp [node]
  constructor
  · intro ht
    have h := ht tag
    rw [heven] at h
    simpa [eq_comm] using h
  · rintro rfl
    exact heven

private theorem node_subcode (label n : ℕ) (children : ℕ → Code) :
    subcode (node label children) n = children n := by
  funext k
  unfold subcode node
  have ho : (2 * Nat.pair n k + 1) % 2 ≠ 0 := by omega
  have hd : (2 * Nat.pair n k + 1) / 2 = Nat.pair n k := by omega
  rw [if_neg ho, hd, Nat.unpair_pair]

private theorem measurable_label {X : Type*} [MeasurableSpace X] {f : X → Code}
    (hf : Measurable f) (label : ℕ) : MeasurableSet {x | hasLabel (f x) label} := by
  have he : {x | hasLabel (f x) label} =
      ⋂ i : ℕ, (fun x => f x (2 * i)) ⁻¹' {decide (i = label)} := by
    ext x
    simp [hasLabel]
  rw [he]
  exact MeasurableSet.iInter (fun i =>
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) (2 * i)).comp hf)
      (MeasurableSet.singleton (decide (i = label))))

private theorem measurable_subcode {X : Type*} [MeasurableSpace X] {f : X → Code}
    (hf : Measurable f) (n : ℕ) : Measurable (fun x => subcode (f x) n) :=
  measurable_pi_iff.mpr (fun k =>
    (measurable_pi_apply (X := fun _ : ℕ => Bool) (2 * Nat.pair n k + 1)).comp hf)

private def descend (n : ℕ) (z : Input) : Input := (subcode z.1 n, z.2)

private theorem measurable_descend (n : ℕ) : Measurable (descend n) :=
  (measurable_subcode measurable_fst n).prodMk measurable_snd

-- Label 0 is empty, 1 is a union, positive even labels are cylinders, and odd labels
-- above 1 are complements. A union subcode carries the index of its own input level.
private def branchTest (rel : ℕ → ℕ → Prop) (j : ℕ)
    (prior : ∀ i, rel i j → Set Input) : Set Input :=
  (⋃ i : ℕ, {z | hasLabel z.1 (2 + 2 * i)} ∩ {z | z.2 i = true}) ∪
    ((⋃ i : {i // rel i j}, {z | hasLabel z.1 (3 + 2 * (i : ℕ))} ∩
        descend 0 ⁻¹' (prior i i.2)ᶜ) ∪
      ({z | hasLabel z.1 1} ∩ ⋃ n : ℕ, ⋃ i : {i // rel i j},
        {z | hasLabel (subcode z.1 n) (i : ℕ)} ∩
          (descend 0 ∘ descend n) ⁻¹' prior i i.2))

private theorem branchTest_at_node (rel : ℕ → ℕ → Prop) (j : ℕ)
    (prior : ∀ i, rel i j → Set Input) (label : ℕ) (children : ℕ → Code) (z : Code) :
    (node label children, z) ∈ branchTest rel j prior ↔
      (∃ i : ℕ, label = 2 + 2 * i ∧ z i = true) ∨
      (∃ i : {i // rel i j}, label = 3 + 2 * (i : ℕ) ∧ (children 0, z) ∉ prior i i.2) ∨
      (label = 1 ∧ ∃ n : ℕ, ∃ i : {i // rel i j},
        hasLabel (children n) (i : ℕ) ∧ (subcode (children n) 0, z) ∈ prior i i.2) := by
  simp only [branchTest, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, node_label,
    mem_preimage, Function.comp_apply, descend, node_subcode, mem_compl_iff]

private noncomputable def levelTest {rel : ℕ → ℕ → Prop} (wf : WellFounded rel) :
    ℕ → Set Input := wf.fix (branchTest rel)

private theorem levelTest_step {rel : ℕ → ℕ → Prop} (wf : WellFounded rel) (j : ℕ) :
    levelTest wf j = branchTest rel j (fun i _ => levelTest wf i) := by
  unfold levelTest
  exact WellFounded.fix_eq wf (branchTest rel) j

private theorem measurable_levelTest {rel : ℕ → ℕ → Prop} (wf : WellFounded rel) (j : ℕ) :
    MeasurableSet (levelTest wf j) := by
  induction j using wf.induction with
  | h j ih =>
    rw [levelTest_step]
    unfold branchTest
    refine (MeasurableSet.iUnion ?_).union ((MeasurableSet.iUnion ?_).union
      ((measurable_label measurable_fst 1).inter (MeasurableSet.iUnion ?_)))
    · intro i
      exact (measurable_label measurable_fst (2 + 2 * i)).inter
        (((measurable_pi_apply (X := fun _ : ℕ => Bool) i).comp measurable_snd)
          (MeasurableSet.singleton true))
    · intro i
      exact (measurable_label measurable_fst (3 + 2 * (i : ℕ))).inter
        (measurable_descend 0 (ih i i.2).compl)
    · intro n
      apply MeasurableSet.iUnion
      intro i
      exact (measurable_label (measurable_subcode measurable_fst n) (i : ℕ)).inter
        (((measurable_descend 0).comp (measurable_descend n)) (ih i i.2))

theorem OMA.solution : OMA.R_mo_258842_R1.H2 := by
  intro rel level wf step
  classical
  have represent (j : ℕ) : ∀ s ∈ level j, ∃ code : Code,
      s = {z | (code, z) ∈ levelTest wf j} := by
    induction j using wf.induction with
    | h j ih =>
      intro s hs
      rcases step j s hs with rfl | ⟨i, rfl⟩ | ⟨i, t, hi, ht, rfl⟩ |
        ⟨idx, parts, hparts, rfl⟩
      · refine ⟨node 0 (fun _ _ => false), ?_⟩
        ext z
        change False ↔ (node 0 (fun _ _ => false), z) ∈ levelTest wf j
        rw [levelTest_step, branchTest_at_node]
        constructor
        · exact False.elim
        · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨hi, _⟩) <;> omega
      · refine ⟨node (2 + 2 * i) (fun _ _ => false), ?_⟩
        ext z
        change z i = true ↔ (node (2 + 2 * i) (fun _ _ => false), z) ∈ levelTest wf j
        rw [levelTest_step, branchTest_at_node]
        constructor
        · intro hi
          exact Or.inl ⟨i, rfl, hi⟩
        · rintro (⟨i', hi', hz⟩ | ⟨i', hi', _⟩ | ⟨hi', _⟩)
          · have he : i' = i := by omega
            rwa [he] at hz
          · omega
          · omega
      · obtain ⟨c, hc⟩ := ih i hi t ht
        refine ⟨node (3 + 2 * i) (fun _ => c), ?_⟩
        ext z
        have he : z ∈ t ↔ (c, z) ∈ levelTest wf i := by simp only [hc, mem_ofPred_eq]
        change z ∉ t ↔ (node (3 + 2 * i) (fun _ => c), z) ∈ levelTest wf j
        rw [levelTest_step, branchTest_at_node]
        constructor
        · intro hz
          exact Or.inr (Or.inl ⟨⟨i, hi⟩, rfl, fun h => hz (he.mpr h)⟩)
        · rintro (⟨i', hi', _⟩ | ⟨i', hi', hz⟩ | ⟨hi', _⟩)
          · omega
          · have hi_eq : (i' : ℕ) = i := by omega
            rw [hi_eq] at hz
            exact fun ht => hz (he.mp ht)
          · omega
      · choose codes hcodes using (fun n => ih (idx n) (hparts n).1 (parts n) (hparts n).2)
        let children : ℕ → Code := fun n => node (idx n) (fun _ => codes n)
        refine ⟨node 1 children, ?_⟩
        ext z
        simp only [mem_iUnion, mem_ofPred_eq, levelTest_step wf j, branchTest_at_node]
        constructor
        · rintro ⟨n, hn⟩
          refine Or.inr (Or.inr ⟨True.intro, n, ⟨idx n, (hparts n).1⟩, ?_, ?_⟩)
          · simp [children, node_label]
          · simpa only [children, node_subcode] using
              (show (codes n, z) ∈ levelTest wf (idx n) from by simpa only [hcodes n, mem_ofPred_eq] using hn)
        · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨_, n, i, htag, hz⟩)
          · omega
          · omega
          · have he : idx n = (i : ℕ) := by simpa only [children, node_label] using htag
            refine ⟨n, ?_⟩
            rw [hcodes n]
            simpa only [children, node_subcode, ← he, mem_ofPred_eq] using hz
  let test : Set Input := ⋃ j : ℕ, {z | hasLabel z.1 j} ∩ descend 0 ⁻¹' levelTest wf j
  refine ⟨test, MeasurableSet.iUnion (fun j => (measurable_label measurable_fst j).inter
    (measurable_descend 0 (measurable_levelTest wf j))), ?_⟩
  intro j s hs
  obtain ⟨c, hc⟩ := represent j s hs
  refine ⟨node j (fun _ => c), ?_⟩
  ext z
  simp [hc, test, descend, node_subcode, node_label]
