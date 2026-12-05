import OMAStatements.S_mo_258842

namespace OMA.R_mo_258842_R1
open Set OMA.S_mo_258842

def H1 : Prop := AllContinuumFamiliesCountablyGenerated →
  ∃ recode : (ℕ → Bool) → (ℕ → Bool), ∃ rel : ℕ → ℕ → Prop,
  ∃ level : ℕ → Set (Set (ℕ → Bool)), WellFounded rel ∧
    (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
      (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
      (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
        (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) ∧
    ∀ b : Set (ℕ → Bool), MeasurableSet b → ∃ j t, t ∈ level j ∧ recode ⁻¹' t = b

def H2 : Prop := ∀ (rel : ℕ → ℕ → Prop) (level : ℕ → Set (Set (ℕ → Bool))), WellFounded rel →
  (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
    (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
    (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
      (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) →
  ∃ test : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet test ∧
    ∀ j s, s ∈ level j → ∃ code : ℕ → Bool, s = {z | (code,z) ∈ test}

lemma padded (family : ℝ → Set ℝ) :
    ∃ collection : Set (Set ℝ), Nonempty (collection ≃ ℝ) ∧ ∀ x, family x ∈ collection := by
  classical
  let listSets : ℝ ⊕ ℝ → Set ℝ := Sum.elim family (fun x => {x})
  let selected : range listSets → ℝ ⊕ ℝ := fun s => Classical.choose s.property
  have recover (s : range listSets) : listSets (selected s) = s.val := Classical.choose_spec s.property
  have selected_inj : Function.Injective selected := by
    intro s t eq
    exact Subtype.ext ((recover s).symm.trans ((congrArg listSets eq).trans (recover t)))
  let tag : ℝ ⊕ ℝ → ℝ := Sum.elim Real.exp (fun x => -Real.exp x)
  have tag_inj : Function.Injective tag := by
    intro s t eq
    rcases s with x | x <;> rcases t with y | y
    · exact congrArg Sum.inl (Real.exp_injective eq)
    · change Real.exp x = -Real.exp y at eq
      exfalso; linarith [Real.exp_pos x,Real.exp_pos y]
    · change -Real.exp x = Real.exp y at eq
      exfalso; linarith [Real.exp_pos x,Real.exp_pos y]
    · change -Real.exp x = -Real.exp y at eq
      exact congrArg Sum.inr (Real.exp_injective (neg_inj.mp eq))
  let single : ℝ → range listSets := fun x => ⟨{x},Sum.inr x,rfl⟩
  have single_inj : Function.Injective single := by
    intro x y eq
    exact Set.singleton_injective (congrArg Subtype.val eq)
  exact ⟨range listSets, Function.Embedding.antisymm ⟨tag ∘ selected,tag_inj.comp selected_inj⟩ ⟨single,single_inj⟩,
    fun x => ⟨Sum.inl x,rfl⟩⟩

lemma section_codes (source : AllContinuumFamiliesCountablyGenerated) (family : ℝ → Set ℝ) :
    ∃ input : ℝ → (ℕ → Bool), ∃ codes : ℝ → Set (ℕ → Bool),
      (∀ x, MeasurableSet (codes x)) ∧ ∀ x, input ⁻¹' codes x = family x := by
  classical
  obtain ⟨collection,card,inside⟩ := padded family
  obtain ⟨base,countable,measured⟩ := source collection card
  let seq := Set.enumerateCountable countable (∅ : Set ℝ)
  let input : ℝ → (ℕ → Bool) := fun x n => decide (x ∈ seq n)
  have inclusion : MeasurableSpace.generateFrom base ≤ MeasurableSpace.comap input inferInstance := by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    obtain ⟨n,hn⟩ : s ∈ range seq := Set.subset_range_enumerate countable _ hs
    refine ⟨{z : ℕ → Bool | z n = true}, ?_, ?_⟩
    · have coordinate := (measurable_pi_apply (X := fun _ : ℕ => Bool) n) (MeasurableSet.singleton true)
      simpa only [Set.preimage, Set.mem_singleton_iff] using coordinate
    · ext x; simp [input,hn]
  have coded (x : ℝ) : ∃ b : Set (ℕ → Bool), MeasurableSet b ∧ input ⁻¹' b = family x :=
    inclusion _ (measured _ (inside x))
  choose codes valid equal using coded
  exact ⟨input,codes,valid,equal⟩

lemma wire (left right : ℝ → (ℕ → Bool)) :
    @Measurable (ℝ × ℝ) ((ℕ → Bool) × (ℕ → Bool)) (MeasurableSpace.generateFrom rectangles)
      inferInstance (fun z => (left z.1,right z.2)) := by
  let : MeasurableSpace (ℝ × ℝ) := MeasurableSpace.generateFrom rectangles
  have first : Measurable (fun z : ℝ × ℝ => left z.1) := measurable_pi_iff.mpr (fun n => by
    intro b _
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{x | left x n ∈ b}, Set.univ, by ext z; simp⟩)
  have second : Measurable (fun z : ℝ × ℝ => right z.2) := measurable_pi_iff.mpr (fun n => by
    intro b _
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨Set.univ, {y | right y n ∈ b}, by ext z; simp⟩)
  exact first.prodMk second

theorem main : H1 → H2 → type_of% @OMA.S_mo_258842.main := by
  intro bounded uniform source plane
  classical
  let family : ℝ → Set ℝ := fun x => {y | (x,y) ∈ plane}
  obtain ⟨input,codes,measured,sections⟩ := section_codes source family
  obtain ⟨recode,rel,level,wf,step,represent⟩ := bounded source
  obtain ⟨test,valid,universal⟩ := uniform rel level wf step
  have lift (x : ℝ) : ∃ t, (∃ j, t ∈ level j) ∧ recode ⁻¹' t = codes x := by
    obtain ⟨j,t,inside,eq⟩ := represent _ (measured x)
    exact ⟨t,⟨j,inside⟩,eq⟩
  choose target indexed recoded using lift
  have evaluated (x : ℝ) : ∃ param : ℕ → Bool, target x = {z | (param,z) ∈ test} := by
    obtain ⟨j,inside⟩ := indexed x
    exact universal j _ inside
  choose param lookup using evaluated
  have eq : (fun z : ℝ × ℝ => (param z.1,recode (input z.2))) ⁻¹' test = plane := by
    ext ⟨x,y⟩
    change (param x,recode (input y)) ∈ test ↔ y ∈ family x
    rw [← sections x, ← recoded x, lookup x]
    rfl
  rw [← eq]
  exact (wire param (recode ∘ input)) valid

end OMA.R_mo_258842_R1
