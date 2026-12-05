import OMAStatements.S_mo_258842
namespace OMA.R_mo_258842_R2
open Set Function Cardinal Ordinal OMA.S_mo_258842
open scoped Cardinal
private abbrev M := MeasurableSpace.generateFrom rectangles
private theorem rectangle (A B:Set ℝ) : @MeasurableSet _ M (A×ˢB) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A,B,rfl⟩
private theorem axis (f:ℝ→ℝ) : @Measurable _ _ M _ (fun q:ℝ×ℝ=>f q.1) := by
  intro S _
  convert rectangle (f ⁻¹' S) univ using 1
  ext p
  simp
private theorem axis' (f:ℝ→ℝ) : @Measurable _ _ M _ (fun q:ℝ×ℝ=>f q.2) := by
  intro S _
  convert rectangle univ (f ⁻¹' S) using 1
  ext p
  simp

/-- Countable vertical sections suffice. A row is enumerated with arbitrary
choices of functions, since every subset of the first factor is a generator. -/
theorem countable_rows {S:Set (ℝ×ℝ)} (rows:∀x:ℝ,({y|(x,y)∈S}:Set ℝ).Countable) :
    @MeasurableSet _ M S := by
  classical
  let : MeasurableSpace (ℝ×ℝ) := M
  let f (x:ℝ) := Set.enumerateCountable (rows x) 0
  let accept (i:ℕ) : Set ℝ := {x | (x,f x i)∈S}
  have eq : S=⋃ i:ℕ,((accept i)×ˢ(univ:Set ℝ)) ∩ {q | f q.1 i=q.2} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨i,hi⟩ := Set.subset_range_enumerate (rows x) (0:ℝ) h
      exact mem_iUnion.mpr ⟨i,⟨⟨hi ▸ h,mem_univ _⟩,hi⟩⟩
    · intro h
      obtain ⟨i,⟨hi,_⟩,e⟩ := mem_iUnion.mp h
      change f x i = y at e
      change (x,f x i)∈S at hi
      simpa only [e] using hi
  rw [eq]
  exact MeasurableSet.iUnion fun i=>(rectangle _ _).inter (measurableSet_eq_fun (axis (fun x=>f x i)) (axis' id))
private theorem swap : @Measurable _ _ M M Prod.swap := by
  let : MeasurableSpace (ℝ×ℝ) := M
  apply measurable_generateFrom
  rintro _ ⟨A,B,rfl⟩
  simpa only [Set.preimage_swap_prod] using rectangle B A

/-- A union of a relation having countable rows and one having countable
columns belongs to the abstract rectangle sigma-algebra. -/
theorem countable_orientation {S A B:Set (ℝ×ℝ)} (cover:S=A∪B)
    (rows:∀ x:ℝ,({y|(x,y)∈A}:Set ℝ).Countable)
    (cols:∀ y:ℝ,({x|(x,y)∈B}:Set ℝ).Countable) : @MeasurableSet _ M S := by
  rw [cover]
  exact (countable_rows rows).union (swap (countable_rows (S:=Prod.swap ⁻¹' B) cols))

/-- All subsets supported on a square of cardinality at most aleph-one
are rectangle measurable, without any recoding assumption. -/
theorem small_square (X:Set ℝ) (size:Cardinal.mk X≤ℵ₁) (S:Set (ℝ×ℝ)) (sub:S⊆X×ˢX) :
    @MeasurableSet _ M S := by
  classical
  let O := (ℵ₁:Cardinal.{0}).ord.ToType
  have card : Cardinal.mk O=ℵ₁ := (Cardinal.mk_toType _).trans (Cardinal.card_ord _)
  obtain ⟨f:X ↪ O⟩ := (Cardinal.le_def _ _).mp (size.trans card.ge)
  have lower (a:O) : (Iio a).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    simpa [O] using (Cardinal.mk_Iio_lt a (by simp [O]))
  have down (a:O) : ({x:ℝ|∃h:x∈X,f ⟨x,h⟩≤a}:Set ℝ).Countable := by
    have count : (Iic a).Countable := by rw [←Iio_union_right]; exact (lower a).union (Set.countable_singleton a)
    exact ((count.preimage (f.injective)).image Subtype.val).mono (by rintro x ⟨h,le⟩;exact ⟨⟨x,h⟩,le,rfl⟩)
  let A : Set (ℝ×ℝ) := {p | ∃ x:X,∃ y:X,p=(x.val,y.val) ∧ p∈S ∧ f y≤f x}
  let B := S \ A
  apply countable_orientation (A:=A) (B:=B)
  · ext p
    have incl (h:p∈A) : p∈S := by obtain ⟨_,_,_,h,_⟩ := h;exact h
    change p∈S ↔ p∈A ∨ p∈S ∧ p∉A
    tauto
  · intro x
    by_cases hx:x∈X
    · apply (down (f ⟨x,hx⟩)).mono
      rintro y ⟨a,b,eq,_,le⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨b.property,le⟩
    · apply (Set.countable_empty : (∅:Set ℝ).Countable).mono
      rintro y ⟨a,b,eq,_,_⟩
      have e : x=a.val := congrArg Prod.fst eq
      exact (hx (e ▸ a.property)).elim
  · intro y
    by_cases hy:y∈X
    · apply (down (f ⟨y,hy⟩)).mono
      rintro x ⟨h,notA⟩
      have hx := (sub h).1
      refine ⟨hx,le_of_not_ge (fun no=>notA ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,h,no⟩)⟩
    · apply (Set.countable_empty : (∅:Set ℝ).Countable).mono
      rintro x ⟨h,_⟩;exact (hy (sub h).2).elim

/-- Orient a relation on an infinite square into two pieces whose fibers,
read in opposite directions, have cardinality strictly below the square's side. -/
theorem thin_pieces (X : Set ℝ) (inf : ℵ₀ ≤ #X) (S : Set (ℝ × ℝ)) (sub : S ⊆ X ×ˢ X) :
    ∃ A B : Set (ℝ × ℝ), S = A ∪ (Prod.swap ⁻¹' B) ∧
      (A ⊆ X ×ˢ X ∧ ∀ x : ℝ, #({y | (x,y) ∈ A} : Set ℝ) < #X) ∧
      (B ⊆ X ×ˢ X ∧ ∀ x : ℝ, #({y | (x,y) ∈ B} : Set ℝ) < #X) := by
  classical
  let O := (Cardinal.mk X).ord.ToType
  have card : #O = #X := Cardinal.mk_ord_toType _
  obtain ⟨rank : X ↪ O⟩ := (Cardinal.le_def _ _).mp card.ge
  have initial (a : O) : #(Iic a) < #X := by
    rw [← Iio_union_right]
    apply (Cardinal.mk_union_le _ _).trans_lt
    apply Cardinal.add_lt_of_lt inf
    · simpa [O] using (Cardinal.mk_Iio_lt a (by simp [O]))
    · rw [Cardinal.mk_singleton]
      exact one_lt_aleph0.trans_le inf
  let lower : Set (ℝ × ℝ) := {p | ∃ x y : X, p = (x.val,y.val) ∧ rank y ≤ rank x}
  have small (x : ℝ) : #({y | (x,y) ∈ lower} : Set ℝ) < #X := by
    by_cases h : x ∈ X
    · have tag (y : {y | (x,y) ∈ lower}) : ∃ b : X, y.val = b.val ∧ rank b ≤ rank ⟨x,h⟩ := by
        obtain ⟨a,b,eq,le⟩ := y.property
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
        have e : a = ⟨x,h⟩ := Subtype.ext e₁.symm
        exact ⟨b,e₂,e ▸ le⟩
      let embed (y : {y | (x,y) ∈ lower}) : Iic (rank ⟨x,h⟩) :=
        ⟨rank (tag y).choose,(tag y).choose_spec.2⟩
      apply lt_of_le_of_lt _ (initial (rank ⟨x,h⟩))
      apply Cardinal.mk_le_of_injective (f := embed)
      intro y z eq
      have e := rank.injective (congrArg Subtype.val eq)
      exact Subtype.ext ((tag y).choose_spec.1.trans ((congrArg Subtype.val e).trans (tag z).choose_spec.1.symm))
    · have empty : ({y | (x,y) ∈ lower} : Set ℝ) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro y ⟨a,b,eq,_⟩
        have e : x=a.val := congrArg Prod.fst eq
        exact h (e ▸ a.property)
      rw [empty,Cardinal.mk_eq_zero]
      exact aleph0_pos.trans_le inf
  refine ⟨S ∩ lower, (Prod.swap ⁻¹' S) ∩ lower, ?_, ?_, ?_⟩
  · ext ⟨x,y⟩
    change (x,y)∈S ↔ ((x,y)∈S ∧ (x,y)∈lower) ∨ ((x,y)∈S ∧ (y,x)∈lower)
    constructor
    · intro h
      let a : X := ⟨x,(sub h).1⟩
      let b : X := ⟨y,(sub h).2⟩
      rcases le_total (rank b) (rank a) with le | le
      · exact Or.inl ⟨h,a,b,rfl,le⟩
      · exact Or.inr ⟨h,b,a,rfl,le⟩
    · rintro (h|h) <;> exact h.1
  · exact ⟨fun _ h => sub h.1, fun x => (Cardinal.mk_le_mk_of_subset (fun _ h => h.2)).trans_lt (small x)⟩
  · refine ⟨fun p h => ⟨(sub h.1).2,(sub h.1).1⟩,fun x => ?_⟩
    exact (Cardinal.mk_le_mk_of_subset (fun _ h => h.2)).trans_lt (small x)

/-- Countable covers by smaller sides suffice, even if the cover is not nested. -/
theorem covered_square (X : Set ℝ) (inf : ℵ₀ ≤ #X)
    (smaller : ∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y → @MeasurableSet _ M T)
    (F : ℕ → Set ℝ) (size : ∀ i, #(F i) < #X) (cover : X ⊆ ⋃ i, F i)
    (S : Set (ℝ × ℝ)) (sub : S ⊆ X ×ˢ X) : @MeasurableSet _ M S := by
  let : MeasurableSpace (ℝ × ℝ) := M
  have eq : S = ⋃ i : ℕ, ⋃ j : ℕ, S ∩ (F i ×ˢ F j) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (sub h).1)
      obtain ⟨j,hj⟩ := mem_iUnion.mp (cover (sub h).2)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h,hi,hj⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact hj.1
  rw [eq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  apply smaller (F i ∪ F j) ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt inf (size i) (size j)))
  exact fun _ h => ⟨Or.inl h.2.1,Or.inr h.2.2⟩


/-- The continuum-hypothesis case requires no hypothesis on real families. -/
theorem under_CH (ch : Cardinal.mk ℝ ≤ ℵ₁) : AllSetsGeneratedByRectangles := by
  intro S
  apply small_square univ (by simpa only [Cardinal.mk_univ] using ch) S
  exact fun _ _ => ⟨trivial,trivial⟩

/-- Successor-cardinal case for a minimal obstruction with small vertical sections. -/
def H1 : Prop :=
  AllContinuumFamiliesCountablyGenerated → ∀ X : Set ℝ, ℵ₁ < #X →
  (∃ μ : Cardinal.{0}, #X = Order.succ μ) →
  (∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) T) →
  ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → (∀ x : ℝ, #({y | (x,y) ∈ S} : Set ℝ) < #X) →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) S

/-- Limit-cardinal case. The side cannot be covered by countably many smaller sides. -/
def H2 : Prop :=
  AllContinuumFamiliesCountablyGenerated → ∀ X : Set ℝ, ℵ₁ < #X →
  (∀ μ : Cardinal.{0}, #X ≠ Order.succ μ) →
  (∀ F : ℕ → Set ℝ, (∀ i, #(F i) < #X) → ¬ X ⊆ ⋃ i, F i) →
  (∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) T) →
  ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → (∀ x : ℝ, #({y | (x,y) ∈ S} : Set ℝ) < #X) →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) S

theorem main : H1 → H2 → type_of% @OMA.S_mo_258842.main := by
  classical
  intro successor limitSide source plane
  let good (κ : Cardinal.{0}) := ∀ X : Set ℝ, #X = κ →
    ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → @MeasurableSet _ M S
  have all (κ : Cardinal.{0}) : good κ := by
    apply (wellFounded_lt (α := Cardinal.{0})).induction (C := good) κ
    intro κ ih X size S sub
    by_cases small : #X ≤ ℵ₁
    · exact small_square X small S sub
    have large := lt_of_not_ge small
    have inf : ℵ₀ ≤ #X := (Cardinal.aleph0_lt_aleph_one.trans large).le
    have smaller (Y : Set ℝ) (h : #Y < #X) := ih (#Y) (h.trans_eq size) Y rfl
    by_cases covered : ∃ F : ℕ → Set ℝ, (∀ i, #(F i) < #X) ∧ X ⊆ ⋃ i, F i
    · obtain ⟨F,hF,cover⟩ := covered
      exact covered_square X inf smaller F hF cover S sub
    obtain ⟨A,B,eq,⟨a,rowsA⟩,⟨b,rowsB⟩⟩ := thin_pieces X inf S sub
    have handle : ∀ T : Set (ℝ × ℝ), T ⊆ X ×ˢ X →
        (∀ x : ℝ, #({y | (x,y) ∈ T} : Set ℝ) < #X) → @MeasurableSet _ M T := by
      by_cases succSide : ∃ μ : Cardinal.{0}, #X = Order.succ μ
      · exact successor source X large succSide smaller
      · exact limitSide source X large (fun μ e => succSide ⟨μ,e⟩)
          (fun F hF cover => covered ⟨F,hF,cover⟩) smaller
    rw [eq]
    exact (handle A a rowsA).union (swap (handle B b rowsB))
  exact all _ univ rfl plane (fun _ _ => ⟨trivial,trivial⟩)

end OMA.R_mo_258842_R2
