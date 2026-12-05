import OMAStatements.S_mo_85596
import Mathlib.Logic.Encodable.Pi
import Mathlib.Order.Interval.Set.Nat

open FirstOrder Set
open OMA.S_mo_85596

namespace OMA.S_mo_85596

universe u v w
variable {M : Type w} {L : Language.{u,v}} [L.Structure M] {A : Set M}

private noncomputable def evalGenerators {P : DefinableSubset L A → Prop}
    {R : Type*} [CommSemiring R] (f : Subtype P → R) :
    MvPolynomial (Subtype P) ℕ →+* R :=
  MvPolynomial.eval₂Hom (Nat.castRingHom R) f

@[simp] private theorem evalGenerators_X {P : DefinableSubset L A → Prop}
    {R : Type*} [CommSemiring R] (f : Subtype P → R) (X : Subtype P) :
    evalGenerators f (MvPolynomial.X X) = f X :=
  MvPolynomial.eval₂Hom_X' _ _ _

private noncomputable def liftGenerators {P : DefinableSubset L A → Prop}
    {R : Type*} [CommSemiring R] (f : Subtype P → R)
    (h : ∀ ⦃p q⦄, Relation P p q → evalGenerators f p = evalGenerators f q) :
    Grothendieck P →+* R :=
  RingQuot.lift ⟨evalGenerators f, h⟩

@[simp] private theorem liftGenerators_classOf {P : DefinableSubset L A → Prop}
    {R : Type*} [CommSemiring R] (f : Subtype P → R) (h) (X : Subtype P) :
    liftGenerators f h (classOf X) = f X := by
  rw [liftGenerators, classOf, RingQuot.lift_mkRingHom_apply, evalGenerators_X]

private theorem full_bijection {X Y : DefinableSubset L A} (h : DefinablyBijective X Y) :
    fullClass X = fullClass Y :=
  RingQuot.mkRingHom_rel (Relation.bijection ⟨X, trivial⟩ ⟨Y, trivial⟩ h)

private theorem full_scissor {X : DefinableSubset L A} {Y : Set (Fin X.arity → M)}
    (hd : A.Definable L Y) (hs : Y ⊆ X.carrier) :
    fullClass X =
      fullClass (ofSet (X.carrier \ Y) (X.definable.sdiff hd)) + fullClass (ofSet Y hd) := by
  unfold fullClass classOf
  rw [← map_add]
  exact RingQuot.mkRingHom_rel (Relation.scissor ⟨X, trivial⟩ Y hd hs trivial trivial)

private theorem compactToFull_existsUnique [TopologicalSpace M] :
    ∃! f : CompactPart L A →+* Full L A,
      ∀ X : Subtype (compact (L := L) (A := A)), f (classOf X) = fullClass X.val := by
  let f (X : Subtype (compact (L := L) (A := A))) := fullClass X.val
  have respects : ∀ ⦃p q⦄, Relation compact p q →
      evalGenerators f p = evalGenerators f q := by
    intro p q h
    cases h with
    | empty X h =>
      simp only [evalGenerators_X, map_zero, f, fullClass, classOf]
      simpa only [map_zero] using
        RingQuot.mkRingHom_rel (Relation.empty (P := unrestricted) ⟨X.val, trivial⟩ h)
    | unit h =>
      simp only [evalGenerators_X, map_one, f, fullClass, classOf]
      simpa only [map_one] using RingQuot.mkRingHom_rel
        (Relation.unit (P := unrestricted (L := L) (A := A)) trivial)
    | bijection X Y h =>
      simpa [f] using full_bijection h
    | scissor X Y hd hs hy hz =>
      simpa [f] using (full_scissor (X := X.val) hd hs)
    | mul X Y h =>
      simpa only [map_mul, evalGenerators_X, f, fullClass, classOf] using
        RingQuot.mkRingHom_rel (Relation.mul (P := unrestricted)
          ⟨X.val, trivial⟩ ⟨Y.val, trivial⟩ trivial)
  refine ⟨liftGenerators f respects, fun X => liftGenerators_classOf f respects X, ?_⟩
  intro g hg
  apply RingQuot.ringQuot_ext
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · intro X
    change g (classOf X) = liftGenerators f respects (classOf X)
    rw [hg X, liftGenerators_classOf]

/-- The three possible values record emptiness and whether the set of used marked elements
is finite. Addition takes the larger value. Multiplication does the same on nonzero values. -/
private inductive Size : Type
  | empty
  | bounded
  | unbounded
  deriving DecidableEq

private def sizeAdd : Size → Size → Size
  | .empty, b => b
  | a, .empty => a
  | .bounded, .bounded => .bounded
  | _, _ => .unbounded

private def sizeMul : Size → Size → Size
  | .empty, _ => .empty
  | _, .empty => .empty
  | a, b => sizeAdd a b

private instance : Zero Size := ⟨.empty⟩
private instance : One Size := ⟨.bounded⟩
private instance : Add Size := ⟨sizeAdd⟩
private instance : Mul Size := ⟨sizeMul⟩

private instance : CommSemiring Size where
  zero := .empty
  one := .bounded
  add := sizeAdd
  mul := sizeMul
  nsmul := nsmulRec
  npow := npowRec
  natCast n := if n = 0 then .empty else .bounded
  natCast_zero := rfl
  natCast_succ n := by cases n <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

private theorem unbounded_add (a : Size) : Size.unbounded + a = Size.unbounded := by
  cases a <;> rfl

private def used {ι : Type*} (marked : Set M) (s : Set (ι → M)) : Set M :=
  {a | a ∈ marked ∧ ∃ x ∈ s, a ∈ range x}

private noncomputable def size {ι : Type*} (marked : Set M) (s : Set (ι → M)) : Size := by
  classical
  exact if s.Nonempty then if (used marked s).Finite then 1 else .unbounded else 0

private theorem used_union {ι : Type*} (marked : Set M) (s t : Set (ι → M)) :
    used marked (s ∪ t) = used marked s ∪ used marked t := by
  ext a
  constructor
  · rintro ⟨ha, x, hx, hr⟩
    rcases hx with hs | ht
    · exact Or.inl ⟨ha, x, hs, hr⟩
    · exact Or.inr ⟨ha, x, ht, hr⟩
  · rintro (⟨ha, x, hs, hr⟩ | ⟨ha, x, ht, hr⟩)
    · exact ⟨ha, x, Or.inl hs, hr⟩
    · exact ⟨ha, x, Or.inr ht, hr⟩

private theorem size_union {ι : Type*} (marked : Set M) (s t : Set (ι → M)) :
    size marked (s ∪ t) = size marked s + size marked t := by
  classical
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · simp only [size, union_nonempty, hs, ht, true_or, if_true, used_union, finite_union]
      by_cases hfs : (used marked s).Finite <;> by_cases hft : (used marked t).Finite <;>
        simp only [hfs, hft, if_true, if_false, true_and, false_and, and_false] <;> rfl
    · rw [not_nonempty_iff_eq_empty.mp ht, union_empty]
      simp [size]
  · rw [not_nonempty_iff_eq_empty.mp hs, empty_union]
    simp [size]

private theorem append_mem_product (X Y : DefinableSubset L A)
    (x : Fin X.arity → M) (y : Fin Y.arity → M) :
    Fin.append x y ∈ (product X Y).carrier ↔ x ∈ X.carrier ∧ y ∈ Y.carrier := by
  have hx : Fin.append x y ∘ Fin.castAdd Y.arity = x := funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd X.arity = y := funext (Fin.append_right x y)
  change (_ ∈ X.carrier ∧ _ ∈ Y.carrier) ↔ _
  rw [hx, hy]

private theorem product_nonempty (X Y : DefinableSubset L A) :
    (product X Y).carrier.Nonempty ↔ X.carrier.Nonempty ∧ Y.carrier.Nonempty := by
  constructor
  · rintro ⟨z, hx, hy⟩
    exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨Fin.append x y, (append_mem_product X Y x y).2 ⟨hx, hy⟩⟩

private theorem used_product (marked : Set M) {X Y : DefinableSubset L A}
    (hx : X.carrier.Nonempty) (hy : Y.carrier.Nonempty) :
    used marked (product X Y).carrier = used marked X.carrier ∪ used marked Y.carrier := by
  ext a
  constructor
  · rintro ⟨ha, z, ⟨hzx, hzy⟩, i, rfl⟩
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      exact Or.inl ⟨ha, z ∘ Fin.castAdd _, hzx, j, (congrArg z (finSumFinEquiv_apply_left j)).symm⟩
    | inr j =>
      exact Or.inr ⟨ha, z ∘ Fin.natAdd _, hzy, j, (congrArg z (finSumFinEquiv_apply_right j)).symm⟩
  · rintro (⟨ha, x, hxm, i, rfl⟩ | ⟨ha, y, hym, i, rfl⟩)
    · obtain ⟨y, hym⟩ := hy
      exact ⟨ha, Fin.append x y, (append_mem_product X Y x y).2 ⟨hxm, hym⟩,
        Fin.castAdd _ i, Fin.append_left x y i⟩
    · obtain ⟨x, hxm⟩ := hx
      exact ⟨ha, Fin.append x y, (append_mem_product X Y x y).2 ⟨hxm, hym⟩,
        Fin.natAdd _ i, Fin.append_right x y i⟩

private theorem size_product (marked : Set M) (X Y : DefinableSubset L A) :
    size marked (product X Y).carrier = size marked X.carrier * size marked Y.carrier := by
  classical
  by_cases hx : X.carrier.Nonempty <;> by_cases hy : Y.carrier.Nonempty
  · simp only [size, product_nonempty, hx, hy, true_and, if_true, used_product marked hx hy,
      finite_union]
    by_cases hfx : (used marked X.carrier).Finite <;>
      by_cases hfy : (used marked Y.carrier).Finite <;>
      simp only [hfx, hfy, if_true, if_false, true_and, false_and, and_false] <;> rfl
  all_goals simp [size, product_nonempty, hx, hy]

private theorem size_unit (marked : Set M) :
    size marked (unitSet (L := L) (A := A)).carrier = 1 := by
  classical
  have he : used marked (Set.univ : Set (Fin 0 → M)) = ∅ := by
    ext a
    simp [used]
  have hn : (Set.univ : Set (Fin 0 → M)).Nonempty := ⟨Fin.elim0, mem_univ _⟩
  change size marked (Set.univ : Set (Fin 0 → M)) = 1
  simp [size, hn, he]

private noncomputable def sizeHom (marked : Set M)
    (invariant : ∀ {X Y : DefinableSubset L A}, DefinablyBijective X Y →
      ((used marked X.carrier).Finite ↔ (used marked Y.carrier).Finite)) :
    Full L A →+* Size := by
  refine liftGenerators (fun X => size marked X.val.carrier) ?_
  intro p q h
  cases h with
  | empty X h => simp [h, size]
  | unit h => simpa only [evalGenerators_X, map_one] using
      size_unit (L := L) (A := A) marked
  | bijection X Y h =>
    have hn : X.val.carrier.Nonempty ↔ Y.val.carrier.Nonempty := by
      obtain ⟨e, _⟩ := h
      exact ⟨fun ⟨x, hx⟩ => ⟨_, (e ⟨x, hx⟩).property⟩,
        fun ⟨y, hy⟩ => ⟨_, (e.symm ⟨y, hy⟩).property⟩⟩
    have hf := invariant h
    simp only [evalGenerators_X]
    by_cases hx : X.val.carrier.Nonempty
    · have hy := hn.mp hx
      by_cases hfx : (used marked X.val.carrier).Finite
      · have hfy := hf.mp hfx
        simp [size, hx, hy, hfx, hfy]
      · have hfy : ¬ (used marked Y.val.carrier).Finite := fun h' => hfx (hf.mpr h')
        simp [size, hx, hy, hfx, hfy]
    · have hy : ¬ Y.val.carrier.Nonempty := fun h' => hx (hn.mpr h')
      simp [size, hx, hy]
  | scissor X Y hd hs hy hz =>
    have hsets : X.val.carrier \ Y ∪ Y = X.val.carrier := Set.sdiff_union_of_subset hs
    simpa only [map_add, evalGenerators_X, ofSet, hsets] using
      size_union marked (X.val.carrier \ Y) Y
  | mul X Y h =>
    simpa only [map_mul, evalGenerators_X] using size_product marked X.val Y.val

@[simp] private theorem sizeHom_class (marked : Set M) (h) (X : DefinableSubset L A) :
    sizeHom (L := L) (A := A) marked h (fullClass X) = size marked X.carrier := by
  unfold sizeHom fullClass
  rw [liftGenerators_classOf]

private theorem full_nontrivial : Nontrivial (Full L A) := by
  let f : Full L A →+* Size := sizeHom ∅ (by simp [used])
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have he : (0 : Size) = 1 := by simpa only [map_zero, map_one] using congrArg f h
  exact Size.noConfusion he


private theorem finite_definable {ι : Type*} [Finite ι] {s : Set (ι → M)}
    (h : s.Finite) : (Set.univ : Set M).Definable L s := by
  let _ : Finite s := h
  have hsingle (x : ι → M) : (Set.univ : Set M).Definable L ({x} : Set (ι → M)) := by
    have he : ({x} : Set (ι → M)) = ⋂ i : ι, {y | y i = x i} := by
      ext y
      simp [funext_iff]
    rw [he]
    apply Set.definable_iInter_of_finite
    intro i
    have hp : (Set.univ : Set M).Definable L {y : Fin 1 → M | y 0 = x i} :=
      Set.Definable.singleton_of_mem (L := L) (Set.mem_univ (x i))
    exact hp.preimage_comp (fun _ : Fin 1 => i)
  have he : s = ⋃ x : s, ({x.val} : Set (ι → M)) := by ext y; simp
  rw [he]
  exact Set.definable_iUnion_of_finite (fun x : s => hsingle x.val)

private theorem exhaustive [TopologicalSpace M] [Encodable M]
    (X : DefinableSubset L (Set.univ : Set M)) :
    ∃ (K : ℕ → CompactPiece L (Set.univ : Set M) X.arity),
      Exhausts X K ∧ ∀ k, (K k).val.Finite := by
  let s (k : ℕ) := X.carrier ∩ Encodable.encode ⁻¹' Set.Iio k
  have hf (k : ℕ) : (s k).Finite :=
    ((Set.finite_Iio k).preimage (Encodable.encode_injective.injOn)).subset inter_subset_right
  refine ⟨fun k => ⟨s k, finite_definable (hf k), (hf k).isCompact⟩, ⟨?_, ?_⟩, hf⟩
  · intro a b hab x hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  · ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iio, s]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, Nat.lt_succ_self _⟩⟩

private theorem defBijection_symm {X Y : DefinableSubset L A}
    (h : DefinablyBijective X Y) : DefinablyBijective Y X := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  convert he.preimage_comp (Equiv.sumComm (Fin X.arity) (Fin Y.arity)) using 1
  ext z
  change (∃ y : Y.carrier, z = Sum.elim (↑y) (↑(e.symm y))) ↔
    ∃ x : X.carrier, z ∘ Equiv.sumComm _ _ = Sum.elim (↑x) (↑(e x))
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨e.symm y, ?_⟩
    funext a
    cases a <;> simp
  · rintro ⟨x, hx⟩
    refine ⟨e x, ?_⟩
    funext a
    cases a with
    | inl i => simpa using congrFun hx (Sum.inr i)
    | inr i => simpa using congrFun hx (Sum.inl i)

private theorem defBijection_of_finite {X Y : DefinableSubset L (Set.univ : Set M)}
    (hX : X.carrier.Finite) (e : X.carrier ≃ Y.carrier) : DefinablyBijective X Y := by
  let _ : Finite X.carrier := hX
  refine ⟨e, finite_definable ?_⟩
  refine (Set.finite_range (fun x : X.carrier => Sum.elim (↑x) (↑(e x)))).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, rfl⟩

private abbrev Point := Bool × ℕ

private def colorLanguage : Language.{0,0} where
  Functions _ := Empty
  Relations _ := Unit

private noncomputable instance colorStructure : colorLanguage.Structure Point where
  funMap f _ := Empty.elim f
  RelMap _ x := ∃ i, (x i).1 = true

private instance colorTopology : TopologicalSpace Point := ⊥

private def red : Set Point := {x | x.1 = true}

private noncomputable def unaryColor (c : Bool) : DefinableSubset colorLanguage (Set.univ : Set Point) :=
  ofSet {x : Fin 1 → Point | (x 0).1 = c} (by
    have h : (∅ : Set Point).Definable colorLanguage {x : Fin 1 → Point | (x 0).1 = true} := by
      apply Set.empty_definable_iff.mpr
      refine ⟨Language.Relations.formula (L := colorLanguage) (n := 1) () Language.Term.var, ?_⟩
      ext x
      change (x 0).1 = true ↔ ∃ i : Fin 1, (x i).1 = true
      exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by simpa [Subsingleton.elim i 0] using hi⟩
    cases c
    · apply Set.Definable.mono (A := (∅ : Set Point)) _ (empty_subset _)
      convert h.compl using 1
      ext x
      simp
    · exact h.mono (empty_subset _))

private noncomputable def swapColors (a b : Point) (h : a.1 = b.1) :
    Point ≃[colorLanguage] Point where
  toEquiv := Equiv.swap a b
  map_fun' f _ := Empty.elim f
  map_rel' r x := by
    change (∃ i, (Equiv.swap a b (x i)).1 = true) ↔ ∃ i, (x i).1 = true
    have hs (p : Point) : (Equiv.swap a b p).1 = p.1 := by
      rw [Equiv.swap_apply_def]
      split
      · rename_i e
        rwa [e, eq_comm]
      · split
        · rename_i e
          rwa [e]
        · rfl
    simp only [hs]

private theorem definable_preserved {ι : Type*} {s : Set (ι → Point)}
    (hd : (Set.univ : Set Point).Definable colorLanguage s) :
    ∃ F : Finset Point, ∀ (e : Point ≃[colorLanguage] Point),
      (∀ a ∈ F, e a = a) → ∀ z ∈ s, e ∘ z ∈ s := by
  obtain ⟨F, -, hf⟩ := Set.definable_iff_finitely_definable.mp hd
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hf
  refine ⟨F, fun e he z hz => ?_⟩
  change φ.Realize (Sum.elim Subtype.val (e ∘ z))
  rw [show Sum.elim Subtype.val (e ∘ z) = e ∘ Sum.elim Subtype.val z by
    funext i
    cases i with
    | inl a => exact (he a.val a.property).symm
    | inr a => rfl]
  exact (Language.StrongHomClass.realize_formula e φ).2 hz

private theorem red_infinite : red.Infinite := by
  have e : Function.Injective (fun n : ℕ => (true, n)) := fun _ _ h => congrArg Prod.snd h
  exact (Set.infinite_range_of_injective e).mono (by rintro _ ⟨n, rfl⟩; rfl)

private theorem usedRed_finite_of_bijection {X Y : DefinableSubset colorLanguage (Set.univ : Set Point)}
    (h : DefinablyBijective X Y) (hx : (used red X.carrier).Finite) :
    (used red Y.carrier).Finite := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨F, hF⟩ := definable_preserved he
  refine (hx.union F.finite_toSet).subset ?_
  rintro a ⟨hred, y, hy, i, rfl⟩
  let x := e.symm ⟨y, hy⟩
  by_contra hn
  have ha (j : Fin X.arity) : x.val j ≠ y i := by
    intro hj
    exact hn (Or.inl ⟨hred, x, x.property, j, hj⟩)
  have hFi : y i ∉ F := fun h => hn (Or.inr h)
  obtain ⟨b, hb, hbavoid⟩ := (red_infinite.sdiff
    ((F.finite_toSet.union (Set.finite_range x.val)).insert (y i))).nonempty
  have hbi : b ≠ y i := by
    intro h
    exact hbavoid (Or.inl h)
  have hbx (j : Fin X.arity) : x.val j ≠ b :=
    fun hj => hbavoid (Or.inr (Or.inr ⟨j, hj⟩))
  have hcolors : (y i).1 = b.1 :=
    (show (y i).1 = true from hred).trans (show b.1 = true from hb).symm
  let swap := swapColors (y i) b hcolors
  have fixed (p : Point) (h₁ : p ≠ y i) (h₂ : p ≠ b) : swap p = p :=
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have fixparams (p : Point) (hp : p ∈ F) : swap p = p :=
    fixed p (fun h => hFi (h ▸ hp)) (fun h => hbavoid (Or.inr (Or.inl (h ▸ hp))))
  have hexy : (e x).val = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  let z := Sum.elim x.val y
  have hz : z ∈ {z : Fin X.arity ⊕ Fin Y.arity → Point |
      ∃ x : X.carrier, z = Sum.elim x.val (e x).val} := ⟨x, by simp [z, hexy]⟩
  obtain ⟨x', hx'⟩ := hF swap fixparams z hz
  have hxx : x' = x := by
    apply Subtype.ext
    funext j
    have hh := congrFun hx' (Sum.inl j)
    change swap (x.val j) = x'.val j at hh
    exact (hh.symm.trans (fixed _ (ha j) (hbx j)))
  subst x'
  have hh := congrFun hx' (Sum.inr i)
  change swap (y i) = (e x).val i at hh
  rw [hexy] at hh
  exact hbi ((Equiv.swap_apply_left _ _).symm.trans hh)

private theorem colorInvariant {X Y : DefinableSubset colorLanguage (Set.univ : Set Point)}
    (h : DefinablyBijective X Y) :
    (used red X.carrier).Finite ↔ (used red Y.carrier).Finite :=
  ⟨usedRed_finite_of_bijection h, usedRed_finite_of_bijection (defBijection_symm h)⟩

private theorem red_class_size :
    size red (unaryColor true).carrier = Size.unbounded := by
  classical
  have hn : (unaryColor true).carrier.Nonempty := ⟨fun _ => (true, 0), rfl⟩
  have he : used red (unaryColor true).carrier = red := by
    ext a
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, fun _ => a, ha, (0 : Fin 1), rfl⟩⟩
  simp only [size, hn, if_true, he, if_neg red_infinite]

private theorem blue_class_size : size red (unaryColor false).carrier = 1 := by
  classical
  have hn : (unaryColor false).carrier.Nonempty := ⟨fun _ => (false, 0), rfl⟩
  have he : used red (unaryColor false).carrier = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨ha, x, hx, i, rfl⟩
    have hi := @Subsingleton.elim (Fin 1) inferInstance i (0 : Fin 1)
    change (x (0 : Fin 1)).1 = false at hx
    change (x i).1 = true at ha
    rw [hi, hx] at ha
    exact Bool.noConfusion ha
  simp [size, hn, he]

private theorem red_not_below_blue :
    ¬ AddLE (fullClass (unaryColor true)) (fullClass (unaryColor false)) := by
  rintro ⟨c, hc⟩
  let f : Full colorLanguage (Set.univ : Set Point) →+* Size := sizeHom red (@colorInvariant)
  have hm := congrArg f hc
  change f (fullClass (unaryColor true) + c) = f (fullClass (unaryColor false)) at hm
  rw [map_add] at hm
  have hr : f (fullClass (unaryColor true)) = Size.unbounded :=
    (sizeHom_class red (@colorInvariant) _).trans red_class_size
  have hb : f (fullClass (unaryColor false)) = 1 :=
    (sizeHom_class red (@colorInvariant) _).trans blue_class_size
  rw [hr, hb, unbounded_add] at hm
  exact Size.noConfusion hm

private theorem compact_red_piece_below_blue
    (s : Set (Fin 1 → Point)) (hs : s ⊆ (unaryColor true).carrier)
    (hd : (Set.univ : Set Point).Definable colorLanguage s) (hf : s.Finite) :
    AddLE (fullClass (ofSet s hd)) (fullClass (unaryColor false)) := by
  let e : (Fin 1 → Point) ≃ (Fin 1 → Point) :=
    Equiv.piCongrRight (fun _ => Equiv.prodCongr (Equiv.swap true false) (Equiv.refl ℕ))
  let t := e '' s
  have htd : (Set.univ : Set Point).Definable colorLanguage t := finite_definable (hf.image e)
  have hsub : t ⊆ (unaryColor false).carrier := by
    rintro _ ⟨x, hx, rfl⟩
    have hxred : (x 0).1 = true := hs hx
    change Equiv.swap true false (x 0).1 = false
    rw [hxred, Equiv.swap_apply_left]
  have hb : DefinablyBijective (ofSet s hd) (ofSet t htd) := by
    apply defBijection_of_finite hf
    exact e.image s
  refine ⟨fullClass (ofSet ((unaryColor false).carrier \ t)
    ((unaryColor false).definable.sdiff htd)), ?_⟩
  rw [full_bijection hb, add_comm]
  exact (full_scissor (X := unaryColor false) htd hsub).symm

private theorem compact_exhaustion_counterexample :
    ∃ (L : Language.{0,0}) (M : Type) (S : L.Structure M) (T : TopologicalSpace M),
      letI := S
      letI := T
      ∃ A : Set M,
        (∀ X : DefinableSubset L A, ∃ K, Exhausts X K) ∧
        ∃ (X : DefinableSubset L A) (K : ℕ → CompactPiece L A X.arity),
          Exhausts X K ∧ ¬ ExhaustionSupremum X K := by
  refine ⟨colorLanguage, Point, colorStructure, colorTopology, Set.univ, ?_, ?_⟩
  · intro X
    obtain ⟨K, hK, _⟩ := exhaustive X
    exact ⟨K, hK⟩
  · obtain ⟨K, hK, hfinite⟩ := exhaustive (unaryColor true)
    refine ⟨unaryColor true, K, hK, fun hlub => red_not_below_blue (hlub.2 _ ?_)⟩
    intro k
    have hsub : (K k).val ⊆ (unaryColor true).carrier := by
      rw [← hK.2]
      exact Set.subset_iUnion (fun k => (K k).val) k
    exact compact_red_piece_below_blue (K k).val hsub (K k).property.1 (hfinite k)

end OMA.S_mo_85596

theorem OMA.solution : type_of% @OMA.S_mo_85596.main := by
  refine ⟨?_, compact_exhaustion_counterexample⟩
  intro L M S T A
  exact ⟨compactToFull_existsUnique, fun _ => full_nontrivial⟩
