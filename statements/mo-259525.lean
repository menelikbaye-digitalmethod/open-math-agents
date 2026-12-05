import Mathlib

/-!
# Isbell duality for profunctors

Source https://mathoverflow.net/questions/259525

A profunctor `K : Aᵒᵖ × B → Type` is a one-cell `A ⇸ B` of the bicategory of
profunctors; one-cells are composed by coends,
`(P ⋄ Q)(a, c) = ∫^b P(a, b) × Q(b, c)`, the identity one-cell is `hom(-, -)`.
Define `𝔏(K) : Bᵒᵖ × A → Type` by
`𝔏(K)(b, a) = Nat(K(-, b), hom(-, a))`.
For a functor `F : B ⥤ A` one has `𝔏(hom(1, F)) = hom(F, 1)`, hence
`𝔏(hom(1, F)) ⊣ hom(1, F)`.

Question: are there other examples of nonrepresentable profunctors `P`
with `𝔏(P) ⊣ P`?

Formalized answer: yes. There are small categories `A`, `B` and a
`Type`-valued profunctor `P : Aᵒᵖ × B → Type` which is isomorphic neither to
`hom(1, F) = A(-, F -)` for a functor `F : B ⥤ A` nor to
`hom(G, 1) = B(G -, -)` for a functor `G : A ⥤ B`, such that `𝔏(P) ⊣ P`
in the bicategory of profunctors: there are a unit `hom_B ⇒ 𝔏(P) ⋄ P` and a
counit `P ⋄ 𝔏(P) ⇒ hom_A` satisfying both triangle identities (built from the
coend composition, its unitors and its associator).
-/

namespace OMA.S_mo_259525

open CategoryTheory

/-- A `Type`-valued profunctor `Aᵒᵖ × B → Type` (a one-cell `A ⇸ B`), given by
its sets of elements, its contravariant action in `A`, its covariant action in
`B`, and the functoriality laws. -/
structure Prof (A B : Type) [SmallCategory A] [SmallCategory B] where
  obj : A → B → Type
  lmap : ∀ {a a' : A} {b : B}, (a' ⟶ a) → obj a b → obj a' b
  rmap : ∀ {a : A} {b b' : B}, (b ⟶ b') → obj a b → obj a b'
  lmap_id : ∀ {a : A} {b : B} (x : obj a b), lmap (𝟙 a) x = x
  lmap_comp : ∀ {a a' a'' : A} {b : B} (f : a'' ⟶ a') (g : a' ⟶ a) (x : obj a b),
    lmap (f ≫ g) x = lmap f (lmap g x)
  rmap_id : ∀ {a : A} {b : B} (x : obj a b), rmap (𝟙 b) x = x
  rmap_comp : ∀ {a : A} {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') (x : obj a b),
    rmap (f ≫ g) x = rmap g (rmap f x)
  lmap_rmap : ∀ {a a' : A} {b b' : B} (f : a' ⟶ a) (g : b ⟶ b') (x : obj a b),
    lmap f (rmap g x) = rmap g (lmap f x)

section Defs

variable {A B C D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  [SmallCategory D]

/-- A two-cell of the bicategory of profunctors: a natural transformation. -/
structure Cell (P Q : Prof A B) where
  app : ∀ (a : A) (b : B), P.obj a b → Q.obj a b
  nat_l : ∀ {a a' : A} {b : B} (f : a' ⟶ a) (x : P.obj a b),
    app a' b (P.lmap f x) = Q.lmap f (app a b x)
  nat_r : ∀ {a : A} {b b' : B} (g : b ⟶ b') (x : P.obj a b),
    app a b' (P.rmap g x) = Q.rmap g (app a b x)

/-- A natural isomorphism of profunctors. -/
structure ProfIso (P Q : Prof A B) where
  hom : Cell P Q
  inv : Cell Q P
  inv_hom : ∀ (a : A) (b : B) (x : P.obj a b), inv.app a b (hom.app a b x) = x
  hom_inv : ∀ (a : A) (b : B) (y : Q.obj a b), hom.app a b (inv.app a b y) = y

/-- The identity one-cell `hom(-, -) : Aᵒᵖ × A → Type`. -/
def idProf (A : Type) [SmallCategory A] : Prof A A where
  obj a a' := a ⟶ a'
  lmap f h := f ≫ h
  rmap g h := h ≫ g
  lmap_id := by intros; simp
  lmap_comp := by intros; simp
  rmap_id := by intros; simp
  rmap_comp := by intros; simp
  lmap_rmap := by intros; simp

/-- The relation whose quotient is the coend `∫^b P(a, b) × Q(b, c)`:
`(P(a, g) x, y) ~ (x, Q(g, c) y)` for `g : b ⟶ b'`. -/
inductive CoendRel (P : Prof A B) (Q : Prof B C) (a : A) (c : C) :
    (Σ b : B, P.obj a b × Q.obj b c) → (Σ b : B, P.obj a b × Q.obj b c) → Prop
  | mk {b b' : B} (g : b ⟶ b') (x : P.obj a b) (y : Q.obj b' c) :
      CoendRel P Q a c ⟨b', P.rmap g x, y⟩ ⟨b, x, Q.lmap g y⟩

/-- Composition of one-cells: `(P ⋄ Q)(a, c) = ∫^b P(a, b) × Q(b, c)`. -/
def comp (P : Prof A B) (Q : Prof B C) : Prof A C where
  obj a c := Quot (CoendRel P Q a c)
  lmap f := Quot.map (fun s => ⟨s.1, P.lmap f s.2.1, s.2.2⟩) (by
    rintro _ _ ⟨g, x, y⟩
    dsimp only
    rw [P.lmap_rmap]
    exact CoendRel.mk g _ y)
  rmap g := Quot.map (fun s => ⟨s.1, s.2.1, Q.rmap g s.2.2⟩) (by
    rintro _ _ ⟨k, x, y⟩
    dsimp only
    rw [← Q.lmap_rmap]
    exact CoendRel.mk k x _)
  lmap_id := by
    intro a c q
    induction q using Quot.ind with
    | mk s =>
      obtain ⟨b, x, y⟩ := s
      exact congrArg (Quot.mk _) (by dsimp only; rw [P.lmap_id])
  lmap_comp := by
    intro a a' a'' c f g q
    induction q using Quot.ind with
    | mk s =>
      obtain ⟨b, x, y⟩ := s
      exact congrArg (Quot.mk _) (by dsimp only; rw [P.lmap_comp])
  rmap_id := by
    intro a c q
    induction q using Quot.ind with
    | mk s =>
      obtain ⟨b, x, y⟩ := s
      exact congrArg (Quot.mk _) (by dsimp only; rw [Q.rmap_id])
  rmap_comp := by
    intro a c c' c'' f g q
    induction q using Quot.ind with
    | mk s =>
      obtain ⟨b, x, y⟩ := s
      exact congrArg (Quot.mk _) (by dsimp only; rw [Q.rmap_comp])
  lmap_rmap := by
    intro a a' c c' f g q
    induction q using Quot.ind with
    | mk s => rfl

/-- The left unitor `hom ⋄ P ⇒ P`. -/
def lunitor (P : Prof A B) (a : A) (b : B) : (comp (idProf A) P).obj a b → P.obj a b :=
  Quot.lift (fun s => P.lmap s.2.1 s.2.2) (by
    rintro _ _ ⟨g, h, x⟩
    exact P.lmap_comp h g x)

/-- The inverse left unitor `P ⇒ hom ⋄ P`. -/
def lunitorInv (P : Prof A B) (a : A) (b : B) : P.obj a b → (comp (idProf A) P).obj a b :=
  fun x => Quot.mk _ ⟨a, 𝟙 a, x⟩

/-- The right unitor `P ⋄ hom ⇒ P`. -/
def runitor (P : Prof A B) (a : A) (b : B) : (comp P (idProf B)).obj a b → P.obj a b :=
  Quot.lift (fun s => P.rmap s.2.2 s.2.1) (by
    rintro _ _ ⟨g, x, h⟩
    exact (P.rmap_comp g h x).symm)

/-- The inverse right unitor `P ⇒ P ⋄ hom`. -/
def runitorInv (P : Prof A B) (a : A) (b : B) : P.obj a b → (comp P (idProf B)).obj a b :=
  fun x => Quot.mk _ ⟨b, x, 𝟙 b⟩

/-- The associator `(P ⋄ Q) ⋄ R ⇒ P ⋄ (Q ⋄ R)`. -/
def assoc (P : Prof A B) (Q : Prof B C) (R : Prof C D) (a : A) (d : D) :
    (comp (comp P Q) R).obj a d → (comp P (comp Q R)).obj a d :=
  Quot.lift
    (fun s => Quot.lift
      (fun t => (Quot.mk _ ⟨t.1, t.2.1, Quot.mk _ ⟨s.1, t.2.2, s.2.2⟩⟩ :
        (comp P (comp Q R)).obj a d))
      (by
        rintro _ _ ⟨k, x, y⟩
        exact Quot.sound (CoendRel.mk (Q := comp Q R) k x (Quot.mk (CoendRel Q R _ d) ⟨s.1, y, s.2.2⟩)))
      s.2.1)
    (by
      rintro _ _ ⟨k, q, z⟩
      induction q using Quot.ind with
      | mk t =>
        exact congrArg
          (fun w : (comp Q R).obj t.1 d =>
            (Quot.mk (CoendRel P (comp Q R) a d) ⟨t.1, t.2.1, w⟩))
          (Quot.sound (CoendRel.mk k t.2.2 z)))

/-- The inverse associator `P ⋄ (Q ⋄ R) ⇒ (P ⋄ Q) ⋄ R`. -/
def assocInv (P : Prof A B) (Q : Prof B C) (R : Prof C D) (a : A) (d : D) :
    (comp P (comp Q R)).obj a d → (comp (comp P Q) R).obj a d :=
  Quot.lift
    (fun s => Quot.lift
      (fun t => (Quot.mk _ ⟨t.1, Quot.mk _ ⟨s.1, s.2.1, t.2.1⟩, t.2.2⟩ :
        (comp (comp P Q) R).obj a d))
      (by
        rintro _ _ ⟨k, y, z⟩
        exact Quot.sound (CoendRel.mk (P := comp P Q) k (Quot.mk (CoendRel P Q a _) ⟨s.1, s.2.1, y⟩) z))
      s.2.2)
    (by
      rintro _ _ ⟨k, x, q⟩
      induction q using Quot.ind with
      | mk t =>
        exact congrArg
          (fun w : (comp P Q).obj a t.1 =>
            (Quot.mk (CoendRel (comp P Q) R a d) ⟨t.1, w, t.2.2⟩))
          (Quot.sound (CoendRel.mk k x t.2.1)))

/-- Whiskering a two-cell `α : P ⇒ P'` on the right by `Q`: `P ⋄ Q ⇒ P' ⋄ Q`. -/
def whiskerRight {P P' : Prof A B} (α : Cell P P') (Q : Prof B C) (a : A) (c : C) :
    (comp P Q).obj a c → (comp P' Q).obj a c :=
  Quot.map (fun s => ⟨s.1, α.app a s.1 s.2.1, s.2.2⟩) (by
    rintro _ _ ⟨g, x, y⟩
    dsimp only
    rw [α.nat_r]
    exact CoendRel.mk g _ y)

/-- Whiskering a two-cell `β : Q ⇒ Q'` on the left by `P`: `P ⋄ Q ⇒ P ⋄ Q'`. -/
def whiskerLeft (P : Prof A B) {Q Q' : Prof B C} (β : Cell Q Q') (a : A) (c : C) :
    (comp P Q).obj a c → (comp P Q').obj a c :=
  Quot.map (fun s => ⟨s.1, s.2.1, β.app s.1 c s.2.2⟩) (by
    rintro _ _ ⟨g, x, y⟩
    dsimp only
    rw [β.nat_l]
    exact CoendRel.mk g x _)

/-- `L ⊣ R` in the bicategory of profunctors, for one-cells `L : B ⇸ A` and
`R : A ⇸ B`: a unit `hom_B ⇒ L ⋄ R` and a counit `R ⋄ L ⇒ hom_A` satisfying
the two triangle identities. -/
def IsAdj (L : Prof B A) (R : Prof A B) : Prop :=
  ∃ (η : Cell (idProf B) (comp L R)) (ε : Cell (comp R L) (idProf A)),
    (∀ (b : B) (a : A) (x : L.obj b a),
      runitor L b a (whiskerLeft L ε b a (assoc L R L b a
        (whiskerRight η L b a (lunitorInv L b a x)))) = x) ∧
    (∀ (a : A) (b : B) (y : R.obj a b),
      lunitor R a b (whiskerRight ε R a b (assocInv R L R a b
        (whiskerLeft R η a b (runitorInv R a b y)))) = y)

/-- `𝔏(K)(b, a) = Nat(K(-, b), hom(-, a))`, a profunctor `Bᵒᵖ × A → Type`. -/
def isbellL (K : Prof A B) : Prof B A where
  obj b a := { φ : ∀ a' : A, K.obj a' b → (a' ⟶ a) //
    ∀ {a' a'' : A} (f : a'' ⟶ a') (x : K.obj a' b), φ a'' (K.lmap f x) = f ≫ φ a' x }
  lmap g φ := ⟨fun a' x => φ.1 a' (K.rmap g x), by
    intro a' a'' f x
    dsimp only
    rw [← K.lmap_rmap]
    exact φ.2 f _⟩
  rmap h φ := ⟨fun a' x => φ.1 a' x ≫ h, by
    intro a' a'' f x
    dsimp only
    rw [φ.2 f x, Category.assoc]⟩
  lmap_id := by
    intro b a φ
    apply Subtype.ext
    funext a' x
    simp only [K.rmap_id]
  lmap_comp := by
    intro b b' b'' a f g φ
    apply Subtype.ext
    funext a' x
    simp only [K.rmap_comp]
  rmap_id := by
    intro b a φ
    apply Subtype.ext
    funext a' x
    simp only [Category.comp_id]
  rmap_comp := by
    intro b a a' a'' f g φ
    apply Subtype.ext
    funext a₀ x
    simp only [Category.assoc]
  lmap_rmap := by
    intros
    rfl

/-- The profunctor `hom(1, F) = A(-, F -) : Aᵒᵖ × B → Type` of a functor `F : B ⥤ A`. -/
def homL (F : B ⥤ A) : Prof A B where
  obj a b := a ⟶ F.obj b
  lmap f h := f ≫ h
  rmap g h := h ≫ F.map g
  lmap_id := by intros; simp
  lmap_comp := by intros; simp
  rmap_id := by intros; simp
  rmap_comp := by intros; simp
  lmap_rmap := by intros; simp

/-- The profunctor `hom(G, 1) = B(G -, -) : Aᵒᵖ × B → Type` of a functor `G : A ⥤ B`. -/
def homR (G : A ⥤ B) : Prof A B where
  obj a b := G.obj a ⟶ b
  lmap f h := G.map f ≫ h
  rmap g h := h ≫ g
  lmap_id := by intros; simp
  lmap_comp := by intros; simp
  rmap_id := by intros; simp
  rmap_comp := by intros; simp
  lmap_rmap := by intros; simp

end Defs

/-- There is a profunctor `P : Aᵒᵖ × B → Type`, isomorphic to no `hom(1, F)` and to
no `hom(G, 1)`, with `𝔏(P) ⊣ P` in the bicategory of profunctors. -/
theorem main :
    ∃ (X : Type) (_ : SmallCategory X) (Y : Type) (_ : SmallCategory Y) (P : Prof X Y),
      (¬ ∃ F : Y ⥤ X, Nonempty (ProfIso P (homL F))) ∧
      (¬ ∃ G : X ⥤ Y, Nonempty (ProfIso P (homR G))) ∧
      IsAdj (isbellL P) P := by
  sorry

end OMA.S_mo_259525
