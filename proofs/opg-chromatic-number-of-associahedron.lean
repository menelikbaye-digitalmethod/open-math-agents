import OMAStatements.S_opg_chromatic_number_of_associahedron

/-!
# Jane Tan's 12-colouring of binary tree rotations

The label and two parity statistics implement Theorem 2 of Jane Tan,
Associahedra are 12-colourable, arXiv:2611.05323v1.
-/

namespace AssocTan

abbrev Signal := Fin 3 × Bool × Bool × Bool
abbrev Colour := Fin 3 × Bool × Bool

def phase (s : Signal) (odd : Bool) : Bool :=
  if odd then s.2.2.2 else s.2.2.1

def shifted (highlight odd : Bool) : Bool :=
  if highlight then !odd else false

def newLabel (a b : Fin 3) : Fin 3 :=
  ⟨(7 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩

def nodeSignal (a b : Signal) : Signal :=
  let root := newLabel a.1 b.1
  let left := a.1 == root
  let right := b.1 == root
  let phaseAt : Bool → Bool := fun odd =>
    Bool.xor (left && !odd)
      (Bool.xor (phase a (shifted left odd)) (phase b (shifted right odd)))
  (root, Bool.xor left (Bool.xor a.2.1 b.2.1), phaseAt false, phaseAt true)

def different (a b : Signal) : Bool :=
  (a.1 != b.1) || (a.2.1 != b.2.1) ||
    ((a.2.2.1 != b.2.2.1) && (a.2.2.2 != b.2.2.2))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem signal_flip : ∀ a b c : Signal,
    different (nodeSignal (nodeSignal a b) c) (nodeSignal a (nodeSignal b c)) = true := by
  decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem signal_left : ∀ a b c : Signal, different a b = true →
    different (nodeSignal a c) (nodeSignal b c) = true := by
  decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 30000 in
theorem signal_right : ∀ a b c : Signal, different a b = true →
    different (nodeSignal c a) (nodeSignal c b) = true := by
  decide

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def signal : Tree → Signal
  | .leaf => (0, false, false, false)
  | .node a b => nodeSignal (signal a) (signal b)

def colour (t : Tree) : Colour :=
  ((signal t).1, (signal t).2.1, (signal t).2.2.1)

inductive Rotation : Tree → Tree → Prop
  | flip (a b c : Tree) : Rotation (.node (.node a b) c) (.node a (.node b c))
  | left {a b : Tree} (h : Rotation a b) (c : Tree) : Rotation (.node a c) (.node b c)
  | right {a b : Tree} (h : Rotation a b) (c : Tree) : Rotation (.node c a) (.node c b)

theorem rotation_different {a b : Tree} (h : Rotation a b) : different (signal a) (signal b) = true := by
  induction h with
  | flip a b c => exact signal_flip (signal a) (signal b) (signal c)
  | left _ c ih => exact signal_left _ _ (signal c) ih
  | right _ c ih => exact signal_right _ _ (signal c) ih

theorem rotation_colour_ne {a b : Tree} (h : Rotation a b) : colour a ≠ colour b := by
  intro heq
  have hsig := rotation_different h
  have hlabel : (signal a).1 = (signal b).1 := congrArg (fun c : Colour => c.1) heq
  have hleft : (signal a).2.1 = (signal b).2.1 := congrArg (fun c : Colour => c.2.1) heq
  have heven : (signal a).2.2.1 = (signal b).2.2.1 := congrArg (fun c : Colour => c.2.2) heq
  simp [different, hlabel, hleft, heven] at hsig

theorem colour_card : Fintype.card Colour = 12 := by decide

end AssocTan

namespace AssocTan

def Overlap (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

theorem overlap_symm {a b c d : ℕ} : Overlap a b c d ↔ Overlap c d a b :=
  or_comm

structure IntervalFamily (n : ℕ) where
  mem : ℕ → ℕ → Prop
  bounds : ∀ {a b}, mem a b → a < b ∧ b < n
  unit : ∀ a, a + 1 < n → mem a (a+1)
  maximal : ∀ {a b}, a < b → b < n →
    (∀ c d, mem c d → ¬ Overlap a b c d) → mem a b
  compatible : ∀ {a b c d}, mem a b → mem c d → ¬ Overlap a b c d

namespace IntervalFamily

variable {n : ℕ}

noncomputable def choices (F : IntervalFamily n) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo a b).filter (F.mem a)

theorem mem_choices (F : IntervalFamily n) {a b c : ℕ} :
    c ∈ F.choices a b ↔ a < c ∧ c < b ∧ F.mem a c := by
  classical
  simp [choices, and_assoc]

noncomputable def split (F : IntervalFamily n) (a b : ℕ) : ℕ :=
  (F.choices a b).sup id

theorem le_split (F : IntervalFamily n) {a b c : ℕ} (hac : a < c) (hcb : c < b)
    (hc : F.mem a c) : c ≤ F.split a b :=
  Finset.le_sup (f := id) ((F.mem_choices).mpr ⟨hac,hcb,hc⟩)

theorem split_le (F : IntervalFamily n) {a b c : ℕ}
    (h : ∀ d, a < d → d < b → F.mem a d → d ≤ c) : F.split a b ≤ c := by
  apply Finset.sup_le
  intro d hd
  obtain ⟨hd₁,hd₂,hmem⟩ := F.mem_choices.mp hd
  exact h d hd₁ hd₂ hmem

theorem split_left (F : IntervalFamily n) {a b : ℕ} (hbr : b < n) (hwide : a + 1 < b) :
    a < F.split a b ∧ F.split a b < b ∧ F.mem a (F.split a b) := by
  have hmem : a+1 ∈ F.choices a b := F.mem_choices.mpr ⟨by omega, hwide, F.unit a (by omega)⟩
  obtain ⟨c,hc,heq⟩ := Finset.exists_mem_eq_sup (F.choices a b) ⟨a+1,hmem⟩ id
  unfold split
  rw [heq]
  exact F.mem_choices.mp hc

theorem split_right (F : IntervalFamily n) {a b : ℕ} (hF : F.mem a b) (hwide : a + 1 < b) :
    F.mem (F.split a b) b := by
  let m := F.split a b
  obtain ⟨_, hb⟩ := F.bounds hF
  obtain ⟨ha, hm, hl⟩ := F.split_left hb hwide
  apply F.maximal hm hb
  intro c d hcd hc
  change Overlap m b c d at hc
  rcases hc with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · exact F.compatible hF hcd (Or.inl ⟨by omega,h₂,h₃⟩)
  · rcases lt_trichotomy c a with hn | rfl | hn
    · exact F.compatible hF hcd (Or.inr ⟨hn,by omega,h₃⟩)
    · have e : d ≤ m := F.le_split (by omega) h₃ hcd
      omega
    · exact F.compatible hl hcd (Or.inl ⟨hn,h₁,h₂⟩)

theorem split_bounds (F : IntervalFamily n) {a b : ℕ} (hF : F.mem a b) (hwide : a+1 < b) :
    a < F.split a b ∧ F.split a b < b := by
  obtain ⟨ha,hb,_⟩ := F.split_left (F.bounds hF).2 hwide
  exact ⟨ha,hb⟩

noncomputable def tree (F : IntervalFamily n) (a b : ℕ) (h : F.mem a b) : Tree :=
  if hwide : a+1 < b then
    Tree.node (F.tree a (F.split a b) (F.split_left (F.bounds h).2 hwide).2.2)
      (F.tree (F.split a b) b (F.split_right h hwide))
  else Tree.leaf
termination_by b - a
decreasing_by
  · have h := F.split_bounds h hwide
    omega
  · have h := F.split_bounds h hwide
    omega

theorem tree_leaf (F : IntervalFamily n) {a b : ℕ} (h : F.mem a b) (hshort : ¬ a+1 < b) :
    F.tree a b h = Tree.leaf := by
  rw [tree, dif_neg hshort]

theorem tree_node (F : IntervalFamily n) {a b : ℕ} (h : F.mem a b) (hwide : a+1 < b) :
    F.tree a b h =
      Tree.node (F.tree a (F.split a b) (F.split_left (F.bounds h).2 hwide).2.2)
        (F.tree (F.split a b) b (F.split_right h hwide)) := by
  rw [tree, dif_pos hwide]

end IntervalFamily

end AssocTan

namespace AssocTan.IntervalFamily

variable {n : ℕ}

def WindowEq (F G : IntervalFamily n) (a b : ℕ) : Prop :=
  ∀ x y, a ≤ x → y ≤ b → (F.mem x y ↔ G.mem x y)

def SingleDifference (F G : IntervalFamily n) : Prop :=
  (∀ a b c d, F.mem a b → ¬ G.mem a b → F.mem c d → ¬ G.mem c d → (a,b) = (c,d)) ∧
  (∀ a b c d, G.mem a b → ¬ F.mem a b → G.mem c d → ¬ F.mem c d → (a,b) = (c,d))

theorem SingleDifference.symm {F G : IntervalFamily n} (h : SingleDifference F G) :
    SingleDifference G F :=
  ⟨h.2,h.1⟩

theorem tree_node_at (F : IntervalFamily n) {a b m : ℕ} (h : F.mem a b) (hw : a+1 < b)
    (hm : F.split a b = m) (hl : F.mem a m) (hr : F.mem m b) :
    F.tree a b h = Tree.node (F.tree a m hl) (F.tree m b hr) := by
  subst m
  exact F.tree_node h hw

theorem tree_eq_window (F G : IntervalFamily n) {a b : ℕ}
    (hF : F.mem a b) (hG : G.mem a b) (h : WindowEq F G a b) :
    F.tree a b hF = G.tree a b hG := by
  by_cases hw : a+1 < b
  · let m := F.split a b
    let k := G.split a b
    obtain ⟨ham,hmb,hFa⟩ := F.split_left (F.bounds hF).2 hw
    obtain ⟨hak,hkb,hGa⟩ := G.split_left (G.bounds hG).2 hw
    have hab : m = k := by
      apply le_antisymm
      · exact G.le_split ham hmb ((h a m le_rfl hmb.le).mp hFa)
      · exact F.le_split hak hkb ((h a k le_rfl hkb.le).mpr hGa)
    have hFb : F.mem m b := F.split_right hF hw
    have hGa' : G.mem a m := (h a m le_rfl hmb.le).mp hFa
    have hGb : G.mem m b := (h m b ham.le le_rfl).mp hFb
    rw [F.tree_node_at hF hw rfl hFa hFb, G.tree_node_at hG hw hab.symm hGa' hGb]
    have eL := tree_eq_window F G hFa hGa' fun x y hx hy => h x y hx (hy.trans hmb.le)
    have eR := tree_eq_window F G hFb hGb fun x y hx hy => h x y (ham.le.trans hx) hy
    rw [eL,eR]
  · rw [F.tree_leaf hF hw, G.tree_leaf hG hw]
termination_by b-a
decreasing_by
  all_goals omega

theorem cross_in_window (F : IntervalFamily n) {a b x y s t : ℕ}
    (hab : F.mem a b) (hst : F.mem s t) (hax : a ≤ x) (hyb : y ≤ b)
    (hcross : Overlap x y s t) : a ≤ s ∧ t ≤ b := by
  have hn := F.compatible hab hst
  unfold Overlap at *
  omega

theorem opposite_difference (F G : IntervalFamily n) {a b p q : ℕ}
    (hG : G.mem a b) (hap : a ≤ p) (hqb : q ≤ b)
    (hFp : F.mem p q) (hGp : ¬ G.mem p q) :
    ∃ s t, a ≤ s ∧ t ≤ b ∧ G.mem s t ∧ ¬ F.mem s t := by
  classical
  by_contra hn
  apply hGp
  obtain ⟨hp,hq⟩ := F.bounds hFp
  apply G.maximal hp hq
  intro s t hst hc
  obtain ⟨hs,ht⟩ := G.cross_in_window hG hst hap hqb hc
  exact hn ⟨s,t,hs,ht,hst,fun hFst => F.compatible hFp hFst hc⟩

theorem same_except (F G : IntervalFamily n) (h : SingleDifference F G)
    {a b c d x y : ℕ}
    (hF : F.mem a b) (hGab : ¬ G.mem a b) (hG : G.mem c d) (hFcd : ¬ F.mem c d)
    (hx : (x,y) ≠ (a,b)) (hy : (x,y) ≠ (c,d)) : F.mem x y ↔ G.mem x y := by
  classical
  constructor
  · intro he
    by_contra hn
    exact hx (h.1 x y a b he hn hF hGab)
  · intro he
    by_contra hn
    exact hy (h.2 x y c d he hn hG hFcd)

theorem agree_right_if_disagree_left (F G : IntervalFamily n) {a m b : ℕ}
    (h : SingleDifference F G) (hF : F.mem a m) (hG : G.mem a m)
    (hne : ¬ WindowEq F G a m) : WindowEq F G m b := by
  classical
  have hex : ∃ x y, a ≤ x ∧ y ≤ m ∧
      ((F.mem x y ∧ ¬ G.mem x y) ∨ (G.mem x y ∧ ¬ F.mem x y)) := by
    by_contra hnot
    apply hne
    intro x y hx hy
    have hh : ¬ ((F.mem x y ∧ ¬ G.mem x y) ∨ (G.mem x y ∧ ¬ F.mem x y)) :=
      fun e => hnot ⟨x,y,hx,hy,e⟩
    tauto
  obtain ⟨x,y,hax,hym,⟨hFx,hGx⟩ | ⟨hGx,hFx⟩⟩ := hex
  · obtain ⟨s,t,_,htm,hGs,hFs⟩ := F.opposite_difference G hG hax hym hFx hGx
    intro p q hp hq
    apply F.same_except G h hFx hGx hGs hFs
    · intro e
      have hxy := (F.bounds hFx).1
      simp only [Prod.mk.injEq] at e
      omega
    · intro e
      have hst := (G.bounds hGs).1
      simp only [Prod.mk.injEq] at e
      omega
  · obtain ⟨s,t,_,htm,hFs,hGs⟩ := G.opposite_difference F hF hax hym hGx hFx
    intro p q hp hq
    apply F.same_except G h hFs hGs hGx hFx
    · intro e
      have hst := (F.bounds hFs).1
      simp only [Prod.mk.injEq] at e
      omega
    · intro e
      have hxy := (G.bounds hGx).1
      simp only [Prod.mk.injEq] at e
      omega

theorem windows_glue (F G : IntervalFamily n) {a m b : ℕ}
    (hF : F.mem a b) (hG : G.mem a b) (hmF : F.mem a m) (hbF : F.mem m b)
    (hmG : G.mem a m) (hbG : G.mem m b) (hl : WindowEq F G a m) (hr : WindowEq F G m b) :
    WindowEq F G a b := by
  intro x y hx hy
  by_cases hyl : y ≤ m
  · exact hl x y hx hyl
  by_cases hxr : m ≤ x
  · exact hr x y hxr hy
  have only_full (D : IntervalFamily n) (hm : D.mem a m) (hb : D.mem m b)
      (h : D.mem x y) : x = a ∧ y = b := by
    constructor
    · by_contra hn
      exact D.compatible hm h (Or.inl ⟨by omega,by omega,by omega⟩)
    · by_contra hn
      exact D.compatible h hb (Or.inl ⟨by omega,by omega,by omega⟩)
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := only_full F hmF hbF h
    exact hG
  · intro h
    obtain ⟨rfl,rfl⟩ := only_full G hmG hbG h
    exact hF

end AssocTan.IntervalFamily

namespace AssocTan.IntervalFamily

variable {n : ℕ}

set_option maxHeartbeats 850000 in
theorem rotation_of_split_lt (F G : IntervalFamily n) {a b : ℕ}
    (h : SingleDifference F G) (hF : F.mem a b) (hG : G.mem a b) (hw : a+1 < b)
    (hlt : F.split a b < G.split a b) :
    Rotation (G.tree a b hG) (F.tree a b hF) := by
  classical
  let m := F.split a b
  let k := G.split a b
  obtain ⟨ham,hmb,hFa⟩ := F.split_left (F.bounds hF).2 hw
  obtain ⟨hak,hkb,hGa⟩ := G.split_left (G.bounds hG).2 hw
  have hmk : m < k := hlt
  have hFb : F.mem m b := F.split_right hF hw
  have hGb : G.mem k b := G.split_right hG hw
  have hcut : Overlap a k m b := Or.inl ⟨ham,hmk,hkb⟩
  have hnFa : ¬ F.mem a k := fun ha => F.compatible ha hFb hcut
  have hnGb : ¬ G.mem m b := fun hb => G.compatible hGa hb hcut
  have f_to_g (x y : ℕ) (hxy : F.mem x y) (hn : (x,y) ≠ (m,b)) : G.mem x y := by
    by_contra hnot
    exact hn (h.1 x y m b hxy hnot hFb hnGb)
  have g_to_f (x y : ℕ) (hxy : G.mem x y) (hn : (x,y) ≠ (a,k)) : F.mem x y := by
    by_contra hnot
    exact hn (h.2 x y a k hxy hnot hGa hnFa)
  have hFa' : G.mem a m := f_to_g a m hFa (by
    intro e
    simp only [Prod.mk.injEq] at e
    omega)
  have hGb' : F.mem k b := g_to_f k b hGb (by
    intro e
    simp only [Prod.mk.injEq] at e
    omega)
  have hmidF : F.mem m k := by
    apply F.maximal hmk (by have := (G.bounds hGa).2; omega)
    intro x y hxy he
    rcases he with ⟨hx,hkx,hy⟩ | ⟨hx,hm,hy⟩
    · have hGxy := f_to_g x y hxy (by
        intro e
        simp only [Prod.mk.injEq] at e
        omega)
      exact G.compatible hGa hGxy (Or.inl ⟨by omega,hkx,hy⟩)
    · exact F.compatible hxy hFb (Or.inl ⟨hx,hm,by omega⟩)
  have hmidG : G.mem m k := f_to_g m k hmidF (by
    intro e
    simp only [Prod.mk.injEq] at e
    omega)
  have hsplitF : F.split m b = k := by
    apply le_antisymm
    · apply F.split_le
      intro d hmd hdb hd
      by_contra! hkd
      have hGd := f_to_g m d hd (by
        intro e
        simp only [Prod.mk.injEq] at e
        omega)
      exact G.compatible hGa hGd (Or.inl ⟨ham,hmk,hkd⟩)
    · exact F.le_split hmk hkb hmidF
  have hsplitG : G.split a k = m := by
    apply le_antisymm
    · apply G.split_le
      intro d had hdk hd
      by_contra! hmd
      have hFd := g_to_f a d hd (by
        intro e
        simp only [Prod.mk.injEq] at e
        omega)
      exact F.compatible hFd hFb (Or.inl ⟨ham,hmd,by omega⟩)
    · exact G.le_split ham hmk hFa'
  have hwinU : WindowEq F G a m := by
    intro x y hax hym
    apply F.same_except G h hFb hnGb hGa hnFa
    all_goals
      intro e
      simp only [Prod.mk.injEq] at e
      omega
  have hwinV : WindowEq F G m k := by
    intro x y hmx hyk
    apply F.same_except G h hFb hnGb hGa hnFa
    all_goals
      intro e
      simp only [Prod.mk.injEq] at e
      omega
  have hwinW : WindowEq F G k b := by
    intro x y hkx hyb
    apply F.same_except G h hFb hnGb hGa hnFa
    all_goals
      intro e
      simp only [Prod.mk.injEq] at e
      omega
  rw [F.tree_node_at hF hw rfl hFa hFb, G.tree_node_at hG hw rfl hGa hGb]
  rw [F.tree_node_at hFb (by omega) hsplitF hmidF hGb',
    G.tree_node_at hGa (by omega) hsplitG hFa' hmidG]
  rw [F.tree_eq_window G hFa hFa' hwinU, F.tree_eq_window G hmidF hmidG hwinV,
    F.tree_eq_window G hGb' hGb hwinW]
  exact Rotation.flip _ _ _

def EitherRotation (a b : Tree) : Prop := Rotation a b ∨ Rotation b a

theorem EitherRotation.left {a b : Tree} (h : EitherRotation a b) (c : Tree) :
    EitherRotation (Tree.node a c) (Tree.node b c) :=
  h.imp (fun e => Rotation.left e c) (fun e => Rotation.left e c)

theorem EitherRotation.right {a b : Tree} (h : EitherRotation a b) (c : Tree) :
    EitherRotation (Tree.node c a) (Tree.node c b) :=
  h.imp (fun e => Rotation.right e c) (fun e => Rotation.right e c)

set_option maxHeartbeats 850000 in
theorem rotate_of_discrepancy (F G : IntervalFamily n) {a b : ℕ}
    (h : SingleDifference F G) (hF : F.mem a b) (hG : G.mem a b)
    (hne : ¬ WindowEq F G a b) : EitherRotation (F.tree a b hF) (G.tree a b hG) := by
  classical
  by_cases hw : a+1 < b
  · let m := F.split a b
    let k := G.split a b
    rcases lt_trichotomy m k with hlt | heq | hgt
    · exact Or.inr (F.rotation_of_split_lt G h hF hG hw hlt)
    · obtain ⟨ham,hmb,hFa⟩ := F.split_left (F.bounds hF).2 hw
      have hFb : F.mem m b := F.split_right hF hw
      have hGa : G.mem a m := by
        rw [heq]
        exact (G.split_left (G.bounds hG).2 hw).2.2
      have hGb : G.mem m b := by
        rw [heq]
        exact G.split_right hG hw
      rw [F.tree_node_at hF hw rfl hFa hFb, G.tree_node_at hG hw heq.symm hGa hGb]
      by_cases hwin : WindowEq F G a m
      · have hdiff : ¬ WindowEq F G m b := fun hwin' =>
          hne (F.windows_glue G hF hG hFa hFb hGa hGb hwin hwin')
        rw [F.tree_eq_window G hFa hGa hwin]
        exact (rotate_of_discrepancy F G h hFb hGb hdiff).right _
      · have hwin' := F.agree_right_if_disagree_left G (b := b) h hFa hGa hwin
        rw [F.tree_eq_window G hFb hGb hwin']
        exact (rotate_of_discrepancy F G h hFa hGa hwin).left _
    · exact Or.inl (G.rotation_of_split_lt F h.symm hG hF hw hgt)
  · exfalso
    apply hne
    intro x y hx hy
    constructor
    · intro hm
      have hxy := (F.bounds hm).1
      have hxa : x = a := by omega
      have hyb : y = b := by omega
      rwa [hxa,hyb]
    · intro hm
      have hxy := (G.bounds hm).1
      have hxa : x = a := by omega
      have hyb : y = b := by omega
      rwa [hxa,hyb]
termination_by b-a
decreasing_by
  all_goals omega

end AssocTan.IntervalFamily

namespace AssocTan

open OMA.S_opg_chromatic_number_of_associahedron

abbrev PolygonTriangulation (n : ℕ) := {T : Finset (Fin n × Fin n) // IsTriangulation T}

def EdgeMem {n : ℕ} (T : PolygonTriangulation n) (a b : ℕ) : Prop :=
  ∃ ha : a < n, ∃ hb : b < n, a < b ∧
    (a+1 = b ∨ (a = 0 ∧ b+1 = n) ∨ (⟨a, ha⟩, ⟨b,hb⟩) ∈ T.val)

theorem edgeMem_diag {n : ℕ} {T : PolygonTriangulation n} {e : Fin n × Fin n}
    (he : e ∈ T.val) : EdgeMem T e.1.val e.2.val := by
  have hd := T.property.1 e he
  exact ⟨e.1.isLt, e.2.isLt, by unfold IsDiagonal at hd; omega, Or.inr (Or.inr he)⟩

theorem edgeMem_diag_iff {n : ℕ} {T : PolygonTriangulation n} {e : Fin n × Fin n}
    (h : IsDiagonal e) : EdgeMem T e.1.val e.2.val ↔ e ∈ T.val := by
  constructor
  · rintro ⟨ha, hb, hab, hunit | houter | hmem⟩
    · unfold IsDiagonal at h
      omega
    · exact False.elim (h.2 houter)
    · exact hmem
  · exact edgeMem_diag

def polygonFamily {n : ℕ} (T : PolygonTriangulation n) : IntervalFamily n where
  mem := EdgeMem T
  bounds h := by obtain ⟨_, hb, hab, _⟩ := h; exact ⟨hab,hb⟩
  unit a ha :=
    ⟨by omega, ha, by omega, Or.inl rfl⟩
  maximal := by
    intro a b hab hb hnc
    have ha : a < n := by omega
    refine ⟨ha,hb,hab,?_⟩
    by_cases hunit : a+1 = b
    · exact Or.inl hunit
    by_cases houter : a = 0 ∧ b+1 = n
    · exact Or.inr (Or.inl houter)
    right
    right
    let e : Fin n × Fin n := (⟨a,ha⟩,⟨b,hb⟩)
    change e ∈ T.val
    by_contra hem
    have hed : IsDiagonal e := ⟨by change a+2 ≤ b; omega, houter⟩
    obtain ⟨f,hf,hcross⟩ := T.property.2.2 e hed hem
    exact hnc f.1.val f.2.val (edgeMem_diag hf) hcross
  compatible := by
    intro a b c d hab hcd hx
    obtain ⟨ha,hb,hab,h₁ | h₂ | h₃⟩ := hab
    · unfold Overlap at hx
      omega
    · unfold Overlap at hx
      rcases hcd with ⟨_, hd', _, _⟩
      omega
    obtain ⟨hc,hd,hcd,h₁ | h₂ | h₄⟩ := hcd
    · unfold Overlap at hx
      omega
    · unfold Overlap at hx
      omega
    exact T.property.2.1 _ h₃ _ h₄ hx

end AssocTan

namespace AssocTan

open OMA.S_opg_chromatic_number_of_associahedron

private theorem lost_edge {n : ℕ} {T U : PolygonTriangulation n} {a b : ℕ}
    (hT : EdgeMem T a b) (hU : ¬ EdgeMem U a b) :
    ∃ e ∈ T.val \ U.val, e.1.val = a ∧ e.2.val = b := by
  obtain ⟨ha,hb,hab, hunit | houter | hd⟩ := hT
  · exact False.elim (hU ⟨ha,hb,hab,Or.inl hunit⟩)
  · exact False.elim (hU ⟨ha,hb,hab,Or.inr (Or.inl houter)⟩)
  let e : Fin n × Fin n := (⟨a,ha⟩,⟨b,hb⟩)
  have he : e ∈ T.val \ U.val := by
    apply Finset.mem_sdiff.mpr
    exact ⟨hd,fun hu => hU (edgeMem_diag hu)⟩
  exact ⟨e,he,rfl,rfl⟩

private theorem only_loss {n : ℕ} {T U : PolygonTriangulation n}
    (hcard : (T.val \ U.val).card = 1) :
    ∀ a b c d, EdgeMem T a b → ¬ EdgeMem U a b →
      EdgeMem T c d → ¬ EdgeMem U c d → (a,b) = (c,d) := by
  intro a b c d hTa hUa hTc hUc
  obtain ⟨e,he,ha,hb⟩ := lost_edge hTa hUa
  obtain ⟨f,hf,hc,hd⟩ := lost_edge hTc hUc
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hcard
  have hex : e = x := Finset.mem_singleton.mp (hx ▸ he)
  have hfx : f = x := Finset.mem_singleton.mp (hx ▸ hf)
  have hef : e = f := hex.trans hfx.symm
  exact Prod.ext (ha.symm.trans ((congrArg (fun p : Fin n × Fin n => p.1.val) hef).trans hc))
    (hb.symm.trans ((congrArg (fun p : Fin n × Fin n => p.2.val) hef).trans hd))

theorem polygon_step {n : ℕ} {T U : PolygonTriangulation n}
    (h : (flipGraph n).Adj T U) :
    IntervalFamily.SingleDifference (polygonFamily T) (polygonFamily U) ∧
      ¬ IntervalFamily.WindowEq (polygonFamily T) (polygonFamily U) 0 (n-1) := by
  have hr := (SimpleGraph.fromRel_adj _ T U).mp h
  have hcards : (T.val \ U.val).card = 1 ∧ (U.val \ T.val).card = 1 := by
    rcases hr.2 with h₁ | h₂
    · exact h₁
    · exact ⟨h₂.2,h₂.1⟩
  refine ⟨⟨only_loss hcards.1, only_loss hcards.2⟩,?_⟩
  intro hW
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hcards.1
  have hd : e ∈ T.val \ U.val := by rw [he]; simp
  obtain ⟨ht,hu⟩ := Finset.mem_sdiff.mp hd
  have hb : e.2.val ≤ n-1 := by have := e.2.isLt; omega
  have hf := (hW e.1.val e.2.val (Nat.zero_le _) hb).mp (edgeMem_diag ht)
  exact hu ((edgeMem_diag_iff (T.property.1 e ht)).mp hf)

theorem polygon_root {n : ℕ} (T : PolygonTriangulation n) (hn : 2 ≤ n) :
    (polygonFamily T).mem 0 (n-1) :=
  ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩

end AssocTan

namespace AssocTan

open OMA.S_opg_chromatic_number_of_associahedron

private theorem smallPolygon_no_diag {n : ℕ} (hn : n < 2) (T : PolygonTriangulation n) :
    T.val = ∅ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  have h := (T.property.1 d hd).1
  have hb := d.2.isLt
  omega

theorem flipGraph_twelve_colorable (n : ℕ) : (flipGraph n).Colorable 12 := by
  classical
  by_cases hn : 2 ≤ n
  · let e : Colour ≃ Fin 12 := Fintype.equivFinOfCardEq colour_card
    let t : PolygonTriangulation n → Tree := fun T =>
      (polygonFamily T).tree 0 (n-1) (polygon_root T hn)
    refine ⟨SimpleGraph.Coloring.mk (fun T => e (colour (t T))) ?_⟩
    intro T U hTU he
    have eq := e.injective he
    obtain ⟨hd, hnwin⟩ := polygon_step hTU
    obtain hr | hr := (polygonFamily T).rotate_of_discrepancy (polygonFamily U)
      hd (polygon_root T hn) (polygon_root U hn) hnwin
    · exact rotation_colour_ne hr eq
    · exact rotation_colour_ne hr eq.symm
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro T U hTU
    have heTU : T = U :=
      Subtype.ext ((smallPolygon_no_diag (by omega) T).trans (smallPolygon_no_diag (by omega) U).symm)
    exact False.elim (hTU.ne heTU)

end AssocTan

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_chromatic_number_of_associahedron.main) := by
  intro h
  obtain ⟨n,hn⟩ := h 12
  exact (not_lt_of_ge (AssocTan.flipGraph_twelve_colorable n).chromaticNumber_le) hn
