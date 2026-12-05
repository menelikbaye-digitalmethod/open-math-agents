import OMAStatements.S_mo_333081

universe u v

namespace MinorGrowth

open SimpleGraph OMA.S_mo_333081

structure Model {X Y : Type u} (H : SimpleGraph X) (G : SimpleGraph Y) where
  branch : X → Set Y
  connected : ∀ v, (G.induce (branch v)).Connected
  disjoint : Pairwise (fun v w => Disjoint (branch v) (branch w))
  edge : ∀ {v w}, H.Adj v w → ∃ x ∈ branch v, ∃ y ∈ branch w, G.Adj x y

variable {X Y Z : Type u} {F : SimpleGraph X} {G : SimpleGraph Y} {H : SimpleGraph Z}

theorem Model.minor (M : Model F G) : IsMinor F G := by
  refine ⟨M.branch, M.connected, M.disjoint, ?_⟩
  intro v w he
  exact M.edge he

theorem exists_model (h : IsMinor F G) : Nonempty (Model F G) := by
  obtain ⟨B, hc, hd, he⟩ := h
  exact ⟨⟨B, hc, hd, fun h => he h⟩⟩

theorem Model.branch_nonempty (M : Model F G) (v : X) : (M.branch v).Nonempty := by
  obtain ⟨x, hx⟩ := (M.connected v).nonempty
  exact ⟨x, hx⟩

theorem connected_from {a : X} (reach : ∀ b, F.Reachable a b) : F.Connected := by
  letI : Nonempty X := ⟨a⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

def Model.reindex (M : Model F G) {W : Type u} {K : SimpleGraph W} (f : W → X)
    (hf : Function.Injective f) (he : ∀ {a b}, K.Adj a b → F.Adj (f a) (f b)) :
    Model K G where
  branch := fun a => M.branch (f a)
  connected a := M.connected (f a)
  disjoint := fun _ _ hab => M.disjoint (fun h => hab (hf h))
  edge h := M.edge (he h)

def Model.ofEmbedding (f : X → Y) (hf : Function.Injective f)
    (he : ∀ {a b}, F.Adj a b → G.Adj (f a) (f b)) : Model F G where
  branch a := {f a}
  connected a := by
    letI : Nonempty ({f a} : Set Y) := ⟨⟨f a, rfl⟩⟩
    refine ⟨?_⟩
    intro x y
    have hx : x.val = f a := x.property
    have hy : y.val = f a := y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst y
    exact Reachable.rfl
  disjoint := fun a b hab => by
    apply Set.disjoint_left.mpr
    intro z hza hzb
    exact hab (hf (hza.symm.trans hzb))
  edge h := ⟨_, rfl, _, rfl, he h⟩

theorem Model.pullback (M : Model F H) (f : Y → Z) (hf : Function.Injective f)
    (reflect : ∀ {a b}, H.Adj (f a) (f b) → G.Adj a b)
    (inside : ∀ v, M.branch v ⊆ Set.range f) : IsMinor F G := by
  classical
  let B : X → Set Y := fun v => f ⁻¹' M.branch v
  have surj (v : X) : ∀ z : M.branch v, ∃ y : B v, f y.1 = z.1 := by
    intro z
    obtain ⟨y, hy⟩ := inside v z.2
    exact ⟨⟨y, by show f y ∈ M.branch v; rw [hy]; exact z.2⟩, hy⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v
    let pull : M.branch v → B v := fun z => (surj v z).choose
    have law (z : M.branch v) : f (pull z).1 = z.1 := (surj v z).choose_spec
    let hom : H.induce (M.branch v) →g G.induce (B v) :=
      ⟨pull, by
        intro a b hab
        apply reflect
        change H.Adj (f (pull a).1) (f (pull b).1)
        rw [law, law]
        exact hab⟩
    refine (M.connected v).map hom ?_
    intro y
    let z : M.branch v := ⟨f y.1, y.2⟩
    exact ⟨z, Subtype.ext (hf (law z))⟩
  · intro v w hvw
    exact Set.disjoint_left.mpr (fun _ hv hw => Set.disjoint_left.mp (M.disjoint hvw) hv hw)
  · intro v w hvw
    obtain ⟨a, ha, b, hb, hab⟩ := M.edge hvw
    obtain ⟨x, hx⟩ := inside v ha
    obtain ⟨y, hy⟩ := inside w hb
    exact ⟨x, by change f x ∈ M.branch v; rwa [hx],
      y, by change f y ∈ M.branch w; rwa [hy], reflect (by rwa [hx, hy])⟩

theorem reachable_map {a b : X} {f : X → Y}
    (step : ∀ {v w}, F.Adj v w → G.Reachable (f v) (f w)) (h : F.Reachable a b) :
    G.Reachable (f a) (f b) := by
  have p := (F.reachable_iff_reflTransGen a b).mp h
  clear h
  induction p with
  | refl => exact Reachable.rfl
  | tail _ hab ih => exact ih.trans (step hab)

theorem reachable_inclusion {S T : Set Y} (h : S ⊆ T) {a b : S}
    (p : (G.induce S).Reachable a b) :
    (G.induce T).Reachable ⟨a.1, h a.2⟩ ⟨b.1, h b.2⟩ := by
  let f : G.induce S →g G.induce T := ⟨fun z => ⟨z.1, h z.2⟩, fun q => q⟩
  exact p.map f

def Contact (G : SimpleGraph Y) (A B : Set Y) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

theorem contact_mono {A A' B B' : Set Y} (ha : A ⊆ A') (hb : B ⊆ B')
    (h : Contact G A B) : Contact G A' B' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, ha hx, y, hb hy, hxy⟩

def expand (B : Y → Set Z) (S : Set Y) : Set Z :=
  {z | ∃ y ∈ S, z ∈ B y}

theorem subset_expand (B : Y → Set Z) {S : Set Y} {y : Y} (hy : y ∈ S) :
    B y ⊆ expand B S := fun _ hz => ⟨y, hy, hz⟩

theorem Model.expand_connected (M : Model G H) {S : Set Y}
    (hc : (G.induce S).Connected) : (H.induce (expand M.branch S)).Connected := by
  classical
  let T := expand M.branch S
  let rep (v : S) : M.branch v.1 := Classical.choice (M.connected v.1).nonempty
  let f (v : S) : T := ⟨(rep v).1, subset_expand M.branch v.2 (rep v).2⟩
  have internal (v : S) (a b : M.branch v.1) :
      (H.induce T).Reachable ⟨a.1, subset_expand M.branch v.2 a.2⟩
        ⟨b.1, subset_expand M.branch v.2 b.2⟩ :=
    reachable_inclusion (subset_expand M.branch v.2) ((M.connected v.1).preconnected a b)
  letI : Nonempty T := ⟨f (Classical.choice hc.nonempty)⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨av, ha, h'a⟩ := a.2
  obtain ⟨bv, hb, h'b⟩ := b.2
  have step {v w : S} (e : (G.induce S).Adj v w) : (H.induce T).Reachable (f v) (f w) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := M.edge e
    have mid : (H.induce T).Adj ⟨x, subset_expand M.branch v.2 hx⟩
        ⟨y, subset_expand M.branch w.2 hy⟩ := hxy
    exact (internal v (rep v) ⟨x, hx⟩).trans
      (mid.reachable.trans (internal w ⟨y, hy⟩ (rep w)))
  exact (internal ⟨av, ha⟩ ⟨a.1, h'a⟩ (rep ⟨av, ha⟩)).trans
    ((reachable_map (@step) (hc.preconnected ⟨av, ha⟩ ⟨bv, hb⟩)).trans
      (internal ⟨bv, hb⟩ (rep ⟨bv, hb⟩) ⟨b.1, h'b⟩))

def Model.comp (A : Model F G) (B : Model G H) : Model F H where
  branch v := expand B.branch (A.branch v)
  connected v := B.expand_connected (A.connected v)
  disjoint v w hvw := by
    apply Set.disjoint_left.mpr
    rintro t ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
    by_cases hxy : x = y
    · subst y
      exact Set.disjoint_left.mp (A.disjoint hvw) hx hy
    · exact Set.disjoint_left.mp (B.disjoint hxy) hxt hyt
  edge e := by
    obtain ⟨x, hx, y, hy, hxy⟩ := A.edge e
    exact contact_mono (subset_expand B.branch hx) (subset_expand B.branch hy) (B.edge hxy)

theorem eq_of_walk {L : Sort v} (label : X → L) {a b : X}
    (stable : ∀ {x y}, F.Adj x y → label x = label y)
    (h : Relation.ReflTransGen F.Adj a b) : label a = label b := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (stable he)

theorem same_on_connected {T : Set Y} (hc : (G.induce T).Connected) {L : Sort v}
    (label : Y → L)
    (stable : ∀ {a b}, a ∈ T → b ∈ T → G.Adj a b → label a = label b)
    {a b : Y} (ha : a ∈ T) (hb : b ∈ T) : label a = label b :=
  eq_of_walk (fun z : T => label z.1) (fun {x y} he => stable x.2 y.2 he)
    (((G.induce T).reachable_iff_reflTransGen _ _).mp (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩))

theorem Model.uniform (M : Model F G) {S : Set X} (hc : (F.induce S).Connected)
    {L : Sort v} (label : Y → L)
    (stable : ∀ {a b}, a ∈ expand M.branch S → b ∈ expand M.branch S →
      G.Adj a b → label a = label b)
    {a b : Y} (ha : a ∈ expand M.branch S) (hb : b ∈ expand M.branch S) :
    label a = label b :=
  same_on_connected (M.expand_connected hc) label (fun hx hy he => stable hx hy he) ha hb

end MinorGrowth

namespace MinorGrowth

open SimpleGraph OMA.S_mo_333081

variable {X : Type u} (G : SimpleGraph X)

def coneAdj : Option X → Option X → Prop
  | none, none => False
  | some a, some b => G.Adj a b
  | _, _ => True

def cone : SimpleGraph (Option X) where
  Adj := coneAdj G
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> try exact h
    exact h.symm⟩
  loopless := ⟨by
    intro a
    cases a with
    | none => exact id
    | some a => exact G.loopless.irrefl a⟩

theorem cone_connected : (cone G).Connected := by
  apply connected_from (a := none)
  intro a
  cases a with
  | none => exact Reachable.rfl
  | some a => exact Adj.reachable (show (cone G).Adj none (some a) from trivial)

theorem some_minor_cone : IsMinor G (cone G) :=
  (Model.ofEmbedding (F := G) (G := cone G) some (Option.some_injective X) (fun h => h)).minor

variable {G}

noncomputable def residual (M : Model (cone G) G) : ℕ → Model G G
  | 0 => Model.ofEmbedding id Function.injective_id (fun h => h)
  | n + 1 => (M.reindex (K := G) some (Option.some_injective X) (fun h => h)).comp (residual M n)

noncomputable def layer (M : Model (cone G) G) (n : ℕ) : Model (cone G) G :=
  M.comp (residual M n)

def liftNat (n : ℕ) : ULift.{u} ℕ := ⟨n⟩

theorem complete_minor_of_cone (M : Model (cone G) G) :
    IsMinor (⊤ : SimpleGraph (ULift.{u} ℕ)) G := by
  classical
  let R := residual M
  let H n := (layer M n).branch none
  have initial (m : ℕ) (x : X) :
      Disjoint (H m) ((R (m + 1)).branch x) ∧ Contact G (H m) ((R (m + 1)).branch x) :=
    ⟨(layer M m).disjoint (show (none : Option X) ≠ some x from nofun),
      (layer M m).edge (show (cone G).Adj none (some x) from trivial)⟩
  have persist (m n : ℕ) (hmn : m < n) (x : X) :
      Disjoint (H m) ((R n).branch x) ∧ Contact G (H m) ((R n).branch x) := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      by_cases hm : m < n
      · change Disjoint (H m) (expand (R n).branch (M.branch (some x))) ∧
           Contact G (H m) (expand (R n).branch (M.branch (some x)))
        refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
        · rintro t ht ⟨v, _, hv⟩
          exact Set.disjoint_left.mp (ih hm v).1 ht hv
        · obtain ⟨v, hv⟩ := M.branch_nonempty (some x)
          exact contact_mono (fun _ h => h) (subset_expand _ hv) (ih hm v).2
      · have h : m = n := by omega
        subst n
        exact initial m x
  have later {m n : ℕ} (hmn : m < n) :
      Disjoint (H m) (H n) ∧ Contact G (H m) (H n) := by
    change Disjoint (H m) (expand (R n).branch (M.branch none)) ∧
      Contact G (H m) (expand (R n).branch (M.branch none))
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro t ht ⟨v, _, hv⟩
      exact Set.disjoint_left.mp (persist m n hmn v).1 ht hv
    · obtain ⟨v, hv⟩ := M.branch_nonempty none
      exact contact_mono (fun _ h => h) (subset_expand _ hv) (persist m n hmn v).2
  have lift_inj : Function.Injective (fun n : ULift.{u} ℕ => n.down) := by
    intro m n h
    cases m
    cases n
    cases h
    rfl
  refine ⟨fun n => H n.down, fun n => (layer M n.down).connected none, ?_, ?_⟩
  · intro m n h
    have hmn : m.down ≠ n.down := fun hh => h (lift_inj hh)
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (later h).1
    · exact (later h).1.symm
  · intro m n he
    have hmn : m.down ≠ n.down := fun hh => he.ne (lift_inj hh)
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (later h).2
    · obtain ⟨x, hx, y, hy, e⟩ := (later h).2
      exact ⟨y, hy, x, hx, e.symm⟩

theorem cone_not_minor_of_not_minor {Y : Type u} {F : SimpleGraph Y} [Countable Y]
    (h : ¬ IsMinor F G) : ¬ IsMinor (cone G) G := by
  intro hg
  obtain ⟨M⟩ := exists_model hg
  obtain ⟨clique⟩ := exists_model (complete_minor_of_cone M)
  have hcount : Cardinal.mk Y ≤ Cardinal.mk (ULift.{u} ℕ) := by
    rw [Cardinal.mk_eq_aleph0 (ULift.{u} ℕ)]
    exact Cardinal.mk_le_aleph0
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hcount
  let A : Model F (⊤ : SimpleGraph (ULift.{u} ℕ)) :=
    Model.ofEmbedding f f.injective (fun e => fun eq => e.ne (f.injective eq))
  exact h (A.comp clique).minor

end MinorGrowth

namespace MinorGrowth

open SimpleGraph OMA.S_mo_333081

abbrev Tag := Bool × Fin 4
abbrev Joined (X Z : Type u) := Bool ⊕ (X ⊕ (Tag × Option Z))

def hub {X Z : Type u} (b : Bool) : Joined X Z := .inl b
def core {X Z : Type u} (x : X) : Joined X Z := .inr (.inl x)
def copyVertex {X Z : Type u} (t : Tag) (z : Option Z) : Joined X Z := .inr (.inr (t, z))

variable {X Y Z : Type u} {F : SimpleGraph X} {G : SimpleGraph Y} {K : SimpleGraph Z}

def joinedAdj (G : SimpleGraph Y) (K : SimpleGraph Z) : Joined Y Z → Joined Y Z → Prop
  | .inl a, .inl b => a ≠ b
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl a, .inr (.inr (t, z)) => a = t.1 ∧ z = none
  | .inr (.inr (t, z)), .inl a => a = t.1 ∧ z = none
  | .inr (.inl v), .inr (.inl w) => G.Adj v w
  | .inr (.inr (s, v)), .inr (.inr (t, w)) => s = t ∧ (cone K).Adj v w
  | _, _ => False

def joined (G : SimpleGraph Y) (K : SimpleGraph Z) : SimpleGraph (Joined Y Z) where
  Adj := joinedAdj G K
  symm := ⟨by
    rintro (a | a | ⟨s, v⟩) (b | b | ⟨t, w⟩) h <;> try exact h
    · exact Ne.symm h
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | a | ⟨s, v⟩)
    · exact fun h => h rfl
    · exact G.loopless.irrefl a
    · exact fun h => (cone K).loopless.irrefl v h.2⟩

theorem hub_ne_core (b : Bool) (x : X) : (hub b : Joined X Z) ≠ core x := nofun
theorem core_injective : Function.Injective (core : X → Joined X Z) := by
  intro _ _ h
  exact Sum.inl.inj (Sum.inr.inj h)
theorem copy_injective (t : Tag) : Function.Injective (copyVertex t : Option Z → Joined X Z) := by
  intro _ _ h
  exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))

theorem joined_connected (G : SimpleGraph Y) (K : SimpleGraph Z) : (joined G K).Connected := by
  apply connected_from (a := hub false)
  have r (b : Bool) : (joined G K).Reachable (hub false) (hub b) := by
    cases b
    · exact Reachable.rfl
    · exact Adj.reachable (show (joined G K).Adj (hub false) (hub true) from Bool.noConfusion)
  rintro (a | a | ⟨t, v⟩)
  · exact r a
  · exact Adj.reachable (show (joined G K).Adj (hub false) (core a) from trivial)
  · have atRoot : (joined G K).Adj (hub t.1) (copyVertex t none) := ⟨rfl, rfl⟩
    have across : (joined G K).Reachable (copyVertex t none) (copyVertex t v) :=
      reachable_map (f := copyVertex t)
        (fun h => Adj.reachable (show (joined G K).Adj _ _ from ⟨rfl, h⟩))
        ((cone_connected K).preconnected none v)
    exact (r t.1).trans (atRoot.reachable.trans across)

def region {Y Z : Type u} : Joined Y Z → Option Tag
  | .inr (.inr (t, _)) => some t
  | _ => none

theorem region_stable {a b : Joined Y Z} (ha : ∀ i, a ≠ hub i) (hb : ∀ i, b ≠ hub i)
    (h : (joined G K).Adj a b) : region a = region b := by
  rcases a with i | a | ⟨s, v⟩
  · exact (ha i rfl).elim
  all_goals
    rcases b with i | b | ⟨t, w⟩
    · exact (hb i rfl).elim
    all_goals
      first | rfl | exact h.elim | exact congrArg some h.1

theorem copy_connected (G : SimpleGraph Y) (K : SimpleGraph Z) (t : Tag) :
    ((joined G K).induce (Set.range (copyVertex t))).Connected := by
  let f : cone K →g (joined G K).induce (Set.range (copyVertex t)) :=
    ⟨fun z => ⟨copyVertex t z, ⟨z, rfl⟩⟩, fun h => ⟨rfl, h⟩⟩
  apply (cone_connected K).map f
  rintro ⟨w, ⟨z, rfl⟩⟩
  exact ⟨z, rfl⟩

theorem avoid_three {W : Type u} (A : Fin 4 → Set W) (hd : Pairwise (fun i j =>
    Disjoint (A i) (A j))) (x y z : W) :
    ∃ i, x ∉ A i ∧ y ∉ A i ∧ z ∉ A i := by
  classical
  let bad (w : W) := (Finset.univ : Finset (Fin 4)).filter (fun i => w ∈ A i)
  have one (w : W) : (bad w).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra h
    exact Set.disjoint_left.mp (hd h) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let U := bad x ∪ bad y ∪ bad z
  have hU : U.card ≤ 3 := by
    have h₁ := Finset.card_union_le (bad x ∪ bad y) (bad z)
    have h₂ := Finset.card_union_le (bad x) (bad y)
    have h₃ := one x
    have h₄ := one y
    have h₅ := one z
    change (bad x ∪ bad y ∪ bad z).card ≤ 3
    omega
  have hlt : U.card < (Finset.univ : Finset (Fin 4)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, ?_⟩
  simpa [U, bad, not_or] using hi

theorem hub_maps_to_hub
    (M : Model (joined F K) (joined G K)) (noCore : ¬ IsMinor (cone K) G)
    (noMarker : ¬ IsMinor (cone K) K) (b : Bool) :
    ∃ c, (hub c : Joined Y Z) ∈ M.branch (hub b) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := M.branch_nonempty (hub b)
  let A (i : Fin 4) := expand M.branch (Set.range (copyVertex (b, i)))
  have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro w ⟨_, ⟨r, rfl⟩, hr⟩ ⟨_, ⟨s, rfl⟩, hs⟩
    have hne : (copyVertex (b, i) r : Joined X Z) ≠ copyVertex (b, j) s := by
      intro he
      exact hij (congrArg (fun p : Tag × Option Z => p.1.2)
        (Sum.inr.inj (Sum.inr.inj he)))
    exact Set.disjoint_left.mp (M.disjoint hne) hr hs
  have fits (extra : Joined Y Z) :
      ∃ i, extra ∉ A i ∧ (∀ j, hub j ∉ A i) ∧ ∀ w ∈ A i, region w = region q := by
    obtain ⟨i, hi₀, hi₁, hextra⟩ := avoid_three A hdisj (hub false) (hub true) extra
    have avoidA {w : Joined Y Z} (hw : w ∈ A i) (j : Bool) : w ≠ hub j := by
      intro he
      subst w
      cases j
      · exact hi₀ hw
      · exact hi₁ hw
    have avoidHub {w : Joined Y Z} (hw : w ∈ M.branch (hub b)) (j : Bool) :
        w ≠ hub j := by
      intro he
      subst w
      exact h j hw
    obtain ⟨p, hp, r, hr, he⟩ := M.edge
      (show (joined F K).Adj (hub b) (copyVertex (b, i) none) from ⟨rfl, rfl⟩)
    have hr' : r ∈ A i := ⟨_, ⟨none, rfl⟩, hr⟩
    have pr := region_stable (avoidHub hp) (avoidA hr') he
    have pq := same_on_connected (M.connected (hub b)) region
      (fun ha hb hed => region_stable (avoidHub ha) (avoidHub hb) hed) hp hq
    refine ⟨i, hextra, fun j => by cases j <;> assumption, fun w hw => ?_⟩
    have wr := M.uniform (copy_connected F K (b, i)) region
      (fun ha hb hed => region_stable (avoidA ha) (avoidA hb) hed) hw hr'
    exact wr.trans (pr.symm.trans pq)
  have extract (i : Fin 4) {W : Type u} {H : SimpleGraph W} (f : W → Joined Y Z)
      (hf : Function.Injective f)
      (he : ∀ {v w}, (joined G K).Adj (f v) (f w) → H.Adj v w)
      (inc : A i ⊆ Set.range f) : IsMinor (cone K) H := by
    apply (M.reindex (K := cone K) (copyVertex (b, i)) (copy_injective _)
      (fun h => ⟨rfl, h⟩)).pullback f hf he
    exact fun x w hw => inc ⟨_, ⟨x, rfl⟩, hw⟩
  rcases q with q | q | ⟨t, q⟩
  · exact h q hq
  · obtain ⟨i, _, hav, hi⟩ := fits (hub false)
    apply noCore (extract i core core_injective (fun h => h) ?_)
    intro w hw
    have reg := hi w hw
    rcases w with c | w | ⟨t, z⟩
    · exact (hav c hw).elim
    · exact ⟨w, rfl⟩
    · cases reg
  · obtain ⟨i, hextra, _, hi⟩ := fits (copyVertex t none)
    let f : Z → Joined Y Z := fun v => copyVertex t (some v)
    have hf : Function.Injective f := fun _ _ he => Option.some.inj (copy_injective t he)
    apply noMarker (extract i f hf (fun he => he.2) ?_)
    intro w hw
    have reg := hi w hw
    rcases w with c | w | ⟨s, z⟩
    · cases reg
    · cases reg
    · have hst : s = t := Option.some.inj reg
      subst s
      cases z with
      | none => exact (hextra hw).elim
      | some v => exact ⟨v, rfl⟩

end MinorGrowth

namespace MinorGrowth

open SimpleGraph OMA.S_mo_333081

variable {X Y Z : Type u} {F : SimpleGraph X} {G : SimpleGraph Y} {K : SimpleGraph Z}

theorem copy_neighbor (t : Tag) {a b : Joined Y Z} (he : (joined G K).Adj a b)
    (ha : region a = some t) : b = hub t.1 ∨ region b = some t := by
  rcases a with c | a | ⟨s, v⟩
  · cases ha
  · cases ha
  · have hst : s = t := Option.some.inj ha
    subst s
    rcases b with c | b | ⟨s, v⟩
    · exact Or.inl (congrArg hub he.1)
    · exact he.elim
    · exact Or.inr (congrArg some he.1.symm)

theorem copy_region_stable (t : Tag) {a b : Joined Y Z} (ha : a ≠ hub t.1)
    (hb : b ≠ hub t.1) (he : (joined G K).Adj a b) :
    (region a = some t) = (region b = some t) :=
  propext ⟨fun h => (copy_neighbor t he h).resolve_left hb,
    fun h => (copy_neighbor t he.symm h).resolve_left ha⟩

theorem joined_reflects_minor (h : IsMinor (joined F K) (joined G K))
    (noCore : ¬ IsMinor (cone K) G) (noMarker : ¬ IsMinor (cone K) K) : IsMinor F G := by
  classical
  obtain ⟨M⟩ := exists_model h
  have hmap b := hub_maps_to_hub M noCore noMarker b
  let phi (b : Bool) : Bool := (hmap b).choose
  have hphi (b : Bool) : (hub (phi b) : Joined Y Z) ∈ M.branch (hub b) :=
    (hmap b).choose_spec
  have hinj : Function.Injective phi := by
    intro a b he
    by_contra hne
    have hhub : (hub a : Joined X Z) ≠ hub b := fun e => hne (Sum.inl.inj e)
    have hb := hphi b
    rw [← he] at hb
    exact Set.disjoint_left.mp (M.disjoint hhub) (hphi a) hb
  have onto : Function.Surjective phi := Finite.surjective_of_injective hinj
  have miss {a : Joined X Z} {b : Bool} (hne : a ≠ hub b) {w : Joined Y Z}
      (hw : w ∈ M.branch a) : w ≠ hub (phi b) := by
    intro he
    subst w
    exact Set.disjoint_left.mp (M.disjoint hne) hw (hphi b)
  have fiber {a : Joined X Z} (b : Bool) (hne : a ≠ hub b) (t : Tag) (ht : phi b = t.1)
      {w w' : Joined Y Z} (hw : w ∈ M.branch a) (hw' : w' ∈ M.branch a) :
      (region w = some t) = (region w' = some t) := by
    have avoids (v : Joined Y Z) (hv : v ∈ M.branch a) : v ≠ hub t.1 := by
      rw [← ht]
      exact miss hne hv
    exact same_on_connected (M.connected a) (fun v => region v = some t)
      (fun ha hb he => copy_region_stable t (avoids _ ha) (avoids _ hb) he) hw hw'
  let base := M.reindex (K := F) core core_injective (fun h => h)
  apply base.pullback core core_injective (fun he => he)
  intro x w hw
  change w ∈ M.branch (core x) at hw
  rcases w with c | w | ⟨t, z⟩
  · obtain ⟨b, hb⟩ := onto c
    apply False.elim
    exact miss (Ne.symm (hub_ne_core b x)) hw (congrArg hub hb.symm)
  · exact ⟨w, rfl⟩
  · obtain ⟨b, hb⟩ := onto t.1
    have nb : (!b) ≠ b := by cases b <;> decide
    have hhub : (hub (!b) : Joined X Z) ≠ hub b := fun e => nb (Sum.inl.inj e)
    have he : (joined F K).Adj (core x) (hub (!b)) := trivial
    obtain ⟨v, hv, v', hv', h'⟩ := M.edge he
    have hvtag : region v = some t :=
      Eq.mp (fiber b (Ne.symm (hub_ne_core b x)) t hb hw hv) rfl
    rcases copy_neighbor t h' hvtag with hv'root | hv'tag
    · apply False.elim
      exact miss hhub hv' (hv'root.trans (congrArg hub hb.symm))
    · have no := fiber b hhub t hb hv' (hphi (!b))
      have impossible : region (hub (phi (!b)) : Joined Y Z) = some t := Eq.mp no hv'tag
      cases impossible

end MinorGrowth

namespace MinorGrowth

open SimpleGraph OMA.S_mo_333081

def graphSum {I : Type u} {X : I → Type u} (G : ∀ i, SimpleGraph (X i)) :
    SimpleGraph (Σ i, X i) where
  Adj a b := ∃ h : a.1 = b.1, (G b.1).Adj (h ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, e⟩
    dsimp at h
    cases h
    exact ⟨rfl, e.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ ⟨h, e⟩
    exact (G i).loopless.irrefl a e⟩

theorem sigmaMk_injective {I : Type u} {X : I → Type u} (i : I) :
    Function.Injective (@Sigma.mk I X i) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem graphSum_same {I : Type u} {X : I → Type u} {G : ∀ i, SimpleGraph (X i)}
    {i : I} {a b : X i} :
    (graphSum G).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).Adj a b :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨rfl, e⟩⟩

theorem minor_in_one_summand {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {F : ∀ i, SimpleGraph (X i)} {G : ∀ j, SimpleGraph (Y j)}
    (h : IsMinor (graphSum F) (graphSum G)) (i : I) (hc : (F i).Connected) :
    ∃ j, IsMinor (F i) (G j) := by
  classical
  obtain ⟨M⟩ := exists_model h
  let f := @Sigma.mk I X i
  let S : Set (Σ i, X i) := Set.range f
  let hom : F i →g (graphSum F).induce S :=
    ⟨fun x => ⟨f x, ⟨x, rfl⟩⟩, fun he => graphSum_same.mpr he⟩
  have hS : ((graphSum F).induce S).Connected := hc.map hom (by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩)
  let x : X i := Classical.choice hc.nonempty
  obtain ⟨w, hw⟩ := M.branch_nonempty (f x)
  let j := w.1
  have hwS : w ∈ expand M.branch S := ⟨f x, ⟨x, rfl⟩, hw⟩
  refine ⟨j, ?_⟩
  let R := M.reindex (K := F i) f (sigmaMk_injective i) (fun he => graphSum_same.mpr he)
  apply R.pullback (@Sigma.mk J Y j) (sigmaMk_injective j) (fun he => graphSum_same.mp he)
  intro v y hy
  have hyS : y ∈ expand M.branch S := ⟨f v, ⟨v, rfl⟩, hy⟩
  have eq : y.1 = j := M.uniform hS Sigma.fst (fun _ _ hed => hed.1) hyS hwS
  rcases y with ⟨k, y⟩
  change k = j at eq
  subst k
  exact ⟨y, rfl⟩

noncomputable def choiceCode (s : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if n ∈ s then 2 * n + 2 else 2 * n + 1

theorem choiceCode_pos (s : Set ℕ) (n : ℕ) : 0 < choiceCode s n := by
  classical
  unfold choiceCode
  split <;> omega

theorem choiceCode_eq {s t : Set ℕ} {n m : ℕ} (h : choiceCode s n = choiceCode t m) :
    n = m ∧ (n ∈ s ↔ m ∈ t) := by
  classical
  unfold choiceCode at h
  by_cases hs : n ∈ s <;> by_cases ht : m ∈ t <;>
    simp only [hs, ht, if_true, if_false] at h
  · exact ⟨by omega, iff_of_true hs ht⟩
  · omega
  · omega
  · exact ⟨by omega, iff_of_false hs ht⟩

theorem countable_antichain_grows
    (h : ¬ GM.{u} Cardinal.aleph0 (Cardinal.aleph 1)) :
    ¬ GM.{u} (Cardinal.aleph 1) (Cardinal.aleph 1) := by
  classical
  intro big
  unfold GM at h
  push Not at h
  obtain ⟨I, V, G, countI, small, _, sep⟩ := h
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp countI.ge
  let j := Infinite.natEmbedding I
  have ai (n m : ℕ) (he : IsMinor (G (j n)) (G (j m))) : n = m := by
    by_contra hne
    exact sep (j n) (j m) (fun eq => hne (j.injective eq)) he
  have countV (i : I) : Countable (V i) :=
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (small i))
  let K := G (j 0)
  have noMarker : ¬ IsMinor (cone K) K :=
    cone_not_minor_of_not_minor (F := G (j 1)) (fun he => by
      have := ai 1 0 he
      omega)
  have noCore {n : ℕ} (hn : 0 < n) : ¬ IsMinor (cone K) (G (j n)) := by
    intro he
    obtain ⟨A⟩ := exists_model (some_minor_cone K)
    obtain ⟨B⟩ := exists_model he
    have := ai 0 n (A.comp B).minor
    omega
  let X (s : Set ℕ) (n : ULift.{u} ℕ) := Joined (V (j (choiceCode s n.down))) (V (j 0))
  let D (s : Set ℕ) (n : ULift.{u} ℕ) : SimpleGraph (X s n) :=
    joined (G (j (choiceCode s n.down))) K
  let W (s : Set ℕ) := Σ n : ULift.{u} ℕ, X s n
  let B (s : Set ℕ) : SimpleGraph (W s) := graphSum (D s)
  have comparable {s t : Set ℕ} (he : IsMinor (B s) (B t)) : s = t := by
    ext n
    obtain ⟨m, hm⟩ := minor_in_one_summand he (liftNat n) (joined_connected _ _)
    have hminor := joined_reflects_minor hm (noCore (choiceCode_pos t m.down)) noMarker
    have keys : choiceCode s n = choiceCode t m.down := ai _ _ hminor
    obtain ⟨eq, mem⟩ := choiceCode_eq keys
    rw [eq]
    simpa [eq] using mem
  let C := (Cardinal.aleph 1 : Cardinal.{u}).out
  have hC : Cardinal.mk C = Cardinal.aleph 1 := Cardinal.mk_out _
  have hCard : (Cardinal.aleph 1 : Cardinal.{u}) ≤ Cardinal.mk (Set (ULift.{u} ℕ)) := by
    apply Cardinal.aleph_one_le_iff.mpr
    rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0 (ULift.{u} ℕ)]
    exact Cardinal.cantor _
  let emb : C ↪ Set (ULift.{u} ℕ) := Classical.choice
    ((Cardinal.le_def _ _).mp (by rwa [hC]))
  let bits (c : C) : Set ℕ := liftNat ⁻¹' emb c
  have injBits : Function.Injective bits := by
    intro c d eq
    apply emb.injective
    ext ⟨n⟩
    exact Set.ext_iff.mp eq n
  have hcount c : Cardinal.mk (W (bits c)) < Cardinal.aleph 1 := by
    apply Cardinal.lt_aleph_one_iff.mpr
    apply Cardinal.mk_le_aleph0_iff.mpr
    change Countable (Σ n : ULift.{u} ℕ, Bool ⊕
      (V (j (choiceCode (bits c) n.down)) ⊕ (Tag × Option (V (j 0)))))
    infer_instance
  have hiso : Pairwise (fun c d => ¬ Nonempty (B (bits c) ≃g B (bits d))) := by
    intro c d hne hall
    obtain ⟨e⟩ := hall
    exact hne (injBits (comparable (Model.ofEmbedding e e.injective
      (fun he => e.map_rel_iff.mpr he)).minor))
  obtain ⟨c, d, hcd, he⟩ := big C (fun c => W (bits c)) (fun c => B (bits c)) hC hcount hiso
  exact hcd (injBits (comparable he))

end MinorGrowth

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333081.main) := by
  intro h
  exact MinorGrowth.countable_antichain_grows h.1 h.2
