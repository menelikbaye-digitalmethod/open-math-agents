import OMAStatements.S_oeis_a354387

/-!
An exterior cut replaces one top edge by a path of three edges whose middle edge
is the outermost lower arch. Inverting this move characterizes both enumerations
by connectedness. Contracting a second-position unit arch and cyclically shifting
the remaining vertices relates the two lower matchings. The weighted triangle
formula counts the cuts that produce a second-position unit arch.
-/

namespace OMA.Proof_oeis_a354387

open OMA.S_oeis_a354387 Forest

-- Exterior cuts and their uniqueness
private def step (ss : List (List Forest)) :=
  ss.flatMap fun s => (cuts s).map Cut.child

@[simp] private theorem roots_from (s : List Forest) : (fromRoots s).roots = s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [fromRoots, roots, ih]

@[simp] private theorem from_roots (f : Forest) : fromRoots f.roots = f := by
  induction f with
  | nil => rfl
  | node t r _ ih => simp [roots, fromRoots, ih]

private theorem roots_inj : Function.Injective roots := fun _ _ h => by
  simpa only [from_roots] using congrArg fromRoots h

private theorem fromRoots_inj : Function.Injective fromRoots := fun _ _ h => by
  simpa only [roots_from] using congrArg roots h

@[simp] private theorem size_from (s : List Forest) : (fromRoots s).size = weight s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp [fromRoots, Forest.size, weight] at ih ⊢
    omega

@[simp] private theorem weight_roots (f : Forest) : weight f.roots = f.size := by
  rw [← size_from, from_roots]

@[simp] private theorem weight_cons (t : Forest) (s : List Forest) :
    weight (t :: s) = t.size + 1 + weight s := rfl

@[simp] private theorem weight_nil : weight [] = 0 := rfl

@[simp] private theorem weight_append (l r : List Forest) :
    weight (l ++ r) = weight l + weight r := by
  simp [weight, List.sum_append]

private theorem length_le_weight (s : List Forest) : s.length ≤ weight s := by
  induction s with
  | nil => simp
  | cons t s ih => simp only [List.length_cons, weight_cons]; omega

@[simp] private theorem weight_child (c : Cut) : weight c.child = weight c.parent + 1 := by
  simp only [Cut.child, Cut.parent, weight_cons, weight_append, weight_roots, size_from, weight_nil]
  omega

private theorem mem_cuts (s : List Forest) (c : Cut) : c ∈ cuts s ↔ c.parent = s := by
  induction s generalizing c with
  | nil => cases c; simp [cuts, Cut.parent]
  | cons t s ih =>
    rcases c with ⟨l, m, r⟩
    cases l with
    | nil =>
      simp [cuts, Cut.parent, List.mem_map]
    | cons l ls =>
      constructor
      · intro h
        simp only [cuts, List.mem_cons, List.mem_map, Cut.mk.injEq, List.cons_ne_nil,
          false_and, false_or] at h
        obtain ⟨⟨a, b, c⟩, hm, he⟩ := h
        simp only [List.cons.injEq] at he
        rcases he with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        simp [Cut.parent] at *
        exact ih _ |>.mp hm
      · intro h
        simp only [Cut.parent, List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, h⟩
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨⟨ls, m, r⟩, (ih _).2 h, rfl⟩

private theorem child_inj : Function.Injective Cut.child := by
  rintro ⟨l, m, r⟩ ⟨l', m', r'⟩ h
  obtain ⟨hl, hm⟩ := List.cons.inj h
  obtain ⟨hm, hr⟩ := List.append_inj' hm rfl
  have h₁ : l = l' := fromRoots_inj hl
  have h₂ : m = m' := roots_inj hm
  have h₃ : r = r' := fromRoots_inj (List.cons.inj hr).1
  subst l' m' r'
  rfl

private theorem cuts_nodup (s : List Forest) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons t s ih =>
    rw [cuts, List.nodup_cons]
    constructor
    · simp [List.mem_map]
    · apply ih.map
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
      simpa using h

private theorem step_nodup {ss : List (List Forest)} (h : ss.Nodup) : (step ss).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun s _ => (cuts_nodup s).map child_inj, h.imp ?_⟩
  intro s t hst
  apply List.disjoint_left.mpr
  intro u hs ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  obtain ⟨d, hd, he⟩ := List.mem_map.mp ht
  cases child_inj he
  exact hst (((mem_cuts _ _).mp hc).symm.trans ((mem_cuts _ _).mp hd))

private theorem all_nodup (n : ℕ) : (layouts n).Nodup ∧ (doubled n).Nodup := by
  induction n with
  | zero => simp [layouts, doubled]
  | succ n ih => exact ⟨step_nodup ih.1, step_nodup ih.2⟩

private theorem mem_step {ss : List (List Forest)} {s : List Forest} :
    s ∈ step ss ↔ ∃ c : Cut, c.parent ∈ ss ∧ c.child = s := by
  simp only [step, List.mem_flatMap, List.mem_map, mem_cuts]
  constructor
  · rintro ⟨_, hp, c, rfl, rfl⟩
    exact ⟨c, hp, rfl⟩
  · rintro ⟨c, hp, rfl⟩
    exact ⟨_, hp, c, rfl, rfl⟩

-- Subdivision of an edge by two vertices
private def Conn (V : ℕ → Prop) (E : Set (ℕ × ℕ)) :=
  ∀ x y, V x → V y → Path E x y

private theorem path_trans {E : Set (ℕ × ℕ)} {a b c : ℕ}
    (h : Path E a b) (h' : Path E b c) : Path E a c := .trans _ _ _ h h'

private theorem path_map {E D : Set (ℕ × ℕ)} {f : ℕ → ℕ} {a b : ℕ}
    (h : Path E a b) (hf : ∀ x y, (x, y) ∈ E → Path D (f x) (f y)) :
    Path D (f a) (f b) := by
  induction h with
  | rel x y h => exact hf x y h
  | refl x => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact path_trans ih ih'

private def arc (a b : ℕ) : Set (ℕ × ℕ) := {(min a b, max a b)}

private theorem arc_ordered {a b : ℕ} (h : a ≤ b) :
    arc a b = {(a, b)} := by simp [arc, min_eq_left h, max_eq_right h]

private theorem arc_symm (a b : ℕ) : arc a b = arc b a := by
  simp [arc, min_comm, max_comm]

private theorem arc_path {E : Set (ℕ × ℕ)} {x y : ℕ} (h : arc x y ⊆ E) : Path E x y := by
  rcases le_total x y with hxy | hyx
  · rw [arc_ordered hxy] at h
    exact .rel _ _ (h rfl)
  · rw [arc_symm, arc_ordered hyx] at h
    exact (.rel _ _ (h rfl) : Path E y x).symm

private def relabel (f : ℕ → ℕ) (E : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {p | ∃ x y, (x, y) ∈ E ∧ p ∈ arc (f x) (f y)}

private theorem relabel_union (f : ℕ → ℕ) (E D : Set (ℕ × ℕ)) :
    relabel f (E ∪ D) = relabel f E ∪ relabel f D := by
  ext p
  simp only [relabel, Set.mem_ofPred_eq, Set.mem_union]
  aesop

private theorem relabel_arc (f : ℕ → ℕ) (a b : ℕ) :
    relabel f (arc a b) = arc (f a) (f b) := by
  rcases le_total a b with h | h
  · rw [arc_ordered h]
    ext p
    simp [relabel]
  · rw [arc_symm a b, arc_ordered h, arc_symm (f a) (f b)]
    ext p
    simp [relabel]

private theorem path_relabel {E : Set (ℕ × ℕ)} {f : ℕ → ℕ} {x y : ℕ}
    (h : Path E x y) : Path (relabel f E) (f x) (f y) :=
  path_map h fun a b hab => arc_path (fun _ hp => ⟨a, b, hab, hp⟩)

private theorem subdivision_conn {V W : ℕ → Prop} {C : Set (ℕ × ℕ)}
    {a b p q : ℕ} {f g : ℕ → ℕ}
    (hC : ∀ x y, (x, y) ∈ C → V x ∧ V y)
    (ha : V a) (hb : V b)
    (hf : ∀ x, V x → W (f x))
    (hg : ∀ x, V x → g (f x) = x)
    (hp : g p = a) (hq : g q = a)
    (hW : ∀ x, W x → (∃ y, V y ∧ f y = x) ∨ x = p ∨ x = q) :
    Conn W (relabel f C ∪ arc (f a) p ∪ arc p q ∪ arc q (f b)) ↔
      Conn V (C ∪ arc a b) := by
  let D := relabel f C ∪ arc (f a) p ∪ arc p q ∪ arc q (f b)
  let E := C ∪ arc a b
  have h₁ : Path D (f a) p := arc_path (by intro z hz; exact Or.inl (Or.inl (Or.inr hz)))
  have h₂ : Path D p q := arc_path (by intro z hz; exact Or.inl (Or.inr hz))
  have h₃ : Path D q (f b) := arc_path (by intro z hz; exact Or.inr hz)
  have he : Path E a b := arc_path (by intro z hz; exact Or.inr hz)
  have arc_map {x y u v : ℕ} (hu : g u = x) (hv : g v = y) (hxy : Path E x y)
      {i j : ℕ} (h : (i, j) ∈ arc u v) : Path E (g i) (g j) := by
    rcases le_total u v with huv | hvu
    · simp [arc_ordered huv] at h
      simpa only [h.1, h.2, hu, hv] using hxy
    · simp [arc_symm u v, arc_ordered hvu] at h
      simpa only [h.1, h.2, hu, hv] using hxy.symm
  change Conn W D ↔ Conn V E
  constructor
  · intro h x y hx hy
    have hh := path_map (f := g) (h (f x) (f y) (hf x hx) (hf y hy)) (D := E) ?_
    · simpa only [hg x hx, hg y hy] using hh
    · intro i j hij
      rcases hij with ((hij | hij) | hij) | hij
      · obtain ⟨u, v, huv, hh⟩ := hij
        obtain ⟨hU, hV⟩ := hC u v huv
        exact arc_map (hg u hU) (hg v hV) (.rel _ _ (Or.inl huv)) hh
      · exact arc_map (hg a ha) hp (.refl _) hij
      · exact arc_map hp hq (.refl _) hij
      · exact arc_map hq (hg b hb) he hij
  · intro h x y hx hy
    have lift_path : ∀ i j, (i, j) ∈ E → Path D (f i) (f j) := by
      intro i j hij
      rcases hij with hij | hij
      · exact arc_path (by intro z hz; exact Or.inl (Or.inl (Or.inl ⟨i, j, hij, hz⟩)))
      · have hab : Path D (f a) (f b) := path_trans h₁ (path_trans h₂ h₃)
        rcases le_total a b with h | h
        · simp [arc_ordered h] at hij
          simpa only [hij.1, hij.2] using hab
        · simp [arc_symm a b, arc_ordered h] at hij
          simpa only [hij.1, hij.2] using hab.symm
    have near : ∀ i, W i → ∃ j, V j ∧ Path D i (f j) := by
      intro i hi
      rcases hW i hi with ⟨j, hj, rfl⟩ | rfl | rfl
      · exact ⟨j, hj,.refl _⟩
      · exact ⟨a, ha, h₁.symm⟩
      · exact ⟨a, ha, path_trans h₂.symm h₁.symm⟩
    obtain ⟨i, hi, hxi⟩ := near x hx
    obtain ⟨j, hj, hyj⟩ := near y hy
    exact path_trans hxi (path_trans (path_map (h i j hi hj) lift_path) hyj.symm)

-- Connectivity under exterior splitting
private theorem top_ordered {f : Forest} {o x y : ℕ} (h : (x, y) ∈ topEdges f o) :
    o ≤ x ∧ x < y ∧ y < o + 2 * f.size := by
  induction f generalizing o with
  | nil => simp [topEdges] at h
  | node t r iht ihr =>
    simp only [topEdges, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with (⟨rfl, rfl⟩ | h) | h
    · simp [Forest.size]; omega
    · have := iht h
      simp [Forest.size]; omega
    · have := ihr h
      simp [Forest.size]; omega

private theorem edges_ordered {s : List Forest} {o x y : ℕ} (h : (x, y) ∈ edges s o) :
    o ≤ x ∧ x < y ∧ y < o + 2 * weight s := by
  simpa only [size_from] using top_ordered h

private theorem relabel_id {E : Set (ℕ × ℕ)} (hE : ∀ x y, (x, y) ∈ E → x ≤ y) :
    relabel id E = E := by
  ext p
  obtain ⟨x, y⟩ := p
  constructor
  · rintro ⟨a, b, hab, h⟩
    simp only [id_eq, arc_ordered (hE a b hab), Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hab
  · intro h
    exact ⟨x, y, h, by simp [arc_ordered (hE x y h)]⟩

private theorem edges_append (l r : List Forest) (o : ℕ) :
    edges (l ++ r) o = edges l o ∪ edges r (o + 2 * weight l) := by
  induction l generalizing o with
  | nil =>
    change edges r o = (∅ : Set (ℕ × ℕ)) ∪ edges r (o + 0)
    simp
  | cons t l ih =>
    change {(o, o + 2 * t.size + 1)} ∪ topEdges t (o + 1) ∪ edges (l ++ r) (o + 2 * t.size + 2) =
      ({(o, o + 2 * t.size + 1)} ∪ topEdges t (o + 1) ∪ edges l (o + 2 * t.size + 2)) ∪
        edges r (o + 2 * weight (t :: l))
    rw [ih, weight_cons]
    rw [show o + 2 * t.size + 2 + 2 * weight l = o + 2 * (t.size + 1 + weight l) by omega]
    exact (Set.union_assoc _ _ _).symm

private theorem rainbow_ordered {o k x y : ℕ} (h : (x, y) ∈ rainbow o k) :
    o ≤ x ∧ x < y ∧ y < o + 2 * k := ⟨h.1, h.2.1, h.2.2.1⟩

private theorem twoShort_ordered {o k x y : ℕ} (h : (x, y) ∈ twoShort o k) :
    o ≤ x ∧ x < y ∧ y < o + 2 * k := by
  change (_ ∧ x + 2 < o + k) ∨ (k ≥ 2 ∧ ((x + 2 = o + k ∧ y + 1 = o + k) ∨
    (x = o + k ∧ y = o + k + 1))) at h
  rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
  · exact rainbow_ordered h
  all_goals omega

private theorem rainbow_grow (o k : ℕ) :
    rainbow o (k + 1) = rainbow (o + 1) k ∪ arc o (o + 2 * k + 1) := by
  ext ⟨x, y⟩
  rw [arc_ordered (by omega)]
  simp only [rainbow, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    Prod.mk.injEq]
  omega

private theorem twoShort_grow (o k : ℕ) (hk : 2 ≤ k) :
    twoShort o (k + 1) = twoShort (o + 1) k ∪ arc o (o + 2 * k + 1) := by
  ext ⟨x, y⟩
  rw [arc_ordered (by omega)]
  simp only [twoShort, rainbow, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    Prod.mk.injEq]
  omega

private theorem cut_conn (L : ℕ → ℕ → Set (ℕ × ℕ)) (c : Cut) (o : ℕ)
    (hL : ∀ x y, (x, y) ∈ L (o + 1) (weight c.parent) →
      o + 1 ≤ x ∧ x < y ∧ y < o + 1 + 2 * weight c.parent)
    (hg : L o (weight c.parent + 1) =
      L (o + 1) (weight c.parent) ∪ arc o (o + 2 * weight c.parent + 1)) :
    connectedWith L c.child o ↔ connectedWith L c.parent (o + 1) := by
  rcases c with ⟨l, m, r⟩
  let K := weight ({left := l, middle := m, right := r} : Cut).parent
  let a := o + 1 + 2 * weight l
  let b := a + 2 * m.size + 1
  let z := o + 2 * K + 1
  let A := edges l (o + 1) ∪ topEdges m (a + 1) ∪ edges r (b + 1)
  have hK : K = weight l + (m.size + 1 + weight r) := by simp [K, Cut.parent]
  have hOld : edges (l ++ m :: r) (o + 1) = A ∪ arc a b := by
    rw [edges_append]
    change edges l (o + 1) ∪ ({(a, b)} ∪ topEdges m (a + 1) ∪ edges r (a + 2 * m.size + 2)) = _
    rw [arc_ordered (show a ≤ b by dsimp [b]; omega),
      show a + 2 * m.size + 2 = b + 1 by rfl]
    unfold A
    ac_rfl
  have hNew : edges (fromRoots l :: (m.roots ++ [fromRoots r])) o =
      A ∪ arc a o ∪ arc z b := by
    change {(o, o + 2 * (fromRoots l).size + 1)} ∪ edges l (o + 1) ∪
      edges (m.roots ++ [fromRoots r]) (o + 2 * (fromRoots l).size + 2) = _
    simp only [size_from, edges_append, weight_roots]
    rw [show o + 2 * weight l + 1 = a by dsimp [a]; omega,
      show o + 2 * weight l + 2 = a + 1 by dsimp [a]; omega,
      show a + 1 + 2 * m.size = b by dsimp [b]; omega, arc_symm a o, arc_symm z b,
      arc_ordered (show o ≤ a by dsimp [a]; omega),
      arc_ordered (show b ≤ z by dsimp [b, a, z]; omega)]
    change {(o, a)} ∪ edges l (o + 1) ∪
      (topEdges (fromRoots m.roots) (a + 1) ∪ ({(b, b + 2 * (fromRoots r).size + 1)} ∪
        edges r (b + 1) ∪ (∅ : Set (ℕ × ℕ)))) = _
    rw [from_roots]
    simp only [size_from, Set.union_empty]
    rw [show b + 2 * weight r + 1 = z by dsimp [z, b, a]; omega]
    unfold A
    ac_rfl
  have hChild := weight_child ({left := l, middle := m, right := r} : Cut)
  change weight (fromRoots l :: (m.roots ++ [fromRoots r])) = K + 1 at hChild
  let C := A ∪ L (o + 1) K
  have hC : ∀ x y, (x, y) ∈ C → interval (o + 1) K x ∧ interval (o + 1) K y := by
    intro x y h
    rcases h with h | h
    · have he : (x, y) ∈ edges (l ++ m :: r) (o + 1) := by rw [hOld]; exact Or.inl h
      have hh := edges_ordered he
      change o + 1 ≤ x ∧ x < y ∧ y < o + 1 + 2 * K at hh
      exact ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩⟩
    · have hh := hL x y h
      change o + 1 ≤ x ∧ x < y ∧ y < o + 1 + 2 * K at hh
      exact ⟨⟨by omega, by omega⟩,⟨by omega, by omega⟩⟩
  have hid : relabel id C = C := relabel_id (by
    intro x y h
    rcases h with h | h
    · have he : (x, y) ∈ edges (l ++ m :: r) (o + 1) := by rw [hOld]; exact Or.inl h
      exact (edges_ordered he).2.1.le
    · exact (hL x y h).2.1.le)
  let g := fun x => if x = o ∨ x = z then a else x
  have hsplit := subdivision_conn (W := interval o (K + 1)) (f := id) (g := g)
    (a := a) (b := b) (p := o) (q := z) hC
    (by dsimp [a]; omega) (by dsimp [b, a]; omega)
    (by intro x hx; change _ ∧ _ at hx ⊢; dsimp; omega)
    (by
      intro x hx
      change o + 1 ≤ x ∧ x < o + 1 + 2 * K at hx
      have h₀ : x ≠ o := by omega
      have hz : x ≠ z := by dsimp [z]; omega
      simp [g, h₀, hz])
    (by simp [g]) (by simp [g])
    (by
      intro x hx
      rcases eq_or_ne x o with rfl | ho
      · exact Or.inr (Or.inl rfl)
      rcases eq_or_ne x z with rfl | hz
      · exact Or.inr (Or.inr rfl)
      exact Or.inl ⟨x, by change _ ∧ _ at hx ⊢; dsimp [z] at hz; omega, rfl⟩)
  simp only [hid, id_eq] at hsplit
  change Conn (interval o (weight (fromRoots l :: (m.roots ++ [fromRoots r]))))
    (edges (fromRoots l :: (m.roots ++ [fromRoots r])) o ∪
      L o (weight (fromRoots l :: (m.roots ++ [fromRoots r])))) ↔
    Conn (interval (o + 1) K) (edges (l ++ m :: r) (o + 1) ∪ L (o + 1) K)
  change L o (K + 1) = L (o + 1) K ∪ arc o z at hg
  rw [hChild, hNew, hOld, hg]
  convert hsplit using 2 <;> unfold C <;> ac_rfl

private theorem path_preserves {E : Set (ℕ × ℕ)} {P : ℕ → Prop} {x y : ℕ}
    (h : Path E x y) (hE : ∀ a b, (a, b) ∈ E → (P a ↔ P b)) : P x ↔ P y := by
  induction h with
  | rel a b h => exact hE a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem single_disconnected (L : ℕ → ℕ → Set (ℕ × ℕ)) (t : Forest) (o k : ℕ)
    (hk : k ≥ 1) (hw : weight [t] = k + 1)
    (hL : ∀ x y, (x, y) ∈ L (o + 1) k → o + 1 ≤ x ∧ x < y ∧ y < o + 1 + 2 * k)
    (hg : L o (k + 1) = L (o + 1) k ∪ arc o (o + 2 * k + 1)) :
    ¬ connectedWith L [t] o := by
  let z := o + 2 * k + 1
  have ht : t.size = k := by simp at hw; omega
  have he : edges [t] o = arc o z ∪ topEdges t (o + 1) := by
    change {(o, o + 2 * t.size + 1)} ∪ topEdges t (o + 1) ∪ (∅ : Set (ℕ × ℕ)) = _
    rw [Set.union_empty, ht, arc_ordered (by dsimp [z]; omega)]
  intro h
  have hxy := h o (o + 1) (by change _ ∧ _; rw [hw]; omega)
    (by change _ ∧ _; rw [hw]; omega)
  rw [hw, he, hg] at hxy
  have hinv := path_preserves (P := fun x => x = o ∨ x = z) hxy ?_
  · have := hinv.mp (.inl rfl)
    dsimp [z] at this
    omega
  · intro a b hab
    rcases hab with (h | h) | (h | h)
    · rw [arc_ordered (by dsimp [z]; omega)] at h
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · have h := top_ordered h
      dsimp [z]
      omega
    · have h := hL a b h
      dsimp [z]
      omega
    · change (a, b) ∈ arc o z at h
      rw [arc_ordered (by dsimp [z]; omega)] at h
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp

private theorem eq_child_of_length {s : List Forest} (h : 2 ≤ s.length) :
    ∃ c : Cut, c.child = s := by
  cases s with
  | nil => simp at h
  | cons a r =>
    cases r using List.reverseRecOn with
    | nil => simp at h
    | append_singleton r b _ =>
      exact ⟨⟨a.roots, fromRoots r, b.roots⟩, by simp [Cut.child]⟩

private theorem growth_characterization (S : ℕ → List (List Forest))
    (L : ℕ → ℕ → Set (ℕ × ℕ)) (k : ℕ) (hk : 1 ≤ k)
    (hstep : ∀ n, S (n + 1) = step (S n))
    (hbase : ∀ s o, s ∈ S 0 ↔ weight s = k ∧ connectedWith L s o)
    (hL : ∀ o j x y, (x, y) ∈ L o j → o ≤ x ∧ x < y ∧ y < o + 2 * j)
    (hg : ∀ o j, k ≤ j → L o (j + 1) = L (o + 1) j ∪ arc o (o + 2 * j + 1)) :
    ∀ n s o, s ∈ S n ↔ weight s = n + k ∧ connectedWith L s o := by
  intro n
  induction n with
  | zero => simpa only [Nat.zero_add] using hbase
  | succ n ih =>
    intro s o
    rw [hstep, mem_step]
    have hcut (c : Cut) (h : weight c.parent = n + k) :
        connectedWith L c.child o ↔ connectedWith L c.parent (o + 1) :=
      cut_conn L c o (hL _ _) (hg _ _ (by omega))
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hw, hcon⟩ := (ih _ (o + 1)).mp hc
      exact ⟨by rw [weight_child, hw]; omega, (hcut c hw).mpr hcon⟩
    · rintro ⟨hw, hcon⟩
      have hlen : 2 ≤ s.length := by
        cases s with
        | nil => simp at hw; omega
        | cons a r =>
          cases r with
          | nil =>
            exact False.elim (single_disconnected L a o (n + k) (by omega)
              (by omega) (hL _ _) (hg _ _ (by omega)) hcon)
          | cons b r => simp
      obtain ⟨c, rfl⟩ := eq_child_of_length hlen
      have hw' : weight c.parent = n + k := by rw [weight_child] at hw; omega
      exact ⟨c, (ih _ (o + 1)).mpr ⟨hw', (hcut c hw').mp hcon⟩, rfl⟩

private theorem size_zero {t : Forest} (h : t.size = 0) : t = .nil := by
  cases t with
  | nil => rfl
  | node a b => simp [Forest.size] at h

private theorem weight_one {s : List Forest} (h : weight s = 1) : s = [.nil] := by
  cases s with
  | nil => contradiction
  | cons a r =>
    rw [weight_cons] at h
    rw [size_zero (by omega : a.size = 0),
      List.eq_nil_of_length_eq_zero (l := r) (by have := length_le_weight r; omega)]

private theorem weight_two {s : List Forest} (h : weight s = 2) :
    s = [.node .nil .nil] ∨ s = [.nil,.nil] := by
  cases s with
  | nil => contradiction
  | cons a r =>
    rw [weight_cons] at h
    cases r with
    | nil =>
      rw [weight_nil] at h
      cases a with
      | nil => contradiction
      | node t r =>
        rw [Forest.size] at h
        left
        rw [size_zero (by omega : t.size = 0), size_zero (by omega : r.size = 0)]
    | cons b r =>
      rw [weight_cons] at h
      right
      rw [size_zero (by omega : a.size = 0), size_zero (by omega : b.size = 0),
        List.eq_nil_of_length_eq_zero (l := r) (by have := length_le_weight r; omega)]

private theorem base_rainbow (s : List Forest) (o : ℕ) :
    s ∈ layouts 0 ↔ weight s = 1 ∧ connectedWith rainbow s o := by
  simp only [layouts, List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    let E := edges [.nil] o ∪ rainbow o (weight [.nil])
    have h : Path E o (o + 1) := .rel _ _ (Or.inl (Or.inl (Or.inl rfl)))
    have hTo : ∀ x, interval o 1 x → Path E o x := by
      intro x hx
      rcases (show x = o ∨ x = o + 1 by omega) with hx | hx
      · rw [hx]; exact .refl _
      · rw [hx]; exact h
    exact fun x y hx hy => path_trans (hTo x hx).symm (hTo y hy)
  · exact fun h => weight_one h.1

private theorem twoShort_two (o : ℕ) :
    twoShort o 2 = {(o, o + 1)} ∪ {(o + 2, o + 3)} := by
  ext ⟨x, y⟩
  simp only [twoShort, rainbow, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    Prod.mk.injEq]
  omega

private theorem base_twoShort (s : List Forest) (o : ℕ) :
    s ∈ doubled 0 ↔ weight s = 2 ∧ connectedWith twoShort s o := by
  simp only [doubled, List.mem_singleton]
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    let E := edges [.node .nil .nil] o ∪ twoShort o 2
    have h01 : Path E o (o + 1) := .rel _ _ (Or.inr (by rw [twoShort_two]; exact Or.inl rfl))
    have h12 : Path E (o + 1) (o + 2) :=
      .rel _ _ (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl rfl)))))
    have h23 : Path E (o + 2) (o + 3) := .rel _ _ (Or.inr (by rw [twoShort_two]; exact Or.inr rfl))
    have hTo : ∀ x, interval o 2 x → Path E o x := by
      intro x hx
      rcases (show x = o ∨ x = o + 1 ∨ x = o + 2 ∨ x = o + 3 by omega) with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact h01
      · exact path_trans h01 h12
      · exact path_trans h01 (path_trans h12 h23)
    exact fun x y hx hy => path_trans (hTo x hx).symm (hTo y hy)
  · rintro ⟨hw, hcon⟩
    rcases weight_two hw with h | rfl
    · exact h
    · exfalso
      have h := hcon o (o + 2) (by change interval o 2 o; omega)
        (by change interval o 2 (o + 2); omega)
      revert h
      change Path (edges [.nil,.nil] o ∪ twoShort o 2) o (o + 2) → False
      rw [twoShort_two]
      intro h
      have h' := path_preserves (P := fun x => x < o + 2) h ?_
      · omega
      · intro x y hxy
        change (x, y) ∈ ({(o, o + 1)} ∪ (∅ : Set (ℕ × ℕ)) ∪
          ({(o + 2, o + 3)} ∪ ∅ ∪ ∅)) ∪ ({(o, o + 1)} ∪ {(o + 2, o + 3)}) at hxy
        simp only [Set.mem_union, Set.union_empty, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
        omega

private theorem layouts_iff (n : ℕ) (s : List Forest) (o : ℕ) :
    s ∈ layouts n ↔ weight s = n + 1 ∧ connectedAt s o :=
  growth_characterization layouts rainbow 1 (by decide)
    (fun _ => rfl) base_rainbow (fun _ _ _ _ => rainbow_ordered)
    (fun o k _ => rainbow_grow o k) n s o

private theorem doubled_iff (n : ℕ) (s : List Forest) (o : ℕ) :
    s ∈ doubled n ↔ weight s = n + 2 ∧ connectedWith twoShort s o :=
  growth_characterization doubled twoShort 2 (by decide)
    (fun _ => rfl) base_twoShort (fun _ _ _ _ => twoShort_ordered) twoShort_grow n s o

-- Cyclic relabeling of a forest
private theorem relabel_congr {f g : ℕ → ℕ} {E : Set (ℕ × ℕ)}
    (h : ∀ x y, (x, y) ∈ E → f x = g x ∧ f y = g y) :
    relabel f E = relabel g E := by
  ext p
  constructor
  · rintro ⟨x, y, hE, hp⟩
    obtain ⟨hx, hy⟩ := h x y hE
    exact ⟨x, y, hE, hx ▸ hy ▸ hp⟩
  · rintro ⟨x, y, hE, hp⟩
    obtain ⟨hx, hy⟩ := h x y hE
    exact ⟨x, y, hE, hx.symm ▸ hy.symm ▸ hp⟩

private theorem relabel_comp (f g : ℕ → ℕ) (E : Set (ℕ × ℕ)) :
    relabel f (relabel g E) = relabel (f ∘ g) E := by
  ext p
  constructor
  · rintro ⟨i, j,⟨x, y, h, hij⟩, hp⟩
    have hh : p ∈ relabel f (arc (g x) (g y)) := ⟨i, j, hij, hp⟩
    rw [relabel_arc] at hh
    exact ⟨x, y, h, hh⟩
  · rintro ⟨x, y, h, hp⟩
    have hh : p ∈ relabel f (arc (g x) (g y)) := by rwa [relabel_arc]
    obtain ⟨i, j, hij, hp⟩ := hh
    exact ⟨i, j,⟨x, y, h, hij⟩, hp⟩

private theorem relabel_top (f : ℕ → ℕ) (t : Forest) (o d : ℕ)
    (h : ∀ j, j < 2 * t.size → f (o + j) = d + j) :
    relabel f (topEdges t o) = topEdges t d := by
  induction t generalizing o d with
  | nil => ext p; simp [relabel, topEdges]
  | node t r iht ihr =>
    simp only [Forest.size] at h
    have h₀ := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h₀
    have h₁ := h (2 * t.size + 1) (by omega)
    simp only [topEdges, relabel_union]
    rw [← arc_ordered (show o ≤ o + 2 * t.size + 1 by omega), relabel_arc, h₀,
      show f (o + 2 * t.size + 1) = d + 2 * t.size + 1 by simpa only [Nat.add_assoc] using h₁,
      arc_ordered (show d ≤ d + 2 * t.size + 1 by omega)]
    rw [iht (o + 1) (d + 1) (by
      intro j hj
      simpa only [Nat.add_assoc] using h (1 + j) (by omega)),
      ihr (o + 2 * t.size + 2) (d + 2 * t.size + 2) (by
        intro j hj
        simpa only [Nat.add_assoc] using h (2 * t.size + 2 + j) (by omega))]

private def rotate (B j x : ℕ) := if j ≤ x then x - j else x + B - j

private theorem rotate_lt {B j x : ℕ} (hj : j ≤ B) (hx : x < B) :
    rotate B j x < B := by
  unfold rotate
  split <;> omega

private theorem rotate_inverse {B j x : ℕ} (hj : j ≤ B) (hx : x < B) :
    rotate B (B - j) (rotate B j x) = x := by
  unfold rotate
  split <;> split <;> omega

private theorem rotate_step {B j x : ℕ} (hj : j < B) (hx : x < B) :
    rotate B 1 (rotate B j x) = rotate B (j + 1) x := by
  unfold rotate
  split <;> split <;> split <;> omega

private theorem rotated_conn {B j : ℕ} {E : Set (ℕ × ℕ)}
    (hj : j ≤ B) (hE : ∀ x y, (x, y) ∈ E → x < B ∧ y < B) :
    Conn (· < B) (relabel (rotate B j) E) ↔ Conn (· < B) E := by
  let f := rotate B j
  let g := rotate B (B - j)
  have hg (x : ℕ) (hx : x < B) : g (f x) = x := rotate_inverse hj hx
  have hf (x : ℕ) (hx : x < B) : f (g x) = x := by
    simpa only [Nat.sub_sub_self hj] using
      (rotate_inverse (j := B - j) (by omega) hx)
  constructor
  · intro h x y hx hy
    have hxy := h (f x) (f y) (rotate_lt hj hx) (rotate_lt hj hy)
    have h' := path_map (D := E) (f := g) hxy (by
      rintro a b ⟨i, j, hij, hab⟩
      obtain ⟨hi, hj⟩ := hE i j hij
      change (a, b) ∈ arc (f i) (f j) at hab
      rcases le_total (f i) (f j) with hh | hh
      · simp only [arc_ordered hh, Set.mem_singleton_iff, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        rw [hg i hi, hg j hj]
        exact .rel _ _ hij
      · simp only [arc_symm (f i) (f j), arc_ordered hh, Set.mem_singleton_iff,
          Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        rw [hg i hi, hg j hj]
        exact (.rel _ _ hij : Path E i j).symm)
    simpa only [hg x hx, hg y hy] using h'
  · intro h x y hx hy
    have hxy := h (g x) (g y) (rotate_lt (by omega) hx) (rotate_lt (by omega) hy)
    have h' := path_relabel (f := f) hxy
    simpa only [hf x hx, hf y hy] using h'

-- Moving the first endpoint to the end makes its partner the last root.
private def turn : List Forest → List Forest
  | [] => []
  | t :: r => t.roots ++ [fromRoots r]

@[simp] private theorem turn_weight (s : List Forest) : weight (turn s) = weight s := by
  cases s with
  | nil => rfl
  | cons t r => simp [turn]; omega

private theorem turn_bijective : Function.Bijective turn := by
  constructor
  · intro s t h
    cases s with
    | nil =>
      cases t with
      | nil => rfl
      | cons a r => simp [turn] at h
    | cons a r =>
      cases t with
      | nil => simp [turn] at h
      | cons b s =>
        obtain ⟨h₁, h₂⟩ := List.append_inj' h (by rfl)
        exact congrArg₂ List.cons (roots_inj h₁)
          (fromRoots_inj (List.cons.inj h₂).1)
  · intro s
    cases s using List.reverseRecOn with
    | nil => exact ⟨[], rfl⟩
    | append_singleton r t _ =>
      exact ⟨fromRoots r :: t.roots, by simp [turn]⟩

private theorem turn_edges (s : List Forest) :
    edges (turn s) 0 = relabel (rotate (2 * weight s) 1) (edges s 0) := by
  cases s with
  | nil =>
    change (∅ : Set (ℕ × ℕ)) = relabel _ ∅
    ext p
    simp [relabel]
  | cons t r =>
    let B := 2 * weight (t :: r)
    let f := rotate B 1
    have hB : B = 2 * (t.size + 1 + weight r) := rfl
    change edges (t.roots ++ [fromRoots r]) 0 =
      relabel f ({(0, 0 + 2 * t.size + 1)} ∪ topEdges t (0 + 1) ∪ edges r (0 + 2 * t.size + 2))
    simp only [Nat.zero_add]
    have hed : relabel f {(0, 2 * t.size + 1)} = {(2 * t.size, B - 1)} := by
      rw [← arc_ordered (Nat.zero_le _), relabel_arc]
      have h₁ : f 0 = B - 1 := by simp [f, rotate]
      have h₂ : f (2 * t.size + 1) = 2 * t.size := by simp [f, rotate]
      rw [h₁, h₂, arc_symm, arc_ordered (by omega)]
    rw [edges_append]
    change topEdges (fromRoots t.roots) 0 ∪
      topEdges (fromRoots [fromRoots r]) (0 + 2 * weight t.roots) = _
    rw [from_roots, weight_roots, Nat.zero_add, relabel_union, relabel_union, hed,
      relabel_top f t 1 0 (by intro j _; simp [f, rotate]),
      relabel_top f (fromRoots r) (2 * t.size + 2) (2 * t.size + 1)
        (by intro j _; dsimp [f, rotate]; split <;> omega)]
    change topEdges t 0 ∪
      ({(2 * t.size, 2 * t.size + 2 * (fromRoots r).size + 1)} ∪
        topEdges (fromRoots r) (2 * t.size + 1) ∪ (∅ : Set (ℕ × ℕ))) = _
    simp only [size_from, Set.union_empty]
    rw [show 2 * t.size + 2 * weight r + 1 = B - 1 by omega]
    ac_rfl

private theorem turn_iter_weight (j : ℕ) (s : List Forest) :
    weight (turn^[j] s) = weight s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', turn_weight, ih]

private theorem turn_iter_edges (j : ℕ) (s : List Forest) (hj : j ≤ 2 * weight s) :
    edges (turn^[j] s) 0 = relabel (rotate (2 * weight s) j) (edges s 0) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hr : rotate (2 * weight s) 0 = id := by funext x; simp [rotate]
    rw [hr]
    exact (relabel_id fun x y h => (edges_ordered h).2.1.le).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply', turn_edges, turn_iter_weight, ih (by omega), relabel_comp]
    apply relabel_congr
    intro x y he
    have h := edges_ordered he
    simp only [Nat.zero_add] at h
    exact ⟨rotate_step (by omega) (by omega), rotate_step (by omega) (by omega)⟩

-- Contraction of the arch with endpoints 1 and 2
private def embedAfterShort (x : ℕ) := if x = 0 then 0 else x + 2

private def centralMiddle (k : ℕ) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 + p.2 + 3 = 2 * k}

private def contractedCore (k : ℕ) :=
  arc 0 (2 * k - 1) ∪ centralMiddle k

private def contractedLower (k : ℕ) :=
  contractedCore k ∪ arc (2 * k - 3) (2 * k - 2)

private theorem contracted_core_ordered {k x y : ℕ} (hk : k ≥ 2)
    (h : (x, y) ∈ contractedCore k) : x < y ∧ y < 2 * k := by
  simp only [contractedCore, centralMiddle, arc_ordered (Nat.zero_le _), Set.mem_union,
    Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq] at h
  omega

private theorem contracted_lower_ordered {k x y : ℕ} (hk : k ≥ 2)
    (h : (x, y) ∈ contractedLower k) : x < y ∧ y < 2 * k := by
  rcases h with h | h
  · exact contracted_core_ordered hk h
  · rw [arc_ordered (by omega)] at h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega

private theorem expanded_rainbow (k : ℕ) (hk : 2 ≤ k) :
    rainbow 0 (k + 1) = relabel embedAfterShort (contractedCore k) ∪
      arc (embedAfterShort (2 * k - 3)) 2 ∪ arc 1 (embedAfterShort (2 * k - 2)) := by
  have he₁ : embedAfterShort (2 * k - 3) = 2 * k - 1 := by
    unfold embedAfterShort
    split <;> omega
  have he₂ : embedAfterShort (2 * k - 2) = 2 * k := by
    unfold embedAfterShort
    split <;> omega
  rw [he₁, he₂, arc_symm (2 * k - 1) 2, arc_ordered (by omega), arc_ordered (by omega)]
  ext ⟨x, y⟩
  simp only [rainbow, Nat.zero_le, true_and, Nat.zero_add, Nat.mul_zero, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    by_cases h₁ : x = 1
    · exact Or.inr ⟨h₁, by omega⟩
    by_cases h₂ : x = 2
    · exact Or.inl (Or.inr ⟨h₂, by omega⟩)
    left; left
    by_cases h₀ : x = 0
    · refine ⟨0, 2 * k - 1, Or.inl (by rw [arc_ordered (Nat.zero_le _)]; rfl),?_⟩
      have hy : y = 2 * k + 1 := by omega
      simp only [h₀, hy, embedAfterShort, if_true,
        if_neg (show 2 * k - 1 ≠ 0 by omega), arc_ordered (Nat.zero_le _),
        Set.mem_singleton_iff, Prod.mk.injEq, true_and]
      omega
    · refine ⟨x - 2, y - 2, Or.inr (show 1 ≤ x - 2 ∧ x - 2 < y - 2 ∧ x - 2 + (y - 2) + 3=2 * k by omega),?_⟩
      simp only [embedAfterShort, if_neg (show x - 2 ≠ 0 by omega),
        if_neg (show y - 2 ≠ 0 by omega), arc_ordered (show x - 2 + 2 ≤ y - 2 + 2 by omega),
        Set.mem_singleton_iff, Prod.mk.injEq]
      omega
  · rintro ((⟨a, b, hab, hxy⟩ | h) | h)
    · have hlt := contracted_core_ordered hk hab
      change (x, y) ∈ arc (embedAfterShort a) (embedAfterShort b) at hxy
      have hf : embedAfterShort a ≤ embedAfterShort b := by
        unfold embedAfterShort
        split <;> split <;> omega
      simp only [arc_ordered hf, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
      simp only [contractedCore, centralMiddle, arc_ordered (Nat.zero_le _), Set.mem_union,
        Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq] at hab
      rcases hxy with ⟨rfl, rfl⟩
      unfold embedAfterShort
      split <;> split <;> omega
    · omega
    · omega

private theorem rotated_middle (k : ℕ) (hk : 2 ≤ k) :
    relabel (rotate (2 * k) (k - 1)) (centralMiddle k) =
      {p | p ∈ rainbow 0 k ∧ p.1 + 2 < k} := by
  ext ⟨x, y⟩
  change (∃ a b, (1 ≤ a ∧ a < b ∧ a + b + 3=2 * k) ∧
    (x, y) ∈ arc (rotate (2 * k) (k - 1) a) (rotate (2 * k) (k - 1) b)) ↔ _
  simp only [rainbow, Nat.zero_le, true_and, Nat.mul_zero, Nat.zero_add, Set.mem_ofPred_eq]
  have hr {a b : ℕ} (h : 1 ≤ a ∧ a < b ∧ a + b + 3=2 * k) :
      arc (rotate (2 * k) (k - 1) a) (rotate (2 * k) (k - 1) b) =
        {(b - (k - 1), a + 2 * k - (k - 1))} := by
    unfold rotate
    rw [if_neg (by omega), if_pos (by omega), arc_symm, arc_ordered (by omega)]
  constructor
  · rintro ⟨a, b, h, hxy⟩
    rw [hr h] at hxy
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
    omega
  · intro h
    have hab : 1 ≤ y - (k + 1) ∧ y - (k + 1) < x + k - 1 ∧ y - (k + 1) + (x + k - 1) + 3=2 * k := by omega
    refine ⟨y - (k + 1), x + k - 1, hab,?_⟩
    rw [hr hab]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    omega

-- A shift left by k - 1 is a shift right by k + 1 on 2k endpoints.
private theorem rotated_lower (k : ℕ) (hk : 2 ≤ k) :
    relabel (rotate (2 * k) (k - 1)) (contractedLower k) = twoShort 0 k := by
  have h₀ : rotate (2 * k) (k - 1) 0 = k + 1 := by unfold rotate; split <;> omega
  have h₁ : rotate (2 * k) (k - 1) (2 * k - 1) = k := by unfold rotate; split <;> omega
  have h₂ : rotate (2 * k) (k - 1) (2 * k - 3) = k - 2 := by unfold rotate; split <;> omega
  have h₃ : rotate (2 * k) (k - 1) (2 * k - 2) = k - 1 := by unfold rotate; split <;> omega
  rw [contractedLower, contractedCore, relabel_union, relabel_union, relabel_arc,
    relabel_arc, rotated_middle k hk, h₀, h₁, h₂, h₃,
    arc_symm (k + 1) k, arc_ordered (by omega), arc_ordered (by omega)]
  ext ⟨x, y⟩
  simp only [twoShort, rainbow, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, Nat.zero_le, true_and, Nat.zero_add, Nat.mul_zero]
  omega

private def insertShort : List Forest → List Forest
  | [] => []
  | t :: r => Forest.node .nil t :: r

private def deleteShort : List Forest → List Forest
  | Forest.node _ t :: r => t :: r
  | s => s

private theorem second_short_iff (s : List Forest) :
    secondShort s = 1 ↔ ∃ t r, s = Forest.node .nil t :: r := by
  cases s with
  | nil => simp [secondShort]
  | cons a r =>
    cases a with
    | nil => simp [secondShort, roots, firstShort]
    | node a b => simp [secondShort, roots, firstShort, rootLeaf]

private theorem insert_weight (t : Forest) (r : List Forest) :
    weight (insertShort (t :: r)) = weight (t :: r) + 1 := by
  simp only [insertShort, weight_cons, Forest.size]
  omega

private theorem expanded_edges (t : Forest) (r : List Forest) :
    edges (insertShort (t :: r)) 0 = relabel embedAfterShort (edges (t :: r) 0) ∪ arc 2 1 := by
  have h₁ : embedAfterShort (2 * t.size + 1) = 2 * t.size + 3 := by simp [embedAfterShort]
  have hInside :
      relabel embedAfterShort (topEdges t (0 + 1)) = topEdges t 3 := by
    apply relabel_top
    intro j _
    simp [embedAfterShort]
    omega
  have hRest :
      relabel embedAfterShort (topEdges (fromRoots r) (2 * t.size + 2)) =
        topEdges (fromRoots r) (2 * t.size + 4) := by
    apply relabel_top
    intro j _
    simp [embedAfterShort]
    omega
  change topEdges (.node (.node .nil t) (fromRoots r)) 0 =
    relabel embedAfterShort (topEdges (.node t (fromRoots r)) 0) ∪ arc 2 1
  simp only [topEdges, Forest.size, relabel_union, Nat.zero_add, Set.union_empty]
  rw [← arc_ordered (show 0 ≤ 2 * t.size + 1 by omega), relabel_arc, h₁,
    show embedAfterShort 0 = 0 from rfl, arc_ordered (Nat.zero_le _),
    hInside, hRest, arc_symm 2 1, arc_ordered (by decide : 1 ≤ 2)]
  change {(0, 2 * (t.size + 1) + 1)} ∪ ({(1, 2)} ∪ topEdges t 3) ∪
    topEdges (fromRoots r) (2 * (t.size + 1) + 2) = _
  rw [show 2 * (t.size + 1) + 1 = 2 * t.size + 3 by omega,
    show 2 * (t.size + 1) + 2 = 2 * t.size + 4 by omega]
  ac_rfl

private theorem contraction_conn (k : ℕ) (hk : 2 ≤ k) (t : Forest) (r : List Forest)
    (hw : weight (t :: r) = k) :
    connectedAt (insertShort (t :: r)) 0 ↔
      Conn (· < 2 * k) (edges (t :: r) 0 ∪ contractedLower k) := by
  let a := 2 * k - 3
  let b := 2 * k - 2
  let C := edges (t :: r) 0 ∪ contractedCore k
  let f := embedAfterShort
  let g := fun x => if x = 1 ∨ x = 2 then a else x - 2
  have hC : ∀ x y, (x, y) ∈ C → x < 2 * k ∧ y < 2 * k := by
    intro x y he
    rcases he with he | he
    · have hh := edges_ordered he
      simp only [hw, Nat.zero_add] at hh
      omega
    · have := contracted_core_ordered hk he
      omega
  have hsub := subdivision_conn (W := (· < 2 * (k + 1))) (f := f) (g := g)
    (a := a) (b := b) (p := 2) (q := 1) hC
    (by dsimp [a]; omega) (by dsimp [b]; omega)
    (by intro x hx; dsimp [f, embedAfterShort]; split <;> omega)
    (by
      intro x _
      dsimp [g, f, embedAfterShort]
      split <;> split <;> omega)
    (by simp [g]) (by simp [g])
    (by
      intro x hx
      by_cases h₀ : x = 0
      · exact Or.inl ⟨0, by omega, by simp [f, embedAfterShort, h₀]⟩
      by_cases h₁ : x = 1
      · exact Or.inr (Or.inr h₁)
      by_cases h₂ : x = 2
      · exact Or.inr (Or.inl h₂)
      exact Or.inl ⟨x - 2, by omega, by
        dsimp [f, embedAfterShort]
        split <;> omega⟩)
  have hw' : weight (insertShort (t :: r)) = k + 1 := (insert_weight t r).trans (congrArg (·+1) hw)
  unfold connectedAt
  simp only [hw', interval, Nat.zero_add, Nat.zero_le, true_and]
  change Conn (· < 2 * (k + 1)) _ ↔ _
  rw [expanded_edges, expanded_rainbow k hk]
  rw [relabel_union] at hsub
  change Conn (· < 2 * (k + 1)) _ ↔ Conn (· < 2 * k) (edges (t :: r) 0 ∪
    (contractedCore k ∪ arc a b))
  convert hsub using 2 <;> dsimp only [C, f, a, b] <;> ac_rfl

private theorem contraction_rotation (k : ℕ) (hk : 2 ≤ k) (t : Forest) (r : List Forest)
    (hw : weight (t :: r) = k) :
    connectedAt (insertShort (t :: r)) 0 ↔
      connectedWith twoShort (turn^[k - 1] (t :: r)) 0 := by
  rw [contraction_conn k hk t r hw]
  have hrot := rotated_conn (B := 2 * k) (j := k - 1)
    (E := edges (t :: r) 0 ∪ contractedLower k) (by omega) (by
      intro x y he
      rcases he with he | he
      · have hh := edges_ordered he
        simp only [hw, Nat.zero_add] at hh
        omega
      · have := contracted_lower_ordered hk he
        omega)
  rw [relabel_union, rotated_lower k hk] at hrot
  have he := turn_iter_edges (k - 1) (t :: r) (by omega)
  rw [hw] at he
  rw [← he] at hrot
  unfold connectedWith
  simp only [turn_iter_weight, hw, interval, Nat.zero_le, true_and, Nat.zero_add]
  exact hrot.symm

-- The contraction and shift give a bijection of the two finite lists.
private theorem doubled_count (m : ℕ) :
    (doubled m).length = ((layouts (m + 2)).filter fun s => secondShort s == 1).length := by
  let k := m + 2
  let shortLayouts := (layouts (m + 2)).filter (fun s => secondShort s == 1)
  let F : List Forest → List Forest := fun s => turn^[k - 1] (deleteShort s)
  have hk : 2 ≤ k := by omega
  have hshort (s : List Forest) :
      s ∈ shortLayouts ↔ s ∈ layouts (m + 2) ∧ secondShort s = 1 := by simp [shortLayouts]
  have hins (t : Forest) (r : List Forest) :
      insertShort (t :: r) ∈ shortLayouts ↔ turn^[k - 1] (t :: r) ∈ doubled m := by
    rw [hshort, layouts_iff _ _ 0, doubled_iff _ _ 0, turn_iter_weight, insert_weight]
    have hs : secondShort (insertShort (t :: r)) = 1 := (second_short_iff _).mpr ⟨t, r, rfl⟩
    simp only [hs, and_true]
    constructor
    · rintro ⟨hw, hc⟩
      have hw' : weight (t :: r) = k := Nat.add_right_cancel hw
      exact ⟨hw', (contraction_rotation k hk t r hw').mp hc⟩
    · rintro ⟨hw, hc⟩
      exact ⟨congrArg (·+1) hw, (contraction_rotation k hk t r hw).mpr hc⟩
  have hinj : (shortLayouts.map F).Nodup := by
    apply List.Nodup.map_on _ ((all_nodup (m + 2)).1.filter _)
    intro s hs t ht he
    obtain ⟨a, r, rfl⟩ := (second_short_iff _).mp ((hshort _).mp hs).2
    obtain ⟨b, q, rfl⟩ := (second_short_iff _).mp ((hshort _).mp ht).2
    have hh : a :: r = b :: q := turn_bijective.1.iterate (k - 1) he
    exact congrArg insertShort hh
  have hp : (doubled m).Perm (shortLayouts.map F) := by
    apply (List.perm_ext_iff_of_nodup (all_nodup m).2 hinj).mpr
    intro s
    rw [List.mem_map]
    constructor
    · intro hs
      obtain ⟨z, hz⟩ := turn_bijective.2.iterate (k - 1) s
      have hw : weight z = k := by
        have h := ((doubled_iff m s 0).mp hs).1
        rw [← hz, turn_iter_weight] at h
        exact h
      cases z with
      | nil => simp at hw
      | cons t r =>
        exact ⟨insertShort (t :: r), (hins t r).mpr (hz.symm ▸ hs), hz⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, r, rfl⟩ := (second_short_iff _).mp ((hshort _).mp hq).2
      exact (hins t r).mp hq
  simpa only [List.length_map] using hp.length_eq

-- Bounds on the numbers of exterior arches and immediate children
private def DegreeBound (d : ℕ) : Forest → Prop
  | .nil => True
  | .node t r => t.roots.length ≤ d ∧ DegreeBound d t ∧ DegreeBound d r

private theorem degree_mono {d e : ℕ} (h : d ≤ e) {f : Forest} (hf : DegreeBound d f) :
    DegreeBound e f := by
  induction f with
  | nil => trivial
  | node t r iht ihr => exact ⟨hf.1.trans h, iht hf.2.1, ihr hf.2.2⟩

private theorem degree_from (d : ℕ) (s : List Forest) :
    DegreeBound d (fromRoots s) ↔ ∀ t ∈ s, t.roots.length ≤ d ∧ DegreeBound d t := by
  induction s with
  | nil => simp [fromRoots, DegreeBound]
  | cons t r ih => simp [fromRoots, DegreeBound, ih, and_assoc]

private theorem degree_invariant {n : ℕ} {s : List Forest} (hs : s ∈ layouts n) :
    s.length ≤ (n + 1)/2 + 1 ∧ DegreeBound (n/2) (fromRoots s) := by
  induction n generalizing s with
  | zero =>
    simp [layouts] at hs
    subst s
    simp [fromRoots, DegreeBound, roots]
  | succ n ih =>
    change s ∈ step (layouts n) at hs
    obtain ⟨⟨l, m, r⟩, hp, rfl⟩ := mem_step.mp hs
    obtain ⟨hlen, hdeg⟩ := ih hp
    change (l ++ m :: r).length ≤ (n + 1)/2 + 1 at hlen
    have hlen' : l.length + r.length ≤ (n + 1)/2 := by
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hparent := (degree_from (n/2) (l ++ m :: r)).mp hdeg
    have hm := hparent m (by simp)
    have hsub {t : Forest} (ht : t ∈ l ∨ t ∈ r) :
        t.roots.length ≤ (n + 1)/2 ∧ DegreeBound ((n + 1)/2) t := by
      have h := hparent t (by simp only [List.mem_append, List.mem_cons]; tauto)
      exact ⟨by omega, degree_mono (by omega) h.2⟩
    constructor
    · simp only [Cut.child, List.length_cons, List.length_append, List.length_nil]
      omega
    · apply (degree_from _ _).mpr
      intro t ht
      simp only [Cut.child, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | ht | rfl
      · exact ⟨by rw [roots_from]; omega, (degree_from _ _).mpr
          (fun q hq => hsub (Or.inl hq))⟩
      · have hh := (degree_from (n/2) m.roots).mp (by simpa only [from_roots] using hm.2) t ht
        exact ⟨by omega, degree_mono (by omega) hh.2⟩
      · exact ⟨by rw [roots_from]; omega, (degree_from _ _).mpr
          (fun q hq => hsub (Or.inr hq))⟩

private theorem layout_length_ge_two {n : ℕ} {s : List Forest} (h : s ∈ layouts (n + 1)) :
    2 ≤ s.length := by
  change s ∈ step (layouts n) at h
  obtain ⟨c, _, rfl⟩ := mem_step.mp h
  simp only [Cut.child, List.length_cons, List.length_append, List.length_nil]
  omega

@[simp] private theorem length_cuts (s : List Forest) : (cuts s).length = s.length := by
  induction s with
  | nil => rfl
  | cons t r ih => simp [cuts, ih]

-- Each first-short parent contributes one child for every cut after its first root.
private theorem second_of_child (c : Cut) : secondShort c.child = firstShort c.left := by
  change firstShort (fromRoots c.left).roots = _
  rw [roots_from]

private theorem cuts_count (s : List Forest) :
    ((cuts s).map Cut.child).countP (fun u => secondShort u == 1) =
      firstShort s * (s.length - 1) := by
  cases s with
  | nil => rfl
  | cons t r =>
    simp only [List.countP_map, Function.comp_def, second_of_child]
    rw [cuts, List.countP_cons, List.countP_map]
    cases t <;> simp [firstShort, rootLeaf, Function.comp_def]

private def score (s : List Forest) : ℤ :=
  (firstShort s : ℤ) * ((s.length - 1 : ℕ) : ℤ)

private theorem score_count (ss : List (List Forest)) :
    (((step ss).filter fun s => secondShort s == 1).length : ℤ) = (ss.map score).sum := by
  rw [← List.countP_eq_length_filter]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [step, List.flatMap_cons, List.countP_append, cuts_count, Nat.cast_add,
      List.map_cons, List.sum_cons]
    rw [show (((List.flatMap (fun s => (cuts s).map Cut.child) ss).countP
        (fun s => secondShort s == 1) : ℕ) : ℤ) = (ss.map score).sum from ih]
    simp [score]

private theorem score_groups (ss : List (List Forest)) (U : ℕ)
    (h : ∀ s ∈ ss, s.length ∈ Finset.Icc 2 U) :
    (ss.map score).sum = ∑ k ∈ Finset.Icc 2 U, firstByGroups ss k * ((k - 1 : ℕ) : ℤ) := by
  induction ss with
  | nil => simp [firstByGroups]
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    simp only [List.map_cons, List.sum_cons, firstByGroups, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem s.length (h s (by simp))]
    · simp [score]
    · intro k _ hne
      simp [Ne.symm hne]

private theorem triangle_count (m : ℕ) :
    ((doubled m).length : ℤ) =
      ∑ k ∈ Finset.Icc 2 ((m + 4)/2), fordTriangle (m + 2) k * ((k - 1 : ℕ) : ℤ) := by
  rw [doubled_count]
  change (((step (layouts (m + 1))).filter fun s => secondShort s == 1).length : ℤ) = _
  rw [score_count]
  have h : m + 2 - 1 = m + 1 := by omega
  simp only [fordTriangle, h]
  apply score_groups
  intro s hs
  rw [Finset.mem_Icc]
  exact ⟨layout_length_ge_two hs, by
    have := (degree_invariant hs).1
    omega⟩

end OMA.Proof_oeis_a354387

theorem OMA.solution : type_of% @OMA.S_oeis_a354387.main := by
  open OMA.Proof_oeis_a354387 in
  exact ⟨all_nodup, layouts_iff, doubled_count, triangle_count⟩
