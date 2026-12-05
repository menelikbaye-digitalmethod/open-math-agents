import OMAStatements.S_mo_137602

open scoped Pointwise

namespace OMA.Mo137602

-- The graph consists of two monochromatic cycles through center, and a path
-- that enters the active cycle at its merge vertex. The first vertex of the
-- path has no predecessor. Only center and the merge have two predecessors.
inductive Vertex
  | center
  | active (i : ℕ)
  | other (i : ℕ)
  | spur (i : ℕ)

structure Stage where
  activeColor : Bool
  m : ℕ
  k : ℕ
  j : ℕ
  s : ℕ
  paint : ℕ → Bool
  hj : j < m
  hs : 0 < s
  lastColor : paint (s - 1) = !activeColor

def valid (P : Stage) : Vertex → Prop
  | .center => True
  | .active i => i < P.m
  | .other i => i < P.k
  | .spur i => i < P.s

def colored (P : Stage) (t : Bool) : Vertex → Prop
  | .center => True
  | .active i => i < P.m ∧ t = P.activeColor
  | .other i => i < P.k ∧ t = !P.activeColor
  | .spur i => i < P.s ∧ t = P.paint i

def edge (P : Stage) (t : Bool) : Vertex → Vertex
  | .center => if t = P.activeColor then .active 0
      else if 0 < P.k then .other 0 else .center
  | .active i => if i + 1 < P.m then .active (i + 1) else .center
  | .other i => if i + 1 < P.k then .other (i + 1) else .center
  | .spur i => if i + 1 < P.s then .spur (i + 1) else .active P.j

def initial : Stage where
  activeColor := false
  m := 1
  k := 0
  j := 0
  s := 1
  paint := fun _ => true
  hj := by decide
  hs := by decide
  lastColor := rfl

-- Unfold the tail of the active cycle into the spur, and traverse the other
-- cycle twice. The new merge sits over the old center.
def Stage.next (P : Stage) : Stage where
  activeColor := !P.activeColor
  m := 2 * P.k + 1
  k := P.m
  j := P.k
  s := P.s + (P.m - P.j)
  paint i := if i < P.s then P.paint i else P.activeColor
  hj := by omega
  hs := by have := P.hs; omega
  lastColor := by
    have := P.hj
    have := P.hs
    simp [if_neg (show ¬ (P.s + (P.m - P.j) - 1 < P.s) by omega)]

def parent (P : Stage) : Vertex → Vertex
  | .center => .center
  | .active i => if i < P.k then .other i
      else if i = P.k then .center else .other (i - (P.k + 1))
  | .other i => .active i
  | .spur i => if i < P.s then .spur i else .active (i - P.s + P.j)

theorem valid_iff_colored (P : Stage) (v : Vertex) :
    valid P v ↔ colored P false v ∨ colored P true v := by
  cases v <;> simp [valid, colored] <;> grind

theorem edge_valid (P : Stage) (t : Bool) (v : Vertex) :
    valid P (edge P t v) := by
  have hj := P.hj
  have hm : 0 < P.m := by omega
  cases v <;> simp only [edge] <;> split_ifs <;> simp_all [valid]

theorem colored_parent (P : Stage) (t : Bool) (v : Vertex)
    (h : colored P.next t v) : colored P t (parent P v) := by
  cases v with
  | center => trivial
  | active i =>
    simp only [colored, Stage.next] at h
    simp only [parent]
    split_ifs <;> (simp_all [colored] <;> omega)
  | other i =>
    simpa [colored, Stage.next, parent] using h
  | spur i =>
    simp only [colored, Stage.next] at h
    have hidx := h.1
    by_cases hi : i < P.s
    · simp only [parent, if_pos hi, colored]
      exact ⟨hi, by simpa only [if_pos hi] using h.2⟩
    · simp only [parent, if_neg hi, colored]
      exact ⟨by omega, by simpa only [if_neg hi] using h.2⟩

set_option maxHeartbeats 1000000 in
theorem parent_edge (P : Stage) (t : Bool) (v : Vertex) (h : colored P.next t v) :
    parent P (edge P.next t v) = edge P t (parent P v) := by
  have hm := P.hj
  have hs := P.hs
  cases v with
  | center =>
    cases t <;> cases hc : P.activeColor <;>
      simp [edge, parent, Stage.next, hc] <;> split_ifs <;> simp_all
  | active i =>
    simp only [colored, Stage.next] at h
    have ht : t ≠ P.activeColor := by
      rw [h.2]
      cases P.activeColor <;> decide
    by_cases hlt : i < P.k
    · by_cases hstep : i + 1 < P.k
      · simp [edge, parent, Stage.next, hlt, hstep,
          show i + 1 < 2 * P.k + 1 by omega]
      · simp [edge, parent, Stage.next, hlt,
          show i + 1 = P.k by omega, show P.k ≤ 2 * P.k by omega]
    · by_cases heq : i = P.k
      · subst i
        by_cases hk : 0 < P.k
        · simp [edge, parent, Stage.next, ht, hk,
            show P.k + 1 < 2 * P.k + 1 by omega]
        · simp [edge, parent, Stage.next, ht, show P.k = 0 by omega]
      · have hlt' : ¬ i + 1 < P.k := by omega
        have heq' : i + 1 ≠ P.k := by omega
        by_cases hstep : i + 1 < 2 * P.k + 1
        · simp [edge, parent, Stage.next, hlt, heq, hlt', heq', hstep,
            show i - (P.k + 1) + 1 < P.k by omega,
            show i + 1 - (P.k + 1) = i - (P.k + 1) + 1 by omega]
        · simp [edge, parent, Stage.next, hlt, heq, hstep,
            show ¬ (i - (P.k + 1) + 1 < P.k) by omega]
  | other i =>
    by_cases hstep : i + 1 < P.m <;> simp [edge, parent, Stage.next, hstep]
  | spur i =>
    simp only [colored, Stage.next] at h
    by_cases hlt : i < P.s
    · have hstep : i + 1 < P.s + (P.m - P.j) := by omega
      by_cases hs' : i + 1 < P.s
      · simp [edge, parent, Stage.next, hlt, hstep, hs']
      · simp [edge, parent, Stage.next, hlt, hstep, hs',
          show i + 1 - P.s = 0 by omega]
    · have hlt' : ¬ i + 1 < P.s := by omega
      by_cases hstep : i + 1 < P.s + (P.m - P.j)
      · simp [edge, parent, Stage.next, hlt, hstep, hlt',
          show i - P.s + P.j + 1 < P.m by omega,
          show i + 1 - P.s + P.j = i - P.s + P.j + 1 by omega]
      · simp [edge, parent, Stage.next, hlt, hstep,
          show ¬ (i - P.s + P.j + 1 < P.m) by omega]

set_option maxHeartbeats 1000000 in
theorem edge_inj (P : Stage) (t : Bool) (u v : Vertex)
    (hu : colored P t u) (hv : colored P t v) (h : edge P t u = edge P t v) :
    u = v := by
  have hj := P.hj
  have hl := P.lastColor
  cases u <;> cases v <;>
    simp only [edge, colored] at * <;> split_ifs at h <;> simp_all <;> grind

set_option maxHeartbeats 1000000 in
theorem edge_merge (P : Stage) (u v : Vertex)
    (hu : colored P false u) (hv : colored P true v)
    (h : edge P false u = edge P true v) :
    edge P false u = Vertex.center ∨ edge P false u = Vertex.active P.j := by
  have hj := P.hj
  have hl := P.lastColor
  cases hc : P.activeColor <;> cases u <;> cases v <;>
    simp only [edge, colored, hc, Bool.not_false, Bool.not_true] at * <;>
    split_ifs at * <;> simp_all

theorem no_edge_to_source (P : Stage) (t : Bool) (u : Vertex) :
    edge P t u ≠ Vertex.spur 0 := by
  cases u <;> simp only [edge] <;> split_ifs <;> simp_all

def Vertices (P : Stage) := {v : Vertex // valid P v}

instance (P : Stage) : Finite (Vertices P) := by
  let encode : Vertices P → Option (Fin P.m ⊕ Fin P.k ⊕ Fin P.s)
    | ⟨.center, _⟩ => none
    | ⟨.active i, hi⟩ => some (.inl ⟨i, hi⟩)
    | ⟨.other i, hi⟩ => some (.inr (.inl ⟨i, hi⟩))
    | ⟨.spur i, hi⟩ => some (.inr (.inr ⟨i, hi⟩))
  let decode : Option (Fin P.m ⊕ Fin P.k ⊕ Fin P.s) → Vertex
    | none => .center
    | some (.inl i) => .active i.val
    | some (.inr (.inl i)) => .other i.val
    | some (.inr (.inr i)) => .spur i.val
  have decode_encode (v : Vertices P) : decode (encode v) = v.val := by
    obtain ⟨v, hv⟩ := v
    cases v <;> rfl
  apply Finite.of_injective encode
  intro u v h
  apply Subtype.ext
  exact (decode_encode u).symm.trans ((congrArg decode h).trans (decode_encode v))

def vertexEdge (P : Stage) (t : Bool) (v : Vertices P) : Vertices P :=
  ⟨edge P t v.val, edge_valid P t v.val⟩

theorem exists_permutation (P : Stage) (t : Bool) :
    ∃ f : Equiv.Perm (Vertices P), ∀ v : {v : Vertices P // colored P t v.val},
      f v.val = vertexEdge P t v.val := by
  apply Equiv.Perm.exists_extending_pair Subtype.val (fun v => vertexEdge P t v.val)
  · exact Subtype.val_injective
  · intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact edge_inj P t _ _ u.property v.property (congrArg Subtype.val h)

noncomputable def permutation (P : Stage) (t : Bool) : Equiv.Perm (Vertices P) :=
  Classical.choose (exists_permutation P t)

-- We use the product of the finite permutation groups. Evaluating each
-- coordinate at its center gives the corresponding vertex at that level.
def stage : ℕ → Stage
  | 0 => initial
  | n + 1 => (stage n).next

instance : TopologicalSpace Vertex := ⊥
instance : DiscreteTopology Vertex := ⟨rfl⟩
instance (P : Stage) : TopologicalSpace (Equiv.Perm (Vertices P)) := ⊥
instance (P : Stage) : DiscreteTopology (Equiv.Perm (Vertices P)) := ⟨rfl⟩

abbrev G := (n : ℕ) → Equiv.Perm (Vertices (stage n))

def centerVertex (P : Stage) : Vertices P := ⟨Vertex.center, trivial⟩

def sourceVertex (P : Stage) : Vertices P := ⟨Vertex.spur 0, P.hs⟩

def value (g : G) (n : ℕ) : Vertex :=
  (g n (centerVertex (stage n))).val

def compatible (g : G) : Prop :=
  ∀ n, parent (stage n) (value g (n + 1)) = value g n

def side (t : Bool) : Set G :=
  {g | compatible g ∧ ∀ n, colored (stage n) t (value g n)}

theorem side_closed (t : Bool) : IsClosed (side t) := by
  have hvalue (n : ℕ) : Continuous (fun g : G => value g n) :=
    (continuous_of_discreteTopology :
      Continuous (fun f : Equiv.Perm (Vertices (stage n)) => (f (centerVertex (stage n))).val)).comp
      (continuous_apply n)
  have hpath (n : ℕ) : IsClosed {g : G | parent (stage n) (value g (n + 1)) = value g n} :=
    isClosed_eq ((continuous_of_discreteTopology : Continuous (parent (stage n))).comp
      (hvalue (n + 1))) (hvalue n)
  have hcolor (n : ℕ) : IsClosed {g : G | colored (stage n) t (value g n)} :=
    (isClosed_discrete {v : Vertex | colored (stage n) t v}).preimage (hvalue n)
  have heq : side t =
      (⋂ n, {g : G | parent (stage n) (value g (n + 1)) = value g n}) ∩
        (⋂ n, {g : G | colored (stage n) t (value g n)}) := by
    ext g
    simp [side, compatible]
  rw [heq]
  exact (isClosed_iInter hpath).inter (isClosed_iInter hcolor)

theorem colored_earlier {g : G} (hg : compatible g) {t : Bool} {m n : ℕ} (h : m ≤ n)
    (hc : colored (stage n) t (value g n)) : colored (stage m) t (value g m) := by
  induction h with
  | refl => exact hc
  | @step n _ ih =>
    apply ih
    rw [← hg n]
    exact colored_parent _ _ _ hc

theorem compatible_mem_union (g : G) (hg : compatible g) :
    g ∈ side false ∪ side true := by
  classical
  by_contra h
  obtain ⟨m, hm⟩ : ∃ m, ¬ colored (stage m) false (value g m) := by
    by_contra! hall
    exact h (Or.inl ⟨hg, hall⟩)
  obtain ⟨n, hn⟩ : ∃ n, ¬ colored (stage n) true (value g n) := by
    by_contra! hall
    exact h (Or.inr ⟨hg, hall⟩)
  have hvalid : valid (stage (max m n)) (value g (max m n)) :=
    (g (max m n) (centerVertex (stage (max m n)))).property
  rcases (valid_iff_colored _ _).mp hvalid with hc | hc
  · exact hm (colored_earlier hg (le_max_left m n) hc)
  · exact hn (colored_earlier hg (le_max_right m n) hc)

noncomputable def shift (t : Bool) : G := fun n => permutation (stage n) t

theorem value_shift (t : Bool) {g : G} (hg : g ∈ side t) (n : ℕ) :
    value (shift t * g) n = edge (stage n) t (value g n) := by
  exact congrArg Subtype.val
    (Classical.choose_spec (exists_permutation (stage n) t) ⟨_, hg.2 n⟩)

theorem shift_compatible (t : Bool) {g : G} (hg : g ∈ side t) :
    compatible (shift t * g) := by
  intro n
  rw [value_shift t hg, value_shift t hg]
  change parent (stage n) (edge (stage n).next t (value g (n + 1))) =
    edge (stage n) t (value g n)
  rw [parent_edge (stage n) t _ (hg.2 (n + 1)), hg.1 n]

theorem union_inclusion :
    shift false • side false ∪ shift true • side true ⊆ side false ∪ side true := by
  rintro x (hx | hx)
  · obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.mp hx
    exact compatible_mem_union _ (shift_compatible false hg)
  · obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.mp hx
    exact compatible_mem_union _ (shift_compatible true hg)

-- A point with two incoming colors has to lie over center at every level:
-- both possible merge locations at a finer level project to center.
theorem intersection_inclusion :
    shift false • side false ∩ shift true • side true ⊆ side false ∩ side true := by
  rintro x ⟨hx, hy⟩
  obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨h, hh, heq⟩ := Set.mem_smul_set.mp hy
  change shift true * h = shift false * g at heq
  change shift false * g ∈ side false ∩ side true
  have hpath := shift_compatible false hg
  have hcenter (n : ℕ) : value (shift false * g) n = Vertex.center := by
    have he : value (shift false * g) (n + 1) = value (shift true * h) (n + 1) :=
      congrArg (fun x => value x (n + 1)) heq.symm
    rw [value_shift false hg, value_shift true hh] at he
    rw [← hpath n, value_shift false hg]
    rcases edge_merge (stage (n + 1)) _ _ (hg.2 (n + 1)) (hh.2 (n + 1)) he with hmerge | hmerge
    · rw [hmerge]
      rfl
    · rw [hmerge]
      change parent (stage n) (Vertex.active (stage n).k) = Vertex.center
      simp [parent]
  exact ⟨⟨hpath, fun n => by rw [hcenter]; trivial⟩,
    ⟨hpath, fun n => by rw [hcenter]; trivial⟩⟩

noncomputable def source : G := by
  classical
  exact fun n => Equiv.swap (centerVertex (stage n)) (sourceVertex (stage n))

theorem source_value (n : ℕ) : value source n = Vertex.spur 0 := by
  classical
  exact congrArg Subtype.val
    (Equiv.swap_apply_left (centerVertex (stage n)) (sourceVertex (stage n)))

theorem source_in_union : source ∈ side false ∪ side true := by
  apply compatible_mem_union
  intro n
  rw [source_value, source_value]
  simp [parent, (stage n).hs]

theorem source_not_in_translation (t : Bool) : source ∉ shift t • side t := by
  intro hx
  obtain ⟨g, hg, heq⟩ := Set.mem_smul_set.mp hx
  change shift t * g = source at heq
  have he : value (shift t * g) 0 = value source 0 := congrArg (fun x => value x 0) heq
  rw [value_shift t hg, source_value] at he
  exact no_edge_to_source _ _ _ he

universe u

def liftedSide (t : Bool) : Set (ULift.{u} G) := ULift.down ⁻¹' side t

theorem liftedSide_closed (t : Bool) : IsClosed (liftedSide.{u} t) :=
  (side_closed t).preimage continuous_uliftDown

theorem lifted_shift_mem (t : Bool) (x : ULift.{u} G) :
    x ∈ ULift.up (shift t) • liftedSide t ↔ x.down ∈ shift t • side t := by
  simp only [Set.mem_smul_set]
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨g.down, hg, congrArg ULift.down he⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨ULift.up g, hg, congrArg ULift.up he⟩

end OMA.Mo137602

open OMA.Mo137602

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137602.main) := by
  intro h
  have he := (h (ULift G) (liftedSide false) (liftedSide true)
    (ULift.up (shift false)) (ULift.up (shift true)) 1 1
    (liftedSide_closed false).isCompact (liftedSide_closed false)
    (liftedSide_closed true).isCompact (liftedSide_closed true)
    (by
      simp only [one_smul, Set.subset_def, Set.mem_union, lifted_shift_mem]
      exact fun _ hx => union_inclusion hx)
    (by
      simp only [one_smul, Set.subset_def, Set.mem_inter_iff, lifted_shift_mem]
      exact fun _ hx => intersection_inclusion hx)).1
  have hs : ULift.up source ∈ ULift.up (shift false) • liftedSide false ∪
      ULift.up (shift true) • liftedSide true := by
    rw [he, one_smul]
    exact source_in_union
  simp only [Set.mem_union, lifted_shift_mem] at hs
  exact hs.elim (source_not_in_translation false) (source_not_in_translation true)
