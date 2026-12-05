import OMAStatements.S_oeis_a163029

/-! Peter Kagey’s six-state transfer proof, recorded at https://oeis.org/A163029
on May 8, 2019. See also Chaim Goodman-Strauss, https://oeis.org/A163029/a163029.pdf. -/

namespace ThreeColumnTransfer

open Relation

variable {A B : Type*}

/-- Edges in a graph cut into a prefix and its newly appended boundary. -/
def joined (old : A → A → Prop) (new : B → B → Prop) (bond : A → B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => old a b
  | .inr a, .inr b => new a b
  | .inl a, .inr b => bond a b
  | .inr b, .inl a => bond a b

/-- Adjacency after replacing each excursion into the prefix by one boundary edge. -/
def contracted (old : A → A → Prop) (new : B → B → Prop) (bond : A → B → Prop)
    (b c : B) : Prop :=
  new b c ∨ ∃ x y, bond x b ∧ ReflTransGen old x y ∧ bond y c

private theorem lift_old {old : A → A → Prop} {new : B → B → Prop}
    {bond : A → B → Prop} {x y : A} (h : ReflTransGen old x y) :
    ReflTransGen (joined old new bond) (.inl x) (.inl y) := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail edge

/-- If a prefix vertex reaches the appended row, its original component
already contains a vertex across one of the bonds. -/
theorem first_bond {old : A → A → Prop} {new : B → B → Prop} {bond : A → B → Prop}
    {x : A} {b : B} (h : ReflTransGen (joined old new bond) (.inl x) (.inr b)) :
    ∃ y c, ReflTransGen old x y ∧ bond y c := by
  generalize e : (Sum.inr b : A ⊕ B) = z at h
  have aux (z : A ⊕ B) (hz : ReflTransGen (joined old new bond) (.inl x) z) :
      (∃ y c, ReflTransGen old x y ∧ bond y c) ∨
        ∃ y, z = .inl y ∧ ReflTransGen old x y := by
    induction hz with
    | refl => exact Or.inr ⟨x, rfl, .refl⟩
    | @tail a z _ edge ih =>
      rcases ih with done | ⟨y, rfl, path⟩
      · exact Or.inl done
      · cases z with
        | inl y' => exact Or.inr ⟨y', rfl, path.tail edge⟩
        | inr c => exact Or.inl ⟨y, c, path, edge⟩
  rcases aux z h with hy | ⟨_, hy, _⟩
  · exact hy
  · rw [← e] at hy
    cases hy

/-- A single old vertex can reach the new row exactly when its old
component has a bond. This also applies when the full graph is disconnected. -/
theorem can_reach_boundary_iff {old : A → A → Prop} {new : B → B → Prop}
    {bond : A → B → Prop} {x : A} :
    (∃ b, ReflTransGen (joined old new bond) (.inl x) (.inr b)) ↔
      ∃ y c, ReflTransGen old x y ∧ bond y c := by
  refine ⟨fun ⟨_,h⟩ => first_bond h, ?_⟩
  rintro ⟨y,c,hxy,hc⟩
  exact ⟨c,(lift_old hxy).tail hc⟩

/-- The compressed boundary graph preserves reachability between boundary
vertices. An old component can participate in a walk only through its bonds. -/
theorem reachable_contracted_iff {old : A → A → Prop} {new : B → B → Prop}
    {bond : A → B → Prop} {b c : B} :
    ReflTransGen (joined old new bond) (.inr b) (.inr c) ↔
      ReflTransGen (contracted old new bond) b c := by
  constructor
  · intro h
    have aux (z : A ⊕ B) (hz : ReflTransGen (joined old new bond) (.inr b) z) :
        match z with
        | .inl y => ∃ c x, ReflTransGen (contracted old new bond) b c ∧
            bond x c ∧ ReflTransGen old x y
        | .inr c => ReflTransGen (contracted old new bond) b c := by
      induction hz with
      | refl => exact .refl
      | @tail a z _ edge ih =>
        cases a with
        | inl y =>
          obtain ⟨c,x,hc,hx,hxy⟩ := ih
          cases z with
          | inl t => exact ⟨c,x,hc,hx,hxy.tail edge⟩
          | inr d => exact hc.tail (Or.inr ⟨x,y,hx,hxy,edge⟩)
        | inr c =>
          cases z with
          | inl y => exact ⟨c,y,ih,edge,.refl⟩
          | inr d => exact ih.tail (Or.inl edge)
    exact aux _ h
  · intro h
    induction h with
    | refl => exact .refl
    | @tail d e _ edge ih =>
      rcases edge with he | ⟨x,y,hx,hxy,hy⟩
      · exact ih.tail he
      · exact ((ih.tail (c := Sum.inl x) hx).trans (lift_old hxy)).tail hy

/-- With exactly two nonadjacent vertices in the appended row, they are
connected precisely if the two bonds meet the same old component. -/
theorem two_boundary_iff {old : A → A → Prop} {new : B → B → Prop}
    {bond : A → B → Prop} {b c : B} (hne : b ≠ c)
    (hcover : ∀ z, z = b ∨ z = c) (hGap : ¬new b c) :
    ReflTransGen (joined old new bond) (.inr b) (.inr c) ↔
      ∃ x y, bond x b ∧ ReflTransGen old x y ∧ bond y c := by
  rw [reachable_contracted_iff]
  constructor
  · intro h
    have aux (z : B) (hz : ReflTransGen (contracted old new bond) b z) :
        z = b ∨ contracted old new bond b c := by
      induction hz with
      | refl => exact Or.inl rfl
      | @tail x z _ he ih =>
        rcases ih with rfl | hd
        · rcases hcover z with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr he
        · exact Or.inr hd
    exact ((aux c h).resolve_left hne.symm).resolve_left hGap
  · intro h
    exact ReflTransGen.single (Or.inr h)

/-- Suppose the prefix has a symmetric adjacency relation. The full graph is
connected precisely when every old component has a bond to the new row and
the contracted boundary is connected. -/
theorem joined_boundary_connected {old : A → A → Prop} {new : B → B → Prop}
    {bond : A → B → Prop} [Std.Symm old] [Nonempty B] :
    (∀ x y, ReflTransGen (joined old new bond) x y) ↔
      (∀ x, ∃ y c, ReflTransGen old x y ∧ bond y c) ∧
      ∀ b c, ReflTransGen (contracted old new bond) b c := by
  constructor
  · intro h
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨fun x => first_bond (h (.inl x) (.inr b)),
      fun b c => reachable_contracted_iff.mp (h (.inr b) (.inr c))⟩
  · rintro ⟨hold, hnew⟩ x y
    have out (z : A ⊕ B) :
        ∃ c, ReflTransGen (joined old new bond) z (.inr c) ∧
          ReflTransGen (joined old new bond) (.inr c) z := by
      cases z with
      | inr c => exact ⟨c,.refl,.refl⟩
      | inl x =>
        obtain ⟨y,c,hxy,hbond⟩ := hold x
        exact ⟨c,(lift_old hxy).tail hbond,
          (ReflTransGen.single (b := Sum.inl y) hbond).trans (lift_old (symm hxy))⟩
    obtain ⟨a,ha,_⟩ := out x
    obtain ⟨b,_,hb⟩ := out y
    exact ha.trans ((reachable_contracted_iff.mpr (hnew a b)).trans hb)

private theorem map_path {V W : Type*} {r : V → V → Prop} {t : W → W → Prop}
    (f : V → W) (hf : ∀ {a b}, r a b → t (f a) (f b)) {a b : V}
    (h : ReflTransGen r a b) : ReflTransGen t (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hf h)

open SimpleGraph

/-- Splitting a simple graph along a decidable vertex set gives the precise
connection test at the boundary in terms of induced reachability. -/
theorem preconnected_split_iff {V : Type*} (G : SimpleGraph V) (s : Set V)
    [DecidablePred (· ∈ s)] [Nonempty (sᶜ : Set V)] :
    G.Preconnected ↔
      (∀ x : s, ∃ y : s, ∃ b : (sᶜ : Set V),
        (G.induce s).Reachable x y ∧ G.Adj y b) ∧
      ∀ b c : (sᶜ : Set V), ReflTransGen (contracted (G.induce s).Adj
        (G.induce sᶜ).Adj (fun x b => G.Adj (x : V) (b : V))) b c := by
  let bond := fun (x : s) (b : (sᶜ : Set V)) => G.Adj (x : V) (b : V)
  let e := Equiv.Set.sumCompl s
  let J := joined (G.induce s).Adj (G.induce sᶜ).Adj bond
  have adj (u v : s ⊕ (sᶜ : Set V)) : J u v ↔ G.Adj (e u) (e v) := by
    cases u <;> cases v <;>
      simp [e, J, joined, bond, SimpleGraph.induce, G.adj_comm]
  have he : G.Preconnected ↔ ∀ u v, ReflTransGen J u v := by
    constructor
    · intro h u v
      have hh := map_path e.symm (t := J) (r := G.Adj) (fun {a b} hab => by
        apply (adj _ _).2
        simpa only [Equiv.apply_symm_apply] using hab)
        ((G.reachable_iff_reflTransGen _ _).1 (h (e u) (e v)))
      simpa only [Equiv.symm_apply_apply] using hh
    · intro h u v
      apply (G.reachable_iff_reflTransGen _ _).2
      simpa only [Equiv.apply_symm_apply] using
        map_path e (fun {a b} hab => (adj a b).1 hab) (h (e.symm u) (e.symm v))
  rw [he]
  let : Std.Symm (G.induce s).Adj := (G.induce s).symm
  simpa only [J, bond, reachable_eq_reflTransGen] using
    (joined_boundary_connected (old := (G.induce s).Adj) (new := (G.induce sᶜ).Adj)
      (bond := bond))

/-- A grid edge across a row cut is vertical and connects the two rows
immediately bordering that cut. -/
theorem grid_crossing_cut {n w k : ℕ} {a b : Fin n × Fin w}
    (ha : a.1.val < k) (hb : k ≤ b.1.val) :
    (pathGraph n □ pathGraph w).Adj a b ↔
      a.1.val + 1 = k ∧ b.1.val = k ∧ a.2 = b.2 := by
  rw [boxProd_adj, pathGraph_adj]
  constructor
  · rintro (⟨hr | hr, hc⟩ | ⟨_, hr⟩)
    · exact ⟨by omega, by omega, hc⟩
    · omega
    · have he := congrArg Fin.val hr
      omega
  · rintro ⟨hr,hb',hc⟩
    exact Or.inl ⟨Or.inl (hr.trans hb'.symm),hc⟩

theorem grid_crossing {n w k : ℕ} {a b : Fin n × Fin w}
    (ha : a.1.val < k) (hb : b.1.val = k) :
    (pathGraph n □ pathGraph w).Adj a b ↔
      a.1.val + 1 = k ∧ a.2 = b.2 := by
  rw [grid_crossing_cut ha (by omega)]
  simp [hb]

/-- A connected prefix cannot contain a component stranded strictly above
the row that meets an appended occupied row. -/
theorem prefix_reaches_row {n w k : ℕ} {S : Set (Fin n × Fin w)}
    (hconn : ((pathGraph n □ pathGraph w).induce S).Preconnected)
    (hboundary : ∃ x ∈ S, k ≤ x.1.val) :
    let earlier : Set S := {x | x.val.1.val < k}
    ∀ x : earlier, ∃ y : earlier, ((pathGraph n □ pathGraph w).induce S |>.induce earlier).Reachable x y ∧
      y.val.val.1.val + 1 = k := by
  let G := (pathGraph n □ pathGraph w).induce S
  let earlier : Set S := {x | x.val.1.val < k}
  have mem (x : S) : x ∈ earlier ↔ x.val.1.val < k := Iff.rfl
  change ∀ x : earlier, ∃ y : earlier, (G.induce earlier).Reachable x y ∧ y.val.val.1.val + 1 = k
  classical
  obtain ⟨b,hb,hbr⟩ := hboundary
  let : Nonempty (earlierᶜ : Set S) := ⟨⟨⟨b,hb⟩, by
    change ¬ b.1.val < k
    exact not_lt_of_ge hbr⟩⟩
  intro x
  obtain ⟨y,c,hy,hc⟩ := (preconnected_split_iff G earlier).mp hconn |>.1 x
  have hylt : y.val.val.1.val < k := (mem y.val).mp y.property
  have hcge : k ≤ c.val.val.1.val :=
    le_of_not_gt (fun h => c.property ((mem c.val).mpr h))
  exact ⟨y,hy,((grid_crossing_cut hylt hcge).mp hc).1⟩

/-- A connected set that meets the top and bottom rows meets every intermediate
row. This justifies the use of nonempty masks at every stage of the transfer. -/
theorem every_intermediate_row {n w : ℕ} {S : Set (Fin n × Fin w)}
    (hconn : ((pathGraph n □ pathGraph w).induce S).Preconnected)
    (htop : ∃ x ∈ S, x.1.val = 0) (hbottom : ∃ x ∈ S, x.1.val = n-1)
    (k : Fin n) : ∃ x ∈ S, x.1 = k := by
  by_cases hk : k.val = 0
  · obtain ⟨x,hx,hr⟩ := htop
    exact ⟨x,hx,Fin.ext (hr.trans hk.symm)⟩
  classical
  let G := (pathGraph n □ pathGraph w).induce S
  let earlier : Set S := {x | x.val.1.val < k.val}
  obtain ⟨p,hp,hpr⟩ := htop
  obtain ⟨b,hb,hbr⟩ := hbottom
  let px : earlier := ⟨⟨p,hp⟩,by change p.1.val < k.val; omega⟩
  let : Nonempty (earlierᶜ : Set S) := ⟨⟨⟨b,hb⟩, by
    change ¬ b.1.val < k.val
    have := k.isLt
    omega⟩⟩
  obtain ⟨y,c,_,hc⟩ := (preconnected_split_iff G earlier).mp hconn |>.1 px
  have hylt : y.val.val.1.val < k.val := y.property
  have hcge : k.val ≤ c.val.val.1.val := le_of_not_gt c.property
  exact ⟨c.val.val,c.val.property,Fin.ext (((grid_crossing_cut hylt hcge).mp hc).2.1)⟩

/-- On the three-cell frontier, the only pair whose connectivity is
not forced by occupancy and horizontal adjacency is the pair of outer cells. -/
theorem frontier_relation {R : Fin 3 → Fin 3 → Prop} {present : Fin 3 → Prop}
    (hvalid : ∀ i j, R i j → present i ∧ present j)
    (hrefl : ∀ i, present i → R i i)
    (hsymm : ∀ i j, R i j → R j i)
    (hadj : ∀ i j, i.val + 1 = j.val → present i → present j → R i j)
    (i j : Fin 3) :
    R i j ↔ present i ∧ present j ∧
      (i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 ∨ R 0 2) := by
  let nearby := i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
  have houter (h : ¬ nearby) : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_two]
    have := i.isLt
    have := j.isLt
    dsimp [nearby] at h
    omega
  constructor
  · intro hij
    refine ⟨(hvalid i j hij).1,(hvalid i j hij).2,?_⟩
    by_cases hclose : nearby
    · exact Or.inl hclose
    · right
      rcases houter hclose with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hij
      · exact hsymm _ _ hij
  · rintro ⟨hi,hj, h⟩
    by_cases hclose : nearby
    · dsimp [nearby] at hclose
      obtain hEq | hAdj | hAdj :
          i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by omega
      · obtain rfl : i = j := Fin.ext hEq
        exact hrefl _ hi
      · exact hadj _ _ hAdj hi hj
      · exact hsymm _ _ (hadj _ _ hAdj hj hi)
    · have hends := h.resolve_left hclose
      rcases houter hclose with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hends
      · exact hsymm _ _ hends

end ThreeColumnTransfer


namespace ThreeColumnTransfer
open Finset

abbrev Cell (n : ℕ) := Fin n × Fin 3

/-- A board ending just before the row `k`. -/
abbrev Earlier (n : ℕ) (k : Fin n) :=
  {S : Finset (Cell n) // ∀ p ∈ S, p.1 < k}

/-- A board that may include the row `k`. -/
abbrev Through (n : ℕ) (k : Fin n) :=
  {S : Finset (Cell n) // ∀ p ∈ S, p.1 ≤ k}

private def rowEmbedding {n : ℕ} (k : Fin n) : Fin 3 ↪ Cell n :=
  ⟨fun j => (k,j), fun _ _ e => congrArg Prod.snd e⟩

def attachRow {n : ℕ} {k : Fin n} (S : Earlier n k) (R : Finset (Fin 3)) :
    Through n k :=
  ⟨S.val ∪ R.map (rowEmbedding k), by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (S.property p h).le
    · obtain ⟨_,_,rfl⟩ := mem_map.mp h
      exact le_rfl⟩

def removeRow {n : ℕ} {k : Fin n} (S : Through n k) : Earlier n k :=
  ⟨S.val.filter (fun p => p.1 < k), fun _ hp => (mem_filter.mp hp).2⟩

def extractRow {n : ℕ} {k : Fin n} (S : Through n k) : Finset (Fin 3) :=
  univ.filter (fun j => (k,j) ∈ S.val)

@[simp] theorem mem_extractRow {n : ℕ} {k : Fin n} (S : Through n k)
    (j : Fin 3) : j ∈ extractRow S ↔ (k,j) ∈ S.val := by
  simp [extractRow]

private theorem row_member {n : ℕ} {k : Fin n} (R : Finset (Fin 3)) (p : Cell n) :
    p ∈ R.map (rowEmbedding k) ↔ p.1 = k ∧ p.2 ∈ R := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact ⟨rfl,hj⟩
  · rintro ⟨hr,hc⟩
    exact mem_map.mpr ⟨p.2,hc,Prod.ext hr.symm rfl⟩

/-- A board ending at a given row decomposes bijectively into its preceding
board and the mask of the last row. -/
def equivAppend {n : ℕ} (k : Fin n) :
    Earlier n k × Finset (Fin 3) ≃ Through n k where
  toFun z := attachRow z.1 z.2
  invFun S := (removeRow S, extractRow S)
  left_inv := by
    rintro ⟨S,R⟩
    apply Prod.ext
    · apply Subtype.ext
      ext p
      change p ∈ (S.val ∪ R.map (rowEmbedding k)).filter (fun z => z.1 < k) ↔ p ∈ S.val
      rw [mem_filter,mem_union,row_member]
      exact ⟨fun ⟨h,hl⟩ => h.resolve_right (fun hk => hl.ne hk.1),
        fun h => ⟨Or.inl h,S.property p h⟩⟩
    · ext j
      rw [mem_extractRow]
      change (k,j) ∈ S.val ∪ R.map (rowEmbedding k) ↔ j ∈ R
      rw [mem_union,row_member]
      exact ⟨fun h => (h.resolve_left (fun hs => lt_irrefl k (S.property _ hs))).2,
        fun h => Or.inr ⟨rfl,h⟩⟩
  right_inv := by
    intro S
    apply Subtype.ext
    ext p
    change p ∈ (removeRow S).val ∪ (extractRow S).map (rowEmbedding k) ↔ p ∈ S.val
    rw [mem_union,row_member,mem_extractRow]
    change p ∈ S.val.filter (fun z => z.1 < k) ∨
      (p.1 = k ∧ (k,p.2) ∈ S.val) ↔ p ∈ S.val
    rw [mem_filter]
    constructor
    · rintro (⟨hp,_⟩ | ⟨he,hp⟩)
      · exact hp
      · exact (show (k,p.2) = p from Prod.ext he.symm rfl) ▸ hp
    · intro hp
      rcases (S.property p hp).lt_or_eq with hlt | he
      · exact Or.inl ⟨hp,hlt⟩
      · exact Or.inr ⟨he,(show p = (k,p.2) from Prod.ext he rfl) ▸ hp⟩

/-- The preceding board of a row is a board through its immediate predecessor. -/
def predecessorEquiv {n : ℕ} {k j : Fin n} (hk : j.val + 1 = k.val) :
    Earlier n k ≃ Through n j :=
  Equiv.subtypeEquivRight (fun _ => by
    constructor
    · intro h p hp
      have hlt := h p hp
      change p.1.val < k.val at hlt
      change p.1.val ≤ j.val
      omega
    · intro h p hp
      have hle := h p hp
      change p.1.val ≤ j.val at hle
      change p.1.val < k.val
      omega)

/-- Before row zero the only board is empty. -/
theorem earlier_empty {n : ℕ} {k : Fin n} (hk : k.val = 0) (S : Earlier n k) :
    S.val = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hlt := S.property p hp
  change p.1.val < k.val at hlt
  omega

end ThreeColumnTransfer


namespace ThreeColumnTransfer

open Finset

/-- A nonempty row mask and the possible separation of its two outer cells. -/
structure RowState where
  mask : Fin 8
  splitOuter : Bool
  deriving DecidableEq

def mask (n : ℕ) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩

def representative (state : Fin 6) : RowState :=
  ![⟨mask 1,false⟩,⟨mask 2,false⟩,⟨mask 3,false⟩,
    ⟨mask 5,false⟩,⟨mask 7,false⟩,⟨mask 5,true⟩] state

/-- Which reflection class contains the row's component pattern. -/
def stateClass (state : RowState) : Fin 6 :=
  match state.mask.val with
  | 1 | 4 => 0
  | 2 => 1
  | 3 | 6 => 2
  | 5 => if state.splitOuter then 5 else 3
  | _ => 4

def admissible (state : RowState) : Prop :=
  state.mask.val ≠ 0 ∧ (state.splitOuter = true → state.mask.val = 5)

instance (s : RowState) : Decidable (admissible s) := by unfold admissible; infer_instance

/-- A transition keeps every previous component incident to the new row.
The new outer vertices are joined directly through their middle vertex when
possible, or through an old component containing both columns. -/
def appendRow (old : RowState) (row : Fin 8) : Option RowState :=
  let overlap := old.mask.val &&& row.val
  if row.val = 0 ∨ (if old.splitOuter then overlap ≠ 5 else overlap = 0) then none
  else some ⟨row, row.val == 5 && (old.splitOuter || overlap != 5)⟩

def countExtensions (old : RowState) (dest : Fin 6) : ℕ :=
  ((univ : Finset (Fin 8)).filter fun row =>
    (appendRow old row).map stateClass = some dest).card

def table : Fin 6 → Fin 6 → ℕ := ![
  ![1,0,1,0,1,1],
  ![0,1,2,0,1,0],
  ![1,1,2,0,1,1],
  ![2,0,2,1,1,0],
  ![2,1,2,1,1,0],
  ![0,0,0,0,1,1]]

/-- The width-three transition table counts all legal row masks, including
the mirror images of the chosen representatives. -/
theorem countExtensions_eq_table (m : Fin 8) (sp : Bool) (dest : Fin 6)
    (h : admissible ⟨m,sp⟩) :
    countExtensions ⟨m,sp⟩ dest = table (stateClass ⟨m,sp⟩) dest := by
  revert h m sp dest
  decide

/-- The transition code represents the exact subset of occupied columns. -/
def encodeRow (R : Finset (Fin 3)) : Fin 8 :=
  mask ((if 0 ∈ R then 1 else 0) + (if 1 ∈ R then 2 else 0) + (if 2 ∈ R then 4 else 0))

def decodeRow (m : Fin 8) : Finset (Fin 3) :=
  univ.filter (fun i : Fin 3 => m.val.testBit i.val)

theorem encode_decode_row (m : Fin 8) : encodeRow (decodeRow m) = m := by
  revert m
  decide

theorem decode_encode_row (R : Finset (Fin 3)) : decodeRow (encodeRow R) = R := by
  revert R
  decide

def rowMaskEquiv : Finset (Fin 3) ≃ Fin 8 :=
  ⟨encodeRow, decodeRow, decode_encode_row, encode_decode_row⟩

theorem encode_inter (R S : Finset (Fin 3)) :
    (encodeRow (R ∩ S)).val = (encodeRow R).val &&& (encodeRow S).val := by
  revert R S
  decide

end ThreeColumnTransfer


namespace ThreeColumnTransfer

/-- The frontier states group rows up to horizontal reflection. The last
coordinate counts the disconnected frontier supported on the two outer cells. -/
def advance (v : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![v 0 + v 2 + 2*v 3 + 2*v 4, v 1 + v 2 + v 4,
    v 0 + 2*v 1 + 2*v 2 + 2*v 3 + 2*v 4, v 3 + v 4,
    v 0 + v 1 + v 2 + v 3 + v 4 + v 5, v 0 + v 2 + v 5]

def connectedCount (v : Fin 6 → ℤ) : ℤ := v 0 + v 1 + v 2 + v 3 + v 4

private def obs0 (v : Fin 6 → ℤ) : ℤ := 1 * v 0 + 1 * v 1 + 1 * v 2 + 1 * v 3 + 1 * v 4

private def obs1 (v : Fin 6 → ℤ) : ℤ := 3 * v 0 + 4 * v 1 + 5 * v 2 + 6 * v 3 + 7 * v 4 + 1 * v 5

private def obs2 (v : Fin 6 → ℤ) : ℤ := 16 * v 0 + 21 * v 1 + 25 * v 2 + 29 * v 3 + 33 * v 4 + 8 * v 5

private def obs3 (v : Fin 6 → ℤ) : ℤ := 82 * v 0 + 104 * v 1 + 128 * v 2 + 144 * v 3 + 165 * v 4 + 41 * v 5

private def obs4 (v : Fin 6 → ℤ) : ℤ := 416 * v 0 + 525 * v 1 + 648 * v 2 + 729 * v 3 + 833 * v 4 + 206 * v 5

private def obs5 (v : Fin 6 → ℤ) : ℤ := 2103 * v 0 + 2654 * v 1 + 3276 * v 2 + 3690 * v 3 + 4215 * v 4 + 1039 * v 5

private def obs6 (v : Fin 6 → ℤ) : ℤ := 10633 * v 0 + 13421 * v 1 + 16563 * v 2 + 18663 * v 3 + 21317 * v 4 + 5254 * v 5

private theorem step0 (v : Fin 6 → ℤ) : obs0 (advance v) = obs1 v := by
  simp [obs0, obs1, advance]
  ring

private theorem step1 (v : Fin 6 → ℤ) : obs1 (advance v) = obs2 v := by
  simp [obs1, obs2, advance]
  ring

private theorem step2 (v : Fin 6 → ℤ) : obs2 (advance v) = obs3 v := by
  simp [obs2, obs3, advance]
  ring

private theorem step3 (v : Fin 6 → ℤ) : obs3 (advance v) = obs4 v := by
  simp [obs3, obs4, advance]
  ring

private theorem step4 (v : Fin 6 → ℤ) : obs4 (advance v) = obs5 v := by
  simp [obs4, obs5, advance]
  ring

private theorem step5 (v : Fin 6 → ℤ) : obs5 (advance v) = obs6 v := by
  simp [obs5, obs6, advance]
  ring

/-- The five connected frontier counts satisfy Kagey's recurrence after every
six transfers, independent of the initial vector. -/
theorem transfer_recurrence (v : Fin 6 → ℤ) :
    connectedCount (advance (advance (advance (advance (advance (advance v)))))) =
      7 * connectedCount (advance (advance (advance (advance (advance v))))) -
      11 * connectedCount (advance (advance (advance (advance v)))) +
      6 * connectedCount (advance (advance (advance v))) +
      connectedCount (advance (advance v)) - 7 * connectedCount (advance v) +
      connectedCount v := by
  have h : connectedCount = obs0 := by
    funext v
    simp [connectedCount, obs0]
  rw [h]
  simp only [step0, step1, step2, step3, step4, step5]
  unfold obs0 obs1 obs2 obs3 obs4 obs5 obs6
  ring

end ThreeColumnTransfer

namespace ThreeColumnTransfer

open SimpleGraph
open OMA.S_oeis_a163029

/-- The official target's path condition is equivalent to occupation of
every row once the induced graph is preconnected and the height is positive. -/
theorem good_iff_preconnected_rows {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin 3)) :
    good S ↔ (ones S).Preconnected ∧
      ∀ r : Fin n, ∃ x ∈ S, x.1 = r := by
  constructor
  · rintro ⟨h,⟨p,q,hp,hq,_⟩⟩
    refine ⟨h.preconnected, ?_⟩
    exact every_intermediate_row h.preconnected
      ⟨p.val,p.property,hp⟩ ⟨q.val,q.property,hq⟩
  · rintro ⟨h,rows⟩
    obtain ⟨p,hp,hrowP⟩ := rows ⟨0,hn⟩
    obtain ⟨q,hq,hrowQ⟩ := rows ⟨n - 1, by omega⟩
    let a : (S : Set (Fin n × Fin 3)) := ⟨p,hp⟩
    let b : (S : Set (Fin n × Fin 3)) := ⟨q,hq⟩
    let : Nonempty (S : Set (Fin n × Fin 3)) := ⟨a⟩
    refine ⟨⟨h⟩, ⟨a,b,congrArg Fin.val hrowP,congrArg Fin.val hrowQ,h a b⟩⟩

end ThreeColumnTransfer

namespace ThreeColumnTransfer
open SimpleGraph Relation Finset OMA.S_oeis_a163029
open Classical

variable {n : ℕ} {k j : Fin n}

private abbrev Old (S : Earlier n k) := {p : Cell n // p ∈ S.val}
private abbrev Fresh (R : Finset (Fin 3)) := {i : Fin 3 // i ∈ R}
private abbrev Appended (S : Earlier n k) (R : Finset (Fin 3)) :=
  {p : Cell n // p ∈ (attachRow S R).val}

private def glued {S : Earlier n k} {R : Finset (Fin 3)} :
    Old S ⊕ Fresh R → Appended S R
  | .inl p => ⟨p.val, mem_union_left _ p.property⟩
  | .inr i => ⟨(k,i.val), mem_union_right _ (mem_map.mpr ⟨i.val,i.property,rfl⟩)⟩

private theorem glued_bijective (S : Earlier n k) (R : Finset (Fin 3)) :
    Function.Bijective (glued (S := S) (R := R)) := by
  constructor
  · intro p q hk
    have he := congrArg Subtype.val hk
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        exact congrArg Sum.inl (Subtype.ext he)
      | inr q =>
        have hr : p.val.1 = k := congrArg Prod.fst he
        exact False.elim ((S.property p.val p.property).ne hr)
    | inr p =>
      cases q with
      | inl q =>
        have hr : k = q.val.1 := congrArg Prod.fst he
        exact False.elim ((S.property q.val q.property).ne hr.symm)
      | inr q =>
        exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨p,hp⟩
    rcases mem_union.mp hp with known | fresh
    · exact ⟨.inl ⟨p,known⟩, rfl⟩
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp fresh
      exact ⟨.inr ⟨i,hi⟩,rfl⟩

private abbrev oldEdge (S : Earlier n k) : Old S → Old S → Prop :=
  (ones S.val).Adj

private abbrev newEdge (R : Finset (Fin 3)) : Fresh R → Fresh R → Prop :=
  fun a b => (pathGraph 3).Adj a.val b.val

private def bond (S : Earlier n k) (R : Finset (Fin 3)) (p : Old S) (c : Fresh R) : Prop :=
  p.val.1.val + 1 = k.val ∧ p.val.2 = c.val

private theorem glued_adj (S : Earlier n k) (R : Finset (Fin 3))
    (u v : Old S ⊕ Fresh R) :
    joined (oldEdge S) (newEdge R) (bond S R) u v ↔
      (ones (attachRow S R).val).Adj (glued u) (glued v) := by
  cases u with
  | inl p =>
    cases v with
    | inl q => rfl
    | inr c =>
      exact (grid_crossing (a := p.val) (b := (k,c.val)) (S.property _ p.property) (rfl : k.val = k.val)).symm
  | inr c =>
    cases v with
    | inl p =>
      rw [SimpleGraph.adj_comm (G := ones (attachRow S R).val)]
      exact (grid_crossing (a := p.val) (b := (k,c.val)) (S.property _ p.property) (rfl : k.val = k.val)).symm
    | inr d => exact boxProd_adj_right.symm

private theorem glued_reachable (S : Earlier n k) (R : Finset (Fin 3))
    (u v : Old S ⊕ Fresh R) :
    (ones (attachRow S R).val).Reachable (glued u) (glued v) ↔
      ReflTransGen (joined (oldEdge S) (newEdge R) (bond S R)) u v := by
  rw [reachable_iff_reflTransGen]
  let eqv := Equiv.ofBijective glued (glued_bijective S R)
  constructor
  · intro h
    have e := map_path eqv.symm (r := (ones (attachRow S R).val).Adj)
      (t := joined (oldEdge S) (newEdge R) (bond S R)) (fun {p q} hpq => by
        apply (glued_adj S R _ _).2
        change (ones (attachRow S R).val).Adj (eqv (eqv.symm p)) (eqv (eqv.symm q))
        simpa only [Equiv.apply_symm_apply] using hpq) h
    change ReflTransGen (joined (oldEdge S) (newEdge R) (bond S R))
      (eqv.symm (eqv u)) (eqv.symm (eqv v)) at e
    simpa only [Equiv.symm_apply_apply] using e
  · exact map_path glued (fun {p q} hpq => (glued_adj S R p q).1 hpq)

/-- A board is live if the last row is nonempty and every earlier vertex
can reach that row. These are exactly the boards that can still be connected. -/
def Live (T : Through n k) : Prop :=
  (extractRow T).Nonempty ∧ ∀ p : {x : Cell n // x ∈ T.val},
    ∃ q : {x : Cell n // x ∈ T.val}, q.val.1 = k ∧ (ones T.val).Reachable p q

private theorem extract_attachRow (S : Earlier n k) (R : Finset (Fin 3)) :
    extractRow (attachRow S R) = R :=
  congrArg Prod.snd ((equivAppend k).left_inv (S,R))

/-- For an appended board, liveness means exactly that every old component
can use a vertical bond into the new, nonempty row. -/
theorem live_attach_iff (S : Earlier n k) (R : Finset (Fin 3)) :
    Live (attachRow S R) ↔ R.Nonempty ∧ ∀ p : Old S, ∃ q : Old S,
      (ones S.val).Reachable p q ∧ q.val.1.val + 1 = k.val ∧ q.val.2 ∈ R := by
  unfold Live
  rw [extract_attachRow]
  refine and_congr_right fun _ => ?_
  constructor
  · intro good p
    obtain ⟨q,hr,hab⟩ := good (glued (.inl p))
    obtain ⟨z,rfl⟩ := (glued_bijective S R).surjective q
    cases z with
    | inl z => exact False.elim ((S.property z.val z.property).ne hr)
    | inr z =>
      obtain ⟨a,c,hpa,hc⟩ := first_bond ((glued_reachable S R _ _).1 hab)
      exact ⟨a,(reachable_iff_reflTransGen _ _).2 hpa,hc.1,hc.2 ▸ c.property⟩
  · intro condition p
    obtain ⟨z,rfl⟩ := (glued_bijective S R).surjective p
    cases z with
    | inr c => exact ⟨glued (.inr c),rfl,Reachable.refl _⟩
    | inl x =>
      obtain ⟨a,hxa,hr,hm⟩ := condition x
      let c : Fresh R := ⟨a.val.2,hm⟩
      have hb : bond S R a c := ⟨hr,rfl⟩
      let hpath := ((can_reach_boundary_iff (new := newEdge R)).2
        ⟨a,c,(reachable_iff_reflTransGen _ _).1 hxa,hb⟩)
      obtain ⟨b,h⟩ := hpath
      exact ⟨glued (.inr b),rfl,(glued_reachable S R _ _).2 h⟩

/-- Both columns are occupied and connected in the board through row j. -/
def frontierReach (T : Through n j) (i c : Fin 3) : Prop :=
  ∃ hi : (j,i) ∈ T.val, ∃ hc : (j,c) ∈ T.val,
    (ones T.val).Reachable ⟨(j,i),hi⟩ ⟨(j,c),hc⟩

private theorem frontier_valid (T : Through n j) (i c : Fin 3) :
    frontierReach T i c → i ∈ extractRow T ∧ c ∈ extractRow T := by
  rintro ⟨hi,hc,_⟩
  exact ⟨(mem_extractRow T i).2 hi,(mem_extractRow T c).2 hc⟩

private theorem frontier_refl (T : Through n j) (i : Fin 3) :
    i ∈ extractRow T → frontierReach T i i := by
  rw [mem_extractRow]
  intro h
  exact ⟨h,h,Reachable.refl _⟩

private theorem frontier_symm (T : Through n j) (i c : Fin 3) :
    frontierReach T i c → frontierReach T c i := by
  rintro ⟨hi,hc,h⟩
  exact ⟨hc,hi,h.symm⟩

private theorem frontier_adj (T : Through n j) (i c : Fin 3) :
    i.val + 1 = c.val → i ∈ extractRow T → c ∈ extractRow T → frontierReach T i c := by
  rw [mem_extractRow,mem_extractRow]
  intro hadj hi hc
  refine ⟨hi,hc,?_⟩
  have h : (ones T.val).Adj ⟨(j,i),hi⟩ ⟨(j,c),hc⟩ :=
    boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl hadj))
  exact h.reachable

private theorem frontier_ends_of_full (T : Through n j)
    (h₀ : (0 : Fin 3) ∈ extractRow T) (h₁ : (1 : Fin 3) ∈ extractRow T)
    (h₂ : (2 : Fin 3) ∈ extractRow T) : frontierReach T 0 2 := by
  obtain ⟨h0,h1,a⟩ := frontier_adj T 0 1 (by decide) h₀ h₁
  obtain ⟨_,h2,b⟩ := frontier_adj T 1 2 (by decide) h₁ h₂
  exact ⟨h0,h2,a.trans b⟩

/-- The graph's state records its actual row mask and whether the two end
vertices belong to distinct components. -/
noncomputable def boardState (T : Through n j) : RowState :=
  ⟨encodeRow (extractRow T),
    decide ((0 : Fin 3) ∈ extractRow T ∧ (2 : Fin 3) ∈ extractRow T ∧ ¬ frontierReach T 0 2)⟩

private theorem split_iff (T : Through n j) :
    (boardState T).splitOuter = true ↔
      (0 : Fin 3) ∈ extractRow T ∧ (2 : Fin 3) ∈ extractRow T ∧ ¬ frontierReach T 0 2 := by
  simp [boardState]

private theorem mask_ends_only (R : Finset (Fin 3)) :
    (encodeRow R).val = 5 ↔ (0 : Fin 3) ∈ R ∧ (2 : Fin 3) ∈ R ∧ (1 : Fin 3) ∉ R := by
  revert R
  decide

private theorem mask_zero (R : Finset (Fin 3)) :
    (encodeRow R).val = 0 ↔ R = ∅ := by
  revert R
  decide

theorem boardState_admissible (T : Through n j) (h : (extractRow T).Nonempty) :
    admissible (boardState T) := by
  constructor
  · exact fun hz => (Finset.nonempty_iff_ne_empty.mp h) ((mask_zero _).1 hz)
  · intro hs
    obtain ⟨h0,h2,hn⟩ := (split_iff T).1 hs
    exact (mask_ends_only _).2 ⟨h0,h2,fun h1 => hn (frontier_ends_of_full T h0 h1 h2)⟩

/-- The two components of a split state are represented individually by the
outer columns. In every other state all occupied columns are equivalent. -/
theorem frontierReach_iff_state (T : Through n j) (i c : Fin 3) :
    frontierReach T i c ↔ i ∈ extractRow T ∧ c ∈ extractRow T ∧
      ((boardState T).splitOuter = false ∨ i = c) := by
  have close := frontier_relation (frontier_valid T) (frontier_refl T)
    (frontier_symm T) (frontier_adj T) i c
  by_cases hs : (boardState T).splitOuter = true
  · have hm : (1 : Fin 3) ∉ extractRow T := by
      obtain ⟨h0,h2,hn'⟩ := (split_iff T).1 hs
      exact fun h1 => hn' (frontier_ends_of_full T h0 h1 h2)
    rw [close]
    simp only [hs, Bool.true_eq_false, false_or]
    constructor
    · rintro ⟨hi,hj, near | endReach⟩
      · refine ⟨hi,hj,Fin.ext ?_⟩
        have hi1 : i.val ≠ 1 := fun h => hm ((show i = 1 from Fin.ext h) ▸ hi)
        have hj1 : c.val ≠ 1 := fun h => hm ((show c = 1 from Fin.ext h) ▸ hj)
        have := i.isLt
        have := c.isLt
        omega
      · exact False.elim (((split_iff T).1 hs).2.2 endReach)
    · rintro ⟨hi,hj,rfl⟩
      exact ⟨hi,hj,Or.inl ⟨by omega,by omega⟩⟩
  · have hs' : (boardState T).splitOuter = false := Bool.eq_false_iff.mpr hs
    rw [close]
    simp only [hs', true_or, and_true]
    refine ⟨fun h => ⟨h.1,h.2.1⟩, ?_⟩
    rintro ⟨hi,hj⟩
    refine ⟨hi,hj,?_⟩
    by_cases hn : i.val ≤ c.val + 1 ∧ c.val ≤ i.val + 1
    · exact Or.inl hn
    · right
      have houter : (i = 0 ∧ c = 2) ∨ (c = 0 ∧ i = 2) := by
        simp only [Fin.ext_iff,Fin.val_zero,Fin.val_two]
        have := i.isLt
        have := c.isLt
        omega
      by_contra h
      apply hs
      apply (split_iff T).2
      rcases houter with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hi,hj,h⟩
      · exact ⟨hj,hi,h⟩

private theorem masks_keep_components (r fresh : Finset (Fin 3)) (sp : Bool)
    (h : admissible ⟨encodeRow r,sp⟩) :
    (∀ i ∈ r, ∃ c ∈ r ∩ fresh, sp = false ∨ i = c) ↔
      ¬ (if sp then (encodeRow r).val &&& (encodeRow fresh).val ≠ 5
         else (encodeRow r).val &&& (encodeRow fresh).val = 0) := by
  revert h r fresh sp
  decide

/-- For a live earlier board, the bitmask overlap test is exactly the test
that all of its components can reach the appended row. -/
theorem live_attach_mask_iff (S : Earlier n k) (R : Finset (Fin 3))
    (hk : j.val + 1 = k.val) (h : Live (predecessorEquiv hk S)) :
    Live (attachRow S R) ↔ (appendRow (boardState (predecessorEquiv hk S)) (encodeRow R)).isSome = true := by
  let T := predecessorEquiv hk S
  have hv (p : Old S) (hp : p.val.1.val + 1 = k.val) : p.val.1 = j :=
    Fin.ext (by omega)
  have hpRow (i : Fin 3) (hi : i ∈ extractRow T) : (j,i) ∈ S.val :=
    (mem_extractRow T i).1 hi
  have hlink :
      (∀ p : Old S, ∃ q : Old S, (ones S.val).Reachable p q ∧
        q.val.1.val + 1 = k.val ∧ q.val.2 ∈ R) ↔
      ∀ i ∈ extractRow T, ∃ c ∈ extractRow T ∩ R,
        (boardState T).splitOuter = false ∨ i = c := by
    constructor
    · intro cond i hi
      obtain ⟨q,hq,hkq,hR⟩ := cond ⟨(j,i), hpRow i hi⟩
      have he : q.val = (j,q.val.2) := Prod.ext (hv q hkq) rfl
      have hm : (j,q.val.2) ∈ T.val := he ▸ q.property
      have hpath : frontierReach T i q.val.2 :=
        ⟨hpRow i hi,hm, by
          have eq : q = (⟨(j,q.val.2),hm⟩ : Old S) := Subtype.ext he
          exact eq ▸ hq⟩
      obtain ⟨_,hj,hsp⟩ := (frontierReach_iff_state T i q.val.2).mp hpath
      exact ⟨q.val.2,mem_inter.mpr ⟨hj,hR⟩,hsp⟩
    · intro cond p
      obtain ⟨q,hj,hpq⟩ := h.2 p
      have eq : q.val = (j,q.val.2) := Prod.ext hj rfl
      have hq : q.val.2 ∈ extractRow T := (mem_extractRow T _).2 (eq ▸ q.property)
      obtain ⟨c,hc,hqc⟩ := cond q.val.2 hq
      have hcOld := (mem_inter.mp hc).1
      have hpath := (frontierReach_iff_state T q.val.2 c).2 ⟨hq,hcOld,hqc⟩
      obtain ⟨ham,hcm,hac⟩ := hpath
      have he : q = (⟨(j,q.val.2),ham⟩ : Old S) := Subtype.ext eq
      exact ⟨⟨(j,c),hcm⟩,hpq.trans (he.symm ▸ hac),hk,(mem_inter.mp hc).2⟩
  rw [live_attach_iff, hlink, masks_keep_components (extractRow T) R (boardState T).splitOuter (boardState_admissible T h.1)]
  let f : Prop := if (boardState T).splitOuter then
    (encodeRow (extractRow T)).val &&& (encodeRow R).val ≠ 5
    else (encodeRow (extractRow T)).val &&& (encodeRow R).val = 0
  change R.Nonempty ∧ ¬f ↔
    (if (encodeRow R).val = 0 ∨ f then none else some (_ : RowState)).isSome = true
  have nz : R.Nonempty ↔ (encodeRow R).val ≠ 0 :=
    Finset.nonempty_iff_ne_empty.trans (not_congr (mask_zero R)).symm
  rw [nz]
  by_cases bad : (encodeRow R).val = 0 ∨ f
  · rw [if_pos bad]
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
    tauto
  · rw [if_neg bad]
    simp only [Option.isSome_some, iff_true]
    tauto

/-- When the new row has only the two outer columns, its ends reach
each other exactly when the old ends were occupied and connected. -/
theorem frontier_attach_ends_iff (S : Earlier n k) (R : Finset (Fin 3))
    (hk : j.val + 1 = k.val) (hm : (encodeRow R).val = 5) :
    frontierReach (attachRow S R) 0 2 ↔
      frontierReach (predecessorEquiv hk S) 0 2 := by
  obtain ⟨h0,h2,h1⟩ := (mask_ends_only R).1 hm
  let b : Fresh R := ⟨0,h0⟩
  let c : Fresh R := ⟨2,h2⟩
  have reach :
      frontierReach (attachRow S R) 0 2 ↔
        (ones (attachRow S R).val).Reachable (glued (.inr b)) (glued (.inr c)) := by
    constructor
    · rintro ⟨_,_,h⟩
      exact h
    · intro h
      exact ⟨(glued (.inr b)).property,(glued (.inr c)).property,h⟩
  rw [reach, glued_reachable]
  have covers (x : Fresh R) : x = b ∨ x = c := by
    have hx : x.val.val < 3 := x.val.isLt
    have hx1 : x.val.val ≠ 1 := fun h => h1 ((show x.val = 1 from Fin.ext h) ▸ x.property)
    have hh : x.val.val = 0 ∨ x.val.val = 2 := by omega
    exact hh.imp (fun a => Subtype.ext (Fin.ext a)) (fun a => Subtype.ext (Fin.ext a))
  have different : b ≠ c := by
    intro e
    have hh := congrArg (fun z : Fresh R => z.val.val) e
    change (0 : ℕ) = 2 at hh
    omega
  have gap : ¬ newEdge R b c := by
    change ¬ (pathGraph 3).Adj (0 : Fin 3) 2
    rw [pathGraph_adj]
    decide
  rw [two_boundary_iff different covers gap]
  constructor
  · rintro ⟨x,y,hx,hxy,hy⟩
    have he1 : x.val = (j,0) := Prod.ext (Fin.ext (by change x.val.1.val = j.val; have := hx.1; omega)) hx.2
    have he2 : y.val = (j,2) := Prod.ext (Fin.ext (by change y.val.1.val = j.val; have := hy.1; omega)) hy.2
    have hl : (j,(0 : Fin 3)) ∈ S.val := he1 ▸ x.property
    have hr : (j,(2 : Fin 3)) ∈ S.val := he2 ▸ y.property
    have eqx : x = (⟨(j,0),hl⟩ : Old S) := Subtype.ext he1
    have eqy : y = (⟨(j,2),hr⟩ : Old S) := Subtype.ext he2
    exact ⟨hl,hr,(reachable_iff_reflTransGen _ _).2 (eqx ▸ eqy ▸ hxy)⟩
  · rintro ⟨hl,hr,h⟩
    exact ⟨⟨(j,0),hl⟩,⟨(j,2),hr⟩,⟨hk,rfl⟩,
      (reachable_iff_reflTransGen _ _).1 h,⟨hk,rfl⟩⟩

private theorem mask_overlap_iff (old R : Finset (Fin 3)) (hm : (encodeRow R).val = 5) :
    ((encodeRow old).val &&& (encodeRow R).val = 5) ↔
      (0 : Fin 3) ∈ old ∧ (2 : Fin 3) ∈ old := by
  revert hm old R
  decide

private theorem attached_split (S : Earlier n k) (R : Finset (Fin 3))
    (hk : j.val + 1 = k.val) :
    (boardState (attachRow S R)).splitOuter =
      ((encodeRow R).val == 5 && ((boardState (predecessorEquiv hk S)).splitOuter ||
        ((encodeRow (extractRow (predecessorEquiv hk S))).val &&& (encodeRow R).val) != 5)) := by
  let old := predecessorEquiv hk S
  have split (T : Through n k) :
      (boardState T).splitOuter = true ↔
        (encodeRow (extractRow T)).val = 5 ∧ ¬ frontierReach T 0 2 := by
    rw [split_iff, mask_ends_only]
    constructor
    · rintro ⟨h0,h2,hn⟩
      exact ⟨⟨h0,h2,fun h1 => hn (frontier_ends_of_full T h0 h1 h2)⟩,hn⟩
    · rintro ⟨⟨h0,h2,_⟩,hn⟩
      exact ⟨h0,h2,hn⟩
  apply Bool.eq_iff_iff.mpr
  rw [split, extract_attachRow]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  apply and_congr_right
  intro hm
  rw [frontier_attach_ends_iff S R hk hm, frontierReach_iff_state]
  change ¬ ((0 : Fin 3) ∈ extractRow old ∧ (2 : Fin 3) ∈ extractRow old ∧
      ((boardState old).splitOuter = false ∨ (0 : Fin 3) = 2)) ↔
    (boardState old).splitOuter = true ∨
      ¬ ((encodeRow (extractRow old)).val &&& (encodeRow R).val = 5)
  rw [mask_overlap_iff (extractRow old) R hm]
  have f : (0 : Fin 3) ≠ 2 := by decide
  simp only [f, or_false]
  cases (boardState old).splitOuter <;> simp

/-- The transition code is exact for an actual grid, both for accepting a
new row and for the state it returns when accepted. -/
theorem appendRow_eq_actual (S : Earlier n k) (R : Finset (Fin 3))
    (hk : j.val + 1 = k.val) (h : Live (predecessorEquiv hk S)) :
    appendRow (boardState (predecessorEquiv hk S)) (encodeRow R) =
      if Live (attachRow S R) then some (boardState (attachRow S R)) else none := by
  let old := boardState (predecessorEquiv hk S)
  let overlap := old.mask.val &&& (encodeRow R).val
  let ps : Prop := (encodeRow R).val = 0 ∨
    (if old.splitOuter then overlap ≠ 5 else overlap = 0)
  let predicted : RowState :=
    ⟨encodeRow R, (encodeRow R).val == 5 && (old.splitOuter || overlap != 5)⟩
  have he := live_attach_mask_iff S R hk h
  change Live (attachRow S R) ↔ (if ps then none else some predicted).isSome = true at he
  change (if ps then none else some predicted) = _
  by_cases hf : ps
  · rw [if_pos hf] at he ⊢
    rw [if_neg (fun h => by have := he.1 h; contradiction)]
  · rw [if_neg hf] at he ⊢
    rw [if_pos (he.2 rfl)]
    have hs : predicted = boardState (attachRow S R) := by
      unfold predicted
      unfold boardState
      rw [extract_attachRow]
      exact congrArg (RowState.mk (encodeRow R)) (by
        have h' := (attached_split S R hk).symm
        simpa only [boardState, extract_attachRow, overlap, old] using h')
    rw [hs]

/-- The transfer starts at row zero, so a live board in its domain
occupies every row that it spans. -/
def LiveFull (T : Through n k) : Prop :=
  Live T ∧ ∀ i : Fin n, i ≤ k → ∃ p ∈ T.val, p.1 = i

private theorem old_mem_of_mem_attach (S : Earlier n k) (R : Finset (Fin 3))
    (p : Cell n) (hp : p ∈ (attachRow S R).val) (hlt : p.1 < k) :
    p ∈ S.val := by
  exact (mem_union.mp hp).resolve_right (fun hr => hlt.ne ((row_member R p).1 hr).1)

/-- The full transfer has no hidden leading or empty rows. Valid extensions
are exactly the extensions of a previously live board spanning its rows. -/
theorem liveFull_attach_iff (S : Earlier n k) (R : Finset (Fin 3))
    (hk : j.val + 1 = k.val) :
    LiveFull (attachRow S R) ↔
      LiveFull (predecessorEquiv hk S) ∧ Live (attachRow S R) := by
  let T := predecessorEquiv hk S
  have ltK : j < k := by
    change j.val < k.val
    omega
  constructor
  · rintro ⟨live,rows⟩
    have priorRows (i : Fin n) (hi : i ≤ j) : ∃ p ∈ T.val, p.1 = i := by
      obtain ⟨p,hp,hr⟩ := rows i (hi.trans ltK.le)
      exact ⟨p, old_mem_of_mem_attach S R p hp (hr ▸ lt_of_le_of_lt hi ltK),hr⟩
    obtain ⟨p,hp,hrow⟩ := priorRows j le_rfl
    have hr : (j,p.2) ∈ T.val := (show p = (j,p.2) from Prod.ext hrow rfl) ▸ hp
    have hnonempty : (extractRow T).Nonempty := ⟨p.2,(mem_extractRow T _).2 hr⟩
    refine ⟨⟨⟨hnonempty,?_⟩, priorRows⟩,live⟩
    intro x
    obtain ⟨q,hq,hqr,_⟩ := ((live_attach_iff S R).1 live).2 x
    have he : q.val.1 = j := Fin.ext (by omega)
    exact ⟨q,he,hq⟩
  · rintro ⟨⟨_,priorRows⟩,live⟩
    refine ⟨live,?_⟩
    intro i hi
    rcases hi.lt_or_eq with hlt | rfl
    · have hj : i ≤ j := by
        change i.val < k.val at hlt
        change i.val ≤ j.val
        omega
      obtain ⟨p,hp,he⟩ := priorRows i hj
      exact ⟨p, mem_union_left _ hp,he⟩
    · obtain ⟨c,hc⟩ := live.1
      exact ⟨(i,c),(mem_extractRow _ _).1 hc,rfl⟩

end ThreeColumnTransfer

namespace ThreeColumnTransfer
open SimpleGraph Relation Finset OMA.S_oeis_a163029
open Classical
noncomputable section

variable {n : ℕ} {k j : Fin n}

private theorem sum_indicator {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (∑ x : V, if p x then (1 : ℕ) else 0) = (univ.filter p).card := by
  simp

/-- Number of live grid prefixes in a given state class. -/
def classCount (k : Fin n) (c : Fin 6) : ℕ :=
  ((univ : Finset (Through n k)).filter fun T => LiveFull T ∧ stateClass (boardState T) = c).card

private def appendCode (T : Through n j) (r : Fin 8) (hk : j.val + 1 = k.val) : Through n k :=
  attachRow ((predecessorEquiv hk).symm T) (decodeRow r)

/-- A board and a coded new row are exactly the data for its extension. -/
private def appendCodeEquiv (hk : j.val + 1 = k.val) :
    Through n j × Fin 8 ≃ Through n k :=
  ((predecessorEquiv hk).symm.prodCongr rowMaskEquiv.symm).trans (equivAppend k)

private theorem appendCode_good (T : Through n j) (m : Fin 8)
    (hk : j.val + 1 = k.val) (d : Fin 6) :
    (LiveFull (appendCode T m hk) ∧ stateClass (boardState (appendCode T m hk)) = d) ↔
      (LiveFull T ∧ (appendRow (boardState T) m).map stateClass = some d) := by
  let S := (predecessorEquiv hk).symm T
  let R := decodeRow m
  have e : predecessorEquiv hk S = T := (predecessorEquiv hk).apply_symm_apply T
  change (LiveFull (attachRow S R) ∧ stateClass (boardState (attachRow S R)) = d) ↔ _
  rw [liveFull_attach_iff S R hk, e, and_assoc]
  apply and_congr_right
  intro h
  have exactTransition := appendRow_eq_actual S R hk (e.symm ▸ h.1)
  rw [e, encode_decode_row] at exactTransition
  rw [exactTransition]
  by_cases hc : Live (attachRow S R) <;> simp [hc]

/-- The finite transition matrix gives the exact number of live boards
through any row after row zero. -/
theorem classCount_succ (hk : j.val + 1 = k.val) (d : Fin 6) :
    classCount k d = ∑ c : Fin 6, classCount j c * table c d := by
  let src := appendCodeEquiv hk
  have rsum : classCount k d =
      ∑ T : Through n j, ∑ m : Fin 8,
        if LiveFull T ∧ (appendRow (boardState T) m).map stateClass = some d then 1 else 0 := by
    unfold classCount
    rw [← sum_indicator, ← Fintype.sum_prod_type (f := fun q : Through n j × Fin 8 =>
      if LiveFull q.1 ∧ (appendRow (boardState q.1) q.2).map stateClass = some d then (1:ℕ) else 0)]
    apply Fintype.sum_equiv src.symm
    intro T
    let u := src.symm T
    have hu : appendCode u.1 u.2 hk = T := src.apply_symm_apply T
    have hp := appendCode_good u.1 u.2 hk d
    rw [hu] at hp
    exact if_congr hp rfl rfl
  rw [rsum]
  calc
    _ = ∑ T : Through n j, if LiveFull T then table (stateClass (boardState T)) d else 0 := by
      apply sum_congr rfl
      intro T _
      by_cases h : LiveFull T
      · simp only [h, true_and, if_true, sum_boole, Nat.cast_id]
        exact countExtensions_eq_table _ _ d (boardState_admissible T h.1.1)
      · simp [h]
    _ = _ := by
      unfold classCount
      simp_rw [← sum_indicator, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      by_cases h : LiveFull T
      · simp [h, ite_mul, eq_comm]
      · simp [h]

/-- The integer presentation matches the explicit transfer used in the
verified six-step polynomial recurrence. -/
theorem advance_eq_table (v : Fin 6 → ℤ) (d : Fin 6) :
    advance v d = ∑ c : Fin 6, v c * (table c d : ℤ) := by
  fin_cases d <;> simp [advance, table, Fin.sum_univ_succ] <;> ring

private def initialState (m : Fin 8) : RowState := ⟨m, m.val == 5⟩

private theorem initial_shape (c : Fin 6) :
    ((univ : Finset (Fin 8)).filter
      (fun m => m.val ≠ 0 ∧ stateClass (initialState m) = c)).card =
      (![2,1,2,0,1,1] : Fin 6 → ℕ) c := by
  revert c
  decide

private abbrev emptyEarlier (k : Fin n) : Earlier n k :=
  ⟨∅, by simp⟩

private def zeroCodeEquiv (hk : k.val = 0) : Fin 8 ≃ Through n k where
  toFun m := attachRow (emptyEarlier k) (decodeRow m)
  invFun T := encodeRow (extractRow T)
  left_inv m := by
    change encodeRow (extractRow (attachRow (emptyEarlier k) (decodeRow m))) = m
    rw [extract_attachRow,encode_decode_row]
  right_inv T := by
    have he : removeRow T = emptyEarlier k := Subtype.ext (earlier_empty hk _)
    change attachRow (emptyEarlier k) (decodeRow (encodeRow (extractRow T))) = T
    rw [decode_encode_row, ← he]
    exact (equivAppend k).apply_symm_apply T

private theorem initial_state (m : Fin 8) :
    boardState (attachRow (emptyEarlier k) (decodeRow m)) = initialState m := by
  let R := decodeRow m
  let S := emptyEarlier k
  let T := attachRow S R
  have he := extract_attachRow S R
  have eMask : (boardState T).mask = m := by
    change encodeRow (extractRow T) = m
    rw [he,encode_decode_row]
  have eFlag : (boardState T).splitOuter = (m.val == 5) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [split_iff, he]
    constructor
    · rintro ⟨h0,h2,hh⟩
      have hm : (1 : Fin 3) ∉ R := fun h1 => hh
        (frontier_ends_of_full T (he.symm ▸ h0) (he.symm ▸ h1) (he.symm ▸ h2))
      have result := (mask_ends_only R).2 ⟨h0,h2,hm⟩
      rwa [encode_decode_row] at result
    · intro hm
      have mr : (encodeRow R).val = 5 := by rwa [encode_decode_row]
      obtain ⟨h0,h2,h1⟩ := (mask_ends_only R).1 mr
      refine ⟨h0,h2,?_⟩
      rintro ⟨_,_,reach⟩
      let b : Fresh R := ⟨0,h0⟩
      let c : Fresh R := ⟨2,h2⟩
      have reach' : (ones T.val).Reachable (glued (S := S) (.inr b)) (glued (.inr c)) := reach
      have covers (x : Fresh R) : x = b ∨ x = c := by
        have hlt := x.val.isLt
        have hn : x.val.val ≠ 1 := fun h => h1 ((show x.val = 1 from Fin.ext h) ▸ x.property)
        have hor : x.val.val = 0 ∨ x.val.val = 2 := by omega
        exact hor.imp (fun p => Subtype.ext (Fin.ext p)) (fun p => Subtype.ext (Fin.ext p))
      have diff : b ≠ c := by
        intro e
        have h := congrArg (fun i : Fresh R => i.val.val) e
        change (0 : ℕ) = 2 at h
        omega
      have noEdge : ¬newEdge R b c := by
        change ¬(pathGraph 3).Adj (0 : Fin 3) 2
        rw [pathGraph_adj]
        decide
      obtain ⟨x,_,_,_,_⟩ := (two_boundary_iff diff covers noEdge).1
        ((glued_reachable S R _ _).1 reach')
      exact notMem_empty x.val x.property
  cases hv : boardState T
  simp [hv] at eMask eFlag
  simp [initialState,eMask,eFlag]

private theorem initial_live (hk : k.val = 0) (m : Fin 8) :
    LiveFull (attachRow (emptyEarlier k) (decodeRow m)) ↔ m.val ≠ 0 := by
  let R := decodeRow m
  let S := emptyEarlier k
  let T := attachRow S R
  change LiveFull T ↔ _
  have live : Live T ↔ R.Nonempty := by
    rw [live_attach_iff]
    refine ⟨And.left, fun h => ⟨h,?_⟩⟩
    intro p
    exact False.elim (notMem_empty p.val p.property)
  have masks : R.Nonempty ↔ m.val ≠ 0 := by
    have h := (mask_zero R).not
    rw [encode_decode_row] at h
    exact Finset.nonempty_iff_ne_empty.trans h.symm
  constructor
  · intro h
    exact masks.mp (live.mp h.1)
  · intro h
    have hLive := live.mpr (masks.mpr h)
    refine ⟨hLive,?_⟩
    intro i hi
    have eq : i = k := Fin.ext (by have hle : i.val ≤ k.val := hi; omega)
    obtain ⟨c,hc⟩ := hLive.1
    exact ⟨(k,c),(mem_extractRow _ _).1 hc,eq.symm⟩

/-- With one row the only disconnected live mask consists of the two ends. -/
theorem classCount_zero (hk : k.val = 0) (c : Fin 6) :
    classCount k c = (![2,1,2,0,1,1] : Fin 6 → ℕ) c := by
  rw [← initial_shape]
  unfold classCount
  rw [← sum_indicator, ← sum_indicator]
  symm
  apply Fintype.sum_equiv (zeroCodeEquiv hk)
  intro m
  change (if _ then (1:ℕ) else 0) =
    (if LiveFull (attachRow (emptyEarlier k) (decodeRow m)) ∧
        stateClass (boardState (attachRow (emptyEarlier k) (decodeRow m))) = c then 1 else 0)
  simp only [initial_live hk m,initial_state m]


end
end ThreeColumnTransfer

namespace ThreeColumnTransfer
open SimpleGraph Relation Finset OMA.S_oeis_a163029
open Classical
noncomputable section

variable {n : ℕ} {k : Fin n}

private theorem split_class (m : Fin 8) (sp : Bool) (h : admissible ⟨m,sp⟩) :
    stateClass ⟨m,sp⟩ = 5 ↔ sp = true := by
  revert h m sp
  decide

/-- A live board is preconnected exactly when its last-row state is joined. -/
theorem connected_iff_single (T : Through n k) (h : Live T) :
    (ones T.val).Preconnected ↔ stateClass (boardState T) ≠ 5 := by
  have hs := split_class (boardState T).mask (boardState T).splitOuter
    (boardState_admissible T h.1)
  change stateClass (boardState T) = 5 ↔ (boardState T).splitOuter = true at hs
  constructor
  · intro connected hsplit
    obtain ⟨h0,h2,hsep⟩ := (split_iff T).1 (hs.1 hsplit)
    exact hsep ⟨(mem_extractRow T _).1 h0, (mem_extractRow T _).1 h2, connected _ _⟩
  · intro hjoined p q
    have hflag : (boardState T).splitOuter = false :=
      Bool.eq_false_iff.mpr (fun h => hjoined (hs.2 h))
    obtain ⟨u,hu,hpu⟩ := h.2 p
    obtain ⟨v,hv,hqv⟩ := h.2 q
    have heU : u.val = (k,u.val.2) := Prod.ext hu rfl
    have heV : v.val = (k,v.val.2) := Prod.ext hv rfl
    have hmU : (k,u.val.2) ∈ T.val := heU ▸ u.property
    have hmV : (k,v.val.2) ∈ T.val := heV ▸ v.property
    obtain ⟨ha,hb,hreach⟩ := (frontierReach_iff_state T u.val.2 v.val.2).2
      ⟨(mem_extractRow T _).2 hmU,(mem_extractRow T _).2 hmV,Or.inl hflag⟩
    have eu : u = ⟨(k,u.val.2),ha⟩ := Subtype.ext heU
    have ev : v = ⟨(k,v.val.2),hb⟩ := Subtype.ext heV
    exact hpu.trans ((eu.symm ▸ ev.symm ▸ hreach).trans hqv.symm)

private theorem last_max (hk : k.val = n - 1) (i : Fin n) : i ≤ k := by
  change i.val ≤ k.val
  have := i.isLt
  omega

private def atLastEquiv (hk : k.val = n - 1) : Finset (Cell n) ≃ Through n k where
  toFun S := ⟨S,fun p _ => last_max hk p.1⟩
  invFun T := T.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem good_last_iff (hn : 0 < n) (hk : k.val = n-1) (T : Through n k) :
    good T.val ↔ LiveFull T ∧ stateClass (boardState T) ≠ 5 := by
  rw [good_iff_preconnected_rows hn]
  constructor
  · rintro ⟨connected,rows⟩
    obtain ⟨p,hp,hk⟩ := rows k
    have hp' : (k,p.2) ∈ T.val := (show p = (k,p.2) from Prod.ext hk rfl) ▸ hp
    have live : Live T := ⟨⟨p.2,(mem_extractRow T _).2 hp'⟩,
      fun u => ⟨⟨p,hp⟩,hk,connected u ⟨p,hp⟩⟩⟩
    exact ⟨⟨live,fun i _ => rows i⟩,(connected_iff_single T live).1 connected⟩
  · rintro ⟨⟨live,rows⟩,hconn⟩
    exact ⟨(connected_iff_single T live).2 hconn,fun i => rows i (last_max hk i)⟩

private theorem total_count_last (hn : 0 < n) (hk : k.val = n-1) :
    a n = ∑ d : Fin 6, if d = 5 then 0 else classCount k d := by
  have count : a n = ∑ T : Through n k,
      if LiveFull T ∧ stateClass (boardState T) ≠ 5 then 1 else 0 := by
    unfold a
    rw [← sum_indicator]
    apply Fintype.sum_equiv (atLastEquiv hk)
    intro S
    exact if_congr (good_last_iff hn hk ((atLastEquiv hk) S)) rfl rfl
  rw [count]
  unfold classCount
  simp_rw [← sum_indicator]
  have distribute (d : Fin 6) :
      (if d = 5 then 0 else
        ∑ T : Through n k, if LiveFull T ∧ stateClass (boardState T) = d then (1:ℕ) else 0) =
      ∑ T : Through n k, if (LiveFull T ∧ stateClass (boardState T) = d) ∧ d ≠ 5
        then (1:ℕ) else 0 := by
    by_cases h : d = 5 <;> simp [h]
  simp_rw [distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  by_cases h : LiveFull T
  · by_cases s : stateClass (boardState T) = 5 <;> simp [h,s,eq_comm]
    have e : (univ.filter fun x : Fin 6 => x = stateClass (boardState T) ∧ x ≠ 5) =
        {stateClass (boardState T)} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨And.left, fun e => ⟨e,e.symm ▸ s⟩⟩
    rw [e,card_singleton]
  · simp [h]

private def trajectory : ℕ → Fin 6 → ℤ
  | 0 => ![2,1,2,0,1,1]
  | m+1 => advance (trajectory m)

private theorem classCount_trajectory (k : Fin n) (d : Fin 6) :
    (classCount k d : ℤ) = trajectory k.val d := by
  generalize eq : k.val = r
  induction r generalizing k d with
  | zero =>
    rw [classCount_zero eq]
    fin_cases d <;> decide
  | succ r ih =>
    let j : Fin n := ⟨r,by have := k.isLt; omega⟩
    have hk : j.val + 1 = k.val := by exact eq.symm
    rw [classCount_succ hk, trajectory,advance_eq_table]
    push_cast
    apply sum_congr rfl
    intro c _
    rw [ih j c rfl]

private theorem a_succ (r : ℕ) : (a (r+1) : ℤ) = connectedCount (trajectory r) := by
  let k : Fin (r+1) := ⟨r,by omega⟩
  have hk : k.val = (r+1)-1 := by simp [k]
  rw [total_count_last (k := k) (by omega) hk]
  push_cast
  simp only [classCount_trajectory]
  change (∑ d : Fin 6, if d = 5 then 0 else trajectory r d) = _
  simp [Fin.sum_univ_succ, connectedCount, add_assoc]


end
end ThreeColumnTransfer

/-- Kagey's six-state transfer proof for connected three-column boards. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a163029.main := by
  intro n hn
  let u := n - 7
  have n0 : n = (u+6)+1 := by dsimp [u]; omega
  have n1 : n-1 = (u+5)+1 := by omega
  have n2 : n-2 = (u+4)+1 := by omega
  have n3 : n-3 = (u+3)+1 := by omega
  have n4 : n-4 = (u+2)+1 := by omega
  have n5 : n-5 = (u+1)+1 := by omega
  have n6 : n-6 = u+1 := by omega
  rw [n6,n5,n4,n3,n2,n1,n0]
  simp only [ThreeColumnTransfer.a_succ]
  exact ThreeColumnTransfer.transfer_recurrence (ThreeColumnTransfer.trajectory u)

