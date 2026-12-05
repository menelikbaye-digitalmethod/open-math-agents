import OMAStatements.S_mo_220981

namespace OMA.S_mo_220981

open Order

universe u v
variable {L : Type u} [Frame L]

private theorem locally_of_cover {U : L} {P : ∀ V : L, V ≤ U → Prop}
    {I : Type*} (a : I → L) (le_open : ∀ i, a i ≤ U)
    (cover : (⨆ i, a i) = U) (h : ∀ i, P (a i) (le_open i)) : Locally U P := by
  intro W bound
  rw [← cover]
  exact iSup_le fun i => bound (a i) (le_open i) (h i)

private theorem glueOn (F : FrameSheaf.{u,v} L)
    {I : Type (max u v)} {U : L} (a : I → L) (h : ∀ i, a i ≤ U)
    (cover : (⨆ i, a i) = U) (s : ∀ i, F.sectionOn (a i))
    (agree : ∀ i j, F.res (inf_le_left : a i ⊓ a j ≤ a i) (s i) =
      F.res (inf_le_right : a i ⊓ a j ≤ a j) (s j)) :
    ∃! t : F.sectionOn U, ∀ i, F.res (h i) t = s i := by
  subst U
  exact F.glue a s agree

private theorem piece_le {I : Type*} {a : I → L} {U : L}
    (p : Partition a U) (i : I) : p.piece i ≤ U :=
  (le_iSup p.piece i).trans p.cover.le

private theorem partition_ext {I : Type*} {a : I → L} {U : L}
    {p q : Partition a U} (h : ∀ i, p.piece i = q.piece i) : p = q := by
  have heq : p.piece = q.piece := funext h
  cases p
  cases q
  congr

private theorem partition_eq_of_le {I : Type*} {a : I → L} {U : L}
    {p q : Partition a U} (h : ∀ i, p.piece i ≤ q.piece i) : p = q := by
  apply partition_ext
  intro i
  refine le_antisymm (h i) ?_
  calc
    q.piece i = q.piece i ⊓ U := (inf_eq_left.mpr (piece_le q i)).symm
    _ = q.piece i ⊓ (⨆ j, p.piece j) := congrArg (q.piece i ⊓ ·) p.cover.symm
    _ = ⨆ j, q.piece i ⊓ p.piece j := inf_iSup_eq _ _
    _ ≤ p.piece i := by
      apply iSup_le
      intro j
      by_cases hij : i = j
      · subst j
        exact inf_le_right
      · exact ((q.disjoint hij).mono_right (h j)).le_bot.trans bot_le

private def restrictPartition {I : Type*} {a : I → L} {V U : L}
    (h : V ≤ U) (p : Partition a U) : Partition a V where
  piece i := p.piece i ⊓ V
  subordinate i := inf_le_left.trans (p.subordinate i)
  cover := by rw [← iSup_inf_eq, p.cover, inf_eq_right.mpr h]
  disjoint := fun _ _ hij => (p.disjoint hij).mono inf_le_left inf_le_left

private theorem gluePartitions {I J : Type*} {a : I → L}
    (b : J → L) (p : ∀ j, Partition a (b j))
    (agree : ∀ j k, restrictPartition (inf_le_left : b j ⊓ b k ≤ b j) (p j) =
      restrictPartition (inf_le_right : b j ⊓ b k ≤ b k) (p k)) :
    ∃! q : Partition a (⨆ j, b j),
      ∀ j, restrictPartition (le_iSup b j) q = p j := by
  have overlap (j k : J) (i : I) :
      (p j).piece i ⊓ b k = (p k).piece i ⊓ b j := by
    have e := congrArg (fun r : Partition a (b j ⊓ b k) => r.piece i) (agree j k)
    change (p j).piece i ⊓ (b j ⊓ b k) = (p k).piece i ⊓ (b j ⊓ b k) at e
    rwa [← inf_assoc, inf_eq_left.mpr (piece_le (p j) i),
      inf_comm (b j) (b k), ← inf_assoc, inf_eq_left.mpr (piece_le (p k) i)] at e
  let q : Partition a (⨆ j, b j) :=
    { piece i := ⨆ j, (p j).piece i
      subordinate i := iSup_le fun j => (p j).subordinate i
      cover := by
        apply le_antisymm
        · exact iSup_le fun i => iSup_le fun j => (piece_le (p j) i).trans (le_iSup b j)
        · apply iSup_le
          intro j
          rw [← (p j).cover]
          exact iSup_le fun i => (le_iSup (fun k => (p k).piece i) j).trans
            (le_iSup (fun i => ⨆ k, (p k).piece i) i)
      disjoint := by
        intro i k hik
        rw [disjoint_iff_inf_le, iSup_inf_iSup]
        apply iSup_le
        rintro ⟨j, l⟩
        calc
          (p j).piece i ⊓ (p l).piece k ≤ ((p j).piece i ⊓ b l) ⊓ (p l).piece k :=
            le_inf (inf_le_inf_left _ (piece_le (p l) k)) inf_le_right
          _ = ((p l).piece i ⊓ b j) ⊓ (p l).piece k := by rw [overlap j l i]
          _ ≤ (p l).piece i ⊓ (p l).piece k := inf_le_inf_right _ inf_le_left
          _ ≤ ⊥ := (p l).disjoint hik |>.le_bot }
  refine ⟨q, ?_, ?_⟩
  · intro j
    apply partition_ext
    intro i
    change (⨆ k, (p k).piece i) ⊓ b j = (p j).piece i
    rw [iSup_inf_eq]
    refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le j ?_)
    · rw [overlap k j i]
      exact inf_le_left
    · exact le_inf le_rfl (piece_le (p j) i)
  · intro r hr
    apply partition_ext
    intro i
    change r.piece i = ⨆ j, (p j).piece i
    calc
      r.piece i = r.piece i ⊓ (⨆ j, b j) := (inf_eq_left.mpr (piece_le r i)).symm
      _ = ⨆ j, r.piece i ⊓ b j := inf_iSup_eq _ _
      _ = ⨆ j, (p j).piece i :=
        iSup_congr fun j => congrArg (fun s : Partition a (b j) => s.piece i) (hr j)

private def partitionSheaf {I : Type (max u v)} (a : I → L) : FrameSheaf.{u,v} L where
  sectionOn U := Partition a U
  res := restrictPartition
  res_id p := partition_ext fun i => inf_eq_left.mpr (piece_le p i)
  res_comp h _ _ := partition_ext fun _ => by
    change (_ ⊓ _) ⊓ _ = _ ⊓ _
    rw [inf_assoc, inf_eq_right.mpr h]
  glue := gluePartitions

private noncomputable def singlePiece {I : Type*} {a : I → L}
    (i : I) {U : L} (h : U ≤ a i) : Partition a U := by
  classical
  refine
    { piece := fun j => if j = i then U else ⊥
      subordinate := ?_
      cover := ?_
      disjoint := ?_ }
  · intro j
    by_cases e : j = i
    · subst j
      simpa using h
    · simp [e]
  · refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
    · split_ifs
      · exact le_rfl
      · exact bot_le
    · simp
  · intro j k hjk
    by_cases e : j = i
    · have e' : k ≠ i := fun t => hjk (e.trans t.symm)
      simp [e, e']
    · simp [e]

private theorem singlePiece_at {I : Type*} {a : I → L} (i : I) {U : L} (h : U ≤ a i) :
    (singlePiece i h).piece i = U := by
  classical
  simp [singlePiece]

private theorem sup_fibers {I J : Type*} (m : I → J) (p : I → L) :
    (⨆ j, ⨆ i : {i // m i = j}, p i.val) = ⨆ i, p i := by
  refine le_antisymm (iSup_le fun j => iSup_le fun i => le_iSup p i.val) ?_
  exact iSup_le fun i => le_iSup_of_le (m i) (le_iSup_of_le ⟨i, rfl⟩ le_rfl)

private def pushPartition {I J : Type*} {a : I → L} {b : J → L}
    {U : L} (m : I → J) (h : ∀ i, a i ≤ b (m i))
    (p : Partition a U) : Partition b U where
  piece j := ⨆ i : {i // m i = j}, p.piece i.val
  subordinate j := iSup_le fun i => calc
    p.piece i.val ≤ a i.val := p.subordinate i.val
    _ ≤ b (m i.val) := h i.val
    _ = b j := congrArg b i.property
  cover := (sup_fibers m p.piece).trans p.cover
  disjoint := by
    intro j k hjk
    rw [disjoint_iff_inf_le, iSup_inf_iSup]
    apply iSup_le
    rintro ⟨i, l⟩
    exact (p.disjoint fun e => hjk (i.property.symm.trans ((congrArg m e).trans l.property))).le_bot

private def partitionMap {I J : Type (max u v)} {a : I → L} {b : J → L}
    (m : I → J) (h : ∀ i, a i ≤ b (m i)) :
    SheafMap (partitionSheaf a) (partitionSheaf b) where
  app _ := pushPartition m h
  naturality _ _ := partition_ext fun _ => iSup_inf_eq _ _

private theorem push_eq_iff {I J : Type*} {a : I → L} {b : J → L}
    {U : L} (m : I → J) (h : ∀ i, a i ≤ b (m i))
    (p : Partition a U) (q : Partition b U) :
    pushPartition m h p = q ↔ ∀ i, p.piece i ≤ q.piece (m i) := by
  constructor
  · intro e i
    rw [← e]
    exact le_iSup (fun j : {j // m j = m i} => p.piece j.val) ⟨i, rfl⟩
  · intro bound
    apply partition_eq_of_le
    intro j
    exact iSup_le fun i => calc
      p.piece i.val ≤ q.piece (m i.val) := bound i.val
      _ = q.piece j := congrArg q.piece i.property

private theorem partitionMap_locallySurjective {I J : Type (max u v)}
    {a : I → L} {b : J → L} (m : I → J)
    (cover : ∀ j, (⨆ i : {i // m i = j}, a i.val) = b j)
    (h : ∀ i, a i ≤ b (m i)) :
    LocallySurjective (partitionMap m h) := by
  intro U q
  let c (i : I) := a i ⊓ q.piece (m i)
  have le_U (i : I) : c i ≤ U := inf_le_right.trans (piece_le q (m i))
  have cover_c : (⨆ i, c i) = U := by
    apply le_antisymm (iSup_le le_U)
    rw [← q.cover]
    apply iSup_le
    intro j
    calc
      q.piece j = b j ⊓ q.piece j := (inf_eq_right.mpr (q.subordinate j)).symm
      _ = ⨆ i : {i // m i = j}, a i.val ⊓ q.piece j := by
        rw [← cover j, iSup_inf_eq]
      _ ≤ ⨆ i, c i := by
        apply iSup_le
        intro i
        simpa only [c, i.property] using (le_iSup c i.val)
  apply locally_of_cover c le_U cover_c
  intro i
  refine ⟨singlePiece i (inf_le_left : c i ≤ a i), ?_⟩
  apply (push_eq_iff m h _ _).mpr
  intro j
  change (singlePiece i (inf_le_left : c i ≤ a i)).piece j ≤ q.piece (m j) ⊓ c i
  classical
  by_cases e : j = i
  · subst j
    rw [singlePiece_at]
    exact le_inf inf_le_right le_rfl
  · simp [singlePiece, e]

private theorem bottom_subsingleton (F : FrameSheaf.{u,v} L) :
    Subsingleton (F.sectionOn ⊥) := by
  let a : PEmpty → L := PEmpty.elim
  obtain ⟨t, _, unique⟩ := glueOn F (U := ⊥) a (fun i => i.elim)
    (iSup_of_empty a) (fun i => i.elim) (fun i => i.elim)
  exact ⟨fun x y => (unique x (fun i => i.elim)).trans (unique y (fun i => i.elim)).symm⟩

private theorem glueDisjoint (F : FrameSheaf.{u,v} L)
    {I : Type (max u v)} {a : I → L} {V : L} (p : Partition a V)
    (s : ∀ i, F.sectionOn (p.piece i)) :
    ∃! t : F.sectionOn V, ∀ i, F.res (piece_le p i) t = s i := by
  apply glueOn F p.piece (piece_le p) p.cover s
  intro i j
  by_cases e : i = j
  · subst j
    rfl
  · have meet_bot : p.piece i ⊓ p.piece j = ⊥ := (p.disjoint e).eq_bot
    have : Subsingleton (F.sectionOn (p.piece i ⊓ p.piece j)) :=
      meet_bot ▸ bottom_subsingleton F
    exact Subsingleton.elim _ _

private theorem dependent_to_tree (h : DependentChoice.{u,v} L) :
    TreeRefinement.{u,v} L := by
  intro T r
  let F (n : ℕ) := partitionSheaf (T.opens n)
  have child_le (n : ℕ) (i : T.Index (n + 1)) : T.opens (n + 1) i ≤ T.opens n (T.parent n i) :=
    (T.children_cover n (T.parent n i)) ▸
      le_iSup (fun j : {j // T.parent n j = T.parent n i} => T.opens (n + 1) j.val) ⟨i, rfl⟩
  let f (n : ℕ) : SheafMap (F (n + 1)) (F n) := partitionMap (T.parent n) (child_le n)
  have local_epi (n : ℕ) : LocallySurjective (f n) :=
    partitionMap_locallySurjective (T.parent n) (T.children_cover n) (child_le n)
  let s : (F 0).sectionOn (T.opens 0 r) := singlePiece r le_rfl
  intro W bound
  apply h F f local_epi _ s W
  rintro V le_V ⟨p, initial, compatible⟩
  apply bound V le_V
  refine ⟨p, ?_, fun n => (push_eq_iff (T.parent n) (child_le n) _ _).mp (compatible n)⟩
  have e := congrArg (fun q : Partition (T.opens 0) V => q.piece r) initial
  change (p 0).piece r = (singlePiece r (a := T.opens 0) le_rfl).piece r ⊓ V at e
  rw [e, singlePiece_at, inf_eq_right.mpr le_V]

private structure LiftLevel (F : FrameSheaf.{u,v} L) where
  Index : Type (max u v)
  opens : Index → L
  label : ∀ i, F.sectionOn (opens i)

private def nextLevel {F G : FrameSheaf.{u,v} L} (S : LiftLevel G) (f : SheafMap F G) :
    LiftLevel F where
  Index := Σ i : S.Index, Σ W : {W : L // W ≤ S.opens i},
    {t : F.sectionOn W.val // f.app W.val t = G.res W.property (S.label i)}
  opens i := i.2.1.val
  label i := i.2.2.val

private def liftLevels (F : ℕ → FrameSheaf.{u,v} L)
    (f : ∀ n, SheafMap (F (n + 1)) (F n)) (U : L) (s : (F 0).sectionOn U) :
    (n : ℕ) → LiftLevel (F n)
  | 0 => ⟨PUnit, fun _ => U, fun _ => s⟩
  | n + 1 => nextLevel (liftLevels F f U s n) (f n)

private def liftTree (F : ℕ → FrameSheaf.{u,v} L)
    (f : ∀ n, SheafMap (F (n + 1)) (F n)) (local_epi : ∀ n, LocallySurjective (f n))
    (U : L) (s : (F 0).sectionOn U) : CoverTree.{u,v} L where
  Index n := (liftLevels F f U s n).Index
  opens n := (liftLevels F f U s n).opens
  parent _ i := i.1
  children_cover n i := by
    let S := liftLevels F f U s n
    let a (j : {j : (nextLevel S (f n)).Index // j.1 = i}) := (nextLevel S (f n)).opens j.val
    change (⨆ j, a j) = S.opens i
    apply le_antisymm
    · apply iSup_le
      intro j
      have e : j.val.1 = i := j.property
      exact e ▸ j.val.2.1.property
    · apply local_epi n _ (S.label i)
      rintro V le_V ⟨t, ht⟩
      exact le_iSup a ⟨⟨i, ⟨V, le_V⟩, ⟨t, ht⟩⟩, rfl⟩

private theorem tree_to_dependent (h : TreeRefinement.{u,v} L) :
    DependentChoice.{u,v} L := by
  intro F f local_epi U s
  let T := liftTree F f local_epi U s
  let S (n : ℕ) := liftLevels F f U s n
  intro W bound
  apply h T PUnit.unit W
  rintro V le_V ⟨p, _, coherent⟩
  apply bound V le_V
  let glued (n : ℕ) := glueDisjoint (F n) (p n)
    (fun i => (F n).res ((p n).subordinate i) ((S n).label i))
  let t (n : ℕ) := (glued n).choose
  have spec (n : ℕ) (i : T.Index n) :
      (F n).res (piece_le (p n) i) (t n) =
        (F n).res ((p n).subordinate i) ((S n).label i) := (glued n).choose_spec.1 i
  have unique (n : ℕ) (z : (F n).sectionOn V)
      (hz : ∀ i : T.Index n, (F n).res (piece_le (p n) i) z =
        (F n).res ((p n).subordinate i) ((S n).label i)) :
      z = t n := (glued n).choose_spec.2 z hz
  refine ⟨t, (unique 0 _ ?_).symm, ?_⟩
  · intro i
    exact (F 0).res_comp (piece_le (p 0) i) le_V s
  · intro n
    -- Compare the two sections on the finer, child-level cover.
    have child_cover (z w : (F n).sectionOn V)
        (agree : ∀ i : T.Index (n + 1),
          (F n).res (piece_le (p (n + 1)) i) z =
            (F n).res (piece_le (p (n + 1)) i) w) : z = w := by
      obtain ⟨g, _, uniq⟩ := glueDisjoint (F n) (p (n + 1))
        (fun i => (F n).res (piece_le (p (n + 1)) i) w)
      exact (uniq z agree).trans (uniq w (fun _ => rfl)).symm
    have eq : (f n).app V (t (n + 1)) = t n := by
      apply child_cover
      intro i
      let j := T.parent n i
      have below_parent : T.opens (n + 1) i ≤ T.opens n j := i.2.1.property
      have label_compat : (f n).app (T.opens (n + 1) i) ((S (n + 1)).label i) =
          (F n).res below_parent ((S n).label j) := i.2.2.property
      calc
        _ = (f n).app _ ((F (n + 1)).res (piece_le (p (n + 1)) i) (t (n + 1))) :=
          (f n).naturality _ _
        _ = (f n).app _ ((F (n + 1)).res ((p (n + 1)).subordinate i) ((S (n + 1)).label i)) :=
          congrArg ((f n).app _) (spec (n + 1) i)
        _ = (F n).res ((p (n + 1)).subordinate i)
            ((f n).app _ ((S (n + 1)).label i)) := ((f n).naturality _ _).symm
        _ = (F n).res (coherent n i) ((F n).res ((p n).subordinate j) ((S n).label j)) := by
          rw [label_compat]
          exact ((F n).res_comp ((p (n + 1)).subordinate i) below_parent ((S n).label j)).trans
            ((F n).res_comp (coherent n i) ((p n).subordinate j) ((S n).label j)).symm
        _ = (F n).res (coherent n i) ((F n).res (piece_le (p n) j) (t n)) := by
          rw [spec n j]
        _ = (F n).res (piece_le (p (n + 1)) i) (t n) := (F n).res_comp _ _ _
    exact eq

private abbrev TreeNode (T : CoverTree.{u,v} L) := Σ n, T.Index n
private abbrev TreeChild (T : CoverTree.{u,v} L) := Σ n, T.Index (n + 1)

private def nodeOpen (T : CoverTree.{u,v} L) (a : TreeNode T) := T.opens a.1 a.2

private def childNode {T : CoverTree.{u,v} L} (a : TreeChild T) : TreeNode T :=
  ⟨a.1 + 1, a.2⟩

private def parentNode {T : CoverTree.{u,v} L} (a : TreeChild T) : TreeNode T :=
  ⟨a.1, T.parent a.1 a.2⟩

private theorem childNode_injective {T : CoverTree.{u,v} L} :
    Function.Injective (childNode (T := T)) := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  have e : n = m := Nat.succ.inj (congrArg Sigma.fst h)
  subst m
  have e' : i = j := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst j
  rfl

private theorem le_of_local_meets {U x y : L} (le_U : x ≤ U)
    {P : ∀ V : L, V ≤ U → Prop} (h : Locally U P)
    (local_le : ∀ V le_V, P V le_V → x ⊓ V ≤ y) : x ≤ y := by
  let a (i : {V : L // ∃ le_V : V ≤ U, P V le_V}) := i.val
  have cover : (⨆ i, a i) = U := by
    apply le_antisymm (iSup_le fun i => i.property.choose)
    exact h _ fun V le_V witness => le_iSup a ⟨V, le_V, witness⟩
  calc
    x = x ⊓ U := (inf_eq_left.mpr le_U).symm
    _ = x ⊓ (⨆ i, a i) := congrArg (x ⊓ ·) cover.symm
    _ = ⨆ i, x ⊓ a i := inf_iSup_eq _ _
    _ ≤ y := iSup_le fun i => local_le i.val i.property.choose i.property.choose_spec

-- Both sections are locally labelled by nodes. A successor carries only
-- child labels, and each of its pieces lies inside its parent's piece.
private def treeRelation (T : CoverTree.{u,v} L) :
    LocalRelation (partitionSheaf (nodeOpen T)) where
  holds _ p q :=
    (∀ i : T.Index 0, q.piece ⟨0, i⟩ = ⊥) ∧
    (∀ a : TreeChild T, q.piece (childNode a) ≤ p.piece (parentNode a))
  restricts := by
    intro V U le_V p q edge
    refine ⟨fun i => ?_, fun a => inf_le_inf_right _ (edge.2 a)⟩
    change _ ⊓ _ = ⊥
    rw [edge.1 i, bot_inf_eq]
  isLocal := by
    intro U p q h
    constructor
    · intro i
      apply eq_bot_iff.mpr
      apply le_of_local_meets (piece_le q ⟨0, i⟩) h
      exact fun _ _ edge => (edge.1 i).le
    · intro a
      apply le_of_local_meets (piece_le q (childNode a)) h
      exact fun _ _ edge => (edge.2 a).trans inf_le_left

private theorem treeRelation_total (T : CoverTree.{u,v} L) (U : L)
    (p : Partition (nodeOpen T) U) :
    Locally U (fun V h => ∃ q : Partition (nodeOpen T) V,
      (treeRelation T).holds V (restrictPartition h p) q) := by
  let c (a : TreeChild T) := nodeOpen T (childNode a) ⊓ p.piece (parentNode a)
  have le_U (a : TreeChild T) : c a ≤ U := inf_le_right.trans (piece_le p (parentNode a))
  have cover : (⨆ a, c a) = U := by
    apply le_antisymm (iSup_le le_U)
    apply p.cover.ge.trans
    apply iSup_le
    rintro ⟨n, i⟩
    calc
      p.piece ⟨n, i⟩ = T.opens n i ⊓ p.piece ⟨n, i⟩ :=
        (inf_eq_right.mpr (p.subordinate ⟨n, i⟩)).symm
      _ = ⨆ j : {j // T.parent n j = i}, T.opens (n + 1) j.val ⊓ p.piece ⟨n, i⟩ := by
        rw [← T.children_cover n i, iSup_inf_eq]
      _ ≤ ⨆ a, c a := by
        apply iSup_le
        rintro ⟨j, hj⟩
        have e : parentNode (T := T) ⟨n, j⟩ = ⟨n, i⟩ := congrArg (Sigma.mk n) hj
        calc
          T.opens (n + 1) j ⊓ p.piece ⟨n, i⟩ = c ⟨n, j⟩ :=
            congrArg (fun a => T.opens (n + 1) j ⊓ p.piece a) e.symm
          _ ≤ _ := le_iSup c ⟨n, j⟩
  apply locally_of_cover c le_U cover
  intro a
  let q := singlePiece (a := nodeOpen T) (childNode a) (inf_le_left : c a ≤ _)
  refine ⟨q, ⟨fun i => ?_, fun b => ?_⟩⟩
  · have ne : (⟨0, i⟩ : TreeNode T) ≠ childNode a :=
      fun e => Nat.succ_ne_zero _ (congrArg Sigma.fst e).symm
    classical
    simp [q, singlePiece, ne]
  · change q.piece (childNode b) ≤ p.piece (parentNode b) ⊓ c a
    classical
    by_cases e : childNode b = childNode a
    · obtain rfl := childNode_injective e
      change (singlePiece (childNode b) _).piece (childNode b) ≤ _
      rw [singlePiece_at]
      exact le_inf inf_le_right le_rfl
    · simp [q, singlePiece, e]

private def partitionAtLevel {T : CoverTree.{u,v} L} {U : L}
    (p : Partition (nodeOpen T) U) (n : ℕ)
    (support : ∀ a : TreeNode T, a.1 ≠ n → p.piece a = ⊥) : Partition (T.opens n) U where
  piece i := p.piece ⟨n, i⟩
  subordinate i := p.subordinate ⟨n, i⟩
  disjoint _ _ ne := p.disjoint (fun e => ne (eq_of_heq (Sigma.mk.inj_iff.mp e).2))
  cover := by
    apply le_antisymm (iSup_le fun i => piece_le p ⟨n, i⟩)
    apply p.cover.ge.trans
    apply iSup_le
    rintro ⟨m, i⟩
    by_cases e : m = n
    · subst m
      exact le_iSup (fun j => p.piece ⟨n, j⟩) i
    · rw [support ⟨m, i⟩ e]
      exact bot_le

private theorem internal_to_tree (h : InternalDependentChoice.{u,v} L) :
    TreeRefinement.{u,v} L := by
  intro T r W bound
  let root : TreeNode T := ⟨0, r⟩
  let s := singlePiece (a := nodeOpen T) root (le_rfl : T.opens 0 r ≤ nodeOpen T root)
  apply h (partitionSheaf (nodeOpen T)) (treeRelation T) (treeRelation_total T) _ s W
  rintro V le_V ⟨p, initial, edges⟩
  have initial_piece (a : TreeNode T) : (p 0).piece a = s.piece a ⊓ V :=
    congrArg (fun z : Partition (nodeOpen T) V => z.piece a) initial
  have support (n : ℕ) : ∀ a : TreeNode T, a.1 ≠ n → (p n).piece a = ⊥ := by
    induction n with
    | zero =>
      intro a ne
      have e : a ≠ root := fun eq => ne (congrArg Sigma.fst eq)
      classical
      simp [initial_piece, s, singlePiece, e]
    | succ n ih =>
      rintro ⟨_ | m, i⟩ ne
      · exact (edges n).1 i
      · have e : m ≠ n := fun eq => ne (congrArg Nat.succ eq)
        have below := (edges n).2 ⟨m, i⟩
        exact le_antisymm
          (below.trans_eq (ih ⟨m, T.parent m i⟩ e)) bot_le
  apply bound V le_V
  refine ⟨fun n => partitionAtLevel (p n) n (support n), ?_, fun n i => (edges n).2 ⟨n, i⟩⟩
  change (p 0).piece root = V
  have hs : s.piece root = T.opens 0 r := singlePiece_at root _
  rw [initial_piece, hs, inf_eq_right.mpr le_V]

-- A stage of the finite paths records its sheaf and its last-entry map.
private structure PathStage (F : FrameSheaf.{u,v} L) where
  sheaf : FrameSheaf.{u,v} L
  last : SheafMap sheaf F

private def extendPaths {F : FrameSheaf.{u,v} L} (R : LocalRelation F)
    (S : PathStage F) : FrameSheaf.{u,v} L where
  sectionOn U := {p : S.sheaf.sectionOn U × F.sectionOn U // R.holds U (S.last.app U p.1) p.2}
  res h p := ⟨(S.sheaf.res h p.val.1, F.res h p.val.2), by
    rw [← S.last.naturality]
    exact R.restricts h p.property⟩
  res_id p := Subtype.ext <| Prod.ext (S.sheaf.res_id p.val.1) (F.res_id p.val.2)
  res_comp h k p :=
    Subtype.ext <| Prod.ext (S.sheaf.res_comp h k p.val.1) (F.res_comp h k p.val.2)
  glue a p agree := by
    have first_agree i j := congrArg (fun t => t.val.1) (agree i j)
    have second_agree i j := congrArg (fun t => t.val.2) (agree i j)
    obtain ⟨s, hs, unique_s⟩ := S.sheaf.glue a (fun i => (p i).val.1) first_agree
    obtain ⟨t, ht, unique_t⟩ := F.glue a (fun i => (p i).val.2) second_agree
    have edge : R.holds (⨆ i, a i) (S.last.app _ s) t := by
      apply R.isLocal
      apply locally_of_cover a (le_iSup a) rfl
      intro i
      rw [S.last.naturality, hs i, ht i]
      exact (p i).property
    refine ⟨⟨(s, t), edge⟩, fun i => Subtype.ext (Prod.ext (hs i) (ht i)), ?_⟩
    intro z hz
    apply Subtype.ext
    exact Prod.ext (unique_s z.val.1 (fun i => congrArg (fun w => w.val.1) (hz i)))
      (unique_t z.val.2 (fun i => congrArg (fun w => w.val.2) (hz i)))

private def pathTruncation {F : FrameSheaf.{u,v} L} (R : LocalRelation F)
    (S : PathStage F) : SheafMap (extendPaths R S) S.sheaf where
  app _ p := p.val.1
  naturality _ _ := rfl

private def pathStages {F : FrameSheaf.{u,v} L} (R : LocalRelation F) :
    ℕ → PathStage F
  | 0 => ⟨F, ⟨fun _ s => s, fun _ _ => rfl⟩⟩
  | n + 1 => ⟨extendPaths R (pathStages R n), ⟨fun _ p => p.val.2, fun _ _ => rfl⟩⟩

private theorem dependent_to_internal (h : DependentChoice.{u,v} L) :
    InternalDependentChoice.{u,v} L := by
  intro F R total U s W bound
  let stages := pathStages R
  let trunc (n : ℕ) := pathTruncation R (stages n)
  have epi (n : ℕ) : LocallySurjective (trunc n) := by
    intro A z B upper
    apply total A ((stages n).last.app A z) B
    rintro V hv ⟨t, edge⟩
    apply upper V hv
    refine ⟨⟨((stages n).sheaf.res hv z, t), ?_⟩, rfl⟩
    rw [← (stages n).last.naturality]
    exact edge
  apply h (fun n => (stages n).sheaf) trunc epi U s W
  rintro V hv ⟨p, initial, compat⟩
  apply bound V hv
  let t (n : ℕ) : F.sectionOn V := (stages n).last.app V (p n)
  refine ⟨t, initial, ?_⟩
  intro n
  have edge : R.holds V ((stages n).last.app V ((trunc n).app V (p (n + 1))))
      (t (n + 1)) := (p (n + 1)).property
  rwa [compat n] at edge

private theorem countable_to_refinement (h : CountableChoice.{u,v} L) :
    CountableRefinement.{u,v} L := by
  intro U I a cover
  let F (n : ℕ) := partitionSheaf (a n)
  have locally_inhabited (n : ℕ) : Locally U (fun V _ => Nonempty ((F n).sectionOn V)) := by
    have le_U (i : I n) : a n i ≤ U := cover n ▸ le_iSup (a n) i
    apply locally_of_cover (a n) le_U (cover n)
    intro i
    exact ⟨singlePiece i le_rfl⟩
  exact h F U locally_inhabited

private theorem refinement_to_countable (h : CountableRefinement.{u,v} L) :
    CountableChoice.{u,v} L := by
  intro F U locally_inhabited W bound
  let I (n : ℕ) := {V : L // ∃ le_V : V ≤ U, Nonempty ((F n).sectionOn V)}
  let a (n : ℕ) (i : ULift.{v} (I n)) := i.down.val
  have cover (n : ℕ) : (⨆ i, a n i) = U := by
    apply le_antisymm (iSup_le fun i => i.down.property.choose)
    apply locally_inhabited n
    intro V le_V witness
    exact le_iSup (a n) ⟨⟨V, le_V, witness⟩⟩
  apply h U _ a cover W
  rintro V le_V ⟨p⟩
  apply bound V le_V
  refine ⟨fun n => ?_⟩
  let s (i : ULift.{v} (I n)) : (F n).sectionOn (a n i) :=
    Classical.choice i.down.property.choose_spec
  exact (glueDisjoint (F n) (p n) (fun i => (F n).res ((p n).subordinate i) (s i))).choose

end OMA.S_mo_220981

open OMA.S_mo_220981 in
theorem OMA.solution : type_of% @OMA.S_mo_220981.main := by
  intro L inst
  exact ⟨⟨fun h => tree_to_dependent (internal_to_tree h), dependent_to_internal⟩,
    ⟨dependent_to_tree, tree_to_dependent⟩, ⟨countable_to_refinement, refinement_to_countable⟩⟩
