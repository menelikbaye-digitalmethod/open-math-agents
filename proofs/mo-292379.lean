import OMAStatements.S_mo_292379

open Set Metric MeasureTheory TopologicalSpace OMA.S_mo_292379

private abbrev Pt := ℝ × ℝ

private structure Tile where
  c : Pt
  r : ℝ
  pos : 0 < r

private def Tile.xx (T : Tile) := closedBall T.c.1 T.r
private def Tile.yy (T : Tile) := closedBall T.c.2 T.r
private def Tile.body (T : Tile) := T.xx ×ˢ T.yy

private theorem center_mem (T : Tile) : T.c ∈ T.body :=
  ⟨mem_closedBall_self T.pos.le,mem_closedBall_self T.pos.le⟩

private theorem corners {T : Tile} {A B : Set ℝ} (h : T.body ⊆ A ×ˢ B) :
    T.xx ⊆ A ∧ T.yy ⊆ B :=
  ⟨fun x hx => (h (show (x,T.c.2) ∈ T.body from ⟨hx,(center_mem T).2⟩)).1,
   fun y hy => (h (show (T.c.1,y) ∈ T.body from ⟨(center_mem T).1,hy⟩)).2⟩

private def rats : Set ℝ := range ((↑) : ℚ → ℝ)

private theorem reservoir (x r : ℝ) (hr : 0 < r) :
    ∃ K : Set ℝ, K ⊆ ball x r ∧ IsCompact K ∧ 0 < volume K ∧ Disjoint K rats := by
  have hc : rats.Countable := countable_range _
  have P : 0 < volume (ball x r \ rats) := by
    rw [measure_sdiff_null (hc.measure_zero volume)]
    exact isOpen_ball.measure_pos volume ⟨x,mem_ball_self hr⟩
  obtain ⟨K,hK,co,hp⟩ := (isOpen_ball.measurableSet.diff hc.measurableSet).exists_lt_isCompact P
  exact ⟨K,fun y hy => (hK hy).1,co,hp,Set.disjoint_left.mpr fun y hy => (hK hy).2⟩

private structure Clear (K L : Set ℝ) where
  U : Set ℝ
  V : Set ℝ
  ou : IsOpen U
  ov : IsOpen V
  ku : K ⊆ U
  lv : L ⊆ V

private theorem insertTile {K L : Set ℝ} (cK : IsClosed K) (cL : IsClosed L)
    (rk : Disjoint K rats) (rl : Disjoint L rats) (S : Clear K L)
    (O : Set Pt) (ho : IsOpen O) (he : (O ∩ (K ×ˢ L)).Nonempty)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ T : Tile, T.r ≤ δ ∧ T.xx ⊆ S.U \ K ∧ T.yy ⊆ S.V \ L ∧ T.body ⊆ O := by
  let W := O ∩ (S.U ×ˢ S.V)
  have wo : IsOpen W := ho.inter (S.ou.prod S.ov)
  obtain ⟨p,hp,hk,hl⟩ := he
  have ne : W.Nonempty := ⟨p,hp,S.ku hk,S.lv hl⟩
  have dense := Rat.isDenseEmbedding_coe_real.dense.prodMap Rat.isDenseEmbedding_coe_real.dense
  obtain ⟨w,hw,⟨q,rfl⟩⟩ := dense.inter_open_nonempty W wo ne
  let v : Pt := ((q.1:ℝ),(q.2:ℝ))
  have vm : v ∈ W := hw
  have vK : v.1 ∉ K := fun h => Set.disjoint_left.mp rk h ⟨q.1,rfl⟩
  have vL : v.2 ∉ L := fun h => Set.disjoint_left.mp rl h ⟨q.2,rfl⟩
  let D := O ∩ ((S.U \ K) ×ˢ (S.V \ L))
  have od : IsOpen D := ho.inter ((S.ou.sdiff cK).prod (S.ov.sdiff cL))
  have hdv : v ∈ D := ⟨vm.1,⟨vm.2.1,vK⟩,⟨vm.2.2,vL⟩⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (od.mem_nhds hdv)
  let T : Tile := ⟨v,min r δ,lt_min hr hd⟩
  have ts : T.body ⊆ D := by
    change closedBall v.1 (min r δ) ×ˢ closedBall v.2 (min r δ) ⊆ D
    rw [closedBall_prod_same]
    exact (closedBall_subset_closedBall (min_le_left _ _)).trans sub
  have p := corners (fun x hx => (ts hx).2)
  exact ⟨T,min_le_right _ _,p.1,p.2,fun x hx => (ts hx).1⟩


private structure Children (T : Tile) where
  child : ℕ → Tile
  small : ∀ i, (child i).r ≤ T.r/2
  nestX : ∀ i, (child i).xx ⊆ T.xx
  nestY : ∀ i, (child i).yy ⊆ T.yy
  sepX : ∀ i j, i ≠ j → Disjoint (child i).xx (child j).xx
  sepY : ∀ i j, i ≠ j → Disjoint (child i).yy (child j).yy
  escape : ∀ F : Set Pt, IsClosed F → volume F = 0 → ∃ i, (child i).body ⊆ Fᶜ

private theorem childrenExist (T : Tile) : Nonempty (Children T) := by
  classical
  obtain ⟨K,hK,coK,pK,rK⟩ := reservoir T.c.1 T.r T.pos
  obtain ⟨L,hL,coL,pL,rL⟩ := reservoir T.c.2 T.r T.pos
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis Pt
  let A := K ×ˢ L
  have posA : 0 < volume A := by
    change 0 < (volume.prod volume) (K ×ˢ L)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos pK.ne' pL.ne'
  have ane : A.Nonempty := by
    by_contra! h
    simp [h] at posA
  let target (n : ℕ) := if (b n ∩ A).Nonempty then b n else univ
  have op (n : ℕ) : IsOpen (target n) := by
    dsimp [target]
    split_ifs
    · exact hb.isOpen ⟨n,rfl⟩
    · exact isOpen_univ
  have meets (n : ℕ) : (target n ∩ A).Nonempty := by
    dsimp [target]
    split_ifs with h
    · exact h
    · simpa using ane
  choose pick pickProp using fun (n : ℕ) (S : Clear K L) =>
    insertTile coK.isClosed coL.isClosed rK rL S (target n) (op n) (meets n) (T.r/2) (by linarith [T.pos])
  let start : Clear K L := ⟨ball T.c.1 T.r,ball T.c.2 T.r,isOpen_ball,isOpen_ball,hK,hL⟩
  let next (n : ℕ) (S : Clear K L) : Clear K L :=
    ⟨S.U \ (pick n S).xx, S.V \ (pick n S).yy,
      S.ou.sdiff isClosed_closedBall,S.ov.sdiff isClosed_closedBall,
      fun x hx => ⟨S.ku hx,fun inBox => (pickProp n S).2.1 inBox |>.2 <| hx⟩,
      fun y hy => ⟨S.lv hy,fun inBox => (pickProp n S).2.2.1 inBox |>.2 <| hy⟩⟩
  let S : ℕ → Clear K L := Nat.rec start next
  let f (n : ℕ) := pick n (S n)
  have antU : Antitone (fun n => (S n).U) := antitone_nat_of_succ_le fun n _ h => h.1
  have antV : Antitone (fun n => (S n).V) := antitone_nat_of_succ_le fun n _ h => h.1
  have sep (i j : ℕ) (H : i < j) : Disjoint (f i).xx (f j).xx ∧ Disjoint (f i).yy (f j).yy := by
    constructor
    · refine Set.disjoint_left.mpr fun x hi hj => ?_
      exact (antU (show i+1 ≤ j by omega) ((pickProp j (S j)).2.1 hj).1).2 hi
    · refine Set.disjoint_left.mpr fun y hi hj => ?_
      exact (antV (show i+1 ≤ j by omega) ((pickProp j (S j)).2.2.1 hj).1).2 hi
  refine ⟨⟨f,fun n => (pickProp n (S n)).1,?_,?_,?_,?_,?_⟩⟩
  · intro n x hx
    exact ball_subset_closedBall (antU (Nat.zero_le n) ((pickProp n (S n)).2.1 hx).1)
  · intro n x hx
    exact ball_subset_closedBall (antV (Nat.zero_le n) ((pickProp n (S n)).2.2.1 hx).1)
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact (sep i j h).1
    · exact (sep j i h).1.symm
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact (sep i j h).2
    · exact (sep j i h).2.symm
  · intro F closed null
    have ns : ¬A ⊆ F := fun h => posA.not_ge (null ▸ measure_mono h)
    obtain ⟨p,hp,hF⟩ := Set.not_subset.mp ns
    obtain ⟨U,⟨n,rfl⟩,hn,hsub⟩ := hb.exists_subset_of_mem_open (show p ∈ Fᶜ from hF) closed.isOpen_compl
    have hit : (b n ∩ A).Nonempty := ⟨p,hn,hp⟩
    exact ⟨n,((pickProp n (S n)).2.2.2).trans (by simpa [target,hit] using hsub)⟩

private noncomputable def children (T : Tile) : Children T := Classical.choice (childrenExist T)

private noncomputable def node : List ℕ → Tile
  | [] => ⟨(0,0),1,by norm_num⟩
  | i::s => (children (node s)).child i

private theorem nodeRadius (s : List ℕ) : (node s).r ≤ 1/((s.length:ℝ)+1) := by
  induction s with
  | nil => simp [node]
  | cons i s ih =>
    calc
      _ ≤ (node s).r/2 := (children (node s)).small i
      _ ≤ (1/((s.length:ℝ)+1))/2 := by gcongr
      _ ≤ _ := by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        rw [div_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [show (0:ℝ) ≤ s.length by positivity]

private theorem wordUnique (proj : Tile → Set ℝ)
    (nest : ∀ T i, proj ((children T).child i) ⊆ proj T)
    (sep : ∀ T i j, i ≠ j → Disjoint (proj ((children T).child i)) (proj ((children T).child j)))
    {s t : List ℕ} (h : s.length = t.length) {x : ℝ} (hs : x ∈ proj (node s))
    (ht : x ∈ proj (node t)) : s=t := by
  induction s generalizing t with
  | nil => simpa using h.symm
  | cons i s ih =>
    cases t with
    | nil => simp at h
    | cons j t =>
      have he := ih (by simpa using h) (nest (node s) i hs) (nest (node t) j ht)
      subst t
      have ij : i = j := by
        by_contra no
        exact Set.disjoint_left.mp (sep (node s) i j no) hs ht
      rw [ij]

private def branchSet : Set Pt :=
  ⋂ n : ℕ, ⋃ s : {s : List ℕ // s.length=n}, (node s.val).body

private theorem measurableBranches : MeasurableSet branchSet :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (isClosed_closedBall.prod isClosed_closedBall).measurableSet

private theorem sameBranch {p q : Pt} (hp : p ∈ branchSet) (hq : q ∈ branchSet)
    (he : p.1=q.1 ∨ p.2=q.2) : p=q := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr h))
  obtain ⟨s,hs⟩ := mem_iUnion.mp (mem_iInter.mp hp n)
  obtain ⟨t,ht⟩ := mem_iUnion.mp (mem_iInter.mp hq n)
  have eql : s.val = t.val := by
    rcases he with e | e
    · exact wordUnique Tile.xx (fun T => (children T).nestX) (fun T => (children T).sepX)
        (s.property.trans t.property.symm) hs.1 (e ▸ ht.1)
    · exact wordUnique Tile.yy (fun T => (children T).nestY) (fun T => (children T).sepY)
        (s.property.trans t.property.symm) hs.2 (e ▸ ht.2)
  rw [← eql] at ht
  have asBall (v : Pt) (hv : v ∈ (node s.val).body) : dist v (node s.val).c ≤ (node s.val).r := by
    exact max_le hv.1 hv.2
  have H := dist_triangle p (node s.val).c q
  rw [dist_comm (node s.val).c q] at H
  have R := nodeRadius s.val
  rw [s.property] at R
  linarith [asBall p hs,asBall q ht]

private theorem coveredSmall {A : Set ℝ} (h : A.Subsingleton) : Covered A := by
  obtain ⟨x,hx⟩ : ∃ x : ℝ, A ⊆ {x} := by
    rcases A.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
    · exact ⟨0,h0 ▸ Set.empty_subset _⟩
    · exact ⟨x,fun _ hy => h hy hx⟩
  exact ⟨fun _ => {x},fun _ => ⟨isClosed_singleton,measure_singleton x⟩,by simpa using hx⟩

private theorem escapesAll (F : ℕ → Set Pt) (hf : ∀ n, IsClosed (F n) ∧ volume (F n)=0) :
    ∃ p ∈ branchSet, p ∉ ⋃ n, F n := by
  classical
  choose i esc using fun n s => (children (node s)).escape (F n) (hf n).1 (hf n).2
  let w : ℕ → List ℕ := Nat.rec [] (fun n s => i n s :: s)
  have len : ∀ n, (w n).length=n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  let D (n : ℕ) := (node (w n)).body
  have nested (n : ℕ) : D (n+1) ⊆ D n :=
    Set.prod_mono ((children (node (w n))).nestX _) ((children (node (w n))).nestY _)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D nested
    (fun n => ⟨_,center_mem _⟩) (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))
    (fun _ => isClosed_closedBall.prod isClosed_closedBall)
  refine ⟨p,mem_iInter.mpr (fun n => mem_iUnion.mpr ⟨⟨w n,len n⟩,mem_iInter.mp hp n⟩),?_⟩
  intro h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  exact esc n (w n) (mem_iInter.mp hp (n+1)) hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292379.main) := by
  intro h
  have sect (a b : ℝ) :
      Covered {x : ℝ | (x,b) ∈ branchSet} ∧ Covered {y : ℝ | (a,y) ∈ branchSet} := by
    constructor
    · exact coveredSmall fun x hx y hy => congrArg Prod.fst (sameBranch hx hy (.inr rfl))
    · exact coveredSmall fun x hx y hy => congrArg Prod.snd (sameBranch hx hy (.inl rfl))
  obtain ⟨F,hF,inc⟩ := h branchSet measurableBranches sect
  obtain ⟨p,hp,hn⟩ := escapesAll F hF
  exact hn (inc hp)
