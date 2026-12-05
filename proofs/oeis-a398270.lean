import OMAStatements.S_oeis_a398270

/-!
# Maximum induced forests in rectangular grid graphs

An induced tree can attain the maximum order of an induced forest. The proof
compares the component count with the lost boundary incidences and adjacent
deleted vertices. It constructs trees by extending explicitly ranked tiles.
For odd rectangles the induction passes through the grid of even-even
vertices. The two thin cases use a finite frontier scan with periodic
potentials. Both the ranked tiles and the transition inequalities are checked
in the kernel.
-/

open SimpleGraph
open OMA.S_oeis_a398270

namespace GridForest

theorem pathBridge {n : ℕ} (u v : Fin n) (h : u.val + 1 = v.val) :
    (pathGraph n).IsBridge s(u, v) := by
  rw [isBridge_iff, reachable_iff_reflTransGen]
  intro hr
  have keep {x y : Fin n} (hx : x.val ≤ u.val)
      (e : ((pathGraph n).deleteEdges {s(u, v)}).Adj x y) : y.val ≤ u.val := by
    rw [deleteEdges_adj, pathGraph_adj] at e
    by_contra! hy
    have hx' : x = u := Fin.ext (by omega)
    have hy' : y = v := Fin.ext (by omega)
    subst x
    subst y
    exact e.2 (Set.mem_singleton _)
  have extend {z : Fin n} (hz : Relation.ReflTransGen
      (((pathGraph n).deleteEdges {s(u,v)}).Adj) u z) : z.val ≤ u.val := by
    induction hz with
    | refl => exact le_rfl
    | tail _ step ih => exact keep ih step
  have := extend hr
  omega

theorem pathTree (n : ℕ) : (pathGraph (n+1)).IsTree := by
  refine ⟨pathGraph_connected n, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro u v h
  rcases pathGraph_adj.mp h with h | h
  · exact pathBridge u v h
  · simpa only [Sym2.eq_swap] using pathBridge v u h

def lineIso (n : ℕ) : grid 1 n ≃g pathGraph n where
  toFun := Prod.snd
  invFun x := (0,x)
  left_inv x := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    have h : a.1 = b.1 := Subsingleton.elim _ _
    simp [grid, h]

theorem optimalOfTree {V : Type*} [Fintype V] (G : SimpleGraph V) (h : G.IsTree) :
    ∃ t : Finset V, (G.induce (↑t : Set V)).IsTree ∧
      ∀ u : Finset V, (G.induce (↑u : Set V)).IsAcyclic → u.card ≤ t.card := by
  refine ⟨Finset.univ, ?_, fun u _ => Finset.card_le_card (Finset.subset_univ u)⟩
  have full : (↑(Finset.univ : Finset V) : Set V) = Set.univ := by ext x; simp
  rw [full]
  exact (induceUnivIso G).isTree_iff.mpr h

theorem oneSide (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : m = 1 ∨ n = 1) :
    ∃ t : Finset (Fin m × Fin n), ((grid m n).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin m × Fin n),
        ((grid m n).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card := by
  apply optimalOfTree
  rcases hd with rfl | rfl
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (lineIso _).isTree_iff.mpr (pathTree k)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (boxProdComm (pathGraph _) (pathGraph _)).isTree_iff.mpr
      ((lineIso _).isTree_iff.mpr (pathTree k))

end GridForest

open SimpleGraph
open OMA.S_oeis_a398270

namespace GridForest

theorem acyclicOfEarlier {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)
    (unique : ∀ x y z, G.Adj x y → G.Adj x z →
      rank y ≤ rank x → rank z ≤ rank x → y = z) : G.IsAcyclic := by
  classical
  intro start cycle hc
  obtain ⟨x, hx, hmax⟩ := cycle.support.toFinset.exists_max_image rank
    ⟨start, List.mem_toFinset.mpr cycle.start_mem_support⟩
  have hxs := List.mem_toFinset.mp hx
  let p := cycle.rotate x hxs
  have hp : p.IsCycle := hc.rotate hxs
  have upper (i : ℕ) : rank (p.getVert i) ≤ rank x := by
    apply hmax
    apply List.mem_toFinset.mpr
    exact (cycle.mem_support_rotate_iff x hxs).mp (p.getVert_mem_support i)
  exact hp.snd_ne_penultimate (unique x p.snd p.penultimate (p.adj_snd hp.not_nil)
    (p.adj_penultimate hp.not_nil).symm (upper _) (upper _))

def comb (n : ℕ) : Finset (Fin 2 × Fin n) :=
  Finset.univ.filter fun x => x.1 = 0 ∨ x.2.val % 2 = 0

theorem mem_comb {n : ℕ} (x : Fin 2 × Fin n) :
    x ∈ comb n ↔ x.1 = 0 ∨ x.2.val % 2 = 0 := by simp [comb]

theorem combTree (n : ℕ) (hn : 0 < n) :
    ((grid 2 n).induce (↑(comb n) : Set _)).IsTree := by
  let G := (grid 2 n).induce (↑(comb n) : Set _)
  let spine : pathGraph n →g G :=
    { toFun := fun c => ⟨(0,c), (mem_comb _).mpr (Or.inl rfl)⟩
      map_rel' := fun {x y} h => (boxProd_adj_right).mpr h }
  refine ⟨?_, acyclicOfEarlier G (fun x => 2*x.val.2.val + x.val.1.val) ?_⟩
  · let c : Fin n := ⟨0,hn⟩
    apply (connected_iff_exists_forall_reachable G).mpr
    refine ⟨spine c, fun x => ?_⟩
    have reach := ((pathGraph_preconnected n) c x.val.2).map spine
    by_cases h : x.val.1 = 0
    · exact (show spine x.val.2 = x from Subtype.ext (Prod.ext h.symm rfl)) ▸ reach
    · apply reach.trans
      apply Adj.reachable
      change (grid 2 n).Adj (0,x.val.2) x.val
      apply Or.inl
      refine ⟨pathGraph_adj.mpr (Or.inl ?_),rfl⟩
      have hne : x.val.1.val ≠ 0 := fun q => h (Fin.ext q)
      have := x.val.1.isLt
      change 0+1 = x.val.1.val
      omega
  · intro x y z hxy hxz hy hz
    have xx := (mem_comb _).mp x.property
    have yy := (mem_comb _).mp y.property
    have zz := (mem_comb _).mp z.property
    change (grid 2 n).Adj x.val y.val at hxy
    change (grid 2 n).Adj x.val z.val at hxz
    simp only [grid, boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_zero] at *
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem squareObstruction {V : Type*} {G : SimpleGraph V}
    (h : G.IsAcyclic) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (had : G.Adj a d) (hdc : G.Adj d c) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  let q : G.Walk a c := .cons had (.cons hdc .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hab.ne,hbc.ne,hac]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,had.ne,hdc.ne,hac]
  have eq := (h.subsingleton_path a c).elim (⟨p,hp⟩ : G.Path a c) ⟨q,hq⟩
  exact hbd (congrArg (fun t : G.Path a c => t.val.snd) eq)

theorem holeInPair {n : ℕ} (u : Finset (Fin 2 × Fin n))
    (hu : ((grid 2 n).induce (↑u : Set _)).IsAcyclic) (l r : Fin n)
    (hlr : l.val + 1 = r.val) : ∃ x : Fin 2 × Fin n, x ∉ u ∧ (x.2 = l ∨ x.2 = r) := by
  classical
  by_contra! contra
  let a : ↥u := ⟨(0,l), by by_contra hh; exact (contra (0,l) hh).1 rfl⟩
  let b : ↥u := ⟨(1,l), by by_contra hh; exact (contra (1,l) hh).1 rfl⟩
  let c : ↥u := ⟨(1,r), by by_contra hh; exact (contra (1,r) hh).2 rfl⟩
  let d : ↥u := ⟨(0,r), by by_contra hh; exact (contra (0,r) hh).2 rfl⟩
  have vert : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have horiz := pathGraph_adj.mpr (Or.inl hlr)
  apply squareObstruction hu (a:=a) (b:=b) (c:=c) (d:=d)
  · exact Or.inl ⟨vert,rfl⟩
  · exact Or.inr ⟨horiz,rfl⟩
  · exact Or.inr ⟨horiz,rfl⟩
  · exact Or.inl ⟨vert,rfl⟩
  · exact fun e => (by decide : (0:Fin 2) ≠ 1) (congrArg (fun x => x.val.1) e)
  · exact fun e => (by decide : (1:Fin 2) ≠ 0) (congrArg (fun x => x.val.1) e)

theorem ladder (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset (Fin 2 × Fin n), ((grid 2 n).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin 2 × Fin n), ((grid 2 n).induce (↑u : Set _)).IsAcyclic →
        u.card ≤ t.card := by
  classical
  refine ⟨comb n, combTree n hn, fun u hu => ?_⟩
  have missing (v : ↥(comb n)ᶜ) :
      ∃ w : ↥uᶜ, w.val.2.val / 2 = v.val.2.val / 2 := by
    have h := Finset.mem_compl.mp v.property
    rw [mem_comb, not_or] at h
    let lo : Fin n := ⟨v.val.2.val-1, by have := v.val.2.isLt; omega⟩
    have hp : lo.val+1 = v.val.2.val := by dsimp [lo]; omega
    obtain ⟨x,hx,hcol⟩ := holeInPair u hu lo v.val.2 hp
    refine ⟨⟨x,Finset.mem_compl.mpr hx⟩,?_⟩
    rcases hcol with hcol | hcol
    · rw [hcol]
      dsimp [lo]
      omega
    · rw [hcol]
  choose f hf using missing
  have inj : Function.Injective f := by
    intro x y hxy
    have hx := Finset.mem_compl.mp x.property
    have hy := Finset.mem_compl.mp y.property
    rw [mem_comb, not_or] at hx hy
    have he := (hf x).symm.trans ((congrArg (fun w : ↥uᶜ => w.val.2.val/2) hxy).trans (hf y))
    have hxr : x.val.1.val ≠ 0 := fun e => hx.1 (Fin.ext e)
    have hyr : y.val.1.val ≠ 0 := fun e => hy.1 (Fin.ext e)
    have := x.val.1.isLt
    have := y.val.1.isLt
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hc := Finset.card_le_card_of_injective inj
  have h₁ := Finset.card_compl_add_card (comb n)
  have h₂ := Finset.card_compl_add_card u
  omega

def mapInduced {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    G.induce (↑s : Set V) ≃g H.induce (↑(s.map e.toEquiv.toEmbedding) : Set W) := by
  apply e.induce
  rw [Finset.coe_map]
  exact e.injective.injOn.bijOn_image

theorem optimalMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (opt : ∃ t : Finset V, (G.induce (↑t : Set V)).IsTree ∧
      ∀ u : Finset V, (G.induce (↑u : Set V)).IsAcyclic → u.card ≤ t.card) :
     ∃ t : Finset W, (H.induce (↑t : Set W)).IsTree ∧
      ∀ u : Finset W, (H.induce (↑u : Set W)).IsAcyclic → u.card ≤ t.card := by
  obtain ⟨t,ht,h⟩ := opt
  refine ⟨t.map e.toEquiv.toEmbedding,(mapInduced e t).isTree_iff.mp ht,fun u hu => ?_⟩
  simpa only [Finset.card_map] using h _ ((mapInduced e.symm u).isAcyclic_iff.mp hu)

theorem twoSides (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : m = 2 ∨ n = 2) :
    ∃ t : Finset (Fin m × Fin n), ((grid m n).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin m × Fin n),
        ((grid m n).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card := by
  rcases hd with rfl | rfl
  · exact ladder _ hn
  · exact optimalMap (boxProdComm (pathGraph 2) (pathGraph m)) (ladder _ hm)

end GridForest

namespace GridForest

def inside (rows cols : ℤ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < rows ∧ 0 ≤ p.2 ∧ p.2 < cols

def step (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

theorem equalAlongRow {K : Type*} {rows cols : ℤ}
    (ink : ℤ × ℤ → Prop) (label : ℤ × ℤ → K)
    (bounded : ∀ p, ink p → inside rows cols p)
    (agree : ∀ a b, ink a → inside rows cols b → step a b → label a = label b)
    (two : ∀ p, inside rows cols p → ¬ink p →
      ∃ a b, ink a ∧ ink b ∧ step p a ∧ step p b ∧ a ≠ b) :
    ∀ r c, inside rows cols (r,c) → inside rows cols (r,c+1) →
      label (r,c) = label (r,c+1) := by
  intro r c hl hr
  by_contra ne
  let W : ℤ → Prop := fun j => ∃ i, inside rows cols (i,j) ∧
    inside rows cols (i,j+1) ∧ label (i,j) ≠ label (i,j+1)
  have extend (j : ℤ) (h : W j) : W (j+1) := by
    obtain ⟨i, hL, hR, diff⟩ := h
    have low : ¬ ink (i,j) := fun h => diff (agree _ _ h hR (Or.inl ⟨rfl,Or.inl rfl⟩))
    have high : ¬ ink (i,j+1) := fun h =>
      diff (agree _ _ h hL (Or.inl ⟨rfl,Or.inr rfl⟩)).symm
    have vertex {q : ℤ × ℤ} (s : step (i,j) q) :
        q = (i,j-1) ∨ q = (i,j+1) ∨ q = (i-1,j) ∨ q = (i+1,j) := by
      rcases q with ⟨a,b⟩
      simp only [step, Prod.mk.injEq] at *
      omega
    obtain ⟨a,b,ha,hb,ea,eb,ab⟩ := two _ hL low
    have vert : ink (i-1,j) ∨ ink (i+1,j) := by
      have := vertex ea
      have := vertex eb
      grind
    obtain ⟨k,hk,ki⟩ : ∃ k, ink (k,j) ∧ (k+1=i ∨ i+1=k) := by
      rcases vert with v | v
      · exact ⟨i-1,v,Or.inl (by omega)⟩
      · exact ⟨i+1,v,Or.inr rfl⟩
    have hbnd := bounded _ hk
    have ik : inside rows cols (k,j+1) := by
      simp only [inside] at hbnd hR ⊢
      omega
    have lk : label (k,j) = label (i,j) := agree _ _ hk hL (Or.inr ⟨rfl,ki⟩)
    have lk' : label (k,j) = label (k,j+1) := agree _ _ hk ik (Or.inl ⟨rfl,Or.inl rfl⟩)
    have empty : ¬ink (k,j+1) := fun bad =>
      diff (lk.symm.trans (lk'.trans (agree _ _ bad hR (Or.inr ⟨rfl,ki⟩))))
    obtain ⟨u,v,hu,hv,eu,ev,uv⟩ := two _ hR high
    have around {q : ℤ × ℤ} (s : step (i,j+1) q) :
        q = (i,j) ∨ q = (i,j+1+1) ∨ q = (i-1,j+1) ∨ q = (i+1,j+1) := by
      rcases q with ⟨a,b⟩
      simp only [step, Prod.mk.injEq] at *
      omega
    have east : ink (i,j+1+1) := by
      have := around eu
      have := around ev
      have hk' : k=i-1 ∨ k=i+1 := by omega
      grind
    have eastB := bounded _ east
    have ik' : inside rows cols (k,j+1+1) := by
      simp only [inside] at hbnd eastB ⊢
      omega
    have er : label (i,j+1+1) = label (i,j+1) :=
      agree _ _ east hR (Or.inl ⟨rfl,Or.inr rfl⟩)
    have eK : label (i,j+1+1) = label (k,j+1+1) :=
      agree _ _ east ik' (Or.inr ⟨rfl,ki.symm⟩)
    exact ⟨k,ik,ik',fun h => diff (lk.symm.trans (lk'.trans (h.trans (eK.symm.trans er))))⟩
  have many (n : ℕ) : W (c + n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using (show W c from ⟨r,hl,hr,ne⟩)
    | succ n ih => simpa only [Nat.cast_succ,← add_assoc] using extend _ ih
  obtain ⟨i, h, _⟩ := many (cols-c).toNat
  simp only [inside] at h hl
  omega

end GridForest

namespace GridForest

open SimpleGraph
open OMA.S_oeis_a398270

def pos {m n : ℕ} (x : Fin m × Fin n) : ℤ × ℤ := (x.1.val,x.2.val)

theorem pos_inside {m n : ℕ} (x : Fin m × Fin n) : inside m n (pos x) := by
  simp only [inside,pos]
  have := x.1.isLt
  have := x.2.isLt
  omega

def point {m n : ℕ} (p : ℤ × ℤ) (h : inside m n p) : Fin m × Fin n :=
  (⟨p.1.toNat, by unfold inside at h; omega⟩,⟨p.2.toNat, by unfold inside at h; omega⟩)

theorem pos_point {m n : ℕ} (p : ℤ × ℤ) (h : inside m n p) : pos (point p h) = p := by
  rcases p with ⟨i,j⟩
  simp only [inside] at h
  simp [point,pos,h.1,h.2.2.1]

theorem point_pos {m n : ℕ} (v : Fin m × Fin n) : point (pos v) (pos_inside v) = v := by
  apply Prod.ext <;> apply Fin.ext <;> simp [point,pos]

theorem pos_inj {m n : ℕ} : Function.Injective (@pos m n) := by
  intro x y h
  simpa [pos,Prod.ext_iff,Fin.ext_iff] using h

theorem step_pos {m n : ℕ} (a b : Fin m × Fin n) :
    step (pos a) (pos b) ↔ (grid m n).Adj a b := by
  simp only [step,pos,grid,boxProd_adj,pathGraph_adj,Fin.ext_iff]
  omega

theorem alongFinRow {m n : ℕ} {K : Type*} (s : Finset (Fin m × Fin n))
    (label : Fin m × Fin n → K)
    (agree : ∀ a ∈ s, ∀ b, (grid m n).Adj a b → label a = label b)
    (two : ∀ p ∉ s, ∃ a ∈ s, ∃ b ∈ s, (grid m n).Adj p a ∧ (grid m n).Adj p b ∧ a ≠ b)
    (i : Fin m) (l r : Fin n) (next : l.val+1=r.val) : label (i,l) = label (i,r) := by
  classical
  let ink (p : ℤ × ℤ) := ∃ h : inside m n p, point p h ∈ s
  let color (p : ℤ × ℤ) := if h : inside m n p then label (point p h) else label (i,l)
  have color_pos (a : Fin m × Fin n) : color (pos a) = label a := by
    simp [color,pos_inside,point_pos]
  have bounded : ∀ p, ink p → inside m n p := fun _ h => h.choose
  have agrees a b (ha : ink a) (hb : inside m n b) (hab : step a b) : color a = color b := by
    obtain ⟨ha,hs⟩ := ha
    simp only [color,dif_pos ha,dif_pos hb]
    apply agree _ hs
    apply (step_pos ..).mp
    simpa only [pos_point] using hab
  have twos p (hp : inside m n p) (he : ¬ink p) :
      ∃ a b, ink a ∧ ink b ∧ step p a ∧ step p b ∧ a ≠ b := by
    obtain ⟨a,ha,b,hb,ea,eb,ne⟩ := two (point p hp) (fun h => he ⟨hp,h⟩)
    refine ⟨pos a,pos b,⟨pos_inside a,by simpa only [point_pos]⟩,
      ⟨pos_inside b,by simpa only [point_pos]⟩,?_,?_,fun h => ne (pos_inj h)⟩
    · simpa only [pos_point] using (step_pos ..).mpr ea
    · simpa only [pos_point] using (step_pos ..).mpr eb
  have shift : (l.val : ℤ)+1 = r.val := by omega
  have hpoint : pos (i,r) = ((i.val : ℤ),(l.val:ℤ)+1) := by simp [pos,shift]
  have h := equalAlongRow ink color bounded agrees twos i.val l.val (pos_inside (i,l))
    (hpoint ▸ pos_inside (i,r))
  rw [← hpoint] at h
  exact (color_pos (i,l)).symm.trans (h.trans (color_pos (i,r)))

theorem colorConstant {m n : ℕ} {K : Type*} (s : Finset (Fin m × Fin n))
    (label : Fin m × Fin n → K)
    (agree : ∀ a ∈ s, ∀ b, (grid m n).Adj a b → label a = label b)
    (two : ∀ p ∉ s, ∃ a ∈ s, ∃ b ∈ s, (grid m n).Adj p a ∧ (grid m n).Adj p b ∧ a ≠ b) :
    ∀ a b, label a = label b := by
  classical
  let e := boxProdComm (pathGraph m) (pathGraph n)
  let t := s.map e.toEquiv.toEmbedding
  have mem (x : Fin n × Fin m) : x ∈ t ↔ x.swap ∈ s := Finset.mem_map_equiv
  have aT : ∀ a ∈ t, ∀ b, (grid n m).Adj a b → label a.swap = label b.swap :=
    fun a ha b hb => agree _ ((mem a).mp ha) _ (e.symm.map_rel_iff.mpr hb)
  have tT : ∀ p ∉ t, ∃ a ∈ t, ∃ b ∈ t, (grid n m).Adj p a ∧ (grid n m).Adj p b ∧ a ≠ b := by
    intro p hp
    obtain ⟨a,ha,b,hb,ea,eb,ne⟩ := two p.swap (fun hs => hp ((mem p).mpr hs))
    exact ⟨a.swap,(mem _).mpr ha,b.swap,(mem _).mpr hb,e.map_rel_iff.mpr ea,e.map_rel_iff.mpr eb,
      fun h => ne (e.injective h)⟩
  have horiz (i : Fin m) (l r : Fin n) (h : (pathGraph n).Adj l r) : label (i,l) = label (i,r) := by
    rcases pathGraph_adj.mp h with h|h
    · exact alongFinRow s label agree two i l r h
    · exact (alongFinRow s label agree two i r l h).symm
  have vert (i : Fin n) (l r : Fin m) (h : (pathGraph m).Adj l r) : label (l,i) = label (r,i) := by
    rcases pathGraph_adj.mp h with h|h
    · exact alongFinRow t (fun x => label x.swap) aT tT i l r h
    · exact (alongFinRow t (fun x => label x.swap) aT tT i r l h).symm
  have line {k : ℕ} (f : Fin k → K) (ha : ∀ a b, (pathGraph k).Adj a b → f a = f b)
      (a b : Fin k) : f a = f b := by
    have p := (reachable_iff_reflTransGen ..).mp (pathGraph_preconnected k a b)
    induction p with
    | refl => rfl
    | tail _ h ih => exact ih.trans (ha _ _ h)
  intro a b
  exact (line (fun i => label (i,a.2)) (vert a.2) a.1 b.1).trans
    (line (fun j => label (b.1,j)) (horiz b.1) a.2 b.2)

theorem acyclicOn {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s).IsAcyclic ↔
      ∀ (v : V) (p : G.Walk v v), (∀ a ∈ p.support, a ∈ s) → ¬p.IsCycle := by
  constructor
  · intro h v p hs hc
    let q := p.induce s hs
    apply h q
    apply Walk.IsCycle.of_map (f := (Embedding.induce s).toHom)
    have eqn : q.map (Embedding.induce s).toHom = p := Walk.map_induce (s := s) p hs
    exact eqn.symm ▸ hc
  · intro h v p hc
    let f := (Embedding.induce (G := G) s).toHom
    have inj : Function.Injective f := (Embedding.induce (G := G) s).injective
    apply h (f v) (p.map f) _ (hc.map inj)
    intro a ha
    rw [Walk.support_map, List.mem_map] at ha
    obtain ⟨w,_,rfl⟩ := ha
    exact w.property

theorem maxForestPair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)
    (hs : (G.induce (↑s : Set V)).IsAcyclic)
    (best : ∀ t : Finset V, (G.induce (↑t : Set V)).IsAcyclic → t.card ≤ s.card)
    (x : V) (hx : x ∉ s) :
    ∃ a b : ↥s, G.Adj x a.val ∧ G.Adj x b.val ∧ a.val ≠ b.val ∧
      (G.induce (↑s : Set V)).Reachable a b := by
  classical
  have fails : ¬(G.induce (↑(insert x s) : Set V)).IsAcyclic := fun h =>
    (Finset.card_lt_card (Finset.ssubset_insert hx)).not_ge (best _ h)
  rw [acyclicOn] at fails
  push Not at fails
  obtain ⟨v,p,hp,hc⟩ := fails
  have hxmem : x ∈ p.support := by
    by_contra hn
    apply (acyclicOn _ _).mp hs v p _ hc
    intro a ha
    have h := Finset.mem_insert.mp (hp a ha)
    exact h.resolve_left (fun e => hn (e ▸ ha))
  let q := p.rotate x hxmem
  have hq : q.IsCycle := hc.rotate hxmem
  have len := hq.three_le_length
  have hn : ¬q.dropLast.Nil := by
    rw [Walk.not_nil_iff_lt_length,Walk.length_dropLast]
    omega
  let middle := q.dropLast.tail
  have headEq : q.dropLast.snd = q.snd := Walk.getVert_dropLast (by omega)
  have hnodup := hq.isPath_dropLast.support_nodup
  rw [← q.dropLast.cons_support_tail hn, List.nodup_cons] at hnodup
  have support (a : V) (ha : a ∈ middle.support) : a ∈ s := by
    have ha' : a ∈ q.dropLast.support := by
      rw [← q.dropLast.cons_support_tail hn]
      exact List.mem_cons_of_mem _ ha
    have ha'' : a ∈ q.support := by
      rw [← q.support_dropLast_concat hq.not_nil]
      exact List.mem_append_left _ ha'
    have mem := Finset.mem_insert.mp (hp _ ((p.mem_support_rotate_iff x hxmem).mp ha''))
    apply mem.resolve_left
    intro e
    apply hnodup.1
    exact (congrArg (fun w : V => w ∈ middle.support) e).mp ha
  have e₁ := q.dropLast.adj_snd hn
  have e₂ := (q.adj_penultimate hq.not_nil).symm
  exact ⟨⟨_,support _ middle.start_mem_support⟩,⟨_,support _ middle.end_mem_support⟩,
    e₁,e₂,(fun he => hq.snd_ne_penultimate (headEq.symm.trans he)),⟨middle.induce (↑s : Set V) support⟩⟩

theorem maxForestTwo {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)
    (hs : (G.induce (↑s : Set V)).IsAcyclic)
    (best : ∀ t : Finset V, (G.induce (↑t : Set V)).IsAcyclic → t.card ≤ s.card)
    (x : V) (hx : x ∉ s) : ∃ a ∈ s, ∃ b ∈ s, G.Adj x a ∧ G.Adj x b ∧ a ≠ b := by
  obtain ⟨a,b,ea,eb,ne,_⟩ := maxForestPair G s hs best x hx
  exact ⟨a,a.property,b,b.property,ea,eb,ne⟩

theorem existsMixedHole {m n : ℕ} (s : Finset (Fin m × Fin n)) (nonempty : s.Nonempty)
    (acyclic : ((grid m n).induce (↑s : Set _)).IsAcyclic)
    (best : ∀ t : Finset (Fin m × Fin n),
      ((grid m n).induce (↑t : Set _)).IsAcyclic → t.card ≤ s.card)
    (disconnected : ¬((grid m n).induce (↑s : Set _)).Connected) :
    ∃ p ∉ s, ∃ a b : ↥s, (grid m n).Adj p a.val ∧ (grid m n).Adj p b.val ∧
      ¬((grid m n).induce (↑s : Set _)).Reachable a b := by
  classical
  let G := grid m n
  let H := G.induce (↑s : Set _)
  have two := maxForestTwo G s acyclic best
  by_contra no
  push Not at no
  have neighbor (p : Fin m × Fin n) (h : p ∉ s) : ∃ a : ↥s, G.Adj p a.val := by
    obtain ⟨a,ha,b,hb,ea,eb,ne⟩ := two p h
    exact ⟨⟨a,ha⟩,ea⟩
  let owner (p : Fin m × Fin n) : ↥s :=
    if h : p ∈ s then ⟨p,h⟩ else (neighbor p h).choose
  let label (p : Fin m × Fin n) := H.connectedComponentMk (owner p)
  have fixed (a : ↥s) : owner a.val = a := by simp [owner,a.property]
  have agree : ∀ a ∈ s, ∀ b, G.Adj a b → label a = label b := by
    intro a ha b edge
    let u : ↥s := ⟨a,ha⟩
    change H.connectedComponentMk (owner u.val) = H.connectedComponentMk (owner b)
    rw [fixed u]
    by_cases hb : b ∈ s
    · let v : ↥s := ⟨b,hb⟩
      change H.connectedComponentMk u = H.connectedComponentMk (owner v.val)
      rw [fixed v]
      exact ConnectedComponent.sound (show H.Adj u v from edge).reachable
    · apply ConnectedComponent.sound
      apply no b hb u (owner b) edge.symm
      simpa [owner,hb] using (neighbor b hb).choose_spec
  have const := colorConstant s label agree two
  obtain ⟨z,hz⟩ := nonempty
  apply disconnected
  refine (connected_iff_exists_forall_reachable H).mpr ⟨⟨z,hz⟩, fun v => ?_⟩
  apply ConnectedComponent.exact
  have equ := const (⟨z,hz⟩ : ↥s).val v.val
  change H.connectedComponentMk (owner z) = H.connectedComponentMk (owner v.val) at equ
  rw [show owner z = ⟨z,hz⟩ from fixed ⟨z,hz⟩,fixed v] at equ
  exact equ

theorem twoDirections {A K : Type*} (side : A → Prop) (color : A → K)
    (few : ∀ a b c, (side a ↔ side b) → (side b ↔ side c) → a = b ∨ a = c ∨ b = c)
    (mixed : ∃ a b, color a ≠ color b) (repeatColor : ∃ a b, a ≠ b ∧ color a = color b) :
    ∃ a b, color a ≠ color b ∧ ¬(side a ↔ side b) := by
  classical
  by_contra! uniform
  obtain ⟨a,b,ab⟩ := mixed
  have sab := uniform a b ab
  have sameside (v : A) : side a ↔ side v := by
    by_cases h : color a = color v
    · exact sab.trans (uniform b v (fun e => ab (h.trans e.symm)))
    · exact uniform a v h
  obtain ⟨u,v,uv,e⟩ := repeatColor
  have h₁ := few a b u sab (sab.symm.trans (sameside u))
  have h₂ := few a b v sab (sab.symm.trans (sameside v))
  grind

theorem existsMixedCorner {m n : ℕ} (s : Finset (Fin m × Fin n)) (nonempty : s.Nonempty)
    (acyclic : ((grid m n).induce (↑s : Set _)).IsAcyclic)
    (best : ∀ t : Finset (Fin m × Fin n),
      ((grid m n).induce (↑t : Set _)).IsAcyclic → t.card ≤ s.card)
    (disconnected : ¬((grid m n).induce (↑s : Set _)).Connected) :
    ∃ p ∉ s, ∃ a b : ↥s, (grid m n).Adj p a.val ∧ (grid m n).Adj p b.val ∧
      a.val.1 ≠ b.val.1 ∧ a.val.2 ≠ b.val.2 ∧
      ¬((grid m n).induce (↑s : Set _)).Reachable a b := by
  classical
  obtain ⟨p,hp,a,b,ea,eb,unreach⟩ := existsMixedHole s nonempty acyclic best disconnected
  obtain ⟨u,v,eu,ev,uv,reach⟩ := maxForestPair _ _ acyclic best p hp
  let N := {q : ↥s // (grid m n).Adj p q.val}
  let side (q : N) := q.val.val.1 = p.1
  let color (q : N) := ((grid m n).induce (↑s : Set _)).connectedComponentMk q.val
  have eqN {x y : N} (h₁ : x.val.val.1.val = y.val.val.1.val)
      (h₂ : x.val.val.2.val = y.val.val.2.val) : x = y :=
    Subtype.ext (Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂)))
  have few (x y z : N) (h₁ : side x ↔ side y) (h₂ : side y ↔ side z) :
      x = y ∨ x = z ∨ y = z := by
    have hx := x.property
    have hy := y.property
    have hz := z.property
    simp only [side,grid,boxProd_adj,pathGraph_adj,Fin.ext_iff] at h₁ h₂ hx hy hz
    by_contra! distinct
    have d₁ : ¬(x.val.val.1.val = y.val.val.1.val ∧ x.val.val.2.val = y.val.val.2.val) :=
      fun h => distinct.1 (eqN h.1 h.2)
    have d₂ : ¬(x.val.val.1.val = z.val.val.1.val ∧ x.val.val.2.val = z.val.val.2.val) :=
      fun h => distinct.2.1 (eqN h.1 h.2)
    have d₃ : ¬(y.val.val.1.val = z.val.val.1.val ∧ y.val.val.2.val = z.val.val.2.val) :=
      fun h => distinct.2.2 (eqN h.1 h.2)
    omega
  have mix : ∃ x y : N, color x ≠ color y :=
    ⟨⟨a,ea⟩,⟨b,eb⟩,fun e => unreach (ConnectedComponent.exact e)⟩
  have same : ∃ x y : N, x ≠ y ∧ color x = color y :=
    ⟨⟨u,eu⟩,⟨v,ev⟩,fun e => uv (congrArg (fun z : N => z.val.val) e),ConnectedComponent.sound reach⟩
  obtain ⟨x,y,diff,ds⟩ := twoDirections side color few mix same
  have hx := x.property
  have hy := y.property
  refine ⟨p,hp,x.val,y.val,hx,hy,?_,?_,fun h => diff (ConnectedComponent.sound h)⟩
  all_goals
    simp only [side,grid,boxProd_adj,pathGraph_adj,Fin.ext_iff] at hx hy ds ⊢
    omega

end GridForest

open SimpleGraph Finset
open OMA.S_oeis_a398270

namespace GridForest

open scoped Classical

theorem forestEdgeBound {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hf : G.IsAcyclic) : Nat.card G.edgeSet + 1 ≤ Nat.card V := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨T,ht,_,tree⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) hf
  have le : G.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_mono (by simpa using ht)
  have eq := tree.card_edgeFinset
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using
    (show G.edgeFinset.card + 1 ≤ Fintype.card V by omega)

theorem forestTreeOfEdgeCount {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hf : G.IsAcyclic) (eq : Nat.card G.edgeSet + 1 = Nat.card V) : G.IsTree := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨T,ht,_,tree⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) hf
  have cardG : G.edgeFinset.card + 1 = Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] using eq
  have cardT := tree.card_edgeFinset
  have edges : G.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le (by simpa using ht) (by omega)
  have ident : G = T := by simpa using edges
  exact ident ▸ tree

theorem inducedEdgeBalance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    Nat.card (G.induce (↑s : Set V)).edgeSet + ∑ v ∈ sᶜ, G.degree v =
    Nat.card G.edgeSet + Nat.card (G.induce (↑sᶜ : Set V)).edgeSet := by
  classical
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    ← G.card_filter_edgeFinset_toFinset_subset, Finset.card_filter]
  simp_rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter,
    Finset.card_filter]
  rw [Finset.sum_comm]
  have split (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (if e.toFinset ⊆ s then 1 else 0) + (∑ v ∈ sᶜ, if v ∈ e then 1 else 0) =
      (1 : ℕ) + (if e.toFinset ⊆ sᶜ then 1 else 0) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab : a ≠ b := (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)).ne
      have indicator (v : V) : (if v ∈ s(a,b) then 1 else 0) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        by_cases ha : v = a <;> by_cases hb : v = b <;> simp_all
      simp_rw [indicator]
      rw [Finset.sum_add_distrib]
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
        simp [Sym2.toFinset_mk_eq,Finset.insert_subset_iff,ha,hb]
  have eqn := Finset.sum_congr rfl split
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] using eqn

theorem pathDegree {k : ℕ} (x : Fin k) :
    (pathGraph k).degree x = (if x.val = 0 then 0 else 1) +
      (if x.val+1 = k then 0 else 1) := by
  classical
  let A : Finset (Fin k) := if x.val = 0 then ∅ else {⟨x.val-1,by have := x.isLt; omega⟩}
  let B : Finset (Fin k) := if h : x.val+1 < k then {⟨x.val+1,h⟩} else ∅
  have verts : (pathGraph k).neighborFinset x = A ∪ B := by
    ext j
    have hx := x.isLt
    have hj := j.isLt
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union, A, B]
    split <;> split <;> simp [Fin.ext_iff] <;> omega
  have disj : Disjoint A B := by
    simp only [Finset.disjoint_left,A,B]
    split <;> split <;> simp [Fin.ext_iff] <;> omega
  rw [← card_neighborFinset_eq_degree,verts,card_union_of_disjoint disj]
  have hx := x.isLt
  simp only [A,B]
  split <;> split <;> split <;> simp_all <;> omega

def boundaryCost {k l : ℕ} (x : Fin k × Fin l) : ℕ :=
  (if x.1.val=0 then 1 else 0) + (if x.1.val+1=k then 1 else 0) +
  (if x.2.val=0 then 1 else 0) + (if x.2.val+1=l then 1 else 0)

theorem gridDegree {k l : ℕ} (x : Fin k × Fin l) :
    (grid k l).degree x + boundaryCost x = 4 := by
  rw [grid,degree_boxProd,pathDegree,pathDegree]
  simp only [boundaryCost]
  split <;> split <;> split <;> split <;> rfl

theorem gridEdges (m n : ℕ) :
    Nat.card (grid (m+1) (n+1)).edgeSet = 2*m*n+m+n := by
  classical
  have ds (k : ℕ) : ∑ x, (pathGraph (k+1)).degree x = 2*k := by
    rw [sum_degrees_eq_twice_card_edges]
    have eq := (pathTree k).card_edgeFinset
    simp only [Fintype.card_fin] at eq
    omega
  have d (x : Fin (m+1) × Fin (n+1)) : (grid (m+1) (n+1)).degree x =
      (pathGraph (m+1)).degree x.1 + (pathGraph (n+1)).degree x.2 := by rw [grid,degree_boxProd]
  have eq := (grid (m+1) (n+1)).sum_degrees_eq_twice_card_edges
  simp_rw [d] at eq
  rw [Fintype.sum_prod_type] at eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,ds] at eq
  change (∑ i : Fin (m+1), ∑ _ : Fin (n+1), (pathGraph (m+1)).degree i) +
    (m+1)*(2*n) = _ at eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,ds] at eq
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  nlinarith

theorem gridEuler (m n : ℕ) (t : Finset (Fin (m+1) × Fin (n+1))) :
    3*tᶜ.card + Nat.card ((grid (m+1) (n+1)).induce (t : Set _)).edgeSet + 1 =
      m*n + t.card + (∑ v ∈ tᶜ, boundaryCost v) +
        Nat.card ((grid (m+1) (n+1)).induce (↑tᶜ : Set _)).edgeSet := by
  classical
  let G := grid (m+1) (n+1)
  have balance := inducedEdgeBalance G t
  have degs : (∑ x ∈ tᶜ, G.degree x) + (∑ x ∈ tᶜ, boundaryCost x) = tᶜ.card*4 := by
    rw [← Finset.sum_add_distrib]
    simp only [G,gridDegree,Finset.sum_const,smul_eq_mul]
  have size : t.card + tᶜ.card = m*n + m + n + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    ring
  have ed : Nat.card G.edgeSet = _ := gridEdges m n
  change 3*tᶜ.card + Nat.card (G.induce (t : Set _)).edgeSet + 1 = _
  change 3*tᶜ.card + Nat.card (G.induce (t : Set _)).edgeSet + 1 =
    m*n + t.card + (∑ v ∈ tᶜ, boundaryCost v) + Nat.card (G.induce (↑tᶜ : Set _)).edgeSet
  rw [show 2*m*n = 2*(m*n) by ring] at ed
  omega

def endpoint {k : ℕ} (x : Fin k) : Prop := x.val=0 ∨ x.val+1=k

theorem boundaryPositive {k l : ℕ} (x : Fin k × Fin l) :
    0 < boundaryCost x ↔ endpoint x.1 ∨ endpoint x.2 := by
  simp only [boundaryCost,endpoint]
  split <;> split <;> split <;> split <;> omega

theorem neighborOne (k : ℕ) (x : Fin (k+2)) : ∃ y, (pathGraph (k+2)).Adj x y := by
  by_cases h : x.val=0
  · exact ⟨⟨1,by omega⟩,pathGraph_adj.mpr (Or.inl (by simpa using h))⟩
  · exact ⟨⟨x.val-1,by have := x.isLt; omega⟩,pathGraph_adj.mpr (Or.inr (by simpa using Nat.sub_add_cancel (show 1 ≤ x.val by omega)))⟩

theorem neighborTwo {k : ℕ} (x : Fin k) (h : ¬ endpoint x) :
    ∃ y z, (pathGraph k).Adj x y ∧ (pathGraph k).Adj x z ∧ y ≠ z := by
  simp only [endpoint,not_or] at h
  have hx := x.isLt
  let y : Fin k := ⟨x.val-1,by omega⟩
  let z : Fin k := ⟨x.val+1,by omega⟩
  refine ⟨y,z,pathGraph_adj.mpr (Or.inr ?_),pathGraph_adj.mpr (Or.inl rfl),?_⟩
  · change x.val-1+1=x.val
    omega
  · exact fun e => (show x.val-1 ≠ x.val+1 by omega) (congrArg Fin.val e)

theorem missesBoundary (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2)))
    (hf : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsAcyclic) :
    ∃ x ∉ t, 0 < boundaryCost x := by
  classical
  let G := grid (m+2) (n+2)
  let B : Set (Fin (m+2) × Fin (n+2)) := {p | endpoint p.1 ∨ endpoint p.2}
  let H := G.induce B
  have two (p : B) : ∃ u v : B, H.Adj p u ∧ H.Adj p v ∧ u ≠ v := by
    rcases p with ⟨⟨i,j⟩,hp⟩
    change endpoint i ∨ endpoint j at hp
    by_cases hi : endpoint i
    · by_cases hj : endpoint j
      · obtain ⟨a,ha⟩ := neighborOne m i
        obtain ⟨b,hb⟩ := neighborOne n j
        exact ⟨⟨(a,j),Or.inr hj⟩,⟨(i,b),Or.inl hi⟩,Or.inl ⟨ha,rfl⟩,Or.inr ⟨hb,rfl⟩,
          fun e => ha.ne (congrArg (fun p : B => p.val.1) e).symm⟩
      · obtain ⟨a,b,ea,eb,ne⟩ := neighborTwo j hj
        exact ⟨⟨(i,a),Or.inl hi⟩,⟨(i,b),Or.inl hi⟩,Or.inr ⟨ea,rfl⟩,Or.inr ⟨eb,rfl⟩,
          fun e => ne (congrArg (fun p : B => p.val.2) e)⟩
    · have hj := hp.resolve_left hi
      obtain ⟨a,b,ea,eb,ne⟩ := neighborTwo i hi
      exact ⟨⟨(a,j),Or.inr hj⟩,⟨(b,j),Or.inr hj⟩,Or.inl ⟨ea,rfl⟩,Or.inl ⟨eb,rfl⟩,
        fun e => ne (congrArg (fun p : B => p.val.1) e)⟩
  have degrees (x : B) : 2 ≤ H.degree x := by
    obtain ⟨u,v,eu,ev,ne⟩ := two x
    exact Finset.one_lt_card.mpr ⟨u,(H.mem_neighborFinset x u).mpr eu,v,(H.mem_neighborFinset x v).mpr ev,ne⟩
  have bound := Finset.sum_le_sum (s := (univ : Finset B)) (fun x _ => degrees x)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,H.sum_degrees_eq_twice_card_edges] at bound
  by_contra! all
  have sub : B ⊆ (↑t : Set _) := by
    intro x hx
    by_contra absent
    exact ((boundaryPositive x).mpr hx).not_ge (all x absent)
  let e := G.induceHomOfLE sub
  have hH : H.IsAcyclic := fun _ p h => hf (p.map e.toHom) (h.map e.injective)
  let : Nonempty B := ⟨⟨(0,0),Or.inl (Or.inl rfl)⟩⟩
  have lt := forestEdgeBound H hH
  simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at lt
  omega

theorem boundarySumPositive (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2)))
    (hf : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsAcyclic) :
    1 ≤ ∑ v ∈ tᶜ, boundaryCost v := by
  obtain ⟨x,hx,pos⟩ := missesBoundary m n t hf
  exact pos.trans_le (Finset.single_le_sum (fun a _ => Nat.zero_le (boundaryCost a))
    (Finset.mem_compl.mpr hx))

theorem decyclingLowerBound (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2)))
    (hf : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsAcyclic) :
    (m+1)*(n+1)+1 ≤ 3*tᶜ.card := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | nonempty
  · simp only [Finset.compl_empty,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  · let : Nonempty ↥t := nonempty.to_subtype
    have ed := forestEdgeBound _ hf
    have size : Nat.card (↑t : Set (Fin (m+2) × Fin (n+2))) = t.card :=
      Nat.card_eq_finsetCard t
    rw [size] at ed
    have arith {e d k v a b : ℕ} (eq : 3*k+e+1=a+v+b+d) (forest : e+1 ≤ v) (pos : 1 ≤ b) :
        a+1 ≤ 3*k := by omega
    exact arith (gridEuler (m+1) (n+1) t) ed (boundarySumPositive m n t hf)

theorem sharpDisconnected (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2))) (ne : t.Nonempty)
    (hf : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsAcyclic)
    (nt : ¬((grid (m+2) (n+2)).induce (↑t : Set _)).IsTree)
    (sharp : 3*tᶜ.card ≤ (m+1)*(n+1)+2) :
    3*tᶜ.card = (m+1)*(n+1)+2 ∧ (∑ v ∈ tᶜ, boundaryCost v) = 1 ∧
      Nat.card ((grid (m+2) (n+2)).induce (↑tᶜ : Set _)).edgeSet = 0 ∧
      Nat.card ((grid (m+2) (n+2)).induce (↑t : Set _)).edgeSet + 2 = t.card := by
  let : Nonempty ↥t := ne.to_subtype
  have ed := forestEdgeBound _ hf
  have neq := fun h => nt (forestTreeOfEdgeCount _ hf h)
  have size : Nat.card (↑t : Set (Fin (m+2) × Fin (n+2))) = t.card :=
    Nat.card_eq_finsetCard t
  rw [size] at ed neq
  have arith {e d k v a b : ℕ} (eq : 3*k+e+1=a+v+b+d) (forest : e+1 ≤ v)
      (ntree : e+1 ≠ v) (pos : 1 ≤ b) (upper : 3*k ≤ a+2) :
      3*k=a+2 ∧ b=1 ∧ d=0 ∧ e+2=v := by omega
  exact arith (gridEuler (m+1) (n+1) t) ed neq (boundarySumPositive m n t hf) sharp

theorem optimalOfSharpWitness (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2))) (ne : t.Nonempty)
    (hf : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsAcyclic)
    (sharp : 3*tᶜ.card = (m+1)*(n+1)+1) :
    ((grid (m+2) (n+2)).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin (m+2) × Fin (n+2)),
        ((grid (m+2) (n+2)).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card := by
  constructor
  · by_contra nt
    have h := (sharpDisconnected m n t ne hf nt (by omega)).1
    omega
  · intro u hu
    have h := decyclingLowerBound m n u hu
    have h₁ := Finset.card_add_card_compl u
    have h₂ := Finset.card_add_card_compl t
    omega

theorem optimalOfSmallDefect (m n : ℕ) (t : Finset (Fin (m+2) × Fin (n+2)))
    (tree : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsTree)
    (budget : (∑ v ∈ tᶜ, boundaryCost v) +
      Nat.card ((grid (m+2) (n+2)).induce (↑tᶜ : Set _)).edgeSet ≤ 4) :
    ∃ s : Finset (Fin (m+2) × Fin (n+2)), ((grid (m+2) (n+2)).induce (↑s : Set _)).IsTree ∧
      ∀ u : Finset (Fin (m+2) × Fin (n+2)),
        ((grid (m+2) (n+2)).induce (↑u : Set _)).IsAcyclic → u.card ≤ s.card := by
  classical
  let G := grid (m+2) (n+2)
  let candidates := univ.filter
    fun u : Finset (Fin (m+2) × Fin (n+2)) => (G.induce (↑u : Set _)).IsAcyclic
  have mem (u) : u ∈ candidates ↔ (G.induce (↑u : Set _)).IsAcyclic := by simp [candidates]
  have ht := (mem t).mpr tree.isAcyclic
  obtain ⟨s,hs,best⟩ := candidates.exists_max_image Finset.card ⟨t,ht⟩
  by_cases equal : s.card ≤ t.card
  · exact ⟨t,tree,fun u hu => (best u ((mem u).mpr hu)).trans equal⟩
  have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  have treeEdges := (isTree_iff_connected_and_card.mp tree).2
  rw [show Nat.card (↑t : Set (Fin (m+2) × Fin (n+2))) = t.card from Nat.card_eq_finsetCard t] at treeEdges
  have eul := gridEuler (m+1) (n+1) t
  have tcard := Finset.card_add_card_compl t
  have scard := Finset.card_add_card_compl s
  have low := decyclingLowerBound m n s ((mem s).mp hs)
  have arith {k l e a u v b d N : ℕ} (eq : 3*k+e+1=a+u+b+d) (tred : e+1=u)
      (hi : b+d ≤ 4) (cc : u+k=N) (cc' : v+l=N) (bigger : ¬ v ≤ u) (lo : a+1 ≤ 3*l) :
      3*l=a+1 := by omega
  have sharp := arith eul treeEdges budget tcard scard equal low
  exact ⟨s,optimalOfSharpWitness m n s nonempty ((mem s).mp hs) sharp⟩

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

theorem uniqueBoundary {h w : ℕ} (s : Finset (Fin h × Fin w))
    (one : (∑ v ∈ sᶜ, boundaryCost v)=1) (hit : ∃ p ∉ s, 0 < boundaryCost p) :
    ∃ p, ∀ x, 0 < boundaryCost x → x ≠ p → x ∈ s := by
  classical
  obtain ⟨p,hp,pp⟩ := hit
  have hmem := Finset.mem_compl.mpr hp
  have total := Finset.add_sum_erase sᶜ boundaryCost hmem
  have zero : (∑ x ∈ sᶜ.erase p, boundaryCost x)=0 := by omega
  refine ⟨p,fun x pos ne => ?_⟩
  by_contra missing
  have := Finset.single_le_sum (fun a _ => Nat.zero_le (boundaryCost a))
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_compl.mpr missing⟩ : x ∈ sᶜ.erase p)
  omega

theorem holesIndependent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : Finset V)
    (none : Nat.card (G.induce (↑sᶜ : Set V)).edgeSet=0) :
    ∀ x ∉ s, ∀ y ∉ s, ¬G.Adj x y := by
  intro x hx y hy h
  let X : ↥sᶜ := ⟨x,Finset.mem_compl.mpr hx⟩
  let Y : ↥sᶜ := ⟨y,Finset.mem_compl.mpr hy⟩
  let H := G.induce (↑sᶜ : Set V)
  have hey : H.Adj X Y := h
  let : Nonempty H.edgeSet := ⟨⟨s(X,Y),H.mem_edgeSet.mpr hey⟩⟩
  exact (Nat.card_pos (α := H.edgeSet)).ne' none

theorem protectedSide {h : ℕ} (hh : 4 ≤ h) (p : Fin h) :
    ∃ o i : Fin h, endpoint o ∧ (pathGraph h).Adj o i ∧ o≠p ∧ i≠p := by
  by_cases hp : p.val < 2
  · refine ⟨⟨h-1,by omega⟩,⟨h-2,by omega⟩,Or.inr ?_,pathGraph_adj.mpr (Or.inr ?_),?_,?_⟩
    all_goals simp [Fin.ext_iff]; omega
  · refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,Or.inl rfl,pathGraph_adj.mpr (Or.inl rfl),?_,?_⟩
    all_goals simp [Fin.ext_iff]; omega

theorem independentSharpOddWidth {h w : ℕ} (hh : 4 ≤ h) (hw : 2 ≤ w)
    (t : Finset (Fin h × Fin w)) (hf : ((grid h w).induce (↑t : Set _)).IsAcyclic)
    (indep : ∀ x ∉ t, ∀ y ∉ t, ¬(grid h w).Adj x y)
    (p : Fin h × Fin w) (rim : ∀ x, 0 < boundaryCost x → x≠p → x∈t) : w%2=1 := by
  classical
  obtain ⟨o,i,outer,side,op,ip⟩ := protectedSide hh p.1
  have full (j : Fin w) : (o,j)∈t :=
    rim _ ((boundaryPositive _).mpr (Or.inl outer)) (fun e => op (congrArg Prod.fst e))
  have ends (j : Fin w) (hj : endpoint j) : (i,j)∈t :=
    rim _ ((boundaryPositive _).mpr (Or.inr hj)) (fun e => ip (congrArg Prod.fst e))
  let H := (grid h w).induce (↑t : Set _)
  have alternating (a b : Fin w) (e : (pathGraph w).Adj a b) : (i,b)∈t ↔ (i,a)∉t := by
    constructor
    · intro hb ha
      let A : ↥t := ⟨(o,a),full a⟩
      let B : ↥t := ⟨(o,b),full b⟩
      let C : ↥t := ⟨(i,b),hb⟩
      let D : ↥t := ⟨(i,a),ha⟩
      exact squareObstruction hf (show H.Adj A B from Or.inr ⟨e,rfl⟩)
        (show H.Adj B C from Or.inl ⟨side,rfl⟩) (show H.Adj A D from Or.inl ⟨side,rfl⟩)
        (show H.Adj D C from Or.inr ⟨e,rfl⟩)
        (fun z => side.ne (congrArg (fun x : ↥t => x.val.1) z))
        (fun z => side.ne (congrArg (fun x : ↥t => x.val.1) z))
    · intro ha
      by_contra hb
      exact indep (i,a) ha (i,b) hb (Or.inr ⟨e,rfl⟩)
  have parity (j : ℕ) (hj : j<w) : (i,(⟨j,hj⟩ : Fin w))∈t ↔ j%2=0 := by
    induction j with
    | zero => simp [ends (⟨0,hj⟩ : Fin w) (Or.inl rfl)]
    | succ j ih =>
      have hj' : j<w := by omega
      rw [alternating ⟨j,hj'⟩ ⟨j+1,hj⟩ (pathGraph_adj.mpr (Or.inl rfl)),ih hj']
      omega
  have last : w-1 < w := by omega
  have q := (parity (w-1) last).mp (ends _ (Or.inr (by dsimp; omega)))
  omega

theorem optimalEvenOfSmallDefect (m n : ℕ) (hm : 4 ≤ m+2) (even : (n+2)%2=0)
    (t : Finset (Fin (m+2) × Fin (n+2)))
    (tree : ((grid (m+2) (n+2)).induce (↑t : Set _)).IsTree)
    (budget : (∑ v ∈ tᶜ, boundaryCost v) +
      Nat.card ((grid (m+2) (n+2)).induce (↑tᶜ : Set _)).edgeSet ≤ 5) :
    ∃ s : Finset (Fin (m+2) × Fin (n+2)), ((grid (m+2) (n+2)).induce (↑s : Set _)).IsTree ∧
      ∀ u : Finset (Fin (m+2) × Fin (n+2)),
        ((grid (m+2) (n+2)).induce (↑u : Set _)).IsAcyclic → u.card ≤ s.card := by
  classical
  let G := grid (m+2) (n+2)
  let candidates := univ.filter
    fun u : Finset (Fin (m+2) × Fin (n+2)) => (G.induce (↑u : Set _)).IsAcyclic
  have mem (u) : u ∈ candidates ↔ (G.induce (↑u : Set _)).IsAcyclic := by simp [candidates]
  have ht := (mem t).mpr tree.isAcyclic
  obtain ⟨s,hs,best⟩ := candidates.exists_max_image Finset.card ⟨t,ht⟩
  by_cases equal : s.card ≤ t.card
  · exact ⟨t,tree,fun u hu => (best u ((mem u).mpr hu)).trans equal⟩
  have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨s,?_,fun u hu => best u ((mem u).mpr hu)⟩
  by_contra nt
  have treeEdges := (isTree_iff_connected_and_card.mp tree).2
  rw [show Nat.card (↑t : Set (Fin (m+2) × Fin (n+2))) = t.card from Nat.card_eq_finsetCard t] at treeEdges
  have arith {k l e a u v b d N : ℕ} (eq : 3*k+e+1=a+u+b+d) (tred : e+1=u)
      (hi : b+d ≤ 5) (cc : u+k=N) (cc' : v+l=N) (bigger : ¬ v ≤ u) :
      3*l≤a+2 := by omega
  have upper := arith (gridEuler (m+1) (n+1) t) treeEdges budget
    (Finset.card_add_card_compl t) (Finset.card_add_card_compl s) equal
  obtain ⟨_,cost,ed,_⟩ := sharpDisconnected m n s nonempty ((mem s).mp hs) nt upper
  obtain ⟨p,rim⟩ := uniqueBoundary s cost (missesBoundary m n s ((mem s).mp hs))
  have odd := independentSharpOddWidth hm (by omega) s ((mem s).mp hs)
    (holesIndependent G s ed) p rim
  omega

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def before (a b : ℕ) : ℕ := if 0 < b ∧ b < a then 1 else 0

def localRanks (a u d l r : ℕ) : Prop :=
  a = 0 ∨ (a ≠ u ∧ a ≠ d ∧ a ≠ l ∧ a ≠ r ∧
    before a u + before a d + before a l + before a r = if a=1 then 0 else 1)

def validAt (f : ℤ × ℤ → ℕ) (p : ℤ × ℤ) : Prop :=
  localRanks (f p) (f (p.1-1,p.2)) (f (p.1+1,p.2)) (f (p.1,p.2-1)) (f (p.1,p.2+1))

theorem stepCases (p q : ℤ × ℤ) :
    step p q ↔ q=(p.1-1,p.2) ∨ q=(p.1+1,p.2) ∨ q=(p.1,p.2-1) ∨ q=(p.1,p.2+1) := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  simp only [step,Prod.mk.injEq]
  omega

theorem uniqueBefore (f : ℤ × ℤ → ℕ) (p : ℤ × ℤ) (hp : 0 < f p) (valid : validAt f p)
    {x y : ℤ × ℤ} (ex : step p x) (ey : step p y) (px : 0 < f x) (py : 0 < f y)
    (hx : f x ≤ f p) (hy : f y ≤ f p) : x=y := by
  have h := valid.resolve_left (Nat.ne_of_gt hp)
  obtain ⟨a,b,c,d,h⟩ := h
  have bound : before (f p) (f (p.1-1,p.2)) + before (f p) (f (p.1+1,p.2)) +
      before (f p) (f (p.1,p.2-1)) + before (f p) (f (p.1,p.2+1)) ≤ 1 := by
    rw [h]; split <;> omega
  rcases (stepCases p x).mp ex with rfl|rfl|rfl|rfl <;>
    rcases (stepCases p y).mp ey with rfl|rfl|rfl|rfl <;> first
    | rfl
    | exfalso; simp only [before] at bound; split_ifs at bound <;> omega

theorem existsBefore (f : ℤ × ℤ → ℕ) (p : ℤ × ℤ) (hp : 1 < f p) (valid : validAt f p) :
    ∃ q, step p q ∧ 0 < f q ∧ f q < f p := by
  obtain ⟨_,_,_,_,h⟩ := valid.resolve_left (by omega)
  rw [if_neg (by omega)] at h
  by_contra! none
  have n q (hq : step p q) : before (f p) (f q)=0 := by
    simp [before]
    exact none q hq
  rw [n _ ((stepCases ..).mpr (Or.inl rfl)),
    n _ ((stepCases ..).mpr (Or.inr (Or.inl rfl))),
    n _ ((stepCases ..).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    n _ ((stepCases ..).mpr (Or.inr (Or.inr (Or.inr rfl))))] at h
  omega

structure GridRanks (h w : ℕ) where
  val : ℤ × ℤ → ℕ
  cap : ℕ
  le_cap : ∀ p, val p ≤ cap
  bounded : ∀ p, 0 < val p → inside h w p
  root : ℤ × ℤ
  one : ∀ p, val p=1 ↔ p=root
  valid : ∀ p, validAt val p

def GridRanks.kept {h w : ℕ} (r : GridRanks h w) : Finset (Fin h × Fin w) :=
  Finset.univ.filter fun p => 0 < r.val (pos p)

theorem GridRanks.keptTree {h w : ℕ} (r : GridRanks h w) :
    ((grid h w).induce (↑r.kept : Set _)).IsTree := by
  let H := (grid h w).induce (↑r.kept : Set _)
  have mem (a : Fin h × Fin w) : a ∈ r.kept ↔ 0 < r.val (pos a) := by simp [kept]
  let rank (x : ↥r.kept) := r.val (pos x.val)
  have rootv := (r.one _).mpr rfl
  have hv := r.bounded r.root (by omega)
  let root : ↥r.kept := ⟨point r.root hv,(mem _).mpr (by rw [pos_point,rootv]; decide)⟩
  have rt : pos root.val = r.root := pos_point r.root hv
  have reach (k : ℕ) (x : ↥r.kept) (hk : rank x = k) : H.Reachable root x := by
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      have px := (mem x.val).mp x.property
      change r.val (pos x.val) = k at hk
      by_cases one : k=1
      · have same : x=root := Subtype.ext (pos_inj (((r.one _).mp (hk.trans one)).trans rt.symm))
        exact same ▸ Reachable.refl _
      · obtain ⟨q,edge,posQ,small⟩ := existsBefore r.val (pos x.val) (by omega) (r.valid _)
        have qi := r.bounded q posQ
        let y : ↥r.kept := ⟨point q qi,(mem _).mpr (by simpa only [pos_point] using posQ)⟩
        have eq := pos_point q qi
        have rnk : rank y = r.val q := congrArg r.val eq
        have walk := ih _ (small.trans_eq hk) y rnk
        have he : H.Adj x y := (step_pos ..).mp (eq.symm ▸ edge)
        exact walk.trans he.symm.reachable
  refine ⟨(connected_iff_exists_forall_reachable H).mpr ⟨root,fun x => reach _ x rfl⟩,
    acyclicOfEarlier H rank ?_⟩
  intro x y z xy xz hy hz
  exact Subtype.ext (pos_inj (uniqueBefore r.val _ ((mem _).mp x.property) (r.valid _)
    ((step_pos ..).mpr xy) ((step_pos ..).mpr xz) ((mem _).mp y.property)
    ((mem _).mp z.property) hy hz))

end GridForest

namespace GridForest

theorem localSwap (a u d l r : ℕ) (ok : localRanks a u d l r) : localRanks a l r u d := by
  rcases ok with zero | ⟨u',d',l',r',p⟩
  · exact Or.inl zero
  · exact Or.inr ⟨l',r',u',d',by omega⟩

theorem localFlip (a u d l r : ℕ) (ok : localRanks a u d l r) : localRanks a d u l r := by
  rcases ok with zero | ⟨u',d',l',r',p⟩
  · exact Or.inl zero
  · exact Or.inr ⟨d',u',l',r',by omega⟩

def GridRanks.swap {h w : ℕ} (r : GridRanks h w) : GridRanks w h where
  val := fun p => r.val p.swap
  cap := r.cap
  le_cap := fun p => r.le_cap p.swap
  bounded := by
    intro p hp
    obtain ⟨a,b,c,d⟩ := r.bounded p.swap hp
    exact ⟨c,d,a,b⟩
  root := r.root.swap
  one := by
    intro p
    rw [r.one]
    exact Prod.swap_eq_iff_eq_swap
  valid := fun p => localSwap _ _ _ _ _ (r.valid p.swap)

def reflectPoint (h : ℤ) (p : ℤ × ℤ) := (h-1-p.1,p.2)

theorem twiceReflect (h : ℤ) (p : ℤ × ℤ) : reflectPoint h (reflectPoint h p)=p := by
  simp [reflectPoint]

def GridRanks.flip {h w : ℕ} (r : GridRanks h w) : GridRanks h w where
  val := fun p => r.val (reflectPoint h p)
  cap := r.cap
  le_cap := fun p => r.le_cap _
  bounded := by
    intro p hp
    obtain ⟨a,b,c,d⟩ := r.bounded _ hp
    simp only [inside,reflectPoint] at *
    omega
  root := reflectPoint h r.root
  one := by
    intro p
    rw [r.one]
    constructor
    · intro eq
      simpa only [twiceReflect] using congrArg (reflectPoint h) eq
    · rintro rfl
      exact twiceReflect ..
  valid := by
    rintro ⟨i,j⟩
    have ok := localFlip _ _ _ _ _ (r.valid (reflectPoint h (i,j)))
    unfold validAt reflectPoint at *
    simpa only [show (h:ℤ)-1-(i-1)=h-1-i+1 by ring,
      show (h:ℤ)-1-(i+1)=h-1-i-1 by ring] using ok

end GridForest

namespace GridForest

/-- Column zero encodes the retained part of an existing right edge. A rank of one
there represents the entire old tree. Columns one through three are the extension. -/
def stripLevel (h i j : ℤ) : ℕ :=
  if i<0 ∨ h ≤ i then 0 else
  if j=0 then (if i=1 then 0 else 1) else
  if j=1 then
    if i=0 ∨ i=h-1 then 2 else
    if i%2=1 then (if i=1 then 3 else 2) else 0
  else if j=2 then
    if i=0 ∨ i=h-1 then 3 else
    if i=h-2 then 4 else
    if i%2=0 then i.toNat+5 else 0
  else if j=3 then
    if i=h-2 then 0 else
    if i=h-1 then 4 else i.toNat+4
  else 0

set_option maxHeartbeats 6000000 in
theorem stripValid (h i j : ℤ) (hh : 4 ≤ h) (even : h%2=0) (hj : 1 ≤ j) :
    validAt (fun z => stripLevel h z.1 z.2) (i,j) := by
  by_cases row : 0 ≤ i ∧ i<h
  · by_cases col : j ≤ 3
    · have cut : i=0 ∨ i=1 ∨ i=2 ∨ i=h-3 ∨ i=h-2 ∨ i=h-1 ∨ (3 ≤ i ∧ i ≤ h-4) := by omega
      have dim : h=4 ∨ h=6 ∨ 8 ≤ h := by omega
      interval_cases j <;> rcases dim with dim|dim|dim <;>
        rcases cut with loc|loc|loc|loc|loc|loc|loc <;> by_cases odd : i%2=1 <;>
        first | exfalso; omega
              | simp (disch := omega) [validAt,stripLevel,localRanks,before,if_pos,if_neg] <;> omega
    · exact Or.inl (by simp (disch := omega) [stripLevel,if_neg])
  · exact Or.inl (by simp (disch := omega) [stripLevel,if_neg])

theorem stripCap (h i j : ℤ) : stripLevel h i j ≤ h.toNat+5 := by
  unfold stripLevel
  split_ifs <;> omega

def trimRank (k b : ℕ) := if b ≤ k then b else 0
def clipRank (k b : ℕ) := if b=0 then 0 else if b ≤ k then 1 else b-k

theorem localOfTrim (k a u d l r : ℕ) (small : a ≤ k)
    (ok : localRanks a (trimRank k u) (trimRank k d) (trimRank k l) (trimRank k r)) :
    localRanks a u d l r := by
  by_cases zero : a=0
  · exact Or.inl zero
  have neq (b : ℕ) : a ≠ trimRank k b ↔ a≠b := by unfold trimRank; split <;> omega
  have pred (b : ℕ) : before a (trimRank k b) = before a b := by
    unfold before trimRank
    split_ifs <;> omega
  simpa only [localRanks,neq,pred] using ok

theorem localOfClip (k a u d l r : ℕ) (big : k+1<a)
    (ok : localRanks (clipRank k a) (clipRank k u) (clipRank k d) (clipRank k l) (clipRank k r)) :
    localRanks a u d l r := by
  have neq (b : ℕ) : clipRank k a ≠ clipRank k b ↔ a≠b := by unfold clipRank; split_ifs <;> omega
  have pred (b : ℕ) : before (clipRank k a) (clipRank k b) = before a b := by
    unfold before clipRank
    split_ifs <;> omega
  have gt : 1<clipRank k a := by unfold clipRank; split_ifs <;> omega
  simpa only [localRanks,neq,pred,show clipRank k a ≠ 0 by omega,show a≠0 by omega,
    show clipRank k a ≠ 1 by omega,show a≠1 by omega] using ok

def appendValue {h w : ℕ} (r : GridRanks h w) (p : ℤ × ℤ) : ℕ :=
  if p.2 < w then r.val p else
  let a := stripLevel h p.1 (p.2-(w-1 : ℤ))
  if a=0 then 0 else r.cap+a

theorem appendTrim {h w : ℕ} (r : GridRanks h w) (p : ℤ × ℤ) :
    trimRank r.cap (appendValue r p) = r.val p := by
  unfold appendValue trimRank
  have bound := r.le_cap p
  by_cases j : p.2<w
  · simp [j,bound]
  · have zero : r.val p=0 := by
      by_contra! nz
      have hi := r.bounded p (by omega)
      exact j hi.2.2.2
    simp only [if_neg j,zero]
    split_ifs <;> omega

def rightPortal {h w : ℕ} (r : GridRanks h w) (a : ℤ) : Prop :=
  ∀ i : ℤ, 0<r.val (i,(w:ℤ)-1) ↔ 0 ≤ i ∧ i<h ∧ i≠a

theorem appendClip {h w : ℕ} (r : GridRanks h w) (portal : rightPortal r 1) (i j : ℤ)
    (near : (w:ℤ)-1 ≤ j) :
    clipRank r.cap (appendValue r (i,j)) = stripLevel h i (j-((w:ℤ)-1)) := by
  by_cases old : j<w
  · have same : j=(w:ℤ)-1 := by omega
    subst j
    have bound := r.le_cap (i,(w:ℤ)-1)
    have spec := portal i
    simp only [appendValue,if_pos old,sub_self,stripLevel,ite_true,clipRank,if_pos bound]
    split_ifs <;> omega
  · simp only [appendValue,if_neg old,clipRank]
    split_ifs <;> omega

theorem stripPositive {h i j : ℤ} (hj : 1 ≤ j) (pos : 0<stripLevel h i j) :
    1<stripLevel h i j ∧ 0 ≤ i ∧ i<h ∧ j ≤ 3 := by
  unfold stripLevel at *
  split_ifs at * <;> omega

theorem appendValid {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) (p : ℤ × ℤ) : validAt (appendValue r) p := by
  rcases p with ⟨i,j⟩
  by_cases old : j<w
  · have ctr : appendValue r (i,j) = r.val (i,j) := if_pos old
    apply localOfTrim r.cap _ _ _ _ _ (ctr ▸ r.le_cap _)
    simp only [appendTrim,ctr]
    exact r.valid (i,j)
  · let b := stripLevel h i (j-((w:ℤ)-1))
    by_cases bz : b=0
    · change stripLevel h i (j-((w:ℤ)-1))=0 at bz
      exact Or.inl (by simp [appendValue,old,bz])
    · have bp : 1<b := (stripPositive (by omega) (show 0<stripLevel h i (j-((w:ℤ)-1)) from Nat.pos_of_ne_zero bz)).1
      have eq : appendValue r (i,j) = r.cap+b := by
        change (if j<(w:ℤ) then r.val (i,j) else if b=0 then 0 else r.cap+b) = _
        simp [old,bz]
      apply localOfClip r.cap _ _ _ _ _ (by omega)
      have hd : (4:ℤ) ≤ h := by omega
      have he : (h:ℤ)%2=0 := by omega
      have valid := stripValid h i (j-((w:ℤ)-1)) hd he (by omega)
      unfold validAt at valid
      have minus : j-1-((w:ℤ)-1) = j-((w:ℤ)-1)-1 := by ring
      have plus : j+1-((w:ℤ)-1) = j-((w:ℤ)-1)+1 := by ring
      change localRanks (clipRank r.cap (appendValue r (i,j)))
        (clipRank r.cap (appendValue r (i-1,j))) (clipRank r.cap (appendValue r (i+1,j)))
        (clipRank r.cap (appendValue r (i,j-1))) (clipRank r.cap (appendValue r (i,j+1)))
      simp only [appendClip r portal _ _ (by omega : (w:ℤ)-1 ≤ j),
        appendClip r portal _ _ (by omega : (w:ℤ)-1 ≤ j-1),
        appendClip r portal _ _ (by omega : (w:ℤ)-1 ≤ j+1)]
      rw [minus,plus]
      exact valid

def GridRanks.extendRight {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) : GridRanks h (w+3) where
  val := appendValue r
  cap := r.cap+h+5
  le_cap := by
    intro p
    have e := r.le_cap p
    have b := stripCap h p.1 (p.2-((w:ℤ)-1))
    dsimp only [appendValue]
    split_ifs <;> omega
  bounded := by
    intro p pos
    by_cases old : p.2<w
    · have pre : 0<r.val p := by simpa [appendValue,old] using pos
      have hb := r.bounded p pre
      simp only [inside] at hb ⊢
      omega
    · have hstrip : 0<stripLevel h p.1 (p.2-((w:ℤ)-1)) := by
        by_contra! hn
        simp [appendValue,old,Nat.eq_zero_of_le_zero hn] at pos
      have hp := stripPositive (by omega) hstrip
      unfold inside
      omega
  root := r.root
  one := by
    intro p
    by_cases old : p.2<w
    · simpa [appendValue,old] using r.one p
    · have hr := r.bounded r.root (by have := (r.one _).mpr rfl; omega)
      have nroot : p≠r.root := fun he => old (he ▸ hr.2.2.2)
      have gl : 1 ≤ p.2-((w:ℤ)-1) := by omega
      have hh' : stripLevel h p.1 (p.2-((w:ℤ)-1)) ≠ 1 := by
        intro e
        have := (stripPositive gl (show 0<stripLevel h p.1 (p.2-((w:ℤ)-1)) by omega)).1
        omega
      constructor
      · intro t
        change (if p.2<(w:ℤ) then r.val p else if stripLevel h p.1 (p.2-((w:ℤ)-1))=0 then 0
          else r.cap+stripLevel h p.1 (p.2-((w:ℤ)-1))) = 1 at t
        rw [if_neg old] at t
        split at t <;> omega
      · exact fun he => (nroot he).elim
  valid := appendValid r hh even portal

theorem extendRightPortal {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) :
    rightPortal (r.extendRight hh even portal) ((h:ℤ)-2) := by
  intro i
  change 0<appendValue r (i,((w+3:ℕ):ℤ)-1) ↔ _
  have x : ((w+3:ℕ):ℤ)-1= (w:ℤ)+2 := by omega
  rw [x]
  by_cases row : 0 ≤ i ∧ i<h <;> by_cases pen : i=(h:ℤ)-2 <;> by_cases last : i=(h:ℤ)-1 <;>
    simp (disch := omega) [appendValue,stripLevel,show (w:ℤ)+2-(w-1)=3 by omega,if_neg,if_pos] <;> omega

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

def vacant (n : ℕ) : ℕ := if n=0 then 1 else 0

def rowCost {h w : ℕ} (r : GridRanks h w) (i : ℤ) : ℕ :=
  ∑ j : Fin w, vacant (r.val (i,j))

def colCost {h w : ℕ} (r : GridRanks h w) (j : ℤ) : ℕ :=
  ∑ i : Fin h, vacant (r.val (i,j))

def frame {h w : ℕ} (r : GridRanks h w) : ℕ :=
  rowCost r 0 + rowCost r ((h:ℤ)-1) + colCost r 0 + colCost r ((w:ℤ)-1)

theorem frameSwap {h w : ℕ} (r : GridRanks h w) : frame r.swap = frame r := by
  change colCost r 0 + colCost r ((w:ℤ)-1) + rowCost r 0 + rowCost r ((h:ℤ)-1) = _
  unfold frame
  omega

theorem colCostFlip {h w : ℕ} (r : GridRanks h w) (j : ℤ) : colCost r.flip j = colCost r j := by
  let f (i : Fin h) := vacant (r.val (i,j))
  change (∑ i : Fin h, vacant (r.val ((h:ℤ)-1-i.val,j))) = ∑ i, f i
  have eq (i : Fin h) : (h:ℤ)-1-i.val = (i.rev.val:ℤ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp_rw [eq]
  exact Equiv.sum_comp (Fin.revPerm (n := h)) f

theorem frameFlip {h w : ℕ} (r : GridRanks h w) : frame r.flip = frame r := by
  simp only [frame,colCostFlip]
  change (∑ j : Fin w, vacant (r.val ((h:ℤ)-1-0,j))) +
    (∑ j : Fin w, vacant (r.val ((h:ℤ)-1-((h:ℤ)-1),j))) + _ + _ = _
  simp only [sub_zero,sub_self]
  unfold rowCost
  omega

theorem sumSide {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (f : X × Y → ℕ) (a : X) :
    (∑ p : X × Y, if p.1=a then f p else 0) = ∑ y, f (a,y) := by
  rw [Fintype.sum_prod_type]
  classical
  calc
    _ = ∑ x : X, if x=a then ∑ y, f (x,y) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases eq : x=a <;> simp [eq]
    _ = _ := by simp

theorem sumSideRight {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X × Y → ℕ) (a : Y) :
    (∑ p : X × Y, if p.2=a then f p else 0) = ∑ x, f (x,a) := by
  rw [Fintype.sum_prod_type]
  simp

theorem frameEq {h w : ℕ} (hh : 0<h) (hw : 0<w) (r : GridRanks h w) :
    (∑ v ∈ r.keptᶜ, boundaryCost v)=frame r := by
  classical
  let fi : Fin h := ⟨0,hh⟩
  let li : Fin h := ⟨h-1,by omega⟩
  let fj : Fin w := ⟨0,hw⟩
  let lj : Fin w := ⟨w-1,by omega⟩
  let f (p : Fin h × Fin w) := vacant (r.val (pos p))
  have contrib (x : Fin h × Fin w) :
      (if x∈r.keptᶜ then boundaryCost x else 0) =
        (if x.1=fi then f x else 0) + (if x.1=li then f x else 0) +
        (if x.2=fj then f x else 0) + (if x.2=lj then f x else 0) := by
    have i0 : x.1=fi ↔ x.1.val=0 := Fin.ext_iff
    have j0 : x.2=fj ↔ x.2.val=0 := Fin.ext_iff
    have il : x.1=li ↔ x.1.val+1=h := by change x.1=⟨h-1,_⟩ ↔ _; rw [Fin.ext_iff]; dsimp; omega
    have jl : x.2=lj ↔ x.2.val+1=w := by change x.2=⟨w-1,_⟩ ↔ _; rw [Fin.ext_iff]; dsimp; omega
    simp only [GridRanks.kept,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,
      boundaryCost,f,vacant,i0,j0,il,jl]
    split_ifs <;> omega
  have sum := Finset.sum_congr (s₁ := univ) rfl (fun x _ => contrib x)
  rw [Finset.sum_ite_mem] at sum
  simp only [Finset.univ_inter,Finset.sum_add_distrib,sumSide,sumSideRight] at sum
  have ei : (↑(h-1:ℕ) : ℤ) = (h:ℤ)-1 := by omega
  have ej : (↑(w-1:ℕ) : ℤ) = (w:ℤ)-1 := by omega
  simpa only [frame,rowCost,colCost,f,pos,fi,fj,li,lj,ei,ej,Nat.cast_zero] using sum

def separated {h w : ℕ} (r : GridRanks h w) : Prop :=
  ∀ p q : ℤ × ℤ, inside h w p → inside h w q → step p q → 0<r.val p ∨ 0<r.val q

theorem noDeletedEdges {h w : ℕ} (r : GridRanks h w) (ind : separated r) :
    Nat.card ((grid h w).induce (↑r.keptᶜ : Set _)).edgeSet=0 := by
  classical
  let H := (grid h w).induce (↑r.keptᶜ : Set _)
  let : IsEmpty H.edgeSet := ⟨by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have edge : (grid h w).Adj a.val b.val := H.mem_edgeSet.mp he
      have pos := ind _ _ (pos_inside _) (pos_inside _) ((step_pos ..).mpr edge)
      have non (x : ↥r.keptᶜ) : ¬0<r.val (GridForest.pos x.val) := by
        have := Finset.mem_compl.mp x.property
        simpa [GridRanks.kept] using this
      exact pos.elim (non a) (non b)⟩
  exact Nat.card_of_isEmpty (α := H.edgeSet)

end GridForest

open Finset
namespace GridForest

theorem trimPositive (k v : ℕ) : 0<trimRank k v → 0<v := by unfold trimRank; split <;> omega
theorem clipPositive (k v : ℕ) : 0<clipRank k v → 0<v := by unfold clipRank; split_ifs <;> omega

theorem stripSeparated (h i j a b : ℤ) (hh : 4 ≤ h) (even : h%2=0)
    (hi : 0 ≤ i ∧ i<h) (ha : 0 ≤ a ∧ a<h) (hj : 0 ≤ j ∧ j ≤ 3) (hb : 0 ≤ b ∧ b ≤ 3)
    (edge : step (i,j) (a,b)) : 0<stripLevel h i j ∨ 0<stripLevel h a b := by
  simp only [step] at edge
  obtain ⟨jlo,jhi⟩ := hj
  obtain ⟨blo,bhi⟩ := hb
  interval_cases j <;> interval_cases b <;> first
    | exfalso; omega
    | simp (disch := omega) [stripLevel,if_pos,if_neg] <;> split_ifs <;> omega

theorem separatedExtend {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) (ind : separated r) : separated (r.extendRight hh even portal) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ hp hq edge
  simp only [inside] at hp hq
  change 0<appendValue r (i,j) ∨ 0<appendValue r (a,b)
  by_cases old : j<w ∧ b<w
  · have prev := ind (i,j) (a,b) ⟨hp.1,hp.2.1,hp.2.2.1,old.1⟩ ⟨hq.1,hq.2.1,hq.2.2.1,old.2⟩ edge
    simpa only [appendValue,if_pos old.1,if_pos old.2] using prev
  · have adj := edge
    simp only [step] at adj
    have jnear : (w:ℤ)-1 ≤ j := by omega
    have bnear : (w:ℤ)-1 ≤ b := by omega
    have adj' : step (i,j-((w:ℤ)-1)) (a,b-((w:ℤ)-1)) := by
      simp only [step]
      omega
    have both := stripSeparated h i (j-((w:ℤ)-1)) a (b-((w:ℤ)-1)) (by omega) (by omega)
      ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩ (by constructor <;> omega) (by constructor <;> omega) adj'
    rw [← appendClip r portal i j jnear,← appendClip r portal a b bnear] at both
    exact both.imp (clipPositive _ _) (clipPositive _ _)

theorem portalCost {h w : ℕ} (r : GridRanks h w) (a : ℤ) (ha : 0 ≤ a ∧ a<h)
    (port : rightPortal r a) : colCost r ((w:ℤ)-1)=1 := by
  let v : Fin h := ⟨a.toNat,by omega⟩
  have castv : (v.val:ℤ)=a := by dsimp [v]; omega
  have hit (i : Fin h) : vacant (r.val (i,((w:ℤ)-1))) = if i=v then 1 else 0 := by
    have p := port i
    have hi := i.isLt
    simp only [vacant,Fin.ext_iff]
    split_ifs <;> omega
  simp only [colCost,hit,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem endRowExtend {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) (i : ℤ) (endrow : i=0 ∨ i=(h:ℤ)-1) :
    rowCost (r.extendRight hh even portal) i = rowCost r i := by
  unfold rowCost
  rw [Fin.sum_univ_add]
  change (∑ j : Fin w, vacant (appendValue r (i,((j.castAdd 3).val:ℤ)))) +
    (∑ j : Fin 3, vacant (appendValue r (i,((j.natAdd w).val:ℤ)))) = _
  have old (j : Fin w) : appendValue r (i,((j.castAdd 3).val:ℤ)) = r.val (i,j) := by
    have hlt := j.isLt
    simp (disch := omega) [appendValue]
  have newcol (j : Fin 3) : vacant (appendValue r (i,((j.natAdd w).val:ℤ)))=0 := by
    fin_cases j <;> rcases endrow with endrow|endrow <;>
      simp (disch := omega) [endrow,appendValue,stripLevel,vacant,if_neg]
  simp only [old,newcol,Finset.sum_const_zero,add_zero]

theorem frameExtend {h w : ℕ} (r : GridRanks h w) (hw : 0<w) (hh : 4 ≤ h) (even : h%2=0)
    (portal : rightPortal r 1) : frame (r.extendRight hh even portal) = frame r := by
  have left : colCost (r.extendRight hh even portal) 0 = colCost r 0 := by
    unfold colCost
    apply Finset.sum_congr rfl
    intro i _
    change vacant (appendValue r (i,0)) = _
    simp (disch := omega) [appendValue,if_pos]
  rw [frame,frame,endRowExtend _ _ _ _ _ (Or.inl rfl),
    endRowExtend _ _ _ _ _ (Or.inr rfl),left,portalCost _ _ (by omega) (extendRightPortal r hh even portal),
    portalCost r 1 (by omega) portal]

end GridForest

namespace GridForest

instance insideDecision (h w : ℤ) (p : ℤ × ℤ) : Decidable (inside h w p) := by
  unfold inside; infer_instance

instance validDecision (f : ℤ × ℤ → ℕ) (p : ℤ × ℤ) : Decidable (validAt f p) := by
  unfold validAt localRanks
  infer_instance

instance stepDecision (p q : ℤ × ℤ) : Decidable (step p q) := by
  unfold step; infer_instance

def padded {h w : ℕ} (a : Fin h × Fin w → ℕ) (p : ℤ × ℤ) : ℕ :=
  if hp : inside h w p then a (point p hp) else 0

theorem paddedPos {h w : ℕ} (a : Fin h × Fin w → ℕ) (p : Fin h × Fin w) : padded a (pos p)=a p := by
  simp [padded,pos_inside,point_pos]

def matrixRanks {h w : ℕ} (a : Fin h × Fin w → ℕ) (root : Fin h × Fin w)
    (rootOk : ∀ p, a p=1 ↔ p=root) (capOk : ∀ p, a p ≤ h*w)
    (localOk : ∀ p : Fin h × Fin w, validAt (padded a) (pos p)) : GridRanks h w where
  val := padded a
  cap := h*w
  le_cap := by
    intro p
    unfold padded
    split <;> first | exact capOk _ | omega
  bounded := by
    intro p hp
    unfold padded at hp
    split at hp <;> first | assumption | omega
  root := pos root
  one := by
    intro p
    by_cases hp : inside h w p
    · have eq := pos_point p hp
      rw [padded,dif_pos hp,rootOk]
      exact ⟨fun e => eq.symm.trans (congrArg pos e),fun e => pos_inj (eq.trans e)⟩
    · have ne : p≠pos root := fun e => hp (e ▸ pos_inside root)
      simp [padded,hp,ne]
  valid := by
    intro p
    by_cases hp : inside h w p
    · simpa only [pos_point] using localOk (point p hp)
    · exact Or.inl (by simp [padded,hp])

theorem separatedOfFinite {h w : ℕ} (r : GridRanks h w)
    (c : ∀ a b : Fin h × Fin w, step (pos a) (pos b) → 0<r.val (pos a) ∨ 0<r.val (pos b)) :
    separated r := by
  intro p q hp hq e
  have ep := pos_point p hp
  have eq := pos_point q hq
  exact ep ▸ eq ▸ c (point p hp) (point q hq) (by simpa only [ep,eq] using e)

theorem rightPortalOfFinite {h w : ℕ} (r : GridRanks h w) (a : ℤ)
    (c : ∀ i : Fin h, 0<r.val (i,(w:ℤ)-1) ↔ (i.val:ℤ)≠a) : rightPortal r a := by
  intro j
  by_cases b : 0 ≤ j ∧ j<h
  · let i : Fin h := ⟨j.toNat,by omega⟩
    have eq : (i.val:ℤ)=j := by dsimp [i]; omega
    have hi := c i
    rw [eq] at hi
    exact ⟨fun x => ⟨b.1,b.2,hi.mp x⟩,fun x => hi.mpr x.2.2⟩
  · refine ⟨fun x => ?_,fun x => (b ⟨x.1,x.2.1⟩).elim⟩
    have hb := r.bounded _ x
    exact (b ⟨hb.1,hb.2.1⟩).elim

def boardScores (h w : ℕ) (values : List ℕ) (p : Fin h × Fin w) : ℕ :=
  values.getD (p.1.val*w+p.2.val) 0

structure CornerTree (h w limit : ℕ) where
  ranks : GridRanks h w
  sep : separated ranks
  cost : frame ranks ≤ limit
  right : rightPortal ranks 1
  bottom : rightPortal ranks.swap 1 ∨ rightPortal ranks.swap ((w:ℤ)-2)

end GridForest

namespace GridForest

theorem separatedSwap {h w : ℕ} (r : GridRanks h w) (ind : separated r) : separated r.swap := by
  intro p q hp hq edge
  have s p (hh : inside w h p) : inside h w p.swap := ⟨hh.2.2.1,hh.2.2.2,hh.1,hh.2.1⟩
  exact ind p.swap q.swap (s _ hp) (s _ hq) edge.symm

theorem separatedFlip {h w : ℕ} (r : GridRanks h w) (ind : separated r) : separated r.flip := by
  intro p q hp hq edge
  have rin x (hx : inside h w x) : inside h w (reflectPoint h x) := by
    simp only [inside,reflectPoint] at hx ⊢
    omega
  have dist : step (reflectPoint h p) (reflectPoint h q) := by
    simp only [step,reflectPoint] at edge ⊢
    omega
  exact ind _ _ (rin _ hp) (rin _ hq) dist

theorem flipPortal {h w : ℕ} (r : GridRanks h w) (a : ℤ) (port : rightPortal r a) :
    rightPortal r.flip ((h:ℤ)-1-a) := by
  intro i
  change 0<r.val ((h:ℤ)-1-i,_) ↔ _
  rw [port]
  omega

def extendsEndRows {h w : ℕ} (r : GridRanks h w) (q : GridRanks h (w+3)) : Prop :=
  ∀ i j : ℤ, (i=0 ∨ i=(h:ℤ)-1) →
    (0<q.val (i,j) ↔ 0<r.val (i,j) ∨ ((w:ℤ) ≤ j ∧ j<(w:ℤ)+3))

theorem endRowsPositive {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (even : h%2=0)
    (port : rightPortal r 1) : extendsEndRows r (r.extendRight hh even port) := by
  intro i j row
  change 0<appendValue r (i,j) ↔ _
  by_cases old : j<w
  · simp [appendValue,old,show ¬(w:ℤ) ≤ j by omega]
  · have zero : r.val (i,j)=0 := by
      by_contra! nz
      exact old (r.bounded (i,j) (by omega)).2.2.2
    have cases : j=(w:ℤ) ∨ j=(w:ℤ)+1 ∨ j=(w:ℤ)+2 ∨ (w:ℤ)+3 ≤ j := by omega
    rcases cases with c|c|c|c <;> rcases row with row|row <;>
      simp (disch := omega) [appendValue,stripLevel,zero,if_pos,if_neg] <;> omega

theorem bottomStable {h w : ℕ} (r : GridRanks h w) (q : GridRanks h (w+3)) (ext : extendsEndRows r q)
    (a : ℤ) (ha : a<w) (p : rightPortal r.swap a) : rightPortal q.swap a := by
  intro j
  change 0<q.val ((h:ℤ)-1,j) ↔ _
  rw [ext _ _ (Or.inr rfl)]
  have eq := p j
  change 0<r.val ((h:ℤ)-1,j) ↔ _ at eq
  rw [eq]
  push_cast
  omega

theorem growRight {h w : ℕ} (r : GridRanks h w) (hh : 4 ≤ h) (hw : 0<w) (even : h%2=0)
    (ind : separated r) (port : rightPortal r 1 ∨ rightPortal r ((h:ℤ)-2)) :
    ∃ q : GridRanks h (w+3), separated q ∧ frame q=frame r ∧ extendsEndRows r q ∧
      (rightPortal q 1 ∨ rightPortal q ((h:ℤ)-2)) := by
  rcases port with p|p
  · exact ⟨_,separatedExtend r hh even p ind,frameExtend r hw hh even p,
      endRowsPositive r hh even p,Or.inr (extendRightPortal r hh even p)⟩
  · have rev : rightPortal r.flip 1 := by
      simpa only [show (h:ℤ)-1-(h-2)=1 by ring] using flipPortal r _ p
    let v := r.flip.extendRight hh even rev
    have ve := endRowsPositive r.flip hh even rev
    refine ⟨v.flip,separatedFlip v (separatedExtend r.flip hh even rev (separatedFlip r ind)),?_,?_,?_⟩
    · exact (frameFlip v).trans ((frameExtend r.flip hw hh even rev).trans (frameFlip r))
    · intro i j row
      have er : (h:ℤ)-1-i=0 ∨ (h:ℤ)-1-i=(h:ℤ)-1 := by omega
      have e := ve _ j er
      change 0<v.val ((h:ℤ)-1-i,j) ↔ 0<r.val ((h:ℤ)-1-(h-1-i),j) ∨ _ at e
      change 0<v.val ((h:ℤ)-1-i,j) ↔ _
      simpa only [show (h:ℤ)-1-(h-1-i)=i by ring] using e
    · left
      simpa only [show (h:ℤ)-1-(h-2)=1 by ring] using
        flipPortal v _ (extendRightPortal r.flip hh even rev)

theorem growDown {h w B : ℕ} (tree : Nonempty (CornerTree h w B)) (hh : 2 ≤ h) (hw : 4 ≤ w)
    (even : w%2=0) : Nonempty (CornerTree (h+3) w B) := by
  obtain ⟨⟨r,ind,cap,right,bottom⟩⟩ := tree
  obtain ⟨q,iq,cq,ex,port⟩ := growRight r.swap hw (by omega) even (separatedSwap r ind) bottom
  exact ⟨⟨q.swap,separatedSwap _ iq,(frameSwap q).trans_le (cq.trans_le ((frameSwap r).trans_le cap)),
    bottomStable _ _ ex 1 (by omega) right,port⟩⟩

def EdgeTree (h w B : ℕ) : Prop :=
  ∃ r : GridRanks h w, separated r ∧ frame r ≤ B ∧
    (rightPortal r 1 ∨ rightPortal r ((h:ℤ)-2))

theorem growAcross {h w B : ℕ} (tree : EdgeTree h w B) (hh : 4 ≤ h) (hw : 0<w) (even : h%2=0) :
    EdgeTree h (w+3) B := by
  obtain ⟨r,ind,cap,side⟩ := tree
  obtain ⟨q,iq,cq,_,port⟩ := growRight r hh hw even ind side
  exact ⟨q,iq,cq.trans_le cap,port⟩

end GridForest

namespace GridForest


set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed4x4 : CornerTree 4 4 3 := by
  let a := boardScores 4 4 [1,2,3,4,2,0,4,0,0,6,5,6,8,7,0,7]
  let root : Fin 4 × Fin 4 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inr (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed4x6 : CornerTree 4 6 3 := by
  let a := boardScores 4 6 [1,2,3,0,7,8,2,0,4,5,6,0,3,4,0,6,0,10,4,0,8,7,8,9]
  let root : Fin 4 × Fin 6 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed4x8 : CornerTree 4 8 3 := by
  let a := boardScores 4 8 [1,2,3,4,5,0,9,10,2,0,4,0,6,7,8,0,3,4,0,12,0,8,0,12,4,0,12,11,10,9,10,11]
  let root : Fin 4 × Fin 8 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed6x4 : CornerTree 6 4 3 := by
  let a := boardScores 6 4 [1,2,3,4,2,0,4,0,3,4,0,8,0,5,6,7,7,6,0,8,8,0,10,9]
  let root : Fin 6 × Fin 4 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed6x6 : CornerTree 6 6 5 := by
  let a := boardScores 6 6 [0,1,0,9,8,9,3,2,3,0,7,0,4,0,4,5,6,7,5,6,0,6,0,8,6,0,10,0,10,9,7,8,9,10,0,10]
  let root : Fin 6 × Fin 6 := (0,1)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inr (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed6x8 : CornerTree 6 8 4 := by
  let a := boardScores 6 8 [1,2,3,4,5,0,13,14,0,3,0,5,0,11,12,0,5,4,5,0,9,10,0,16,6,0,6,7,8,0,16,15,7,8,0,8,0,12,0,14,8,0,10,9,10,11,12,13]
  let root : Fin 6 × Fin 8 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed8x4 : CornerTree 8 4 3 := by
  let a := boardScores 8 4 [1,2,3,4,2,0,4,0,3,4,0,12,4,0,12,11,5,6,0,10,0,7,8,9,9,8,0,10,10,0,12,11]
  let root : Fin 8 × Fin 4 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed8x6 : CornerTree 8 6 4 := by
  let a := boardScores 8 6 [1,0,5,6,7,8,2,3,4,0,8,0,3,0,5,6,0,10,0,11,0,7,8,9,11,10,9,8,0,10,12,0,10,0,12,11,13,14,0,16,0,12,14,0,16,15,14,13]
  let root : Fin 8 × Fin 6 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
def seed8x8 : CornerTree 8 8 5 := by
  let a := boardScores 8 8 [1,0,5,6,7,0,11,12,2,3,4,0,8,9,10,0,3,0,5,6,0,10,0,14,0,7,6,0,12,11,12,13,9,8,0,24,0,12,0,14,10,0,24,23,24,0,16,15,11,12,0,22,0,20,0,16,12,0,22,21,20,19,18,17]
  let root : Fin 8 × Fin 8 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,rightPortalOfFinite r 1 ?_,Or.inl (rightPortalOfFinite r.swap _ ?_)⟩
  all_goals decide +revert

end GridForest

open OMA.S_oeis_a398270 SimpleGraph
namespace GridForest

def defectLimit (h w : ℕ) : ℕ :=
  let s := (((h-1)%3)*((w-1)%3))%3
  if s=0 then 3 else if s=1 then 5 else 4

theorem limitMod {h w a b : ℕ} (hh : 0<h) (hw : 0<w) :
    defectLimit (h+3*a) (w+3*b)=defectLimit h w := by
  unfold defectLimit
  rw [show (h+3*a-1)%3=(h-1)%3 by omega,show (w+3*b-1)%3=(w-1)%3 by omega]

theorem baseOfSide (h : ℕ) (hh : 4 ≤ h) (neq : h≠5) :
    ∃ s k, (s=4 ∨ s=6 ∨ s=8) ∧ h=s+3*k := by
  by_cases m : h%3=1
  · exact ⟨4,(h-4)/3,Or.inl rfl,by omega⟩
  by_cases n : h%3=0
  · exact ⟨6,(h-6)/3,Or.inr (Or.inl rfl),by omega⟩
  · exact ⟨8,(h-8)/3,Or.inr (Or.inr rfl),by omega⟩

theorem baseTree {h w : ℕ} (a : h=4 ∨ h=6 ∨ h=8) (b : w=4 ∨ w=6 ∨ w=8) :
    Nonempty (CornerTree h w (defectLimit h w)) := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl
  exacts [⟨seed4x4⟩,⟨seed4x6⟩,⟨seed4x8⟩,⟨seed6x4⟩,⟨seed6x6⟩,⟨seed6x8⟩,
    ⟨seed8x4⟩,⟨seed8x6⟩,⟨seed8x8⟩]

theorem evenFamilyWitness (h w : ℕ) (hh : 4 ≤ h) (hw : 4 ≤ w) (nw : w≠5) (even : h%2=0) :
    EdgeTree h w (defectLimit h w) := by
  obtain ⟨s,a,hs,rfl⟩ := baseOfSide h hh (by omega)
  obtain ⟨t,b,ht,rfl⟩ := baseOfSide w hw nw
  have slo : 4 ≤ s := by omega
  have tlo : 4 ≤ t := by omega
  have vertical (k : ℕ) : Nonempty (CornerTree (s+3*k) t (defectLimit s t)) := by
    induction k with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using baseTree hs ht
    | succ k ih =>
      simpa only [Nat.mul_succ,← Nat.add_assoc] using growDown ih (by omega) tlo (by omega)
  have horizontal (k : ℕ) : EdgeTree (s+3*a) (t+3*k) (defectLimit s t) := by
    induction k with
    | zero =>
      obtain ⟨r⟩ := vertical a
      exact ⟨r.ranks,r.sep,r.cost,Or.inl r.right⟩
    | succ k ih =>
      simpa only [Nat.mul_succ,← Nat.add_assoc] using growAcross ih hh (by omega) even
  rw [limitMod (by omega) (by omega)]
  exact horizontal b

theorem officialEvenFamily (h w : ℕ) (hh : 4 ≤ h) (hw : 4 ≤ w) (nw : w≠5) (even : h%2=0) :
    ∃ t : Finset (Fin h × Fin w), ((grid h w).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin h × Fin w), ((grid h w).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card := by
  obtain ⟨h,rfl⟩ : ∃ k, h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  obtain ⟨r,ind,cost,_⟩ := evenFamilyWitness _ _ hh hw nw even
  let q := r.swap
  apply optimalMap (boxProdComm (pathGraph (w+2)) (pathGraph (h+2)))
  apply optimalEvenOfSmallDefect w h hw even q.kept q.keptTree
  rw [frameEq (by omega) (by omega),noDeletedEdges q (separatedSwap r ind),Nat.add_zero,frameSwap]
  apply cost.trans
  dsimp only [defectLimit]
  split_ifs <;> decide

end GridForest

namespace GridForest

def coreRank (a : ℕ) := 2*a-1
def midRank (a b : ℕ) := 2*(if a=0 then b else if b=0 then a else min a b)

theorem midComm (a b : ℕ) : midRank a b=midRank b a := by
  unfold midRank; split_ifs <;> omega

theorem coreMidNe {a : ℕ} (ha : 0<a) (b : ℕ) : coreRank a ≠ midRank a b := by
  unfold coreRank midRank
  omega

theorem midEarlier (a b : ℕ) : before (coreRank a) (midRank a b) = before a b := by
  unfold before coreRank midRank
  split_ifs <;> omega

theorem midLocal (a b : ℕ) (ne : 0<a → 0<b → a≠b) :
    localRanks (midRank a b) 0 0 (coreRank a) (coreRank b) := by
  by_cases az : a=0 <;> by_cases bz : b=0 <;> by_cases lt : a<b <;>
    simp (disch := omega) [localRanks,before,midRank,coreRank,if_neg,if_pos] <;> omega

def inLink {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) :=
  if inside h w p ∧ inside h w q then midRank (r.val p) (r.val q) else 0

theorem inLinkComm {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) : inLink r p q=inLink r q p := by
  simp only [inLink,show (inside h w p ∧ inside h w q) ↔ (inside h w q ∧ inside h w p) from and_comm,
    midComm (r.val p) (r.val q)]

theorem inLinkEarlier {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) :
    before (coreRank (r.val p)) (inLink r p q) = before (r.val p) (r.val q) := by
  unfold inLink
  split
  · exact midEarlier ..
  · rename_i absent
    have either : r.val p=0 ∨ r.val q=0 := by
      by_contra! nz
      exact absent ⟨r.bounded _ (by omega),r.bounded _ (by omega)⟩
    rcases either with az|bz <;> simp_all [before]

theorem coreLinkNe {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) (pos : 0<r.val p) :
    coreRank (r.val p) ≠ inLink r p q := by
  unfold inLink
  split
  · exact coreMidNe pos _
  · unfold coreRank; omega

def doubleValue {h w : ℕ} (r : GridRanks (h+1) (w+1)) (p : ℤ × ℤ) : ℕ :=
  let i := p.1/2
  let j := p.2/2
  if p.1%2=0 then
    if p.2%2=0 then coreRank (r.val (i,j)) else inLink r (i,j) (i,j+1)
  else
    if p.2%2=0 then inLink r (i,j) (i+1,j) else 0

theorem double00 {h w : ℕ} (r : GridRanks (h+1) (w+1)) (i j : ℤ) :
    doubleValue r (2*i,2*j)=coreRank (r.val (i,j)) := by simp [doubleValue]
theorem double01 {h w : ℕ} (r : GridRanks (h+1) (w+1)) (i j : ℤ) :
    doubleValue r (2*i,2*j+1)=inLink r (i,j) (i,j+1) := by
  simp (disch := omega) [doubleValue,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
theorem double10 {h w : ℕ} (r : GridRanks (h+1) (w+1)) (i j : ℤ) :
    doubleValue r (2*i+1,2*j)=inLink r (i,j) (i+1,j) := by
  simp (disch := omega) [doubleValue,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
theorem double11 {h w : ℕ} (r : GridRanks (h+1) (w+1)) (i j : ℤ) :
    doubleValue r (2*i+1,2*j+1)=0 := by
  simp [doubleValue,show (2*i+1)%2=1 by omega,show (2*j+1)%2=1 by omega]

theorem posRanksDifferent {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) (e : step p q)
    (hp : 0<r.val p) : r.val p≠r.val q := by
  obtain ⟨a,b,c,d,_⟩ := (r.valid p).resolve_left (Nat.ne_of_gt hp)
  rcases (stepCases p q).mp e with rfl|rfl|rfl|rfl <;> assumption

theorem linkLocal {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) (edge : step p q) :
    localRanks (inLink r p q) 0 0 (coreRank (r.val p)) (coreRank (r.val q)) := by
  unfold inLink
  split
  · exact midLocal _ _ (fun hp _ => posRanksDifferent r p q edge hp)
  · exact Or.inl rfl

theorem doubleCoreValid {h w : ℕ} (r : GridRanks (h+1) (w+1)) (i j : ℤ) :
    validAt (doubleValue r) (2*i,2*j) := by
  let p := (i,j)
  have old := r.valid (i,j)
  rcases old with z | ⟨_,_,_,_,old⟩
  · exact Or.inl (by rw [double00,z]; rfl)
  · by_cases z : r.val (i,j)=0
    · exact Or.inl (by rw [double00,z]; rfl)
    have pos : 0<r.val (i,j) := Nat.pos_of_ne_zero z
    simp only [validAt, show 2*i-1=2*(i-1)+1 by ring,show 2*j-1=2*(j-1)+1 by ring,
      double00,double01,double10,sub_add_cancel]
    rw [inLinkComm r (i-1,j) (i,j),inLinkComm r (i,j-1) (i,j)]
    refine Or.inr ⟨coreLinkNe r _ _ pos,coreLinkNe r _ _ pos,coreLinkNe r _ _ pos,
      coreLinkNe r _ _ pos,?_⟩
    simp only [inLinkEarlier]
    have one : coreRank (r.val (i,j))=1 ↔ r.val (i,j)=1 := by unfold coreRank; omega
    simpa only [one] using old

theorem parityPair (i : ℤ) : ∃ a, i=2*a ∨ i=2*a+1 := ⟨i/2,by omega⟩

theorem doubleValid {h w : ℕ} (r : GridRanks (h+1) (w+1)) (p : ℤ × ℤ) : validAt (doubleValue r) p := by
  rcases p with ⟨a,b⟩
  obtain ⟨i,rfl|rfl⟩ := parityPair a <;> obtain ⟨j,rfl|rfl⟩ := parityPair b
  · exact doubleCoreValid r i j
  · simp only [validAt,show 2*i-1=2*(i-1)+1 by ring,show 2*j+1+1=2*(j+1) by ring,
      add_sub_cancel_right,double00,double01,double11]
    exact linkLocal r (i,j) (i,j+1) (Or.inl ⟨rfl,Or.inl rfl⟩)
  · simp only [validAt,show 2*j-1=2*(j-1)+1 by ring,show 2*i+1+1=2*(i+1) by ring,
      add_sub_cancel_right,double00,double10,double11]
    exact localSwap _ _ _ _ _ (linkLocal r (i,j) (i+1,j) (Or.inr ⟨rfl,Or.inl rfl⟩))
  · exact Or.inl (double11 r i j)

theorem linkBounded {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) (nz : 0 < inLink r p q) :
    inside h w p ∧ inside h w q := by
  unfold inLink at nz
  split at nz <;> first | assumption | omega

theorem linkCap {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) : inLink r p q ≤ 2*r.cap := by
  have := r.le_cap p
  have := r.le_cap q
  unfold inLink midRank
  split_ifs <;> omega

theorem linkNotOne {h w : ℕ} (r : GridRanks h w) (p q : ℤ × ℤ) : inLink r p q≠1 := by
  unfold inLink midRank
  split_ifs <;> omega

def GridRanks.double {h w : ℕ} (r : GridRanks (h+1) (w+1)) : GridRanks (2*h+1) (2*w+1) where
  val := doubleValue r
  cap := 2*r.cap
  le_cap := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl|rfl⟩ := parityPair a <;> obtain ⟨j,rfl|rfl⟩ := parityPair b
    · rw [double00]; have := r.le_cap (i,j); unfold coreRank; omega
    · exact (double01 r i j).trans_le (linkCap ..)
    · exact (double10 r i j).trans_le (linkCap ..)
    · rw [double11]; omega
  bounded := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl|rfl⟩ := parityPair a <;> obtain ⟨j,rfl|rfl⟩ := parityPair b
    · rw [double00]; intro nz
      have hb := r.bounded (i,j) (by unfold coreRank at nz; omega)
      simp only [inside] at hb ⊢
      omega
    · rw [double01]; intro nz
      have s := linkBounded _ _ _ nz
      simp only [inside] at s ⊢
      omega
    · rw [double10]; intro nz
      have s := linkBounded _ _ _ nz
      simp only [inside] at s ⊢
      omega
    · rw [double11]; omega
  root := (2*r.root.1,2*r.root.2)
  one := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl|rfl⟩ := parityPair a <;> obtain ⟨j,rfl|rfl⟩ := parityPair b
    · rw [double00]
      have one := r.one (i,j)
      simp only [Prod.ext_iff] at one ⊢
      unfold coreRank
      omega
    · rw [double01]
      constructor
      · exact fun h => (linkNotOne _ _ _ h).elim
      · intro eq
        have eq' : 2*j+1=2*r.root.2 := congrArg Prod.snd eq
        omega
    · rw [double10]
      constructor
      · exact fun h => (linkNotOne _ _ _ h).elim
      · intro eq
        have eq' : 2*i+1=2*r.root.1 := congrArg Prod.fst eq
        omega
    · rw [double11]
      simp only [Prod.mk.injEq]
      omega
  valid := doubleValid r

theorem linkPos {h w : ℕ} (r : GridRanks h w) (sep : separated r) (p q : ℤ × ℤ)
    (hp : inside h w p) (hq : inside h w q) (edge : step p q) : 0 < inLink r p q := by
  have somePos := sep p q hp hq edge
  rw [inLink,if_pos ⟨hp,hq⟩]
  unfold midRank
  split_ifs <;> omega

theorem oddSiteRetained {h w : ℕ} (r : GridRanks (h+1) (w+1)) (sep : separated r) (p : ℤ × ℤ)
    (hp : inside (2*h+1:ℕ) (2*w+1:ℕ) p) (odd : (p.1+p.2)%2=1) : 0<r.double.val p := by
  rcases p with ⟨a,b⟩
  simp only [inside] at hp
  obtain ⟨i,rfl|rfl⟩ := parityPair a <;> obtain ⟨j,rfl|rfl⟩ := parityPair b
  · dsimp at odd; omega
  · dsimp only [GridRanks.double]
    rw [double01]
    apply linkPos r sep (i,j) (i,j+1) _ _ (Or.inl ⟨rfl,Or.inl rfl⟩)
    all_goals simp only [inside]; omega
  · dsimp only [GridRanks.double]
    rw [double10]
    apply linkPos r sep (i,j) (i+1,j) _ _ (Or.inr ⟨rfl,Or.inl rfl⟩)
    all_goals simp only [inside]; omega
  · dsimp at odd; omega

theorem doubleSeparated {h w : ℕ} (r : GridRanks (h+1) (w+1)) (sep : separated r) : separated r.double := by
  intro p q hp hq edge
  have parity : (p.1+p.2)%2=1 ∨ (q.1+q.2)%2=1 := by unfold step at edge; omega
  exact parity.imp (oddSiteRetained r sep _ hp) (oddSiteRetained r sep _ hq)

theorem alternatingSum (w : ℕ) (a b : ℕ → ℕ)
    (he : ∀ j ≤ w, a (2*j)=b j) (ho : ∀ j<w, a (2*j+1)=0) :
    (∑ j : Fin (2*w+1), a j) = ∑ j : Fin (w+1), b j := by
  induction w with
  | zero => simpa using he 0 (by omega)
  | succ w ih =>
    have prev := ih (fun j hj => he j (by omega)) (fun j hj => ho j (by omega))
    rw [Nat.mul_succ,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Fin.sum_univ_castSucc (n := 2*w+1),Fin.sum_univ_castSucc (n := w+1)]
    simp only [Fin.val_castSucc,Fin.val_last,prev,ho w (by omega),Nat.add_zero]
    rw [← Nat.mul_succ,he (w+1) (by omega)]

theorem vacantCore (a : ℕ) : vacant (coreRank a)=vacant a := by
  have z : coreRank a=0 ↔ a=0 := by unfold coreRank; omega
  simp only [vacant,z]

theorem doubleRowCost {h w : ℕ} (r : GridRanks (h+1) (w+1)) (sep : separated r)
    (i : ℕ) (bound : i ≤ h) : rowCost r.double (2*(i:ℤ))=rowCost r i := by
  apply alternatingSum w (fun j => vacant (r.double.val (2*(i:ℤ),j))) (fun j => vacant (r.val (i,j)))
  · intro j hj
    change vacant (doubleValue r (2*(i:ℤ),((2*j:ℕ):ℤ)))=_
    rw [Nat.cast_mul, Nat.cast_ofNat, double00]
    exact vacantCore _
  · intro j hj
    have pos := oddSiteRetained r sep (2*(i:ℤ),((2*j+1:ℕ):ℤ))
      (by simp only [inside]; omega) (by dsimp; omega)
    exact if_neg (Nat.ne_of_gt pos)

theorem doubleColCost {h w : ℕ} (r : GridRanks (h+1) (w+1)) (sep : separated r)
    (j : ℕ) (bound : j ≤ w) : colCost r.double (2*(j:ℤ))=colCost r j := by
  apply alternatingSum h (fun i => vacant (r.double.val (i,2*(j:ℤ)))) (fun i => vacant (r.val (i,j)))
  · intro i hi
    change vacant (doubleValue r (((2*i:ℕ):ℤ),2*(j:ℤ)))=_
    rw [Nat.cast_mul,Nat.cast_ofNat,double00]
    exact vacantCore _
  · intro i hi
    have pos := oddSiteRetained r sep (((2*i+1:ℕ):ℤ),2*(j:ℤ))
      (by simp only [inside]; omega) (by dsimp; omega)
    exact if_neg (Nat.ne_of_gt pos)

theorem frameDouble {h w : ℕ} (r : GridRanks (h+1) (w+1)) (sep : separated r) :
    frame r.double=frame r := by
  unfold frame
  have z : (0:ℤ)=2*(0:ℕ) := by norm_num
  rw [show ((2*h+1:ℕ):ℤ)-1=2*(h:ℤ) by omega,show ((2*w+1:ℕ):ℤ)-1=2*(w:ℤ) by omega,
    show ((h+1:ℕ):ℤ)-1=(h:ℤ) by omega,show ((w+1:ℕ):ℤ)-1=(w:ℤ) by omega]
  have top := doubleRowCost r sep 0 (by omega)
  have left := doubleColCost r sep 0 (by omega)
  simp only [Nat.cast_zero,mul_zero] at top left
  rw [top,left,doubleRowCost r sep h (by omega),doubleColCost r sep w (by omega)]

end GridForest

open SimpleGraph Finset OMA.S_oeis_a398270
namespace GridForest

/-- A primal edge across which the adjacent unit faces have different colors. -/
def faceCross (f : ℤ × ℤ → Bool) (p q : ℤ × ℤ) : Prop :=
  (q=(p.1-1,p.2) ∧ f (p.1-1,p.2-1)≠f (p.1-1,p.2)) ∨
  (q=(p.1+1,p.2) ∧ f (p.1,p.2-1)≠f (p.1,p.2)) ∨
  (q=(p.1,p.2-1) ∧ f (p.1-1,p.2-1)≠f (p.1,p.2-1)) ∨
  (q=(p.1,p.2+1) ∧ f (p.1-1,p.2)≠f (p.1,p.2))

theorem crossSymm {f : ℤ × ℤ → Bool} {p q : ℤ × ℤ} (cross : faceCross f p q) : faceCross f q p := by
  rcases p with ⟨i,j⟩
  rcases cross with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Or.inr (Or.inl ⟨by simp,h⟩)
  · exact Or.inl ⟨by simp,by simpa using h⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by simp,h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by simp,by simpa using h⟩))

theorem crossStep {f : ℤ × ℤ → Bool} {p q : ℤ × ℤ} (cross : faceCross f p q) : step p q := by
  rcases cross with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [step]

theorem crossBounded {h w : ℕ} (f : ℤ × ℤ → Bool) (bounded : ∀ x, f x=true → inside h w x)
    {p q : ℤ × ℤ} (cross : faceCross f p q) : inside (h+1:ℕ) (w+1:ℕ) p := by
  rcases p with ⟨i,j⟩
  have good (a b : ℤ) (ha : a=i ∨ a=i-1) (hb : b=j ∨ b=j-1) (col : f (a,b)=true) :
      inside (h+1:ℕ) (w+1:ℕ) (i,j) := by
    have rhs := bounded _ col
    simp only [inside] at rhs ⊢
    omega
  have diff (a b : Bool) (h : a≠b) : a=true ∨ b=true := by cases a <;> cases b <;> simp_all
  rcases cross with ⟨_,h'⟩|⟨_,h'⟩|⟨_,h'⟩|⟨_,h'⟩ <;>
    rcases diff _ _ h' with col|col <;> apply good _ _ _ _ col <;> simp

theorem crossTwo {f : ℤ × ℤ → Bool} {p q : ℤ × ℤ} (e : faceCross f p q) :
    ∃ u v, faceCross f p u ∧ faceCross f p v ∧ u≠v := by
  rcases p with ⟨i,j⟩
  let N := (i-1,j)
  let S := (i+1,j)
  let W := (i,j-1)
  let E := (i,j+1)
  have en (h : f (i-1,j-1)≠f (i-1,j)) : faceCross f (i,j) N := Or.inl ⟨rfl,h⟩
  have es (h : f (i,j-1)≠f (i,j)) : faceCross f (i,j) S := Or.inr (Or.inl ⟨rfl,h⟩)
  have ew (h : f (i-1,j-1)≠f (i,j-1)) : faceCross f (i,j) W := Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
  have ee (h : f (i-1,j)≠f (i,j)) : faceCross f (i,j) E := Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))
  have pair {x y : ℤ × ℤ} (a : faceCross f (i,j) x) (b : faceCross f (i,j) y) (ne : x≠y) :
      ∃ u v, faceCross f (i,j) u ∧ faceCross f (i,j) v ∧ u≠v := ⟨x,y,a,b,ne⟩
  rcases e with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> dsimp at h
  all_goals
    by_cases n : f (i-1,j-1)=f (i-1,j) <;> by_cases s : f (i,j-1)=f (i,j) <;>
      by_cases w : f (i-1,j-1)=f (i,j-1) <;> by_cases e : f (i-1,j)=f (i,j) <;> first
      | exact pair (en n) (es s) (by simp [N,S]; omega)
      | exact pair (en n) (ew w) (by simp [N,W])
      | exact pair (en n) (ee e) (by simp [N,E])
      | exact pair (es s) (ew w) (by simp [S,W])
      | exact pair (es s) (ee e) (by simp [S,E])
      | exact pair (ew w) (ee e) (by simp [W,E]; omega)
      | grind

theorem noFiniteCross {m n : ℕ} (s : Finset (Fin (m+1) × Fin (n+1)))
    (hf : ((grid (m+1) (n+1)).induce (↑s : Set _)).IsAcyclic)
    (f : ℤ × ℤ → Bool) (bounded : ∀ x, f x=true → inside m n x)
    (keep : ∀ x : Fin (m+1) × Fin (n+1), ∀ q, faceCross f (pos x) q → x ∈ s) :
    ∀ p q, ¬faceCross f p q := by
  classical
  intro p q cross
  let B := {x : Fin (m+1) × Fin (n+1) // ∃ y, faceCross f (pos x) y}
  let H : SimpleGraph B := {
    Adj := fun x y => faceCross f (pos x.val) (pos y.val)
    symm := ⟨fun _ _ h => crossSymm h⟩
    loopless := ⟨fun x h => (grid (m+1) (n+1)).loopless.irrefl x.val ((step_pos ..).mp (crossStep h))⟩ }
  have mk (u v : ℤ × ℤ) (e : faceCross f u v) : ∃ x : B, pos x.val=u := by
    have hu := crossBounded f bounded e
    let a := point u hu
    have heq : pos a=u := pos_point u hu
    exact ⟨⟨a,⟨v,heq.symm ▸ e⟩⟩,heq⟩
  obtain ⟨z,_⟩ := mk p q cross
  let : Nonempty B := ⟨z⟩
  let g : H →g (grid (m+1) (n+1)).induce (↑s : Set _) := {
    toFun := fun x => ⟨x.val,keep _ _ x.property.choose_spec⟩
    map_rel' := fun {x y} e => (step_pos ..).mp (crossStep e) }
  have inj : Function.Injective g := fun x y e => Subtype.ext (congrArg (fun u : ↥s => u.val) e)
  have acy : H.IsAcyclic := fun _ walk cy => hf (walk.map g) (cy.map inj)
  have deg (x : B) : 2 ≤ H.degree x := by
    obtain ⟨u,v,eu,ev,ne⟩ := crossTwo x.property.choose_spec
    obtain ⟨u',hu⟩ := mk u _ (crossSymm eu)
    obtain ⟨v',hv⟩ := mk v _ (crossSymm ev)
    have a : H.Adj x u' := by change faceCross f (pos x.val) (pos u'.val); rwa [hu]
    have b : H.Adj x v' := by change faceCross f (pos x.val) (pos v'.val); rwa [hv]
    exact Finset.one_lt_card.mpr ⟨u',(H.mem_neighborFinset x _).mpr a,v',(H.mem_neighborFinset x _).mpr b,
      fun e => ne (hu.symm.trans ((congrArg (fun t : B => pos t.val) e).trans hv))⟩
  have sum := Finset.sum_le_sum (s := (univ : Finset B)) (fun x _ => deg x)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,H.sum_degrees_eq_twice_card_edges] at sum
  have lt := forestEdgeBound H acy
  simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at lt
  omega

theorem noIsolatedFaceColor {m n : ℕ} (s : Finset (Fin (m+1) × Fin (n+1)))
    (hf : ((grid (m+1) (n+1)).induce (↑s : Set _)).IsAcyclic)
    (f : ℤ × ℤ → Bool) (bounded : ∀ x, f x=true → inside m n x)
    (keep : ∀ x : Fin (m+1) × Fin (n+1), ∀ q, faceCross f (pos x) q → x ∈ s) :
    ∀ p, f p=false := by
  have absent := noFiniteCross s hf f bounded keep
  rintro ⟨i,j⟩
  by_contra! nz
  have up (a : ℤ) : f (a-1,j)=f (a,j) := by
    by_contra ne
    exact absent (a,j) (a,j+1) (Or.inr (Or.inr (Or.inr ⟨rfl,ne⟩)))
  have all (k : ℕ) : f (i-k,j)=true := by
    induction k with
    | zero => simpa using nz
    | succ k ih => simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using (up (i-k)).trans ih
  have orig := bounded (i,j) (by simpa using nz)
  have far := bounded _ (all (m+1))
  simp only [inside] at orig far
  omega

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def faceCorner (cell v : ℤ × ℤ) : Prop :=
  (v.1=cell.1 ∨ v.1=cell.1+1) ∧ (v.2=cell.2 ∨ v.2=cell.2+1)

def parity (p : ℤ × ℤ) := (p.1+p.2)%2

theorem faceOppositeParity {u v c : ℤ × ℤ} (hu : faceCorner c u) (hv : faceCorner c v)
    (diff : parity u ≠ parity v) : step u v := by
  simp only [faceCorner,parity,step] at *
  omega

theorem oneBoundaryParity {m n : ℕ} (s : Finset (Fin (m+1) × Fin (n+1)))
    (hf : ((grid (m+1) (n+1)).induce (↑s : Set _)).IsAcyclic)
    (ind : ∀ x ∉ s, ∀ y ∉ s, ¬(grid (m+1) (n+1)).Adj x y)
    (p : Fin (m+1) × Fin (n+1)) (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s) :
    ∀ x ∉ s, parity (pos x)=parity (pos p) := by
  classical
  let different (x : Fin (m+1) × Fin (n+1)) := parity (pos x) ≠ parity (pos p)
  let f (c : ℤ × ℤ) := decide (inside m n c ∧
    ∃ x : Fin (m+1) × Fin (n+1), x ∉ s ∧ faceCorner c (pos x) ∧ different x)
  have marked c : f c=true ↔ inside m n c ∧
      ∃ x : Fin (m+1) × Fin (n+1), x ∉ s ∧ faceCorner c (pos x) ∧ different x := by simp [f]
  have bounded c (e : f c=true) := ((marked c).mp e).1
  have complete (x : Fin (m+1) × Fin (n+1)) (absent : x∉s) (c : ℤ × ℤ) (incident : faceCorner c (pos x)) :
      f c=true ↔ different x := by
    constructor
    · intro mark
      obtain ⟨_,y,hy,cy,dy⟩ := (marked c).mp mark
      by_contra no
      have diff : parity (pos x) ≠ parity (pos y) := fun eq => dy (eq.symm.trans no)
      exact ind _ absent _ hy ((step_pos ..).mp (faceOppositeParity incident cy diff))
    · intro diff
      apply (marked c).mpr
      refine ⟨?_,x,absent,incident,diff⟩
      have xp : x≠p := fun e => diff (congrArg (fun z => parity (pos z)) e)
      have unborder : ¬ (endpoint x.1 ∨ endpoint x.2) :=
        fun e => absent (rim x ((boundaryPositive x).mpr e) xp)
      have good := pos_inside x
      simp only [endpoint] at unborder
      simp only [inside,faceCorner,pos] at good incident ⊢
      omega
  have keep (x : Fin (m+1) × Fin (n+1)) (q : ℤ × ℤ) (e : faceCross f (pos x) q) : x∈s := by
    by_contra absent
    have eq (a b : ℤ × ℤ) (ca : faceCorner a (pos x)) (cb : faceCorner b (pos x)) : f a=f b := by
      have ea := complete x absent a ca
      have eb := complete x absent b cb
      have agree := ea.trans eb.symm
      revert agree
      cases f a <;> cases f b <;> decide
    rcases e with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> apply e <;> apply eq <;>
      simp [faceCorner]
  have all := noIsolatedFaceColor s hf f bounded keep
  intro x hx
  by_contra diff
  have eq := (complete x hx (pos x) (by simp [faceCorner])).mpr diff
  rw [all] at eq
  contradiction

theorem allMidpointsOfSharp {m n : ℕ} (hm : 4 ≤ 2*m+1) (hn : 4 ≤ 2*n+1)
    (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic)
    (ind : ∀ x ∉ s, ∀ y ∉ s, ¬(grid (2*m+1) (2*n+1)).Adj x y)
    (p : Fin (2*m+1) × Fin (2*n+1)) (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s) :
    ∀ x, parity (pos x)=1 → x∈s := by
  obtain ⟨a,b,ea,ab,ap,bp⟩ := protectedSide hm p.1
  obtain ⟨c,d,ec,cd,cp,dp⟩ := protectedSide hn p.2
  have ac : (a,c)∈s := rim _ ((boundaryPositive _).mpr (Or.inl ea)) (fun z => ap (congrArg Prod.fst z))
  have ad : (a,d)∈s := rim _ ((boundaryPositive _).mpr (Or.inl ea)) (fun z => ap (congrArg Prod.fst z))
  have bc : (b,c)∈s := rim _ ((boundaryPositive _).mpr (Or.inr ec)) (fun z => cp (congrArg Prod.snd z))
  have bd : (b,d)∉s := by
    intro hbd
    let A : ↥s := ⟨(a,c),ac⟩
    let B : ↥s := ⟨(a,d),ad⟩
    let C : ↥s := ⟨(b,d),hbd⟩
    let D : ↥s := ⟨(b,c),bc⟩
    let H := (grid (2*m+1) (2*n+1)).induce (↑s : Set _)
    exact squareObstruction hf (show H.Adj A B from Or.inr ⟨cd,rfl⟩)
      (show H.Adj B C from Or.inl ⟨ab,rfl⟩) (show H.Adj A D from Or.inl ⟨ab,rfl⟩)
      (show H.Adj D C from Or.inr ⟨cd,rfl⟩)
      (fun z => ab.ne (congrArg (fun v : ↥s => v.val.1) z))
      (fun z => ab.ne (congrArg (fun v : ↥s => v.val.1) z))
  have same := oneBoundaryParity s hf ind p rim
  have base := same (b,d) bd
  have col : parity (pos (b,d))=0 := by
    have h₁ := pathGraph_adj.mp ab
    have h₂ := pathGraph_adj.mp cd
    simp only [endpoint] at ea ec
    simp only [parity,pos]
    omega
  intro x hx
  by_contra absent
  have := same x absent
  omega

end GridForest

open SimpleGraph Finset
namespace GridForest

theorem twoForestComponents {V : Type*} [Fintype V] (G : SimpleGraph V) (hf : G.IsAcyclic)
    (size : Nat.card G.edgeSet+2=Nat.card V) {a b : V} (diff : ¬G.Reachable a b) (v : V) :
    G.Reachable a v ∨ G.Reachable b v := by
  classical
  let : Nonempty V := ⟨a⟩
  have ne : a≠b := fun e => diff (e ▸ Reachable.refl _)
  have no : ¬G.Adj a b := fun e => diff e.reachable
  let K := G ⊔ edge a b
  have tree : K.IsTree := by
    apply forestTreeOfEdgeCount K (hf.sup_edge_of_not_reachable diff)
    have eq := G.card_edgeFinset_sup_edge no ne
    simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at size ⊢
    change (G ⊔ edge a b).edgeFinset.card+1 = _
    omega
  have reach := (reachable_iff_reflTransGen ..).mp (tree.connected a v)
  induction reach with
  | refl => exact Or.inl (Reachable.refl a)
  | tail _ xy ih =>
    rcases xy with adj|added
    · exact ih.imp (fun e => e.trans adj.reachable) (fun e => e.trans adj.reachable)
    · rcases (edge_adj ..).mp added with ⟨⟨_,rfl⟩|⟨_,rfl⟩,_⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)

theorem insertEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : Finset V) (x : V) (out : x∉t) :
    Nat.card (G.induce (↑(insert x t) : Set _)).edgeSet =
    Nat.card (G.induce (↑t : Set _)).edgeSet + (t.filter (G.Adj x)).card := by
  classical
  let internal (s : Finset V) := G.edgeFinset.filter (fun e => e.toFinset ⊆ s)
  let star := (t.filter (G.Adj x)).map (Sym2.mkEmbedding x)
  have eq : internal (insert x t) = internal t ∪ star := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [internal,star,Finset.mem_filter,Finset.mem_union,Finset.mem_map,
        Sym2.mkEmbedding_apply,Sym2.eq_iff,Sym2.toFinset_mk_eq,Finset.insert_subset_iff,
        Finset.singleton_subset_iff,Finset.mem_insert,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      by_cases ax : a=x <;> by_cases bx : b=x <;> simp_all [adj_comm] <;> grind [adj_comm]
  have apart : Disjoint (internal t) star := by
    rw [Finset.disjoint_left]
    intro e he hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hs
    apply out
    exact (Finset.mem_filter.mp he).2 (by simp [Sym2.toFinset_mk_eq])
  have old := G.card_filter_edgeFinset_toFinset_subset t
  have new := G.card_filter_edgeFinset_toFinset_subset (insert x t)
  change (internal t).card = _ at old
  change (internal (insert x t)).card = _ at new
  simp only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
  rw [← new,← old,eq,Finset.card_union_of_disjoint apart,Finset.card_map]

def exchanged {V : Type*} [DecidableEq V] (s : Finset V) (x y : V) := insert x (s.erase y)

def exchangeMap {V : Type*} [DecidableEq V] {s : Finset V} (x y : V) (v : ↥s) : ↥(exchanged s x y) :=
  if h : v.val=y then ⟨x,Finset.mem_insert_self ..⟩
  else ⟨v.val,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,v.property⟩)⟩

def newVertex {V : Type*} [DecidableEq V] (s : Finset V) (x y : V) : ↥(exchanged s x y) :=
  ⟨x,Finset.mem_insert_self ..⟩

theorem treeOfExchange {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (x y : V) (hx : x∉s) (hy : y∈s)
    (hf : (G.induce (↑s : Set _)).IsAcyclic)
    (deficit : Nat.card (G.induce (↑s : Set _)).edgeSet+2=s.card)
    (gain : ((s.erase y).filter (G.Adj x)).card=((s.erase y).filter (G.Adj y)).card+1)
    (a b : ↥s) (diff : ¬(G.induce (↑s : Set _)).Reachable a b)
    (through : ∀ v : ↥s, G.Adj y v.val →
      (G.induce (↑(exchanged s x y) : Set _)).Reachable (newVertex s x y) (exchangeMap x y v))
    (rootA : (G.induce (↑(exchanged s x y) : Set _)).Reachable (newVertex s x y) (exchangeMap x y a))
    (rootB : (G.induce (↑(exchanged s x y) : Set _)).Reachable (newVertex s x y) (exchangeMap x y b)) :
    (G.induce (↑(exchanged s x y) : Set _)).IsTree ∧ (exchanged s x y).card=s.card := by
  classical
  let H := G.induce (↑s : Set _)
  let K := G.induce (↑(exchanged s x y) : Set _)
  have xout : x ∉ s.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  have card : (exchanged s x y).card = s.card := by
    simp only [exchanged,Finset.card_insert_of_notMem xout,Finset.card_erase_of_mem hy]
    have := Finset.card_pos.mpr ⟨y,hy⟩
    omega
  refine ⟨isTree_iff_connected_and_card.mpr ⟨?_,?_⟩,card⟩
  · have along {u v : ↥s} (e : H.Adj u v) : K.Reachable (exchangeMap x y u) (exchangeMap x y v) := by
      by_cases uy : u.val=y
      · exact (show exchangeMap x y u = newVertex s x y by simp [exchangeMap,uy,newVertex]) ▸
          through v (uy ▸ e)
      by_cases vy : v.val=y
      · exact (show exchangeMap x y v = newVertex s x y by simp [exchangeMap,vy,newVertex]) ▸
          (through u (vy ▸ e.symm)).symm
      apply Adj.reachable
      change G.Adj (exchangeMap x y u).val (exchangeMap x y v).val
      simpa [exchangeMap,uy,vy] using (show G.Adj u.val v.val from e)
    have lift {u v : ↥s} (walk : H.Reachable u v) : K.Reachable (exchangeMap x y u) (exchangeMap x y v) := by
      have path := (reachable_iff_reflTransGen ..).mp walk
      clear walk
      induction path with
      | refl => exact Reachable.refl _
      | tail _ e ih => exact ih.trans (along e)
    refine (connected_iff_exists_forall_reachable K).mpr ⟨newVertex s x y,fun v => ?_⟩
    rcases Finset.mem_insert.mp v.property with xv|rest
    · exact (show v=newVertex s x y from Subtype.ext xv) ▸ Reachable.refl _
    · let u : ↥s := ⟨v.val,Finset.mem_of_mem_erase rest⟩
      have ne : u.val≠y := (Finset.mem_erase.mp rest).1
      have mapEq : exchangeMap x y u=v := Subtype.ext (by simp [exchangeMap,ne,u])
      have oldSize : Nat.card H.edgeSet+2=Nat.card ↥s := deficit.trans (Nat.card_eq_finsetCard s).symm
      have which := twoForestComponents H hf oldSize diff u
      rw [← mapEq]
      exact which.elim (fun p => rootA.trans (lift p)) (fun p => rootB.trans (lift p))
  · have old := insertEdgeCount G (s.erase y) y (by simp)
    rw [Finset.insert_erase hy] at old
    have new := insertEdgeCount G (s.erase y) x xout
    change Nat.card (G.induce (↑(exchanged s x y) : Set _)).edgeSet = _ at new
    rw [show Nat.card (↑(exchanged s x y) : Set V) = (exchanged s x y).card from Nat.card_eq_finsetCard _,card]
    omega

end GridForest

namespace GridForest

structure AttachTile (h k : ℕ) where
  val : ℤ × ℤ → ℕ
  cap : ℕ
  bound : ∀ p, val p ≤ cap
  inside_of_pos : ∀ p, 0<val p → inside h (k+1:ℕ) p
  seam : ∀ i, val (i,0) ≤ 1
  fresh : ∀ p, 0<p.2 → val p≠1
  valid : ∀ p, 0<p.2 → validAt val p

structure GridPatch (h k : ℕ) extends AttachTile h k where
  sep : ∀ p q, inside h (k+1:ℕ) p → inside h (k+1:ℕ) q → step p q → 0<val p ∨ 0<val q
  ends : ∀ i j : ℤ, (i=0 ∨ i=(h:ℤ)-1) → 1 ≤ j → j ≤ k → 0<val (i,j)

instance {h k : ℕ} : Coe (GridPatch h k) (AttachTile h k) := ⟨GridPatch.toAttachTile⟩

def seamFits {h w k : ℕ} (r : GridRanks h w) (tile : AttachTile h k) : Prop :=
  ∀ i : ℤ, 0<r.val (i,(w:ℤ)-1) ↔ 0<tile.val (i,0)

def patchValue {h w k : ℕ} (r : GridRanks h w) (tile : AttachTile h k) (p : ℤ × ℤ) :=
  if p.2<w then r.val p else
  let a := tile.val (p.1,p.2-((w:ℤ)-1))
  if a=0 then 0 else r.cap+a

theorem patchTrim {h w k : ℕ} (r : GridRanks h w) (t : AttachTile h k) (p : ℤ × ℤ) :
    trimRank r.cap (patchValue r t p)=r.val p := by
  by_cases j : p.2<w
  · simp [patchValue,trimRank,j,r.le_cap p]
  · have zero : r.val p=0 := by by_contra! nz; exact j (r.bounded p (by omega)).2.2.2
    dsimp only [patchValue,trimRank]
    rw [if_neg j,zero]
    split_ifs <;> omega

theorem patchClip {h w k : ℕ} (r : GridRanks h w) (t : AttachTile h k) (fit : seamFits r t)
    (i j : ℤ) (near : (w:ℤ)-1 ≤ j) : clipRank r.cap (patchValue r t (i,j))=t.val (i,j-((w:ℤ)-1)) := by
  by_cases old : j<w
  · have e : j=(w:ℤ)-1 := by omega
    subst j
    have bound := r.le_cap (i,(w:ℤ)-1)
    have b := t.seam i
    have f := fit i
    simp only [patchValue,if_pos old,sub_self,clipRank,if_pos bound]
    split_ifs <;> omega
  · dsimp only [patchValue,clipRank]
    rw [if_neg old]
    split_ifs <;> omega

theorem patchValid {h w k : ℕ} (r : GridRanks h w) (t : AttachTile h k) (fit : seamFits r t)
    (i j : ℤ) : validAt (patchValue r t) (i,j) := by
  by_cases old : j<w
  · have ctr : patchValue r t (i,j)=r.val (i,j) := if_pos old
    apply localOfTrim r.cap _ _ _ _ _ (ctr ▸ r.le_cap _)
    simp only [patchTrim,ctr]
    exact r.valid (i,j)
  · let a := t.val (i,j-((w:ℤ)-1))
    by_cases zero : a=0
    · change t.val (i,j-((w:ℤ)-1))=0 at zero
      exact Or.inl (by simp [patchValue,old,zero])
    · have gt : 1<a := by have := t.fresh (i,j-((w:ℤ)-1)) (by dsimp; omega); change a≠1 at this; omega
      have eq : patchValue r t (i,j)=r.cap+a := by
        change (if j<(w:ℤ) then r.val (i,j) else if a=0 then 0 else r.cap+a)=_
        simp [old,zero]
      apply localOfClip r.cap _ _ _ _ _ (by omega)
      change localRanks (clipRank r.cap (patchValue r t (i,j)))
        (clipRank r.cap (patchValue r t (i-1,j))) (clipRank r.cap (patchValue r t (i+1,j)))
        (clipRank r.cap (patchValue r t (i,j-1))) (clipRank r.cap (patchValue r t (i,j+1)))
      simp only [patchClip r t fit _ _ (by omega : (w:ℤ)-1 ≤ j),
        patchClip r t fit _ _ (by omega : (w:ℤ)-1 ≤ j-1),patchClip r t fit _ _ (by omega : (w:ℤ)-1 ≤ j+1)]
      rw [show j-1-((w:ℤ)-1)=j-((w:ℤ)-1)-1 by ring,show j+1-((w:ℤ)-1)=j-((w:ℤ)-1)+1 by ring]
      exact t.valid (i,j-((w:ℤ)-1)) (by dsimp; omega)

def GridRanks.attach {h w k : ℕ} (r : GridRanks h w) (t : AttachTile h k) (fit : seamFits r t) :
    GridRanks h (w+k) where
  val := patchValue r t
  cap := r.cap+t.cap
  le_cap := by
    intro p
    have := r.le_cap p
    have := t.bound (p.1,p.2-((w:ℤ)-1))
    dsimp only [patchValue]
    split_ifs <;> omega
  bounded := by
    intro p pos
    by_cases j : p.2<w
    · have hp := r.bounded p (by simpa [patchValue,j] using pos)
      simp only [inside] at hp ⊢
      omega
    · have nz : 0<t.val (p.1,p.2-((w:ℤ)-1)) := by
        by_contra! zero
        simp [patchValue,j,Nat.eq_zero_of_le_zero zero] at pos
      have hp := t.inside_of_pos _ nz
      simp only [inside] at hp ⊢
      omega
  root := r.root
  one := by
    intro p
    by_cases j : p.2<w
    · simpa [patchValue,j] using r.one p
    · have rootpos := r.bounded r.root (by have := (r.one _).mpr rfl; omega)
      have nr : p≠r.root := fun e => j (e ▸ rootpos.2.2.2)
      have fresh := t.fresh (p.1,p.2-((w:ℤ)-1)) (by dsimp; omega)
      constructor
      · intro eq
        dsimp only [patchValue] at eq
        rw [if_neg j] at eq
        split at eq <;> omega
      · exact fun e => (nr e).elim
  valid := fun p => patchValid r t fit p.1 p.2

theorem separatedAttach {h w k : ℕ} (r : GridRanks h w) (t : GridPatch h k) (fit : seamFits r t.toAttachTile)
    (ind : separated r) : separated (r.attach t.toAttachTile fit) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ hp hq edge
  simp only [inside] at hp hq
  change 0<patchValue r t.toAttachTile (i,j) ∨ 0<patchValue r t.toAttachTile (a,b)
  by_cases old : j<w ∧ b<w
  · have prev := ind (i,j) (a,b) ⟨hp.1,hp.2.1,hp.2.2.1,old.1⟩ ⟨hq.1,hq.2.1,hq.2.2.1,old.2⟩ edge
    simpa only [patchValue,if_pos old.1,if_pos old.2] using prev
  · have adj := edge
    simp only [step] at adj
    have jnear : (w:ℤ)-1 ≤ j := by omega
    have bnear : (w:ℤ)-1 ≤ b := by omega
    have adj' : step (i,j-((w:ℤ)-1)) (a,b-((w:ℤ)-1)) := by simp only [step]; omega
    have both := t.sep (i,j-((w:ℤ)-1)) (a,b-((w:ℤ)-1))
      (by simp only [inside]; omega) (by simp only [inside]; omega) adj'
    rw [← patchClip r t.toAttachTile fit i j jnear,← patchClip r t.toAttachTile fit a b bnear] at both
    exact both.imp (clipPositive _ _) (clipPositive _ _)

end GridForest

open Finset
namespace GridForest

def hasMask (h : ℕ) (f : ℤ × ℤ → ℕ) (j : ℤ) (M : ℕ) : Prop :=
  ∀ i : Fin h, (0<f (i,j) ↔ M.testBit i.val=false)

theorem maskFits {h w k M : ℕ} (r : GridRanks h w) (t : AttachTile h k)
    (hr : hasMask h r.val ((w:ℤ)-1) M) (ht : hasMask h t.val 0 M) : seamFits r t := by
  intro i
  by_cases inrow : 0 ≤ i ∧ i<h
  · let j : Fin h := ⟨i.toNat,by omega⟩
    have eq : (j.val:ℤ)=i := by dsimp [j]; omega
    simpa only [eq] using (hr j).trans (ht j).symm
  · constructor
    · intro p
      have b := r.bounded _ p
      exact (inrow ⟨b.1,b.2.1⟩).elim
    · intro p
      have b := t.inside_of_pos _ p
      exact (inrow ⟨b.1,b.2.1⟩).elim

theorem lastMask {h w k M : ℕ} (r : GridRanks h w) (t : AttachTile h k) (fit : seamFits r t)
    (hM : hasMask h t.val k M) (hk : 0<k) : hasMask h (r.attach t fit).val ((w+k:ℕ)-1:ℤ) M := by
  intro i
  change (0<patchValue r t (i,((w+k:ℕ):ℤ)-1)) ↔ _
  have later : ¬ ((w+k:ℕ):ℤ)-1<(w:ℤ) := by omega
  have diff : ((w+k:ℕ):ℤ)-1-((w:ℤ)-1)=k := by omega
  simp only [patchValue,if_neg later,diff]
  have old := hM i
  rw [← old]
  split_ifs <;> omega

theorem patchEndRow {h w k : ℕ} (r : GridRanks h w) (t : GridPatch h k) (fit : seamFits r t.toAttachTile)
    (i : ℤ) (endrow : i=0 ∨ i=(h:ℤ)-1) : rowCost (r.attach t.toAttachTile fit) i=rowCost r i := by
  unfold rowCost
  rw [Fin.sum_univ_add]
  change (∑ j : Fin w, vacant (patchValue r t.toAttachTile (i,((j.castAdd k).val:ℤ)))) +
    (∑ j : Fin k, vacant (patchValue r t.toAttachTile (i,((j.natAdd w).val:ℤ)))) = _
  have old (j : Fin w) : patchValue r t.toAttachTile (i,((j.castAdd k).val:ℤ))=r.val (i,j) := by
    have hlt := j.isLt
    simp (disch := omega) [patchValue]
  have newcol (j : Fin k) : vacant (patchValue r t.toAttachTile (i,((j.natAdd w).val:ℤ)))=0 := by
    have bound := j.isLt
    have val : ((j.natAdd w).val:ℤ)=w+(j.val:ℤ) := by simp
    rw [val]
    have pos := t.ends i ((w:ℤ)+j.val-(w-1)) endrow (by omega) (by omega)
    simp only [patchValue,if_neg (by omega : ¬(w:ℤ)+j.val<w),if_neg (Nat.ne_of_gt pos),vacant]
    exact if_neg (by omega)
  simp only [old,newcol,Finset.sum_const_zero,add_zero]

theorem framePatch {h w k M : ℕ} (r : GridRanks h w) (t : GridPatch h k) (fit : seamFits r t.toAttachTile)
    (left : hasMask h r.val ((w:ℤ)-1) M) (right : hasMask h t.val k M)
    (hw : 0<w) (hk : 0<k) : frame (r.attach t.toAttachTile fit)=frame r := by
  have l : colCost (r.attach t.toAttachTile fit) 0=colCost r 0 := by
    unfold colCost
    apply Finset.sum_congr rfl
    intro i _
    change vacant (patchValue r t.toAttachTile (i,0))=_
    simp (disch := omega) [patchValue,if_pos]
  have rr : colCost (r.attach t.toAttachTile fit) (((w+k:ℕ):ℤ)-1)=colCost r ((w:ℤ)-1) := by
    unfold colCost
    apply Finset.sum_congr rfl
    intro i _
    have iff := ((lastMask r t.toAttachTile fit right hk) i).trans (left i).symm
    simp only [vacant]
    split_ifs <;> omega
  rw [frame,frame,patchEndRow r t fit _ (Or.inl rfl),patchEndRow r t fit _ (Or.inr rfl),l,rr]

structure MaskWitness (h w M B : ℕ) where
  ranks : GridRanks h w
  sep : separated ranks
  cost : frame ranks ≤ B
  side : hasMask h ranks.val ((w:ℤ)-1) M

structure RepeatedPatch (h k M : ℕ) where
  patch : GridPatch h k
  left : hasMask h patch.val 0 M
  right : hasMask h patch.val k M

def MaskWitness.extend {h w k M B : ℕ} (r : MaskWitness h w M B) (ext : RepeatedPatch h k M)
    (hw : 0<w) (hk : 0<k) : MaskWitness h (w+k) M B := by
  let fit := maskFits r.ranks ext.patch.toAttachTile r.side ext.left
  exact ⟨r.ranks.attach ext.patch.toAttachTile fit,separatedAttach r.ranks ext.patch fit r.sep,
    (framePatch r.ranks ext.patch fit r.side ext.right hw hk).trans_le r.cost,
    lastMask r.ranks ext.patch.toAttachTile fit ext.right hk⟩

def matrixTile {h k : ℕ} (a : Fin h × Fin (k+1) → ℕ) (cap : ℕ)
    (capOk : ∀ p, a p ≤ cap)
    (seamOk : ∀ i : Fin h, padded a (i,0) ≤ 1)
    (freshOk : ∀ p : Fin h × Fin (k+1), 0<p.2.val → a p≠1)
    (validOk : ∀ p : Fin h × Fin (k+1), 0<p.2.val → validAt (padded a) (pos p)) : AttachTile h k where
  val := padded a
  cap := cap
  bound := by
    intro p; unfold padded; split <;> first | exact capOk _ | omega
  inside_of_pos := by
    intro p hp; unfold padded at hp; split at hp <;> first | assumption | omega
  seam := by
    intro i
    by_cases b : 0 ≤ i ∧ i<h
    · let v : Fin h := ⟨i.toNat,by omega⟩
      have e : (v.val:ℤ)=i := by dsimp [v]; omega
      simpa only [e] using seamOk v
    · have out : ¬inside h (k+1:ℕ) (i,0) := fun z => b ⟨z.1,z.2.1⟩
      simp only [padded,dif_neg out,Nat.zero_le]
  fresh := by
    intro p hp
    by_cases hi : inside h (k+1:ℕ) p
    · rw [← pos_point p hi,paddedPos]
      apply freshOk
      change 0<p.2.toNat
      omega
    · rw [padded,dif_neg hi]
      decide
  valid := by
    intro p hp
    by_cases hi : inside h (k+1:ℕ) p
    · have n := validOk (point p hi) (by change 0<p.2.toNat; omega)
      simpa only [pos_point] using n
    · exact Or.inl (by simp only [padded,dif_neg hi])

def matrixPatch {h k : ℕ} (a : Fin h × Fin (k+1) → ℕ) (cap : ℕ) (hh : 0<h)
    (capOk : ∀ p, a p ≤ cap)
    (seamOk : ∀ i : Fin h, padded a (i,0) ≤ 1)
    (freshOk : ∀ p : Fin h × Fin (k+1), 0<p.2.val → a p≠1)
    (validOk : ∀ p : Fin h × Fin (k+1), 0<p.2.val → validAt (padded a) (pos p))
    (sepOk : ∀ p q : Fin h × Fin (k+1), step (pos p) (pos q) → 0<a p ∨ 0<a q)
    (endOk : ∀ (i : Fin h) (j : Fin (k+1)), (i.val=0 ∨ i.val+1=h) → 0<j.val → 0<a (i,j)) :
    GridPatch h k where
  toAttachTile := matrixTile a cap capOk seamOk freshOk validOk
  sep := by
    intro p q hp hq edge
    change 0<padded a p ∨ 0<padded a q
    have n := sepOk (point p hp) (point q hq) (by simpa only [pos_point] using edge)
    rw [padded,dif_pos hp,padded,dif_pos hq]
    exact n
  ends := by
    intro i j ei lj uj
    change 0<padded a (i,j)
    by_cases hp : inside h (k+1:ℕ) (i,j)
    · rw [padded,dif_pos hp]
      apply endOk <;> dsimp [point] <;> omega
    · exfalso
      apply hp
      simp only [inside]
      omega

end GridForest

namespace GridForest


set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddPatch7 : RepeatedPatch 7 4 4 := by
  let a := boardScores 7 5 [1,2,3,4,5,1,0,4,0,6,0,6,5,6,0,1,0,6,0,8,1,2,0,8,7,1,0,4,0,6,1,2,3,4,5]
  let r := matrixPatch (k := 4) a 8 (by decide) (by decide +revert)
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩ <;> unfold hasMask <;> decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed7x7 : MaskWitness 7 7 4 (defectLimit 7 7) := by
  let a := boardScores 7 7 [1,2,3,4,5,0,9,2,0,4,0,6,7,8,3,4,0,14,0,8,0,4,0,14,13,14,0,18,5,6,0,12,0,18,17,6,0,10,11,12,0,16,7,8,9,0,13,14,15]
  let root : Fin 7 × Fin 7 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed7x9 : MaskWitness 7 9 4 (defectLimit 7 9) := by
  let a := boardScores 7 9 [0,1,2,3,4,5,6,7,8,7,0,3,0,5,0,7,0,9,6,5,4,5,0,9,8,9,0,7,0,5,0,17,0,9,0,21,8,9,0,17,16,17,0,21,20,9,0,13,0,15,0,17,0,19,10,11,12,13,14,15,16,17,18]
  let root : Fin 7 × Fin 9 := (0,1)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

end GridForest

namespace GridForest


set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddPatch9 : RepeatedPatch 9 6 20 := by
  let a := boardScores 9 7 [1,2,3,4,5,6,7,1,0,4,0,6,0,8,0,3,0,5,0,7,0,1,2,3,4,5,6,7,0,3,0,5,0,7,0,1,0,7,6,7,0,10,1,2,0,7,0,10,9,1,0,4,0,6,0,8,1,2,3,4,5,6,7]
  let r := matrixPatch (k := 6) a 10 (by decide) (by decide +revert)
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩ <;> unfold hasMask <;> decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed9x7 : MaskWitness 9 7 20 (defectLimit 9 7) := by
  let a := boardScores 9 7 [1,2,3,0,7,8,9,2,0,4,5,6,0,10,3,4,0,6,0,10,0,4,0,8,7,8,9,10,5,6,0,8,0,10,0,6,0,10,9,10,0,18,7,8,0,10,0,18,17,8,0,12,0,14,0,16,9,10,11,12,13,14,15]
  let root : Fin 9 × Fin 7 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed9x9 : MaskWitness 9 9 20 (defectLimit 9 9) := by
  let a := boardScores 9 9 [1,2,3,4,5,6,7,0,11,2,0,4,0,6,0,8,9,10,3,4,0,8,7,8,0,10,0,4,0,8,0,8,0,12,11,12,5,6,7,8,0,18,0,12,0,6,0,8,0,16,17,18,0,22,7,8,0,14,15,0,19,20,21,8,0,12,13,0,21,20,0,22,9,10,11,0,23,22,0,24,23]
  let root : Fin 9 × Fin 9 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed9x11 : MaskWitness 9 11 20 (defectLimit 9 11) := by
  let a := boardScores 9 11 [1,2,3,4,5,0,9,10,11,12,13,2,0,4,0,6,7,8,0,12,0,14,3,4,0,12,0,8,0,12,0,14,0,4,0,12,11,10,9,10,11,12,13,14,5,6,0,12,0,10,0,12,0,14,0,6,0,14,13,14,0,18,0,20,0,22,7,8,0,14,0,18,17,18,19,20,21,8,0,12,0,14,0,16,0,20,0,22,9,10,11,12,13,14,15,16,0,24,23]
  let root : Fin 9 × Fin 11 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

end GridForest

namespace GridForest


set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddPatch11 : RepeatedPatch 11 12 4 := by
  let a := boardScores 11 13 [1,2,3,4,5,6,7,8,9,10,11,12,13,1,0,4,0,6,0,8,0,10,0,12,0,14,0,6,5,6,0,10,9,10,0,14,13,14,0,1,0,6,0,14,0,10,0,14,0,14,0,20,1,2,0,14,13,12,11,12,13,14,0,20,19,1,0,4,0,14,0,12,0,14,0,20,0,18,1,2,3,4,0,14,13,14,0,20,19,18,17,1,0,4,0,8,0,14,0,12,0,20,0,16,1,2,0,8,7,8,0,12,11,12,0,16,15,1,0,4,0,6,0,8,0,10,0,12,0,14,1,2,3,4,5,6,7,8,9,10,11,12,13]
  let r := matrixPatch (k := 12) a 20 (by decide) (by decide +revert)
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩ <;> unfold hasMask <;> decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x7 : MaskWitness 11 7 4 (defectLimit 11 7) := by
  let a := boardScores 11 7 [1,2,3,4,5,6,7,2,0,4,0,6,0,8,3,4,0,8,7,8,0,4,0,8,0,8,0,24,5,6,7,8,0,24,23,6,0,8,0,24,0,22,7,8,0,24,23,22,21,8,0,12,0,24,0,20,9,10,11,12,0,20,19,0,11,0,13,14,0,18,13,12,13,0,15,16,17]
  let root : Fin 11 × Fin 7 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x9 : MaskWitness 11 9 4 (defectLimit 11 9) := by
  let a := boardScores 11 9 [1,2,3,0,11,12,13,0,17,0,3,0,11,10,0,14,15,16,5,4,5,0,9,10,0,16,0,6,0,6,7,8,0,30,0,28,7,8,0,8,0,30,29,28,27,8,0,10,9,10,0,30,0,26,9,10,0,10,0,14,0,26,25,10,0,12,11,12,13,14,0,24,11,12,0,12,0,14,0,24,23,12,0,16,0,18,0,20,0,22,13,14,15,16,17,18,19,20,21]
  let root : Fin 11 × Fin 9 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x11 : MaskWitness 11 11 4 (defectLimit 11 11) := by
  let a := boardScores 11 11 [1,2,3,4,5,0,9,10,11,12,13,2,0,4,0,6,7,8,0,12,0,14,3,4,0,12,0,8,0,14,13,14,0,4,0,12,11,10,9,10,0,14,0,28,5,6,0,12,0,10,0,14,0,28,27,6,0,10,0,12,11,12,13,14,0,26,7,8,9,10,0,12,0,14,0,26,25,8,0,10,0,18,0,16,15,16,0,24,9,10,0,18,17,18,0,16,0,24,23,10,0,14,0,16,0,18,0,20,0,22,11,12,13,14,15,16,17,18,19,20,21]
  let root : Fin 11 × Fin 11 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x13 : MaskWitness 11 13 4 (defectLimit 11 13) := by
  let a := boardScores 11 13 [1,2,3,4,5,6,7,8,9,10,11,12,13,2,0,4,0,6,0,8,0,10,0,12,0,14,3,4,0,8,7,8,0,18,0,14,13,14,0,4,0,8,0,8,0,18,17,16,15,0,15,16,5,6,7,8,0,20,19,0,17,0,21,0,17,6,0,8,0,22,21,0,25,0,21,20,19,18,7,8,0,26,0,22,23,24,25,0,21,0,19,8,0,26,25,24,23,0,25,0,33,0,21,20,9,10,0,26,0,24,25,0,33,32,33,0,21,10,0,14,0,26,25,0,29,0,31,0,23,22,11,12,13,14,0,26,27,28,29,30,31,0,23]
  let root : Fin 11 × Fin 13 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x15 : MaskWitness 11 15 4 (defectLimit 11 15) := by
  let a := boardScores 11 15 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,2,0,4,0,6,0,8,0,10,0,12,0,14,0,16,3,4,0,8,7,8,0,12,11,12,0,18,0,20,0,4,0,44,0,8,0,16,0,12,0,16,17,18,19,20,0,44,43,44,0,16,15,14,13,14,15,0,19,0,21,40,0,42,0,18,17,0,15,0,15,0,29,0,23,22,39,40,41,42,0,18,19,0,23,0,29,28,29,0,23,38,0,42,0,34,0,20,21,22,23,0,27,0,25,24,37,38,0,34,33,34,0,22,0,24,25,26,27,0,25,36,0,34,0,32,0,30,0,26,25,0,27,0,27,26,35,34,33,32,31,30,29,28,27,0,29,28,29,0,27]
  let root : Fin 11 × Fin 15 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
def oddSeed11x17 : MaskWitness 11 17 4 (defectLimit 11 17) := by
  let a := boardScores 11 17 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,2,0,4,0,6,0,8,0,10,0,12,0,14,0,16,0,18,3,4,0,8,0,10,0,12,0,14,0,16,0,18,17,18,0,0,5,6,7,8,9,10,11,12,13,14,15,16,0,18,0,36,7,6,0,8,0,10,0,12,0,14,0,16,0,24,0,36,35,8,0,12,0,12,11,12,0,16,15,16,0,24,23,24,0,34,9,10,11,12,0,12,0,20,0,16,0,20,0,22,0,34,33,10,0,12,0,20,0,20,19,18,17,18,19,20,21,22,0,32,11,12,0,20,19,20,0,20,0,18,0,20,0,22,0,32,31,12,0,16,0,18,0,20,0,22,0,24,0,26,0,28,0,30,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29]
  let root : Fin 11 × Fin 17 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,separatedOfFinite r ?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · unfold hasMask
    decide +revert

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def budgetTree (h w : ℕ) : Prop := ∃ r : GridRanks h w, separated r ∧ frame r ≤ defectLimit h w

theorem limitComm (h w : ℕ) : defectLimit h w=defectLimit w h := by
  unfold defectLimit
  rw [Nat.mul_comm]

theorem swapBudget {h w : ℕ} (t : budgetTree h w) : budgetTree w h := by
  obtain ⟨r,i,b⟩ := t
  exact ⟨r.swap,separatedSwap r i,(frameSwap r).trans_le (b.trans_eq (limitComm ..))⟩

theorem evenBudget {h w : ℕ} (hh : 6 ≤ h) (hw : 6 ≤ w) (e : h%2=0) : budgetTree h w := by
  obtain ⟨r,i,b,_⟩ := evenFamilyWitness h w (by omega) (by omega) (by omega) e
  exact ⟨r,i,b⟩

theorem repeatBudget {h w k M : ℕ} (r : MaskWitness h w M (defectLimit h w))
    (p : RepeatedPatch h k M) (hw : 0<w) (hk : 0<k)
    (cost : ∀ j, defectLimit h (w+k*j)=defectLimit h w) (j : ℕ) : budgetTree h (w+k*j) := by
  have iterate (i : ℕ) : Nonempty (MaskWitness h (w+k*i) M (defectLimit h w)) := by
    induction i with
    | zero => simpa using (show Nonempty _ from ⟨r⟩)
    | succ i ih =>
      obtain ⟨q⟩ := ih
      simpa only [Nat.mul_succ,← Nat.add_assoc] using (show Nonempty _ from ⟨q.extend p (by omega) hk⟩)
  obtain ⟨q⟩ := iterate j
  exact ⟨q.ranks,q.sep,(cost j).symm ▸ q.cost⟩

theorem sevenBudget (w : ℕ) (hw : 7 ≤ w) (ow : w%2=1) : budgetTree 7 w := by
  let s := 7+(w-7)%4
  have split : s=7 ∨ s=9 := by dsimp [s]; omega
  let j := (w-7)/4
  have eq : w=s+4*j := by dsimp [s,j]; omega
  rw [eq]
  rcases split with e|e <;> rw [e]
  · apply repeatBudget oddSeed7x7 oddPatch7 (by decide) (by decide) _ j
    intro i
    simp [defectLimit]
  · apply repeatBudget oddSeed7x9 oddPatch7 (by decide) (by decide) _ j
    intro i
    simp [defectLimit]

theorem nineBudget (w : ℕ) (hw : 7 ≤ w) (ow : w%2=1) : budgetTree 9 w := by
  let s := 7+(w-7)%6
  have split : s=7 ∨ s=9 ∨ s=11 := by dsimp [s]; omega
  let j := (w-7)/6
  have eq : w=s+6*j := by dsimp [s,j]; omega
  rw [eq]
  have same (s : ℕ) (hs : 0<s) (i : ℕ) : defectLimit 9 (s+6*i)=defectLimit 9 s := by
    simpa only [Nat.mul_zero,Nat.add_zero,show 3*(2*i)=6*i by omega] using
      (limitMod (h := 9) (w := s) (a := 0) (b := 2*i) (by decide) hs)
  rcases split with e|e|e <;> rw [e]
  exacts [repeatBudget oddSeed9x7 oddPatch9 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed9x9 oddPatch9 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed9x11 oddPatch9 (by decide) (by decide) (same _ (by decide)) j]

theorem elevenBudget (w : ℕ) (hw : 7 ≤ w) (ow : w%2=1) : budgetTree 11 w := by
  let s := 7+(w-7)%12
  have split : s=7 ∨ s=9 ∨ s=11 ∨ s=13 ∨ s=15 ∨ s=17 := by dsimp [s]; omega
  let j := (w-7)/12
  have eq : w=s+12*j := by dsimp [s,j]; omega
  rw [eq]
  have same (s : ℕ) (hs : 0<s) (i : ℕ) : defectLimit 11 (s+12*i)=defectLimit 11 s := by
    simpa only [Nat.mul_zero,Nat.add_zero,show 3*(4*i)=12*i by omega] using
      (limitMod (h := 11) (w := s) (a := 0) (b := 4*i) (by decide) hs)
  rcases split with e|e|e|e|e|e <;> rw [e]
  exacts [repeatBudget oddSeed11x7 oddPatch11 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed11x9 oddPatch11 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed11x11 oddPatch11 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed11x13 oddPatch11 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed11x15 oddPatch11 (by decide) (by decide) (same _ (by decide)) j,
    repeatBudget oddSeed11x17 oddPatch11 (by decide) (by decide) (same _ (by decide)) j]

theorem limitDouble (h w : ℕ) : defectLimit (2*h+1) (2*w+1)=defectLimit (h+1) (w+1) := by
  simp only [defectLimit,Nat.add_sub_cancel]
  rw [← Nat.mul_mod,← Nat.mul_mod,show 2*h*(2*w)=4*(h*w) by ring]
  rw [show (4*(h*w))%3=(h*w)%3 by omega]

theorem doubleBudget {h w : ℕ} (t : budgetTree (h+1) (w+1)) : budgetTree (2*h+1) (2*w+1) := by
  obtain ⟨r,ind,b⟩ := t
  exact ⟨r.double,doubleSeparated r ind,(frameDouble r ind).trans_le (b.trans_eq (limitDouble ..).symm)⟩

theorem smallOddBudget {h w : ℕ} (hh : 6 ≤ h) (hw : 6 ≤ w) (oh : h%2=1) (ow : w%2=1)
    (small : h<13) : budgetTree h w := by
  have split : h=7 ∨ h=9 ∨ h=11 := by omega
  rcases split with rfl|rfl|rfl
  exacts [sevenBudget w (by omega) ow,nineBudget w (by omega) ow,elevenBudget w (by omega) ow]

theorem allBudget (h w : ℕ) (hh : 6 ≤ h) (hw : 6 ≤ w) : budgetTree h w := by
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    by_cases eh : h%2=0
    · exact evenBudget hh hw eh
    by_cases ew : w%2=0
    · exact swapBudget (evenBudget hw hh ew)
    by_cases sh : h<13
    · exact smallOddBudget hh hw (by omega) (by omega) sh
    by_cases sw : w<13
    · exact swapBudget (smallOddBudget hw hh (by omega) (by omega) sw)
    obtain ⟨a,ha⟩ : ∃ a, h=2*a+1 := ⟨h/2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, w=2*b+1 := ⟨w/2,by omega⟩
    rw [ha,hb]
    exact doubleBudget (ih (a+1) (by omega) (b+1) (by omega) (by omega))

theorem officialNonexceptional (h w : ℕ) (hh : 6 ≤ h) (hw : 6 ≤ w)
    (res : ((h-1)*(w-1))%3≠1) :
    ∃ t : Finset (Fin h × Fin w), ((grid h w).induce (↑t : Set _)).IsTree ∧
      ∀ u : Finset (Fin h × Fin w), ((grid h w).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card := by
  obtain ⟨r,ind,b⟩ := allBudget h w hh hw
  obtain ⟨h,rfl⟩ : ∃ k, h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  apply optimalOfSmallDefect h w r.kept r.keptTree
  rw [frameEq (by omega) (by omega),noDeletedEdges r ind,Nat.add_zero]
  apply b.trans
  unfold defectLimit
  rw [← Nat.mul_mod]
  dsimp only
  split_ifs <;> omega

end GridForest

namespace GridForest

def positiveAxis (v : ℤ × ℤ) : Prop := v=(1,0) ∨ v=(0,1)

def axes (e d : ℤ × ℤ) : Prop :=
  ((e=(1,0) ∨ e=(-1,0)) ∧ (d=(0,1) ∨ d=(0,-1))) ∨
  ((e=(0,1) ∨ e=(0,-1)) ∧ (d=(1,0) ∨ d=(-1,0)))

def innerSite (h w : ℤ) (p : ℤ × ℤ) : Prop :=
  0<p.1 ∧ p.1+1<h ∧ 0<p.2 ∧ p.2+1<w

def singleSpoke (c : ℤ × ℤ → Bool) (p e d : ℤ × ℤ) : Prop :=
  c (p+e)≠c (p-e) ∧ c (p+d)=c (p-e) ∧ c (p-d)=c (p-e)

theorem fourColors (a b c d : Bool) (ab : a≠b) (cd : c=d) :
    (a≠c ∧ b=c) ∨ (b≠c ∧ a=c) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem mixedSpokes {h w : ℤ} (hw : 2 ≤ w) (c : ℤ × ℤ → Bool)
    (rim : ∀ (p : ℤ × ℤ), inside h w p → parity p=0 → ¬innerSite h w p →
      ∀ u v, inside h w u → inside h w v → step p u → step p v → c u=c v)
    (top : ∀ j, 0 ≤ j → j<w → parity (h-1,j)=1 → c (h-1,j)=true)
    (hasOther : ∃ p, inside h w p ∧ parity p=1 ∧ c p=false) :
    ∃ p e d, innerSite h w p ∧ parity p=0 ∧ axes e d ∧ singleSpoke c p e d := by
  let Mixed (i : ℤ) := ∃ j s : ℤ, (s=1 ∨ s= -1) ∧
    inside h w (i,j) ∧ inside h w (i-1,j) ∧ inside h w (i,j+s) ∧
    parity (i,j)=0 ∧ c (i-1,j)≠c (i,j+s)
  have initial : ∃ i, Mixed i := by
    by_contra! none
    obtain ⟨⟨a,b⟩,hab,odd,src⟩ := hasOther
    have go (k : ℕ) (bound : a+k<h) : ∃ j : ℤ, 0 ≤ j ∧ j<w ∧ parity (a+k,j)=1 ∧ c (a+k,j)=false := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,add_zero]
        exact ⟨b,hab.2.2.1,hab.2.2.2,odd,src⟩
      | succ k ih =>
        obtain ⟨j,hj,hj',col,old⟩ := ih (by omega)
        let s : ℤ := if j+1<w then 1 else -1
        have dir : s=1 ∨ s= -1 := by dsimp [s]; split <;> simp
        have shift : 0 ≤ j+s ∧ j+s<w := by dsimp [s]; split <;> omega
        let i := a+k+1
        have ground := hab.1
        have inbase : inside h w (i,j) := by simp only [inside,i]; dsimp at ground; omega
        have inlast : inside h w (i-1,j) := by simp only [inside,i]; dsimp at ground; omega
        have innext : inside h w (i,j+s) := ⟨inbase.1,inbase.2.1,shift⟩
        have pcolor : parity (i,j)=0 := by dsimp [parity,i] at col ⊢; omega
        have eq : c (i-1,j)=c (i,j+s) := by
          by_contra neq
          exact none i ⟨j,s,dir,inbase,inlast,innext,pcolor,neq⟩
        refine ⟨j+s,shift.1,shift.2,?_,?_⟩
        · simp only [parity] at col ⊢; omega
        · rw [show a+((k+1:ℕ):ℤ)=i by dsimp [i]; omega,← eq,show i-1=a+k by dsimp [i]; omega,old]
    let k := (h-1-a).toNat
    have g := hab.2.1
    have eq : a+k=h-1 := by dsimp [k]; dsimp at g; omega
    obtain ⟨j,hj,hj',par,no⟩ := go k (by omega)
    rw [eq] at par no
    rw [top j hj hj' par] at no
    contradiction
  obtain ⟨start,base⟩ := initial
  by_contra absent
  have extend (i : ℤ) (mix : Mixed i) : Mixed (i+1) := by
    obtain ⟨j,s,dir,hp,hprev,hside,black,diff⟩ := mix
    have interior : innerSite h w (i,j) := by
      by_contra boundary
      apply diff
      exact rim _ hp black boundary _ _ hprev hside
        (Or.inr ⟨rfl,Or.inr (by dsimp; omega)⟩)
        (Or.inl ⟨rfl,by rcases dir with rfl|rfl <;> dsimp <;> omega⟩)
    have all := interior
    simp only [innerSite] at all
    have other : c (i+1,j)≠c (i,j-s) := by
      intro same
      rcases fourColors _ _ _ _ diff same with ⟨x,y⟩|⟨x,y⟩
      · apply absent
        refine ⟨(i,j),(-1,0),(0,s),interior,black,Or.inl ⟨Or.inr rfl,?_⟩,?_⟩
        · rcases dir with rfl|rfl <;> simp
        · simpa [singleSpoke,Prod.ext_iff,sub_eq_add_neg,add_comm i,add_comm j] using
            (show c (i-1,j)≠c (i+1,j) ∧ c (i,j+s)=c (i+1,j) ∧ c (i,j-s)=c (i+1,j) from
              ⟨x,y,same.symm⟩)
      · apply absent
        refine ⟨(i,j),(0,s),(-1,0),interior,black,Or.inr ⟨?_,Or.inr rfl⟩,?_⟩
        · rcases dir with rfl|rfl <;> simp
        · change c (i+0,j+s)≠c (i-0,j-s) ∧ c (i+ -1,j+0)=c (i-0,j-s) ∧ c (i- -1,j-0)=c (i-0,j-s)
          simpa only [add_zero,sub_zero,sub_neg_eq_add,← sub_eq_add_neg] using
            (show c (i,j+s)≠c (i,j-s) ∧ c (i-1,j)=c (i,j-s) ∧ c (i+1,j)=c (i,j-s) from
              ⟨fun z => x (z.trans same.symm),y.trans same,same⟩)
    refine ⟨j-s,s,dir,?_,?_,?_,?_,?_⟩
    · simp only [inside]; omega
    · simp only [inside]; omega
    · simp only [inside]; omega
    · simp only [parity] at black ⊢; omega
    · simpa only [add_sub_cancel_right,sub_add_cancel] using other.symm
  have all (k : ℕ) : Mixed (start+k) := by
    induction k with
    | zero => simpa using base
    | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using extend _ ih
  obtain ⟨_,_,_,outside,_⟩ := all (h-start).toNat
  have limit := outside.2.1
  dsimp at limit
  omega

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def stored {h w : ℕ} (s : Finset (Fin h × Fin w)) (p : ℤ × ℤ) : Prop :=
  ∃ v ∈ s, pos v=p

theorem storedAt {h w : ℕ} (s : Finset (Fin h × Fin w)) (x : Fin h × Fin w) :
    stored s (pos x) ↔ x∈s := by
  constructor
  · rintro ⟨v,hv,eq⟩
    exact pos_inj eq ▸ hv
  · exact fun e => ⟨x,e,rfl⟩

theorem storedInside {h w : ℕ} {s : Finset (Fin h × Fin w)} {p : ℤ × ℤ} :
    stored s p → inside h w p := by
  rintro ⟨a,_,rfl⟩
  exact pos_inside a

noncomputable def storedVertex {h w : ℕ} {s : Finset (Fin h × Fin w)} {p : ℤ × ℤ}
    (hp : stored s p) : ↥s := ⟨hp.choose,hp.choose_spec.1⟩

theorem storedVertexPos {h w : ℕ} {s : Finset (Fin h × Fin w)} {p : ℤ × ℤ}
    (hp : stored s p) : pos (storedVertex hp).val=p := hp.choose_spec.2

theorem storedAdj {h w : ℕ} {s : Finset (Fin h × Fin w)} {p q : ℤ × ℤ}
    (hp : stored s p) (hq : stored s q) (edge : step p q) :
    ((grid h w).induce (↑s : Set _)).Adj (storedVertex hp) (storedVertex hq) := by
  change (grid h w).Adj (storedVertex hp).val (storedVertex hq).val
  apply (step_pos ..).mp
  simpa only [storedVertexPos] using edge

def parityFull {h w : ℕ} (s : Finset (Fin h × Fin w)) : Prop :=
  ∀ p, inside h w p → parity p=1 → stored s p

def diagonal (p q : ℤ × ℤ) : Prop :=
  (p.1+1=q.1 ∨ q.1+1=p.1) ∧ (p.2+1=q.2 ∨ q.2+1=p.2)

theorem noDiagonal {h w : ℕ} (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    {p q : ℤ × ℤ} (hp : stored s p) (hq : stored s q) (black : parity p=0)
    (diag : diagonal p q) : False := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := q
  have ip := storedInside hp
  have iq := storedInside hq
  have d := diag
  simp only [diagonal] at d
  have e := black
  simp only [parity] at e
  have hu := full (i,b) ⟨ip.1,ip.2.1,iq.2.2⟩ (by simp only [parity]; omega)
  have hv := full (a,j) ⟨iq.1,iq.2.1,ip.2.2⟩ (by simp only [parity]; omega)
  apply squareObstruction hf (storedAdj hp hu (Or.inl ⟨rfl,d.2⟩))
    (storedAdj hu hq (Or.inr ⟨rfl,d.1⟩)) (storedAdj hp hv (Or.inr ⟨rfl,d.1⟩))
    (storedAdj hv hq (Or.inl ⟨rfl,d.2⟩))
  all_goals
    intro eq
    have z := congrArg (fun v : ↥s => pos v.val) eq
    simp only [storedVertexPos,Prod.mk.injEq] at z
    omega

def contact {h w : ℕ} (s : Finset (Fin h × Fin w)) (k : ℤ) (p : ℤ × ℤ) : Prop :=
  ∃ u, stored s u ∧ parity u=0 ∧ u.1%2=k ∧ (p=u ∨ step p u)

theorem contactBlack {h w : ℕ} {s : Finset (Fin h × Fin w)} {k : ℤ} {p : ℤ × ℤ}
    (black : parity p=0) : contact s k p ↔ stored s p ∧ p.1%2=k := by
  constructor
  · rintro ⟨u,hs,col,ty,eq|adj⟩
    · exact eq ▸ ⟨hs,ty⟩
    · simp only [parity,step] at black col adj
      omega
  · exact fun ⟨hp,ty⟩ => ⟨p,hp,black,ty,Or.inl rfl⟩

theorem contactTransfer {h w : ℕ} (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    {p q : ℤ × ℤ} (hq : stored s q) (edge : step p q) (k : ℤ) :
    contact s k p → contact s k q := by
  rintro ⟨u,hu,black,ty,rfl|link⟩
  · exact ⟨p,hu,black,ty,Or.inr (by unfold step at edge ⊢; omega)⟩
  · have eq : q.1%2=u.1%2 := by
      by_contra ne
      apply noDiagonal s hf full hu hq black
      simp only [step] at edge link
      simp only [diagonal]
      omega
    have col : parity q=0 := by
      simp only [parity,step] at black edge link ⊢
      omega
    exact (contactBlack col).mpr ⟨hq,eq.trans ty⟩

theorem contactReach {h w : ℕ} (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    {a b : ↥s} (reach : ((grid h w).induce (↑s : Set _)).Reachable a b) (k : ℤ)
    (first : contact s k (pos a.val)) : contact s k (pos b.val) := by
  have path := (reachable_iff_reflTransGen ..).mp reach
  clear reach
  induction path with
  | refl => exact first
  | @tail v z _ e ih =>
    exact contactTransfer s hf full ((storedAt s z.val).mpr z.property) ((step_pos v.val z.val).mpr e) k ih

theorem uniqueContact {h w : ℕ} (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    {k l : ℤ} {p : ℤ × ℤ} (ka : contact s k p) (la : contact s l p) : k=l := by
  obtain ⟨a,ha,ba,ka,ea⟩ := ka
  obtain ⟨b,hb,bb,lb,eb⟩ := la
  by_contra diff
  apply noDiagonal s hf full ha hb ba
  simp only [parity,step,Prod.ext_iff] at ba bb ea eb
  simp only [diagonal]
  omega

theorem contactCover {h w : ℕ} (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    (size : Nat.card ((grid h w).induce (↑s : Set _)).edgeSet+2=s.card)
    (a b : ↥s) (ca : contact s 0 (pos a.val)) (cb : contact s 1 (pos b.val))
    (p : ℤ × ℤ) (hp : stored s p) : contact s 0 p ∨ contact s 1 p := by
  let H := (grid h w).induce (↑s : Set _)
  have diff : ¬H.Reachable a b := fun e => (by decide : (0:ℤ)≠1)
    (uniqueContact s hf full (contactReach s hf full e 0 ca) cb)
  have sz : Nat.card H.edgeSet+2=Nat.card ↥s := size.trans (Nat.card_eq_finsetCard s).symm
  obtain left|right := twoForestComponents H hf sz diff (storedVertex hp)
  · exact Or.inl (storedVertexPos hp ▸ contactReach s hf full left 0 ca)
  · exact Or.inr (storedVertexPos hp ▸ contactReach s hf full right 1 cb)

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

theorem storedOnFrame {h w : ℕ} (s : Finset (Fin h × Fin w)) (p : Fin h × Fin w)
    (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s) {z : ℤ × ℤ} (insideZ : inside h w z)
    (frameZ : ¬innerSite h w z) (notP : z≠pos p) : stored s z := by
  let a := point z insideZ
  have eq : pos a=z := pos_point .. 
  refine ⟨a,rim a ((boundaryPositive _).mpr ?_) (fun h => notP (eq.symm.trans (congrArg pos h))),eq⟩
  have ip := pos_inside a
  rw [← eq] at frameZ
  simp only [inside,innerSite,pos,endpoint] at ip frameZ ⊢
  omega

theorem frameDiagonals {m n : ℕ} {p : ℤ × ℤ} (ip : inside (2*m+1:ℕ) (2*n+1:ℕ) p)
    (dual : p.1%2=1 ∧ p.2%2=1)
    (near : p.1 ≤ 1 ∨ 2*(m:ℤ)-1 ≤ p.1 ∨ p.2 ≤ 1 ∨ 2*(n:ℤ)-1 ≤ p.2) :
    ∃ u v : ℤ × ℤ, u≠v ∧ diagonal p u ∧ diagonal p v ∧
      inside (2*m+1:ℕ) (2*n+1:ℕ) u ∧ inside (2*m+1:ℕ) (2*n+1:ℕ) v ∧
      ¬innerSite (2*m+1:ℕ) (2*n+1:ℕ) u ∧ ¬innerSite (2*m+1:ℕ) (2*n+1:ℕ) v := by
  obtain ⟨i,j⟩ := p
  simp only [inside] at ip
  change i%2=1 ∧ j%2=1 at dual
  change i ≤ 1 ∨ 2*(m:ℤ)-1 ≤ i ∨ j ≤ 1 ∨ 2*(n:ℤ)-1 ≤ j at near
  rcases near with lo|hi|lo|hi
  · refine ⟨(i-1,j-1),(i-1,j+1),?_⟩
    simp [ne_eq,diagonal,inside,innerSite] <;> omega
  · refine ⟨(i+1,j-1),(i+1,j+1),?_⟩
    simp [ne_eq,diagonal,inside,innerSite] <;> omega
  · refine ⟨(i-1,j-1),(i+1,j-1),?_⟩
    simp [ne_eq,diagonal,inside,innerSite] <;> omega
  · refine ⟨(i-1,j+1),(i+1,j+1),?_⟩
    simp [ne_eq,diagonal,inside,innerSite] <;> omega

theorem dualAway {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    (p : Fin (2*m+1) × Fin (2*n+1)) (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s)
    {z : ℤ × ℤ} (hz : stored s z) (black : parity z=0) (dual : z.1%2=1) :
    1<z.1 ∧ z.1<2*(m:ℤ)-1 ∧ 1<z.2 ∧ z.2<2*(n:ℤ)-1 := by
  have col := black
  unfold parity at col
  by_contra! near
  obtain ⟨a,b,ne,da,db,ia,ib,fa,fb⟩ := frameDiagonals (storedInside hz) ⟨dual,by omega⟩ (by omega)
  by_cases isP : a=pos p
  · exact noDiagonal s hf full hz (storedOnFrame s p rim ib fb (fun e => ne (isP.trans e.symm))) black db
  · exact noDiagonal s hf full hz (storedOnFrame s p rim ia fa isP) black da

theorem frameMidPrimal {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    (p : Fin (2*m+1) × Fin (2*n+1)) (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s)
    (cover : ∀ z, stored s z → contact s 0 z ∨ contact s 1 z)
    {z : ℤ × ℤ} (iz : inside (2*m+1:ℕ) (2*n+1:ℕ) z) (white : parity z=1)
    (near : z.1 ≤ 1 ∨ 2*(m:ℤ)-1 ≤ z.1 ∨ z.2 ≤ 1 ∨ 2*(n:ℤ)-1 ≤ z.2) : contact s 0 z := by
  rcases cover z (full z iz white) with e|⟨q,hq,bq,cq,eq|adj⟩
  · exact e
  · exact False.elim (by rw [eq,bq] at white; contradiction)
  · have far := dualAway s hf full p rim hq bq cq
    simp only [parity,step] at white bq adj
    omega

theorem existsPrimalOnFrame {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Finset (Fin (2*m+1) × Fin (2*n+1))) (p : Fin (2*m+1) × Fin (2*n+1))
    (rim : ∀ x, 0<boundaryCost x → x≠p → x∈s) : ∃ a : ↥s, contact s 0 (pos a.val) := by
  have choose (j : ℤ) (hj : j=0 ∨ j=2*(n:ℤ)) (ne : (0,j)≠pos p) : ∃ a : ↥s, contact s 0 (pos a.val) := by
    have kept := storedOnFrame s p rim (z := (0,j)) (by simp only [inside]; omega)
      (by simp [innerSite]) ne
    refine ⟨storedVertex kept,?_⟩
    rw [storedVertexPos]
    exact (contactBlack (by simp only [parity]; omega)).mpr ⟨kept,rfl⟩
  by_cases eq : ((0,0):ℤ × ℤ)=pos p
  · exact choose (2*n) (Or.inr rfl) (by rw [← eq]; simp; omega)
  · exact choose 0 (Or.inl rfl) eq

end GridForest

open OMA.S_oeis_a398270 SimpleGraph
namespace GridForest

def orient (p e d : ℤ × ℤ) (a b : ℤ) : ℤ × ℤ :=
  (p.1+a*e.1+b*d.1,p.2+a*e.2+b*d.2)

theorem orientStep {p e d : ℤ × ℤ} (orth : axes e d) (a b i j : ℤ) :
    step (orient p e d a b) (orient p e d i j) ↔ step (a,b) (i,j) := by
  rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [orient,step] <;> omega

theorem orientEq {p e d : ℤ × ℤ} (orth : axes e d) (a b i j : ℤ) :
    orient p e d a b=orient p e d i j ↔ a=i ∧ b=j := by
  rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [orient,Prod.ext_iff] <;> omega

theorem orientOnto {p e d : ℤ × ℤ} (orth : axes e d) (q : ℤ × ℤ) :
    ∃ a b, orient p e d a b=q := by
  refine ⟨(q.1-p.1)*e.1+(q.2-p.2)*e.2,(q.1-p.1)*d.1+(q.2-p.2)*d.2,?_⟩
  rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [orient,Prod.ext_iff] <;> omega

theorem orientType {p e d : ℤ × ℤ} (orth : axes e d) (a b : ℤ) (par : a%2=b%2) :
    (orient p e d a b).1%2=(p.1+a)%2 := by
  rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [orient] <;> omega

theorem orientZero (p e d : ℤ × ℤ) : orient p e d 0 0=p := by simp [orient]
theorem orientEast (p e d : ℤ × ℤ) : orient p e d 1 0=p+e := by ext <;> simp [orient]
theorem orientWest (p e d : ℤ × ℤ) : orient p e d (-1) 0=p-e := by ext <;> simp [orient,sub_eq_add_neg]
theorem orientNorth (p e d : ℤ × ℤ) : orient p e d 0 1=p+d := by ext <;> simp [orient]
theorem orientSouth (p e d : ℤ × ℤ) : orient p e d 0 (-1)=p-d := by ext <;> simp [orient,sub_eq_add_neg]

def unitSpoke (a b : ℤ) := (a=1 ∧ b=0) ∨ (a= -1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=0 ∧ b= -1)

instance (a b : ℤ) : Decidable (unitSpoke a b) := by unfold unitSpoke; infer_instance

theorem orientUnit {h w : ℕ} {p e d : ℤ × ℤ} (orth : axes e d) (interior : innerSite h w p)
    (black : parity p=0) {a b : ℤ} (unit : unitSpoke a b) :
    inside h w (orient p e d a b) ∧ parity (orient p e d a b)=1 := by
  simp only [innerSite,parity] at interior black
  rcases unit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [inside,parity,orient] <;> omega

theorem labelledSpokes (hit : ℤ → ℤ → Prop) (mark : ℤ → ℤ → ℤ) (t : ℤ)
    (existsNeighbor : ∀ a b, unitSpoke a b → ∃ i j, step (a,b) (i,j) ∧ hit i j)
    (label : ∀ a b i j, unitSpoke a b → step (a,b) (i,j) → hit i j → (t+i)%2=mark a b)
    (different : mark 1 0≠mark (-1) 0) (north : mark 0 1=mark (-1) 0)
    (south : mark 0 (-1)=mark (-1) 0) :
    ¬hit 0 0 ∧ ¬hit (-2) 0 ∧ hit (-1) 1 ∧ hit (-1) (-1) := by
  have E : unitSpoke 1 0 := by decide +kernel
  have W : unitSpoke (-1) 0 := by decide +kernel
  have N : unitSpoke 0 1 := by decide +kernel
  have S : unitSpoke 0 (-1) := by decide +kernel
  have c0 : ¬hit 0 0 := fun z => different ((label _ _ _ _ E (by decide) z).symm.trans (label _ _ _ _ W (by decide) z))
  have up : ¬hit 1 1 := fun z => different ((label _ _ _ _ E (by decide) z).symm.trans ((label _ _ _ _ N (by decide) z).trans north))
  have down : ¬hit 1 (-1) := fun z => different ((label _ _ _ _ E (by decide) z).symm.trans ((label _ _ _ _ S (by decide) z).trans south))
  have far : hit 2 0 := by
    obtain ⟨i,j,adj,z⟩ := existsNeighbor _ _ E
    have v := (stepCases (1,0) (i,j)).mp adj
    norm_num [Prod.mk.injEq] at v
    grind
  have typeE := label _ _ _ _ E (by decide) far
  have exclude (a b i j : ℤ) (q : unitSpoke a b) (eq : mark a b=mark (-1) 0)
      (ad : step (a,b) (i,j)) (even : i%2=0) : ¬hit i j := by
    intro z
    have col := label _ _ _ _ q ad z
    omega
  refine ⟨c0,exclude _ _ _ _ W rfl (by decide) (by decide),?_,?_⟩
  · obtain ⟨i,j,adj,z⟩ := existsNeighbor _ _ N
    have v := (stepCases (0,1) (i,j)).mp adj
    have no := exclude _ _ 0 2 N north (by decide) (by decide)
    norm_num [Prod.mk.injEq] at v
    grind
  · obtain ⟨i,j,adj,z⟩ := existsNeighbor _ _ S
    have v := (stepCases (0,-1) (i,j)).mp adj
    have no := exclude _ _ 0 (-2) S south (by decide) (by decide)
    norm_num [Prod.mk.injEq] at v
    grind

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def bitType (b : Bool) : ℤ := if b then 0 else 1

theorem bitTypeInj : Function.Injective bitType := by
  intro a b; cases a <;> cases b <;> decide

structure SwapSite {h w : ℕ} (s : Finset (Fin h × Fin w)) where
  p : ℤ × ℤ
  e : ℤ × ℤ
  d : ℤ × ℤ
  orth : axes e d
  insideP : inside h w p
  centers : ¬stored s p ∧ ¬stored s (orient p e d (-2) 0)
  spokes : ∀ i j, unitSpoke i j → stored s (orient p e d i j)
  diagonals : stored s (orient p e d (-1) 1) ∧ stored s (orient p e d (-1) (-1))
  apart : ∀ a b : ↥s, pos a.val=orient p e d 1 0 → pos b.val=orient p e d 0 1 →
    ¬((grid h w).induce (↑s : Set _)).Reachable a b

theorem dualSwapSite {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic) (full : parityFull s)
    (deficit : Nat.card ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).edgeSet+2=s.card)
    (hole : Fin (2*m+1) × Fin (2*n+1)) (rim : ∀ x, 0<boundaryCost x → x≠hole → x∈s)
    {v : ℤ × ℤ} (keep : stored s v) (black : parity v=0) (dual : v.1%2=1) :
    Nonempty (SwapSite s) := by
  classical
  obtain ⟨a,ca⟩ := existsPrimalOnFrame hm hn s hole rim
  have cv : contact s 1 v := (contactBlack black).mpr ⟨keep,dual⟩
  have cover := contactCover s hf full deficit a (storedVertex keep) ca (by rw [storedVertexPos]; exact cv)
  let c (z : ℤ × ℤ) := decide (contact s 0 z)
  have owner (q : ℤ × ℤ) (kq : stored s q) : contact s (bitType (c q)) q := by
    by_cases yes : contact s 0 q
    · simpa [c,bitType,yes] using yes
    · simpa [c,bitType,yes] using (cover q kq).resolve_left yes
  have boundary {z : ℤ × ℤ} := frameMidPrimal s hf full hole rim cover (z := z)
  obtain ⟨p,e,d,interior,col,orth,split⟩ := mixedSpokes (h := (2*m+1:ℕ)) (w := (2*n+1:ℕ)) (by omega) c
    (by
      intro p ip bp rimP u z iu iz eu ez
      have near {q : ℤ × ℤ} (iq : inside (2*m+1:ℕ) (2*n+1:ℕ) q) (adj : step p q) :
          contact s 0 q := by
        apply boundary iq
        · simp only [parity,step] at bp adj ⊢; omega
        · simp only [innerSite,inside,step] at rimP ip adj; omega
      simp [c,near iu eu,near iz ez])
    (by
      intro j hj bound par
      apply decide_eq_true
      apply boundary (by simp only [inside]; omega) par
      omega)
    (by
      let q := (v.1+1,v.2)
      have far := dualAway s hf full hole rim keep black dual
      have iq : inside (2*m+1:ℕ) (2*n+1:ℕ) q := by dsimp [inside,q]; omega
      have wq : parity q=1 := by dsimp [parity,q] at black ⊢; omega
      have edge : step v q := Or.inr ⟨rfl,Or.inl rfl⟩
      have other := contactTransfer s hf full (full q iq wq) edge 1 cv
      have notZero := fun h => (by decide : (0:ℤ)≠1) (uniqueContact s hf full h other)
      exact ⟨q,iq,wq,by simpa only [c,decide_eq_false_iff_not] using notZero⟩)
  let L := orient p e d
  let mark (i j : ℤ) := bitType (c (L i j))
  have units (i j : ℤ) (u : unitSpoke i j) := orientUnit orth interior col u
  have mid (i j : ℤ) (u : unitSpoke i j) : stored s (L i j) := full _ (units _ _ u).1 (units _ _ u).2
  have assigned (a b : ℤ) (unit : unitSpoke a b) := owner _ (mid a b unit)
  have witness (a b : ℤ) (unit : unitSpoke a b) : ∃ i j, step (a,b) (i,j) ∧ stored s (L i j) := by
    obtain ⟨v,kv,bv,_,eq|ad⟩ := assigned a b unit
    · have wh := (units a b unit).2
      change L a b=v at eq
      change parity (L a b)=1 at wh
      rw [eq,bv] at wh
      contradiction
    · obtain ⟨i,j,eq⟩ := orientOnto (p := p) orth v
      rw [← eq] at kv ad
      exact ⟨i,j,(orientStep orth ..).mp ad,kv⟩
  have labels (a b i j : ℤ) (u : unitSpoke a b) (edge : step (a,b) (i,j)) (ki : stored s (L i j)) :
      (p.1+i)%2=mark a b := by
    have edge' := (orientStep (p := p) orth ..).mpr edge
    have wh := (units _ _ u).2
    have bc : parity (L i j)=0 := by
      change parity (orient p e d i j)=0
      simp only [parity,step] at edge' wh ⊢
      omega
    have own : contact s ((L i j).1%2) (L a b) := ⟨L i j,ki,bc,rfl,Or.inr edge'⟩
    have par : i%2=j%2 := by simp only [step,unitSpoke] at edge u; omega
    exact (orientType orth i j par).symm.trans (uniqueContact s hf full own (assigned _ _ u))
  obtain ⟨diff,up,down⟩ := split
  have markedE : mark 1 0≠mark (-1) 0 := by
    simpa only [mark,L,orientEast,orientWest,bitTypeInj.ne_iff] using diff
  have markedN : mark 0 1=mark (-1) 0 := by simpa only [mark,L,orientNorth,orientWest] using congrArg bitType up
  have markedS : mark 0 (-1)=mark (-1) 0 := by simpa only [mark,L,orientSouth,orientWest] using congrArg bitType down
  obtain ⟨cp,cw,top,bottom⟩ := labelledSpokes (fun i j => stored s (L i j)) mark p.1 witness labels markedE markedN markedS
  refine ⟨⟨p,e,d,orth,(by simp only [innerSite] at interior; simp only [inside]; omega),
    ⟨(by simpa only [L,orientZero] using cp),cw⟩,mid,⟨top,bottom⟩,?_⟩⟩
  intro a b ea eb reach
  have oa := assigned 1 0 (by decide)
  have ob := assigned 0 1 (by decide)
  change contact s (mark 1 0) (L 1 0) at oa
  change contact s (mark 0 1) (L 0 1) at ob
  have path := contactReach s hf full reach (mark 1 0) (by rw [ea]; exact oa)
  rw [eb] at path
  exact markedE ((uniqueContact s hf full path ob).trans markedN)

end GridForest

open SimpleGraph Finset
namespace GridForest

theorem forkSwap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (x y : V) (hx : x∉s) (hy : y∈s)
    (hf : (G.induce (↑s : Set _)).IsAcyclic)
    (deficit : Nat.card (G.induce (↑s : Set _)).edgeSet+2=s.card)
    (a b c u v : ↥s) (noneY : ∀ z ∈ ({a.val,b.val,c.val,u.val,v.val} : Finset V), z≠y)
    (ab : a.val≠b.val) (ac : a.val≠c.val) (bc : b.val≠c.val) (uv : u.val≠v.val)
    (nearX : ∀ z ∈ s, G.Adj x z ↔ z=y ∨ z=a.val ∨ z=b.val ∨ z=c.val)
    (nearY : ∀ z ∈ s, G.Adj y z ↔ z=u.val ∨ z=v.val)
    (bu : G.Adj b.val u.val) (cv : G.Adj c.val v.val)
    (apart : ¬(G.induce (↑s : Set _)).Reachable a b) :
    ∃ t : Finset V, (G.induce (↑t : Set _)).IsTree ∧ t.card=s.card := by
  classical
  let K := G.induce (↑(exchanged s x y) : Set _)
  have ay := noneY a.val (by simp)
  have by' := noneY b.val (by simp)
  have cy := noneY c.val (by simp)
  have uy := noneY u.val (by simp)
  have vy := noneY v.val (by simp)
  have leaves (w : ↥s) (nw : w.val≠y) (e : G.Adj x w.val) :
      K.Reachable (newVertex s x y) (exchangeMap x y w) := by
    apply Adj.reachable
    change G.Adj x (exchangeMap x y w).val
    simpa [exchangeMap,nw] using e
  have links (w z : ↥s) (nw : w.val≠y) (nz : z.val≠y) (e : G.Adj w.val z.val) :
      K.Reachable (exchangeMap x y w) (exchangeMap x y z) := by
    apply Adj.reachable
    change G.Adj (exchangeMap x y w).val (exchangeMap x y z).val
    simpa [exchangeMap,nw,nz] using e
  have ra := leaves a ay ((nearX _ a.property).mpr (by tauto))
  have rb := leaves b by' ((nearX _ b.property).mpr (by tauto))
  have rc := leaves c cy ((nearX _ c.property).mpr (by tauto))
  refine ⟨_,treeOfExchange G s x y hx hy hf deficit ?_ a b apart ?_ ra rb⟩
  · have ex : (s.erase y).filter (G.Adj x)={a.val,b.val,c.val} := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨⟨n,mem⟩,adj⟩
        exact ((nearX z mem).mp adj).resolve_left n
      · rintro (rfl|rfl|rfl) <;> simp_all [nearX]
    have ey : (s.erase y).filter (G.Adj y)={u.val,v.val} := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_,mem⟩,adj⟩
        exact (nearY z mem).mp adj
      · rintro (rfl|rfl) <;> simp_all [nearY]
    rw [ex,ey]
    simp [ab,ac,bc,uv]
  · intro z adj
    rcases (nearY z.val z.property).mp adj with eq|eq
    · exact (Subtype.ext eq : z=u) ▸ rb.trans (links b u by' uy bu)
    · exact (Subtype.ext eq : z=v) ▸ rc.trans (links c v cy vy cv)

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

theorem performSwap {h w : ℕ} (s : Finset (Fin h × Fin w)) (site : SwapSite s)
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic)
    (deficit : Nat.card ((grid h w).induce (↑s : Set _)).edgeSet+2=s.card) :
    ∃ t : Finset (Fin h × Fin w), ((grid h w).induce (↑t : Set _)).IsTree ∧ t.card=s.card := by
  classical
  let L := orient site.p site.e site.d
  let x := point site.p site.insideP
  let A := storedVertex (site.spokes 1 0 (by decide))
  let B := storedVertex (site.spokes 0 1 (by decide))
  let C := storedVertex (site.spokes 0 (-1) (by decide))
  let Y := storedVertex (site.spokes (-1) 0 (by decide))
  let U := storedVertex site.diagonals.1
  let V := storedVertex site.diagonals.2
  have px : pos x=L 0 0 := (pos_point ..).trans (orientZero ..).symm
  have pa : pos A.val=L 1 0 := storedVertexPos _
  have pb : pos B.val=L 0 1 := storedVertexPos _
  have pc : pos C.val=L 0 (-1) := storedVertexPos _
  have py : pos Y.val=L (-1) 0 := storedVertexPos _
  have pu : pos U.val=L (-1) 1 := storedVertexPos _
  have pv : pos V.val=L (-1) (-1) := storedVertexPos _
  have it {i j a b : ℤ} : L i j=L a b ↔ i=a ∧ j=b := orientEq site.orth .. 
  have edge {z q : Fin h × Fin w} {i j a b : ℤ} (zv : pos z=L i j) (qv : pos q=L a b) :
      (grid h w).Adj z q ↔ step (i,j) (a,b) := by rw [← step_pos,zv,qv]; exact orientStep site.orth ..
  have ne {z q : Fin h × Fin w} {i j a b : ℤ} (zv : pos z=L i j) (qv : pos q=L a b)
      (different : ¬(i=a ∧ j=b)) : z≠q := fun eq =>
    different (it.mp (zv.symm.trans ((congrArg pos eq).trans qv)))
  have eqAt {z q : Fin h × Fin w} {i j a b : ℤ} (zv : pos z=L i j) (qv : pos q=L a b) :
      z=q ↔ i=a ∧ j=b := by
    rw [← it,← zv,← qv]
    exact pos_inj.eq_iff.symm
  have outside : x∉s := fun hx => site.centers.1 (pos_point site.p site.insideP ▸ (storedAt s x).mpr hx)
  apply forkSwap (grid h w) s x Y.val outside Y.property hf deficit A B C U V
  · intro z mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    exacts [ne pa py (by decide),ne pb py (by decide),ne pc py (by decide),
      ne pu py (by decide),ne pv py (by decide)]
  · exact ne pa pb (by decide)
  · exact ne pa pc (by decide)
  · exact ne pb pc (by decide)
  · exact ne pu pv (by decide)
  · intro z _
    obtain ⟨i,j,zv⟩ := orientOnto (p := site.p) site.orth (pos z)
    rw [edge px zv.symm,eqAt zv.symm py,eqAt zv.symm pa,eqAt zv.symm pb,eqAt zv.symm pc]
    simp only [step]; omega
  · intro z hz
    obtain ⟨i,j,zv⟩ := orientOnto (p := site.p) site.orth (pos z)
    have no (a b : ℤ) (miss : ¬stored s (L a b)) : ¬(i=a ∧ j=b) := by
      intro same
      apply miss
      rw [← it.mpr same]
      change stored s (orient site.p site.e site.d i j)
      rw [zv]
      exact (storedAt s z).mpr hz
    have zero := no 0 0 (by simpa only [L,orientZero] using site.centers.1)
    have far := no (-2) 0 site.centers.2
    rw [edge py zv.symm,eqAt zv.symm pu,eqAt zv.symm pv]
    simp only [step]; omega
  · exact (edge pb pu).mpr (by decide)
  · exact (edge pc pv).mpr (by decide)
  · exact site.apart A B pa pb

end GridForest

open Finset SimpleGraph OMA.S_oeis_a398270
namespace GridForest

def twice (p : ℤ × ℤ) : ℤ × ℤ := (2*p.1,2*p.2)

noncomputable def coarsen {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1))) :
    Finset (Fin (m+1) × Fin (n+1)) := by
  classical
  exact univ.filter (fun p => stored s (twice (pos p)))

theorem coarsenMem {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (p : Fin (m+1) × Fin (n+1)) : p∈coarsen s ↔ stored s (twice (pos p)) := by
  classical
  simp [coarsen]

def emptyDual {h w : ℕ} (s : Finset (Fin h × Fin w)) : Prop :=
  ∀ p, parity p=0 → p.1%2=1 → ¬stored s p

noncomputable def pop {h w : ℕ} (s : Finset (Fin h × Fin w)) (i j : ℕ) : ℕ := by
  classical
  exact if stored s (i,j) then 1 else 0

theorem popSum {h w : ℕ} (s : Finset (Fin h × Fin w)) :
    (∑ i : Fin h, ∑ j : Fin w, pop s i j)=s.card := by
  classical
  rw [← Fintype.sum_prod_type (fun z : Fin h × Fin w => pop s z.1 z.2)]
  have eq (z : Fin h × Fin w) : pop s z.1 z.2=(if z∈s then 1 else 0) := by
    unfold pop
    change (if stored s (pos z) then 1 else 0)=_
    rw [storedAt]
    split_ifs <;> rfl
  simp [eq]

theorem paritySum (w : ℕ) (f : ℕ → ℕ) : (∑ j : Fin (2*w+1), f j)=
    (∑ j : Fin (w+1), f (2*j)) + ∑ j : Fin w, f (2*j+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.mul_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (n := 2*w+1),
      Fin.sum_univ_castSucc (n := w+1),Fin.sum_univ_castSucc (n := w) (f := fun j => f (2*j+1))]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    rw [ih,Nat.mul_succ]
    omega

theorem countWithMidpoints {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (full : parityFull s) (none : emptyDual s) : s.card=(coarsen s).card+(m+1)*n+m*(n+1) := by
  classical
  have ev (i : Fin (m+1)) (j : Fin (n+1)) : pop s (2*i) (2*j)=pop (coarsen s) i j := by
    have left : (((2*i:ℕ):ℤ),((2*j:ℕ):ℤ))=twice (pos (i,j)) := by simp [twice,pos]
    have right := (storedAt (coarsen s) (i,j)).trans (coarsenMem s (i,j))
    by_cases existsSite : stored s (twice (pos (i,j)))
    · have one : pop s (2*i) (2*j)=1 := if_pos (left.symm ▸ existsSite)
      have two : pop (coarsen s) i j=1 := if_pos (right.mpr existsSite)
      exact one.trans two.symm
    · have one : pop s (2*i) (2*j)=0 := if_neg (fun z => existsSite (left ▸ z))
      have two : pop (coarsen s) i j=0 := if_neg (fun z => existsSite (right.mp z))
      exact one.trans two.symm
  have eo (i : Fin (m+1)) (j : Fin n) : pop s (2*i) (2*j+1)=1 := by
    have e := full (((2*i:ℕ):ℤ),((2*j+1:ℕ):ℤ)) (by simp only [inside]; have := i.isLt; have := j.isLt; omega)
      (by simp only [parity]; omega)
    exact if_pos e
  have oe (i : Fin m) (j : Fin (n+1)) : pop s (2*i+1) (2*j)=1 := by
    have e := full (((2*i+1:ℕ):ℤ),((2*j:ℕ):ℤ)) (by simp only [inside]; have := i.isLt; have := j.isLt; omega)
      (by simp only [parity]; omega)
    exact if_pos e
  have oo (i : Fin m) (j : Fin n) : pop s (2*i+1) (2*j+1)=0 := by
    apply if_neg
    exact none _ (by simp only [parity]; omega) (by dsimp; omega)
  have er (i : Fin (m+1)) : (∑ j : Fin (2*n+1), pop s (2*i) j)=
      (∑ j : Fin (n+1), pop (coarsen s) i j)+n := by
    rw [paritySum]
    simp [ev,eo]
  have orow (i : Fin m) : (∑ j : Fin (2*n+1), pop s (2*i+1) j)=n+1 := by
    rw [paritySum]
    simp [oe,oo]
  rw [← popSum s,paritySum m (fun i => ∑ j : Fin (2*n+1), pop s i j)]
  simp only [er,orow,Finset.sum_add_distrib,popSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  simp [Nat.mul_add]

end GridForest

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest

theorem acyclicOfMidpoints {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (hf : H.IsAcyclic) (f : V → W) (inj : Function.Injective f)
    (mid : ∀ a b : V, G.Adj a b → W)
    (legs : ∀ a b (e : G.Adj a b), H.Adj (f a) (mid a b e) ∧ H.Adj (f b) (mid a b e))
    (disj : ∀ a x y (xy : G.Adj x y), f a≠mid x y xy)
    (midEq : ∀ a b x y (ab : G.Adj a b) (xy : G.Adj x y),
      mid a b ab=mid x y xy → s(a,b)=s(x,y)) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b ab
  apply isBridge_iff.mpr
  intro reach
  let m := mid a b ab
  let K := H.deleteEdges {s(f a,m)}
  have destroyed := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hf (legs a b ab).1)
  have preserve (x y : V) (edge : G.Adj x y) (diff : s(x,y)≠s(a,b))
      (z : V) (leg : H.Adj (f z) (mid x y edge)) : K.Adj (f z) (mid x y edge) := by
    refine (deleteEdges_adj ..).mpr ⟨leg,?_⟩
    intro same
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp same) with pos|rev
    · exact diff (midEq x y a b edge ab pos.2)
    · exact disj z a b ab rev.1
  have localStep {u v : V} (e : (G.deleteEdges {s(a,b)}).Adj u v) : K.Reachable (f u) (f v) := by
    obtain ⟨orig,rest⟩ := (deleteEdges_adj ..).mp e
    have diff : s(u,v)≠s(a,b) := fun eq => rest (Set.mem_singleton_iff.mpr eq)
    obtain ⟨eu,ev⟩ := legs u v orig
    exact (preserve u v orig diff u eu).reachable.trans (preserve u v orig diff v ev).reachable.symm
  have lift {u v : V} (r : (G.deleteEdges {s(a,b)}).Reachable u v) : K.Reachable (f u) (f v) := by
    have path := (reachable_iff_reflTransGen ..).mp r
    clear r
    induction path with
    | refl => exact Reachable.refl _
    | tail _ e ih => exact ih.trans (localStep e)
  have last : K.Adj (f b) m := by
    refine (deleteEdges_adj ..).mpr ⟨(legs a b ab).2,?_⟩
    intro same
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp same) with pos|rev
    · exact ab.ne (inj pos.1).symm
    · exact disj b a b ab rev.1
  exact destroyed ((lift reach).trans last.reachable)

theorem midpointData {m n : ℕ} {p q : ℤ × ℤ} (ip : inside (m+1:ℕ) (n+1:ℕ) p)
    (iq : inside (m+1:ℕ) (n+1:ℕ) q) (ad : step p q) :
    inside (2*m+1:ℕ) (2*n+1:ℕ) (p+q) ∧ parity (p+q)=1 ∧ step (twice p) (p+q) ∧ step (twice q) (p+q) := by
  simp only [inside,step] at ip iq ad
  simp only [inside,parity,step,twice,Prod.fst_add,Prod.snd_add]
  omega

theorem coarseForest {m n : ℕ} (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic) (full : parityFull s) :
    ((grid (m+1) (n+1)).induce (↑(coarsen s) : Set _)).IsAcyclic := by
  let V := ↥(coarsen s)
  let G := (grid (m+1) (n+1)).induce (↑(coarsen s) : Set _)
  let H := (grid (2*m+1) (2*n+1)).induce (↑s : Set _)
  let pt (a : V) := pos a.val
  let core (a : V) := storedVertex ((coarsenMem s a.val).mp a.property)
  have cpos (a : V) : pos (core a).val=twice (pt a) := storedVertexPos _
  have pinj : Function.Injective pt := fun _ _ e => Subtype.ext (pos_inj e)
  have edge {a b : V} (e : G.Adj a b) : step (pt a) (pt b) := (step_pos a.val b.val).mpr e
  have data (a b : V) (e : G.Adj a b) := midpointData (pos_inside a.val) (pos_inside b.val) (edge e)
  let mid (a b : V) (e : G.Adj a b) := storedVertex (full _ (data a b e).1 (data a b e).2.1)
  have mpos (a b : V) (e : G.Adj a b) : pos (mid a b e).val=pt a+pt b := storedVertexPos _
  apply acyclicOfMidpoints G H hf core _ mid
  · intro a b e
    obtain ⟨_,_,left,right⟩ := data a b e
    change (grid _ _).Adj (core a).val (mid a b e).val ∧ (grid _ _).Adj (core b).val (mid a b e).val
    simpa only [← step_pos,cpos,mpos] using And.intro left right
  · intro a x y e eq
    have cc := (congrArg (fun v : ↥s => parity (pos v.val)) eq)
    rw [cpos a,mpos x y e,(data x y e).2.1] at cc
    simp only [twice,parity] at cc
    omega
  · intro a b u v ab uv eq
    have same := congrArg (fun v : ↥s => pos v.val) eq
    rw [mpos a b ab,mpos u v uv] at same
    have one := edge ab
    have two := edge uv
    have eq' : (pt a=pt u ∧ pt b=pt v) ∨ (pt a=pt v ∧ pt b=pt u) := by
      simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add] at same ⊢
      simp only [step] at one two
      omega
    apply Sym2.eq_iff.mpr
    exact eq'.imp (And.imp (fun e => pinj e) (fun e => pinj e)) (And.imp (fun e => pinj e) (fun e => pinj e))
  · intro a b eq
    have z := congrArg (fun v : ↥s => pos v.val) eq
    rw [cpos,cpos] at z
    apply pinj
    simp only [twice,Prod.mk.injEq] at z
    exact Prod.ext (by omega) (by omega)

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

theorem treeParent {V : Type*} {G : SimpleGraph V} (tree : G.IsTree) (root x : V) (nx : x≠root) :
    ∃! y, G.Adj x y ∧ G.dist y root<G.dist x root := by
  classical
  obtain ⟨p,hp,plen⟩ := tree.connected.exists_path_of_dist x root
  have nn := Walk.not_nil_of_ne (p := p) nx
  have lengthTail := p.length_tail_add_one nn
  have distTail := dist_le p.tail
  refine ⟨p.snd,⟨p.adj_snd nn,by omega⟩,?_⟩
  rintro y ⟨adj,less⟩
  obtain ⟨q,hq,qlen⟩ := tree.connected.exists_path_of_dist y root
  have out : x∉q.support := by
    intro mem
    have bound := q.length_dropUntil_le_length mem
    have d := dist_le (q.dropUntil x mem)
    omega
  let r : G.Walk x root := .cons adj q
  have rp : r.IsPath := (Walk.cons_isPath_iff ..).mpr ⟨hq,out⟩
  have eq := (tree.existsUnique_path x root).unique rp hp
  simpa [r] using congrArg Walk.snd eq

theorem validFromParent (f : ℤ × ℤ → ℕ) (p : ℤ × ℤ) (hp : 0<f p)
    (diff : ∀ q, step p q → f p≠f q)
    (parent : 1<f p → ∃! q, step p q ∧ 0<f q ∧ f q<f p) : validAt f p := by
  let N := (p.1-1,p.2)
  let S := (p.1+1,p.2)
  let W := (p.1,p.2-1)
  let E := (p.1,p.2+1)
  have n : step p N := (stepCases ..).mpr (Or.inl rfl)
  have s : step p S := (stepCases ..).mpr (Or.inr (Or.inl rfl))
  have w : step p W := (stepCases ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have e : step p E := (stepCases ..).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine Or.inr ⟨diff _ n,diff _ s,diff _ w,diff _ e,?_⟩
  change before (f p) (f N)+before (f p) (f S)+before (f p) (f W)+before (f p) (f E)=_
  by_cases root : f p=1
  · simp (disch := omega) [root,before] <;> omega
  · rw [if_neg root]
    obtain ⟨q,⟨edge,positive,less⟩,only⟩ := parent (by omega)
    have nb : N≠S := by simp [N,S]; omega
    have nw : N≠W := by simp [N,W]
    have ne : N≠E := by simp [N,E]
    have sw : S≠W := by simp [S,W]
    have se : S≠E := by simp [S,E]
    have we : W≠E := by simp [W,E]; omega
    have val (x : ℤ × ℤ) (hx : step p x) : before (f p) (f x)=if x=q then 1 else 0 := by
      by_cases same : x=q
      · simp [same,before,positive,less]
      · have no : ¬(0<f x ∧ f x<f p) := fun h => same (only x ⟨hx,h⟩)
        simp [before,same,no]
    rw [val N n,val S s,val W w,val E e]
    have options : q=N ∨ q=S ∨ q=W ∨ q=E := (stepCases ..).mp edge
    split_ifs <;> grind

noncomputable def rankTreeValue {h w : ℕ} {s : Finset (Fin h × Fin w)} (root : ↥s) (p : ℤ × ℤ) : ℕ := by
  classical
  exact if hp : stored s p then ((grid h w).induce (↑s : Set _)).dist (storedVertex hp) root + 1 else 0

theorem rankTreeKeep {h w : ℕ} {s : Finset (Fin h × Fin w)} (root : ↥s) (p : ℤ × ℤ) :
    0<rankTreeValue root p ↔ stored s p := by
  unfold rankTreeValue
  split <;> simp_all

theorem rankTreeAt {h w : ℕ} {s : Finset (Fin h × Fin w)} (root v : ↥s) :
    rankTreeValue root (pos v.val)=((grid h w).induce (↑s : Set _)).dist v root+1 := by
  have keep := (storedAt s v.val).mpr v.property
  have same : storedVertex keep=v := Subtype.ext (pos_inj (storedVertexPos keep))
  simp only [rankTreeValue,dif_pos keep,same]

theorem ranksOfTree {h w : ℕ} (s : Finset (Fin h × Fin w)) (tree : ((grid h w).induce (↑s : Set _)).IsTree) :
    ∃ r : GridRanks h w, r.kept=s := by
  classical
  let H := (grid h w).induce (↑s : Set _)
  obtain ⟨root⟩ := tree.connected.nonempty
  let f := rankTreeValue root
  have atV (v : ↥s) : f (pos v.val)=H.dist v root+1 := rankTreeAt .. 
  have posV (v : ↥s) : 0<f (pos v.val) := by rw [atV]; omega
  have posInk (p : ℤ × ℤ) : 0<f p ↔ stored s p := rankTreeKeep root p
  have resolve (p : ℤ × ℤ) (hp : 0<f p) : ∃ v : ↥s, pos v.val=p := by
    obtain ⟨v,mem,e⟩ := (posInk p).mp hp
    exact ⟨⟨v,mem⟩,e⟩
  let cap := ∑ v : ↥s, f (pos v.val)
  let F : GridRanks h w := {
    val := f
    cap := cap
    le_cap := by
      intro p
      by_cases nz : 0<f p
      · obtain ⟨v,rfl⟩ := resolve p nz
        exact Finset.single_le_sum (f := fun v : ↥s => f (pos v.val)) (fun v _ => Nat.zero_le _) (Finset.mem_univ _)
      · omega
    bounded := fun p hp => storedInside ((posInk p).mp hp)
    root := pos root.val
    one := by
      intro p
      constructor
      · intro hp
        obtain ⟨v,rfl⟩ := resolve p (by omega)
        rw [atV] at hp
        have z : H.dist v root=0 := by omega
        have eq : v=root := tree.connected.dist_eq_zero_iff.mp z
        exact congrArg (fun z : ↥s => pos z.val) eq
      · rintro rfl
        simp [atV]
    valid := by
      intro p
      by_cases nz : 0<f p
      · obtain ⟨v,rfl⟩ := resolve p nz
        apply validFromParent _ _ nz
        · intro q edge eq
          obtain ⟨z,rfl⟩ := resolve q (by omega)
          have adj : H.Adj v z := (step_pos v.val z.val).mp edge
          have neq := tree.dist_ne_of_adj root adj
          change H.dist root v≠H.dist root z at neq
          rw [show H.dist root v=H.dist v root from SimpleGraph.dist_comm,
            show H.dist root z=H.dist z root from SimpleGraph.dist_comm] at neq
          rw [atV,atV] at eq
          omega
        · intro gt
          have nonroot : v≠root := by rintro rfl; simp [atV] at gt
          obtain ⟨y,⟨adj,smaller⟩,only⟩ := treeParent tree root v nonroot
          change H.dist y root<H.dist v root at smaller
          refine ⟨pos y.val,⟨(step_pos v.val y.val).mpr adj,posV y,by rw [atV,atV]; omega⟩,?_⟩
          rintro q ⟨ed,pq,lt⟩
          obtain ⟨z,rfl⟩ := resolve q pq
          rw [atV,atV] at lt
          have smallerZ : H.dist z root<H.dist v root := by omega
          exact congrArg (fun a : ↥s => pos a.val) (only z ⟨(step_pos v.val z.val).mp ed,smallerZ⟩)
      · exact Or.inl (by omega) }
  refine ⟨F,?_⟩
  ext x
  change x∈univ.filter (fun v => 0<f (pos v)) ↔ _
  simp only [mem_filter,mem_univ,true_and,posInk,storedAt]

end GridForest

open Finset SimpleGraph OMA.S_oeis_a398270
namespace GridForest

theorem ranksStored {h w : ℕ} (r : GridRanks h w) (p : ℤ × ℤ) :
    stored r.kept p ↔ 0<r.val p := by
  constructor
  · rintro ⟨v,kv,rfl⟩
    exact (Finset.mem_filter.mp kv).2
  · intro hp
    let v := point p (r.bounded p hp)
    have eq : pos v=p := pos_point ..
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hp⟩,eq⟩

def idealProp {h w : ℕ} (r : GridRanks h w) (p : ℤ × ℤ) : Prop :=
  parity p=1 ∨ (p.1%2=0 ∧ p.2%2=0 ∧ 0<r.val (p.1/2,p.2/2))

instance {h w : ℕ} (r : GridRanks h w) (p : ℤ × ℤ) : Decidable (idealProp r p) := by
  unfold idealProp
  infer_instance

def ideal {m n : ℕ} (r : GridRanks (m+1) (n+1)) : Finset (Fin (2*m+1) × Fin (2*n+1)) :=
  univ.filter (fun v => idealProp r (pos v))

theorem idealMem {m n : ℕ} (r : GridRanks (m+1) (n+1)) (v : Fin (2*m+1) × Fin (2*n+1)) :
    v∈ideal r ↔ idealProp r (pos v) := by simp [ideal,idealProp]

theorem idealStored {m n : ℕ} (r : GridRanks (m+1) (n+1)) (p : ℤ × ℤ) :
    stored (ideal r) p ↔ inside (2*m+1:ℕ) (2*n+1:ℕ) p ∧ idealProp r p := by
  constructor
  · rintro ⟨v,kv,rfl⟩
    exact ⟨pos_inside v,(idealMem r v).mp kv⟩
  · rintro ⟨ip,kp⟩
    refine ⟨point p ip,(idealMem r _).mpr ?_,pos_point ..⟩
    simpa only [pos_point] using kp

theorem idealFull {m n : ℕ} (r : GridRanks (m+1) (n+1)) : parityFull (ideal r) :=
  fun p ip white => (idealStored r p).mpr ⟨ip,Or.inl white⟩

theorem idealEmptyDual {m n : ℕ} (r : GridRanks (m+1) (n+1)) : emptyDual (ideal r) := by
  intro p black odd k
  have kp := ((idealStored r p).mp k).2
  unfold idealProp at kp
  omega

theorem coarsenIdeal {m n : ℕ} (r : GridRanks (m+1) (n+1)) : coarsen (ideal r)=r.kept := by
  ext v
  rw [coarsenMem,idealStored]
  have q := pos_inside v
  have ip : inside (2*m+1:ℕ) (2*n+1:ℕ) (twice (pos v)) := by
    simp only [inside,twice] at q ⊢; omega
  rw [and_iff_right ip]
  change idealProp r (twice (pos v)) ↔ v∈univ.filter (fun v => 0<r.val (pos v))
  simp [idealProp,twice,parity]

theorem idealSize {m n : ℕ} (r : GridRanks (m+1) (n+1)) :
    (ideal r).card=r.kept.card+(m+1)*n+m*(n+1) := by
  rw [countWithMidpoints _ (idealFull r) (idealEmptyDual r),coarsenIdeal]

theorem doubleSubIdeal {m n : ℕ} (r : GridRanks (m+1) (n+1)) : r.double.kept ⊆ ideal r := by
  intro v mem
  apply (idealMem ..).mpr
  have val := (Finset.mem_filter.mp mem).2
  change 0<doubleValue r (pos v) at val
  unfold idealProp
  by_cases white : parity (pos v)=1
  · exact Or.inl white
  right
  have col := white
  unfold parity at col
  unfold doubleValue at val
  split_ifs at val <;> simp only [coreRank] at val <;> omega

theorem missingMid {m n : ℕ} (r : GridRanks (m+1) (n+1)) {p : ℤ × ℤ}
    (ip : stored (ideal r) p) (absent : ¬stored r.double.kept p) :
    ∃ a b : ℤ × ℤ, inside (m+1:ℕ) (n+1:ℕ) a ∧ inside (m+1:ℕ) (n+1:ℕ) b ∧ step a b ∧
      r.val a=0 ∧ r.val b=0 ∧ a+b=p := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,rfl|rfl⟩ := parityPair i <;> obtain ⟨b,rfl|rfl⟩ := parityPair j
  · have good := ((idealStored ..).mp ip).2
    have bad := (ranksStored r.double _).not.mp absent
    change ¬0<doubleValue r (2*a,2*b) at bad
    rw [double00] at bad
    simp [idealProp,parity] at good
    unfold coreRank at bad
    omega
  · refine ⟨(a,b),(a,b+1),?_,?_,Or.inl ⟨rfl,Or.inl rfl⟩,?_⟩
    all_goals
      have h := storedInside ip
      simp only [inside] at h
    · simp only [inside]; omega
    · simp only [inside]; omega
    · have bad := (ranksStored r.double _).not.mp absent
      change ¬0<doubleValue r (2*a,2*b+1) at bad
      rw [double01,inLink,if_pos (by simp only [inside]; omega)] at bad
      unfold midRank at bad
      simp only [Prod.mk_add_mk,Prod.mk.injEq]
      split_ifs at bad <;> omega
  · refine ⟨(a,b),(a+1,b),?_,?_,Or.inr ⟨rfl,Or.inl rfl⟩,?_⟩
    all_goals
      have h := storedInside ip
      simp only [inside] at h
    · simp only [inside]; omega
    · simp only [inside]; omega
    · have bad := (ranksStored r.double _).not.mp absent
      change ¬0<doubleValue r (2*a+1,2*b) at bad
      rw [double10,inLink,if_pos (by simp only [inside]; omega)] at bad
      unfold midRank at bad
      simp only [Prod.mk_add_mk,Prod.mk.injEq]
      split_ifs at bad <;> omega
  · exact False.elim ((idealEmptyDual r _ (by simp [parity]; omega) (by dsimp; omega)) ip)

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

def holePair {h w : ℕ} (r : GridRanks h w) (a b : ℤ × ℤ) : Prop :=
  inside h w a ∧ inside h w b ∧ step a b ∧ r.val a=0 ∧ r.val b=0

def uniquePairSum {h w : ℕ} (r : GridRanks h w) : Prop :=
  ∀ a b u v, holePair r a b → holePair r u v → a+b=u+v

theorem oneEdgeSum {h w : ℕ} (r : GridRanks h w)
    (few : Nat.card ((grid h w).induce (↑r.keptᶜ : Set _)).edgeSet ≤ 1) : uniquePairSum r := by
  classical
  let H := (grid h w).induce (↑r.keptᶜ : Set _)
  let : Subsingleton H.edgeSet := Finite.card_le_one_iff_subsingleton.mp few
  let pt (a : ℤ × ℤ) (ip : inside h w a) (zero : r.val a=0) : ↥r.keptᶜ :=
    ⟨point a ip,mem_compl.mpr (by
      intro bad
      have e := (Finset.mem_filter.mp bad).2
      change 0<r.val (pos (point a ip)) at e
      rw [pos_point,zero] at e
      omega)⟩
  have posPt (a : ℤ × ℤ) (ip : inside h w a) (zero : r.val a=0) : pos (pt a ip zero).val=a := pos_point a ip
  intro a b u v ab uv
  obtain ⟨ia,ib,ad,za,zb⟩ := ab
  obtain ⟨iu,iv,ud,zu,zv⟩ := uv
  let p := pt a ia za
  let q := pt b ib zb
  let t := pt u iu zu
  let z := pt v iv zv
  have ep : H.Adj p q := (step_pos p.val q.val).mp (by simpa only [p,q,posPt] using ad)
  have et : H.Adj t z := (step_pos t.val z.val).mp (by simpa only [t,z,posPt] using ud)
  have eq := congrArg Subtype.val (Subsingleton.elim (⟨s(p,q),ep⟩ : H.edgeSet) (⟨s(t,z),et⟩ : H.edgeSet))
  rcases Sym2.eq_iff.mp eq with ⟨e,f⟩|⟨e,f⟩
  all_goals
    have one := congrArg (fun x : ↥r.keptᶜ => pos x.val) e
    have two := congrArg (fun x : ↥r.keptᶜ => pos x.val) f
    simp only [p,q,t,z,posPt] at one two
    simp [one,two,add_comm]

theorem missingIsolated {m n : ℕ} (r : GridRanks (m+1) (n+1)) {a b z : ℤ × ℤ}
    (pair : holePair r a b) (near : step (a+b) z) : ¬stored (ideal r) z := by
  rintro kept
  have iz := ((idealStored ..).mp kept).2
  obtain ⟨ia,ib,ab,za,zb⟩ := pair
  have wh := (midpointData ia ib ab).2.1
  have black : parity z=0 := by simp only [step,parity] at near wh ⊢; omega
  rcases iz with falseWhite|⟨zx,zy,nz⟩
  · omega
  have eq : (z.1/2,z.2/2)=a ∨ (z.1/2,z.2/2)=b := by
    simp only [step,Prod.fst_add,Prod.snd_add] at ab near
    simp only [Prod.ext_iff]
    omega
  rcases eq with onA|onB
  · rw [onA,za] at nz; omega
  · rw [onB,zb] at nz; omega

theorem onlyMissing {m n : ℕ} (r : GridRanks (m+1) (n+1)) (one : uniquePairSum r)
    (v : Fin (2*m+1) × Fin (2*n+1)) (iv : v∈ideal r) (dv : v∉r.double.kept) :
    ideal r=insert v r.double.kept := by
  have diff (x : Fin (2*m+1) × Fin (2*n+1)) (h₁ : x∈ideal r) (h₂ : x∉r.double.kept) :
      ∃ a b, holePair r a b ∧ a+b=pos x := by
    obtain ⟨a,b,ia,ib,ed,za,zb,sum⟩ := missingMid r ((storedAt _ _).mpr h₁) ((storedAt _ _).not.mpr h₂)
    exact ⟨a,b,⟨ia,ib,ed,za,zb⟩,sum⟩
  obtain ⟨a,b,ab,old⟩ := diff v iv dv
  ext x
  constructor
  · intro ix
    by_cases inD : x∈r.double.kept
    · exact mem_insert_of_mem inD
    · obtain ⟨u,z,uz,eq⟩ := diff x ix inD
      exact mem_insert.mpr (Or.inl (pos_inj (eq.symm.trans ((one u z a b uz ab).trans old))))
  · rintro h
    rcases mem_insert.mp h with rfl|ex
    · exact iv
    · exact doubleSubIdeal r ex

theorem isolatedReach {V : Type*} {G : SimpleGraph V} {a b : V} (no : ∀ c, ¬G.Adj a c) :
    G.Reachable a b → a=b := by
  intro reach
  have path := (reachable_iff_reflTransGen ..).mp reach
  clear reach
  induction path with
  | refl => rfl
  | tail _ e ih => exact (no _ (ih ▸ e)).elim

theorem idealIsolatedForest {m n : ℕ} (r : GridRanks (m+1) (n+1))
    (v : Fin (2*m+1) × Fin (2*n+1)) (dv : v∉r.double.kept) (eq : ideal r=insert v r.double.kept)
    (no : ∀ z ∈ ideal r, ¬(grid _ _).Adj v z) :
    ((grid (2*m+1) (2*n+1)).induce (↑(ideal r) : Set _)).IsAcyclic ∧
      Nat.card ((grid (2*m+1) (2*n+1)).induce (↑(ideal r) : Set _)).edgeSet+2=(ideal r).card := by
  classical
  let I := ideal r
  have old {x y : ↥I} (adj : (grid _ _).Adj x.val y.val) : 0<r.double.val (pos x.val) := by
    have nx : x.val≠v := fun e => no y.val y.property (e ▸ adj)
    have k := x.property
    change x.val∈ideal r at k
    rw [eq] at k
    exact (Finset.mem_filter.mp ((mem_insert.mp k).resolve_left nx)).2
  constructor
  · apply acyclicOfEarlier _ (fun x : ↥I => r.double.val (pos x.val))
    intro x y z xy xz ly lz
    have a := uniqueBefore _ _ (old xy) (r.double.valid (pos x.val)) ((step_pos x.val y.val).mpr xy)
      ((step_pos x.val z.val).mpr xz) (old xy.symm) (old xz.symm) ly lz
    exact Subtype.ext (pos_inj a)
  · have count := insertEdgeCount (grid _ _) r.double.kept v dv
    have empty : r.double.kept.filter ((grid _ _).Adj v)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x mem
      obtain ⟨k,e⟩ := mem_filter.mp mem
      exact no x (doubleSubIdeal r k) e
    simp only [empty,card_empty,Nat.add_zero] at count
    rw [← eq] at count
    have size := (isTree_iff_connected_and_card.mp r.double.keptTree).2.trans (Nat.card_eq_finsetCard r.double.kept)
    rw [count,eq,card_insert_of_notMem dv,← size]

end GridForest

open SimpleGraph Finset OMA.S_oeis_a398270
namespace GridForest

theorem chooseInward {q : ℕ} (hq : 0 < q) {i : ℤ} (lo : 0 ≤ i) (hi : i<(q+1:ℕ)) :
    ∃ t : ℤ, (t=1 ∨ t= -1) ∧ 0 ≤ i-t ∧ i-t<(q+1:ℕ) := by
  by_cases zero : i=0
  · exact ⟨-1,Or.inr rfl,by omega,by omega⟩
  · exact ⟨1,Or.inl rfl,by omega,by omega⟩

theorem chooseFace {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a b : ℤ × ℤ}
    (ia : inside (m+1:ℕ) (n+1:ℕ) a) (ib : inside (m+1:ℕ) (n+1:ℕ) b) (ab : step a b) :
    ∃ e d : ℤ × ℤ, axes e d ∧ d=b-a ∧ inside (m+1:ℕ) (n+1:ℕ) (a-e) ∧ inside (m+1:ℕ) (n+1:ℕ) (b-e) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rcases ab with ⟨row,horiz⟩|⟨col,vert⟩
  · obtain ⟨v,dir,lo,hi⟩ := chooseInward hm ia.1 ia.2.1
    refine ⟨(v,0),(0,l-j),Or.inl ⟨?_,?_⟩,?_,?_,?_⟩
    · rcases dir with rfl|rfl <;> simp
    · simp [Prod.ext_iff] <;> dsimp at horiz <;> omega
    · simp [Prod.ext_iff] <;> dsimp at row <;> omega
    · exact ⟨lo,hi,by simpa using ia.2.2.1,by simpa using ia.2.2.2⟩
    · dsimp at row
      simpa [← row,inside] using (show inside (m+1:ℕ) (n+1:ℕ) (i-v,l) from ⟨lo,hi,ib.2.2⟩)
  · obtain ⟨v,dir,lo,hi⟩ := chooseInward hn ia.2.2.1 ia.2.2.2
    refine ⟨(0,v),(k-i,0),Or.inr ⟨?_,?_⟩,?_,?_,?_⟩
    · rcases dir with rfl|rfl <;> simp
    · simp [Prod.ext_iff] <;> dsimp at vert <;> omega
    · simp [Prod.ext_iff] <;> dsimp at col <;> omega
    · exact ⟨by simpa using ia.1,by simpa using ia.2.1,lo,hi⟩
    · dsimp at col
      simpa [← col,inside] using (show inside (m+1:ℕ) (n+1:ℕ) (k,j-v) from ⟨ib.1,ib.2.1,lo,hi⟩)

theorem facePosition {m n : ℕ} {a b e d : ℤ × ℤ} (orth : axes e d) (dir : d=b-a)
    (ia : inside (m+1:ℕ) (n+1:ℕ) a) (ib : inside (m+1:ℕ) (n+1:ℕ) b)
    (ua : inside (m+1:ℕ) (n+1:ℕ) (a-e)) (ub : inside (m+1:ℕ) (n+1:ℕ) (b-e)) :
    innerSite (2*m+1:ℕ) (2*n+1:ℕ) (a+b-e) ∧ (a+b-e).1%2=1 ∧ (a+b-e).2%2=1 ∧
      (orient (a+b-e) e d (-2) 0).1%2=1 ∧ (orient (a+b-e) e d (-2) 0).2%2=1 ∧
      step a (a-e) ∧ step b (b-e) ∧ a-e≠b ∧ b-e≠a := by
  rcases orth with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
    simp [inside,Prod.ext_iff,ne_eq,innerSite,orient,step] at * <;> omega

theorem idealRepair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : GridRanks (m+1) (n+1))
    (few : Nat.card ((grid (m+1) (n+1)).induce (↑r.keptᶜ : Set _)).edgeSet ≤ 1) :
    ∃ t : Finset (Fin (2*m+1) × Fin (2*n+1)), ((grid (2*m+1) (2*n+1)).induce (↑t : Set _)).IsTree ∧
      t.card=r.kept.card+(m+1)*n+m*(n+1) := by
  classical
  by_cases same : ideal r=r.double.kept
  · exact ⟨_,r.double.keptTree,same ▸ idealSize r⟩
  have extra : ¬ideal r ⊆ r.double.kept := fun sub => same (Finset.Subset.antisymm sub (doubleSubIdeal r))
  obtain ⟨q,iq,dq⟩ := Finset.not_subset.mp extra
  obtain ⟨a,b,ia,ib,ab,za,zb,zq⟩ := missingMid r ((storedAt _ _).mpr iq) ((storedAt _ _).not.mpr dq)
  have pair : holePair r a b := ⟨ia,ib,ab,za,zb⟩
  have one := oneEdgeSum r few
  have no (v) (iv : v∈ideal r) : ¬(grid _ _).Adj q v := by
    intro h
    exact missingIsolated r pair (zq.symm ▸ (step_pos q v).mpr h) ((storedAt _ _).mpr iv)
  obtain ⟨forest,deficit⟩ := idealIsolatedForest r q dq (onlyMissing r one q iq dq) no
  obtain ⟨e,d,orth,dir,ua,ub⟩ := chooseFace hm hn ia ib ab
  let p := a+b-e
  let L := orient p e d
  obtain ⟨interior,px,py,fx,fy,ae,be,ane,bne⟩ := facePosition orth dir ia ib ua ub
  have black : parity p=0 := by change ((a+b-e).1+(a+b-e).2)%2=0; omega
  have first : L 1 0=a+b := by rw [show L 1 0=p+e from orientEast ..]; dsimp [p]; abel
  have cornerA : L (-1) (-1)=twice (a-e) := by
    ext <;> simp [L,p,orient,twice,dir] <;> ring
  have cornerB : L (-1) 1=twice (b-e) := by
    ext <;> simp [L,p,orient,twice,dir] <;> ring
  have ia' : 0<r.val (a-e) := by
    by_contra! z
    have eq := one a (a-e) a b ⟨ia,ua,ae,za,by omega⟩ pair
    exact ane (add_left_cancel eq)
  have ib' : 0<r.val (b-e) := by
    by_contra! z
    have eq := one b (b-e) a b ⟨ib,ub,be,zb,by omega⟩ pair
    rw [add_comm a b] at eq
    exact bne (add_left_cancel eq)
  have core {z : ℤ × ℤ} (iz : inside (m+1:ℕ) (n+1:ℕ) z) (positive : 0<r.val z) :
      stored (ideal r) (twice z) := by
    apply (idealStored ..).mpr
    refine ⟨by simp only [inside,twice] at iz ⊢; omega,Or.inr ?_⟩
    simpa [twice] using positive
  have site : SwapSite (ideal r) := {
    p := p, e := e, d := d, orth := orth
    insideP := by simp only [innerSite] at interior; simp only [inside,p]; omega
    centers := ⟨idealEmptyDual r p black px,idealEmptyDual r (orient (a+b-e) e d (-2) 0) (by unfold parity; omega) fx⟩
    spokes := fun i j unit => (idealFull r _ (orientUnit orth interior black unit).1 (orientUnit orth interior black unit).2)
    diagonals := ⟨by change stored (ideal r) (L (-1) 1); rw [cornerB]; exact core ub ib',
      by change stored (ideal r) (L (-1) (-1)); rw [cornerA]; exact core ua ia'⟩
    apart := by
      intro u v eu ev path
      have eq : u.val=q := pos_inj (eu.trans (first.trans zq))
      have sv := isolatedReach (a := u) (b := v) (G := (grid _ _).induce (↑(ideal r) : Set _))
        (fun t h => no t.val t.property (eq ▸ h)) path
      have coords := eu.symm.trans ((congrArg (fun k : ↥(ideal r) => pos k.val) sv).trans ev)
      exact (by decide : ¬((1:ℤ)=0 ∧ (0:ℤ)=1)) ((orientEq orth ..).mp coords) }
  obtain ⟨t,tree,card⟩ := performSwap (ideal r) site forest deficit
  exact ⟨t,tree,card.trans (idealSize r)⟩

end GridForest

open SimpleGraph OMA.S_oeis_a398270 Finset
namespace GridForest

abbrev Good (h w : ℕ) : Prop :=
  ∃ t : Finset (Fin h × Fin w), ((grid h w).induce (↑t : Set _)).IsTree ∧
    ∀ u : Finset (Fin h × Fin w), ((grid h w).induce (↑u : Set _)).IsAcyclic → u.card ≤ t.card

theorem transposeGood {h w : ℕ} (g : Good h w) : Good w h :=
  optimalMap (boxProdComm (pathGraph h) (pathGraph w)) g

theorem costPositive {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (s : Finset (Fin h × Fin w))
    (hf : ((grid h w).induce (↑s : Set _)).IsAcyclic) : 1 ≤ ∑ v ∈ sᶜ, boundaryCost v := by
  obtain ⟨h,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ k,w=k+2 := ⟨w-2,by omega⟩
  exact boundarySumPositive h w s hf

theorem coarseBranch {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic) (full : parityFull s) (none : emptyDual s)
    (sharp : 3*sᶜ.card=(2*m)*(2*n)+2) (rec : Good (m+1) (n+1)) :
    ∃ t : Finset (Fin (2*m+1) × Fin (2*n+1)), ((grid (2*m+1) (2*n+1)).induce (↑t : Set _)).IsTree ∧ s.card ≤ t.card := by
  obtain ⟨u,tree,best⟩ := rec
  have bound := best (coarsen s) (coarseForest s hf full)
  have sc := countWithMidpoints s full none
  have c1 := card_add_card_compl s
  have c2 := card_add_card_compl u
  simp only [Fintype.card_prod,Fintype.card_fin] at c1 c2
  have inequality : 3*uᶜ.card ≤ m*n+2 := by nlinarith only [c1,c2,sc,sharp,bound]
  have eq := gridEuler m n u
  have ut := (isTree_iff_connected_and_card.mp tree).2.trans (Nat.card_eq_finsetCard u)
  have low := costPositive (by omega : 2 ≤ m+1) (by omega : 2 ≤ n+1) u tree.isAcyclic
  have few : Nat.card ((grid (m+1) (n+1)).induce (↑uᶜ : Set _)).edgeSet ≤ 1 := by omega
  obtain ⟨r,kr⟩ := ranksOfTree u tree
  obtain ⟨t,ht,sz⟩ := idealRepair hm hn r (by rw [kr]; exact few)
  rw [kr] at sz
  exact ⟨t,ht,by omega⟩

theorem oddSharp {m n : ℕ} (hm : 4 ≤ 2*m+1) (hn : 4 ≤ 2*n+1)
    (s : Finset (Fin (2*m+1) × Fin (2*n+1)))
    (hf : ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).IsAcyclic)
    (sharp : 3*sᶜ.card=(2*m)*(2*n)+2)
    (rimCost : (∑ v ∈ sᶜ, boundaryCost v)=1)
    (noEdges : Nat.card ((grid (2*m+1) (2*n+1)).induce (↑sᶜ : Set _)).edgeSet=0)
    (size : Nat.card ((grid (2*m+1) (2*n+1)).induce (↑s : Set _)).edgeSet+2=s.card)
    (rec : Good (m+1) (n+1)) :
    ∃ t : Finset (Fin (2*m+1) × Fin (2*n+1)), ((grid (2*m+1) (2*n+1)).induce (↑t : Set _)).IsTree ∧ s.card ≤ t.card := by
  classical
  have boundary : ∃ p ∉ s, 0<boundaryCost p := by
    by_contra! no
    have z : (∑ v ∈ sᶜ, boundaryCost v)=0 := Finset.sum_eq_zero (fun v mem => Nat.eq_zero_of_le_zero (no v (mem_compl.mp mem)))
    omega
  obtain ⟨p,rim⟩ := uniqueBoundary s rimCost boundary
  have retained := allMidpointsOfSharp hm hn s hf (holesIndependent _ s noEdges) p rim
  have full : parityFull s := by
    intro q iq parityQ
    let a := point q iq
    have eq : pos a=q := pos_point ..
    exact ⟨a,retained a (eq.symm ▸ parityQ),eq⟩
  by_cases none : emptyDual s
  · exact coarseBranch (by omega) (by omega) s hf full none sharp rec
  unfold emptyDual at none
  push Not at none
  obtain ⟨v,black,dual,keep⟩ := none
  obtain ⟨site⟩ := dualSwapSite (by omega) (by omega) s hf full size p rim keep black dual
  obtain ⟨t,tree,eq⟩ := performSwap s site hf size
  exact ⟨t,tree,eq.symm.le⟩

theorem optimalViaSharp {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (r : GridRanks h w)
    (sep : separated r) (cap : frame r ≤ 5)
    (solve : ∀ s : Finset (Fin h × Fin w), ((grid h w).induce (↑s : Set _)).IsAcyclic →
      3*sᶜ.card=(h-1)*(w-1)+2 → (∑ v ∈ sᶜ, boundaryCost v)=1 →
      Nat.card ((grid h w).induce (↑sᶜ : Set _)).edgeSet=0 →
      Nat.card ((grid h w).induce (↑s : Set _)).edgeSet+2=s.card →
      ∃ t : Finset (Fin h × Fin w), ((grid h w).induce (↑t : Set _)).IsTree ∧ s.card ≤ t.card) :
    Good h w := by
  classical
  obtain ⟨h,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ k,w=k+2 := ⟨w-2,by omega⟩
  let G := grid (h+2) (w+2)
  let candidates := univ.filter fun u : Finset (Fin (h+2) × Fin (w+2)) => (G.induce (↑u : Set _)).IsAcyclic
  have mem (u) : u∈candidates ↔ (G.induce (↑u : Set _)).IsAcyclic := by simp [candidates]
  obtain ⟨s,hs,best⟩ := candidates.exists_max_image Finset.card ⟨r.kept,(mem _).mpr r.keptTree.isAcyclic⟩
  by_cases smaller : s.card ≤ r.kept.card
  · exact ⟨r.kept,r.keptTree,fun u hu => (best u ((mem _).mpr hu)).trans smaller⟩
  have ac := (mem s).mp hs
  by_cases tree : (G.induce (↑s : Set _)).IsTree
  · exact ⟨s,tree,fun u hu => best _ ((mem _).mpr hu)⟩
  have edge := (isTree_iff_connected_and_card.mp r.keptTree).2.trans (Nat.card_eq_finsetCard r.kept)
  have count := gridEuler (h+1) (w+1) r.kept
  rw [noDeletedEdges r sep,frameEq (by omega) (by omega)] at count
  have size1 := card_add_card_compl s
  have size2 := card_add_card_compl r.kept
  have numerics {k l e a u v N b : ℕ} (eq : 3*k+e+1=a+u+b+0) (ed : e+1=u)
      (hi : b ≤ 5) (old : u+k=N) (newer : v+l=N) (more : ¬v ≤ u) : 3*l ≤ a+2 := by omega
  have sharp : 3*sᶜ.card ≤ (h+1)*(w+1)+2 := numerics count edge cap size2 size1 smaller
  obtain ⟨critical,rim,zero,sz⟩ := sharpDisconnected h w s (card_pos.mp (by omega)) ac tree sharp
  obtain ⟨t,ht,st⟩ := solve s ac (by simpa using critical) rim zero sz
  exact ⟨t,ht,fun u hu => (best u ((mem _).mpr hu)).trans st⟩

theorem oddFromCoarse {m n : ℕ} (hm : 6 ≤ 2*m+1) (hn : 6 ≤ 2*n+1) (rec : Good (m+1) (n+1)) :
    Good (2*m+1) (2*n+1) := by
  obtain ⟨r,sep,b⟩ := allBudget _ _ hm hn
  apply optimalViaSharp (by omega) (by omega) r sep (b.trans (by dsimp [defectLimit]; split_ifs <;> decide))
  intro s hf sharp rim zero sz
  exact oddSharp (by omega) (by omega) s hf (by simpa using sharp) rim zero sz rec

theorem fullFromThin
    (width3 : ∀ w, 0 < w → Good 3 w) (width5 : ∀ w, 0 < w → Good 5 w)
    (h w : ℕ) (hh : 0 < h) (hw : 0 < w) : Good h w := by
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    by_cases a : h=1 ∨ w=1
    · exact oneSide h w hh hw a
    by_cases b : h=2 ∨ w=2
    · exact twoSides h w hh hw b
    by_cases d : h=3
    · subst h; exact width3 w hw
    by_cases d' : w=3
    · subst w; exact transposeGood (width3 h hh)
    by_cases e : h=5
    · subst h; exact width5 w hw
    by_cases e' : w=5
    · subst w; exact transposeGood (width5 h hh)
    by_cases ph : h%2=0
    · exact officialEvenFamily h w (by omega) (by omega) e' ph
    by_cases pw : w%2=0
    · exact transposeGood (officialEvenFamily w h (by omega) (by omega) e pw)
    obtain ⟨x,hx⟩ : ∃ x, h=2*x+1 := ⟨h/2,by omega⟩
    obtain ⟨y,hy⟩ : ∃ y, w=2*y+1 := ⟨w/2,by omega⟩
    rw [hx,hy]
    exact oddFromCoarse (by omega) (by omega) (ih (x+1) (by omega) (y+1) (by omega) (by omega))

end GridForest

open SimpleGraph
namespace GridForest
namespace Scan

def prefixGraph {V : Type*} (G : SimpleGraph V) (idx : V → ℤ) (k : ℤ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ idx a<k ∧ idx b<k
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

def linked {V : Type*} (G : SimpleGraph V) (idx : V → ℤ) (k i j : ℤ) :=
  ∃ a b, idx a=i ∧ idx b=j ∧ (prefixGraph G idx k).Reachable a b

theorem linkSymm {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} {k i j : ℤ} :
    linked G idx k i j → linked G idx k j i := by
  rintro ⟨a,b,ea,eb,path⟩
  exact ⟨b,a,eb,ea,path.symm⟩

theorem linkTrans {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} (inj : Function.Injective idx) {k i j l : ℤ} :
    linked G idx k i j → linked G idx k j l → linked G idx k i l := by
  rintro ⟨a,b,ea,eb,path⟩ ⟨c,d,ec,ed,rest⟩
  have same : b=c := inj (eb.trans ec.symm)
  subst c
  exact ⟨a,d,ea,ed,path.trans rest⟩

theorem linkGrow {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} {k i j : ℤ} :
    linked G idx k i j → linked G idx (k+1) i j := by
  rintro ⟨a,b,ea,eb,path⟩
  have le : prefixGraph G idx k ≤ prefixGraph G idx (k+1) :=
    fun _ _ old => ⟨old.1,by have := old.2.1; omega,by have := old.2.2; omega⟩
  exact ⟨a,b,ea,eb,path.mono le⟩

theorem linkJoin {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} {k i j : ℤ} {x : V}
    (newx : idx x=k) (before : j<k) (adj : ∀ y, idx y=j → G.Adj x y) :
    linked G idx k i j → linked G idx (k+1) i k := by
  rintro ⟨a,b,ea,eb,path⟩
  have le : prefixGraph G idx k ≤ prefixGraph G idx (k+1) :=
    fun _ _ old => ⟨old.1,by have := old.2.1; omega,by have := old.2.2; omega⟩
  have grow := path.mono le
  have edge : (prefixGraph G idx (k+1)).Adj b x := ⟨(adj b eb).symm,by omega,by omega⟩
  exact ⟨a,x,ea,newx,grow.trans edge.reachable⟩

theorem noLink {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} (hf : G.IsAcyclic)
    {k i j : ℤ} {x : V} (newx : idx x=k) (distinct : i≠j)
    (left : ∀ a, idx a=i → G.Adj x a) (up : ∀ b, idx b=j → G.Adj x b) :
    ¬linked G idx k i j := by
  rintro ⟨a,b,ea,eb,path⟩
  have xa := left a ea
  have xb := up b eb
  have cut := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hf xa)
  let K := G.deleteEdges {s(x,a)}
  have le : prefixGraph G idx k ≤ K := by
    intro u v e
    refine (deleteEdges_adj ..).mpr ⟨e.1,?_⟩
    intro eq
    have nu : u≠x := fun h => (by have := e.2.1; rw [h,newx] at this; omega)
    have nv : v≠x := fun h => (by have := e.2.2; rw [h,newx] at this; omega)
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with l|r
    · exact nu l.1
    · exact nv r.2
  have last : K.Adj x b := by
    refine (deleteEdges_adj ..).mpr ⟨xb,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with l|r
    · exact distinct (ea.symm.trans ((congrArg idx l.2).symm.trans eb))
    · exact xa.ne r.1
  exact cut (last.reachable.trans (path.mono le).symm)

abbrev Bag (h : ℕ) := Fin (h+1) → Fin (h+1) → Bool

def oldest (h : ℕ) : Fin (h+1) := Fin.last h
def prior {h : ℕ} (i : Fin (h+1)) : Fin (h+1) := ⟨i.val-1,by have := i.isLt; omega⟩
def back {h : ℕ} (k : ℤ) (i : Fin (h+1)) := k-1-(i.val:ℤ)

def touches {h : ℕ} (m : Bag h) (side : Bool) (i : Fin (h+1)) :=
  m i (oldest h) || (side && m i 0)

def blocked {h : ℕ} (m : Bag h) (side : Bool) := side && m 0 (oldest h)

def nextBag {h : ℕ} (m : Bag h) (side take : Bool) (i j : Fin (h+1)) :=
  if i.val=0 then
    if j.val=0 then take else take && touches m side (prior j)
  else if j.val=0 then take && touches m side (prior i)
  else m (prior i) (prior j) || (take && touches m side (prior i) && touches m side (prior j))

def sound {V : Type*} (G : SimpleGraph V) (idx : V → ℤ) {h : ℕ} (k : ℤ) (m : Bag h) :=
  ∀ i j, m i j=true → linked G idx k (back k i) (back k j)

theorem goodStep {V : Type*} {G : SimpleGraph V} {idx : V → ℤ} (hf : G.IsAcyclic)
    (inj : Function.Injective idx) {h : ℕ} (hh : 0 < h) {k : ℤ} (m : Bag h) (sem : sound G idx k m)
    (side take : Bool) (occupied : take=true → ∃ x, idx x=k)
    (up : ∀ x y, idx x=k → idx y=back k (oldest h) → G.Adj x y)
    (left : side=true → ∀ x y, idx x=k → idx y=back k (0:Fin (h+1)) → G.Adj x y) :
    (take=true → blocked m side=false) ∧ sound G idx (k+1) (nextBag m side take) := by
  have b0 : back k (0:Fin (h+1))=k-1 := by simp [back]
  have bh : back k (oldest h)=k-1-h := by simp [back,oldest]
  constructor
  · intro yes
    obtain ⟨x,ex⟩ := occupied yes
    cases eq : side with
    | false => simp [blocked,eq]
    | true =>
      have no := noLink hf ex (by rw [b0,bh]; omega : back k (0:Fin (h+1))≠back k (oldest h))
        (fun a e => left (by exact eq) x a ex e) (fun b e => up x b ex e)
      simp only [blocked,Bool.true_and]
      cases z : m 0 (oldest h)
      · rfl
      · exact (no (sem _ _ z)).elim
  · have touch (i : Fin (h+1)) (yes : take=true) (hit : touches m side i=true) :
        linked G idx (k+1) (back k i) k := by
      obtain ⟨x,ex⟩ := occupied yes
      simp only [touches,Bool.or_eq_true,Bool.and_eq_true] at hit
      rcases hit with last|⟨row,adj⟩
      · exact linkJoin ex (by rw [bh]; omega) (fun y e => up x y ex e) (sem _ _ last)
      · exact linkJoin ex (by rw [b0]; omega) (fun y e => left row x y ex e) (sem _ _ adj)
    have old (i : Fin (h+1)) (ne : i.val≠0) : back (k+1) i=back k (prior i) := by
      dsimp [back,prior]; omega
    intro i j yes
    by_cases iz : i.val=0 <;> by_cases jz : j.val=0
    · have t : take=true := by simpa [nextBag,iz,jz] using yes
      obtain ⟨x,ex⟩ := occupied t
      simp [back,iz,jz]
      exact ⟨x,x,ex,ex,Reachable.refl _⟩
    · obtain ⟨t,q⟩ : take=true ∧ touches m side (prior j)=true := by simpa [nextBag,iz,jz] using yes
      rw [old j jz,show back (k+1) i=k by simp [back,iz]]
      exact linkSymm (touch _ t q)
    · obtain ⟨t,q⟩ : take=true ∧ touches m side (prior i)=true := by simpa [nextBag,iz,jz] using yes
      rw [old i iz,show back (k+1) j=k by simp [back,jz]]
      exact touch _ t q
    · rw [old i iz,old j jz]
      simp only [nextBag,if_neg iz,if_neg jz,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with pair|⟨⟨t,q⟩,r⟩
      · exact linkGrow (sem _ _ pair)
      · exact linkTrans inj (touch _ t q) (linkSymm (touch _ t r))

end Scan
end GridForest

open SimpleGraph Finset OMA.S_oeis_a398270
namespace GridForest.Scan

inductive ThinWidth
| three | five
deriving DecidableEq, Repr

def ThinWidth.offset : ThinWidth → ℕ | .three => 2 | .five => 4
def ThinWidth.rows (s : ThinWidth) := s.offset+1
def ThinWidth.block : ThinWidth → ℕ | .three => 4 | .five => 8
def ThinWidth.gain : ThinWidth → ℕ | .three => 9 | .five => 29
def ThinWidth.period (s : ThinWidth) := s.rows*s.block
def ThinWidth.base (s : ThinWidth) (i : ℕ) := match s with
  | .three => if i=0 then 3 else if i=1 then 5 else if i=2 then 7 else 9
  | .five => if i=0 then 5 else if i=1 then 8 else if i=2 then 12 else if i=3 then 15 else
      if i=4 then 19 else if i=5 then 22 else if i=6 then 26 else 30

def ThinWidth.score (s : ThinWidth) (w : ℕ) := if w=0 then 0 else
  s.gain*((w-1)/s.block)+s.base ((w-1)%s.block)

def ThinWidth.phase (s : ThinWidth) (k : ℕ) : Fin (2*s.period) :=
  ⟨if k<s.period then k else s.period+(k-s.period)%s.period,
   by have p : 0<s.period := by cases s <;> decide
      have bound := Nat.mod_lt (k-s.period) p
      split <;> omega⟩

def ThinWidth.rounds (s : ThinWidth) (k : ℕ) := (k-s.period)/s.period
def ThinWidth.wrap (s : ThinWidth) (p : Fin (2*s.period)) := decide (p.val+1=2*s.period)
def ThinWidth.advance (s : ThinWidth) (p : Fin (2*s.period)) : Fin (2*s.period) :=
  ⟨if s.wrap p then s.period else p.val+1,by
    have := p.isLt
    have pos : 0<s.period := by cases s <;> decide
    simp only [ThinWidth.wrap,decide_eq_true_eq]
    split <;> omega⟩
def ThinWidth.side (s : ThinWidth) (p : Fin (2*s.period)) := decide (p.val%s.rows≠0)

theorem phaseFacts (s : ThinWidth) (k : ℕ) : k=(s.phase k).val+s.period*s.rounds k ∧
    ((s.phase k).val<s.period → s.rounds k=0) := by
  by_cases low : k<s.period
  all_goals
    simp only [ThinWidth.phase,ThinWidth.rounds,low,ite_true,ite_false]
    cases s <;> simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.offset,ThinWidth.block] at low ⊢ <;> omega

theorem clockNext (s : ThinWidth) (k : ℕ) :
    (s.phase (k+1)).val=(s.advance (s.phase k)).val ∧
      s.rounds (k+1)=s.rounds k+(if s.wrap (s.phase k) then 1 else 0) := by
  have old := phaseFacts s k
  have new := phaseFacts s (k+1)
  have b := (s.phase k).isLt
  have c := (s.phase (k+1)).isLt
  by_cases last : (s.phase k).val+1=2*s.period
  all_goals
    simp only [ThinWidth.advance,ThinWidth.wrap,decide_eq_true_eq,last,ite_true,ite_false]
    cases s <;> simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.offset,ThinWidth.block] at * <;> omega

theorem advancePhase (s : ThinWidth) (k : ℕ) : s.phase (k+1)=s.advance (s.phase k) :=
  Fin.ext (clockNext s k).1

theorem advanceDrift (s : ThinWidth) (k : ℕ) :
    s.gain*s.rounds (k+1)=s.gain*s.rounds k+(if s.wrap (s.phase k) then s.gain else 0) := by
  rw [(clockNext s k).2,Nat.mul_add]
  cases s.wrap (s.phase k) <;> simp

theorem scoreRepeat (s : ThinWidth) (w : ℕ) (hw : 0 < w) (j : ℕ) :
    s.score (w+s.block*j)=s.score w+s.gain*j := by
  have mod : (w+s.block*j-1)%s.block=(w-1)%s.block := by cases s <;> dsimp [ThinWidth.block] <;> omega
  have div : (w+s.block*j-1)/s.block=(w-1)/s.block+j := by cases s <;> dsimp [ThinWidth.block] <;> omega
  simp only [ThinWidth.score,if_neg (by omega : w+s.block*j≠0),if_neg (by omega : w≠0),mod,div]
  ring

theorem alignedPhase (s : ThinWidth) (k : ℕ) : (s.phase k).val%s.rows=k%s.rows := by
  have old := (phaseFacts s k).1
  cases s <;> simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.offset,ThinWidth.block] at old ⊢ <;> omega

theorem scorePhase (s : ThinWidth) (w : ℕ) :
    s.score ((s.phase (s.rows*w)).val/s.rows)+s.gain*s.rounds (s.rows*w)=s.score w := by
  by_cases zero : w=0
  · subst w; cases s <;> decide
  have facts := phaseFacts s (s.rows*w)
  let c := (s.phase (s.rows*w)).val/s.rows
  let j := s.rounds (s.rows*w)
  have eq : w=c+s.block*j := by
    dsimp only [c,j]
    cases s <;> simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.offset,ThinWidth.block] at facts ⊢ <;> omega
  have positive : 0<c := by
    dsimp only [c]
    cases s <;> simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.offset,ThinWidth.block] at facts ⊢ <;> omega
  exact (scoreRepeat s c positive j).symm.trans (congrArg s.score eq.symm)

structure Machine (s : ThinWidth) (N : ℕ) where
  matrix : Fin N → Bag s.offset
  start : Fin N
  next : Fin N → Bool → Bool → Fin N
  empty : ∀ i j, matrix start i j=false
  correct : ∀ id side take, (take=true → blocked (matrix id) side=false) →
    ∀ i j, matrix (next id side take) i j=nextBag (matrix id) side take i j

structure Certificate (s : ThinWidth) (N : ℕ) extends Machine s N where
  weight : Fin (2*s.period) → Fin N → ℕ
  initial : 0<weight (s.phase 0) start
  cost : ∀ t id take, 0<weight t id → (take=true → blocked (matrix id) (s.side t)=false) →
    let nextVal := weight (s.advance t) (next id (s.side t) take)
    0<nextVal ∧ weight t id + take.toNat ≤ nextVal+(if s.wrap t then s.gain else 0)
  endCap : ∀ t id, t.val%s.rows=0 → weight t id ≤ s.score (t.val/s.rows)+1

def index {s : ThinWidth} {w : ℕ} (v : Fin s.rows × Fin w) : ℤ := (s.rows:ℤ)*v.2.val+v.1.val

theorem indexInj (s : ThinWidth) {w : ℕ} : Function.Injective (@index s w) := by
  intro a b eq
  have ha := a.1.isLt
  have hb := b.1.isLt
  cases s <;> simp only [index,ThinWidth.rows,ThinWidth.offset] at eq ha hb <;>
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem gridUp (s : ThinWidth) {w : ℕ} (k : ℕ) (a b : Fin s.rows × Fin w)
    (ea : index a=k) (eb : index b=back k (oldest s.offset)) : (grid s.rows w).Adj a b := by
  have ha := a.1.isLt
  have hb := b.1.isLt
  apply Or.inr
  refine ⟨pathGraph_adj.mpr (Or.inr ?_),Fin.ext ?_⟩ <;>
    cases s <;> simp [index,back,oldest,ThinWidth.rows,ThinWidth.offset] at ea eb ha hb <;> omega

theorem gridLeft (s : ThinWidth) {w : ℕ} (k : ℕ) (left : s.side (s.phase k)=true) (a b : Fin s.rows × Fin w)
    (ea : index a=k) (eb : index b=back k (0:Fin (s.offset+1))) : (grid s.rows w).Adj a b := by
  have ha := a.1.isLt
  have hb := b.1.isLt
  have nonzero : k%s.rows≠0 := by simpa [ThinWidth.side,alignedPhase] using left
  apply Or.inl
  refine ⟨pathGraph_adj.mpr (Or.inr ?_),Fin.ext ?_⟩ <;>
    cases s <;> simp [ThinWidth.rows,ThinWidth.offset,index,back] at nonzero ea eb ha hb <;> omega

noncomputable def tally {V : Type*} [Fintype V] (idx : V → ℤ) (k : ℕ) : Finset V := by
  classical
  exact univ.filter (fun x => idx x<k)

theorem tallyStep {V : Type*} [Fintype V] (idx : V → ℤ) (inj : Function.Injective idx) (k : ℕ) (take : Bool)
    (occ : take=true ↔ ∃ x, idx x=k) : (tally idx (k+1)).card=(tally idx k).card+take.toNat := by
  classical
  cases take with
  | false =>
    have missing (v : V) : idx v≠k := fun h => Bool.noConfusion (occ.mpr ⟨v,h⟩)
    have eq : tally idx (k+1)=tally idx k := by
      ext v
      simp only [tally,mem_filter,mem_univ,true_and,Nat.cast_succ]
      have := missing v
      omega
    simp [eq]
  | true =>
    obtain ⟨x,ex⟩ := occ.mp rfl
    have outside : x∉tally idx k := by simp [tally,ex]
    have eq : tally idx (k+1)=insert x (tally idx k) := by
      ext y
      simp only [tally,mem_filter,mem_univ,true_and,Nat.cast_succ,mem_insert]
      have same : y=x ↔ idx y=k := ex ▸ inj.eq_iff.symm
      rw [same]
      omega
    simp [eq,outside]

theorem forestUpper (s : ThinWidth) {N : ℕ} (cert : Certificate s N) (w : ℕ) (u : Finset (Fin s.rows × Fin w))
    (hf : ((grid s.rows w).induce (↑u : Set _)).IsAcyclic) : u.card ≤ s.score w := by
  classical
  let H := (grid s.rows w).induce (↑u : Set _)
  let idx (v : ↥u) := index v.val
  have inj : Function.Injective idx := fun _ _ e => Subtype.ext (indexInj s e)
  have run (k : ℕ) : ∃ id, sound H idx k (cert.matrix id) ∧ 0<cert.weight (s.phase k) id ∧
      (tally idx k).card+1 ≤ cert.weight (s.phase k) id+s.gain*s.rounds k := by
    induction k with
    | zero =>
      have nonneg (v : ↥u) : 0 ≤ idx v := by dsimp [idx,index]; positivity
      have empty : tally idx 0=∅ := by ext v; simp [tally,nonneg]
      refine ⟨cert.start,(fun i j impossible => ?_),cert.initial,?_⟩
      · rw [cert.empty] at impossible
        contradiction
      · rw [empty,card_empty]; have := cert.initial; omega
    | succ k ih =>
      obtain ⟨id,sem,live,ct⟩ := ih
      let take := decide (∃ x : ↥u, idx x=k)
      have occ : take=true ↔ ∃ x : ↥u, idx x=k := by simp [take]
      obtain ⟨safe,nextSem⟩ := goodStep hf inj (h := s.offset) (by cases s <;> decide) (cert.matrix id) sem
        (s.side (s.phase k)) take occ.mp
        (fun x y ex ey => gridUp s k x.val y.val ex ey)
        (fun side x y ex ey => gridLeft s k side x.val y.val ex ey)
      let id' := cert.next id (s.side (s.phase k)) take
      have correct : cert.matrix id'=nextBag (cert.matrix id) (s.side (s.phase k)) take :=
        funext (fun i => funext (cert.correct id _ take safe i))
      obtain ⟨nextLive,nextBound⟩ := cert.cost (s.phase k) id take live safe
      refine ⟨id',?_,?_,?_⟩
      · rw [correct,Nat.cast_succ]; exact nextSem
      · rw [advancePhase]; exact nextLive
      · rw [tallyStep idx inj k take occ,advancePhase,advanceDrift]
        change cert.weight (s.phase k) id+take.toNat ≤ cert.weight (s.advance (s.phase k)) id'+_ at nextBound
        omega
  have total : tally idx (s.rows*w)=univ := by
    apply Finset.eq_univ_of_forall
    intro v
    have hr := v.val.1.isLt
    have hc := v.val.2.isLt
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (s.rows:ℤ)*v.val.2.val+v.val.1.val<((s.rows*w:ℕ):ℤ)
    cases s <;> simp [ThinWidth.rows,ThinWidth.offset] at hr ⊢ <;> omega
  obtain ⟨id,_,_,bound⟩ := run (s.rows*w)
  rw [total,card_univ,Fintype.card_coe] at bound
  have aligned : (s.phase (s.rows*w)).val%s.rows=0 := by
    rw [alignedPhase,Nat.mul_mod_right]
  have cap := cert.endCap _ id aligned
  have formula := scorePhase s w
  omega

end GridForest.Scan

open Finset
namespace GridForest

def present (v : ℕ) : ℕ := if v=0 then 0 else 1

theorem rankCensus {h w : ℕ} (r : GridRanks h w) :
    (∑ i : Fin h, ∑ j : Fin w, present (r.val (i,j)))=r.kept.card := by
  classical
  have cell (i : Fin h) (j : Fin w) : present (r.val (i,j))=pop r.kept i j := by
    by_cases nz : 0<r.val (i,j)
    · have value : pop r.kept i j=1 := if_pos ((ranksStored r _).mpr nz)
      simp [present,Nat.ne_of_gt nz,value]
    · have value : pop r.kept i j=0 := if_neg (fun z => nz ((ranksStored r _).mp z))
      simp [present,Nat.eq_zero_of_not_pos nz,value]
  simp only [cell,popSum]

def tileGain {h k : ℕ} (t : AttachTile h k) :=
  ∑ i : Fin h, ∑ j : Fin k, present (t.val (i,(j.val:ℤ)+1))

theorem attachSize {h w k : ℕ} (r : GridRanks h w) (t : AttachTile h k) (fit : seamFits r t) :
    (r.attach t fit).kept.card=r.kept.card+tileGain t := by
  rw [← rankCensus,← rankCensus,tileGain,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add]
  have old (j : Fin w) : (r.attach t fit).val (i,((j.castAdd k).val:ℤ))=r.val (i,j) := by
    have := j.isLt
    change patchValue r t (i,((j.castAdd k).val:ℤ))=_
    simp (disch := omega) [patchValue]
  have fresh (j : Fin k) : present ((r.attach t fit).val (i,((j.natAdd w).val:ℤ)))=
      present (t.val (i,(j.val:ℤ)+1)) := by
    change present (patchValue r t (i,((j.natAdd w).val:ℤ)))=_
    have eq : ((j.natAdd w).val:ℤ)=w+(j.val:ℤ) := by simp
    rw [eq]
    simp only [patchValue,if_neg (by omega : ¬(w:ℤ)+j.val<w),
      show (w:ℤ)+j.val-(w-1)=j.val+1 by ring,present]
    split_ifs <;> omega
  simp only [old,fresh]

structure ThinSeed (h w target : ℕ) where
  ranks : GridRanks h w
  size : ranks.kept.card=target
  right : hasMask h ranks.val ((w:ℤ)-1) 0

structure ThinTile (h k gain : ℕ) where
  patch : AttachTile h k
  size : tileGain patch=gain
  left : hasMask h patch.val 0 0
  right : hasMask h patch.val k 0

def ThinSeed.extend {h w k v gain : ℕ} (s : ThinSeed h w v) (t : ThinTile h k gain) (hk : 0 < k) :
    ThinSeed h (w+k) (v+gain) := by
  let fit := maskFits s.ranks t.patch s.right t.left
  refine ⟨s.ranks.attach t.patch fit,?_,lastMask _ _ fit t.right hk⟩
  rw [attachSize,s.size,t.size]

theorem iterateThin {h w k v gain : ℕ} (s : ThinSeed h w v) (t : ThinTile h k gain) (hk : 0 < k) (j : ℕ) :
    Nonempty (ThinSeed h (w+k*j) (v+gain*j)) := by
  induction j with
  | zero => simpa using (show Nonempty _ from ⟨s⟩)
  | succ j ih =>
    obtain ⟨u⟩ := ih
    simpa only [Nat.mul_succ,← Nat.add_assoc] using (show Nonempty _ from ⟨u.extend t hk⟩)

end GridForest

namespace GridForest


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin3x1 : ThinSeed 3 1 3 := by
  let a := boardScores 3 1 [1,2,3]
  let root : Fin 3 × Fin 1 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin3x2 : ThinSeed 3 2 5 := by
  let a := boardScores 3 2 [1,2,0,3,5,4]
  let root : Fin 3 × Fin 2 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin3x3 : ThinSeed 3 3 7 := by
  let a := boardScores 3 3 [1,2,3,2,0,4,3,0,5]
  let root : Fin 3 × Fin 3 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin3x4 : ThinSeed 3 4 9 := by
  let a := boardScores 3 4 [1,2,3,4,2,0,0,5,3,4,0,6]
  let root : Fin 3 × Fin 4 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thinTile3 : ThinTile 3 4 9 := by
  let a := boardScores 3 5 [1,2,3,4,5,1,0,4,0,6,1,2,0,8,7]
  let t := matrixTile (k := 4) a 8 (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert)
  refine ⟨t,?_,?_,?_⟩
  · decide +revert
  all_goals unfold hasMask; decide +revert

end GridForest

namespace GridForest


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x1 : ThinSeed 5 1 5 := by
  let a := boardScores 5 1 [1,2,3,4,5]
  let root : Fin 5 × Fin 1 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x2 : ThinSeed 5 2 8 := by
  let a := boardScores 5 2 [1,2,0,3,5,4,0,5,7,6]
  let root : Fin 5 × Fin 2 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x3 : ThinSeed 5 3 12 := by
  let a := boardScores 5 3 [1,2,3,2,0,4,0,6,5,10,0,6,9,8,7]
  let root : Fin 5 × Fin 3 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x4 : ThinSeed 5 4 15 := by
  let a := boardScores 5 4 [1,2,3,4,2,0,0,5,3,4,0,6,4,0,8,7,5,6,0,8]
  let root : Fin 5 × Fin 4 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x5 : ThinSeed 5 5 19 := by
  let a := boardScores 5 5 [1,2,3,4,5,2,0,4,0,6,3,4,0,8,7,4,0,8,0,8,5,6,7,0,9]
  let root : Fin 5 × Fin 5 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x6 : ThinSeed 5 6 22 := by
  let a := boardScores 5 6 [1,2,3,4,5,6,2,0,4,0,0,7,3,4,0,10,9,8,4,0,12,11,0,9,5,6,0,12,0,10]
  let root : Fin 5 × Fin 6 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x7 : ThinSeed 5 7 26 := by
  let a := boardScores 5 7 [1,2,3,4,0,16,15,2,0,4,0,12,0,14,3,4,0,12,11,12,13,4,0,8,0,10,0,14,5,6,7,8,9,0,15]
  let root : Fin 5 × Fin 7 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thin5x8 : ThinSeed 5 8 30 := by
  let a := boardScores 5 8 [1,2,3,0,19,18,17,16,2,0,4,5,0,19,0,15,3,4,0,6,7,0,15,14,4,0,8,0,8,9,0,13,5,6,7,8,0,10,11,12]
  let root : Fin 5 × Fin 8 := (0,0)
  let r := matrixRanks a root (by decide +revert) (by decide +revert) (by decide +revert)
  refine ⟨r,?_,?_⟩
  · decide +revert
  · unfold hasMask
    decide +revert

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
def thinTile5 : ThinTile 5 8 29 := by
  let a := boardScores 5 9 [1,2,3,4,5,6,7,8,9,1,0,4,0,6,0,8,0,10,1,2,0,8,7,8,0,12,11,1,0,4,0,8,0,16,0,12,1,2,3,4,0,16,15,14,13]
  let t := matrixTile (k := 8) a 16 (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert)
  refine ⟨t,?_,?_,?_⟩
  · decide +revert
  all_goals unfold hasMask; decide +revert

end GridForest

namespace GridForest.Scan


set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def bagMask3 : Nat := 29063237771301516263763085947925738553856
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def moves3 : Nat := 52383414167024482699660820724641175909184164513817637291185167634927632
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def weightPage3 : Nat → Nat
  | 0 => 25224485655764386117398729604365119111876240944184970464453344590174859958207234731542381884783455013285408582262074986577402505953256184751391721905850022819006747973461393539073
  | 1 => 50274850708895118503052918470540922895408101143398654300719107186321759009030621731076940260654787355013337117689564692646542701164544727538084703485155146468236001703078914955461
  | 2 => 75349029110174143880589351012787041245270025555218094826304996115489940612105148705229161365169562725211089553323458988937340381236834179424019741612514784047191219181576185622923
  | _ => 0

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def matrix3 (id : Fin 15) : Bag 2 :=
  fun i j => bagMask3.testBit (id.val*9+i.val*3+j.val)
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def move3 (id : Fin 15) (side take : Bool) : Fin 15 :=
  Fin.ofNat 15 ((moves3 >>> (4*(4*id.val+2*side.toNat+take.toNat)))%16)
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def weight3 (t : Fin 24) (id : Fin 15) :=
  ((weightPage3 (t.val/8)) >>> (5*((t.val%8)*15+id.val)))%32

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
def machine3 : Machine .three 15 where
  matrix := matrix3
  start := 0
  next := move3
  empty := by simp only [ThinWidth.offset,Nat.reduceAdd]; decide +revert +kernel
  correct := by simp only [ThinWidth.offset,Nat.reduceAdd]; decide +revert +kernel

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
def certificate3 : Certificate .three 15 where
  toMachine := machine3
  weight := weight3
  initial := by decide
  cost := by simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.block,ThinWidth.offset,Nat.reduceAdd,Nat.reduceMul]; decide +revert +kernel
  endCap := by simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.block,ThinWidth.offset,Nat.reduceAdd,Nat.reduceMul]; decide +revert +kernel

end GridForest.Scan

namespace GridForest.Scan


set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def bagMask5 : Nat := 35292203886501920952454888813494681527403310513578832995759433610322206649602999490571845793668690938830487200413221081256061585324801585342574057948553902492113985745770201518697939454580927156530270037432158428312837075600444382474670991290043721545622705662627625185161897408102652257661298734008861946165940360904442519561994502357742191561579466825278283876163106427972097026551698313545745149130055338826021669208285706655954510988717874223803942407216622085401926646220499504689540055360602406349827747566126667873144911928325629280797521368655061907370884243917600406092919202754139834544179949048049836615933253857429430635920315134477751358464308890927795240345092965115533016788640436865904335811753314656185747347152223882374515018750266716268322753743139397545832328627245110982860584358167181708246286605363827487871800333575411838423630453222926903284002923880170185117813097721048771580595798340368896245011062368886339655141861741630652386603611122239512115083346619127115318681948046311321147128943255438388931655399865564969707514536260427318578508471801371345694491183612522063384094190717543140355412562664382583151743164581075278884670165282596185346009887193849243371408316306114704328794784052210955013312423337116986201947612432226467253394674894204741015175383593013915143072251240482355164972362910739245959596290990128544309687063458229529492472637036753750272056425046598787530416455680
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def moves5 : Nat := 41645646718625505729411644718932505321213025857262775969454856927197898924767582310501080724603103374959274558519491008219777650598722481730711341794268640781311574357037614273644785077839493030611899121505671814692043107385002473936532574188777510471871690042548308644163577371214865301002640883771087161845369225212270171053538457699190538279345610004324101420389573308087118218124712232135083438798735202077137140867985494907054747391525248993221108419010349565170688496971211315404903973240188054986533633877611277209346556569939677153849757953531818677310127344683782677932566200744252755844924014013345095867443934229441891766647660489212423833157705127629056900284910444551771018395846124107407795346548235820827604159946247851400847123863307869383462260035726212365817074825674820857611532042202906769765486989003287475790391470379827192947910292965865086810745151988111867202254131831726736025286314225765905684656673412461673309391708287832549943685771515778090894313799116842648897866323088943046634266667692680453487720538272656581723903061617173991254269437255056896657257432428415992774149754515668014882420324638193723680985878676317990891953662928076900777867508055725118203188948484595997892570412261660454461294517349522614593427754319374084983100298563947533517241938534533428623139650246867738106549773206185062593294492890409296501722391949021913712622553953595065818716755669032962695924568074597874436002441826393024133823252627790831056480012058727666419993657603051553014516432577554922725137139122658230759451871941310675166908670636610320762841668068553213416131970773859283345732294813533587103972994306579603789128105648920318324059478775204210453108645156845696680513814411958369907251554321457319053214455583539271181652105739137561772028988503163478824537811071226360458874192128
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def weightPage5 : Nat → Nat
  | 0 => 304434425638316116514755192660468126772724407823172019362763322696519766726571654789410561130017804975157460209717835070042146069623472150622115865772558665898855972051661988846634275248038199856942551661745162336596863407006428129245382267622474310042924795025906499015713630293282982832190976079545071507715322965418092651286027243003571919198760410137407407370478543699226933584322450442595419324475256461869686339403094947657334038269849333133774288664142308629571070266657294033019033341435561589018346178503757970832053532867245154236840430692445415061006161819746984703044671144388660471703351015406607322838983379636664887178256771954715954806834126311532527479231331952205002970303913182142096772960458523999741591669417233999035082081697346608833893698193677828096359314549402868589360146015979133555817221393394711101029492173171039548305457559963109827006641732484101359538140247619820271663938427090517081307086494347314697980473967041752987506377609623614231496374697375417158145399594108020996604623044221316643588024314910003456212657844567313463572646315116531300281951021873023140811892119903827986352507849948896512492824005624765498936239719588073035275318970578203147211350079426615927109663058410850069637907371518779303724158322494057328264087988676160039916970552355470083069259665311914771035525765928175254182811497738935744265568529794786610766506391589540926425385850173461173270433992081522970558827088990248423588689037481156242823077344449399694913727434846611745963386287715060952907139986107950769707725159663158975457147516395447491071698726054076670663976537091360856266508548451774145823715039359654943408114752749892808925318837714849817944512686086662923004399784883853059439658118511674880684515418396747257653690996873667227939693843596131576366443910591126071908750570206728884605432502454755762958182684005771120446375346838909552392690602368164589595983556721260288274531220412923908573376346717078318112476460902935455437803044397918700388883101497641082196094718308650298290505430546720471922523728223889999586128146729625090641188234665662724456005172491742803703429669467558323875855386214923286228062050039252224624726838265685391626269492172924785840281230711944396038111645082472585422607591208025796507585823017337988625689907426290097452687726795140224542688609392597839392996276374373749097354747651701395138261714483413811065390848622206309184736010130545600300461396911281129788102603300518832953987627676395318102653660920494568934274893466655159593569752448634500871890930355210721454582263773724127637836381334108977381278055918457615616565051393
  | 1 => 194527324474767435098906859408266770472752487500317555080726177326523415295670317002491270451611627708746606379712329863965379430906326620048937977664216031170760952650067733866219761095393299143394670136697684425834340011023000939222142060706592517763174341784101865293438782297889393595068263927838111674591093696506742925739071959754963695902789943035205596983328022487075346207228749292186587402783011547151085514767068770382324175440354011724575241237159068227714761152927854183092787305218789671041339830694517052617292003454927957040897567535032789018360516604729996661584465369947411792758055341351932415226935922245085974956760413192979198727350021690580571798674495476351049091124153447872150950569930397750875827348593694519488880116696839583722940389462851593491566368489666717040077205367026258386614407010088413228147658025952162876082143233433979948851450332408523024853506093643074388719477700857455413974387087902568274986178357781651799840107208573421189277250609982671951869425349742061316709263644008095974498583180432922474817195884343851935155211297055605817203612680425347979629979683781009375204910155022411465667872455645924078331011584996061059904357780453797990877446399968996939136648553772249344150812098291499090965934644657654502452761393253930141579982750718028981339523902719999142406017285202594418626877509836325110795578534333873984794005946303524962917341184506676562935840403028964554346361863028065379733005874007718993794206748232101416333626772773621699887555577524388968389975882027457424452630771616566986149367284829679317424067611081036225823243727808666155209518670093122869080452933410900073566676855653218122863796246506231698245146086341911552520185277850760875424083847289127757369397974459910654734058610930299623389697269220844074021479719587546702898896736458466989008806142769913488538908585818270481098398172865105948784571877705995834722914825978593093993311866013169389949881444211865132700972985142192199855923691131246567040065838237220050284089363107319065162788064622925683922902480375766371381580355838405888598548659012092849672376024747239612976859299187939025999451305278930035802352283783403363388817124161367932073935578116887558832408883733935496123507681848376638333281839597314069112939191464009620740883504191705784204614434227932541416055938958621786228411562814110881277681844913774932328856402682005452968344613459708297809867909622897385936075870152224536469050301963747226760151829837543205353642940648936034493002157285374766530956113695815921524020516116182087696512460877965174974188367530148904485742534030415214198816633058873035800777378017379691944914595002470724
  | 2 => 89576524755823008005350008602530577117126020381036890927137426435048339499905931573014120992204664665191876975188393290632698965545414968037951468937036529598224194658245546124973586985852946409454845204063251125559018535531887597072912989768951348251258922650337658681613455688084992314384735845959223905294352877012363149341571462574167329712461507130038915321928602041578785436885468606987125603857271752923020876311285997141746379264012323348153545697004543050129158878556758613844824748081551224864246689710130855670730062647753076076008885952888458866332710473236089575255384021911875606594560583465175303012719416250217569310513187793265164104813953153174769190958088199929522694105100375338845631808059341653336888855066649495914915543742280467945842643067413260560309488826345440909082334521150678631210515133487570205647275741393758425314005521850097387609031919337078431853256044103285871572054848715885874973763959612851735160854876367973143952241146287875550167397867874886988428250849151065869799765384410203035034219828909165366964256755906256539031730010301357143338913257817465091471002072199311102063217920328318919189367793472731601108870650730553686184108374359375136746920679791166419802263474355702915433340787200057301732738411795489415275988559663437592274719004733151164158929276154601840209032332256229353669417644665010210408740229437309143926681177120170607677390095412766631307129496974330760253776694083815169348228769942918212021163688270737249327698964214196739929633337561135303269266047018749809028226974830759528485527491055659634434553732016353033812403532678379594408096848495263181070280931177844606710551525968350309643333091529301293530944187554289415934685960520188336535044034208021669168406728486319585772794588470667350834058569370418557867584847327700756098286217419647461086201840786438204176216243903400531123209420997259056911969488896066828471213212143763353546296722015750232819717223224138575864610139784509516179707930167677538040899292399420228400527675633688615867753030716047878278172679126867729177464823556182502578808365609925881569210682365813524373490778960695749135535420106864178416234418904715738491075336135734074665199306357243835610735531944959474713847835915609196543993384999479817993095390654888816230463753051674339668593231021710492539420665127970440630067485800657749513560760393427602911386430827898662973794636638014214874726281932056387202275755781794109241003385489424134686309582975027932970667938393271119038463407174150674007262654927599978627931882635430340682070877938598903091378514489032762163280930290851083897160651422079750924731357645687656708364831044841538315048081732298
  | 3 => 1894128783593849419395774799289269617488566487410828718023298803334738792257027101248456629056616020950767324428256632805584581466179024503183043693234857085509575975569662752497600206996809119447479510335848078690864031882602611128901817064280964330686964301677432891116790695182474439953507901699940415610164460579946379437407105375184919079396167021971285456496283333127638046182646847625172371365117065542198657334921439798009671040093584367192118145995155998697607519356631885932180207723570538319431312086143251715252977862921151416247879914155137983901123414226469319500408877204840925575599592552233436820749200284320473244483320686634141343561386542559119376352411376140079487497272639119367392256643588062393229744971047794396045289054683369707663315519228090446462409185272399671472428724879802031838098872303576856977014415201621150361735175418593452117011968096769382903309793731528817795659218140108446876740016867299831376075231667635615541179747464670699064782842257501486030094482025340311022208174876953922968404064105382286140985495369985288752635532082470074721127930873625181235582862629330915702620531272866320092064742712033926150188671358974663363835433502362125741843009986033530310127023860333953695719424904031699597072116930426845775083726975292799373780004651438510171425623733205585737423215795123394267917756675295141229351432384063335329785006239171278636339354156913019088821285447852865973697563230876291521606911424974292718511198783009698331580602165494932773305633246455516020144616631406974642135289617604269908046508962198063962706484569369570475391616776596940869308683548114374298804224575423577386026178556928465512734924823478063814877563238054894888304803923079888250335888133419662238596983287659147633988434519579200108804555849801461086257995635120205033838414998422622522851071321752241402889421645035372695656770097539427799765861023107922866900393923540105885158189832203914168348774381103417255991954520655816720444103093410227505722798363473986822497274428310334542556671682484434921193551438669208678839048645148337490607879132037359022706564020994104855580201436650291307063332233462057008607659519514810810293703625595644866188614045968409732393576194782547841167551161453381652510277366540935288374309464594381545083316406601539336894966392391078534623306393100856722836763201579087811427189904043424453460373736322365225609006884983223677578756481849624559313657664741283776119027353270057148354585163418312115973816242358328412690423143988129360615779658044813303080201595228375660595265211368970547295495660611898184117963009650240754608246563339470754351929318159745297619103896734429662550524236880
  | 4 => 512844765002006595268142644860173765671487952862631838940324415196739740527653605386387744937611984927531621162180836044668028904698714581027791558075939046449565259766943206846885426828630036094266607104534043751999678753744389591906114354933030504012079923949662661887967653738205497488068301888299466714379905660376146857930408607671124612508171565141324017704958646544067527421577014147286361290118143421379775857820618900174010860526370786936918664442755934508575712092247863833770629329438900455267670941709411748698993507639349948825677026078905728999189085010739297889504275996865367426772413489205943022956867992079198924266029250059159818906564813892618217037682832711708871352132107473350861554854854475077411667491238348592156943621137700279127579098182524804838744373939008593412334166944208186350464164467914639150585463115360889287177918918573492320893769403393387995160724872860028451890684536337187652007877692501353623753519478450613644654857426800274191750765321349624554840202151178325277243698746463722055573122010898650085446342020316901609774363231655903380221661358943688933328796183654031246659503626639824137213124245425102157068715573894018757802234184933511134490331679856727486303697867900254534537245495330244262111521365088946469253775732542426164801010848120505540453496173423819216529214731954146919426782014893513591165379678629258514269533650819974578482942528242373576824001662359531447086595299656997310172946979295858286626659303123600696704176572190797327347146114038638892983557972770980694575559472592619303504238349807076369242988340841976972818714064839421367519966481582679541513028294013884750018483839958561269140293535359513063912778787283128824727815531349178720431166790650448956136511062859746271908037290106388613366888120813049090953990211310126149093909760186901194920471332273859355372179583383711077261127336297985426096949783389048100674072859662819298347433333578887423310029220047972256885483332209879202210236505672070006295577452007870203506816882497210363544507318394268419888124421102882492783906896511108734227541720278883554710838785214276786543846131601015518567382109992841297595595207585374177743347902230000274029366127559211227778879103298533268543658802300174871444585347021645878929591394601807579462986065966495569578923986004456214146573161972584133767032904794910640999552638012633354207730725371599643731369749036165362992807372016121792690928454917715745001404759911370742914718786993187142481743081064467049506525089820994552580382071771862197375284514417480107965577871415071996166209682881689769628449613891477270996712204758192233417525845978621113005787905708357078
  | 5 => 162253667713438241351214512513659431861130090890073536511160975684622287792929969483083107227481353808063160430503173478330747985831675447133434199924615078946075049173125140494803948357166546780158628938924556627139088894171854212839048124957974711686212113579671050276206173953783967613175610172160060842156541013052172608602399078378728406663952293996648658727073276201156950071377826648904534593080670772405996167437931951841368062937021947911478920636554969806346414382896308930330547864824028672678775088541016272192184534161586133014821020076485474684074956623309642179677089220434301124323965969442995025899484047171089029511862638891542815848461255621359006459044460099562957989177460197172988794524703786758259058578893654976003180759628325207188140603643965271580860403121851290440730468850085338973928415270096987860639293041513067738299428117674740588704376569007846319612154813367732380387896633665726901123224803657136037222274019434766528884717361132292528208370731231432665773580036055790057692025240598143337253008866670059689748903655316581982671939579808300648814340074284803835518918348462216753853834463444130994502292738623643459276160102335462162935497257275001764129249881028800188223548737882005784461957840123156284103410473962444489561117260257258316682227154429862980189283292982002668347517992172766265896228625359037149883933989758724273322871953441118165447216466257344162875672000308300556645324561137532028856752845863031101979073341744046508404330120609116475406078015159635238775955138825928110693820466852345398969001650678504562196288568554578081536959955311828074094371244661225944783317872318629496283149131957494942716392725578681633921250898971679757775806754734811311051176787253245568513484947622980074510690787029569253861144023913785861807819826927454494443772755740415451718457855605747457871509123503002557625571071636908702139812109822969334659083958762256705178330342952702912254077980744296051268641108674633788204498421620054376470705345670892848932693325407787568518334387430688006925992330228960978402533015353237968605743782882070770889689622839135345134006631896005420140524907137293203437123743771031934311378240612756739078947526261128289142022470035956883543307378955322194393543430552438897541716461101866675810988033867481946334621788629722020463543527079380534075779387764454066202803053969204041018620743338639482475984721532435469290382998227458100953008187468603022377965594360761350334177397979347686976570089422856033891658415569074762528673540018331355982590747190338892862460003437862566758819352375241686417092780320482784111994342275798268435528868442596143008892780532624460465947
  | 6 => 707372088999154143855488727869073173824816995753500082146499770271268910600726299342072355267859594605442804968714104552832361935095587929805186956784114073332116117012234858516324322762521590169463807498545622631898508453875367298954780271121785615278117121465423410010410387780964537672081318554687110364273617702052596883111420785610363096182479310628824627261683009301542615200797448661138587779116890863470110329287841610698340014105077694629874772933537468721967989782074145831576284642797435879220966986725159388132842689045283273450382185099963976037765905894671990559896912688945194257649282277156139068272992513510330998269957600418953953522476891623218934700665805772811310959045553727666102802006875235583226121753223364058833038109181725539539648106682085596581663835277161305601521434883859817546466652473576604404440638417691861601394403067087096352343127461439511400875645359852812601697210826492327481704215561628467288374417150810136150046645979637220357681529454297091067785048842279073750882294085716644349709562053519142855166449740274680452587890109784990443494066526334939164112783608649536098138304664999787579714650603009257449270089177730099865176705698111256741926124447787811587929314699734407401592412718624832830106713450778963429034360076422563511238970669068924622083959875145774146093854394126035025754858881207763624871065091501906649096242666921367400607031316378543632298763429584126374830413998636732943446375232500418487376588069573856930294861870726212916912106326425493893127790221616609240327274244147501567344684125596369799699912795984589343697388273086579585550160287402228350404044615371053025103302115477488903574454123549279769746088597305915633781989658702450484455900672967519025880259274079372198898387227335276230851112522058609234382693446129984769330817895187031247714907002147645272712467221197789708048860822410167218095585956634725047268053106852943564577808453647449387772680741602122895746930224415585840025173384437706650611496783690680887823139476654778318988468318416154543356731679572151413983942112406984304428353297384397387176885353138009001873401208018317176966746320481498967317193318184963606931113774546922118712633150672169406389093766180410366727124783117849156462491536480391391709381977564975603695307273547657843214894104009510523052697700310329941949609562376519448201604811166171256025344460188779237050772937996887544209591336698038292653138748897958431250362225028765497022465920182254764703582866735204735747643772048010373189708484314968920656917773841913023391307938704773564688135390658859558115464888282617465645583961909105946447780004026430993286343654688041121
  | 7 => 233894259084648993838678607150212463066023424880425024961895988066060503120993614961165837511737259217571378630661406267806841033856632559969443477524265712411247628928483648496509670905085557687932966555448331347614399629695797879093424839400877458014459059919600498212871328775366027949561897047322591494702847957153675203337798455875677779012112661553184625342658553452340726871964284013830062235906869628258910047657537579300467727284703813755590162041338725817770017791267725063079826397671003782239798041618893900520159216823730544159715338447095995565992149148804880595315432350229232785932753524657267792081151738468064173561458348192036713144682644238117448544532177717226780043610739494504390172066898510353915254211343357298229706059685813417691748611943265384304963413876052510860439974596275737589624002686501690505974388379079082542893365772724005105620706006690412197220405665565989378841299197885974394280155683640301724953242102066770013384819294721169550199684632353296601010338191736326659452200492172617402162644286757994867584018651686409911814752883014678994503298883695960197495695172043344601761168482832788406511482673707584700818511901393600592460012506296421860025927992848989783388008602684237231688948139143635002793317134758694603759085830712490237075742294374002576293114836357871381150324847691889268022961011051583470084554059747259397292182093739639157284249383814976523321741147040152660828476115619715741469550746954975588169794681758295000574191020003774376587080907413306307876962042035402133129025199423455966353821885379653597010377642209574587472190893778455964699238828410185755201753886358743014815958102813715817360136928850731102062934279639028671646373126884654753306974524882070847701900914215387127157540024944624537386313099989935601490587333131913536331207942568634829150059184921023301723685972525211513717336360064838803442923269182762294392041921401556478110595047469473086332342895286023403508153428459468302240342032141915635845507777299246849143423771315787151733058491695510517356440965428380832825899045755029906343229657467244655070093482630187761855028189777428743074072413393196412045148717856663120428655437924213642505131822805541200794449280358239560377176474482075012283790812547977945081487218341140764324242185431151013818423949411803935474022897796306435003269820400729209382822496887470795164143833349520695522734155703957686054752650620202188139759166317314615623235452299094834544167027336917777757746082173180145410655139064993383696175183004829350587131635067444380174662663713662253487921557090631179494051072062122828496575272876104923344830812571625603195924379831113797182008435313191
  | 8 => 4184335806347173144967997391589029447533524419683215772494371826859813291319375222751305094795675425728182408564558274522963967992781546910733265395947332563394520932505142887918553305306352467447304373372259295459443380469405569879171769953993762744663388239985722947294053757907108367546331877615722590104288895619578901752495020669081076625021163214770514720315389472792191467891559971182516961567291372671947579688767142293319846552171832076004232327386415802978748993660753242864982474489280600744302204417060118578631099603293356328818178572896634732151091405620060560409565035625284794545407963643426451782378531710097744692778111094955323388780592279937535434517665428255834949165850383254748142584556029316243012069601750476560252961356884405002685177231181260180814875394028941578644707123205626339884410660592159898857331555592882408022990420633073515947078750361191124205043402617412369762818188747099295684230728017871326354029642112673433099797424943844892107243825003026226866983578448862151837432265819139124122532528391034798178637586345375411614774163965075195927721599150137472737293524992760084554801949996845421168807731709969436807952393395659665915198682822167085462622043251671378349649779887133474782369641499426230065654122794608575025468569058354562114500702277085040437772509973687218673029844608271348957155117376598568363939318986781742025208952071336868985658891524295393995001598205156305936709527139236557575137955000108410846792219765469113089548262573258857152582397108734256451606452898801201008024992210745167193769989086568676785782076670146501945234883156487194857188700590049906407044580877152762270660495691056322663761258236688641053608772763951580080888334936475572522752739033239683881708243514321155771437905063471685639279330008426171377312425731483461340601049563334659013216404928498434372950069108217626011097243688389865842580082182701300129825322792779087389238072161637330417350578251126747042461831828925706728279280728915636758990881116353786479080947422723355554376170105633032003470542970118032493538690168199660010878359734123013610660949825247322125740453338225234364249591610287114952046054533609963019803066001321366806884960530278025694811058763662204717265110117213301869581493394925971474585543213945491832426068547034293722100025769310278202258231681536248804667195699532057631706811578534886453295472022931504766038028815246151974882057915977537971961474849845409430310771511173466667960083093903337956317909452951062749780207135999355517205177640615662672500676609987516414480935200734592735856618871168661017542569083475613282508089025237086519981001366888411017366439307817315925602878024621
  | 9 => 1025689530004017210499643466246081484678490029004985782280446818928749432824857939875534555670645532896599033216275573150898758582614539889098837052824711654820667782353084373355127685405967376453834833717496172056881092369006244379386901940667726713869796870449725055648145535578653093801323773644129909004771968154183687032871567293862221291497926989689094022508224458371692659062703038292643717068557217122375821518436861084310374167387400682791068169393008499854981241906410189854527366717195728165161314976055763623618717489297971348041013076045343296834036210298150640932245943958777116877719172315605991086529169343029803177643552281523573525879594127288245871380933924301813056666751652906185969141271372650383773502723259792652879628740681553871145796828673354276572539826766735445602808980094391037602406926910149999305926938177127745773484039085976291922758099253968963909367684402151921878907229767526351242973099104385811637712135955973466626658496806485384755350316058153128524448471482993818238895343393759010314627275847122172088675661910223807877453247880691372021717015354488254161569529327308052069663132668328596126745016524401889538686565838450687712859530895750269827581052348154381381760731664931112165716174957906908416338720464818364180734783595850037646210081368574150294344046769705665158436136589619494588747413343170099660793913099189386517439084816240090385360187701649053215114866941712290337921792795927184618840292022367741663339554735964458700539589660894138093830206897209358833056164312472625630577886879617691009687089438524545179120884906564668300657508992330319334725480956609864665453420648074595451087962967189505448529019492024663650027225258607508671534479705964149376243595904705176283545127657836647563344669967966456362633667822831733061426427674456050699511144112533582678297599318766336812998860937419982181036569275233164871417949599476613108015099957954211418311855516918483997085431523881408267478437614984233292137506936025095011687502641640840419421789575271988201049853928723600362161618916168785929674512377132647168674740298619344445249256062021462762722769303842460086061054963287819362333383054126055637604254560173925397012776859699478226823966059605915163872020810517509017931185725681109559869873740967609124187745008027085393435965114690136411105802445708267547736304573973945381815103922422902513434613458232040185167660058889814481198509427492689254200323543637239305465237358781003776752575279155850451456520629053873372130999856837558825488810956068034744339988735862225605929726571710004000880406800984796223749074476064287971889717056876159544979353900388043250976901338593709363
  | _ => 0

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def matrix5 (id : Fin 188) : Bag 4 :=
  fun i j => bagMask5.testBit (id.val*25+i.val*5+j.val)
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def move5 (id : Fin 188) (side take : Bool) : Fin 188 :=
  Fin.ofNat 188 ((moves5 >>> (8*(4*id.val+2*side.toNat+take.toNat)))%256)
set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
private def weight5 (t : Fin 80) (id : Fin 188) :=
  ((weightPage5 (t.val/8)) >>> (6*((t.val%8)*188+id.val)))%64

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
def machine5 : Machine .five 188 where
  matrix := matrix5
  start := 0
  next := move5
  empty := by simp only [ThinWidth.offset,Nat.reduceAdd]; decide +revert +kernel
  correct := by simp only [ThinWidth.offset,Nat.reduceAdd]; decide +revert +kernel

set_option maxRecDepth 96000 in
set_option maxHeartbeats 100000000 in
def certificate5 : Certificate .five 188 where
  toMachine := machine5
  weight := weight5
  initial := by decide
  cost := by simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.block,ThinWidth.offset,Nat.reduceAdd,Nat.reduceMul]; decide +revert +kernel
  endCap := by simp only [ThinWidth.period,ThinWidth.rows,ThinWidth.block,ThinWidth.offset,Nat.reduceAdd,Nat.reduceMul]; decide +revert +kernel

end GridForest.Scan

open SimpleGraph OMA.S_oeis_a398270
namespace GridForest
open Scan

theorem thinOptimal (s : ThinWidth) {N : ℕ} (cert : Certificate s N)
    (tile : ThinTile s.rows s.block s.gain)
    (base : ∀ v, 0<v → v ≤ s.block → Nonempty (ThinSeed s.rows v (s.score v)))
    (w : ℕ) (hw : 0 < w) : Good s.rows w := by
  let v := 1+(w-1)%s.block
  let j := (w-1)/s.block
  have bk : 0<s.block := by cases s <;> decide
  have pos : 0<v := by dsimp [v]; omega
  have bnd : v ≤ s.block := by dsimp [v]; have := Nat.mod_lt (w-1) bk; omega
  have eq : w=v+s.block*j := by
    have div := Nat.mod_add_div (w-1) s.block
    dsimp [v,j]; omega
  obtain ⟨root⟩ := base v pos bnd
  obtain ⟨⟨r,size,_⟩⟩ := iterateThin root tile bk j
  rw [eq]
  refine ⟨r.kept,r.keptTree,fun u hf => ?_⟩
  exact (forestUpper s cert _ u hf).trans_eq ((scoreRepeat s v pos j).trans size.symm)

theorem threeWide (w : ℕ) (hw : 0 < w) : Good 3 w := by
  apply thinOptimal .three certificate3 thinTile3 _ w hw
  intro v lo hi
  change v ≤ 4 at hi
  interval_cases v
  exacts [⟨thin3x1⟩,⟨thin3x2⟩,⟨thin3x3⟩,⟨thin3x4⟩]

theorem fiveWide (w : ℕ) (hw : 0 < w) : Good 5 w := by
  apply thinOptimal .five certificate5 thinTile5 _ w hw
  intro v lo hi
  change v ≤ 8 at hi
  interval_cases v
  exacts [⟨thin5x1⟩,⟨thin5x2⟩,⟨thin5x3⟩,⟨thin5x4⟩,⟨thin5x5⟩,⟨thin5x6⟩,⟨thin5x7⟩,⟨thin5x8⟩]

end GridForest

theorem OMA.solution : type_of% @OMA.S_oeis_a398270.main :=
  GridForest.fullFromThin GridForest.threeWide GridForest.fiveWide
