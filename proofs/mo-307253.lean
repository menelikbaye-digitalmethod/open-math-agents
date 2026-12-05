import OMAStatements.S_mo_307253

namespace Proof_S_mo_307253

open OMA.S_mo_307253

/-
The intersecting-line construction follows DeVos, Dvořák, Fox, McDonald, Mohar
and Scheide, Minimum degree condition forcing complete graph immersion,
Lemma 6.1 (https://arxiv.org/abs/1101.2630). We use nonvertical affine lines
with their points at infinity. In a bipartite graph on two copies of the
points, two stars per branch set give explicit edge-disjoint connected sets.
-/

/-- The first summand is the rook graph. The second supplies private vertices
so that each row and column has size equal to the total number of panels. -/
abbrev Grid (α : Type) := (α × α) ⊕ ((α ⊕ α) × α)

def panelVertex {α : Type} (i : α ⊕ α) : α ⊕ α → Grid α
  | .inl y => .inl (match i with
      | .inl x => (x, y)
      | .inr x => (y, x))
  | .inr y => .inr (i, y)

def panel {α : Type} [Fintype α] (i : α ⊕ α) : Finset (Grid α) :=
  Finset.univ.map ⟨panelVertex i, by
    cases i <;> rintro (x | x) (y | y) <;> simp [panelVertex]⟩

@[simp] lemma core_mem_panel {α : Type} [Fintype α] (i : α ⊕ α) (x y : α) :
    Sum.inl (x, y) ∈ panel i ↔ i = Sum.inl x ∨ i = Sum.inr y := by
  rw [panel, Finset.mem_map]
  constructor
  · rintro ⟨z, -, hz⟩
    cases i <;> cases z <;> simp_all [panelVertex, eq_comm]
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl y, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inl x, Finset.mem_univ _, rfl⟩

@[simp] lemma private_mem_panel {α : Type} [Fintype α] (i j : α ⊕ α) (x : α) :
    Sum.inr (j, x) ∈ panel i ↔ i = j := by
  rw [panel, Finset.mem_map]
  constructor
  · rintro ⟨(y | y), -, hy⟩ <;> cases i <;> simp_all [panelVertex]
  · rintro rfl
    exact ⟨Sum.inr x, Finset.mem_univ _, rfl⟩

def gridGraph (α : Type) [Fintype α] : SimpleGraph (Grid α) where
  Adj u v := u ≠ v ∧ ∃ i : α ⊕ α, u ∈ panel i ∧ v ∈ panel i
  symm := ⟨by
    rintro u v ⟨hne, i, hu, hv⟩
    exact ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨by
    rintro u ⟨hne, _⟩
    exact hne rfl⟩

lemma grid_isEFL (α : Type) [Fintype α] [DecidableEq α] :
    IsEFL (Fintype.card (α ⊕ α)) (gridGraph α) := by
  let e := (Fintype.equivFin (α ⊕ α)).symm
  refine ⟨fun k => panel (e k), ?_, ?_, ?_, ?_⟩
  · intro k
    simp [panel]
  · intro k j hkj
    have hne : e k ≠ e j := fun h => hkj (e.injective h)
    rw [Finset.card_le_one]
    rintro (⟨x, y⟩ | ⟨i, x⟩) hu (⟨z, w⟩ | ⟨j', z⟩) hv <;>
      simp only [Finset.mem_inter, core_mem_panel, private_mem_panel] at hu hv
    · rcases hu with ⟨hu | hu, hv' | hv'⟩ <;>
        rcases hv with ⟨hw | hw, hz | hz⟩ <;> grind
    · exact (hne (hv.1.trans hv.2.symm)).elim
    · exact (hne (hu.1.trans hu.2.symm)).elim
    · exact (hne (hu.1.trans hu.2.symm)).elim
  · rintro (⟨x, y⟩ | ⟨i, x⟩)
    · exact ⟨e.symm (Sum.inl x), by simp⟩
    · exact ⟨e.symm i, by simp⟩
  · intro u v
    change (u ≠ v ∧ ∃ i : α ⊕ α, u ∈ panel i ∧ v ∈ panel i) ↔ _
    constructor
    · rintro ⟨hne, i, hu, hv⟩
      exact ⟨hne, e.symm i, by simpa, by simpa⟩
    · rintro ⟨hne, k, hu, hv⟩
      exact ⟨hne, e k, hu, hv⟩

lemma core_adj_row {α : Type} [Fintype α] {x y z : α} (hne : y ≠ z) :
    (gridGraph α).Adj (Sum.inl (x, y)) (Sum.inl (x, z)) := by
  exact ⟨by simpa, Sum.inl x, by simp, by simp⟩

lemma core_adj_col {α : Type} [Fintype α] {x y z : α} (hne : x ≠ y) :
    (gridGraph α).Adj (Sum.inl (x, z)) (Sum.inl (y, z)) := by
  exact ⟨by simpa, Sum.inr z, by simp, by simp⟩

/-- Two stars with centers in the row copy of a line and leaves in its column
copy. Deleting the diagonal makes each cell determine its line uniquely. -/
def branch {α : Type} (line : Set α) (a b : α) : Set (Grid α)
  | .inl (x, y) => (x = a ∨ x = b) ∧ y ∈ line ∧ x ≠ y
  | .inr _ => False

lemma branch_nonempty {α : Type} {line : Set α} {a b c : α}
    (hc : c ∈ line) (hac : a ≠ c) : (branch line a b).Nonempty :=
  ⟨Sum.inl (a, c), Or.inl rfl, hc, hac⟩

lemma branch_connected {α : Type} [Fintype α] {line : Set α} {a b c : α}
    (hc : c ∈ line) (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) :
    ((gridGraph α).induce (branch line a b)).Connected := by
  let G := (gridGraph α).induce (branch line a b)
  let u : branch line a b := ⟨Sum.inl (a, c), Or.inl rfl, hc, hac⟩
  let v : branch line a b := ⟨Sum.inl (b, c), Or.inr rfl, hc, hbc⟩
  have huv : G.Adj u v := core_adj_col hab
  have alongRow (x y : α) (hxc : Sum.inl (x, c) ∈ branch line a b)
      (hxy : Sum.inl (x, y) ∈ branch line a b) :
      G.Reachable ⟨Sum.inl (x, c), hxc⟩ ⟨Sum.inl (x, y), hxy⟩ := by
    by_cases h : c = y
    · subst y
      exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (show G.Adj _ _ from core_adj_row h)
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
  use u
  rintro ⟨(⟨x, y⟩ | z), h⟩
  · rcases h.1 with heq | heq
    · subst x
      exact alongRow a y u.property h
    · subst x
      exact huv.reachable.trans (alongRow b y v.property h)
  · exact False.elim h

lemma branch_meets_column {α : Type} {line : Set α} {a b y : α}
    (hab : a ≠ b) (hy : y ∈ line) : ∃ x, Sum.inl (x, y) ∈ branch line a b := by
  by_cases hay : a = y
  · exact ⟨b, Or.inr rfl, hy, fun hby => hab (hay.trans hby.symm)⟩
  · exact ⟨a, Or.inl rfl, hy, hay⟩

abbrev PlanePoint (F : Type) := (F × F) ⊕ F

/-- A nonvertical affine line with its slope as its point at infinity. -/
def affineLine {F : Type} [Field F] (l : F × F) : Set (PlanePoint F)
  | .inl (x, y) => y = l.1 * x + l.2
  | .inr s => s = l.1

def pointAt {F : Type} [Field F] (l : F × F) (x : F) : PlanePoint F :=
  Sum.inl (x, l.1 * x + l.2)

lemma affine_lines_meet {F : Type} [Field F] (l m : F × F) :
    ∃ y, y ∈ affineLine l ∧ y ∈ affineLine m := by
  by_cases h : l.1 = m.1
  · exact ⟨Sum.inr l.1, rfl, h⟩
  · let x := (m.2 - l.2) / (l.1 - m.1)
    have hx : (l.1 - m.1) * x = m.2 - l.2 := by
      dsimp [x]
      field_simp [sub_ne_zero.mpr h]
    refine ⟨pointAt l x, rfl, ?_⟩
    change l.1 * x + l.2 = m.1 * x + m.2
    linear_combination hx

lemma affine_line_unique {F : Type} [Field F] {l m : F × F} {x : F}
    {y : PlanePoint F} (hne : pointAt l x ≠ y)
    (hx : pointAt l x ∈ affineLine m) (hyl : y ∈ affineLine l) (hym : y ∈ affineLine m) :
    l = m := by
  change l.1 * x + l.2 = m.1 * x + m.2 at hx
  have hs : l.1 = m.1 := by
    rcases y with ⟨z, w⟩ | s
    · change w = l.1 * z + l.2 at hyl
      change w = m.1 * z + m.2 at hym
      by_contra h
      have heq : x = z := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr h)
        linear_combination hx + hyl - hym
      apply hne
      subst z
      simp [pointAt, hyl]
    · exact hyl.symm.trans hym
  refine Prod.ext hs ?_
  linear_combination hx - x * hs

def affineBranch {F : Type} [Field F] {k : ℕ} (f : Fin k ⊕ Fin k ↪ F)
    (i : (F × F) × Fin k) : Set (Grid (PlanePoint F)) :=
  branch (affineLine i.1) (pointAt i.1 (f (Sum.inl i.2))) (pointAt i.1 (f (Sum.inr i.2)))

lemma pointAt_injective {F : Type} [Field F] {l m : F × F} {x z : F}
    (h : pointAt l x = pointAt m z) : x = z :=
  congrArg Prod.fst (Sum.inl.inj h)

lemma centers_ne {F : Type} [Field F] {k : ℕ} (f : Fin k ⊕ Fin k ↪ F)
    (i : (F × F) × Fin k) :
    pointAt i.1 (f (Sum.inl i.2)) ≠ pointAt i.1 (f (Sum.inr i.2)) := by
  intro h
  exact Sum.inl_ne_inr (f.injective (pointAt_injective h))

lemma affine_branches_disjoint {F : Type} [Field F] {k : ℕ}
    (f : Fin k ⊕ Fin k ↪ F) {i j : (F × F) × Fin k} (hij : i ≠ j) :
    Disjoint (affineBranch f i) (affineBranch f j) := by
  apply Set.disjoint_left.mpr
  rintro (⟨x, y⟩ | z) hi hj
  · have hline (u v : Fin k ⊕ Fin k) (hi' : x = pointAt i.1 (f u))
        (hj' : x = pointAt j.1 (f v)) : i.1 = j.1 ∧ u = v := by
      have heq := hi'.symm.trans hj'
      have hx : pointAt i.1 (f u) ∈ affineLine j.1 := by rw [heq]; rfl
      exact ⟨affine_line_unique (hi' ▸ hi.2.2) hx hi.2.1 hj.2.1,
        f.injective (pointAt_injective heq)⟩
    rcases hi.1 with hl | hr <;> rcases hj.1 with hl' | hr'
    · obtain ⟨heq, hindex⟩ := hline _ _ hl hl'
      exact hij (Prod.ext heq (Sum.inl.inj hindex))
    · exact Sum.inl_ne_inr (hline _ _ hl hr').2
    · exact Sum.inr_ne_inl (hline _ _ hr hl').2
    · obtain ⟨heq, hindex⟩ := hline _ _ hr hr'
      exact hij (Prod.ext heq (Sum.inr.inj hindex))
  · exact hi

lemma affine_complete_minor {F : Type} [Field F] [Fintype F] {k : ℕ}
    (f : Fin k ⊕ Fin k ↪ F) :
    HasCompleteMinor (gridGraph (PlanePoint F)) (Fintype.card ((F × F) × Fin k)) := by
  let e := (Fintype.equivFin ((F × F) × Fin k)).symm
  refine ⟨fun i => affineBranch f (e i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact branch_nonempty (c := Sum.inr (e i).1.1) rfl (by simp [pointAt])
  · intro i j hij
    exact affine_branches_disjoint f (fun heq => hij (e.injective heq))
  · intro i
    exact branch_connected (c := Sum.inr (e i).1.1) rfl
      (by simp [pointAt]) (by simp [pointAt]) (centers_ne f (e i))
  · intro i j hij
    obtain ⟨y, hyi, hyj⟩ := affine_lines_meet (e i).1 (e j).1
    obtain ⟨a, ha⟩ := branch_meets_column (centers_ne f (e i)) hyi
    obtain ⟨b, hb⟩ := branch_meets_column (centers_ne f (e j)) hyj
    have hab : a ≠ b := by
      intro heq
      subst b
      exact (Set.disjoint_left.mp (affine_branches_disjoint f
        (fun h => hij (e.injective h)))) ha hb
    exact ⟨_, ha, _, hb, core_adj_col hab⟩

end Proof_S_mo_307253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307253.main) := by
  intro h
  obtain ⟨C, hC⟩ := h
  let k := 4 * C + 1
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * k)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨f⟩ : Nonempty (Fin k ⊕ Fin k ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card, two_mul] using hp)
  open Proof_S_mo_307253 in
  let _ : DecidableEq (PlanePoint (ZMod p)) := inferInstance
  open Proof_S_mo_307253 in
  have hbound := hC _ _ (gridGraph (PlanePoint (ZMod p))) (grid_isEFL _) _
    (affine_complete_minor f)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hbound
  have hp2 : p ≤ p * p := calc
    p = p * 1 := by simp
    _ ≤ p * p := Nat.mul_le_mul_left p hprime.one_lt.le
  have hCbound :
      C * (p * p + p + (p * p + p)) ≤ (p * p) * (4 * C) := calc
    C * (p * p + p + (p * p + p)) ≤ C * (p * p + p * p + (p * p + p * p)) :=
      Nat.mul_le_mul_left C (Nat.add_le_add (Nat.add_le_add_left hp2 _) (Nat.add_le_add_left hp2 _))
    _ = (p * p) * (4 * C) := by ring
  have hlt : p * p * (4 * C) < p * p * k :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.mul_pos hprime.pos hprime.pos)
  exact (not_lt_of_ge (hbound.trans hCbound)) hlt
