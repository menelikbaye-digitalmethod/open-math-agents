import OMAStatements.S_mo_229156
-- Credit (solver): @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

open OMA.S_mo_229156

namespace OMA.P_mo_229156

open Classical

/-- The tree edges: the path `0 - 1 - 2 - 3`. -/
def r (i j : Fin 4) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 3)

def T4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel r

def G4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => r i j ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3)

noncomputable def w4 (s : Sym2 (Fin 4)) : ℝ :=
  if s = s(0, 1) ∨ s = s(2, 3) then -3 else if s = s(1, 2) then 1 else 2

lemma T4_le : T4 ≤ G4 := by
  intro i j h
  simp only [T4, G4, SimpleGraph.fromRel_adj] at h ⊢
  tauto

lemma T01 : T4.Adj 0 1 := by simp [T4, r]
lemma T12 : T4.Adj 1 2 := by simp [T4, r]
lemma T23 : T4.Adj 2 3 := by simp [T4, r]
lemma T10 : T4.Adj 1 0 := T01.symm
lemma T21 : T4.Adj 2 1 := T12.symm
lemma T32 : T4.Adj 3 2 := T23.symm

lemma T4_conn : T4.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h1 : T4.Reachable 0 1 := T01.reachable
  have h2 : T4.Reachable 0 2 := h1.trans T12.reachable
  have h3 : T4.Reachable 0 3 := h2.trans T23.reachable
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h1
  · exact h2
  · exact h3

lemma T4_edgeSet : T4.edgeSet = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [SimpleGraph.mem_edgeSet, T4, SimpleGraph.fromRel_adj, r, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> simp

lemma T4_tree : T4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T4_conn, ?_⟩
  rw [T4_edgeSet]
  simp [Set.ncard_insert_of_notMem, Nat.card_eq_fintype_card]

lemma T4_edgeFinset [Fintype T4.edgeSet] : T4.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e
  simp [SimpleGraph.mem_edgeFinset, T4_edgeSet]

lemma w4_ge (e : Sym2 (Fin 4)) : -3 ≤ w4 e := by
  unfold w4; split_ifs <;> norm_num

lemma w4_ge_one (e : Sym2 (Fin 4)) (he : e ∉ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4)))) :
    1 ≤ w4 e := by
  unfold w4
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rw [if_neg he]; split_ifs <;> norm_num

lemma weight_T4 : treeWeight w4 T4 = -5 := by
  unfold treeWeight
  rw [T4_edgeFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [w4]
  norm_num

lemma weight_tree_ge (T' : SimpleGraph (Fin 4)) (hT : T'.IsTree) : -5 ≤ treeWeight w4 T' := by
  unfold treeWeight
  have hc : T'.edgeFinset.card = 3 := by
    have := hT.card_edgeFinset
    simp at this
    omega
  set S := T'.edgeFinset
  have : ∃ e ∈ S, e ∉ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
    by_contra hne
    push_neg at hne
    have := Finset.card_le_card (show S ⊆ {s(0, 1), s(2, 3)} from hne)
    have h2 : ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2 := by decide
    omega
  obtain ⟨e, heS, heN⟩ := this
  rw [← Finset.add_sum_erase S w4 heS]
  have h1 := w4_ge_one e heN
  have h2 : (S.erase e).card • (-3 : ℝ) ≤ ∑ x ∈ S.erase e, w4 x :=
    Finset.card_nsmul_le_sum _ _ _ (fun x _ => w4_ge x)
  rw [Finset.card_erase_of_mem heS, hc] at h2
  simp at h2
  linarith

lemma T4_mst : IsMST G4 w4 T4 := by
  refine ⟨T4_le, T4_tree, fun T' _ hT' => ?_⟩
  rw [weight_T4]
  exact weight_tree_ge T' hT'

lemma G4_conn : G4.Connected := by
  have h := T4_conn
  exact h.mono T4_le

lemma G01 : G4.Adj 0 1 := by simp [G4, r]
lemma G13 : G4.Adj 1 3 := by simp [G4, r]
lemma G32 : G4.Adj 3 2 := by simp [G4, r]
lemma G20 : G4.Adj 2 0 := by simp [G4, r]

lemma negcycle : HasNegativeCycle G4 w4 := by
  refine ⟨0, .cons G01 (.cons G13 (.cons G32 (.cons G20 .nil))), ?_, ?_⟩
  · simp [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff]
  · simp [walkWeight, w4]
    norm_num

lemma path_eq {u v : Fin 4} (p q : T4.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  have := (T4_tree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩
  exact congrArg Subtype.val this

lemma key02 (p : T4.Walk 0 2) (hp : p.IsPath) : 0 ≤ walkWeight w4 p + w4 s(0, 2) := by
  have hq : (SimpleGraph.Walk.cons T01 (.cons T12 .nil) : T4.Walk 0 2).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  rw [path_eq p _ hp hq]
  simp [walkWeight, w4]
  norm_num

lemma key20 (p : T4.Walk 2 0) (hp : p.IsPath) : 0 ≤ walkWeight w4 p + w4 s(2, 0) := by
  have hq : (SimpleGraph.Walk.cons T21 (.cons T10 .nil) : T4.Walk 2 0).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  rw [path_eq p _ hp hq]
  simp [walkWeight, w4]
  norm_num

lemma key13 (p : T4.Walk 1 3) (hp : p.IsPath) : 0 ≤ walkWeight w4 p + w4 s(1, 3) := by
  have hq : (SimpleGraph.Walk.cons T12 (.cons T23 .nil) : T4.Walk 1 3).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  rw [path_eq p _ hp hq]
  simp [walkWeight, w4]
  norm_num

lemma key31 (p : T4.Walk 3 1) (hp : p.IsPath) : 0 ≤ walkWeight w4 p + w4 s(3, 1) := by
  have hq : (SimpleGraph.Walk.cons T32 (.cons T21 .nil) : T4.Walk 3 1).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  rw [path_eq p _ hp hq]
  simp [walkWeight, w4]
  norm_num

lemma not_fires : ¬ TestFires G4 w4 T4 := by
  rintro ⟨u, v, hG, hT, p, hp, hneg⟩
  have hcases : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
    simp only [G4, T4, SimpleGraph.fromRel_adj, r] at hG hT
    fin_cases u <;> fin_cases v <;> simp_all
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [key02 p hp]
  · linarith [key20 p hp]
  · linarith [key13 p hp]
  · linarith [key31 p hp]

end OMA.P_mo_229156

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229156.main) := by
  intro h
  exact OMA.P_mo_229156.not_fires
    ((h 4 OMA.P_mo_229156.G4 OMA.P_mo_229156.w4 OMA.P_mo_229156.G4_conn
      OMA.P_mo_229156.T4 OMA.P_mo_229156.T4_mst).1 OMA.P_mo_229156.negcycle)
