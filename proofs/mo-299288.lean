import OMAStatements.S_mo_299288
import Mathlib

namespace OMA.P299288

open OMA.S_mo_299288 SimpleGraph

abbrev W := Fin 3 → Bool

abbrev v0 : W := ![false, false, false]
abbrev v1 : W := ![false, false, true]
abbrev v2 : W := ![false, true, false]
abbrev v3 : W := ![false, true, true]
abbrev v4 : W := ![true, false, false]
abbrev v5 : W := ![true, false, true]
abbrev v6 : W := ![true, true, false]
abbrev v7 : W := ![true, true, true]

abbrev E0 : Sym2 W := s(v0, v1)
abbrev E1 : Sym2 W := s(v0, v2)
abbrev E2 : Sym2 W := s(v0, v4)
abbrev E3 : Sym2 W := s(v1, v3)
abbrev E4 : Sym2 W := s(v1, v5)
abbrev E5 : Sym2 W := s(v2, v3)
abbrev E6 : Sym2 W := s(v2, v6)
abbrev E7 : Sym2 W := s(v3, v7)
abbrev E8 : Sym2 W := s(v4, v5)
abbrev E9 : Sym2 W := s(v4, v6)
abbrev E10 : Sym2 W := s(v5, v7)
abbrev E11 : Sym2 W := s(v6, v7)

/-- 0/1 indicator of an edge in the edge list of a walk. -/
def b {a : W} (p : (Q 3).Walk a a) (e : Sym2 W) : ℕ := if e ∈ p.edges then 1 else 0

lemma b_le {a : W} (p : (Q 3).Walk a a) (e : Sym2 W) : b p e ≤ 1 := by
  unfold b; split <;> simp

/-- In a cycle every vertex of the support lies on exactly two edges. -/
lemma deg {a : W} (p : (Q 3).Walk a a) (hp : p.IsCycle) (v : W) (hv : v ∈ p.support)
    (n1 n2 n3 : W) (e1 e2 e3 : Sym2 W)
    (hn : ∀ w, (Q 3).Adj v w ↔ w = n1 ∨ w = n2 ∨ w = n3)
    (h12 : n1 ≠ n2) (h13 : n1 ≠ n3) (h23 : n2 ≠ n3)
    (he1 : e1 = s(v, n1)) (he2 : e2 = s(v, n2)) (he3 : e3 = s(v, n3)) :
    b p e1 + b p e2 + b p e3 = 2 := by
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hv
  have hset : p.toSubgraph.neighborSet v =
      ↑(({n1, n2, n3} : Finset W).filter (fun w => s(v, w) ∈ p.edges)) := by
    ext w
    simp only [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges, Finset.coe_filter,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨(hn w).1 (p.adj_of_mem_edges h), h⟩
    · exact fun h => h.2
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at h2
  subst he1 he2 he3
  unfold b
  omega

/-- A Hamiltonian cycle crosses every cut. -/
lemma cut {a : W} (p : (Q 3).Walk a a) (hp : p.IsHamiltonianCycle) (S : Finset W) (u w : W)
    (c1 c2 c3 c4 : Sym2 W) (hu : u ∈ S) (hw : w ∉ S)
    (hc : ∀ x y, (Q 3).Adj x y → x ∈ S → y ∉ S → s(x, y) = c1 ∨ s(x, y) = c2 ∨
      s(x, y) = c3 ∨ s(x, y) = c4) :
    1 ≤ b p c1 + b p c2 + b p c3 + b p c4 := by
  have key : ∃ x y, (Q 3).Adj x y ∧ x ∈ S ∧ y ∉ S ∧ s(x, y) ∈ p.edges := by
    by_cases ha : a ∈ S
    · obtain ⟨d, hd, h1, h2⟩ :=
        (p.takeUntil w (hp.mem_support w)).exists_boundary_dart (S : Set W) ha hw
      refine ⟨d.fst, d.snd, d.adj, h1, h2, p.edges_takeUntil_subset_edges (hp.mem_support w) ?_⟩
      exact List.mem_map_of_mem (f := Dart.edge) hd
    · obtain ⟨d, hd, h1, h2⟩ :=
        (p.takeUntil u (hp.mem_support u)).exists_boundary_dart ((S : Set W)ᶜ) ha (by simpa using hu)
      refine ⟨d.snd, d.fst, d.adj.symm, by simpa using h2, by simpa using h1, ?_⟩
      rw [Sym2.eq_swap]
      exact p.edges_takeUntil_subset_edges (hp.mem_support u) (List.mem_map_of_mem (f := Dart.edge) hd)
  obtain ⟨x, y, hxy, hx, hy, he⟩ := key
  rcases hc x y hxy hx hy with h | h | h | h <;> rw [h] at he <;>
    simp only [b, he, if_true] <;> omega

/-- The separating inequality, valid on every Hamiltonian cycle of Q_3. -/
lemma sep {a : W} (p : (Q 3).Walk a a) (hp : p.IsHamiltonianCycle) :
    b p E1 + b p E7 ≤ 1 + b p E8 := by
  have hc := hp.isCycle
  have d0 := deg p hc v0 (hp.mem_support _) v1 v2 v4 E0 E1 E2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d1 := deg p hc v1 (hp.mem_support _) v0 v3 v5 E0 E3 E4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d2 := deg p hc v2 (hp.mem_support _) v0 v3 v6 E1 E5 E6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d3 := deg p hc v3 (hp.mem_support _) v1 v2 v7 E3 E5 E7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d4 := deg p hc v4 (hp.mem_support _) v0 v5 v6 E2 E8 E9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d5 := deg p hc v5 (hp.mem_support _) v1 v4 v7 E4 E8 E10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d6 := deg p hc v6 (hp.mem_support _) v2 v4 v7 E6 E9 E11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d7 := deg p hc v7 (hp.mem_support _) v3 v5 v6 E7 E10 E11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c0 := cut p hp {v0, v1, v2, v3} v0 v4 E2 E4 E6 E7 (by decide) (by decide) (by decide)
  have c1 := cut p hp {v0, v1, v4, v5} v0 v2 E1 E3 E9 E10 (by decide) (by decide) (by decide)
  have c2 := cut p hp {v0, v2, v4, v6} v0 v1 E0 E5 E8 E11 (by decide) (by decide) (by decide)
  have := b_le p E0; have := b_le p E1; have := b_le p E2; have := b_le p E3
  have := b_le p E4; have := b_le p E5; have := b_le p E6; have := b_le p E7
  have := b_le p E8; have := b_le p E9; have := b_le p E10; have := b_le p E11
  omega

/-- Twice the counterexample vector, as a function on unordered pairs. -/
def gN (e : Sym2 W) : ℕ := if e = E1 ∨ e = E4 ∨ e = E7 ∨ e = E9 then 2 else 1

lemma deg_nat : ∀ v : W, ∑ e ∈ (Q 3).edgeFinset, (if v ∈ e then gN e else 0) = 4 := by
  decide +kernel

lemma sub_nat : ∀ S : Finset W, S.Nonempty → S ≠ Finset.univ →
    ∑ e ∈ (Q 3).edgeFinset, (if e ∈ S.sym2 then gN e else 0) + 2 ≤ 2 * S.card := by
  decide +kernel

lemma sum_edges (F : Sym2 W → ℝ) :
    ∑ e : (Q 3).edgeSet, F e = ∑ e ∈ (Q 3).edgeFinset, F e :=
  (Finset.sum_subtype _ (fun _ => mem_edgeFinset) F).symm

/-- The counterexample: 1 on the matching E1, E4, E7, E9 and 1/2 elsewhere. -/
noncomputable def x0 : (Q 3).edgeSet → ℝ := fun e => (gN e : ℝ) / 2

lemma x0_mem : x0 ∈ P 3 := by
  refine ⟨fun e => ?_, fun v => ?_, fun S hS hSu => ?_⟩
  · unfold x0 gN
    split <;> norm_num
  · rw [Finset.sum_filter]
    refine (sum_edges (fun e => if v ∈ e then (gN e : ℝ) / 2 else 0)).trans ?_
    have h : ∀ e : Sym2 W, (if v ∈ e then (gN e : ℝ) / 2 else 0) =
        ((if v ∈ e then gN e else 0 : ℕ) : ℝ) / 2 := by
      intro e; split <;> simp
    simp_rw [h, ← Finset.sum_div, ← Nat.cast_sum, deg_nat v]
    norm_num
  · rw [Finset.sum_filter]
    refine (sum_edges (fun e => if e ∈ S.sym2 then (gN e : ℝ) / 2 else 0)).trans_le ?_
    have h : ∀ e : Sym2 W, (if e ∈ S.sym2 then (gN e : ℝ) / 2 else 0) =
        ((if e ∈ S.sym2 then gN e else 0 : ℕ) : ℝ) / 2 := by
      intro e; split <;> simp
    have h2 := sub_nat S hS hSu
    simp_rw [h, ← Finset.sum_div, ← Nat.cast_sum]
    have h3 : ((∑ e ∈ (Q 3).edgeFinset, (if e ∈ S.sym2 then gN e else 0) : ℕ) : ℝ) + 2 ≤
        2 * (S.card : ℝ) := by exact_mod_cast h2
    linarith

lemma hE1 : E1 ∈ (Q 3).edgeSet := by decide
lemma hE7 : E7 ∈ (Q 3).edgeSet := by decide
lemma hE8 : E8 ∈ (Q 3).edgeSet := by decide

/-- The separating functional. -/
def phi (y : (Q 3).edgeSet → ℝ) : ℝ := y ⟨E1, hE1⟩ + y ⟨E7, hE7⟩ - y ⟨E8, hE8⟩

lemma H_sub : H 3 ⊆ {y | phi y ≤ 1} := by
  refine convexHull_min ?_ ?_
  · rintro y ⟨a, p, hp, rfl⟩
    have h := sep p hp
    have c1 : incidence p ⟨E1, hE1⟩ = (b p E1 : ℝ) := by
      unfold incidence b; split <;> simp
    have c7 : incidence p ⟨E7, hE7⟩ = (b p E7 : ℝ) := by
      unfold incidence b; split <;> simp
    have c8 : incidence p ⟨E8, hE8⟩ = (b p E8 : ℝ) := by
      unfold incidence b; split <;> simp
    show phi (incidence p) ≤ 1
    unfold phi
    rw [c1, c7, c8]
    have h' : (b p E1 : ℝ) + b p E7 ≤ 1 + b p E8 := by exact_mod_cast h
    linarith
  · intro y hy z hz s t hs ht hst
    simp only [Set.mem_ofPred_eq, phi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
    nlinarith

lemma x0_not_mem : x0 ∉ H 3 := by
  intro h
  have h1 := H_sub h
  simp only [Set.mem_ofPred_eq, phi, x0, gN] at h1
  norm_num at h1

end OMA.P299288

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299288.main) := by
  intro h
  exact OMA.P299288.x0_not_mem (h 3 ▸ OMA.P299288.x0_mem)
