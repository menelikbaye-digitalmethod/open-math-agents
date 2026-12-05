import OMAStatements.S_arxiv_2006_06551

/-!
# Rainbow connection is not bounded by a multiple of the induced tree number (arXiv 2006.06551)

Source: L. Sunil Chandran, Davis Issac, Juho Lauri, Erik Jan van Leeuwen, *Upper bounding
rainbow connection number by forest number*, arXiv:2006.06551, Section 1.

The example of the source: `K_m` with a pendant vertex attached to each vertex, on the vertex
type `Fin m × Bool` (`(a, true)` the clique vertices, `(a, false)` the pendant vertices).
* In a rainbow-connecting colouring the `m` pendant edges get pairwise distinct colours: a path
  between two pendant vertices starts and ends with their pendant edges. So `rc ≥ m`.
* An induced tree contains at most two clique vertices (three would form a triangle), and a
  pendant vertex whose neighbour is missing is isolated, so an induced tree has at most `4`
  vertices.
Taking `m = 4 c + 1` gives `c * t < rc`.
-/

namespace OMA.P_arxiv_2006_06551

open OMA.S_arxiv_2006_06551 SimpleGraph

/-- `K_m` with a pendant vertex at each vertex. -/
def H (m : ℕ) : SimpleGraph (Fin m × Bool) :=
  SimpleGraph.fromRel fun p q => (p.2 = true ∧ q.2 = true) ∨ p.1 = q.1

theorem H_adj {m : ℕ} {p q : Fin m × Bool} :
    (H m).Adj p q ↔ p ≠ q ∧ ((p.2 = true ∧ q.2 = true) ∨ p.1 = q.1) := by
  simp only [H, fromRel_adj]
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, h1⟩
    · refine ⟨h, ?_⟩
      rcases h1 with ⟨a, b⟩ | e
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr e.symm
  · rintro ⟨h, h1⟩
    exact ⟨h, Or.inl h1⟩

theorem adj_false {m : ℕ} {a : Fin m} {w : Fin m × Bool} (h : (H m).Adj (a, false) w) :
    w = (a, true) := by
  rw [H_adj] at h
  obtain ⟨hne, h | h⟩ := h
  · simp at h
  · obtain ⟨w1, w2⟩ := w
    simp only at h
    subst h
    cases w2
    · exact absurd rfl hne
    · rfl

theorem first_adj {W : Type} {G : SimpleGraph W} {u v : W} (p : G.Walk u v) (h : u ≠ v) :
    ∃ w, G.Adj u w := by
  cases p with
  | nil => exact absurd rfl h
  | cons h' _ => exact ⟨_, h'⟩

theorem pendant_mem {m : ℕ} {a : Fin m} {v : Fin m × Bool} (p : (H m).Walk (a, false) v)
    (h : (a, false) ≠ v) : s((a, false), (a, true)) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons h' q =>
    have e := adj_false h'
    subst e
    simp

theorem H_connected {m : ℕ} (hm : 0 < m) : (H m).Connected := by
  have hne : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, true)⟩
  have key : ∀ x : Fin m × Bool, (H m).Reachable (⟨0, hm⟩, true) x := by
    have ht : ∀ a : Fin m, (H m).Reachable (⟨0, hm⟩, true) (a, true) := by
      intro a
      by_cases ha : (⟨0, hm⟩ : Fin m) = a
      · rw [ha]
      · apply Adj.reachable
        rw [H_adj]
        refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
        intro e
        exact ha (congrArg Prod.fst e)
    rintro ⟨a, b⟩
    cases b
    · refine (ht a).trans (Adj.reachable ?_)
      rw [H_adj]
      exact ⟨by simp, Or.inr rfl⟩
    · exact ht a
  exact ⟨fun x y => (key x).symm.trans (key y)⟩

theorem rc_ge {m : ℕ} (hm : 0 < m) : m ≤ rc (H m) := by
  classical
  have hconn := H_connected hm
  apply le_csInf
  · let e := Fintype.equivFin (Sym2 (Fin m × Bool))
    refine ⟨_, fun x => e x, ?_⟩
    intro u v
    let p := (hconn.preconnected u v).some.bypass
    refine ⟨p, Walk.bypass_isPath _, ?_⟩
    exact (Walk.bypass_isPath _).isTrail.edges_nodup.map e.injective
  · rintro k ⟨col, hcol⟩
    let f : Fin m → Fin k := fun a => col s((a, false), (a, true))
    have hf : Function.Injective f := by
      intro a b hab
      by_contra hne
      obtain ⟨p, -, hnd⟩ := hcol (a, false) (b, false)
      have hab' : ((a, false) : Fin m × Bool) ≠ (b, false) := by
        intro e; exact hne (congrArg Prod.fst e)
      have h1 := pendant_mem p hab'
      have h2 : s((b, false), (b, true)) ∈ p.edges := by
        have := pendant_mem p.reverse (Ne.symm hab')
        rw [Walk.edges_reverse, List.mem_reverse] at this
        exact this
      have := List.inj_on_of_nodup_map hnd h1 h2 hab
      rw [Sym2.eq_iff] at this
      rcases this with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hne (congrArg Prod.fst e1)
      · simp at e1
    simpa using Fintype.card_le_of_injective f hf

theorem tree_card_le {m : ℕ} (S : Finset (Fin m × Bool))
    (hT : ((H m).induce (S : Set (Fin m × Bool))).IsTree) : S.card ≤ 4 := by
  classical
  by_cases hpend : ∃ a : Fin m, (a, false) ∈ S ∧ (a, true) ∉ S
  · obtain ⟨a, ha1, ha2⟩ := hpend
    have : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      have hall : ∀ x ∈ S, x = (a, false) := by
        intro x hx
        by_contra hxa
        obtain ⟨p⟩ := hT.connected.preconnected
          (⟨(a, false), ha1⟩ : (S : Set (Fin m × Bool))) ⟨x, hx⟩
        have hne : (⟨(a, false), ha1⟩ : (S : Set (Fin m × Bool))) ≠ ⟨x, hx⟩ := by
          intro e; exact hxa (congrArg Subtype.val e).symm
        obtain ⟨w, hw⟩ := first_adj p hne
        have hw' : (H m).Adj (a, false) w.1 := hw
        have := adj_false hw'
        exact ha2 (this ▸ w.2)
      intro x hx y hy
      rw [hall x hx, hall y hy]
    omega
  · push Not at hpend
    set A := S.filter (fun x => x.2 = true) with hA
    have hA2 : A.card ≤ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
      rw [hA, Finset.mem_filter] at hx hy hz
      have hadj : ∀ {u v : Fin m × Bool} (hu : u ∈ S) (hv : v ∈ S), u ≠ v → u.2 = true →
          v.2 = true → ((H m).induce (S : Set (Fin m × Bool))).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v hu hv huv hu2 hv2
        show (H m).Adj u v
        rw [H_adj]
        exact ⟨huv, Or.inl ⟨hu2, hv2⟩⟩
      have hcl := hT.isAcyclic.cliqueFree (n := 3) le_rfl
      apply hcl {⟨x, hx.1⟩, ⟨y, hy.1⟩, ⟨z, hz.1⟩}
      rw [is3Clique_triple_iff]
      exact ⟨hadj _ _ hxy hx.2 hy.2, hadj _ _ hxz hx.2 hz.2, hadj _ _ hyz hy.2 hz.2⟩
    have hB : (S.filter (fun x => ¬ x.2 = true)).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun x => (x.1, true))
      · intro x hx
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx
        rw [hA, Finset.coe_filter, Set.mem_ofPred_eq]
        obtain ⟨x1, x2⟩ := x
        simp only [Bool.not_eq_true] at hx
        obtain ⟨hx1, hx2⟩ := hx
        subst hx2
        exact ⟨hpend x1 hx1, rfl⟩
      · intro x hx y hy hxy
        rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        simp only [Bool.not_eq_true] at hx hy
        obtain ⟨-, rfl⟩ := hx
        obtain ⟨-, rfl⟩ := hy
        simp only [Prod.mk.injEq, and_true] at hxy
        rw [hxy]
    have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x.2 = true)
    rw [← hA] at this
    omega

theorem t_le (m : ℕ) : t (H m) ≤ 4 := by
  apply csSup_le'
  rintro n ⟨S, rfl, hS⟩
  exact tree_card_le S hS

theorem main_proof :
    ∀ c : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ c * t G < rc G := by
  intro c
  refine ⟨Fin (4 * c + 1) × Bool, inferInstance, H (4 * c + 1), H_connected (by omega), ?_⟩
  have h1 := t_le (4 * c + 1)
  have h2 := rc_ge (m := 4 * c + 1) (by omega)
  have : c * t (H (4 * c + 1)) ≤ c * 4 := Nat.mul_le_mul_left c h1
  omega

end OMA.P_arxiv_2006_06551

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_06551.main :=
  OMA.P_arxiv_2006_06551.main_proof
