import OMAStatements.S_oeis_a063524
import Mathlib

/-!
# OEIS A063524: no Hamiltonian circuit of the 2n x 2n lattice is invariant under all symmetries of the square when n > 1

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Only the diagonal reflection t(i,j) = (j,i) is needed. Suppose G is an invariant Hamiltonian circuit
and n >= 2. A lattice neighbour of a diagonal node is never on the diagonal, and a lattice edge
never joins a node above the diagonal to a node below it. Let d = (0,0), with G-neighbours a and b;
t fixes d and moves a, so t(a) = b. Follow the circuit from d through a: the nodes stay on one side
of the diagonal until the first diagonal node d' is reached, d' different from d. The mirror image
of this arc is the arc that leaves d through b, and it ends at t(d') = d'. The two arcs together are
a closed circuit inside G, so they are all of G (every node on them already has its two G-neighbours
on them, and G is connected). Hence G contains only the two diagonal nodes d and d', but there are
2n >= 4 of them. For n = 1 the lattice is a 4-cycle, the only spanning subgraph with all degrees 2
is the lattice itself, and it is invariant.
-/

open OMA.S_oeis_a063524

namespace OMA.A063524Proof

/- Fold along the diagonal. Lattice edges cannot cross from strictly above to
strictly below the diagonal, so reflection invariance makes this a surjective
graph homomorphism to the induced graph on the upper triangle. -/
abbrev Upper (n : ℕ) := {u : Node n // u.1 ≤ u.2}

def fold {n : ℕ} (u : Node n) : Upper n :=
  if h : u.1 ≤ u.2 then ⟨u, h⟩ else ⟨diag u, by simpa [diag] using le_of_not_ge h⟩

lemma fold_surjective {n : ℕ} : Function.Surjective (@fold n) := by
  intro u
  refine ⟨u.val, ?_⟩
  simp [fold, u.property]

lemma diagonal_of_cross {n : ℕ} {u v : Node n} (h : (lattice n).Adj u v)
    (hu : u.1 ≤ u.2) (hv : ¬ v.1 ≤ v.2) : u.1 = u.2 := by
  simp only [lattice] at h
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> apply Fin.ext <;>
    simp only [Fin.le_def, Fin.ext_iff] at * <;> omega

lemma diagonal_neighbor_ne {n : ℕ} {u v : Node n} (h : (lattice n).Adj u v)
    (hu : u.1 = u.2) : v.1 ≠ v.2 := by
  intro hv
  simp only [lattice] at h
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;>
    simp only [Fin.ext_iff] at * <;> omega

lemma diag_fixed {n : ℕ} {u : Node n} (h : u.1 = u.2) : diag u = u := by
  ext <;> simp [diag, h]

lemma folded_connected {n : ℕ} {G : SimpleGraph (Node n)}
    (hG : IsHamiltonianCircuit G) (ht : IsD4Invariant G) :
    (G.induce {u | u.1 ≤ u.2}).Connected := by
  let f : G →g G.induce {u | u.1 ≤ u.2} := {
    toFun := fold
    map_rel' := by
      intro u v h
      change G.Adj (fold u).val (fold v).val
      by_cases hu : u.1 ≤ u.2 <;> by_cases hv : v.1 ≤ v.2
      · simpa [fold, hu, hv] using h
      · have hd := diag_fixed (diagonal_of_cross (hG.1 h) hu hv)
        simpa [fold, hu, hv, hd] using (ht u v).2.mpr h
      · have hd := diag_fixed (diagonal_of_cross (hG.1 h.symm) hv hu)
        simpa [fold, hu, hv, hd] using (ht u v).2.mpr h
      · simpa [fold, hu, hv] using (ht u v).2.mpr h }
  exact hG.2.1.map f fold_surjective

lemma two_neighbors {n : ℕ} {G : SimpleGraph (Node n)}
    (hG : IsHamiltonianCircuit G) {u a b v : Node n}
    (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) (hv : G.Adj u v) :
    v = a ∨ v = b := by
  have he : ({a, b} : Set (Node n)) = G.neighborSet u :=
    Set.eq_of_subset_of_ncard_le (by intro w hw; rcases hw with rfl | rfl <;> assumption)
      (by rw [hG.2.2 u, Set.ncard_pair hab])
  have : v ∈ ({a, b} : Set (Node n)) := he.symm ▸ hv
  simpa using this

lemma upper_neighbor_unique {n : ℕ} {G : SimpleGraph (Node n)}
    (hG : IsHamiltonianCircuit G) (ht : IsD4Invariant G)
    {u a b : Upper n} (hu : u.val.1 = u.val.2)
    (ha : G.Adj u.val a.val) (hb : G.Adj u.val b.val) : a = b := by
  have hna := diagonal_neighbor_ne (hG.1 ha) hu
  have hnb := diagonal_neighbor_ne (hG.1 hb) hu
  have ham : G.Adj u.val (diag a.val) := by
    simpa [diag_fixed hu] using (ht u.val a.val).2.mpr ha
  have hne : a.val ≠ diag a.val := by
    intro h
    exact hna (congrArg Prod.fst h)
  rcases two_neighbors hG ha ham hne hb with h | h
  · exact Subtype.ext h.symm
  · have ha' := a.property
    have hb' := b.property
    have he1 := congrArg Prod.fst h
    have he2 := congrArg Prod.snd h
    simp only [diag, Fin.le_def, Fin.ext_iff] at *
    omega

lemma n_le_one {n : ℕ} {G : SimpleGraph (Node n)}
    (hG : IsHamiltonianCircuit G) (ht : IsD4Invariant G) : n ≤ 1 := by
  classical
  let F : SimpleGraph (Upper n) := G.induce {u : Node n | u.1 ≤ u.2}
  have hconn : F.Connected := folded_connected hG ht
  have hdeg (u : Upper n) : F.degree u ≤ 2 := by
    have hinj : Function.Injective
        (fun w : F.neighborSet u => (⟨w.val.val, w.property⟩ : G.neighborSet u.val)) := by
      intro a b h
      have he : a.val.val = b.val.val := congrArg (fun w : G.neighborSet u.val => w.val) h
      exact Subtype.ext (Subtype.ext he)
    have hc := Fintype.card_le_of_injective _ hinj
    have hgcard : Fintype.card (G.neighborSet u.val) = 2 := by
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hG.2.2 u.val
    rw [hgcard] at hc
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc
  have hdiag (u : Upper n) (hu : u.val.1 = u.val.2) : F.degree u ≤ 1 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.card_le_one_iff_subsingleton.mpr
    constructor
    intro a b
    exact Subtype.ext (upper_neighbor_unique hG ht hu a.property b.property)
  have hc : (∑ u : Upper n, if u.val.1 = u.val.2 then 1 else 0) = 2 * n := by
    let e : {u : Upper n // u.val.1 = u.val.2} ≃ Fin (2 * n) := {
      toFun := fun u => u.val.val.1
      invFun := fun i => ⟨⟨(i, i), le_rfl⟩, rfl⟩
      left_inv := by
        intro u
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl u.property
      right_inv := fun _ => rfl }
    have h := Fintype.card_congr e
    simpa [Fintype.card_subtype, Finset.sum_boole] using h
  -- The degree sum is at most twice the vertex count minus the 2n diagonal vertices.
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (f := fun u : Upper n => F.degree u + if u.val.1 = u.val.2 then 1 else 0)
    (g := fun _ => 2) (fun u _ => by
      by_cases hu : u.val.1 = u.val.2
      · simpa [hu] using Nat.add_le_add_right (hdiag u hu) 1
      · simpa [hu] using hdeg u)
  rw [Finset.sum_add_distrib, hc, F.sum_degrees_eq_twice_card_edges] at hs
  have he := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← F.edgeFinset_card] at he
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

lemma lattice_one_degree (v : Node 1) : ((lattice 1).neighborSet v).ncard = 2 := by
  apply Set.ncard_eq_two.mpr
  refine ⟨(v.1, v.2.rev), (v.1.rev, v.2), ?_, ?_⟩
  · rcases v with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  · ext w
    rcases v with ⟨i, j⟩
    rcases w with ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [lattice, SimpleGraph.neighborSet, Fin.rev]

lemma lattice_one_connected : (lattice 1).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0, 0), ?_⟩
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simp [lattice]
  · apply SimpleGraph.Adj.reachable
    simp [lattice]
  · apply SimpleGraph.Reachable.trans (v := ((0, 1) : Node 1))
    · apply SimpleGraph.Adj.reachable
      simp [lattice]
    · apply SimpleGraph.Adj.reachable
      simp [lattice]

lemma lattice_one_invariant : IsD4Invariant (lattice 1) := by
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [lattice, rot, diag, Fin.rev]

lemma lattice_one_unique {G : SimpleGraph (Node 1)} (hG : IsHamiltonianCircuit G) :
    G = lattice 1 := by
  have he (v : Node 1) : G.neighborSet v = (lattice 1).neighborSet v :=
    Set.eq_of_subset_of_ncard_le (fun _ h => hG.1 h)
      (by rw [lattice_one_degree, hG.2.2])
  ext u v
  exact Set.ext_iff.mp (he u) v

end OMA.A063524Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a063524.main := by
  intro n hn
  classical
  by_cases h : n = 1
  · subst n
    have he : {G : SimpleGraph (Node 1) | IsHamiltonianCircuit G ∧ IsD4Invariant G} =
        {lattice 1} := by
      ext G
      constructor
      · intro hG
        exact OMA.A063524Proof.lattice_one_unique hG.1
      · intro hG
        have he : G = lattice 1 := hG
        subst G
        exact ⟨⟨le_rfl, OMA.A063524Proof.lattice_one_connected,
          OMA.A063524Proof.lattice_one_degree⟩, OMA.A063524Proof.lattice_one_invariant⟩
    rw [he]
    simp
  · have he : {G : SimpleGraph (Node n) | IsHamiltonianCircuit G ∧ IsD4Invariant G} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro G hG
      have := OMA.A063524Proof.n_le_one hG.1 hG.2
      omega
    rw [he]
    simp [h]
