import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2
/-!
# Sumner's conjecture, non-star case: close the directed paths, split paths from branching trees

Reduction `SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H2.R1` of the step
`SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H2` (oriented trees on `n ≥ 2` vertices
that are neither out-stars nor in-stars, embedded in tournaments on `2n - 2` vertices).
Credit: @muhuuh

Proved here (in `main`, no hypothesis used): if the tree is a DIRECTED PATH (there is an ordering
`e : W ≃ Fin n` with every arc going from position `i` to position `i + 1`), it embeds.
Proof (Rédei's insertion argument): every tournament on `m` vertices has an injective directed path
on `k` vertices for every `k ≤ m` (`exists_directed_path`, by inserting a new vertex into a
directed path: before the first vertex it beats, or at the end, `insert_vertex`), and
`2n - 2 ≥ n`. The tree is mapped along the path through `e`.

What remains is split by the shape of the tree:
* `H1`: oriented paths (every arc joins consecutive vertices of some ordering) that are not
  directed paths. Known: Havet and Thomassé (2000) proved that every oriented path on `n ≥ 8`
  vertices embeds in every tournament on `n` vertices, far below `2n - 2`.
* `H2`: trees that are not paths at all (some vertex has degree at least 3) and not stars.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1

open SumnerUniversalTournamentConjecture

/-- Oriented paths that are neither stars nor directed paths. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      (∃ e : W ≃ Fin n, ∀ u v, D.Adj u v →
        (e v).val = (e u).val + 1 ∨ (e u).val = (e v).val + 1) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v → (e v).val = (e u).val + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

/-- Oriented trees that are not paths (some vertex has degree at least 3) and not stars. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v →
        (e v).val = (e u).val + 1 ∨ (e u).val = (e v).val + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

/-- Rédei's insertion step: a vertex off a directed path can be inserted into it, and the new path
starts either at the new vertex or where the old one started. -/
theorem insert_vertex {V : Type} {G : Digraph V} (hG : G.IsTournament) (x : V) :
    ∀ l : List V, l.IsChain G.Adj → x ∉ l →
      ∃ l' : List V, l'.IsChain G.Adj ∧ l'.Perm (x :: l) ∧
        (l'.head? = some x ∨ l'.head? = l.head?) := by
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨[x], List.isChain_singleton x, List.Perm.refl _, Or.inl rfl⟩
  | cons a t ih =>
    intro hl hx
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem a h)
    by_cases h : G.Adj x a
    · refine ⟨x :: a :: t, List.isChain_cons.2 ⟨?_, hl⟩, List.Perm.refl _, Or.inl rfl⟩
      intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ h
    · have hax : G.Adj a x := (hG.2 a x (Ne.symm hxa)).2 h
      obtain ⟨hhead, ht⟩ := List.isChain_cons.1 hl
      obtain ⟨t', ht', hp, hh⟩ := ih ht hxt
      refine ⟨a :: t', List.isChain_cons.2 ⟨?_, ht'⟩,
        (hp.cons a).trans (List.Perm.swap x a t), Or.inr rfl⟩
      intro y hy
      rcases hh with h1 | h1
      · rw [h1] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ hax
      · rw [h1] at hy
        exact hhead y hy

/-- Every tournament on `m` vertices has an injective directed path on `k` vertices, `k ≤ m`. -/
theorem exists_directed_path {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsTournament) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ l : List V, l.Nodup ∧ l.length = k ∧ l.IsChain G.Adj := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨[], List.nodup_nil, rfl, List.isChain_nil⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hnd, hlen, hch⟩ := ih (by omega)
    have hx : ∃ x : V, x ∉ l := by
      by_contra hno
      push_neg at hno
      have hsub : (Finset.univ : Finset V) ⊆ l.toFinset := fun x _ => List.mem_toFinset.2 (hno x)
      have h1 := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le l
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨x, hx⟩ := hx
    obtain ⟨l', hch', hp, -⟩ := insert_vertex hG x l hch hx
    refine ⟨l', hp.nodup_iff.2 (List.nodup_cons.2 ⟨hx, hnd⟩), ?_, hch'⟩
    rw [hp.length_eq, List.length_cons, hlen]

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2.H2 := by
  intro h1 h2 n hn W _ _ D _ hW hT hns V _ _ G _ hV hG
  by_cases hdir : ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v → (e v).val = (e u).val + 1
  · obtain ⟨e, he⟩ := hdir
    obtain ⟨l, hnd, hlen, hch⟩ := exists_directed_path hG n (by omega)
    have hlt : ∀ w : W, (e w).val < l.length := fun w => hlen ▸ (e w).isLt
    let f : W → V := fun w => l[(e w).val]'(hlt w)
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro u v huv
      have h := he u v huv
      have key := hch.getElem (e u).val (by rw [← h]; exact hlt v)
      have hfv : f v = l[(e u).val + 1]'(by rw [← h]; exact hlt v) := by
        simp only [f]
        congr 1
      change G.Adj (f u) (f v)
      rw [hfv]
      exact key
    · intro u v huv
      have h : (e u).val = (e v).val := (List.Nodup.getElem_inj_iff hnd).1 huv
      exact e.injective (Fin.ext h)
  · by_cases hpath : ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v →
        (e v).val = (e u).val + 1 ∨ (e u).val = (e v).val + 1
    · exact h1 n hn D hW hT hns hpath hdir G hV hG
    · exact h2 n hn D hW hT hns hpath G hV hG

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1
