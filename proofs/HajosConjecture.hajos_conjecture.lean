import FormalConjectures.Wikipedia.HajosConjecture

/-!
# Disproof of Hajos' conjecture via Catlin's 13-vertex graph

Reused from the incumbent proof (`Disproof of Hajos' conjecture via Catlin's 13-vertex graph`):
the 13-vertex blow-up of the 5-cycle with bags of sizes 3, 3, 2, 3, 2 (up to relabelling) and `k = 7`;
the bound `7 ≤ χ` by pigeonhole, since no three vertices are independent; the kernel-checked fact that
for every 7-set of branch vertices some bag `i` has (branch vertices in bag `i`) * (branch vertices in
far bags) larger than a cut of non-branch vertices; and the cut-counting idea that picks one internal
cut vertex on the path of each such pair, injectively by internal disjointness.

Changes: the graph is the complement of the `v % 5` pull-back of a (complementary) 5-cycle. The cut is
the set of all non-branch vertices in bag `i` or the neighboring bags, so the second vertex of each
path is already a cut vertex and no walk induction is needed. The injection is replaced by the
double-counting lemma `card_le_card_of_forall_subsingleton`.
-/
open SimpleGraph Finset

/-- The 5-cycle of residues modulo 5, blown up over the naturals. -/
abbrev H := fromRel fun i j => (i + 1) % 5 = j % 5

/-- Catlin's graph. -/
abbrev G := (H.comap fun v : Fin 13 => v.1)ᶜ

lemma l {u v} : ∀ p : G.Walk u v, H.Adj u v → ∃ x ∈ p.support.tail.dropLast, ¬H.Adj u x
  | .nil, h => by simp at h
  | .cons e .nil, h => (e.2 h).elim
  | .cons e (.cons _ q), _ => ⟨_, by cases q <;> simp, e.2⟩

set_option maxRecDepth 9000 in
theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture := fun h => by
  obtain ⟨f, P, M⟩ := h G 7 (le_chromaticNumber_iff_coloring.2 fun m C => by
    have := card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := C) (by simp) 2 fun j _ => by
      by_contra! q
      have ⟨a, b, c, q⟩ := two_lt_card_iff.1 q
      have v a b := C.valid (v := a) (w := b)
      simp at q v
      grind
    simp at this
    omega)
  have ⟨i, q⟩ := (by decide +kernel : ∀ B : Finset (Fin 13), B.card = 7 → ∃ i : Fin 5,
    card {x | x ∉ B ∧ ¬H.Adj i x.1} < card ({u ∈ B | u.1 % 5 = i.1} ×ˢ {w ∈ B | H.Adj i w.1})) (univ.image f) (by simp [card_image_of_injective _ M.injective])
  refine q.not_ge (card_le_card_of_forall_subsingleton (fun e x => ∃ a b p, (f a, f b) = e ∧ x ∈ (P a b p).support.tail.dropLast) ?_ ?_)
  · simp
    rintro _ _ a rfl d b rfl c e
    have z : a ≠ b := by rintro rfl; omega
    have ⟨x, k, n⟩ := l (P a b z) (by simp; omega)
    exact ⟨x, ⟨by simpa using M.internal_avoid _ _ _ _ k, by simp at n; omega⟩, a, b, ⟨rfl, rfl⟩, z, k⟩
  · rintro x - _ ⟨m, a, b, p, rfl, k⟩ _ ⟨n, c, d, r, rfl, t⟩
    by_contra
    apply M.internal_disjoint _ _ p _ _ r _ x k t
    simp at m n
    grind
