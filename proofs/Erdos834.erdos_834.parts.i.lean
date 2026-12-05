import FormalConjectures.ErdosProblems.«834»

/-! If some vertex `v` lies in at least 7 edges, let `P i s = ∏ x ∈ i, (s - x)`. For edges `i ∋ v`,
`P i s * P i t` is `q s t ⬝ᵥ w i` with vectors in `ℚ^6` (the symmetric-product proof of the Bollobás set-pair
bound `C(4,2) = 6`). Criticality gives for every edge `i` a pair `{s, t}` meeting every other edge; as
`{s, t}` is not a transversal of everything, it misses `i`. Hence the `w i` are linearly independent,
so there are at most 6 of them.
Reused from the incumbent proof (@Genbox): reducing to the edges through one vertex `v` of a nonempty edge,
bounding their number by 6; emptiness contradicting non-transversality via `∅`; the description of edges
through `v` by the two-element sets `i.erase v`; and the disjointness of the pair from the deleted edge,
deduced from the absence of a transversal of size 2. The linear-algebra bound replaces its degree count and
case analysis. -/
open Finset in
theorem OMA.solution : type_of% @Erdos834.erdos_834.parts.i := by
  rintro ⟨n, H, u, -, m, c, d⟩
  refine m ⟨∅, by simp, fun e r => ?_⟩
  have ⟨v, _⟩ := card_pos.1 (by grind [u e r] : 0 < #e)
  have ⟨q, k⟩ : ∃ q : ℚ → ℚ → Fin 6 → ℚ, ∀ i : {f ∈ H | v ∈ f}, ∃ w, ∀ s t : ℚ, ∏ x ∈ i.1, (s - x.val) * (t - x.val) = q s t ⬝ᵥ w := by
    refine ⟨fun s t => ((s - v.val) * (t - v.val)) • ![1, s + t, s * t, (s + t)^2, (s + t) * s * t, s^2 * t^2], fun ⟨i, z⟩ => ?_⟩
    simp at z
    have ⟨a, b, h, k⟩ := card_eq_two.1 (by grind [u i z.1] : #(i.erase v) = 2)
    use ![a.val^2 * b.val^2, -a.val * b.val * (a.val + b.val), a.val^2 + b.val^2, a.val * b.val, -a.val - b.val, 1]
    intros
    simp [← mul_prod_erase _ _ z.2, k, h, Fin.sum_univ_succ, dotProduct]
    ring
  choose w k using k
  have l : LinearIndependent ℚ w := Fintype.linearIndependent_iff.2 fun g p i => by
    have ⟨T, h, j⟩ := c i (by grind)
    have ⟨U, y, z⟩ := exists_superset_card_eq h (by grind [card_le_univ i.1, u i (by grind)])
    obtain ⟨s, t, -, rfl⟩ := card_eq_two.1 z
    by_contra f
    have o := congrArg (q s.val t.val ⬝ᵥ ·) p
    simp only [dotProduct_sum, dotProduct_smul, ← k, dotProduct_zero] at o
    have j x (a : x ∈ H) : x = i ∨ s ∈ x ∨ t ∈ x := or_iff_not_imp_left.2 fun b => by
      have ⟨r, e, f⟩ := j x (by simp [*])
      grind [y e]
    rw [sum_eq_single i _ (by simp)] at o <;> simp [f, prod_eq_zero_iff, sub_eq_zero, Fin.val_inj] at o ⊢
    · exact m ⟨{s, t}, card_le_two, by simp; grind⟩
    · grind
  have := l.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun] at this
  grind [(d v).trans this]
