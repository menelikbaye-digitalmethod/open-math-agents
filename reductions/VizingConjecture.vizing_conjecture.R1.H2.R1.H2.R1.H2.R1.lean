import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1

/-!
# Vizing's inequality for `γ(G) = 3` in Brešar's normal form: fibre colouring

Credit: @mht77

The theorem is due to Sun (2004), with a shorter proof by Brešar (Electron. J. Combin. 22(3),
2015, P3.38). This reduction follows Brešar's colouring argument in fibre form. The ordering
argument used here (witness scheduling, in `H1`) is our repair of a step the published proof
leaves unjustified: there, a fibre may choose its colours after looking at a neighbouring fibre
that is itself waiting for it.

Fix a dominating set `D` of `G □ H` and let `W y` be the points of `D` over the vertex `y` of
`H`. We look for colour sets `C y ⊆ {0, 1, 2}` with `|C y| ≤ |W y|` such that every vertex of
`H` sees every colour in its closed neighbourhood. Then each colour class dominates `H`, and
`3 γ(H) ≤ ∑ |C y| ≤ ∑ |W y| = |D|`.

* `H1` (global lemma; only `H` appears): from abstract data on the fibres (a size `m y`, a list
  `L y` of safe colour sets, a set `U y` of colours the fibre must supply itself or get from a
  certifying neighbour, a kind `k y`: static, scheduled with witness `w y`, or late) such colour
  sets exist. Proof: schedule the scheduled fibres (adapt to a coloured witness, or colour a
  fibre together with its witness), then finish the late ones against the result.
* `H2` (local lemma): if `γ(G) = 3`, `N[a] ∪ N[b]` is everything except `c`, and `W` comes from
  a dominating set of `G □ H`, then such data exist with `m y = |W y|`. This is Brešar's case
  analysis.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Global lemma: abstract fibre data satisfying (i)–(v) give a colouring of the fibres of `H` by
colour sets of size at most `m y` in which every closed neighbourhood sees all three colours. -/
def H1 : Prop :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β) (m : β → ℕ)
    (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
    (∀ y, ∀ s ∈ L y, s.card ≤ m y) →
    (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) →
    (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) →
    (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
      (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) →
    (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
      ∃ s : Finset (Fin 3), s.card ≤ m y ∧
        (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
        (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
          i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) →
    ∃ C : β → Finset (Fin 3), (∀ y, (C y).card ≤ m y) ∧
      ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y'

/-- Local lemma (Brešar's case analysis): for `G` with `γ(G) = 3` in normal form and the fibres
`W` of a dominating set of `G □ H`, the data of `H1` exist with `m y = |W y|`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α),
    G.dominationNumber = 3 →
    (∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) →
    (∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y') →
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y''))

/-- The counting: colour sets on the fibres of a dominating set, of sizes at most the fibre
sizes and seeing every colour in each closed neighbourhood, give `3 γ(H) ≤ |D|`. -/
lemma three_mul_le_of_colouring {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β)
    (n : β → ℕ) (C : β → Finset (Fin 3)) (hc : ∀ y, (C y).card ≤ n y)
    (hcov : ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y') :
    3 * H.dominationNumber ≤ ∑ y, n y := by
  have hS : ∀ i : Fin 3, H.dominationNumber ≤ (univ.filter fun y => i ∈ C y).card := by
    intro i
    refine dominationNumber_le_of_isDominating H _ fun v => ?_
    rcases hcov v i with h | ⟨y', hy', h⟩
    · exact .inl (by simpa using h)
    · exact .inr ⟨y', by simpa using h, hy'⟩
  have hsum : ∑ i : Fin 3, (univ.filter fun y => i ∈ C y).card = ∑ y, (C y).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_boole]
    simp
  have h3 := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => hS i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum] at h3
  exact h3.trans (sum_le_sum fun y _ => hc y)

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro hB hC α β _ _ _ _ G H hG habc
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  set W : β → Finset α := fun y => (D.filter fun p => p.2 = y).image Prod.fst with hW
  have hdom : ∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y' := by
    intro y x
    rcases hD (x, y) with h | ⟨⟨x', y'⟩, hw, hadj⟩
    · exact .inl (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)
    · rcases boxProd_adj.1 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr (.inl ⟨x', mem_image.2 ⟨(x', y'), mem_filter.2 ⟨mem_coe.1 hw, h2.symm⟩, rfl⟩,
          h1⟩)
      · exact .inr (.inr ⟨y', h1, mem_image.2 ⟨(x', y'), mem_filter.2 ⟨mem_coe.1 hw, rfl⟩,
          h2.symm⟩⟩)
  obtain ⟨L, U, k, w, h1, h2, h3, h4, h5⟩ := hC G H W hG habc hdom
  obtain ⟨C, hCc, hcov⟩ := hB H (fun y => (W y).card) L U k w h1 h2 h3 h4 h5
  have hWc : ∀ y, (W y).card = (D.filter fun p => p.2 = y).card := fun y =>
    card_image_of_injOn fun p hp q hq hpq => Prod.ext hpq
      ((mem_filter.1 (mem_coe.1 hp)).2.trans (mem_filter.1 (mem_coe.1 hq)).2.symm)
  have hsum : ∑ y, (W y).card = D.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) fun p _ => mem_univ p.2]
    exact sum_congr rfl fun y _ => hWc y
  rw [← hDc, ← hsum]
  exact three_mul_le_of_colouring H _ C hCc hcov

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1
