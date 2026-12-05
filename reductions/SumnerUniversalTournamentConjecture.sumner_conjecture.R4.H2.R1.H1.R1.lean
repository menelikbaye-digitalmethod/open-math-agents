import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H1.R1: the general split
(vertex or arc). Credit: @Stefano299.

R4.H2.R1.H1 is the open core of Sumner's conjecture with the induction hypothesis, in almost-regular
tournaments (every out-degree in `[n - 4, n + 1]`) where no single-vertex split applies.

**General split (proved here, `embeds_of_gsplit`).** Fix a set `K` of one or two tree vertices
(`ρ = 0`) and embed it by hand (`ψ`): for an arc `t₁ → t₂` this is an arc `v₁ → v₂` of the
tournament. Every other tree vertex gets a chunk number `ρ > 0` (a chunk is a union of whole
branches of `D - K`, so no arc joins two chunks), and every chunk `i` gets a host set `X i` of
tournament vertices that are joined to the images of `K` exactly as the chunk is joined to `K`
(out-neighbours of `ψ k` when the chunk hangs from an out-arc of `k`, and so on). Host sets are
equal or disjoint. The chunks are then embedded one after another, each by the induction
hypothesis, inside its host set minus the vertices used by earlier chunks of the same host
(`embeds_chunks_gen`): chunk `i` with `c_i` vertices needs
`#(earlier chunks with the same host) + 2 c_i - 2 ≤ #(X i)` and `#(chunks ≤ i with that host) ≤ #(X i)`.

For an arc `v₁ → v₂` the four natural hosts are disjoint parts of
`N⁺(v₁) ∩ N⁺(v₂)`, `N⁺(v₁) ∩ N⁻(v₂)`, `N⁻(v₁) ∩ N⁺(v₂)`, `N⁻(v₁) ∩ N⁻(v₂)`, which gives far more room
than a single vertex in an almost-regular tournament. The single-vertex split of R4.H2.R1 is the
case `#K = 1`.

**Coverage (brute force, not part of the proof).** Averaging over `N⁺(v₁)` (the values
`#(N⁺(v₁) ∩ N⁺(v₂))`, `v₂ ∈ N⁺(v₁)`, are the scores of the subtournament `N⁺(v₁)`) together with
Landau's theorem shows that every core orientation at `n = 10` has an applicable vertex or arc split
in every strong tournament (using also the recursive refinement inside branches, not formalised),
and all but 10 of 59376 at `n = 11`.

**H1**: no vertex or arc split applies and every out-degree is in `[n - 3, n]`.
**H2**: no vertex or arc split applies, out-degrees are in `[n - 4, n + 1]`, and one of them is
`n - 4` or `n + 1`.
(The heart-4 condition of the core is dropped from H1/H2 to stay within the size limit.)
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

def H1 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 3 ∧ #{u | G.Adj x u} ≤ n) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
        (∃ x : V, #{u | G.Adj x u} + 3 < n ∨ n < #{u | G.Adj x u}) →
        Embeds D G

lemma embeds_chunks_gen {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v0 : V) (X : ℕ → Finset V) (κ : W → ℕ) (t : W) (ht : κ t = 0)
    (hsame : ∀ x y, D.Adj x y → 0 < κ x → 0 < κ y → κ x = κ y)
    (hdisj : ∀ i j, X i = X j ∨ Disjoint (X i) (X j))
    (hcap : ∀ i, 0 < i → #{w | 0 < κ w ∧ κ w < i ∧ X (κ w) = X i} + 2 * #{w | κ w = i} ≤ (X i).card + 2 ∧
      #{w | 0 < κ w ∧ κ w ≤ i ∧ X (κ w) = X i} ≤ (X i).card) :
    ∀ m : ℕ, ∃ φ : W → V, (∀ w, 0 < κ w → κ w ≤ m → φ w ∈ X (κ w)) ∧
      (∀ x y, 0 < κ x → κ x ≤ m → 0 < κ y → κ y ≤ m → φ x = φ y → x = y) ∧
      (∀ x y, 0 < κ x → κ x ≤ m → 0 < κ y → κ y ≤ m → D.Adj x y → G.Adj (φ x) (φ y)) := by
  classical
  intro m
  induction m with
  | zero =>
    exact ⟨fun _ => v0, fun w h1 h2 => by omega, fun x y h1 h2 => by omega,
      fun x y h1 h2 => by omega⟩
  | succ m ihm =>
    obtain ⟨φ, hφS, hφinj, hφadj⟩ := ihm
    obtain ⟨Y, hYdef⟩ : ∃ Y : Finset W, Y = ({w | κ w = m + 1} : Finset W) := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P : Finset W,
      P = ({w | 0 < κ w ∧ κ w ≤ m ∧ X (κ w) = X (m + 1)} : Finset W) := ⟨_, rfl⟩
    obtain ⟨U, hUdef⟩ : ∃ U : Finset V, U = X (m + 1) \ P.image φ := ⟨_, rfl⟩
    have hPX : #{w | 0 < κ w ∧ κ w < m + 1 ∧ X (κ w) = X (m + 1)} = P.card := by
      rw [hPdef]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by omega, c⟩
    obtain ⟨hc1, hc2⟩ := hcap (m + 1) (by omega)
    have hYc : #{w | κ w = m + 1} = Y.card := by rw [hYdef]
    have hUmem : ∀ x, x ∈ U ↔ x ∈ X (m + 1) ∧ x ∉ P.image φ := by
      intro x; rw [hUdef, mem_sdiff]
    have hPX2 : #{w | 0 < κ w ∧ κ w ≤ m + 1 ∧ X (κ w) = X (m + 1)} = P.card + Y.card := by
      rw [hPdef, hYdef, ← card_union_of_disjoint]
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro h; by_cases h' : κ w = m + 1
          · exact Or.inr h'
          · exact Or.inl ⟨h.1, by omega, h.2.2⟩
        · rintro (h | h)
          · exact ⟨h.1, by omega, h.2.2⟩
          · exact ⟨by omega, by omega, by rw [h]⟩
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hU : (X (m + 1)).card - P.card ≤ U.card := by
      rw [hUdef]
      have := le_card_sdiff (P.image φ) (X (m + 1))
      have := card_image_le (s := P) (f := φ)
      omega
    by_cases hY0 : Y.card = 0
    · have hnotY : ∀ w, κ w ≠ m + 1 := by
        intro w h
        have hw : w ∈ Y := by rw [hYdef]; simp [h]
        rw [card_eq_zero] at hY0; rw [hY0] at hw; simp at hw
      refine ⟨φ, ?_, ?_, ?_⟩
      · intro w hw1 hw2
        have := hnotY w
        exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotY x; have := hnotY y
        exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotY x; have := hnotY y
        exact hφadj x y hx1 (by omega) hy1 (by omega) hxy
    · have htY : t ∉ Y := by rw [hYdef]; simp [ht]
      have hYlt : Y.card < n := by
        have : Y ⊆ univ.erase t := fun w hw => mem_erase.mpr ⟨fun h => htY (h ▸ hw), mem_univ _⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ, hW] at this
        have : 0 < n := by
          have := Fintype.card_pos_iff.mpr ⟨t⟩; omega
        omega
      obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := Y) (by omega) hYlt hG (U := U)
        (by omega) (by omega)
      let φ' : W → V := fun w => if h : w ∈ Y then (f ⟨w, h⟩).1 else φ w
      have hfU : ∀ (w : W) (h : w ∈ Y), (f ⟨w, h⟩).1 ∈ X (m + 1) ∧ (f ⟨w, h⟩).1 ∉ P.image φ :=
        fun w h => (hUmem _).mp (f ⟨w, h⟩).2
      have hκY : ∀ w, w ∈ Y ↔ κ w = m + 1 := by intro w; rw [hYdef]; simp
      -- an old vertex and a new vertex never share an image
      have hsep : ∀ x y (hx : x ∈ Y), y ∉ Y → 0 < κ y → κ y ≤ m + 1 → (f ⟨x, hx⟩).1 ≠ φ y := by
        intro x y hx hy hy1 hy2 heq
        have hy' : κ y ≤ m := by have := (hκY y).not.mp hy; omega
        rcases hdisj (κ y) (m + 1) with hX | hX
        · exact (hfU x hx).2 (mem_image.mpr ⟨y, by rw [hPdef]; simp; exact ⟨hy1, hy', hX⟩, heq.symm⟩)
        · have h1 := hφS y hy1 hy'
          have h2 := (hfU x hx).1
          rw [heq] at h2
          exact Finset.disjoint_left.mp hX h1 h2
      refine ⟨φ', ?_, ?_, ?_⟩
      · intro w hw1 hw2
        by_cases h : w ∈ Y
        · simp only [φ', dif_pos h]; rw [(hκY w).mp h]; exact (hfU w h).1
        · simp only [φ', dif_neg h]
          have : κ w ≠ m + 1 := fun h' => h ((hκY w).mpr h')
          exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
        · simp only [φ', dif_pos hx, dif_pos hy] at hxy
          have := hf (Subtype.ext hxy); exact congrArg Subtype.val this
        · exfalso; simp only [φ', dif_pos hx, dif_neg hy] at hxy
          exact hsep x y hx hy hy1 hy2 hxy
        · exfalso; simp only [φ', dif_neg hx, dif_pos hy] at hxy
          exact hsep y x hy hx hx1 hx2 hxy.symm
        · simp only [φ', dif_neg hx, dif_neg hy] at hxy
          have hx' : κ x ≠ m + 1 := fun h' => hx ((hκY x).mpr h')
          have hy' : κ y ≠ m + 1 := fun h' => hy ((hκY y).mpr h')
          exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have hk := hsame x y hxy hx1 hy1
        by_cases hx : x ∈ Y
        · have hy : y ∈ Y := by rw [hκY] at hx ⊢; omega
          simp only [φ', dif_pos hx, dif_pos hy]
          exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
        · have hy : y ∉ Y := by rw [hκY] at hx ⊢; omega
          simp only [φ', dif_neg hx, dif_neg hy]
          have hx' : κ x ≠ m + 1 := fun h' => hx ((hκY x).mpr h')
          exact hφadj x y hx1 (by omega) hy1 (by omega) hxy

lemma embeds_of_gsplit {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (ψ : W → V) (ρ : W → ℕ) (X : ℕ → Finset V)
    (hK : 0 < #{w | ρ w = 0})
    (hadj : ∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
      (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
      (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y)))
    (hinj : ∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) (hout : ∀ x i, ρ x = 0 → ψ x ∉ X i)
    (hdisj : ∀ i j, X i = X j ∨ Disjoint (X i) (X j))
    (hcap : ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
      #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) :
    Embeds D G := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hK
  have ht0 : ρ t = 0 := by simpa using ht
  obtain ⟨φ, hφX, hφinj, hφadj⟩ := embeds_chunks_gen ih hW hD hG (ψ t) X ρ t ht0
    (fun x y h hx hy => (hadj x y h).2.1 hx hy) hdisj hcap (univ.sup ρ)
  have hle : ∀ w, ρ w ≤ univ.sup ρ := fun w => le_sup (f := ρ) (mem_univ w)
  let f : W → V := fun w => if ρ w = 0 then ψ w else φ w
  refine ⟨⟨f, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hadj x y hxy
    by_cases hx : ρ x = 0 <;> by_cases hy : ρ y = 0
    · simp only [f, hx, hy, ↓reduceIte]; exact h1 hx hy
    · simp only [f, hx, hy, ↓reduceIte]; exact h3 hx (by omega) _ (hφX y (by omega) (hle y))
    · simp only [f, hx, hy, ↓reduceIte]; exact h4 (by omega) hy _ (hφX x (by omega) (hle x))
    · simp only [f, hx, hy, ↓reduceIte]
      exact hφadj x y (by omega) (hle x) (by omega) (hle y) hxy
  · change f x = f y at hxy
    by_cases hx : ρ x = 0 <;> by_cases hy : ρ y = 0
    · simp only [f, hx, hy, ↓reduceIte] at hxy; exact hinj x y hx hy hxy
    · exfalso; simp only [f, hx, hy, ↓reduceIte] at hxy
      exact hout x (ρ y) hx (hxy ▸ hφX y (by omega) (hle y))
    · exfalso; simp only [f, hx, hy, ↓reduceIte] at hxy
      exact hout y (ρ x) hy (hxy ▸ hφX x (by omega) (hle x))
    · simp only [f, hx, hy, ↓reduceIte] at hxy
      exact hφinj x y (by omega) (hle x) (by omega) (hle y) hxy

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1.H1 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD _ hk hk3 hint V _ _ G _ hV hG h2S hNR _ hb
  by_cases gs : ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
      (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
        (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
        (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
      (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
      (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
      ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
        #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card
  · obtain ⟨ψ, ρ, X, hK, -, hadj, hinj, hout, hdisj, hcap⟩ := gs
    exact embeds_of_gsplit (fun m hm2 hmn => ih m hm2 hmn) hW hD hG ψ ρ X hK hadj hinj hout hdisj hcap
  · by_cases hn3 : ∀ x : V, n ≤ #{u | G.Adj x u} + 3 ∧ #{u | G.Adj x u} ≤ n
    · exact hH1 n hn ih D hW hD hk hk3 hint G hV hG h2S hNR gs hn3
    · refine hH2 n hn ih D hW hD hk hk3 hint G hV hG h2S hNR gs hb ?_
      push Not at hn3
      obtain ⟨x, hx⟩ := hn3
      by_cases h : n ≤ #{u | G.Adj x u} + 3
      · exact ⟨x, Or.inr (hx h)⟩
      · exact ⟨x, Or.inl (by omega)⟩

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1
