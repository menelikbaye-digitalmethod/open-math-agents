import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1: the split lemma.
Credit: @Stefano299.

R4.H2 is the open core of Sumner's conjecture (R1.H3.R1.H3) together with the induction
hypothesis (every oriented tree on `m < n` vertices embeds in every tournament on `2m - 2`
vertices). This reduction proves a new embedding lemma from the induction hypothesis and keeps
only the cases it does not cover.

**Split lemma (proved here, `embeds_of_split`).** Send a tree vertex `t` to a tournament vertex `v`.
The branches of the tree at `t` that hang from an out-arc `t → c` must go to out-neighbours of `v`;
those hanging from an in-arc go to in-neighbours. Group the out-branches into chunks `1, 2, 3, …`
(a chunk is a union of whole branches, encoded by `ρ > 0`) and embed the chunks one after another
inside the out-neighbourhood of `v`: chunk `i` (with `c_i` vertices) is a forest on fewer than `n`
vertices, so by induction it embeds in any `2c_i - 2` of the vertices not used by earlier chunks.
This needs `#(chunks < i) + 2 c_i - 2 ≤ d⁺(v)` and `#(chunks ≤ i) ≤ d⁺(v)` for every `i`, and the
dual for the in-branches (`ρ < 0`) and `d⁻(v)`. Ordering the branches by decreasing size makes the
bound much smaller than the naive `2·(total) - 2`.

**Coverage (brute force over all oriented trees in the core, scratch script).** The degree
condition depends only on the out-degree of `v`, so a tree escapes the lemma only in tournaments
whose out-degrees all avoid the windows `[R⁺(t), 2n - 3 - R⁻(t)]`. Up to `n = 13`, the remaining
tournaments are almost regular (all out-degrees in about `[n - 5, n + 2]`) or a rare odd family
(e.g. out-degrees in {8, 9, 19} at `n = 12`). At `n = 10` the lemma alone settles 4876 of the
4912 core orientations for all strong tournaments (Landau's condition), and the recursive version
with an arc split settles all of them; those refinements are not formalised here.

**H1**: the core, with the induction hypothesis, where no split applies, and every out-degree lies
in `[n - 4, n + 1]` (almost-regular tournaments).
**H2**: the same, when some out-degree lies outside `[n - 4, n + 1]`.
(R4.H2's absorbing/dominating-set exclusions are dropped from H1/H2 to stay within the size limit.)
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1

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
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
          (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
          ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
          #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
          (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
          #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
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
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
          (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
          ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
          #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
          (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
          #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) →
        (∃ x : V, #{u | G.Adj x u} + 4 < n ∨ n + 1 < #{u | G.Adj x u}) →
        Embeds D G

lemma embeds_chunks {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (v0 : V) (S : Finset V) (κ : W → ℕ) (t : W) (ht : κ t = 0)
    (hsame : ∀ x y, D.Adj x y → 0 < κ x → 0 < κ y → κ x = κ y)
    (hcap : ∀ i, 0 < i → #{w | 0 < κ w ∧ κ w < i} + 2 * #{w | κ w = i} ≤ S.card + 2 ∧
      #{w | 0 < κ w ∧ κ w ≤ i} ≤ S.card) :
    ∀ m : ℕ, ∃ φ : W → V, (∀ w, 0 < κ w → κ w ≤ m → φ w ∈ S) ∧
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
    obtain ⟨X, hXdef⟩ : ∃ X : Finset W, X = ({w | κ w = m + 1} : Finset W) := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P : Finset W, P = ({w | 0 < κ w ∧ κ w ≤ m} : Finset W) := ⟨_, rfl⟩
    obtain ⟨U, hUdef⟩ : ∃ U : Finset V, U = S \ P.image φ := ⟨_, rfl⟩
    have hPX : #{w | 0 < κ w ∧ κ w < m + 1} = P.card := by
      rw [hPdef]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
    obtain ⟨hc1, hc2⟩ := hcap (m + 1) (by omega)
    have hXc : #{w | κ w = m + 1} = X.card := by rw [hXdef]
    have hUmem : ∀ x, x ∈ U ↔ x ∈ S ∧ x ∉ P.image φ := by intro x; rw [hUdef, mem_sdiff]
    have hPX2 : #{w | 0 < κ w ∧ κ w ≤ m + 1} = P.card + X.card := by
      rw [hPdef, hXdef, ← card_union_of_disjoint]
      · congr 1; ext w; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hU : S.card - P.card ≤ U.card := by
      rw [hUdef]
      have := le_card_sdiff (P.image φ) S
      have := card_image_le (s := P) (f := φ)
      omega
    by_cases hX0 : X.card = 0
    · have hnotX : ∀ w, κ w ≠ m + 1 := by
        intro w h
        have hw : w ∈ X := by rw [hXdef]; simp [h]
        rw [card_eq_zero] at hX0; rw [hX0] at hw; simp at hw
      refine ⟨φ, ?_, ?_, ?_⟩
      · intro w hw1 hw2
        have := hnotX w
        exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotX x; have := hnotX y
        exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have := hnotX x; have := hnotX y
        exact hφadj x y hx1 (by omega) hy1 (by omega) hxy
    · have htX : t ∉ X := by simp [hXdef, ht]
      have hXlt : X.card < n := by
        have : X ⊆ univ.erase t := fun w hw => mem_erase.mpr ⟨fun h => htX (h ▸ hw), mem_univ _⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ, hW] at this
        have : 0 < n := by
          have := Fintype.card_pos_iff.mpr ⟨t⟩; omega
        omega
      obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := X) (by omega) hXlt hG (U := U)
        (by omega) (by omega)
      let φ' : W → V := fun w => if h : w ∈ X then (f ⟨w, h⟩).1 else φ w
      have hfU : ∀ (w : W) (h : w ∈ X), (f ⟨w, h⟩).1 ∈ S ∧ (f ⟨w, h⟩).1 ∉ P.image φ :=
        fun w h => (hUmem _).mp (f ⟨w, h⟩).2
      refine ⟨φ', ?_, ?_, ?_⟩
      · intro w hw1 hw2
        by_cases h : w ∈ X
        · simp only [φ', dif_pos h]; exact (hfU w h).1
        · simp only [φ', dif_neg h]
          have : κ w ≠ m + 1 := fun h' => h (by simp [hXdef, h'])
          exact hφS w hw1 (by omega)
      · intro x y hx1 hx2 hy1 hy2 hxy
        by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
        · simp only [φ', dif_pos hx, dif_pos hy] at hxy
          have := hf (Subtype.ext hxy); exact congrArg Subtype.val this
        · exfalso
          simp only [φ', dif_pos hx, dif_neg hy] at hxy
          have h1 := (hfU x hx).2; rw [hxy] at h1
          have hy' : κ y ≠ m + 1 := fun h' => hy (by simp [hXdef, h'])
          exact h1 (mem_image.mpr ⟨y, by simp [hPdef]; omega, rfl⟩)
        · exfalso
          simp only [φ', dif_neg hx, dif_pos hy] at hxy
          have h1 := (hfU y hy).2; rw [← hxy] at h1
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          exact h1 (mem_image.mpr ⟨x, by simp [hPdef]; omega, rfl⟩)
        · simp only [φ', dif_neg hx, dif_neg hy] at hxy
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          have hy' : κ y ≠ m + 1 := fun h' => hy (by simp [hXdef, h'])
          exact hφinj x y hx1 (by omega) hy1 (by omega) hxy
      · intro x y hx1 hx2 hy1 hy2 hxy
        have hk := hsame x y hxy hx1 hy1
        by_cases hx : x ∈ X
        · have hy : y ∈ X := by simp [hXdef] at hx ⊢; omega
          simp only [φ', dif_pos hx, dif_pos hy]
          exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
        · have hy : y ∉ X := by simp [hXdef] at hx ⊢; omega
          simp only [φ', dif_neg hx, dif_neg hy]
          have hx' : κ x ≠ m + 1 := fun h' => hx (by simp [hXdef, h'])
          exact hφadj x y hx1 (by omega) hy1 (by omega) hxy


lemma embeds_of_split {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (t : W) (v : V) (ρ : W → ℤ) (h0 : ∀ w, ρ w = 0 ↔ w = t)
    (hadj : ∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y))
    (hcap : ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
        #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
      (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
        #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})) :
    Embeds D G := by
  classical
  have hρt : ρ t = 0 := (h0 t).mpr rfl
  have hne : ∀ w, w ≠ t → ρ w ≠ 0 := fun w hw h => hw ((h0 w).mp h)
  have hnt : ∀ w, ρ w ≠ 0 → w ≠ t := fun w hw h => hw ((h0 w).mpr h)
  -- out-side chunks
  obtain ⟨φp, hpS, hpinj, hpadj⟩ := embeds_chunks ih hW hD hG v ({u | G.Adj v u} : Finset V)
    (fun w => (ρ w).toNat) t (by simp [hρt])
    (fun x y hxy hx hy => by
      have := (hadj x y hxy).2.2 (hnt x (by omega)) (hnt y (by omega)); omega)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (hcap i).1 (by omega)
      have e1 : #{w | 0 < (ρ w).toNat ∧ (ρ w).toNat < i} = #{w | 0 < ρ w ∧ ρ w < (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : #{w | (ρ w).toNat = i} = #{w | ρ w = (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e3 : #{w | 0 < (ρ w).toNat ∧ (ρ w).toNat ≤ i} = #{w | 0 < ρ w ∧ ρ w ≤ (i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e1, e2, e3]; exact ⟨h1, h2⟩)
    (univ.sup fun w => (ρ w).toNat)
  -- in-side chunks
  obtain ⟨φn, hnS, hninj, hnadj⟩ := embeds_chunks ih hW hD hG v ({u | G.Adj u v} : Finset V)
    (fun w => (-ρ w).toNat) t (by simp [hρt])
    (fun x y hxy hx hy => by
      have := (hadj x y hxy).2.2 (hnt x (by omega)) (hnt y (by omega)); omega)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := (hcap (-(i : ℤ))).2 (by omega)
      have e1 : #{w | 0 < (-ρ w).toNat ∧ (-ρ w).toNat < i} = #{w | -(i : ℤ) < ρ w ∧ ρ w < 0} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : #{w | (-ρ w).toNat = i} = #{w | ρ w = -(i : ℤ)} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      have e3 : #{w | 0 < (-ρ w).toNat ∧ (-ρ w).toNat ≤ i} = #{w | -(i : ℤ) ≤ ρ w ∧ ρ w < 0} := by
        congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e1, e2, e3]; exact ⟨h1, h2⟩)
    (univ.sup fun w => (-ρ w).toNat)
  have hpS' : ∀ w, 0 < ρ w → G.Adj v (φp w) := fun w hw => by
    have := hpS w (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ w))
    simpa using this
  have hnS' : ∀ w, ρ w < 0 → G.Adj (φn w) v := fun w hw => by
    have := hnS w (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ w))
    simpa using this
  have hpinj' : ∀ x y, 0 < ρ x → 0 < ρ y → φp x = φp y → x = y := fun x y hx hy h =>
    hpinj x y (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ x)) (by omega)
      (le_sup (f := fun w => (ρ w).toNat) (mem_univ y)) h
  have hninj' : ∀ x y, ρ x < 0 → ρ y < 0 → φn x = φn y → x = y := fun x y hx hy h =>
    hninj x y (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ x)) (by omega)
      (le_sup (f := fun w => (-ρ w).toNat) (mem_univ y)) h
  have hpadj' : ∀ x y, 0 < ρ x → 0 < ρ y → D.Adj x y → G.Adj (φp x) (φp y) := fun x y hx hy h =>
    hpadj x y (by omega) (le_sup (f := fun w => (ρ w).toNat) (mem_univ x)) (by omega)
      (le_sup (f := fun w => (ρ w).toNat) (mem_univ y)) h
  have hnadj' : ∀ x y, ρ x < 0 → ρ y < 0 → D.Adj x y → G.Adj (φn x) (φn y) := fun x y hx hy h =>
    hnadj x y (by omega) (le_sup (f := fun w => (-ρ w).toNat) (mem_univ x)) (by omega)
      (le_sup (f := fun w => (-ρ w).toNat) (mem_univ y)) h
  have hirr : ∀ u, ¬ G.Adj u u := hG.1
  have hanti : ∀ a b, G.Adj a b → ¬ G.Adj b a := fun a b h h' =>
    ((hG.2 a b (fun e => hirr a (e ▸ h))).mp h) h'
  let f : W → V := fun w => if w = t then v else if 0 < ρ w then φp w else φn w
  have fsign : ∀ w, w ≠ t → (0 < ρ w ∧ f w = φp w ∧ G.Adj v (f w)) ∨ (ρ w < 0 ∧ f w = φn w ∧ G.Adj (f w) v) := by
    intro w hw
    have := hne w hw
    by_cases hp : 0 < ρ w
    · left; refine ⟨hp, ?_, ?_⟩ <;> simp [f, hw, hp, hpS' w hp]
    · right; have hn : ρ w < 0 := by omega
      refine ⟨hn, ?_, ?_⟩ <;> simp [f, hw, hp, hnS' w hn]
  refine ⟨⟨f, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩
  · obtain ⟨hx1, hy1, hxy1⟩ := hadj x y hxy
    by_cases hx : x = t
    · have hy : y ≠ t := fun hy => by have := hx1 hx; rw [hy] at this; omega
      have hfx : f x = v := by simp [f, hx]
      rw [hfx]
      rcases fsign y hy with ⟨h1, -, h3⟩ | ⟨h1, -, -⟩
      · exact h3
      · have := hx1 hx; omega
    · by_cases hy : y = t
      · have hfy : f y = v := by simp [f, hy]
        rw [hfy]
        rcases fsign x hx with ⟨h1, -, -⟩ | ⟨h1, -, h3⟩
        · have := hy1 hy; omega
        · exact h3
      · have heq := hxy1 hx hy
        rcases fsign x hx with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
          rcases fsign y hy with ⟨h1', h2', -⟩ | ⟨h1', h2', -⟩
        · rw [h2, h2']; exact hpadj' x y h1 h1' hxy
        · omega
        · omega
        · rw [h2, h2']; exact hnadj' x y h1 h1' hxy
  · change f x = f y at hxy
    by_cases hx : x = t <;> by_cases hy : y = t
    · rw [hx, hy]
    · exfalso
      have hfx : f x = v := by simp [f, hx]
      rcases fsign y hy with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · rw [← hxy, hfx] at h3; exact hirr v h3
      · rw [← hxy, hfx] at h3; exact hirr v h3
    · exfalso
      have hfy : f y = v := by simp [f, hy]
      rcases fsign x hx with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · rw [hxy, hfy] at h3; exact hirr v h3
      · rw [hxy, hfy] at h3; exact hirr v h3
    · rcases fsign x hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        rcases fsign y hy with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · rw [h2, h2'] at hxy; exact hpinj' x y h1 h1' hxy
      · exfalso; rw [hxy] at h3; exact hanti _ _ h3 h3'
      · exfalso; rw [hxy] at h3; exact hanti _ _ h3 h3'
      · rw [h2, h2'] at hxy; exact hninj' x y h1 h1' hxy

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD hH4 hk hk3 hint V _ _ G _ hV hG h2S hNR _ _
  by_cases hs : ∃ t : W, ∃ v : V, ∃ ρ : W → ℤ, (∀ w, ρ w = 0 ↔ w = t) ∧
      (∀ x y, D.Adj x y → (x = t → 0 < ρ y) ∧ (y = t → ρ x < 0) ∧ (x ≠ t → y ≠ t → ρ x = ρ y)) ∧
      ∀ i : ℤ, (0 < i → #{w | 0 < ρ w ∧ ρ w < i} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj v u} + 2 ∧
        #{w | 0 < ρ w ∧ ρ w ≤ i} ≤ #{u | G.Adj v u}) ∧
        (i < 0 → #{w | i < ρ w ∧ ρ w < 0} + 2 * #{w | ρ w = i} ≤ #{u | G.Adj u v} + 2 ∧
        #{w | i ≤ ρ w ∧ ρ w < 0} ≤ #{u | G.Adj u v})
  · obtain ⟨t, v, ρ, h0, hadj, hcap⟩ := hs
    exact embeds_of_split (fun m hm2 hmn => ih m hm2 hmn) hW hD hG t v ρ h0 hadj hcap
  · by_cases hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1
    · exact hH1 n hn ih D hW hD hH4 hk hk3 hint G hV hG h2S hNR hs hb
    · refine hH2 n hn ih D hW hD hH4 hk hk3 hint G hV hG h2S hNR hs ?_
      push Not at hb
      obtain ⟨x, hx⟩ := hb
      exact ⟨x, by by_cases h : n ≤ #{u | G.Adj x u} + 4 <;> [exact Or.inr (hx h); exact Or.inl (by omega)]⟩

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1
