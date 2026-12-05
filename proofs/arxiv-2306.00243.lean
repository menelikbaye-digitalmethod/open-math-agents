import OMAStatements.S_arxiv_2306_00243
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- A star with 350 leaves has a nonzero order-six Steiner nullvector.
-- Its coordinate sum is one. The leaf coordinates satisfy a^5 = (1 - a)^5,
-- and their fifth powers sum to 31 * 11 + 288 / 32 = 350.
-- The complex coordinates use both roots b of b^2 - 3*b + 1 = 0, via
-- a*(1 - a) = b. This gives a^5 = (1 - a)^5 = 5*b - 2.
-- The paper arXiv:2402.15621, Proposition 2.2, uses injectivity of odd powers
-- to infer equality of complex coordinates. This example uses the other roots.

namespace OMA.SteinerCounterexample

open SimpleGraph
open OMA.S_arxiv_2306_00243
open scoped BigOperators

abbrev Leaves := Fin 31 ⊕ (Fin 31 ⊕ Fin 288)
abbrev Vertices := Option Leaves

def starEdge {L : Type} : L ↪ Sym2 (Option L) where
  toFun l := s(none, some l)
  inj' := by
    intro i j h
    simpa [Sym2.eq_iff] using h

theorem starEdge_apply {L : Type} (i : L) :
    starEdge i = s(none, some i) := rfl

theorem star_edges {L : Type} [Fintype L] :
    (starGraph (none : Option L)).edgeSet.toFinite.toFinset =
      Finset.univ.map starEdge := by
  classical
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  cases u <;> cases v <;>
    simp [mem_edgeSet, starGraph_adj, starEdge_apply]

theorem cut_adj {L : Type} (i : L) {v w : Option L}
    (h : ((starGraph none).deleteEdges {starEdge i}).Adj v w) :
    v ≠ some i ∧ w ≠ some i := by
  rw [deleteEdges_adj, starGraph_adj, Set.mem_singleton_iff] at h
  rcases h with ⟨⟨hne, hv | hw⟩, he⟩
  · subst v
    exact ⟨by simp, fun e ↦ he (by rw [e]; rfl)⟩
  · subst w
    exact ⟨fun e ↦ he (by rw [e]; exact Sym2.eq_swap), by simp⟩

theorem cut_walk {L : Type} (i : L) {v w : Option L}
    (p : ((starGraph none).deleteEdges {starEdge i}).Walk v w) :
    v = w ∨ (v ≠ some i ∧ w ≠ some i) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons h _ ih =>
    obtain ⟨hv, hw⟩ := cut_adj i h
    exact Or.inr ⟨hv, ih.elim (fun e ↦ e ▸ hw) And.right⟩

theorem cut_reachable {L : Type} (i : L) (v w : Option L) :
    ((starGraph none).deleteEdges {starEdge i}).Reachable v w ↔
      (v = some i ↔ w = some i) := by
  constructor
  · rintro ⟨p⟩
    rcases cut_walk i p with e | ⟨hv, hw⟩
    · rw [e]
    · simp [hv, hw]
  · intro h
    by_cases hv : v = some i
    · rw [hv, h.mp hv]
    · have hw : w ≠ some i := fun hwi ↦ hv (h.mpr hwi)
      have toCenter : ∀ z : Option L, z ≠ some i →
          ((starGraph none).deleteEdges {starEdge i}).Reachable z none := by
        intro z hz
        cases z with
        | none => exact SimpleGraph.Reachable.rfl
        | some j =>
          apply SimpleGraph.Adj.reachable
          simp [deleteEdges_adj, starGraph_adj, starEdge_apply] at hz ⊢
          exact hz
      exact (toCenter v hv).trans (toCenter w hw).symm

theorem star_side {L : Type} [Fintype L] [DecidableEq L] (x : Option L → ℂ)
    (hx : ∑ w, x w = 1) (i : L) (v : Option L) :
    sideSum (starGraph none) x (starEdge i) v =
      if v = some i then x (some i) else 1 - x (some i) := by
  classical
  unfold sideSum
  by_cases h : v = some i
  · rw [if_pos h]
    have hf : Finset.univ.filter (((starGraph none).deleteEdges {starEdge i}).Reachable v)
        = {some i} := by
      ext w
      simp [cut_reachable, h]
    rw [hf, Finset.sum_singleton]
  · rw [if_neg h]
    have hf : Finset.univ.filter (((starGraph none).deleteEdges {starEdge i}).Reachable v)
        = Finset.univ.erase (some i) := by
      ext w
      simp [cut_reachable, h]
    rw [hf, ← hx, Finset.sum_erase_eq_sub (Finset.mem_univ _)]

noncomputable def coord (b : ℝ) : ℂ :=
  (1 + (Real.sqrt (4 * b - 1) : ℂ) * Complex.I) / 2

theorem coord_product (b : ℝ) (hb : 0 ≤ 4 * b - 1) :
    coord b * (1 - coord b) = (b : ℂ) := by
  have hs : (Real.sqrt (4 * b - 1) : ℂ) ^ 2 = 4 * (b : ℂ) - 1 := by
    exact_mod_cast Real.sq_sqrt hb
  unfold coord
  linear_combination -(Real.sqrt (4 * b - 1) : ℂ)^2 / 4 * Complex.I_sq + 1 / 4 * hs

theorem coord_fifths (a b : ℂ) (h : a * (1 - a) = b) (hb : b ^ 2 - 3 * b + 1 = 0) :
    a ^ 5 = 5 * b - 2 ∧ (1 - a) ^ 5 = 5 * b - 2 := by
  have hd : a ^ 5 - (1 - a) ^ 5 = 0 := by
    calc
      _ = (2 * a - 1) * ((a * (1 - a)) ^ 2 - 3 * (a * (1 - a)) + 1) := by ring
      _ = 0 := by rw [h, hb, mul_zero]
  have hs : a ^ 5 + (1 - a) ^ 5 = 10 * b - 4 := by
    calc
      _ = 1 - 5 * (a * (1 - a)) + 5 * (a * (1 - a)) ^ 2 := by ring
      _ = _ := by rw [h]; linear_combination 5 * hb
  constructor
  · linear_combination (hs + hd) / 2
  · linear_combination (hs - hd) / 2

noncomputable def leafValues (a b : ℂ) : Leaves → ℂ
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr _) => 1 / 2

noncomputable def starValues (a b : ℂ) : Vertices → ℂ
  | none => 1 - ∑ l, leafValues a b l
  | some l => leafValues a b l

theorem counterexample :
    ∃ x : Vertices → ℂ, x ≠ 0 ∧ ∀ v, derivative (starGraph none) 6 x v = 0 := by
  classical
  let r := Real.sqrt 5
  let b₁ : ℝ := (3 + r) / 2
  let b₂ : ℝ := (3 - r) / 2
  have hr : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrlt : r < 5 / 2 := by nlinarith [sq_nonneg (r - 5 / 2)]
  have hb₁ : b₁ ^ 2 - 3 * b₁ + 1 = 0 := by
    dsimp [b₁]
    linear_combination hr / 4
  have hb₂ : b₂ ^ 2 - 3 * b₂ + 1 = 0 := by
    dsimp [b₂]
    linear_combination hr / 4
  obtain ⟨ha₁, hc₁⟩ := coord_fifths (coord b₁) (b₁ : ℂ)
    (coord_product b₁ (by dsimp [b₁]; linarith)) (by exact_mod_cast hb₁)
  obtain ⟨ha₂, hc₂⟩ := coord_fifths (coord b₂) (b₂ : ℂ)
    (coord_product b₂ (by dsimp [b₂]; linarith)) (by exact_mod_cast hb₂)
  have hab : coord b₁ ^ 5 + coord b₂ ^ 5 = 11 := by
    rw [ha₁, ha₂]
    have hs : (b₁ : ℂ) + (b₂ : ℂ) = 3 := by
      exact_mod_cast (show b₁ + b₂ = 3 by dsimp [b₁, b₂]; ring)
    linear_combination 5 * hs
  let x := starValues (coord b₁) (coord b₂)
  have hx : ∑ w, x w = 1 := by simp [x, starValues, Fintype.sum_option]
  have hl (l : Leaves) : (1 - x (some l)) ^ 5 = x (some l) ^ 5 := by
    rcases l with i | (i | i)
    · simp only [x, starValues, leafValues]; exact hc₁.trans ha₁.symm
    · simp only [x, starValues, leafValues]; exact hc₂.trans ha₂.symm
    · norm_num [x, starValues, leafValues]
  refine ⟨x, ?_, fun v ↦ ?_⟩
  · intro hx0
    simp [hx0] at hx
  · simp only [derivative, star_edges, Finset.sum_map, Nat.reduceSub, hx, one_pow]
    have hh (l : Leaves) :
        sideSum (starGraph none) x (starEdge l) v ^ 5 = x (some l) ^ 5 := by
      rw [star_side x hx]
      split
      · rfl
      · exact hl l
    simp_rw [hh]
    rw [Finset.sum_sub_distrib]
    norm_num [Leaves, x, starValues, leafValues, Fintype.sum_sum_type]
    linear_combination -31 * hab

end OMA.SteinerCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_00243.main) := by
  intro h
  obtain ⟨x, hx, hgrad⟩ := OMA.SteinerCounterexample.counterexample
  exact hx (h OMA.SteinerCounterexample.Vertices (by norm_num [OMA.SteinerCounterexample.Vertices,
    OMA.SteinerCounterexample.Leaves]) 6 (by norm_num) ⟨3, by norm_num⟩
    (SimpleGraph.starGraph none) (SimpleGraph.isTree_starGraph none) x hgrad)
