import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

/-! Incidence graph and matrix steps for the Erdős 151 short-cycle lemma. -/

open Finset SimpleGraph
open scoped SimpleGraph

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1

private theorem triangle_of_incidence_cycle {α : Type} [DecidableEq α] {lines : Finset (Finset α)} :
    let G : SimpleGraph (↥(lines.biUnion id) ⊕ ↥lines) := {
      Adj := (fun u v => match u, v with
        | .inl p, .inr l => p.val ∈ l.val
        | .inr l, .inl p => p.val ∈ l.val
        | _, _ => False),
      symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩,
      loopless := ⟨by intro u; cases u <;> exact id⟩ }
    cycleGraph 6 ⊑ G →
      ∃ a ∈ lines, ∃ b ∈ lines, ∃ c ∈ lines, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ∃ p ∈ a ∩ b, ∃ q ∈ b ∩ c, ∃ r ∈ a ∩ c, p ≠ q ∧ q ≠ r ∧ p ≠ r := by
  intro G hasSixCycle
  let rotateSixCycle : Copy (cycleGraph 6) (cycleGraph 6) := {
    toHom := ⟨fun i => i + 1, by
      have nextAdjacent : ∀ i j : Fin 6, (cycleGraph 6).Adj i j →
          (cycleGraph 6).Adj (i + 1) (j + 1) := by decide
      intro i j edge
      exact nextAdjacent i j edge⟩
    injective' := by
      change ∀ i j : Fin 6, i + 1 = j + 1 → i = j
      decide
  }
  have rightNeighbor {p : ↥(lines.biUnion id)} {v : (↥(lines.biUnion id) ⊕ ↥lines)}
      (edge : G.Adj (.inl p) v) : ∃ line : ↥lines, v = .inr line ∧ p.val ∈ line.val := by
    cases v with
    | inl _ => exact False.elim edge
    | inr l => exact ⟨l, rfl, edge⟩
  have leftNeighbor {l : ↥lines} {v : (↥(lines.biUnion id) ⊕ ↥lines)}
      (edge : G.Adj (.inr l) v) : ∃ p : ↥(lines.biUnion id), v = .inl p ∧ p.val ∈ l.val := by
    cases v with
    | inl p => exact ⟨p, rfl, edge⟩
    | inr _ => exact False.elim edge
  obtain ⟨cycle, p0, at0⟩ : ∃ cycle : Copy (cycleGraph 6) G,
      ∃ p : ↥(lines.biUnion id), cycle 0 = .inl p := by
    obtain ⟨cycle⟩ := hasSixCycle
    cases start : cycle 0 with
    | inl p => exact ⟨cycle, p, start⟩
    | inr line =>
      have adjacent : G.Adj (.inr line) (cycle 1) := by
        rw [← start]
        exact cycle.toHom.map_rel (show (cycleGraph 6).Adj 0 1 by decide)
      obtain ⟨p, at1, _⟩ := leftNeighbor adjacent
      exact ⟨cycle.comp rotateSixCycle, p, at1⟩
  have edge (i : Fin 6) : G.Adj (cycle i) (cycle (i + 1)) :=
    cycle.toHom.map_rel ((show ∀ j : Fin 6, (cycleGraph 6).Adj j (j + 1) by decide) i)
  obtain ⟨line1, at1, in1⟩ := rightNeighbor (show G.Adj (.inl p0) (cycle 1) by
    rw [← at0]; exact edge 0)
  obtain ⟨p2, at2, in2⟩ := leftNeighbor (show G.Adj (.inr line1) (cycle 2) by
    rw [← at1]; exact edge 1)
  obtain ⟨line3, at3, in3⟩ := rightNeighbor (show G.Adj (.inl p2) (cycle 3) by
    rw [← at2]; exact edge 2)
  obtain ⟨p4, at4, in4⟩ := leftNeighbor (show G.Adj (.inr line3) (cycle 4) by
    rw [← at3]; exact edge 3)
  obtain ⟨line5, at5, in5⟩ := rightNeighbor (show G.Adj (.inl p4) (cycle 5) by
    rw [← at4]; exact edge 4)
  have closes : p0.val ∈ line5.val := by
    have lastEdge := edge 5
    change G.Adj (cycle 5) (cycle 0) at lastEdge
    rwa [at5, at0] at lastEdge
  have separateLines {i j : Fin 6} {a b : ↥lines} (different : i ≠ j)
      (atI : cycle i = .inr a) (atJ : cycle j = .inr b) : a.val ≠ b.val := by
    intro equal
    exact different (cycle.injective (atI.trans ((congrArg Sum.inr (Subtype.ext equal)).trans atJ.symm)))
  have separatePoints {i j : Fin 6} {a b : ↥(lines.biUnion id)} (different : i ≠ j)
      (atI : cycle i = .inl a) (atJ : cycle j = .inl b) : a.val ≠ b.val := by
    intro equal
    exact different (cycle.injective (atI.trans ((congrArg Sum.inl (Subtype.ext equal)).trans atJ.symm)))
  exact ⟨line1.val, line1.property, line3.val, line3.property, line5.val, line5.property,
    separateLines (by decide) at1 at3, separateLines (by decide) at3 at5,
    separateLines (by decide) at1 at5,
    p2.val, mem_inter.mpr ⟨in2, in3⟩, p4.val, mem_inter.mpr ⟨in4, in5⟩,
    p0.val, mem_inter.mpr ⟨in1, closes⟩,
    separatePoints (by decide) at2 at4, separatePoints (by decide) at4 at0,
    separatePoints (by decide) at2 at0⟩

/-- The Levi graph of a minimally non-two-colorable regular family of triples is
connected and cubic, and its two parts admit the same finite indexing. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (lines : Finset (Finset α)),
    (∀ l ∈ lines, l.card = 3) →
    (∀ x ∈ lines.biUnion id, (lines.filter fun l => x ∈ l).card = 3) →
    (¬ ∃ c : α → Bool, ∀ l ∈ lines, (∃ x ∈ l, c x = true) ∧ (∃ x ∈ l, c x = false)) →
    (∀ sub ⊂ lines, ∃ c : α → Bool, ∀ l ∈ sub, (∃ x ∈ l, c x = true) ∧ (∃ x ∈ l, c x = false)) →
    let G : SimpleGraph (↥(lines.biUnion id) ⊕ ↥lines) := {
      Adj := (fun u v => match u, v with
        | .inl p, .inr l => p.val ∈ l.val
        | .inr l, .inl p => p.val ∈ l.val
        | _, _ => False),
      symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩,
      loopless := ⟨by intro u; cases u <;> exact id⟩ }
    G.Connected ∧ (∀ x, Nat.card (G.neighborSet x) = 3) ∧ Nonempty (↥lines ≃ ↥(lines.biUnion id))

/-- Equality of the absolute determinant and permanent of a nonnegative
integer matrix forces its positive permutation terms to have a common sign. -/
def H2 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (A : Matrix K K ℤ),
    (∀ i j, 0 ≤ A i j) →
    |A.det| = A.permanent →
    ∃ ε : ℤˣ, ∀ p : Equiv.Perm K, (0 < ∏ j, A (p j) j) → Equiv.Perm.sign p = ε

/-- The structural short-cycle input, Choi, Kwon and Park, Lemma 5.5,
with det-extremality expressed by the signs of perfect matchings. -/
def H3 : Prop :=
  ∀ (V K : Type) [Fintype V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (row col : K ↪ V),
    G.IsBipartiteWith (Set.range row) (Set.range col) →
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∃ ε : ℤˣ, ∀ p : Equiv.Perm K, (∀ j, G.Adj (row (p j)) (col j)) → Equiv.Perm.sign p = ε) →
    cycleGraph 6 ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1.H2 := by
  intro incidence signLaw girth
  intro α _ lines lineSize pointDegree noColor minimal detExtremal
  classical
  let G : SimpleGraph (↥(lines.biUnion id) ⊕ ↥lines) := {
    Adj := (fun u v => match u, v with
      | .inl p, .inr l => p.val ∈ l.val
      | .inr l, .inl p => p.val ∈ l.val
      | _, _ => False),
    symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩,
    loopless := ⟨by intro u; cases u <;> exact id⟩ }
  let _ : DecidableRel G.Adj := fun u v => by
    cases u <;> cases v <;> simp only [G] <;> infer_instance
  obtain ⟨conn, cubic, ⟨index⟩⟩ := incidence α lines lineSize pointDegree noColor minimal
  let row : ↥lines ↪ (↥(lines.biUnion id) ⊕ ↥lines) := index.toEmbedding.trans Function.Embedding.inl
  let col : ↥lines ↪ (↥(lines.biUnion id) ⊕ ↥lines) := Function.Embedding.inr
  have rowRange : Set.range row = Set.range (Sum.inl : ↥(lines.biUnion id) → (↥(lines.biUnion id) ⊕ ↥lines)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨index j, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨index.symm p, congrArg Sum.inl (index.apply_symm_apply p)⟩
  have bip : G.IsBipartiteWith (Set.range row) (Set.range col) := by
    rw [rowRange]
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ ⟨l, h⟩
      cases h
    · intro x y edge
      cases x with
      | inl p =>
        cases y with
        | inl _ => exact False.elim edge
        | inr l => exact Or.inl ⟨⟨p, rfl⟩, ⟨l, rfl⟩⟩
      | inr l =>
        cases y with
        | inl p => exact Or.inr ⟨⟨l, rfl⟩, ⟨p, rfl⟩⟩
        | inr _ => exact False.elim edge
  have regular (v : (↥(lines.biUnion id) ⊕ ↥lines)) : G.degree v = 3 := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using cubic v
  let A : Matrix (↥lines) (↥lines) ℤ := Matrix.of fun i j =>
    if (index i).val ∈ j.val then 1 else 0
  have nonneg (i j : ↥lines) : 0 ≤ A i j := by
    by_cases h : (index i).val ∈ j.val <;> simp [A, h]
  obtain ⟨ε, same⟩ := signLaw (↥lines) A nonneg (detExtremal index)
  have common : ∃ ε : ℤˣ, ∀ p : Equiv.Perm (↥lines),
      (∀ j, G.Adj (row (p j)) (col j)) → Equiv.Perm.sign p = ε := by
    refine ⟨ε, fun p edges => same p ?_⟩
    apply prod_pos
    intro j _
    have usesEdge : (index (p j)).val ∈ j.val := edges j
    simp [A, usesEdge]
  exact Or.inr (triangle_of_incidence_cycle (girth _ _ G row col bip conn regular common))

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1
