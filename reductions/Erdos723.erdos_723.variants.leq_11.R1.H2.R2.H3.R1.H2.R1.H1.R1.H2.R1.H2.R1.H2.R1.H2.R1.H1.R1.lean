import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Pure-kernel 4-hypothesis reduction of
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`,
splitting the 4-word universal quantifier `∀ w ∈ [0x1da9807, 0x2e69807, 0x3569807, 0x35a5807]`
into its 4 individual word cases `H1..H4`.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @denstu473

open Finset
open scoped Classical

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

private def WordCase (w : ℕ) : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e => w.testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e : Q => (Sum.inl (Sum.inl e) : P))
  let A : Fin 8 → P → Bool := fun a => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false)
  let star (a : Fin 8) := S.filter (fun p => A a p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star (fun b => b.1)
  ¬ ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)), F.card = 95 ∧
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
    (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (F.filter (fun t => t.card = 8)).card = 51

def H1 : Prop := WordCase 0x1da9807
def H2 : Prop := WordCase 0x2e69807
def H3 : Prop := WordCase 0x3569807
def H4 : Prop := WordCase 0x35a5807

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
