import OMAReductions.R_arxiv_2609_05358_R1
import Mathlib

/-! For a<b≤2a the losing residues of the two-move game form the single interval
[0,a). Consequently the union of all three angle tests misses exactly the
residues strictly between zero and b-a, for every winding number. This is the
small-ratio angle classification from Section 6, not the full conjecture. -/
namespace OMA.R_arxiv_2609_05358_R1_H2_R1
open OMA.S_arxiv_2609_05358

def H1 : Prop := ∀ a b c : ℕ, 0<a → a<b → b≤2*a →
  ((T0 a b c ∨ T1 a b c ∨ T2 a b c) ↔ (c%(a+b)=0 ∨ b-a ≤ c%(a+b)))

def H2 : Prop := ∀ a b c : ℕ, 2 ≤ a → a < b → b < c → Nat.gcd (Nat.gcd a b) c = 1 → c ≠ a+b →
  ¬ (b<2*a ∧ a+b<c ∧ c<2*b) → (2*a<b ∨ (0<c%(a+b) ∧ c%(a+b)<b-a)) →
  (∃ p ≥ 1, ∀ x, grundy {a,b,c} (x+p) = grundy {a,b,c} x) → T0 a b c ∨ T1 a b c ∨ T2 a b c

theorem main : H1 → H2 → OMA.R_arxiv_2609_05358_R1.H2 := by
  intro h1 h2 a b c ha hab hbc hg hne hs hp
  by_cases h : 2*a<b ∨ (0<c%(a+b) ∧ c%(a+b)<b-a)
  · exact h2 a b c ha hab hbc hg hne hs h hp
  · exact (h1 a b c (by omega) hab (by omega)).mpr (by omega)
end OMA.R_arxiv_2609_05358_R1_H2_R1
