import OMAReductions.R_arxiv_1809_08324_R1
import Mathlib

/-! The prime cyclic, translation-invariant case of the bipartite directed
cycle bound. Alternating two-step moves form the sumset R+T. Absence of a
short return forces successive balls to grow by at least |R+T| each round
by Cauchy–Davenport, which is impossible by the stated degree threshold. -/
namespace OMA.R_arxiv_1809_08324_R1_H2_R1

def H1 : Prop := ∀ k p : ℕ, 1 ≤ k → p.Prime → ∀ R T : Finset (ZMod p),
    R.Nonempty → T.Nonempty → p < k*T.card + R.card →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a b : ℕ → ZMod p), a j = a 0 ∧
      ∀ i < j, b i - a i ∈ R ∧ a (i+1) - b i ∈ T

def H2 : Prop := ∀ (k : ℕ), 4 ≤ k → ∀ α β : ℝ, 0 < α → 0 < β → 1 < k*α+β → 2*α+β ≤ 1 →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)] [∀ b, DecidablePred (s b)],
    (∀ a, β * Fintype.card B ≤ (Finset.univ.filter (r a)).card) →
    (∀ b, α * Fintype.card A ≤ (Finset.univ.filter (s b)).card) →
    (¬ ∃ (p : ℕ) (_ : p.Prime) (f : A ≃ ZMod p) (g : B ≃ ZMod p) (R T : Finset (ZMod p)),
      R.Nonempty ∧ T.Nonempty ∧ p < k*T.card + R.card ∧
      (∀ a b, g b - f a ∈ R → r a b) ∧ (∀ b a, f a - g b ∈ T → s b a)) →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧ ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i+1))

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1.H2 := by
  intro h1 h2 k hk α β ha hb hab hl A B _ _ _ _ r s _ _ hr hs
  by_cases h : ∃ (p : ℕ) (_ : p.Prime) (f : A ≃ ZMod p) (g : B ≃ ZMod p) (R T : Finset (ZMod p)),
      R.Nonempty ∧ T.Nonempty ∧ p < k*T.card + R.card ∧
      (∀ a b, g b - f a ∈ R → r a b) ∧ (∀ b a, f a - g b ∈ T → s b a)
  · obtain ⟨p,hp,f,g,R,T,hR,hT,hc,hr',hs'⟩ := h
    obtain ⟨j,hj,hjk,a,b,he,hwalk⟩ := h1 k p (by omega) hp R T hR hT hc
    exact ⟨j,hj,hjk, f.symm ∘ a,g.symm ∘ b,congrArg f.symm he,fun i hi =>
      ⟨hr' _ _ (by simpa using (hwalk i hi).1),hs' _ _ (by simpa using (hwalk i hi).2)⟩⟩
  · exact h2 k hk α β ha hb hab hl A B r s hr hs h
end OMA.R_arxiv_1809_08324_R1_H2_R1
