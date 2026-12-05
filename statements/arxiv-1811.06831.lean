import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1811_06831

def InLattice {n q : ℕ} (a : Fin n → ZMod q) (v : Fin n → ℤ) : Prop :=
  ∑ i, (v i : ZMod q) * a i = 0

def IsLatticeBasis {n q : ℕ} (a : Fin n → ZMod q) (B : Fin n → Fin n → ℤ) : Prop :=
  (∀ j, InLattice a (B j)) ∧
    ∀ v : Fin n → ℤ, InLattice a v →
      ∃! c : Fin n → ℤ, ∀ i, v i = ∑ j, c j * B j i

noncomputable def basisLength {n : ℕ} (B : Fin n → Fin n → ℤ) : ℝ :=
  sSup (Set.range (fun j => Real.sqrt (∑ i, (B j i : ℝ) ^ 2)))

noncomputable def latticeHeight {n q : ℕ} (a : Fin n → ZMod q) : ℝ :=
  Real.log (sInf {L | ∃ B : Fin n → Fin n → ℤ, IsLatticeBasis a B ∧ L = basisLength B}) /
    Real.log (q : ℝ)

def HasLift {n q : ℕ} (a : Fin n → ZMod q) (p k : ℕ) : Prop :=
  ∃ v : Fin n ⊕ Fin 2 → ℤ,
    (∑ i, v i ^ 2) = (p : ℤ) ^ (2 * k) ∧
    (∀ i : Fin n, (v (Sum.inl i) : ZMod q) = (p : ZMod q) ^ k * a i) ∧
    ∀ i : Fin 2, (v (Sum.inr i) : ZMod q) = 0

/-- Conjecture 1.6 of https://arxiv.org/abs/1811.06831. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q ≤ q →
      ∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ Real.log (q : ℝ) →
        ∀ a : Fin n → ZMod q, (∑ i, a i ^ 2) = 1 →
          ∃ k : ℕ, HasLift a p k ∧
            (n : ℝ) / ((n : ℝ) + 1) * ((k : ℝ) * Real.log (p : ℝ) / Real.log (q : ℝ)) ≤
              (n : ℝ) / ((n : ℝ) + 1) * (1 + latticeHeight a) +
                C * (Real.log (Real.log (q : ℝ)) / Real.log (q : ℝ)) := by
  sorry

end OMA.S_arxiv_1811_06831
