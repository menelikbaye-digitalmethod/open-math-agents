import Mathlib

/-!
# Largest finite projective intersections of equal-degree hypersurfaces

Conjecture 1.6 of https://arxiv.org/abs/2507.05732 predicts the maximum
number of distinct projective points in a finite common zero locus.
-/

namespace OMA.S_arxiv_2507_05732

abbrev Exponents (d m : ℕ) := Fin (m + 1) → Fin (d + 1)

def allowed {d m : ℕ} (a : Exponents d m) : Prop :=
  (∑ i, (a i).val) = d ∧
  ∀ i, 0 < i.val → i.val < m → (a i).val ≠ d

def lexLt {d m : ℕ} (a b : Exponents d m) : Prop :=
  ∃ i, a i < b i ∧ ∀ j < i, a j = b j

noncomputable def rank {d m : ℕ} (a : Exponents d m) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Exponents d m)).filter (fun b => allowed b ∧ lexLt a b)).card + 1

def predicted {d m : ℕ} (a : Exponents d m) : ℕ :=
  ∑ i : Fin m, (a i.castSucc).val * d ^ (m - 1 - i.val)

abbrev Form (K : Type) [CommSemiring K] (m : ℕ) := MvPolynomial (Fin (m + 1)) K

def finiteLocus {K : Type} [Field K] {m r : ℕ}
    (forms : Fin r → Form K m) : Set (Fin (m + 1) → K) :=
  {x | (∃ i, x i = 1 ∧ ∀ j < i, x j = 0) ∧ ∀ i, MvPolynomial.eval x (forms i) = 0}

def system {K : Type} [Field K] {m r : ℕ} (d : ℕ)
    (forms : Fin r → Form K m) : Prop :=
  (∀ i, (forms i).IsHomogeneous d) ∧ LinearIndependent K forms ∧
    (finiteLocus forms).Finite

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ),
      1 ≤ d → 1 ≤ m → m ≤ r → r ≤ Nat.choose (d + m) m →
      ∃ a : Exponents d m,
        allowed a ∧ rank a = r - (m - 1) ∧
        (∃ forms : Fin r → Form K m, system d forms ∧
          (finiteLocus forms).ncard = predicted a) ∧
        (∀ forms : Fin r → Form K m, system d forms →
          (finiteLocus forms).ncard ≤ predicted a) := by
  sorry

end OMA.S_arxiv_2507_05732
