import Mathlib

/-!
# Matrix affine functions and matrix convex sets

Source: https://mathoverflow.net/questions/430298
Credit: @marcusbuffett
-/

namespace OMA.S_mo_430298

open scoped BigOperators

open scoped BigOperators ComplexConjugate

def BlockCombine {V : Type} [AddCommMonoid V] [Module ℂ V] {k : ℕ}
    {m : ℕ+} (n : Fin k → ℕ+)
    (a : ∀ i, Matrix (Fin (n i : ℕ)) (Fin (m : ℕ)) ℂ)
    (x : ∀ i, Matrix (Fin (n i : ℕ)) (Fin (n i : ℕ)) V) :
    Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) V :=
  fun s t => ∑ i, ∑ u, ∑ v, (star (a i u s) * a i v t) • x i u v

def MatrixConvexFamily {V : Type} [AddCommMonoid V] [Module ℂ V]
    (K : ∀ n : ℕ+, Set (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) V)) : Prop :=
  ∀ (k : ℕ) (m : ℕ+) (n : Fin k → ℕ+)
    (a : ∀ i, Matrix (Fin (n i : ℕ)) (Fin (m : ℕ)) ℂ),
    (∑ i, (a i).conjTranspose * a i) = 1 →
    ∀ x : ∀ i, K (n i), BlockCombine n a (fun i => (x i).val) ∈ K m

def MatrixAffineMaps {V : Type} [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
    (K : ∀ n : ℕ+, Set (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) V))
    (hK : MatrixConvexFamily K)
    (W : Type) [AddCommMonoid W] [Module ℂ W] [TopologicalSpace W] :=
  { F : ∀ n : ℕ+, K n → Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) W //
      Continuous (F 1) ∧
      ∀ (k : ℕ) (m : ℕ+) (n : Fin k → ℕ+)
        (a : ∀ i, Matrix (Fin (n i : ℕ)) (Fin (m : ℕ)) ℂ)
        (ha : (∑ i, (a i).conjTranspose * a i) = 1) (x : ∀ i, K (n i)),
        F m ⟨BlockCombine n a (fun i => (x i).val), hK k m n a ha x⟩ =
          BlockCombine n a (fun i => F (n i) (x i)) }

-- The level-one continuity condition and matrix affinity are both taken
-- entrywise in the coefficient indices. Compactness of the source levels
-- imposes no additional condition on the identification.
theorem main :
    ∀ (V : Type) [AddCommMonoid V] [Module ℂ V] [TopologicalSpace V]
      (K : ∀ n : ℕ+, Set (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) V))
      (hK : MatrixConvexFamily K) (r : ℕ+),
      (∀ n, IsCompact (K n)) →
      ∃ e : Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) (MatrixAffineMaps K hK ℂ) ≃
          MatrixAffineMaps K hK (Matrix (Fin (r : ℕ)) (Fin (r : ℕ)) ℂ),
        ∀ F n x i j a b, (e F).val n x i j a b = (F a b).val n x i j := by
  sorry

end OMA.S_mo_430298
