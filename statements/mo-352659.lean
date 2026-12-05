import Mathlib
/-!
# Systems of imprimitivity for irreducible subgroup of GU(n,q)
Source: https://mathoverflow.net/questions/352659
Credit: @Aryan-Poonacha
Ask: My question is: is it true that ${\bf f}(V_i,V_j)=0$ for $i \ne j$?
Omitted: whether another orthogonal imprimitivity system can always be found.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are my own.
F_{q^2} with its conjugation is a finite field K with an automorphism σ of order 2 (σ x = x^q);
f(u,v) = Σ u_i A_ij σ(v_j) with A Hermitian and det A ≠ 0; H ≤ GU means H preserves f.
-/
namespace OMA.S_mo_352659

/-- The sesquilinear form with Gram matrix `A`, linear in the first argument. -/
def form {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K) (A : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) : K :=
  ∑ i, ∑ j, u i * A i j * σ (v j)

theorem main : ∀ (K : Type) [Field K] [Fintype K] (σ : K ≃+* K),
    (∀ x, σ (σ x) = x) → (∃ x, σ x ≠ x) →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
    (∀ i j, A j i = σ (A i j)) → A.det ≠ 0 →
    ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
    (∀ h ∈ H, (h.val.transpose * A) * σ.toRingHom.mapMatrix h.val = A) →
    (∀ W : Submodule K (Fin n → K),
        (∀ h ∈ H, ∀ w ∈ W, Matrix.mulVec (h : Matrix (Fin n) (Fin n) K) w ∈ W) →
        W = ⊥ ∨ W = ⊤) →
    ∀ (k : ℕ) (Vs : Fin k → Submodule K (Fin n → K)),
    2 ≤ k → (∀ i, Vs i ≠ ⊥) → DirectSum.IsInternal Vs →
    (∀ h ∈ H, ∀ i, ∃ j,
        (Vs i).map (Matrix.mulVecLin (h : Matrix (Fin n) (Fin n) K)) = Vs j) →
    (∀ i, ∀ v ∈ Vs i, (∀ w ∈ Vs i, form σ A v w = 0) → v = 0) →
    ∀ i j : Fin k, i ≠ j → ∀ u ∈ Vs i, ∀ v ∈ Vs j, form σ A u v = 0 := by
  sorry

end OMA.S_mo_352659
