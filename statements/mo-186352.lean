import Mathlib

/-!
Johann Cigler's question on the logarithms of two triangular matrix families.
Source: https://mathoverflow.net/questions/186352 (CC BY-SA 3.0).

The logarithm of a finite lower unitriangular matrix is its finite Taylor sum.
The source's quotient is written as a product identity so that it also covers
zero entries when r = 1. The coefficients h(k) are A_k/k! in the question.
-/

namespace OMA.S_mo_186352

def weight (r : Option ℕ) (n k : ℕ) : ℚ :=
  match r with
  | none => (n.factorial : ℚ) / (k.factorial * ((n - 2*k).factorial : ℚ))
  | some t => (t : ℚ)^k * ((n/2).choose k : ℚ) *
      (∏ j ∈ Finset.range k, ((((n+1-2*j)/2 : ℕ) : ℚ) * t - 1))

def entry (m : ℕ) (r : Option ℕ) (n k : ℕ) : ℚ :=
  weight r n k * ((m+n-k-1).factorial : ℚ) / (m+n-1).factorial

def triangle (m : ℕ) (r : Option ℕ) (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℚ :=
  fun i j => if j.val ≤ i.val ∧ (i.val-j.val)%2 = 0 then
    entry m r i.val ((i.val-j.val)/2) else 0

def matrixLog {N : ℕ} (A : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℚ :=
  ∑ q ∈ Finset.range N, (((-1 : ℚ)^q) / (q+1 : ℕ)) • ((A-1)^(q+1))

/-- Coefficients of (1+x)G(x) = (1-x)G(x/(1-x)^2), with G(0)=0 and A₁=1.
For j ≥ 1, the coefficient of x^N in x^j (1-x)^(1-2j) is
binomial(N+j-2,N-j) when j ≤ N. -/
def julia (h : ℕ → ℚ) : Prop :=
  h 0 = 0 ∧ h 1 = 1 ∧ ∀ N : ℕ, 1 ≤ N →
    h N + h (N-1) = ∑ j : Fin N,
      (((N+(j.val+1)-2).choose (N-(j.val+1)) : ℕ) : ℚ) * h (j.val+1)

theorem main :
    (∃! h : ℕ → ℚ, julia h) ∧
    ∀ h : ℕ → ℚ, julia h →
      h 2 = -1/2 ∧
      ∀ (m : ℕ) (r : Option ℕ), 1 ≤ m → (∀ t ∈ r, 1 ≤ t) →
      ∀ (N : ℕ) (n k : ℕ) (hn : n ≤ N) (hk : 2*k ≤ n),
        matrixLog (triangle m r N) ⟨n, by omega⟩ ⟨n-2*k, by omega⟩ =
          entry m r n k * ((k.factorial : ℚ) * h k) *
            ((m+n-2*k).factorial : ℚ) / (m+n-k-1).factorial := by
  sorry

end OMA.S_mo_186352
