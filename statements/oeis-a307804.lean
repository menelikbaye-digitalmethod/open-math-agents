import Mathlib

/-!
# Independent column recurrence and production matrix of A307804
Source: https://oeis.org/A307804 (R. J. Mathar, with conjectures from Mikhail Kurkov).
Prior proofs: https://mathoverflow.net/a/510377 and https://mathoverflow.net/a/490571.

The table is specified independently by marking one vertex and deleting its
whole connected component. For the graph specialization the component weights
count actual adjacency matrices of connected labelled two-regular directed
multigraphs. The graph triangle uses Gilbert's divided-power formula from the entry.
The inverse refined Eulerian coefficients are given by the formal series in
https://oeis.org/A356145. The formula covers arbitrary rational component weights.
-/

namespace OMA.S_oeis_a307804

open PowerSeries Finset

abbrev S := PowerSeries ℚ

noncomputable def ec (P : S) (n : ℕ) : ℚ := n.factorial*coeff n P

noncomputable def egf (a : ℕ → ℚ) : S := PowerSeries.mk (fun n => a n/n.factorial)

noncomputable def F (b : ℕ → ℚ) : S := egf (fun n => if n=0 then 0 else b n)

noncomputable def col (b : ℕ → ℚ) (k : ℕ) : S := C ((k.factorial:ℚ)⁻¹)*(F b)^k

def table (b : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => 0
  | n+1,k+1 => ∑ i∈range (n+1),(n.choose i:ℚ)*b (i+1)*table b (n-i) k
termination_by n k => k

def aux (b : ℕ → ℚ) (n : ℕ) : ℚ := if n=0 then 0 else
  n*b (n+1)-∑ j∈Icc 1 (n-1),if h : j < n then
    ((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j else 0
termination_by n

noncomputable def rate (b : ℕ → ℚ) (hb : b 1=1) : S :=
  subst ((F b).substInvOfIsUnit (by simp [F,egf,hb])) (derivative ℚ (F b))

noncomputable def inverseEuler (b : ℕ → ℚ) (hb : b 1=1) (n : ℕ) := ec (rate b hb) n

abbrev Matrix (n : ℕ) := Fin n → Fin n → Fin 3

def Regular {n : ℕ} (G : Matrix n) : Prop :=
  (∀ i, (∑ j, (G i j : ℕ)) = 2) ∧ (∀ j, (∑ i, (G i j : ℕ)) = 2)

def Connected {n : ℕ} (G : Matrix n) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ →
    ∃ i ∈ A, ∃ j ∉ A, G i j ≠ 0 ∨ G j i ≠ 0

noncomputable def connectedCount (n : ℕ) : ℚ := by
  classical
  exact if n = 0 then 0 else ((univ.filter (fun G : Matrix n => Regular G ∧ Connected G)).card : ℚ)

noncomputable def graphEntry (n k : ℕ) : ℚ := ec (col connectedCount k) n

theorem main :
    (∀ (b : ℕ → ℚ) (hb : b 1 = 1),
      (∀ n, table b n n = 1) ∧
      (∀ n k, 0 < k → k < n → table b n k =
        (∑ j∈Icc 2 (n-k+1), aux b (j-1)*(n.choose j:ℚ)*table b (n-j+1) k)/((n:ℚ)-k)) ∧
      (∀ n k, table b (n+1) (k+1) = ∑ j∈Icc k n,
        (j.choose k:ℚ)*inverseEuler b hb (j-k)*table b n j)) ∧
    (∃ hb : connectedCount 1 = 1,
      (∀ n, graphEntry n n = 1) ∧
      (∀ n k, 0 < k → k < n → graphEntry n k =
        (∑ j∈Icc 2 (n-k+1), aux connectedCount (j-1)*(n.choose j:ℚ)*graphEntry (n-j+1) k)/((n:ℚ)-k)) ∧
      (∀ n k, graphEntry (n+1) (k+1) = ∑ j∈Icc k n,
        (j.choose k:ℚ)*inverseEuler connectedCount hb (j-k)*graphEntry n j)) := by
  sorry

end OMA.S_oeis_a307804
