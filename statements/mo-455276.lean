import Mathlib

namespace OMA.S_mo_455276

/-- The column companion convention has ones immediately below the diagonal. -/
def companion {K : Type*} [Field K] {n : ℕ} (p : Polynomial K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Fin.lastCases (-p.coeff i)
    (fun k => if i = k.succ then 1 else 0) j

/-- Each walk contributes the weight of its terminal vertex. -/
def weightedWalk {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R)
    (length : ℕ) (v : Fin d) : R :=
  ∑ u, (Fintype.card {p : G.Walk v u // p.length = length} : R) * w u

/-- Column j counts walks of length j + shift from each row vertex. -/
def walkMatrix {R : Type*} [Semiring R] {d : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → R)
    (shift : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun v j => weightedWalk G w (j.val + shift) v

/-- A signed sum of walk families. A permutation assigns a starting vertex to
each prescribed length, and the walks in a family are chosen independently. -/
def signedFamilies {K : Type*} [Field K] {d m : ℕ}
    (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (w : Fin d → K)
    (rows cols : Fin m → Fin d) : K :=
  ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
    ∏ j, weightedWalk G w (cols j).val (rows (σ j))

/-- In any given one-block Frobenius representation, the first column supplies
the endpoint weights for all entries of U and AU. Deleting one start and one
length gives the signed numerator for an inverse entry. One can also choose
a Frobenius basis whose entries count walks with natural endpoint multiplicities. -/
theorem main :
    ∀ {K : Type*} [Field K] [CharZero K] {n : ℕ}
      (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
      let A := G.adjMatrix K
      let C := companion (n := n) A.charpoly
      U.det ≠ 0 → A = U * C * U⁻¹ →
      let w := U.col 0
      U = walkMatrix G w 0 ∧
      A * U = walkMatrix G w 1 ∧
      (∀ j v, U⁻¹ j v =
        (-1 : K) ^ (v.val + j.val) * signedFamilies G w v.succAbove j.succAbove /
          signedFamilies G w id id) ∧
      ∃ colors : Fin (n + 1) → ℕ,
        let V := (walkMatrix G colors 0).map (Nat.cast : ℕ → K)
        V.det ≠ 0 ∧ A = V * C * V⁻¹ := by sorry

end OMA.S_mo_455276
