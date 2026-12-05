import Mathlib

/-!
Mikhail Kurkov's two triangular updates for the A140717 and A227543 row
polynomials and his antidiagonal identity with the continued fraction
A227309. Dyck area is the sum of the heights before the up-steps.
Source: https://oeis.org/A140717 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a140717

open scoped Polynomial

def height (w : List Bool) (i : ℕ) : ℤ :=
  ((w.take i).map (fun b => if b then (1 : ℤ) else -1)).sum

def isDyck (w : List Bool) : Prop :=
  height w w.length = 0 ∧ ∀ i : ℕ, 0 ≤ height w i

def peakStatistic (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length,
    if w[i]? = some true ∧ w[i+1]? = some false then (height w i).toNat else 0

def area (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length, if w[i]? = some true then (height w i).toNat else 0

noncomputable def row (s : List Bool → ℕ) (n : ℕ) : ℚ[X] := by
  classical
  exact ∑ w : Fin (2*n) → Bool,
    if isDyck (List.ofFn w) then Polynomial.X ^ s (List.ofFn w) else 0

noncomputable def pairStep (r i j : ℕ) (v : ℕ → ℚ[X]) : ℕ → ℚ[X] :=
  Function.update (Function.update v i (v i + Polynomial.X^(r*(j-i))*v j))
    j (Polynomial.X*v i + v j)

noncomputable def algorithm (r m : ℕ) : ℕ → ℚ[X] :=
  ((List.range' 1 (m-1)).foldl (fun (s : (ℕ → ℚ[X]) × (ℕ → ℚ[X])) i =>
    let v := (List.range' (i+1) (m-i)).foldl (fun v j => pairStep r i j v) s.1
    (v, Function.update s.2 (i+1) (v (i+1))))
    (fun _ => 1, fun _ => 1)).2

noncomputable def fraction : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | m+1, d => (1 - PowerSeries.X^(1+(d+1)/2) * fraction m (d+1))⁻¹

theorem main :
    (∀ n m : ℕ, 0 < n → n ≤ m →
      algorithm 1 m n = row peakStatistic n ∧ algorithm 2 m n = row area n) ∧
    (∀ N : ℕ, (∑ n ∈ Finset.range (N+1), (row peakStatistic n).coeff (N-n)) =
      PowerSeries.coeff N (fraction (N+1) 0)) := by
  sorry

end OMA.S_oeis_a140717
