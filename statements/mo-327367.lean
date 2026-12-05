import Mathlib

/-!
# A weighted Ehrhart recurrence for the q-Kostant flow count

Source: https://mathoverflow.net/questions/327367
Credit: @romechenko

Each nonnegative integral flow contributes q to the power of its
total flow. The generating series over dilations is rational. A
denominator can use one factor for every integral flow on the
original polytope, including all its vertices. The displayed
recurrence is the resulting coefficient identity.
-/

open scoped BigOperators

namespace OMA.S_mo_327367

abbrev EdgeSet (n : ℕ) := Finset (Fin n × Fin n)

def mass {n : ℕ} (b : Fin n → ℤ) : ℕ := ∑ i, (b i).natAbs

abbrev BoundedFlow {n : ℕ} (E : EdgeSet n) (b : Fin n → ℤ) (k : ℕ) :=
  E → Fin (k * mass b + 1)

def balance {n : ℕ} (E : EdgeSet n) (f : E → ℕ) (i : Fin n) : ℤ :=
  (∑ e : E, if e.val.1 = i then (f e : ℤ) else 0) -
    (∑ e : E, if e.val.2 = i then (f e : ℤ) else 0)

noncomputable def flows {n : ℕ} (E : EdgeSet n) (b : Fin n → ℤ) (k : ℕ) :
    Finset (BoundedFlow E b k) := by
  classical
  exact Finset.univ.filter fun f => ∀ i, balance E (fun e => (f e).val) i = (k : ℤ) * b i

def weight {n : ℕ} {E : EdgeSet n} {b : Fin n → ℤ} {k : ℕ}
    (f : BoundedFlow E b k) : ℕ :=
  ∑ e : E, (f e).val

noncomputable def weightedCount {n : ℕ} (E : EdgeSet n) (b : Fin n → ℤ) (k : ℕ) :
    Polynomial ℤ :=
  ∑ f ∈ flows E b k, Polynomial.X ^ weight f

def triangleEdges : EdgeSet 3 :=
  Finset.univ.filter fun e => e.1 < e.2

def triangleBalance (i : Fin 3) : ℤ :=
  if i.val = 0 then 1 else if i.val = 2 then -1 else 0

theorem main :
    (∀ (n : ℕ) (E : EdgeSet n) (b : Fin n → ℤ),
      (∀ e ∈ E, e.1 < e.2) →
      let integralFlows := flows E b 1
      ∀ k : ℕ, integralFlows.card < k →
        (∑ S ∈ integralFlows.powerset,
          Polynomial.C ((-1 : ℤ) ^ S.card) *
          Polynomial.X ^ (∑ f ∈ S, weight f) *
          weightedCount E b (k - S.card)) = 0) ∧
    (∀ k : ℕ, (1 - Polynomial.X) * weightedCount triangleEdges triangleBalance k =
      Polynomial.X ^ k - Polynomial.X ^ (2 * k + 1)) := by
  sorry

end OMA.S_mo_327367
