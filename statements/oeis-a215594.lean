import Mathlib

namespace OMA.S_oeis_a215594
open Finset

/-- Exponents in Ramanujan's bilateral sum f(x,x⁴), at the indices k and −k. -/
def low (k : ℕ) : ℕ := 5 * k.choose 2 + k
def high (k : ℕ) : ℕ := low k + 3*k
/-- The exponent of x in the term of Ramanujan's bilateral sum indexed by z. -/
def exponent : ℤ → ℕ
  | .ofNat k => low k
  | .negSucc k => high (k+1)


/-- Ramanujan's bilateral theta function with arguments (x,x⁴) or (−x,−x⁴),
where x=1/n. The sign on the term indexed by z is (−1)^|z|. -/
noncomputable def ramanujan (s:Bool) (n:ℕ) : ℝ :=
  ∑' z:ℤ, (if s then (-1:ℝ)^z.natAbs else 1)*(1/(n:ℝ))^(exponent z)

/-- The A215594 generating function, evaluated at 1/n. -/
noncomputable def originalValue (n:ℕ) : ℝ := ramanujan true n / ramanujan false n

/-- Real complete quotients of the regular continued fraction, including termination. -/
noncomputable def complete (x:ℝ) : ℕ → Option ℝ
  | 0 => some x
  | i+1 => (complete x i).bind fun y => if Int.fract y=0 then none else some ((Int.fract y)⁻¹)

def EventualQP (f : ℕ → Option ℤ) : Prop :=
  ∃ (M : ℕ) (hM : 0 < M) (P : Fin M → Polynomial ℚ) (N : ℕ),
    ∀ m : ℕ, N ≤ m → ∃ z : ℤ, f m = some z ∧
      (z : ℚ) = (P ⟨m % M, Nat.mod_lt _ hM⟩).eval (m:ℚ)


/-- Bala's June 2025 conjecture, together with the four even-input examples.
The initial integer part is digit zero. -/
def Statement : Prop :=
  (∀ i:ℕ, ∀ b:Fin 2, EventualQP fun m=>
    (complete (originalValue (2*m+b.val)) i).map Int.floor) ∧
  (∀ m:ℕ, 2 ≤ m →
    (complete (originalValue (2*m)) 4).map Int.floor = some (2*(m:ℤ)^2-1) ∧
    (complete (originalValue (2*m)) 11).map Int.floor = some (2*((m:ℤ)^2+m)) ∧
    (complete (originalValue (2*m)) 12).map Int.floor =
      some (2*(8*(m:ℤ)^3-8*(m:ℤ)^2+6*m-3))) ∧
  (∀ m:ℕ, 5 ≤ m → (complete (originalValue (2*m)) 16).map Int.floor =
    some (if m%2=1 then 1 else ((m/2:ℕ):ℤ)-2))

theorem main : Statement := by sorry
end OMA.S_oeis_a215594
