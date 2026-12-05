import Mathlib
namespace OMA.S_oeis_a098151
/-- Coefficients of the Ramanujan theta function phi(-x^d), d>0. -/
def weight (d n : ℕ) : ℚ :=
  if n=0 then 1 else
  let j:=Nat.sqrt (n/d)
  if d*j^2=n then 2*(-1)^j else 0

noncomputable def theta (d n:ℕ) : ℝ :=
  ∑' j:ℕ, (weight d j:ℝ)*(1/(n:ℝ))^j

/-- The published theta quotient for Chair's partition generating function at x=1/n. -/
noncomputable def value (n:ℕ) : ℝ := theta 3 n/theta 1 n

/-- Actual complete quotients. A vanishing fractional part terminates the simple CF. -/
noncomputable def complete (r:ℝ) : ℕ → Option ℝ
  | 0 => some r
  | i+1 => (complete r i).bind fun y => if Int.fract y=0 then none else some ((Int.fract y)⁻¹)

def EventualQP (f : ℕ → Option ℤ) : Prop :=
  ∃ (M : ℕ) (hM : 0 < M) (P : Fin M → Polynomial ℚ) (N : ℕ),
    ∀ m : ℕ, N ≤ m → ∃ z : ℤ, f m = some z ∧
      (z : ℚ) = (P ⟨m % M, Nat.mod_lt _ hM⟩).eval (m:ℚ)

def General : Prop := ∀ i:ℕ, ∀ b:Fin 2,
  EventualQP fun m=>(complete (value (2*m+b.val)) i).map Int.floor

def Statement : Prop := General ∧ ∀ (m : ℕ), 2 ≤ m →
  (complete (value (2*m)) 4).map Int.floor = some ((2*(m:ℤ)+1)*(m-1)) ∧
  (complete (value (2*m)) 6).map Int.floor = some ((2*(m:ℤ)+1)*(2*m^2+1))

theorem main : Statement := by sorry
end OMA.S_oeis_a098151
