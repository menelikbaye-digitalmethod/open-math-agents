import Mathlib

/-! Source: https://mathoverflow.net/questions/444875 -/

namespace OMA.S_mo_444875

def bit (b : Bool) : ℝ := if b then 1 else -1

noncomputable def sign0 (v : ℝ) : ℝ := if 0 < v then 1 else if v < 0 then -1 else 0

noncomputable def loss {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (y x : Fin n → Bool) : ℝ :=
  ∑ i, (sign0 (W.mulVec (bit ∘ x) i) - bit (y i))^2

def feasible {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (y x S T : Fin n → Bool) : Prop :=
  ∀ i, (S i = true → 0 < bit (y i) * W.mulVec (bit ∘ x) i) ∧
       (T i = true → 0 ≤ bit (y i) * W.mulVec (bit ∘ x) i)

def score {n : ℕ} (S T : Fin n → Bool) : ℝ :=
  ∑ i, ((if S i then 1 else 0) + (if T i then 3 else 0))

theorem main : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (y x : Fin n → Bool),
    (∀ z, loss W y x ≤ loss W y z) ↔
      ∃ S T, feasible W y x S T ∧ ∀ z U V, feasible W y z U V → score U V ≤ score S T := by sorry

end OMA.S_mo_444875
