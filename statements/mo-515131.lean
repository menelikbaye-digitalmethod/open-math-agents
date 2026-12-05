import Mathlib
/-! # Covering the reals via Fσ-sets in second-order arithmetic
https://mathoverflow.net/questions/515131

Negative closed codes mark rational basic intervals in the open complement.
The refinement below is a uniform bounded, finite-query operation on those bits.
-/
namespace OMA.S_mo_515131
abbrev CC := ℚ → ℚ → Bool
abbrev FC := ℕ → CC
def Holds (C : CC) (x : ℝ) : Prop := ∀ a b, C a b = true → ¬ ((a : ℝ) < x ∧ x < (b : ℝ))
def Mem (C : FC) (x : ℝ) : Prop := ∃ k, Holds (C k) x
abbrev Box := ℚ × ℚ × ℚ × ℚ
def good (C : CC) (w : Box) : Bool := C w.1 w.2.2.2 && decide (w.1 < w.2.1 ∧ w.2.2.1 < w.2.2.2)
def owner (n m : ℕ) : Fin (n+1) := ⟨m % (n+1), Nat.mod_lt _ (by omega)⟩
def piece {n : ℕ} (X : Fin (n+1) → FC) (m : ℕ) := X (owner n m) (m / (n+1))
/-- Use one nested rational interval certificate for each earlier piece. -/
def cut {n : ℕ} (X : Fin (n+1) → FC) (i : Fin (n+1)) (m : ℕ) (ws : List Box) : CC := fun a b =>
  if owner n m = i ∧ ws.length = m ∧ (List.range m).all (fun j => good (piece X j) ws[j]!) then
    piece X m a b || ws.any (fun w => decide (b ≤ w.2.1 ∨ w.2.2.1 ≤ a))
  else true
def refineCode {n : ℕ} (X : Fin (n+1) → FC) (i : Fin (n+1)) (s : ℕ) : CC :=
  let t := (Encodable.decode (α := ℕ × List Box) s).getD (0, [])
  cut X i t.1 t.2
theorem main : ∀ (n : ℕ) (X : Fin (n+1) → FC), (∀ x : ℝ, ∃ i, Mem (X i) x) →
    (∀ i x, Mem (refineCode X i) x → Mem (X i) x) ∧
    (∀ x : ℝ, ∃! i, Mem (refineCode X i) x) := by sorry
end OMA.S_mo_515131
