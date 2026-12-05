import Mathlib

/-!
# Deterministic games with a sparse win/draw boundary

Source: https://mathoverflow.net/questions/194868

A deterministic protocol can read a bit of either input at an internal node.
Its leaves declare a winner or a draw. A Hamming neighbor flips one bit of
one input. In the third condition the two input distances are measured
separately, and the source's stated lower bound on each distance is used.
-/
namespace OMA.S_mo_194868

abbrev Input (n : ℕ) := Fin n → Bool

inductive Result where
  | alice | bob | draw
  deriving DecidableEq

inductive Game (n : ℕ) where
  | stop (o : Result)
  | read (i : Fin n ⊕ Fin n) (zero one : Game n)

def outcome {n : ℕ} : Game n → Input n → Input n → Result
  | .stop o, _, _ => o
  | .read i g h, x, y => if i.elim x y then outcome h x y else outcome g x y

def toggle {n : ℕ} (x : Input n) (i : Fin n) : Input n := Function.update x i (!(x i))

def win {n : ℕ} (g : Game n) (x y : Input n) : Bool := decide (outcome g x y ≠ .draw)

def neighborWin {n : ℕ} (g : Game n) (x y : Input n) : Fin n ⊕ Fin n → Bool
  | .inl i => win g (toggle x i) y
  | .inr i => win g x (toggle y i)

def crossing {n : ℕ} (g : Game n) (x y : Input n) : ℕ :=
  (Finset.univ.filter (fun i => neighborWin g x y i ≠ win g x y)).card

def distance {n : ℕ} (x y : Input n) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

def satisfies {n : ℕ} (g : Game n) (c r : ℝ) : Prop :=
  (∀ x y, (crossing g x y : ℝ) ≤ (n : ℝ) ^ (1 / (r * c))) ∧
  ∃ (x y u v : Input n), win g x y ≠ win g u v ∧
      (n : ℝ) ^ (1 / c) ≤ (distance x u : ℝ) ∧
      (n : ℝ) ^ (1 / c) ≤ (distance y v : ℝ)

theorem main : ∀ (c r : ℝ), 1 ≤ c → 2 < r → ∀ (n : ℕ), ¬ ∃ g : Game n, satisfies g c r := by
  sorry

end OMA.S_mo_194868
