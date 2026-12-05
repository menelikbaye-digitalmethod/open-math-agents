import Mathlib

/-!
# Reducing the labelled state space of a finite Markov chain

Source: https://mathoverflow.net/questions/481133
Credit: @pq321

For the stated L¹ distance we embed the smaller alphabet into the original
one. One transition matrix on a retained alphabet attains the optimal error
at every path length. Minimizing over the finitely many alphabets of the
desired cardinality then gives the unrestricted optimum.
-/

namespace OMA.S_mo_481133

abbrev V (d : ℕ) := Fin d
abbrev Row (d : ℕ) := V d → ℝ
abbrev Kernel (d : ℕ) := V d → Row d

def Prob {d : ℕ} (u : Row d) : Prop := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1
def Stoch {d : ℕ} (K : Kernel d) : Prop := ∀ i, Prob (K i)
def On {d : ℕ} (s : Finset (V d)) (u : Row d) : Prop := ∀ i ∉ s, u i = 0

/-- Paths with n transitions and n+1 observed states. -/
def Path (d : ℕ) : ℕ → Type
  | 0 => V d
  | n+1 => V d × Path d n

instance pathFinite (d : ℕ) : (n : ℕ) → Fintype (Path d n)
  | 0 => inferInstanceAs (Fintype (V d))
  | n+1 => @instFintypeProd _ _ _ (pathFinite d n)

def mass {d : ℕ} (K : Kernel d) (u : Row d) : (n : ℕ) → Path d n → ℝ
  | 0, x => u x
  | n+1, (x,p) => u x * mass K (K x) n p

def retained {d : ℕ} (s : Finset (V d)) (x : V d) : Bool := decide (x ∈ s)

def inside {d : ℕ} (s : Finset (V d)) : (n : ℕ) → Path d n → Bool
  | 0, x => retained s x
  | n+1, (x,p) => retained s x && inside s n p

def survival {d : ℕ} (K : Kernel d) (u : Row d) (s : Finset (V d)) (n : ℕ) : ℝ :=
  ∑ p : Path d n, if inside s n p then mass K u n p else 0

def error {d : ℕ} (K L : Kernel d) (u v : Row d) (n : ℕ) : ℝ :=
  ∑ p : Path d n, |mass K u n p - mass L v n p|

theorem main : ∀ (d : ℕ) (K : Kernel d) (u : Row d), Stoch K → Prob u →
    ∀ s : Finset (V d), s.Nonempty →
    (∃ (L : Kernel d) (v : Row d), Stoch L ∧ Prob v ∧ On s v ∧
      (∀ i, On s (L i)) ∧ ∀ n, error K L u v n = 2 * (1 - survival K u s n)) ∧
    (∀ (L : Kernel d) (v : Row d), Stoch L → Prob v → On s v →
      (∀ i, On s (L i)) → ∀ n, 2 * (1 - survival K u s n) ≤ error K L u v n) := by
  sorry

end OMA.S_mo_481133
