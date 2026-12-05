import Mathlib
namespace Kimberling289
/-- The original scan flushes a trailing singleton. The safe scan retains only outputs
whose full input or lookahead has already been supplied. -/
def scan (flush : Bool) : List Bool → List Bool
  | [] => []
  | [b] => if flush then [b] else []
  | false::false::xs => [false,false,true,false] ++ scan flush xs
  | false::true::xs => [false,false,true] ++ scan flush xs
  | true::false::xs => [false,true,true] ++ scan flush xs
  | true::true::xs => true::scan flush (true::xs)
def seed : List Bool := [false,false]
def raw (n : ℕ) := (scan true)^[n] seed
/-- The limit word is characterized by eventually constant finite prefixes. -/
def LimitsTo (w : ℕ → Bool) : Prop := ∀ L, ∃ K, ∀ k ≥ K, (List.ofFn (fun i : Fin L => w i)).IsPrefix (raw k)
/-- The n-th occurrence of a bit is at one-based position p. -/
def At (w : ℕ → Bool) (bit : Bool) (n p : ℕ) : Prop := ∃ t : ℕ,
    p=t+1 ∧ w t=bit ∧ n=(List.ofFn (fun i : Fin t => w i)).count bit+1
end Kimberling289

namespace Kimberling289
/-- Convergence of the one-based positions divided by their occurrence numbers. -/
def Converges (w : ℕ → Bool) (bit : Bool) (m : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ N : ℕ, ∀ n p : ℕ, N  ≤  n → 0 < n → At w bit n p → |(p:ℝ)/n-m| < ε

def ZeroClaim (w : ℕ → Bool) : Prop := ∃ m : ℝ,
  237/100  ≤  m ∧ m < 238/100 ∧ Converges w false m ∧
  ∀ n p : ℕ, 0 < n → At w false n p → 0 < m-(p:ℝ)/n ∧ m-(p:ℝ)/n < 2

def OneClaim (w : ℕ → Bool) : Prop := ∃ m : ℝ,
  175/100  ≤  m ∧ m < 176/100 ∧ Converges w true m ∧
  ∀ n p : ℕ, 0 < n → At w true n p → -2 < m-(p:ℝ)/n ∧ m-(p:ℝ)/n < 0
end Kimberling289

namespace OMA.S_oeis_a289008
open Kimberling289

/-- The two published position conjectures both fail in the unique limit of the authentic scan. -/
def Statement : Prop := (∃! w : ℕ → Bool, LimitsTo w) ∧
  ∀ w : ℕ → Bool, LimitsTo w →
    (∃ n p : ℕ, 0 < n ∧ At w false n p ∧ (2379224878/1000000000:ℝ) < (p:ℝ)/n) ∧
    (∀ N : ℕ, ∃ n p : ℕ, N  ≤  n ∧ 0 < n ∧ At w false n p ∧ (p:ℝ)/n  ≤  2379224878/1000000000) ∧
    At w true 2217 3868 ∧ At w true 5745122027 9910593589 ∧
    (∀ N : ℕ, ∃ n p : ℕ, N ≤ n ∧ 0 < n ∧ At w true n p ∧
      (2379224878/1379224878:ℝ) ≤ (p:ℝ)/n ∧ (p:ℝ)/n ≤ 47/27) ∧
    (∀ m : ℝ, 175/100 ≤ m → ¬Converges w true m) ∧
    (∀ m : ℝ, Converges w true m → ∃ n p : ℕ, 0 < n ∧ At w true n p ∧ (p:ℝ)/n < m) ∧
    ¬ZeroClaim w ∧ ¬OneClaim w

theorem main : Statement := by sorry
end OMA.S_oeis_a289008
