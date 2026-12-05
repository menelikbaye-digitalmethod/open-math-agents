import Mathlib

/-! Christian Sievers's published automaton for pairs of equal-length binary
words at Levenshtein distance at most three. Each of four input letters is a
pair of bits. A bitmask represents the live NFA states, using bit i for his
state i+1. All 14 states accept, so every nonempty final mask accepts.
The arithmetic mean divides the ordered-pair count by 2^n. -/
namespace OMA.S_oeis_a332918
open PowerSeries

def moves : ℕ → List ℕ
  | 0 => [273,1090,4,8,4112,4160,8256,8192,4352,5120,9216,8192,4096,8192]
  | 1 => [530,2116,8,0,8256,8208,0,64,8704,10240,2048,0,8192,0]
  | 2 => [290,1156,8,0,8224,8320,128,0,9216,8448,0,1024,8192,0]
  | _ => [545,2178,4,8,4224,4128,8192,8320,6144,4608,8192,10240,4096,8192]

def follow : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r::rest, mask => (if mask%2=1 then r else 0) ||| follow rest (mask/2)

def count : ℕ → ℕ → ℕ
  | 0, s => if s=0 then 0 else 1
  | n+1, s => count n (follow (moves 0) s) + count n (follow (moves 1) s) +
      count n (follow (moves 2) s) + count n (follow (moves 3) s)

def mean (n : ℕ) : ℚ := (count n 1 : ℚ)/(2:ℚ)^n
noncomputable def a (n : ℕ) : ℤ := if n<3 then 0 else round (mean n)
noncomputable def series : ℤ⟦X⟧ := PowerSeries.mk a

def Statement : Prop :=
  (∀ n : ℕ, 17 ≤ n → a n=3*a (n-1)-3*a (n-2)+a (n-3)+a (n-4)
    -3*a (n-5)+3*a (n-6)-a (n-7)) ∧
  (1-X)^4*(1+X)*(1+X^2)*series = X^3*(8-8*X+5*X^2+4*X^3-5*X^4+
    13*X^5-3*X^6+2*X^7-X^8+3*X^10-4*X^11+3*X^12-X^13)

theorem main : Statement := by sorry
end OMA.S_oeis_a332918
