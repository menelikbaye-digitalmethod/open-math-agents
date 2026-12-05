import Mathlib
/-! # Decomposing a tensor product for S₂ wr S₄
https://mathoverflow.net/questions/322153

Ordinary character formulation: p is the coordinate permutation and b its four sign bits. The two given induced characters sum over fixed singleton blocks; the complementary standard S₃ character counts fixed points there minus one.
-/
namespace OMA.S_mo_322153
abbrev I := Fin 4
abbrev P := Equiv.Perm I
def fixN (p : P) : ℤ := ((Finset.univ.filter fun i => p i = i).card : ℕ)
def bitSign (b : Bool) : ℤ := if b then -1 else 1
def first (p : P) (b : I → Bool) : ℤ := ∑ i : I, if p i = i then bitSign (b i) else 0
def second (p : P) (b : I → Bool) : ℤ := ∑ i : I, if p i = i then bitSign (b i) * (fixN p - 2) else 0
def pairs := Finset.univ.powersetCard 2 (α := I)
def stable (p : P) (s : Finset I) : Bool := decide (∀ i ∈ s, p i ∈ s)
def pointwise (p : P) (s : Finset I) : Bool := decide (∀ i ∈ s, p i = i)
/-- Bipartition with two boxes of each colour. True selects (1,1) rather than (2) on the negative and positive blocks respectively. -/
def twoTwo (p : P) (b : I → Bool) (u v : Bool) : ℤ := ∑ s ∈ pairs, if stable p s then
 (∏ i ∈ s, bitSign (b i)) * bitSign (u && !pointwise p s) * bitSign (v && !pointwise p (Finset.univ \ s)) else 0
/-- Inflated Specht characters (3,1), (2,2), (2,1,1). The middle one is the two-subset permutation character less the point character. -/
def chi31 (p : P) := fixN p - 1
def chi22 (p : P) : ℤ := ((pairs.filter (fun s => stable p s = true)).card : ℤ) - fixN p
def chi211 (p : P) : ℤ := (Equiv.Perm.sign p : ℤˣ) * chi31 p
theorem main : ∀ (p : P) (b : I → Bool), first p b * second p b = chi31 p + chi22 p + chi211 p + twoTwo p b false false + twoTwo p b true false + twoTwo p b false true + twoTwo p b true true := by sorry
end OMA.S_mo_322153
