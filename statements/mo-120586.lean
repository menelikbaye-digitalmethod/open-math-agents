import Mathlib

/-! # Large numbers in small systems
Source: https://mathoverflow.net/questions/120586 -/
namespace OMA.S_mo_120586

def approx (k : ℕ) : ℚ :=
  4 * ∑ j ∈ Finset.range k, (1 / (4 * (j : ℚ) + 1) - 1 / (4 * (j : ℚ) + 3))

def upper (k : ℕ) : ℚ := approx k + 4 / (4 * (k : ℚ) + 1)
noncomputable def digit (n : ℕ) : ℕ := (⌊(10 : ℝ)^n * Real.pi⌋ % 10).toNat
def block (start len fuel : ℕ) : Option (List ℕ × ℕ) :=
  let a := Rat.floor ((10 : ℚ)^(start + len) * approx fuel)
  let b := Rat.floor ((10 : ℚ)^(start + len) * upper fuel)
  if a = b then
    let ds := (List.range len).map fun i => ((a / (10 : ℤ)^(len - 1 - i)) % 10).toNat
    some (ds, ds.sum)
  else none
 theorem main :
    (∀ start len fuel ds s, block start len fuel = some (ds, s) →
      ds = (List.range len).map (fun i => digit (start + 1 + i)) ∧ s = ds.sum) ∧
    (∀ start len, ∃ fuel ds s, block start len fuel = some (ds, s)) := by sorry
end OMA.S_mo_120586
