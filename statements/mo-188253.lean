import Mathlib

/-!
# Counting distinct rational factors in polynomial time
Source: https://mathoverflow.net/questions/188253
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_188253

open Polynomial
/-- Each coefficient is encoded by a sign bit, little-endian magnitude bits and separator 2.
The blank tape symbol is 3. -/
def word (f : Polynomial ℤ) : List (Fin 4) :=
  (List.range (f.natDegree+1)).flatMap fun i =>
    let a := f.coeff i
    [(if a < 0 then 1 else 0)] ++ ((Nat.digits 2 a.natAbs).map fun (d : ℕ) => ⟨d % 4, Nat.mod_lt _ (by decide)⟩) ++ [2]
structure Config (q : ℕ) where
  state : Fin q
  head : ℤ
  tape : ℤ → Fin 4
def step {q : ℕ} (T : Fin q → Fin 4 → Option (Fin q × Fin 4 × Bool))
    (c : Config q) : Config q :=
  match T c.state (c.tape c.head) with
  | none => c
  | some (s,a,right) => ⟨s, c.head + (if right then 1 else -1), Function.update c.tape c.head a⟩
def start {q : ℕ} (s : Fin q) (w : List (Fin 4)) : Config q :=
  ⟨s,0,fun j => if j < 0 then 3 else w[j.toNat]?.getD 3⟩
noncomputable def factorCount (f : Polynomial ℤ) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset.card
def PolyTimeCount : Prop := ∃ (q : ℕ) (s : Fin q)
    (T : Fin q → Fin 4 → Option (Fin q × Fin 4 × Bool)) (C k : ℕ),
    ∀ f : Polynomial ℤ, f.Monic → f.coeff 0 = 1 →
    ∃ t : ℕ, t ≤ C * ((word f).length+1)^k ∧
      let c := (step T)^[t] (start s (word f))
      T c.state (c.tape c.head) = none ∧ c.head = factorCount f
/-- The mask columns of a certified modular recombination partition. -/
def indicator {r s : ℕ} (block : Fin r → Fin s) (j : Fin s) (i : Fin r) : ℚ :=
  if block i = j then 1 else 0
def RankFormula : Prop := ∀ (r s : ℕ) (block : Fin r → Fin s), Function.Surjective block →
    Module.finrank ℚ (Submodule.span ℚ (Set.range (indicator block))) = s
/-- Only the integer count is required as output. The original does not specify a
machine-level predicate banning intermediate encodings of the factors. -/
theorem main : PolyTimeCount ∧ RankFormula := by
  sorry

end OMA.S_mo_188253
