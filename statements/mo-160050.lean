import Mathlib

/-!
# Reducing search space by probability

Source: https://mathoverflow.net/questions/160050

A baseline submission and five single-coordinate probes per studied question
suffice to recover each of the first 91 answers. Submitting those answers
with arbitrary choices elsewhere guarantees a score above 90 percent.
-/

namespace OMA.S_mo_160050

open Finset

abbrev Sheet := Fin 100 → Fin 6

abbrev Probe := Option (Fin 91 × Fin 5)

def question (i : Fin 91) : Fin 100 := i.castLE (by decide)

def score (key guess : Sheet) : ℕ :=
  ∑ i : Fin 100, if guess i = key i then 1 else 0

def probe : Probe → Sheet
  | none => fun _ => 0
  | some (i, c) => Function.update (fun _ => 0) (question i) c.succ

def decode (scores : Probe → ℕ) : Sheet := fun j =>
  if hj : j.val < 91 then
    let i : Fin 91 := ⟨j.val, hj⟩
    let options := univ.filter fun c : Fin 5 => scores none < scores (some (i, c))
    if h : options.Nonempty then (options.min' h).succ else 0
  else 0

theorem main : Fintype.card Probe + 1 = 457 ∧
    ∀ key : Sheet, 90 < score key (decode (fun p => score key (probe p))) := by
  sorry

end OMA.S_mo_160050
