import FormalConjectures.Wikipedia.Oppermann
import Mathlib

/-! Count the starting positions of empty length-h windows across a whole block.
Each failed strict Oppermann half with 2h ≤ x < 4h contributes h disjoint
starting positions. An exceptional set smaller than h therefore forces both
halves to contain primes throughout the block. The analytic estimate H1
remains open. For the exceptional-set method around squares see D. Bazzanella,
"Primes between consecutive squares" (1999). -/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3
open Finset Filter

/-- Fewer than h starting positions have no prime in their next h integers. -/
def H1 : Prop := ∀ᶠ h : ℕ in atTop,
  ((Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a => ¬ ∃ p ∈ Ioc a (a+h), Nat.Prime p)).card < h

/-- Each failed square index accounts for at least h empty windows, including
when several square indices fail on opposite sides. -/
def H2 : Prop := ∀ h : ℕ,
  ((Ico (2*h) (4*h)).filter (fun x =>
      ¬ ((∃ p ∈ Ioo (x*(x-1)) (x^2), Nat.Prime p) ∧
         (∃ p ∈ Ioo (x^2) (x*(x+1)), Nat.Prime p)))).card * h ≤
    ((Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a => ¬ ∃ p ∈ Ioc a (a+h), Nat.Prime p)).card

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.ferreira_large_x := by
  intro small pack
  obtain ⟨N, hN⟩ := eventually_atTop.1 small
  refine eventually_atTop.2 ⟨2*N+4, fun x hx => ?_⟩
  let h := x/2
  have hn : N ≤ h := by dsimp [h]; omega
  by_contra hf
  let failures := (Ico (2*h) (4*h)).filter (fun y =>
    ¬ ((∃ p ∈ Ioo (y*(y-1)) (y^2), Nat.Prime p) ∧
       (∃ p ∈ Ioo (y^2) (y*(y+1)), Nat.Prime p)))
  have mem : x ∈ failures := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hf⟩ <;> dsimp [h] <;> omega
  have one : 1 ≤ failures.card := Finset.card_pos.mpr ⟨_,mem⟩
  have lower := Nat.mul_le_mul_right h one
  have upper := pack h
  change failures.card * h ≤ _ at upper
  have strict := hN h hn
  omega

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3
