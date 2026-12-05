import OMAStatements.S_mo_415067
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_415067.main := by
  intro k _ _ L _ _ _ _ _ κ _ _ _ n h φ hinj
  rintro ⟨a, ha⟩
  have he : Function.Injective (fun i => φ i a) := by
    intro i j hij
    apply hinj
    apply AlgHom.ext
    intro x
    have hx : x ∈ Algebra.adjoin k[X] {a} := by rw [ha]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain rfl : x = a := hx; exact hij
    | algebraMap r => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
  have hb := Fintype.card_le_of_injective _ he
  simp only [Fintype.card_fin] at hb
  omega
