import OMAStatements.S_mo_31767
import Mathlib

open OMA.S_mo_31767

/-! For each `n ≤ 8` and `k ≤ n` the image of the weight-`k` vectors under `x ↦ lexIdx n x + 1` is
computed to be exactly `{1, …, C(n, k)}` and the number of such vectors is `C(n, k)`; equal
cardinalities then give injectivity. -/

theorem OMA.M31767.bij_of {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (f : α → ℕ) (c : ℕ)
    (hI : (Finset.univ.filter p).image f = Finset.Icc 1 c)
    (hC : (Finset.univ.filter p).card = c) :
    Set.BijOn f {x | p x} (Set.Icc 1 c) := by
  have hinj : Set.InjOn f ↑(Finset.univ.filter p) := by
    rw [← Finset.card_image_iff, hI, Nat.card_Icc, hC]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have : f x ∈ (Finset.univ.filter p).image f :=
      Finset.mem_image_of_mem f (by simpa using hx)
    rw [hI] at this
    simpa using this
  · intro x hx y hy hxy
    exact hinj (by simpa using hx) (by simpa using hy) hxy
  · intro y hy
    have : y ∈ (Finset.univ.filter p).image f := by rw [hI]; simpa using hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
    exact ⟨x, by simpa using hx, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_31767.main := by
  intro n hn k hk
  interval_cases n <;> interval_cases k <;>
    exact OMA.M31767.bij_of _ _ _ (by decide +kernel) (by decide +kernel)
