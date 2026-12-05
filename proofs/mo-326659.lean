import OMAStatements.S_mo_326659
import Mathlib

namespace OMA.S_mo_326659_sol

/-- Hall-violator certificates (bitmasks over divisor indices) for a = 13, ..., 109. -/
def cert : List ℕ := [936, 936, 936, 1004, 1004, 1004, 1004, 1004, 1004, 744, 744, 1828, 1828,
  760, 760, 504, 504, 504, 504, 504, 496, 640, 640, 496, 496, 784, 1944, 1944, 784, 784, 944, 2176,
  3888, 1552, 1552, 1552, 1840, 192, 192, 992, 1000, 1000, 968, 968, 320, 320, 1888, 1888, 1888,
  1888, 1888, 576, 384, 384, 384, 384, 1984, 2036, 948, 948, 640, 640, 640, 640, 1736, 712, 744,
  1704, 1152, 768, 768, 768, 768, 768, 768, 1952, 1440, 1440, 1280, 1280, 1280, 1280, 1280, 956,
  956, 956, 1020, 984, 984, 984, 984, 1536, 1536, 192, 192, 1536, 3584]

def S (a : ℕ) : Finset (Fin 12) :=
  Finset.univ.filter (fun j => (cert.getD (a - 13) 0).testBit j)

def Nb (a : ℕ) (T : Finset (Fin 12)) : Finset (Fin 12) :=
  Finset.univ.filter (fun i => ∃ d ∈ T, ((d : ℕ) + 1) ∣ a + (i : ℕ))

lemma check : ∀ a < 110, 13 ≤ a → (Nb a (S a)).card < (S a).card := by
  decide

lemma hall (a : ℕ) (σ : Fin 12 → Fin 12) (hb : Function.Bijective σ)
    (h : ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ)) (T : Finset (Fin 12)) :
    T.card ≤ (Nb a T).card := by
  obtain ⟨g, hg⟩ := hb.2.hasRightInverse
  apply Finset.card_le_card_of_injOn g
  · intro d hd
    simp only [Nb, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨d, hd, ?_⟩
    have := h (g d)
    rwa [hg d] at this
  · intro x _ y _ hxy
    have := congrArg σ hxy
    rwa [hg x, hg y] at this

end OMA.S_mo_326659_sol

open OMA.S_mo_326659_sol in
theorem OMA.solution : type_of% @OMA.S_mo_326659.main := by
  refine ⟨⟨by norm_num, ![9, 2, 7, 0, 5, 4, 3, 8, 1, 6, 11, 10], by decide, by decide⟩, ?_⟩
  rintro a ⟨ha, σ, hb, h⟩
  by_contra hlt
  push_neg at hlt
  have h1 := hall a σ hb h (S a)
  have h2 := check a hlt (by omega)
  omega
