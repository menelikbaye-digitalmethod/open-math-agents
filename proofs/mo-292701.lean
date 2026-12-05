import OMAStatements.S_mo_292701
import Mathlib

open OMA.S_mo_292701

namespace Proof_mo_292701

theorem main : ∃ (k : ℕ) (_ : 2 ≤ k) (f : MvPolynomial (Fin k) ℚ) (color : ℚ → Fin (k+1)),
    Function.Surjective color ∧ ∀ a : Fin k → ℚ, Function.Injective (color ∘ a) →
    ∀ i, color (MvPolynomial.eval a f) ≠ color (a i) := by
  let v := padicValRat 2
  let H := fun x : ℚ => x^2 + 2
  have two : v 2 = 1 := padicValRat.self (p := 2) (by decide)
  have Hpos (x : ℚ) : 0 < H x := by dsimp [H]; positivity
  have formula (x : ℚ) (hx : x ≠ 0) : v (H x) = min (2 * v x) 1 := by
    have hs : v (x^2) = 2 * v x := by simp [v]
    have h := padicValRat.add_eq_min (p := 2) (Hpos x).ne'
      (pow_ne_zero 2 hx) (by norm_num : (2 : ℚ) ≠ 0)
      (show v (x^2) ≠ v 2 by omega)
    change v (H x) = min (v (x^2)) (v 2) at h
    rwa [hs, two] at h
  have bound (x : ℚ) : v (H x) ≤ 1 := by
    by_cases hx : x = 0
    · simpa [hx, H, two]
    · rw [formula x hx]; exact min_le_right _ _
  let F := fun x y : ℚ => H x * H y / 2^3
  have law (x y : ℚ) : v (H (F x y)) = 2 * (v (H x) + v (H y) - 3) := by
    have hpos : 0 < F x y := div_pos (mul_pos (Hpos x) (Hpos y)) (by norm_num)
    have hd : v ((2 : ℚ)^3) = 3 := by
      change padicValRat 2 ((2 : ℚ)^3) = 3
      rw [padicValRat.pow]; change (3 : ℤ) * v 2 = 3; rw [two]; decide
    have hval : v (F x y) = v (H x) + v (H y) - 3 := by
      dsimp only [v,F]
      change padicValRat 2 ((2 : ℚ)^3) = 3 at hd
      rw [padicValRat.div (mul_pos (Hpos x) (Hpos y)).ne' (by norm_num),
          padicValRat.mul (Hpos x).ne' (Hpos y).ne', hd]
    rw [formula _ hpos.ne', hval, min_eq_left (by have := bound x; have := bound y; omega)]
  let color := fun x : ℚ => (⟨((v (H x)) % 3).toNat, by omega⟩ : Fin 3)
  let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.C (1/8) *
    (MvPolynomial.X 0 ^ 2 + 2) * (MvPolynomial.X 1 ^ 2 + 2)
  refine ⟨2, le_rfl, f, color, ?_, ?_⟩
  · have h0 : v (H 0) = 1 := by simpa [H] using two
    have h1 : v (H 1) = 0 := by rw [formula 1 one_ne_zero]; simp [v]
    have h2 := law 0 1
    intro i
    fin_cases i
    · exact ⟨1, Fin.ext (by dsimp [color]; omega)⟩
    · exact ⟨0, Fin.ext (by dsimp [color]; omega)⟩
    · exact ⟨F 0 1, Fin.ext (by dsimp [color]; omega)⟩
  · intro a ha i
    have hne : color (a 0) ≠ color (a 1) := fun eq => (by decide : (0 : Fin 2) ≠ 1) (ha eq)
    have hv : (color (a 0)).val ≠ (color (a 1)).val := fun eq => hne (Fin.ext eq)
    have he : MvPolynomial.eval a f = F (a 0) (a 1) := by
      simp [f, F, H]; ring
    rw [he]
    have hl := law (a 0) (a 1)
    intro eq
    have hv' := congrArg Fin.val eq
    fin_cases i <;> dsimp [color] at hv hv' <;> omega

end Proof_mo_292701

theorem OMA.solution : type_of% @OMA.S_mo_292701.main := Proof_mo_292701.main
