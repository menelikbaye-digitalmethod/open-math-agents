import OMAStatements.S_arxiv_1802_04247
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1802_04247.main) := by
  intro H
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -1/2 := ⟨_, rfl⟩
  let F : Fin 3 → MvPolynomial (Fin 3) ℂ :=
    ![C c * ((1 + X 0 * X 1) ^ 3 * X 2 + X 1 ^ 2 * (1 + X 0 * X 1) * (4 + 3 * X 0 * X 1)),
      X 1 + 3 * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 + 3 * X 0 * X 1 ^ 2 * (4 + 3 * X 0 * X 1),
      2 * X 0 - 3 * X 0 ^ 2 * X 1 - X 0 ^ 3 * X 2]
  have hn : ∀ (j : Fin 3) (n : ℕ) [n.AtLeastTwo],
      pderiv j (OfNat.ofNat n : MvPolynomial (Fin 3) ℂ) = 0 := by
    intro j n _
    have h := (pderiv (R := ℂ) j).map_natCast (OfNat.ofNat n)
    rwa [Nat.cast_ofNat] at h
  have h2 : (C c : MvPolynomial (Fin 3) ℂ) * (-2) = 1 := by
    have h3 : (-2 : MvPolynomial (Fin 3) ℂ) = C (-2) := by rw [map_neg, map_ofNat]
    rw [h3, ← C_mul, hc]
    norm_num
  have hdet : (Matrix.of (fun i j : Fin 3 => pderiv j (F i))).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [F, hn, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply]
    refine Eq.trans ?_ h2
    ring
  obtain ⟨G, hG, _⟩ := H 3 (by norm_num) F hdet
  have key : ∀ (p : Fin 3 → ℂ) (i : Fin 3), p i = aeval (fun j => aeval p (F j)) (G i) := by
    intro p i
    rw [← aeval_bind₁, hG i, aeval_X]
  have e : (fun j => aeval (![0, 0, -1/4] : Fin 3 → ℂ) (F j))
      = (fun j => aeval (![1, -3/2, 13/2] : Fin 3 → ℂ) (F j)) := by
    funext j
    fin_cases j <;> simp [F] <;> norm_num
  have h0 := key ![0, 0, -1/4] 0
  rw [e, ← key ![1, -3/2, 13/2] 0] at h0
  simp at h0
