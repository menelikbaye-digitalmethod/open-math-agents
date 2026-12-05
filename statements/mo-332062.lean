import Mathlib

/-!
# Upper comparison of the K-functional inverse and the trimmed quasinorm

MathOverflow question 332062.
https://mathoverflow.net/questions/332062

The point-mass answer rules out a uniform multiplicative upper bound on the inverse
K-functional by the trimmed quasinorm over all the probability sequences in the question.
Indices start at zero. The inverse is taken as the first nonnegative parameter at
which the K-functional reaches the requested level.
-/

namespace OMA.S_mo_332062

noncomputable def cutoff (p : lp (fun _ : ℕ => ℝ) 1) (ε : ℝ) : ℕ :=
  sInf {k | (∑' j : ℕ, p (k + j)) ≤ ε}

noncomputable def phi (p : lp (fun _ : ℕ => ℝ) 1) (ε : ℝ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (cutoff p ε), p i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)

noncomputable def kFunctional (p : lp (fun _ : ℕ => ℝ) 1) (t : ℝ) : ℝ :=
  sInf {v | ∃ (a : lp (fun _ : ℕ => ℝ) 1) (b : lp (fun _ : ℕ => ℝ) 2),
    (∀ i, a i + b i = p i) ∧ v = ‖a‖ + t * ‖b‖}

noncomputable def psi (p : lp (fun _ : ℕ => ℝ) 1) (ε : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ 1 - ε ≤ kFunctional p t}

theorem main :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : lp (fun _ : ℕ => ℝ) 1) (ε : ℝ),
      (∀ i, 0 ≤ p i) → Antitone p → ‖p‖ = 1 → 0 < ε → ε ≤ 1 →
      psi p ε ≤ C * phi p ε := by
  sorry

end OMA.S_mo_332062
