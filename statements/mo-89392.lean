import Mathlib
/-! # Place n telescopes on a sphere in R^d to see the whole sky
https://mathoverflow.net/questions/89392

Finite mesh search with a certified additive error for cosine visibility.
-/
namespace OMA.S_mo_89392
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Grid (d M : ℕ) := Fin d → Set.Icc (-(M : ℤ)) (M : ℤ)
noncomputable def raw {d M : ℕ} (g : Grid d M) : E d := WithLp.toLp 2 (fun i => ((g i : ℤ) : ℝ))
noncomputable def dir {d M : ℕ} [NeZero d] (g : Grid d M) : E d :=
  if raw g = 0 then EuclideanSpace.single 0 1 else ‖raw g‖⁻¹ • raw g
noncomputable def score {d n M : ℕ} [NeZero d] [NeZero n]
    [Fintype (Grid d M)] [Nonempty (Grid d M)]
    (p : Fin n → Grid d M) : ℝ :=
  (Finset.univ : Finset (Grid d M)).inf' Finset.univ_nonempty (fun g =>
    (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i => inner ℝ (dir (d:=d) (M:=M) g) (dir (d:=d) (M:=M) (p i))))
theorem main : ∀ (d n M : ℕ) [NeZero d] [NeZero n]
    [Fintype (Grid d M)] [Nonempty (Grid d M)],
    3 ≤ d → d ≤ 10 → d + 1 ≤ n → n < 2*d → Real.sqrt d < M →
    ∃ p : Fin n → Grid d M, (∀ q : Fin n → Grid d M, score q ≤ score p) ∧
      (∀ i, ‖dir (d:=d) (M:=M) (p i)‖ = 1) ∧
      ∀ (c : Fin n → E d) (t : ℝ), (∀ i, ‖c i‖ = 1) →
        (∀ x : E d, ‖x‖ = 1 → ∃ i, t ≤ inner ℝ x (c i)) →
        ∀ x : E d, ‖x‖ = 1 → ∃ i, t - 4 * Real.sqrt d / M ≤ inner ℝ x (dir (d:=d) (M:=M) (p i)) := by sorry
end OMA.S_mo_89392
