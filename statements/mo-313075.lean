import Mathlib

/-!
# Tiling the trace-zero chamber by Horn polytopes

Source: https://mathoverflow.net/questions/313075/tiling-with-horns-polytopes
Credit: @romechenko

The Horn polytope is defined directly by spectra of sums of Hermitian
matrices. Tessellation means a locally finite cover by tiles with
nonempty, pairwise disjoint interiors in the trace-zero hyperplane.
-/

namespace OMA.S_mo_313075

open Set

abbrev TraceZero (n : ℕ) := {x : Fin n → ℝ // ∑ i, x i = 0}

def chamber (n : ℕ) : Set (TraceZero n) := {x | Monotone x.val}

noncomputable def increasingSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i => hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

def hornPolytope {n : ℕ} (a b : TraceZero n) : Set (TraceZero n) :=
  {c | ∃ (A B : Matrix (Fin n) (Fin n) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (hSum : (A + B).IsHermitian),
    increasingSpectrum hA = a.val ∧
      increasingSpectrum hB = b.val ∧ increasingSpectrum hSum = c.val}

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ tiles : Set (Set (TraceZero n)),
        (⋃ tile : tiles, tile.val) = chamber n ∧
        LocallyFinite (fun tile : tiles => tile.val) ∧
        (∀ tile ∈ tiles, (interior tile).Nonempty ∧
          ∃ a ∈ chamber n, ∃ b ∈ chamber n, tile = hornPolytope a b) ∧
        tiles.Pairwise (fun u v => Disjoint (interior u) (interior v)) := by
  sorry

end OMA.S_mo_313075
