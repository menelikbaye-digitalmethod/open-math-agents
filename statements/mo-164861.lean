import Mathlib

/-!
# Unordered pairwise distances on a circle

Source: https://mathoverflow.net/questions/164861
Credit: @strickvl

Scale the circumference to one. The source counts n choose 2 distances, so
the spectrum retains multiplicities. Its sorted vector is a Euclidean model
of the quotient: the distance map is continuous from a compact space, and
two configurations are identified precisely when they have the same vector.
-/

namespace OMA.S_mo_164861

def arc (x y : ℝ) : ℝ := min |x-y| (1-|x-y|)

noncomputable def distances {n : ℕ} (x : Fin n → ℝ) : Multiset ℝ :=
  ((Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).val).map
    (fun ij => arc (x ij.1) (x ij.2))

def spectra (n : ℕ) : Set (Fin (n.choose 2) → ℝ) :=
  {d | Monotone d ∧ ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧
    distances x = (Finset.univ : Finset (Fin (n.choose 2))).val.map d}

def gapTriangle := {v : ℝ × ℝ | 0 ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.1 + 2*v.2 ≤ 1}

noncomputable def exceptional (i : Fin (Nat.choose 4 2)) : ℝ := ((i.val : ℝ)+1)/12

theorem main :
    (∀ n : ℕ, ∃ cells : Finset (Finset (Fin (n.choose 2) → ℚ)),
      spectra n = ⋃ s ∈ cells, convexHull ℝ
        ((fun v : Fin (n.choose 2) → ℚ => fun i => (v i : ℝ)) '' (s : Set _))) ∧
    Nonempty (spectra 3 ≃ₜ gapTriangle) ∧
    ∃ h : exceptional ∈ spectra 4,
      ¬ ∃ (U : TopologicalSpace.Opens (spectra 4))
          (W : TopologicalSpace.Opens {v : Fin 3 → ℝ | 0 ≤ v 0}),
        (⟨exceptional, h⟩ : spectra 4) ∈ U ∧ Nonempty (U ≃ₜ W) := by
  sorry

end OMA.S_mo_164861
