import Mathlib

/-!
# Xie-Zhang Conjecture on Real-Rootedness of Normalized Inverse Kazhdan-Lusztig Polynomials

Source: https://arxiv.org/abs/2504.17567 (arXiv:2504.17567, Conjecture 1.4)

Claim (Xie and Zhang 2025): For every simple finite matroid `M`, the Hadamard
product `B(Q_M(t))` of its inverse Kazhdan-Lusztig polynomial `Q_M(t)` of
degree `n` with `(1 + t)^n` has only real roots.

(Note: Ferroni, Matherne, and Nepal, arXiv:2510.01086 Theorem 5.3, subsequently
refuted this conjecture using a rank-19 simple corank-2 matroid on 21 elements.)

## Encoding

* `IsSimple M`: `M.Loopless` and every pair of distinct elements of `M.E` is
  independent (`M.Indep {e, f}`).
* `mobius M F G`: the Möbius function on intervals `[F, G]` of the lattice of
  flats of a finite matroid `M`, defined recursively via
  `μ(F, F) = 1` and `μ(F, G) = - ∑_{F < H ≤ G} μ(H, G)`.
* `invKL M`: the inverse Kazhdan-Lusztig polynomial `Q_M ∈ ℤ[X]` defined
  recursively via `Q_M = 1` when `rk M = 0` and otherwise the unique polynomial
  with `2 * deg Q_M < rk M` making `Y_M` palindromic of rank `rk M`.
* `hadamardBinom p`: `∑_{i ≤ deg p} C(deg p, i) * coeff p i * X^i`.
* `main`: for every finite simple matroid `M` on `α : Type`,
  `((hadamardBinom (invKL M)).map (Int.castRingHom ℝ)).Splits`.
-/

namespace OMA.S_arxiv_2504_17567

open scoped Classical

/-- A matroid is simple if it is loopless and has no parallel elements. -/
def IsSimple {α : Type*} (M : Matroid α) : Prop :=
  M.Loopless ∧ ∀ e ∈ M.E, ∀ f ∈ M.E, e ≠ f → M.Indep {e, f}

/-- The rank of a finite matroid as a natural number. -/
noncomputable def rk {α : Type*} (M : Matroid α) : ℕ :=
  M.eRank.toNat

/-- The rank of a set in a finite matroid as a natural number. -/
noncomputable def flatRk {α : Type*} (M : Matroid α) (F : Set α) : ℕ :=
  (M.eRk F).toNat

/-- The finset of all flats of a finite matroid `M`. -/
noncomputable def flats {α : Type*} (M : Matroid α) : Finset (Set α) :=
  if h : M.Finite then
    (h.ground_finite.toFinset.powerset.image (fun S : Finset α => (S : Set α))).filter
      (fun F => M.IsFlat F)
  else ∅

/-- The Möbius function on the lattice of flats of a finite matroid `M`. -/
noncomputable def mobius {α : Type*} (M : Matroid α) (F G : Set α) : ℤ :=
  if _h : M.Finite ∧ M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ ((flats M).filter (fun H => F ⊂ H ∧ H ⊆ G)).attach, mobius M H.1 G
  else 0
termination_by (G \ F).ncard
decreasing_by
  have hmem := (Finset.mem_filter.mp H.2).2
  obtain ⟨hfin, _, hG, _⟩ := _h
  have hGfin : G.Finite := hfin.ground_finite.subset hG.subset_ground
  have hsub : G \ H.1 ⊂ G \ F := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨Set.sdiff_subset_sdiff_right hmem.1.subset, ?_⟩
    intro heq
    obtain ⟨x, hxH, hxF⟩ := Set.exists_of_ssubset hmem.1
    have hxGF : x ∈ G \ F := ⟨hmem.2 hxH, hxF⟩
    rw [← heq] at hxGF
    exact hxGF.2 hxH
  exact Set.ncard_lt_ncard hsub hGfin.sdiff

/-- Coefficient reversal of a polynomial at degree `d`. -/
noncomputable def revPoly (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - i)) * Polynomial.X ^ i

/-- Truncation of a polynomial to degrees strictly less than `d / 2`. -/
noncomputable def truncHalf (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ (Finset.range d).filter (fun i => 2 * i < d),
    Polynomial.C (p.coeff i) * Polynomial.X ^ i

/-- The inverse Kazhdan-Lusztig polynomial `Q_M` of a finite matroid `M`. -/
noncomputable def invKL {α : Type*} (M : Matroid α) : Polynomial ℤ :=
  if h : M.Finite then
    if rk M = 0 then 1
    else
      let R : Polynomial ℤ :=
        ∑ F ∈ ((flats M).filter (fun F => F ≠ M.E)).attach,
          Polynomial.C ((-1 : ℤ) ^ (rk M - flatRk M F.1) * mobius M F.1 M.E) *
            Polynomial.X ^ (rk M - flatRk M F.1) * invKL (M.restrict F.1)
      truncHalf (rk M) (revPoly (rk M) R - R)
  else 0
termination_by M.E.ncard
decreasing_by
  have hmem := Finset.mem_filter.mp F.2
  have hflat : M.IsFlat F.1 := by
    have hfl := hmem.1
    simp only [flats, h, ↓reduceDIte, Finset.mem_filter] at hfl
    exact hfl.2
  have hssub : (M.restrict F.1).E ⊂ M.E := by
    rw [Matroid.restrict_ground_eq, Set.ssubset_iff_subset_ne]
    exact ⟨hflat.subset_ground, hmem.2⟩
  exact Set.ncard_lt_ncard hssub h.ground_finite

/-- Hadamard product of a polynomial `p` of degree `n` with `(1 + X)^n`. -/
noncomputable def hadamardBinom (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C ((Nat.choose p.natDegree i : ℤ) * p.coeff i) * Polynomial.X ^ i

theorem main :
    ∀ {α : Type} (M : Matroid α), M.Finite → IsSimple M →
      ((hadamardBinom (invKL M)).map (Int.castRingHom ℝ)).Splits := by
  sorry

end OMA.S_arxiv_2504_17567
