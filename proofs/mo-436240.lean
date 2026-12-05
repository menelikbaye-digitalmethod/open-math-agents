import OMAStatements.S_mo_436240
import Mathlib

/-
Proof of `OMA.S_mo_436240.main` (MathOverflow 436240): the maps `a ↦ lam a k` are measurable.

Idea (the min-max argument indicated in a comment by Christian Remling on the page): the
eigenvalue maps are 1-Lipschitz for the operator norm, `|lam a k - lam b k| ≤ ‖a - b‖`, so they
are continuous on the set of positive compact operators, and a continuous map is measurable for
the Borel sigma-fields.

Step 1 (`upper`). Let `b` have the eigenvalue sequence `m` with orthonormal eigenvectors `ψ`,
and let `x` be orthogonal to `ψ 0, …, ψ (k-1)`. Put `c j = ⟪ψ j, x⟫`. By Bessel's inequality
`∑ c j ^ 2 ≤ ‖x‖ ^ 2`, so `y = ∑ c j • ψ j` converges (orthogonal family, complete space). The
vector `x - y` is orthogonal to every `ψ j`, hence `b (x - y) = 0` and `b x = b y =
∑ (m j * c j) • ψ j`. Taking the inner product with `x` gives `⟪b x, x⟫ = ∑ m j * c j ^ 2`.
Here `c j = 0` for `j < k` and `m j ≤ m k` for `j ≥ k`, so `⟪b x, x⟫ ≤ m k * ∑ c j ^ 2 ≤
m k * ‖x‖ ^ 2`.

Step 2 (`lower`). Let `a` have eigenvalues `l i ≥ t` on finitely many orthonormal eigenvectors
`φ i`. For `x = ∑ g i • φ i` one has `‖x‖ ^ 2 = ∑ g i ^ 2` and `⟪a x, x⟫ = ∑ l i * g i ^ 2 ≥
t * ‖x‖ ^ 2`.

Step 3 (`key`). Let `a`, `b` have eigenvalue sequences `l`, `m` with eigenvectors `φ`, `ψ`. The
`k + 1` vectors `(⟪ψ j, φ i⟫)_{j < k}` of `ℝ ^ k` (for `i ≤ k`) are linearly dependent, which
gives a nonzero `x = ∑_{i ≤ k} g i • φ i` orthogonal to `ψ 0, …, ψ (k-1)`. By Steps 1 and 2,
`l k * ‖x‖ ^ 2 ≤ ⟪a x, x⟫ = ⟪b x, x⟫ + ⟪(a - b) x, x⟫ ≤ (m k + ‖a - b‖) * ‖x‖ ^ 2`, and
`‖x‖ > 0`, so `l k ≤ m k + ‖a - b‖`.

Step 4 (`OMA.solution`). Applying Step 3 to `(a, b)` and to `(b, a)` gives
`|lam a k - lam b k| ≤ ‖a - b‖` on the set of positive compact operators, so `a ↦ lam a k` is
Lipschitz, hence continuous, hence measurable from the Borel sigma-field of that set to the
Borel sigma-field of `ℝ`. Compactness, positivity and separability are not used beyond the
existence of the eigenvalue sequences.
-/

namespace MO436240

open scoped InnerProductSpace
open OMA.S_mo_436240

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Upper bound for the quadratic form of `b` on the vectors orthogonal to `ψ 0, …, ψ (k-1)`. -/
theorem upper [CompleteSpace H] (b : H →L[ℝ] H) (m : ℕ → ℝ) (ψ : ℕ → H)
    (hm : Antitone m) (hm0 : ∀ j, 0 ≤ m j) (hψ : Orthonormal ℝ ψ)
    (hb : ∀ j, b (ψ j) = m j • ψ j) (hz : ∀ x : H, (∀ j, ⟪ψ j, x⟫_ℝ = 0) → b x = 0)
    (k : ℕ) (x : H) (hx : ∀ j, j < k → ⟪ψ j, x⟫_ℝ = 0) :
    ⟪b x, x⟫_ℝ ≤ m k * ‖x‖ ^ 2 := by
  set c : ℕ → ℝ := fun j => ⟪ψ j, x⟫_ℝ with hc
  have hsq : Summable (fun j => c j ^ 2) := by
    have := hψ.inner_products_summable x
    simpa [hc, Real.norm_eq_abs, sq_abs] using this
  have hbess : ∑' j, c j ^ 2 ≤ ‖x‖ ^ 2 := by
    have := hψ.tsum_inner_products_le x
    simpa [hc, Real.norm_eq_abs, sq_abs] using this
  have hsum : Summable (fun j => c j • ψ j) := by
    have h := (hψ.orthogonalFamily.summable_iff_norm_sq_summable (fun j => c j)).2
      (by simpa [Real.norm_eq_abs, sq_abs] using hsq)
    simpa [LinearIsometry.toSpanSingleton_apply] using h
  set y : H := ∑' j, c j • ψ j with hy
  have hys : HasSum (fun j => c j • ψ j) y := hsum.hasSum
  have hyi : ∀ i, ⟪ψ i, y⟫_ℝ = c i := by
    intro i
    have h1 : HasSum (fun j => ⟪ψ i, c j • ψ j⟫_ℝ) ⟪ψ i, y⟫_ℝ := by
      simpa [inner_smul_right] using (innerSL ℝ (ψ i)).hasSum hys
    have h2 : (fun j => ⟪ψ i, c j • ψ j⟫_ℝ) = fun j => if j = i then c i else 0 := by
      funext j
      rw [inner_smul_right, orthonormal_iff_ite.mp hψ]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h2] at h1
    exact h1.unique (hasSum_ite_eq i (c i))
  have hbz : b (x - y) = 0 := by
    apply hz
    intro j
    rw [inner_sub_right, hyi]
    simp [hc]
  have hbx : b x = b y := by
    have h := hbz
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hby : HasSum (fun j => (m j * c j) • ψ j) (b y) := by
    have h := b.hasSum hys
    have h3 : (fun j => b (c j • ψ j)) = fun j => (m j * c j) • ψ j := by
      funext j
      rw [map_smul, hb, smul_smul, mul_comm]
    rw [h3] at h
    exact h
  have hq : HasSum (fun j => m j * c j ^ 2) ⟪b x, x⟫_ℝ := by
    rw [hbx]
    have h := (innerSL ℝ x).hasSum hby
    have h3 : (fun j => (innerSL ℝ x) ((m j * c j) • ψ j)) = fun j => m j * c j ^ 2 := by
      funext j
      rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]
      simp only [hc]
      ring
    rw [h3, innerSL_apply_apply, real_inner_comm] at h
    exact h
  have hle : ∀ j, m j * c j ^ 2 ≤ m k * c j ^ 2 := by
    intro j
    rcases lt_or_ge j k with h | h
    · have h0 : c j = 0 := hx j h
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (hm h) (sq_nonneg _)
  calc ⟪b x, x⟫_ℝ = ∑' j, m j * c j ^ 2 := hq.tsum_eq.symm
    _ ≤ ∑' j, m k * c j ^ 2 := hq.summable.tsum_le_tsum hle (hsq.mul_left _)
    _ = m k * ∑' j, c j ^ 2 := tsum_mul_left
    _ ≤ m k * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hbess (hm0 k)

/-- Lower bound for the quadratic form of `a` on a finite combination of eigenvectors. -/
theorem lower {ι : Type} [Fintype ι] (a : H →L[ℝ] H) (l : ι → ℝ) (φ : ι → H) (t : ℝ)
    (hl : ∀ i, t ≤ l i) (hφ : Orthonormal ℝ φ) (ha : ∀ i, a (φ i) = l i • φ i) (g : ι → ℝ) :
    ‖∑ i, g i • φ i‖ ^ 2 = ∑ i, g i ^ 2 ∧
      t * ‖∑ i, g i • φ i‖ ^ 2 ≤ ⟪a (∑ i, g i • φ i), ∑ i, g i • φ i⟫_ℝ := by
  have hn : ‖∑ i, g i • φ i‖ ^ 2 = ∑ i, g i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hφ.inner_sum g g Finset.univ]
    simp [sq]
  refine ⟨hn, ?_⟩
  have hax : a (∑ i, g i • φ i) = ∑ i, (l i * g i) • φ i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ha, smul_smul, mul_comm]
  rw [hax, hφ.inner_sum (fun i => l i * g i) g Finset.univ, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_right (hl i) (sq_nonneg (g i))
  simp only [conj_trivial]
  nlinarith [h]

/-- The min-max comparison of the `k`-th eigenvalues of two operators. -/
theorem key [CompleteSpace H] (a b : H →L[ℝ] H) (l m : ℕ → ℝ) (ha : IsEigenSeq a l)
    (hb : IsEigenSeq b m) (k : ℕ) : l k ≤ m k + ‖a - b‖ := by
  obtain ⟨hl, -, φ, hφ, haφ, -⟩ := ha
  obtain ⟨hm, hm0, ψ, hψ, hbψ, hbz⟩ := hb
  have hdep : ¬ LinearIndependent ℝ
      (fun i : Fin (k + 1) => (fun j : Fin k => ⟪ψ j, φ i⟫_ℝ)) := by
    intro h
    have h' := h.fintype_card_le_finrank
    simp at h'
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hφ' : Orthonormal ℝ (fun i : Fin (k + 1) => φ i) := hφ.comp _ Fin.val_injective
  obtain ⟨hn, hlow⟩ := lower a (fun i : Fin (k + 1) => l i) (fun i : Fin (k + 1) => φ i) (l k)
    (fun i => hl (Nat.lt_succ_iff.1 i.2)) hφ' (fun i => haφ i) g
  set x : H := ∑ i, g i • φ i with hx
  have hxψ : ∀ j, j < k → ⟪ψ j, x⟫_ℝ = 0 := by
    intro j hj
    have h := congrFun hg ⟨j, hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [hx, inner_sum]
    simpa [inner_smul_right] using h
  have hup := upper b m ψ hm hm0 hψ hbψ hbz k x hxψ
  have hpos : 0 < ‖x‖ ^ 2 := by
    rw [hn]
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun i _ => sq_nonneg (g i))
      (Finset.mem_univ i0))
  have hdiff : ⟪a x, x⟫_ℝ - ⟪b x, x⟫_ℝ ≤ ‖a - b‖ * ‖x‖ ^ 2 := by
    have he : ⟪a x, x⟫_ℝ - ⟪b x, x⟫_ℝ = ⟪(a - b) x, x⟫_ℝ := by
      simp [inner_sub_left]
    rw [he]
    calc ⟪(a - b) x, x⟫_ℝ ≤ ‖(a - b) x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖a - b‖ * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((a - b).le_opNorm x) (norm_nonneg _)
      _ = ‖a - b‖ * ‖x‖ ^ 2 := by ring
  have hfin : l k * ‖x‖ ^ 2 ≤ (m k + ‖a - b‖) * ‖x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right hfin hpos

end MO436240

open OMA.S_mo_436240

/-- The eigenvalue maps are 1-Lipschitz for the operator norm, hence Borel measurable. -/
theorem OMA.solution : type_of% @OMA.S_mo_436240.main := by
  intro H _ _ _ _ lam hlam k
  have hlip : LipschitzWith 1 (fun a : posCompact H => lam a.1 k) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
    have h1 := MO436240.key a.1 b.1 _ _ (hlam a.1 a.2) (hlam b.1 b.2) k
    have h2 := MO436240.key b.1 a.1 _ _ (hlam b.1 b.2) (hlam a.1 a.2) k
    rw [norm_sub_rev] at h2
    rw [abs_le]
    constructor <;> linarith
  exact hlip.continuous.borel_measurable
