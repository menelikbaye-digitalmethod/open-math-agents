import FormalConjectures.Wikipedia.Kaplansky

/-!
# Direct finiteness of group algebras in characteristic zero

Let `p = 1 - b * a`, an idempotent of trace zero in `ℂ[G]`. Left multiplication by `p` on `ℂ[G]`
with the ℓ² inner product has an adjoint, left multiplication by some `q`, and is bounded (`adj`).
On the right ideal of `p` the form `⟨x, p q x⟩ = ‖q x‖²` is at least `‖x‖²`, so a Richardson
iteration gives `w` with `w p = w` and `e = p - p q w` of arbitrarily small norm. Traciality yields
`‖q w‖² = -⟨1, e⟩ - ⟨e, q w⟩`, which tends to `0`; as `p = p q w + e`, also `p = 0`. No completion,
orthogonal projection or extension of operators is used.

Reused from the incumbent proof: passing to the trace-zero idempotent `1 - b * a`, the Hilbert space
`lp (fun _ : G ↦ ℂ) 2` with left multiplication, the proof of traciality of the coefficient at `1`
from `coeff_mul_apply_left/right`, and, for a general field, lifting `a`, `b` along a finitely
generated `ℚ`-algebra (via `range_map` and the finite set of coefficients) and specializing to `ℂ`.
Here the specialization uses Mathlib's Nullstellensatz for a prime ideal of `MvPolynomial` instead of
adjoining the inverse of a coefficient and taking a maximal ideal.
-/

open MonoidAlgebra

noncomputable def v {G : Type*} : ℂ[G] →ₗ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun x := ⟨⇑x.coeff, (memℓp_zero x.coeff.hasFiniteSupport).of_exponent_ge zero_le⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem c {G : Type*} (x : ℂ[G]) (g : G) : v x g = x.coeff g := rfl

variable {G : Type*} [Group G] (a b : ℂ[G])

theorem adj : ∃ q, ∃ C : ℝ, (∀ x y, inner ℂ (v (a * x)) (v y) = inner ℂ (v x) (v (q * y))) ∧
    ∀ x, ‖v (a * x)‖ ≤ C * ‖v x‖ := by
  induction a using MonoidAlgebra.induction_on with
  | of s =>
    have h x y : inner ℂ (v (of ℂ G s * x)) (v y) = inner ℂ (v x) (v (of ℂ G s⁻¹ * y)) := by
      rw [lp.inner_eq_tsum, ← (Equiv.mulLeft s).tsum_eq]
      simp [c, lp.inner_eq_tsum]
    refine ⟨_, 1, h, fun x ↦ ?_⟩
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      one_mul, ← norm_eq_sqrt_re_inner, one_mul]
  | add f g h k =>
    obtain ⟨⟨q, C, h, i⟩, r, D, k, j⟩ := And.intro h k
    exact ⟨q + r, C + D, by simp [add_mul, h, k], fun x ↦ by
      grw [add_mul, map_add, norm_add_le, i, j, add_mul]⟩
  | smul r f h =>
    obtain ⟨q, C, h, i⟩ := h
    exact ⟨star r • q, ‖r‖ * C, by simp [h, mul_comm], fun x ↦ by
      grw [smul_mul_assoc, map_smul, norm_smul, i, mul_assoc]⟩

theorem tr : inner ℂ (v 1) (v (a * b)) = inner ℂ (v 1) (v (b * a)) := by
  classical
  have h (x : ℂ[G]) : inner ℂ (v 1) (v x) = x.coeff 1 := by
    simp [c, one_def, Finsupp.single_apply, lp.inner_eq_tsum, apply_ite]
  simp [h, coeff_mul_apply_left a b, coeff_mul_apply_right b a, mul_comm]

theorem zr {p : ℂ[G]} (pp : p * p = p) (tp : inner ℂ (v 1) (v p) = 0) : v p = 0 := by
  obtain ⟨q, C, h, hC⟩ := adj p
  have m := @mul_le_mul_of_nonneg_left ℝ
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, η * (C ^ 2 + 1) = 1 :=
    ⟨(C ^ 2 + 1)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
  have η1 : 0 ≤ 1 - η := by nlinarith [sq_nonneg C]
  have l (k : ℕ) : ∃ w e, p - p * (q * w) = e ∧ w * p = w ∧ p * e = e ∧
      ‖v e‖ ^ 2 ≤ (1 - η) ^ k * ‖v p‖ ^ 2 := by
    induction k with
    | zero => exact ⟨0, p, by simp [pp]⟩
    | succ k ih =>
      obtain ⟨w, e, he, hw, pe, ih⟩ := ih
      refine ⟨w + (η : ℂ) • e, _, rfl, by simp [← he, add_mul, sub_mul, mul_assoc, pp, hw],
        by simp [mul_sub, ← mul_assoc, pp], ?_⟩
      have i := re_inner_le_norm (𝕜 := ℂ) (v e) (v (q * e))
      rw [← h, pe, inner_self_eq_norm_sq] at i
      rw [mul_add, mul_add, ← sub_sub, he, mul_smul_comm, mul_smul_comm, map_sub, map_smul, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_smul_left, h,
        inner_self_eq_norm_sq_to_K, norm_smul, pow_succ (1 - η)]
      simp [← Complex.ofReal_pow, abs_of_pos η0]
      nlinarith [m (pow_le_pow_left₀ (norm_nonneg _) (hC (q * e)) 2) (sq_nonneg η), m (show
        ‖v e‖ ^ 2 ≤ ‖v (q * e)‖ ^ 2 by nlinarith [sq_nonneg (‖v e‖ - ‖v (q * e)‖)]) η0.le,
        m ih η1, congr(η * $hη * ‖v (q * e)‖ ^ 2), sq_nonneg (η * ‖v (q * e)‖)]
  let K := 4 * C ^ 2 * ‖v (1 : ℂ[G])‖ + 2 * (C ^ 2 + 1) * ‖v p‖
  have H k : ‖v p‖ ^ 4 ≤ (1 - η) ^ k * (‖v p‖ ^ 2 * K ^ 2) := by
    obtain ⟨w, e, he, hw, pe, l⟩ := l k
    have hX : ‖v (q * w)‖ ^ 2 ≤ ‖v (1 : ℂ[G])‖ * ‖v e‖ + ‖v e‖ * ‖v (q * w)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← h, show inner ℂ (v (p * (q * w))) (v w) =
          -inner ℂ (v 1) (v e) - inner ℂ (v e) (v (q * w)) by
        rw [← h, pe, ← he, map_sub, inner_sub_right, tp, tr, mul_assoc, hw, ← h, mul_one,
          inner_sub_left]
        ring]
      grw [RCLike.re_le_norm, norm_sub_le, norm_neg, norm_inner_le_norm, norm_inner_le_norm]
    have i := m (show ‖v e‖ ≤ ‖v p‖ from (sq_le_sq₀ (by simp) (by simp)).1
      (by grw [l, pow_le_one₀ η1 (by linarith), one_mul])) (norm_nonneg (v e))
    have j : ‖v p‖ ^ 2 ≤ (C * ‖v (q * w)‖ + ‖v e‖) ^ 2 := by
      grw [← hC, ← norm_add_le, ← map_add, ← he, add_sub_cancel]
    have : ‖v p‖ ^ 2 ≤ ‖v e‖ * K := by
      nlinarith [m hX (sq_nonneg C), m i (sq_nonneg C), sq_nonneg (C * ‖v (q * w)‖ - ‖v e‖),
        sq_nonneg (C * (‖v (q * w)‖ - ‖v e‖))]
    grw [pow_mul ‖v p‖ 2 2, this, mul_pow, l, mul_assoc]
  simpa using ((ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one η1
      (by linarith)).mul_const _) H).trans_eq (zero_mul _)).antisymm (by positivity)

open MvPolynomial in
theorem OMA.solution :
    type_of% @Kaplansky.direct_finiteness_conjecture.variants.char_zero := by
  intro K _ _ G _
  refine ⟨fun {a b} hab ↦ ?_⟩
  symm
  rw [← sub_eq_zero]
  ext g
  let S := Set.range a.coeff ∪ Set.range b.coeff
  have : Finite S := (a.coeff.finite_range.union b.coeff.finite_range).to_subtype
  let φ := eval₂Hom (algebraMap ℚ K) fun s : S ↦ s.1
  have l (x : K[G]) (h : ∀ i, x.coeff i ∈ S) : x ∈ Set.range (mapRingHom G φ) :=
    (MonoidAlgebra.range_map φ.toAddMonoidHom).ge fun i ↦ ⟨.X ⟨_, h i⟩, by simp [φ]⟩
  obtain ⟨X, hX⟩ := l a fun i ↦ .inl ⟨i, rfl⟩
  obtain ⟨Y, hY⟩ := l b fun i ↦ .inr ⟨i, rfl⟩
  have : (1 - Y * X).coeff g ∈ RingHom.ker φ :=
      (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _ (h := RingHom.ker_isPrime φ)).le fun x hx ↦ by
    let ψ := mapRingHom G (eval₂Hom (algebraMap ℚ ℂ) x)
    have h : ψ X * ψ Y = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one ψ, ← map_sub]
      ext i
      exact (coeff_mapRingHom _ _ _).trans (hx _ ((coeff_mapRingHom φ _ _).symm.trans
        (by simp [hX, hY, hab])))
    have : v (ψ (1 - Y * X)) = 0 := by
      rw [map_sub, map_mul, map_one]
      exact zr (IsIdempotentElem.one_sub
        (show _ = _ by rw [mul_assoc, ← mul_assoc (ψ X), h, one_mul])) (by simp [tr (ψ Y), h])
    exact (coeff_mapRingHom _ _ _).symm.trans congr($this g)
  simpa [hX, hY] using (coeff_mapRingHom φ _ g).trans this
