import OMAReductions.R_LatinSquare_growthRateZn_R1
import Mathlib

-- Reduction LatinSquare.growthRateZn.R1.H1.R1 of LatinSquare.growthRateZn.R1.H1
-- Credit: @Narden91

/-!
# Eberhard-Manners-Mrazović Fourier Circle-Method Reduction for Cyclic Latin Square Transversals

This reduction proves `OMA.R_LatinSquare_growthRateZn_R1.H1` (the asymptotic transversal count
`z(2k + 1) ~ exp(-1/2) * n!^2 / n^(n - 1)` for the Cayley table of `ℤ / nℤ`, `n = 2k + 1`)
by formalizing the exact discrete Fourier circle method of Eberhard, Manners, and Mrazović
(*Additive triples of bijections, or the toroidal semiqueens problem*, J. Eur. Math. Soc. 21
(2019), 441-463, `arXiv:1510.05987`).

For each odd `n = 2k + 1` and character `r : Fin n → ZMod n`, let
`F_n(r) = ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, exp(2πi (r i * (π i).val) / n)`
be the Fourier coefficient of the set of permutations in `(ZMod n)^n`.

Inside `main`, we prove completely unconditionally:
1. **Additive-triple bijection (`card_additive_triples_eq`):** multiplying `LatinSquare.z n` by `n!`
   gives the exact count of triples `(π₁, π₂, π₃) ∈ (Equiv.Perm (Fin n))³` satisfying
   `∀ i, π₁ i + π₂ i = π₃ i` in `Fin n`.
2. **Additive character orthogonality on `ZMod n` (`sum_exp_zmod_mul`):** for every `n > 0`
   (no primality assumption needed), `∑_{x : ZMod n} e_n(x * d) = if d = 0 then n else 0`.
3. **Exact Fourier third-moment identity (`fourier_third_moment_eq`):**
   `∑_{r : Fin n → ZMod n} F_n(r)^2 * conj(F_n(r)) = n^n * n! * z(n)`.
4. **Major/minor arc splitting and normalization:** partitioning characters `r : Fin n → ZMod n`
   by defect count `∃ c : ZMod n, #{i : r i ≠ c} ≤ Nat.log 2 n` into major arcs (`H1`) and minor
   arcs (`H2`), normalizing by `n * (n!)^3`, and taking real parts yields the target limit.

The reduction cleanly isolates the two analytic milestones of Eberhard-Manners-Mrazović (2019):
* `H1` (major-arc main term): the normalized sum over characters with at most `Nat.log 2 n`
  deviations from a constant value converges to `exp(-1/2)`.
* `H2` (minor-arc cancellation): the normalized sum over the remaining high-defect characters
  converges to `0`.
-/

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1

open Filter
open scoped Topology BigOperators

/-- Eberhard-Manners-Mrazović major-arc evaluation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from some constant `c : ZMod n`
in at most `Nat.log 2 n` coordinates converges to `exp(-1/2)`. -/
def H1 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter
          (fun r => ∃ c : ZMod n,
            ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 ((Real.exp (-(1 / 2 : ℝ)) : ℝ) : ℂ))

/-- Eberhard-Manners-Mrazović minor-arc cancellation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from every constant `c : ZMod n`
in strictly more than `Nat.log 2 n` coordinates converges to `0`. -/
def H2 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
          Complex.exp (2 * Real.pi * Complex.I *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (Finset.univ : Finset (Fin n → ZMod n)).filter
          (fun r => ¬ ∃ c : ZMod n,
            ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 (0 : ℂ))

section Proof

private lemma card_additive_triples_eq (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card =
      n.factorial * LatinSquare.z n := by
  have hL : LatinSquare.z n =
      Fintype.card {σ : Fin n → Fin n //
        Function.Injective σ ∧ Function.Injective (fun i : Fin n => i + σ i)} := by
    unfold LatinSquare.z numTransversals
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    simp [IsTransversal, Matrix.of_apply]
  have hT : ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card =
      Fintype.card {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} := by
    rw [Fintype.card_subtype]
  rw [hT, hL]
  have heq :
      (Equiv.Perm (Fin n) ×
        {σ : Fin n → Fin n //
          Function.Injective σ ∧ Function.Injective (fun i : Fin n => i + σ i)}) ≃
      {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} :=
    { toFun := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ =>
        let eσ : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
        let eτ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective (fun i : Fin n => i + σ i) (Finite.injective_iff_bijective.mp hsum)
        ⟨(π₁, π₁.trans eσ, π₁.trans eτ), fun i => by
          change π₁ i + σ (π₁ i) = π₁ i + σ (π₁ i)
          rfl⟩
      invFun := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ =>
        ⟨π₁, ⟨fun j => π₂ (π₁.symm j),
          π₂.injective.comp π₁.symm.injective,
          by
            have hfun : (fun j : Fin n => j + π₂ (π₁.symm j)) = fun j => π₃ (π₁.symm j) := by
              funext j
              have hj := h (π₁.symm j)
              simpa using hj
            rw [hfun]
            exact π₃.injective.comp π₁.symm.injective⟩⟩
      left_inv := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ => by
        ext i
        · rfl
        · simp [Equiv.trans_apply, Equiv.ofBijective_apply]
      right_inv := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ => by
        apply Subtype.ext
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · apply Equiv.ext
          intro i
          simp [Equiv.trans_apply, Equiv.ofBijective_apply]
        · apply Equiv.ext
          intro i
          simpa [Equiv.trans_apply, Equiv.ofBijective_apply] using h i }
  rw [← Fintype.card_congr heq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

private lemma exp_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← Complex.exp_add]
  have hval : (a + b).val + n * ((a.val + b.val) / n) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) n
  set q : ℕ := (a.val + b.val) / n
  have hvalC : (((a + b).val : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast hval
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((n : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
          (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * Complex.I * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) / (n : ℂ) := by
              ring
      _ = 2 * Real.pi * Complex.I * (-((n : ℂ) * (q : ℂ))) / (n : ℂ) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hn]
  have hexp_eq :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (n : ℂ) =
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (n : ℂ)) +
        (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hdiff
  have hq_exp : Complex.exp ((-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [← Int.cast_neg]
    exact Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
  rw [hexp_eq, Complex.exp_add, hq_exp, mul_one]

private lemma exp_zmod_conj {n : ℕ} [NeZero n] (a : ZMod n) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (n : ℂ)) := by
  have h1 :
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) =
          -(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 :
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← exp_zmod_add (-a) a, neg_add_cancel]
    simp
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma exp_zmod_ne_one {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hrat : ((d.val : ℕ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      2 * Real.pi * Complex.I * (((d.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hmul : ((d.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn).mp hrat
  have hmulZ : (d.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
  have hlt : d.val < n := ZMod.val_lt d
  have hpos : 0 < d.val := by
    by_contra h0
    have hz : d.val = 0 := by omega
    exact hd ((ZMod.val_eq_zero d).mp hz)
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : 0 < k := by nlinarith
  omega

private lemma sum_exp_zmod_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n,
        Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ))) =
      if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [ZMod.card]
  · rw [if_neg hd]
    set S : ℂ :=
      ∑ x : ZMod n,
        Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ))
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ))
    have hζ : ζ ≠ 1 := exp_zmod_ne_one hd
    have hmul : ζ * S = S := by
      dsimp [S, ζ]
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod n,
          Complex.exp (2 * Real.pi * Complex.I * ((d.val : ℕ) : ℂ) / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * d).val : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((((x + 1) * d).val : ℕ) : ℂ) / (n : ℂ)) := by
        intro x
        rw [← exp_zmod_add d (x * d)]
        have harg : d + x * d = (x + 1) * d := by ring
        rw [harg]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
        (fun y : ZMod n =>
          Complex.exp (2 * Real.pi * Complex.I * (((y * d).val : ℕ) : ℂ) / (n : ℂ)))
    have hzero : (ζ - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ)

private lemma sum_prod_exp_zmod {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    (∑ r : Fin n → ZMod n, ∏ i : Fin n,
        Complex.exp (2 * Real.pi * Complex.I * (((r i * g i).val : ℕ) : ℂ) / (n : ℂ))) =
      if ∀ i : Fin n, g i = 0 then (n : ℂ) ^ n else 0 := by
  rw [← Fintype.prod_sum (fun i x =>
    Complex.exp (2 * Real.pi * Complex.I * (((x * g i).val : ℕ) : ℂ) / (n : ℂ)))]
  simp_rw [sum_exp_zmod_mul]
  by_cases hg : ∀ i : Fin n, g i = 0
  · rw [if_pos hg]
    simp [hg]
  · rw [if_neg hg]
    push Not at hg
    obtain ⟨i₀, hi₀⟩ := hg
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private lemma fin_add_eq_iff_zmod {n : ℕ} [NeZero n] (a b c : Fin n) :
    ((a.val : ZMod n) + (b.val : ZMod n) + -(c.val : ZMod n) = 0) ↔ a + b = c := by
  have hcast : (((a + b : Fin n).val : ℕ) : ZMod n) = (a.val : ZMod n) + (b.val : ZMod n) := by
    rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  rw [← hcast, add_neg_eq_zero]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (a + b).isLt, ZMod.val_natCast_of_lt c.isLt] at hv
    exact Fin.ext hv
  · intro h
    rw [h]

private lemma fourier_third_moment_eq (n : ℕ) [NeZero n] :
    (∑ r : Fin n → ZMod n,
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)))) =
      (n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ) := by
  let w : (Fin n → ZMod n) → Equiv.Perm (Fin n) → ℂ := fun r π =>
    ∏ i : Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
  have hterm : ∀ r : Fin n → ZMod n,
      (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * (((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
                -((t.2.2 i).val : ZMod n))).val : ℕ) : ℂ) / (n : ℂ)) := by
    intro r
    rw [sq, map_sum]
    have hconj_w : ∀ π : Equiv.Perm (Fin n),
        starRingEnd ℂ (w r π) =
          ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * -((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)) := by
      intro π
      dsimp [w]
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [exp_zmod_conj, mul_neg]
    have hexpand :
        (∑ π : Equiv.Perm (Fin n), w r π) * (∑ π : Equiv.Perm (Fin n), w r π) *
            (∑ π : Equiv.Perm (Fin n), starRingEnd ℂ (w r π)) =
          ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n), ∑ π₃ : Equiv.Perm (Fin n),
            w r π₁ * w r π₂ * starRingEnd ℂ (w r π₃) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      have hinner : w r π₁ * (∑ π₂ : Equiv.Perm (Fin n), w r π₂) =
          ∑ π₂ : Equiv.Perm (Fin n), w r π₁ * w r π₂ := Finset.mul_sum _ _ _
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π₂ _ => Finset.mul_sum _ _ _
    rw [hexpand, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ =>
      Finset.sum_congr rfl fun π₃ _ => ?_
    rw [hconj_w]
    dsimp [w]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_zmod_add, ← exp_zmod_add]
    have harg :
        r i * ((π₁ i).val : ZMod n) + r i * ((π₂ i).val : ZMod n) +
            r i * -((π₃ i).val : ZMod n) =
          r i * (((π₁ i).val : ZMod n) + ((π₂ i).val : ZMod n) + -((π₃ i).val : ZMod n)) := by
      ring
    rw [harg]
  change (∑ r : Fin n → ZMod n,
    (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 * starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [sum_prod_exp_zmod]
  have hiff : ∀ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∀ i : Fin n, ((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
          -((t.2.2 i).val : ZMod n) = 0) ↔
        (∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i) := fun t =>
    forall_congr' fun i => fin_add_eq_iff_zmod (t.1 i) (t.2.1 i) (t.2.2 i)
  simp_rw [hiff]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_additive_triples_eq n]
  push_cast
  ring

end Proof

theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1.H1 := by
  intro h1 h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun k => ?_
  dsimp only [Function.comp_apply]
  set n : ℕ := 2 * k + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → ZMod n)))
      (p := fun r : Fin n → ZMod n =>
        ∃ c : ZMod n,
          ((Finset.univ : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n)
      (f := fun r : Fin n → ZMod n =>
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n,
            Complex.exp (2 * Real.pi * Complex.I *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))))
  rw [← add_div, hsplit, fourier_third_moment_eq n]
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (n : ℂ) ^ n = (n : ℂ) * (n : ℂ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  have hval :
      ((n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ)) /
          ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
        (((LatinSquare.z n : ℝ) /
            ((n.factorial : ℝ) ^ 2 / (n : ℝ) ^ (n - 1)) : ℝ) : ℂ) := by
    rw [hpow]
    push_cast
    field_simp [hn_ne, hfac_ne]
  rw [hval, Complex.ofReal_re]

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1
