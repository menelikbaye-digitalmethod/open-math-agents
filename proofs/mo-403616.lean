import OMAStatements.S_mo_403616

/-!
Proof of MathOverflow #403616: for every `p : ℕ`,
`∫ q in Set.Ioi (0 : ℝ), q ^ 3 * (∫ r in Set.Ioi (0 : ℝ), besselJ0 (q * r) * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2) ^ 2 = ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2`.

Proof structure:
1. Laguerre algebra and orthonormality: express `Q p u := (1 - u) * L_p^1(u) + 2 * u * (L_p^1)'(u)`
   via hockey-stick and telescoping identities as
   `(p + 1) * L_{p+1}^0(u) + p * L_p^0(u) - ∑_{j < p} L_j^0(u)`, prove orthonormality of `L_j^0`
   w.r.t. `e^{-u} du` on `(0, ∞)` via the finite-difference identity on binomial coefficients, and
   conclude `∫_0^∞ e^{-u} (Q p u)^2 du = (p + 1) * (2 * p + 1)`.
2. Radial substitution `u = r^2`: for `f_p(r) = r e^{-r^2/2} L_p^1(r^2)`, show `f_p'(r) = e^{-r^2/2} Q_p(r^2)`
   and `∫_0^∞ r (f_p'(r))^2 dr = (p + 1) * (2 * p + 1) / 2`.
3. 2D Plancherel for `L¹ ∩ L²` on `ℂ`: combine `Lp.fourierTransformₗᵢ`, `Lp.fourier_toTemperedDistribution_eq`,
   `VectorFourier.integral_fourierIntegral_smul_eq_flip`, and `ae_eq_of_integral_contDiff_smul_eq`.
4. Polar radial Fourier transform + 1D integration by parts on horizontal/vertical lines:
   compute `𝓕 (g_p)(w) = 2π ψ_p(2π ‖w‖)` and `𝓕 (∂_x g_p)(w) = 2πi w.re 𝓕 (g_p)(w)` (and for `y`),
   apply Plancherel to `∂_x g_p` and `∂_y g_p`, add, and pass to polar coordinates to cancel `2π`.
-/

namespace MO403616

open OMA.S_mo_403616 MeasureTheory Filter Set Real FourierTransform SchwartzMap
open scoped RealInnerProductSpace ENNReal ContDiff Topology

section LaguerreAlgebra

private noncomputable def genLaguerreDeriv (p α : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ k * (Nat.choose (p + α) (p - k) : ℝ) * ((k : ℝ) * x ^ (k - 1)) / (k.factorial : ℝ)

private lemma hasDerivAt_genLaguerre (p α : ℕ) (x : ℝ) :
    HasDerivAt (genLaguerre p α) (genLaguerreDeriv p α x) x := by
  unfold genLaguerre genLaguerreDeriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * x ^ (k - 1)) x :=
    hasDerivAt_pow k x
  have h2 := (h1.const_mul ((-1 : ℝ) ^ k * (Nat.choose (p + α) (p - k) : ℝ))).div_const
    (k.factorial : ℝ)
  simpa [mul_assoc] using h2

private lemma genLaguerre_one_succ (p : ℕ) (u : ℝ) :
    genLaguerre (p + 1) 1 u = genLaguerre p 1 u + genLaguerre (p + 1) 0 u := by
  unfold genLaguerre
  rw [Finset.sum_range_succ (f := fun k => (-1 : ℝ) ^ k * (Nat.choose (p + 1 + 1) (p + 1 - k) : ℝ) *
      u ^ k / (k.factorial : ℝ)) (p + 1),
    Finset.sum_range_succ (f := fun k => (-1 : ℝ) ^ k * (Nat.choose (p + 1 + 0) (p + 1 - k) : ℝ) *
      u ^ k / (k.factorial : ℝ)) (p + 1)]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : p + 1 - k = (p - k) + 1 := by omega
    have hch : Nat.choose (p + 1 + 1) (p + 1 - k) =
        Nat.choose (p + 1) (p - k) + Nat.choose (p + 1) (p + 1 - k) := by
      rw [hsub]
      exact Nat.choose_succ_succ (p + 1) (p - k)
    have hchR : (Nat.choose (p + 1 + 1) (p + 1 - k) : ℝ) =
        (Nat.choose (p + 1) (p - k) : ℝ) + (Nat.choose (p + 1) (p + 1 - k) : ℝ) := by
      exact_mod_cast hch
    rw [hchR]
    simp only [Nat.add_zero]
    ring
  · simp

private lemma genLaguerreDeriv_one_succ (p : ℕ) (u : ℝ) :
    genLaguerreDeriv (p + 1) 1 u = genLaguerreDeriv p 1 u + genLaguerreDeriv (p + 1) 0 u := by
  have h1 := hasDerivAt_genLaguerre (p + 1) 1 u
  have h2 := (hasDerivAt_genLaguerre p 1 u).add (hasDerivAt_genLaguerre (p + 1) 0 u)
  have hfun : genLaguerre (p + 1) 1 = fun x => genLaguerre p 1 x + genLaguerre (p + 1) 0 x :=
    funext (genLaguerre_one_succ p)
  rw [hfun] at h1
  exact h1.unique h2

private noncomputable def Q (p : ℕ) (u : ℝ) : ℝ :=
  (1 - u) * genLaguerre p 1 u + 2 * u * genLaguerreDeriv p 1 u

private lemma genLaguerre_zero_eq (k : ℕ) (u : ℝ) :
    genLaguerre k 0 u =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ) := by
  unfold genLaguerre
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_zero, Nat.choose_symm hm_le]

private lemma genLaguerreDeriv_zero_eq (k : ℕ) (u : ℝ) :
    genLaguerreDeriv k 0 u =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * ((m : ℝ) * u ^ (m - 1)) / (m.factorial : ℝ) := by
  unfold genLaguerreDeriv
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.add_zero, Nat.choose_symm hm_le]

private lemma choose_telescoping_identity (k m : ℕ) (hk : 1 ≤ k) :
    ((1 + 2 * m : ℕ) : ℝ) * (Nat.choose k m : ℝ) +
      (if m = 0 then (0 : ℝ) else (m : ℝ) * (Nat.choose k (m - 1) : ℝ)) =
    ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) m : ℝ) -
      (k : ℝ) * (Nat.choose (k - 1) m : ℝ) := by
  cases m with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (k + 1) * Nat.choose (k + 1) (m + 1) =
        (k + 1) * Nat.choose k (m + 1) + (k + 1) * Nat.choose k m := by
      rw [Nat.choose_succ_succ, mul_add, add_comm]
    have h2 : k * Nat.choose (k - 1) (m + 1) + (m + 1) * Nat.choose k (m + 1) =
        k * Nat.choose k (m + 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have h4 : (m + 1) * Nat.choose (k' + 1) (m + 1) = (k' + 1) * Nat.choose k' m := by
          rw [mul_comm, Nat.choose_succ_right_eq, ← Nat.choose_mul_succ_eq k' m, mul_comm]
        rw [h4, Nat.choose_succ_succ k' m, mul_add, add_comm]
    have h3 : (m + 1) * Nat.choose k (m + 1) + m * Nat.choose k m = k * Nat.choose k m := by
      by_cases hle : m ≤ k
      · have hch := Nat.choose_succ_right_eq k m
        have hsub : k - m + m = k := Nat.sub_add_cancel hle
        calc (m + 1) * Nat.choose k (m + 1) + m * Nat.choose k m
            = Nat.choose k (m + 1) * (m + 1) + m * Nat.choose k m := by ring
          _ = Nat.choose k m * (k - m) + m * Nat.choose k m := by rw [hch]
          _ = (k - m + m) * Nat.choose k m := by ring
          _ = k * Nat.choose k m := by rw [hsub]
      · have hgt1 : k < m := by omega
        have hgt2 : k < m + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
        simp
    have h1R : ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) (m + 1) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose k (m + 1) : ℝ) + ((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ) := by
      exact_mod_cast h1
    have h2R : (k : ℝ) * (Nat.choose (k - 1) (m + 1) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (Nat.choose k (m + 1) : ℝ) =
        (k : ℝ) * (Nat.choose k (m + 1) : ℝ) := by
      exact_mod_cast h2
    have h3R : ((m + 1 : ℕ) : ℝ) * (Nat.choose k (m + 1) : ℝ) +
        (m : ℝ) * (Nat.choose k m : ℝ) = (k : ℝ) * (Nat.choose k m : ℝ) := by
      exact_mod_cast h3
    push_cast at h1R h2R h3R ⊢
    linarith

private lemma Q_step (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    (1 - u) * genLaguerre k 0 u + 2 * u * genLaguerreDeriv k 0 u =
      (k + 1 : ℝ) * genLaguerre (k + 1) 0 u - (k : ℝ) * genLaguerre (k - 1) 0 u := by
  rw [genLaguerre_zero_eq k u, genLaguerreDeriv_zero_eq k u,
    genLaguerre_zero_eq (k + 1) u, genLaguerre_zero_eq (k - 1) u]
  have hext : ∀ n ≤ k + 1,
      (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * u ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range (k + 2), (-1 : ℝ) ^ m * (Nat.choose n m : ℝ) * u ^ m / (m.factorial : ℝ) := by
    intro n hn
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h1_ext :
      (∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ) :=
    hext k (by omega)
  have hkm1_ext :
      (∑ m ∈ Finset.range (k - 1 + 1),
        (-1 : ℝ) ^ m * (Nat.choose (k - 1) m : ℝ) * u ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ m * (Nat.choose (k - 1) m : ℝ) * u ^ m / (m.factorial : ℝ) :=
    hext (k - 1) (by omega)
  have h2u_deriv :
      2 * u * (∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * ((m : ℝ) * u ^ (m - 1)) / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range (k + 2),
        (2 * (m : ℝ)) * ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ)) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ k + 2))]
    · refine Finset.sum_congr rfl fun m _ => ?_
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    · intro m _ hm
      rw [Finset.mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hu_shift :
      -(u * ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range (k + 2),
        (if m = 0 then (0 : ℝ) else (m : ℝ) * (Nat.choose k (m - 1) : ℝ)) *
          ((-1 : ℝ) ^ m * u ^ m / (m.factorial : ℝ)) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm_ne, hfac_ne]
  rw [sub_mul, one_mul, h2u_deriv, sub_eq_add_neg, add_right_comm, hu_shift, h1_ext, hkm1_ext,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hid := choose_telescoping_identity k m hk
  push_cast at hid
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc (-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ) +
        2 * (m : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose k m : ℝ) * u ^ m / (m.factorial : ℝ)) +
        (if m = 0 then (0 : ℝ) else (m : ℝ) * (Nat.choose k (m - 1) : ℝ)) *
          ((-1 : ℝ) ^ m * u ^ m / (m.factorial : ℝ))
      = ((1 + 2 * (m : ℝ)) * (Nat.choose k m : ℝ) +
          (if m = 0 then (0 : ℝ) else (m : ℝ) * (Nat.choose k (m - 1) : ℝ))) *
          ((-1 : ℝ) ^ m * u ^ m / (m.factorial : ℝ)) := by ring
    _ = (((k : ℝ) + 1) * (Nat.choose (k + 1) m : ℝ) - (k : ℝ) * (Nat.choose (k - 1) m : ℝ)) *
          ((-1 : ℝ) ^ m * u ^ m / (m.factorial : ℝ)) := by rw [hid]
    _ = ((k : ℝ) + 1) * ((-1 : ℝ) ^ m * (Nat.choose (k + 1) m : ℝ) * u ^ m / (m.factorial : ℝ)) -
        (k : ℝ) * ((-1 : ℝ) ^ m * (Nat.choose (k - 1) m : ℝ) * u ^ m / (m.factorial : ℝ)) := by ring

private lemma Q_eq_telescoped (p : ℕ) (u : ℝ) :
    Q p u = (p + 1 : ℝ) * genLaguerre (p + 1) 0 u + (p : ℝ) * genLaguerre p 0 u -
      ∑ j ∈ Finset.range p, genLaguerre j 0 u := by
  induction p with
  | zero =>
    unfold Q genLaguerre genLaguerreDeriv
    simp [Finset.sum_range_succ]
    ring
  | succ p ih =>
    have hQsucc : Q (p + 1) u = Q p u +
        ((1 - u) * genLaguerre (p + 1) 0 u + 2 * u * genLaguerreDeriv (p + 1) 0 u) := by
      unfold Q
      rw [genLaguerre_one_succ, genLaguerreDeriv_one_succ]
      ring
    rw [hQsucc, ih, Q_step (p + 1) (Nat.succ_pos p) u, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma finDiff_choose (k a m : ℕ) :
    (m < k → ∑ r ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + a) m : ℝ) = 0) ∧
    (m = k → ∑ r ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + a) m : ℝ) = (-1 : ℝ) ^ k) := by
  induction k generalizing a m with
  | zero =>
    constructor
    · intro h; omega
    · intro h; subst h; simp
  | succ k ih =>
    have hsplit : ∀ b : ℕ,
        (∑ r ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ r * (Nat.choose (k + 1) r : ℝ) * (Nat.choose (r + a) b : ℝ)) =
        -(∑ r ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) *
            ((Nat.choose (r + 1 + a) b : ℝ) - (Nat.choose (r + a) b : ℝ))) := by
      intro b
      have h1 :
          (∑ r ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ r * (Nat.choose (k + 1) r : ℝ) * (Nat.choose (r + a) b : ℝ)) =
          (Nat.choose a b : ℝ) +
          ∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (r + 1) * (Nat.choose (k + 1) (r + 1) : ℝ) * (Nat.choose (r + 1 + a) b : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h2 :
          (∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + a) b : ℝ)) =
          (Nat.choose a b : ℝ) +
          ∑ r ∈ Finset.range k,
            (-1 : ℝ) ^ (r + 1) * (Nat.choose k (r + 1) : ℝ) * (Nat.choose (r + 1 + a) b : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h3 :
          (∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (r + 1) * (Nat.choose k (r + 1) : ℝ) * (Nat.choose (r + 1 + a) b : ℝ)) =
          ∑ r ∈ Finset.range k,
            (-1 : ℝ) ^ (r + 1) * (Nat.choose k (r + 1) : ℝ) * (Nat.choose (r + 1 + a) b : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      rw [h1]
      have hch : ∀ r, (Nat.choose (k + 1) (r + 1) : ℝ) =
          (Nat.choose k r : ℝ) + (Nat.choose k (r + 1) : ℝ) := by
        intro r
        exact_mod_cast Nat.choose_succ_succ k r
      simp_rw [hch, mul_add, add_mul, Finset.sum_add_distrib]
      rw [h3, add_left_comm, ← h2]
      rw [← Finset.sum_neg_distrib]
      have hsub :
          (∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (r + 1) * (Nat.choose k r : ℝ) * (Nat.choose (r + 1 + a) b : ℝ)) +
          (∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + a) b : ℝ)) =
          ∑ r ∈ Finset.range (k + 1),
            -((-1 : ℝ) ^ r * (Nat.choose k r : ℝ) *
              ((Nat.choose (r + 1 + a) b : ℝ) - (Nat.choose (r + a) b : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ]
        ring
      exact hsub
    cases m with
    | zero =>
      constructor
      · intro _
        rw [hsplit 0]
        simp
      · intro h; omega
    | succ m =>
      have hstep :
          (∑ r ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ r * (Nat.choose (k + 1) r : ℝ) * (Nat.choose (r + a) (m + 1) : ℝ)) =
          -(∑ r ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + a) m : ℝ)) := by
        rw [hsplit (m + 1)]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hch : (Nat.choose (r + 1 + a) (m + 1) : ℝ) =
            (Nat.choose (r + a) m : ℝ) + (Nat.choose (r + a) (m + 1) : ℝ) := by
          have : r + 1 + a = (r + a) + 1 := by omega
          rw [this]
          exact_mod_cast Nat.choose_succ_succ (r + a) m
        rw [hch]
        ring
      constructor
      · intro hlt
        rw [hstep, (ih a m).1 (by omega), neg_zero]
      · intro heq
        rw [hstep, (ih a m).2 (by omega), pow_succ]
        ring

private lemma integral_pow_mul_exp_neg (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u) = (n.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := (n : ℝ)) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heq : (∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-u)) =
      ∫ u in Ioi (0 : ℝ), u ^ (n : ℝ) * Real.exp (-u ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [Real.rpow_natCast, Real.rpow_one]
  rw [heq, h]
  simp [Real.Gamma_nat_eq_factorial]

private lemma integrableOn_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-u)) (Ioi 0) volume := by
  have hint := integral_pow_mul_exp_neg n
  by_contra hni
  rw [integral_undef hni] at hint
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  linarith

private lemma integral_exp_neg_laguerre_mul_pow (k m : ℕ) :
    (m < k → ∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre k 0 u * u ^ m = 0) ∧
    (m = k → ∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre k 0 u * u ^ m =
      (-1 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have heq : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre k 0 u * u ^ m) =
      (m.factorial : ℝ) * ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (r + m) m : ℝ) := by
    have hfun : (fun u : ℝ => Real.exp (-u) * genLaguerre k 0 u * u ^ m) =
        fun u => ∑ r ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ r * (Nat.choose k r : ℝ) / (r.factorial : ℝ)) *
            (u ^ (r + m) * Real.exp (-u)) := by
      funext u
      rw [genLaguerre_zero_eq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]
      ring
    rw [hfun, integral_finsetSum _ (fun r _ => (integrableOn_pow_mul_exp_neg (r + m)).const_mul _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, integral_pow_mul_exp_neg (r + m)]
    have hch : (Nat.choose (r + m) m : ℝ) * (m.factorial : ℝ) * (r.factorial : ℝ) =
        ((r + m).factorial : ℝ) := by
      have hnat : Nat.choose (r + m) m * m.factorial * r.factorial = (r + m).factorial := by
        simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m r)
      exact_mod_cast hnat
    have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [← hch]
    field_simp [hrfac]
  rw [heq]
  constructor
  · intro hlt
    rw [(finDiff_choose k m m).1 hlt, mul_zero]
  · intro hmk
    subst hmk
    rw [(finDiff_choose m m m).2 rfl, mul_comm]

private lemma integrableOn_exp_neg_laguerre_mul (j k : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * genLaguerre j 0 u * genLaguerre k 0 u)
      (Ioi 0) volume := by
  have hfun : (fun u : ℝ => Real.exp (-u) * genLaguerre j 0 u * genLaguerre k 0 u) =
      fun u => ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (k + 1),
        (((-1 : ℝ) ^ a * (Nat.choose j a : ℝ) / (a.factorial : ℝ)) *
         ((-1 : ℝ) ^ b * (Nat.choose k b : ℝ) / (b.factorial : ℝ))) *
          (u ^ (a + b) * Real.exp (-u)) := by
    funext u
    rw [genLaguerre_zero_eq j, genLaguerre_zero_eq k]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add]
    ring
  rw [hfun]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact (integrableOn_pow_mul_exp_neg (a + b)).const_mul _

private lemma laguerre_orthonormal (j k : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre j 0 u * genLaguerre k 0 u =
      if j = k then 1 else 0 := by
  have hle : ∀ a b : ℕ, a ≤ b →
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre a 0 u * genLaguerre b 0 u =
        if a = b then 1 else 0 := by
    intro a b hab
    have hfun : (fun u : ℝ => Real.exp (-u) * genLaguerre a 0 u * genLaguerre b 0 u) =
        fun u => ∑ m ∈ Finset.range (a + 1),
          ((-1 : ℝ) ^ m * (Nat.choose a m : ℝ) / (m.factorial : ℝ)) *
            (Real.exp (-u) * genLaguerre b 0 u * u ^ m) := by
      funext u
      rw [genLaguerre_zero_eq a, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hint : ∀ m : ℕ,
        IntegrableOn (fun u : ℝ => Real.exp (-u) * genLaguerre b 0 u * u ^ m) (Ioi 0) volume := by
      intro m
      have h1 : (fun u : ℝ => Real.exp (-u) * genLaguerre b 0 u * u ^ m) =
          fun u => ∑ r ∈ Finset.range (b + 1),
            ((-1 : ℝ) ^ r * (Nat.choose b r : ℝ) / (r.factorial : ℝ)) *
              (u ^ (r + m) * Real.exp (-u)) := by
        funext u
        rw [genLaguerre_zero_eq b, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]
        ring
      rw [h1]
      exact integrable_finsetSum _ fun r _ => (integrableOn_pow_mul_exp_neg (r + m)).const_mul _
    rw [hfun, integral_finsetSum _ (fun m _ => (hint m).const_mul _)]
    simp_rw [integral_const_mul]
    by_cases hEq : a = b
    · subst hEq
      rw [if_pos rfl, Finset.sum_range_succ]
      have hzero : ∑ m ∈ Finset.range a,
          ((-1 : ℝ) ^ m * (Nat.choose a m : ℝ) / (m.factorial : ℝ)) *
            (∫ u in Ioi (0 : ℝ), Real.exp (-u) * genLaguerre a 0 u * u ^ m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [(integral_exp_neg_laguerre_mul_pow a m).1 (Finset.mem_range.mp hm), mul_zero]
      rw [hzero, zero_add, (integral_exp_neg_laguerre_mul_pow a a).2 rfl, Nat.choose_self,
        Nat.cast_one, mul_one]
      have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp [hfac]
      rw [sq]
      exact hsq
    · rw [if_neg hEq]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hlt : m < b := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        (lt_of_le_of_ne hab hEq)
      rw [(integral_exp_neg_laguerre_mul_pow b m).1 hlt, mul_zero]
  rcases le_total j k with hjk | hkj
  · exact hle j k hjk
  · have hcomm : (fun u : ℝ => Real.exp (-u) * genLaguerre j 0 u * genLaguerre k 0 u) =
        fun u => Real.exp (-u) * genLaguerre k 0 u * genLaguerre j 0 u := by
      funext u; ring
    rw [hcomm, hle k j hkj]
    by_cases h : j = k
    · simp [h]
    · simp [h, Ne.symm h]

private lemma integral_exp_neg_Q_sq (p : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (Q p u) ^ 2 = ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) := by
  let c : ℕ → ℝ := fun j => if j = p + 1 then (p + 1 : ℝ) else if j = p then (p : ℝ) else -1
  have hQ_lin : ∀ u, Q p u = ∑ j ∈ Finset.range (p + 2), c j * genLaguerre j 0 u := by
    intro u
    rw [Q_eq_telescoped, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range p, c j * genLaguerre j 0 u =
        -(∑ j ∈ Finset.range p, genLaguerre j 0 u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      have h1 : j ≠ p + 1 := by omega
      have h2 : j ≠ p := by omega
      simp [c, h1, h2]
    rw [hsum]
    simp [c]
    ring
  have hfun : (fun u : ℝ => Real.exp (-u) * (Q p u) ^ 2) =
      fun u => ∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (p + 2),
        (c j * c l) * (Real.exp (-u) * genLaguerre j 0 u * genLaguerre l 0 u) := by
    funext u
    rw [hQ_lin u, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hfun, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun l _ =>
    (integrableOn_exp_neg_laguerre_mul j l).const_mul _)]
  have hstep : ∀ j ∈ Finset.range (p + 2),
      (∫ u in Ioi (0 : ℝ), ∑ l ∈ Finset.range (p + 2),
        (c j * c l) * (Real.exp (-u) * genLaguerre j 0 u * genLaguerre l 0 u)) = c j ^ 2 := by
    intro j hj
    rw [integral_finsetSum _ (fun l _ => (integrableOn_exp_neg_laguerre_mul j l).const_mul _)]
    simp_rw [integral_const_mul, laguerre_orthonormal]
    simp [hj, sq]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range p, c j ^ 2 = (p : ℝ) := by
    have h1 : ∀ j ∈ Finset.range p, c j ^ 2 = 1 := by
      intro j hj
      have hj_lt : j < p := Finset.mem_range.mp hj
      have h1 : j ≠ p + 1 := by omega
      have h2 : j ≠ p := by omega
      simp [c, h1, h2]
    rw [Finset.sum_congr rfl h1]
    simp
  rw [hlow]
  have hp_ne : p ≠ p + 1 := by omega
  simp only [c, ↓reduceIte, hp_ne]
  ring

end LaguerreAlgebra

section RadialSubstitution

private noncomputable def f (p : ℕ) (r : ℝ) : ℝ :=
  r * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2)

private noncomputable def df (p : ℕ) (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2 / 2) * Q p (r ^ 2)

private lemma hasDerivAt_f (p : ℕ) (r : ℝ) :
    HasDerivAt (f p) (df p r) r := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hexp_arg : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-r) r :=
    ((hsq.neg).div_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
      (Real.exp (-r ^ 2 / 2) * (-r)) r := hexp_arg.exp
  have hL : HasDerivAt (fun x : ℝ => genLaguerre p 1 (x ^ 2))
      (genLaguerreDeriv p 1 (r ^ 2) * (2 * r)) r := by
    change HasDerivAt (genLaguerre p 1 ∘ fun x : ℝ => x ^ 2) _ r
    exact (hasDerivAt_genLaguerre p 1 (r ^ 2)).comp r hsq
  have hprod1 : HasDerivAt (fun x : ℝ => x * Real.exp (-x ^ 2 / 2))
      (1 * Real.exp (-r ^ 2 / 2) + r * (Real.exp (-r ^ 2 / 2) * (-r))) r :=
    (hasDerivAt_id r).mul hexp
  have hprod2 := hprod1.mul hL
  exact hprod2.congr_deriv (by unfold df Q; ring)

private lemma integral_r_mul_df_sq (p : ℕ) :
    ∫ r in Ioi (0 : ℝ), r * (df p r) ^ 2 = ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2 := by
  have hsub : (∫ r in Ioi (0 : ℝ), r * (df p r) ^ 2) =
      (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (Q p u) ^ 2 := by
    have hcomp := integral_comp_rpow_Ioi
      (fun r : ℝ => r * Real.exp (-r ^ 2) * (Q p (r ^ 2)) ^ 2) (p := (1 / 2 : ℝ)) (by norm_num)
    have h1 : (∫ r in Ioi (0 : ℝ), r * (df p r) ^ 2) =
        ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2) * (Q p (r ^ 2)) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      unfold df
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-r ^ 2 / 2) = -r ^ 2 by push_cast; ring]
      ring
    rw [h1, ← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have hsq : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
      norm_num
    have hpow : u ^ ((1 / 2 : ℝ) - 1) * u ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hu]
      norm_num
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hsq, smul_eq_mul]
    calc (1 / 2 : ℝ) * u ^ ((1 / 2 : ℝ) - 1) * (u ^ (1 / 2 : ℝ) * Real.exp (-u) * Q p u ^ 2)
        = (1 / 2 : ℝ) * (u ^ ((1 / 2 : ℝ) - 1) * u ^ (1 / 2 : ℝ)) * (Real.exp (-u) * Q p u ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-u) * Q p u ^ 2) := by rw [hpow, mul_one]
  rw [hsub, integral_exp_neg_Q_sq p]
  ring

end RadialSubstitution

section PlancherelAndBessel

private lemma fourier_L2_ae_eq_L1 {h : ℂ → ℂ}
    (h1 : Integrable h volume) (h2 : MemLp h 2 volume) :
    ((𝓕 (h2.toLp h) : Lp ℂ 2 (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume] 𝓕 h := by
  let f2 : Lp ℂ 2 (volume : Measure ℂ) := h2.toLp h
  let F2 : Lp ℂ 2 (volume : Measure ℂ) := 𝓕 f2
  have hF1_cont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F2).locallyIntegrable one_le_two) hF1_cont.locallyIntegrable
    fun φ hφ_diff hφ_supp => ?_
  let ψ : 𝓢(ℂ, ℂ) := (hφ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ_diff)
  have hψ_apply : ∀ w : ℂ, ψ w = (φ w : ℂ) := fun _ => rfl
  have hLHS : ∫ w : ℂ, φ w • (F2 : ℂ → ℂ) w = (F2 : 𝓢'(ℂ, ℂ)) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hψ_apply, Complex.real_smul, smul_eq_mul]
  have hTD : (F2 : 𝓢'(ℂ, ℂ)) ψ = (f2 : 𝓢'(ℂ, ℂ)) (𝓕 ψ) := by
    have hEq : (F2 : 𝓢'(ℂ, ℂ)) = 𝓕 (f2 : 𝓢'(ℂ, ℂ)) :=
      (Lp.fourier_toTemperedDistribution_eq f2).symm
    rw [hEq]
    rfl
  have hRHS1 : (f2 : 𝓢'(ℂ, ℂ)) (𝓕 ψ) = ∫ z : ℂ, (𝓕 (ψ : ℂ → ℂ)) z • h z := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with z hz
    rw [hz]
    rfl
  have hflip : ∫ z : ℂ, (𝓕 (ψ : ℂ → ℂ)) z • h z = ∫ w : ℂ, ψ w • (𝓕 h) w := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℂ) Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (ψ.integrable (μ := volume)) h1
    have hLflip : (innerₗ ℂ).flip = innerₗ ℂ := by
      ext u v
      exact real_inner_comm u v
    rw [hLflip] at h
    exact h
  rw [hLHS, hTD, hRHS1, hflip]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [hψ_apply, Complex.real_smul, smul_eq_mul]

private lemma integral_norm_sq_fourier_eq {h : ℂ → ℂ}
    (h1 : Integrable h volume) (h2 : MemLp h 2 volume) :
    Integrable (fun w : ℂ => ‖(𝓕 h) w‖ ^ 2) volume ∧
    ∫ w : ℂ, ‖(𝓕 h) w‖ ^ 2 = ∫ z : ℂ, ‖h z‖ ^ 2 := by
  let f2 : Lp ℂ 2 (volume : Measure ℂ) := h2.toLp h
  let F2 : Lp ℂ 2 (volume : Measure ℂ) := 𝓕 f2
  have hnorm_eq : ‖F2‖ = ‖f2‖ := Lp.norm_fourier_eq f2
  have hae : (F2 : ℂ → ℂ) =ᵐ[volume] 𝓕 h := fourier_L2_ae_eq_L1 h1 h2
  have hnorm_sq_eq : ∀ (u : Lp ℂ 2 (volume : Measure ℂ)),
      ‖u‖ ^ 2 = ∫ z : ℂ, ‖(u : ℂ → ℂ) z‖ ^ 2 := by
    intro u
    have hu := Lp.memLp u
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have hsq : ((∫⁻ z : ℂ, ‖(u : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))).toReal ^ 2 =
        (∫⁻ z : ℂ, ‖(u : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.toReal_ofNat, hsq]
    have hint_sq : Integrable (fun z : ℂ => ‖(u : ℂ → ℂ) z‖ ^ 2) volume :=
      hu.norm.integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => sq_nonneg _)
      hint_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨(Lp.memLp F2).norm.integrable_sq.congr (hae.mono fun w hw => by dsimp only; rw [hw]), ?_⟩
  calc ∫ w : ℂ, ‖(𝓕 h) w‖ ^ 2
      = ∫ w : ℂ, ‖(F2 : ℂ → ℂ) w‖ ^ 2 :=
        integral_congr_ae (hae.symm.mono fun w hw => by dsimp only; rw [hw])
    _ = ‖F2‖ ^ 2 := (hnorm_sq_eq F2).symm
    _ = ‖f2‖ ^ 2 := by rw [hnorm_eq]
    _ = ∫ z : ℂ, ‖(f2 : ℂ → ℂ) z‖ ^ 2 := hnorm_sq_eq f2
    _ = ∫ z : ℂ, ‖h z‖ ^ 2 :=
        integral_congr_ae (h2.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])

private lemma integral_Ioo_fourierChar_cos (a φ : ℝ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ) =
      ((2 * Real.pi * besselJ0 (2 * Real.pi * a) : ℝ) : ℂ) := by
  have hper : Function.Periodic
      (fun θ : ℝ => (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ)) (2 * Real.pi) := by
    intro θ
    have hcos : Real.cos (θ + 2 * Real.pi - φ) = Real.cos (θ - φ) := by
      rw [show θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi by ring]
      exact Real.cos_add_two_pi (θ - φ)
    simp only [hcos]
  have h1 : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi, (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have h2 : (∫ θ in (-Real.pi)..Real.pi,
      (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ)) =
      ∫ θ in (φ - Real.pi / 2)..(φ - Real.pi / 2 + 2 * Real.pi),
        (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ) := by
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) (φ - Real.pi / 2)
    have hring : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hring] at hshift
    exact hshift
  have h3 : (∫ θ in (φ - Real.pi / 2)..(φ - Real.pi / 2 + 2 * Real.pi),
      (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.fourierChar (-(a * Real.sin θ)) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ => (Real.fourierChar (-(a * Real.cos (θ - φ))) : ℂ)) (φ - Real.pi / 2)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [zero_add, add_comm (2 * Real.pi)] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcos : Real.cos (θ + (φ - Real.pi / 2) - φ) = Real.sin θ := by
      rw [show θ + (φ - Real.pi / 2) - φ = θ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rw [hcos]
  have h4 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.fourierChar (-(a * Real.sin θ)) : ℂ)) =
      (((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * Real.pi * a * Real.sin θ)) : ℝ) : ℂ) -
      Complex.I * (((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * Real.pi * a * Real.sin θ)) : ℝ) : ℂ) := by
    have hfun : (fun θ : ℝ => (Real.fourierChar (-(a * Real.sin θ)) : ℂ)) =
        fun θ => ((Real.cos (2 * Real.pi * a * Real.sin θ) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (2 * Real.pi * a * Real.sin θ) : ℝ) : ℂ) := by
      funext θ
      rw [Real.fourierChar_apply]
      have harg : (2 * Real.pi * -(a * Real.sin θ) : ℝ) = -(2 * Real.pi * a * Real.sin θ) := by ring
      rw [show (↑(2 * Real.pi * -(a * Real.sin θ)) * Complex.I) =
          ↑(-(2 * Real.pi * a * Real.sin θ)) * Complex.I by rw [harg],
        Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin)))).intervalIntegrable _ _
  have hsin_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * Real.pi * a * Real.sin θ) = 0 := by
    have hcont : Continuous (fun θ : ℝ => Real.sin (2 * Real.pi * a * Real.sin θ)) :=
      Real.continuous_sin.comp (continuous_const.mul Real.continuous_sin)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))]
    have hsecond : ∫ θ in Real.pi..(2 * Real.pi), Real.sin (2 * Real.pi * a * Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, Real.sin (2 * Real.pi * a * Real.sin θ)) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => Real.sin (2 * Real.pi * a * Real.sin θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi)
      rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.sin_add_pi, mul_neg, Real.sin_neg]
    rw [hsecond, add_neg_cancel]
  rw [h1, h2, h3, h4, hsin_zero]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  unfold besselJ0
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hpi]

private lemma integrable_complex_pow_mul_exp (m : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : ℂ => ‖z‖ ^ m * Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hint := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (m : ℝ)) (b := b)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]) hb
  have heq : (fun z : ℂ => ‖z‖ ^ m * Real.exp (-b * ‖z‖ ^ 2)) =
      fun z : ℂ => ‖z‖ ^ (m : ℝ) * Real.exp (-b * ‖z‖ ^ (2 : ℝ)) := by
    funext z
    simp [Real.rpow_natCast]
  rw [heq]
  by_contra hni
  rw [integral_undef hni] at hint
  have hgam : 0 < Real.Gamma (((m : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpos : 0 < 2 * Real.pi / 2 * b ^ (-((m : ℝ) + 2) / 2) * Real.Gamma (((m : ℝ) + 2) / 2) := by
    positivity
  linarith

private lemma integrable_poly_exp_complex (P : ℕ → ℝ) (N : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : ℂ => (∑ m ∈ Finset.range N, P m * ‖z‖ ^ m) * Real.exp (-b * ‖z‖ ^ 2))
      volume := by
  have hfun : (fun z : ℂ => (∑ m ∈ Finset.range N, P m * ‖z‖ ^ m) * Real.exp (-b * ‖z‖ ^ 2)) =
      fun z => ∑ m ∈ Finset.range N, P m * (‖z‖ ^ m * Real.exp (-b * ‖z‖ ^ 2)) := by
    funext z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hfun]
  exact integrable_finsetSum _ fun m _ => (integrable_complex_pow_mul_exp m b hb).const_mul _

private lemma integrable_f_norm (p : ℕ) :
    Integrable (fun z : ℂ => f p ‖z‖) volume := by
  have hfun : (fun z : ℂ => f p ‖z‖) =
      fun z => ∑ k ∈ Finset.range (p + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (p + 1) (p - k) : ℝ) / (k.factorial : ℝ)) *
          (‖z‖ ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
    funext z
    unfold f genLaguerre
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, pow_succ']
    ring
  rw [hfun]
  exact integrable_finsetSum _ fun k _ =>
    (integrable_complex_pow_mul_exp (2 * k + 1) (1 / 2) (by norm_num)).const_mul _

private lemma integrable_df_norm (p : ℕ) :
    Integrable (fun z : ℂ => |df p ‖z‖|) volume := by
  have hle : ∀ z : ℂ, |df p ‖z‖| ≤
      (∑ k ∈ Finset.range (p + 2),
        ((p + 2 : ℝ) * (Nat.choose (p + 1) k : ℝ) +
          (p + 1 : ℝ) * (Nat.choose p k : ℝ) +
          ∑ j ∈ Finset.range p, (Nat.choose j k : ℝ)) / (k.factorial : ℝ) *
          ‖z‖ ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    intro z
    unfold df
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show -‖z‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖z‖ ^ 2 by ring,
      mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Q_eq_telescoped]
    have hL : ∀ n ≤ p + 1, |genLaguerre n 0 (‖z‖ ^ 2)| ≤
        ∑ k ∈ Finset.range (p + 2), (Nat.choose n k : ℝ) / (k.factorial : ℝ) * ‖z‖ ^ (2 * k) := by
      intro n hn
      rw [genLaguerre_zero_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
        (fun _ _ _ => abs_nonneg _)).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (sq_nonneg _) _),
        abs_of_nonneg (Nat.cast_nonneg _), ← pow_mul]
      ring_nf
      exact le_rfl
    calc |(p + 1 : ℝ) * genLaguerre (p + 1) 0 (‖z‖ ^ 2) + (p : ℝ) * genLaguerre p 0 (‖z‖ ^ 2) -
            ∑ j ∈ Finset.range p, genLaguerre j 0 (‖z‖ ^ 2)|
        ≤ |(p + 1 : ℝ) * genLaguerre (p + 1) 0 (‖z‖ ^ 2)| + |(p : ℝ) * genLaguerre p 0 (‖z‖ ^ 2)| +
            |∑ j ∈ Finset.range p, genLaguerre j 0 (‖z‖ ^ 2)| := by
          have h1 := abs_sub ((p + 1 : ℝ) * genLaguerre (p + 1) 0 (‖z‖ ^ 2) +
            (p : ℝ) * genLaguerre p 0 (‖z‖ ^ 2)) (∑ j ∈ Finset.range p, genLaguerre j 0 (‖z‖ ^ 2))
          have h2 := abs_add_le ((p + 1 : ℝ) * genLaguerre (p + 1) 0 (‖z‖ ^ 2))
            ((p : ℝ) * genLaguerre p 0 (‖z‖ ^ 2))
          linarith
      _ ≤ (p + 2 : ℝ) * |genLaguerre (p + 1) 0 (‖z‖ ^ 2)| +
            (p + 1 : ℝ) * |genLaguerre p 0 (‖z‖ ^ 2)| +
            ∑ j ∈ Finset.range p, |genLaguerre j 0 (‖z‖ ^ 2)| := by
          have habs1 : |(p + 1 : ℝ) * genLaguerre (p + 1) 0 (‖z‖ ^ 2)| =
              (p + 1 : ℝ) * |genLaguerre (p + 1) 0 (‖z‖ ^ 2)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p + 1)]
          have habs2 : |(p : ℝ) * genLaguerre p 0 (‖z‖ ^ 2)| =
              (p : ℝ) * |genLaguerre p 0 (‖z‖ ^ 2)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
          rw [habs1, habs2]
          gcongr
          · linarith
          · linarith
          · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (p + 2 : ℝ) * (∑ k ∈ Finset.range (p + 2),
              (Nat.choose (p + 1) k : ℝ) / (k.factorial : ℝ) * ‖z‖ ^ (2 * k)) +
            (p + 1 : ℝ) * (∑ k ∈ Finset.range (p + 2),
              (Nat.choose p k : ℝ) / (k.factorial : ℝ) * ‖z‖ ^ (2 * k)) +
            ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range (p + 2),
              (Nat.choose j k : ℝ) / (k.factorial : ℝ) * ‖z‖ ^ (2 * k) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hL (p + 1) le_rfl) (by positivity)
          · exact mul_le_mul_of_nonneg_left (hL p (Nat.le_succ p)) (by positivity)
          · exact Finset.sum_le_sum fun j hj =>
              hL j (by have := Finset.mem_range.mp hj; omega)
      _ = ∑ k ∈ Finset.range (p + 2),
            ((p + 2 : ℝ) * (Nat.choose (p + 1) k : ℝ) +
              (p + 1 : ℝ) * (Nat.choose p k : ℝ) +
              ∑ j ∈ Finset.range p, (Nat.choose j k : ℝ)) / (k.factorial : ℝ) *
              ‖z‖ ^ (2 * k) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_div]
          ring
  have hdom : Integrable (fun z : ℂ =>
      (∑ k ∈ Finset.range (p + 2),
        ((p + 2 : ℝ) * (Nat.choose (p + 1) k : ℝ) +
          (p + 1 : ℝ) * (Nat.choose p k : ℝ) +
          ∑ j ∈ Finset.range p, (Nat.choose j k : ℝ)) / (k.factorial : ℝ) *
          ‖z‖ ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) volume := by
    have hfun : (fun z : ℂ =>
        (∑ k ∈ Finset.range (p + 2),
          ((p + 2 : ℝ) * (Nat.choose (p + 1) k : ℝ) +
            (p + 1 : ℝ) * (Nat.choose p k : ℝ) +
            ∑ j ∈ Finset.range p, (Nat.choose j k : ℝ)) / (k.factorial : ℝ) *
            ‖z‖ ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) =
        fun z => ∑ k ∈ Finset.range (p + 2),
          (((p + 2 : ℝ) * (Nat.choose (p + 1) k : ℝ) +
            (p + 1 : ℝ) * (Nat.choose p k : ℝ) +
            ∑ j ∈ Finset.range p, (Nat.choose j k : ℝ)) / (k.factorial : ℝ)) *
            (‖z‖ ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) := by
      funext z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ =>
      (integrable_complex_pow_mul_exp (2 * k) (1 / 2) (by norm_num)).const_mul _
  have hcont : Continuous (fun z : ℂ => |df p ‖z‖|) := by
    refine continuous_abs.comp ?_
    unfold df Q genLaguerre genLaguerreDeriv
    fun_prop
  exact hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_abs]
    exact hle z)

private lemma integrable_df_norm_sq (p : ℕ) :
    Integrable (fun z : ℂ => (df p ‖z‖) ^ 2) volume := by
  let c : ℕ → ℝ := fun j => if j = p + 1 then (p + 1 : ℝ) else if j = p then (p : ℝ) else -1
  have hQ_lin : ∀ u, Q p u = ∑ j ∈ Finset.range (p + 2), c j * genLaguerre j 0 u := by
    intro u
    rw [Q_eq_telescoped, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range p, c j * genLaguerre j 0 u =
        -(∑ j ∈ Finset.range p, genLaguerre j 0 u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      have h1 : j ≠ p + 1 := by omega
      have h2 : j ≠ p := by omega
      simp [c, h1, h2]
    rw [hsum]
    simp [c]
    ring
  have hfun : (fun z : ℂ => (df p ‖z‖) ^ 2) =
      fun z => ∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (p + 2),
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (l + 1),
          (c j * c l * ((-1 : ℝ) ^ a * (Nat.choose j a : ℝ) / (a.factorial : ℝ)) *
            ((-1 : ℝ) ^ b * (Nat.choose l b : ℝ) / (b.factorial : ℝ))) *
            (‖z‖ ^ (2 * (a + b)) * Real.exp (-1 * ‖z‖ ^ 2)) := by
    funext z
    unfold df
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-‖z‖ ^ 2 / 2) = -1 * ‖z‖ ^ 2 by push_cast; ring,
      hQ_lin (‖z‖ ^ 2), pow_two (∑ j ∈ Finset.range (p + 2), _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [genLaguerre_zero_eq j, genLaguerre_zero_eq l]
    have hmul : ∀ (A B : ℕ → ℝ) (E : ℝ),
        E * (c j * (∑ a ∈ Finset.range (j + 1), A a) * (c l * ∑ b ∈ Finset.range (l + 1), B b)) =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (l + 1), E * (c j * A a * (c l * B b)) := by
      intro A B E
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  rw [hfun]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_complex_pow_mul_exp (2 * (a + b)) 1 one_pos).const_mul _

private noncomputable def g (p : ℕ) (z : ℂ) : ℂ := ((f p ‖z‖ : ℝ) : ℂ)

private noncomputable def psi (p : ℕ) (q : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ),
    besselJ0 (q * r) * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2

private lemma fourier_g_eq (p : ℕ) (w : ℂ) :
    (𝓕 (g p)) w = ((2 * Real.pi * psi p (2 * Real.pi * ‖w‖) : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hint_prod :
      IntegrableOn (fun q : ℝ × ℝ =>
        q.1 • (Real.fourierChar (-⟪Complex.polarCoord.symm q, w⟫) •
          g p (Complex.polarCoord.symm q)))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hnorm : Integrable (fun z : ℂ => ‖Real.fourierChar (-⟪z, w⟫) • g p z‖) volume := by
      have heq : (fun z : ℂ => ‖Real.fourierChar (-⟪z, w⟫) • g p z‖) =
          fun z => |f p ‖z‖| := by
        funext z
        simp [g, Circle.norm_smul]
      rw [heq]
      exact (integrable_f_norm p).abs
    have hf_int : Integrable (fun z : ℂ => Real.fourierChar (-⟪z, w⟫) • g p z) volume := by
      rw [Real.fourierIntegral_convergent_iff]
      exact (integrable_f_norm p).ofReal
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × ℝ => q.1 • (Real.fourierChar (-⟪Complex.polarCoord.symm q, w⟫) •
          g p (Complex.polarCoord.symm q)))
        (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
      have hcont : Continuous (fun q : ℝ × ℝ =>
          q.1 • (Real.fourierChar (-⟪Complex.polarCoord.symm q, w⟫) •
            g p (Complex.polarCoord.symm q))) := by
        have hpc : Continuous (fun q : ℝ × ℝ => Complex.polarCoord.symm q) := by
          simp_rw [Complex.polarCoord_symm_apply]
          fun_prop
        have hfc : Continuous (fun q : ℝ × ℝ => Real.fourierChar (-⟪Complex.polarCoord.symm q, w⟫)) :=
          Real.continuous_fourierChar.comp (Continuous.neg ((innerSL ℝ).continuous₂.comp
            (hpc.prodMk continuous_const)))
        have hgc : Continuous (fun q : ℝ × ℝ => g p (Complex.polarCoord.symm q)) := by
          unfold g f genLaguerre
          refine Complex.continuous_ofReal.comp ?_
          have hn : Continuous (fun q : ℝ × ℝ => ‖Complex.polarCoord.symm q‖) :=
            continuous_norm.comp hpc
          fun_prop
        exact continuous_fst.smul (hfc.smul hgc)
      exact hcont.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hlin := Complex.lintegral_comp_polarCoord_symm
      (fun z : ℂ => ENNReal.ofReal ‖Real.fourierChar (-⟪z, w⟫) • g p z‖)
    rw [polarCoord_target] at hlin
    have hlt : ∫⁻ z : ℂ, ENNReal.ofReal ‖Real.fourierChar (-⟪z, w⟫) • g p z‖ ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_norm _).mp hf_int.hasFiniteIntegral
    rw [← hlin] at hlt
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq.1, smul_eq_mul,
      ENNReal.ofReal_mul (le_of_lt hq.1)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (-Real.pi) Real.pi,
        r • (Real.fourierChar (-⟪Complex.polarCoord.symm (r, θ), w⟫) •
          g p (Complex.polarCoord.symm (r, θ)))) =
      ((2 * Real.pi * (besselJ0 (2 * Real.pi * ‖w‖ * r) * Real.exp (-r ^ 2 / 2) *
        genLaguerre p 1 (r ^ 2) * r ^ 2) : ℝ) : ℂ) := by
    intro r hr
    have h1 : ∀ θ : ℝ,
        r • (Real.fourierChar (-⟪Complex.polarCoord.symm (r, θ), w⟫) •
          g p (Complex.polarCoord.symm (r, θ))) =
        ((r * f p r : ℝ) : ℂ) *
          (Real.fourierChar (-(‖w‖ * r * Real.cos (θ - Complex.arg w))) : ℂ) := by
      intro θ
      unfold g
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      have hdot : ⟪Complex.polarCoord.symm (r, θ), w⟫ =
          ‖w‖ * r * Real.cos (θ - Complex.arg w) := by
        rw [Complex.polarCoord_symm_apply, Complex.inner]
        have hw : w = ‖w‖ * (Real.cos (Complex.arg w) + Real.sin (Complex.arg w) * Complex.I) := by
          simp [Complex.norm_mul_cos_add_sin_mul_I]
        conv_lhs => rw [hw]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]
        rw [Real.cos_sub]
        ring
      rw [hdot, Circle.smul_def, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    simp_rw [h1]
    rw [integral_const_mul, integral_Ioo_fourierChar_cos (‖w‖ * r) (Complex.arg w),
      ← Complex.ofReal_mul]
    congr 1
    unfold f
    have harg : 2 * Real.pi * (‖w‖ * r) = 2 * Real.pi * ‖w‖ * r := by ring
    rw [harg]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hpull : (∫ r in Ioi (0 : ℝ),
      ((2 * Real.pi * (besselJ0 (2 * Real.pi * ‖w‖ * r) * Real.exp (-r ^ 2 / 2) *
        genLaguerre p 1 (r ^ 2) * r ^ 2) : ℝ) : ℂ)) =
      (((∫ r in Ioi (0 : ℝ), 2 * Real.pi * (besselJ0 (2 * Real.pi * ‖w‖ * r) *
        Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hpull, integral_const_mul]
  rfl

end PlancherelAndBessel

section LineIBPAndMain

private noncomputable def gx (p : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((z.re / ‖z‖ * df p ‖z‖ : ℝ) : ℂ)

private noncomputable def gy (p : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ((z.im / ‖z‖ * df p ‖z‖ : ℝ) : ℂ)

private lemma norm_gx_le (p : ℕ) (z : ℂ) : ‖gx p z‖ ≤ |df p ‖z‖| := by
  unfold gx
  split_ifs with hz
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
    have hre : |z.re| / ‖z‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hz)).mpr (Complex.abs_re_le_norm z)
    calc |z.re| / ‖z‖ * |df p ‖z‖| ≤ 1 * |df p ‖z‖| :=
          mul_le_mul_of_nonneg_right hre (abs_nonneg _)
      _ = |df p ‖z‖| := one_mul _

private lemma norm_gy_le (p : ℕ) (z : ℂ) : ‖gy p z‖ ≤ |df p ‖z‖| := by
  unfold gy
  split_ifs with hz
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
    have him : |z.im| / ‖z‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hz)).mpr (Complex.abs_im_le_norm z)
    calc |z.im| / ‖z‖ * |df p ‖z‖| ≤ 1 * |df p ‖z‖| :=
          mul_le_mul_of_nonneg_right him (abs_nonneg _)
      _ = |df p ‖z‖| := one_mul _

private lemma measurable_gx (p : ℕ) : Measurable (gx p) := by
  unfold gx
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Complex.continuous_ofReal.measurable.comp ?_
  have hdf : Continuous (fun z : ℂ => df p ‖z‖) := by
    unfold df Q genLaguerre genLaguerreDeriv
    fun_prop
  exact (Complex.continuous_re.measurable.div continuous_norm.measurable).mul hdf.measurable

private lemma measurable_gy (p : ℕ) : Measurable (gy p) := by
  unfold gy
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Complex.continuous_ofReal.measurable.comp ?_
  have hdf : Continuous (fun z : ℂ => df p ‖z‖) := by
    unfold df Q genLaguerre genLaguerreDeriv
    fun_prop
  exact (Complex.continuous_im.measurable.div continuous_norm.measurable).mul hdf.measurable

private lemma integrable_gx (p : ℕ) : Integrable (gx p) volume :=
  (integrable_df_norm p).mono' (measurable_gx p).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_gx_le p))

private lemma integrable_gy (p : ℕ) : Integrable (gy p) volume :=
  (integrable_df_norm p).mono' (measurable_gy p).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_gy_le p))

private lemma memLp_gx (p : ℕ) : MemLp (gx p) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_gx p).aestronglyMeasurable]
  refine (integrable_df_norm_sq p).mono'
    ((measurable_gx p).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (df p ‖z‖)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gx_le p z) 2

private lemma memLp_gy (p : ℕ) : MemLp (gy p) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_gy p).aestronglyMeasurable]
  refine (integrable_df_norm_sq p).mono'
    ((measurable_gy p).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (df p ‖z‖)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gy_le p z) 2

private lemma tendsto_f_norm_line (p : ℕ) (y : ℝ) :
    Tendsto (fun x : ℝ => f p ‖(x : ℂ) + (y : ℂ) * Complex.I‖) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => f p ‖(x : ℂ) + (y : ℂ) * Complex.I‖) atBot (𝓝 0) := by
  have htend_f : Tendsto (f p) atTop (𝓝 0) := by
    have hfun : f p = fun r => ∑ k ∈ Finset.range (p + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (p + 1) (p - k) : ℝ) / (k.factorial : ℝ)) *
          (r ^ (2 * k + 1) * Real.exp (-r ^ 2 / 2)) := by
      funext r
      unfold f genLaguerre
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, pow_succ']
      ring
    rw [hfun]
    have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range (p + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hpow : Tendsto (fun r : ℝ => r ^ (2 * k + 1) * Real.exp (-r ^ 2 / 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r : ℝ => (r ^ 2) ^ (k + 1) * Real.exp (-r ^ 2 / 2))
        ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← pow_mul]
        exact pow_le_pow_right₀ hr (by omega)
      · have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
          ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).comp
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
        have h2 := h1.const_mul ((2 : ℝ) ^ (k + 1))
        simp only [mul_zero] at h2
        refine h2.congr fun r => ?_
        simp only [Function.comp_apply, id_eq, div_pow, neg_div]
        have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        field_simp [h2ne]
    simpa using hpow.const_mul _
  have hnorm_top : Tendsto (fun x : ℝ => ‖(x : ℂ) + (y : ℂ) * Complex.I‖) atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    calc x ≤ |x| := le_abs_self x
      _ = |((x : ℂ) + (y : ℂ) * Complex.I).re| := by simp
      _ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  have hnorm_bot : Tendsto (fun x : ℝ => ‖(x : ℂ) + (y : ℂ) * Complex.I‖) atBot atTop := by
    refine tendsto_atTop_mono (fun x => ?_) tendsto_neg_atBot_atTop
    calc -x ≤ |x| := neg_le_abs x
      _ = |((x : ℂ) + (y : ℂ) * Complex.I).re| := by simp
      _ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
  exact ⟨htend_f.comp hnorm_top, htend_f.comp hnorm_bot⟩

private lemma fourier_gx_eq (p : ℕ) (w : ℂ) :
    (𝓕 (gx p)) w = (2 * Real.pi * Complex.I * (w.re : ℂ)) * (𝓕 (g p)) w := by
  have hline : ∀ y : ℝ, y ≠ 0 →
      Integrable (fun x : ℝ =>
        (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
          gx p ((x : ℂ) + (y : ℂ) * Complex.I)) volume →
      Integrable (fun x : ℝ =>
        (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
          g p ((x : ℂ) + (y : ℂ) * Complex.I)) volume →
      (∫ x : ℝ, (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        gx p ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (2 * Real.pi * Complex.I * (w.re : ℂ)) *
        ∫ x : ℝ, (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
          g p ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro y hy hint_gx hint_g
    let F : ℝ → ℂ := fun x =>
      (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        g p ((x : ℂ) + (y : ℂ) * Complex.I)
    let F' : ℝ → ℂ := fun x =>
      -(2 * Real.pi * Complex.I * (w.re : ℂ)) * F x +
        (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
          gx p ((x : ℂ) + (y : ℂ) * Complex.I)
    have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
      intro x
      have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
        exact hy this
      have hnorm_eq : ∀ t : ℝ, ‖(t : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (t ^ 2 + y ^ 2) := by
        intro t
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [sq]
      have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
      have hrad_deriv : HasDerivAt (fun t : ℝ => ‖(t : ℂ) + (y : ℂ) * Complex.I‖)
          (x / ‖(x : ℂ) + (y : ℂ) * Complex.I‖) x := by
        simp_rw [hnorm_eq]
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have h2 := h1.sqrt hpos.ne'
        convert h2 using 1
        ring
      have hg_deriv : HasDerivAt (fun t : ℝ => g p ((t : ℂ) + (y : ℂ) * Complex.I))
          (gx p ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
        have hreal : HasDerivAt (fun t : ℝ => f p ‖(t : ℂ) + (y : ℂ) * Complex.I‖)
            (df p ‖(x : ℂ) + (y : ℂ) * Complex.I‖ * (x / ‖(x : ℂ) + (y : ℂ) * Complex.I‖)) x :=
          (hasDerivAt_f p _).comp x hrad_deriv
        have hcomp : HasDerivAt (fun t : ℝ => ((f p ‖(t : ℂ) + (y : ℂ) * Complex.I‖ : ℝ) : ℂ))
            (((df p ‖(x : ℂ) + (y : ℂ) * Complex.I‖ *
              (x / ‖(x : ℂ) + (y : ℂ) * Complex.I‖) : ℝ) : ℂ)) x :=
          hreal.ofReal_comp
        refine hcomp.congr_deriv ?_
        unfold gx
        rw [if_neg hne]
        simp [mul_comm]
      have hchar_eq : ∀ t : ℝ,
          (Real.fourierChar (-⟪(t : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) =
          Complex.exp ((-2 * Real.pi * Complex.I * (w.re : ℂ)) * (t : ℂ) +
            (-2 * Real.pi * Complex.I * (w.im : ℂ) * (y : ℂ))) := by
        intro t
        rw [Real.fourierChar_apply]
        have hdot : ⟪(t : ℂ) + (y : ℂ) * Complex.I, w⟫ = t * w.re + y * w.im := by
          rw [Complex.inner]
          simp [mul_comm]
        rw [hdot]
        congr 1
        push_cast
        ring
      have hchar_deriv : HasDerivAt
          (fun t : ℝ => (Real.fourierChar (-⟪(t : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ))
          (-(2 * Real.pi * Complex.I * (w.re : ℂ)) *
            (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ)) x := by
        simp_rw [hchar_eq]
        have h1 : HasDerivAt (fun t : ℝ =>
            (-2 * Real.pi * Complex.I * (w.re : ℂ)) * (t : ℂ) +
              (-2 * Real.pi * Complex.I * (w.im : ℂ) * (y : ℂ)))
            ((-2 * Real.pi * Complex.I * (w.re : ℂ)) * 1) x := by
          exact ((hasDerivAt_id x).ofReal_comp.const_mul _).add_const _
        refine h1.cexp.congr_deriv ?_
        ring
      exact (hchar_deriv.mul hg_deriv).congr_deriv (by dsimp only [F, F']; ring)
    have hF'_int : Integrable F' volume :=
      (hint_g.const_mul _).add hint_gx
    have htend := tendsto_f_norm_line p y
    have hF_top : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ?_) (by simpa using htend.1.abs)
      dsimp only [F, g]
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun x => ?_) (by simpa using htend.2.abs)
      dsimp only [F, g]
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hzero : ∫ x : ℝ, F' x = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hderiv hF'_int hF_bot hF_top
    have hsplit : ∫ x : ℝ, F' x =
        -(2 * Real.pi * Complex.I * (w.re : ℂ)) * (∫ x : ℝ, F x) +
          ∫ x : ℝ, (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
            gx p ((x : ℂ) + (y : ℂ) * Complex.I) := by
      dsimp only [F']
      rw [integral_add (hint_g.const_mul _) hint_gx, integral_const_mul]
    rw [hsplit] at hzero
    linear_combination hzero
  have hint_gx_all : Integrable (fun q : ℝ × ℝ =>
      (Real.fourierChar (-⟪Complex.equivRealProdCLM.symm q, w⟫) : ℂ) *
        gx p (Complex.equivRealProdCLM.symm q)) volume := by
    have h1 : Integrable (fun z : ℂ => Real.fourierChar (-⟪z, w⟫) • gx p z) volume :=
      (Real.fourierIntegral_convergent_iff w).mpr (integrable_gx p)
    have h2 := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
    simp [Circle.smul_def, smul_eq_mul, Complex.measurableEquivRealProd]
  have hint_g_all : Integrable (fun q : ℝ × ℝ =>
      (Real.fourierChar (-⟪Complex.equivRealProdCLM.symm q, w⟫) : ℂ) *
        g p (Complex.equivRealProdCLM.symm q)) volume := by
    have h1 : Integrable (fun z : ℂ => Real.fourierChar (-⟪z, w⟫) • g p z) volume :=
      (Real.fourierIntegral_convergent_iff w).mpr (integrable_f_norm p).ofReal
    have h2 := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
    simp [Circle.smul_def, smul_eq_mul, Complex.measurableEquivRealProd]
  have hLHS : (𝓕 (gx p)) w = ∫ y : ℝ, ∫ x : ℝ,
      (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        gx p ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [Real.fourier_eq, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have heq_f : (fun q : ℝ × ℝ =>
        Real.fourierChar (-⟪Complex.measurableEquivRealProd.symm q, w⟫) •
          gx p (Complex.measurableEquivRealProd.symm q)) =
        fun q => (Real.fourierChar (-⟪Complex.equivRealProdCLM.symm q, w⟫) : ℂ) *
          gx p (Complex.equivRealProdCLM.symm q) := by
      funext q; simp [Circle.smul_def, smul_eq_mul, Complex.measurableEquivRealProd]
    rw [heq_f, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y =>
      integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp [Complex.equivRealProdCLM_symm_apply]
  have hRHS : (𝓕 (g p)) w = ∫ y : ℝ, ∫ x : ℝ,
      (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        g p ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [Real.fourier_eq, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have heq_f : (fun q : ℝ × ℝ =>
        Real.fourierChar (-⟪Complex.measurableEquivRealProd.symm q, w⟫) •
          g p (Complex.measurableEquivRealProd.symm q)) =
        fun q => (Real.fourierChar (-⟪Complex.equivRealProdCLM.symm q, w⟫) : ℂ) *
          g p (Complex.equivRealProdCLM.symm q) := by
      funext q; simp [Circle.smul_def, smul_eq_mul, Complex.measurableEquivRealProd]
    rw [heq_f, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y =>
      integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [hLHS, hRHS, ← integral_const_mul]
  have hae_gx : ∀ᵐ y : ℝ ∂volume, Integrable (fun x : ℝ =>
      (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        gx p ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have h := (hint_gx_all.swap).prod_right_ae
    filter_upwards [h] with y hy
    simpa [Function.swap, Complex.equivRealProdCLM_symm_apply] using hy
  have hae_g : ∀ᵐ y : ℝ ∂volume, Integrable (fun x : ℝ =>
      (Real.fourierChar (-⟪(x : ℂ) + (y : ℂ) * Complex.I, w⟫) : ℂ) *
        g p ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have h := (hint_g_all.swap).prod_right_ae
    filter_upwards [h] with y hy
    simpa [Function.swap, Complex.equivRealProdCLM_symm_apply] using hy
  have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  refine integral_congr_ae ?_
  filter_upwards [hae_ne, hae_gx, hae_g] with y hy h1 h2
  exact hline y hy h1 h2

private lemma fourier_gy_eq (p : ℕ) (w : ℂ) :
    (𝓕 (gy p)) w = (2 * Real.pi * Complex.I * (w.im : ℂ)) * (𝓕 (g p)) w := by
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => Complex.I * z
      invFun := fun z => -Complex.I * z
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun r z => by simp [Complex.real_smul]; ring
      left_inv := fun z => by simp [← mul_assoc]
      right_inv := fun z => by simp [← mul_assoc]
      norm_map' := fun z => by simp }
  have hgy_rot : gy p = fun z => gx p (rot.symm z) := by
    funext z
    unfold gy gx
    have hsymm : rot.symm z = -Complex.I * z := rfl
    rw [hsymm]
    have hzero : (-Complex.I * z = 0) ↔ (z = 0) := by simp
    by_cases hz : z = 0
    · simp [hz]
    · rw [if_neg hz, if_neg (hzero.not.mpr hz)]
      simp
  have hg_rot : g p = fun z => g p (rot.symm z) := by
    funext z
    unfold g
    have hsymm : rot.symm z = -Complex.I * z := rfl
    rw [hsymm]
    simp
  have h1 : (𝓕 (gy p)) w = (𝓕 (gx p)) (rot.symm w) := by
    rw [hgy_rot]
    exact Real.fourier_comp_linearIsometry rot.symm (gx p) w
  have h2 : (𝓕 (g p)) (rot.symm w) = (𝓕 (g p)) w := by
    conv_rhs => rw [hg_rot]
    exact (Real.fourier_comp_linearIsometry rot.symm (g p) w).symm
  rw [h1, fourier_gx_eq p (rot.symm w), h2]
  have hre : (rot.symm w).re = w.im := by
    change (-Complex.I * w).re = w.im
    simp
  rw [hre]

private theorem main_proof (p : ℕ) :
    ∫ q in Set.Ioi (0 : ℝ),
      q ^ 3 * (∫ r in Set.Ioi (0 : ℝ),
        besselJ0 (q * r) * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2) ^ 2 =
      ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2 := by
  obtain ⟨hfx_sq_int, hpx⟩ := integral_norm_sq_fourier_eq (integrable_gx p) (memLp_gx p)
  obtain ⟨hfy_sq_int, hpy⟩ := integral_norm_sq_fourier_eq (integrable_gy p) (memLp_gy p)
  have hsum_eq : (∫ w : ℂ, ‖(𝓕 (gx p)) w‖ ^ 2) + (∫ w : ℂ, ‖(𝓕 (gy p)) w‖ ^ 2) =
      (∫ z : ℂ, ‖gx p z‖ ^ 2) + (∫ z : ℂ, ‖gy p z‖ ^ 2) := by
    rw [hpx, hpy]
  rw [← integral_add hfx_sq_int hfy_sq_int,
    ← integral_add (memLp_gx p).norm.integrable_sq (memLp_gy p).norm.integrable_sq] at hsum_eq
  have hspatial : (∫ z : ℂ, (‖gx p z‖ ^ 2 + ‖gy p z‖ ^ 2)) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * (df p r) ^ 2 := by
    have hae : (fun z : ℂ => ‖gx p z‖ ^ 2 + ‖gy p z‖ ^ 2) =ᵐ[volume]
        fun z => (df p ‖z‖) ^ 2 := by
      have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with z hz
      unfold gx gy
      rw [if_neg hz, if_neg hz]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have hne0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      calc (z.re / ‖z‖ * df p ‖z‖) ^ 2 + (z.im / ‖z‖ * df p ‖z‖) ^ 2
          = ((z.re ^ 2 + z.im ^ 2) / ‖z‖ ^ 2) * (df p ‖z‖) ^ 2 := by field_simp [hne0]
        _ = (‖z‖ ^ 2 / ‖z‖ ^ 2) * (df p ‖z‖) ^ 2 := by rw [hnsq]
        _ = (df p ‖z‖) ^ 2 := by field_simp [hne0]
    rw [integral_congr_ae hae, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have hrad : (∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 • (df p ‖Complex.polarCoord.symm q‖) ^ 2) =
        (∫ r in Ioi (0 : ℝ), r * (df p r) ^ 2) * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1, smul_eq_mul, mul_one]
    rw [hrad, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hfreq : (∫ w : ℂ, (‖(𝓕 (gx p)) w‖ ^ 2 + ‖(𝓕 (gy p)) w‖ ^ 2)) =
      2 * Real.pi * ∫ q in Ioi (0 : ℝ), q ^ 3 * (psi p q) ^ 2 := by
    have hfun : (fun w : ℂ => ‖(𝓕 (gx p)) w‖ ^ 2 + ‖(𝓕 (gy p)) w‖ ^ 2) =
        fun w => (2 * Real.pi * ‖w‖) ^ 2 * (2 * Real.pi * psi p (2 * Real.pi * ‖w‖)) ^ 2 := by
      funext w
      rw [fourier_gx_eq, fourier_gy_eq, fourier_g_eq]
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, abs_two, mul_one]
      have hnsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      calc (2 * Real.pi * |w.re| * (2 * Real.pi * |psi p (2 * Real.pi * ‖w‖)|)) ^ 2 +
            (2 * Real.pi * |w.im| * (2 * Real.pi * |psi p (2 * Real.pi * ‖w‖)|)) ^ 2
          = (2 * Real.pi) ^ 2 * (w.re ^ 2 + w.im ^ 2) *
              (2 * Real.pi * psi p (2 * Real.pi * ‖w‖)) ^ 2 := by
            simp only [mul_pow, sq_abs]; ring
        _ = (2 * Real.pi * ‖w‖) ^ 2 * (2 * Real.pi * psi p (2 * Real.pi * ‖w‖)) ^ 2 := by
            rw [hnsq]; ring
    rw [hfun, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have hrad : (∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 • ((2 * Real.pi * ‖Complex.polarCoord.symm q‖) ^ 2 *
          (2 * Real.pi * psi p (2 * Real.pi * ‖Complex.polarCoord.symm q‖)) ^ 2)) =
        (∫ ρ in Ioi (0 : ℝ), ρ * (2 * Real.pi * ρ) ^ 2 *
          (2 * Real.pi * psi p (2 * Real.pi * ρ)) ^ 2) *
          ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      rw [Complex.norm_polarCoord_symm, abs_of_pos hq.1, smul_eq_mul, mul_one]
      ring
    rw [hrad, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    have hsub : (∫ ρ in Ioi (0 : ℝ), ρ * (2 * Real.pi * ρ) ^ 2 *
        (2 * Real.pi * psi p (2 * Real.pi * ρ)) ^ 2) =
        ∫ q in Ioi (0 : ℝ), q ^ 3 * (psi p q) ^ 2 := by
      have hscale := integral_comp_mul_left_Ioi
        (fun q : ℝ => q ^ 3 * (psi p q) ^ 2) (0 : ℝ) (b := 2 * Real.pi) (by positivity)
      rw [mul_zero, smul_eq_mul] at hscale
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hfun2 : (fun ρ : ℝ => ρ * (2 * Real.pi * ρ) ^ 2 *
          (2 * Real.pi * psi p (2 * Real.pi * ρ)) ^ 2) =
          fun ρ => (2 * Real.pi) * ((2 * Real.pi * ρ) ^ 3 * (psi p (2 * Real.pi * ρ)) ^ 2) := by
        funext ρ; ring
      rw [hfun2, integral_const_mul, hscale]
      field_simp [hpi]
    rw [hsub]
    ring
  rw [hfreq, hspatial, integral_r_mul_df_sq] at hsum_eq
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi hsum_eq

end LineIBPAndMain

end MO403616

theorem OMA.solution : type_of% @OMA.S_mo_403616.main :=
  MO403616.main_proof
