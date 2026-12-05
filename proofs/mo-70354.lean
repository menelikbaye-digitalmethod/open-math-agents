import OMAStatements.S_mo_70354

/-!
Proof. Three variables x, y, z, real scalars (the lemmas are written for the real or complex
scalars; the result uses the real case). Let m_0 = 1 and m_(n+1) = m_n (n+2)^(n+1), and let L be the linear
functional on one-variable polynomials with L(t^j) = m_j.

The space V consists of the polynomials P such that, for all a, b, c,
  P(a, b, c+1) - P(a, b, c) = L(P(t+a, b+1, c) - P(t+a, b, c)),
where the argument of L is a polynomial in t. V is a linear subspace. The condition for a translate
of P at (a, b, c) is the condition for P at the translated point, so V is translation invariant.
The polynomial z is not in V: its condition reads 1 = 0.

Let Q_n(x) = sum over j <= n of binom(n, j) m_j x^(n-j), so Q_n(a) = L((t+a)^n), and let
P_n = (y x^n + z Q_n(x)) / m_n. Both sides of the condition for P_n equal Q_n(a) / m_n, so P_n is
in V.

Convergence. Q_n(x) - m_n is a sum of terms with j < n, of norm at most m_(n-1) (1 + |x|)^n, and
m_n = m_(n-1) (n+1)^n. So |P_n(x, y, z) - z| <= (|y| + |z|) ((1 + |x|) / (n+1))^n, which tends to 0.
The sequence used is P_(n+1), n >= 0.
-/

open Filter
open scoped Topology

/-- The moments: `mom 0 = 1`, `mom (n + 1) = mom n * (n + 2) ^ (n + 1)`. -/
def mom : ℕ → ℕ
  | 0 => 1
  | n + 1 => mom n * (n + 2) ^ (n + 1)

theorem mom_pos (n : ℕ) : 0 < mom n := by
  induction n with
  | zero => simp [mom]
  | succ n ih => simp only [mom]; positivity

theorem mom_mono : Monotone mom := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [mom]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- The functional on one-variable polynomials with `L (X ^ j) = mom j`. -/
noncomputable def L (K : Type*) [RCLike K] : Polynomial K →ₗ[K] K :=
  Polynomial.lsum fun j => (mom j : K) • LinearMap.id

theorem L_monomial (K : Type*) [RCLike K] (j : ℕ) (c : K) :
    L K (Polynomial.monomial j c) = mom j * c := by
  simp [L, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

/-- Evaluation at the point `(a, b, c)`. -/
noncomputable def ev {K : Type*} [RCLike K] (a b c : K) : MvPolynomial (Fin 3) K →ₐ[K] K :=
  MvPolynomial.aeval ![a, b, c]

/-- Restriction to the line `t ↦ (t + a, b, c)`. -/
noncomputable def sl {K : Type*} [RCLike K] (a b c : K) :
    MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X + Polynomial.C a, Polynomial.C b, Polynomial.C c]

/-- The functional whose vanishing at all points defines the space. -/
noncomputable def lam {K : Type*} [RCLike K] (a b c : K) : MvPolynomial (Fin 3) K →ₗ[K] K :=
  (ev a b (c + 1)).toLinearMap - (ev a b c).toLinearMap -
    (L K) ∘ₗ ((sl a (b + 1) c).toLinearMap - (sl a b c).toLinearMap)

noncomputable def spaceV (K : Type*) [RCLike K] : Submodule K (MvPolynomial (Fin 3) K) :=
  ⨅ (a : K) (b : K) (c : K), LinearMap.ker (lam a b c)

theorem mem_spaceV {K : Type*} [RCLike K] (P : MvPolynomial (Fin 3) K) :
    P ∈ spaceV K ↔ ∀ a b c : K, ev a b (c + 1) P - ev a b c P =
      L K (sl a (b + 1) c P - sl a b c P) := by
  simp only [spaceV, Submodule.mem_iInf, LinearMap.mem_ker, lam, LinearMap.sub_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, sub_eq_zero]

theorem ev_translate {K : Type*} [RCLike K] (a b c : K) (v : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) :
    ev a b c (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i + MvPolynomial.C (v i)) P) =
      ev (a + v 0) (b + v 1) (c + v 2) P := by
  unfold ev
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

theorem sl_translate {K : Type*} [RCLike K] (a b c : K) (v : Fin 3 → K)
    (P : MvPolynomial (Fin 3) K) :
    sl a b c (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i + MvPolynomial.C (v i)) P) =
      sl (a + v 0) (b + v 1) (c + v 2) P := by
  unfold sl
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [add_assoc]

theorem spaceV_translate {K : Type*} [RCLike K] (v : Fin 3 → K) (P : MvPolynomial (Fin 3) K)
    (hP : P ∈ spaceV K) :
    MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i + MvPolynomial.C (v i)) P ∈ spaceV K := by
  rw [mem_spaceV] at hP ⊢
  intro a b c
  rw [ev_translate, ev_translate, sl_translate, sl_translate]
  have := hP (a + v 0) (b + v 1) (c + v 2)
  rw [add_right_comm c 1 (v 2), add_right_comm b 1 (v 1)]
  exact this

theorem z_notMem (K : Type*) [RCLike K] : (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ∉ spaceV K := by
  rw [mem_spaceV]
  intro h
  have := h 0 0 0
  simp [ev, sl] at this

theorem L_add_pow (K : Type*) [RCLike K] (a : K) (n : ℕ) :
    L K ((Polynomial.X + Polynomial.C a) ^ n) =
      ∑ j ∈ Finset.range (n + 1), (mom j : K) * (a ^ (n - j) * n.choose j) := by
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Polynomial.X : Polynomial K) ^ j * Polynomial.C a ^ (n - j) *
      (n.choose j : Polynomial K) = Polynomial.monomial j (a ^ (n - j) * n.choose j) := by
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial]
  rw [h, L_monomial]

/-- The polynomial `(y x^n + z Q_n(x)) / mom n`, with `Q_n(x) = ∑ j, choose n j * mom j * x^(n-j)`. -/
noncomputable def pseq (K : Type*) [RCLike K] (n : ℕ) : MvPolynomial (Fin 3) K :=
  MvPolynomial.C ((mom n : K)⁻¹) * (MvPolynomial.X 1 * MvPolynomial.X 0 ^ n +
    MvPolynomial.X 2 * ∑ j ∈ Finset.range (n + 1),
      MvPolynomial.C ((n.choose j : K) * mom j) * MvPolynomial.X 0 ^ (n - j))

theorem pseq_mem (K : Type*) [RCLike K] (n : ℕ) : pseq K n ∈ spaceV K := by
  rw [mem_spaceV]
  intro a b c
  have h1 : ∀ b c : K, ev a b c (pseq K n) = (mom n : K)⁻¹ * (b * a ^ n +
      c * ∑ j ∈ Finset.range (n + 1), ((n.choose j : K) * mom j) * a ^ (n - j)) := by
    intro b c
    simp [ev, pseq, map_sum]
  have h2 : sl a (b + 1) c (pseq K n) - sl a b c (pseq K n) =
      Polynomial.C ((mom n : K)⁻¹) * (Polynomial.X + Polynomial.C a) ^ n := by
    simp [sl, pseq, map_sum]
    ring
  rw [h1, h1, h2, Polynomial.C_mul', map_smul, smul_eq_mul, L_add_pow]
  have h3 : ∑ j ∈ Finset.range (n + 1), ((n.choose j : K) * mom j) * a ^ (n - j) =
      ∑ j ∈ Finset.range (n + 1), (mom j : K) * (a ^ (n - j) * n.choose j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  ring

theorem conv (K : Type*) [RCLike K] (x : Fin 3 → K) :
    Tendsto (fun N => MvPolynomial.eval x (pseq K (N + 1))) atTop (𝓝 (x 2)) := by
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = ‖x 0‖ := ⟨_, rfl⟩
  have hR : 0 ≤ R := hR_def ▸ norm_nonneg _
  have hb : ∀ N : ℕ, ‖MvPolynomial.eval x (pseq K (N + 1)) - x 2‖ ≤
      (‖x 1‖ + ‖x 2‖) * ((1 + R) / (N + 2)) ^ (N + 1) := by
    intro N
    obtain ⟨S, hS_def⟩ : ∃ S : K, S = ∑ j ∈ Finset.range (N + 1),
      (((N + 1).choose j : K) * mom j) * x 0 ^ (N + 1 - j) := ⟨_, rfl⟩
    have hm : (mom (N + 1) : K) ≠ 0 := by exact_mod_cast (mom_pos (N + 1)).ne'
    have e : MvPolynomial.eval x (pseq K (N + 1)) - x 2 =
        (mom (N + 1) : K)⁻¹ * (x 1 * x 0 ^ (N + 1) + x 2 * S) := by
      simp only [pseq, map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      rw [Finset.sum_range_succ, ← hS_def]
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
      field_simp
      ring
    have hS : ‖S‖ ≤ mom N * (1 + R) ^ (N + 1) := by
      rw [hS_def]
      calc _ ≤ ∑ j ∈ Finset.range (N + 1),
            ‖(((N + 1).choose j : K) * mom j) * x 0 ^ (N + 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1), (mom N : ℝ) * (R ^ (N + 1 - j) * (N + 1).choose j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast, RCLike.norm_natCast, ← hR_def]
            have h0 : (mom j : ℝ) ≤ mom N := by
              exact_mod_cast mom_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            have h1 : (0 : ℝ) ≤ (N + 1).choose j := Nat.cast_nonneg _
            have h2 : 0 ≤ R ^ (N + 1 - j) := pow_nonneg hR _
            nlinarith [mul_nonneg h1 h2, mul_le_mul_of_nonneg_right h0 (mul_nonneg h1 h2)]
        _ ≤ ∑ j ∈ Finset.range (N + 1 + 1),
            (mom N : ℝ) * (R ^ (N + 1 - j) * (N + 1).choose j) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (Nat.le_succ _)) (fun j _ _ => by positivity)
        _ = mom N * (1 + R) ^ (N + 1) := by
            rw [← Finset.mul_sum, add_pow]; simp
    have hmomR : (mom (N + 1) : ℝ) = mom N * ((N : ℝ) + 2) ^ (N + 1) := by
      simp [mom]
    have hmN : (1 : ℝ) ≤ mom N := by exact_mod_cast mom_pos N
    have hpow : 0 ≤ (1 + R) ^ (N + 1) := by positivity
    have hx0 : R ^ (N + 1) ≤ mom N * (1 + R) ^ (N + 1) := by
      have : R ^ (N + 1) ≤ (1 + R) ^ (N + 1) := pow_le_pow_left₀ hR (by linarith) _
      nlinarith
    have hnum : ‖x 1 * x 0 ^ (N + 1) + x 2 * S‖ ≤
        (‖x 1‖ + ‖x 2‖) * (mom N * (1 + R) ^ (N + 1)) := by
      calc _ ≤ ‖x 1 * x 0 ^ (N + 1)‖ + ‖x 2 * S‖ := norm_add_le _ _
        _ = ‖x 1‖ * R ^ (N + 1) + ‖x 2‖ * ‖S‖ := by rw [norm_mul, norm_mul, norm_pow, hR_def]
        _ ≤ ‖x 1‖ * (mom N * (1 + R) ^ (N + 1)) + ‖x 2‖ * (mom N * (1 + R) ^ (N + 1)) := by
            gcongr
        _ = _ := by ring
    rw [e, norm_mul, norm_inv, RCLike.norm_natCast]
    calc (mom (N + 1) : ℝ)⁻¹ * ‖x 1 * x 0 ^ (N + 1) + x 2 * S‖
        ≤ (mom (N + 1) : ℝ)⁻¹ * ((‖x 1‖ + ‖x 2‖) * (mom N * (1 + R) ^ (N + 1))) := by gcongr
      _ = (‖x 1‖ + ‖x 2‖) * ((1 + R) / (N + 2)) ^ (N + 1) := by
          have : (mom N : ℝ) ≠ 0 := by positivity
          rw [hmomR, div_pow]
          field_simp
  have hlim : Tendsto (fun N : ℕ => (‖x 1‖ + ‖x 2‖) * ((1 + R) / (N + 2)) ^ (N + 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (‖x 1‖ + ‖x 2‖) * ((1 : ℝ) / 2) ^ (N + 1)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)
      have h' := ((tendsto_add_atTop_iff_nat 1).mpr h).const_mul (‖x 1‖ + ‖x 2‖)
      simpa using h'
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h0
    obtain ⟨N0, hN0⟩ := exists_nat_ge (2 * (1 + R))
    filter_upwards [eventually_ge_atTop N0] with N hN
    have hNr : 2 * (1 + R) ≤ (N : ℝ) + 2 := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hle : (1 + R) / (N + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    gcongr
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun N => norm_nonneg _) hb hlim)

theorem OMA.solution : type_of% @OMA.S_mo_70354.main := by
  refine ⟨3, spaceV ℝ, fun a p hp => spaceV_translate a p hp, fun N => pseq ℝ (N + 1),
    MvPolynomial.X 2, fun N => pseq_mem ℝ (N + 1), z_notMem ℝ, fun x => ?_⟩
  simpa using conv ℝ x
