import OMAStatements.S_mo_33507

namespace MO33507

open OMA.S_mo_33507

section Baire

private lemma continuous_mvEval {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod]
    exact continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow (d i))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

private lemma dense_eval_ne_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (hf : f ≠ 0) :
    IsOpen {x : Fin n → ℝ | MvPolynomial.eval x f ≠ 0} ∧
      Dense {x : Fin n → ℝ | MvPolynomial.eval x f ≠ 0} := by
  refine ⟨(continuous_mvEval f).isOpen_preimage {0}ᶜ isOpen_compl_singleton, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, MvPolynomial.eval v f ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hf (MvPolynomial.funext fun v => by simp [hno v])
  rw [Metric.dense_iff]
  intro x r hr
  let p : Polynomial ℝ :=
    MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i - x i) * Polynomial.X) f
  have hp_eval (t : ℝ) :
      p.eval t = MvPolynomial.eval (fun i => x i + (v i - x i) * t) f := by
    dsimp [p]
    clear hf hv
    induction f using MvPolynomial.induction_on' with
    | monomial d c =>
      simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Finsupp.prod]
      change Polynomial.eval t (Polynomial.C c) * _ = _
      simp
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h1 := hp_eval 1
    rw [hp0, Polynomial.eval_zero] at h1
    have hv_eq : (fun i => x i + (v i - x i) * 1) = v := by ext i; ring
    rw [hv_eq] at h1
    exact hv h1.symm
  have hfin : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  let D : ℝ := max (dist v x) 1
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε : ℝ := min (1 / 2) (r / (2 * D))
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hr (by positivity))
  have hIoo_inf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hεpos
  have hroots_fin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, htIoo, htnot⟩ := (hIoo_inf.sdiff hroots_fin).nonempty
  have ht_pos : 0 < t := htIoo.1
  have ht_lt : t < ε := htIoo.2
  have hpt_ne : p.eval t ≠ 0 := by
    intro h0
    apply htnot
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact h0
  let y : Fin n → ℝ := fun i => x i + (v i - x i) * t
  have hy_ne : MvPolynomial.eval y f ≠ 0 := by
    rw [← hp_eval t]; exact hpt_ne
  have hy_dist : dist y x < r := by
    rw [dist_pi_lt_iff hr]
    intro i
    have h1 : |v i - x i| ≤ dist v x := by
      simpa [Real.dist_eq] using dist_le_pi_dist v x i
    have h2 : |v i - x i| ≤ D := h1.trans (le_max_left _ _)
    have ht_bd : t < r / (2 * D) := lt_of_lt_of_le ht_lt (min_le_right _ _)
    calc dist (y i) (x i) = |(v i - x i) * t| := by
          rw [Real.dist_eq]; congr 1; dsimp [y]; ring
      _ = |v i - x i| * t := by rw [abs_mul, abs_of_pos ht_pos]
      _ ≤ D * t := mul_le_mul_of_nonneg_right h2 ht_pos.le
      _ < D * (r / (2 * D)) := mul_lt_mul_of_pos_left ht_bd hDpos
      _ = r / 2 := by field_simp
      _ < r := by linarith
  exact ⟨y, hy_dist, hy_ne⟩

end Baire

section Quartic

private noncomputable def P4 : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.X 3 ^ 4 -
    4 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

private lemma P4_eval (x : Fin 4 → ℝ) :
    MvPolynomial.eval x P4 =
      x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2 + x 3 ^ 4 -
        4 * x 0 * x 1 * x 2 * x 3 := by
  dsimp [P4]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X]

private lemma P4_nonneg (x : Fin 4 → ℝ) : 0 ≤ MvPolynomial.eval x P4 := by
  rw [P4_eval]
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  have h1 : 0 ≤ (|a * b| - |b * c|) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (|c * a| - d ^ 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ 2 * |a * c| * (|b| - |d|) ^ 2 := by positivity
  have h4 : a * b * c * d ≤ |a * b * c * d| := le_abs_self _
  have ha1 : |a * b| ^ 2 = a ^ 2 * b ^ 2 := by rw [sq_abs, mul_pow]
  have ha2 : |b * c| ^ 2 = b ^ 2 * c ^ 2 := by rw [sq_abs, mul_pow]
  have ha3 : |c * a| ^ 2 = c ^ 2 * a ^ 2 := by rw [sq_abs, mul_pow]
  have hm1 : |a * b| * |b * c| = |a * c| * b ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |a| * |b| * (|b| * |c|) = |a| * |c| * (|b| * |b|) := by ring
      _ = |a| * |c| * b ^ 2 := by rw [← sq, sq_abs]
  have hm2 : |a * c| * |b| * |d| = |a * b * c * d| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
  have hm3 : |c * a| = |a * c| := by rw [mul_comm]
  have hid : (|a * b| - |b * c|) ^ 2 + (|c * a| - d ^ 2) ^ 2 + 2 * |a * c| * (|b| - |d|) ^ 2 =
      a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 + d ^ 4 - 4 * |a * b * c * d| := by
    calc (|a * b| - |b * c|) ^ 2 + (|c * a| - d ^ 2) ^ 2 + 2 * |a * c| * (|b| - |d|) ^ 2
        = (|a * b| ^ 2 - 2 * (|a * b| * |b * c|) + |b * c| ^ 2) +
          (|c * a| ^ 2 - 2 * |c * a| * d ^ 2 + d ^ 4) +
          (2 * |a * c| * |b| ^ 2 - 4 * (|a * c| * |b| * |d|) + 2 * |a * c| * |d| ^ 2) := by ring
      _ = (a ^ 2 * b ^ 2 - 2 * (|a * c| * b ^ 2) + b ^ 2 * c ^ 2) +
          (c ^ 2 * a ^ 2 - 2 * |a * c| * d ^ 2 + d ^ 4) +
          (2 * |a * c| * b ^ 2 - 4 * |a * b * c * d| + 2 * |a * c| * d ^ 2) := by
          rw [ha1, ha2, ha3, hm1, hm2, hm3, sq_abs, sq_abs]
      _ = a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 + d ^ 4 - 4 * |a * b * c * d| := by ring
  change 0 ≤ a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 + d ^ 4 - 4 * a * b * c * d
  linarith

private lemma P4_isHomogeneous : P4.IsHomogeneous 4 := by
  dsimp [P4]
  refine MvPolynomial.IsHomogeneous.sub ?_ ?_
  · refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · refine MvPolynomial.IsHomogeneous.add ?_ ?_
        · exact ((MvPolynomial.isHomogeneous_X ℝ 0).pow 2).mul
            ((MvPolynomial.isHomogeneous_X ℝ 1).pow 2)
        · exact ((MvPolynomial.isHomogeneous_X ℝ 1).pow 2).mul
            ((MvPolynomial.isHomogeneous_X ℝ 2).pow 2)
      · exact ((MvPolynomial.isHomogeneous_X ℝ 2).pow 2).mul
          ((MvPolynomial.isHomogeneous_X ℝ 0).pow 2)
    · exact (MvPolynomial.isHomogeneous_X ℝ 3).pow 4
  · have h4 : (4 : MvPolynomial (Fin 4) ℝ) = MvPolynomial.C 4 :=
      (map_ofNat (MvPolynomial.C (R := ℝ) (σ := Fin 4)) 4).symm
    rw [h4]
    exact (((((MvPolynomial.isHomogeneous_X ℝ 0).C_mul 4).mul
      (MvPolynomial.isHomogeneous_X ℝ 1)).mul
      (MvPolynomial.isHomogeneous_X ℝ 2)).mul
      (MvPolynomial.isHomogeneous_X ℝ 3))

private lemma eval_monomial_four (m : Fin 4 →₀ ℕ) (c a₀ a₁ a₂ a₃ : ℝ) :
    MvPolynomial.eval ![a₀, a₁, a₂, a₃] (MvPolynomial.monomial m c) =
      c * (a₀ ^ m 0 * a₁ ^ m 1 * a₂ ^ m 2 * a₃ ^ m 3) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp [mul_assoc]

private lemma deg2_sign_identity {h : MvPolynomial (Fin 4) ℝ} (hh : h.IsHomogeneous 2) :
    MvPolynomial.eval ![1, 1, 1, 1] h + MvPolynomial.eval ![1, -1, -1, 1] h +
      MvPolynomial.eval ![-1, 1, -1, 1] h + MvPolynomial.eval ![-1, -1, 1, 1] h =
    4 * (MvPolynomial.eval ![1, 0, 0, 0] h + MvPolynomial.eval ![0, 1, 0, 0] h +
      MvPolynomial.eval ![0, 0, 1, 0] h + MvPolynomial.eval ![0, 0, 0, 1] h) := by
  have hsum : h = ∑ m ∈ h.support, MvPolynomial.monomial m (h.coeff m) :=
    MvPolynomial.as_sum h
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 + m 2 + m 3 = 2 := by
    have := hh (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using this
  simp only [eval_monomial_four]
  have hm0 : m 0 ≤ 2 := by omega
  have hm1 : m 1 ≤ 2 := by omega
  have hm2 : m 2 ≤ 2 := by omega
  have hm3 : m 3 ≤ 2 := by omega
  interval_cases m 0 <;> interval_cases m 1 <;> interval_cases m 2 <;> interval_cases m 3 <;>
    (try omega) <;> ring

end Quartic

section PolynomialHelpers

private lemma sum_sq_poly_eq_zero {m : ℕ} (f : Fin m → Polynomial ℝ)
    (h : (∑ j, f j ^ 2) = 0) : ∀ j, f j = 0 := by
  intro j
  apply Polynomial.funext
  intro t
  have heval : (∑ i, (f i).eval t ^ 2) = 0 := by
    have := congrArg (Polynomial.eval t) h
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow] using this
  have hsq : (f j).eval t ^ 2 = 0 := by
    have hle : (f j).eval t ^ 2 ≤ ∑ i, (f i).eval t ^ 2 :=
      Finset.single_le_sum (f := fun i => (f i).eval t ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    linarith [sq_nonneg ((f j).eval t)]
  simpa using sq_eq_zero_iff.mp hsq

private lemma sum_sq_poly_natDegree_le {m : ℕ} (f : Fin m → Polynomial ℝ) (d : ℕ)
    (h : ∀ n, 2 * d < n → (∑ j, f j ^ 2).coeff n = 0) :
    ∀ j, (f j).natDegree ≤ d := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨j₀, hj₀⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let D := Finset.univ.sup' hne (fun j => (f j).natDegree)
  have hD_gt : d < D :=
    lt_of_lt_of_le hj₀ (Finset.le_sup' (fun j => (f j).natDegree) (Finset.mem_univ j₀))
  have hzero := h (2 * D) (by omega)
  rw [Polynomial.finsetSum_coeff] at hzero
  have hterm_nonneg : ∀ j, 0 ≤ (f j ^ 2).coeff (2 * D) := by
    intro j
    have hjle : (f j).natDegree ≤ D :=
      Finset.le_sup' (fun j => (f j).natDegree) (Finset.mem_univ j)
    by_cases hfj : f j = 0
    · simp [hfj]
    · by_cases heq : (f j).natDegree = D
      · have hnd : (f j * f j).natDegree = 2 * D := by
          rw [Polynomial.natDegree_mul hfj hfj, heq]; ring
        rw [sq, ← hnd, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
        exact mul_self_nonneg _
      · have hdeg_lt : (f j ^ 2).natDegree < 2 * D := by
          calc (f j ^ 2).natDegree ≤ (f j).natDegree + (f j).natDegree := by
                rw [sq]; exact Polynomial.natDegree_mul_le
            _ < 2 * D := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
  have hj₀_max : ∃ j₁, f j₁ ≠ 0 ∧ (f j₁).natDegree = D := by
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' hne (fun j => (f j).natDegree)
    have hj₁D : (f j₁).natDegree = D := hj₁.symm
    have hf1_ne : f j₁ ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hj₁D; omega
    exact ⟨j₁, hf1_ne, hj₁D⟩
  rcases hj₀_max with ⟨j₁, hf1_ne, hj₁D⟩
  have hj1_pos : 0 < (f j₁ ^ 2).coeff (2 * D) := by
    have hnd : (f j₁ * f j₁).natDegree = 2 * D := by
      rw [Polynomial.natDegree_mul hf1_ne hf1_ne, hj₁D]; ring
    rw [sq, ← hnd, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
    exact mul_self_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)
  have hle_sum : (f j₁ ^ 2).coeff (2 * D) ≤ ∑ j, (f j ^ 2).coeff (2 * D) :=
    Finset.single_le_sum (f := fun j => (f j ^ 2).coeff (2 * D))
      (fun j _ => hterm_nonneg j) (Finset.mem_univ j₁)
  linarith

private lemma sum_sq_poly_coeff_eq {m : ℕ} (f : Fin m → Polynomial ℝ) (e : ℕ)
    (hdeg : ∀ j, (f j).natDegree ≤ e) :
    (∑ j, f j ^ 2).coeff (2 * e) = ∑ j, (f j).coeff e ^ 2 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (f j).coeff a * (f j).coeff b) (2 * e)]
  rw [Finset.sum_eq_single e]
  · simp [sq, show 2 * e - e = e by omega]
  · intro a ha hne
    rw [Finset.mem_range] at ha
    by_cases hae : e < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) hae), zero_mul]
    · have hgt : e < 2 * e - a := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) hgt), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma eval_aeval_apply {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (x : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, MvPolynomial.eval_X, hp]

private lemma eval_smul_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (t : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (t • x) p = t ^ n * MvPolynomial.eval x p := by
  have hsum : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := MvPolynomial.as_sum p
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : (∑ i ∈ m.support, m i) = n := by
    have h := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmdeg]
  ring

private lemma finSuccEquiv_rename_succ (p : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.finSuccEquiv ℝ 4 (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]

end PolynomialHelpers

end MO33507

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33507.main) := by
  intro hmain
  obtain ⟨q, hq, hsos⟩ := hmain 5 4 (by decide)
  let seq : ℕ → MvPolynomial (Fin 5) ℝ := fun n => if n = 0 then MvPolynomial.X 0 else q (n - 1)
  have hseq_ne : ∀ n, seq n ≠ 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [seq]
    · simpa [seq, hn] using (hq (n - 1)).1
  have hbaire : Dense (⋂ n : ℕ, {x : Fin 5 → ℝ | MvPolynomial.eval x (seq n) ≠ 0}) :=
    dense_iInter_of_isOpen_nat
      (fun n => (MO33507.dense_eval_ne_zero (seq n) (hseq_ne n)).1)
      (fun n => (MO33507.dense_eval_ne_zero (seq n) (hseq_ne n)).2)
  obtain ⟨u, hu⟩ := hbaire.nonempty
  rw [Set.mem_iInter] at hu
  have hu0 : u 0 ≠ 0 := by
    have := hu 0
    simpa [seq, MvPolynomial.eval_X] using this
  have huq : ∀ i : ℕ, MvPolynomial.eval u (q i) ≠ 0 := by
    intro i
    have := hu (i + 1)
    simpa [seq] using this
  let unskew : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] MvPolynomial (Fin 5) ℝ :=
    MvPolynomial.aeval fun k : Fin 4 =>
      MvPolynomial.X k.succ - MvPolynomial.C (u k.succ / u 0) * MvPolynomial.X 0
  let P : MvPolynomial (Fin 5) ℝ := unskew MO33507.P4
  have hP_hom : P.IsHomogeneous 4 := by
    have haux := MO33507.P4_isHomogeneous.aeval
      (fun k : Fin 4 => MvPolynomial.X k.succ - MvPolynomial.C (u k.succ / u 0) * MvPolynomial.X 0)
      (fun k => (MvPolynomial.isHomogeneous_X ℝ k.succ).sub (MvPolynomial.isHomogeneous_C_mul_X _ 0))
    simpa [P, unskew] using haux
  have hP_nn : ∀ x : Fin 5 → ℝ, 0 ≤ MvPolynomial.eval x P := by
    intro x
    dsimp [P]
    rw [MO33507.eval_aeval_apply]
    exact MO33507.P4_nonneg _
  obtain ⟨i, m, g, hsq⟩ := hsos P hP_hom hP_nn
  obtain ⟨qi_ne, e, hqi_hom⟩ := hq i
  let shear : MvPolynomial (Fin 5) ℝ →ₐ[ℝ] MvPolynomial (Fin 5) ℝ :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0) fun k : Fin 4 =>
      MvPolynomial.X k.succ + MvPolynomial.C (u k.succ / u 0) * MvPolynomial.X 0)
  have hshear_unskew : shear.comp unskew = MvPolynomial.aeval (fun k : Fin 4 => MvPolynomial.X k.succ) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [shear, unskew]
  have hshear_P : shear P = MvPolynomial.rename Fin.succ MO33507.P4 := by
    change (shear.comp unskew) MO33507.P4 = _
    rw [hshear_unskew]
    apply MvPolynomial.funext
    intro v
    rw [MO33507.eval_aeval_apply, MvPolynomial.eval_rename]
    simp only [MvPolynomial.eval_X]
    rfl
  let Q := shear (q i)
  have hQ_hom : Q.IsHomogeneous e := by
    have haux := hqi_hom.aeval
      (Fin.cases (MvPolynomial.X 0) fun k : Fin 4 =>
        MvPolynomial.X k.succ + MvPolynomial.C (u k.succ / u 0) * MvPolynomial.X 0)
      (fun j => by
        refine Fin.cases ?_ ?_ j
        · simpa using MvPolynomial.isHomogeneous_X ℝ 0
        · intro k
          simpa using (MvPolynomial.isHomogeneous_X ℝ k.succ).add (MvPolynomial.isHomogeneous_C_mul_X _ 0))
    simpa [Q, shear] using haux
  have hQ_sq_P : Q ^ 2 * MvPolynomial.rename Fin.succ MO33507.P4 = ∑ j, (shear (g j)) ^ 2 := by
    rw [← hshear_P]
    have := congrArg shear hsq
    simpa [Q, map_mul, map_pow, map_sum] using this
  let F := MvPolynomial.finSuccEquiv ℝ 4
  have hF_P : F (MvPolynomial.rename Fin.succ MO33507.P4) = Polynomial.C MO33507.P4 :=
    MO33507.finSuccEquiv_rename_succ MO33507.P4
  have hF_eq : F Q ^ 2 * Polynomial.C MO33507.P4 = ∑ j, F (shear (g j)) ^ 2 := by
    rw [← hF_P]
    have := congrArg F hQ_sq_P
    simpa [map_mul, map_pow, map_sum] using this
  let c0 : ℝ := MvPolynomial.eval (Fin.cases 1 0) Q
  have hc0_ne : c0 ≠ 0 := by
    dsimp [c0, Q]
    rw [MO33507.eval_aeval_apply]
    have hvec : (fun j : Fin 5 => MvPolynomial.eval (Fin.cases (1 : ℝ) (0 : Fin 4 → ℝ))
        (Fin.cases (MvPolynomial.X 0) (fun k : Fin 4 =>
          MvPolynomial.X k.succ + MvPolynomial.C (u k.succ / u 0) * MvPolynomial.X 0) j)) =
        (u 0)⁻¹ • u := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [inv_mul_cancel₀ hu0]
      · simp [div_eq_mul_inv, mul_comm]
    rw [hvec, MO33507.eval_smul_isHomogeneous hqi_hom]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu0)) (huq i)
  have hFQ_deg : (F Q).natDegree ≤ e := by
    calc (F Q).natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
      _ ≤ Q.totalDegree := MvPolynomial.degreeOf_le_totalDegree Q 0
      _ ≤ e := hQ_hom.totalDegree_le
  have hFQ_coeff : (F Q).coeff e = MvPolynomial.C c0 := by
    ext d
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    by_cases hd0 : d = 0
    · subst hd0
      rw [MvPolynomial.coeff_zero_C]
      have hsingle : (0 : Fin 4 →₀ ℕ).cons e = Finsupp.single 0 e := by
        ext j
        refine Fin.cases (by simp) (fun k => by simp) j
      rw [hsingle]
      dsimp [c0]
      rw [MvPolynomial.eval_eq]
      rw [Finset.sum_eq_single (Finsupp.single 0 e)]
      · have hprod1 : ∏ i ∈ (Finsupp.single (0 : Fin 5) e).support,
            (Fin.cases (motive := fun _ => ℝ) 1 0 i) ^ (Finsupp.single (0 : Fin 5) e) i = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          refine Fin.cases (by simp) (fun k => by simp) i
        rw [hprod1, mul_one]
      · intro m hm hmne
        have hmdeg : m.degree = e := by
          rw [Finsupp.degree_eq_weight_one]
          exact hQ_hom (MvPolynomial.mem_support_iff.mp hm)
        have hex : ∃ k : Fin 4, m k.succ ≠ 0 := by
          by_contra hno
          push Not at hno
          apply hmne
          ext j
          refine Fin.cases ?_ (fun k => by simp [hno k]) j
          have hsum_m : m 0 + ∑ k : Fin 4, m k.succ = e := by
            rw [← hmdeg]
            simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
              Finsupp.sum_fintype, Fin.sum_univ_succ]
          simp only [hno, Finset.sum_const_zero, add_zero] at hsum_m
          simpa using hsum_m
        rcases hex with ⟨k, hk⟩
        let pt : Fin 5 → ℝ := Fin.cases (motive := fun _ => ℝ) 1 0
        have hzero : pt k.succ ^ m k.succ = 0 := by
          simp [pt, hk]
        have hprod0 : (∏ i : Fin 5, pt i ^ m i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k.succ) hzero
        have hpf := Finsupp.prod_fintype m (fun i n => pt i ^ n) (fun _ => by simp)
        change Q.coeff m * (m.prod fun i n => pt i ^ n) = 0
        rw [hpf, hprod0, mul_zero]
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    · have hneq : (d.cons e).degree ≠ e := by
        have hpos : 0 < d.degree := by
          have hex : ∃ k : Fin 4, 0 < d k := by
            by_contra hno
            push Not at hno
            exact hd0 (Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hno k))
          obtain ⟨k, hk⟩ := hex
          have hdeg_eq : d.degree = ∑ i : Fin 4, d i := by
            simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
          have hle : d k ≤ ∑ i : Fin 4, d i :=
            Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        have hsum : (d.cons e).degree = d.degree + e := by
          simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
            Finsupp.sum_fintype, Fin.sum_univ_succ, add_comm]
        omega
      rw [hQ_hom.coeff_eq_zero hneq]
      simp [MvPolynomial.coeff_C, Ne.symm hd0]
  let h : Fin m → MvPolynomial (Fin 4) ℝ := fun j => (F (shear (g j))).coeff e
  have hP4_id : MvPolynomial.C (c0 ^ 2) * MO33507.P4 = ∑ j, h j ^ 2 := by
    apply MvPolynomial.funext
    intro v
    let evalV := Polynomial.map (MvPolynomial.eval v)
    have hpoly_eq : (evalV (F Q)) ^ 2 * Polynomial.C (MvPolynomial.eval v MO33507.P4) =
        ∑ j, (evalV (F (shear (g j)))) ^ 2 := by
      have := congrArg (Polynomial.mapRingHom (MvPolynomial.eval v)) hF_eq
      simpa [evalV, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sum,
        Polynomial.map_C] using this
    have hgj_deg : ∀ j, (evalV (F (shear (g j)))).natDegree ≤ e := by
      by_cases hPv : MvPolynomial.eval v MO33507.P4 = 0
      · rw [hPv, Polynomial.C_0, mul_zero] at hpoly_eq
        have h0 := MO33507.sum_sq_poly_eq_zero _ hpoly_eq.symm
        intro j; simp [h0 j]
      · refine MO33507.sum_sq_poly_natDegree_le _ e fun n hn => ?_
        rw [← hpoly_eq, Polynomial.coeff_mul_C]
        have hq2_deg : ((evalV (F Q)) ^ 2).natDegree ≤ 2 * e := by
          calc ((evalV (F Q)) ^ 2).natDegree
              ≤ (evalV (F Q)).natDegree + (evalV (F Q)).natDegree := by
                rw [sq]; exact Polynomial.natDegree_mul_le
            _ ≤ (F Q).natDegree + (F Q).natDegree :=
                add_le_add Polynomial.natDegree_map_le Polynomial.natDegree_map_le
            _ ≤ 2 * e := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq2_deg hn), zero_mul]
    have hcoeff_2e := congrArg (fun p : Polynomial ℝ => p.coeff (2 * e)) hpoly_eq
    have hq_coeff := MO33507.sum_sq_poly_coeff_eq (fun _ : Fin 1 => evalV (F Q)) e
      (fun _ => Polynomial.natDegree_map_le.trans hFQ_deg)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hq_coeff
    rw [Polynomial.coeff_mul_C,
      MO33507.sum_sq_poly_coeff_eq (fun j => evalV (F (shear (g j)))) e hgj_deg,
      hq_coeff] at hcoeff_2e
    simp only [evalV, Polynomial.coeff_map, hFQ_coeff, MvPolynomial.eval_C] at hcoeff_2e
    simpa [h, map_mul, map_pow, map_sum, MvPolynomial.eval_C] using hcoeff_2e
  have hh_hom : ∀ j, (h j).IsHomogeneous 2 := by
    intro j
    have hcomp_zero : ∀ d : ℕ, d ≠ 2 → (h j).homogeneousComponent d = 0 := by
      intro d hd2
      apply MvPolynomial.IsHomogeneous.eq_zero_of_forall_eval_eq_zero
        (MvPolynomial.homogeneousComponent_isHomogeneous d (h j))
      intro v
      let scaleV : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] Polynomial ℝ :=
        MvPolynomial.aeval fun k : Fin 4 => Polynomial.C (v k) * Polynomial.X
      have hscale_eval (p : MvPolynomial (Fin 4) ℝ) (t : ℝ) :
          (scaleV p).eval t = MvPolynomial.eval (fun k => t * v k) p := by
        dsimp [scaleV]
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
        | mul_X p₁ k hp₁ =>
          rw [map_mul, Polynomial.eval_mul, hp₁, MvPolynomial.aeval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            MvPolynomial.eval_mul, MvPolynomial.eval_X]
          ring
      have hscale_P4 : scaleV (MvPolynomial.C (c0 ^ 2) * MO33507.P4) =
          Polynomial.C (c0 ^ 2 * MvPolynomial.eval v MO33507.P4) * Polynomial.X ^ 4 := by
        apply Polynomial.funext
        intro t
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          hscale_eval]
        simp only [map_mul, MvPolynomial.eval_C, MO33507.P4_eval]
        ring
      have hscale_eq : Polynomial.C (c0 ^ 2 * MvPolynomial.eval v MO33507.P4) * Polynomial.X ^ 4 =
          ∑ i, scaleV (h i) ^ 2 := by
        rw [← hscale_P4, hP4_id, map_sum]
        simp [map_pow]
      have hdeg2 : ∀ i, (scaleV (h i)).natDegree ≤ 2 :=
        MO33507.sum_sq_poly_natDegree_le (fun i => scaleV (h i)) 2 fun n hn => by
          rw [← hscale_eq, Polynomial.coeff_C_mul_X_pow]
          rw [if_neg (by omega)]
      have hcoeff0 : ∀ i, (scaleV (h i)).coeff 0 = 0 := by
        intro i
        have hc0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hscale_eq
        simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by decide : 4 ≠ 0), mul_zero,
          Polynomial.eval_finsetSum] at hc0
        have hle : ((scaleV (h i)).eval 0) ^ 2 ≤ ∑ i', ((scaleV (h i')).eval 0) ^ 2 :=
          Finset.single_le_sum (f := fun i' => ((scaleV (h i')).eval 0) ^ 2)
            (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : ((scaleV (h i)).eval 0) ^ 2 = 0 := by linarith [sq_nonneg ((scaleV (h i)).eval 0)]
        simpa [Polynomial.coeff_zero_eq_eval_zero] using sq_eq_zero_iff.mp hsq0
      have hcoeff1 : ∀ i, (scaleV (h i)).coeff 1 = 0 := by
        intro i
        have hc2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hscale_eq
        simp only [Polynomial.coeff_C_mul_X_pow, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte,
          Polynomial.finsetSum_coeff] at hc2
        have hterm2 (i' : Fin m) : (scaleV (h i') ^ 2).coeff 2 = ((scaleV (h i')).coeff 1) ^ 2 := by
          rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.sum_antidiagonal_succ]
          simp [hcoeff0 i', sq]
        simp_rw [hterm2] at hc2
        have hle : ((scaleV (h i)).coeff 1) ^ 2 ≤ ∑ i', ((scaleV (h i')).coeff 1) ^ 2 :=
          Finset.single_le_sum (f := fun i' => ((scaleV (h i')).coeff 1) ^ 2)
            (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : ((scaleV (h i)).coeff 1) ^ 2 = 0 := by
          linarith [sq_nonneg ((scaleV (h i)).coeff 1)]
        exact sq_eq_zero_iff.mp hsq0
      have hcoeff_d : (scaleV (h j)).coeff d = 0 := by
        rcases lt_trichotomy d 2 with hlt | rfl | hgt
        · have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · exact hcoeff0 j
          · exact hcoeff1 j
        · exact absurd rfl hd2
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg2 j) hgt)
      have hscale_comp : (scaleV (h j)).coeff d =
          MvPolynomial.eval v ((h j).homogeneousComponent d) := by
        have hterm (r : ℕ) :
            (scaleV ((h j).homogeneousComponent r)).coeff d =
              if r = d then MvPolynomial.eval v ((h j).homogeneousComponent d) else 0 := by
          have hhom_r := MvPolynomial.homogeneousComponent_isHomogeneous r (h j)
          have hmon : scaleV ((h j).homogeneousComponent r) =
              Polynomial.C (MvPolynomial.eval v ((h j).homogeneousComponent r)) * Polynomial.X ^ r := by
            apply Polynomial.funext
            intro t
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
              hscale_eval]
            change MvPolynomial.eval (t • v) ((h j).homogeneousComponent r) = _
            rw [MO33507.eval_smul_isHomogeneous hhom_r]
            ring
          rw [hmon, Polynomial.coeff_C_mul_X_pow]
          by_cases hrd : r = d
          · subst hrd; simp
          · simp [hrd, Ne.symm hrd]
        conv_lhs =>
          rw [← MvPolynomial.sum_homogeneousComponent (h j), map_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq']
        split_ifs with hd_mem
        · rfl
        · have hzero_comp : (h j).homogeneousComponent d = 0 :=
            MvPolynomial.homogeneousComponent_eq_zero d (h j)
              (by rw [Finset.mem_range] at hd_mem; omega)
          simp [hzero_comp]
      rw [← hscale_comp]
      exact hcoeff_d
    have hsum_eq : h j = (h j).homogeneousComponent 2 := by
      have hsum_decomp := MvPolynomial.sum_homogeneousComponent (h j)
      by_cases h2 : 2 ∈ Finset.range ((h j).totalDegree + 1)
      · rw [Finset.sum_eq_single 2] at hsum_decomp
        · exact hsum_decomp.symm
        · intro r _ hr2; exact hcomp_zero r hr2
        · intro hnot; exact absurd h2 hnot
      · have h0 : ∑ i ∈ Finset.range ((h j).totalDegree + 1), (h j).homogeneousComponent i = 0 :=
          Finset.sum_eq_zero fun r hr => hcomp_zero r (fun (heq : r = 2) => h2 (heq ▸ hr))
        rw [h0] at hsum_decomp
        rw [← hsum_decomp]
        simp
    rw [hsum_eq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous 2 (h j)
  have hvanish_at (v : Fin 4 → ℝ) (hv : MvPolynomial.eval v MO33507.P4 = 0) :
      ∀ j, MvPolynomial.eval v (h j) = 0 := by
    intro j
    have he := congrArg (MvPolynomial.eval v) hP4_id
    simp only [map_mul, MvPolynomial.eval_C, hv, mul_zero, map_sum, map_pow] at he
    have hle : MvPolynomial.eval v (h j) ^ 2 ≤ ∑ i, MvPolynomial.eval v (h i) ^ 2 :=
      Finset.single_le_sum (f := fun i => MvPolynomial.eval v (h i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hsq0 : MvPolynomial.eval v (h j) ^ 2 = 0 := by
      linarith [sq_nonneg (MvPolynomial.eval v (h j))]
    exact sq_eq_zero_iff.mp hsq0
  have hzero_e3 : ∀ j, MvPolynomial.eval ![0, 0, 0, 1] (h j) = 0 := by
    intro j
    have hid := MO33507.deg2_sign_identity (hh_hom j)
    have hp1 : MvPolynomial.eval ![1, 1, 1, 1] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp; norm_num
    have hp2 : MvPolynomial.eval ![1, -1, -1, 1] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp; norm_num
    have hp3 : MvPolynomial.eval ![-1, 1, -1, 1] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp; norm_num
    have hp4 : MvPolynomial.eval ![-1, -1, 1, 1] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp; norm_num
    have he0 : MvPolynomial.eval ![1, 0, 0, 0] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp
    have he1 : MvPolynomial.eval ![0, 1, 0, 0] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp
    have he2 : MvPolynomial.eval ![0, 0, 1, 0] MO33507.P4 = 0 := by rw [MO33507.P4_eval]; simp
    rw [hvanish_at _ hp1 j, hvanish_at _ hp2 j, hvanish_at _ hp3 j, hvanish_at _ hp4 j,
      hvanish_at _ he0 j, hvanish_at _ he1 j, hvanish_at _ he2 j] at hid
    linarith
  have hbot := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) hP4_id
  simp only [map_mul, MvPolynomial.eval_C, MO33507.P4_eval, map_sum, map_pow, hzero_e3] at hbot
  simp at hbot
  exact hc0_ne hbot
