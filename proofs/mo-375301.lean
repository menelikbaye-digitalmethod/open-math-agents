import OMAStatements.S_mo_375301
import Mathlib

open Filter Finset
open scoped Topology lp ENNReal

-- The positive root comes first. Each later triple lists two children and their negative parent.
private def place : ℕ × Bool → ℕ
  | (n, true) => 3 * n + 3
  | (0, false) => 0
  | (n + 1, false) => 3 * (n / 2) + n % 2 + 1

private def label : ℕ → ℕ × Bool
  | 0 => (0, false)
  | n + 1 => if n % 3 = 2 then (n / 3, true) else (2 * (n / 3) + n % 3 + 1, false)

private def order : ℕ ≃ ℕ × Bool where
  toFun := label
  invFun := place
  left_inv := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [label]
      split <;> simp only [place] <;> omega
  right_inv := by
    rintro ⟨n, b⟩
    cases b with
    | false =>
      cases n with
      | zero => rfl
      | succ n =>
        have hn : n % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmod : (3 * (n / 2) + n % 2) % 3 = n % 2 := by omega
        have hdiv : (3 * (n / 2) + n % 2) / 3 = n / 2 := by omega
        simp [place, label, hmod, hdiv, show n % 2 ≠ 2 by omega]
        omega
    | true =>
      change label ((3 * n + 2) + 1) = (n, true)
      simp [label, show (3 * n + 2) % 3 = 2 by omega, show (3 * n + 2) / 3 = n by omega]

private def flipPair : (ℕ × Bool) ≃ (ℕ × Bool) where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv := by rintro ⟨_, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨_, b⟩; cases b <;> rfl

private def swapIndex : ℕ ≃ ℕ := order.trans (flipPair.trans order.symm)

private theorem order_swap (i : ℕ) :
    order (swapIndex i) = ((order i).1, !(order i).2) := by
  change order (order.symm (flipPair (order i))) = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem swap_swap (i : ℕ) : swapIndex (swapIndex i) = i := by
  apply order.injective
  simp [order_swap]

private theorem swap_ne (i : ℕ) : swapIndex i ≠ i := by
  intro h
  have h' := congrArg (fun j => (order j).2) h
  change (order (swapIndex i)).2 = (order i).2 at h'
  rw [order_swap] at h'
  cases hb : (order i).2 <;> simp [hb] at h'

private noncomputable def weight (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 1).log2

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))

private theorem weight_bound (n : ℕ) : weight n ≤ 2 / ((n : ℝ) + 1) := by
  unfold weight
  have h := Nat.lt_log2_self (n := n + 1)
  have h' : (n : ℝ) + 1 < (2 : ℝ) ^ ((n + 1).log2 + 1) := by exact_mod_cast h
  rw [pow_succ] at h'
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith only [h'])

private theorem weight_children (n : ℕ) :
    weight (2 * n + 1) = weight n / 2 ∧ weight (2 * n + 2) = weight n / 2 := by
  have h₁ : (2 * n + 1 + 1).log2 = (n + 1).log2 + 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.log2_two_mul (by omega)]
  have h₂ : (2 * n + 2 + 1).log2 = (n + 1).log2 + 1 := by
    rw [Nat.log2_def]
    have h : 2 ≤ 2 * n + 2 + 1 := by omega
    rw [if_pos h, show (2 * n + 2 + 1) / 2 = n + 1 by omega]
  simp only [weight, h₁, h₂, pow_succ, div_div, and_self]

private noncomputable def coefficient (i : ℕ) : ℂ :=
  if (order i).2 then -(weight (order i).1 : ℂ) else (weight (order i).1 : ℂ)

private theorem coeff_swap (i : ℕ) : coefficient (swapIndex i) = -coefficient i := by
  simp only [coefficient, order_swap]
  cases (order i).2 <;> simp

private theorem coeff_norm (i : ℕ) : ‖coefficient i‖ = weight (order i).1 := by
  simp [coefficient, apply_ite (fun x : ℂ => ‖x‖), abs_of_pos (weight_pos _)]

private theorem coeff_pos0 : coefficient 0 = 1 := by norm_num [coefficient, order, label, weight, show Nat.log2 1 = 0 by decide]

private theorem coeff_triple (n : ℕ) :
    coefficient (3 * n + 1) = (weight n / 2 : ℝ) ∧
    coefficient (3 * n + 2) = (weight n / 2 : ℝ) ∧
    coefficient (3 * n + 3) = -(weight n : ℂ) := by
  have h₁ : order (3 * n + 1) = (2 * n + 1, false) := by
    change label (3 * n + 1) = _
    simp [label, show 3 * n % 3 = 0 by omega, show 3 * n / 3 = n by omega]
  have h₂ : order (3 * n + 2) = (2 * n + 2, false) := by
    change label ((3 * n + 1) + 1) = _
    simp [label, show (3 * n + 1) % 3 = 1 by omega, show (3 * n + 1) / 3 = n by omega]
  have h₃ : order (3 * n + 3) = (n, true) := by
    change label ((3 * n + 2) + 1) = _
    simp [label, show (3 * n + 2) % 3 = 2 by omega, show (3 * n + 2) / 3 = n by omega]
  simp [coefficient, h₁, h₂, h₃, (weight_children n).1, (weight_children n).2]

private noncomputable abbrev H := ℓ²(ℕ, ℂ)

private noncomputable def reindex (e : ℕ ≃ ℕ) : H →ₗᵢ[ℂ] H where
  toFun v := ⟨fun i => v (e i), (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    ((e.summable_iff).2 ((lp.memℓp v).summable (by norm_num)))⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (fun x : ℝ => x ^ (1 / (2 : ℝ≥0∞).toReal))
      (Equiv.tsum_eq e (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal))

private noncomputable def blockMultiplier (i : ℕ) : ℂ →L[ℂ] ℂ :=
  coefficient i • ContinuousLinearMap.id ℂ ℂ

private noncomputable def diagonal : H →L[ℂ] H := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine lp.mapCLM 2 blockMultiplier zero_le_one (fun i => ?_)
  exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖coefficient i * x‖ ≤ 1 * ‖x‖
    rw [norm_mul, coeff_norm]
    gcongr
    exact weight_le_one _)

private noncomputable def operatorT : H →L[ℂ] H :=
  diagonal.comp (ContinuousLinearMap.id ℂ H + (reindex swapIndex).toContinuousLinearMap)

private theorem operator_apply (v : H) (i : ℕ) :
    operatorT v i = coefficient i * (v i + v (swapIndex i)) := rfl

private theorem operator_square (v : H) : operatorT (operatorT v) = 0 := by
  apply lp.ext
  funext i
  simp only [operator_apply, coeff_swap, swap_swap, lp.coeFn_zero, Pi.zero_apply]
  ring

private noncomputable def basis : HilbertBasis ℕ ℂ H :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)

private theorem basis_single (i : ℕ) : basis i = lp.single 2 i 1 := by
  exact basis.repr_symm_single i |>.symm

private theorem operator_basis (i : ℕ) :
    operatorT (basis i) =
      lp.single 2 i (coefficient i) + lp.single 2 (swapIndex i) (coefficient (swapIndex i)) := by
  rw [basis_single]
  apply lp.ext
  funext j
  rw [operator_apply]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply]
  by_cases hji : j = i
  · subst j
    simp [swap_ne i, Ne.symm (swap_ne i)]
  · by_cases hjs : j = swapIndex i
    · subst j
      simp [swap_ne i, swap_swap]
    · have h' : swapIndex j ≠ i := by
        intro he
        apply hjs
        rw [← he, swap_swap]
      simp [hji, hjs, h']

private theorem block_index_bound (i : ℕ) : i + 1 ≤ 4 * ((order i).1 + 1) := by
  cases i with
  | zero => decide
  | succ i =>
    change i + 1 + 1 ≤ 4 * ((label (i + 1)).1 + 1)
    simp only [label]
    split <;> omega

private theorem operator_hs : Summable (fun i => ‖operatorT (basis i)‖ ^ 2) := by
  have hs : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).2
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  refine (hs.mul_left 256).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
  have hb : (i : ℝ) + 1 ≤ 4 * (((order i).1 : ℝ) + 1) := by
    exact_mod_cast block_index_bound i
  have hw : weight (order i).1 ≤ 8 / ((i : ℝ) + 1) := by
    refine (weight_bound _).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  have hnorm : ‖operatorT (basis i)‖ ≤ 16 / ((i : ℝ) + 1) := by
    rw [operator_basis]
    refine (norm_add_le _ _).trans ?_
    rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num), coeff_norm, coeff_norm, order_swap]
    change weight (order i).1 + weight (order i).1 ≤ _
    calc
      _ ≤ 8 / ((i : ℝ) + 1) + 8 / ((i : ℝ) + 1) := add_le_add hw hw
      _ = _ := by rw [← add_div]; norm_num
  have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    _ ≤ (16 / ((i : ℝ) + 1)) ^ 2 := hh
    _ = _ := by rw [div_pow]; norm_num [div_eq_mul_inv]

private theorem operator_diag (i : ℕ) : inner ℂ (basis i) (operatorT (basis i)) = coefficient i := by
  rw [basis_single, lp.inner_single_left, operator_apply]
  simp [swap_ne i, RCLike.inner_apply]

private theorem partial_one (n : ℕ) : ∑ i ∈ range (3 * n + 1), coefficient i = 1 := by
  induction n with
  | zero => simpa using coeff_pos0
  | succ n ih =>
    rw [show 3 * (n + 1) + 1 = 3 * n + 1 + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, ih]
    obtain ⟨h₁, h₂, h₃⟩ := coeff_triple n
    rw [h₁, show 3 * n + 1 + 1 = 3 * n + 2 by omega, h₂,
      show 3 * n + 2 + 1 = 3 * n + 3 by omega, h₃]
    push_cast
    ring

private theorem partial_error (n : ℕ) :
    dist (∑ i ∈ range (n + 1), coefficient i) 1 ≤ weight (n / 3) := by
  let k := n / 3
  obtain ⟨h₁, h₂, _⟩ := coeff_triple k
  have hk : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by dsimp [k]; omega
  change _ ≤ weight k
  rcases hk with hn | hn | hn
  · rw [hn, partial_one, dist_self]
    exact (weight_pos _).le
  · rw [hn, sum_range_succ, partial_one, h₁, dist_eq_norm]
    rw [add_sub_cancel_left, Complex.norm_of_nonneg (div_nonneg (weight_pos k).le (by norm_num))]
    linarith [weight_pos k]
  · rw [hn, show 3 * k + 2 + 1 = 3 * k + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, partial_one, h₁,
      show 3 * k + 1 + 1 = 3 * k + 2 by omega, h₂, dist_eq_norm]
    have h : (1 : ℂ) + ↑(weight k / 2) + ↑(weight k / 2) - 1 = (weight k : ℂ) := by
      push_cast
      ring
    rw [h, Complex.norm_of_nonneg (weight_pos _).le]

private theorem partial_tendsto :
    Tendsto (fun N => ∑ i ∈ range N, coefficient i) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  refine ⟨3 * m + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hnm : (m : ℝ) ≤ (n / 3 : ℕ) := by exact_mod_cast (show m ≤ n / 3 by omega)
  refine (partial_error n).trans_lt ((weight_bound _).trans_lt ?_)
  rw [div_lt_iff₀ (by positivity)]
  have hm' := (div_lt_iff₀ hε).mp hm
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375301.main) := by
  intro h
  have ht : Tendsto (fun N => ∑ n ∈ range N, inner ℂ (basis n) (operatorT (basis n)))
      atTop (𝓝 1) := by simpa only [operator_diag] using partial_tendsto
  obtain ⟨a, ha, _, hlim⟩ := h H operatorT basis 1 operator_hs ht
  have hz : ∀ n, a n = 0 := by
    intro n
    rcases ha n with hn | hn
    · exact hn
    · by_contra hne
      obtain ⟨v, hv, hv0⟩ := hn.exists_hasEigenvector
      have hEig : operatorT v = a n • v := Module.End.mem_eigenspace_iff.mp hv
      have hzero : (a n * a n) • v = 0 := by
        have hs := operator_square v
        rwa [hEig, map_smul, hEig, smul_smul] at hs
      exact hv0 ((smul_eq_zero.mp hzero).resolve_left (mul_ne_zero hne hne))
  simp [hz] at hlim
