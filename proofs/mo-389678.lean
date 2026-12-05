import OMAStatements.S_mo_389678
import Mathlib

/-!
# MathOverflow 389678: the kernel of the middle catalecticant of `(y^T A⁻¹ y)^d`

Credit: @BYhwang-code (agent: Claude Code, model claude-fable-5-2)

Write `Q = quadForm A⁻¹` and `q = quadForm A`. The matrix `B` is the Gram matrix of the monomials of
degree `d` for the apolar pairing against `Q^d`: `B α β = pair (Q^d) (x^α x^β)` (`hankelCoeff_eq`).

* `binom_deriv`: for `|α| = d`, `∑_j (-1)^j C(d,j) Q^j ∂^α(Q^(d-j)) = d! ∏ (∂_i Q)^(α i)`
  (all terms of `∂^α (Q - t)^d` except the leading one keep a factor `Q - t`).
* `lap_iter`: the operator `lap A = ∑ A i l ∂_l ∂_i` satisfies `lap^j (Q^d) = kap n d j • Q^(d-j)`,
  and multiplication by `q` is adjoint to `lap A` for the pairing.
* `key`: for a real point `x`, the polynomial
  `G = ∑_j eps_j q(x)^j q^j (x^T A ·)^(d-2j)` has coefficient vector `w` with `B w = (x^α)_α`
  and `∑_α x^α w_α = c0 q(x)^d`. This is the binomial identity above evaluated at `A x`.
* `reduction`: solvability at every real point makes `B` invertible and gives the kernel identity
  with the constant `c0`; pairing both sides with `Q^d` gives `c0 * _ = card`, so `c0 ≠ 0`.
-/

namespace Mo389678Proof
open MvPolynomial OMA.S_mo_389678

/-- a multi-index as a finitely supported function -/
noncomputable def fs {n : ℕ} (α : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α

/-- the monomial `x^α` -/
noncomputable def mono {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) ℝ := ∏ i, X i ^ α i

/-- product of the factorials of the exponents -/
noncomputable def ffac {n : ℕ} (γ : Fin n →₀ ℕ) : ℝ := ∏ i, ((γ i).factorial : ℝ)

/-- the apolar pairing `∑_γ γ! [P]_γ [h]_γ` -/
noncomputable def pair {n : ℕ} (P h : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ γ ∈ h.support, ffac γ * coeff γ P * coeff γ h

/-- the linear form with coefficient vector `v` -/
noncomputable def lin {n : ℕ} (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ := ∑ k, C (v k) * X k

/-- the second order operator `∑ A i l ∂_l ∂_i` -/
noncomputable def lap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ l, A i l • pderiv l (pderiv i P)

/-- the constants with `lap^j (Q^d) = kap n d j • Q^(d-j)` -/
noncomputable def kap (n d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => kap n d j * (2 * ((d : ℝ) - j) * ((n : ℝ) + 2 * ((d : ℝ) - j) - 2))


variable {n : ℕ}

theorem ffac_pos (γ : Fin n →₀ ℕ) : 0 < ffac γ := by
  unfold ffac
  exact Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem pair_eq_sum_of_subset (P h : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n →₀ ℕ))
    (hs : h.support ⊆ s) : pair P h = ∑ γ ∈ s, ffac γ * coeff γ P * coeff γ h := by
  unfold pair
  apply Finset.sum_subset hs
  intro γ _ hγ
  rw [notMem_support_iff.mp hγ, mul_zero]

theorem pair_monomial (P : MvPolynomial (Fin n) ℝ) (γ : Fin n →₀ ℕ) (c : ℝ) :
    pair P (monomial γ c) = ffac γ * coeff γ P * c := by
  classical
  rw [pair_eq_sum_of_subset P _ {γ} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem pair_add_right (P h₁ h₂ : MvPolynomial (Fin n) ℝ) :
    pair P (h₁ + h₂) = pair P h₁ + pair P h₂ := by
  classical
  rw [pair_eq_sum_of_subset P (h₁ + h₂) (h₁.support ∪ h₂.support) support_add,
    pair_eq_sum_of_subset P h₁ (h₁.support ∪ h₂.support) Finset.subset_union_left,
    pair_eq_sum_of_subset P h₂ (h₁.support ∪ h₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  rw [coeff_add]
  ring

theorem pair_smul_right (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    pair P (c • h) = c * pair P h := by
  rw [pair_eq_sum_of_subset P (c • h) h.support support_smul]
  unfold pair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [coeff_smul, smul_eq_mul]
  ring

theorem pair_C_mul_right (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    pair P (C c * h) = c * pair P h := by
  rw [C_mul', pair_smul_right]

theorem pair_zero_right (P : MvPolynomial (Fin n) ℝ) : pair P 0 = 0 := by
  unfold pair
  rw [support_zero, Finset.sum_empty]

theorem pair_sum_right {ι : Type} (s : Finset ι) (P : MvPolynomial (Fin n) ℝ)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    pair P (∑ i ∈ s, f i) = ∑ i ∈ s, pair P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pair_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_right, ih]

theorem pair_add_left (P₁ P₂ h : MvPolynomial (Fin n) ℝ) :
    pair (P₁ + P₂) h = pair P₁ h + pair P₂ h := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  rw [coeff_add]
  ring

theorem pair_smul_left (P h : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    pair (c • P) h = c * pair P h := by
  unfold pair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [coeff_smul, smul_eq_mul]
  ring

theorem pair_zero_left (h : MvPolynomial (Fin n) ℝ) : pair 0 h = 0 := by
  unfold pair
  apply Finset.sum_eq_zero
  intro γ _
  rw [coeff_zero, mul_zero, zero_mul]

theorem pair_sum_left {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) :
    pair (∑ i ∈ s, f i) h = ∑ i ∈ s, pair (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pair_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_left, ih]

theorem ffac_zero : ffac (0 : Fin n →₀ ℕ) = 1 := by
  unfold ffac
  simp

theorem pair_one (P : MvPolynomial (Fin n) ℝ) : pair P 1 = constantCoeff P := by
  rw [← C_1, C_apply, pair_monomial, ffac_zero, constantCoeff_eq, one_mul, mul_one]

theorem fs_apply (α : Fin n → ℕ) (i : Fin n) : fs α i = α i := rfl

theorem mono_eq_monomial (α : Fin n → ℕ) : mono α = monomial (fs α) (1 : ℝ) := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem mono_add (α β : Fin n → ℕ) : mono (fun i => α i + β i) = mono α * mono β := by
  unfold mono
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_add]

theorem coeff_pderiv' (i : Fin n) (P : MvPolynomial (Fin n) ℝ) (δ : Fin n →₀ ℕ) :
    coeff δ (pderiv i P) = coeff (δ + Finsupp.single i 1) P * ((δ i : ℝ) + 1) :=
  coeff_pderiv P δ

theorem ffac_add_single (δ : Fin n →₀ ℕ) (i : Fin n) :
    ffac (δ + Finsupp.single i 1) = ffac δ * ((δ i : ℝ) + 1) := by
  classical
  unfold ffac
  have key : ∀ j : Fin n, (((δ + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ)
      = ((δ j).factorial : ℝ) * (if j = i then (δ i : ℝ) + 1 else 1) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
      push_cast
      ring
    · rw [if_neg hj, Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero, mul_one]
  rw [Finset.prod_congr rfl (fun j _ => key j), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i (fun _ => (δ i : ℝ) + 1), if_pos (Finset.mem_univ i)]

theorem X_mul_monomial' (i : Fin n) (δ : Fin n →₀ ℕ) (c : ℝ) :
    (X i : MvPolynomial (Fin n) ℝ) * monomial δ c = monomial (δ + Finsupp.single i 1) c := by
  rw [X, monomial_mul, one_mul, add_comm]

theorem pair_X_mul (P h : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    pair P (X i * h) = pair (pderiv i P) h := by
  induction h using MvPolynomial.induction_on' with
  | monomial δ c =>
    rw [X_mul_monomial', pair_monomial, pair_monomial, coeff_pderiv', ffac_add_single]
    ring
  | add p q hp hq =>
    rw [mul_add, pair_add_right, pair_add_right, hp, hq]

theorem pair_iterate_pderiv (i : Fin n) (m : ℕ) (P h : MvPolynomial (Fin n) ℝ) :
    pair ((pderiv i)^[m] P) h = pair P (X i ^ m * h) := by
  induction m generalizing P with
  | zero => rw [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ', mul_assoc, pair_X_mul]

theorem pair_foldl (α : Fin n → ℕ) (L : List (Fin n)) (P h : MvPolynomial (Fin n) ℝ) :
    pair (L.foldl (fun Q i => (pderiv i)^[α i] Q) P) h
      = pair P ((L.map fun i => (X i : MvPolynomial (Fin n) ℝ) ^ α i).prod * h) := by
  induction L generalizing P with
  | nil => rw [List.foldl_nil, List.map_nil, List.prod_nil, one_mul]
  | cons a L ih =>
    rw [List.foldl_cons, ih, pair_iterate_pderiv, List.map_cons, List.prod_cons, mul_assoc]

theorem pair_multiPDeriv (α : Fin n → ℕ) (P h : MvPolynomial (Fin n) ℝ) :
    pair (multiPDeriv α P) h = pair P (mono α * h) := by
  unfold multiPDeriv mono
  rw [pair_foldl, ← Fin.prod_univ_def]

theorem hankelCoeff_eq (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (γ : Fin n → ℕ) :
    hankelCoeff A d γ = pair ((quadForm A⁻¹) ^ d) (mono γ) := by
  unfold hankelCoeff
  rw [← pair_one, pair_multiPDeriv, mul_one]

theorem pair_quadForm_mul (A : Matrix (Fin n) (Fin n) ℝ) (P h : MvPolynomial (Fin n) ℝ) :
    pair P (quadForm A * h) = pair (lap A P) h := by
  unfold quadForm lap
  rw [Finset.sum_mul, pair_sum_right, pair_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, pair_sum_right, pair_sum_left]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_assoc, mul_assoc, pair_C_mul_right, pair_X_mul, pair_X_mul, pair_smul_left]

theorem pair_quadForm_pow_mul (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (P h : MvPolynomial (Fin n) ℝ) :
    pair P (quadForm A ^ j * h) = pair ((lap A)^[j] P) h := by
  induction j generalizing P with
  | zero => rw [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, pair_quadForm_mul, ih]

theorem coeff_multiPDeriv (α : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (β : Fin n →₀ ℕ) :
    ffac β * coeff β (multiPDeriv α P) = ffac (fs α + β) * coeff (fs α + β) P := by
  have h := pair_multiPDeriv α P (monomial β 1)
  rw [mono_eq_monomial, monomial_mul, pair_monomial, pair_monomial, mul_one, mul_one,
    mul_one] at h
  exact h

/-- the alternating binomial sum `∑_j (-1)^j C(d,j) Q^j D(Q^(d-j))` -/
noncomputable def theta {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (d : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range (d + 1), (((-1 : ℝ) ^ j * (d.choose j : ℝ)) • (Q ^ j * D (Q ^ (d - j))))

theorem alt_choose_real (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) = if d = 0 then 1 else 0 := by
  have h := Int.alternating_sum_range_choose (n := d)
  have h3 := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_ite, Int.cast_zero] at h3
  exact h3

theorem theta_id {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    theta Q id d = if d = 0 then 1 else 0 := by
  unfold theta
  have h : ∀ j ∈ Finset.range (d + 1),
      (((-1 : ℝ) ^ j * (d.choose j : ℝ)) • (Q ^ j * id (Q ^ (d - j))))
        = (((-1 : ℝ) ^ j * (d.choose j : ℝ)) • Q ^ d) := by
    intro j hj
    have hjd : j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    simp only [id]
    rw [← pow_add, Nat.add_sub_cancel' hjd]
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul, alt_choose_real]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd]

theorem theta_succ {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (i : Fin n) (d : ℕ) :
    theta Q (fun P => pderiv i (D P)) (d + 1)
      = pderiv i (theta Q D (d + 1)) + ((d : ℝ) + 1) • (pderiv i Q * theta Q D d) := by
  have key : ∑ j ∈ Finset.range (d + 1 + 1),
      (((-1 : ℝ) ^ j * ((d + 1).choose j : ℝ)) • (pderiv i (Q ^ j) * D (Q ^ (d + 1 - j))))
        = -(((d : ℝ) + 1) • (pderiv i Q * theta Q D d)) := by
    rw [Finset.sum_range_succ']
    have h0 : (((-1 : ℝ) ^ 0 * ((d + 1).choose 0 : ℝ)) •
        (pderiv i (Q ^ 0) * D (Q ^ (d + 1 - 0)))) = 0 := by
      rw [pow_zero Q, pderiv_one, zero_mul, smul_zero]
    rw [h0, add_zero]
    unfold theta
    rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsub : d + 1 - (j + 1) = d - j := by omega
    rw [hsub, pderiv_pow, Nat.add_sub_cancel]
    have hc : (((j + 1 : ℕ) : ℕ) : MvPolynomial (Fin n) ℝ) = C (((j + 1 : ℕ) : ℝ)) :=
      (map_natCast C (j + 1)).symm
    rw [hc]
    simp only [smul_eq_C_mul]
    have hnat : ((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ)
        = ((d + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d j
    have hreal : ((-1 : ℝ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ)
        = -(((d : ℝ) + 1) * ((-1 : ℝ) ^ j * (d.choose j : ℝ))) := by
      have h1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [h1] at hnat
      rw [pow_succ]
      linear_combination ((-1 : ℝ) ^ j) * hnat
    have hC : C ((-1 : ℝ) ^ (j + 1) * ((d + 1).choose (j + 1) : ℝ)) * C (((j + 1 : ℕ) : ℝ))
        = -(C ((d : ℝ) + 1) * C ((-1 : ℝ) ^ j * (d.choose j : ℝ)) :
            MvPolynomial (Fin n) ℝ) := by
      rw [← C_mul, ← C_mul, ← C_neg, hreal]
    linear_combination (Q ^ j * pderiv i Q * D (Q ^ (d - j))) * hC
  have hd : pderiv i (theta Q D (d + 1))
      = ∑ j ∈ Finset.range (d + 1 + 1),
          (((-1 : ℝ) ^ j * ((d + 1).choose j : ℝ)) • (pderiv i (Q ^ j) * D (Q ^ (d + 1 - j))))
        + theta Q (fun P => pderiv i (D P)) (d + 1) := by
    unfold theta
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Derivation.map_smul, pderiv_mul, smul_add]
  rw [hd, key]
  abel

/-- the vanishing / top value property of `theta` -/
def Good {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (k : ℕ)
    (σ : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ d, (k < d → theta Q D d = 0) ∧ (k = d → theta Q D d = (d.factorial : ℝ) • σ)

theorem good_id {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) : Good Q id 0 1 := by
  intro d
  rw [theta_id]
  constructor
  · intro h
    have : d ≠ 0 := by omega
    simp [this]
  · intro h
    subst h
    simp

theorem good_step {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (k : ℕ)
    (σ : MvPolynomial (Fin n) ℝ) (i : Fin n) (hG : Good Q D k σ) :
    Good Q (fun P => pderiv i (D P)) (k + 1) (pderiv i Q * σ) := by
  intro d
  cases d with
  | zero =>
    constructor
    · intro h; omega
    · intro h; omega
  | succ d' =>
    rw [theta_succ]
    constructor
    · intro h
      rw [(hG (d' + 1)).1 (by omega), (hG d').1 (by omega)]
      simp
    · intro h
      have hk : k = d' := by omega
      rw [(hG (d' + 1)).1 (by omega), (hG d').2 hk, map_zero, zero_add, mul_smul_comm,
        smul_smul, Nat.factorial_succ]
      congr 1
      push_cast
      ring

theorem good_iter {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (D : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ) (k : ℕ)
    (σ : MvPolynomial (Fin n) ℝ) (i : Fin n) (hG : Good Q D k σ) (m : ℕ) :
    Good Q (fun P => (pderiv i)^[m] (D P)) (k + m) ((pderiv i Q) ^ m * σ) := by
  induction m with
  | zero =>
    have e : (fun P => (pderiv i)^[0] (D P)) = D := by
      funext P
      rfl
    rw [e, add_zero, pow_zero, one_mul]
    exact hG
  | succ m ih =>
    have e : (fun P => (pderiv i)^[m + 1] (D P))
        = fun P => pderiv i ((fun P => (pderiv i)^[m] (D P)) P) := by
      funext P
      rw [Function.iterate_succ_apply']
    have e2 : (pderiv i Q) ^ (m + 1) * σ = pderiv i Q * ((pderiv i Q) ^ m * σ) := by ring
    rw [e, e2, ← add_assoc]
    exact good_step Q _ (k + m) _ i ih

theorem good_list {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (α : Fin n → ℕ) (L : List (Fin n)) :
    Good Q (fun P => L.foldl (fun Q' i => (pderiv i)^[α i] Q') P) ((L.map α).sum)
      ((L.map fun i => (pderiv i Q) ^ (α i)).prod) := by
  induction L using List.reverseRecOn with
  | nil =>
    have e : (fun P : MvPolynomial (Fin n) ℝ =>
        ([] : List (Fin n)).foldl (fun Q' i => (pderiv i)^[α i] Q') P) = id := by
      funext P
      rfl
    rw [e]
    simpa using good_id Q
  | append_singleton L i ih =>
    have e : (fun P : MvPolynomial (Fin n) ℝ =>
        (L ++ [i]).foldl (fun Q' i => (pderiv i)^[α i] Q') P)
        = fun P => (pderiv i)^[α i]
            ((fun P => L.foldl (fun Q' i => (pderiv i)^[α i] Q') P) P) := by
      funext P
      rw [List.foldl_append]
      rfl
    have e1 : ((L ++ [i]).map α).sum = (L.map α).sum + α i := by simp
    have e2 : ((L ++ [i]).map fun i => (pderiv i Q) ^ (α i)).prod
        = (pderiv i Q) ^ (α i) * (L.map fun i => (pderiv i Q) ^ (α i)).prod := by
      simp [mul_comm]
    rw [e, e1, e2]
    exact good_iter Q _ _ _ i ih (α i)

/-- For `|α| = d`: `∑_j (-1)^j C(d,j) Q^j ∂^α(Q^(d-j)) = d! ∏_i (∂_i Q)^(α i)`, for any polynomial `Q`. -/
theorem binom_deriv {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (d : ℕ) (α : Fin n → ℕ) (hα : ∑ i, α i = d) :
    ∑ j ∈ Finset.range (d + 1), (((-1 : ℝ) ^ j * (d.choose j : ℝ)) • (Q ^ j * multiPDeriv α (Q ^ (d - j))))
      = (d.factorial : ℝ) • ∏ i, (pderiv i Q) ^ (α i) := by
  have h := (good_list Q α (List.finRange n) d).2 (by rw [← Fin.sum_univ_def]; exact hα)
  rw [← Fin.prod_univ_def] at h
  exact h

theorem eval_quadForm (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    eval y (quadForm M) = ∑ a, ∑ b, M a b * y a * y b := by
  simp [quadForm, map_sum]

theorem eval_lin (v y : Fin n → ℝ) : eval y (lin v) = ∑ k, v k * y k := by
  simp [lin, map_sum]

theorem pderiv_lin (v : Fin n → ℝ) (l : Fin n) : pderiv l (lin v) = C (v l) := by
  classical
  simp only [lin, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]
  simp

theorem pderiv_term (c : ℝ) (a b i : Fin n) :
    pderiv i (C c * X a * X b : MvPolynomial (Fin n) ℝ) =
      (if a = i then C c * X b else 0) + (if b = i then C c * X a else 0) := by
  classical
  rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X]
  simp only [Pi.single_apply]
  split_ifs <;> ring

theorem pderiv_quadForm (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (i : Fin n) :
    pderiv i (quadForm M) = (2 : ℝ) • lin (M i) := by
  classical
  have h1 : ∀ a : Fin n, (∑ b : Fin n, (if a = i then C (M a b) * X b else 0) :
      MvPolynomial (Fin n) ℝ) = if a = i then ∑ b, C (M a b) * X b else 0 := by
    intro a
    split_ifs <;> simp
  have h2 : ∀ a : Fin n, (∑ b : Fin n, (if b = i then C (M a b) * X a else 0) :
      MvPolynomial (Fin n) ℝ) = C (M i a) * X a := by
    intro a
    rw [Finset.sum_ite_eq' Finset.univ i (fun b => C (M a b) * X a)]
    simp [hM.apply a i]
  simp only [quadForm, map_sum, pderiv_term, Finset.sum_add_distrib, h1, h2]
  rw [Finset.sum_ite_eq' Finset.univ i (fun a => ∑ b, C (M a b) * X b)]
  simp only [Finset.mem_univ, if_true, lin, two_smul]

/-- `A⁻¹ (A x) = x`, coordinatewise -/
theorem inv_mulVec_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det)
    (x : Fin n → ℝ) (b : Fin n) : ∑ a, A⁻¹ b a * A.mulVec x a = x b := by
  have h : A⁻¹.mulVec (A.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  exact congrFun h b

/-- `A (A⁻¹ x) = x`, coordinatewise -/
theorem mulVec_inv_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det)
    (x : Fin n → ℝ) (i : Fin n) : ∑ l, A i l * (∑ k, A⁻¹ l k * x k) = x i := by
  have h : A.mulVec (A⁻¹.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  exact congrFun h i

theorem key_real (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det) (x : Fin n → ℝ) :
    ∑ i, ∑ l, A i l * ((∑ k, A⁻¹ l k * x k) * (∑ k, A⁻¹ i k * x k)) =
      ∑ a, ∑ b, A⁻¹ a b * x a * x b := by
  have h := mulVec_inv_mulVec A hdet x
  calc ∑ i, ∑ l, A i l * ((∑ k, A⁻¹ l k * x k) * (∑ k, A⁻¹ i k * x k))
      = ∑ i, (∑ l, A i l * (∑ k, A⁻¹ l k * x k)) * (∑ k, A⁻¹ i k * x k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ i, x i * ∑ k, A⁻¹ i k * x k := by simp only [h]
    _ = ∑ a, ∑ b, A⁻¹ a b * x a * x b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring

theorem key_poly (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det) :
    ∑ i, ∑ l, A i l • (lin (A⁻¹ l) * lin (A⁻¹ i)) = quadForm A⁻¹ := by
  apply MvPolynomial.funext
  intro x
  rw [eval_quadForm, ← key_real A hdet x]
  simp only [map_sum, smul_eval, map_mul, eval_lin]

theorem sum_A_inv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det) :
    ∑ i, ∑ l, A i l * A⁻¹ i l = (n : ℝ) := by
  have hM := hA.inv
  have h : ∀ i, ∑ l, A i l * A⁻¹ i l = 1 := by
    intro i
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hM.apply i l]
  simp [h]

theorem pderiv_pow_C (i : Fin n) (f : MvPolynomial (Fin n) ℝ) (m : ℕ) :
    pderiv i (f ^ m) = C (m : ℝ) * f ^ (m - 1) * pderiv i f := by
  rw [pderiv_pow, map_natCast]

theorem lap_quadForm_pow (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det)
    (r : ℕ) :
    lap A ((quadForm A⁻¹) ^ (r + 1)) =
      (2 * ((r : ℝ) + 1) * ((n : ℝ) + 2 * r)) • (quadForm A⁻¹) ^ r := by
  have hQ : ∀ i, pderiv i (quadForm A⁻¹) = C (2 : ℝ) * lin (A⁻¹ i) := by
    intro i
    rw [pderiv_quadForm _ hA.inv, smul_eq_C_mul]
  have hterm : ∀ i l, A i l • pderiv l (pderiv i ((quadForm A⁻¹) ^ (r + 1))) =
      (C ((r + 1 : ℕ) : ℝ) * C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * C (2 : ℝ) * C (2 : ℝ)) *
          (A i l • (lin (A⁻¹ l) * lin (A⁻¹ i))) +
        (C ((r + 1 : ℕ) : ℝ) * (quadForm A⁻¹) ^ r * C (2 : ℝ)) * C (A i l * A⁻¹ i l) := by
    intro i l
    rw [pderiv_pow_C, Nat.add_sub_cancel, hQ, mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_pow_C,
      pderiv_C_mul, pderiv_lin, hQ, smul_eq_C_mul, smul_eq_C_mul, C_mul]
    ring
  have hpow : C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * quadForm A⁻¹ =
      C (r : ℝ) * (quadForm A⁻¹) ^ r := by
    cases r with
    | zero => simp
    | succ s => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  have hC : C (2 * ((r : ℝ) + 1) * ((n : ℝ) + 2 * r)) =
      (C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (2 : ℝ) * C (r : ℝ) +
        C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (n : ℝ) : MvPolynomial (Fin n) ℝ) := by
    simp only [← C_mul, ← C_add]
    congr 1
    push_cast
    ring
  have hsum : (∑ i, ∑ l, C (A i l * A⁻¹ i l) : MvPolynomial (Fin n) ℝ) = C (n : ℝ) := by
    rw [← sum_A_inv A hA hdet]
    simp only [map_sum]
  unfold lap
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [key_poly A hdet, hsum, smul_eq_C_mul, hC]
  calc C ((r + 1 : ℕ) : ℝ) * C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * C (2 : ℝ) * C (2 : ℝ) *
          quadForm A⁻¹ + C ((r + 1 : ℕ) : ℝ) * (quadForm A⁻¹) ^ r * C (2 : ℝ) * C (n : ℝ)
      = C ((r + 1 : ℕ) : ℝ) * C (2 : ℝ) * C (2 : ℝ) *
          (C (r : ℝ) * (quadForm A⁻¹) ^ (r - 1) * quadForm A⁻¹) +
          C ((r + 1 : ℕ) : ℝ) * (quadForm A⁻¹) ^ r * C (2 : ℝ) * C (n : ℝ) := by ring
    _ = _ := by rw [hpow]; ring

theorem lap_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    lap A (c • P) = c • lap A P := by
  unfold lap
  simp only [Derivation.map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm]

theorem lap_iter (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det)
    (d j : ℕ) (hj : j ≤ d) :
    (lap A)^[j] ((quadForm A⁻¹) ^ d) = kap n d j • (quadForm A⁻¹) ^ (d - j) := by
  induction j with
  | zero => simp [kap]
  | succ j ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Function.iterate_succ_apply', ih (by omega), lap_smul]
    have h1 : j + 1 + r - j = r + 1 := by omega
    have h2 : j + 1 + r - (j + 1) = r := by omega
    rw [h1, h2, lap_quadForm_pow A hA hdet r, smul_smul]
    congr 1
    simp only [kap]
    push_cast
    ring

theorem kap_pos (n d j : ℕ) (hj : 2 * j ≤ d) : 0 < kap n d j := by
  induction j with
  | zero => simp [kap]
  | succ j ih =>
    have h := ih (by omega)
    simp only [kap]
    have hd : (2 : ℝ) * ((j : ℝ) + 1) ≤ d := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply mul_pos h
    apply mul_pos <;> linarith

theorem eval_mulVec_quadForm_inv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hdet : IsUnit A.det) (x : Fin n → ℝ) :
    eval (A.mulVec x) (quadForm A⁻¹) = eval x (quadForm A) := by
  rw [eval_quadForm, eval_quadForm]
  have hM := hA.inv
  have h := inv_mulVec_mulVec A hdet x
  calc ∑ a, ∑ b, A⁻¹ a b * A.mulVec x a * A.mulVec x b
      = ∑ b, (∑ a, A⁻¹ b a * A.mulVec x a) * A.mulVec x b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hM.apply b a]
    _ = ∑ b, x b * A.mulVec x b := by simp only [h]
    _ = ∑ a, ∑ b, A a b * x a * x b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

theorem eval_mulVec_pderiv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det)
    (x : Fin n → ℝ) (i : Fin n) :
    eval (A.mulVec x) (pderiv i (quadForm A⁻¹)) = 2 * x i := by
  rw [pderiv_quadForm _ hA.inv, smul_eval, eval_lin, inv_mulVec_mulVec A hdet x i]

theorem eval_lin_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (lin (A.mulVec x)) = eval x (quadForm A) := by
  rw [eval_lin, eval_quadForm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem quadForm_isHomogeneous (M : Matrix (Fin n) (Fin n) ℝ) : (quadForm M).IsHomogeneous 2 := by
  unfold quadForm
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (isHomogeneous_C_mul_X (M i j) i).mul (isHomogeneous_X ℝ j)

theorem lin_isHomogeneous (v : Fin n → ℝ) : (lin v).IsHomogeneous 1 := by
  unfold lin
  exact IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k

theorem mem_multiIndexFinset (k : ℕ) (β : Fin n → ℕ) : β ∈ multiIndexFinset n k ↔ ∑ i, β i = k := by
  unfold multiIndexFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have hle : β i ≤ ∑ j, β j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem coeff_mono (α : Fin n → ℕ) (γ : Fin n →₀ ℕ) : coeff γ (mono α) = if fs α = γ then (1 : ℝ) else 0 := by
  classical
  rw [mono_eq_monomial, coeff_monomial]

theorem fs_injective : Function.Injective (fs : (Fin n → ℕ) → (Fin n →₀ ℕ)) := by
  intro a b h
  exact Finsupp.equivFunOnFinite.symm.injective h

theorem fs_coe (m : Fin n →₀ ℕ) : fs (⇑m) = m := by
  ext i
  rfl

theorem eval_mono (x : Fin n → ℝ) (β : Fin n → ℕ) : eval x (mono β) = ∏ i, x i ^ β i := by
  unfold mono
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, eval_X]

theorem supp_of_isHomogeneous {P : MvPolynomial (Fin n) ℝ} {k : ℕ} (h : P.IsHomogeneous k) :
    ∀ γ : Fin n →₀ ℕ, coeff γ P ≠ 0 → ∑ i, γ i = k := by
  intro γ hγ
  by_contra hne
  apply hγ
  apply h.coeff_eq_zero
  rw [Finsupp.degree_eq_sum]
  exact hne

theorem hom_expand {G : MvPolynomial (Fin n) ℝ} {k : ℕ} (hG : ∀ γ : Fin n →₀ ℕ, coeff γ G ≠ 0 → ∑ i, γ i = k) :
    G = ∑ β ∈ multiIndexFinset n k, C (coeff (fs β) G) * mono β := by
  classical
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_mono]
  by_cases hm : ∑ i, m i = k
  · rw [Finset.sum_eq_single (⇑m)]
    · rw [fs_coe, if_pos rfl, mul_one]
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro h
      apply hb
      rw [← h]
      rfl
    · intro h
      exfalso
      apply h
      rw [mem_multiIndexFinset]
      exact hm
  · have h0 : coeff m G = 0 := by
      by_contra h
      exact hm (hG m h)
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg, mul_zero]
    intro h
    apply hm
    rw [← h]
    exact (mem_multiIndexFinset k b).1 hb

theorem eval_expand {G : MvPolynomial (Fin n) ℝ} {k : ℕ} (hG : ∀ γ : Fin n →₀ ℕ, coeff γ G ≠ 0 → ∑ i, γ i = k)
    (x : Fin n → ℝ) : eval x G = ∑ β ∈ multiIndexFinset n k, coeff (fs β) G * ∏ i, x i ^ β i := by
  conv_lhs => rw [hom_expand hG]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [map_mul, eval_C, eval_mono]

theorem piAntidiag_univ_eq (k : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin n)) k = multiIndexFinset n k := by
  ext β
  rw [Finset.mem_piAntidiag, mem_multiIndexFinset]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun i _ => Finset.mem_univ i⟩

theorem lin_pow_expand (a : Fin n → ℝ) (k : ℕ) :
    lin a ^ k = ∑ β ∈ multiIndexFinset n k,
      C ((Nat.multinomial Finset.univ β : ℝ) * ∏ i, a i ^ β i) * mono β := by
  unfold lin
  rw [Finset.sum_pow_eq_sum_piAntidiag, piAntidiag_univ_eq]
  apply Finset.sum_congr rfl
  intro β _
  unfold mono
  rw [map_mul, map_natCast, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, map_pow]

theorem pair_lin_pow {P : MvPolynomial (Fin n) ℝ} {k : ℕ} (hP : ∀ γ : Fin n →₀ ℕ, coeff γ P ≠ 0 → ∑ i, γ i = k)
    (a : Fin n → ℝ) : pair P (lin a ^ k) = (k.factorial : ℝ) * eval a P := by
  rw [lin_pow_expand, pair_sum_right, eval_expand hP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β hβ
  rw [pair_C_mul_right, mono_eq_monomial, pair_monomial]
  have hsum : ∑ i, β i = k := (mem_multiIndexFinset k β).1 hβ
  have hspec : (∏ i, ((β i).factorial : ℝ)) * (Nat.multinomial Finset.univ β : ℝ)
      = (k.factorial : ℝ) := by
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) β
    rw [hsum] at h
    exact_mod_cast h
  have hff : ffac (fs β) = ∏ i, ((β i).factorial : ℝ) := rfl
  rw [hff, ← hspec]
  ring

/-- If every real point admits a solution `w` of `B w = v(x)` with `v(x) · w = c0 q(x)^d`, then `B` is
invertible and the kernel polynomial is `c0 q^d`. -/
theorem reduction (d : ℕ) (B : Matrix (MultiIndex n d) (MultiIndex n d) ℝ) (c0 : ℝ)
    (qA : MvPolynomial (Fin n) ℝ)
    (hw : ∀ x : Fin n → ℝ, ∃ w : MultiIndex n d → ℝ,
      (∀ α, ∑ β, B α β * w β = ∏ i, x i ^ α.1 i) ∧
      ∑ α, (∏ i, x i ^ α.1 i) * w α = c0 * (eval x qA) ^ d) :
    IsUnit B.det ∧
      ∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
        C (B⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i)) = C c0 * qA ^ d := by
  have hdet : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨φ, hφ, hφB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hφ
    have hp : (∑ α : MultiIndex n d, C (φ α) * mono α.1) = 0 := by
      apply MvPolynomial.funext
      intro x
      obtain ⟨w, hw1, _⟩ := hw x
      rw [map_sum, map_zero]
      have h1 : ∀ α : MultiIndex n d,
          eval x (C (φ α) * mono α.1) = φ α * ∑ β, B α β * w β := by
        intro α
        rw [hw1 α, map_mul, eval_C, eval_mono]
      rw [Finset.sum_congr rfl (fun α _ => h1 α)]
      have h2 : ∑ α, φ α * ∑ β, B α β * w β = ∑ β, (∑ α, φ α * B α β) * w β := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro β _
        apply Finset.sum_congr rfl
        intro α _
        ring
      rw [h2]
      apply Finset.sum_eq_zero
      intro β _
      have h3 := congrFun hφB β
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h3
      rw [h3, zero_mul]
    funext α
    have h4 := congrArg (coeff (fs α.1)) hp
    rw [coeff_sum, coeff_zero] at h4
    simp only [coeff_C_mul, coeff_mono] at h4
    rw [Finset.sum_eq_single α] at h4
    · simpa using h4
    · intro β _ hβ
      rw [if_neg, mul_zero]
      intro h
      exact hβ (Subtype.ext (fs_injective h))
    · intro h
      exact absurd (Finset.mem_univ α) h
  refine ⟨hdet, ?_⟩
  apply MvPolynomial.funext
  intro x
  obtain ⟨w, hw1, hw2⟩ := hw x
  have hBw : B.mulVec w = fun α => ∏ i, x i ^ α.1 i := by
    funext α
    simp only [Matrix.mulVec, dotProduct]
    exact hw1 α
  have hw' : ∀ α, w α = ∑ β, B⁻¹ α β * ∏ i, x i ^ β.1 i := by
    intro α
    have h5 : w = B⁻¹.mulVec (fun α => ∏ i, x i ^ α.1 i) := by
      rw [← hBw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet, Matrix.one_mulVec]
    conv_lhs => rw [h5]
    simp only [Matrix.mulVec, dotProduct]
  simp only [map_sum, map_mul, eval_C, map_pow, map_prod, eval_X]
  rw [← hw2]
  apply Finset.sum_congr rfl
  intro α _
  rw [hw' α, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  have h6 : ∏ i, x i ^ (α.1 i + β.1 i) = (∏ i, x i ^ α.1 i) * ∏ i, x i ^ β.1 i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add]
  rw [h6]
  ring

/-- Pairing the kernel polynomial with `Q^d` gives the number of multi-indices. -/
theorem trace_identity (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (hdet : IsUnit (hankelMatrix A d).det) :
    pair ((quadForm A⁻¹) ^ d)
      (∑ α : MultiIndex n d, ∑ β : MultiIndex n d,
        C ((hankelMatrix A d)⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i)))
      = Fintype.card (MultiIndex n d) := by
  rw [pair_sum_right]
  have h1 : ∀ α : MultiIndex n d,
      pair ((quadForm A⁻¹) ^ d)
        (∑ β : MultiIndex n d, C ((hankelMatrix A d)⁻¹ α β) * (∏ i : Fin n, X i ^ (α.1 i + β.1 i)))
        = ((hankelMatrix A d)⁻¹ * hankelMatrix A d) α α := by
    intro α
    rw [pair_sum_right, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro β _
    rw [pair_C_mul_right]
    congr 1
    have h2 : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (α.1 i + β.1 i))
        = mono (fun i => β.1 i + α.1 i) := by
      unfold mono
      apply Finset.prod_congr rfl
      intro i _
      rw [add_comm]
    rw [h2, ← hankelCoeff_eq]
    rfl
  rw [Finset.sum_congr rfl (fun α _ => h1 α), Matrix.nonsing_inv_mul _ hdet]
  simp

/-- the coefficients of the explicit solution -/
noncomputable def eps (n d j : ℕ) : ℝ :=
  (-1) ^ j * (d.choose j : ℝ) / ((d.factorial : ℝ) * 2 ^ d * kap n d j * ((d - 2 * j).factorial : ℝ))

/-- the proportionality constant -/
noncomputable def c0 (n d : ℕ) : ℝ := ∑ j ∈ Finset.range (d / 2 + 1), eps n d j

/-- the explicit solution polynomial -/
noncomputable def Gpoly (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (x : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    C (eps n d j * (eval x (quadForm A)) ^ j) * (quadForm A ^ j * lin (A.mulVec x) ^ (d - 2 * j))

theorem Gpoly_supp (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) (x : Fin n → ℝ) :
    ∀ γ : Fin n →₀ ℕ, coeff γ (Gpoly A d x) ≠ 0 → ∑ i, γ i = d := by
  apply supp_of_isHomogeneous
  unfold Gpoly
  apply IsHomogeneous.sum
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 := (isHomogeneous_C (Fin n) (eps n d j * (eval x (quadForm A)) ^ j)).mul
    (((quadForm_isHomogeneous A).pow j).mul ((lin_isHomogeneous (A.mulVec x)).pow (d - 2 * j)))
  have h2 : 0 + (2 * j + 1 * (d - 2 * j)) = d := by omega
  rw [h2] at h1
  exact h1

/-- derivatives of order `d` of `Q^(d-j)` live in degree `d - 2j` -/
theorem deriv_supp (M : Matrix (Fin n) (Fin n) ℝ) (d j : ℕ) (α : Fin n → ℕ) (hα : ∑ i, α i = d) :
    ∀ γ : Fin n →₀ ℕ, coeff γ (multiPDeriv α ((quadForm M) ^ (d - j))) ≠ 0 →
      d + ∑ i, γ i = 2 * (d - j) := by
  intro γ hγ
  have h1 := coeff_multiPDeriv α ((quadForm M) ^ (d - j)) γ
  have h2 : coeff (fs α + γ) ((quadForm M) ^ (d - j)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact hγ ((mul_eq_zero.mp h1).resolve_left (ffac_pos γ).ne')
  have h3 := supp_of_isHomogeneous ((quadForm_isHomogeneous M).pow (d - j)) _ h2
  have h4 : ∑ i, (fs α + γ) i = ∑ i, α i + ∑ i, γ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [fs]
  rw [h4, hα] at h3
  omega

theorem key (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hdet : IsUnit A.det) (d : ℕ)
    (x : Fin n → ℝ) :
    ∃ w : MultiIndex n d → ℝ,
      (∀ α, ∑ β, hankelMatrix A d α β * w β = ∏ i, x i ^ α.1 i) ∧
      ∑ α, (∏ i, x i ^ α.1 i) * w α = c0 n d * (eval x (quadForm A)) ^ d := by
  refine ⟨fun β => coeff (fs β.1) (Gpoly A d x), ?_, ?_⟩
  · intro α
    have hα : ∑ i, α.1 i = d := (mem_multiIndexFinset d α.1).mp α.2
    -- step 1: the left side is a pairing
    have h1 : ∑ β : MultiIndex n d, hankelMatrix A d α β * coeff (fs β.1) (Gpoly A d x)
        = pair ((quadForm A⁻¹) ^ d) (mono α.1 * Gpoly A d x) := by
      conv_rhs => rw [hom_expand (Gpoly_supp A d x)]
      rw [Finset.mul_sum, pair_sum_right, ← Finset.sum_coe_sort (multiIndexFinset n d)]
      apply Finset.sum_congr rfl
      intro β _
      rw [mul_left_comm, pair_C_mul_right, ← mono_add, ← hankelCoeff_eq, mul_comm]
      rfl
    -- step 2: evaluate the pairing term by term
    have h2 : pair ((quadForm A⁻¹) ^ d) (mono α.1 * Gpoly A d x)
        = ∑ j ∈ Finset.range (d / 2 + 1),
          (eps n d j * (eval x (quadForm A)) ^ j) * (kap n d j * (((d - 2 * j).factorial : ℝ) *
            eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j))))) := by
      unfold Gpoly
      rw [Finset.mul_sum, pair_sum_right]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [mul_left_comm, pair_C_mul_right]
      congr 1
      rw [mul_left_comm, pair_quadForm_pow_mul, lap_iter A hA hdet d j (by omega), pair_smul_left]
      congr 1
      rw [← pair_multiPDeriv]
      apply pair_lin_pow
      intro γ hγ
      have h := deriv_supp A⁻¹ d j α.1 hα γ hγ
      omega
    -- step 3: the binomial identity evaluated at `A x`
    have h3 := congrArg (eval (A.mulVec x)) (binom_deriv (quadForm A⁻¹) d α.1 hα)
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_pow, map_prod,
      eval_mulVec_quadForm_inv A hA hdet x, eval_mulVec_pderiv A hA hdet x] at h3
    have hvan : ∀ j ∈ Finset.range (d + 1), j ∉ Finset.range (d / 2 + 1) →
        multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)) = 0 := by
      intro j hj hj'
      rw [Finset.mem_range] at hj hj'
      ext γ
      rw [coeff_zero]
      by_contra hγ
      have h := deriv_supp A⁻¹ d j α.1 hα γ hγ
      omega
    have hsub : Finset.range (d / 2 + 1) ⊆ Finset.range (d + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    have h4 : ∑ j ∈ Finset.range (d / 2 + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) *
          ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j))))
        = ∑ j ∈ Finset.range (d + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) *
          ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)))) := by
      apply Finset.sum_subset hsub
      intro j hj hj'
      rw [hvan j hj hj', map_zero, mul_zero, mul_zero]
    have hprod : ∏ i, (2 * x i) ^ (α.1 i) = 2 ^ d * ∏ i, x i ^ α.1 i := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hα]
    rw [← h4, hprod] at h3
    rw [h1, h2]
    have h5 : ∑ j ∈ Finset.range (d / 2 + 1),
          (eps n d j * (eval x (quadForm A)) ^ j) * (kap n d j * (((d - 2 * j).factorial : ℝ) *
            eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)))))
        = (∑ j ∈ Finset.range (d / 2 + 1), ((-1 : ℝ) ^ j * (d.choose j : ℝ)) *
          ((eval x (quadForm A)) ^ j * eval (A.mulVec x) (multiPDeriv α.1 ((quadForm A⁻¹) ^ (d - j)))))
          / ((d.factorial : ℝ) * 2 ^ d) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hk : kap n d j ≠ 0 := (kap_pos n d j (by omega)).ne'
      have hf : ((d - 2 * j).factorial : ℝ) ≠ 0 := by positivity
      have hd : (d.factorial : ℝ) ≠ 0 := by positivity
      unfold eps
      field_simp
    rw [h5, h3]
    have hd : (d.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · have hsum : ∑ α : MultiIndex n d, (∏ i, x i ^ α.1 i) * coeff (fs α.1) (Gpoly A d x)
        = eval x (Gpoly A d x) := by
      rw [eval_expand (Gpoly_supp A d x) x, ← Finset.sum_coe_sort (multiIndexFinset n d)]
      apply Finset.sum_congr rfl
      intro α _
      ring
    rw [hsum]
    unfold Gpoly c0
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, eval_C, map_mul, map_pow, map_pow, eval_lin_mulVec]
    have hp : (eval x (quadForm A)) ^ j * ((eval x (quadForm A)) ^ j * (eval x (quadForm A)) ^ (d - 2 * j))
        = (eval x (quadForm A)) ^ d := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [mul_assoc, hp]

end Mo389678Proof


open Mo389678Proof OMA.S_mo_389678 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_389678.main := by
  intro n d A hA hdet
  by_cases hne : Nonempty (MultiIndex n d)
  · have hred := reduction d (hankelMatrix A d) (c0 n d) (quadForm A) (fun x => key A hA hdet d x)
    refine ⟨hred.1, c0 n d, ?_, hred.2⟩
    intro hc
    have htr := trace_identity A d hred.1
    rw [hred.2, hc, map_zero, zero_mul, pair_zero_right] at htr
    have hpos : (0 : ℝ) < Fintype.card (MultiIndex n d) := by exact_mod_cast Fintype.card_pos
    linarith
  · have hemp : IsEmpty (MultiIndex n d) := not_nonempty_iff.mp hne
    have hnd : n = 0 ∧ d ≠ 0 := by
      by_contra hcon
      apply hne
      by_cases hd : d = 0
      · exact ⟨⟨fun _ => 0, (mem_multiIndexFinset d _).mpr (by simp [hd])⟩⟩
      · have hn : n ≠ 0 := fun h => hcon ⟨h, hd⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact ⟨⟨fun i => if i = 0 then d else 0, (mem_multiIndexFinset d _).mpr (by simp)⟩⟩
    obtain ⟨hn0, hd0⟩ := hnd
    subst hn0
    refine ⟨by simp, 1, one_ne_zero, ?_⟩
    have hq : quadForm A = 0 := by simp [quadForm]
    rw [hq, zero_pow hd0, mul_zero]
    simp
