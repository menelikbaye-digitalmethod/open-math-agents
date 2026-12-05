import OMAStatements.S_mo_346239
import Mathlib

namespace MO346239

open Matrix

/-- quadratic form -/
def Q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

lemma Q_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = Q M x := by
  simp [Q, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma psd_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x, 0 ≤ Q M x := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [Q_eq]

lemma pd_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x, x ≠ 0 → 0 < Q M x := by
  rw [posDef_iff_dotProduct_mulVec]
  simp only [Q_eq]

/-- the gcd matrix -/
def G (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Nat.gcd (i.val + 1) (j.val + 1) : ℝ)

/-- indicator of the multiples of `e` -/
def ind {n : ℕ} (e : ℕ) (i : Fin n) : ℝ := if e ∣ i.val + 1 then 1 else 0

lemma gcd_sum {n : ℕ} (i j : Fin n) :
    G n i j = ∑ e ∈ Finset.range (n + 1), (Nat.totient e : ℝ) * ind e i * ind e j := by
  have hdiv : (Nat.gcd (i.val + 1) (j.val + 1)).divisors =
      (Finset.range (n + 1)).filter (fun e => e ∣ i.val + 1 ∧ e ∣ j.val + 1) := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨h, -⟩
      refine ⟨?_, h⟩
      have := Nat.le_of_dvd (Nat.succ_pos _) h.1
      have := i.isLt
      omega
    · rintro ⟨-, h⟩
      exact ⟨h, (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)).ne'⟩
  have h := Nat.sum_totient (Nat.gcd (i.val + 1) (j.val + 1))
  rw [hdiv, Finset.sum_filter] at h
  simp only [G, of_apply]
  rw [← h]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ind]
  split_ifs <;> simp_all

lemma Q_gcd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Q (G n ⊙ M) x = ∑ e ∈ Finset.range (n + 1),
      (Nat.totient e : ℝ) * Q M (fun i => ind e i * x i) := by
  simp only [Q, hadamard_apply, gcd_sum, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm (s := Finset.range (n + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.range (n + 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ind]
  split_ifs <;> ring

lemma G_hadamard_psd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ x, 0 ≤ Q M x) (x : Fin n → ℝ) :
    0 ≤ Q (G n ⊙ M) x := by
  rw [Q_gcd]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hM _)

lemma G_hadamard_pd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ x, 0 ≤ Q M x)
    (hdiag : ∀ i, 0 < M i i) (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < Q (G n ⊙ M) x := by
  rw [Q_gcd]
  refine Finset.sum_pos' (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hM _)) ?_
  have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  set L := (Finset.univ.filter fun i => x i ≠ 0).max' hne with hL
  have hLmem := Finset.max'_mem _ hne
  rw [← hL] at hLmem
  have hxL : x L ≠ 0 := by simpa using hLmem
  have hy : (fun i => ind (L.val + 1) i * x i) = Pi.single L (x L) := by
    funext i
    by_cases hi : i = L
    · subst hi
      simp [ind]
    · rw [Pi.single_apply, if_neg hi]
      by_cases hxi : x i = 0
      · simp [hxi]
      · have hle : i ≤ L := Finset.le_max' _ _ (by simp [hxi])
        have hlt : i.val < L.val := lt_of_le_of_ne hle (fun h => hi (Fin.ext h))
        have : ¬ (L.val + 1 ∣ i.val + 1) := fun h => by
          have := Nat.le_of_dvd (Nat.succ_pos _) h
          omega
        simp [ind, this]
  refine ⟨L.val + 1, by simp [Finset.mem_range], ?_⟩
  rw [hy]
  have : Q M (Pi.single L (x L)) = x L * M L L * x L := by
    simp only [Q, Pi.single_apply]
    simp
  rw [this, show x L * M L L * x L = (x L * x L) * M L L by ring]
  exact mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.succ_pos _)))
    (mul_pos (mul_self_pos.mpr hxL) (hdiag L))


lemma cauchy_psd {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, y i * (1 / ((i : ℝ) + (j : ℝ) + 2)) * y j := by
  have h1 : ∀ t : ℝ, t * (∑ i : Fin n, y i * t ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (y i * y j) * t ^ ((i : ℕ) + (j : ℕ) + 1) := by
    intro t
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∫ t in (0 : ℝ)..1, t * (∑ i : Fin n, y i * t ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, y i * (1 / ((i : ℝ) + (j : ℝ) + 2)) * y j := by
    simp_rw [h1]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (by fun_prop :
      Continuous fun t : ℝ => ∑ j : Fin n, (y i * y j) * t ^ ((i : ℕ) + (j : ℕ) + 1)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop :
      Continuous fun t : ℝ => (y i * y j) * t ^ ((i : ℕ) + (j : ℕ) + 1)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    have : (0 : ℝ) < (i : ℝ) + (j : ℝ) + 2 := by positivity
    field_simp
    ring
  rw [← h2]
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
  have := ht.1
  positivity

/-- the matrix `2 / (a b (a + b))` -/
noncomputable def H (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 2 / (((i : ℝ) + 1) * ((j : ℝ) + 1) * (((i : ℝ) + 1) + ((j : ℝ) + 1)))

lemma H_psd {n : ℕ} (x : Fin n → ℝ) : 0 ≤ Q (H n) x := by
  have : Q (H n) x = 2 * ∑ i : Fin n, ∑ j : Fin n,
      (x i / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + (j : ℝ) + 2)) * (x j / ((j : ℝ) + 1)) := by
    simp only [Q, H, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have : (0 : ℝ) < (i : ℝ) + (j : ℝ) + 2 := by positivity
    field_simp
    ring
  rw [this]
  exact mul_nonneg zero_le_two (cauchy_psd _)

lemma G_herm (n : ℕ) : (G n).IsHermitian :=
  IsHermitian.ext fun i j => by simp [G, Nat.gcd_comm]

lemma H_herm (n : ℕ) : (H n).IsHermitian :=
  IsHermitian.ext fun i j => by
    simp only [H, of_apply, star_trivial]
    ring

/-- the matrix `K = 2 gcd(a,b)^3 / (a b (a + b))` -/
noncomputable def K (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := G n ⊙ (G n ⊙ (G n ⊙ H n))

lemma K_herm (n : ℕ) : (K n).IsHermitian :=
  (G_herm n).hadamard ((G_herm n).hadamard ((G_herm n).hadamard (H_herm n)))

lemma K_pd {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < Q (K n) x := by
  refine G_hadamard_pd _ (G_hadamard_psd _ (G_hadamard_psd _ H_psd)) (fun i => ?_) x hx
  simp only [hadamard_apply, G, H, of_apply, Nat.gcd_self]
  push_cast
  positivity

lemma K_psd {n : ℕ} : (K n).PosSemidef := by
  rw [psd_iff]
  exact ⟨K_herm n, fun x => G_hadamard_psd _ (G_hadamard_psd _ (G_hadamard_psd _ H_psd)) x⟩

lemma Kpow_psd {n : ℕ} (m : ℕ) : (Matrix.of fun i j => K n i j ^ m).PosSemidef := by
  induction m with
  | zero =>
    rw [psd_iff]
    refine ⟨IsHermitian.ext fun i j => by simp, fun x => ?_⟩
    have : Q (Matrix.of fun i j => K n i j ^ 0) x = (∑ i, x i) ^ 2 := by
      simp only [Q, of_apply, pow_zero, mul_one, sq, Finset.sum_mul_sum]
    rw [this]
    positivity
  | succ m ih =>
    have : (Matrix.of fun i j => K n i j ^ (m + 1)) = K n ⊙ (Matrix.of fun i j => K n i j ^ m) := by
      ext i j
      simp [pow_succ, mul_comm]
    rw [this]
    exact K_psd.hadamard ih

lemma Q_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Q (Matrix.of fun i j => Real.exp (A i j)) x =
      ∑' m : ℕ, Q (Matrix.of fun i j => A i j ^ m) x / (m.factorial : ℝ) := by
  have hexp : ∀ t : ℝ, Real.exp t = ∑' m : ℕ, t ^ m / (m.factorial : ℝ) := by
    intro t
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs : ∀ i j, Summable (fun m : ℕ => x i * (A i j ^ m / (m.factorial : ℝ)) * x j) :=
    fun i j => ((Real.summable_pow_div_factorial _).mul_left _).mul_right _
  have h1 : ∀ m : ℕ, Q (Matrix.of fun i j => A i j ^ m) x / (m.factorial : ℝ) =
      ∑ i, ∑ j, x i * (A i j ^ m / (m.factorial : ℝ)) * x j := by
    intro m
    simp only [Q, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h1]
  simp only [Q, of_apply]
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hs i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum (fun j _ => hs i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hexp, ← Summable.tsum_mul_left _ (Real.summable_pow_div_factorial _),
    ← Summable.tsum_mul_right _ ((Real.summable_pow_div_factorial _).mul_left _)]

lemma E_pd {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < Q (Matrix.of fun i j => Real.exp (K n i j)) x := by
  rw [Q_exp]
  have hnn : ∀ m : ℕ, 0 ≤ Q (Matrix.of fun i j => K n i j ^ m) x / (m.factorial : ℝ) := fun m =>
    div_nonneg (((psd_iff _).mp (Kpow_psd m)).2 x) (Nat.cast_nonneg _)
  have hsum : Summable fun m : ℕ => Q (Matrix.of fun i j => K n i j ^ m) x / (m.factorial : ℝ) := by
    have : (fun m : ℕ => Q (Matrix.of fun i j => K n i j ^ m) x / (m.factorial : ℝ)) =
        fun m => ∑ i, ∑ j, x i * (K n i j ^ m / (m.factorial : ℝ)) * x j := by
      funext m
      simp only [Q, of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this]
    exact summable_sum fun i _ => summable_sum fun j _ =>
      ((Real.summable_pow_div_factorial _).mul_left _).mul_right _
  have h1 := hsum.le_tsum 1 (fun j _ => hnn j)
  have h2 : Q (Matrix.of fun i j => K n i j ^ 1) x / ((1 : ℕ).factorial : ℝ) = Q (K n) x := by
    simp [Q]
  rw [h2] at h1
  exact lt_of_lt_of_le (K_pd x hx) h1

lemma Z_eq (n : ℕ) (i j : Fin n) :
    OMA.S_mo_346239.Z n i j = Real.exp (-1) * Real.exp (K n i j) := by
  rw [← Real.exp_add]
  simp only [OMA.S_mo_346239.Z, OMA.S_mo_346239.d, K, G, H, hadamard_apply, of_apply]
  congr 1
  push_cast
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  field_simp
  ring

end MO346239

open MO346239 in
theorem OMA.solution : type_of% @OMA.S_mo_346239.main := by
  intro n
  have hpd : (OMA.S_mo_346239.Z n).PosDef := by
    rw [pd_iff]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
    · rw [star_trivial, Z_eq, Z_eq]
      congr 2
      simpa using ((K_herm n).apply j i).symm
    · have : Q (OMA.S_mo_346239.Z n) x =
          Real.exp (-1) * Q (Matrix.of fun i j => Real.exp (K n i j)) x := by
        simp only [Q, Z_eq, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this]
      exact mul_pos (Real.exp_pos _) (E_pd x hx)
  exact ⟨hpd, hpd.isUnit⟩
