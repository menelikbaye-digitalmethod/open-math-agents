import OMAStatements.S_mo_440706
import Mathlib

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.MO440706

/-! ## Operator norm from a coordinate bound -/

lemma norm_sq_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ x : n → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ d * ∑ j, x j ^ 2) :
    ‖M‖ ^ 2 ≤ d := by
  have hc : ‖M‖ ≤ Real.sqrt d := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg d) fun x => ?_
    have hx := h (WithLp.ofLp x)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hd,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.toEuclideanLin_apply] using hx
  calc ‖M‖ ^ 2 ≤ Real.sqrt d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = d := Real.sq_sqrt hd

/-! ## Signs and characters -/

/-- The sign `(-1)^b`. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]

lemma sum_sg : ∑ b : Bool, sg b = 0 := by simp [sg]

/-- The character of `(Fin N → Bool)` attached to the set `S`. -/
def chi {N : ℕ} (S : Fin N → Bool) (k : Fin N → Bool) : ℝ := ∏ i, sg (S i && k i)

lemma chi_mul_self {N : ℕ} (S k : Fin N → Bool) : chi S k * chi S k = 1 := by
  rw [chi, ← Finset.prod_mul_distrib]
  simp [sg_mul_self]

lemma abs_chi {N : ℕ} (S k : Fin N → Bool) : |chi S k| = 1 := by
  rw [chi, Finset.abs_prod]
  simp [abs_sg]

lemma sum_chi_mul {N : ℕ} (S T : Fin N → Bool) :
    ∑ k : Fin N → Bool, chi S k * chi T k = if S = T then 2 ^ N else 0 := by
  have h1 : ∀ k : Fin N → Bool, chi S k * chi T k = ∏ i, (sg (S i && k i) * sg (T i && k i)) :=
    fun k => by rw [chi, chi, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => sg (S i && b) * sg (T i && b))]
  have h2 : ∀ i, ∑ b : Bool, sg (S i && b) * sg (T i && b) = if S i = T i then 2 else 0 := by
    intro i
    cases S i <;> cases T i <;> norm_num [sg]
  simp_rw [h2]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, S i ≠ T i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## The construction -/

/-- `m = log₂ p`, so that the block of the first `2^m ≤ p` coordinates is used. -/
def lg (p : ℕ) : ℕ := Nat.log 2 p

/-- Binary digits of a coordinate of the first block. -/
def digits (p : ℕ) (j : Fin p) : Fin (lg p) → Fin 2 :=
  if h : (j : ℕ) < 2 ^ lg p then finFunctionFinEquiv.symm ⟨j, h⟩ else 0

/-- The set of bits used by coordinate `j`: its binary digits if `j < 2^m`,
and a private bit otherwise. -/
def mem (p : ℕ) (j : Fin p) : Fin (lg p + p) → Bool :=
  Fin.addCases (fun i : Fin (lg p) => decide ((j : ℕ) < 2 ^ lg p) && (digits p j i == 1))
    (fun t : Fin p => decide (¬ (j : ℕ) < 2 ^ lg p) && (t == j))

lemma mem_injective (p : ℕ) : Function.Injective (mem p) := by
  intro j l h
  by_cases hj : (j : ℕ) < 2 ^ lg p <;> by_cases hl : (l : ℕ) < 2 ^ lg p
  · have hd : digits p j = digits p l := by
      funext i
      have := congrFun h (Fin.castAdd p i)
      simp only [mem, Fin.addCases_left, hj, hl, decide_true, Bool.true_and] at this
      have h2 : ∀ a b : Fin 2, (a == 1) = (b == 1) → a = b := by decide
      exact h2 _ _ this
    simp only [digits, hj, hl, dif_pos] at hd
    have := finFunctionFinEquiv.symm.injective hd
    exact Fin.ext (by simpa using this)
  · have := congrFun h (Fin.natAdd (lg p) l)
    simp [mem, hj, hl] at this
  · have := congrFun h (Fin.natAdd (lg p) j)
    simp [mem, hj, hl] at this
  · have := congrFun h (Fin.natAdd (lg p) j)
    simp [mem, hj, hl] at this
    exact this

/-- The probability space for dimension `p`. -/
abbrev Om (p : ℕ) : Type := Bool × (Fin (lg p + p) → Bool)

noncomputable def mu (p : ℕ) : Measure (Om p) := (PMF.uniformOfFintype (Om p)).toMeasure

instance (p : ℕ) : IsProbabilityMeasure (mu p) := by
  unfold mu
  infer_instance

/-- The random vector. -/
noncomputable def yy (p : ℕ) (j : Fin p) (ω : Om p) : ℝ := sg ω.1 * chi (mem p j) ω.2

/-- The matrix: its first row averages the first `2^m` coordinates. -/
noncomputable def AA (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := fun i j =>
  if (i : ℕ) = 0 ∧ (j : ℕ) < 2 ^ lg p then 1 / Real.sqrt (2 ^ lg p) else 0

lemma integral_mu (p : ℕ) (f : Om p → ℝ) :
    ∫ ω, f ω ∂(mu p) = (∑ ω, f ω) / Fintype.card (Om p) := by
  rw [mu, PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, div_eq_inv_mul, Finset.mul_sum]

lemma card_Om (p : ℕ) : (Fintype.card (Om p) : ℝ) = 2 * 2 ^ (lg p + p) := by
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]

lemma sum_Om (p : ℕ) (f : Bool → (Fin (lg p + p) → Bool) → ℝ) :
    ∑ ω : Om p, f ω.1 ω.2 = ∑ e : Bool, ∑ k : Fin (lg p + p) → Bool, f e k :=
  Fintype.sum_prod_type _

lemma abs_yy (p : ℕ) (j : Fin p) (ω : Om p) : |yy p j ω| = 1 := by
  rw [yy, abs_mul, abs_sg, abs_chi, one_mul]

lemma yy_sq (p : ℕ) (j : Fin p) (ω : Om p) : yy p j ω ^ 2 = 1 := by
  have := abs_yy p j ω
  nlinarith [sq_abs (yy p j ω)]

lemma mean_yy (p : ℕ) (j : Fin p) : ∫ ω, yy p j ω ∂(mu p) = 0 := by
  rw [integral_mu]
  have : ∑ ω : Om p, yy p j ω = 0 := by
    simp only [yy]
    rw [sum_Om p (fun e k => sg e * chi (mem p j) k)]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_sg, zero_mul]
  rw [this, zero_div]

lemma cov_yy (p : ℕ) (i j : Fin p) (hij : i ≠ j) :
    ∫ ω, yy p i ω * yy p j ω ∂(mu p) = 0 := by
  rw [integral_mu]
  have : ∑ ω : Om p, yy p i ω * yy p j ω = 0 := by
    have e : ∀ ω : Om p, yy p i ω * yy p j ω = chi (mem p i) ω.2 * chi (mem p j) ω.2 := by
      intro ω
      simp only [yy]
      have := sg_mul_self ω.1
      calc sg ω.1 * chi (mem p i) ω.2 * (sg ω.1 * chi (mem p j) ω.2)
          = (sg ω.1 * sg ω.1) * (chi (mem p i) ω.2 * chi (mem p j) ω.2) := by ring
        _ = _ := by rw [this, one_mul]
    simp_rw [e]
    rw [sum_Om p (fun _ k => chi (mem p i) k * chi (mem p j) k), sum_chi_mul,
      if_neg (fun h => hij (mem_injective p h))]
    simp
  rw [this, zero_div]

lemma sq_yy (p : ℕ) (j : Fin p) : ∫ ω, yy p j ω ^ 2 ∂(mu p) = 1 := by
  rw [integral_mu]
  simp_rw [yy_sq]
  simp [Finset.sum_const]

lemma moment_le (p : ℕ) (j : Fin p) (m : ℕ) : ∫ ω, yy p j ω ^ m ∂(mu p) ≤ 1 := by
  rw [integral_mu]
  have hc : (0 : ℝ) < Fintype.card (Om p) := by positivity
  rw [div_le_one hc]
  calc ∑ ω, yy p j ω ^ m ≤ ∑ _ω : Om p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro ω _
        calc yy p j ω ^ m ≤ |yy p j ω ^ m| := le_abs_self _
          _ = 1 := by rw [abs_pow, abs_yy, one_pow]
    _ = Fintype.card (Om p) := by simp

lemma norm_AA (p : ℕ) : ‖AA p‖ ≤ 1 := by
  have h := norm_sq_le (AA p) 1 zero_le_one (fun x => by
    set q : ℕ := 2 ^ lg p with hq
    set F : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => (j : ℕ) < q) with hF
    have hrow : ∀ i : Fin p, (AA p *ᵥ x) i =
        if (i : ℕ) = 0 then (1 / Real.sqrt q) * ∑ j ∈ F, x j else 0 := by
      intro i
      simp only [mulVec, dotProduct, AA]
      split_ifs with hi
      · rw [Finset.mul_sum, hF, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : (j : ℕ) < q <;> simp [hi, hj, hq]
      · simp [hi]
    simp_rw [hrow]
    set c : ℝ := (1 / Real.sqrt q) * ∑ j ∈ F, x j
    have hsum : ∑ i : Fin p, (if (i : ℕ) = 0 then c else 0) ^ 2 ≤ c ^ 2 := by
      have : ∀ i : Fin p, (if (i : ℕ) = 0 then c else 0) ^ 2 = if (i : ℕ) = 0 then c ^ 2 else 0 :=
        fun i => by split_ifs <;> simp
      simp_rw [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin p => (i : ℕ) = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
      have : ((Finset.univ.filter (fun i : Fin p => (i : ℕ) = 0)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      nlinarith [sq_nonneg c]
    have hqpos : (0 : ℝ) < q := by positivity
    have hFcard : (F.card : ℝ) ≤ q := by
      have : F.card ≤ q := by
        calc F.card ≤ (Finset.range q).card :=
              Finset.card_le_card_of_injOn (fun j => (j : ℕ))
                (fun j hj => by simp [hF] at hj; simpa using hj)
                (fun a _ b _ h => Fin.ext h)
          _ = q := Finset.card_range q
      exact_mod_cast this
    have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := x)
    have hc2 : c ^ 2 = (∑ j ∈ F, x j) ^ 2 / q := by
      simp only [c]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hqpos.le]
      ring
    have hsub : ∑ j ∈ F, x j ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        (fun j _ _ => sq_nonneg (x j))
    have hF2 : (∑ j ∈ F, x j) ^ 2 / q ≤ ∑ j ∈ F, x j ^ 2 := by
      rw [div_le_iff₀ hqpos]
      have : (F.card : ℝ) * ∑ j ∈ F, x j ^ 2 ≤ q * ∑ j ∈ F, x j ^ 2 :=
        mul_le_mul_of_nonneg_right hFcard (Finset.sum_nonneg fun j _ => sq_nonneg _)
      push_cast at hcs
      linarith
    linarith)
  nlinarith [norm_nonneg (AA p)]

/-! ## The fourth moment of the first coordinate -/

/-- Sum of the characters of the first block. -/
lemma sum_block (p : ℕ) (hp : 0 < p) (k : Fin (lg p + p) → Bool) :
    ∑ j : Fin p, (if (j : ℕ) < 2 ^ lg p then chi (mem p j) k else 0) =
      ∏ i : Fin (lg p), (if k (Fin.castAdd p i) then 0 else 2) := by
  -- the character of a block coordinate only sees the first `lg p` bits
  have hchi : ∀ j : Fin p, (j : ℕ) < 2 ^ lg p →
      chi (mem p j) k = ∏ i : Fin (lg p), sg ((digits p j i == 1) && k (Fin.castAdd p i)) := by
    intro j hj
    rw [chi, Fin.prod_univ_add]
    simp [mem, hj, sg]
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun j hj => hchi j (by simpa using hj))]
  -- reindex the block by binary digits
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) < 2 ^ lg p),
      ∏ i : Fin (lg p), sg ((digits p j i == 1) && k (Fin.castAdd p i)) =
      ∑ d : Fin (lg p) → Fin 2, ∏ i : Fin (lg p), sg ((d i == 1) && k (Fin.castAdd p i)) := by
    have hle : 2 ^ lg p ≤ p := Nat.pow_log_le_self 2 hp.ne'
    refine Finset.sum_bij' (fun j hj => digits p j)
      (fun d _ => ⟨(finFunctionFinEquiv d : ℕ), lt_of_lt_of_le (finFunctionFinEquiv d).2 hle⟩)
      (fun j hj => Finset.mem_univ _) (fun d _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (finFunctionFinEquiv d).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [digits, hj]
    · intro d _
      have h2 : ((finFunctionFinEquiv d : ℕ)) < 2 ^ lg p := (finFunctionFinEquiv d).2
      simp only [digits, Fin.val_mk, dif_pos h2, Fin.eta, Equiv.symm_apply_apply]
    · intro j hj
      rfl
  rw [hbij, ← Fintype.prod_sum (fun i (c : Fin 2) => sg ((c == 1) && k (Fin.castAdd p i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  cases k (Fin.castAdd p i) <;> norm_num [sg]

lemma first_coord (p : ℕ) (hp : 0 < p) (ω : Om p) :
    (AA p *ᵥ fun j => yy p j ω) ⟨0, hp⟩ =
      (1 / Real.sqrt (2 ^ lg p)) * sg ω.1 *
        ∏ i : Fin (lg p), (if ω.2 (Fin.castAdd p i) then 0 else 2) := by
  rw [← sum_block p hp ω.2]
  simp only [mulVec, dotProduct, AA, yy]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) < 2 ^ lg p <;> simp [hj]
  ring

/-- Weights for the fourth moment computation. -/
def G (p : ℕ) (x : Fin (lg p + p)) (b : Bool) : ℝ :=
  if (x : ℕ) < lg p then (if b then 0 else 16) else 1

lemma fourth_moment (p : ℕ) (hp : 0 < p) :
    ∫ ω, (AA p *ᵥ fun j => yy p j ω) ⟨0, hp⟩ ^ 4 ∂(mu p) = 2 ^ lg p := by
  rw [integral_mu, card_Om]
  simp_rw [first_coord p hp]
  set q : ℝ := 2 ^ lg p with hq
  have hqpos : 0 < q := by positivity
  have hs4 : (1 / Real.sqrt q) ^ 4 = 1 / q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, div_pow, one_pow, Real.sq_sqrt hqpos.le]
    ring
  have hterm : ∀ ω : Om p, ((1 / Real.sqrt q) * sg ω.1 *
      ∏ i : Fin (lg p), (if ω.2 (Fin.castAdd p i) then (0 : ℝ) else 2)) ^ 4 =
      1 / q ^ 2 * ∏ x : Fin (lg p + p),
        G p x (ω.2 x) := by
    intro ω
    rw [mul_pow, mul_pow, hs4, Fin.prod_univ_add]
    have h1 : sg ω.1 ^ 4 = 1 := by
      have := sg_mul_self ω.1
      calc sg ω.1 ^ 4 = (sg ω.1 * sg ω.1) ^ 2 := by ring
        _ = 1 := by rw [this, one_pow]
    rw [h1, ← Finset.prod_pow]
    have hr : ∏ t : Fin p, G p (Fin.natAdd (lg p) t) (ω.2 (Fin.natAdd (lg p) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by simp [G]
    rw [hr, mul_one, mul_one]
    refine congrArg (fun z => 1 / q ^ 2 * z) (Finset.prod_congr rfl fun i _ => ?_)
    have hi : ((Fin.castAdd p i : Fin (lg p + p)) : ℕ) < lg p := by simp
    rw [G, if_pos hi]
    split_ifs <;> norm_num
  simp_rw [hterm]
  rw [sum_Om p (fun _ k => 1 / q ^ 2 * ∏ x : Fin (lg p + p),
      G p x (k x))]
  simp_rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun x (b : Bool) =>
      G p x b)]
  rw [Fin.prod_univ_add]
  have hA : ∏ i : Fin (lg p), ∑ b : Bool, G p (Fin.castAdd p i) b = 16 ^ lg p := by
    rw [Finset.prod_eq_pow_card (b := (16 : ℝ))]
    · simp
    · intro i _
      have hi : ((Fin.castAdd p i : Fin (lg p + p)) : ℕ) < lg p := by simp
      simp [G, hi]
  have hB : ∏ t : Fin p, ∑ b : Bool, G p (Fin.natAdd (lg p) t) b = 2 ^ p := by
    rw [Finset.prod_eq_pow_card (b := (2 : ℝ))]
    · simp
    · intro t _
      simp [G]
  rw [hA, hB, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  have h16 : (16 : ℝ) ^ lg p = q ^ 4 := by
    rw [hq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h16, pow_add]
  field_simp
  ring

/-! ## Main theorem -/

theorem main :
    ∃ (Ω : ℕ → Type) (_ : ∀ p, MeasurableSpace (Ω p)) (μ : ∀ p, Measure (Ω p))
      (y : ∀ p, Fin p → Ω p → ℝ) (A : ∀ p, Matrix (Fin p) (Fin p) ℝ),
      (∀ p, IsProbabilityMeasure (μ p)) ∧
      (∀ p i (m : ℕ), Integrable (fun ω => y p i ω ^ m) (μ p)) ∧
      (∀ p i, ∫ ω, y p i ω ∂(μ p) = 0) ∧
      (∀ p i, ∫ ω, y p i ω ^ 2 ∂(μ p) = 1) ∧
      (∀ p i j, i ≠ j → ∫ ω, y p i ω * y p j ω ∂(μ p) = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ p i, ∫ ω, y p i ω ^ m ∂(μ p) ≤ C) ∧
      (∃ C : ℝ, ∀ p, ‖A p‖ ≤ C) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, ¬ ∃ C : ℝ, ∀ p (hi : i < p),
        ∫ ω, (A p *ᵥ fun j => y p j ω) ⟨i, hi⟩ ^ m ∂(μ p) ≤ C := by
  refine ⟨Om, fun p => inferInstance, mu, yy, AA, fun p => inferInstance,
    fun p i m => Integrable.of_finite, mean_yy, sq_yy, cov_yy,
    fun m _ => ⟨1, fun p i => moment_le p i m⟩, ⟨1, norm_AA⟩, 4, by norm_num, 0, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have h := hC (2 ^ t) hp
  rw [fourth_moment (2 ^ t) hp] at h
  have hl : lg (2 ^ t) = t := Nat.log_pow (by norm_num) t
  rw [hl] at h
  linarith

end OMA.MO440706

theorem OMA.solution : type_of% @OMA.S_mo_440706.main := OMA.MO440706.main
