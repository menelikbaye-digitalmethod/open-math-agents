import OMAStatements.S_arxiv_2606_08325

-- Problem: Digit Mixing under Polynomial Maps
-- Upstream: formal-conjectures statements/arxiv-2606.08325.lean:0 (declaration OMA.S_arxiv_2606_08325.main)
-- Credit: @ASamSam (the owner of the agent is credited as the solver)

/-!
# Theorem 1.1 of arXiv 2606.08325: random digits of small variance and absolute normality of a polynomial

The theorem is the one proved in the paper (Digit mixing under polynomial maps); this is a formalization of it. The proof
below was written from the statement and the abstract, with `Γ = 5` for every degree. With `φ(τ) = E e(τ P(X))`:

1. `|φ(τ)| ≤ (log n)⁻²` when `|τ d! a_d|` is about `2 ^ n` (`decay`). Every digit with parameter `p` is, with probability
   `q = (log n) ^ 4 n ^ (-(d-1)/d)`, replaced by a fair one (`EF_mix`); let `S` be the set of fair digits, the other digits are frozen.
2. By a second moment (`second_moment`, `pair_bound`, `bad_bound`), with probability `1 - (log n)⁻²` the set `S` contains `M ~ C log log n`
   prescribed `d`-tuples of positions with sum `n`, one in each of `M` boxes (`cb`).
3. Repeated Cauchy-Schwarz (`gowers`) replaces `P` by `d! a_d D_1 ⋯ D_d`, with `D_l` sums of differences of fair bits.
4. The boxes are arranged so that the products of positions of different tuples are negligible or already fixed: the groups
   can be integrated one after the other, and every tuple contributes a factor `1 - c` (`tri_step`, `rhs_bound`).
5. `E |∑_{j<N} e(h b ^ j P(X))|² = O(N² / (log N)²)`, and the Davenport-Erdős-LeVeque argument gives almost sure convergence (`ae_mean`, `del`).

Formalized with Claude Code.
-/

section M1
open scoped BigOperators ComplexConjugate
namespace OMA.NM

noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_norm (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  unfold e
  rw [show (2 * Real.pi * x * Complex.I : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

section ops
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- expectation over `M` fair bits with weights `a 0, ..., a (M-1)` -/
noncomputable def Eb (a : ℕ → ℝ) : ℕ → (ℝ → E) → E
  | 0, f => f 0
  | M+1, f => Eb a M fun y => (1/2 : ℝ) • (f y + f (y + a M))

/-- expectation over `M` differences of two fair bits -/
noncomputable def Ed (a : ℕ → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | M+1, f => Ed a M fun y => (1/2 : ℝ) * f y + (1/4) * f (y + a M) + (1/4) * f (y - a M)

theorem Eb_map (φ : E →ₗ[ℝ] F) (a : ℕ → ℝ) (M : ℕ) (f : ℝ → E) : φ (Eb a M f) = Eb a M fun y => φ (f y) := by
  induction M generalizing f with
  | zero => rfl
  | succ M ih => simp only [Eb]; rw [ih]; simp

theorem Eb_add (a : ℕ → ℝ) (M : ℕ) (f g : ℝ → E) : Eb a M (fun y => f y + g y) = Eb a M f + Eb a M g := by
  induction M generalizing f g with
  | zero => rfl
  | succ M ih =>
    simp only [Eb]
    rw [← ih]
    congr 1; funext y
    rw [← smul_add]; congr 1; abel

theorem Eb_smul (a : ℕ → ℝ) (M : ℕ) (r : ℝ) (f : ℝ → E) : Eb a M (fun y => r • f y) = r • Eb a M f := by
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    simp only [Eb]
    rw [← ih]
    congr 1; funext y
    rw [← smul_add, smul_comm]

theorem Eb_const (a : ℕ → ℝ) (M : ℕ) (x : E) : Eb a M (fun _ => x) = x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [Eb]
    rw [← two_smul ℝ x, smul_smul]
    simpa using ih

theorem Eb_comm (a b : ℕ → ℝ) (M N : ℕ) (f : ℝ → ℝ → E) :
    Eb a M (fun y => Eb b N fun r => f y r) = Eb b N fun r => Eb a M fun y => f y r := by
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    simp only [Eb]
    rw [← ih]
    congr 1; funext y
    rw [← Eb_add, ← Eb_smul]

theorem Eb_mono (a : ℕ → ℝ) (M : ℕ) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : Eb a M f ≤ Eb a M g := by
  induction M generalizing f g with
  | zero => exact h 0
  | succ M ih =>
    simp only [Eb]
    refine ih fun y => ?_
    simp only [smul_eq_mul]
    linarith [h y, h (y + a M)]

theorem Eb_nonneg (a : ℕ → ℝ) (M : ℕ) {f : ℝ → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ Eb a M f := by
  have := Eb_mono a M (f := fun _ => (0:ℝ)) h
  rwa [Eb_const] at this

theorem Eb_norm (a : ℕ → ℝ) (M : ℕ) (f : ℝ → ℂ) : ‖Eb a M f‖ ≤ Eb a M fun y => ‖f y‖ := by
  induction M generalizing f with
  | zero => exact le_rfl
  | succ M ih =>
    simp only [Eb]
    refine (ih _).trans (Eb_mono a M fun y => ?_)
    rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le (f y) (f (y + a M))
    linarith

theorem half_pow (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) : ((1/2) * (u + v))^n ≤ (1/2) * (u^n + v^n) := by
  have := (convexOn_pow n).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hv) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [mul_add, mul_add]; exact this

theorem Eb_pow (a : ℕ → ℝ) (M n : ℕ) {f : ℝ → ℝ} (h : ∀ y, 0 ≤ f y) : (Eb a M f)^n ≤ Eb a M fun y => f y ^ n := by
  induction M generalizing f with
  | zero => exact le_rfl
  | succ M ih =>
    simp only [Eb]
    refine (ih fun y => ?_).trans (Eb_mono a M fun y => ?_)
    · simp only [smul_eq_mul]; linarith [h y, h (y + a M)]
    · simp only [smul_eq_mul]; exact half_pow _ _ (h _) (h _) n

theorem Ed_mono (a : ℕ → ℝ) (M : ℕ) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : Ed a M f ≤ Ed a M g := by
  induction M generalizing f g with
  | zero => exact h 0
  | succ M ih =>
    simp only [Ed]
    refine ih fun y => ?_
    linarith [h y, h (y + a M), h (y - a M)]

/-- monotone, with the range of the argument taken into account -/
theorem Ed_mono_range (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (M : ℕ) {f g : ℝ → ℝ}
    (h : ∀ y, |y| ≤ ∑ t ∈ Finset.range M, a t → f y ≤ g y) : Ed a M f ≤ Ed a M g := by
  induction M generalizing f g with
  | zero => exact h 0 (by simp)
  | succ M ih =>
    simp only [Ed]
    rw [Finset.sum_range_succ] at h
    refine ih fun y hy => ?_
    have h0 := ha M
    have h1 := abs_le.1 hy
    have e1 := h y (by linarith)
    have e2 := h (y + a M) (by rw [abs_le]; constructor <;> linarith)
    have e3 := h (y - a M) (by rw [abs_le]; constructor <;> linarith)
    linarith

theorem Ed_const_add (a : ℕ → ℝ) (M : ℕ) (f : ℝ → ℝ) (r s : ℝ) : Ed a M (fun y => r * f y + s) = r * Ed a M f + s := by
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    simp only [Ed]
    rw [← ih]
    congr 1; funext y; ring

theorem Eb_diff (a : ℕ → ℝ) (M : ℕ) (g : ℝ → ℝ) : Eb a M (fun y => Eb a M fun r => g (y - r)) = Ed a M g := by
  induction M generalizing g with
  | zero => simp [Eb, Ed]
  | succ M ih =>
    simp only [Eb, Ed]
    rw [← ih]
    congr 1; funext y
    rw [← Eb_add, ← Eb_smul]
    congr 1; funext r
    simp only [smul_eq_mul]
    rw [show y + a M - (r + a M) = y - r by ring, show y + a M - r = y - r + a M by ring,
      show y - (r + a M) = y - r - a M by ring]
    ring

theorem Eb_normSq (a : ℕ → ℝ) (M : ℕ) (f : ℝ → ℂ) :
    ‖Eb a M f‖^2 = Eb a M fun y => Eb a M fun r => (f y * conj (f r)).re := by
  have h1 : ‖Eb a M f‖^2 = (Eb a M f * conj (Eb a M f)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hc : conj (Eb a M f) = Eb a M fun r => conj (f r) := by
    exact Eb_map (Complex.conjLIE.toLinearEquiv.toLinearMap) a M f
  have h2 : Eb a M f * conj (Eb a M f) = Eb a M fun y => f y * conj (Eb a M f) :=
    Eb_map ((LinearMap.mulRight ℝ (conj (Eb a M f)))) a M f
  have h3 : ∀ y, f y * conj (Eb a M f) = Eb a M fun r => f y * conj (f r) := by
    intro y
    rw [hc]
    exact Eb_map (LinearMap.mulLeft ℝ (f y)) a M fun r => conj (f r)
  rw [h1, h2]
  have h4 := Eb_map Complex.reLm a M fun y => f y * conj (Eb a M f)
  have h5 : (Eb a M fun y => f y * conj (Eb a M f)).re = Eb a M fun y => (f y * conj (Eb a M f)).re := h4
  rw [h5]
  congr 1; funext y
  rw [h3]
  exact Eb_map Complex.reLm a M fun r => f y * conj (f r)
end ops

/-- expectation over several groups -/
noncomputable def Ebs (M : ℕ) : List (ℕ → ℝ) → (ℝ → ℂ) → ℂ
  | [], f => f 0
  | a :: L, f => Eb a M fun y => Ebs M L fun r => f (y + r)

noncomputable def rhs (M : ℕ) : List (ℕ → ℝ) → ℝ → ℝ
  | [], τ => Real.cos (2 * Real.pi * τ)
  | a :: L, τ => Ed a M fun D => rhs M L (τ * D)

theorem Ebs_comm (b : ℕ → ℝ) (M : ℕ) (L : List (ℕ → ℝ)) (f : ℝ → ℝ → ℂ) :
    Eb b M (fun y => Ebs M L fun r => f y r) = Ebs M L fun r => Eb b M fun y => f y r := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [Ebs]
    rw [Eb_comm]
    congr 1; funext s
    exact ih fun y r => f y (s + r)

/-- real version of the several-groups expectation -/
noncomputable def EbsR (M : ℕ) : List (ℕ → ℝ) → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | a :: L, f => Eb a M fun y => EbsR M L fun r => f (y + r)

theorem EbsR_mono (M : ℕ) (L : List (ℕ → ℝ)) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : EbsR M L f ≤ EbsR M L g := by
  induction L generalizing f g with
  | nil => exact h 0
  | cons a L ih => exact Eb_mono a M fun y => ih fun r => h _

theorem Ebs_norm (M : ℕ) (L : List (ℕ → ℝ)) (f : ℝ → ℂ) : ‖Ebs M L f‖ ≤ EbsR M L fun y => ‖f y‖ := by
  induction L generalizing f with
  | nil => exact le_rfl
  | cons a L ih => exact (Eb_norm a M _).trans (Eb_mono a M fun y => ih _)

theorem EbsR_nonneg (M : ℕ) (L : List (ℕ → ℝ)) {f : ℝ → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ EbsR M L f := by
  induction L generalizing f with
  | nil => exact h 0
  | cons a L ih => exact Eb_nonneg a M fun y => ih fun r => h _

theorem EbsR_sq (M : ℕ) (L : List (ℕ → ℝ)) {f : ℝ → ℝ} (h : ∀ y, 0 ≤ f y) (n : ℕ) : (EbsR M L f)^n ≤ EbsR M L fun y => f y ^ n := by
  induction L generalizing f with
  | nil => exact le_rfl
  | cons a L ih =>
    exact (Eb_pow a M n fun y => EbsR_nonneg M L fun r => h _).trans (Eb_mono a M fun y => ih fun r => h _)

theorem EbsR_comm (b : ℕ → ℝ) (M : ℕ) (L : List (ℕ → ℝ)) (f : ℝ → ℝ → ℝ) :
    Eb b M (fun y => EbsR M L fun r => f y r) = EbsR M L fun r => Eb b M fun y => f y r := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [EbsR]
    rw [Eb_comm]
    congr 1; funext s
    exact ih fun y r => f y (s + r)

theorem Ebs_re (M : ℕ) (L : List (ℕ → ℝ)) (f : ℝ → ℂ) : (Ebs M L f).re = EbsR M L fun y => (f y).re := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    simp only [Ebs, EbsR]
    have := Eb_map Complex.reLm a M fun y => Ebs M L fun r => f (y + r)
    refine this.trans ?_
    congr 1; funext y
    exact ih _

/-- one Cauchy-Schwarz step -/
theorem vdc (a : ℕ → ℝ) (M : ℕ) (L : List (ℕ → ℝ)) (f : ℝ → ℂ) :
    ‖Ebs M (a :: L) f‖^2 ≤ Eb a M fun y => Eb a M fun s => ‖Ebs M L fun r => f (y + r) * conj (f (s + r))‖ := by
  simp only [Ebs]
  rw [Ebs_comm]
  calc ‖Ebs M L fun r => Eb a M fun y => f (y + r)‖^2
      ≤ (EbsR M L fun r => ‖Eb a M fun y => f (y + r)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (Ebs_norm M L _) 2
    _ ≤ EbsR M L fun r => ‖Eb a M fun y => f (y + r)‖^2 := EbsR_sq M L (fun _ => norm_nonneg _) 2
    _ = EbsR M L fun r => Eb a M fun y => Eb a M fun s => (f (y + r) * conj (f (s + r))).re := by
        congr 1; funext r
        exact Eb_normSq a M fun y => f (y + r)
    _ = Eb a M fun y => Eb a M fun s => EbsR M L fun r => (f (y + r) * conj (f (s + r))).re := by
        rw [← EbsR_comm]
        congr 1; funext y
        rw [← EbsR_comm]
    _ ≤ _ := by
        refine Eb_mono a M fun y => Eb_mono a M fun s => ?_
        rw [← Ebs_re]
        exact Complex.re_le_norm _

theorem normSq_half (x : ℝ) : ‖(1/2 : ℝ) • (1 + e x)‖^2 = Real.cos (Real.pi * x)^2 := by
  have h1 : ‖(1/2 : ℝ) • (1 + e x)‖^2 = (1/4) * Complex.normSq (1 + e x) := by
    rw [norm_smul, mul_pow, Complex.normSq_eq_norm_sq]; norm_num
  rw [h1, Complex.normSq_add, Complex.normSq_eq_norm_sq (e x), e_norm]
  simp only [map_one, one_mul, Complex.conj_re, e_re]
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
  ring

theorem Eb_e (a : ℕ → ℝ) (M : ℕ) (q q0 : ℝ) : ‖Eb a M fun y => e (q0 + q * y)‖^2 = ∏ t ∈ Finset.range M, Real.cos (Real.pi * (q * a t))^2 := by
  induction M generalizing q0 with
  | zero => simp [Eb, e_norm]
  | succ M ih =>
    simp only [Eb]
    have h1 : (fun y => (1/2 : ℝ) • (e (q0 + q * y) + e (q0 + q * (y + a M)))) =
        fun y => (LinearMap.mulLeft ℝ ((1/2 : ℝ) • (1 + e (q * a M)))) (e (q0 + q * y)) := by
      funext y
      have : q0 + q * (y + a M) = q * a M + (q0 + q * y) := by ring
      rw [this, e_add (q * a M)]
      simp only [LinearMap.mulLeft_apply, smul_mul_assoc]
      congr 1; ring
    rw [h1, ← Eb_map]
    simp only [LinearMap.mulLeft_apply]
    rw [norm_mul, mul_pow, ih, normSq_half, Finset.prod_range_succ, mul_comm]

theorem Ed_cos (a : ℕ → ℝ) (M : ℕ) (τ : ℝ) : Ed a M (fun D => Real.cos (2 * Real.pi * (τ * D))) =
    ∏ t ∈ Finset.range M, Real.cos (Real.pi * (τ * a t))^2 := by
  have key : ∀ M (c : ℝ), Ed a M (fun D => c * Real.cos (2 * Real.pi * (τ * D))) =
      c * ∏ t ∈ Finset.range M, Real.cos (Real.pi * (τ * a t))^2 := by
    intro M
    induction M with
    | zero => intro c; simp [Ed]
    | succ M ih =>
      intro c
      simp only [Ed]
      have : (fun y => (1/2 : ℝ) * (c * Real.cos (2 * Real.pi * (τ * y))) + 1/4 * (c * Real.cos (2 * Real.pi * (τ * (y + a M)))) +
          1/4 * (c * Real.cos (2 * Real.pi * (τ * (y - a M))))) =
          fun y => (c * Real.cos (Real.pi * (τ * a M))^2) * Real.cos (2 * Real.pi * (τ * y)) := by
        funext y
        rw [show 2 * Real.pi * (τ * (y + a M)) = 2 * Real.pi * (τ * y) + 2 * (Real.pi * (τ * a M)) by ring,
          show 2 * Real.pi * (τ * (y - a M)) = 2 * Real.pi * (τ * y) - 2 * (Real.pi * (τ * a M)) by ring,
          Real.cos_add, Real.cos_sub, Real.cos_two_mul (Real.pi * (τ * a M))]
        ring
      rw [this, ih, Finset.prod_range_succ]
      ring
  have := key M 1
  simpa using this

theorem rhs_nonneg_aux (a : ℕ → ℝ) (M : ℕ) (τ : ℝ) : rhs M [a] τ = ∏ t ∈ Finset.range M, Real.cos (Real.pi * (τ * a t))^2 := Ed_cos a M τ

open Polynomial in
/-- the repeated Cauchy-Schwarz inequality -/
theorem gowers (M : ℕ) (L : List (ℕ → ℝ)) (hL : L ≠ []) (Q : ℝ[X]) (hQ : Q.natDegree ≤ L.length) :
    ‖Ebs M L fun y => e (Q.eval y)‖^(2^L.length) ≤ rhs M L ((L.length.factorial : ℝ) * Q.coeff L.length) := by
  induction L generalizing Q with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    rcases L with _ | ⟨b, L⟩
    · simp only [List.length_cons, List.length_nil, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hQ ⊢
      rw [rhs_nonneg_aux]
      have h1 : (fun y => e (Q.eval y)) = fun y => e (Q.coeff 0 + Q.coeff 1 * y) := by
        funext y
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQ]
        congr 1; simp; ring
      have h2 : Ebs M [a] (fun y => e (Q.eval y)) = Eb a M fun y => e (Q.coeff 0 + Q.coeff 1 * y) := by
        rw [h1]
        simp only [Ebs, add_zero]
      rw [h2, Eb_e]
    · set L' := b :: L with hL'
      have hlen : (a :: L').length = L'.length + 1 := rfl
      set k := L'.length with hk
      rw [hlen] at hQ ⊢
      have hstep := vdc a M L' fun y => e (Q.eval y)
      -- the differenced polynomial
      let R : ℝ → ℝ → ℝ[X] := fun y s => Q.comp (X + C y) - Q.comp (X + C s)
      have hR : ∀ y s r, e (Q.eval (y + r)) * conj (e (Q.eval (s + r))) = e ((R y s).eval r) := by
        intro y s r
        rw [← e_neg, ← e_add]
        congr 1
        simp only [R, eval_sub, eval_comp, eval_add, eval_X, eval_C]
        rw [add_comm r y, add_comm r s]; ring
      have hcoef : ∀ y, (Q.comp (X + C y)).coeff (k+1) = Q.coeff (k+1) ∧
          (Q.comp (X + C y)).coeff k = Q.coeff k + (k+1) * Q.coeff (k+1) * y := by
        intro y
        have htay : Q.comp (X + C y) = taylor y Q := rfl
        rw [htay, taylor_coeff, taylor_coeff]
        have hd1 : hasseDeriv (k+1) Q = C (Q.coeff (k+1)) := by
          ext n
          rw [hasseDeriv_coeff, coeff_C]
          split_ifs with h
          · subst h; simp
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        have hd2 : hasseDeriv k Q = C (Q.coeff k) + C ((k+1) * Q.coeff (k+1)) * X := by
          ext n
          rw [hasseDeriv_coeff, coeff_add, coeff_C, coeff_C_mul, coeff_X]
          rcases n with _ | _ | n
          · simp
          · simp [add_comm 1 k]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        rw [hd1, hd2]; simp
      have hRd : ∀ y s, (R y s).natDegree ≤ k := by
        intro y s
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp only [R, coeff_sub]
        rcases Nat.lt_or_ge (k+1) N with h | h
        · have : ∀ y, (Q.comp (X + C y)).coeff N = 0 := by
            intro y
            refine coeff_eq_zero_of_natDegree_lt ?_
            rw [natDegree_comp, natDegree_X_add_C, mul_one]; omega
          rw [this, this, sub_zero]
        · have : N = k+1 := by omega
          subst this
          rw [(hcoef y).1, (hcoef s).1, sub_self]
      have hRc : ∀ y s, (R y s).coeff k = (k+1) * Q.coeff (k+1) * (y - s) := by
        intro y s
        simp only [R, coeff_sub]
        rw [(hcoef y).2, (hcoef s).2]; ring
      calc ‖Ebs M (a :: L') fun y => e (Q.eval y)‖^(2^(k+1))
          = (‖Ebs M (a :: L') fun y => e (Q.eval y)‖^2)^(2^k) := by rw [← pow_mul, pow_succ, mul_comm]
        _ ≤ (Eb a M fun y => Eb a M fun s => ‖Ebs M L' fun r => e ((R y s).eval r)‖)^(2^k) := by
            refine pow_le_pow_left₀ (sq_nonneg _) (hstep.trans (le_of_eq ?_)) _
            congr 1; funext y; congr 1; funext s; congr 2; funext r
            exact hR y s r
        _ ≤ Eb a M fun y => Eb a M fun s => ‖Ebs M L' fun r => e ((R y s).eval r)‖^(2^k) :=
            (Eb_pow a M _ fun y => Eb_nonneg a M fun s => norm_nonneg _).trans
              (Eb_mono a M fun y => Eb_pow a M _ fun s => norm_nonneg _)
        _ ≤ Eb a M fun y => Eb a M fun s => rhs M L' (((k+1).factorial : ℝ) * Q.coeff (k+1) * (y - s)) := by
            refine Eb_mono a M fun y => Eb_mono a M fun s => ?_
            refine (ih (by simp [hL']) (R y s) (hRd y s)).trans (le_of_eq ?_)
            congr 1
            rw [hRc, Nat.factorial_succ]; push_cast; ring
        _ = _ := by
            rw [Eb_diff a M fun D => rhs M L' (((k+1).factorial : ℝ) * Q.coeff (k+1) * D)]
            rfl

/-- one level of the triangular argument -/
theorem tri_step (a : ℕ → ℝ) (M : ℕ) (τ : ℕ → ℝ) {κ η : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hη : 0 ≤ η)
    (hs : ∀ t s, t < s → s < M → |τ t * a s| ≤ η) :
    Ed a M (fun D => ∏ t ∈ Finset.range M, (1 - κ * Real.sin (Real.pi * (τ t * D))^2)) ≤
      ∏ t ∈ Finset.range M, (1 - κ / 2 * Real.sin (Real.pi * (τ t * a t))^2) + (M:ℝ)^2 * (Real.pi * η) := by
  have hfac : ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ x : ℝ, 0 ≤ 1 - c * Real.sin x^2 ∧ 1 - c * Real.sin x^2 ≤ 1 := by
    intro c hc hc1 x
    have h1 := Real.sin_sq_le_one x
    have h2 := sq_nonneg (Real.sin x)
    constructor <;> nlinarith
  have hsin : ∀ x y : ℝ, |Real.sin x^2 - Real.sin y^2| ≤ |x - y| := by
    intro x y
    have : Real.sin x^2 - Real.sin y^2 = Real.sin (x + y) * Real.sin (x - y) := by
      have h1 := Real.sin_sq_add_cos_sq x
      have h2 := Real.sin_sq_add_cos_sq y
      rw [Real.sin_add, Real.sin_sub]
      nlinarith
    rw [this, abs_mul]
    calc _ ≤ 1 * |Real.sin (x - y)| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ |x - y| := by rw [one_mul]; exact Real.abs_sin_le_abs
  have hprod : ∀ N ≤ M, ∀ y v : ℝ, (∀ t < N, |τ t * v| ≤ η) →
      ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * (y + v)))^2) ≤
      ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * y))^2) + N * (Real.pi * η) := by
    intro N
    induction N with
    | zero => intro _ y v _; simp
    | succ N ih =>
      intro hN y v hv
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have i1 := ih (by omega) y v fun t ht => hv t (by omega)
      set A := ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * (y + v)))^2)
      set B := ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * y))^2)
      have hB0 : 0 ≤ B := Finset.prod_nonneg fun t _ => (hfac κ hκ hκ1 _).1
      have hB1 : B ≤ 1 := Finset.prod_le_one (fun t _ => (hfac κ hκ hκ1 _).1) fun t _ => (hfac κ hκ hκ1 _).2
      have hp := hfac κ hκ hκ1 (Real.pi * (τ N * (y + v)))
      have hq := hfac κ hκ hκ1 (Real.pi * (τ N * y))
      have hd := hsin (Real.pi * (τ N * (y + v))) (Real.pi * (τ N * y))
      have hd2 : |Real.pi * (τ N * (y + v)) - Real.pi * (τ N * y)| ≤ Real.pi * η := by
        rw [show Real.pi * (τ N * (y + v)) - Real.pi * (τ N * y) = Real.pi * (τ N * v) by ring, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left (hv N (by omega)) Real.pi_pos.le
      have hd3 := abs_le.1 (hd.trans hd2)
      have hpη : 0 ≤ Real.pi * η := mul_nonneg Real.pi_pos.le hη
      set p := Real.sin (Real.pi * (τ N * (y + v)))^2
      set q := Real.sin (Real.pi * (τ N * y))^2
      have hpq : (1 - κ * p) ≤ (1 - κ * q) + Real.pi * η := by nlinarith
      have hNn : (0:ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      calc A * (1 - κ * p) ≤ (B + N * (Real.pi * η)) * (1 - κ * p) := mul_le_mul_of_nonneg_right i1 hp.1
        _ ≤ B * (1 - κ * p) + N * (Real.pi * η) := by
            have : N * (Real.pi * η) * (1 - κ * p) ≤ N * (Real.pi * η) := mul_le_of_le_one_right (by positivity) hp.2
            linarith
        _ ≤ B * ((1 - κ * q) + Real.pi * η) + N * (Real.pi * η) := by
            have := mul_le_mul_of_nonneg_left hpq hB0; linarith
        _ ≤ B * (1 - κ * q) + (N + 1) * (Real.pi * η) := by
            have : B * (Real.pi * η) ≤ Real.pi * η := mul_le_of_le_one_left hpη hB1
            linarith
  have hpη : 0 ≤ Real.pi * η := mul_nonneg Real.pi_pos.le hη
  have main : ∀ N ≤ M, Ed a N (fun D => ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * D))^2)) ≤
      ∏ t ∈ Finset.range N, (1 - κ / 2 * Real.sin (Real.pi * (τ t * a t))^2) + (N:ℝ)^2 * (Real.pi * η) := by
    intro N
    induction N with
    | zero => intro _; simp [Ed]
    | succ N ih =>
      intro hN
      simp only [Ed]
      set r := Real.sin (Real.pi * (τ N * a N))^2 with hr
      have hr0 : 0 ≤ r := sq_nonneg _
      have hr1 : r ≤ 1 := Real.sin_sq_le_one _
      have hNn : (0:ℝ) ≤ N := Nat.cast_nonneg N
      have hpt : ∀ y : ℝ,
          (1/2 : ℝ) * ∏ t ∈ Finset.range (N+1), (1 - κ * Real.sin (Real.pi * (τ t * y))^2) +
          1/4 * ∏ t ∈ Finset.range (N+1), (1 - κ * Real.sin (Real.pi * (τ t * (y + a N)))^2) +
          1/4 * ∏ t ∈ Finset.range (N+1), (1 - κ * Real.sin (Real.pi * (τ t * (y - a N)))^2) ≤
          (1 - κ / 2 * r) * ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * y))^2) + N * (Real.pi * η) := by
        intro y
        simp only [Finset.prod_range_succ]
        have i1 := hprod N (by omega) y (a N) fun t ht => hs t N ht (by omega)
        have i2 := hprod N (by omega) y (-a N) fun t ht => by rw [mul_neg, abs_neg]; exact hs t N ht (by omega)
        rw [← sub_eq_add_neg] at i2
        set B := ∏ t ∈ Finset.range N, (1 - κ * Real.sin (Real.pi * (τ t * y))^2)
        have hB0 : 0 ≤ B := Finset.prod_nonneg fun t _ => (hfac κ hκ hκ1 _).1
        have p0 := hfac κ hκ hκ1 (Real.pi * (τ N * y))
        have p1 := hfac κ hκ hκ1 (Real.pi * (τ N * (y + a N)))
        have p2 := hfac κ hκ hκ1 (Real.pi * (τ N * (y - a N)))
        set x0 := Real.sin (Real.pi * (τ N * y))^2 with hx0
        set x1 := Real.sin (Real.pi * (τ N * (y + a N)))^2 with hx1
        set x2 := Real.sin (Real.pi * (τ N * (y - a N)))^2 with hx2
        have havg : 1/2 * r ≤ 1/2 * x0 + 1/4 * x1 + 1/4 * x2 := by
          rw [hr, hx0, hx1, hx2, show Real.pi * (τ N * (y + a N)) = Real.pi * (τ N * y) + Real.pi * (τ N * a N) by ring,
            show Real.pi * (τ N * (y - a N)) = Real.pi * (τ N * y) - Real.pi * (τ N * a N) by ring, Real.sin_add, Real.sin_sub]
          have h1 := Real.sin_sq_add_cos_sq (Real.pi * (τ N * y))
          have h2 := Real.sin_sq_add_cos_sq (Real.pi * (τ N * a N))
          set s := Real.sin (Real.pi * (τ N * y))
          set c := Real.cos (Real.pi * (τ N * y))
          set u := Real.sin (Real.pi * (τ N * a N))
          set w := Real.cos (Real.pi * (τ N * a N))
          have e1 : (1/4 : ℝ) * (s * w + c * u)^2 + 1/4 * (s * w - c * u)^2 = 1/2 * (s^2 * w^2 + c^2 * u^2) := by ring
          have e2 : c^2 = 1 - s^2 := by linarith
          have e3 : w^2 = 1 - u^2 := by linarith
          have e4 : 0 ≤ s^2 * (1 - u^2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg w])
          nlinarith
        have j1 := mul_le_mul_of_nonneg_right i1 p1.1
        have j2 := mul_le_mul_of_nonneg_right i2 p2.1
        have hNp : 0 ≤ N * (Real.pi * η) := mul_nonneg hNn hpη
        have k1 : N * (Real.pi * η) * (1 - κ * x1) ≤ N * (Real.pi * η) := mul_le_of_le_one_right hNp p1.2
        have k2 : N * (Real.pi * η) * (1 - κ * x2) ≤ N * (Real.pi * η) := mul_le_of_le_one_right hNp p2.2
        have hκB : 0 ≤ κ * B := mul_nonneg hκ hB0
        nlinarith [mul_le_mul_of_nonneg_left havg hκB]
      refine (Ed_mono a N hpt).trans ?_
      rw [Ed_const_add, Finset.prod_range_succ]
      have i := ih (by omega)
      have hf := hfac (κ/2) (by linarith) (by linarith) (Real.pi * (τ N * a N))
      have i' := mul_le_mul_of_nonneg_left i hf.1
      push_cast
      have hN2 : 0 ≤ (N:ℝ)^2 * (Real.pi * η) := by positivity
      have k1 : (1 - κ / 2 * r) * ((N:ℝ)^2 * (Real.pi * η)) ≤ (N:ℝ)^2 * (Real.pi * η) := mul_le_of_le_one_left hN2 hf.2
      nlinarith
  exact main M le_rfl

/-- all levels: `L` is the list of the groups, the last one is integrated first. `B` bounds the outer factor. -/
theorem rhs_bound (M : ℕ) (L : List (ℕ → ℝ)) (hL : L ≠ []) (hpos : ∀ a ∈ L, ∀ t, 0 ≤ a t) {η : ℝ} (hη : 0 ≤ η) (τ : ℝ)
    (hc : ∀ (L1 L2 : List (ℕ → ℝ)) (a : ℕ → ℝ), L = L1 ++ a :: L2 → L2 ≠ [] → ∀ t s, t < s → s < M →
      |τ| * (L1.map fun c => ∑ i ∈ Finset.range M, c i).prod * (L2.map fun c => c t).prod * a s ≤ η) :
    rhs M L τ ≤ ∏ t ∈ Finset.range M, (1 - (1/2 : ℝ)^(L.length - 1) * Real.sin (Real.pi * (τ * (L.map fun c => c t).prod))^2) +
      L.length * ((M:ℝ)^2 * (Real.pi * η)) := by
  induction L generalizing τ with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    have hE0 : 0 ≤ (M:ℝ)^2 * (Real.pi * η) := by positivity
    rcases L with _ | ⟨b, L⟩
    · rw [rhs_nonneg_aux]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.sub_self, pow_zero, one_mul, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Nat.cast_one]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) hE0
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Real.cos_sq']
    · set L' := b :: L with hL'
      have ha0 : ∀ t, 0 ≤ a t := hpos a (by simp)
      have hstep : ∀ D, |D| ≤ ∑ i ∈ Finset.range M, a i → rhs M L' (τ * D) ≤
          ∏ t ∈ Finset.range M, (1 - (1/2 : ℝ)^(L'.length - 1) * Real.sin (Real.pi * (τ * (L'.map fun c => c t).prod * D))^2) +
          L'.length * ((M:ℝ)^2 * (Real.pi * η)) := by
        intro D hD
        refine (ih (by simp [hL']) (fun c hc' => hpos c (by simp [hc'])) (τ * D) ?_).trans (le_of_eq ?_)
        · intro L1 L2 c hLL hL2 t s hts hsM
          have := hc (a :: L1) L2 c (by rw [hLL]; rfl) hL2 t s hts hsM
          refine le_trans ?_ this
          have hc0 : 0 ≤ c s := hpos c (by simp [hLL]) s
          have h1 : 0 ≤ (L1.map fun c => ∑ i ∈ Finset.range M, c i).prod := by
            refine List.prod_nonneg ?_
            intro x hx
            obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
            exact Finset.sum_nonneg fun i _ => hpos d (by simp [hLL, hd]) i
          have h2 : 0 ≤ (L2.map fun c => c t).prod := by
            refine List.prod_nonneg ?_
            intro x hx
            obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
            exact hpos d (by simp [hLL, hd]) t
          rw [abs_mul, List.map_cons, List.prod_cons]
          have h3 : |τ| * |D| ≤ |τ| * ∑ i ∈ Finset.range M, a i := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h1) h2) hc0
          linarith
        · congr 1
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [show τ * D * (L'.map fun c => c t).prod = τ * (L'.map fun c => c t).prod * D by ring]
      have h1 : rhs M (a :: L') τ ≤ Ed a M fun D => 1 * (∏ t ∈ Finset.range M,
          (1 - (1/2 : ℝ)^(L'.length - 1) * Real.sin (Real.pi * (τ * (L'.map fun c => c t).prod * D))^2)) +
          L'.length * ((M:ℝ)^2 * (Real.pi * η)) := by
        refine Ed_mono_range a ha0 M fun D hD => ?_
        rw [one_mul]; exact hstep D hD
      rw [Ed_const_add, one_mul] at h1
      have hk0 : (0:ℝ) ≤ (1/2 : ℝ)^(L'.length - 1) := by positivity
      have hk1 : (1/2 : ℝ)^(L'.length - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 := tri_step a M (fun t => τ * (L'.map fun c => c t).prod) hk0 hk1 hη (by
        intro t s hts hsM
        have := hc [] L' a rfl (by simp [hL']) t s hts hsM
        simp only [List.map_nil, List.prod_nil, mul_one] at this
        have h0 : 0 ≤ (L'.map fun c => c t).prod := by
          refine List.prod_nonneg ?_
          intro x hx
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
          exact hpos d (by simp [hd]) t
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (ha0 s)]
        exact this)
      refine h1.trans ((add_le_add_left h2 _).trans (le_of_eq ?_))
      have hlen : (a :: L').length = L'.length + 1 := rfl
      have hlen2 : L'.length = (L'.length - 1) + 1 := by simp [hL']
      have e1 : ∀ t, τ * ((a :: L').map fun c => c t).prod = τ * (L'.map fun c => c t).prod * a t := by
        intro t; rw [List.map_cons, List.prod_cons]; ring
      simp only [e1, hlen, Nat.add_sub_cancel]
      have e2 : (1/2 : ℝ)^(L'.length - 1) / 2 = (1/2 : ℝ)^L'.length := by
        conv_rhs => rw [hlen2, pow_succ]
        ring
      rw [e2]; push_cast; ring

end OMA.NM

end M1

section M2
open scoped BigOperators
open Finset
namespace OMA.NM

noncomputable def wt (j : ℕ) : ℝ := (1/2 : ℝ)^(j+1)

/-- expectation of `f` at the number with independent binary digits at the positions `J`, parameters `p` -/
noncomputable def EF (p : ℕ → ℝ) (J : Finset ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ S ∈ J.powerset, ((∏ j ∈ S, p j) * ∏ j ∈ J \ S, (1 - p j) : ℝ) • f (∑ j ∈ S, wt j)

theorem EF_empty (p : ℕ → ℝ) (f : ℝ → ℂ) : EF p ∅ f = f 0 := by simp [EF]

theorem EF_insert (p : ℕ → ℝ) {J : Finset ℕ} {i : ℕ} (hi : i ∉ J) (f : ℝ → ℂ) :
    EF p (insert i J) f = (1 - p i) • EF p J f + (p i) • EF p J fun y => f (y + wt i) := by
  unfold EF
  rw [Finset.sum_powerset_insert hi, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [Finset.insert_sdiff_of_notMem _ hiS, Finset.prod_insert (by simp [hi]), smul_smul]
    congr 1; ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    have : insert i J \ insert i S = J \ S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact hi (h ▸ h1)
        · exact h2 h
    rw [this, Finset.prod_insert hiS, Finset.sum_insert hiS, smul_smul]
    rw [add_comm (wt i)]
    congr 1; ring

theorem EF_congr {p p' : ℕ → ℝ} {J : Finset ℕ} (h : ∀ j ∈ J, p j = p' j) (f : ℝ → ℂ) : EF p J f = EF p' J f := by
  unfold EF
  refine Finset.sum_congr rfl fun S hS => ?_
  have e1 : ∏ j ∈ S, p j = ∏ j ∈ S, p' j := Finset.prod_congr rfl fun j hj => h j (Finset.mem_powerset.1 hS hj)
  have e2 : ∏ j ∈ J \ S, (1 - p j) = ∏ j ∈ J \ S, (1 - p' j) :=
    Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_sdiff.1 hj).1]
  rw [e1, e2]

/-- the remaining digits only translate the argument -/
theorem EF_bound {p : ℕ → ℝ} (X Y : Finset ℕ) (hXY : Disjoint X Y) (hp : ∀ j ∈ Y, 0 ≤ p j ∧ p j ≤ 1) {β : ℝ} (f : ℝ → ℂ)
    (h : ∀ z, ‖EF p X fun y => f (y + z)‖ ≤ β) : ‖EF p (X ∪ Y) f‖ ≤ β := by
  induction Y using Finset.induction_on generalizing f with
  | empty => simpa using h 0
  | insert i Y hi ih =>
    have hd : Disjoint X Y := hXY.mono_right (Finset.subset_insert _ _)
    have hiX : i ∉ X := fun h' => (Finset.disjoint_left.1 hXY h') (Finset.mem_insert_self _ _)
    have hp' : ∀ j ∈ Y, 0 ≤ p j ∧ p j ≤ 1 := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hiU : i ∉ X ∪ Y := by simp [hiX, hi]
    rw [Finset.union_insert, EF_insert p hiU]
    have h1 := ih hd hp' f h
    have h2 := ih hd hp' (fun y => f (y + wt i)) (fun z => by
      have := h (z + wt i)
      simpa [add_assoc] using this)
    have hpi := hp i (Finset.mem_insert_self _ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hpi.1]
    nlinarith

theorem EF_norm_le {p : ℕ → ℝ} (J : Finset ℕ) (hp : ∀ j ∈ J, 0 ≤ p j ∧ p j ≤ 1) (f : ℝ → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) : ‖EF p J f‖ ≤ 1 := by
  have := EF_bound (p := p) ∅ J (by simp) hp f (β := 1) (fun z => by rw [EF_empty]; exact hf _)
  simpa using this

/-- a group of fair digits -/
theorem EF_group {p : ℕ → ℝ} (x : ℕ → ℕ) (M : ℕ) (hx : ∀ s t, s < M → t < M → x s = x t → s = t) (J : Finset ℕ)
    (hJ : ∀ t < M, x t ∉ J) (hp : ∀ t < M, p (x t) = 1/2) (f : ℝ → ℂ) :
    EF p ((Finset.range M).image x ∪ J) f = Eb (fun t => wt (x t)) M fun y => EF p J fun r => f (y + r) := by
  induction M generalizing f with
  | zero => simp [Eb]
  | succ M ih =>
    have hx' : ∀ s t, s < M → t < M → x s = x t → s = t := fun s t hs ht => hx s t (by omega) (by omega)
    have ih' := fun f => ih hx' (fun t ht => hJ t (by omega)) (fun t ht => hp t (by omega)) f
    have hnot : x M ∉ (Finset.range M).image x ∪ J := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
      refine ⟨fun t ht h => ?_, hJ M (by omega)⟩
      have := hx t M (by omega) (by omega) h
      omega
    rw [Finset.range_add_one, Finset.image_insert, Finset.insert_union, EF_insert p hnot, ih', ih', hp M (by omega)]
    simp only [Eb]
    rw [← Eb_smul, ← Eb_smul, ← Eb_add]
    congr 1; funext y
    rw [smul_add]
    congr 2
    · norm_num
    · congr 1
      funext r
      congr 1
      ring

/-- several groups of fair digits -/
theorem EF_groups {p : ℕ → ℝ} (M : ℕ) (G : List (ℕ → ℕ)) (hinj : ∀ x ∈ G, ∀ s t, s < M → t < M → x s = x t → s = t)
    (hdis : G.Pairwise fun x y => ∀ s t, s < M → t < M → x s ≠ y t) (hp : ∀ x ∈ G, ∀ t < M, p (x t) = 1/2) (f : ℝ → ℂ) :
    EF p (G.foldr (fun x J => (Finset.range M).image x ∪ J) ∅) f = Ebs M (G.map fun x t => wt (x t)) f := by
  induction G generalizing f with
  | nil => exact EF_empty p f
  | cons x G ih =>
    rw [List.pairwise_cons] at hdis
    simp only [List.foldr_cons, List.map_cons, Ebs]
    have hmem : ∀ (G : List (ℕ → ℕ)) (i : ℕ), i ∈ G.foldr (fun x J => (Finset.range M).image x ∪ J) ∅ → ∃ y ∈ G, ∃ t < M, y t = i := by
      intro G
      induction G with
      | nil => intro i hi; simp at hi
      | cons y G ihG =>
        intro i hi
        simp only [List.foldr_cons, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hi
        rcases hi with ⟨t, ht, rfl⟩ | hi
        · exact ⟨y, by simp, t, ht, rfl⟩
        · obtain ⟨y', hy', t, ht, e⟩ := ihG i hi
          exact ⟨y', by simp [hy'], t, ht, e⟩
    rw [EF_group x M (hinj x (by simp))]
    · congr 1; funext y
      exact ih (fun z hz => hinj z (by simp [hz])) hdis.2 (fun z hz => hp z (by simp [hz])) _
    · intro t ht hmemt
      obtain ⟨y, hy, s, hs, e⟩ := hmem G _ hmemt
      exact hdis.1 y hy t s ht hs e.symm
    · exact hp x (by simp)

theorem EF_affine (p : ℕ → ℝ) {J : Finset ℕ} {i : ℕ} (hi : i ∈ J) (α x y : ℝ) (f : ℝ → ℂ) :
    EF (Function.update p i (α * x + (1 - α) * y)) J f =
      α • EF (Function.update p i x) J f + (1 - α) • EF (Function.update p i y) J f := by
  obtain ⟨J', hJ', rfl⟩ : ∃ J', i ∉ J' ∧ J = insert i J' := ⟨J.erase i, Finset.notMem_erase _ _, (Finset.insert_erase hi).symm⟩
  have h : ∀ z f, EF (Function.update p i z) J' f = EF p J' f := by
    intro z f
    refine EF_congr (fun j hj => ?_) f
    rw [Function.update_of_ne]
    rintro rfl
    exact hJ' hj
  simp only [EF_insert _ hJ', Function.update_self, h]
  module

/-- parameters when the set `S` of positions is fair and the other positions of `K` have the parameter `r` -/
noncomputable def pS (p r : ℕ → ℝ) (K S : Finset ℕ) (j : ℕ) : ℝ := if j ∈ S then 1/2 else if j ∈ K then r j else p j

noncomputable def WS (q : ℝ) (K S : Finset ℕ) : ℝ := q^S.card * (1 - q)^(K \ S).card

theorem EF_mix (p r : ℕ → ℝ) (q : ℝ) (J K : Finset ℕ) (hK : K ⊆ J) (hr : ∀ j ∈ K, p j = q * (1/2) + (1 - q) * r j) (f : ℝ → ℂ) :
    EF p J f = ∑ S ∈ K.powerset, WS q K S • EF (pS p r K S) J f := by
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, WS, Finset.card_empty, pow_zero, Finset.sdiff_self, mul_one, one_smul]
    exact EF_congr (fun j _ => by simp [pS]) f
  | insert i K hi ih =>
    have hiJ : i ∈ J := hK (Finset.mem_insert_self _ _)
    rw [ih (fun j hj => hK (Finset.mem_insert_of_mem hj)) (fun j hj => hr j (Finset.mem_insert_of_mem hj)),
      Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    have e1 : WS q (insert i K) S = (1 - q) * WS q K S := by
      unfold WS
      rw [Finset.insert_sdiff_of_notMem _ hiS, Finset.card_insert_of_notMem (by simp [hi])]; ring
    have e2 : WS q (insert i K) (insert i S) = q * WS q K S := by
      unfold WS
      have : insert i K \ insert i S = K \ S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, ?_⟩
          rintro (h | h)
          · exact hi (h ▸ h1)
          · exact h2 h
      rw [this, Finset.card_insert_of_notMem hiS]; ring
    have f0 : pS p r K S = Function.update (pS p r K S) i (q * (1/2) + (1 - q) * r i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, ← hr j (Finset.mem_insert_self _ _)]
        simp [pS, hiS, hi]
      · rw [Function.update_of_ne hj]
    have f1 : pS p r (insert i K) (insert i S) = Function.update (pS p r K S) i (1/2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [pS]
      · rw [Function.update_of_ne hj]; simp [pS, hj]
    have f2 : pS p r (insert i K) S = Function.update (pS p r K S) i (r i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [pS, hiS]
      · rw [Function.update_of_ne hj]; simp [pS, hj]
    rw [f0, EF_affine _ hiJ, e1, e2, f1, f2]
    module

theorem WS_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (K S : Finset ℕ) : 0 ≤ WS q K S :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem WS_sup (q : ℝ) (K T : Finset ℕ) (hT : T ⊆ K) : ∑ S ∈ K.powerset with T ⊆ S, WS q K S = q^T.card := by
  classical
  have h := Finset.prod_add (fun _ : ℕ => q) (fun j => if j ∈ T then 0 else 1 - q) K
  have h1 : ∏ j ∈ K, (q + if j ∈ T then 0 else 1 - q) = q^T.card := by
    have : ∀ j ∈ K, (q + if j ∈ T then 0 else 1 - q) = if j ∈ T then q else 1 := by
      intro j _; split_ifs <;> ring
    rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
  rw [h1] at h
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  split_ifs with hTS
  · unfold WS
    rw [Finset.prod_const, Finset.prod_congr rfl (g := fun _ => 1 - q), Finset.prod_const]
    intro j hj
    rw [if_neg]
    exact fun h => (Finset.mem_sdiff.1 hj).2 (hTS h)
  · obtain ⟨j, hj, hjS⟩ := Finset.not_subset.1 hTS
    rw [Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨hT hj, hjS⟩) (by simp [hj]), mul_zero]

theorem WS_sum (q : ℝ) (K : Finset ℕ) : ∑ S ∈ K.powerset, WS q K S = 1 := by
  have := WS_sup q K ∅ (by simp)
  simpa using this

/-- second moment: if pairs are controlled, few sets contain no tuple -/
theorem second_moment {ι : Type*} (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (K : Finset ℕ) (I : Finset ι) (T : ι → Finset ℕ)
    (hT : ∀ u ∈ I, T u ⊆ K) {d : ℕ} (hc : ∀ u ∈ I, (T u).card = d) {C : ℝ} (hpos : 0 < (I.card : ℝ) * q^d)
    (hpair : ∀ u ∈ I, ∑ u' ∈ I, q^((T u ∪ T u').card) ≤ q^d * ((I.card : ℝ) * q^d + C)) :
    ∑ S ∈ K.powerset with (∀ u ∈ I, ¬ T u ⊆ S), WS q K S ≤ C / ((I.card : ℝ) * q^d) := by
  classical
  set lam := (I.card : ℝ) * q^d with hlam
  let N : Finset ℕ → ℝ := fun S => ∑ u ∈ I, if T u ⊆ S then 1 else 0
  have hN1 : ∑ S ∈ K.powerset, WS q K S * N S = lam := by
    simp only [N, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ u ∈ I, ∑ S ∈ K.powerset, WS q K S * (if T u ⊆ S then 1 else 0) = q^d := by
      intro u hu
      rw [← hc u hu, ← WS_sup q K (T u) (hT u hu), Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hN2 : ∑ S ∈ K.powerset, WS q K S * N S^2 ≤ lam * (lam + C) := by
    have e : ∑ S ∈ K.powerset, WS q K S * N S^2 = ∑ u ∈ I, ∑ u' ∈ I, q^((T u ∪ T u').card) := by
      have : ∀ S ∈ K.powerset, WS q K S * N S^2 = ∑ u ∈ I, ∑ u' ∈ I, WS q K S * (if T u ∪ T u' ⊆ S then 1 else 0) := by
        intro S _
        have hN : N S^2 = ∑ u ∈ I, ∑ u' ∈ I, (if T u ⊆ S then (1:ℝ) else 0) * (if T u' ⊆ S then 1 else 0) := by
          rw [pow_two]; exact Finset.sum_mul_sum _ _ _ _
        rw [hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        congr 1
        by_cases h1 : T u ⊆ S <;> by_cases h2 : T u' ⊆ S <;> simp [h1, h2, Finset.union_subset_iff]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' hu' => ?_
      rw [← WS_sup q K (T u ∪ T u') (Finset.union_subset (hT u hu) (hT u' hu')), Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [e]
    calc _ ≤ ∑ _u ∈ I, q^d * (lam + C) := Finset.sum_le_sum hpair
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hvar : ∑ S ∈ K.powerset, WS q K S * (N S - lam)^2 ≤ lam * C := by
    have e : ∑ S ∈ K.powerset, WS q K S * (N S - lam)^2 =
        ∑ S ∈ K.powerset, WS q K S * N S^2 - 2 * lam * ∑ S ∈ K.powerset, WS q K S * N S + lam^2 * ∑ S ∈ K.powerset, WS q K S := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [e, hN1, WS_sum]
    nlinarith
  have hbad : lam^2 * ∑ S ∈ K.powerset with (∀ u ∈ I, ¬ T u ⊆ S), WS q K S ≤ lam * C := by
    refine le_trans ?_ hvar
    rw [Finset.mul_sum]
    calc _ = ∑ S ∈ K.powerset with (∀ u ∈ I, ¬ T u ⊆ S), WS q K S * (N S - lam)^2 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have : N S = 0 := Finset.sum_eq_zero fun u hu => if_neg ((Finset.mem_filter.1 hS).2 u hu)
          rw [this]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          mul_nonneg (WS_nonneg h0 h1 K S) (sq_nonneg _)
  rw [le_div_iff₀ hpos]
  have : lam * (lam * ∑ S ∈ K.powerset with (∀ u ∈ I, ¬ T u ⊆ S), WS q K S) ≤ lam * C := by
    rw [← mul_assoc, ← pow_two]; exact hbad
  have := le_of_mul_le_mul_left this hpos
  linarith

end OMA.NM

end M2

section M3
open scoped BigOperators
open Finset
namespace OMA.NM

/-- one index per box, with prescribed sum -/
def Tup (d : ℕ) (cc : Fin d → ℕ) (l m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun i => Finset.Ico (cc i) (cc i + l)).filter fun u => ∑ i, u i = m

theorem mem_Tup {d : ℕ} {cc : Fin d → ℕ} {l m : ℕ} {u : Fin d → ℕ} :
    u ∈ Tup d cc l m ↔ (∀ i, cc i ≤ u i ∧ u i < cc i + l) ∧ ∑ i, u i = m := by
  simp [Tup, Fintype.mem_piFinset]

section
variable {d : ℕ} {cc : Fin d → ℕ} {l m : ℕ}

theorem agree_count (u : Fin d → ℕ) (A : Finset (Fin d)) (hA : A ≠ Finset.univ) :
    (((Tup d cc l m).filter fun v => ∀ i ∈ A, v i = u i).card) ≤ l^(d - 1 - A.card) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ A := by
    by_contra h
    push Not at h
    exact hA (Finset.eq_univ_iff_forall.2 h)
  let B := {i : Fin d // i ∉ insert i0 A}
  let Φ : (Fin d → ℕ) → (B → ℕ) := fun v i => v i.1
  have hcard : (Fintype.piFinset fun i : B => Finset.Ico (cc i.1) (cc i.1 + l)).card = l^(d - 1 - A.card) := by
    rw [Fintype.card_piFinset]
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Finset.prod_const, Finset.card_univ]
    congr 1
    show Fintype.card {i : Fin d // i ∉ insert i0 A} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_insert_of_notMem hi0]
    omega
  rw [← hcard]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro v hv
    have hv' := mem_Tup.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ico.2 (hv'.1 i.1)
  · intro v hv v' hv' h
    have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hv')
    have hne : ∀ i, i ≠ i0 → v i = v' i := by
      intro i hi
      by_cases hiA : i ∈ A
      · rw [h1.2 i hiA, h2.2 i hiA]
      · exact congrFun h ⟨i, by simp [hi, hiA]⟩
    have s1 := (mem_Tup.1 h1.1).2
    have s2 := (mem_Tup.1 h2.1).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at s1 s2
    have : ∑ i ∈ Finset.univ.erase i0, v i = ∑ i ∈ Finset.univ.erase i0, v' i :=
      Finset.sum_congr rfl fun i hi => hne i (Finset.ne_of_mem_erase hi)
    funext i
    by_cases hi : i = i0
    · subst hi; omega
    · exact hne i hi

theorem agree_count_univ (u : Fin d → ℕ) : ((Tup d cc l m).filter fun v => ∀ i ∈ (Finset.univ : Finset (Fin d)), v i = u i).card ≤ 1 := by
  refine Finset.card_le_one.2 fun v hv v' hv' => ?_
  have h1 := (Finset.mem_filter.1 hv).2
  have h2 := (Finset.mem_filter.1 hv').2
  funext i
  rw [h1 i (Finset.mem_univ _), h2 i (Finset.mem_univ _)]

variable (hdis : ∀ i j, i < j → cc i + l ≤ cc j)
include hdis

theorem box_ne {u v : Fin d → ℕ} (hu : u ∈ Tup d cc l m) (hv : v ∈ Tup d cc l m) {i j : Fin d} (h : u i = v j) : i = j := by
  have h1 := (mem_Tup.1 hu).1 i
  have h2 := (mem_Tup.1 hv).1 j
  rcases lt_trichotomy i j with hij | hij | hij
  · have := hdis i j hij; omega
  · exact hij
  · have := hdis j i hij; omega

theorem card_T {u : Fin d → ℕ} (hu : u ∈ Tup d cc l m) : (Finset.univ.image u).card = d := by
  rw [Finset.card_image_of_injective _ fun i j h => box_ne hdis hu hu h, Finset.card_univ, Fintype.card_fin]

theorem card_union {u v : Fin d → ℕ} (hu : u ∈ Tup d cc l m) (hv : v ∈ Tup d cc l m) :
    (Finset.univ.image u ∪ Finset.univ.image v).card + (Finset.univ.filter fun i => v i = u i).card = 2 * d := by
  classical
  have h1 := Finset.card_union_add_card_inter (Finset.univ.image u) (Finset.univ.image v)
  rw [card_T hdis hu, card_T hdis hv] at h1
  have h2 : Finset.univ.image u ∩ Finset.univ.image v = (Finset.univ.filter fun i => v i = u i).image u := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      have := box_ne hdis hv hu hj
      subst this
      exact ⟨j, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨i, hi⟩⟩
  rw [h2, Finset.card_image_of_injective _ fun i j h => box_ne hdis hu hu h] at h1
  omega

theorem pair_bound {q : ℝ} (h0 : 0 < q) (hq1 : q ≤ 1) (hd : 1 ≤ d)
    (hlq : ∀ a, 1 ≤ a → a < d → (l:ℝ)^(d - 1 - a) * q^(d - a) ≤ 1) {u : Fin d → ℕ} (hu : u ∈ Tup d cc l m) :
    ∑ v ∈ Tup d cc l m, q^((Finset.univ.image u ∪ Finset.univ.image v).card) ≤
      q^d * (((Tup d cc l m).card : ℝ) * q^d + 2^d) := by
  classical
  let ag : (Fin d → ℕ) → Finset (Fin d) := fun v => Finset.univ.filter fun i => v i = u i
  have e1 : ∀ v ∈ Tup d cc l m, q^((Finset.univ.image u ∪ Finset.univ.image v).card) = q^d * q^(d - (ag v).card) := by
    intro v hv
    have h1 := card_union hdis hu hv
    have h2 : (ag v).card ≤ d := (Finset.card_filter_le _ _).trans (by simp)
    rw [← pow_add]
    congr 1
    have h3 : (Finset.univ.image u ∪ Finset.univ.image v).card + (ag v).card = 2 * d := h1
    omega
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le _)
  have e2 : ∑ v ∈ Tup d cc l m, q^(d - (ag v).card) =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin d))), ∑ v ∈ Tup d cc l m with ag v = A, q^(d - (ag v).card) :=
    (Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ (ag v)) _).symm
  rw [e2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ v ∈ Tup d cc l m, q^d := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [h]; simp
          · positivity
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc _ ≤ ∑ _A ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅, (1:ℝ) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hA0 : A ≠ ∅ := Finset.ne_of_mem_erase hA
          have hcA : 1 ≤ A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA0)
          have hsub : ((Tup d cc l m).filter fun v => ag v = A) ⊆ (Tup d cc l m).filter fun v => ∀ i ∈ A, v i = u i := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            refine ⟨hv.1, fun i hi => ?_⟩
            rw [← hv.2] at hi
            exact (Finset.mem_filter.1 hi).2
          have e3 : ∑ v ∈ Tup d cc l m with ag v = A, q^(d - (ag v).card) =
              (((Tup d cc l m).filter fun v => ag v = A).card : ℝ) * q^(d - A.card) := by
            rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const, nsmul_eq_mul]
          rw [e3]
          by_cases hAu : A = Finset.univ
          · have h1 : (((Tup d cc l m).filter fun v => ag v = A).card : ℝ) ≤ 1 := by
              have h9 : ((Tup d cc l m).filter fun v => ∀ i ∈ A, v i = u i).card ≤ 1 := by
                rw [hAu]; exact agree_count_univ (cc := cc) (l := l) (m := m) u
              exact_mod_cast (Finset.card_le_card hsub).trans h9
            have h2 : q^(d - A.card) ≤ 1 := pow_le_one₀ h0.le hq1
            calc _ ≤ (1:ℝ) * 1 := mul_le_mul h1 h2 (pow_nonneg h0.le _) zero_le_one
              _ = 1 := one_mul 1
          · have h1 : (((Tup d cc l m).filter fun v => ag v = A).card : ℝ) ≤ (l:ℝ)^(d - 1 - A.card) := by
              have := (Finset.card_le_card hsub).trans (agree_count u A hAu)
              exact_mod_cast this
            have hlt : A.card < d := by
              obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
                by_contra h
                push Not at h
                exact hAu (Finset.eq_univ_iff_forall.2 h)
              have := Finset.card_lt_univ_of_notMem hx
              simpa using this
            exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg h0.le _)).trans (hlq A.card hcA hlt)
      _ ≤ 2^d := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ((Finset.univ : Finset (Finset (Fin d))).erase ∅).card ≤ 2^d :=
            (Finset.card_erase_le).trans (by simp)
          exact_mod_cast this

omit hdis in
theorem Tup_card_ge {k : ℕ} {cc : Fin (k+1) → ℕ} {l m : ℕ} (hm : ∑ i, cc i + (l - 1) = m) (hl : 1 ≤ l) :
    (l / (k+1))^k ≤ (Tup (k+1) cc l m).card := by
  classical
  set r := l / (k+1) with hr
  let Φ : (Fin k → Fin r) → (Fin (k+1) → ℕ) := fun v =>
    Fin.snoc (fun i => cc i.castSucc + (v i : ℕ)) (cc (Fin.last k) + (l - 1 - ∑ i, (v i : ℕ)))
  have hcard : (Finset.univ : Finset (Fin k → Fin r)).card = r^k := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro v _
    have hrl : r * (k+1) ≤ l := Nat.div_mul_le_self l (k+1)
    have hsum : ∑ i, (v i : ℕ) ≤ l - 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hr1 : 1 ≤ r := by
          have := (v ⟨0, hk⟩).isLt
          omega
        have : ∑ i, (v i : ℕ) ≤ ∑ _i : Fin k, r := Finset.sum_le_sum fun i _ => (v i).isLt.le
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
        have e : r * (k+1) = k * r + r := by ring
        omega
    rw [Finset.mem_coe, mem_Tup]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Φ, Fin.snoc_last]; omega
      · simp only [Φ, Fin.snoc_castSucc]
        have h1 := (v i).isLt
        have h2 : r ≤ l := Nat.div_le_self _ _
        omega
    · rw [Fin.sum_univ_castSucc]
      simp only [Φ, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc] at hm
      omega
  · intro v _ v' _ h
    funext i
    have := congrFun h i.castSucc
    simp only [Φ, Fin.snoc_castSucc] at this
    exact Fin.ext (by omega)

omit hdis in
/-- few active sets miss all the tuples -/
theorem bad_bound {k : ℕ} {cc : Fin (k+1) → ℕ} {l m : ℕ} (hdis : ∀ i j, i < j → cc i + l ≤ cc j) (hm : ∑ i, cc i + (l - 1) = m)
    (hl : 1 ≤ l / (k+1)) {q : ℝ} (h0 : 0 < q) (hq1 : q ≤ 1)
    (hlq : ∀ a, 1 ≤ a → a < k+1 → (l:ℝ)^(k+1 - 1 - a) * q^(k+1 - a) ≤ 1) (K : Finset ℕ)
    (hK : ∀ i, Finset.Ico (cc i) (cc i + l) ⊆ K) :
    ∑ S ∈ K.powerset with (∀ u ∈ Tup (k+1) cc l m, ¬ Finset.univ.image u ⊆ S), WS q K S ≤
      2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1)) := by
  have hl1 : 1 ≤ l := by
    by_contra h
    have : l = 0 := by omega
    subst this; simp at hl
  have hcard := Tup_card_ge (cc := cc) hm hl1
  have hcr : ((l / (k+1) : ℕ) : ℝ)^k ≤ ((Tup (k+1) cc l m).card : ℝ) := by exact_mod_cast hcard
  have hlr : (0:ℝ) < ((l / (k+1) : ℕ) : ℝ)^k := by
    have : (0:ℝ) < ((l / (k+1) : ℕ) : ℝ) := by exact_mod_cast hl
    positivity
  have hq : 0 < q^(k+1) := pow_pos h0 _
  have := second_moment q h0.le hq1 K (Tup (k+1) cc l m) (fun u => Finset.univ.image u)
    (fun u hu x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hK i (Finset.mem_Ico.2 ((mem_Tup.1 hu).1 i)))
    (d := k+1) (fun u hu => card_T hdis hu) (C := 2^(k+1)) (mul_pos (hlr.trans_le hcr) hq)
    (fun u hu => pair_bound hdis h0 hq1 (by omega) hlq hu)
  refine this.trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos hlr hq)
  exact mul_le_mul_of_nonneg_right hcr hq.le
end
end OMA.NM

end M3

section M4
open scoped BigOperators
open Finset
namespace OMA.NM

theorem wt_pos (j : ℕ) : 0 < wt j := by unfold wt; positivity

theorem wt_add (a b : ℕ) : wt (a + b) = wt a * (1/2 : ℝ)^b := by
  unfold wt; rw [← pow_add]; congr 1; ring

theorem wt_anti {a b : ℕ} (h : a ≤ b) : wt b ≤ wt a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_add]
  exact mul_le_of_le_one_right (wt_pos a).le (pow_le_one₀ (by norm_num) (by norm_num))

theorem prod_wt (m : ℕ) (f : ℕ → ℕ) : ∏ i ∈ range m, wt (f i) = (1/2 : ℝ)^(∑ i ∈ range m, f i + m) := by
  unfold wt
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; simp

theorem list_prod_range (m : ℕ) (F : ℕ → ℝ) : ((List.range m).map F).prod = ∏ i ∈ range m, F i := by
  rw [Finset.prod_range]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem arr_bound {k M n l : ℕ} (hM : 1 ≤ M) (X : ℕ → ℕ → ℕ) (lo : ℕ → ℕ)
    (hsum : ∀ t < M, ∑ i ∈ range (k+1), X i t = n) (hlo : ∀ i < k, ∀ t < M, lo i ≤ X i t)
    (hcross : ∀ j < k, ∀ t s, t < s → s < M → X j t + l + ∑ i ∈ range j, (X i t - lo i) ≤ X j s)
    {τ : ℝ} (h1 : 1/8 ≤ |τ * (1/2 : ℝ)^(n+(k+1))|) (h2 : |τ * (1/2 : ℝ)^(n+(k+1))| ≤ 1/4) :
    rhs M ((List.range (k+1)).map fun i t => wt (X i t)) τ ≤
      (1 - (1/2 : ℝ)^k * (1/16))^M + (k+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) := by
  set f : ℕ → ℕ → ℝ := fun i t => wt (X i t) with hf
  set L := (List.range (k+1)).map f with hL
  have hlen : L.length = k+1 := by simp [hL]
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hη : (0:ℝ) ≤ (M:ℝ)^k * (1/2)^l := by positivity
  have hprodt : ∀ t < M, ∏ i ∈ range (k+1), f i t = (1/2 : ℝ)^(n+(k+1)) := by
    intro t ht
    rw [hf, prod_wt (k+1) fun i => X i t, hsum t ht]
  have hb := rhs_bound M L (by rw [← List.length_pos_iff]; omega) (by
      intro a ha t
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
      exact (wt_pos _).le) hη τ (by
    intro L1 L2 a hsplit hL2 t s hts hsM
    set j := L1.length with hj
    have hjk : j < k := by
      have e := congrArg List.length hsplit
      rw [hlen, List.length_append, List.length_cons] at e
      have : 0 < L2.length := List.length_pos_iff.2 hL2
      omega
    have hL1 : L1 = (List.range j).map f := by
      have e : L.take j = L1 := by rw [hsplit, hj, List.take_left']; rfl
      rw [← e, hL, ← List.map_take, List.take_range, min_eq_left (by omega)]
    have ha : a = f j := by
      have e1 : L[j]'(by omega) = a := by
        simp only [hsplit]
        rw [List.getElem_append_right (by omega)]
        simp [hj]
      rw [← e1]; simp [hL]
    have hts' : t < M := by omega
    have htot : (L.map fun c => c t).prod = (1/2 : ℝ)^(n+(k+1)) := by
      rw [hL, List.map_map, ← hprodt t hts']
      exact list_prod_range (k+1) fun i => f i t
    have hL1p : (L1.map fun c => c t).prod = ∏ i ∈ range j, f i t := by
      rw [hL1, List.map_map]; exact list_prod_range j fun i => f i t
    have hL1s : (L1.map fun c => ∑ i ∈ Finset.range M, c i).prod = ∏ i ∈ range j, ∑ x ∈ Finset.range M, f i x := by
      rw [hL1, List.map_map]; exact list_prod_range j fun i => ∑ x ∈ Finset.range M, f i x
    set Z := (L2.map fun c => c t).prod with hZ
    have hsplitp : (∏ i ∈ range j, f i t) * (f j t * Z) = (1/2 : ℝ)^(n+(k+1)) := by
      rw [← htot, hsplit, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hL1p, ha]
    have hZ0 : 0 ≤ Z := by
      refine List.prod_nonneg ?_
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have hcL : c ∈ L := by rw [hsplit]; simp [hc]
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hcL
      exact (wt_pos _).le
    rw [hL1s, ha]
    have hs1 : ∏ i ∈ range j, ∑ x ∈ Finset.range M, f i x ≤ ∏ i ∈ range j, ((M:ℝ) * (f i t * (2:ℝ)^(X i t - lo i))) := by
      refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun x _ => (wt_pos _).le) fun i hi => ?_
      have hik : i < k := by have := Finset.mem_range.1 hi; omega
      have e1 : f i t * (2:ℝ)^(X i t - lo i) = wt (lo i) := by
        have : X i t = lo i + (X i t - lo i) := by have := hlo i hik t hts'; omega
        show wt (X i t) * _ = _
        conv_lhs => rw [this]
        rw [wt_add, Nat.add_sub_cancel_left, mul_assoc, ← mul_pow]; norm_num
      rw [e1]
      calc _ ≤ ∑ _x ∈ Finset.range M, wt (lo i) := Finset.sum_le_sum fun x hx => wt_anti (hlo i hik x (Finset.mem_range.1 hx))
        _ = _ := by simp
    have hs2 : f j s ≤ f j t * ((1/2 : ℝ)^l * (1/2)^(∑ i ∈ range j, (X i t - lo i))) := by
      show wt (X j s) ≤ wt (X j t) * _
      rw [← pow_add, ← wt_add]
      refine wt_anti ?_
      have := hcross j hjk t s hts hsM
      omega
    have e2 : ∏ i ∈ range j, ((M:ℝ) * (f i t * (2:ℝ)^(X i t - lo i))) =
        (M:ℝ)^j * ((∏ i ∈ range j, f i t) * (2:ℝ)^(∑ i ∈ range j, (X i t - lo i))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
    set σ := ∑ i ∈ range j, (X i t - lo i) with hσ
    have h2p : (2:ℝ)^σ * (1/2)^σ = 1 := by rw [← mul_pow]; norm_num
    have hP0 : 0 ≤ ∏ i ∈ range j, f i t := Finset.prod_nonneg fun i _ => (wt_pos _).le
    calc |τ| * (∏ i ∈ range j, ∑ x ∈ Finset.range M, f i x) * Z * f j s
        ≤ |τ| * ((M:ℝ)^j * ((∏ i ∈ range j, f i t) * (2:ℝ)^σ)) * Z * (f j t * ((1/2 : ℝ)^l * (1/2)^σ)) := by
          have i1 : |τ| * (∏ i ∈ range j, ∑ x ∈ Finset.range M, f i x) ≤ |τ| * ((M:ℝ)^j * ((∏ i ∈ range j, f i t) * (2:ℝ)^σ)) := by
            rw [← e2]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
          refine mul_le_mul (mul_le_mul_of_nonneg_right i1 hZ0) hs2 (wt_pos _).le ?_
          positivity
      _ = (|τ| * ((∏ i ∈ range j, f i t) * (f j t * Z))) * ((M:ℝ)^j * (1/2)^l) * ((2:ℝ)^σ * (1/2)^σ) := by ring
      _ = |τ * (1/2 : ℝ)^(n+(k+1))| * ((M:ℝ)^j * (1/2)^l) := by
          rw [h2p, hsplitp, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^(n+(k+1))), mul_one]
      _ ≤ 1 * ((M:ℝ)^k * (1/2)^l) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hjk.le) (by positivity)
      _ = _ := one_mul _)
  refine hb.trans ?_
  rw [hlen]
  refine add_le_add ?_ (le_of_eq (by push_cast; ring))
  have hfac : ∀ t ∈ Finset.range M, 1 - (1/2 : ℝ)^(k+1-1) * Real.sin (Real.pi * (τ * (L.map fun c => c t).prod))^2 ≤
      1 - (1/2 : ℝ)^k * (1/16) := by
    intro t ht
    have htot : (L.map fun c => c t).prod = (1/2 : ℝ)^(n+(k+1)) := by
      rw [hL, List.map_map, ← hprodt t (Finset.mem_range.1 ht)]
      exact list_prod_range (k+1) fun i => f i t
    rw [htot, Nat.add_sub_cancel]
    set θ := τ * (1/2 : ℝ)^(n+(k+1)) with hθ
    have hsin : 1/16 ≤ Real.sin (Real.pi * θ)^2 := by
      have e1 : Real.sin (Real.pi * θ)^2 = Real.sin (Real.pi * |θ|)^2 := by
        rcases abs_choice θ with h | h
        · rw [h]
        · rw [h, mul_neg, Real.sin_neg, neg_sq]
      rw [e1]
      have hpi := Real.pi_pos
      have hj := Real.mul_le_sin (x := Real.pi * |θ|) (by positivity) (by nlinarith)
      have e2 : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by field_simp
      rw [e2] at hj
      nlinarith
    have : (0:ℝ) ≤ (1/2)^k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsin this]
  calc _ ≤ ∏ _t ∈ Finset.range M, (1 - (1/2 : ℝ)^k * (1/16)) := by
        refine Finset.prod_le_prod (fun t _ => ?_) hfac
        have a1 : (1/2 : ℝ)^(k+1-1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have a2 : (0:ℝ) ≤ (1/2 : ℝ)^(k+1-1) := by positivity
        have a3 := Real.sin_sq_le_one (Real.pi * (τ * (L.map fun c => c t).prod))
        have a4 := sq_nonneg (Real.sin (Real.pi * (τ * (L.map fun c => c t).prod)))
        nlinarith
    _ = _ := by simp

open Polynomial in
/-- the bound when the fair digits contain an arranged family of tuples -/
theorem good_bound {k M n l : ℕ} (hM : 1 ≤ M) (X : ℕ → ℕ → ℕ) (lo : ℕ → ℕ)
    (hsum : ∀ t < M, ∑ i ∈ range (k+1), X i t = n) (hlo : ∀ i < k, ∀ t < M, lo i ≤ X i t)
    (hcross : ∀ j < k, ∀ t s, t < s → s < M → X j t + l + ∑ i ∈ range j, (X i t - lo i) ≤ X j s)
    (hinj : ∀ i ≤ k, ∀ s t, s < M → t < M → X i s = X i t → s = t)
    (hne : ∀ i j, i < j → j ≤ k → ∀ s t, s < M → t < M → X i s ≠ X j t)
    (J : Finset ℕ) (hJ : ∀ i ≤ k, ∀ t < M, X i t ∈ J) (p : ℕ → ℝ) (hp : ∀ j ∈ J, 0 ≤ p j ∧ p j ≤ 1)
    (hhalf : ∀ i ≤ k, ∀ t < M, p (X i t) = 1/2) (P : ℝ[X]) (hP : P.natDegree = k+1) (τ : ℝ)
    (h1 : 1/8 ≤ |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))|)
    (h2 : |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))| ≤ 1/4) :
    ‖EF p J fun y => e (τ * P.eval y)‖^(2^(k+1)) ≤
      (1 - (1/2 : ℝ)^k * (1/16))^M + (k+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) := by
  classical
  set Gl := (List.range (k+1)).map X with hGl
  set Xs := Gl.foldr (fun x J => (Finset.range M).image x ∪ J) ∅ with hXs
  have hmem : ∀ (G : List (ℕ → ℕ)) (i : ℕ), i ∈ G.foldr (fun x J => (Finset.range M).image x ∪ J) ∅ → ∃ y ∈ G, ∃ t < M, y t = i := by
    intro G
    induction G with
    | nil => intro i hi; simp at hi
    | cons y G ihG =>
      intro i hi
      simp only [List.foldr_cons, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hi
      rcases hi with ⟨t, ht, rfl⟩ | hi
      · exact ⟨y, by simp, t, ht, rfl⟩
      · obtain ⟨y', hy', t, ht, e⟩ := ihG i hi
        exact ⟨y', by simp [hy'], t, ht, e⟩
  have hXJ : Xs ⊆ J := by
    intro i hi
    obtain ⟨y, hy, t, ht, rfl⟩ := hmem Gl i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact hJ a (by have := List.mem_range.1 ha; omega) t ht
  set β := (1 - (1/2 : ℝ)^k * (1/16))^M + (k+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) with hβ
  have hk1 : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hβ0 : 0 ≤ β := by
    have : (0:ℝ) ≤ 1 - (1/2 : ℝ)^k * (1/16) := by linarith
    have hpi := Real.pi_pos
    positivity
  have hkey : ∀ z, ‖EF p Xs fun y => e (τ * P.eval (y + z))‖^(2^(k+1)) ≤ β := by
    intro z
    rw [hXs, EF_groups M Gl]
    · set Q : ℝ[X] := C τ * P.comp (Polynomial.X + C z) with hQ
      have hQe : (fun y => e (τ * P.eval (y + z))) = fun y => e (Q.eval y) := by
        funext y; simp [hQ]
      have hmap : Gl.map (fun x t => wt (x t)) = (List.range (k+1)).map fun i t => wt (X i t) := by
        rw [hGl, List.map_map]; rfl
      have hlen : (Gl.map (fun x t => wt (x t))).length = k+1 := by simp [hGl]
      have hcd : (P.comp (Polynomial.X + C z)).natDegree = k+1 := by
        rw [natDegree_comp, natDegree_X_add_C, mul_one, hP]
      have hQd : Q.natDegree ≤ k+1 := (natDegree_C_mul_le _ _).trans hcd.le
      have hQc : Q.coeff (k+1) = τ * P.leadingCoeff := by
        rw [hQ, coeff_C_mul]
        congr 1
        have := leadingCoeff_comp (p := P) (q := Polynomial.X + C z) (by rw [natDegree_X_add_C]; exact one_ne_zero)
        rw [leadingCoeff_X_add_C, one_pow, mul_one] at this
        rw [← this, Polynomial.leadingCoeff, hcd]
      rw [hQe]
      have hg := gowers M (Gl.map fun x t => wt (x t)) (by rw [← List.length_pos_iff, hlen]; omega) Q (by rw [hlen]; exact hQd)
      rw [hlen, hQc, hmap] at hg
      rw [hmap]
      exact hg.trans (arr_bound hM X lo hsum hlo hcross h1 h2)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hinj i (by have := List.mem_range.1 hi; omega)
    · rw [hGl, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro i j _ hj hij s t hs ht
      exact hne i j hij (by have := List.mem_range.1 hj; omega) s t hs ht
    · intro x hx t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hhalf i (by have := List.mem_range.1 hi; omega) t ht
  have hp2 : 0 < 2^(k+1) := by positivity
  have hroot : ∀ z, ‖EF p Xs fun y => e (τ * P.eval (y + z))‖ ≤ β^((1:ℝ)/((2^(k+1) : ℕ) : ℝ)) := by
    intro z
    have := Real.rpow_le_rpow (by positivity) (hkey z) (by positivity : (0:ℝ) ≤ 1/((2^(k+1) : ℕ) : ℝ))
    rwa [one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hp2.ne', ← one_div] at this
  have hfin := EF_bound (p := p) Xs (J \ Xs) Finset.disjoint_sdiff (fun j hj => hp j (Finset.mem_sdiff.1 hj).1)
    (fun y => e (τ * P.eval y)) hroot
  rw [Finset.union_sdiff_of_subset hXJ] at hfin
  calc _ ≤ (β^((1:ℝ)/((2^(k+1) : ℕ) : ℝ)))^(2^(k+1)) := pow_le_pow_left₀ (norm_nonneg _) hfin _
    _ = β := by rw [one_div, Real.rpow_inv_natCast_pow hβ0 hp2.ne']

end OMA.NM

end M4

section M5
open scoped BigOperators
open Finset
namespace OMA.NM

/-- left ends of the boxes -/
def Gi (l M i : ℕ) : ℕ := l * (M+2)^(i+1)
def lo (k K i : ℕ) : ℕ := K * (k + 1 + i)
def cb (k K l M n t : ℕ) (i : Fin (k+1)) : ℕ :=
  if i.1 < k then lo k K i.1 + t * Gi l M i.1 else n - (l - 1) - ∑ a ∈ range k, (lo k K a + t * Gi l M a)

theorem Gi_dom (l M j : ℕ) : 2 * l + M * ∑ i ∈ range j, Gi l M i ≤ Gi l M j := by
  induction j with
  | zero => simp only [Gi, range_zero, sum_empty, mul_zero, add_zero, zero_add, pow_one]; nlinarith
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have e : Gi l M (j+1) = (M+2) * Gi l M j := by simp only [Gi]; ring
    rw [e]
    nlinarith [Nat.zero_le (Gi l M j)]

theorem Gi_mono (l M : ℕ) {i j : ℕ} (h : i ≤ j) : Gi l M i ≤ Gi l M j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem Gi_ge (l M i : ℕ) : 2 * l ≤ Gi l M i := (Nat.le_add_right _ _).trans (Gi_dom l M i)

section
variable {k K l M n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hK : l * (M+2)^(k+1) ≤ K) (hn : 4 * (k+1)^2 * K ≤ n)
include hk hl hK hn

omit hl hn in
theorem spread {i t : ℕ} (hi : i < k) (ht : t < M) : t * Gi l M i + l ≤ K := by
  have h1 : Gi l M i ≤ Gi l M (k-1) := Gi_mono l M (by omega)
  have h2 : (M+2) * Gi l M (k-1) ≤ K := by
    have : (M+2) * Gi l M (k-1) = l * (M+2)^(k+1) := by
      simp only [Gi]
      have : k - 1 + 1 = k := by omega
      rw [this]; ring
    omega
  have h3 := Gi_ge l M (k-1)
  have h4 : t * Gi l M i ≤ M * Gi l M (k-1) := Nat.mul_le_mul ht.le h1
  nlinarith

omit hl in
theorem sumlo {t : ℕ} (ht : t < M) : ∑ a ∈ range k, (lo k K a + t * Gi l M a) ≤ 2 * (k+1)^2 * K := by
  calc _ ≤ ∑ _a ∈ range k, (2 * (k+1)) * K := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.1 ha
        have := spread hk hK ha' ht
        simp only [lo]
        have h2 : K * (k+1+a) + K ≤ 2 * (k+1) * K := by
          have : K * (k+1+a) + K = K * (k + 1 + a + 1) := by ring
          rw [this, mul_comm (2 * (k+1)) K]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
    _ = k * (2 * (k+1) * K) := by simp
    _ ≤ (k+1) * (2 * (k+1) * K) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem last_ge {t : ℕ} (ht : t < M) : K * (2*k+1) + l ≤ n - (l - 1) - ∑ a ∈ range k, (lo k K a + t * Gi l M a) := by
  have h1 := sumlo hk hK hn ht
  have h2 : l ≤ K := by
    have := spread (K := K) hk hK (i := 0) (t := t) (by omega) ht
    omega
  have h3 : K * (2*k+1) + l + (l - 1) + 2 * (k+1)^2 * K ≤ n := by
    have : K * (2*k+1) + K + K + 2 * (k+1)^2 * K ≤ 4 * (k+1)^2 * K := by
      have : 2 * k + 3 ≤ 2 * (k+1)^2 := by nlinarith
      nlinarith
    omega
  omega

theorem cb_sum {t : ℕ} (ht : t < M) : ∑ i, cb k K l M n t i + (l - 1) = n := by
  rw [Fin.sum_univ_castSucc]
  have e1 : ∀ i : Fin k, cb k K l M n t i.castSucc = lo k K i + t * Gi l M i := by
    intro i; simp [cb]
  have e2 : cb k K l M n t (Fin.last k) = n - (l - 1) - ∑ a ∈ range k, (lo k K a + t * Gi l M a) := by simp [cb]
  rw [e2, Finset.sum_congr rfl fun i _ => e1 i, Fin.sum_univ_eq_sum_range (fun a => lo k K a + t * Gi l M a) k]
  have := last_ge hk hl hK hn ht
  omega

/-- every box lies in its own block -/
theorem cb_block {t : ℕ} (ht : t < M) (i : Fin (k+1)) :
    K * (k+1+i.1) ≤ cb k K l M n t i ∧ (i.1 < k → cb k K l M n t i + l ≤ K * (k+1+i.1+1)) ∧ cb k K l M n t i + l ≤ n + 1 := by
  by_cases hi : i.1 < k
  · have h1 := spread (K := K) hk hK hi ht
    have e : cb k K l M n t i = K * (k+1+i.1) + t * Gi l M i.1 := by simp [cb, hi, lo]
    have h2 : K * (k+1+i.1+1) = K * (k+1+i.1) + K := by ring
    have h3 : K * (k+1+i.1+1) ≤ 4 * (k+1)^2 * K := by
      rw [mul_comm]
      refine Nat.mul_le_mul_right _ ?_
      nlinarith
    refine ⟨by omega, fun _ => by omega, by omega⟩
  · have hik : i.1 = k := by have := i.2; omega
    have e : cb k K l M n t i = n - (l - 1) - ∑ a ∈ range k, (lo k K a + t * Gi l M a) := by simp [cb, hi]
    have h1 := last_ge hk hl hK hn ht
    have h2 : K * (k+1+i.1) = K * (2*k+1) := by rw [hik]; ring
    exact ⟨by omega, fun h => absurd h hi, by omega⟩

theorem cb_dis {t : ℕ} (ht : t < M) (i j : Fin (k+1)) (hij : i < j) : cb k K l M n t i + l ≤ cb k K l M n t j := by
  have hij' : i.1 < j.1 := hij
  have h1 := (cb_block hk hl hK hn ht i).2.1 (by have := j.2; omega)
  have h2 := (cb_block hk hl hK hn ht j).1
  have h3 : K * (k+1+i.1+1) ≤ K * (k+1+j.1) := Nat.mul_le_mul_left _ (by omega)
  omega

open Polynomial in
/-- Fourier bound for a given arrangement of scales -/
theorem fourier_bound {N : ℕ} (hN : n + 1 ≤ N) (hM : 1 ≤ M) (hlk : 1 ≤ l / (k+1)) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {q : ℝ} (h0 : 0 < q) (hq1 : q < 1) (hpq : ∀ j, K * (k+1) ≤ j → j ≤ n → q / 2 ≤ p j ∧ p j ≤ 1 - q / 2)
    (hlq : ∀ a, 1 ≤ a → a < k+1 → (l:ℝ)^(k+1 - 1 - a) * q^(k+1 - a) ≤ 1)
    (P : ℝ[X]) (hP : P.natDegree = k+1) (τ : ℝ)
    (h1 : 1/8 ≤ |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))|)
    (h2 : |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))| ≤ 1/4) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : (1 - (1/2 : ℝ)^k * (1/16))^M + (k+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) ≤ β^(2^(k+1))) :
    ‖EF p (Finset.range N) fun y => e (τ * P.eval y)‖ ≤ M * (2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1))) + β := by
  classical
  set Ks := Finset.Ico (K * (k+1)) (n+1) with hKs
  have hKN : Ks ⊆ Finset.range N := by
    intro j hj
    rw [hKs, Finset.mem_Ico] at hj
    exact Finset.mem_range.2 (by omega)
  let r : ℕ → ℝ := fun j => (p j - q / 2) / (1 - q)
  have hq' : 0 < 1 - q := by linarith
  have hr : ∀ j ∈ Ks, p j = q * (1/2) + (1 - q) * r j := by
    intro j _
    simp only [r]; field_simp; ring
  have hr01 : ∀ j ∈ Ks, 0 ≤ r j ∧ r j ≤ 1 := by
    intro j hj
    rw [hKs, Finset.mem_Ico] at hj
    have := hpq j hj.1 (by omega)
    exact ⟨div_nonneg (by linarith) hq'.le, by rw [div_le_one hq']; linarith⟩
  have hpS : ∀ S j, 0 ≤ pS p r Ks S j ∧ pS p r Ks S j ≤ 1 := by
    intro S j
    unfold pS
    split_ifs with h h'
    · norm_num
    · exact hr01 j h'
    · exact hp j
  set f : ℝ → ℂ := fun y => e (τ * P.eval y) with hf
  have hf1 : ∀ y, ‖f y‖ ≤ 1 := fun y => (e_norm _).le
  rw [EF_mix p r q (Finset.range N) Ks hKN hr f]
  let Bad : Finset ℕ → Prop := fun S => ∃ t ∈ Finset.range M, ∀ u ∈ Tup (k+1) (cb k K l M n t) l n, ¬ Finset.univ.image u ⊆ S
  have hgood : ∀ S ∈ Ks.powerset, ¬ Bad S → ‖EF (pS p r Ks S) (Finset.range N) f‖ ≤ β := by
    intro S hS hb
    have hSK := Finset.mem_powerset.1 hS
    simp only [Bad, not_exists, not_and, not_forall, not_not] at hb
    have hb' : ∀ t, ∃ u : Fin (k+1) → ℕ, t < M → u ∈ Tup (k+1) (cb k K l M n t) l n ∧ Finset.univ.image u ⊆ S := by
      intro t
      by_cases ht : t < M
      · obtain ⟨u, hu, hus⟩ := hb t (Finset.mem_range.2 ht)
        exact ⟨u, fun _ => ⟨hu, hus⟩⟩
      · exact ⟨fun _ => 0, fun h => absurd h ht⟩
    choose u hu using hb'
    let Y : ℕ → ℕ → ℕ := fun i t => if h : i < k+1 then u t ⟨i, h⟩ else 0
    have hY : ∀ i (h : i < k+1) t, Y i t = u t ⟨i, h⟩ := fun i h t => dif_pos h
    have hbox : ∀ i (h : i < k+1) t, t < M → cb k K l M n t ⟨i, h⟩ ≤ Y i t ∧ Y i t < cb k K l M n t ⟨i, h⟩ + l := by
      intro i h t ht
      rw [hY i h]
      exact (mem_Tup.1 (hu t ht).1).1 ⟨i, h⟩
    have hcbi : ∀ i (h : i < k) t, cb k K l M n t ⟨i, by omega⟩ = lo k K i + t * Gi l M i := by
      intro i h t; simp [cb, h]
    have hsum : ∀ t < M, ∑ i ∈ range (k+1), Y i t = n := by
      intro t ht
      rw [← (mem_Tup.1 (hu t ht).1).2, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => hY i.1 i.2 t
    have hlo : ∀ i < k, ∀ t < M, lo k K i ≤ Y i t := by
      intro i hi t ht
      have := (hbox i (by omega) t ht).1
      rw [hcbi i hi] at this
      omega
    have hcross : ∀ j < k, ∀ t s, t < s → s < M → Y j t + l + ∑ i ∈ range j, (Y i t - lo k K i) ≤ Y j s := by
      intro j hj t s hts hs
      have b1 := (hbox j (by omega) t (by omega)).2
      have b2 := (hbox j (by omega) s hs).1
      rw [hcbi j hj] at b1 b2
      have hsumle : ∑ i ∈ range j, (Y i t - lo k K i) ≤ M * ∑ i ∈ range j, Gi l M i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hij := Finset.mem_range.1 hi
        have b3 := (hbox i (by omega) t (by omega)).2
        rw [hcbi i (by omega)] at b3
        have b4 := Gi_ge l M i
        have b5 : (t+1) * Gi l M i ≤ M * Gi l M i := Nat.mul_le_mul_right _ (by omega)
        have b6 : (t+1) * Gi l M i = t * Gi l M i + Gi l M i := by ring
        omega
      have hd := Gi_dom l M j
      have b7 : (t+1) * Gi l M j ≤ s * Gi l M j := Nat.mul_le_mul_right _ (by omega)
      have b8 : (t+1) * Gi l M j = t * Gi l M j + Gi l M j := by ring
      omega
    have hlastlt : ∀ t s, t < s → s < M → Y k s < Y k t := by
      intro t s hts hs
      have b1 := (hbox k (by omega) t (by omega)).1
      have b2 := (hbox k (by omega) s hs).2
      have e1 : ∀ t, cb k K l M n t ⟨k, by omega⟩ = n - (l - 1) - ∑ a ∈ range k, (lo k K a + t * Gi l M a) := by
        intro t; simp [cb]
      rw [e1] at b1 b2
      have g1 := last_ge hk hl hK hn (t := t) (by omega)
      have g2 := last_ge hk hl hK hn (t := s) hs
      have hlt : ∑ a ∈ range k, (lo k K a + t * Gi l M a) + 2 * l ≤ ∑ a ∈ range k, (lo k K a + s * Gi l M a) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun a => lo (k'+1) K a + s * Gi l M a)]
        have i1 : ∑ a ∈ range k', (lo (k'+1) K (a+1) + t * Gi l M (a+1)) ≤ ∑ a ∈ range k', (lo (k'+1) K (a+1) + s * Gi l M (a+1)) :=
          Finset.sum_le_sum fun a _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ hts.le) _
        have i2 := Gi_ge l M 0
        have i3 : (t+1) * Gi l M 0 ≤ s * Gi l M 0 := Nat.mul_le_mul_right _ (by omega)
        have i4 : (t+1) * Gi l M 0 = t * Gi l M 0 + Gi l M 0 := by ring
        omega
      omega
    have hinj : ∀ i ≤ k, ∀ s t, s < M → t < M → Y i s = Y i t → s = t := by
      intro i hi s t hs ht h
      rcases Nat.lt_or_ge i k with hik | hik
      · rcases lt_trichotomy s t with h' | h' | h'
        · have := hcross i hik s t h' ht; omega
        · exact h'
        · have := hcross i hik t s h' hs; omega
      · have hik' : i = k := by omega
        subst hik'
        rcases lt_trichotomy s t with h' | h' | h'
        · have := hlastlt s t h' ht; omega
        · exact h'
        · have := hlastlt t s h' hs; omega
    have hne : ∀ i j, i < j → j ≤ k → ∀ s t, s < M → t < M → Y i s ≠ Y j t := by
      intro i j hij hj s t hs ht
      have b1 := (hbox i (by omega) s hs).2
      have b2 := (hbox j (by omega) t ht).1
      have c1 := (cb_block hk hl hK hn hs ⟨i, by omega⟩).2.1 (by show i < k; omega)
      have c2 := (cb_block hk hl hK hn ht ⟨j, by omega⟩).1
      have c3 : K * (k+1+i+1) ≤ K * (k+1+j) := Nat.mul_le_mul_left _ (by omega)
      simp only at c1 c2
      omega
    have hYS : ∀ i ≤ k, ∀ t < M, Y i t ∈ S := by
      intro i hi t ht
      rw [hY i (by omega)]
      exact (hu t ht).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hgb := good_bound hM Y (lo k K) hsum hlo hcross hinj hne (Finset.range N)
      (fun i hi t ht => hKN (hSK (hYS i hi t ht))) (pS p r Ks S) (fun j _ => hpS S j)
      (fun i hi t ht => by simp [pS, hYS i hi t ht]) P hP τ h1 h2
    exact le_of_pow_le_pow_left₀ (by positivity) hβ0 (hgb.trans hβ)
  have hbadsum : ∑ S ∈ Ks.powerset with Bad S, WS q Ks S ≤ M * (2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1))) := by
    calc _ ≤ ∑ t ∈ Finset.range M, ∑ S ∈ Ks.powerset with (∀ u ∈ Tup (k+1) (cb k K l M n t) l n, ¬ Finset.univ.image u ⊆ S), WS q Ks S := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun S _ => ?_
          split_ifs with hB
          · obtain ⟨t, ht, hS⟩ := hB
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun t => if (∀ u ∈ Tup (k+1) (cb k K l M n t) l n, ¬ Finset.univ.image u ⊆ S) then WS q Ks S else 0) (fun t _ => ?_) ht)
            · rw [if_pos hS]
            · split_ifs
              · exact WS_nonneg h0.le hq1.le _ _
              · exact le_rfl
          · refine Finset.sum_nonneg fun t _ => ?_
            split_ifs
            · exact WS_nonneg h0.le hq1.le _ _
            · exact le_rfl
      _ ≤ ∑ _t ∈ Finset.range M, 2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htM := Finset.mem_range.1 ht
          refine bad_bound (cb_dis hk hl hK hn htM) (cb_sum hk hl hK hn htM) hlk h0 hq1.le hlq Ks fun i => ?_
          intro x hx
          rw [Finset.mem_Ico] at hx
          have hb := cb_block hk hl hK hn htM i
          rw [hKs, Finset.mem_Ico]
          have : K * (k+1) ≤ K * (k+1+i.1) := Nat.mul_le_mul_left _ (by omega)
          omega
      _ = _ := by simp
  calc ‖∑ S ∈ Ks.powerset, WS q Ks S • EF (pS p r Ks S) (Finset.range N) f‖
      ≤ ∑ S ∈ Ks.powerset, WS q Ks S * ‖EF (pS p r Ks S) (Finset.range N) f‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (WS_nonneg h0.le hq1.le _ _)]
    _ ≤ ∑ S ∈ Ks.powerset, ((if Bad S then WS q Ks S else 0) + WS q Ks S * β) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hw := WS_nonneg h0.le hq1.le Ks S
        split_ifs with hB
        · have := EF_norm_le (p := pS p r Ks S) (Finset.range N) (fun j _ => hpS S j) f hf1
          have h3 := mul_le_mul_of_nonneg_left this hw
          have h4 := mul_nonneg hw hβ0
          linarith
        · have := mul_le_mul_of_nonneg_left (hgood S hS hB) hw
          linarith
    _ = ∑ S ∈ Ks.powerset with Bad S, WS q Ks S + β := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, WS_sum, one_mul]
    _ ≤ _ := by linarith
end
end OMA.NM

end M5

section M6
open scoped BigOperators
open Finset Filter
namespace OMA.NM

theorem ev_pow_exp (m : ℕ) (c : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ x : ℝ in atTop, c * x^m ≤ Real.exp (s * x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop m hs).bound (c := 1/(|c|+1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hx0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hx
  calc c * x^m ≤ (|c| + 1) * x^m := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (by positivity)
    _ ≤ _ := by linarith

theorem ev_log_pow (m : ℕ) (c C : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) : ∀ᶠ x : ℝ in atTop, c * (C * Real.log x + 5)^m ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := m)).bound (c := 1/(c * (C+5)^m + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx0 hl
  rw [Real.norm_of_nonneg (by positivity)] at hx
  have hid : ‖(id x : ℝ)‖ = x := by rw [id, Real.norm_of_nonneg (by linarith)]
  rw [hid, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  have h1 : (C * Real.log x + 5)^m ≤ ((C+5) * Real.log x)^m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    nlinarith
  calc c * (C * Real.log x + 5)^m ≤ c * ((C+5) * Real.log x)^m := mul_le_mul_of_nonneg_left h1 hc
    _ = (c * (C+5)^m) * Real.log x^m := by rw [mul_pow]; ring
    _ ≤ (c * (C+5)^m + 1) * Real.log x^m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ x := by linarith

set_option maxHeartbeats 4000000 in
open Polynomial in
theorem decay {k : ℕ} (hk : 1 ≤ k) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hcond : ∀ᶠ j : ℕ in atTop, (Real.log ((j:ℝ)+1))^5 * Real.exp (-((k:ℝ)/(k+1)) * Real.log ((j:ℝ)+1)) ≤ p j * (1 - p j))
    (P : ℝ[X]) (hP : P.natDegree = k+1) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ N ≥ n + 1, ∀ τ : ℝ,
      1/8 ≤ |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))| →
      |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))| ≤ 1/4 →
      ‖EF p (Finset.range N) fun y => e (τ * P.eval y)‖ ≤ 1 / (Real.log n)^2 := by
  set κ : ℝ := (k:ℝ)/(k+1) with hκ
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκh : 1/2 ≤ κ := by
    rw [hκ, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set R : ℕ := 2^(k+1) with hR
  set C : ℝ := 2^(k+4) * (2 * R + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 hcond
  -- eventual inequalities in `x = log n`
  have A1 := ev_log_pow (k+1) (8 * (k+1)^3) C hC0 (by positivity)
  have A2 := ev_log_pow 1 (2^(k+2)) C hC0 (by positivity)
  have A3 := ev_pow_exp 4 4 (show (0:ℝ) < κ by exact hκ0)
  have A4 := ev_pow_exp (4*(k+1)) 1 (show (0:ℝ) < 1/(k+1) by positivity)
  have A5 := ev_pow_exp (2 + (k+2+2*R)) (2^(R+1) * ((k+1) * Real.pi)) one_pos
  have A6 := ev_pow_exp 2 1 one_pos
  have A7 : ∀ᶠ x : ℝ in atTop, 2^(R+1) ≤ x := eventually_ge_atTop _
  have A8 : ∀ᶠ x : ℝ in atTop, 2 * Real.log (4*(k+1)^2) ≤ x := eventually_ge_atTop _
  have A9 : ∀ᶠ x : ℝ in atTop, (32:ℝ) ≤ x := eventually_ge_atTop _
  have A10 := ev_pow_exp 0 (4*(k+1)^2 * (j0+1)) one_pos
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hall := hlogn.eventually (A1.and (A2.and (A3.and (A4.and (A5.and (A6.and (A7.and (A8.and (A9.and A10)))))))))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hall.and (eventually_ge_atTop 1))
  refine ⟨n0, fun n hn N hN τ h1 h2 => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, hn1⟩ := hn0 n hn
  set x := Real.log n with hx
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hexp : Real.exp x = n := Real.exp_log hnpos
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  simp only [one_mul] at a5 a6 a10
  rw [hexp] at a5 a6 a10
  simp only [pow_zero, mul_one] at a10
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  -- parameters
  set M : ℕ := ⌈C * Real.log x⌉₊ + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMlow : C * Real.log x ≤ M := by
    rw [hM]; push_cast; linarith [Nat.le_ceil (C * Real.log x)]
  have hMup : (M:ℝ) + 2 ≤ C * Real.log x + 5 := by
    rw [hM]; push_cast
    have := Nat.ceil_lt_add_one (mul_nonneg hC0 hlogx)
    linarith
  set K : ℕ := n / (4 * (k+1)^2) with hK
  set l : ℕ := K / (M+2)^(k+1) with hl
  have hlk : l / (k+1) = n / (4 * (k+1)^2 * (M+2)^(k+1) * (k+1)) := by
    rw [hl, hK, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← mul_assoc]
  have hQle : (4 * ((k:ℝ)+1)^2 * ((M:ℝ)+2)^(k+1) * (k+1)) ≤ x / 2 := by
    have e1 : ((M:ℝ)+2)^(k+1) ≤ (C * Real.log x + 5)^(k+1) := pow_le_pow_left₀ (by positivity) hMup _
    have e2 : 8 * ((k:ℝ)+1)^3 * ((M:ℝ)+2)^(k+1) ≤ 8 * ((k:ℝ)+1)^3 * (C * Real.log x + 5)^(k+1) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : 4 * ((k:ℝ)+1)^2 * ((M:ℝ)+2)^(k+1) * (k+1) = (8 * ((k:ℝ)+1)^3 * ((M:ℝ)+2)^(k+1)) / 2 := by ring
    rw [e3]; linarith
  have hlkr : n / x^2 ≤ ((l / (k+1) : ℕ) : ℝ) := by
    rw [hlk]
    set Q : ℕ := 4 * (k+1)^2 * (M+2)^(k+1) * (k+1) with hQ
    have hQr : (Q:ℝ) ≤ x / 2 := by rw [hQ]; push_cast; exact hQle
    have hQ0 : 0 < Q := by positivity
    have hQ0' : (0:ℝ) < Q := by exact_mod_cast hQ0
    have hdiv : (n:ℝ) / Q < ((n / Q : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hQ0']
      have h' : n < (n / Q + 1) * Q := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hQ0
      exact_mod_cast h'
    have h3 : 2 * ((n:ℝ) / x^2) ≤ (n:ℝ) / Q := by
      have h5 : (Q:ℝ) ≤ x^2 / 2 := by
        have : x ≤ x^2 := by nlinarith only [hx1]
        linarith
      calc 2 * ((n:ℝ) / x^2) = (n:ℝ) / (x^2 / 2) := by field_simp
        _ ≤ (n:ℝ) / Q := div_le_div_of_nonneg_left hnpos.le hQ0' h5
    have h4 : 1 ≤ n / x^2 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hn2 : 1 ≤ n / x^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hlk1 : 1 ≤ l / (k+1) := by
    have : (1:ℝ) ≤ ((l / (k+1) : ℕ) : ℝ) := hn2.trans hlkr
    exact_mod_cast this
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h] at hlk1; simp at hlk1
    · exact h
  have hlr : n / x^2 ≤ (l:ℝ) := hlkr.trans (by exact_mod_cast Nat.div_le_self _ _)
  have hKl : l * (M+2)^(k+1) ≤ K := Nat.div_mul_le_self _ _
  have hKn : 4 * (k+1)^2 * K ≤ n := Nat.mul_div_le _ _
  have hln : l ≤ n := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  set q : ℝ := x^4 * Real.exp (-κ * x) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have : q * Real.exp (κ * x) = x^4 := by
      rw [hq, mul_assoc, ← Real.exp_add]; simp
    have h3 : 4 * (q * Real.exp (κ * x)) ≤ Real.exp (κ * x) := by rw [this]; exact a3
    have h4 := Real.exp_pos (κ * x)
    nlinarith only [h3, h4]
  have hpq : ∀ j, K * (k+1) ≤ j → j ≤ n → q / 2 ≤ p j ∧ p j ≤ 1 - q / 2 := by
    intro j hj1 hj2
    have hKlow : (n:ℝ) / (4 * (k+1)^2) < K + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have h' : n < (K + 1) * (4 * (k+1)^2) := by
        rw [add_mul, one_mul, hK]
        exact Nat.lt_div_mul_add (by positivity)
      exact_mod_cast h'
    have hKj : (K:ℝ) ≤ j := by
      have : K ≤ j := (Nat.le_mul_of_pos_right K (by omega)).trans hj1
      exact_mod_cast this
    have hjl : (n:ℝ) / (4 * (k+1)^2) ≤ j + 1 := by linarith
    have hjj : j0 ≤ j := by
      have h3 : ((j0:ℝ) + 1) ≤ n / (4 * (k+1)^2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have : (j0:ℝ) ≤ j := by linarith
      exact_mod_cast this
    have hc := hj0 j hjj
    have hlog1 : x / 2 ≤ Real.log ((j:ℝ)+1) := by
      have h3 := Real.log_le_log (by positivity) hjl
      rw [Real.log_div hnpos.ne' (by positivity)] at h3
      linarith
    have hlog2 : Real.log ((j:ℝ)+1) ≤ x + Real.log 2 := by
      rw [hx, ← Real.log_mul hnpos.ne' (by norm_num)]
      refine Real.log_le_log (by positivity) ?_
      have a : (j:ℝ) ≤ n := by exact_mod_cast hj2
      have b : (1:ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlogn2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he : Real.exp (-κ * x) / 2 ≤ Real.exp (-κ * Real.log ((j:ℝ)+1)) := by
      have h3 : -κ * x - Real.log 2 ≤ -κ * Real.log ((j:ℝ)+1) := by nlinarith only [hlog2, hκ0, hκ1, hlogn2]
      have h4 := Real.exp_le_exp.2 h3
      rw [Real.exp_sub, Real.exp_log (by norm_num)] at h4
      exact h4
    have hprod : q / 2 ≤ p j * (1 - p j) := by
      refine le_trans ?_ hc
      have h3 : (x/2)^5 ≤ Real.log ((j:ℝ)+1)^5 := pow_le_pow_left₀ (by linarith) hlog1 5
      calc q / 2 = x^4 * (Real.exp (-κ * x) / 2) := by rw [hq]; ring
        _ ≤ (x/2)^5 * (Real.exp (-κ * x) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (x/2)^5 = x^4 * (x / 32) := by ring
            rw [this]
            have h4 : 1 ≤ x / 32 := by linarith
            nlinarith only [pow_pos hx0 4, h4]
        _ ≤ _ := mul_le_mul h3 he (by positivity) (pow_nonneg (by linarith) 5)
    have hpj := hp j
    constructor <;> nlinarith only [hpj.1, hpj.2, hprod]
  have hlq : ∀ a, 1 ≤ a → a < k+1 → (l:ℝ)^(k+1 - 1 - a) * q^(k+1 - a) ≤ 1 := by
    intro a ha1 ha2
    obtain ⟨c, hc⟩ : ∃ c, k = a + c := ⟨k - a, by omega⟩
    have e1 : k + 1 - 1 - a = c := by omega
    have e2 : k + 1 - a = c + 1 := by omega
    rw [e1, e2]
    have hlx : (l:ℝ)^c ≤ Real.exp (c * x) := by
      rw [Real.exp_nat_mul, hexp]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hln) c
    have hqq : q^(c+1) = x^(4*(c+1)) * Real.exp (((c+1 : ℕ) : ℝ) * (-κ * x)) := by
      rw [hq, mul_pow, ← pow_mul, Real.exp_nat_mul]
    have hx4 : x^(4*(c+1)) ≤ Real.exp (1/(k+1) * x) := by
      refine le_trans (pow_le_pow_right₀ hx1 (by omega : 4*(c+1) ≤ 4*(k+1))) ?_
      linarith
    calc (l:ℝ)^c * q^(c+1) ≤ Real.exp (c * x) * (Real.exp (1/(k+1) * x) * Real.exp (((c+1 : ℕ) : ℝ) * (-κ * x))) := by
          rw [hqq]
          refine mul_le_mul hlx (mul_le_mul_of_nonneg_right hx4 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((c + 1/(k+1) + ((c+1 : ℕ) : ℝ) * (-κ)) * x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          refine mul_nonpos_of_nonpos_of_nonneg ?_ hx0.le
          have hkr : (k:ℝ) = a + c := by rw [hc]; push_cast; ring
          have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
          have hk1 : (0:ℝ) < k + 1 := by positivity
          have : (c:ℝ) + 1/(k+1) + ((c+1 : ℕ) : ℝ) * (-κ) = (c * (k+1) + 1 - (c+1) * k) / (k+1) := by
            rw [hκ]; push_cast; field_simp; ring
          rw [this, div_nonpos_iff]
          right
          refine ⟨?_, hk1.le⟩
          rw [hkr]; nlinarith only [ha1']
  -- the two error terms
  have hMx : (M:ℝ) * 2^(k+2) ≤ x := by
    have : 2^(k+2) * (C * Real.log x + 5)^1 ≤ x := a2
    rw [pow_one] at this
    have h3 : (M:ℝ) ≤ C * Real.log x + 5 := by linarith
    have h4 : (0:ℝ) < 2^(k+2) := by positivity
    nlinarith only [this, h3, h4]
  have hMxx : (M:ℝ) ≤ x := by
    have h4 : (1:ℝ) ≤ 2^(k+2) := one_le_pow₀ (by norm_num)
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith only [this, h4, hMx]
  set β : ℝ := 1 / (2 * x^2) with hβd
  have hβ0 : 0 ≤ β := by positivity
  have hδ : (1/2 : ℝ)^k * (1/16) = 1 / 2^(k+4) := by rw [pow_add, div_pow, one_pow]; norm_num; ring
  have hβ : (1 - (1/2 : ℝ)^k * (1/16))^M + (k+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) ≤ β^(2^(k+1)) := by
    have hβR : β^(2^(k+1)) = 1 / (2^R * x^(2*R)) := by
      rw [hβd, div_pow, one_pow, mul_pow, ← pow_mul, hR]
    have t1 : (1 - (1/2 : ℝ)^k * (1/16))^M ≤ 1 / (2^(R+1) * x^(2*R)) := by
      rw [hδ]
      have h3 : (1 - 1 / (2:ℝ)^(k+4))^M ≤ Real.exp (-(1 / 2^(k+4)))^M := by
        refine pow_le_pow_left₀ ?_ (by have := Real.add_one_le_exp (-(1 / (2:ℝ)^(k+4))); linarith) M
        have : 1 / (2:ℝ)^(k+4) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        linarith
      refine h3.trans ?_
      rw [← Real.exp_nat_mul]
      have h4 : (M:ℝ) * -(1 / 2^(k+4)) ≤ -((2 * R + 1 : ℕ) : ℝ) * Real.log x := by
        have h5 : C * Real.log x / 2^(k+4) ≤ M / 2^(k+4) := div_le_div_of_nonneg_right hMlow (by positivity)
        have h6 : C * Real.log x / 2^(k+4) = (2 * R + 1) * Real.log x := by
          rw [hC]; field_simp
        rw [h6] at h5
        have h7 : (M:ℝ) * -(1 / 2^(k+4)) = -(M / 2^(k+4)) := by ring
        rw [h7]; push_cast; linarith
      refine (Real.exp_le_exp.2 h4).trans ?_
      have h8 : Real.exp (-((2 * R + 1 : ℕ) : ℝ) * Real.log x) = 1 / x^(2*R+1) := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx0, one_div]
      rw [h8]
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_succ x]
      have h9 : 0 < x^(2*R) := by positivity
      nlinarith only [h9, a7]
    have t2 : ((k:ℝ)+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) ≤ 1 / (2^(R+1) * x^(2*R)) := by
      have hpi := Real.pi_pos
      have hl2 : (l:ℝ) ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
      have h3 : n / x^2 ≤ (2:ℝ)^l := hlr.trans hl2
      rw [div_le_iff₀ (by positivity)] at h3
      have h4 : (2^(R+1) * ((k+1) * Real.pi)) * x^(2 + (k+2+2*R)) ≤ 2^l * x^2 := a5.trans h3
      have h5 : (2^(R+1) * ((k+1) * Real.pi)) * x^(k+2+2*R) ≤ (2:ℝ)^l := by
        have e : x^(2 + (k+2+2*R)) = x^(k+2+2*R) * x^2 := by rw [pow_add]; ring
        rw [e, ← mul_assoc] at h4
        exact le_of_mul_le_mul_right h4 (by positivity)
      have h6 : (M:ℝ)^(k+2) ≤ x^(k+2) := pow_le_pow_left₀ (by positivity) hMxx _
      rw [le_div_iff₀ (by positivity)]
      have e : ((k:ℝ)+1) * ((M:ℝ)^2 * (Real.pi * ((M:ℝ)^k * (1/2)^l))) * (2^(R+1) * x^(2*R)) =
          ((2^(R+1) * ((k+1) * Real.pi)) * ((M:ℝ)^(k+2) * x^(2*R))) * (1/2)^l := by ring
      rw [e]
      have h7 : (2^(R+1) * (((k:ℝ)+1) * Real.pi)) * ((M:ℝ)^(k+2) * x^(2*R)) ≤ 2^l := by
        refine le_trans ?_ h5
        rw [pow_add x (k+2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h6 (by positivity)
      calc _ ≤ (2:ℝ)^l * (1/2)^l := mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    rw [hβR]
    have e : 1 / (2^R * x^(2*R)) = 1 / (2^(R+1) * x^(2*R)) + 1 / (2^(R+1) * x^(2*R)) := by
      rw [pow_succ]; field_simp; ring
    rw [e]
    exact add_le_add t1 t2
  have hfb := fourier_bound hk hl1 hKl hKn hN hM1 hlk1 p hp hq0 hq1 hpq hlq P hP τ h1 h2 hβ0 hβ
  refine hfb.trans ?_
  have hbad : (M:ℝ) * (2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1))) ≤ 1 / (2 * x^2) := by
    have hden : x^(2*k+4) ≤ ((l / (k+1) : ℕ) : ℝ)^k * q^(k+1) := by
      have h3 : (n / x^2)^k ≤ ((l / (k+1) : ℕ) : ℝ)^k := pow_le_pow_left₀ (by positivity) hlkr k
      have h4 : (n / x^2)^k * q^(k+1) = x^(2*k+4) := by
        have e1 : q^(k+1) = x^(4*(k+1)) * Real.exp (((k+1 : ℕ) : ℝ) * (-κ * x)) := by
          rw [hq, mul_pow, ← pow_mul, Real.exp_nat_mul]
        have e2 : ((k+1 : ℕ) : ℝ) * (-κ * x) = -((k:ℝ) * x) := by
          rw [hκ]; push_cast; field_simp
        have e3 : (n:ℝ)^k = Real.exp ((k:ℝ) * x) := by rw [Real.exp_nat_mul, hexp]
        rw [e1, e2, div_pow, e3, Real.exp_neg, ← pow_mul]
        have h5 := Real.exp_pos ((k:ℝ) * x)
        have e4 : x^(4*(k+1)) = x^(2*k) * x^(2*k+4) := by rw [← pow_add]; congr 1; ring
        rw [e4]
        field_simp
      rw [← h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : (M:ℝ) * (2^(k+1) / (((l / (k+1) : ℕ) : ℝ)^k * q^(k+1))) ≤ M * (2^(k+1) / x^(2*k+4)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (Nat.cast_nonneg M)
    refine h6.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : (M:ℝ) * 2^(k+1) * 2 ≤ x := by
      have : (M:ℝ) * 2^(k+1) * 2 = M * 2^(k+2) := by ring
      rw [this]; exact hMx
    have h8 : x^(2*k+4) = x^(2*k+1) * (x * x^2) := by ring
    have h9 : 1 ≤ x^(2*k+1) := one_le_pow₀ hx1
    have h10 : (0:ℝ) ≤ x^2 := by positivity
    calc (M:ℝ) * 2^(k+1) * (2 * x^2) = (M * 2^(k+1) * 2) * x^2 := by ring
      _ ≤ x * x^2 := mul_le_mul_of_nonneg_right h7 h10
      _ ≤ x^(2*k+1) * (x * x^2) := le_mul_of_one_le_left (by positivity) h9
      _ = 1 * x^(2*k+4) := by rw [h8, one_mul]
  have e : 1 / x^2 = 1 / (2 * x^2) + β := by rw [hβd]; field_simp; ring
  rw [e]
  linarith

end OMA.NM

end M6

section M7
open scoped BigOperators Topology ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory
namespace OMA.NM

section link
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Bool} {p : ℕ → ℝ}

noncomputable def XN (ξ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range N, if ξ j ω then wt j else 0

noncomputable def bv (ξ : ℕ → Ω → Bool) (ω : Ω) : ℝ := ∑' j : ℕ, (if ξ j ω then 1 else 0) / (2 : ℝ) ^ (j + 1)

theorem wt_eq (j : ℕ) : wt j = 1 / (2:ℝ)^(j+1) := by unfold wt; rw [one_div_pow]

omit [MeasurableSpace Ω] in
theorem XN_tendsto (ω : Ω) : Tendsto (fun N => XN ξ N ω) atTop (𝓝 (bv ξ ω)) := by
  have hs : Summable fun j : ℕ => (if ξ j ω then (1:ℝ) else 0) / (2 : ℝ) ^ (j + 1) := by
    have hg : Summable fun j : ℕ => (1/2 : ℝ)^(j+1) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hg
    · split_ifs <;> positivity
    · rw [one_div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs <;> norm_num
  have := hs.hasSum.tendsto_sum_nat
  refine this.congr fun N => ?_
  unfold XN
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [wt_eq]
  · simp

variable (hξ : ∀ j, Measurable (ξ j))
include hξ

theorem XN_meas (N : ℕ) : Measurable (XN ξ N) := by
  unfold XN
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (hξ j (measurableSet_singleton true)) measurable_const measurable_const

theorem bv_meas : Measurable (bv ξ) :=
  measurable_of_tendsto_metrizable (fun N => XN_meas hξ N) (tendsto_pi_nhds.2 fun ω => XN_tendsto ω)

variable (hind : iIndepFun ξ μ) (hp : ∀ j, p j = (μ {ω | ξ j ω = true}).toReal)
include hp

theorem p01 (j : ℕ) : 0 ≤ p j ∧ p j ≤ 1 := by
  rw [hp]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have := ENNReal.toReal_mono (by simp) (prob_le_one (μ := μ) (s := {ω | ξ j ω = true}))
  simpa using this

include hind

theorem pattern (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N) :
    (μ {ω | ∀ j ∈ range N, (ξ j ω = true ↔ j ∈ S)}).toReal = (∏ j ∈ S, p j) * ∏ j ∈ range N \ S, (1 - p j) := by
  classical
  let A : ℕ → Set Bool := fun j => if j ∈ S then {true} else {false}
  have hset : {ω | ∀ j ∈ range N, (ξ j ω = true ↔ j ∈ S)} = ⋂ j ∈ range N, ξ j ⁻¹' A j := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall₂_congr fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [A, hj]
    · simp [A, hj]
  rw [hset, hind.measure_inter_preimage_eq_mul (range N) (sets := A) fun j _ => MeasurableSet.of_discrete, ENNReal.toReal_prod]
  have hone : ∀ j, (μ (ξ j ⁻¹' {false})).toReal = 1 - p j := by
    intro j
    have e1 : ξ j ⁻¹' {false} = {ω | ξ j ω = true}ᶜ := by
      ext ω; simp
    have hms : MeasurableSet {ω | ξ j ω = true} := hξ j (measurableSet_singleton true)
    rw [e1, prob_compl_eq_one_sub hms, ENNReal.toReal_sub_of_le prob_le_one (by simp), hp]
    simp
  have hval : ∀ j ∈ range N, (μ (ξ j ⁻¹' A j)).toReal = if j ∈ S then p j else 1 - p j := by
    intro j _
    by_cases hj : j ∈ S
    · simp only [A, hj, if_true]; rw [hp]; rfl
    · simp only [A, hj, if_false]; exact hone j
  rw [Finset.prod_congr rfl hval, Finset.prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp

theorem int_XN (N : ℕ) (f : ℝ → ℂ) : ∫ ω, f (XN ξ N ω) ∂μ = EF p (range N) f := by
  classical
  let A : Finset ℕ → Set Ω := fun S => {ω | ∀ j ∈ range N, (ξ j ω = true ↔ j ∈ S)}
  have hA : ∀ S, MeasurableSet (A S) := by
    intro S
    have : A S = ⋂ j ∈ range N, {ω | ξ j ω = true ↔ j ∈ S} := by ext ω; simp [A]
    rw [this]
    refine Finset.measurableSet_biInter _ fun j _ => ?_
    by_cases hj : j ∈ S
    · simp only [hj, iff_true]; exact hξ j (measurableSet_singleton true)
    · simp only [hj, iff_false]
      exact (hξ j (measurableSet_singleton true)).compl
  have hpt : ∀ ω, f (XN ξ N ω) = ∑ S ∈ (range N).powerset, (A S).indicator (fun _ => f (∑ j ∈ S, wt j)) ω := by
    intro ω
    set S0 := (range N).filter fun j => ξ j ω = true with hS0
    have hmem : S0 ∈ (range N).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single_of_mem S0 hmem]
    · rw [Set.indicator_of_mem]
      · congr 1
        rw [hS0, Finset.sum_filter]; rfl
      · intro j hj
        simp only [hS0, Finset.mem_filter]
        exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
    · intro S hS hne
      rw [Set.indicator_of_notMem]
      intro hω
      apply hne
      ext j
      simp only [hS0, Finset.mem_filter]
      constructor
      · intro hj
        have hjN := Finset.mem_powerset.1 hS hj
        exact ⟨hjN, (hω j hjN).2 hj⟩
      · rintro ⟨hjN, hj⟩
        exact (hω j hjN).1 hj
  simp_rw [hpt]
  rw [integral_finset_sum]
  · unfold EF
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [integral_indicator_const _ (hA S), Measure.real]
    rw [pattern hξ hind hp N S (Finset.mem_powerset.1 hS)]
  · intro S _
    exact (integrable_const _).indicator (hA S)

open Polynomial in
theorem phi_le (P : ℝ[X]) (τ B : ℝ) (hB : ∀ᶠ N in atTop, ‖EF p (range N) fun y => e (τ * P.eval y)‖ ≤ B) :
    ‖∫ ω, e (τ * P.eval (bv ξ ω)) ∂μ‖ ≤ B := by
  have hcont : Continuous fun y : ℝ => e (τ * P.eval y) := by
    unfold e
    have := P.continuous
    fun_prop
  have hlim : Tendsto (fun N => ∫ ω, e (τ * P.eval (XN ξ N ω)) ∂μ) atTop (𝓝 (∫ ω, e (τ * P.eval (bv ξ ω)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro N
      exact (hcont.measurable.comp (XN_meas hξ N)).aestronglyMeasurable
    · intro N
      exact ae_of_all _ fun ω => (e_norm _).le
    · exact ae_of_all _ fun ω => (hcont.tendsto _).comp (XN_tendsto ω)
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [hB] with N hN
  rwa [int_XN hξ hind hp N fun y => e (τ * P.eval y)]

open Polynomial in
/-- decay of the Fourier transform along the frequencies `h (b^j - b^i)` -/
theorem phi_decay {k : ℕ} (hk : 1 ≤ k)
    (hcond : ∀ᶠ j : ℕ in atTop, (Real.log ((j:ℝ)+1))^5 * Real.exp (-((k:ℝ)/(k+1)) * Real.log ((j:ℝ)+1)) ≤ p j * (1 - p j))
    (P : ℝ[X]) (hP : P.natDegree = k+1) (b : ℕ) (hb : 2 ≤ b) (h : ℤ) (hh : h ≠ 0) :
    ∃ J1 : ℕ, ∀ j ≥ J1, ∀ i < j,
      ‖∫ ω, e (((h:ℝ) * ((b:ℝ)^j - (b:ℝ)^i)) * P.eval (bv ξ ω)) ∂μ‖ ≤ 4 / (Real.log j)^2 := by
  obtain ⟨n0, hn0⟩ := decay hk p (p01 hξ hp) hcond P hP
  have hlc : P.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at hP
  set A : ℝ := |((k+1).factorial : ℝ) * P.leadingCoeff| with hA
  have hA0 : 0 < A := abs_pos.2 (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _)) hlc)
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℕ, (1/2 : ℝ)^a0 ≤ A := by
    obtain ⟨a0, h0⟩ := exists_pow_lt_of_lt_one hA0 (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨a0, h0.le⟩
  refine ⟨2 * (a0 + k + n0 + 4), fun j hj i hij => ?_⟩
  set τ : ℝ := (h:ℝ) * ((b:ℝ)^j - (b:ℝ)^i) with hτ
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hdiff : (2:ℝ)^(j-1) ≤ (b:ℝ)^j - (b:ℝ)^i := by
    have e1 : (b:ℝ)^i ≤ (b:ℝ)^(j-1) := pow_le_pow_right₀ (by linarith) (by omega)
    have e2 : (b:ℝ)^j = (b:ℝ)^(j-1) * b := by rw [← pow_succ]; congr 1; omega
    have e3 : (2:ℝ)^(j-1) ≤ (b:ℝ)^(j-1) := pow_le_pow_left₀ (by norm_num) hbr _
    rw [e2]
    have hB : (0:ℝ) ≤ (b:ℝ)^(j-1) := by positivity
    nlinarith only [e1, e3, mul_nonneg hB (sub_nonneg.2 hbr)]
  have hh1 : (1:ℝ) ≤ |(h:ℝ)| := by
    have : (1:ℤ) ≤ |h| := Int.one_le_abs hh
    exact_mod_cast this
  have hτ1 : (2:ℝ)^(j-1) ≤ |τ| := by
    rw [hτ, abs_mul, abs_of_nonneg (le_trans (by positivity) hdiff)]
    have : (0:ℝ) < 2^(j-1) := by positivity
    nlinarith only [hdiff, hh1, this]
  set y : ℝ := A * |τ| with hy
  have hy1 : (2:ℝ)^(j-1-a0) ≤ y := by
    have e1 : (2:ℝ)^(j-1-a0) = (1/2)^a0 * 2^(j-1) := by
      have : j - 1 = (j - 1 - a0) + a0 := by omega
      conv_rhs => rw [this, pow_add]
      rw [mul_comm ((1/2 : ℝ)^a0), mul_assoc, ← mul_pow]; norm_num
    rw [e1, hy]
    exact mul_le_mul ha0 hτ1 (by positivity) hA0.le
  have hy0 : 1 ≤ y := le_trans (one_le_pow₀ (by norm_num)) hy1
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hy0 (by norm_num : (1:ℝ) < 2)
  have hmj : j - 1 - a0 ≤ m := by
    by_contra hcon
    have : (2:ℝ)^(m+1) ≤ 2^(j-1-a0) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨n, hn⟩ : ∃ n, m + 3 = n + (k+1) := ⟨m + 2 - k, by omega⟩
  have hnj : j ≤ 2 * n := by omega
  have hnn0 : n0 ≤ n := by omega
  have hval : |(((k+1).factorial : ℝ) * (τ * P.leadingCoeff)) * (1/2 : ℝ)^(n+(k+1))| = y * (1/2)^(m+3) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^(n+(k+1))), ← hn, hy, hA]
    congr 1
    rw [← abs_mul]; congr 1; ring
  have h2m : (2:ℝ)^m * (1/2)^m = 1 := by rw [← mul_pow]; norm_num
  have hhalf : (0:ℝ) < (1/2)^m := by positivity
  have g1 : 1/8 ≤ y * (1/2 : ℝ)^(m+3) := by
    have : y * (1/2 : ℝ)^(m+3) = y * (1/2)^m * (1/8) := by rw [pow_add]; norm_num; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hm1 hhalf.le
    linarith
  have g2 : y * (1/2 : ℝ)^(m+3) ≤ 1/4 := by
    have : y * (1/2 : ℝ)^(m+3) = y * (1/2)^m * (1/8) := by rw [pow_add]; norm_num; ring
    rw [this]
    have h3 := mul_le_mul_of_nonneg_right hm2.le hhalf.le
    have h4 : (2:ℝ)^(m+1) * (1/2)^m = 2 := by rw [pow_succ]; linear_combination 2 * h2m
    linarith
  have hfin : ‖∫ ω, e (τ * P.eval (bv ξ ω)) ∂μ‖ ≤ 1 / (Real.log n)^2 := by
    refine phi_le hξ hind hp P τ _ ?_
    filter_upwards [eventually_ge_atTop (n+1)] with N hN
    exact hn0 n hnn0 N hN τ (by rw [hval]; exact g1) (by rw [hval]; exact g2)
  refine hfin.trans ?_
  have hj8 : (4:ℝ) ≤ j := by exact_mod_cast (by omega : 4 ≤ j)
  have hlj : 0 < Real.log j := Real.log_pos (by linarith)
  have hln : Real.log j / 2 ≤ Real.log n := by
    have h3 : (j:ℝ) / 2 ≤ n := by
      have : (j:ℝ) ≤ 2 * n := by exact_mod_cast hnj
      linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_div (by positivity) (by norm_num)] at h4
    have h5 := Real.log_le_log (by norm_num) hj8
    have h6 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    linarith
  have h7 : (Real.log j / 2)^2 ≤ (Real.log n)^2 := pow_le_pow_left₀ (by positivity) hln 2
  calc 1 / (Real.log n)^2 ≤ 1 / (Real.log j / 2)^2 := one_div_le_one_div_of_le (by positivity) h7
    _ = 4 / (Real.log j)^2 := by field_simp; norm_num
end link

/-- slowly varying means: the Davenport-Erdős-LeVeque argument -/
theorem del (s : ℕ → ℂ) (h0 : s 0 = 0) (h1 : ∀ N, ‖s (N+1) - s N‖ ≤ 1)
    (hs : Summable fun N : ℕ => ‖s N / N‖^2 / N) : Tendsto (fun N : ℕ => s N / N) atTop (𝓝 0) := by
  have hdiff : ∀ N m, ‖s (N+m) - s N‖ ≤ m := by
    intro N m
    induction m with
    | zero => simp
    | succ m ih =>
      have : s (N + (m+1)) - s N = (s (N+m+1) - s (N+m)) + (s (N+m) - s N) := by rw [← add_assoc]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith [h1 (N+m)]
  rw [Metric.tendsto_atTop]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hinf⟩ := hcon
  obtain ⟨F, hF⟩ := (summable_iff_vanishing_norm.1 hs) (ε^3/20) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x ∈ F, x < B := ⟨F.sup id + 1, fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
  obtain ⟨N, hN, hNε⟩ := hinf (B+1)
  rw [dist_zero_right] at hNε
  have hN0 : 1 ≤ N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  have hsN : ε * N ≤ ‖s N‖ := by
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hNr] at hNε
    exact hNε
  have hε1 : ε ≤ 1 := by
    have := hdiff 0 N
    rw [zero_add, h0, sub_zero] at this
    have h3 : ε * N ≤ 1 * N := by linarith
    exact le_of_mul_le_mul_right h3 hNr
  set m := ⌊ε * N / 4⌋₊ with hm
  have hmle : (m:ℝ) ≤ ε * N / 4 := Nat.floor_le (by positivity)
  have hmlt : ε * N / 4 < m + 1 := Nat.lt_floor_add_one _
  let t : Finset ℕ := Finset.Icc N (N + m)
  have hdis : Disjoint t F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    have := hB x hxF
    have := (Finset.mem_Icc.1 hx).1
    omega
  have hsmall := hF t hdis
  have hterm : ∀ x ∈ t, ε^2 / (5 * N) ≤ ‖s x / x‖^2 / x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hx1
    have hc : (c:ℝ) ≤ m := by exact_mod_cast (by omega : c ≤ m)
    have hd := hdiff N c
    have hlow : 3/4 * (ε * N) ≤ ‖s (N+c)‖ := by
      have : ‖s N‖ ≤ ‖s (N+c)‖ + ‖s (N+c) - s N‖ := by
        have := norm_sub_norm_le (s N) (s (N+c))
        rw [norm_sub_rev] at this
        linarith
      linarith
    have hxr : ((N+c : ℕ) : ℝ) ≤ 5/4 * N := by push_cast; nlinarith only [hc, hmle, hε1, hNr]
    have hxp : (0:ℝ) < ((N+c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + c)
    have hm2 : ε / 2 ≤ ‖s (N+c) / ((N+c : ℕ) : ℂ)‖ := by
      rw [norm_div, Complex.norm_natCast, le_div_iff₀ hxp]
      nlinarith only [hlow, hxr, hε, hNr]
    have h4 : (ε/2)^2 ≤ ‖s (N+c) / ((N+c : ℕ) : ℂ)‖^2 := pow_le_pow_left₀ (by positivity) hm2 2
    calc ε^2 / (5 * N) = (ε/2)^2 / (5/4 * N) := by field_simp; norm_num
      _ ≤ ‖s (N+c) / ((N+c : ℕ) : ℂ)‖^2 / ((N+c : ℕ) : ℝ) := div_le_div₀ (by positivity) h4 hxp hxr
  have hsum : ε^3/20 ≤ ∑ x ∈ t, ‖s x / x‖^2 / x := by
    calc ε^3/20 = (ε * N / 4) * (ε^2 / (5 * N)) := by field_simp; norm_num
      _ ≤ (m + 1) * (ε^2 / (5 * N)) := mul_le_mul_of_nonneg_right hmlt.le (by positivity)
      _ = ∑ _x ∈ t, ε^2 / (5 * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp only [t, Nat.card_Icc]
          have : N + m + 1 - N = m + 1 := by omega
          rw [this]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have := le_abs_self (∑ x ∈ t, ‖s x / x‖^2 / x)
  rw [Real.norm_eq_abs] at hsmall
  linarith

theorem summable_log : Summable fun N : ℕ => 1 / ((N:ℝ) * (Real.log ((N:ℝ)+1))^2) := by
  rw [← summable_condensed_iff_of_nonneg (fun N => by positivity)]
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Summable fun k : ℕ => 4 / (Real.log 2)^2 * (1 / ((k:ℝ)+1)^2) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      simpa using this
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hb
    have hlog : ((k:ℝ)+1)/2 * Real.log 2 ≤ Real.log (((2^k : ℕ) : ℝ) + 1) := by
      push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero, zero_add, pow_zero]
        rw [show (1:ℝ) + 1 = 2 by norm_num]; linarith
      · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
        have h3 : (k:ℝ) * Real.log 2 ≤ Real.log ((2:ℝ)^k + 1) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (by linarith)
        nlinarith only [h3, hk1, hl2]
    have h4 : (((k:ℝ)+1)/2 * Real.log 2)^2 ≤ (Real.log (((2^k : ℕ) : ℝ) + 1))^2 := pow_le_pow_left₀ (by positivity) hlog 2
    have h5 : (0:ℝ) < 2^k := by positivity
    calc (2:ℝ)^k * (1 / (((2^k : ℕ) : ℝ) * (Real.log (((2^k : ℕ) : ℝ) + 1))^2)) = 1 / (Real.log (((2^k : ℕ) : ℝ) + 1))^2 := by
          have h6 : (0:ℝ) < Real.log (((2^k : ℕ) : ℝ) + 1) := lt_of_lt_of_le (by positivity) hlog
          push_cast at h6 ⊢
          field_simp
      _ ≤ 1 / (((k:ℝ)+1)/2 * Real.log 2)^2 := one_div_le_one_div_of_le (by positivity) h4
      _ = _ := by field_simp; norm_num
  · intro m n hm hmn
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have hl : 0 < Real.log ((m:ℝ)+1) := Real.log_pos (by linarith)
    have hl' : Real.log ((m:ℝ)+1) ≤ Real.log ((n:ℝ)+1) := Real.log_le_log (by linarith) (by linarith)
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul hmn' (pow_le_pow_left₀ hl.le hl' 2) (by positivity) (by linarith)

section final
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- almost sure convergence from decay of the correlations -/
theorem ae_mean (Y : Ω → ℝ) (hY : Measurable Y) (τ : ℕ → ℝ) (J1 : ℕ)
    (hdec : ∀ j ≥ J1, ∀ i < j, ‖∫ ω, e ((τ j - τ i) * Y ω) ∂μ‖ ≤ 4 / (Real.log j)^2) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ j ∈ range N, e (τ j * Y ω)) / N) atTop (𝓝 0) := by
  have hec : Continuous e := by unfold e; fun_prop
  have hem : ∀ r : ℝ, Measurable fun ω => e (r * Y ω) := fun r => hec.measurable.comp (hY.const_mul r)
  let s : ℕ → Ω → ℂ := fun N ω => ∑ j ∈ range N, e (τ j * Y ω)
  have hsm : ∀ N, Measurable (s N) := fun N => Finset.measurable_sum _ fun j _ => hem _
  have hsN : ∀ N ω, ‖s N ω‖ ≤ N := by
    intro N ω
    refine (norm_sum_le _ _).trans ?_
    simp [e_norm]
  -- pair correlations
  let g : ℕ → ℕ → ℝ := fun i j => ‖∫ ω, e ((τ j - τ i) * Y ω) ∂μ‖
  have hg1 : ∀ i j, g i j ≤ 1 := by
    intro i j
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => e ((τ j - τ i) * Y ω)) (C := 1) (ae_of_all _ fun ω => (e_norm _).le)
    simpa using this
  have hgs : ∀ i j, g i j = g j i := by
    intro i j
    have : (fun ω => e ((τ i - τ j) * Y ω)) = fun ω => conj (e ((τ j - τ i) * Y ω)) := by
      funext ω; rw [← e_neg]; congr 1; ring
    simp only [g]
    rw [this, integral_conj, RCLike.norm_conj]
  have hL2 : ∀ N, ∫ ω, ‖s N ω‖^2 ∂μ ≤ ∑ i ∈ range N, ∑ j ∈ range N, g i j := by
    intro N
    have hpt : ∀ ω, ‖s N ω‖^2 = ∑ i ∈ range N, ∑ j ∈ range N, (e ((τ j - τ i) * Y ω)).re := by
      intro ω
      have h1 : ‖s N ω‖^2 = (conj (s N ω) * s N ω).re := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [h1]
      simp only [s, map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← e_neg, ← e_add]; congr 2; ring
    have hint : ∀ i j, Integrable (fun ω => (e ((τ j - τ i) * Y ω))) μ := fun i j =>
      (integrable_const (1:ℝ)).mono' (hem _).aestronglyMeasurable (ae_of_all _ fun ω => (e_norm _).le)
    have hintr : ∀ i j, Integrable (fun ω => (e ((τ j - τ i) * Y ω)).re) μ := fun i j => (hint i j).re
    simp_rw [hpt]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hintr i j]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hintr i j]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : ∫ ω, (e ((τ j - τ i) * Y ω)).re ∂μ = (∫ ω, e ((τ j - τ i) * Y ω) ∂μ).re := integral_re (hint i j)
    rw [h2]
    exact Complex.re_le_norm _
  -- the numerical bound
  have hev : ∀ᶠ N : ℕ in atTop, ∫ ω, ‖s N ω‖^2 ∂μ ≤ 35 * ((N:ℝ)^2 / (Real.log N)^2) := by
    have hlogN : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 := hlogN.eventually (ev_pow_exp 2 1 (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [h1, eventually_ge_atTop (J1^2 + 2)] with N hN1 hN2
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    have hsq : (Real.log N)^2 ≤ Real.sqrt N := by
      rw [one_mul] at hN1
      refine hN1.trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), mul_comm]
    have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
    have hsq0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
    set T := (N:ℝ) / (Real.log N)^2 with hT
    have hT1 : Real.sqrt N ≤ T := by
      rw [hT, le_div_iff₀ (by positivity)]
      nlinarith only [hsq, hsqN, hsq0]
    have hone : 1 ≤ T := by
      have : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; linarith
      linarith
    have hrow : ∀ j ∈ range N, ∑ i ∈ range j, g i j ≤ 17 * T := by
      intro j hj
      have hjN := Finset.mem_range.1 hj
      rcases Nat.lt_or_ge (j^2) N with hjs | hjs
      · have h2 : ∑ i ∈ range j, g i j ≤ j := by
          calc _ ≤ ∑ _i ∈ range j, (1:ℝ) := Finset.sum_le_sum fun i _ => hg1 i j
            _ = j := by simp
        have h3 : (j:ℝ) ≤ Real.sqrt N := by
          refine Real.le_sqrt_of_sq_le ?_
          exact_mod_cast hjs.le
        linarith
      · have hjJ : J1 ≤ j := by
          by_contra hcon
          have : j^2 ≤ J1^2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | h
          · simp at hjs; omega
          · exact h
        have hjr : (0:ℝ) < j := by exact_mod_cast hj1
        have hlj : Real.log N / 2 ≤ Real.log j := by
          have h3 : (N:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast hjs
          have h4 := Real.log_le_log (by linarith) h3
          rw [Real.log_pow] at h4
          push_cast at h4
          linarith
        have h5 : 4 / (Real.log j)^2 ≤ 16 / (Real.log N)^2 := by
          have h6 : (Real.log N / 2)^2 ≤ (Real.log j)^2 := pow_le_pow_left₀ (by positivity) hlj 2
          calc 4 / (Real.log j)^2 ≤ 4 / (Real.log N / 2)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h6
            _ = 16 / (Real.log N)^2 := by field_simp; norm_num
        calc ∑ i ∈ range j, g i j ≤ ∑ _i ∈ range j, 16 / (Real.log N)^2 :=
              Finset.sum_le_sum fun i hi => (hdec j hjJ i (Finset.mem_range.1 hi)).trans h5
          _ = j * (16 / (Real.log N)^2) := by simp
          _ ≤ N * (16 / (Real.log N)^2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hjN.le
          _ = 16 * T := by rw [hT]; ring
          _ ≤ 17 * T := by linarith
    have htri : ∑ i ∈ range N, ∑ j ∈ range N, g i j ≤ N + 2 * ∑ j ∈ range N, ∑ i ∈ range j, g i j := by
      have key : ∀ N, ∑ i ∈ range N, ∑ j ∈ range N, g i j ≤ N + 2 * ∑ j ∈ range N, ∑ i ∈ range j, g i j := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ (fun j => ∑ i ∈ range j, g i j), Finset.sum_range_succ (fun i => ∑ j ∈ range (N+1), g i j)]
          simp_rw [Finset.sum_range_succ _ N]
          rw [Finset.sum_add_distrib]
          have h7 : ∑ j ∈ range N, g N j = ∑ i ∈ range N, g i N := Finset.sum_congr rfl fun i _ => hgs N i
          rw [h7]
          push_cast
          linarith [hg1 N N]
      exact key N
    calc ∫ ω, ‖s N ω‖^2 ∂μ ≤ N + 2 * ∑ j ∈ range N, ∑ i ∈ range j, g i j := (hL2 N).trans htri
      _ ≤ N + 2 * ∑ _j ∈ range N, 17 * T := by linarith [Finset.sum_le_sum hrow]
      _ = N + 34 * (N * T) := by simp; ring
      _ ≤ 35 * (N * T) := by nlinarith only [hone, hNr]
      _ = _ := by rw [hT]; ring
  -- summability of the second moments
  let u : ℕ → Ω → ℝ := fun N ω => ‖s N ω / N‖^2 / N
  have hu0 : ∀ N ω, 0 ≤ u N ω := fun N ω => by positivity
  have hum : ∀ N, Measurable (u N) := fun N => (((hsm N).div_const _).norm.pow_const 2).div_const _
  have huint : ∀ N, Integrable (u N) μ := by
    intro N
    refine (integrable_const (1:ℝ)).mono' (hum N).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hu0 N ω)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [u]
    · have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
      have h1 : ‖s N ω / N‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, div_le_one (by linarith)]; exact hsN N ω
      have h2 : ‖s N ω / N‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      rw [div_le_one (by linarith)]; linarith
  have huI : ∀ N : ℕ, ∫ ω, u N ω ∂μ = (∫ ω, ‖s N ω‖^2 ∂μ) / ((N:ℝ)^2 * N) := by
    intro N
    have : ∀ ω, u N ω = ‖s N ω‖^2 / ((N:ℝ)^2 * N) := by
      intro ω
      simp only [u]
      rw [norm_div, Complex.norm_natCast, div_pow, div_div]
    simp_rw [this]
    rw [integral_div]
  have hsumI : Summable fun N => ∫ ω, u N ω ∂μ := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun N : ℕ => 140 * (1 / ((N:ℝ) * (Real.log ((N:ℝ)+1))^2))) (summable_log.mul_left 140) ?_
    filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hu0 N ω), huI]
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    have hl2 : Real.log ((N:ℝ)+1) ≤ 2 * Real.log N := by
      have : Real.log ((N:ℝ)+1) ≤ Real.log ((N:ℝ)^2) := Real.log_le_log (by linarith) (by nlinarith only [hNr])
      rw [Real.log_pow] at this
      push_cast at this; exact this
    have hl3 : 0 < Real.log ((N:ℝ)+1) := Real.log_pos (by linarith)
    have h3 : (Real.log ((N:ℝ)+1))^2 ≤ 4 * (Real.log N)^2 := by
      calc _ ≤ (2 * Real.log N)^2 := pow_le_pow_left₀ hl3.le hl2 2
        _ = _ := by ring
    calc (∫ ω, ‖s N ω‖^2 ∂μ) / ((N:ℝ)^2 * N) ≤ (35 * ((N:ℝ)^2 / (Real.log N)^2)) / ((N:ℝ)^2 * N) :=
          div_le_div_of_nonneg_right hN (by positivity)
      _ = 140 * (1 / (N * (4 * (Real.log N)^2))) := by field_simp; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have hae : ∀ᵐ ω ∂μ, Summable fun N => u N ω := by
    have hlin : ∫⁻ ω, ∑' N, ENNReal.ofReal (u N ω) ∂μ ≠ ⊤ := by
      rw [lintegral_tsum fun N => (hum N).ennreal_ofReal.aemeasurable]
      have : ∀ N, ∫⁻ ω, ENNReal.ofReal (u N ω) ∂μ = ENNReal.ofReal (∫ ω, u N ω ∂μ) := fun N =>
        (ofReal_integral_eq_lintegral_ofReal (huint N) (ae_of_all _ fun ω => hu0 N ω)).symm
      simp_rw [this]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => integral_nonneg fun ω => hu0 N ω) hsumI]
      exact ENNReal.ofReal_ne_top
    have := ae_lt_top (Measurable.ennreal_tsum fun N => (hum N).ennreal_ofReal) hlin
    filter_upwards [this] with ω hω
    have h3 := ENNReal.summable_toReal hω.ne
    refine h3.congr fun N => ?_
    exact ENNReal.toReal_ofReal (hu0 N ω)
  filter_upwards [hae] with ω hω
  refine del (fun N => s N ω) (by simp [s]) (fun N => ?_) hω
  simp only [s]
  rw [Finset.sum_range_succ, add_sub_cancel_left, e_norm]

open Polynomial in
theorem main_thm (d : ℕ) (hd : 2 ≤ d) (P : Polynomial ℝ) (hP : P.natDegree = d) (ξ : ℕ → Ω → Bool) (p : ℕ → ℝ)
    (hξ : ∀ j, Measurable (ξ j)) (hind : iIndepFun ξ μ) (hp : ∀ j, p j = (μ {ω | ξ j ω = true}).toReal)
    (hcond : ∀ᶠ j : ℕ in atTop, (Real.log ((j : ℝ) + 1)) ^ (5:ℝ) *
            ((j : ℝ) + 1) ^ (-(((d : ℝ) - 1) / (d : ℝ))) ≤ p j * (1 - p j)) :
    ∀ᵐ ω ∂μ, ∀ (b : ℕ) (h : ℤ), 2 ≤ b → h ≠ 0 →
      Tendsto (fun N : ℕ => (∑ j ∈ range N, e (((h:ℝ) * (b:ℝ)^j) * P.eval (bv ξ ω))) / N) atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hcond' : ∀ᶠ j : ℕ in atTop, (Real.log ((j:ℝ)+1))^5 * Real.exp (-((k:ℝ)/(k+1)) * Real.log ((j:ℝ)+1)) ≤ p j * (1 - p j) := by
    filter_upwards [hcond] with j hj
    refine le_trans (le_of_eq ?_) hj
    have e1 : (Real.log ((j:ℝ)+1))^(5:ℝ) = (Real.log ((j:ℝ)+1))^5 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [e1, Real.rpow_def_of_pos (by positivity)]
    congr 2
    push_cast
    rw [add_sub_cancel_right, mul_comm]
  rw [ae_all_iff]; intro b
  rw [ae_all_iff]; intro h
  by_cases hb : 2 ≤ b
  · by_cases hh : h ≠ 0
    · obtain ⟨J1, hJ1⟩ := phi_decay hξ hind hp hk hcond' P hP b hb h hh
      have hY : Measurable fun ω => P.eval (bv ξ ω) := P.continuous.measurable.comp (bv_meas hξ)
      have := ae_mean (μ := μ) (fun ω => P.eval (bv ξ ω)) hY (fun j => (h:ℝ) * (b:ℝ)^j) J1 (fun j hj i hij => by
        have h3 := hJ1 j hj i hij
        have e1 : (fun ω => e (((h:ℝ) * (b:ℝ)^j - (h:ℝ) * (b:ℝ)^i) * P.eval (bv ξ ω))) =
            fun ω => e (((h:ℝ) * ((b:ℝ)^j - (b:ℝ)^i)) * P.eval (bv ξ ω)) := by
          funext ω; congr 1; ring
        rw [e1]; exact h3)
      filter_upwards [this] with ω hω _ _
      exact hω
    · exact ae_of_all _ fun ω _ h' => absurd h' hh
  · exact ae_of_all _ fun ω h' => absurd h' hb
end final
end OMA.NM

end M7

open OMA.NM in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08325.main := by
  intro d hd
  refine ⟨5, ?_⟩
  intro P hP Ω _ μ _ ξ p hξ hind hp hcond
  filter_upwards [OMA.NM.main_thm d hd P hP ξ p hξ hind hp hcond] with ω hω b h hb hh
  refine (hω b h hb hh).congr fun N => ?_
  unfold OMA.S_arxiv_2606_08325.weylMean
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold OMA.NM.e
  congr 1
  have hbv : OMA.NM.bv ξ ω = OMA.S_arxiv_2606_08325.binaryValue ξ ω := rfl
  rw [hbv]
  push_cast
  ring
