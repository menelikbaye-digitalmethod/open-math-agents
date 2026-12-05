import OMAStatements.S_mo_299622
import Mathlib

namespace OMA.P_mo_299622

open TopologicalSpace
open scoped InnerProductSpace ENNReal

/-- the Hilbert space of square summable sequences -/
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

lemma tp : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma mk_apply (f : ℕ → ℂ) (h : f ∈ lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    ((⟨f, h⟩ : H) : ℕ → ℂ) n = f n := rfl

/-- the unit vectors -/
noncomputable abbrev e (i : ℕ) (a : ℂ) : H := lp.single 2 i a

/-- right shift of a sequence -/
def sh (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | (n + 1) => x n

lemma sh_mem (x : H) : Memℓp (sh x) 2 := by
  rw [memℓp_gen_iff tp]
  have h := (memℓp_gen_iff tp).1 (lp.memℓp x)
  exact (summable_nat_add_iff 1).1 h

/-- right shift as a linear map -/
def Rl : H →ₗ[ℂ] H where
  toFun x := ⟨sh x, sh_mem x⟩
  map_add' x y := by
    apply lp.ext; funext n
    cases n with
    | zero => exact (add_zero (0 : ℂ)).symm
    | succ k => rfl
  map_smul' c x := by
    apply lp.ext; funext n; cases n <;> simp [sh] <;> rfl

lemma Rl_zero (x : H) : (Rl x) 0 = 0 := rfl
lemma Rl_succ (x : H) (n : ℕ) : (Rl x) (n + 1) = x n := rfl

lemma Rl_norm (x : H) : ‖Rl x‖ ≤ 1 * ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum tp (Rl x)
  have h2 := lp.norm_rpow_eq_tsum tp x
  have hs : Summable (fun n => ‖(Rl x) n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff tp).1 (lp.memℓp _)
  rw [hs.tsum_eq_zero_add] at h1
  have h3 : ‖Rl x‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [h1, h2, Rl_zero]
    simp [Rl_succ]
  rw [one_mul]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) tp).1 h3.le

/-- right shift as a bounded operator -/
noncomputable def R : H →L[ℂ] H := Rl.mkContinuous 1 Rl_norm

lemma R_zero (x : H) : (R x) 0 = 0 := rfl
lemma R_succ (x : H) (n : ℕ) : (R x) (n + 1) = x n := rfl

lemma R_norm : ‖R‖ ≤ 1 := Rl.mkContinuous_norm_le zero_le_one Rl_norm

/-- the domain of the diagonal operator with entries 4 ^ n -/
def D : Submodule ℂ H where
  carrier := {x | Memℓp (fun n => (4 : ℂ) ^ n * x n) 2}
  add_mem' := by
    intro a b ha hb
    have e1 : (fun n => (4 : ℂ) ^ n * (a + b) n)
        = (fun n => (4 : ℂ) ^ n * a n) + (fun n => (4 : ℂ) ^ n * b n) := by
      funext n; simp [mul_add]
    show Memℓp _ 2
    rw [e1]; exact Memℓp.add ha hb
  zero_mem' := by
    have e1 : (fun n => (4 : ℂ) ^ n * (0 : H) n) = 0 := by
      funext n; simp
    show Memℓp _ 2
    rw [e1]; exact zero_memℓp
  smul_mem' := by
    intro c x hx
    have e1 : (fun n => (4 : ℂ) ^ n * (c • x) n) = c • (fun n => (4 : ℂ) ^ n * x n) := by
      funext n; simp; ring
    show Memℓp _ 2
    rw [e1]; exact Memℓp.const_smul hx c

/-- the diagonal operator with entries 4 ^ n -/
def A : D →ₗ[ℂ] H where
  toFun x := ⟨fun n => (4 : ℂ) ^ n * (x : H) n, x.2⟩
  map_add' x y := by
    apply lp.ext; funext n; simp [mul_add]; rfl
  map_smul' c x := by
    apply lp.ext; funext n; simp; ring

lemma A_apply (x : D) (n : ℕ) : (A x) n = (4 : ℂ) ^ n * (x : H) n := rfl

lemma single_fun (i : ℕ) (a : ℂ) :
    (fun n => (4 : ℂ) ^ n * (e i a) n) = ⇑(e i ((4 : ℂ) ^ i * a)) := by
  funext n
  by_cases h : n = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma single_mem (i : ℕ) (a : ℂ) : e i a ∈ D := by
  show Memℓp _ 2
  rw [single_fun]; exact lp.memℓp _

lemma A_single (i : ℕ) (a : ℂ) : A ⟨e i a, single_mem i a⟩ = e i ((4 : ℂ) ^ i * a) :=
  lp.ext (single_fun i a)

lemma D_dense : Dense (D : Set H) := by
  intro f
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  refine mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  exact D.sum_mem fun i _ => single_mem i (f i)

instance sepH : SeparableSpace H := by
  rw [← isSeparable_univ_iff]
  have h1 : IsSeparable (Set.range fun i : ℕ => e i 1) := (Set.countable_range _).isSeparable
  have h2 := (h1.span (R := ℂ)).closure
  refine h2.mono fun f _ => ?_
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  refine mem_closure_of_tendsto h (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h3 : e i (f i) = f i • e i 1 := by
    rw [← lp.single_smul]; simp
  show e i (f i) ∈ _
  rw [h3]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma A_unbdd : ¬ ∃ c : ℝ, ∀ x : D, ‖A x‖ ≤ c * ‖(x : H)‖ := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 4)
  have h := hc ⟨e n 1, single_mem n 1⟩
  rw [A_single] at h
  have h0 : (0 : ℝ≥0∞) < 2 := by norm_num
  simp only [lp.norm_single h0] at h
  simp at h
  linarith

lemma A_sa (y z : H) :
    (∀ x : D, ⟪A x, y⟫_ℂ = ⟪(x : H), z⟫_ℂ) ↔ ∃ v : D, (v : H) = y ∧ A v = z := by
  constructor
  · intro h
    have hn : ∀ n, (4 : ℂ) ^ n * y n = z n := by
      intro n
      have h1 := h ⟨e n 1, single_mem n 1⟩
      rw [A_single] at h1
      simp only [lp.inner_single_left] at h1
      simp [Complex.conj_ofNat] at h1
      rw [← h1]; ring
    have hf : (fun n => (4 : ℂ) ^ n * y n) = ⇑z := funext hn
    have hy : y ∈ D := by
      show Memℓp _ 2
      rw [hf]; exact lp.memℓp _
    exact ⟨⟨y, hy⟩, rfl, lp.ext hf⟩
  · rintro ⟨v, rfl, rfl⟩ x
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    simp only [A_apply]
    simp [Complex.conj_ofNat]
    ring

/-- the bounded bijective operator -/
noncomputable def T : H →L[ℂ] H := 1 - (1 / 2 : ℂ) • R
/-- its conjugate by the diagonal operator -/
noncomputable def T' : H →L[ℂ] H := 1 - (2 : ℂ) • R

lemma T_bij : Function.Bijective T := by
  have hn : ‖(1 / 2 : ℂ) • R‖ < 1 := by
    rw [norm_smul]
    have h1 := R_norm
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h2]; linarith [norm_nonneg R]
  let u := Units.oneSub ((1 / 2 : ℂ) • R) hn
  have hu : (u : H →L[ℂ] H) = T := rfl
  rw [← hu]
  refine Function.bijective_iff_has_inverse.2 ⟨(↑u⁻¹ : H →L[ℂ] H), fun x => ?_, fun x => ?_⟩
  · have h3 : ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) = 1 := u.inv_mul
    exact congrArg (fun f : H →L[ℂ] H => f x) h3
  · have h3 : ((u : H →L[ℂ] H) * (↑u⁻¹ : H →L[ℂ] H)) = 1 := u.mul_inv
    exact congrArg (fun f : H →L[ℂ] H => f x) h3

lemma key (x : D) : (fun n => (4 : ℂ) ^ n * (T (x : H)) n) = ⇑(T' (A x)) := by
  funext n
  cases n with
  | zero =>
    change (4 : ℂ) ^ 0 * ((x : H) 0 - (1 / 2 : ℂ) * (R (x : H)) 0)
      = (A x) 0 - (2 : ℂ) * (R (A x)) 0
    rw [R_zero, R_zero, A_apply]; ring
  | succ k =>
    change (4 : ℂ) ^ (k + 1) * ((x : H) (k + 1) - (1 / 2 : ℂ) * (R (x : H)) (k + 1))
      = (A x) (k + 1) - (2 : ℂ) * (R (A x)) (k + 1)
    rw [R_succ, R_succ, A_apply, A_apply]; ring

lemma T_mem (x : D) : T (x : H) ∈ D := by
  show Memℓp _ 2
  rw [key]; exact lp.memℓp _

/-- the restriction of T to the domain -/
noncomputable def S : D →ₗ[ℂ] D :=
  LinearMap.codRestrict D (T.toLinearMap.comp D.subtype) T_mem

lemma A_S (x : D) : A (S x) = T' (A x) := lp.ext (key x)

lemma w_mem : Memℓp (fun n : ℕ => (1 / 2 : ℂ) ^ n) 2 := by
  apply memℓp_gen
  have e1 : (fun n : ℕ => ‖(1 / 2 : ℂ) ^ n‖ ^ (2 : ℝ≥0∞).toReal) = fun n => (1 / 4 : ℝ) ^ n := by
    funext n
    have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_natCast, norm_pow, ← pow_mul, mul_comm, pow_mul]
    congr 1
    simp
    norm_num
  rw [e1]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- the vector orthogonal to the range of T' -/
noncomputable def w : H := ⟨_, w_mem⟩

lemma w_apply (n : ℕ) : w n = (1 / 2 : ℂ) ^ n := rfl

lemma w_R (u : H) : ⟪w, R u⟫_ℂ = (1 / 2) * ⟪w, u⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    (lp.summable_inner (𝕜 := ℂ) w (R u)).tsum_eq_zero_add, ← tsum_mul_left]
  have h0 : ⟪w 0, (R u) 0⟫_ℂ = 0 := by
    rw [R_zero]; exact inner_zero_right _
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  rw [R_succ, w_apply, w_apply]
  simp [pow_succ, Complex.conj_ofNat]
  ring

end OMA.P_mo_299622

open OMA.P_mo_299622 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_299622.main := by
  intro h
  have bound : ∃ c : ℝ, ∀ x : D, ‖(S x : H)‖ + ‖A (S x)‖ ≤ c * (‖(x : H)‖ + ‖A x‖) := by
    refine ⟨‖T‖ + ‖T'‖, fun x => ?_⟩
    rw [A_S]
    have h1 : ‖(S x : H)‖ ≤ ‖T‖ * ‖(x : H)‖ := T.le_opNorm _
    have h2 := T'.le_opNorm (A x)
    nlinarith [norm_nonneg T, norm_nonneg T', norm_nonneg (x : H), norm_nonneg (A x),
      mul_nonneg (norm_nonneg T) (norm_nonneg (A x)),
      mul_nonneg (norm_nonneg T') (norm_nonneg (x : H))]
  have hε : 0 < 1 / (‖w‖ + 1) := by positivity
  obtain ⟨y, hy⟩ := h H D A D_dense A_sa A_unbdd T S T_bij (fun _ => rfl) bound
    ⟨e 0 1, single_mem 0 1⟩ _ hε
  rw [A_S, A_single] at hy
  have hi : ⟪w, T' (A y) - e 0 ((4 : ℂ) ^ 0 * 1)⟫_ℂ = -1 := by
    rw [inner_sub_right, lp.inner_single_right]
    simp [T', inner_sub_right, inner_smul_right, w_R, w_apply]
  have hc := norm_inner_le_norm (𝕜 := ℂ) w (T' (A y) - e 0 ((4 : ℂ) ^ 0 * 1))
  rw [hi] at hc
  simp only [norm_neg, norm_one] at hc
  have h3 : ‖T' (A y) - e 0 ((4 : ℂ) ^ 0 * 1)‖ < 1 / (‖w‖ + 1) :=
    lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hy
  rw [lt_div_iff₀ (by positivity)] at h3
  nlinarith [norm_nonneg w, norm_nonneg (T' (A y) - e 0 ((4 : ℂ) ^ 0 * 1))]
