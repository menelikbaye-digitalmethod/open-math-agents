import OMAStatements.S_mo_353246
import Mathlib

namespace OMA.P_mo_353246

open OMA.S_mo_353246 MeasureTheory

/-- entry of the rotation by the angle `φ` acting on the pair (cos, sin) -/
noncomputable def rc (a b : Fin 2) (φ : ℝ) : ℝ :=
  if a = b then Real.cos φ else if a = 0 then -Real.sin φ else Real.sin φ

/-- the torus acts on coefficient tensors: `torusFun (rot φ c) θ = torusFun c (θ + φ)` -/
noncomputable def rot {n : ℕ} (φ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) → ℝ :=
  fun t => ∑ s : Fin n → Fin 2, c s * ∏ k : Fin n, rc (s k) (t k) (φ k)

/-- the index with sin in slot `k` and cos elsewhere; `c (ek k)` is the k-th partial derivative
of `torusFun c` at 0 -/
def ek {n : ℕ} (k : Fin n) : Fin n → Fin 2 := fun j => if j = k then 1 else 0

/-- parametrization of the incidence set (θ, c) with θ critical for `torusFun c`:
the coordinates `x (ek k)` are the angles, the others are a tensor with critical point 0 -/
noncomputable def Phi {n : ℕ} (x : (Fin n → Fin 2) → ℝ) : (Fin n → Fin 2) → ℝ :=
  rot (fun k => - x (ek k)) (fun s => if ∃ k, s = ek k then 0 else x s)

/-- cos or sin -/
noncomputable def tr (a : Fin 2) (x : ℝ) : ℝ := if a = 0 then Real.cos x else Real.sin x

lemma torusFun_eq {n : ℕ} (c : (Fin n → Fin 2) → ℝ) (θ : Fin n → ℝ) :
    torusFun c θ = ∑ s : Fin n → Fin 2, c s * ∏ k : Fin n, tr (s k) (θ k) := rfl

lemma tr_add (a : Fin 2) (x φ : ℝ) : tr a (x + φ) = ∑ b : Fin 2, rc a b φ * tr b x := by
  fin_cases a <;> simp [tr, rc, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rc_inv (a d : Fin 2) (φ : ℝ) :
    ∑ b : Fin 2, rc a b φ * rc b d (-φ) = if a = d then 1 else 0 := by
  fin_cases a <;> fin_cases d <;> simp [rc, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq φ]

lemma torusFun_rot {n : ℕ} (φ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) (θ : Fin n → ℝ) :
    torusFun (rot φ c) θ = torusFun c (θ + φ) := by
  simp only [torusFun_eq, rot, Pi.add_apply, tr_add]
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum,
    Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

lemma rot_neg_rot {n : ℕ} (φ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) :
    rot (fun k => -φ k) (rot φ c) = c := by
  funext u
  simp only [rot, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ s : Fin n → Fin 2,
      ∑ t : Fin n → Fin 2, c s * (∏ k, rc (s k) (t k) (φ k)) * ∏ k, rc (t k) (u k) (-φ k)
        = c s * if s = u then 1 else 0 := by
    intro s
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
    congr 1
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
      (fun k b => rc (s k) b (φ k) * rc b (u k) (-φ k))
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp only [rc_inv]
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  simp [key]

lemma diff_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} (u : Finset ι)
    (f : ι → E → ℝ) (h : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x => ∏ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

lemma rc_differentiable (a b : Fin 2) : Differentiable ℝ (rc a b) := by
  show Differentiable ℝ (fun φ => rc a b φ)
  simp only [rc]
  split_ifs <;> fun_prop

lemma Phi_differentiable {n : ℕ} : Differentiable ℝ (Phi (n := n)) := by
  rw [differentiable_pi]
  intro t
  show Differentiable ℝ (fun x : (Fin n → Fin 2) → ℝ =>
    ∑ s : Fin n → Fin 2, (if ∃ k, s = ek k then 0 else x s) *
      ∏ k : Fin n, rc (s k) (t k) (-x (ek k)))
  refine Differentiable.fun_sum (fun s _ => ?_)
  have hk : ∀ k : Fin n, Differentiable ℝ
      (fun x : (Fin n → Fin 2) → ℝ => rc (s k) (t k) (-x (ek k))) := fun k =>
    Differentiable.comp (g := rc (s k) (t k)) (f := fun x : (Fin n → Fin 2) → ℝ => -x (ek k))
      (rc_differentiable _ _) (by fun_prop)
  refine Differentiable.mul ?_ (diff_prod _ _ hk)
  split_ifs <;> fun_prop

lemma ek_inj {n : ℕ} : Function.Injective (ek (n := n)) := by
  intro k j h
  have h1 := congrFun h k
  simp only [ek, if_true] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact absurd h1 (by decide)

/-- the point of the parameter space that `Phi` sends to `c`, when θ is critical for `c` -/
noncomputable def xof {n : ℕ} (θ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) → ℝ :=
  fun s => if h : ∃ k, s = ek k then θ h.choose else rot θ c s

lemma xof_ek {n : ℕ} (θ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) (k : Fin n) :
    xof θ c (ek k) = θ k := by
  have h : ∃ j, ek k = ek j := ⟨k, rfl⟩
  unfold xof
  rw [dif_pos h]
  congr 1
  exact (ek_inj h.choose_spec).symm

lemma Phi_xof {n : ℕ} (θ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ)
    (hK : ∀ k, rot θ c (ek k) = 0) : Phi (xof θ c) = c := by
  have h1 : (fun k => - xof θ c (ek k)) = fun k => -θ k := by
    funext k; rw [xof_ek]
  have h2 : (fun s => if ∃ k, s = ek k then 0 else xof θ c s) = rot θ c := by
    funext s
    by_cases h : ∃ k, s = ek k
    · obtain ⟨k, rfl⟩ := h
      rw [if_pos ⟨k, rfl⟩, hK]
    · rw [if_neg h]; unfold xof; rw [dif_neg h]
  unfold Phi
  rw [h1, h2, rot_neg_rot]

lemma tr_differentiable (a : Fin 2) : Differentiable ℝ (tr a) := by
  show Differentiable ℝ (fun φ => tr a φ)
  simp only [tr]
  split_ifs <;> fun_prop

lemma tr_hasDerivAt (a : Fin 2) : HasDerivAt (tr a) (if a = 0 then 0 else 1) 0 := by
  show HasDerivAt (fun φ => tr a φ) _ 0
  simp only [tr]
  split_ifs
  · simpa using Real.hasDerivAt_cos 0
  · simpa using Real.hasDerivAt_sin 0

lemma torusFun_differentiable {n : ℕ} (c : (Fin n → Fin 2) → ℝ) :
    Differentiable ℝ (torusFun c) := by
  show Differentiable ℝ (fun θ : Fin n → ℝ =>
    ∑ s : Fin n → Fin 2, c s * ∏ k : Fin n, tr (s k) (θ k))
  refine Differentiable.fun_sum (fun s _ => ?_)
  have hk : ∀ k : Fin n, Differentiable ℝ (fun θ : Fin n → ℝ => tr (s k) (θ k)) := fun k =>
    Differentiable.comp (g := tr (s k)) (f := fun θ : Fin n → ℝ => θ k)
      (tr_differentiable _) (by fun_prop)
  exact (diff_prod _ _ hk).const_mul _

/-- partial derivatives at 0 are the coordinates `ek j` -/
lemma fderiv_zero {n : ℕ} (c : (Fin n → Fin 2) → ℝ) (j : Fin n) :
    fderiv ℝ (torusFun c) 0 (Pi.single j 1) = c (ek j) := by
  have hd := (torusFun_differentiable c 0).hasFDerivAt
  have hs : HasDerivAt (fun t : ℝ => (Pi.single j t : Fin n → ℝ)) (Pi.single j 1) 0 := by
    rw [hasDerivAt_pi]
    intro k
    by_cases h : k = j
    · subst h; simpa using hasDerivAt_id' (0 : ℝ)
    · simpa [Pi.single_apply, h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h0 : (Pi.single j (0 : ℝ) : Fin n → ℝ) = 0 := Pi.single_zero j
  have hline : HasDerivAt (fun t : ℝ => torusFun c (Pi.single j t))
      (fderiv ℝ (torusFun c) 0 (Pi.single j 1)) 0 := by
    have hd' : HasFDerivAt (torusFun c) (fderiv ℝ (torusFun c) 0) (Pi.single j (0 : ℝ)) := by
      rw [h0]; exact hd
    exact hd'.comp_hasDerivAt 0 hs
  have hrw : (fun t : ℝ => torusFun c (Pi.single j t)) = fun t : ℝ =>
      ∑ s : Fin n → Fin 2, c s * (tr (s j) t * ∏ k ∈ Finset.univ.erase j, tr (s k) 0) := by
    funext t
    rw [torusFun_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    rw [Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  have hterm : ∀ s : Fin n → Fin 2, HasDerivAt
      (fun t : ℝ => c s * (tr (s j) t * ∏ k ∈ Finset.univ.erase j, tr (s k) 0))
      (c s * ((if s j = 0 then 0 else 1) * ∏ k ∈ Finset.univ.erase j, tr (s k) 0)) 0 :=
    fun s => ((tr_hasDerivAt (s j)).mul_const _).const_mul _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => hterm s)
  rw [← hrw] at hsum
  rw [hline.unique hsum, Finset.sum_eq_single (ek j)]
  · have h1 : ∏ k ∈ Finset.univ.erase j, tr (ek j k) 0 = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp [ek, tr, Finset.ne_of_mem_erase hk]
    rw [h1]
    simp [ek]
  · intro s _ hs
    by_cases hsj : s j = 0
    · simp [hsj]
    · have : ∃ k, k ≠ j ∧ s k ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hs
        funext k
        by_cases hk : k = j
        · subst hk
          simp only [ek, if_true]
          omega
        · simp only [ek, if_neg hk]
          exact hcon k hk
      obtain ⟨k, hk, hsk⟩ := this
      have hz : ∏ k ∈ Finset.univ.erase j, tr (s k) 0 = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) (by simp [tr, hsk])
      rw [hz]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the coordinate `ek j` of the rotated tensor is the j-th partial derivative. -/
lemma rot_ek {n : ℕ} (φ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) (j : Fin n) :
    rot φ c (ek j) = fderiv ℝ (torusFun c) φ (Pi.single j 1) := by
  rw [← fderiv_zero (rot φ c) j]
  have h : torusFun (rot φ c) = fun ψ => torusFun c (ψ + φ) := by
    funext ψ; exact torusFun_rot φ c ψ
  rw [h, fderiv_comp_add_right, zero_add]

lemma rot_diff {n : ℕ} (c : (Fin n → Fin 2) → ℝ) (s : Fin n → Fin 2) :
    Differentiable ℝ (fun φ : Fin n → ℝ => rot φ c s) := by
  show Differentiable ℝ (fun φ : Fin n → ℝ =>
    ∑ s' : Fin n → Fin 2, c s' * ∏ k : Fin n, rc (s' k) (s k) (φ k))
  refine Differentiable.fun_sum (fun s' _ => ?_)
  have hk : ∀ k : Fin n, Differentiable ℝ (fun φ : Fin n → ℝ => rc (s' k) (s k) (φ k)) :=
    fun k => Differentiable.comp (g := rc (s' k) (s k)) (f := fun φ : Fin n → ℝ => φ k)
      (rc_differentiable _ _) (by fun_prop)
  exact (diff_prod _ _ hk).const_mul _

lemma R_diff {n : ℕ} (s u : Fin n → Fin 2) :
    Differentiable ℝ (fun φ : Fin n → ℝ => ∏ k : Fin n, rc (s k) (u k) (-φ k)) := by
  have hk : ∀ k : Fin n, Differentiable ℝ (fun φ : Fin n → ℝ => rc (s k) (u k) (-φ k)) :=
    fun k => Differentiable.comp (g := rc (s k) (u k)) (f := fun φ : Fin n → ℝ => -φ k)
      (rc_differentiable _ _) (by fun_prop)
  exact diff_prod _ _ hk

lemma torusFun_contDiff {n : ℕ} (c : (Fin n → Fin 2) → ℝ) : ContDiff ℝ 2 (torusFun c) := by
  show ContDiff ℝ 2 (fun θ : Fin n → ℝ =>
    ∑ s : Fin n → Fin 2, c s * ∏ k : Fin n, tr (s k) (θ k))
  refine ContDiff.sum (fun s _ => contDiff_const.mul (contDiff_prod (fun k _ => ?_)))
  have h : ContDiff ℝ 2 (tr (s k)) := by
    show ContDiff ℝ 2 (fun x => tr (s k) x)
    simp only [tr]
    split_ifs
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  exact h.comp (contDiff_apply ℝ ℝ k)

lemma Phi_xof_eq {n : ℕ} (φ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ) (u : Fin n → Fin 2) :
    Phi (xof φ c) u = c u - ∑ s : Fin n → Fin 2,
      (if ∃ k, s = ek k then rot φ c s else 0) * ∏ k : Fin n, rc (s k) (u k) (-φ k) := by
  have hc : c u = ∑ s : Fin n → Fin 2, rot φ c s * ∏ k : Fin n, rc (s k) (u k) (-φ k) :=
    (congrFun (rot_neg_rot φ c) u).symm
  have hP : Phi (xof φ c) u = ∑ s : Fin n → Fin 2,
      (if ∃ k, s = ek k then 0 else xof φ c s) * ∏ k : Fin n, rc (s k) (u k) (-φ k) := by
    show (∑ s : Fin n → Fin 2, (if ∃ k, s = ek k then 0 else xof φ c s) *
      ∏ k : Fin n, rc (s k) (u k) (-xof φ c (ek k))) = _
    simp only [xof_ek]
  rw [hP, hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∃ k, s = ek k
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; unfold xof; rw [dif_neg h]; ring

lemma claimA {n : ℕ} (θ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ)
    (hcrit : fderiv ℝ (torusFun c) θ = 0) (v : Fin n → ℝ)
    (hv : ∀ w : Fin n → ℝ, fderiv ℝ (fderiv ℝ (torusFun c)) θ v w = 0) (u : Fin n → Fin 2) :
    ∃ L : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun φ : Fin n → ℝ => Phi (xof φ c) u) L θ ∧ L v = 0 := by
  have hterm : ∀ s : Fin n → Fin 2, ∃ L : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun φ : Fin n → ℝ => (if ∃ k, s = ek k then rot φ c s else 0) *
        ∏ k : Fin n, rc (s k) (u k) (-φ k)) L θ ∧ L v = 0 := by
    intro s
    by_cases h : ∃ k, s = ek k
    · simp only [if_pos h]
      obtain ⟨j, rfl⟩ := h
      have ha : HasFDerivAt (fun φ : Fin n → ℝ => rot φ c (ek j))
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (torusFun c)) θ)) θ := by
        have e : (fun φ : Fin n → ℝ => rot φ c (ek j)) =
            fun φ => fderiv ℝ (torusFun c) φ (Pi.single j 1) := by
          funext φ; exact rot_ek φ c j
        rw [e]
        have hD : HasFDerivAt (fderiv ℝ (torusFun c)) (fderiv ℝ (fderiv ℝ (torusFun c)) θ) θ :=
          ((((torusFun_contDiff c).fderiv_right (m := 1) (by norm_num)).differentiable
            (by norm_num)) θ).hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp θ hD
      have hR := (R_diff (ek j) u θ).hasFDerivAt
      refine ⟨_, ha.mul hR, ?_⟩
      have h0 : rot θ c (ek j) = 0 := by rw [rot_ek, hcrit]; rfl
      simp [h0, hv]
    · simp only [if_neg h, zero_mul]
      exact ⟨0, hasFDerivAt_const 0 θ, rfl⟩
  choose L hL hLv using hterm
  refine ⟨-∑ s, L s, ?_, by simp [ContinuousLinearMap.sum_apply, hLv]⟩
  have e : (fun φ : Fin n → ℝ => Phi (xof φ c) u) = fun φ => c u - ∑ s : Fin n → Fin 2,
      (if ∃ k, s = ek k then rot φ c s else 0) * ∏ k : Fin n, rc (s k) (u k) (-φ k) := by
    funext φ; exact Phi_xof_eq φ c u
  rw [e]
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun s _ => hL s).const_sub (c u)

/-- a kernel vector of the Hessian gives a kernel vector of the derivative of `Phi` -/
lemma kernel {n : ℕ} (θ : Fin n → ℝ) (c : (Fin n → Fin 2) → ℝ)
    (hcrit : fderiv ℝ (torusFun c) θ = 0) (v : Fin n → ℝ) (hv0 : v ≠ 0)
    (hv : ∀ w : Fin n → ℝ, fderiv ℝ (fderiv ℝ (torusFun c)) θ v w = 0) :
    ∃ ξ : (Fin n → Fin 2) → ℝ, ξ ≠ 0 ∧ fderiv ℝ (Phi (n := n)) (xof θ c) ξ = 0 := by
  have hX : DifferentiableAt ℝ (fun φ : Fin n → ℝ => xof φ c) θ := by
    rw [differentiableAt_pi]
    intro s
    by_cases h : ∃ k, s = ek k
    · have e : (fun φ : Fin n → ℝ => xof φ c s) = fun φ => φ h.choose := by
        funext φ; simp only [xof, dif_pos h]
      rw [e]; fun_prop
    · have e : (fun φ : Fin n → ℝ => xof φ c s) = fun φ => rot φ c s := by
        funext φ; simp only [xof, dif_neg h]
      rw [e]; exact rot_diff c s θ
  refine ⟨fderiv ℝ (fun φ : Fin n → ℝ => xof φ c) θ v, ?_, ?_⟩
  · intro h0
    apply hv0
    funext k
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n → Fin 2 => ℝ)
      (ek k)).hasFDerivAt.comp θ hX.hasFDerivAt
    have h2 : HasFDerivAt (fun φ : Fin n → ℝ => φ k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) θ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
    have h3 : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n → Fin 2 => ℝ) (ek k)) ∘
        fun φ : Fin n → ℝ => xof φ c) = fun φ => φ k := by
      funext φ; exact xof_ek φ c k
    rw [h3] at h1
    have h4 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (h1.unique h2)
    have h5 : (fderiv ℝ (fun φ : Fin n → ℝ => xof φ c) θ v) (ek k) = v k := by simpa using h4
    rw [h0] at h5
    simpa using h5.symm
  · funext u
    obtain ⟨L, hL, hLv⟩ := claimA θ c hcrit v hv u
    have hPX := (Phi_differentiable (xof θ c)).hasFDerivAt.comp θ hX.hasFDerivAt
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n → Fin 2 => ℝ)
      u).hasFDerivAt.comp θ hPX
    have h3 : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n → Fin 2 => ℝ) u) ∘
        (Phi ∘ fun φ : Fin n → ℝ => xof φ c)) = fun φ => Phi (xof φ c) u := rfl
    rw [h3] at h1
    have h4 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (h1.unique hL)
    simpa [hLv] using h4

lemma det_zero {n : ℕ} (L : ((Fin n → Fin 2) → ℝ) →L[ℝ] ((Fin n → Fin 2) → ℝ))
    (ξ : (Fin n → Fin 2) → ℝ) (hξ : ξ ≠ 0) (hL : L ξ = 0) : L.det = 0 := by
  show LinearMap.det (L : ((Fin n → Fin 2) → ℝ) →ₗ[ℝ] ((Fin n → Fin 2) → ℝ)) = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  have : ξ ∈ LinearMap.ker (L : ((Fin n → Fin 2) → ℝ) →ₗ[ℝ] ((Fin n → Fin 2) → ℝ)) := hL
  rw [hbot] at this
  exact hξ this

/-- every tensor whose torus function is not Morse is a critical value of `Phi` -/
lemma bad_subset {n : ℕ} :
    {c : (Fin n → Fin 2) → ℝ | ¬ IsMorse (torusFun c)} ⊆
      Phi '' {x | (fderiv ℝ (Phi (n := n)) x).det = 0} := by
  intro c hc
  simp only [Set.mem_setOf_eq, IsMorse] at hc
  push_neg at hc
  obtain ⟨θ, hcrit, v, hv, hv0⟩ := hc
  obtain ⟨ξ, hξ, hL⟩ := kernel θ c hcrit v hv0 hv
  refine ⟨xof θ c, det_zero _ ξ hξ hL, Phi_xof θ c (fun k => ?_)⟩
  rw [rot_ek, hcrit]
  rfl

end OMA.P_mo_353246

open OMA.P_mo_353246 OMA.S_mo_353246 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_353246.main := by
  intro n
  rw [ae_iff]
  refine measure_mono_null bad_subset ?_
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x _ => (Phi_differentiable x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx)
