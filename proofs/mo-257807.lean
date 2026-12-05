import OMAStatements.S_mo_257807
import Mathlib

namespace OMA.MO257807

open OMA.S_mo_257807

/-- Every nontrivial real normed vector space contains a unit vector. -/
private lemma exists_unit_vector (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨(‖w‖⁻¹ : ℝ) • w, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']

/-- If `inducedNorm N V` satisfies the triangle inequality on a product of nontrivial real
normed spaces, then `N` is nondecreasing in each single coordinate on `[0, ∞)^d`. -/
private lemma single_coord_mono {d : ℕ} {N : (Fin d → ℝ) → ℝ} (hN : IsRealNorm N)
    {V : Fin d → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, Nontrivial (V i)] (hf : IsRealNorm (inducedNorm N V))
    (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) (k : Fin d) (t : ℝ) (ht0 : 0 ≤ t) (htz : t ≤ z k) :
    N (Function.update z k t) ≤ N z := by
  by_cases hzk : z k = 0
  · have ht_eq : t = z k := le_antisymm htz (hzk ▸ ht0)
    rw [ht_eq, Function.update_eq_self]
  · have hzk_pos : 0 < z k := lt_of_le_of_ne (hz k) (Ne.symm hzk)
    have hunit : ∀ i : Fin d, ∃ e : V i, ‖e‖ = 1 := fun i => exists_unit_vector (V i)
    choose e he using hunit
    set lam : ℝ := (z k + t) / (2 * z k)
    have hlam0 : 0 ≤ lam := by
      apply div_nonneg <;> linarith
    have h1lam0 : 0 ≤ 1 - lam := by
      have hsub : 1 - lam = (z k - t) / (2 * z k) := by
        dsimp [lam]
        field_simp [hzk_pos.ne']
        ring
      rw [hsub]
      apply div_nonneg <;> linarith
    let u : (i : Fin d) → V i := fun i => (lam * z i) • e i
    let v : (i : Fin d) → V i := fun i =>
      if h : i = k then (-(1 - lam) * z i) • e i else ((1 - lam) * z i) • e i
    have hu_norm : (fun i => ‖u i‖) = lam • z := by
      ext i
      simp only [u, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, he i, mul_one]
      exact abs_of_nonneg (mul_nonneg hlam0 (hz i))
    have hv_norm : (fun i => ‖v i‖) = (1 - lam) • z := by
      ext i
      by_cases hi : i = k
      · subst hi
        simp only [v, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
          he i, mul_one]
        rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg h1lam0 (hz i))]
      · simp only [v, hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
          he i, mul_one]
        exact abs_of_nonneg (mul_nonneg h1lam0 (hz i))
    have huv_norm : (fun i => ‖(u + v) i‖) = Function.update z k t := by
      ext i
      by_cases hi : i = k
      · subst hi
        have hcoeff : lam * z i + -(1 - lam) * z i = t := by
          dsimp [lam]
          field_simp [hzk_pos.ne']
          ring
        simp only [Pi.add_apply, u, v, ↓reduceDIte, Function.update_self]
        rw [← add_smul, hcoeff, norm_smul, Real.norm_eq_abs, he i, mul_one, abs_of_nonneg ht0]
      · have hcoeff : lam * z i + (1 - lam) * z i = z i := by ring
        simp only [Pi.add_apply, u, v, hi, ↓reduceDIte, Function.update_of_ne hi]
        rw [← add_smul, hcoeff, norm_smul, Real.norm_eq_abs, he i, mul_one, abs_of_nonneg (hz i)]
    have htri := hf.triangle u v
    simp only [inducedNorm] at htri
    rw [huv_norm, hu_norm, hv_norm, hN.smul, hN.smul, abs_of_nonneg hlam0,
      abs_of_nonneg h1lam0] at htri
    linarith

/-- Necessity: if `inducedNorm N V` is a norm on `∏_i V_i` for nontrivial real normed spaces
`V_i`, then `N` is coordinatewise increasing on `[0, ∞)^d`. -/
private lemma necessity {d : ℕ} {N : (Fin d → ℝ) → ℝ} (hN : IsRealNorm N)
    {V : Fin d → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, Nontrivial (V i)] (hf : IsRealNorm (inducedNorm N V)) :
    CoordinateIncreasing N := by
  intro x y hx hxy
  let w : ℕ → Fin d → ℝ := fun m i => if i.val < m then x i else y i
  have hw_nonneg : ∀ m i, 0 ≤ w m i := by
    intro m i
    dsimp [w]
    split_ifs
    · exact hx i
    · exact le_trans (hx i) (hxy i)
  have hw_step : ∀ m (hm : m < d), N (w (m + 1)) ≤ N (w m) := by
    intro m hm
    let k : Fin d := ⟨m, hm⟩
    have hupd : w (m + 1) = Function.update (w m) k (x k) := by
      ext i
      by_cases hi : i = k
      · subst hi
        simp [w, k]
      · have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        have hiff : i.val < m + 1 ↔ i.val < m := by omega
        simp [w, Function.update_of_ne hi, hiff]
    rw [hupd]
    have hwk : w m k = y k := by
      simp [w, k]
    exact single_coord_mono hN hf (w m) (hw_nonneg m) k (x k) (hx k) (hwk.symm ▸ hxy k)
  have hw_le : ∀ m ≤ d, N (w m) ≤ N (w 0) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      exact le_trans (hw_step m (Nat.lt_of_succ_le hm)) (ih (Nat.le_of_succ_le hm))
  have hw0 : w 0 = y := by
    ext i
    simp [w]
  have hwd : w d = x := by
    ext i
    simp [w, i.isLt]
  simpa [hw0, hwd] using hw_le d le_rfl

/-- Sufficiency: if `N` is a coordinatewise increasing norm on `ℝ^d`, then `inducedNorm N V`
is a norm on `∏_i V_i`. -/
private lemma sufficiency {d : ℕ} {N : (Fin d → ℝ) → ℝ} (hN : IsRealNorm N)
    {V : Fin d → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (hinc : CoordinateIncreasing N) :
    IsRealNorm (inducedNorm N V) where
  nonneg v := hN.nonneg (fun i => ‖v i‖)
  eq_zero_iff v := by
    change N (fun i => ‖v i‖) = 0 ↔ v = 0
    rw [hN.eq_zero_iff]
    constructor
    · intro h
      ext i
      have hi : ‖v i‖ = 0 := congrFun h i
      exact norm_eq_zero.mp hi
    · intro h
      subst h
      ext i
      simp
  smul c v := by
    change N (fun i => ‖(c • v) i‖) = |c| * N (fun i => ‖v i‖)
    have hfun : (fun i => ‖(c • v) i‖) = |c| • (fun i => ‖v i‖) := by
      ext i
      simp [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    rw [hfun, hN.smul, abs_abs]
  triangle u v := by
    change N (fun i => ‖(u + v) i‖) ≤ N (fun i => ‖u i‖) + N (fun i => ‖v i‖)
    have h1 : N (fun i => ‖(u + v) i‖) ≤ N ((fun i => ‖u i‖) + (fun i => ‖v i‖)) := by
      apply hinc
      · intro i
        exact norm_nonneg _
      · intro i
        exact norm_add_le (u i) (v i)
    exact le_trans h1 (hN.triangle (fun i => ‖u i‖) (fun i => ‖v i‖))

private lemma main_proof :
    ∀ (d : ℕ) (N : (Fin d → ℝ) → ℝ),
      IsRealNorm N →
      ∀ (V : Fin d → Type) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
        [∀ i, Nontrivial (V i)],
        IsRealNorm (inducedNorm N V) ↔ CoordinateIncreasing N :=
  fun _ _ hN _ _ _ _ => ⟨necessity hN, sufficiency hN⟩

end OMA.MO257807

theorem OMA.solution : type_of% @OMA.S_mo_257807.main :=
  OMA.MO257807.main_proof
