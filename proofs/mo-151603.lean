import OMAStatements.S_mo_151603
section
open OMA.S_mo_151603
open scoped ComplexConjugate
namespace Selberg
noncomputable section
lemma pairs_succ {n} (f : Fin (n+1) → Fin (n+1) → ℂ) :
    pairs f = (∏ j : Fin n, f 0 j.succ) * pairs (fun i j : Fin n => f i.succ j.succ) := by
  simp [pairs, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

lemma unit_diff {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) :
    (z-w)^2 = (-1)*z*w*(‖z-w‖:ℂ)^2 := by
  have az : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]; norm_num
  have aw : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hw]; norm_num
  have h : (‖z-w‖:ℂ)^2 = (z-w)*conj (z-w) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h,map_sub]
  linear_combination (z*w-z^2)*aw + (z*w-w^2)*az

lemma phase1 (n : ℕ) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖=1) :
    pairs (fun i j => (z i-z j)^2) =
    (-1:ℂ)^(n.choose 2) * (∏ i, z i)^(n-1) * pairs (fun i j => (‖z i-z j‖:ℂ)^2) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs_succ,pairs_succ (fun i j => (‖z i-z j‖:ℂ)^2),
      ih (fun j => z j.succ) (fun j => hz _)]
    simp_rw [unit_diff (hz 0) (hz _)]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Fin.prod_univ_succ z,Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.choose_one_right,
      pow_add,mul_pow]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_one_sub_one]
      rw [pow_succ (∏ i : Fin (n+1), z i.succ) n]
      ring

lemma phase (n g : ℕ) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖=1) :
    pairs (fun i j => (z i-z j)^(2*g)) =
      (-1:ℂ)^(n.choose 2*g) * (∏ i, z i)^((n-1)*g) *
      pairs (fun i j => (‖z i-z j‖:ℂ)^(2*g)) := by
  have h := congrArg (fun x : ℂ => x^g) (phase1 n z hz)
  simpa only [pairs, mul_pow, Finset.prod_pow, pow_mul] using h
end
end Selberg

end

section
open OMA.S_mo_151603
namespace Selberg
noncomputable section
lemma single (r : ℝ) (s : ℂ) : (r:ℂ)^s =
    Complex.exp (Real.pi * Complex.I * s)^(if r < 0 then 1 else 0 : ℕ) * ((|r|:ℝ):ℂ)^s := by
  split_ifs with h
  · rw [pow_one,abs_of_neg h]
    have hr : 0 < -r := neg_pos.mpr h
    have he : (r:ℂ) = ((-r:ℝ):ℂ) * (-1) := by push_cast; ring
    conv_lhs => rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne),he,
      Complex.log_ofReal_mul hr (by norm_num),Complex.log_neg_one,add_mul,Complex.exp_add]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),←Complex.ofReal_log hr.le,mul_comm]
  · simp [abs_of_nonneg (le_of_not_gt h)]

lemma signed_eq {n : ℕ} (w : ℝ → ℂ) (s : ℂ) (x : Fin n → ℝ) :
    signedBody w s x = Complex.exp (Real.pi * Complex.I * s)^countNeg x * absoluteBody w s x := by
  unfold signedBody absoluteBody pairs countNeg
  simp_rw [single (x _ - x _) s,sub_neg,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

lemma prod_cpow {α : Type*} (t : Finset α) (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℂ) :
     ((∏ i ∈ t, a i : ℝ):ℂ)^s = ∏ i ∈ t, (a i : ℂ)^s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (ha i) (Finset.prod_nonneg (fun j _ => ha j)) s,ih]

lemma abs_det {n : ℕ} (x : Fin n → ℝ) (s : ℂ) :
    ((|(Matrix.vandermonde x).det|:ℝ):ℂ)^s =
      pairs (fun i j => ((|x i-x j|:ℝ):ℂ)^s) := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  simp_rw [Finset.abs_prod, abs_sub_comm (x _) (x _)]
  rw [prod_cpow _ _ (fun i => Finset.prod_nonneg (fun j _ => abs_nonneg _))]
  exact Finset.prod_congr rfl fun i _ => prod_cpow _ _ (fun j => abs_nonneg _) _

lemma absolute_perm {n} (w : ℝ → ℂ) (s : ℂ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    absoluteBody w s (x ∘ σ) = absoluteBody w s x := by
  unfold absoluteBody weight
  rw [←abs_det,←abs_det]
  have hd := Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Matrix.vandermonde x)
  change |(Matrix.vandermonde (x ∘ σ)).det| = _ at hd
  rw [hd]
  exact congrArg (· * _) (Equiv.prod_comp σ (fun i => w (x i)))

end
end Selberg

end

section
open OMA.S_mo_151603
namespace Selberg
noncomputable section
lemma sum_phase {n} (q : ℂ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), q^countNeg (x ∘ σ)) =
      ∑ σ : Equiv.Perm (Fin n), q^countNeg σ := by
  let τ := Tuple.sort x
  have hs : StrictMono (x ∘ τ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp τ.injective)
  let f (σ : Equiv.Perm (Fin n)) := q ^ countNeg σ
  have eq (σ : Equiv.Perm (Fin n)) : q ^ countNeg (x ∘ σ) = f (σ.trans τ.symm) := by
    congr 1
    unfold countNeg
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have ht := hs.lt_iff_lt (a:=τ.symm (σ i)) (b:=τ.symm (σ j))
    have hh : x (σ i) < x (σ j) ↔ τ.symm (σ i) < τ.symm (σ j) := by
      simpa [Function.comp_def] using ht
    by_cases hl : x (σ i) < x (σ j)
    · simp [Function.comp_def, hl, hh.mp hl]
    · simp [Function.comp_def, hl, mt hh.mpr hl]
  simp_rw [eq]
  exact Equiv.sum_comp (Equiv.mulLeft τ.symm) f

lemma symm_sum {n} (w : ℝ → ℂ) (s : ℂ) (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), signedBody w s (x ∘ σ)) =
      (∑ σ : Equiv.Perm (Fin n), Complex.exp (Real.pi * Complex.I * s)^countNeg σ) *
        absoluteBody w s x := by
  simp_rw [signed_eq,absolute_perm,← Finset.sum_mul]
  by_cases hx : Function.Injective x
  · rw [sum_phase _ _ hx]
  by_cases hs : s = 0
  · simp [hs]
  have hdet : (Matrix.vandermonde x).det = 0 := by
    exact not_ne_iff.mp (fun h => hx (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [absoluteBody,← abs_det, hdet,Complex.zero_cpow hs]
end
end Selberg

end

section
open OMA.S_mo_151603 MeasureTheory Set
namespace Selberg
noncomputable section
lemma integral_branch (n : ℕ) (w : ℝ → ℂ) (s : ℂ) (h : Integrable (signedBody (n:=n) w s) (cube n)) :
      (∫ x, signedBody w s x ∂cube n) =
        ((∑ σ : Equiv.Perm (Fin n), Complex.exp (Real.pi * Complex.I * s) ^ countNeg σ) /
          n.factorial) * ∫ x, absoluteBody w s x ∂cube n := by
  classical
  let F := signedBody (n:=n) w s
  let P := Equiv.Perm (Fin n)
  let q := Complex.exp (Real.pi * Complex.I * s)
  let e (σ : P) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have hp (σ : P) : MeasurePreserving (e σ) (cube n) (cube n) :=
    measurePreserving_piCongrLeft (fun _ => volume.restrict (Icc (0:ℝ) 1)) σ.symm
  have he (σ : P) (x : Fin n → ℝ) : e σ x = x ∘ σ := by
    funext i
    calc
      e σ x i = e σ x (σ.symm (σ i)) := congrArg (e σ x) (σ.symm_apply_apply i).symm
      _ = x (σ i) := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β:=fun _ => ℝ) x (σ i)
  have hi (σ : P) : Integrable (fun x => F (x ∘ σ)) (cube n) := by
    simpa only [Function.comp_def,he] using ((hp σ).integrable_comp_emb (e σ).measurableEmbedding).mpr h
  have eq (σ : P) : (∫ x, F (x ∘ σ) ∂cube n) = ∫ x, F x ∂cube n := by
    simpa only [he] using (hp σ).integral_comp' F
  have result : (n.factorial:ℂ) * (∫ x, F x ∂cube n) =
      (∑ σ : P, q^countNeg σ) * ∫ x, absoluteBody w s x ∂cube n := calc
    _ = ∑ σ : P, (∫ x, F (x ∘ σ) ∂cube n) := by
      simp [eq, P,Fintype.card_perm, nsmul_eq_mul]
    _ = ∫ x, ∑ σ : P, F (x ∘ σ) ∂cube n :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = ∫ x, (∑ σ : P, q^countNeg σ) * absoluteBody w s x ∂cube n := by
      apply integral_congr_ae; exact Filter.Eventually.of_forall (symm_sum w s)
    _ = _ := integral_const_mul _ _
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  change (∫ x, F x ∂cube n) = _
  field_simp [hn]
  linear_combination result
end
end Selberg

end

theorem OMA.solution : type_of% @OMA.S_mo_151603.main :=
  ⟨Selberg.phase, Selberg.integral_branch⟩
