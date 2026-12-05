import OMAStatements.S_mo_70427

namespace MO70427Proof

open MvPolynomial

private noncomputable def translateQ {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  letI := Classical.decEq (Fin n)
  MvPolynomial.aeval
    (fun j => if j = i then Polynomial.C (MvPolynomial.X j) + Polynomial.X
      else Polynomial.C (MvPolynomial.X j)) f

private lemma eval_translateQ {n : ℕ} (i : Fin n) (t : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    Polynomial.eval (MvPolynomial.C t) (translateQ i f) =
      OMA.S_mo_70427.translate (fun j => if j = i then t else 0) f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [translateQ, OMA.S_mo_70427.translate]
  | add f g hf hg =>
    simp only [translateQ, OMA.S_mo_70427.translate] at hf hg ⊢
    rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f j hf =>
    simp only [translateQ, OMA.S_mo_70427.translate] at hf ⊢
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X, aeval_X]
    congr 1
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private lemma coeff_zero_and_one_translateQ {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    (translateQ i f).coeff 0 = f ∧ (translateQ i f).coeff 1 = MvPolynomial.pderiv i f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨?_, ?_⟩
    · simp [translateQ]
    · simp [translateQ]
  | add f g hf hg =>
    refine ⟨?_, ?_⟩
    · simp only [translateQ] at hf hg ⊢
      rw [map_add, Polynomial.coeff_add, hf.1, hg.1]
    · simp only [translateQ] at hf hg ⊢
      rw [map_add, Polynomial.coeff_add, hf.2, hg.2, map_add]
  | mul_X f j hf =>
    simp only [translateQ] at hf ⊢
    rw [map_mul, aeval_X, pderiv_mul]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X, pderiv_X_self, mul_one]
      refine ⟨?_, ?_⟩
      · simp [hf.1]
      · simp [hf.1, hf.2]
    · simp only [hj, ite_false, Polynomial.coeff_mul_C, pderiv_X_of_ne hj, mul_zero, add_zero]
      exact ⟨by rw [hf.1], by rw [hf.2]⟩

private lemma pderiv_mem_of_translate_mem {n : ℕ} (W : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hW : ∀ a : Fin n → ℝ, ∀ f ∈ W, OMA.S_mo_70427.translate a f ∈ W)
    (i : Fin n) {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ W) :
    MvPolynomial.pderiv i f ∈ W := by
  let Q := translateQ i f
  let D := Q.natDegree + 1
  by_cases hD : D ≤ 1
  · have hdeg0 : Q.natDegree = 0 := by omega
    have hc1 : Q.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← (coeff_zero_and_one_translateQ i f).2, show (translateQ i f).coeff 1 = Q.coeff 1 from rfl,
      hc1]
    exact W.zero_mem
  · have h1D : 1 < D := by omega
    let v : Fin D → ℝ := fun k => (k : ℝ)
    have hv : Set.InjOn v (Finset.univ : Finset (Fin D)) := fun a _ b _ h =>
      Fin.ext ((Nat.cast_injective (R := ℝ)) (by simpa [v] using h))
    have hcoeff_sum : ∀ m : Fin D,
        ∑ k : Fin D, (v k ^ (m : ℕ)) * (Lagrange.basis Finset.univ v k).coeff 1 =
          if (m : ℕ) = 1 then (1 : ℝ) else 0 := by
      intro m
      have hm_deg : (Polynomial.X ^ (m : ℕ) : Polynomial ℝ).degree <
          ((Finset.univ : Finset (Fin D)).card : WithBot ℕ) := by
        rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr m.isLt
      have hinterp := Lagrange.eq_interpolate hv hm_deg
      have hc1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hinterp
      rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hc1
      simp only [Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X] at hc1
      rw [← hc1]
      split_ifs <;> first | rfl | omega
    have heval_mem : ∀ k : Fin D, Polynomial.eval (MvPolynomial.C (v k)) Q ∈ W := by
      intro k
      rw [show Q = translateQ i f from rfl, eval_translateQ]
      exact hW _ f hf
    have heval_eq : ∀ k : Fin D,
        Polynomial.eval (MvPolynomial.C (v k)) Q = ∑ m : Fin D, (v k ^ (m : ℕ)) • Q.coeff m := by
      intro k
      conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
      rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow, mul_comm, MvPolynomial.C_mul']
    let c : Fin D → ℝ := fun k => (Lagrange.basis Finset.univ v k).coeff 1
    have hlin_mem : (∑ k : Fin D, c k • Polynomial.eval (MvPolynomial.C (v k)) Q) ∈ W :=
      W.sum_mem fun k _ => W.smul_mem (c k) (heval_mem k)
    have hlin_eq : ∑ k : Fin D, c k • Polynomial.eval (MvPolynomial.C (v k)) Q = Q.coeff 1 := by
      calc ∑ k : Fin D, c k • Polynomial.eval (MvPolynomial.C (v k)) Q
          = ∑ k : Fin D, c k • ∑ m : Fin D, (v k ^ (m : ℕ)) • Q.coeff m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [heval_eq k]
        _ = ∑ k : Fin D, ∑ m : Fin D, (v k ^ (m : ℕ) * c k) • Q.coeff m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [smul_smul, mul_comm]
        _ = ∑ m : Fin D, (∑ k : Fin D, v k ^ (m : ℕ) * c k) • Q.coeff m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_smul]
        _ = ∑ m : Fin D, (if (m : ℕ) = 1 then (1 : ℝ) else 0) • Q.coeff m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hcoeff_sum m]
        _ = Q.coeff 1 := by
            rw [Finset.sum_eq_single (⟨1, h1D⟩ : Fin D)]
            · simp
            · intro m _ hm
              have hne : (m : ℕ) ≠ 1 := fun h => hm (Fin.ext h)
              simp [hne]
            · intro hm
              exact absurd (Finset.mem_univ _) hm
    rw [← (coeff_zero_and_one_translateQ i f).2, show (translateQ i f).coeff 1 = Q.coeff 1 from rfl,
      ← hlin_eq]
    exact hlin_mem

private noncomputable def factorialProd {n : ℕ} (α : Fin n →₀ ℕ) : ℝ :=
  ∏ i : Fin n, (Nat.factorial (α i) : ℝ)

private lemma factorialProd_ne_zero {n : ℕ} (α : Fin n →₀ ℕ) : factorialProd α ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private noncomputable def seriesPair {n : ℕ} (F : MvPowerSeries (Fin n) ℝ) :
    Module.Dual ℝ (MvPolynomial (Fin n) ℝ) where
  toFun f := ∑ β ∈ f.support, factorialProd β * f.coeff β * MvPowerSeries.coeff β F
  map_add' f g := by
    classical
    have hadd : ∑ β ∈ (f + g).support,
        factorialProd β * (f + g).coeff β * MvPowerSeries.coeff β F =
        ∑ β ∈ f.support ∪ g.support,
          factorialProd β * (f + g).coeff β * MvPowerSeries.coeff β F :=
      Finset.sum_subset Finsupp.support_add fun β _ hb => by
        rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero, zero_mul]
    have hf : ∑ β ∈ f.support, factorialProd β * f.coeff β * MvPowerSeries.coeff β F =
        ∑ β ∈ f.support ∪ g.support, factorialProd β * f.coeff β * MvPowerSeries.coeff β F :=
      Finset.sum_subset Finset.subset_union_left fun β _ hb => by
        rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero, zero_mul]
    have hg : ∑ β ∈ g.support, factorialProd β * g.coeff β * MvPowerSeries.coeff β F =
        ∑ β ∈ f.support ∪ g.support, factorialProd β * g.coeff β * MvPowerSeries.coeff β F :=
      Finset.sum_subset Finset.subset_union_right fun β _ hb => by
        rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero, zero_mul]
    rw [hadd, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.coeff_add]; ring
  map_smul' r f := by
    classical
    change ∑ β ∈ (r • f).support, _ = r * ∑ β ∈ f.support, _
    have hsm : ∑ β ∈ (r • f).support,
        factorialProd β * (r • f).coeff β * MvPowerSeries.coeff β F =
        ∑ β ∈ f.support, factorialProd β * (r • f).coeff β * MvPowerSeries.coeff β F :=
      Finset.sum_subset Finsupp.support_smul fun β _ hb => by
        rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero, zero_mul]
    rw [hsm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

private lemma seriesPair_monomial {n : ℕ} (F : MvPowerSeries (Fin n) ℝ)
    (β : Fin n →₀ ℕ) (c : ℝ) :
    seriesPair F (monomial β c) = factorialProd β * c * MvPowerSeries.coeff β F := by
  classical
  change ∑ γ ∈ (monomial β c).support, _ = _
  have hsub : ∑ γ ∈ (monomial β c).support,
      factorialProd γ * (monomial β c).coeff γ * MvPowerSeries.coeff γ F =
      ∑ γ ∈ ({β} : Finset (Fin n →₀ ℕ)),
        factorialProd γ * (monomial β c).coeff γ * MvPowerSeries.coeff γ F :=
    Finset.sum_subset Finsupp.support_single_subset fun γ _ hγ => by
      rw [MvPolynomial.notMem_support_iff.mp hγ, mul_zero, zero_mul]
  rw [hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private noncomputable def dualToSeries {n : ℕ} (φ : Module.Dual ℝ (MvPolynomial (Fin n) ℝ)) :
    MvPowerSeries (Fin n) ℝ :=
  fun α => φ (monomial α 1) / factorialProd α

private lemma seriesPair_dualToSeries {n : ℕ} (φ : Module.Dual ℝ (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) :
    seriesPair (dualToSeries φ) f = φ f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial α c =>
    rw [seriesPair_monomial]
    have hcoeff : MvPowerSeries.coeff α (dualToSeries φ) = φ (monomial α 1) / factorialProd α := by
      rw [MvPowerSeries.coeff_apply]
      rfl
    rw [hcoeff, mul_comm (factorialProd α) c, mul_assoc,
      mul_div_cancel₀ _ (factorialProd_ne_zero α), ← smul_eq_mul, ← map_smul, smul_monomial,
      smul_eq_mul, mul_one]

private noncomputable def foldPDeriv {n : ℕ} (l : List (Fin n)) (γ : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  l.foldr (fun i L => L.comp ((MvPolynomial.pderiv i).toLinearMap ^ γ i)) LinearMap.id

private noncomputable def pderivFinsupp {n : ℕ} (γ : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  foldPDeriv (List.finRange n) γ

private lemma iter_pderiv_mem {n : ℕ} (W : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hW : ∀ i : Fin n, ∀ f ∈ W, MvPolynomial.pderiv i f ∈ W)
    (i : Fin n) (k : ℕ) {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ W) :
    (((MvPolynomial.pderiv i).toLinearMap ^ k) f) ∈ W := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hW i _ ih

private lemma foldPDeriv_mem {n : ℕ} (W : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hW : ∀ i : Fin n, ∀ f ∈ W, MvPolynomial.pderiv i f ∈ W)
    (l : List (Fin n)) (γ : Fin n →₀ ℕ) {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ W) :
    foldPDeriv l γ f ∈ W := by
  induction l generalizing f with
  | nil => simpa [foldPDeriv] using hf
  | cons i l ih =>
    change (foldPDeriv l γ).comp ((MvPolynomial.pderiv i).toLinearMap ^ γ i) f ∈ W
    rw [LinearMap.comp_apply]
    exact ih (iter_pderiv_mem W hW i (γ i) hf)

private lemma iter_pderiv_monomial {n : ℕ} (i : Fin n) (k : ℕ) (β : Fin n →₀ ℕ) (c : ℝ) :
    ((MvPolynomial.pderiv i).toLinearMap ^ k) (monomial β c) =
      if k ≤ β i then monomial (β - Finsupp.single i k) (c * ((β i).descFactorial k : ℝ))
      else 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change MvPolynomial.pderiv i _ = _
    by_cases hk1 : k + 1 ≤ β i
    · have hk : k ≤ β i := by omega
      rw [if_pos hk, if_pos hk1, pderiv_monomial]
      have hcoord : (β - Finsupp.single i k) i = β i - k := by simp
      have hsub : β - Finsupp.single i k - Finsupp.single i 1 = β - Finsupp.single i (k + 1) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hsub, hcoord, Nat.descFactorial_succ, Nat.cast_mul]
      ring
    · rw [if_neg hk1]
      by_cases hk : k ≤ β i
      · rw [if_pos hk, pderiv_monomial]
        have heq : β i = k := by omega
        have hcoord : (β - Finsupp.single i k) i = 0 := by simp [heq]
        simp [hcoord]
      · rw [if_neg hk, map_zero]

private noncomputable def restrictList {n : ℕ} (l : List (Fin n)) (γ : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  ∑ i ∈ l.toFinset, Finsupp.single i (γ i)

private lemma foldPDeriv_monomial {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (γ β : Fin n →₀ ℕ) (c : ℝ) :
    foldPDeriv l γ (monomial β c) =
      if ∀ i ∈ l, γ i ≤ β i then
        monomial (β - restrictList l γ)
          (c * ∏ i ∈ l.toFinset, ((β i).descFactorial (γ i) : ℝ))
      else 0 := by
  induction l generalizing β c with
  | nil =>
    simp [foldPDeriv, restrictList]
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hi_not, hl'⟩
    change (foldPDeriv l γ).comp ((MvPolynomial.pderiv i).toLinearMap ^ γ i) (monomial β c) = _
    rw [LinearMap.comp_apply, iter_pderiv_monomial]
    by_cases hgi : γ i ≤ β i
    · rw [if_pos hgi, ih hl']
      have hi_mem : i ∉ l.toFinset := by simpa using hi_not
      have hiff : (∀ j ∈ l, γ j ≤ (β - Finsupp.single i (γ i)) j) ↔
          (∀ j ∈ i :: l, γ j ≤ β j) := by
        constructor
        · intro h j hj
          rcases List.mem_cons.mp hj with rfl | hjl
          · exact hgi
          · have hne : j ≠ i := fun heq => hi_not (heq ▸ hjl)
            simpa [hne] using h j hjl
        · intro h j hjl
          have hne : j ≠ i := fun heq => hi_not (heq ▸ hjl)
          simpa [hne] using h j (List.mem_cons_of_mem i hjl)
      by_cases hrest : ∀ j ∈ l, γ j ≤ (β - Finsupp.single i (γ i)) j
      · have hall : ∀ j ∈ i :: l, γ j ≤ β j := hiff.mp hrest
        rw [if_pos hrest, if_pos hall]
        have hsub : β - Finsupp.single i (γ i) - restrictList l γ =
            β - restrictList (i :: l) γ := by
          dsimp [restrictList]
          rw [List.toFinset_cons, Finset.sum_insert hi_mem]
          ext j
          simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
          omega
        have hprod : (c * ((β i).descFactorial (γ i) : ℝ)) *
            ∏ j ∈ l.toFinset, (((β - Finsupp.single i (γ i)) j).descFactorial (γ j) : ℝ) =
            c * ∏ j ∈ (i :: l).toFinset, ((β j).descFactorial (γ j) : ℝ) := by
          rw [List.toFinset_cons, Finset.prod_insert hi_mem, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i := fun heq => hi_mem (heq ▸ hj)
          simp [hne]
        rw [hsub, hprod]
      · have hnot : ¬ ∀ j ∈ i :: l, γ j ≤ β j := fun h => hrest (hiff.mpr h)
        rw [if_neg hrest, if_neg hnot]
    · rw [if_neg hgi, map_zero]
      have hnot : ¬ ∀ j ∈ i :: l, γ j ≤ β j := fun h => hgi (h i (List.mem_cons.mpr (Or.inl rfl)))
      rw [if_neg hnot]

private lemma pderivFinsupp_monomial {n : ℕ} (γ β : Fin n →₀ ℕ) (c : ℝ) :
    pderivFinsupp γ (monomial β c) =
      if γ ≤ β then
        monomial (β - γ) (c * ∏ i : Fin n, ((β i).descFactorial (γ i) : ℝ))
      else 0 := by
  have h := foldPDeriv_monomial (List.finRange n) (List.nodup_finRange n) γ β c
  change pderivFinsupp γ (monomial β c) = _ at h
  rw [h]
  have hiff : (∀ i ∈ List.finRange n, γ i ≤ β i) ↔ γ ≤ β :=
    ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩
  have hres : restrictList (List.finRange n) γ = γ := by
    ext j
    dsimp [restrictList]
    have hto : (List.finRange n).toFinset = Finset.univ := by
      ext x; simp
    rw [hto, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  by_cases hle : γ ≤ β
  · rw [if_pos (hiff.mpr hle), if_pos hle, hres, hto]
  · rw [if_neg (fun h' => hle (hiff.mp h')), if_neg hle]

private lemma seriesPair_pderivFinsupp_monomial {n : ℕ} (F : MvPowerSeries (Fin n) ℝ)
    (γ β : Fin n →₀ ℕ) (c : ℝ) :
    seriesPair F (pderivFinsupp γ (monomial β c)) =
      if γ ≤ β then factorialProd β * c * MvPowerSeries.coeff (β - γ) F else 0 := by
  rw [pderivFinsupp_monomial]
  by_cases hle : γ ≤ β
  · rw [if_pos hle, if_pos hle, seriesPair_monomial]
    have hfac : factorialProd (β - γ) * ∏ i : Fin n, ((β i).descFactorial (γ i) : ℝ) =
        factorialProd β := by
      dsimp [factorialProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : γ i ≤ β i := hle i
      rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial hi]
    calc factorialProd (β - γ) * (c * ∏ i : Fin n, ((β i).descFactorial (γ i) : ℝ)) *
          MvPowerSeries.coeff (β - γ) F
        = (factorialProd (β - γ) * ∏ i : Fin n, ((β i).descFactorial (γ i) : ℝ)) * c *
            MvPowerSeries.coeff (β - γ) F := by ring
      _ = factorialProd β * c * MvPowerSeries.coeff (β - γ) F := by rw [hfac]
  · rw [if_neg hle, if_neg hle, map_zero]

private lemma seriesPair_pderivFinsupp {n : ℕ} (F : MvPowerSeries (Fin n) ℝ)
    (γ : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) ℝ) :
    seriesPair F (pderivFinsupp γ f) =
      ∑ β ∈ f.support,
        if γ ≤ β then factorialProd β * f.coeff β * MvPowerSeries.coeff (β - γ) F else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  exact seriesPair_pderivFinsupp_monomial F γ β (f.coeff β)

private lemma seriesPair_mul {n : ℕ} (G F : MvPowerSeries (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    let S : Finset (Fin n →₀ ℕ) :=
      f.support.biUnion fun β => (Finset.HasAntidiagonal.antidiagonal β).image Prod.fst
    seriesPair (G * F) f =
      ∑ γ ∈ S, MvPowerSeries.coeff γ G * seriesPair F (pderivFinsupp γ f) := by
  classical
  intro S
  have h1 : seriesPair (G * F) f =
      ∑ β ∈ f.support, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal β,
        MvPowerSeries.coeff p.1 G * (factorialProd β * f.coeff β * MvPowerSeries.coeff p.2 F) := by
    change ∑ β ∈ f.support, factorialProd β * f.coeff β * MvPowerSeries.coeff β (G * F) = _
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have h2 : ∀ β ∈ f.support,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal β,
        MvPowerSeries.coeff p.1 G * (factorialProd β * f.coeff β * MvPowerSeries.coeff p.2 F) =
      ∑ γ ∈ S, MvPowerSeries.coeff γ G *
        (if γ ≤ β then factorialProd β * f.coeff β * MvPowerSeries.coeff (β - γ) F else 0) := by
    intro β hβ
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter (p := fun γ => γ ≤ β)]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact le_of_le_of_eq le_self_add hadd
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
      have h2' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
      ext i
      · exact Finsupp.ext_iff.mp heq i
      · have hi1 := Finsupp.ext_iff.mp h1' i
        have hi2 := Finsupp.ext_iff.mp h2' i
        have hie := Finsupp.ext_iff.mp heq i
        change p₁.1 i + p₁.2 i = β i at hi1
        change p₂.1 i + p₂.2 i = β i at hi2
        omega
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      refine ⟨(γ, β - γ), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, rfl⟩
      exact add_tsub_cancel_of_le hγ.2
    · intro p hp
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsub : β - p.1 = p.2 := tsub_eq_of_eq_add_rev hadd.symm
      rw [hsub]
  rw [h1]
  calc ∑ β ∈ f.support, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal β,
        MvPowerSeries.coeff p.1 G * (factorialProd β * f.coeff β * MvPowerSeries.coeff p.2 F)
      = ∑ β ∈ f.support, ∑ γ ∈ S, MvPowerSeries.coeff γ G *
          (if γ ≤ β then factorialProd β * f.coeff β * MvPowerSeries.coeff (β - γ) F else 0) :=
        Finset.sum_congr rfl h2
    _ = ∑ γ ∈ S, ∑ β ∈ f.support, MvPowerSeries.coeff γ G *
          (if γ ≤ β then factorialProd β * f.coeff β * MvPowerSeries.coeff (β - γ) F else 0) :=
        Finset.sum_comm
    _ = ∑ γ ∈ S, MvPowerSeries.coeff γ G * seriesPair F (pderivFinsupp γ f) := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, seriesPair_pderivFinsupp]

private lemma main_disproof : ¬ (∃ (n : ℕ) (V : ℕ → Submodule ℝ (MvPolynomial (Fin n) ℝ)),
    (∀ k, ∀ a : Fin n → ℝ, ∀ f ∈ V k, OMA.S_mo_70427.translate a f ∈ V k) ∧ StrictAnti V) := by
  rintro ⟨n, V, htrans, hanti⟩
  have hpderiv : ∀ k, ∀ i : Fin n, ∀ f ∈ V k, MvPolynomial.pderiv i f ∈ V k :=
    fun k i f hf => pderiv_mem_of_translate_mem (V k) (htrans k) i hf
  let I : ℕ → Ideal (MvPowerSeries (Fin n) ℝ) := fun k =>
    { carrier := {F | ∀ f ∈ V k, seriesPair F f = 0}
      zero_mem' := fun f _ => by
        change ∑ β ∈ f.support, factorialProd β * f.coeff β * MvPowerSeries.coeff β 0 = 0
        simp
      add_mem' := fun {F₁ F₂} h₁ h₂ f hf => by
        change ∑ β ∈ f.support,
          factorialProd β * f.coeff β * MvPowerSeries.coeff β (F₁ + F₂) = 0
        have hlin : ∑ β ∈ f.support,
            factorialProd β * f.coeff β * MvPowerSeries.coeff β (F₁ + F₂) =
            seriesPair F₁ f + seriesPair F₂ f := by
          change _ = (∑ β ∈ f.support, _) + (∑ β ∈ f.support, _)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_add]; ring
        rw [hlin, h₁ f hf, h₂ f hf, add_zero]
      smul_mem' := fun G {F} hF f hf => by
        change seriesPair (G * F) f = 0
        rw [seriesPair_mul]
        refine Finset.sum_eq_zero fun γ _ => ?_
        have hmem : pderivFinsupp γ f ∈ V k :=
          foldPDeriv_mem (V k) (hpderiv k) (List.finRange n) γ hf
        rw [hF _ hmem, mul_zero] }
  have hmono : Monotone I := by
    intro a b hab F hF f hf
    exact hF f (hanti.antitone hab hf)
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I, hmono⟩
  have hIK : I K = I (K + 1) := hK (K + 1) (Nat.le_succ K)
  have hlt : V (K + 1) < V K := hanti (Nat.lt_succ_self K)
  obtain ⟨g, hgK, hgK1⟩ : ∃ g ∈ V K, g ∉ V (K + 1) := by
    by_contra h
    push Not at h
    exact hlt.not_ge (fun g hg => h g hg)
  have hnot_all : ¬ ∀ φ : Module.Dual ℝ (MvPolynomial (Fin n) ℝ),
      φ ∈ (V (K + 1)).dualAnnihilator → φ g = 0 := by
    rwa [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  push Not at hnot_all
  rcases hnot_all with ⟨φ, hφ_ann, hφ_g⟩
  let F : MvPowerSeries (Fin n) ℝ := dualToSeries φ
  have hFK1 : F ∈ I (K + 1) := by
    intro f hf
    rw [show seriesPair F f = φ f from seriesPair_dualToSeries φ f]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ_ann f hf
  have hFK : F ∈ I K := hIK ▸ hFK1
  have hzero : seriesPair F g = 0 := hFK g hgK
  rw [seriesPair_dualToSeries] at hzero
  exact hφ_g hzero

end MO70427Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70427.main) := MO70427Proof.main_disproof
