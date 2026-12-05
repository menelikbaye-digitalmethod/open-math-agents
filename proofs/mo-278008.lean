import OMAStatements.S_mo_278008

open Polynomial Filter Set OMA.S_mo_278008
open scoped Topology

private noncomputable def along {n : ℕ} (a v : E n) : MvPolynomial (Fin n) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (a i)+C (v i)*X)

private theorem alongEval {n : ℕ} (a v : E n) (p : MvPolynomial (Fin n) ℝ) (s : ℝ) :
    (along a v p).eval s = MvPolynomial.eval (a+s • v) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [along]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval_mul,hp]
    simp only [along,MvPolynomial.eval₂Hom_X',eval_add,eval_mul,eval_C,eval_X,MvPolynomial.eval_X,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

private theorem analyticCoeff {n : ℕ} {a : ℝ → E n} {t : ℝ}
    (ha : AnalyticAt ℝ a t) (v : E n) (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    AnalyticAt ℝ (fun y => (along (a y) v p).coeff k) t := by
  induction p using MvPolynomial.induction_on generalizing k with
  | C c => simpa [along] using (analyticAt_const (v:=(C c).coeff k) (𝕜:=ℝ) (x:=t))
  | add p q hp hq => simpa [map_add,Pi.add_def] using (hp k).add (hq k)
  | mul_X p i hp =>
    have ai : AnalyticAt ℝ (fun y => a y i) t := (analyticAt_pi_iff.mp ha) i
    have form (y : ℝ) :
        along (a y) v (p*MvPolynomial.X i) =
         along (a y) v p*C (a y i)+(along (a y) v p*C (v i))*X := by
      rw [map_mul]
      simp only [along,MvPolynomial.eval₂Hom_X',mul_add,mul_assoc]
    cases k with
    | zero => simpa [form,coeff_mul_X,Pi.mul_def,Pi.add_def] using (hp 0).mul ai
    | succ k =>
      simpa [form,coeff_mul_X,Pi.mul_def,Pi.add_def] using ((hp (k+1)).mul ai).add ((hp k).mul (analyticAt_const (v:=v i)))

private theorem divideCoeff (k : ℕ) (P Q : ℝ[X]) (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    (h : ∀ᶠ s in 𝓝[≠] (0:ℝ), P.eval s=f s*Q.eval s)
    (van : ∀ j<k, Q.coeff j=0) : P.coeff k=f 0*Q.coeff k := by
  have base (P Q : ℝ[X]) (h : ∀ᶠ s in 𝓝[≠] (0:ℝ), P.eval s=f s*Q.eval s) :
      P.coeff 0 = f 0*Q.coeff 0 := by
    have H := (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      P.continuous.continuousAt (hf.mul Q.continuous.continuousAt)).1 h
    simpa [Pi.mul_apply,Polynomial.coeff_zero_eq_eval_zero] using H.self_of_nhds
  induction k generalizing P Q with
  | zero => exact base _ _ h
  | succ k ih =>
    have q0 := van 0 (Nat.zero_lt_succ k)
    have h0 := base _ _ h
    rw [q0,mul_zero] at h0
    have pdiv : X*P.divX=P := by simpa [h0] using P.X_mul_divX_add
    have qdiv : X*Q.divX=Q := by simpa [q0] using Q.X_mul_divX_add
    have N : ∀ᶠ s in 𝓝[≠] (0:ℝ), P.divX.eval s=f s*Q.divX.eval s := by
      filter_upwards [h,self_mem_nhdsWithin] with s hs hne
      rw [← pdiv,← qdiv,eval_mul,eval_mul,eval_X] at hs
      exact mul_left_cancel₀ hne (hs.trans (by ring))
    exact (by simpa using ih P.divX Q.divX N (fun j hj => by simpa using van (j+1) (by omega)))

private theorem arcResult {n : ℕ} (U : Set (E n)) (hU : IsOpen U) (f : E n → ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (hf : ContinuousOn f U) (hn : q ≠ 0)
    (eq : ∀ x∈U, MvPolynomial.eval x p=f x*MvPolynomial.eval x q) :
    ArcAnalytic U (fun x => f x.val) := by
  classical
  intro γ t hγ
  let a (y : ℝ) := (γ y).val
  obtain ⟨b,hb⟩ : ∃ b : E n, MvPolynomial.eval b q ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun b => by simp [h])
  let v := b-a t
  let Q (y : ℝ) := along (a y) v q
  let P (y : ℝ) := along (a y) v p
  have ne : Q t ≠ 0 := by
    intro h
    have H := alongEval (a t) v q 1
    change (Q t).eval 1 = _ at H
    apply hb
    simpa [h,v] using H.symm
  have ex : ∃ k : ℕ, ¬∀ᶠ y in 𝓝 t, (Q y).coeff k=0 := by
    by_contra! h
    apply ne
    ext k
    simpa using (h k).self_of_nhds
  let k := Nat.find ex
  have hq : AnalyticAt ℝ (fun y => (Q y).coeff k) t := analyticCoeff hγ _ _ _
  have hp : AnalyticAt ℝ (fun y => (P y).coeff k) t := analyticCoeff hγ _ _ _
  have hnon := hq.eventually_eq_zero_or_eventually_ne_zero.resolve_left (Nat.find_spec ex)
  have small : ∀ᶠ y in 𝓝 t, ∀ j ∈ Finset.range k, (Q y).coeff j=0 := by
    apply (eventually_all_finset _).2
    intro j hj
    exact not_not.mp (Nat.find_min ex (Finset.mem_range.mp hj))
  have ratio : (fun y => (P y).coeff k / (Q y).coeff k) =ᶠ[𝓝[≠] t] (fun y => f (a y)) := by
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,hnon] with y hy hne
    apply (div_eq_iff hne).2
    let line (s : ℝ) := a y+s • v
    have lc : ContinuousAt line 0 := by dsimp [line]; fun_prop
    have inside : line 0 ∈ U := by simpa only [line,zero_smul,add_zero] using (γ y).property
    have cf := (hf.continuousAt (hU.mem_nhds inside)).comp lc
    have e : ∀ᶠ s in 𝓝[≠] (0:ℝ), (P y).eval s=f (line s)*(Q y).eval s := by
      have lin : ∀ᶠ s in 𝓝 (0:ℝ), line s ∈ U := lc (hU.mem_nhds inside)
      filter_upwards [lin.filter_mono nhdsWithin_le_nhds] with s hs
      simpa only [P,Q,alongEval] using eq _ hs
    simpa [line] using divideCoeff k (P y) (Q y) (f ∘ line) cf e (fun j hj => hy j (Finset.mem_range.mpr hj))
  change AnalyticAt ℝ (fun y => f (a y)) t
  have hfa : ContinuousAt f (a t) := hf.continuousAt (hU.mem_nhds (γ t).property)
  have hac : ContinuousAt a t := hγ.continuousAt
  exact ((hp.meromorphicAt.div hq.meromorphicAt).congr ratio).analyticAt (hfa.comp hac)

private noncomputable def jet (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun k => iteratedDeriv k f 0 / k.factorial)

private theorem jetConst (c : ℝ) : jet (fun _ => c) = PowerSeries.C c := by
  ext k
  cases k <;> simp [jet,iteratedDeriv_const,PowerSeries.coeff_C]

private theorem jetAdd {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (f+g) = jet f+jet g := by
  ext k
  simp [jet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

private theorem jetMul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet (f*g) = jet f*jet g := by
  ext k
  simp only [jet,PowerSeries.coeff_mk,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (by simpa using Finset.mem_range.mp hi)]
  field_simp
  <;> ring

private noncomputable def embedding {n : ℕ} (U : Set (E n)) : arcRing U →+* (Arc U → PowerSeries ℝ) where
  toFun f γ := jet (fun t => f.val (γ.val t))
  map_zero' := by funext γ; simpa using jetConst 0
  map_one' := by funext γ; simpa using jetConst 1
  map_add' f g := by
    funext γ
    exact jetAdd (f.property γ.val 0 γ.property) (g.property γ.val 0 γ.property)
  map_mul' f g := by
    funext γ
    exact jetMul (f.property γ.val 0 γ.property) (g.property γ.val 0 γ.property)

theorem OMA.solution : type_of% @OMA.S_mo_278008.main := by
  intro n U hU
  refine ⟨fun f p q => arcResult U hU f p q,embedding U,?_,?_⟩
  · intro f g h
    apply Subtype.ext
    funext x
    let γ : Arc U := ⟨fun _ => x,analyticAt_const⟩
    have e := congrArg (fun J : Arc U → PowerSeries ℝ => PowerSeries.coeff 0 (J γ)) h
    simpa [embedding,jet,γ] using e
  · intro f γ k
    simp [embedding,jet]
