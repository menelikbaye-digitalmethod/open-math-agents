import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1
import Mathlib

/-! The imaginary quadratic case of the relative residue bound in #20910 follows from
Minkowski's class bound and a harmonic estimate for ideals. The encoding of an ideal as a
positive tuple is due to Tau Ceti, from the merged Erdős 90 proof (#3062). In higher
abelian degree we use ordinary character sums, building on the character approach in
desk note #534372. The right-limit estimate also addresses the degree-one branch of #109691. -/

namespace SawinDirichlet
open Finset

private theorem period_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ((range q).sum (fun i : ℕ => χ ((i:ZMod q)+1))) = 0 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    change ∑ i : ZMod (q+1), χ ((i.val:ZMod (q+1))+1) = 0
    simp only [ZMod.natCast_zmod_val]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod (q+1))) χ).trans (χ.sum_eq_zero_of_ne_one hχ)

theorem character_prefix {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖((range n).sum (fun i : ℕ => χ ((i:ZMod q)+1)))‖ ≤ (min n ((q-1)/2):ℕ) := by
  let u (i : ℕ) := χ ((i:ZMod q)+1)
  have per (a : ℕ) : ((range (q+a)).sum u) = ((range a).sum u) := by
    simp only [sum_range_add]
    change ((range q).sum u) + _ = _
    rw [period_sum χ hχ,zero_add]
    simp [u]
  have modEq (a : ℕ) : ((range a).sum u) = ((range (a%q)).sum u) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases h : a < q
      · rw [Nat.mod_eq_of_lt h]
      · have ha : a = q+(a-q) := by omega
        conv_lhs => rw [ha,per]
        rw [ih (a-q) (by omega),← Nat.mod_eq_sub_mod (by omega : q ≤ a)]
  have bound (l k : ℕ) : ‖∑ i ∈ range k, u (l+i)‖ ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ i ∈ range k, ‖u (l+i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range k, (1:ℝ) := sum_le_sum (fun _ _ => χ.norm_le_one _)
      _ = _ := by simp
  have initial (k : ℕ) : ‖((range k).sum u)‖ ≤ (k:ℝ) := by simpa using bound 0 k
  have endZero : ((range (q-1)).sum u) = 0 := by
    have h := period_sum χ hχ
    have hq' : q-1+1=q := by omega
    have eq : ((range ((q-1)+1)).sum u) = ((range (q-1)).sum u)+u (q-1) := sum_range_succ _ _
    have hz : u (q-1) = 0 := by
      have hh := congrArg (fun j : ℕ => (j:ZMod q)) hq'
      simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hh
      exact (congrArg χ hh).trans (χ.map_zero' (by omega))
    rw [hq',hz,add_zero] at eq
    exact eq.symm.trans h
  let r := n%q
  have hr : r ≤ q-1 := by have := Nat.mod_lt n (by omega : 0 < q); omega
  have neg : ((range r).sum u) = -(∑ i ∈ range (q-1-r), u (r+i)) := by
    apply eq_neg_of_add_eq_zero_left
    change (∑ i ∈ range r, u i)+_ = 0
    rw [← sum_range_add,show r+(q-1-r) = q-1 by omega]
    exact endZero
  change ‖((range n).sum u)‖ ≤ _
  rw [Nat.cast_min]
  apply le_min (initial n)
  rw [modEq n]
  change ‖((range r).sum u)‖ ≤ _
  by_cases h : r ≤ (q-1)/2
  · exact (initial r).trans (by exact_mod_cast h)
  · rw [neg,norm_neg]
    exact (bound _ _).trans (by exact_mod_cast (show q-1-r ≤ (q-1)/2 by omega))

end SawinDirichlet

namespace SawinDirichlet
open Finset

private lemma abel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (u : ℕ → E) (n : ℕ) :
    ∑ i ∈ range n, w i • u i =
      w (n-1) • ((range n).sum u) + ∑ i ∈ range (n-1), (w i-w (i+1)) • ((range (i+1)).sum u) := by
  rw [sum_range_by_parts]
  have he (i : ℕ) : w i-w (i+1) = -(w (i+1)-w i) := by abel
  simp only [he,neg_smul,sum_neg_distrib,sub_eq_add_neg]

private lemma clipped (k n : ℕ) : ((range n).sum (fun i : ℕ => if i < k then (1 : ℝ) else 0)) = min n k := by
  simp only [sum_boole]
  have eq : (range n).filter (· < k) = range (min n k) := by ext x; simp
  rw [eq,card_range]

theorem decreasing_weight {u : ℕ → ℂ} {k : ℕ}
    (hu : ∀ n, ‖((range n).sum u)‖ ≤ ((min n k : ℕ):ℝ))
    (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) (n : ℕ) :
    ‖∑ i ∈ range n, w i • u i‖ ≤ ∑ i ∈ range k, w i := by
  let v := (fun i : ℕ => if i < k then (1 : ℝ) else 0)
  have hp (m : ℕ) : ‖((range m).sum u)‖ ≤ ((range m).sum v) := (hu m).trans_eq (clipped k m).symm
  have hd (i : ℕ) : 0 ≤ w i-w (i+1) := sub_nonneg.mpr (hw (Nat.le_succ i))
  calc
    _ ≤ w (n-1)*‖((range n).sum u)‖ + ∑ i ∈ range (n-1), (w i-w (i+1))*‖((range (i+1)).sum u)‖ := by
      rw [abel]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw0 _)]
      · exact (norm_sum_le _ _).trans (sum_le_sum (fun i _ => by
          change ‖(w i-w (i+1)) • ((range (i+1)).sum u)‖ ≤ _
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hd i)]))
    _ ≤ w (n-1)*((range n).sum v) + ∑ i ∈ range (n-1), (w i-w (i+1))*((range (i+1)).sum v) :=
      add_le_add (mul_le_mul_of_nonneg_left (hp _) (hw0 _))
        (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp _) (hd i)))
    _ = ∑ i ∈ range n, w i • v i := (abel w v n).symm
    _ ≤ _ := by
      simp only [v,smul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
      · exact fun i _ _ => hw0 i

lemma harmonic_log (k : ℕ) : (∑ i ∈ range k, ((i:ℝ)+1)⁻¹) ≤ Real.log (2*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x : ℝ := 2*(k:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    have hk := Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ 2/x)
    have eq1 : 2*(2/x)/(2/x+2) = ((k:ℝ)+1)⁻¹ := by
      have := (show 0 < 2/x+2 by positivity).ne'
      field_simp [this,hx.ne']; dsimp [x]; ring
    have eq2 : 1+2/x = (x+2)/x := by field_simp
    rw [eq1,eq2,Real.log_div (by positivity) hx.ne'] at hk
    rw [sum_range_succ,Nat.cast_succ]
    change _ ≤ Real.log (2*((k:ℝ)+1)+1)
    have e : 2*((k:ℝ)+1)+1=x+2 := by dsimp [x]; ring
    rw [e]
    change _ ≤ Real.log x at ih
    linarith

end SawinDirichlet

namespace SawinDirichlet
open Finset Filter Complex
open scoped Topology

private lemma finite_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℝ) (hs : 1 ≤ s) (n : ℕ) :
    ‖∑ i ∈ range n, (((i : ℝ) + 1)^s)⁻¹ • χ ((i:ZMod q)+1)‖ ≤
      ∑ i ∈ range ((q-1)/2), ((i:ℝ)+1)⁻¹ := by
  have hw0 (i : ℕ) : 0 < (i:ℝ)+1 := by positivity
  have anti : Antitone (fun i : ℕ => (((i : ℝ) + 1)^s)⁻¹) := by
    intro i j hij
    change (((j : ℝ) + 1)^s)⁻¹ ≤ (((i : ℝ) + 1)^s)⁻¹
    gcongr
  refine (decreasing_weight (character_prefix hq χ hχ) _ anti (fun i => by positivity) n).trans ?_
  apply sum_le_sum
  intro i _
  apply inv_anti₀ (hw0 i)
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 1 ≤ (i:ℝ)+1) hs

theorem LFunction_le_harmonic {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    ‖χ.LFunction s‖ ≤ ∑ i ∈ range ((q-1)/2), ((i:ℝ)+1)⁻¹ := by
  have hs' : 1 < (s:ℂ).re := hs
  rw [χ.LFunction_eq_LSeries hs']
  have hlim := (χ.LSeriesSummable_of_one_lt_re hs').LSeriesHasSum.tendsto_sum_nat.norm
  apply le_of_tendsto hlim
  filter_upwards with n
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    simp only [LSeries.term_zero,add_zero]
    have he (i : ℕ) : LSeries.term (fun n : ℕ => χ (n:ZMod q)) (s:ℂ) (i+1) =
        (((i : ℝ) + 1)^s)⁻¹ • χ ((i:ZMod q)+1) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i)]
      simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_cpow (by positivity : 0 ≤ (i:ℝ)+1),
        Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_succ,
        div_eq_inv_mul]
    simp only [he]
    exact finite_bound hq χ hχ s hs.le n

theorem LFunction_one_le_log {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : ‖χ.LFunction 1‖ ≤ Real.log q := by
  have lim : Tendsto (fun s : ℝ => ‖χ.LFunction (s:ℂ)‖) (𝓝[>] (1:ℝ)) (𝓝 ‖χ.LFunction 1‖) := by
    have hc : Continuous (fun s : ℝ => ‖χ.LFunction (s:ℂ)‖) :=
      ((χ.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).norm
    simpa using (hc.continuousAt (x:=(1:ℝ))).continuousWithinAt.tendsto
  refine (le_of_tendsto lim (eventually_mem_nhdsWithin.mono (fun s hs => LFunction_le_harmonic hq χ hχ hs))).trans
    ((harmonic_log _).trans ?_)
  apply Real.log_le_log (by positivity)
  exact_mod_cast (show 2*((q-1)/2)+1 ≤ q by omega)

end SawinDirichlet

namespace SawinDirichlet
open Finset NumberField Filter
open scoped Topology

theorem product_bound {d : ℕ} (hd : 0 < d) (q : Fin d → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (χ : (i : Fin d) → DirichletCharacter ℂ (q i)) (hχ : ∀ i, χ i ≠ 1) :
    ‖∏ i, (χ i).LFunction 1‖ ≤ (Real.log (∏ i, (q i:ℝ))/d)^d := by
  have hq0 (i : Fin d) : 0 < (q i:ℝ) := by exact_mod_cast (show 0 < q i by have := hq i; omega)
  have hp (i : Fin d) : 0 ≤ Real.log (q i) := Real.log_natCast_nonneg _
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hh := Real.geom_mean_le_arith_mean (univ : Finset (Fin d)) (fun _ => (1:ℝ)) (fun i => Real.log (q i))
    (fun _ _ => zero_le_one) (by simpa using hd') (fun i _ => hp i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  rw [norm_prod,Real.log_prod (fun i _ => (hq0 i).ne')]
  refine (prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => LFunction_one_le_log (hq i) (χ i) (hχ i))).trans ?_
  have hnon : 0 ≤ (∏ i, Real.log (q i:ℝ)) := prod_nonneg (fun i _ => hp i)
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg hnon _) hh d
  rwa [Real.rpow_inv_natCast_pow hnon hd.ne'] at hb

theorem residue_of_dirichlet_factorization (K F : Type*) [Field K] [NumberField K] [Field F]
    [NumberField F] {d : ℕ} (hd : 0 < d) (q : Fin d → ℕ) [∀ i, NeZero (q i)]
    (hq : ∀ i, 2 ≤ q i) (χ : (i : Fin d) → DirichletCharacter ℂ (q i)) (hχ : ∀ i, χ i ≠ 1)
    (factorization : ∀ᶠ s : ℝ in 𝓝[>] 1,
      dedekindZeta K s = dedekindZeta F s * ∏ i, (χ i).LFunction s)
    (conductors : ∏ i, (q i:ℝ) = |(discr K:ℝ)| / |(discr F:ℝ)|) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (Real.log (|(discr K:ℝ)| / |(discr F:ℝ)|)/d)^d := by
  have hcont : Continuous (fun s : ℝ => ∏ i, (χ i).LFunction (s:ℂ)) :=
    continuous_finsetProd _ (fun i _ => ((χ i).differentiable_LFunction (hχ i)).continuous.comp Complex.continuous_ofReal)
  have hl := (tendsto_sub_one_mul_dedekindZeta_nhdsGT F).mul
    ((hcont.continuousAt (x:=(1:ℝ))).continuousWithinAt.tendsto (s:=Set.Ioi 1))
  have he := tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (hl.congr' (by
    filter_upwards [factorization] with s hs; simp [hs,mul_assoc]))
  simp only [Complex.ofReal_one] at he
  have hh := congrArg norm he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos K),
    abs_of_pos (dedekindZeta_residue_pos F)] at hh
  rw [hh,← conductors]
  exact mul_le_mul_of_nonneg_left (product_bound hd q hq χ hχ) (dedekindZeta_residue_pos F).le

end SawinDirichlet

/- Rankin ideal encoding by Kim Morrison and the Tau Ceti contributors,
   from the merged proofs/Erdos90.erdos_90.lean, Apache 2.0. -/
open scoped NumberField Classical
namespace SawinIdeal
@[simp]
private theorem mem_prodLeTuples {n : ℕ} {X : ℝ} {d : Fin n → ℕ} :
    d ∈ ({d : Fin n → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X}) ↔ (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X := Iff.rfl
private theorem prodLeTuples_finite (n : ℕ) (X : ℝ) : (({d : Fin n → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X})).Finite := by
  apply Set.Finite.subset (Set.finite_Icc (1 : Fin n → ℕ) (fun _ => ⌊X⌋₊))
  rintro d ⟨hpos, hprod⟩
  refine ⟨fun i => hpos i, fun i => Nat.le_floor ?_⟩
  exact le_trans (mod_cast Finset.single_le_prod' (fun a _ => hpos a) (Finset.mem_univ i)) hprod
private theorem prodLeTuples_succ_eq_iUnion (n : ℕ) (X : ℝ) :
    ({d : Fin (n + 1) → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X}) = ⋃ j ∈ Finset.Icc 1 ⌊X⌋₊,
      (fun e => Fin.snoc e j) '' (({d : Fin n → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ (X / j)})) := by
  ext d; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
    Finset.mem_Icc]
  constructor <;> intro h
  · refine ⟨d (Fin.last n), ⟨h.1 _, Nat.le_floor ?_⟩, Fin.init d, ⟨?_, ?_⟩,
      Fin.snoc_init_self d⟩
    · refine le_trans ?_ h.2
      rw [Fin.prod_univ_castSucc]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _)
        (mod_cast Finset.one_le_prod' fun i _ => h.1 _)
    · exact fun i => h.1 _
    · rw [le_div_iff₀ (mod_cast h.1 (Fin.last n))]
      rw [Fin.prod_univ_castSucc] at h
      simpa [Fin.init] using h.2
  · obtain ⟨j, ⟨hj1, -⟩, e, ⟨hepos, heprod⟩, rfl⟩ := h
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hj1
      · rw [Fin.snoc_castSucc]; exact hepos i
    · rw [Fin.prod_univ_castSucc, Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
      rw [le_div_iff₀ hj0] at heprod
      linarith [heprod]
theorem prodLeTuples_succ_ncard_le (n : ℕ) (X : ℝ) : (({d : Fin (n + 1) → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X})).ncard ≤
      ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (({d : Fin n → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ (X / j)})).ncard := by
  rw [prodLeTuples_succ_eq_iUnion]
  exact (Finset.set_ncard_biUnion_le _ _).trans
    (Finset.sum_le_sum fun j _ => Set.ncard_image_le (prodLeTuples_finite _ _))
open _root_.NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid in
theorem ideal_ncard_le_prodLeTuples_ncard (F : Type*) [Field F] [NumberField F] {X : ℝ} :
    {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ X}.ncard ≤
      (({d : Fin (Module.finrank ℚ F) → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ X})).ncard := by
  classical
  let absNormUnder (P : Ideal (𝓞 F)) : ℕ := Ideal.absNorm (Ideal.under ℤ P)
  let primeCoord (P : Ideal (𝓞 F)) : ℕ :=
    (IsDedekindDomain.primesOverFinset (Ideal.under ℤ P) (𝓞 F)).toList.idxOf P
  let encodeIdeal (I : Ideal (𝓞 F)) (i : Fin (Module.finrank ℚ F)) : ℕ :=
    ∏ P ∈ (normalizedFactors I).toFinset.filter (fun P => primeCoord P = i.val),
      (absNormUnder P) ^ ((normalizedFactors I).count P)
  have mem_primesOverFinset_under {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
      P ∈ IsDedekindDomain.primesOverFinset (Ideal.under ℤ P) (𝓞 F) := by
    have hP_max : P.IsMaximal := Ideal.IsPrime.isMaximal hP hP0
    rw [ IsDedekindDomain.mem_primesOverFinset_iff ];
    · constructor;
      · exact hP;
      · constructor;
        rfl;
    · exact Ideal.under_ne_bot (A := ℤ) hP0
  have card_primesOverFinset_le_finrank {p : Ideal ℤ} [p.IsMaximal] (hp0 : p ≠ ⊥) :
      (IsDedekindDomain.primesOverFinset p (𝓞 F)).card ≤ Module.finrank ℚ F :=
    calc (IsDedekindDomain.primesOverFinset p (𝓞 F)).card
        = ∑ _q : p.primesOver (𝓞 F), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
            ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 F), Set.ncard_coe_finset]
      _ ≤ ∑ q : p.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
          Finset.sum_le_sum fun q _ => Nat.one_le_iff_ne_zero.mpr
            (Nat.mul_ne_zero (Ideal.ramificationIdx_pos q.1 ℤ).ne'
              (Ideal.inertiaDeg_pos q.1 ℤ).ne')
      _ = Module.finrank ℤ (𝓞 F) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
      _ = Module.finrank ℚ F := NumberField.RingOfIntegers.rank F
  have primeCoord_lt {P : Ideal (𝓞 F)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
      primeCoord P < Module.finrank ℚ F := by
    have hp0 : Ideal.under ℤ P ≠ ⊥ := Ideal.under_ne_bot (A := ℤ) hP0
    have hmax : (Ideal.under ℤ P).IsMaximal := Ideal.IsPrime.isMaximal (IsPrime.under ℤ P) hp0
    calc primeCoord P
        < (IsDedekindDomain.primesOverFinset (Ideal.under ℤ P) (𝓞 F)).toList.length := by
          exact List.idxOf_lt_length_iff.mpr
            (Finset.mem_toList.mpr (mem_primesOverFinset_under hP hP0))
      _ = (IsDedekindDomain.primesOverFinset (Ideal.under ℤ P) (𝓞 F)).card := Finset.length_toList _
      _ ≤ Module.finrank ℚ F := card_primesOverFinset_le_finrank hp0
  have under_eq_of_absNormUnder_eq {P Q : Ideal (𝓞 F)}
      (hr : absNormUnder P = absNormUnder Q) :
      Ideal.under ℤ P = Ideal.under ℤ Q := by
    have hr' : Ideal.absNorm (Ideal.under ℤ P) = Ideal.absNorm (Ideal.under ℤ Q) := hr
    rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ P),
      ← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ Q), hr']
  have prime_eq_of_absNormUnder_eq_of_primeCoord_eq {P Q : Ideal (𝓞 F)}
      (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
      (hr : absNormUnder P = absNormUnder Q) (hc : primeCoord P = primeCoord Q) : P = Q := by
    have hUeq : Ideal.under ℤ P = Ideal.under ℤ Q := under_eq_of_absNormUnder_eq hr
    set l := (IsDedekindDomain.primesOverFinset (Ideal.under ℤ P) (𝓞 F)).toList with hl
    have hPl : P ∈ l := Finset.mem_toList.mpr (mem_primesOverFinset_under hP hP0)
    have hQl : Q ∈ l := by
      rw [hl, hUeq]
      exact Finset.mem_toList.mpr (mem_primesOverFinset_under hQ hQ0)
    have hidx : l.idxOf P = l.idxOf Q := by
      have hP' : l.idxOf P = primeCoord P := rfl
      have hQ' : l.idxOf Q = primeCoord Q := by simpa only [primeCoord, hl, hUeq]
      rw [hP', hQ', hc]
    exact (List.idxOf_inj hPl).mp hidx
  have encodeIdeal_pos {I : Ideal (𝓞 F)}
      (i : Fin (Module.finrank ℚ F)) : 0 < encodeIdeal I i := by
    refine Finset.prod_pos fun P hP => ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hP
    have hPp : P.IsPrime := isPrime_of_prime (prime_of_normalized_factor P hP.1)
    have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP.1
    have := hPp
    have : NeZero P := ⟨hP0⟩
    exact pow_pos (by simpa [absNormUnder] using (Nat.absNorm_under_prime P).pos) _
  have prod_encodeIdeal_eq {I : Ideal (𝓞 F)} :
      ∏ i, encodeIdeal I i =
        ∏ P ∈ (normalizedFactors I).toFinset,
          (absNormUnder P) ^ ((normalizedFactors I).count P) := by
    have h_sum : ∏ i : Fin (Module.finrank ℚ F), encodeIdeal I i =
        ∏ P ∈ (normalizedFactors I).toFinset, ∏ i : Fin (Module.finrank ℚ F),
          if primeCoord P = i.val then
            (absNormUnder P) ^ ((normalizedFactors I).count P)
          else 1 := by
      rw [Finset.prod_comm, Finset.prod_congr rfl]
      unfold encodeIdeal
      simp +decide [Finset.prod_ite]
    rw [h_sum]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hPp : P.IsPrime :=
      isPrime_of_prime (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP))
    have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
    rw [Fintype.prod_eq_single ⟨primeCoord P, primeCoord_lt hPp hP0⟩]
    · simp
    · intro i hi
      have hcoord : primeCoord P ≠ i.val := by
        intro hval
        exact hi (Fin.ext hval.symm)
      simp [hcoord]
  have prod_encodeIdeal_le_absNorm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
      ∏ i, encodeIdeal I i ≤ Ideal.absNorm I := by
    rw [prod_encodeIdeal_eq]
    have h_prod_le : ∏ P ∈ (normalizedFactors I).toFinset,
        (Ideal.absNorm P) ^ ((normalizedFactors I).count P) ≤ Ideal.absNorm I := by
      have h_prod_le : ∏ P ∈ (normalizedFactors I).toFinset,
            (Ideal.absNorm P) ^ ((normalizedFactors I).count P)
          = Ideal.absNorm (∏ P ∈ (normalizedFactors I).toFinset,
            P ^ ((normalizedFactors I).count P)) := by
        simp only [map_prod, map_pow]
      have hI_eq : ∏ P ∈ (normalizedFactors I).toFinset,
          P ^ ((normalizedFactors I).count P) = I := by
        rw [← Finset.prod_multiset_count, Ideal.prod_normalizedFactors_eq_self hI]
      exact le_of_eq (h_prod_le.trans (by rw [hI_eq]))
    refine le_trans ?_ h_prod_le
    gcongr with Q hQ
    have hQ0 : Q ≠ ⊥ := ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hQ)
    exact Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hQ0))
      (by simpa [absNormUnder] using Int.absNorm_under_dvd_absNorm Q)
  have count_eq_padicValNat {I : Ideal (𝓞 F)} {P : Ideal (𝓞 F)}
      (hP : P.IsPrime) (hP0 : P ≠ ⊥) : (normalizedFactors I).count P =
        padicValNat (absNormUnder P)
          (encodeIdeal I ⟨primeCoord P, primeCoord_lt hP hP0⟩) := by
    classical
    have := hP
    have : NeZero P := ⟨hP0⟩
    have hpp : (absNormUnder P).Prime := by simpa [absNormUnder] using Nat.absNorm_under_prime P
    have hfact : ∀ Q ∈ (normalizedFactors I).toFinset.filter
        (fun Q => primeCoord Q = primeCoord P),
        (absNormUnder Q) ^ ((normalizedFactors I).count Q) ≠ 0 := by
      intro Q hQ
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hQ
      have hQp : Q.IsPrime := isPrime_of_prime (prime_of_normalized_factor Q hQ.1)
      have hQ0 : Q ≠ ⊥ := ne_zero_of_mem_normalizedFactors hQ.1
      have := hQp
      have : NeZero Q := ⟨hQ0⟩
      exact pow_ne_zero _ (by simpa [absNormUnder] using (Nat.absNorm_under_prime Q).pos.ne')
    rw [eq_comm, ← Nat.factorization_def _ hpp]
    simp only [encodeIdeal]
    rw [Nat.factorization_prod hfact]
    rw [Finset.sum_apply']
    rw [Finset.sum_eq_single P]
    · rw [hpp.factorization_pow, Finsupp.single_apply]
      simp
    · intro Q hQ hQP
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hQ
      have hQp : Q.IsPrime := isPrime_of_prime (prime_of_normalized_factor Q hQ.1)
      have hQ0 : Q ≠ ⊥ := ne_zero_of_mem_normalizedFactors hQ.1
      have hrb : absNormUnder Q ≠ absNormUnder P := fun h =>
        hQP (prime_eq_of_absNormUnder_eq_of_primeCoord_eq hQp hQ0 hP hP0 h hQ.2)
      have := hQp
      have : NeZero Q := ⟨hQ0⟩
      have hQbelow : (absNormUnder Q).Prime := by
        simpa [absNormUnder] using Nat.absNorm_under_prime Q
      rw [hQbelow.factorization_pow, Finsupp.single_apply]
      simp [hrb]
    · intro hPnot
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hPnot
      rw [not_and] at hPnot
      have hPmem : P ∉ normalizedFactors I := fun hmem => (hPnot hmem) rfl
      rw [Multiset.count_eq_zero_of_notMem hPmem]
      simp
  have encodeIdeal_injOn :
      Set.InjOn (encodeIdeal) {I : Ideal (𝓞 F) | I ≠ ⊥} := by
    intro I hI J hJ h_eq
    have hcount : ∀ {P : Ideal (𝓞 F)}, P.IsPrime → P ≠ ⊥ →
        (normalizedFactors I).count P = (normalizedFactors J).count P := by
      intro P hPp hP0
      rw [count_eq_padicValNat hPp hP0, count_eq_padicValNat hPp hP0, h_eq]
    have hms : normalizedFactors I = normalizedFactors J := by
      refine Multiset.ext.mpr fun P => ?_
      by_cases hmem : P ∈ normalizedFactors I ∨ P ∈ normalizedFactors J
      · obtain hP | hP := hmem
        · have hPp : P.IsPrime := isPrime_of_prime (prime_of_normalized_factor P hP)
          have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
          exact hcount hPp hP0
        · have hPp : P.IsPrime := isPrime_of_prime (prime_of_normalized_factor P hP)
          have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
          exact hcount hPp hP0
      · rw [not_or] at hmem
        rw [Multiset.count_eq_zero_of_notMem hmem.1, Multiset.count_eq_zero_of_notMem hmem.2]
    rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Ideal.prod_normalizedFactors_eq_self hJ, hms]
  refine Set.ncard_le_ncard_of_injOn (encodeIdeal) ?_ ?_ (prodLeTuples_finite _ _)
  · rintro I ⟨hI0, hIX⟩
    refine ⟨fun i => encodeIdeal_pos i, ?_⟩
    calc (∏ i, (encodeIdeal I i : ℝ))
        = ((∏ i, encodeIdeal I i : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast prod_encodeIdeal_le_absNorm hI0
      _ ≤ X := hIX
  · intro I hI J hJ h
    exact encodeIdeal_injOn hI.1 hJ.1 h

end SawinIdeal

open scoped NumberField nonZeroDivisors
namespace SawinIdeal
open Finset NumberField NumberField.InfinitePlace NumberField.Units Module Real

private lemma tuples_one (Y : ℝ) : (({d : Fin 1 → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ Y})).ncard ≤ ⌊Y⌋₊ := by
  have h : (({d : Fin 1 → ℕ | (∀ i, 0 < d i) ∧ (∏ i, (d i : ℝ)) ≤ Y})).ncard ≤ (Finset.Icc 1 ⌊Y⌋₊ : Finset ℕ).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun d : Fin 1 → ℕ => d 0)
    · intro d hd
      obtain ⟨hpos,hprod⟩ := hd
      exact Finset.mem_Icc.mpr ⟨hpos 0,Nat.le_floor (by simpa using hprod)⟩
    · intro a _ b _ h; funext i; simpa [Subsingleton.elim i 0] using h
  simpa using h

lemma quadratic_ideal_count (K : Type*) [Field K] [NumberField K] (deg : finrank ℚ K = 2)
    (X : ℝ) (hX : 0 ≤ X) :
    (({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I:ℝ) ≤ X}.ncard : ℝ)) ≤
      X * ∑ j ∈ range ⌊X⌋₊, ((j:ℝ)+1)⁻¹ := by
  have he := ideal_ncard_le_prodLeTuples_ncard K (X:=X)
  rw [deg] at he
  have hsum := he.trans ((prodLeTuples_succ_ncard_le 1 X).trans
    (sum_le_sum (fun j _ => tuples_one (X/j))))
  calc
    _ ≤ ((∑ j ∈ Icc 1 ⌊X⌋₊, ⌊X/(j:ℝ)⌋₊ : ℕ):ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ j ∈ Icc 1 ⌊X⌋₊, X/(j:ℝ) := by
      push_cast
      exact sum_le_sum (fun i _ => Nat.floor_le (by positivity))
    _ = _ := by
      rw [mul_sum]
      simpa only [Nat.cast_add_one,div_eq_mul_inv,zero_add,Finset.Ico_add_one_right_eq_Icc,Finset.range_eq_Ico] using
        (Finset.sum_Ico_add' (fun j : ℕ => X*(j:ℝ)⁻¹) 0 ⌊X⌋₊ (c:=1)).symm

lemma imaginary_class_bound (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (deg : finrank ℚ K = 2) :
    let D := |(discr K:ℝ)|
    (classNumber K:ℝ) ≤ (2*sqrt D/π) * log D := by
  let D := |(discr K:ℝ)|
  let M := 2*sqrt D/π
  have hD : 3 ≤ D := by
    have h := abs_discr_gt_two (K:=K) (by omega : 1 < finrank ℚ K)
    have h3 : (3:ℤ) ≤ |discr K| := by omega
    dsimp [D]; exact_mod_cast h3
  have hC : nrComplexPlaces K = 1 := by have := IsTotallyComplex.finrank K; omega
  have hp := Real.pi_pos
  have hs : 0 ≤ sqrt D := sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMle : M ≤ sqrt D := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hs,hs]
  have hlog : 1 ≤ log D := (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hD)
  have repr (C : ClassGroup (𝓞 K)) : ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I=C ∧ (Ideal.absNorm (I:Ideal (𝓞 K)):ℝ) ≤ M := by
    obtain ⟨I,hI,hb⟩ := exists_ideal_in_class_of_norm_le (K:=K) C
    refine ⟨I,hI,?_⟩
    rw [deg,hC] at hb
    dsimp [M,D]
    norm_num at hb
    convert hb using 1; ring
  choose g hg hbound using repr
  let S := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I:ℝ) ≤ M}
  have hfin : S.Finite := by
    apply Set.Finite.subset (Ideal.finite_setOfPred_absNorm_le ⌊M⌋₊)
    intro I hI
    exact Nat.le_floor hI.2
  have hcard := Set.ncard_le_ncard_of_injOn (s:=Set.univ) (t:=S)
    (fun C : ClassGroup (𝓞 K) => (g C : Ideal (𝓞 K)))
    (fun C _ => ⟨nonZeroDivisors.coe_ne_zero (g C),hbound C⟩)
    (fun a _ b _ hab => by rw [← hg a,← hg b,Subtype.ext hab]) hfin
  have hnat : classNumber K ≤ S.ncard := by simpa [classNumber] using hcard
  have hm := quadratic_ideal_count K deg M hM
  have hhar : (∑ j ∈ range ⌊M⌋₊, ((j:ℝ)+1)⁻¹) ≤ log D := by
    by_cases h : ⌊M⌋₊ ≤ 1
    · interval_cases k : ⌊M⌋₊ <;> simp <;> linarith
    · have hm2 : 2 ≤ M := by
        have : (2:ℕ) ≤ ⌊M⌋₊ := by omega
        exact (by exact_mod_cast this : (2:ℝ) ≤ ⌊M⌋₊).trans (Nat.floor_le hM)
      have hs3 : 3 ≤ sqrt D := by
        have hh := (le_div_iff₀ hp).mp hm2
        linarith [Real.pi_gt_three]
      apply (SawinDirichlet.harmonic_log _).trans (Real.log_le_log (by positivity) ?_)
      nlinarith [sq_sqrt (show 0 ≤ D by linarith), Nat.floor_le hM,
        mul_nonneg (show 0 ≤ sqrt D-3 by linarith) (show 0 ≤ sqrt D by positivity)]
  exact (show (classNumber K:ℝ) ≤ (S.ncard:ℝ) by exact_mod_cast hnat).trans
    (hm.trans (mul_le_mul_of_nonneg_left hhar hM))

end SawinIdeal

namespace SawinIdeal
open NumberField InfinitePlace Units Module Real Filter
open scoped NumberField Topology

theorem quadratic_residue (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (hd : finrank ℚ (maximalRealSubfield K) = 1) :
    let F := maximalRealSubfield K
    dedekindZeta_residue K ≤ dedekindZeta_residue F * (2 * log (|(discr K:ℝ)|/|(discr F:ℝ)|)) := by
  let F := maximalRealSubfield K
  change dedekindZeta_residue K ≤ dedekindZeta_residue F * _
  change finrank ℚ F = 1 at hd
  have deg : finrank ℚ K = 2 := by
    rw [← finrank_mul_finrank ℚ F K,hd,Algebra.IsQuadraticExtension.finrank_eq_two F K,one_mul]
  have nr : nrRealPlaces F = 1 := (IsTotallyReal.finrank F).symm.trans hd
  have nc : nrComplexPlaces K = 1 := by have := IsTotallyComplex.finrank K; omega
  have rank0 : Units.rank K = 0 := by
    simp [Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,nc]
  let equiv : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofBijective (Algebra.ofId ℚ F)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  have discF : discr F = 1 := (discr_eq_discr_of_algEquiv ℚ equiv).symm.trans Rat.numberField_discr
  have rF := regulator_pos F
  have rK := regulator_pos K
  have rle : regulator K ≤ regulator F := by
    have h := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K
    change regulator K / regulator F = _ at h
    rcases IsCMField.indexRealUnits_eq_one_or_two K with hu|hu <;> rw [hu,rank0] at h <;>
      norm_num at h <;> have hh := (div_le_iff₀ rF).mp h.le <;> linarith
  have twF : torsionOrder F = 2 := torsionOrder_eq_two_of_odd_finrank (K:=F) (by rw [hd]; decide)
  have twK : 2 ≤ torsionOrder K :=
    Nat.le_of_dvd (torsionOrder_pos K) (even_iff_two_dvd.mp (even_torsionOrder K))
  have minK : (2:ℝ) ≤ torsionOrder K := by exact_mod_cast twK
  have hclass : (1:ℝ) ≤ classNumber F := by exact_mod_cast (classNumber_pos F)
  have Fform : dedekindZeta_residue F = regulator F * classNumber F := by
    rw [dedekindZeta_residue_def,nr,IsTotallyReal.nrComplexPlaces_eq_zero,twF,discF]
    push_cast
    norm_num; ring
  let D := |(discr K:ℝ)|
  have hs : 0 < sqrt D := sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hD : 1 ≤ D := by
    dsimp [D]
    have h := abs_discr_gt_two (K:=K) (by omega : 1 < finrank ℚ K)
    exact_mod_cast (show (1:ℤ) ≤ |discr K| by omega)
  have hlog := Real.log_nonneg hD
  have hnum := imaginary_class_bound K deg
  change (classNumber K:ℝ) ≤ (2*sqrt D/π)*log D at hnum
  have Kform : dedekindZeta_residue K = (2*π*regulator K*classNumber K)/((torsionOrder K:ℝ)*sqrt D) := by
    simp [dedekindZeta_residue_def,IsTotallyComplex.nrRealPlaces_eq_zero,nc,D]
  change dedekindZeta_residue K ≤ dedekindZeta_residue F * (2*log (D/|(discr F:ℝ)|))
  rw [discF]
  simp only [Int.cast_one,abs_one,div_one]
  rw [Kform,Fform]
  apply (div_le_iff₀ (mul_pos (by linarith) hs)).mpr
  calc
    _ ≤ 2*π*regulator F*((2*sqrt D/π)*log D) := by gcongr
    _ = regulator F*(2*log D)*(2*sqrt D) := by field_simp
    _ ≤ _ := by
      have hh : regulator F ≤ regulator F*(classNumber F:ℝ) :=
        le_mul_of_one_le_right rF.le hclass
      gcongr

theorem quadratic_near_one (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (hd : finrank ℚ (maximalRealSubfield K) = 1) (ε : ℝ) (hε : 0 < ε) :
    let F := maximalRealSubfield K
    ∀ᶠ s : ℝ in 𝓝[>] 1, ‖dedekindZeta K s‖ ≤ ‖dedekindZeta F s‖ *
      (2 * log (|(discr K:ℝ)|/|(discr F:ℝ)|) + ε) := by
  let F := maximalRealSubfield K
  let C := 2 * log (|(discr K:ℝ)|/|(discr F:ℝ)|)
  have hk := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hf := tendsto_sub_one_mul_dedekindZeta_nhdsGT F
  have h := hk.norm.div hf.norm (by simp [dedekindZeta_residue_ne_zero])
  have hl : dedekindZeta_residue K / dedekindZeta_residue F ≤ C :=
    (div_le_iff₀ (dedekindZeta_residue_pos F)).mpr (by simpa [mul_comm,F,C] using quadratic_residue K hd)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos _)] at h
  have hev := h.eventually_lt_const (lt_of_le_of_lt hl (lt_add_of_pos_right C hε))
  have hn := hf.eventually_ne (show ((dedekindZeta_residue F:ℝ):ℂ) ≠ 0 by exact_mod_cast dedekindZeta_residue_ne_zero F)
  filter_upwards [hev,hn,self_mem_nhdsWithin] with s hh hz hs
  change 1 < s at hs
  have hp : (s:ℂ)-1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hs.ne')
  simp only [norm_mul] at hh
  have hq : dedekindZeta F s ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hfpos := norm_pos_iff.mpr hq
  have hdiff := norm_pos_iff.mpr hp
  change ‖(s:ℂ)-1‖*‖dedekindZeta K s‖ / (‖(s:ℂ)-1‖*‖dedekindZeta F s‖) < C+ε at hh
  rw [mul_div_mul_left _ _ hdiff.ne'] at hh
  exact (by simpa [F,C,mul_comm] using ((div_lt_iff₀ hfpos).mp hh).le : _)

end SawinIdeal

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3

open NumberField Module Real Finset Filter
open scoped NumberField Topology

/-- For an abelian CM field of real degree at least two, identify the relative zeta
factors and the product of their conductors. The conductor is written as m + 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    2 ≤ d → IsAbelianGalois ℚ K →
      ∃ (m : Fin d → ℕ) (χ : (i : Fin d) → DirichletCharacter ℂ (m i + 2)),
        (∀ i, χ i ≠ 1) ∧
        (∏ i, ((m i + 2 : ℕ) : ℝ)) = |(discr K : ℝ)| / |(discr F : ℝ)| ∧
        ∀ᶠ s : ℝ in 𝓝[>] 1, dedekindZeta K s = dedekindZeta F s * ∏ i, (χ i).LFunction s

/-- The remaining analytic inequality for nonabelian CM fields of real degree at least two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    let d := finrank ℚ F
    2 ≤ d → ¬ IsAbelianGalois ℚ K →
      dedekindZeta_residue K ≤ dedekindZeta_residue F *
        (2 * (exp 1 * log (|(discr K : ℝ)| / |(discr F : ℝ)|) / (2 * (d : ℝ))) ^ d)

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1.H2 := by
  intro hab hnon K _ _ _
  let F := maximalRealSubfield K
  let d := finrank ℚ F
  let Δ := |(discr K : ℝ)| / |(discr F : ℝ)|
  change dedekindZeta_residue K ≤ dedekindZeta_residue F * (2 * (exp 1 * log Δ / (2 * (d : ℝ))) ^ d)
  have hd : 0 < d := finrank_pos
  by_cases hone : d = 1
  · have h := SawinIdeal.quadratic_residue K hone
    change dedekindZeta_residue K ≤ dedekindZeta_residue F * (2 * log Δ) at h
    have hl : 0 ≤ log Δ := by
      by_contra! hn
      have hneg := mul_neg_of_pos_of_neg (dedekindZeta_residue_pos F) (show 2 * log Δ < 0 by linarith)
      linarith [dedekindZeta_residue_pos K]
    rw [hone]
    simp only [Nat.cast_one, mul_one, pow_one]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (dedekindZeta_residue_pos F).le
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le hl]
  · have hd2 : 2 ≤ d := by omega
    by_cases ha : IsAbelianGalois ℚ K
    · obtain ⟨m, χ, hχ, hprod, hfac⟩ := hab K hd2 ha
      have h := SawinDirichlet.residue_of_dirichlet_factorization K F hd (fun i => m i + 2)
        (fun i => by omega) χ hχ hfac hprod
      change dedekindZeta_residue K ≤ dedekindZeta_residue F * (log Δ / (d : ℝ)) ^ d at h
      have hΔ : 1 ≤ Δ := by
        change (∏ i, ((m i + 2 : ℕ) : ℝ)) = Δ at hprod
        rw [← hprod]
        exact Finset.one_le_prod (fun i _ => by exact_mod_cast (show 1 ≤ m i + 2 by omega))
      have hl := Real.log_nonneg hΔ
      have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
      have hbase : 0 ≤ log Δ / (d : ℝ) := div_nonneg hl hdR.le
      have hc : log Δ / (d : ℝ) ≤ exp 1 * log Δ / (2 * (d : ℝ)) := by
        calc
          log Δ / (d : ℝ) = 2 * (log Δ / (d : ℝ)) / 2 := by ring
          _ ≤ exp 1 * (log Δ / (d : ℝ)) / 2 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le hbase) (by norm_num)
          _ = exp 1 * log Δ / (2 * (d : ℝ)) := by ring
      have hp := pow_le_pow_left₀ hbase hc d
      have hn := pow_nonneg (hbase.trans hc) d
      exact h.trans (mul_le_mul_of_nonneg_left (hp.trans (by linarith)) (dedekindZeta_residue_pos F).le)
    · exact hnon K hd2 ha

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3
