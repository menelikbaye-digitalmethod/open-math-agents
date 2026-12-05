import OMAStatements.S_mo_135623

open OMA.S_mo_135623
open scoped BigOperators Topology
open Filter

namespace NearbyPolynomialZeros

open Polynomial

lemma exists_eval_ne_zero {d : ℕ} (f : NonzeroPolynomials d) :
    ∃ w, evaluate f w ≠ 0 := by
  classical
  let expn (a : Exponents d) : Bool →₀ ℕ :=
    Finsupp.single false (a.val.1 : ℕ) + Finsupp.single true (a.val.2 : ℕ)
  have expn_inj : Function.Injective expn := by
    intro a b e
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (by simpa [expn] using DFunLike.congr_fun e false)
    · exact Fin.ext (by simpa [expn] using DFunLike.congr_fun e true)
  let q : MvPolynomial Bool ℂ := ∑ a : Exponents d, MvPolynomial.monomial (expn a) (f.val a)
  by_contra! h
  have hq : q = 0 := by
    apply MvPolynomial.funext
    intro v
    have h' := h (v false, v true)
    simp only [evaluate] at h'
    simpa [q, MvPolynomial.eval_monomial, expn, Finsupp.prod_add_index,
      pow_add, mul_assoc] using h'
  apply f.property
  funext a
  have ha := congrArg (MvPolynomial.coeff (expn a)) hq
  simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, expn_inj.eq_iff] using ha

lemma eval_bound_of_no_roots (q : ℂ[X]) {d : ℕ} (hd : q.natDegree ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hq : ∀ t : ℂ, ‖t‖ < δ → q.eval t ≠ 0) :
    ‖q.eval 1‖ ≤ (1 + 1 / δ) ^ d * ‖q.eval 0‖ := by
  let K : ℝ := 1 + 1 / δ
  have hK : 1 ≤ K := by exact le_add_of_nonneg_right (by positivity)
  have factor (t : ℂ) (ht : δ ≤ ‖t‖) : ‖1 - t‖ ≤ K * ‖0 - t‖ := by
    simp only [zero_sub, norm_neg]
    calc
      ‖1 - t‖ ≤ 1 + ‖t‖ := by simpa using norm_sub_le (1 : ℂ) t
      _ ≤ K * ‖t‖ := by
        have he : 1 ≤ ‖t‖ / δ := (le_div_iff₀ hδ).mpr (by simpa)
        dsimp [K]
        rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
        linarith
  have prod_bound (s : Multiset ℂ) (hs : ∀ t ∈ s, δ ≤ ‖t‖) :
      ‖(s.map (1 - ·)).prod‖ ≤ K ^ s.card * ‖(s.map (0 - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      have hr := factor r (hs r (by simp))
      have hm := ih (fun t ht ↦ hs t (Multiset.mem_cons_of_mem ht))
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul]
      calc
        _ ≤ (K * ‖0 - r‖) * (K ^ s.card * ‖(s.map (0 - ·)).prod‖) :=
          mul_le_mul hr hm (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hsplit := IsAlgClosed.splits q
  have hb := prod_bound q.roots (fun t ht ↦
    le_of_not_gt (fun hlt ↦ hq t hlt (Polynomial.isRoot_of_mem_roots ht)))
  have hdeg : q.roots.card ≤ d := hsplit.natDegree_eq_card_roots ▸ hd
  rw [hsplit.eval_eq_prod_roots 1, hsplit.eval_eq_prod_roots 0, norm_mul, norm_mul]
  calc
    _ ≤ ‖q.leadingCoeff‖ * (K ^ q.roots.card * ‖(q.roots.map (0 - ·)).prod‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = K ^ q.roots.card * (‖q.leadingCoeff‖ * ‖(q.roots.map (0 - ·)).prod‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hdeg) (by positivity)

noncomputable def linePolynomial {d : ℕ} (f : NonzeroPolynomials d) (z v : ℂ × ℂ) : ℂ[X] :=
  ∑ a : Exponents d, C (f.val a) * (C z.1 + X * C v.1) ^ (a.val.1 : ℕ) *
    (C z.2 + X * C v.2) ^ (a.val.2 : ℕ)

lemma eval_line {d : ℕ} (f : NonzeroPolynomials d) (z v : ℂ × ℂ) (t : ℂ) :
    (linePolynomial f z v).eval t = evaluate f (z + t • v) := by
  simp [linePolynomial, evaluate, Polynomial.eval_finsetSum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_comm t]

lemma degree_line {d : ℕ} (f : NonzeroPolynomials d) (z v : ℂ × ℂ) :
    (linePolynomial f z v).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  have affine (x y : ℂ) : (C x + X * C y).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))
  have h₁ := Polynomial.natDegree_pow_le_of_le (a.val.1 : ℕ) (affine z.1 v.1)
  have h₂ := Polynomial.natDegree_pow_le_of_le (a.val.2 : ℕ) (affine z.2 v.2)
  refine (Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le (m := 0) (by simp) h₁) h₂).trans ?_
  simpa using a.property

lemma continuous_eval {d : ℕ} :
    Continuous (fun p : NonzeroPolynomials d × (ℂ × ℂ) ↦ evaluate p.1 p.2) := by
  unfold evaluate
  exact continuous_finsetSum _ fun a _ ↦
    (((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_fst.comp continuous_snd).pow _)).mul ((continuous_snd.comp continuous_snd).pow _)

lemma stable {d : ℕ} : StableZeros d := by
  intro f z hz ε hε
  obtain ⟨w, hw⟩ := exists_eval_ne_zero f
  let v := w - z
  let δ : ℝ := ε / (1 + ‖v‖)
  have hv : 0 < 1 + ‖v‖ := by positivity
  have hδ : 0 < δ := div_pos hε hv
  let K : ℝ := (1 + 1 / δ) ^ d
  have hnear : ∀ᶠ g in 𝓝 f, K * ‖evaluate g z‖ < ‖evaluate g w‖ := by
    have ce (u : ℂ × ℂ) : Continuous (fun g : NonzeroPolynomials d ↦ evaluate g u) :=
      continuous_eval.comp (continuous_id.prodMk continuous_const)
    apply IsOpen.mem_nhds (isOpen_lt (continuous_const.mul (ce z).norm) (ce w).norm)
    simp [hz, norm_pos_iff.mpr hw]
  filter_upwards [hnear] with g hg
  by_contra! hn
  let q := linePolynomial g z v
  have hzero (t : ℂ) (ht : ‖t‖ < δ) : q.eval t ≠ 0 := by
    rw [eval_line]
    apply hn
    have hd : dist (z + t • v) z = ‖t‖ * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [hd]
    have hh : ‖t‖ * (1 + ‖v‖) < ε := (lt_div_iff₀ hv).mp ht
    nlinarith only [norm_nonneg t, hh]
  have hb := eval_bound_of_no_roots q (degree_line g z v) hδ hzero
  change ‖(linePolynomial g z v).eval 1‖ ≤ K * ‖(linePolynomial g z v).eval 0‖ at hb
  rw [eval_line, eval_line] at hb
  exact (not_le_of_gt hg) (by simpa [v, add_comm z] using hb)

end NearbyPolynomialZeros

open NearbyPolynomialZeros

theorem OMA.solution : type_of% @OMA.S_mo_135623.main := by
  intro d
  refine ⟨stable, ?_⟩
  intro S hS
  apply Set.Subset.antisymm
  · apply closure_minimal
    · intro p hp
      exact ⟨Set.mem_univ _, hp.2⟩
    · simp only [ZeroLocus, Set.mem_univ, true_and]
      exact (isClosed_singleton (x := (0 : ℂ))).preimage continuous_eval
  · rintro ⟨f, z⟩ hf
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hg₀ := (stable f z hf.2 ε hε).and (Metric.ball_mem_nhds f hε)
    obtain ⟨g, hg, hgS⟩ := mem_closure_iff_nhds.mp (hS f) _ hg₀
    obtain ⟨⟨w, hw, he⟩, hfg⟩ := hg
    exact ⟨(g, w), ⟨hgS, he⟩, by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Metric.mem_ball, dist_comm] using hfg, by rwa [dist_comm]⟩⟩
