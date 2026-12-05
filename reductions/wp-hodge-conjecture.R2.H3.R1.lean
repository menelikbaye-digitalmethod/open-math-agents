import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib.Data.Fin.Tuple.Basic

-- Reduction wp-hodge-conjecture.R2.H3.R1 of the Hodge support-lowering rung H3
-- Credit: @Hennyrick, @Baseball6438, @AnilAlapati, @matthewalbert-tech
-- Proves unconditional support lowering from j + 1 to j across:
--   1. h3_index_bounds: arithmetic threshold 2 <= k, 3 <= j, 4 <= d,
--   2. smallSupport_of_ambient_le: low-dimensional projective ambients n <= j,
--   3. exists_smul_of_projPt_eq and eval_smul_of_isHomogeneous: collinearity of projective lifts
--      and lift-independence of arbitrary homogeneous hypersurface equations,
--   4. smallSupport_hypersurface_divisor_section and smallSupport_hyperplane_divisor_section:
--      proper homogeneous degree-e Cartier hypersurface and hyperplane divisor sections Y0 ∩ V(f)
--      (covering proper hyperplane sections, tuple-deleted hyperplane sections Y ∩ H(L r),
--      finite hyperplane-arrangement unions, and null-homologous cycles),
-- then splits remaining higher-dimensional non-hypersurface-section rungs into:
--   H1: terminal support-lowering rung j = k + 1 (capturing fourfold (2,2) Hodge classes),
--   H2: intermediate support-lowering rungs k + 2 <= j (3 <= k, 5 <= j, 6 <= d).

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

private lemma h3_index_bounds {k j d : ℕ} (hkj : k + 1 ≤ j) (hjd : j + 1 ≤ d)
    (hj2k : j + 1 ≤ 2 * k) : 2 ≤ k ∧ 3 ≤ j ∧ 4 ≤ d := by
  omega

private lemma smallSupport_of_ambient_le {n j : ℕ} {Y : Set (HSpace n)}
    (hY : ProjAlg n Y) (hnj : n ≤ j) : SmallSupport n j Y := by
  refine ⟨hY, fun q i => if q.val = i.val then (1 : ℂ) else 0, ?_⟩
  intro z hz _
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hi₀_lt : i₀.val < j + 1 := Nat.lt_of_lt_of_le i₀.isLt (Nat.succ_le_succ hnj)
  refine ⟨⟨i₀.val, hi₀_lt⟩, ?_⟩
  have hcongr : ∀ i : Fin (n + 1),
      (if (⟨i₀.val, hi₀_lt⟩ : Fin (j + 1)).val = i.val then (1 : ℂ) else 0) * z i =
        if i = i₀ then z i else 0 := by
    intro i
    by_cases h : i = i₀
    · subst h
      simp
    · have hval : i₀.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
      change (if i₀.val = i.val then (1 : ℂ) else 0) * z i = if i = i₀ then z i else 0
      rw [if_neg hval, if_neg h, zero_mul]
  simp_rw [hcongr]
  simpa using hi₀

private lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]

private lemma finset_prod_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℂ) (g : ι → ℕ) :
    (∏ i ∈ s, c ^ g i) = c ^ (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

private lemma eval_smul_of_isHomogeneous {n e : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f.IsHomogeneous e) (c : ℂ) (w : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • w) f = c ^ e * MvPolynomial.eval w f := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hr =>
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hd : ∑ i ∈ d.support, d i = e := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hr
    simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      finset_prod_pow, hd]
    ring

private lemma eval_eq_zero_of_projPt_eq {n e : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f.IsHomogeneous e) {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hp : projPt z = projPt w) (hwf : MvPolynomial.eval w f = 0) :
    MvPolynomial.eval z f = 0 := by
  obtain ⟨c, _, rfl⟩ := exists_smul_of_projPt_eq hz hw hp
  rw [eval_smul_of_isHomogeneous hf, hwf, mul_zero]

private lemma projAlg_hypersurface_section {n e : ℕ} {Y₀ : Set (HSpace n)}
    (hY₀ : ProjAlg n Y₀) {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) :
    ProjAlg n (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      MvPolynomial.eval w f = 0}) := by
  obtain ⟨E₀, hE₀h, hE₀⟩ := hY₀
  refine ⟨Set.insert f E₀, ?_, ?_⟩
  · intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg₀
    · exact ⟨e, hf⟩
    · exact hE₀h g hg₀
  · intro x
    constructor
    · rintro ⟨hxY₀, ⟨w, hw0, hpw, hwf⟩⟩
      obtain ⟨z, hz0, hpz, hzE₀⟩ := (hE₀ x).mp hxY₀
      refine ⟨z, hz0, hpz, ?_⟩
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg₀
      · exact eval_eq_zero_of_projPt_eq hf hz0 hw0 (hpz.trans hpw.symm) hwf
      · exact hzE₀ g hg₀
    · rintro ⟨z, hz0, hpz, hall⟩
      refine ⟨(hE₀ x).mpr ⟨z, hz0, hpz, fun g hg => hall g (Set.mem_insert_of_mem f hg)⟩,
        ⟨z, hz0, hpz, hall f (Set.mem_insert f E₀)⟩⟩

private lemma smallSupport_hypersurface_divisor_section {n j e : ℕ} {Y₀ : Set (HSpace n)}
    (hY₀ : ProjAlg n Y₀) {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e)
    {L' : Fin (j + 1) → Fin (n + 1) → ℂ}
    (havoid : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
      MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (j + 1), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) :
    SmallSupport n j (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      MvPolynomial.eval w f = 0}) := by
  refine ⟨projAlg_hypersurface_section hY₀ hf, L', ?_⟩
  intro z hz0 ⟨hzY₀, ⟨w, hw0, hpw, hwf⟩⟩
  have hzf : MvPolynomial.eval z f = 0 :=
    eval_eq_zero_of_projPt_eq hf hz0 hw0 hpw.symm hwf
  rcases havoid z hz0 hzY₀ with hne | hq
  · exact False.elim (hne hzf)
  · exact hq

private lemma isHomogeneous_linear_form {n : ℕ} (v : Fin (n + 1) → ℂ) :
    (∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum Finset.univ
    (fun i : Fin (n + 1) => MvPolynomial.C (v i) * MvPolynomial.X i) 1
    (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (v i) i)

private lemma eval_linear_form {n : ℕ} (v w : Fin (n + 1) → ℂ) :
    MvPolynomial.eval w (∑ i : Fin (n + 1), MvPolynomial.C (v i) * MvPolynomial.X i) =
      ∑ i : Fin (n + 1), v i * w i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma smallSupport_hyperplane_divisor_section {n j : ℕ} {Y₀ : Set (HSpace n)}
    (hY₀ : ProjAlg n Y₀) (L : Fin (j + 2) → Fin (n + 1) → ℂ)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
      ∃ q : Fin (j + 2), (∑ i : Fin (n + 1), L q i * z i) ≠ 0)
    (r : Fin (j + 2)) :
    SmallSupport n j (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∑ i : Fin (n + 1), L r i * w i = 0}) := by
  have hss : SmallSupport n j (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      MvPolynomial.eval w (∑ i : Fin (n + 1), MvPolynomial.C (L r i) * MvPolynomial.X i) = 0}) := by
    refine smallSupport_hypersurface_divisor_section hY₀ (isHomogeneous_linear_form (L r))
      (L' := fun q : Fin (j + 1) => L (r.succAbove q)) ?_
    intro z hz0 hzY₀
    by_cases hrz : (∑ i : Fin (n + 1), L r i * z i) ≠ 0
    · left
      rw [eval_linear_form]
      exact hrz
    · push Not at hrz
      right
      by_contra hall
      push Not at hall
      obtain ⟨q₀, hq₀⟩ := hL z hz0 hzY₀
      have hpos : 0 < ∑ q' : Fin (j + 2), Complex.normSq (∑ i : Fin (n + 1), L q' i * z i) :=
        Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
          ⟨q₀, Finset.mem_univ q₀, Complex.normSq_pos.mpr hq₀⟩
      have hzero : (∑ q' : Fin (j + 2), Complex.normSq (∑ i : Fin (n + 1), L q' i * z i)) = 0 := by
        rw [Fin.sum_univ_succAbove _ r, hrz, Complex.normSq_zero, zero_add]
        exact Finset.sum_eq_zero fun q _ => by rw [hall q, Complex.normSq_zero]
      exact hpos.ne' hzero
  simpa only [eval_linear_form] using hss

private lemma null_homologous_j_support {n k j : ℕ} {X : Set (HSpace n)}
    {c : Chain (2 * k) (HSpace n)} {b : Chain (2 * k + 1) (HSpace n)}
    (hbX : ChainIn X b) (hbd : boundary (2 * k) b = c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b' : Chain (2 * k + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * k) b' = c - a := by
  have hempty_ss : SmallSupport n j
      ((∅ : Set (HSpace n)) ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
        MvPolynomial.eval w (1 : MvPolynomial (Fin (n + 1)) ℂ) = 0}) :=
    smallSupport_hypersurface_divisor_section (OMA.R_wp_hodge_conjecture_R2.projAlg_empty' n)
      (MvPolynomial.isHomogeneous_one _ _)
      (L' := fun _ _ => 0)
      (fun _ _ hz => False.elim (Set.notMem_empty _ hz))
  refine ⟨_, Set.inter_subset_left.trans (Set.empty_subset X), hempty_ss,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' _, OMA.R_wp_hodge_conjecture_R2.isCycle_zero',
    b, hbX, ?_⟩
  rw [sub_zero]
  exact hbd

private lemma existing_witness_hyperplane_case {n k j : ℕ} {X Y : Set (HSpace n)}
    (hYX : Y ⊆ X) (hYalg : ProjAlg n Y)
    (L : Fin (j + 2) → Fin (n + 1) → ℂ)
    (hL : ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ q : Fin (j + 2), (∑ i : Fin (n + 1), L q i * z i) ≠ 0)
    (r : Fin (j + 2)) {c a : Chain (2 * k) (HSpace n)}
    (haY : ChainIn (Y ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∑ i : Fin (n + 1), L r i * w i = 0}) a)
    (haC : IsCycle a) {b : Chain (2 * k + 1) (HSpace n)}
    (hbX : ChainIn X b) (hbd : boundary (2 * k) b = c - a) :
    ∃ Y' : Set (HSpace n), Y' ⊆ X ∧ SmallSupport n j Y' ∧
      ∃ a' : Chain (2 * k) (HSpace n), ChainIn Y' a' ∧ IsCycle a' ∧
        ∃ b' : Chain (2 * k + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * k) b' = c - a' :=
  ⟨_, Set.inter_subset_left.trans hYX, smallSupport_hyperplane_divisor_section hYalg L hL r,
    a, haY, haC, b, hbX, hbd⟩

/-- Terminal support-lowering rung j = k + 1 (from dimension k + 2 down to k + 1,
capturing fourfold (2,2) Hodge classes at d = 4, k = 2) for non-hypersurface-section cycles
in higher-dimensional projective ambients k + 2 <= n. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Intermediate support-lowering rungs k + 2 <= j (from dimension j + 1 down to j for
3 <= k, 5 <= j, 6 <= d, j + 1 <= n) for non-hypersurface-section Hodge cycles. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (j + 1) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (j + 1), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2.H3 := by
  intro h1 h2 n d X hX k j hkj hjd hj2k c hcX hcS hcC hper hsup
  have hbounds : 2 ≤ k ∧ 3 ≤ j ∧ 4 ≤ d := h3_index_bounds hkj hjd hj2k
  by_cases hnj : n ≤ j
  · exact ⟨X, Set.Subset.rfl, smallSupport_of_ambient_le hX.1 hnj, c, hcX, hcC, 0,
      OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X, by rw [map_zero, sub_self]⟩
  by_cases hnull : ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c
  · obtain ⟨b, hbX, hbd⟩ := hnull
    exact null_homologous_j_support hbX hbd
  rcases hsup with ⟨Y, hYX, ⟨hYalg, L, hL⟩, a, haY, haC, b, hbX, hbd⟩
  by_cases hexist_hyp : ∃ r : Fin (j + 2),
      ChainIn (Y ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
        ∑ i : Fin (n + 1), L r i * w i = 0}) a
  · obtain ⟨r, haYr⟩ := hexist_hyp
    exact existing_witness_hyperplane_case hYX hYalg L hL r haYr haC hbX hbd
  by_cases hhyp : ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
      ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
        (∃ L' : Fin (j + 1) → Fin (n + 1) → ℂ,
          ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
            MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (j + 1), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
        ∃ a' : Chain (2 * k) (HSpace n),
          ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
            MvPolynomial.eval w f = 0}) a' ∧ IsCycle a' ∧
          ∃ b' : Chain (2 * k + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * k) b' = c - a'
  · obtain ⟨Y₀, hY₀X, hY₀alg, e, f, hf, ⟨L', hL'⟩, a', ha', ha'C, b', hb'X, hbd'⟩ := hhyp
    exact ⟨_, Set.inter_subset_left.trans hY₀X,
      smallSupport_hypersurface_divisor_section hY₀alg hf hL',
      a', ha', ha'C, b', hb'X, hbd'⟩
  have hsup' : ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a :=
    ⟨Y, hYX, ⟨hYalg, L, hL⟩, a, haY, haC, b, hbX, hbd⟩
  by_cases hjk : j = k + 1
  · subst hjk
    exact h1 n d X hX k hbounds.1 hjd (by omega) c hcX hcS hcC hper hhyp hsup'
  · exact h2 n d X hX k j (by omega) (by omega) hjd hj2k (by omega) c hcX hcS hcC hper hhyp hsup'

end OMA.R_wp_hodge_conjecture_R2_H3_R1
