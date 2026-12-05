import OMAStatements.S_mo_182423
import Mathlib

namespace OMA.P_mo_182423

open Set Filter
open scoped Topology ContDiff

/-- every real polynomial has a polynomial antiderivative -/
lemma exists_antideriv (P : Polynomial ℝ) :
    ∃ Q : Polynomial ℝ, Polynomial.derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q1, h1⟩ := hp
    obtain ⟨Q2, h2⟩ := hq
    exact ⟨Q1 + Q2, by rw [Polynomial.derivative_add, h1, h2]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    have h : a / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = a := by
      push_cast
      field_simp
    rw [h]
    rfl

/-- a smooth function on an open interval whose n-th derivative vanishes there is a polynomial
there -/
lemma poly_of_iteratedDeriv_zero (p r : ℝ) : ∀ (n : ℕ) (g : ℝ → ℝ),
    ContDiffOn ℝ ∞ g (Ioo p r) → (∀ x ∈ Ioo p r, iteratedDeriv n g x = 0) →
    ∃ P : Polynomial ℝ, EqOn g P.eval (Ioo p r) := by
  intro n
  induction n with
  | zero =>
    intro g _ h
    exact ⟨0, fun x hx => by simpa using h x hx⟩
  | succ n ih =>
    intro g hg h
    have hg' : ContDiffOn ℝ ∞ (deriv g) (Ioo p r) :=
      hg.deriv_of_isOpen isOpen_Ioo (by simp)
    obtain ⟨P, hP⟩ := ih (deriv g) hg' (fun x hx => by
      have := h x hx
      rwa [iteratedDeriv_succ'] at this)
    obtain ⟨Q, hQ⟩ := exists_antideriv P
    have hdiff : DifferentiableOn ℝ g (Ioo p r) := hg.differentiableOn (by simp)
    have hd : DifferentiableOn ℝ (fun x => g x - Q.eval x) (Ioo p r) :=
      hdiff.sub Q.differentiable.differentiableOn
    have hz : EqOn (deriv (fun x => g x - Q.eval x)) 0 (Ioo p r) := by
      intro x hx
      have hgx : DifferentiableAt ℝ g x := hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)
      have h1 : HasDerivAt (fun x => g x - Q.eval x) (deriv g x - (Polynomial.derivative Q).eval x) x :=
        hgx.hasDerivAt.sub (Q.hasDerivAt x)
      rw [h1.deriv, hQ, hP hx]
      simp
    refine ⟨Q + Polynomial.C (g ((p + r) / 2) - Q.eval ((p + r) / 2)), fun x hx => ?_⟩
    have hmid : (p + r) / 2 ∈ Ioo p r := by
      have := hx.1.trans hx.2
      constructor <;> linarith
    have : g x - Q.eval x = g ((p + r) / 2) - Q.eval ((p + r) / 2) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd hz hx hmid
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    linarith

end OMA.P_mo_182423

open Set Filter
open scoped Topology ContDiff
open OMA.P_mo_182423 in
theorem OMA.solution : type_of% @OMA.S_mo_182423.main := by
  intro c d f hcd hf hres
  haveI : LocallyCompactSpace (Ioo c d) := isOpen_Ioo.locallyCompactSpace
  set g : ℕ → ℝ → ℝ := fun n => iteratedDerivWithin n f (Ioo c d) with hgdef
  have hgc : ∀ n, Continuous (fun y : Ioo c d => g n y) := fun n =>
    continuousOn_iff_continuous_restrict.1
      (hf.continuousOn_iteratedDerivWithin (m := n)
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)) (uniqueDiffOn_Ioo c d))
  rw [dense_iff_inter_open]
  intro U hUo hUne
  by_contra hUD
  -- no derivative vanishes identically on a nonempty open subset of U
  have key : ∀ n, ∀ V : Set (Ioo c d), IsOpen V → V.Nonempty → V ⊆ U →
      ∃ y ∈ V, g n y ≠ 0 := by
    intro n V hVo hVne hVU
    by_contra hno
    push_neg at hno
    obtain ⟨y, hy⟩ := hVne
    have hopen : IsOpen (Subtype.val '' V) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap V hVo
    obtain ⟨a, b, hyab, habV⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hopen.mem_nhds (mem_image_of_mem _ hy))
    have habcd : Ioo a b ⊆ Ioo c d := fun x hx => by
      obtain ⟨z, _, rfl⟩ := habV hx
      exact z.2
    have hzero : ∀ x ∈ Ioo a b, iteratedDeriv n f x = 0 := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := habV hx
      rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo z.2]
      exact hno z hz
    obtain ⟨P, hP⟩ := poly_of_iteratedDeriv_zero a b n f (hf.mono habcd) hzero
    exact hUD ⟨y, hVU hy, a, b, P, hyab, habcd, hP⟩
  -- a sequence of nonempty open subsets of U, cofinal among them
  have hB := TopologicalSpace.isBasis_countableBasis (Ioo c d)
  have hBc := TopologicalSpace.countable_countableBasis (Ioo c d)
  set B' : Set (Set (Ioo c d)) :=
    {b | b ∈ TopologicalSpace.countableBasis (Ioo c d) ∧ b.Nonempty ∧ b ⊆ U} with hB'def
  have hB'c : B'.Countable := hBc.mono (fun b hb => hb.1)
  have hsub : ∀ W : Set (Ioo c d), IsOpen W → (W ∩ U).Nonempty → ∃ b ∈ B', b ⊆ W := by
    rintro W hW ⟨y, hyW, hyU⟩
    obtain ⟨b, hb, hyb, hbs⟩ :=
      hB.exists_subset_of_mem_open (show y ∈ W ∩ U from ⟨hyW, hyU⟩) (hW.inter hUo)
    exact ⟨b, ⟨hb, ⟨y, hyb⟩, hbs.trans inter_subset_right⟩, hbs.trans inter_subset_left⟩
  have hB'ne : B'.Nonempty := by
    obtain ⟨b, hb, _⟩ := hsub univ isOpen_univ (by simpa using hUne)
    exact ⟨b, hb⟩
  obtain ⟨V, hV⟩ := hB'c.exists_eq_range hB'ne
  have hVmem : ∀ m, V m ∈ B' := fun m => hV ▸ mem_range_self m
  have hx : ∀ n m, ∃ y ∈ V m, g n y ≠ 0 := fun n m =>
    key n (V m) (hB.isOpen (hVmem m).1) (hVmem m).2.1 (hVmem m).2.2
  choose x hxV hxne using hx
  set a : ℕ → ℝ := fun n => 1 + ∑ m ∈ Finset.range (n + 1), |g n (x n m)|⁻¹ with hadef
  have ha : ∀ n m, m ≤ n → 1 < |a n * g n (x n m)| := by
    intro n m hmn
    have hpos : 0 < |g n (x n m)| := abs_pos.2 (hxne n m)
    have h1 : |g n (x n m)|⁻¹ ≤ ∑ k ∈ Finset.range (n + 1), |g n (x n k)|⁻¹ :=
      Finset.single_le_sum (f := fun k => |g n (x n k)|⁻¹)
        (fun k _ => inv_nonneg.2 (abs_nonneg _)) (Finset.mem_range.2 (by omega))
    have h2 : |g n (x n m)|⁻¹ < a n := by
      simp only [hadef]
      linarith
    have h3 : 0 < a n := lt_trans (inv_pos.2 hpos) h2
    rw [abs_mul, abs_of_pos h3]
    calc 1 = |g n (x n m)|⁻¹ * |g n (x n m)| := (inv_mul_cancel₀ hpos.ne').symm
      _ < a n * |g n (x n m)| := mul_lt_mul_of_pos_right h2 hpos
  let O : ℕ → Set (Ioo c d) := fun N =>
    {y | ∃ n, N ≤ n ∧ 1 < |a n * g n y|} ∪ (closure U)ᶜ
  have hOo : ∀ N, IsOpen (O N) := by
    intro N
    refine IsOpen.union ?_ isClosed_closure.isOpen_compl
    have : {y : Ioo c d | ∃ n, N ≤ n ∧ 1 < |a n * g n y|} =
        ⋃ n, ⋃ (_ : N ≤ n), {y : Ioo c d | 1 < |a n * g n y|} := by
      ext y
      simp
    rw [this]
    exact isOpen_iUnion fun n => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const ((continuous_const.mul (hgc n)).abs)
  have hOd : ∀ N, Dense (O N) := by
    intro N
    rw [dense_iff_inter_open]
    intro W hW hWne
    by_cases hWU : (W ∩ U).Nonempty
    · obtain ⟨b, hb, hbW⟩ := hsub W hW hWU
      rw [hV] at hb
      obtain ⟨m, rfl⟩ := hb
      exact ⟨x (max N m) m, hbW (hxV _ m),
        Or.inl ⟨max N m, le_max_left _ _, ha _ _ (le_max_right _ _)⟩⟩
    · obtain ⟨y, hy⟩ := hWne
      refine ⟨y, hy, Or.inr ?_⟩
      intro hyc
      exact hWU (mem_closure_iff.1 hyc W hW hy)
  have hall : ∀ᶠ y : Ioo c d in residual (Ioo c d),
      (Tendsto (fun n => a n * g n y) atTop (𝓝 0)) ∧ ∀ N, y ∈ O N := by
    refine (hres a).and ?_
    rw [eventually_countable_forall]
    exact fun N => residual_of_dense_open (hOo N) (hOd N)
  obtain ⟨y, hyU, hyt, hyO⟩ := (dense_of_mem_residual hall).inter_open_nonempty U hUo hUne
  have hev : ∀ᶠ n in atTop, |a n * g n y| < 1 :=
    hyt.abs.eventually_lt_const (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  rcases hyO N with ⟨n, hn, h1⟩ | hc
  · exact absurd (hN n hn) (not_lt.2 h1.le)
  · exact hc (subset_closure hyU)

