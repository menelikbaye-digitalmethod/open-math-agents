import OMAReductions.R_Erdos101_erdos_101_R29
import Mathlib

namespace A9E101P

open MvPolynomial Finset

/-- index set of exponent pairs `(i, j)` with `i + j ≤ d`, graded by `s = i + j`. -/
def idx (d : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range (d + 1)).sigma (fun s => (Finset.HasAntidiagonal.antidiagonal s : Finset (ℕ × ℕ)))

theorem two_card_idx (d : ℕ) : 2 * (idx d).card = (d + 1) * (d + 2) := by
  unfold idx
  rw [Finset.card_sigma]
  simp only [Finset.Nat.card_antidiagonal]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

noncomputable def expo (x : Σ _ : ℕ, ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 x.2.1 + Finsupp.single 1 x.2.2

theorem expo_inj : Set.InjOn expo (idx d : Set (Σ _ : ℕ, ℕ × ℕ)) := by
  rintro ⟨s, i, j⟩ hx ⟨t, k, l⟩ hy h
  rw [Finset.mem_coe, idx, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  simp only at hx hy
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp [expo] at h0 h1
  subst h0 h1
  have : s = t := by omega
  subst this
  rfl

theorem vanishing {α : Type*} (v : α → Fin 2 → ℝ) (d : ℕ) (A : Finset α)
    (hA : 2 * A.card < (d + 1) * (d + 2)) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ a ∈ A, MvPolynomial.eval (v a) P = 0 := by
  classical
  let F : ((idx d) → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun c a => ∑ x : idx d, c x * (v a.1 0) ^ x.1.2.1 * (v a.1 1) ^ x.1.2.2
      map_add' := by
        intro c c'
        funext a
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        funext a
        simp [Finset.mul_sum, mul_assoc] }
  have hrank : Module.finrank ℝ (A → ℝ) < Module.finrank ℝ ((idx d) → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have := two_card_idx d
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := F) hrank
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hc
  refine ⟨∑ x : idx d, monomial (expo x.1) (c x), ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, c x₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc0 (funext h)
    intro hP
    have := congrArg (MvPolynomial.coeff (expo x₀.1)) hP
    rw [MvPolynomial.coeff_sum] at this
    simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single x₀] at this
    · simp at this
      exact hx₀ this
    · intro y _ hy
      rw [if_neg]
      intro he
      apply hy
      exact Subtype.ext (expo_inj y.2 x₀.2 he)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply totalDegree_finsetSum_le
    intro x _
    refine (totalDegree_monomial_le _ _).trans ?_
    obtain ⟨⟨s, i, j⟩, hx⟩ := x
    simp only [idx, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp [expo, Finsupp.sum_add_index', Finsupp.sum_single_index]
    omega
  · intro a ha
    have := congrFun hc ⟨a, ha⟩
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [map_sum]
    rw [← this]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [MvPolynomial.eval_monomial]
    simp [expo, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index, mul_assoc]

end A9E101P

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R29.H1 := by
  intro d A hA
  exact A9E101P.vanishing (fun a i => a i) d A hA
