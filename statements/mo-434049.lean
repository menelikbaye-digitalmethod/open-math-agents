import Mathlib

/-! The character space of the weighted Dirichlet convolution algebra.
See https://mathoverflow.net/questions/434049. -/

namespace OMA.S_mo_434049

open scoped lp
noncomputable section

/-- Arithmetic functions whose Dirichlet series converges absolutely at `s`.
Multiplication in the ambient algebra is Dirichlet convolution. -/
def D (s : ℂ) : Subalgebra ℂ (ArithmeticFunction ℂ) where
  carrier := {f | LSeriesSummable (f : ℕ → ℂ) s}
  add_mem' := fun {f g} hf hg => LSeriesSummable.add hf hg
  mul_mem' := fun {f g} hf hg => ArithmeticFunction.LSeriesSummable_mul hf hg
  algebraMap_mem' c := by
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    have h : n ≠ 1 := by simpa using hn
    simp [LSeries.term, Algebra.algebraMap_eq_smul_one, h]
  zero_mem' := by
    change Summable (LSeries.term (fun _ => 0) s)
    exact summable_zero.congr (fun n => by simp [LSeries.term])
  one_mem' := by
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    have h : n ≠ 1 := by simpa using hn
    simp [LSeries.term, h]

/-- Coordinates in which the weighted norm is the usual ℓ¹ norm. -/
def coordinates (s : ℂ) : D s →ₗ[ℂ] ℓ¹(ℕ+, ℂ) where
  toFun f := ⟨fun n => LSeries.term (f.val : ℕ → ℂ) s n, by
    apply memℓp_gen
    have h : LSeriesSummable (f.val : ℕ → ℂ) s := f.property
    simpa using summable_pnat_iff_summable_nat.mpr h.norm⟩
  map_add' f g := by
    ext n
    exact LSeries.term_add_apply _ _ _ _
  map_smul' c f := by
    ext n
    exact LSeries.term_smul_apply _ _ _ _

noncomputable instance (s : ℂ) : NormedAddCommGroup (D s) :=
  NormedAddCommGroup.induced _ _ (coordinates s) (by
    intro f g h
    apply Subtype.ext
    apply ArithmeticFunction.ext
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have he := congrArg (fun u : ℓ¹(ℕ+, ℂ) => u ⟨n, Nat.pos_of_ne_zero hn⟩) h
      change LSeries.term _ s n = LSeries.term _ s n at he
      simpa [LSeries.term_of_ne_zero hn, Complex.cpow_ne_zero_iff, hn] using he)

noncomputable instance (s : ℂ) : NormedSpace ℂ (D s) :=
  NormedSpace.induced ℂ _ _ (coordinates s)

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev Polydisk := Nat.Primes → Disk

/-- The product of the prime coordinates, with multiplicity in the factorization of `n`. -/
def monomial (z : Polydisk) (n : ℕ+) : ℂ :=
  (n.factorMultiset.map (fun p => (z p : ℂ))).prod

/-- The Gelfand transform has a power series on the prime polydisk, separates
arithmetic functions, and has characters beyond all the proposed evaluations. -/
theorem main : ∀ s : ℂ,
    (∃ e : Polydisk ≃ₜ WeakDual.characterSpace ℂ (D s),
      ∀ z f, e z f = ∑' n : ℕ+, (coordinates s f n) * monomial z n) ∧
    Function.Injective (WeakDual.gelfandTransform ℂ (D s)) ∧
    ∃ χ : WeakDual.characterSpace ℂ (D s),
      (¬ ∀ f : D s, χ f = f.val 1) ∧
      ∀ t : ℂ, s.re ≤ t.re → ¬ ∀ f : D s, χ f = LSeries (f.val : ℕ → ℂ) t := by
  sorry

end
end OMA.S_mo_434049
