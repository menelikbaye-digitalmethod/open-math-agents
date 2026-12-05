import Mathlib

/-!
# The valuation estimate in Goss, Lemma 8.8.1(2)

Source: https://mathoverflow.net/questions/292506
Credit: @joaonevess

In Section 8 of Goss' Basic Structure of Function Field Arithmetic, Goss computed
an estimate in section 8.8 in order to show that his L-function is entire on
$S_\infty$. The main tool is binomial/multinomial theorem. In proving (2),
he said this can be done by expanding by binomial theorem and use first part.
I am not sure how the result can be obtained, as after expanding I cannot get
something that looks like (1). May someone explain a bit more about the details
in this part of the proof?

The score-one answer identifies the estimate as Lemma 8.8.1(2). For field
extensions $J,K$ of the finite field $\mathbb F_q$, a finite-dimensional
$\mathbb F_q$-subspace $W$ of $J$, linear maps $L_h : J \to K$, and a discrete
valuation $v$ for which $v(L_h(w))>0$ for every $w$ in $W$ and every $h$, it
gives the bound
$v(\sum_{w\in W}\prod_h L_h(w)^{i_h})\ge(q-1)D$
for arbitrary nonnegative exponents $i_h$, where
$D=\sum_{j>0}\dim_{\mathbb F_q} W_j$ and
$W_j=\{w\in W : v(L_h(w))\ge j\text{ for all }h\}$.

The finite field is F, and q is its cardinality. The valuation is additive,
normalized with values in the integers and infinity at zero. Its filtration
is taken on the domain W by restricting each L_h. The weighted dimension
is the supremum of the finite partial sums already scaled by q minus one.
This is the same bound when D is finite and also makes sense if a common
kernel persists at all levels. The proof expands a product over a complement
of the next filtration step. It uses the finite-field vanishing argument
from part (1) to bound the valuation of the complementary moment and adds
that bound to the induction bound for the next step.
-/

namespace OMA.S_mo_292506

open scoped BigOperators

def level {F E K I : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (f : I → E →ₗ[F] K) (j : ℕ) : Submodule F E where
  carrier := {x | ∀ i, (((j : ℕ) : ℤ) : WithTop ℤ) ≤ v (f i x)}
  zero_mem' i := by simp [v.map_zero]
  add_mem' {x y} hx hy i := by
    rw [map_add]
    exact v.map_le_add (hx i) (hy i)
  smul_mem' c x hx i := by
    rw [map_smul, Algebra.smul_def, v.map_mul]
    apply (hx i).trans
    apply le_add_of_nonneg_left
    by_cases hc : c = 0
    · simp [hc, v.map_zero]
    have hne : algebraMap F K c ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hne)
    have h := congrArg (fun x : F => v (algebraMap F K x))
      (FiniteField.pow_card_sub_one_eq_one c hc)
    rw [map_pow, map_one, v.map_pow, v.map_one, ← hz] at h
    norm_cast at h
    rw [nsmul_eq_mul] at h
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hn : (0 : ℤ) < (Fintype.card F - 1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hq
    rw [← hz, (mul_eq_zero.mp h).resolve_left hn.ne']
    exact le_rfl


noncomputable def weightedDimension {F E K I : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (f : I → E →ₗ[F] K) : WithTop ℤ :=
  ⨆ n : ℕ, ((((Fintype.card F - 1) *
    ∑ j ∈ Finset.range n, Module.finrank F (level v f (j + 1)) : ℕ) : ℤ) : WithTop ℤ)

theorem main :
    ∀ (F J K : Type*) [Field F] [Fintype F] [Field J] [Field K] [Algebra F J] [Algebra F K]
      (W : Submodule F J) [Module.Finite F W] (t : ℕ)
      (L : Fin t → J →ₗ[F] K) (v : AddValuation K (WithTop ℤ)),
      Function.Surjective v →
      (∀ (w : W) (h : Fin t), 0 < v (L h w)) →
      ∀ i : Fin t → ℕ,
      let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
      weightedDimension v (fun h => (L h).comp W.subtype) ≤
        v (∑ w : W, ∏ h : Fin t, L h w ^ i h) := by
  sorry

end OMA.S_mo_292506
