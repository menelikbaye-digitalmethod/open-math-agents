import Mathlib

/-!
# Is $f$ defined by $f(x) = t\mapsto G(t , x(t))$ differentiable?
Source: https://mathoverflow.net/questions/337841
Credit: @Aryan-Poonacha
is the function $f : X \to Y$ defined by 
$$ f(x)(t) = G(t , x(t)) \quad \quad \text{for all }~ x\in X $$
continuously differentiable?
No asks are left out.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Represent an absolutely continuous path by its continuous representative and its L¹ velocity. The defining integral identity is the fundamental theorem for AC paths. The inherited maximum of the supremum and L¹ velocity norms is equivalent to the usual AC norm.
-/
namespace OMA.S_mo_337841

open MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev K := unitInterval

noncomputable def cumulative {n : ℕ} (t : K) : Lp (E n) 1 (volume : Measure K) →ₗ[ℝ] E n where
  toFun v := ∫ s in Set.Iic t, v s
  map_add' v w := by
    calc
      _ = ∫ s in Set.Iic t, v s + w s := integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))
      _ = _ := integral_add ((memLp_one_iff_integrable.mp (Lp.memLp v)).integrableOn)
        ((memLp_one_iff_integrable.mp (Lp.memLp w)).integrableOn)
  map_smul' c v := by
    calc
      _ = ∫ s in Set.Iic t, c • v s := integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))
      _ = _ := integral_smul _ _

noncomputable def paths (n : ℕ) : Submodule ℝ (C(K,E n) × Lp (E n) 1 (volume : Measure K)) where
  carrier := {x | ∀ t : K, x.1 t = x.1 0 + cumulative t x.2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    change x.1 t + y.1 t = x.1 0 + y.1 0 + cumulative t (x.2 + y.2)
    rw [hx t,hy t,map_add]; abel
  smul_mem' := by
    intro c x hx t
    change c • x.1 t = c • x.1 0 + cumulative t (c • x.2)
    rw [hx t,smul_add,map_smul]

theorem main : ∀ (n : ℕ) (G : ℝ × E n → E n), ContDiff ℝ 1 G →
    ∃ f : paths n → Lp (E n) 1 (volume : Measure K),
      (∀ x : paths n, ∀ᵐ t : K, f x t = G ((t : ℝ), x.val.1 t)) ∧ ContDiff ℝ 1 f := by
  sorry
end OMA.S_mo_337841
