import Mathlib
/-! # Inverse of pseudo differential operator
https://mathoverflow.net/questions/255857

Formal Weyl calculus: equality through degree N means equality modulo h^(N+1).
The finite Neumann polynomial uses powers of the positive-degree part of
normalized left Moyal multiplication. -/
namespace OMA.S_mo_255857
open scoped ContDiff
abbrev Phase (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)
abbrev smoothGroup (d : ℕ) : AddSubgroup (Phase d → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : Phase d => (0:ℂ)); exact contDiff_const
  add_mem' := by intro f g hf hg; change ContDiff ℝ ∞ f at hf; change ContDiff ℝ ∞ g at hg; exact hf.add hg
  neg_mem' := by intro f hf; change ContDiff ℝ ∞ f at hf; exact hf.neg
abbrev Sym (d : ℕ) := ↥(smoothGroup d)
abbrev regular {d : ℕ} (f : Sym d) : ContDiff ℝ ∞ f.val := f.property
noncomputable def partialD {d : ℕ} (v : Phase d) : Sym d →+ Sym d where
  toFun f := ⟨fun z => fderiv ℝ f.val z v, by change ContDiff ℝ ∞ _; exact ((regular f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_zero' := by apply Subtype.ext; funext z; change fderiv ℝ (fun _ : Phase d => (0 : ℂ)) z v = 0; simp
  map_add' f g := by
    apply Subtype.ext; funext z
    change fderiv ℝ (f.val + g.val) z v = _
    rw [fderiv_add ((regular f).differentiable (by simp) z) ((regular g).differentiable (by simp) z)]; rfl
noncomputable def times {d : ℕ} (a : Sym d) : Sym d →+ Sym d where
  toFun b := ⟨a.val * b.val, (regular a).mul (regular b)⟩
  map_zero' := by apply Subtype.ext; exact mul_zero _
  map_add' b c := by apply Subtype.ext; exact mul_add _ _ _
noncomputable def constSym {d : ℕ} (c : ℂ) : Sym d := ⟨fun _ => c, by change ContDiff ℝ ∞ _; exact contDiff_const⟩
def xdir {d : ℕ} (j : Fin d) : Phase d := (Pi.single j 1, 0)
def pdir {d : ℕ} (j : Fin d) : Phase d := (0, Pi.single j 1)
noncomputable def moyal {d : ℕ} : ℕ → Sym d → Sym d →+ Sym d
  | 0, a => times a
  | k+1, a => (times (constSym (Complex.I / (2 * ((k:ℂ)+1))))).comp
      (∑ j : Fin d, ((moyal k (partialD (xdir j) a)).comp (partialD (pdir j)) -
                     (moyal k (partialD (pdir j) a)).comp (partialD (xdir j))))
noncomputable def recip {d : ℕ} (a : Sym d) (ha : ∀ z, a.val z ≠ 0) : Sym d :=
  ⟨fun z => (a.val z)⁻¹, (regular a).inv ha⟩
noncomputable def stepOp {d : ℕ} (a u : Sym d) (s : ℕ → Sym d) (n : ℕ) : Sym d :=
  -(times u (∑ j ∈ Finset.range n, moyal (j+1) a (s (n-1-j))))
noncomputable def seed {d : ℕ} (u : Sym d) (n : ℕ) : Sym d := if n = 0 then u else 0
noncomputable def coeffs {d : ℕ} (a u : Sym d) (N : ℕ) : ℕ → Sym d :=
  ∑ r ∈ Finset.range (N+1), (stepOp a u)^[r] (seed u)
theorem main : ∀ (d : ℕ), 0 < d → ∀ (a : Sym d) (ha : ∀ z, a.val z ≠ 0) (N n : ℕ), n ≤ N →
    (∑ k ∈ Finset.range (n+1), moyal k a (coeffs a (recip a ha) N (n-k))) =
      seed (constSym 1) n := by sorry
end OMA.S_mo_255857
