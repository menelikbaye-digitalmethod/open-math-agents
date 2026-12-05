import Mathlib

/-! # Singularity of a hypersurface
Source: https://mathoverflow.net/questions/326200

Use a standard affine chart, dehomogenizing degree-d forms to polynomials
of total degree at most d. A general tuple means one in a nonempty principal
Zariski open set of ordered configurations. AH states the supplied theorem's
nonexceptional case in terms of the expected vector-space dimension of the
system (size of a basis, so dimension zero means the zero system).
-/
namespace OMA.S_mo_326200

noncomputable abbrev forms (r d : ℕ) := MvPolynomial.restrictTotalDegree (Fin r) ℂ d

noncomputable def jet {r d n : ℕ} (p : Fin n → Fin r → ℂ) :
    forms r d →ₗ[ℂ] (Fin n × Option (Fin r) → ℂ) where
  toFun f i := match i.2 with
    | none => MvPolynomial.eval (p i.1) f.val
    | some j => MvPolynomial.eval (p i.1) (MvPolynomial.pderiv j f.val)
  map_add' f g := by
    ext ⟨i,j⟩
    cases j <;> simp
  map_smul' c f := by
    ext ⟨i,j⟩
    cases j <;> simp

def Generally {r n : ℕ} (P : (Fin n → Fin r → ℂ) → Prop) : Prop :=
  ∃ q : MvPolynomial (Fin n × Fin r) ℂ,
    (∃ x, MvPolynomial.eval x q ≠ 0) ∧
    ∀ p, MvPolynomial.eval (fun i => p i.1 i.2) q ≠ 0 → P p

def AH : Prop :=
  ∀ r d n : ℕ, 2 ≤ r → 3 ≤ d →
    (r,d,n) ∉ ({(2,4,5), (3,4,9), (4,4,14), (4,3,7)} : Set (ℕ × ℕ × ℕ)) →
    Generally (fun p : Fin n → Fin r → ℂ => Nonempty
      (Module.Basis (Fin ((r+d).choose r - n*(r+1))) ℂ (LinearMap.ker (jet (d := d) p))))

theorem main : AH → Generally (fun p : Fin 15 → Fin 3 → ℂ =>
      ∀ f : forms 3 5,
        (∀ i, MvPolynomial.eval (p i) f.val = 0) →
        (∀ i j, MvPolynomial.eval (p i) (MvPolynomial.pderiv j f.val) = 0) →
        f = 0) := by sorry

end OMA.S_mo_326200
