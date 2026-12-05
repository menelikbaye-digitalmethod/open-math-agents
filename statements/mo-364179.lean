import Mathlib
/-! # Interpreting the Bockstein lemma?
https://mathoverflow.net/questions/364179

Integral cochains in the degrees of the differentials. B₀,B₁ are base cochains
in degrees n,n+1, Em,E₀,E₁ total-space cochains in degrees n−1,n,n+1,
and F₀,F₁ fiber cochains in degrees n,n+1. Use reduced base cochains so
j*p* is zero. Transgression is expressed via relative cohomology: a lift a
of the fiber representative has δa congruent to pw modulo two (a relative
coboundary may be absorbed into a). The integral lift v with δv = 2^i w
computes the ith Bockstein. The theorem constructs an integral lift computing
the next Bockstein whose divided coboundary restricts to a representative of
d₁(u); all choices agree on the higher page. The last assertion distinguishes
this from agreement in ordinary cohomology, for zero inputs in the fibration
RP² → RP² → point (degree-one cellular differential multiplication by two).
-/
namespace OMA.S_mo_364179
def PageEq {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (k : ℕ) (d : A →+ C) (x y : C) : Prop :=
  ∃ s b : C, ∃ t : A, x - y = (2 : ℤ) • s + b ∧ d t = (2 : ℤ)^k • b

theorem main :
  (∀ (B₀ B₁ Em E₀ E₁ F₀ F₁ : Type)
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup Em]
    [AddCommGroup E₀] [AddCommGroup E₁] [IsAddTorsionFree E₁] [AddCommGroup F₀] [AddCommGroup F₁]
    (db : B₀ →+ B₁) (dem : Em →+ E₀) (de : E₀ →+ E₁) (df : F₀ →+ F₁)
    (p₀ : B₀ →+ E₀) (p₁ : B₁ →+ E₁) (j₀ : E₀ →+ F₀) (j₁ : E₁ →+ F₁),
    (∀ r, de (dem r) = 0) → (∀ v, de (p₀ v) = p₁ (db v)) →
    (∀ a, df (j₀ a) = j₁ (de a)) → (∀ w, j₁ (p₁ w) = 0) →
    ∀ (i : ℕ), 1 ≤ i → ∀ (v : B₀) (w : B₁) (a : E₀) (b : E₁),
    db v = (2 : ℤ)^i • w → de a = p₁ w + (2 : ℤ) • b →
    ∃ x : E₀, ∃ y : E₁,
      (∃ s : E₀, x - p₀ v = (2 : ℤ) • s) ∧
      de x = (2 : ℤ)^(i+1) • y ∧ df (j₀ a) = (2 : ℤ) • j₁ y ∧
      (∀ x' y', PageEq 0 dem x' (p₀ v) → de x' = (2 : ℤ)^(i+1) • y' →
          PageEq i df (j₁ y') (j₁ y)) ∧
      (∀ y', PageEq i de y' y → PageEq i df (j₁ y') (j₁ y))) ∧
  (let d : ℤ →+ ℤ := zsmulAddGroupHom 2
   PageEq 1 d 1 0 ∧ ¬ PageEq 0 d 1 0) := by sorry
end OMA.S_mo_364179
