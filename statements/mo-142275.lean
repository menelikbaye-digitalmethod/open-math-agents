import Mathlib

/-! # Embedding of products of projective spaces into a projective space
https://mathoverflow.net/questions/142275 -/

namespace OMA.S_mo_142275

abbrev Proj (K : Type) [Field K] (A : Type) := Projectivization K (A → K)
abbrev Aff (K : Type) (A : Type) (i : A) := {a : A // a ≠ i} → K

def chartDomain {K A : Type} [Field K] (i : A) : Proj K A → Prop :=
  Projectivization.lift (fun x => x.val i ≠ 0) (by
    intro a b t h
    have ht : t ≠ 0 := by
      intro hz
      apply a.property
      simpa [hz] using h
    have hi := congrFun h i
    change a.val i = t * b.val i at hi
    rw [hi, mul_ne_zero_iff]
    simp [ht])

noncomputable def coord {K A : Type} [Field K] (i : A) : Proj K A → Aff K A i :=
  Projectivization.lift (fun x a => x.val a / x.val i) (by
    intro a b t h
    have ht : t ≠ 0 := by
      intro hz
      apply a.property
      simpa [hz] using h
    funext j
    have hj := congrFun h j.val
    have hi := congrFun h i
    change a.val j = t * b.val j at hj
    change a.val i = t * b.val i at hi
    rw [hj, hi, mul_div_mul_left _ _ ht])

/-- A smooth embedding in standard affine charts: injectivity, exact preimages of the
ambient charts, and smooth split parametrizations there. A smooth left inverse on
an ambient chart makes its parametrization an embedding as well as an immersion.
The product index type has cardinality `(n+1)*(m+1)`, so the target dimension is
`(n+1)*(m+1)-1`. Complex smoothness is asserted over `ℂ` itself. -/
def HasSegreBound (K : Type) [NontriviallyNormedField K] (n m : ℕ) : Prop :=
  let A := Fin (n+1)
  let B := Fin (m+1)
  ∃ f : Proj K A × Proj K B → Proj K (A × B), Function.Injective f ∧
    ∀ (i : A) (j : B),
      ∃ g : Aff K A i × Aff K B j → Aff K (A × B) (i,j),
      ∃ r : Aff K (A × B) (i,j) → Aff K A i × Aff K B j,
        ContDiff K ⊤ g ∧ ContDiff K ⊤ r ∧ Function.LeftInverse r g ∧
        ∀ p : Proj K A × Proj K B,
          (chartDomain (i,j) (f p) ↔ chartDomain i p.1 ∧ chartDomain j p.2) ∧
          (chartDomain i p.1 → chartDomain j p.2 →
            coord (i,j) (f p) = g (coord i p.1, coord j p.2))

theorem main : ∀ n m : ℕ, HasSegreBound ℝ n m ∧ HasSegreBound ℂ n m := by sorry

end OMA.S_mo_142275
