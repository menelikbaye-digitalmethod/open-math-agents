import OMAReductions.R_CongruentNumber_Tunnell_odd_R1
import Mathlib

/-! Multiplication of the index by a square preserves the actual Euler
series and the rational point group. The negative functional-equation signs
and two infinite families admitting elementary descent then remove entire
squareclasses from the Coates–Wiles implication.

The missing case concerns squarefree positive-sign indices outside these
rank-zero families. The analytic input compares the registered series of
the minimal Weierstrass model, including its factor at two. -/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1

/-- Strip rational squares from the index, preserving each Euler coefficient
and the full additive group of rational points. -/
def H1 : Prop :=
  ∀ n : ℕ, n≠0 → ∃ d b : ℕ, Squarefree d ∧ b≠0 ∧ b^2*d=n ∧
    (⟨0,0,0,-((n:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LFunction=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LFunction ∧ Nonempty ((⟨0,0,0,-((n:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point ≃+ (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point)

/-- All three negative-sign classes, including both odd and even composite
indices, have vanishing central value in every entire registered continuation. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → 5≤d%8 → ∀ L:ℂ→ℂ, Differentiable ℂ L →
    (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1=0

/-- Two infinite families and the two smallest indices admit only rational
points of order dividing two. -/
def H3 : Prop :=
  ∀ d:ℕ, (d=1 ∨ d=2 ∨ ((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p)) →
    ∀ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, (2:ℕ) • P=0

/-- The residual positive-sign squarefree case of the CM vanishing theorem. -/
def H4 : Prop :=
  ∀ d:ℕ, 2<d → Squarefree d → (d%8=1 ∨ d%8=2 ∨ d%8=3) →
    ¬((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p) →
    ∀ L:ℂ→ℂ, Differentiable ℂ L → (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) →
    (∃ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, ∀ m:ℕ, 0 < m → m • P≠0) → L 1=0

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R1.H2 := by
  intro hker hneg htor hopen n hn L hL hdir hP
  obtain ⟨d,b,hd,_,_,hseries,⟨e⟩⟩ := hker n hn
  have hdir' : ∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s := by
    intro s hs
    rw [hdir s hs]
    simp only [WeierstrassCurve.LSeries,hseries]
  by_cases h5 : 5≤d%8
  · exact hneg d hd h5 L hL hdir'
  obtain ⟨P,hP⟩ := hP
  have hP' : ∀ m:ℕ, 0 < m → m • e P≠0 := by
    intro m hm hz
    apply hP m hm
    apply e.injective
    simpa only [map_nsmul,map_zero] using hz
  have hsmall : ¬(d=1 ∨ d=2 ∨ ((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p)) :=
    fun h ↦ hP' 2 (by decide) (htor d h (e P))
  have hfour : ¬(4:ℕ)∣d := Nat.squarefree_iff_prime_squarefree.mp hd 2 Nat.prime_two
  have hd0 := hd.ne_zero
  exact hopen d (by omega) hd (by omega) (fun h ↦ hsmall (.inr (.inr h)))
    L hL hdir' ⟨e P,hP'⟩

end OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1
