import Mathlib

namespace OMA.S_mo_480436

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def lieBracket {n : ℕ} (X Y : Vec n → Vec n) (p : Vec n) : Vec n :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

noncomputable def nijenhuis {n : ℕ} (J : Vec n → Vec n → Vec n)
    (X Y : Vec n → Vec n) (p : Vec n) : Vec n :=
  lieBracket (fun q => J q (X q)) (fun q => J q (Y q)) p
    - J p (lieBracket (fun q => J q (X q)) Y p)
    - J p (lieBracket X (fun q => J q (Y q)) p)
    - lieBracket X Y p

noncomputable def Integrable {n : ℕ} (J : Vec n → Vec n → Vec n) : Prop :=
  ∀ (X Y : Vec n → Vec n) (p : Vec n), nijenhuis J X Y p = 0

noncomputable def J4 : Vec 4 → Vec 4 → Vec 4 :=
  fun p v => ![ -(v 1) + (v 2) * (p 0), (v 0) - (p 0) * (v 3), -(v 3), v 2 ]

noncomputable def J2 : Vec 2 → Vec 2 → Vec 2 :=
  fun _ v => ![ -(v 1), v 0 ]

def N : Set (Vec 4) := {p | p 2 = 0 ∧ p 3 = 0}

def TangentToN (v : Vec 4) : Prop := v 2 = 0 ∧ v 3 = 0

def PreservesN (J : Vec 4 → Vec 4 → Vec 4) : Prop :=
  ∀ p, p ∈ N → ∀ v, TangentToN v → TangentToN (J p v)

def RestrictsToStandard (J : Vec 4 → Vec 4 → Vec 4) : Prop :=
  ∀ p, p ∈ N → ∀ v, TangentToN v → J p v = ![ -(v 1), v 0, 0, 0 ]

theorem main :
    (∀ p v, J4 p (J4 p v) = -v) ∧
    (¬ Integrable J4) ∧
    PreservesN J4 ∧
    RestrictsToStandard J4 ∧
    Integrable J2 := by
  sorry

end OMA.S_mo_480436
