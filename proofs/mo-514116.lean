import OMAStatements.S_mo_514116
import Mathlib
open scoped Pointwise
open OMA.S_mo_514116

theorem OMA.solution : type_of% @OMA.S_mo_514116.main := by
  intro G V _ _ I D ii inv A B ma mb gen
  classical
  ext g
  change (g • (A : Set V) = A ∧ g • (B : Set V) = B) ↔ (MulAction.toPermHom G V) g = 1
  constructor
  · rintro ⟨ha,hb⟩
    have mem {T : Finset V} (h : g • (T : Set V) = T) (x : V) : g • x ∈ T ↔ x ∈ T := by
      change g • x ∈ (T : Set V) ↔ x ∈ (T : Set V)
      conv_lhs => rw [← h]
      simp
    have degree {T : Finset V} (h : g • (T : Set V) = T) (x : V) : (∑ y ∈ T, I (g • x) y) = ∑ y ∈ T, I x y := by
      symm
      apply Finset.sum_bij (fun y _ => g • y)
      · intro y hy
        exact (mem h y).2 hy
      · intro y _ z _ eq
        exact (MulAction.injective g) eq
      · intro z hz
        refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
        apply (mem h _).1
        simpa using hz
      · intro y hy
        exact (ii g x y).symm
    ext v
    change g • v = v
    induction gen v with
    | seed hv =>
      rcases hv with hv | hv
      · exact ma ((mem ha _).2 hv) hv (degree hb _)
      · exact mb ((mem hb _).2 hv) hv (degree ha _)
    | @expand F v _ unique ih =>
      apply (unique _).1
      intro w hw
      rw [← ih w hw]
      exact (inv g v w).2 ((unique v).2 rfl w hw)
  · intro h
    have fix (x : V) : g • x = x := Equiv.congr_fun h x
    have stab (T : Set V) : g • T = T := by
      ext x
      change (∃ y ∈ T, g • y = x) ↔ x ∈ T
      simp [fix]
    exact ⟨stab _, stab _⟩
