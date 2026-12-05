import OMAStatements.S_mo_444604
import Mathlib
open OMA.S_mo_444604
namespace Counter
noncomputable section
abbrev K := ZMod 2
abbrev R := Polynomial K
abbrev A := TrivSqZeroExt R R
abbrev G := Multiplicative (ZMod 2)
def act : G →* (A ≃ₐ[K] A) := 1
lemma map_act (g : G) (x : Aˣ) : Units.map (act g).toMonoidHom x = x := rfl
def v (p : R) : A := ⟨1,p⟩
lemma vv (p : R) : v p * v p = 1 := by
  apply TrivSqZeroExt.ext
  · change (1:R)*1=1
    exact one_mul _
  · change (1:R) • p + MulOpposite.op (1:R) • p = 0
    rw [one_smul, show MulOpposite.op (1:R) = 1 by rfl, one_smul, CharTwo.add_self_eq_zero]
def u (p : R) : Aˣ := ⟨v p,v p,vv p,vv p⟩
def c (p : R) : Coc act := ⟨fun g => if g.toAdd = 0 then 1 else u p, by
  intro g h
  have cases2 : ∀ x : K, x = 0 ∨ x = 1 := by decide
  have hu : u p * u p = 1 := Units.ext (vv p)
  rw [map_act]
  rcases cases2 g.toAdd with hg|hg <;> rcases cases2 h.toAdd with hh|hh <;> simp [hg, hh, hu, show (1:ZMod 2)+1=0 by decide]⟩
def readClass : Quot (change act) → Aˣ := Quot.lift (fun c => c.val (Multiplicative.ofAdd 1)) (by
  intro a b hab
  obtain ⟨u,hu⟩ := hab
  have h := hu (Multiplicative.ofAdd 1)
  rw [map_act] at h
  exact mul_right_cancel h.symm)
end
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444604.main) := by
  intro H
  haveI := H K A G act
  have hi : Function.Injective (fun p : R => Quot.mk (change act) (c p)) := by
    intro p q e
    have h := congrArg Counter.readClass e
    have h' : u p = u q := by simpa [Counter.readClass,c] using h
    exact congrArg (fun x : Aˣ => (x.val).snd) h'
  exact Infinite.not_finite (Finite.of_injective _ hi)
