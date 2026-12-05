import OMAStatements.S_mo_250089
import Mathlib
namespace OMA.S_mo_250089
private theorem casesG (g : G) : g = 1 ∨ g = t ∨ g = t*t ∨ g = s ∨ g = t*s ∨ g = (t*t)*s := by
  revert g
  decide
variable {L : Type*} [Field L] [Algebra ℚ L] (ε : G ≃* (L ≃ₐ[ℚ] L))
private theorem act_mul (g h : G) (u : U L) : act ε (g*h) u = act ε g (act ε h u) := by
  apply Units.ext
  apply Subtype.ext
  change ε (g*h) (u.val : L) = ε g (ε h (u.val : L))
  rw [map_mul]
  rfl
private theorem edges (f : G → U L) (h1 : f 1 = 1) (a b : U L)
    (hs : ∀ g, f (g*s) = f g * act ε g a) (ht : ∀ g, f (g*t) = f g * act ε g b) :
    ∀ g h, f (g*h) = f g * act ε g (f h) := by
  intro g h
  have one : f (g*1) = f g * act ε g (f 1) := by simp [h1]
  have step (k x : G) (v : U L) (H : ∀ j, f (j*x) = f j * act ε j v)
      (hk : f (g*k) = f g * act ε g (f k)) : f (g*(k*x)) = f g * act ε g (f (k*x)) := by
    rw [← mul_assoc, H, hk, H, map_mul, act_mul, mul_assoc]
  have T : f (g*t) = f g * act ε g (f t) := by simpa using step 1 t b ht one
  have TT := step t t b ht T
  rcases casesG h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact one
  · exact T
  · exact TT
  · simpa using step 1 s a hs one
  · exact step t s a hs T
  · exact step (t*t) s a hs TT
private theorem recover (f : cocycles ε) : recipe ε (evalPair ε f) = f.val := by
  have hf : ∀ g h, f.val (g*h) = f.val g * act ε g (f.val h) := f.property
  have h1 : f.val 1 = 1 := by
    have H := hf 1 1
    have A : act ε 1 (f.val 1) = f.val 1 := by
      apply Units.ext
      apply Subtype.ext
      change ε 1 _ = _
      rw [map_one]
      rfl
    apply mul_left_cancel (a := f.val 1)
    simpa only [one_mul, A, mul_one] using H.symm
  funext g
  rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [recipe, evalPair, h1, hf]
end OMA.S_mo_250089
open OMA.S_mo_250089

theorem OMA.solution : type_of% @OMA.S_mo_250089.main := by
  intro L _ _ _ _ ε
  have hi : Function.Injective (evalPair ε) := by
    intro f k h
    apply Subtype.ext
    rw [← recover ε f, ← recover ε k, h]
  refine ⟨hi, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨f, rfl⟩
      intro g
      rw [recover]
      exact ⟨f.property g s, f.property g t⟩
    · intro hp
      have H := edges ε (recipe ε p) (by simp [recipe]) p.1 p.2 (fun g => (hp g).1) (fun g => (hp g).2)
      refine ⟨⟨recipe ε p, H⟩, ?_⟩
      apply Prod.ext <;> simp +decide [evalPair, recipe]
  · let d : U L →* cocycles ε :=
      { toFun := fun u => ⟨fun g => act ε g u * u⁻¹, by
          intro g h
          change act ε (g*h) u * u⁻¹ = (act ε g u * u⁻¹) * act ε g (act ε h u * u⁻¹)
          rw [act_mul, map_mul, map_inv]
          simp [mul_assoc, mul_comm, mul_left_comm]⟩
        map_one' := by apply Subtype.ext; funext g; change act ε g 1 * (1 : U L)⁻¹ = 1; simp
        map_mul' := by
          intro u v
          apply Subtype.ext
          funext g
          change act ε g (u*v) * (u*v)⁻¹ = (act ε g u * u⁻¹) * (act ε g v * v⁻¹)
          simp [mul_comm, mul_left_comm, mul_assoc] }
    let e := MulEquiv.ofBijective (evalPair ε).rangeRestrict ⟨fun _ _ h => hi (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
    let E := QuotientGroup.congr d.range (d.range.map (evalPair ε).rangeRestrict) e rfl
    exact ⟨d, fun _ _ => rfl, E, fun _ => rfl, Nat.card_congr E.toEquiv⟩
