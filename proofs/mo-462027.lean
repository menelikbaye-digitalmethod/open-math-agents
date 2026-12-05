import OMAStatements.S_mo_462027
import Mathlib


namespace OMA.P_mo_462027

abbrev Z4 := Multiplicative (Fin 4 → ℤ)

/-- Doubling the first coordinate. -/
def dblA : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun v := fun i => (if i = 0 then 2 else 1) * v i
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp [mul_add]

/-- The first coordinate modulo 2. -/
def parA : (Fin 4 → ℤ) →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin 4 => ℤ) 0)

def dbl : Z4 →* Z4 := AddMonoidHom.toMultiplicative dblA

def par : Z4 →* Multiplicative (ZMod 2) := AddMonoidHom.toMultiplicative parA

lemma dbl_inj : Function.Injective dbl := by
  intro a b h
  have h' : ∀ i, (dbl a).toAdd i = (dbl b).toAdd i := fun i => by rw [h]
  apply Multiplicative.toAdd.injective
  funext i
  have := h' i
  simp [dbl, dblA, toAdd_ofAdd] at this
  split_ifs at this <;> omega

lemma par_surj : Function.Surjective par := by
  intro y
  refine ⟨Multiplicative.ofAdd (fun _ => ((Multiplicative.toAdd y).val : ℤ)), ?_⟩
  apply Multiplicative.toAdd.injective
  simp [par, parA]

lemma range_eq : dbl.range = par.ker := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    simp only [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    simp [par, parA, dbl, dblA]
    left; decide
  · intro hx
    have h0 : ((Multiplicative.toAdd x 0 : ℤ) : ZMod 2) = 0 := by
      have := congrArg Multiplicative.toAdd hx
      simpa [par, parA] using this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨c, hc⟩ := h0
    refine ⟨Multiplicative.ofAdd (fun i => if i = 0 then c else Multiplicative.toAdd x i), ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    simp [dbl, dblA, toAdd_ofAdd]
    split_ifs with hi
    · subst hi; push_cast at hc; rw [hc]
    · ring

lemma torsionFree (x : Z4) (h : x * x = 1) : x = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  have := congrArg (fun y : Z4 => Multiplicative.toAdd y i) h
  simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply] at this
  simp only [toAdd_one, Pi.zero_apply]
  omega

end OMA.P_mo_462027

open OMA.P_mo_462027 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462027.main) := by
  intro hmain
  have hN : Nonempty (par.ker ≃* Z4) :=
    ⟨((MonoidHom.ofInjective dbl_inj).trans (MulEquiv.subgroupCongr range_eq)).symm⟩
  have hQ : Nonempty (Z4 ⧸ par.ker ≃* Multiplicative (ZMod 2)) :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective par par_surj⟩
  obtain ⟨φ, ⟨e⟩⟩ := hmain Z4 par.ker (Multiplicative (ZMod 2)) hN hQ
  set g : par.ker ⋊[φ] Multiplicative (ZMod 2) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) with hg
  have hgg : g * g = 1 := by
    rw [hg, ← map_mul]
    have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rw [this, map_one]
  have hx : e.symm g = 1 := torsionFree _ (by rw [← map_mul, hgg, map_one])
  have hg1 : g = 1 := by simpa using congrArg e hx
  rw [hg] at hg1
  have := SemidirectProduct.inr_injective (φ := φ) (hg1.trans (map_one _).symm)
  exact absurd this (by decide)
