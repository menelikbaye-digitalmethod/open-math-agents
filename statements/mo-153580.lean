import Mathlib

/-! # Effect of Hecke transform on the Mumford–Tate group
Source: https://mathoverflow.net/questions/153580 -/

namespace OMA.S_mo_153580

variable {Q A X : Type*} [Group Q] [Group A] [MulAction Q X]

def uniformRel (ι : Q →* A) (K : Subgroup A) (u v : X × A) : Prop :=
  ∃ q : Q, ∃ k ∈ K, v.1 = q • u.1 ∧ v.2 = ι q * u.2 * k

def uniformSetoid (ι : Q →* A) (K : Subgroup A) : Setoid (X × A) where
  r := uniformRel ι K
  iseqv := by
    constructor
    · intro u
      exact ⟨1, 1, K.one_mem, by simp, by simp⟩
    · rintro u v ⟨q,k,hk,hx,ha⟩
      refine ⟨q⁻¹,k⁻¹,K.inv_mem hk,?_,?_⟩
      · rw [hx, ← mul_smul]; simp
      · rw [ha, map_inv]; group
    · rintro u v w ⟨q,k,hk,hx,ha⟩ ⟨r,l,hl,hy,hb⟩
      refine ⟨r*q,k*l,K.mul_mem hk hl,?_,?_⟩
      · rw [hy,hx,mul_smul]
      · rw [hb,ha,map_mul]; group

abbrev Sh (ι : Q →* A) (K : Subgroup A) := Quotient (uniformSetoid (X := X) ι K)

def point (ι : Q →* A) (K : Subgroup A) (x : X) (a : A) : Sh (X := X) ι K :=
  Quotient.mk _ (x,a)

def commonLevel (K : Subgroup A) (γ : A) : Subgroup A :=
  K ⊓ K.comap ((MulAut.conj γ⁻¹).toMonoidHom)

def firstMap (ι : Q →* A) (K : Subgroup A) (γ : A) :
    Sh (X := X) ι (commonLevel K γ) → Sh (X := X) ι K :=
  Quotient.lift (fun u : X × A => point ι K u.1 u.2) (by
    rintro u v ⟨q,k,hk,hx,ha⟩
    exact Quotient.sound (s := uniformSetoid ι K) ⟨q,k,hk.1,hx,ha⟩)

def secondMap (ι : Q →* A) (K : Subgroup A) (γ : A) :
    Sh (X := X) ι (commonLevel K γ) → Sh (X := X) ι K :=
  Quotient.lift (fun u : X × A => point ι K u.1 (u.2 * γ)) (by
    rintro u v ⟨q,k,hk,hx,ha⟩
    have h : γ⁻¹ * k * γ ∈ K := by
      have h' := hk.2
      change γ⁻¹ * k * (γ⁻¹)⁻¹ ∈ K at h'
      simpa using h'
    refine Quotient.sound (s := uniformSetoid ι K) ⟨q,γ⁻¹*k*γ,h,hx,?_⟩
    change v.2 * γ = ι q * (u.2 * γ) * (γ⁻¹ * k * γ)
    rw [ha]; group)

def piece (ι : Q →* A) (K : Subgroup A) (Y : Set X) (a : A) :
    Set (Sh (X := X) ι K) := (fun y => point ι K y a) '' Y

def hecke (ι : Q →* A) (K : Subgroup A) (γ : A) (Z : Set (Sh (X := X) ι K)) :=
  secondMap ι K γ '' (firstMap ι K γ ⁻¹' Z)

/-- In the Shimura uniformization take `Q = G(ℚ)`, `A = G(𝔸_f)`, and `Y`
a component of the subdomain. Apply the group formula to the generic locus,
using rational equivariance of pointwise Mumford–Tate groups. -/
theorem main : ∀ (ι : Q →* A) (K : Subgroup A) (γ a : A)
    (Y Ygen : Set X) (mt : X → Subgroup Q) (H : Subgroup Q),
    Ygen ⊆ Y → (∀ y ∈ Ygen, mt y = H) →
    (∀ q : Q, ∀ x : X, mt (q • x) = (mt x).map (MulAut.conj q).toMonoidHom) →
    hecke ι K γ (piece ι K Y a) = ⋃ k : K, piece ι K Y (a * k * γ) ∧
    ∀ (k : K) (y : X) (_ : y ∈ Ygen) (x : X) (b : A),
      point ι K x b = point ι K y (a * k * γ) →
      ∃ (q : Q) (l : K), x = q • y ∧ b = ι q * (a * k * γ) * l ∧
        mt x = H.map (MulAut.conj q).toMonoidHom := by sorry

end OMA.S_mo_153580
