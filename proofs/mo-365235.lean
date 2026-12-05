import OMAStatements.S_mo_365235
import Mathlib

namespace OMA.W239

lemma sum_ad {M : Type*} [AddCommMonoid M] {ι : Type*} [DecidableEq ι] (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ))
    (a : ι →₀ ℕ) (F : (ι →₀ ℕ) × (ι →₀ ℕ) → M) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (e a), F q = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, F (e p.1, e p.2) := by
  symm
  refine Finset.sum_equiv ((e : (ι →₀ ℕ) ≃ (ι →₀ ℕ)).prodCongr (e : (ι →₀ ℕ) ≃ (ι →₀ ℕ))) ?_ ?_
  · intro p
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Equiv.prodCongr_apply, Prod.map, AddEquiv.coe_toEquiv]
    rw [← map_add, e.injective.eq_iff]
  · intro p _
    rfl

lemma ad_eq_zero {ι : Type*} (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (a : ι →₀ ℕ) : e a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply e.injective
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

variable {k : Type*} [Field k] {ι : Type*}

lemma mulkey [DecidableEq ι] (c : Multiplicative (ι →₀ ℕ) →* k) (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ))
    (F G : (ι →₀ ℕ) → k)
    (hf : ∀ a, c (Multiplicative.ofAdd a) * F a = c (Multiplicative.ofAdd (e a)) * F (e a))
    (hg : ∀ a, c (Multiplicative.ofAdd a) * G a = c (Multiplicative.ofAdd (e a)) * G (e a))
    (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, F p.1 * G p.2 =
      c (Multiplicative.ofAdd (e a)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (e a), F p.1 * G p.2 := by
  rw [sum_ad e a, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : c (Multiplicative.ofAdd a) =
      c (Multiplicative.ofAdd p.1) * c (Multiplicative.ofAdd p.2) := by
    rw [← map_mul, ← ofAdd_add, hp]
  have h2 : c (Multiplicative.ofAdd (e a)) =
      c (Multiplicative.ofAdd (e p.1)) * c (Multiplicative.ofAdd (e p.2)) := by
    rw [← map_mul, ← ofAdd_add, ← map_add, hp]
  rw [h1, h2]
  calc c (Multiplicative.ofAdd p.1) * c (Multiplicative.ofAdd p.2) * (F p.1 * G p.2)
      = (c (Multiplicative.ofAdd p.1) * F p.1) * (c (Multiplicative.ofAdd p.2) * G p.2) := by ring
    _ = (c (Multiplicative.ofAdd (e p.1)) * F (e p.1)) *
          (c (Multiplicative.ofAdd (e p.2)) * G (e p.2)) := by rw [hf, hg]
    _ = _ := by ring

end OMA.W239

namespace OMA.W239

def polA (k : Type*) [Field k] (ι : Type*) (c : Multiplicative (ι →₀ ℕ) →* k)
    (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ))) : Subalgebra k (MvPolynomial ι k) where
  carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ, c (Multiplicative.ofAdd a) * MvPolynomial.coeff a f =
    c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) f}
  mul_mem' := by
    classical
    intro f g hf hg e he a
    simp only [MvPolynomial.coeff_mul]
    exact OMA.W239.mulkey c e _ _ (hf e he) (hg e he) a
  add_mem' := by
    intro f g hf hg e he a
    simp only [MvPolynomial.coeff_add, mul_add]
    rw [hf e he a, hg e he a]
  algebraMap_mem' := by
    classical
    intro r e he a
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    by_cases ha : a = 0
    · subst ha; simp
    · have : ¬ (0 = e a) := fun h => ha ((OMA.W239.ad_eq_zero e a).mp h.symm)
      simp [Ne.symm ha, this]

def serA (k : Type*) [Field k] (ι : Type*) (c : Multiplicative (ι →₀ ℕ) →* k)
    (E : Set ((ι →₀ ℕ) ≃+ (ι →₀ ℕ))) : Subalgebra k (MvPowerSeries ι k) where
  carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ, c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a f =
    c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) f}
  mul_mem' := by
    classical
    intro f g hf hg e he a
    simp only [MvPowerSeries.coeff_mul]
    exact OMA.W239.mulkey c e _ _ (hf e he) (hg e he) a
  add_mem' := by
    intro f g hf hg e he a
    simp only [map_add, mul_add]
    rw [hf e he a, hg e he a]
  algebraMap_mem' := by
    classical
    intro r e he a
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.coeff_C]
    by_cases ha : a = 0
    · subst ha; simp
    · have : ¬ (e a = 0) := fun h => ha ((OMA.W239.ad_eq_zero e a).mp h)
      simp [ha, this]

end OMA.W239

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k _ ι c E
  exact ⟨⟨OMA.W239.polA k ι c E, fun f => Iff.rfl⟩, ⟨OMA.W239.serA k ι c E, fun f => Iff.rfl⟩⟩
