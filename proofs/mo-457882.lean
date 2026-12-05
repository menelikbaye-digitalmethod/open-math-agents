import OMAStatements.S_mo_457882
import Mathlib

namespace OMA.P_mo_457882

open Matrix

variable {R : Type} [CommRing R]

/-- upper elementary matrix -/
def U (a : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

/-- lower elementary matrix -/
def L (a : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, 0; a, 1], by simp [det_fin_two]⟩

lemma U_add (a b : R) : U (a + b) = U a * U b := by
  apply Subtype.ext
  show (!![1, a + b; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] * !![1, b; 0, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

lemma L_add (a b : R) : L (a + b) = L a * L b := by
  apply Subtype.ext
  show (!![1, 0; a + b, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] * !![1, 0; b, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

lemma U_zero : U (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]

lemma L_zero : L (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]

section hom

variable {H : Type} [Group H] (φ : SpecialLinearGroup (Fin 2) R →* H)

lemma map_U_nsmul (b : R) (n : ℕ) : φ (U (n • b)) = φ (U b) ^ n := by
  induction n with
  | zero => simp [U_zero]
  | succ n ih => rw [succ_nsmul, U_add, map_mul, ih, pow_succ]

lemma map_L_nsmul (b : R) (n : ℕ) : φ (L (n • b)) = φ (L b) ^ n := by
  induction n with
  | zero => simp [L_zero]
  | succ n ih => rw [succ_nsmul, L_add, map_mul, ih, pow_succ]

variable [Finite H] (hu : IsUnit ((Nat.card H : ℕ) : R))
include hu

lemma map_U (a : R) : φ (U a) = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have e : a = (Nat.card H) • (v * a) := by
    rw [nsmul_eq_mul, ← mul_assoc, hv, one_mul]
  rw [e, map_U_nsmul, pow_card_eq_one']

lemma map_L (a : R) : φ (L a) = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have e : a = (Nat.card H) • (v * a) := by
    rw [nsmul_eq_mul, ← mul_assoc, hv, one_mul]
  rw [e, map_L_nsmul, pow_card_eq_one']

/-- an element with invertible upper left entry is a product of elementary matrices -/
lemma map_of_unit (g : SpecialLinearGroup (Fin 2) R) (a' : R) (h1 : g 0 0 * a' = 1) :
    φ g = 1 := by
  have h2 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [det_fin_two] at this
  have e : g = L (g 1 0 * a') * (U (g 0 0) * L (-a') * U (g 0 0)) * (U (-1) * L 1 * U (-1)) *
      U (g 0 1 * a') := by
    apply Subtype.ext
    show (g : Matrix (Fin 2) (Fin 2) R) = !![1, 0; g 1 0 * a', 1] *
      (!![1, g 0 0; 0, 1] * !![1, 0; -a', 1] * !![1, g 0 0; 0, 1]) *
      (!![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1]) * !![1, g 0 1 * a'; 0, 1]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  rw [e]
  simp only [map_mul, map_U φ hu, map_L φ hu, mul_one]

lemma map_all [IsLocalRing R] (g : SpecialLinearGroup (Fin 2) R) : φ g = 1 := by
  have h2 : g 0 0 * g 1 1 + -(g 0 1 * g 1 0) = 1 := by
    have := g.det_coe
    rw [det_fin_two] at this
    linear_combination this
  have hunit : IsUnit (g 0 0 * g 1 1 + -(g 0 1 * g 1 0)) := by rw [h2]; exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with h | h
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left h).exists_right_inv
    exact map_of_unit φ hu g a' ha'
  · have hc : IsUnit (g 1 0) := isUnit_of_mul_isUnit_right ((IsUnit.neg_iff _).1 h)
    obtain ⟨c', hc'⟩ := hc.exists_right_inv
    have key : φ (U (-1) * L 1 * U (-1) * g) = 1 := by
      apply map_of_unit φ hu _ (-c')
      have e : (U (-1) * L 1 * U (-1) * g : SpecialLinearGroup (Fin 2) R) 0 0 = -(g 1 0) := by
        show ((!![1, -1; 0, 1] * !![1, 0; 1, 1] * !![1, -1; 0, 1] *
          (g : Matrix (Fin 2) (Fin 2) R)) : Matrix (Fin 2) (Fin 2) R) 0 0 = -(g 1 0)
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e]
      linear_combination hc'
    simpa only [map_mul, map_U φ hu, map_L φ hu, one_mul] using key

end hom

lemma card_unit (p : ℕ) [Fact p.Prime] (m : ℕ) (h : ¬ p ∣ m) : IsUnit ((m : ℕ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h

/-- every homomorphism from PSL_2(Z_p) to a finite group of order prime to p is trivial -/
lemma hom_trivial (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [Finite H]
    (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] →* H) (h : ¬ p ∣ Nat.card H)
    (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p]) : f x = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact map_all (f.comp (QuotientGroup.mk' _)) (card_unit p _ h) g

end OMA.P_mo_457882

theorem OMA.solution : type_of% @OMA.S_mo_457882.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · rintro ⟨H, _, _, f, hf, hp, K, -, hK⟩
    apply hK
    have : Subsingleton H := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      rw [OMA.P_mo_457882.hom_trivial p f hp x, OMA.P_mo_457882.hom_trivial p f hp y]
    infer_instance
  · intro N hN hfin hp
    rw [eq_top_iff]
    intro x _
    have h := OMA.P_mo_457882.hom_trivial p (QuotientGroup.mk' N) hp x
    exact (QuotientGroup.eq_one_iff x).1 h
