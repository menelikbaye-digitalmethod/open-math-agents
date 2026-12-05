import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Reduced classes for primes in subintervals

The finite lift computes the density of the integral affine residue conditions.
The prime estimate applies to unions of reduced classes of the lifted modulus.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ C K x : ℝ, 0 ≤ C → 0 < K → 0 < x →
  ∃ W : ℝ, 3 ≤ W ∧ ∀ w : ℝ, W ≤ w →
  ∀ (m : ℕ) (R V : ℝ), 3 ≤ m → (m : ℝ) ≤ Real.exp (K * (Real.log w) ^ 3) →
  Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ R →
  x / (16 * w ^ (2 * C + 10)) ≤ V / R → V / R ≤ w ^ (-(2 * C + 10)) →
  ∀ (Q : ℕ) (E S : Finset ℕ) (ρ : ∀ t : ℕ, ZMod t),
  0 < Q → (Q : ℝ) ≤ w ^ (2 * C) → (∀ u ∈ E, u < Q ∧ u.Coprime Q) →
  (∀ t ∈ S, t.Prime ∧ t < m ∧ ¬ t ∣ Q ∧ ρ t ≠ 0) →
  let J := Nat.primesLE ⌊R + V⌋₊ \ Nat.primesLE ⌊R⌋₊
  (19 / 20 : ℝ) * ((J.card : ℝ) * ((E.card : ℝ) / Q.totient)) * (∏ t ∈ S, (1 - ((t : ℝ) - 1)⁻¹)) ≤
  ((J.filter fun p => p % Q ∈ E ∧ ∀ t ∈ S, (p : ZMod t) ≠ ρ t).card : ℝ)

def H2 : Prop := ∀ (D : ℕ) (A B : ℤ) (a : ℕ → ℕ),
  0 < D → IsUnit (A : ZMod D) → IsUnit (B : ZMod D) →
  ∃ Q : ℕ, 0 < Q ∧ Q ≤ D ^ 2 ∧ (∀ t : ℕ, t.Prime → (t ∣ Q ↔ t ∣ D)) ∧
  ∃ E : Finset ℕ, (∀ u ∈ E, u < Q ∧ u.Coprime Q) ∧ ((E.card : ℝ) / Q.totient = 1 / (D : ℝ)) ∧
    ∀ p : ℕ, p % Q ∈ E ↔ (D : ℤ) ∣ A + B * (p : ℤ) ∧
      ∀ t ∈ D.primeFactors, (((A + B * (p : ℤ)) / (D : ℤ)) : ZMod t) ≠ (a t : ZMod t)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 C K x hC hK hx
  obtain ⟨W, hW, h⟩ := h1 C K x hC hK hx
  refine ⟨W, hW, ?_⟩
  intro w hw m R V hm hm' hR hV hV' D A B a hD hDw hA hB S ρ hS
  obtain ⟨Q, hQ, hsize, hprime, E, hE, hf, he⟩ := h2 D A B a hD hA hB
  have hwpos : 0 < w := by linarith
  have hqsize : (Q : ℝ) ≤ w ^ (2 * C) := by
    calc
      (Q : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hsize
      _ ≤ (w ^ C) ^ 2 := by gcongr
      _ = _ := by rw [pow_two, ← Real.rpow_add hwpos]; congr 1; ring
  have hh := h w hw m R V hm hm' hR hV hV' Q E S ρ hQ hqsize hE
    (fun t ht => ⟨(hS t ht).1, (hS t ht).2.1, fun hdiv => (hS t ht).2.2.1 ((hprime t (hS t ht).1).1 hdiv), (hS t ht).2.2.2⟩)
  simp only [hf, mul_one_div] at hh
  have transport (J : Finset ℕ) :
      (J >>= fun n => (pure (n : ℤ) : Finset ℤ)) = J.image (fun n : ℕ => (n : ℤ)) := by
    rw [bind_pure_comp, Finset.fmap_def]
    congr 1
    exact Subsingleton.elim _ _
  dsimp only
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by intro i j h; change (i : ℤ) = (j : ℤ) at h; exact_mod_cast h
  try rw [transport, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  simpa only [he, and_assoc, Int.cast_natCast] using hh

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
