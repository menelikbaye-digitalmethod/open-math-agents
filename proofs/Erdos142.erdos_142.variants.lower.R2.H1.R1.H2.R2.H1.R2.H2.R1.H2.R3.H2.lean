import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3
import Mathlib

namespace OMA.PopDiff
open Finset

theorem no_ap4 {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 4)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D)
    (h3 : u + 3 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  have hk : (1 : ℕ∞) < (4 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

end OMA.PopDiff

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3.H2 := by
  classical
  intro N A hA hfree
  set T := (A ×ˢ Finset.Icc 1 N).filter
    (fun p : ℕ × ℕ => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2) with hT
  set Q := (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 % 12 = p.2 % 12) with hQ
  have hTmem : ∀ p ∈ T, p.1 ∈ A ∧ 0 < p.2 ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hp
    obtain ⟨h5, h6⟩ := mem_product.mp h1
    exact ⟨h5, (mem_Icc.mp h6).1, h2, h3, h4⟩
  -- Q as sum of squares
  have hQcard : Q.card = ∑ r : Fin 12, (A.filter (fun x => x % 12 = r.val)).card ^ 2 := by
    rw [hQ, card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => (⟨p.1 % 12, Nat.mod_lt _ (by norm_num)⟩ : Fin 12))
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    rw [pow_two, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product, Fin.ext_iff]
    constructor
    · rintro ⟨⟨⟨a, b⟩, e⟩, e'⟩
      exact ⟨⟨a, e'⟩, ⟨b, by omega⟩⟩
    · rintro ⟨⟨a, e⟩, ⟨b, e'⟩⟩
      exact ⟨⟨⟨a, b⟩, by omega⟩, e⟩
  -- five disjoint families inside Q
  set I1 := T.image (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) with hI1
  set I2 := T.image (fun p : ℕ × ℕ => (p.1 + p.2, p.1 + 2 * p.2)) with hI2
  set I3 := T.image (fun p : ℕ × ℕ => (p.1 + p.2, p.1)) with hI3
  set I4 := T.image (fun p : ℕ × ℕ => (p.1 + 2 * p.2, p.1 + p.2)) with hI4
  set I5 := A.image (fun a : ℕ => (a, a)) with hI5
  have c1 : I1.card = T.card := card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega)
  have c2 : I2.card = T.card := card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega)
  have c3 : I3.card = T.card := card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega)
  have c4 : I4.card = T.card := card_image_of_injective _ (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega)
  have c5 : I5.card = A.card := card_image_of_injective _ (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1)
  have key : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 + q.2 → p.2 = q.2 → False := by
    intro p hp q hq e1 e2
    obtain ⟨_, _, _, hp3, _⟩ := hTmem p hp
    obtain ⟨hq0, hqt, hq1, hq2, _⟩ := hTmem q hq
    refine OMA.PopDiff.no_ap4 hfree hqt hq0 hq1 hq2 ?_
    have : q.1 + 3 * q.2 = p.1 + 2 * p.2 := by omega
    rw [this]; exact hp3
  have hsub : I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5 ⊆ Q := by
    intro z hz
    simp only [mem_union, hI1, hI2, hI3, hI4, hI5, mem_image] at hz
    rw [hQ, mem_filter, mem_product]
    rcases hz with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨a, ha, rfl⟩
    · obtain ⟨h0, _, h1, h2, h3⟩ := hTmem p hp
      exact ⟨⟨h0, h1⟩, by simp only; omega⟩
    · obtain ⟨h0, _, h1, h2, h3⟩ := hTmem p hp
      exact ⟨⟨h1, h2⟩, by simp only; omega⟩
    · obtain ⟨h0, _, h1, h2, h3⟩ := hTmem p hp
      exact ⟨⟨h1, h0⟩, by simp only; omega⟩
    · obtain ⟨h0, _, h1, h2, h3⟩ := hTmem p hp
      exact ⟨⟨h2, h1⟩, by simp only; omega⟩
    · exact ⟨⟨ha, ha⟩, rfl⟩
  have d12 : Disjoint I1 I2 := by
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    obtain ⟨q, hq, e⟩ := mem_image.mp h2
    simp only [Prod.mk.injEq] at e
    exact key p hp q hq (by omega) (by omega)
  have d34 : Disjoint I3 I4 := by
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    obtain ⟨q, hq, e⟩ := mem_image.mp h2
    simp only [Prod.mk.injEq] at e
    exact key p hp q hq (by omega) (by omega)
  have hlt : ∀ z ∈ I1 ∪ I2, z.1 < z.2 := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      have := (hTmem p hp).2.1
      simp only; omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      have := (hTmem p hp).2.1
      simp only; omega
  have hgt : ∀ z ∈ I3 ∪ I4, z.2 < z.1 := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      have := (hTmem p hp).2.1
      simp only; omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      have := (hTmem p hp).2.1
      simp only; omega
  have heq : ∀ z ∈ I5, z.1 = z.2 := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    rfl
  have dA : Disjoint (I1 ∪ I2) (I3 ∪ I4) := by
    rw [disjoint_left]
    intro z h1 h2
    have := hlt z h1
    have := hgt z h2
    omega
  have dB : Disjoint (I1 ∪ I2 ∪ (I3 ∪ I4)) I5 := by
    rw [disjoint_left]
    intro z h1 h2
    have e := heq z h2
    rcases mem_union.mp h1 with h | h
    · have := hlt z h; omega
    · have := hgt z h; omega
  have hcard : (I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5).card = 4 * T.card + A.card := by
    have e : I1 ∪ I2 ∪ I3 ∪ I4 ∪ I5 = (I1 ∪ I2 ∪ (I3 ∪ I4)) ∪ I5 := by
      simp only [union_assoc]
    rw [e, card_union_of_disjoint dB, card_union_of_disjoint dA, card_union_of_disjoint d12,
      card_union_of_disjoint d34, c1, c2, c3, c4, c5]
    ring
  rw [← hQcard, ← hcard]
  exact card_le_card hsub
