import OMAStatements.S_mo_207096
import Mathlib

namespace OMA.Aux207096

open OMA.S_mo_207096
open scoped Pointwise

theorem np_of {n : ℕ} {A : Finset (Fin n → ℕ)} {ι : Type} (t : Finset ι) (w : ι → ℚ)
    (z : ι → Fin n → ℕ) (hw : ∀ i ∈ t, 0 ≤ w i) (hz : ∀ i ∈ t, z i ∈ A)
    (h1 : ∑ i ∈ t, w i = 1) (v : Fin n → ℚ) (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ j, ∑ i ∈ t, w i * (z i j : ℚ) ≤ v j) : v ∈ NP A := by
  classical
  refine ⟨hv0, fun a => ∑ i ∈ t.filter (fun i => z i = a), w i, ?_, ?_, ?_⟩
  · intro a _
    exact Finset.sum_nonneg (fun i hi => hw i (Finset.mem_filter.mp hi).1)
  · rw [Finset.sum_fiberwise_of_maps_to hz w]; exact h1
  · intro j
    have key : ∑ a ∈ A, (∑ i ∈ t.filter (fun i => z i = a), w i) * (a j : ℚ)
        = ∑ i ∈ t, w i * (z i j : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hz (fun i => w i * (z i j : ℚ))]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(Finset.mem_filter.mp hi).2]
    rw [key]; exact hv j

theorem np_add {n : ℕ} (A B : Finset (Fin n → ℕ)) : NP (A + B) = NP A + NP B := by
  classical
  ext v
  rw [Set.mem_add]
  constructor
  · rintro ⟨hv0, e, he0, he1, hev⟩
    have hdec : ∀ g ∈ A + B, ∃ a b, a ∈ A ∧ b ∈ B ∧ a + b = g := by
      intro g hg
      obtain ⟨a, ha, b, hb, h⟩ := Finset.mem_add.mp hg
      exact ⟨a, b, ha, hb, h⟩
    choose! α β hα hβ hαβ using hdec
    have hx0 : ∀ j, 0 ≤ ∑ g ∈ A + B, e g * (α g j : ℚ) := fun j =>
      Finset.sum_nonneg (fun g hg => mul_nonneg (he0 g hg) (Nat.cast_nonneg _))
    have hy0 : ∀ j, 0 ≤ ∑ g ∈ A + B, e g * (β g j : ℚ) := fun j =>
      Finset.sum_nonneg (fun g hg => mul_nonneg (he0 g hg) (Nat.cast_nonneg _))
    have key : ∀ j, ∑ g ∈ A + B, e g * (β g j : ℚ)
        ≤ v j - ∑ g ∈ A + B, e g * (α g j : ℚ) := by
      intro j
      have h2 : ∑ g ∈ A + B, e g * (g j : ℚ)
          = ∑ g ∈ A + B, e g * (α g j : ℚ) + ∑ g ∈ A + B, e g * (β g j : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g hg => ?_)
        have h3 := congrFun (hαβ g hg) j
        simp only [Pi.add_apply] at h3
        rw [← h3]; push_cast; ring
      have h4 := hev j
      linarith
    refine ⟨fun j => ∑ g ∈ A + B, e g * (α g j : ℚ), ?_,
      fun j => v j - ∑ g ∈ A + B, e g * (α g j : ℚ), ?_, ?_⟩
    · exact np_of (A + B) e α he0 hα he1 _ hx0 (fun j => le_rfl)
    · exact np_of (A + B) e β he0 hβ he1 _ (fun j => le_trans (hy0 j) (key j)) key
    · ext j; simp only [Pi.add_apply]; ring
  · rintro ⟨x, ⟨hx0, c, hc0, hc1, hcx⟩, y, ⟨hy0, d, hd0, hd1, hdy⟩, rfl⟩
    refine np_of (A ×ˢ B) (fun p => c p.1 * d p.2) (fun p => p.1 + p.2) ?_ ?_ ?_ (x + y)
      (fun j => add_nonneg (hx0 j) (hy0 j)) ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      exact mul_nonneg (hc0 _ hp.1) (hd0 _ hp.2)
    · intro p hp
      rw [Finset.mem_product] at hp
      exact Finset.add_mem_add hp.1 hp.2
    · rw [Finset.sum_product]
      simp only [← Finset.mul_sum, hd1, mul_one]
      exact hc1
    · intro j
      rw [Finset.sum_product]
      have e1 : ∀ a b : Fin n → ℕ, c a * d b * (((a + b) j : ℕ) : ℚ)
          = (c a * (a j : ℚ)) * d b + c a * (d b * (b j : ℚ)) := by
        intro a b; simp only [Pi.add_apply]; push_cast; ring
      have key : ∑ a ∈ A, ∑ b ∈ B, c a * d b * (((a + b) j : ℕ) : ℚ)
          = ∑ a ∈ A, c a * (a j : ℚ) + ∑ b ∈ B, d b * (b j : ℚ) := by
        calc ∑ a ∈ A, ∑ b ∈ B, c a * d b * (((a + b) j : ℕ) : ℚ)
            = ∑ a ∈ A, ((c a * (a j : ℚ)) * ∑ b ∈ B, d b
                + c a * ∑ b ∈ B, d b * (b j : ℚ)) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun b _ => e1 a b)
          _ = ∑ a ∈ A, c a * (a j : ℚ) + ∑ b ∈ B, d b * (b j : ℚ) := by
              simp only [Finset.sum_add_distrib, hd1, mul_one, ← Finset.sum_mul, hc1, one_mul]
      have h5 := add_le_add (hcx j) (hdy j)
      rw [← key] at h5
      exact h5

theorem np_convex {n : ℕ} {A : Finset (Fin n → ℕ)} {x y : Fin n → ℚ} (hx : x ∈ NP A)
    (hy : y ∈ NP A) (s t : ℚ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • x + t • y ∈ NP A := by
  obtain ⟨hx0, c, hc0, hc1, hcx⟩ := hx
  obtain ⟨hy0, d, hd0, hd1, hdy⟩ := hy
  refine ⟨fun j => ?_, fun a => s * c a + t * d a, fun a ha => ?_, ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hx0 j)) (mul_nonneg ht (hy0 j))
  · exact add_nonneg (mul_nonneg hs (hc0 a ha)) (mul_nonneg ht (hd0 a ha))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1, hd1]; linarith
  · have key : ∑ a ∈ A, (s * c a + t * d a) * (a j : ℚ)
        = s * ∑ a ∈ A, c a * (a j : ℚ) + t * ∑ a ∈ A, d a * (a j : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [key]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcx j) hs) (mul_le_mul_of_nonneg_left (hdy j) ht)

end OMA.Aux207096

open OMA.S_mo_207096 OMA.Aux207096 in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_207096.main := by
  intro n A B
  rw [np_add, np_add, np_add, np_add]
  ext v
  simp only [Set.mem_add]
  constructor
  · rintro ⟨p, ⟨x1, h1, x2, h2, rfl⟩, q, ⟨r, ⟨y1, k1, y2, k2, rfl⟩, y3, k3, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℚ) • x1 + (1 / 2 : ℚ) • x2,
      np_convex h1 h2 _ _ (by norm_num) (by norm_num) (by norm_num),
      (1 / 3 : ℚ) • y1 + (2 / 3 : ℚ) • ((1 / 2 : ℚ) • y2 + (1 / 2 : ℚ) • y3),
      np_convex k1 (np_convex k2 k3 _ _ (by norm_num) (by norm_num) (by norm_num)) _ _
        (by norm_num) (by norm_num) (by norm_num), ?_⟩
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + x, ⟨x, hx, x, hx, rfl⟩, y + y + y, ⟨y + y, ⟨y, hy, y, hy, rfl⟩, y, hy, rfl⟩, ?_⟩
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
