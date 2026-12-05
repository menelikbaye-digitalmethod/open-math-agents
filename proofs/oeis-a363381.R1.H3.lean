import OMAReductions.R_oeis_a363381_R1
import Mathlib

-- Step oeis-a363381.R1.H3: hypothesis H3 of reduction oeis-a363381.R1
-- Credit: @ehsanmok

namespace OMA.A363381H3
open OMA.S_oeis_a363381 OMA.R_oeis_a363381_R1

def rect (a b : ℕ) : Finset Cell :=
  ((Finset.range a) ×ˢ (Finset.range b)).image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))

theorem mem_board (n : ℕ) (x : Cell) :
    x ∈ board n ↔ ∃ p q : ℕ, p < n ∧ q < n ∧ ((p : ℤ), (q : ℤ)) = x := by
  simp only [board, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

theorem mem_copy_rect (a b : ℕ) (v x : Cell) :
    x ∈ copy (rect a b) ⟨false, false, false⟩ v ↔
      ∃ i j : ℕ, i < a ∧ j < b ∧ ((i : ℤ) + v.1, (j : ℤ) + v.2) = x := by
  simp only [copy, rect, Motion.move, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨_, ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, rfl⟩
    exact ⟨i, j, hi, hj, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨_, ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, rfl⟩

theorem div_of_lt {a i k : ℕ} (ha : 0 < a) (hi : i < a) : (i + a * k) / a = k := by
  rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hi, zero_add]

theorem rect_pattern (a b : ℕ) (ha : 0 < a) : IsPattern (a * b) (rect a b) := by
  refine ⟨?_, ?_, fun _ => ⟨false, false, false⟩,
    fun j => (((a * (j.val / a) : ℕ) : ℤ), ((b * (j.val % a) : ℕ) : ℤ)), ?_, ?_, ?_⟩
  · rw [rect, Finset.card_image_of_injective]
    · simp
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      rw [h.1, h.2]
  · intro c hc
    simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hc
    obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hc
    rw [mem_board]
    exact ⟨i, j, Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_right a (by omega)),
      Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left b ha), rfl⟩
  · intro j c hc
    rw [mem_copy_rect] at hc
    obtain ⟨i, i', hi, hi', rfl⟩ := hc
    rw [mem_board]
    have hk : j.val / a < b := (Nat.div_lt_iff_lt_mul ha).2 (lt_of_lt_of_eq j.isLt (Nat.mul_comm a b))
    have hl : j.val % a < a := Nat.mod_lt _ ha
    refine ⟨i + a * (j.val / a), i' + b * (j.val % a), ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · push_cast
      rfl
  · intro j j' hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_inter, mem_copy_rect, mem_copy_rect] at hc
    obtain ⟨⟨i, i', hi, hi', rfl⟩, ⟨k, k', hk, hk', h⟩⟩ := hc
    simp only [Prod.mk.injEq] at h
    have h1 : k + a * (j'.val / a) = i + a * (j.val / a) := by exact_mod_cast h.1
    have h2 : k' + b * (j'.val % a) = i' + b * (j.val % a) := by exact_mod_cast h.2
    have hb : 0 < b := by omega
    have e1 : j'.val / a = j.val / a := by
      rw [← div_of_lt ha hk (k := j'.val / a), h1, div_of_lt ha hi]
    have e2 : j'.val % a = j.val % a := by
      rw [← div_of_lt hb hk' (k := j'.val % a), h2, div_of_lt hb hi']
    apply hne
    apply Fin.ext
    rw [← Nat.div_add_mod j.val a, ← Nat.div_add_mod j'.val a, e1, e2]
  · intro x hx
    rw [mem_board] at hx
    obtain ⟨p, q, hp, hq, rfl⟩ := hx
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, Nat.mul_zero] at hp; omega
      · exact h
    have hqb : q / b < a := (Nat.div_lt_iff_lt_mul hb).2 hq
    have hpa : p / a < b := (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm]; exact hp)
    have hj : q / b + a * (p / a) < a * b := by nlinarith
    refine ⟨⟨q / b + a * (p / a), hj⟩, ?_⟩
    rw [mem_copy_rect]
    have e1 : (q / b + a * (p / a)) / a = p / a := div_of_lt ha hqb
    have e2 : (q / b + a * (p / a)) % a = q / b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqb]
    refine ⟨p % a, q % b, Nat.mod_lt _ ha, Nat.mod_lt _ hb, ?_⟩
    simp only [e1, e2]
    refine Prod.ext ?_ ?_
    · show ((p % a : ℕ) : ℤ) + ((a * (p / a) : ℕ) : ℤ) = (p : ℤ)
      exact_mod_cast Nat.mod_add_div p a
    · show ((q % b : ℕ) : ℤ) + ((b * (q / b) : ℕ) : ℤ) = (q : ℤ)
      exact_mod_cast Nat.mod_add_div q b

theorem not_congr (n a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ Congruent ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))) (rect a b) := by
  rintro ⟨⟨s, nx, ny⟩, v, h⟩
  have hmem : ∀ i j : ℕ, i < a → j < b → ((i : ℤ), (j : ℤ)) ∈ rect a b := by
    intro i j hi hj
    simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩
  have h0 := hmem 0 0 (by omega) (by omega)
  have h1 := hmem 1 0 (by omega) (by omega)
  have h2 := hmem 0 1 (by omega) (by omega)
  rw [h] at h0 h1 h2
  simp only [copy, Motion.move, Finset.mem_image, Finset.mem_range] at h0 h1 h2
  obtain ⟨_, ⟨i0, -, rfl⟩, e0⟩ := h0
  obtain ⟨_, ⟨i1, -, rfl⟩, e1⟩ := h1
  obtain ⟨_, ⟨i2, -, rfl⟩, e2⟩ := h2
  obtain ⟨v1, v2⟩ := v
  cases s <;> cases nx <;> cases ny <;>
    simp only [Prod.mk_add_mk, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at e0 e1 e2 <;>
    omega

theorem h3 : H3 := by
  intro n _ hn hnp
  have hap : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  have hb2 : 2 ≤ b := by
    by_contra hlt
    interval_cases b
    · omega
    · rw [Nat.mul_one] at hb
      exact hnp (by rw [hb]; exact hap)
  refine ⟨rect (Nat.minFac n) b, ?_, not_congr n _ b hap.two_le hb2⟩
  have := rect_pattern (Nat.minFac n) b hap.pos
  rw [← hb] at this
  exact this

end OMA.A363381H3

theorem OMA.solution : OMA.R_oeis_a363381_R1.H3 := OMA.A363381H3.h3
