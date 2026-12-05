import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H3 := by
  intro p n hp
  classical
  have hp0 : 0 < p := hp.pos
  have hcarry : ∀ m, 0 < m → m ≤ 2 * (n % m) → 1 ≤ (2 * n) / m - 2 * (n / m) := by
    intro m hm hle
    set a := n / m
    set r := n % m
    have hn : n = m * a + r := (Nat.div_add_mod n m).symm
    have hr : r < m := Nat.mod_lt n hm
    have h2 : 2 * n = m * (2 * a) + 2 * r := by
      calc
        2 * n = 2 * (m * a + r) := by rw [hn]
        _ = 2 * (m * a) + 2 * r := by rw [Nat.mul_add]
        _ = m * (2 * a) + 2 * r := by rw [Nat.mul_left_comm]
    have hrest : 2 * r - m < m := by
      have : 2 * r < 2 * m := Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2)
      omega
    have hsplit : 2 * n = (2 * r - m) + m * (2 * a + 1) := by
      have hr2 : 2 * r = m + (2 * r - m) := (Nat.add_sub_of_le hle).symm
      have hmul : m * (2 * a) + m = m * (2 * a + 1) := by
        conv_lhs => arg 2; rw [← Nat.mul_one m]
        rw [← Nat.mul_add]
      calc
        2 * n = m * (2 * a) + 2 * r := h2
        _ = m * (2 * a) + (m + (2 * r - m)) := by
          conv_lhs => arg 2; rw [hr2]
        _ = m * (2 * a) + m + (2 * r - m) := by rw [Nat.add_assoc]
        _ = m * (2 * a + 1) + (2 * r - m) := by rw [hmul]
        _ = (2 * r - m) + m * (2 * a + 1) := Nat.add_comm _ _
    have hq : (2 * n) / m = 2 * a + 1 := by
      rw [hsplit, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrest, Nat.zero_add]
    rw [hq]
    omega
  have hlift : ∀ r, p ≤ 2 * ((n / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    intro r hdigit
    set q := n / p ^ r
    set s := n % p ^ r
    have hm : n = p ^ r * q + s := (Nat.div_add_mod n (p ^ r)).symm
    have hs : s < p ^ r := Nat.mod_lt n (Nat.pow_pos hp0)
    set b := q % p
    set a := q / p
    have hq : q = p * a + b := (Nat.div_add_mod q p).symm
    have hb : b < p := Nat.mod_lt q hp0
    have hsum : p ^ r * b + s < p ^ (r + 1) := by
      calc
        p ^ r * b + s < p ^ r * b + p ^ r := Nat.add_lt_add_left hs _
        _ = p ^ r * (b + 1) := by ring
        _ ≤ p ^ r * p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb)
        _ = p ^ (r + 1) := by rw [Nat.pow_succ]
    have hmod : n % p ^ (r + 1) = p ^ r * b + s := by
      have hrepr : n = p ^ (r + 1) * a + (p ^ r * b + s) := by
        calc
          n = p ^ r * q + s := hm
          _ = p ^ r * (p * a + b) + s := by rw [hq]
          _ = p ^ r * (p * a) + (p ^ r * b + s) := by rw [Nat.mul_add, Nat.add_assoc]
          _ = (p ^ r * p) * a + (p ^ r * b + s) := by rw [Nat.mul_assoc]
          _ = p ^ (r + 1) * a + (p ^ r * b + s) := by rw [Nat.pow_succ]
      rw [hrepr, Nat.add_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hsum
    calc
      p ^ (r + 1) = p ^ r * p := by rw [Nat.pow_succ]
      _ ≤ p ^ r * (2 * b) := Nat.mul_le_mul_left _ hdigit
      _ = 2 * (p ^ r * b) := by ring
      _ ≤ 2 * (p ^ r * b + s) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ s)
      _ = 2 * (n % p ^ (r + 1)) := by rw [hmod]
  let s := (range (Nat.log p n + 1)).filter fun r => p ≤ 2 * ((n / p ^ r) % p)
  have hone : ∀ r ∈ s, 1 ≤ (2 * n) / p ^ (r + 1) - 2 * (n / p ^ (r + 1)) := by
    intro r hr
    exact hcarry (p ^ (r + 1)) (Nat.pow_pos hp0) (hlift r (mem_filter.mp hr).2)
  have hmem : ∀ r ∈ s, r + 1 ∈ Ico 1 (2 * n + 1) := by
    intro r hr
    have hr0 : r < Nat.log p n + 1 := mem_range.mp (mem_filter.mp hr).1
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      have hdigit := (mem_filter.mp hr).2
      simp [this, Nat.log_zero_right, Nat.pow_zero] at hr0 hdigit
      omega
    have hlog : Nat.log p n < n := Nat.log_lt_self p (by omega)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have himg : s.image (fun r => r + 1) ⊆ Ico 1 (2 * n + 1) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    exact hmem r hr
  let t := s.image fun r => r + 1
  have hpos : ∀ j ∈ t, 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    exact hone r hr
  calc
    s.card = t.card := (card_image_of_injective s Nat.succ_injective).symm
    _ = ∑ j ∈ t, 1 := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one]
    _ ≤ ∑ j ∈ t, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum hpos
    _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.zero_le _
