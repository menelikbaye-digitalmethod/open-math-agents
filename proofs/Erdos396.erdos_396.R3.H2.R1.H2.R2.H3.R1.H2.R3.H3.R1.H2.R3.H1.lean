import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p n hp
  classical
  by_cases hn0 : n = 0
  · simp [hn0, Nat.log_zero_right]
  have hp0 : 0 < p := hp.pos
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
  have hsub :
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) ⊆
        (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    have hj' := mem_filter.mp hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj'.1).1
    have hjlog : j ≤ Nat.log p (2 * n) := (mem_Icc.mp hj'.1).2
    have hlt : Nat.log p (2 * n) < 2 * n := Nat.log_lt_self p (by omega)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    have hr : (j - 1) + 1 = j := by omega
    have hbig := hlift (j - 1) hj'.2
    rwa [hr] at hbig
  exact card_le_card hsub
