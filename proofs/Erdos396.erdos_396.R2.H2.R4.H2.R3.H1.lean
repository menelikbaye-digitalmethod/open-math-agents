import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3

/-! Count admissible residues digit by digit and transfer the bound to the progression. -/

open Finset

private lemma digitCount (p k : ℕ) (hp : 0 < p) (d : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x < p ^ (d + 1) ∧ x % p ≤ k ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (x % p ^ j) < p ^ j) :
    S.card ≤ (k + 1) * (p / 2 + 1) ^ d := by
  classical
  induction d generalizing S with
  | zero =>
    simp only [pow_zero, mul_one]
    apply (card_le_card (t := range (k + 1)) ?_).trans_eq (card_range _)
    intro x hx
    obtain ⟨hlt, hlo, _⟩ := hs x hx
    simp only [zero_add, pow_one] at hlt
    rw [Nat.mod_eq_of_lt hlt] at hlo
    exact mem_range.mpr (by omega)
  | succ d ih =>
    let q := p ^ (d + 1)
    have hq : 0 < q := pow_pos hp _
    let R := S.image fun x => x % q
    have hnest (x j : ℕ) (hj : j ≤ d + 1) :
        x % q % p ^ j = x % p ^ j :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)
    have hR := ih R (by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
      · have h := hnest x 1 (by omega)
        simp only [pow_one] at h
        rw [h]
        exact (hs x hx).2.1
      · intro j hj hj'
        rw [hnest x j hj']
        exact (hs x hx).2.2 j hj (by omega))
    have hc := card_le_card_of_injOn (s := S) (t := R ×ˢ range (p / 2 + 1))
      (fun x => (x % q, x / q)) (by
        intro x hx
        refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
        obtain ⟨hlt, _, hall⟩ := hs x hx
        have h := hall _ (by omega) le_rfl
        rw [Nat.mod_eq_of_lt hlt, pow_succ p (d + 1)] at h
        change 2 * x < q * p at h
        have hle := Nat.div_mul_le_self x q
        by_contra! hn
        have hh : p ≤ 2 * (x / q) := by omega
        nlinarith [Nat.mul_le_mul_left q hh]) (by
          intro x hx y hy he
          have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          dsimp at ha hb
          simpa [ha, hb] using (Nat.div_add_mod x q).symm.trans (by
            rw [ha, hb, Nat.div_add_mod]))
    rw [card_product, card_range] at hc
    rw [pow_succ, ← mul_assoc]
    exact hc.trans (Nat.mul_le_mul_right _ hR)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3.H1 := by
  classical
  intro k M T p d hM hp hpk hcop hT F
  let q := p ^ (d + 1)
  let n := fun t : ℕ => M * (t + 1) - 1
  let R := F.image fun t => n t % q
  have hq : 0 < q := pow_pos hp.pos _
  have hc := digitCount p k hp.pos d R (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨_, hlo, hall⟩ := mem_filter.mp ht
    refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
    · rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : d + 1 ≠ 0))]
    · intro j hj hj'
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj')]
      exact hall j hj hj')
  have hcount := card_le_card_of_injOn (s := F) (t := range (T / q + 1) ×ˢ R)
    (fun t => (t / q, n t % q)) (by
      intro t ht
      have hlt := mem_range.mp (mem_filter.mp ht).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hlt.le)), mem_image_of_mem _ ht⟩) (by
      intro x hx y hy he
      have ha := congrArg Prod.fst he
      have hb : n x ≡ n y [MOD q] := congrArg Prod.snd he
      have addBack (t : ℕ) : n t + 1 = M * (t + 1) := by
        exact Nat.sub_add_cancel (Nat.mul_pos hM (Nat.succ_pos t))
      have hh := hb.add_right 1
      rw [addBack, addBack] at hh
      have hm := (Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (d + 1)) hh).add_right_cancel' 1
      change x % q = y % q at hm
      change x / q = y / q at ha
      calc
        x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
        _ = y := by rw [ha, hm, Nat.div_add_mod])
  rw [card_product, card_range] at hcount
  have hblocks : (T / q + 1) * q ≤ 2 * T := by
    have := Nat.div_mul_le_self T q
    change q ≤ T at hT
    rw [add_mul, one_mul]
    omega
  have hnat := (Nat.mul_le_mul_right q (hcount.trans (Nat.mul_le_mul_left _ hc)))
  have hbound : F.card * q ≤ 2 * T * ((k + 1) * (p / 2 + 1) ^ d) := by
    calc
      _ ≤ _ := hnat
      _ = ((T / q + 1) * q) * ((k + 1) * (p / 2 + 1) ^ d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hblocks
  have hratio : 3 * (p / 2 + 1) ≤ 2 * p := by
    by_cases h : p = 4
    · subst p
      norm_num at hp
    · omega
  have hbase : ((p / 2 + 1 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * p := by
    have h : (3 : ℚ) * ↑(p / 2 + 1 : ℕ) ≤ 2 * p := by exact_mod_cast hratio
    linarith
  have hQ : (F.card : ℚ) * (p : ℚ) ^ (d + 1) ≤
      2 * T * ((k + 1) * ((p / 2 + 1 : ℕ) : ℚ) ^ d) := by
    dsimp [q] at hbound
    exact_mod_cast hbound
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  apply (le_div_iff₀ hpQ).2
  apply (mul_le_mul_iff_left₀ (pow_pos hpQ d)).mp
  calc
    _ = (F.card : ℚ) * (p : ℚ) ^ (d + 1) := by ring
    _ ≤ _ := hQ
    _ ≤ 2 * T * ((k + 1) * (((2 / 3 : ℚ) * p) ^ d)) := by gcongr
    _ = _ := by rw [mul_pow]; ring
