import OMAStatements.S_oeis_a217772

private lemma prod_one_add_of_cube_zero {α R : Type*} [CommRing R] [DecidableEq α]
    {c : R} (hc : c ^ 3 = 0) (s : Finset α) (f : α → R) :
    2 * ∏ k ∈ s, (1 + c * f k) =
      2 + 2 * c * (∑ k ∈ s, f k) + c ^ 2 * ((∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, (f k) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul : 2 * ((1 + c * f a) * ∏ k ∈ s, (1 + c * f k)) =
        (1 + c * f a) * (2 * ∏ k ∈ s, (1 + c * f k)) := by ring
    rw [hmul, ih]
    linear_combination (f a * ((∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, (f k) ^ 2)) * hc

private lemma prod_Ico_add (m : ℕ) :
    ∀ n : ℕ, ∏ k ∈ Finset.Ico 1 (n + 1), (m + k) = Nat.choose (m + n) n * n.factorial
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_Ico_succ_top (by omega), prod_Ico_add m n]
    have h := Nat.add_one_mul_choose_eq (m + n) n
    rw [show m + n + 1 = m + (n + 1) by omega] at h
    rw [Nat.factorial_succ]
    calc Nat.choose (m + n) n * n.factorial * (m + (n + 1))
        = ((m + (n + 1)) * Nat.choose (m + n) n) * n.factorial := by ring
      _ = (Nat.choose (m + (n + 1)) (n + 1) * (n + 1)) * n.factorial := by rw [h]
      _ = Nat.choose (m + (n + 1)) (n + 1) * ((n + 1) * n.factorial) := by ring

private lemma zmod_mul_inv_of_coprime {n k : ℕ} (h : Nat.Coprime k n) :
    (k : ZMod n) * (k : ZMod n)⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm, h, Nat.cast_one]

private lemma pow_two_mul_eq_zero_of_castHom {p : ℕ} (hp : p ≠ 0) (x : ZMod (p ^ 3))
    (hx : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 3)) ^ 2 * x = 0 := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp⟩
  have hp_dvd : p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast, hx] at h1
    exact h1
  have h3 : p ^ 3 ∣ p ^ 2 * x.val := by
    obtain ⟨q, hq⟩ := hp_dvd
    exact ⟨q, by rw [hq]; ring⟩
  have h0 : ((p ^ 2 * x.val : ℕ) : ZMod (p ^ 3)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3
  push_cast at h0
  rwa [ZMod.natCast_zmod_val] at h0

private lemma sum_sq_zmod_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ 2 = 0 := by
  have hnat : 6 * ∑ k ∈ Finset.range p, k ^ 2 = (p - 1) * p * (2 * p - 1) := by
    have h : ∀ n : ℕ, 6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have := h (p - 1)
    rwa [show p - 1 + 1 = p by omega, show 2 * (p - 1) + 1 = 2 * p - 1 by omega] at this
  have hIco : ∑ k ∈ Finset.Ico 1 p, k ^ 2 = ∑ k ∈ Finset.range p, k ^ 2 := by
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp
  have h6 : (6 : ZMod p) * ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ 2 = 0 := by
    have hc : ((6 * ∑ k ∈ Finset.Ico 1 p, k ^ 2 : ℕ) : ZMod p) =
        (((p - 1) * p * (2 * p - 1) : ℕ) : ZMod p) := by rw [hIco, hnat]
    simpa [ZMod.natCast_self] using hc
  have : Fact p.Prime := ⟨hp⟩
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h0
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    interval_cases p
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  exact (mul_eq_zero.mp h6).resolve_left h6ne

private lemma wolstenholme_3p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 3 ∣ Nat.choose (3 * p - 1) (p - 1) - 1 := by
  let R := ZMod (p ^ 3)
  let φ : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  have hcop : ∀ k ∈ Finset.Ico 1 p, Nat.Coprime k (p ^ 3) := fun k hk => by
    rw [Finset.mem_Ico] at hk
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      absurd (Nat.le_of_dvd hk.1 hd) (not_le_of_gt hk.2)).symm.pow_right 3
  have hinv : ∀ k ∈ Finset.Ico 1 p, (k : R) * (k : R)⁻¹ = 1 :=
    fun k hk => zmod_mul_inv_of_coprime (hcop k hk)
  have hφ_inv : ∀ k ∈ Finset.Ico 1 p, φ ((k : R)⁻¹) = (k : ZMod p)⁻¹ := by
    intro k hk
    have hkne : (k : ZMod p) ≠ 0 := by
      rw [Finset.mem_Ico] at hk
      intro h0
      exact absurd (Nat.le_of_dvd hk.1 ((ZMod.natCast_eq_zero_iff k p).mp h0)) (not_le_of_gt hk.2)
    have h1 : (k : ZMod p) * φ ((k : R)⁻¹) = 1 := by
      have := congrArg φ (hinv k hk)
      rw [map_mul, map_natCast, map_one] at this
      exact this
    exact mul_left_cancel₀ hkne (h1.trans (mul_inv_cancel₀ hkne).symm)
  let S1 : R := ∑ k ∈ Finset.Ico 1 p, (k : R)⁻¹
  let S2 : R := ∑ k ∈ Finset.Ico 1 p, ((k : R)⁻¹) ^ 2
  have hrev : ∀ f : ℕ → R, ∑ k ∈ Finset.Ico 1 p, f (p - k) = ∑ k ∈ Finset.Ico 1 p, f k := by
    intro f
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨p - k, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hφS1 : φ S1 = 0 := by
    have h2 : (2 : ZMod p) * φ S1 = 0 := by
      have hpair : 2 * φ S1 = ∑ k ∈ Finset.Ico 1 p, (φ ((k : R)⁻¹) + φ (((p - k : ℕ) : R)⁻¹)) := by
        rw [two_mul, Finset.sum_add_distrib]
        dsimp [S1]
        conv_lhs => arg 2; rw [← hrev (fun k => ((k : R)⁻¹))]
        simp only [map_sum]
      rw [hpair]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hpk : p - k ∈ Finset.Ico 1 p := by rw [Finset.mem_Ico] at hk ⊢; omega
      rw [hφ_inv k hk, hφ_inv (p - k) hpk]
      have hneg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Finset.mem_Ico] at hk
        rw [Nat.cast_sub hk.2.le, ZMod.natCast_self, zero_sub]
      rw [hneg, inv_neg, add_neg_cancel]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      omega
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hφS2 : φ S2 = 0 := by
    have h1 : φ S2 = ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      dsimp [S2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_pow, hφ_inv k hk]
    rw [h1]
    have hbij : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
        ∑ k ∈ Finset.Ico 1 p, (k : ZMod p) ^ 2 := by
      refine Finset.sum_bij (fun k _ => ((k : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        have hkne : (k : ZMod p) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd hk.1 ((ZMod.natCast_eq_zero_iff k p).mp h0)) (not_le_of_gt hk.2)
        have hne : (k : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hkne
        refine ⟨Nat.pos_of_ne_zero fun h0 => hne ?_, ZMod.val_lt _⟩
        rw [← ZMod.natCast_zmod_val ((k : ZMod p)⁻¹), h0, Nat.cast_zero]
      · intro a ha b hb h
        rw [Finset.mem_Ico] at ha hb
        have heq : (a : ZMod p) = (b : ZMod p) := inv_injective (by
          rw [← ZMod.natCast_zmod_val ((a : ZMod p)⁻¹), ← ZMod.natCast_zmod_val ((b : ZMod p)⁻¹), h])
        rw [← ZMod.val_natCast_of_lt ha.2, ← ZMod.val_natCast_of_lt hb.2, heq]
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hjne : (j : ZMod p) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd hj.1 ((ZMod.natCast_eq_zero_iff j p).mp h0)) (not_le_of_gt hj.2)
        have hne : (j : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hjne
        refine ⟨((j : ZMod p)⁻¹).val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => hne ?_,
          ZMod.val_lt _⟩, ?_⟩
        · rw [← ZMod.natCast_zmod_val ((j : ZMod p)⁻¹), h0, Nat.cast_zero]
        · rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hj.2]
      · intro k _; rw [ZMod.natCast_zmod_val]
    rw [hbij, sum_sq_zmod_eq_zero hp hp5]
  have hp3 : (p : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have h2p3 : (2 * (p : R)) ^ 3 = 0 := by linear_combination 8 * hp3
  have h4pS1 : 4 * (p : R) * S1 = 0 := by
    have hpair : 2 * S1 = ∑ k ∈ Finset.Ico 1 p, ((k : R)⁻¹ + ((p - k : ℕ) : R)⁻¹) := by
      rw [two_mul, Finset.sum_add_distrib]
      dsimp [S1]
      rw [← hrev (fun k => ((k : R)⁻¹))]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        (p : R) * ((k : R)⁻¹ + ((p - k : ℕ) : R)⁻¹) = -(p : R) ^ 2 * ((k : R)⁻¹) ^ 2 := by
      intro k hk
      have hpk : p - k ∈ Finset.Ico 1 p := by rw [Finset.mem_Ico] at hk ⊢; omega
      have h1 := hinv k hk
      have h2 := hinv (p - k) hpk
      have hsum : (k : R) + ((p - k : ℕ) : R) = (p : R) := by
        rw [Finset.mem_Ico] at hk
        rw [← Nat.cast_add, Nat.add_sub_of_le hk.2.le]
      set u := (k : R)⁻¹
      set v := ((p - k : ℕ) : R)⁻¹
      have huv : u + v = (p : R) * u * v := by
        linear_combination -v * h1 - u * h2 + u * v * hsum
      linear_combination (p : R) * huv + (p : R) ^ 2 * u * huv + u ^ 2 * v * hp3
    have hmul : 4 * (p : R) * S1 = -2 * ((p : R) ^ 2 * S2) := by
      calc 4 * (p : R) * S1 = 2 * ((p : R) * (2 * S1)) := by ring
        _ = 2 * ∑ k ∈ Finset.Ico 1 p, (p : R) * ((k : R)⁻¹ + ((p - k : ℕ) : R)⁻¹) := by
              rw [hpair, Finset.mul_sum]
        _ = 2 * ∑ k ∈ Finset.Ico 1 p, -(p : R) ^ 2 * ((k : R)⁻¹) ^ 2 := by
              congr 1; exact Finset.sum_congr rfl hterm
        _ = -2 * ((p : R) ^ 2 * S2) := by
              dsimp [S2]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, pow_two_mul_eq_zero_of_castHom hp.ne_zero S2 hφS2, mul_zero]
  have h4p2 : (2 * (p : R)) ^ 2 * (S1 ^ 2 - S2) = 0 := by
    have h0 : φ (S1 ^ 2 - S2) = 0 := by rw [map_sub, map_pow, hφS1, hφS2]; ring
    have := pow_two_mul_eq_zero_of_castHom hp.ne_zero (S1 ^ 2 - S2) h0
    linear_combination 4 * this
  have hprod2 : 2 * ∏ k ∈ Finset.Ico 1 p, (1 + 2 * (p : R) * (k : R)⁻¹) = 2 := by
    have h := prod_one_add_of_cube_zero h2p3 (Finset.Ico 1 p) (fun k => (k : R)⁻¹)
    rw [show 2 * (2 * (p : R)) * S1 = 4 * (p : R) * S1 by ring, h4pS1, h4p2] at h
    simpa using h
  have h2u : IsUnit (2 : R) := (ZMod.isUnit_iff_coprime 2 (p ^ 3)).mpr
    ((hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega).symm.pow_right 3)
  have hprod1 : ∏ k ∈ Finset.Ico 1 p, (1 + 2 * (p : R) * (k : R)⁻¹) = 1 :=
    h2u.mul_left_cancel (by simpa using hprod2)
  have hprod_mul : ∏ k ∈ Finset.Ico 1 p, ((2 * p + k : ℕ) : R) =
      ∏ k ∈ Finset.Ico 1 p, (k : R) := by
    calc ∏ k ∈ Finset.Ico 1 p, ((2 * p + k : ℕ) : R)
        = ∏ k ∈ Finset.Ico 1 p, ((k : R) * (1 + 2 * (p : R) * (k : R)⁻¹)) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hc : ((2 * p + k : ℕ) : R) = 2 * (p : R) + (k : R) := by
              dsimp [R]; push_cast; rfl
            rw [hc]
            linear_combination 2 * (p : R) * (hinv k hk).symm
      _ = (∏ k ∈ Finset.Ico 1 p, (k : R)) *
            ∏ k ∈ Finset.Ico 1 p, (1 + 2 * (p : R) * (k : R)⁻¹) := Finset.prod_mul_distrib
      _ = ∏ k ∈ Finset.Ico 1 p, (k : R) := by rw [hprod1, mul_one]
  have hfac_eq : ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
    have := prod_Ico_add 0 (p - 1)
    rw [show p - 1 + 1 = p by omega, zero_add, Nat.choose_self, one_mul] at this
    simpa using this
  have hch_eq : ∏ k ∈ Finset.Ico 1 p, (2 * p + k) =
      Nat.choose (3 * p - 1) (p - 1) * (p - 1).factorial := by
    have := prod_Ico_add (2 * p) (p - 1)
    rwa [show p - 1 + 1 = p by omega, show 2 * p + (p - 1) = 3 * p - 1 by omega] at this
  have hfac_unit : IsUnit (((p - 1).factorial : ℕ) : R) := by
    rw [← hfac_eq, Nat.cast_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
      fun k hk => (ZMod.isUnit_iff_coprime k (p ^ 3)).mpr (hcop k hk)
  have hch1 : ((Nat.choose (3 * p - 1) (p - 1) : ℕ) : R) = 1 := by
    apply hfac_unit.mul_right_cancel
    rw [one_mul, ← Nat.cast_mul, ← hch_eq, ← hfac_eq, Nat.cast_prod, Nat.cast_prod]
    exact hprod_mul
  have hch_pos : 1 ≤ Nat.choose (3 * p - 1) (p - 1) :=
    Nat.choose_pos (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hch_pos, hch1, Nat.cast_one, sub_self]

theorem OMA.solution : type_of% @OMA.S_oeis_a217772.main := by
  intro p hp hodd
  have hratio : (p + 1) * Nat.factorial (3 * p) /
      (Nat.factorial (2 * p - 1) * Nat.factorial (p + 1) * (2 * p)) = Nat.choose (3 * p) p := by
    have hden : Nat.factorial (2 * p - 1) * Nat.factorial (p + 1) * (2 * p) =
        (p + 1) * (Nat.factorial p * Nat.factorial (2 * p)) := by
      have h2p : Nat.factorial (2 * p) = (2 * p) * Nat.factorial (2 * p - 1) := by
        conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by have := hp.two_le; omega, Nat.factorial_succ]
        rw [show 2 * p - 1 + 1 = 2 * p by have := hp.two_le; omega]
      rw [h2p, Nat.factorial_succ]; ring
    rw [hden, Nat.mul_div_mul_left _ _ (Nat.succ_pos p)]
    have hch := Nat.choose_mul_factorial_mul_factorial (show p ≤ 3 * p by omega)
    rw [show 3 * p - p = 2 * p by omega] at hch
    rw [← hch, mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  rw [hratio]
  rcases eq_or_lt_of_le (show 3 ≤ p by
    rcases hp.eq_two_or_odd with rfl | _
    · exfalso; obtain ⟨k, hk⟩ := hodd; omega
    · have := hp.two_le; omega) with rfl | hp3
  · decide
  · have hp5 : 5 ≤ p := by
      by_contra! h
      have : p = 4 := by omega
      subst this
      exact absurd hp (by decide)
    have h3 : Nat.choose (3 * p) p = 3 * Nat.choose (3 * p - 1) (p - 1) := by
      have h := Nat.add_one_mul_choose_eq (3 * p - 1) (p - 1)
      rw [show 3 * p - 1 + 1 = 3 * p by omega, show p - 1 + 1 = p by omega] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    rw [h3, show 3 * Nat.choose (3 * p - 1) (p - 1) - 3 =
      3 * (Nat.choose (3 * p - 1) (p - 1) - 1) by omega]
    exact mul_dvd_mul_left 3 (wolstenholme_3p hp hp5)
