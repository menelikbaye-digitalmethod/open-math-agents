import OMAStatements.S_oeis_a351899

open OMA.S_oeis_a351899

theorem OMA.solution : type_of% @OMA.S_oeis_a351899.main := by
  intro k p q ⟨hp, hq, hpq, hqk, hpk, hqk', hall⟩
  have hk1 : 1 < k := by have := hp.two_le; omega
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨hk1⟩
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime p hpk
  let v : (ZMod k)ˣ := ZMod.unitOfCoprime q hqk'
  have hu : (u : ZMod k) = p := ZMod.coe_unitOfCoprime p hpk
  have hv : (v : ZMod k) = q := ZMod.coe_unitOfCoprime q hqk'
  set e := Fintype.card (ZMod k)ˣ
  have epos : 0 < e := Fintype.card_pos
  have inv_eq (w : (ZMod k)ˣ) : w⁻¹ = w ^ (e - 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel epos, pow_card_eq_one])
  have div_val {x w : (ZMod k)ˣ} {d s : ℕ} (hw : (w : ZMod k) = d) (hs : s < k)
      (hxs : (x : ZMod k).val = d * s) : ((w⁻¹ * x : (ZMod k)ˣ) : ZMod k).val = s := by
    have h1 : (x : ZMod k) = (w : ZMod k) * (s : ZMod k) := by
      rw [← ZMod.natCast_zmod_val (x : ZMod k), hxs, Nat.cast_mul, hw]
    have h2 : ((w⁻¹ * x : (ZMod k)ˣ) : ZMod k) = (s : ZMod k) := by
      rw [Units.val_mul, h1, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [h2, ZMod.val_natCast_of_lt hs]
  have hd : ∀ r : ℕ, ∀ x : (ZMod k)ˣ, (∃ i j : ℕ, x = u ^ i * v ^ j) → (x : ZMod k).val = r →
      ∃ a b : ℕ, r = p ^ a * q ^ b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rintro x ⟨i, j, rfl⟩ hr
      have hrl : r < k := hr ▸ ZMod.val_lt _
      have hr' : r = (p ^ i * q ^ j) % k := by
        rw [← hr, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu, hv,
          ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
      have hr0 : r ≠ 0 := by
        rintro rfl
        have h0 : ((u ^ i * v ^ j : (ZMod k)ˣ) : ZMod k) = 0 := by
          rw [← ZMod.natCast_zmod_val ((u ^ i * v ^ j : (ZMod k)ˣ) : ZMod k), hr, Nat.cast_zero]
        exact Units.ne_zero _ h0
      have hc := hall i j; simp only [← hr'] at hc
      rcases hc with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨0, 0, by simp⟩
      · have hs : s < p * s := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by rintro rfl; omega)) hp.one_lt
        obtain ⟨a, b, hab⟩ := ih s hs (u⁻¹ * (u ^ i * v ^ j))
          ⟨e - 1 + i, j, by rw [inv_eq, pow_add, mul_assoc]⟩ (div_val hu (hs.trans hrl) hr)
        exact ⟨a + 1, b, by rw [hab]; ring⟩
      · have hs : s < q * s := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by rintro rfl; omega)) hq.one_lt
        obtain ⟨a, b, hab⟩ := ih s hs (v⁻¹ * (u ^ i * v ^ j))
          ⟨i, e - 1 + j, by rw [inv_eq, pow_add]; ac_rfl⟩ (div_val hv (hs.trans hrl) hr)
        exact ⟨a, b + 1, by rw [hab]; ring⟩
  let A := Nat.log p (k - 1)
  have hA1 : p ^ A < k := by have : p ^ A ≤ k - 1 := Nat.pow_log_le_self p (by omega); omega
  have hA2 : k ≤ p ^ (A + 1) := by have : k - 1 < p ^ (A + 1) := Nat.lt_pow_succ_log_self hp.one_lt (k - 1); omega
  obtain ⟨a, b, hab⟩ := hd _ (u ^ A * v) ⟨A, 1, by simp⟩ rfl
  have hrk : p ^ a * q ^ b < k := hab ▸ ZMod.val_lt _
  have hmod : ((p ^ a * q ^ b : ℕ) : ZMod k) = ((u ^ A * v : (ZMod k)ˣ) : ZMod k) := by
    rw [← hab, ZMod.natCast_zmod_val]
  rcases b with _ | b
  · have hqpow : v = u ^ (A * (e - 1) + a) := by
      have h1 : (u ^ A * v : (ZMod k)ˣ) = u ^ a := Units.ext (by simpa [hu] using hmod.symm)
      calc v = (u ^ A)⁻¹ * (u ^ A * v) := by group
        _ = (u ^ A)⁻¹ * u ^ a := by rw [h1]
        _ = u ^ (A * (e - 1) + a) := by rw [inv_eq, ← pow_mul, pow_add]
    intro j
    refine ⟨(A * (e - 1) + a) * j, ?_⟩
    have hpow : ((v ^ j : (ZMod k)ˣ) : ZMod k) = ((u ^ ((A * (e - 1) + a) * j) : (ZMod k)ˣ) : ZMod k) := by
      rw [hqpow, pow_mul]
    have hval := congrArg ZMod.val hpow
    simpa only [Units.val_pow_eq_pow_val, hu, hv, ← Nat.cast_pow, ZMod.val_natCast] using hval
  · exfalso
    have h1 : ((p ^ a * q ^ b : ℕ) : ZMod k) * (v : ZMod k) = ((u ^ A : (ZMod k)ˣ) : ZMod k) * (v : ZMod k) := by
      simpa [pow_succ, hv, mul_assoc] using hmod
    have h2 : ((p ^ a * q ^ b : ℕ) : ZMod k) = ((p ^ A : ℕ) : ZMod k) := by
      have h3 := congrArg (· * ((v⁻¹ : (ZMod k)ˣ) : ZMod k)) h1
      simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
        Units.val_pow_eq_pow_val, hu] at h3
      exact_mod_cast h3
    have hlt1 : p ^ a * q ^ b < k :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (by omega))) hrk
    have heq : p ^ a * q ^ b = p ^ A := by
      have := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hA1] at this
    rcases b with _ | b
    · rw [pow_zero, mul_one] at heq
      rw [heq, pow_one] at hrk
      have : p ^ (A + 1) ≤ p ^ A * q := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hpq.le
      omega
    · have hdvd : q ∣ p ^ A := heq ▸ Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
      omega
