import OMAStatements.S_oeis_a179194

open OMA.S_oeis_a179194

private lemma digit_eq {b m k : ℕ} (hm : 0 < m) (hb : 0 < b) :
    digit b m k = b * (b ^ k % m) / m := by
  have h1 : b ^ (k + 1) = m * (b * (b ^ k / m)) + b * (b ^ k % m) := by
    rw [pow_succ]
    conv_lhs => rw [← Nat.div_add_mod (b ^ k) m]
    ring
  have hlt : b * (b ^ k % m) / m < b := (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) hb)
  unfold digit; rw [h1, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.add_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlt

private lemma period_of_modeq {b m p K : ℕ} (hm : 0 < m) (hb : 0 < b) (hp : 0 < p)
    (h : b ^ (K + p) ≡ b ^ K [MOD m]) : IsPeriod b m p := by
  refine ⟨hp, K, fun k hk => ?_⟩
  rw [digit_eq hm hb, digit_eq hm hb]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := Nat.ModEq.mul_left (b ^ j) h
  rw [← pow_add, ← pow_add, show j + (K + p) = K + j + p by ring, show j + K = K + j by ring] at this
  rw [this]

private lemma inSeq_iff (q : ℕ) : InSeq (q + 2) ↔ PrimRoot2 q := by
  unfold InSeq; rw [show q + 2 - 2 = q by omega, show q + 2 - 3 = q - 1 by omega]
  constructor
  · rintro ⟨-, hnt, hmem, hlb⟩
    have hq2 : 2 ≤ q := by have := hmem.1; omega
    obtain ⟨e, m', hodd, hqe⟩ := Nat.exists_eq_two_pow_mul_odd (show q ≠ 0 by omega)
    have : NeZero m' := ⟨hodd.pos.ne'⟩
    have hcop : Nat.Coprime (q + 2) m' := by
      rw [show q + 2 = 2 + 2 ^ e * m' by rw [hqe]; ring, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_two_left.mpr hodd
    set p := orderOf ((q + 2 : ℕ) : ZMod m') with hpdef
    have htot : ((q + 2 : ℕ) : ZMod m') ^ Nat.totient m' = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop); push_cast at this ⊢; exact this
    have htotpos : 0 < Nat.totient m' := Nat.totient_pos.mpr hodd.pos
    have hppos : 0 < p := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, htotpos, htot⟩)
    have hple : p ≤ Nat.totient m' := Nat.le_of_dvd htotpos (orderOf_dvd_of_pow_eq_one htot)
    have hper : IsPeriod (q + 2) q p := by
      apply period_of_modeq (K := e) (by omega) (by omega) hppos
      have hd1 : m' ∣ (q + 2) ^ p - 1 := by
        have h1 : ((q + 2) ^ p : ℕ) ≡ 1 [MOD m'] := by
          rw [← ZMod.natCast_eq_natCast_iff]; push_cast
          have := pow_orderOf_eq_one ((q + 2 : ℕ) : ZMod m'); rw [← hpdef] at this; push_cast at this; exact this
        exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h1.symm
      have hd2 : 2 ^ e ∣ (q + 2) ^ e := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · simp
        · apply pow_dvd_pow_of_dvd; have : 2 ∣ q := hqe ▸ Dvd.dvd.mul_right (dvd_pow_self 2 he.ne') _; omega
      have hd := mul_dvd_mul hd2 hd1
      rw [← hqe, Nat.mul_sub_one, ← pow_add] at hd
      exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by omega) (by omega))).mpr hd).symm
    have hle : q - 1 ≤ p := hlb hper
    have htle : Nat.totient m' ≤ m' := Nat.totient_le m'
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp at hqe; subst hqe
      have hlt := Nat.totient_lt q (by omega)
      refine ⟨(Nat.totient_eq_iff_prime (by omega)).mp (by omega), ?_⟩
      have : (((q + 2 : ℕ)) : ZMod q) = 2 := by push_cast; rw [ZMod.natCast_self, zero_add]
      rw [← this]; omega
    · exfalso
      have h2e : 2 ≤ 2 ^ e := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) he)
      have : 2 * m' ≤ q := hqe ▸ Nat.mul_le_mul_right _ h2e
      obtain rfl : q = 2 := by omega
      obtain ⟨k, hk, hdk⟩ := hnt 1
      apply hdk; rw [digit_eq (by omega) (by omega)]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp [pow_add, pow_one, show 4 * 4 ^ j % 2 = 0 by omega]
  · rintro ⟨hprime, hord⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, orderOf_eq_zero_iff'.mpr fun n hn => by simp [zero_pow hn.ne']] at hord
      simp at hord
    have hq3 : 3 ≤ q := by have := hprime.two_le; omega
    have hqpos : 0 < q := by omega
    have hpos : 0 < q - 1 := by omega
    have : Fact (1 < q) := ⟨by omega⟩
    have h1 : (2 : ZMod q) ^ (q - 1) = 1 := hord ▸ pow_orderOf_eq_one _
    have hunit : IsUnit (2 : ZMod q) := IsUnit.of_pow_eq_one h1 hpos.ne'
    refine ⟨by omega, fun K => ⟨K, le_rfl, ?_⟩, ?_, ?_⟩
    · rw [digit_eq hqpos (by omega)]
      have hr : (q + 2) ^ K % q ≠ 0 := fun h0 => by
        have : (((q + 2) ^ K : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
        push_cast at this; rw [ZMod.natCast_self, zero_add] at this; exact (hunit.pow K).ne_zero this
      have : 1 ≤ (q + 2) * ((q + 2) ^ K % q) / q :=
        (Nat.le_div_iff_mul_le hqpos).mpr (by nlinarith [Nat.pos_of_ne_zero hr])
      omega
    · apply period_of_modeq (K := 0) hqpos (by omega) hpos
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_self, zero_add, zero_add, h1, pow_zero]
    · rintro p ⟨hp, K, hK⟩
      have hdg := hK K le_rfl
      rw [digit_eq hqpos (by omega), digit_eq hqpos (by omega)] at hdg
      have heq : (q + 2) ^ (K + p) % q = (q + 2) ^ K % q := by
        have step (r r' : ℕ) (hlt : r < r') : (q + 2) * r / q + 1 ≤ (q + 2) * r' / q := by
          rw [Nat.le_div_iff_mul_le hqpos, Nat.add_mul, one_mul]; have := Nat.div_mul_le_self ((q + 2) * r) q; nlinarith
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;> [have := step _ _ h; have := step _ _ h] <;> omega
      have hz : (((q + 2) ^ (K + p) : ℕ) : ZMod q) = (((q + 2) ^ K : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
      push_cast at hz; rw [ZMod.natCast_self, zero_add, pow_add] at hz
      have hp1 : (2 : ZMod q) ^ p = 1 := (hunit.pow K).mul_left_cancel (by rw [hz, mul_one])
      rw [← hord]; exact Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one hp1)

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a179194.main := by
  intro n _ hne
  unfold A001122 at hne ⊢; unfold a
  set q := Nat.nth PrimRoot2 (n - 1)
  have hmem : PrimRoot2 q := Nat.nth_mem_of_ne_zero hne
  have hcount : Nat.count PrimRoot2 q = n - 1 := Nat.count_nth fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf
  have hshift : Nat.count InSeq (q + 2) = Nat.count PrimRoot2 q := by
    rw [Nat.add_comm, Nat.count_add, show Nat.count InSeq 2 = 0 by rw [Nat.count_succ, Nat.count_succ, Nat.count_zero]; simp [InSeq], zero_add]
    congr 1; funext k; rw [Nat.add_comm, inSeq_iff]
  rw [← hcount, ← hshift]; exact Nat.nth_count ((inSeq_iff q).mpr hmem)
