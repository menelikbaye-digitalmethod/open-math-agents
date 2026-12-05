import OMAStatements.S_oeis_a320223

/-!
For a fixed decimal length, concatenation follows an affine recurrence modulo each prime.
Shifts by factorials preserve residues at smaller primes. This allows the smaller primes
to be avoided successively before forcing a zero residue at the target prime.
-/

namespace Proof_S_oeis_a320223

open OMA.S_oeis_a320223 (a concat)

private def residue (q n : ℕ) : ZMod q := concat n

private def base (q e : ℕ) : ZMod q := 10 ^ (e + 1)

private theorem digits_length {e n : ℕ} (hl : 10 ^ e ≤ n) (hu : n < 10 ^ (e + 1)) :
    (Nat.digits 10 n).length = e + 1 := by
  have h₁ := (Nat.lt_digits_length_iff (b := 10) (k := e) (by decide) n).2 hl
  have h₂ := (Nat.digits_length_le_iff (b := 10) (k := e + 1) (by decide) n).2 hu
  omega

private theorem residue_succ {q e n : ℕ} (hl : 10 ^ e ≤ n + 1)
    (hu : n + 1 < 10 ^ (e + 1)) :
    residue q (n + 1) = base q e * residue q n + (↑(n + 1) : ZMod q) := by
  simp only [residue, base, concat, digits_length hl hu, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm]

private theorem residue_of_base_zero {q e n : ℕ} (hl : 10 ^ e ≤ n)
    (hu : n < 10 ^ (e + 1)) (hb : base q e = 0) :
    residue q n = (n : ZMod q) := by
  cases n with
  | zero =>
    have : 0 < (10 : ℕ) ^ e := by positivity
    omega
  | succ n => rw [residue_succ hl hu, hb, zero_mul, zero_add]

-- For a nonzero decimal multiplier other than one, this expression
-- removes the inhomogeneous part of the concatenation recurrence.
private def linearExpr (q e n : ℕ) : ZMod q :=
  (base q e - 1) ^ 2 * residue q n + (base q e - 1) * (n : ZMod q) + base q e

private theorem linearExpr_shift {q e n m : ℕ} (hl : 10 ^ e ≤ n)
    (hu : n + m < 10 ^ (e + 1)) :
    linearExpr q e (n + m) = base q e ^ m * linearExpr q e n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlast : n + m + 1 < 10 ^ (e + 1) := by omega
    have hstep : linearExpr q e (n + m + 1) = base q e * linearExpr q e (n + m) := by
      unfold linearExpr
      rw [residue_succ (by omega) hlast, Nat.cast_add, Nat.cast_one]
      ring
    rw [show n + (m + 1) = n + m + 1 by omega, hstep, ih (by omega), pow_succ]
    ring

private theorem linear_shift {q e n m : ℕ} [Fact q.Prime] (hl : 10 ^ e ≤ n)
    (hu : n + m < 10 ^ (e + 1)) (hb₀ : base q e ≠ 0) (hb₁ : base q e ≠ 1)
    (hm : q - 1 ∣ m) :
    (base q e - 1) * residue q (n + m) =
      (base q e - 1) * residue q n - (m : ZMod q) := by
  have hpow : base q e ^ m = 1 := by
    obtain ⟨j, rfl⟩ := hm
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hb₀, one_pow]
  have h := linearExpr_shift (q := q) hl hu
  rw [hpow, one_mul] at h
  unfold linearExpr at h
  push_cast at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hb₁)
  linear_combination h

private def quadraticExpr (q n : ℕ) : ZMod q :=
  2 * residue q n - (n : ZMod q) * ((n : ZMod q) + 1)

private theorem quadraticExpr_shift {q e n m : ℕ} (hl : 10 ^ e ≤ n)
    (hu : n + m < 10 ^ (e + 1)) (hb : base q e = 1) :
    quadraticExpr q (n + m) = quadraticExpr q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlast : n + m + 1 < 10 ^ (e + 1) := by omega
    have hstep : quadraticExpr q (n + m + 1) = quadraticExpr q (n + m) := by
      unfold quadraticExpr
      rw [residue_succ (by omega) hlast, hb, Nat.cast_add, Nat.cast_one]
      ring
    rw [show n + (m + 1) = n + m + 1 by omega, hstep, ih (by omega)]

private theorem two_ne_zero_of_base_one {q e : ℕ} [hq : Fact q.Prime]
    (hb : base q e = 1) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  have hq₂ : q = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hq.out.two_le
  subst q
  have hb₀ : base 2 e = 0 := by
    have h₁₀ : (10 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 10 2).2 (by decide)
    simp [base, h₁₀]
  exact zero_ne_one (hb₀.symm.trans hb)

-- A shift divisible by q and q - 1 preserves the concatenation modulo q.
private theorem residue_period {q e n m : ℕ} [Fact q.Prime] (hl : 10 ^ e ≤ n)
    (hu : n + m < 10 ^ (e + 1)) (hq : q ∣ m) (hm : q - 1 ∣ m) :
    residue q (n + m) = residue q n := by
  have hz := (ZMod.natCast_eq_zero_iff m q).mpr hq
  by_cases hb₀ : base q e = 0
  · rw [residue_of_base_zero (by omega) hu hb₀,
      residue_of_base_zero hl (by omega) hb₀, Nat.cast_add, hz, add_zero]
  by_cases hb₁ : base q e = 1
  · have h := quadraticExpr_shift hl hu hb₁
    unfold quadraticExpr at h
    simp only [Nat.cast_add, hz, add_zero] at h
    apply mul_left_cancel₀ (two_ne_zero_of_base_one hb₁)
    linear_combination h
  · have h := linear_shift hl hu hb₀ hb₁ hm
    rw [hz, sub_zero] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr hb₁) h

-- A nonzero step modulo q supplies a nonzero residue among the candidate indices.
private theorem avoid_residue {q e n s : ℕ} [hq : Fact q.Prime] (hl : 10 ^ e ≤ n)
    (hu : ∀ t < q, n + t * s < 10 ^ (e + 1)) (hs : (s : ZMod q) ≠ 0)
    (hm : q - 1 ∣ s) :
    ∃ t < q, residue q (n + t * s) ≠ 0 := by
  have hu₀ : n < 10 ^ (e + 1) := by simpa using hu 0 hq.out.pos
  have hu₁ : n + s < 10 ^ (e + 1) := by simpa using hu 1 hq.out.one_lt
  by_cases h₀ : residue q n = 0
  swap
  · exact ⟨0, hq.out.pos, by simpa⟩
  by_cases h₁ : residue q (n + s) = 0
  swap
  · exact ⟨1, hq.out.one_lt, by simpa⟩
  by_cases hb₀ : base q e = 0
  · have h := residue_of_base_zero hl hu₀ hb₀
    have h' := residue_of_base_zero (by omega) hu₁ hb₀
    rw [h₀] at h
    rw [h₁, Nat.cast_add, ← h, zero_add] at h'
    exact (hs h'.symm).elim
  by_cases hb₁ : base q e = 1
  · have htwo := two_ne_zero_of_base_one hb₁
    have hq₂ : 2 < q := by
      have hq_le := hq.out.two_le
      by_contra! h
      have hq_eq : q = 2 := by omega
      subst q
      exact htwo ((ZMod.natCast_eq_zero_iff 2 2).2 dvd_rfl)
    refine ⟨2, hq₂, ?_⟩
    intro h₂
    have hfirst := quadraticExpr_shift hl hu₁ hb₁
    have hsecond := quadraticExpr_shift hl (hu 2 hq₂) hb₁
    unfold quadraticExpr at hfirst hsecond
    rw [h₀, h₁] at hfirst
    rw [h₀, h₂] at hsecond
    push_cast at hfirst hsecond
    apply mul_ne_zero htwo (pow_ne_zero 2 hs)
    linear_combination 2 * hfirst - hsecond
  · have h := linear_shift hl hu₁ hb₀ hb₁ hm
    rw [h₀, h₁, mul_zero, zero_sub] at h
    exact (hs (neg_eq_zero.mp h.symm)).elim

private theorem factorial_cast_ne_zero {q : ℕ} [hq : Fact q.Prime] :
    (Nat.factorial (q - 1) : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, hq.out.dvd_factorial]
  have := hq.out.pos
  omega

private theorem upper_in_block {e k n : ℕ} (hf : Nat.factorial k ≤ 10 ^ e)
    (hn : n < 10 ^ e + Nat.factorial k) : n < 10 ^ (e + 1) := by
  rw [pow_succ]
  omega

private theorem shift_in_window {e k n t : ℕ} (hn : n < 10 ^ e + Nat.factorial k)
    (ht : t < k + 1) :
    n + t * Nat.factorial k < 10 ^ e + Nat.factorial (k + 1) := by
  have h := Nat.mul_le_mul_right (Nat.factorial k) (show t ≤ k by omega)
  rw [Nat.factorial_succ, Nat.succ_mul]
  omega

private theorem residue_factorial_shift {q e k n t : ℕ} [hq : Fact q.Prime]
    (hl : 10 ^ e ≤ n) (hu : n + t * Nat.factorial k < 10 ^ (e + 1)) (hqk : q ≤ k) :
    residue q (n + t * Nat.factorial k) = residue q n := by
  have hq₂ := hq.out.two_le
  apply residue_period hl hu
  · exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hqk) t
  · exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) t

private theorem avoid_smaller {e k : ℕ} (hf : Nat.factorial k ≤ 10 ^ e) :
    ∃ n, 10 ^ e ≤ n ∧ n < 10 ^ e + Nat.factorial k ∧
      ∀ q, q.Prime → q ≤ k → residue q n ≠ 0 := by
  induction k with
  | zero =>
    refine ⟨10 ^ e, le_rfl, by simp, ?_⟩
    intro q hq hqk
    have := hq.two_le
    omega
  | succ k ih =>
    have hfac := Nat.factorial_le (Nat.le_succ k)
    obtain ⟨n, hn₀, hn₁, hn⟩ := ih (hfac.trans hf)
    by_cases hk : Nat.Prime (k + 1)
    · let : Fact (Nat.Prime (k + 1)) := ⟨hk⟩
      have hu (t : ℕ) (ht : t < k + 1) :
          n + t * Nat.factorial k < 10 ^ (e + 1) :=
        upper_in_block hf (shift_in_window hn₁ ht)
      have hs : (Nat.factorial k : ZMod (k + 1)) ≠ 0 := by
        simpa using (factorial_cast_ne_zero (q := k + 1))
      have hm : k + 1 - 1 ∣ Nat.factorial k := by
        have := hk.two_le
        exact Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨t, ht, ht₀⟩ := avoid_residue hn₀ hu hs hm
      refine ⟨n + t * Nat.factorial k, by omega, shift_in_window hn₁ ht, ?_⟩
      intro q hq hqk
      rcases Nat.eq_or_lt_of_le hqk with heq | hlt
      · subst q
        exact ht₀
      · let : Fact q.Prime := ⟨hq⟩
        rw [residue_factorial_shift hn₀ (hu t ht) (by omega)]
        exact hn q hq (by omega)
    · refine ⟨n, hn₀, hn₁.trans_le (Nat.add_le_add_left hfac _), ?_⟩
      intro q hq hqk
      apply hn q hq
      by_contra! h
      have h' : q = k + 1 := by omega
      exact hk (h' ▸ hq)

private theorem hit_residue {q e n s : ℕ} [hq : Fact q.Prime] (hl : 10 ^ e ≤ n)
    (hu : ∀ t < q, n + t * s < 10 ^ (e + 1)) (hs : (s : ZMod q) ≠ 0)
    (hm : q - 1 ∣ s) (hb₀ : base q e ≠ 0) (hb₁ : base q e ≠ 1) :
    ∃ t < q, residue q (n + t * s) = 0 := by
  let : NeZero q := ⟨hq.out.ne_zero⟩
  let t : ZMod q := (base q e - 1) * residue q n / (s : ZMod q)
  refine ⟨t.val, t.val_lt, ?_⟩
  have h := linear_shift hl (hu t.val t.val_lt) hb₀ hb₁
    (dvd_mul_of_dvd_right hm t.val)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  have ht : t * (s : ZMod q) = (base q e - 1) * residue q n := div_mul_cancel₀ _ hs
  rw [ht, sub_self, mul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.mpr hb₁)

private theorem lt_ten_pow (e : ℕ) : e < (10 : ℕ) ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem target_base {p : ℕ} [hp : Fact p.Prime] (hp₅ : 5 < p) :
    base p (Nat.factorial p) ≠ 0 ∧ base p (Nat.factorial p) ≠ 1 := by
  have h₁₀ : (10 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 10 p).mp hz
    change p ∣ 2 * 5 at hd
    rcases hp.out.dvd_mul.mp hd with h | h
    · exact (not_le_of_gt hp₅) ((Nat.le_of_dvd (by decide) h).trans (by decide))
    · exact (not_le_of_gt hp₅) (Nat.le_of_dvd (by decide) h)
  have h₉ : (9 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 9 p).mp hz
    change p ∣ 3 * 3 at hd
    have hh := (hp.out.dvd_mul.mp hd).elim id id
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hh
    omega
  have hb : base p (Nat.factorial p) = 10 := by
    have hm : p - 1 ∣ Nat.factorial p := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨j, hj⟩ := hm
    rw [base, pow_succ, hj, pow_mul, ZMod.pow_card_sub_one_eq_one h₁₀, one_pow, one_mul]
  refine ⟨by rwa [hb], ?_⟩
  intro hone
  apply h₉
  calc
    (9 : ZMod p) = 10 - 1 := by ring
    _ = 0 := sub_eq_zero.mpr (hb.symm.trans hone)

private theorem least_prime_from_residues {p n : ℕ} (hp : p.Prime) (hn : 1 < n)
    (h₀ : residue p n = 0) (hnz : ∀ q, q.Prime → q < p → residue q n ≠ 0) :
    a n = p := by
  have hnconcat : n ≤ concat n := by
    cases n with
    | zero => simp [concat]
    | succ n =>
      rw [concat]
      omega
  have hd : p ∣ concat n := (ZMod.natCast_eq_zero_iff (concat n) p).mp h₀
  have hle := Nat.minFac_le_of_dvd hp.two_le hd
  rw [a, if_neg (by omega)]
  apply le_antisymm hle
  by_contra! hlt
  have hprime := Nat.minFac_prime (show concat n ≠ 1 by omega)
  exact hnz _ hprime hlt ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.minFac_dvd _))

private theorem occurs (p : ℕ) (hp : p.Prime) : ∃ n, 1 ≤ n ∧ a n = p := by
  by_cases hp₅ : 5 < p
  · let : Fact p.Prime := ⟨hp⟩
    let e := Nat.factorial p
    let k := p - 1
    have hk : k + 1 = p := by dsimp [k]; omega
    have hf : Nat.factorial p ≤ 10 ^ e := (lt_ten_pow e).le
    have hfk : Nat.factorial k ≤ 10 ^ e := (Nat.factorial_le (Nat.sub_le p 1)).trans hf
    obtain ⟨n, hn₀, hn₁, hn⟩ := avoid_smaller hfk
    have hu (t : ℕ) (ht : t < p) : n + t * Nat.factorial k < 10 ^ (e + 1) := by
      rw [← hk] at ht
      apply upper_in_block hf
      rw [← hk]
      exact shift_in_window hn₁ ht
    have hm : p - 1 ∣ Nat.factorial k := Nat.dvd_factorial (by omega) le_rfl
    obtain ⟨hb₀, hb₁⟩ := target_base hp₅
    obtain ⟨t, ht, ht₀⟩ := hit_residue hn₀ hu factorial_cast_ne_zero hm hb₀ hb₁
    have he : 0 < e := Nat.factorial_pos p
    have hpow := lt_ten_pow e
    have hnlarge : 1 < n + t * Nat.factorial k := by omega
    refine ⟨n + t * Nat.factorial k, by omega, least_prime_from_residues hp hnlarge ht₀ ?_⟩
    intro q hq hqp
    let : Fact q.Prime := ⟨hq⟩
    have hqk : q ≤ k := by omega
    rw [residue_factorial_shift hn₀ (hu t ht) hqk]
    exact hn q hq hqk
  · -- The witnesses for 2, 3, and 5 are the examples in OEIS A320223.
    have := hp.two_le
    interval_cases p
    · exact ⟨2, by decide, by decide⟩
    · refine ⟨3, by decide, least_prime_from_residues hp (by decide) ?_ ?_⟩
      · exact (ZMod.natCast_eq_zero_iff _ _).mpr (by decide)
      · intro q hq hq₃ hz
        have := hq.two_le
        interval_cases q
        exact (by decide : ¬ 2 ∣ concat 3) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    · exact ((by decide : ¬ Nat.Prime 4) hp).elim
    · refine ⟨25, by decide, least_prime_from_residues hp (by decide) ?_ ?_⟩
      · exact (ZMod.natCast_eq_zero_iff _ _).mpr (by decide)
      · intro q hq hq₅ hz
        have := hq.two_le
        interval_cases q
        · exact (by decide : ¬ 2 ∣ concat 25) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        · exact (by decide : ¬ 3 ∣ concat 25) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        · exact (by decide : ¬ Nat.Prime 4) hq

end Proof_S_oeis_a320223

theorem OMA.solution : type_of% @OMA.S_oeis_a320223.main := by
  exact Proof_S_oeis_a320223.occurs
