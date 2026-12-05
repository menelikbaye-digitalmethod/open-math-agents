import OMAStatements.S_oeis_a335038

namespace OMA.S_oeis_a335038

private def repunit (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

private theorem repunit_digits (k : ℕ) :
    Nat.digits 10 (repunit k) = List.replicate k 1 := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    have := (List.mem_replicate.mp hd).2
    omega
  · intro h
    simp

private theorem repunit_formula (k : ℕ) : 9 * repunit k + 1 = 10 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repunit, List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    change 9 * (1 + 10 * repunit k) + 1 = (9 * repunit k + 1) * 10
    ring

private theorem repunit_injective : Function.Injective repunit := by
  intro a b h
  apply (pow_right_injective₀ (show 0 < (10 : ℕ) by decide) (by decide))
  change (10 : ℕ) ^ a = 10 ^ b
  rw [← repunit_formula, ← repunit_formula, h]

private theorem repunit_dvd_iff (a b : ℕ) : repunit a ∣ repunit b ↔ a ∣ b := by
  have hf (k : ℕ) : 10 ^ k - 1 = 9 * repunit k := by
    rw [← repunit_formula]
    omega
  have hg := Nat.pow_sub_one_gcd_pow_sub_one 10 a b
  rw [hf, hf, hf, Nat.gcd_mul_left] at hg
  have he : (repunit a).gcd (repunit b) = repunit (a.gcd b) := by omega
  rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd, he]
  exact repunit_injective.eq_iff

private theorem repunit_pos {k : ℕ} (hk : 0 < k) : 0 < repunit k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [repunit, List.replicate_succ, Nat.ofDigits_cons]
  omega

private theorem repunit_zuckerman (k : ℕ) : zuckerman (repunit k) := by
  simp [zuckerman, digitProduct, repunit_digits, List.prod_replicate, Nat.mod_one]

-- Squaring modulo 9 * 210 tracks the residue of the repunit modulo 210.
private theorem repunit_coprime (k : ℕ) : Nat.Coprime (repunit (2 ^ k)) 210 := by
  have h (j : ℕ) : 10 ^ (2 ^ j) % 1890 = 10 ∨
      10 ^ (2 ^ j) % 1890 = 100 ∨ 10 ^ (2 ^ j) % 1890 = 550 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> decide
  have hf := repunit_formula (2 ^ k)
  have hm : repunit (2 ^ k) % 210 = 1 ∨ repunit (2 ^ k) % 210 = 11 ∨
      repunit (2 ^ k) % 210 = 61 := by
    rcases h k with h | h | h <;> omega
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases hm with h | h | h <;> rw [h] <;> decide

private theorem zuckerman_divisor_eq_repunit {d k : ℕ} (hz : zuckerman d)
    (hd : d ∣ repunit (2 ^ k)) : d = repunit (Nat.digits 10 d).length := by
  have hprod : digitProduct d ∣ d := Nat.dvd_of_mod_eq_zero hz.2
  have hall (x : ℕ) (hx : x ∈ Nat.digits 10 d) : x = 1 := by
    have hxlt := Nat.digits_lt_base (by decide : 1 < 10) hx
    have hxd : x ∣ digitProduct d := List.dvd_prod hx
    have hxc := (repunit_coprime k).coprime_dvd_left (hxd.trans (hprod.trans hd))
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      exact (Nat.ne_of_gt hz.1) (by simpa using hxd)
    interval_cases x <;> first | rfl | contradiction
  have hl := List.eq_replicate_of_mem hall
  rw [repunit, ← hl, Nat.ofDigits_digits]

private theorem tauZuck_repunit (k : ℕ) : tauZuck (repunit (2 ^ k)) = k + 1 := by
  classical
  let e : ℕ ↪ ℕ :=
    ⟨fun j => repunit (2 ^ j),
      fun _ _ h => (pow_right_injective₀ (show 0 < (2 : ℕ) by decide) (by decide))
        (repunit_injective h)⟩
  have hm : 0 < repunit (2 ^ k) := repunit_pos (by positivity)
  have hset : (Finset.Icc 1 (repunit (2 ^ k))).filter
      (fun d => repunit (2 ^ k) % d = 0 ∧ zuckerman d) =
      (Finset.range (k + 1)).map e := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨_, hd, hz⟩
      have hdvd := Nat.dvd_of_mod_eq_zero hd
      have he := zuckerman_divisor_eq_repunit hz hdvd
      have hlen := (repunit_dvd_iff _ _).mp (he ▸ hdvd)
      obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hlen
      refine ⟨j, by omega, ?_⟩
      change repunit (2 ^ j) = d
      rw [← heq, ← he]
    · rintro ⟨j, hj, rfl⟩
      change (1 ≤ repunit (2 ^ j) ∧ repunit (2 ^ j) ≤ repunit (2 ^ k)) ∧
        repunit (2 ^ k) % repunit (2 ^ j) = 0 ∧ zuckerman (repunit (2 ^ j))
      have hd := (repunit_dvd_iff _ _).mpr (pow_dvd_pow 2 (by omega : j ≤ k))
      exact ⟨⟨repunit_pos (by positivity), Nat.le_of_dvd hm hd⟩,
        Nat.mod_eq_zero_of_dvd hd, repunit_zuckerman _⟩
  unfold tauZuck
  rw [hset, Finset.card_map, Finset.card_range]

end OMA.S_oeis_a335038

open OMA.S_oeis_a335038 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335038.main := by
  classical
  intro n hn
  have h : ∃ m, tauZuck m = n :=
    ⟨repunit (2 ^ (n - 1)), (tauZuck_repunit (n - 1)).trans (by omega)⟩
  unfold a335038
  rw [dif_pos h]
  intro hz
  have hs := Nat.find_spec h
  rw [hz] at hs
  have hzero : tauZuck 0 = 0 := by
    simp [tauZuck]
  omega
