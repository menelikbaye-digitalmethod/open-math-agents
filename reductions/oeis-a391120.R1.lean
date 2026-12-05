import OMAStatements.S_oeis_a391120
import Mathlib

/-!
# Decimal 9 in powers, A391120

Credit: @kelanok

Multiplying a base by a power of ten preserves every exponent at which a 9 appears.
After removing trailing zeros, the only base which never meets 9 is 1. The first hit
for 2 is at exponent 12. Bases ending in 3, 7, or 9 hit by exponent 2.
Those ending in 5 or 6 hit by exponents 8 and 7 respectively.
The remaining bounded-exponent conjecture splits by the last nonzero digit.

The irrational rotation argument generalizes the base-2 prefix lemma in the project's
`proofs/mse-3371305.lean` ([PR 14775](https://github.com/lefttosolve2/open-math-agents/pull/14775)).
The leading-9 observation is also recorded in OEIS A367821.
The full bounded-exponent conjecture is OEIS A391120.
-/
namespace OMA.R_oeis_a391120_R1
open Real Set OMA.S_oeis_a391120

/-- Normalized bases ending in 2, 4, or 8, other than 2 itself, hit a 9 by exponent 11. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) →
  ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

/-- Normalized bases ending in 1, other than 1 itself, hit a 9 by exponent 11. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 10 = 1 →
  ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

section

private theorem irrational_log {u : ℕ} (hu : 1 < u) (h10 : ¬ 10 ∣ u) :
    Irrational (logb 10 u) := by
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hc : 0 < logb (10 : ℝ) u := logb_pos (by norm_num) (by exact_mod_cast hu)
  have hcast : (q.num : ℝ) / (q.den : ℝ) = logb 10 u := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den q)
    simpa [hq] using h
  have he := (div_eq_iff hd.ne').mp hcast
  have ha : 0 < q.num := by exact_mod_cast (he ▸ mul_pos hc hd)
  have hn : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg ha.le
  have hp : (10 : ℝ) ^ q.num.toNat = (u : ℝ) ^ q.den := by
    rw [← rpow_natCast, hn, he, rpow_mul_natCast (by norm_num : 0 ≤ (10 : ℝ)),
      rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < u by omega))]
  have hp' : (10 : ℕ) ^ q.num.toNat = u ^ q.den := by exact_mod_cast hp
  have hdiv : 10 ∣ u ^ q.den := hp' ▸ dvd_pow_self 10 (by omega)
  have htwo := (by decide : Nat.Prime 2).dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans hdiv)
  have hfive := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans hdiv)
  exact h10 (by omega)

private theorem digits_div (m j : ℕ) :
    Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : m = 0
    · simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h]
      rfl

private theorem leading (u n : ℕ) (hu : 1 < u) (hirr : Irrational (logb 10 u)) (hn : 0 < n) :
    ∃ k j : ℕ, u ^ k / 10 ^ j = n := by
  let c := logb 10 u
  let Q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hc : 0 < c := logb_pos (by norm_num) (by exact_mod_cast hu)
  have hdZ : DenseRange (fun k : ℤ => k • Q c) := by
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa [c] using hirr)
  have hdN : DenseRange (fun k : ℕ => Q ((k : ℝ) * c)) := by
    simpa only [Q, ← nsmul_eq_mul, AddCircle.coe_nsmul] using
      denseRange_zsmul_iff_nsmul.mp hdZ
  let a := logb 10 n
  let b := logb 10 (n + 1 : ℕ)
  have hnh : (0 : ℝ) < n := by exact_mod_cast hn
  have hab : a < b := logb_lt_logb (by norm_num) hnh (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨m, hm⟩ := exists_nat_gt (b / c)
  have hb : b < (m : ℝ) * c := (div_lt_iff₀ hc).mp hm
  let I := Ioo (a - (m : ℝ) * c) (b - (m : ℝ) * c)
  have hopen : IsOpen (Q '' I) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hin : (Q '' I).Nonempty := (nonempty_Ioo.mpr (sub_lt_sub_right hab _)).image _
  obtain ⟨_, ⟨x, hx, hqx⟩, ⟨k, hqk⟩⟩ := hdN.inter_open_nonempty _ hopen hin
  have heq : Q ((k : ℝ) * c - x) = 0 := by
    change ((↑((k : ℝ) * c - x)) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub]
    change Q ((k : ℝ) * c) - Q x = 0
    change Q ((k : ℝ) * c) = _ at hqk
    rw [hqk, hqx, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp heq
  have hzR : (z : ℝ) = (k : ℝ) * c - x := by
    simpa only [zsmul_eq_mul, mul_one] using hz
  have hlo : a < x + (m : ℝ) * c := by linarith [hx.1]
  have hhi : x + (m : ℝ) * c < b := by linarith [hx.2]
  have hzpos : 0 < (z : ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg k) hc.le]
  have hzN : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hzpos.le)
  let N := m + k
  have hs : (N : ℝ) * c = (x + (m : ℝ) * c) + (z.toNat : ℝ) := by
    dsimp [N]
    rw [Nat.cast_add, hzN, hzR]
    ring
  have hpow : (u : ℝ) ^ N = (10 : ℝ) ^ (x + (m : ℝ) * c) * (10 : ℝ) ^ z.toNat := by
    rw [← rpow_natCast (10 : ℝ) z.toNat, ← rpow_add (by norm_num : 0 < (10 : ℝ)), ← hs]
    dsimp [c]
    rw [← logb_pow, rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (pow_pos (show 0 < u by omega) N))]
  have h₁ : (n : ℝ) < (10 : ℝ) ^ (x + (m : ℝ) * c) := by
    rw [← rpow_logb (by norm_num : 0 < (10 : ℝ)) (by norm_num) hnh]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hlo
  have h₂ : (10 : ℝ) ^ (x + (m : ℝ) * c) < (n + 1 : ℕ) := by
    rw [← rpow_logb (by norm_num : 0 < (10 : ℝ)) (by norm_num)
      (show (0 : ℝ) < (n + 1 : ℕ) by positivity)]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hhi
  refine ⟨N, z.toNat, Nat.div_eq_of_lt_le ?_ ?_⟩
  · exact_mod_cast ((mul_lt_mul_of_pos_right h₁ (show (0 : ℝ) < 10 ^ z.toNat by positivity)).le.trans_eq hpow.symm)
  · exact_mod_cast (hpow.trans_lt (mul_lt_mul_of_pos_right h₂ (show (0 : ℝ) < 10 ^ z.toNat by positivity)))

private theorem nine_eventually {n : ℕ} (hn : 1 < n) (hnorm : ¬ 10 ∣ n) :
    ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨k, j, h⟩ := leading n 9 hn (irrational_log hn hnorm) (by decide)
  have digit : 9 ∈ (Nat.digits 10 (n ^ k)).drop j := by
    rw [← digits_div, h]
    decide
  exact ⟨k, List.mem_of_mem_drop digit⟩

lemma trailing_zeros (n j : ℕ) (hn : 0 < n) : a (10 ^ j * n) = a n := by
  classical
  have hit (k : ℕ) : 9 ∈ Nat.digits 10 ((10 ^ j * n) ^ k) ↔ 9 ∈ Nat.digits 10 (n ^ k) := by
    rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (pow_pos hn k)]
    simp
  have exists_iff : (∃ k : ℕ, 9 ∈ Nat.digits 10 ((10 ^ j * n) ^ k)) ↔
      ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := exists_congr hit
  by_cases h : ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k)
  · have h' := exists_iff.2 h
    unfold a
    rw [dif_pos h', dif_pos h]
    exact_mod_cast le_antisymm (Nat.find_min' h' ((hit _).2 (Nat.find_spec h)))
      (Nat.find_min' h ((hit _).1 (Nat.find_spec h')))
  · unfold a
    rw [dif_neg h, dif_neg (fun h' => h (exists_iff.1 h'))]

private lemma missing (n : ℕ) : a n = -1 ↔ ¬ ∃ k : ℕ, 9 ∈ Nat.digits 10 (n ^ k) := by
  classical
  unfold a
  split <;> simp_all

private lemma a_one : a 1 = -1 := by
  apply (missing 1).2
  rintro ⟨k, h⟩
  rw [one_pow] at h
  exact (by decide : 9 ∉ Nat.digits 10 1) h

lemma no_nine_iff (n : ℕ) (hn : 0 < n) : a n = -1 ↔ ∃ j : ℕ, n = 10 ^ j := by
  constructor
  · intro h
    obtain ⟨j, m, h10, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 10 (by decide)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at h10)
    rw [hm, trailing_zeros m j hm0] at h
    have hm1 : m = 1 := by
      by_contra h1
      exact (missing m).1 h (nine_eventually (by omega) h10)
    exact ⟨j, by simpa [hm1] using hm⟩
  · rintro ⟨j, rfl⟩
    simpa using (trailing_zeros 1 j (by decide)).trans a_one

private lemma a_two : a 2 = 12 := by
  classical
  have at12 : 9 ∈ Nat.digits 10 (2 ^ 12) := by decide
  have hit : ∃ k : ℕ, 9 ∈ Nat.digits 10 (2 ^ k) := ⟨12, at12⟩
  have below : ∀ k : Fin 12, 9 ∉ Nat.digits 10 (2 ^ (k : ℕ)) := by decide
  have le := Nat.find_min' hit at12
  have ge : 12 ≤ Nat.find hit := by
    by_contra! h
    exact below ⟨Nat.find hit, h⟩ (Nat.find_spec hit)
  unfold a
  rw [dif_pos hit]
  omega

lemma first_nine_on_twice_power (j : ℕ) : a (2 * 10 ^ j) = 12 := by
  rw [mul_comm, trailing_zeros 2 j (by decide), a_two]

private lemma last_nine (m : ℕ) (h : m % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : m ≠ 0), h]
  simp

private lemma digit_at (m i : ℕ) (h : (m / 10 ^ i) % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  apply List.mem_of_mem_drop (i := i)
  rw [← digits_div]
  exact last_nine _ h

/-- The eighth power of every base ending in 5 ends in 90625. -/
lemma ending_five (m : ℕ) (h5 : m % 10 = 5) : 9 ∈ Nat.digits 10 (m ^ 8) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 5 * t ∧ t % 2 = 1 := ⟨m / 5, by omega⟩
  have checks : ∀ x : Fin 32, (x : ℕ) % 2 = 1 → (x : ℕ) ^ 8 % 32 = 1 := by decide
  have ht8 : t ^ 8 % 32 = 1 := by
    rw [Nat.pow_mod]
    exact checks ⟨t % 32, by omega⟩ (by simpa using (show (t % 32) % 2 = 1 by omega))
  apply digit_at _ 4
  rw [ht.1, mul_pow]
  norm_num
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma six_certificates : ∀ t : Fin 1000, ∃ k : Fin 8, ∃ i : Fin 4,
    ((((10 * (t : ℕ) + 6) ^ (k : ℕ)) % 10000) / 10 ^ (i : ℕ)) % 10 = 9 := by
  decide +kernel

/-- For last digit 6, the last four digits suffice for a hit by exponent 7. -/
lemma ending_six (m : ℕ) (h6 : m % 10 = 6) :
    ∃ k : ℕ, k ≤ 7 ∧ 9 ∈ Nat.digits 10 (m ^ k) := by
  obtain ⟨k, i, h⟩ := six_certificates ⟨m % 10000 / 10, by omega⟩
  change (((10 * (m % 10000 / 10) + 6) ^ (k : ℕ) % 10000) / 10 ^ (i : ℕ)) % 10 = 9 at h
  have hbase : 10 * (m % 10000 / 10) + 6 = m % 10000 := by omega
  rw [hbase, ← Nat.pow_mod] at h
  refine ⟨k, by omega, digit_at _ (i : ℕ) ?_⟩
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
  rcases hi with hi | hi | hi | hi <;> rw [hi] at h ⊢ <;> norm_num at h ⊢ <;> omega

private lemma early (h1 : H1) (h2 : H2) (m : ℕ) (hm : 2 < m) (h10 : ¬ 10 ∣ m) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (m ^ k) := by
  by_cases h9 : m % 10 = 9
  · exact ⟨1, by decide, by simpa using last_nine m h9⟩
  by_cases hc : m % 10 = 3 ∨ m % 10 = 7
  · refine ⟨2, by decide, last_nine _ ?_⟩
    rw [pow_two, Nat.mul_mod]
    rcases hc with h | h <;> rw [h]
  by_cases h5 : m % 10 = 5
  · exact ⟨8, by decide, ending_five m h5⟩
  by_cases h6 : m % 10 = 6
  · obtain ⟨k, hk, hit⟩ := ending_six m h6
    exact ⟨k, by omega, hit⟩
  by_cases he : m % 10 ∈ ([2, 4, 8] : List ℕ)
  · exact h1 m hm he
  · apply h2 m hm
    simp at he
    omega

private lemma hit_by {n k : ℕ} (h : 9 ∈ Nat.digits 10 (n ^ k)) : a n ≤ k := by
  classical
  have hex : ∃ j : ℕ, 9 ∈ Nat.digits 10 (n ^ j) := ⟨k, h⟩
  unfold a
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex h

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391120.main := by
  intro h1 h2 n hn
  have bound : a n ≤ 11 ∨ (a n = 12 ∧ ∃ j : ℕ, n = 2 * 10 ^ j) := by
    obtain ⟨j, m, h10, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by decide)
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at h10)
    rw [hm, trailing_zeros m j hm0]
    by_cases hm1 : m = 1
    · left
      rw [hm1, a_one]
      decide
    by_cases hm2 : m = 2
    · exact Or.inr ⟨hm2 ▸ a_two, j, by rw [hm2, mul_comm]⟩
    obtain ⟨k, hk, hit⟩ := early h1 h2 m (by omega) h10
    exact Or.inl ((hit_by hit).trans (by exact_mod_cast hk))
  refine ⟨by rcases bound with h | ⟨h, _⟩ <;> omega, no_nine_iff n (by omega), ?_⟩
  constructor
  · intro h
    rcases bound with h' | ⟨_, h'⟩
    · omega
    · exact h'
  · rintro ⟨j, rfl⟩
    exact first_nine_on_twice_power j

end OMA.R_oeis_a391120_R1
