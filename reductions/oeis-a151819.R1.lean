import OMAStatements.S_oeis_a151819

-- Reduction oeis-a151819.R1 of A151819: First component x of pairs (x,y) where x!+y! is a square, sorted on x.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Case split on x (with x ≤ y), all proved here except:
-- * x = 0 or x = 1: then x! + y! = y! + 1, which is Brocard's problem (H1).
-- * 7 ≤ x < y (H2).
-- Proved cases:
-- * 2 ≤ x ≤ 6, y ≥ 7: 63 divides y!, and x! mod 63 (2, 6, 24, 57, 27) is never a square mod 63.
-- * 2 ≤ x ≤ y ≤ 6: finite check, only (2, 2) and (4, 5).
-- * 7 ≤ x = y: 2 * x! is never a square, by a Bertrand prime p with x / 2 < p ≤ x, which divides
--   x! exactly once.

namespace OMA.R_oeis_a151819_R1

/-- Brocard's problem: `y! + 1` is a square only for `y = 4, 5, 7`. -/
def H1 : Prop := ∀ y n : ℕ, Nat.factorial y + 1 = n ^ 2 → y = 4 ∨ y = 5 ∨ y = 7

/-- No solutions of `x! + y! = n^2` with `7 ≤ x < y`. -/
def H2 : Prop :=
  ∀ x y n : ℕ, 7 ≤ x → x < y → Nat.factorial x + Nat.factorial y = n ^ 2 → False

lemma sq_mod63 : ∀ r, r < 63 → r ^ 2 % 63 ≠ 2 ∧ r ^ 2 % 63 ≠ 6 ∧ r ^ 2 % 63 ≠ 24 ∧
    r ^ 2 % 63 ≠ 57 ∧ r ^ 2 % 63 ≠ 27 := by
  decide

lemma dvd63 (y : ℕ) (hy : 7 ≤ y) : 63 ∣ Nat.factorial y :=
  Nat.dvd_trans ⟨80, by norm_num [Nat.factorial]⟩ (Nat.factorial_dvd_factorial hy)

lemma small_x_large_y (x y n : ℕ) (hx2 : 2 ≤ x) (hx6 : x ≤ 6) (hy : 7 ≤ y)
    (h : Nat.factorial x + Nat.factorial y = n ^ 2) : False := by
  obtain ⟨k, hk⟩ := dvd63 y hy
  have hm : Nat.factorial x % 63 = (n % 63) ^ 2 % 63 := by
    rw [← Nat.pow_mod, ← h, hk]
    omega
  have hr := sq_mod63 (n % 63) (Nat.mod_lt _ (by norm_num))
  generalize (n % 63) ^ 2 % 63 = t at hm hr
  interval_cases x <;> norm_num [Nat.factorial] at hm <;> omega

lemma small_both (x y n : ℕ) (hx2 : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 6)
    (h : Nat.factorial x + Nat.factorial y = n ^ 2) : (x = 2 ∧ y = 2) ∨ (x = 4 ∧ y = 5) := by
  have h6 : Nat.factorial 6 = 720 := rfl
  have hyb : Nat.factorial y ≤ 720 := h6 ▸ Nat.factorial_le hy
  have hxb : Nat.factorial x ≤ 720 := h6 ▸ Nat.factorial_le (le_trans hxy hy)
  have hn : n < 39 := by nlinarith
  have hx6 : x ≤ 6 := le_trans hxy hy
  interval_cases x <;> interval_cases y <;> norm_num [Nat.factorial] at h ⊢ <;>
    interval_cases n <;> omega

lemma not_sq_dvd_fact (p : ℕ) (hp : p.Prime) :
    ∀ x, p ≤ x → x < 2 * p → ¬ p ^ 2 ∣ Nat.factorial x := by
  intro x hpx
  induction x, hpx using Nat.le_induction with
  | base =>
    intro _ h
    rw [← Nat.mul_factorial_pred (by have := hp.pos; omega), pow_two] at h
    have h' : p ∣ Nat.factorial (p - 1) := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    have := (hp.dvd_factorial).mp h'
    have := hp.pos
    omega
  | succ x hle ih =>
    intro hx2 h
    rw [Nat.factorial_succ] at h
    have hcop : Nat.Coprime (p ^ 2) (x + 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith [Nat.zero_le (p * c)]
    exact ih (by omega) (hcop.dvd_of_dvd_mul_left h)

lemma diag (x n : ℕ) (hx : 7 ≤ x) (h : Nat.factorial x + Nat.factorial x = n ^ 2) : False := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
  have hpx : p ≤ x := by omega
  have hx2 : x < 2 * p := by omega
  have hdvd : p ∣ n ^ 2 := by
    rw [← h]
    exact Dvd.dvd.add ((hp.dvd_factorial).mpr hpx) ((hp.dvd_factorial).mpr hpx)
  have hpn : p ∣ n := hp.dvd_of_dvd_pow hdvd
  have hp2 : p ^ 2 ∣ 2 * Nat.factorial x := by
    have := pow_dvd_pow_of_dvd hpn 2
    rw [← h] at this
    rwa [two_mul]
  have hcop : Nat.Coprime (p ^ 2) 2 := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_primes hp Nat.prime_two]
    omega
  exact not_sq_dvd_fact p hp x hpx hx2 (hcop.dvd_of_dvd_mul_left hp2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a151819.main := by
  intro h1 h2 x y n hxy h
  unfold H1 at h1
  unfold H2 at h2
  rcases Nat.lt_or_ge x 2 with hx | hx
  · have hf : Nat.factorial x = 1 := by interval_cases x <;> rfl
    rw [hf, add_comm] at h
    rcases h1 y n h with rfl | rfl | rfl <;> interval_cases x <;> decide
  · rcases Nat.lt_or_ge x 7 with hx7 | hx7
    · rcases Nat.lt_or_ge y 7 with hy7 | hy7
      · rcases small_both x y n hx hxy (by omega) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · exact (small_x_large_y x y n hx (by omega) hy7 h).elim
    · rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
      · exact (diag x n hx7 h).elim
      · exact (h2 x y n hx7 hlt h).elim

end OMA.R_oeis_a151819_R1
