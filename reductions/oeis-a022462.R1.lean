import OMAStatements.S_oeis_a022462

-- Reduction oeis-a022462.R1 of A022462: a(n) = prime(n)*prime(n+2) mod prime(n+1).
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a022462_R1

/-- The prime-start case of Dusart, Estimates of some functions over primes without R.H.
(2010), Proposition 6.8, arXiv:1002.0442. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 396738 ≤ p →
    ∃ s : ℕ, s.Prime ∧ p < s ∧ (s : ℝ) ≤ p + (p : ℝ) / (25 * (Real.log p) ^ 2)

/-- The gap product bound for the finite range below the Dusart cutoff.
The excluded zero-based indices 2 and 7 correspond to terms 3 and 8. -/
def H2 : Prop :=
  ∀ k : ℕ, k ≠ 2 → k ≠ 7 →
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k + 1)
    let r := Nat.nth Nat.Prime (k + 2)
    p < 396738 → (q - p) * (r - q) < q

/-- The remaining triples have two gaps at least `25 * (log p)^2` and at least one
gap at least the square root of the prime at its right endpoint. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let p := Nat.nth Nat.Prime k
    let q := Nat.nth Nat.Prime (k + 1)
    let r := Nat.nth Nat.Prime (k + 2)
    let g := q - p
    let h := r - q
    396738 ≤ p → 25 * (Real.log p) ^ 2 ≤ (min (g : ℝ) (h : ℝ)) →
    (q ≤ g ^ 2 ∨ r ≤ h ^ 2) → g * h < q

lemma product_lt_of_square_bounds {p q r : ℕ} (hqr : q < r)
    (hleft : (q - p) ^ 2 < q) (hright : (r - q) ^ 2 < r) :
    (q - p) * (r - q) < q := by
  set g := q - p
  set h := r - q
  by_cases hhg : h ≤ g
  · exact (Nat.mul_le_mul_left g hhg).trans_lt (by simpa only [pow_two] using hleft)
  · have hle : (g + 1) * h ≤ h * h := Nat.mul_le_mul_right h (by omega)
    rw [Nat.add_mul, one_mul] at hle
    rw [pow_two] at hright
    omega

-- The counting argument is adapted from reductions/OeisA182126.conjecture3.R2.lean.
lemma next_prime_le {k s : ℕ} (hs : s.Prime) (hlt : Nat.nth Nat.Prime k < s) :
    Nat.nth Nat.Prime (k + 1) ≤ s := by
  have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
      if_pos (Nat.prime_nth_prime k)]
  have hle : k + 1 ≤ Nat.count Nat.Prime s := hcount ▸ Nat.count_monotone _ hlt
  calc
    Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime s) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hle
    _ = s := Nat.nth_count hs

private lemma dusart_gap (hd : H1) (k : ℕ) (hk : 396738 ≤ Nat.nth Nat.Prime k) :
    25 * (Real.log (Nat.nth Nat.Prime k)) ^ 2 *
      ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) ≤
      Nat.nth Nat.Prime k := by
  obtain ⟨s, hs, hps, hbound⟩ := hd _ (Nat.prime_nth_prime k) hk
  have hnext := next_prime_le hs hps
  have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ k)
  set p := Nat.nth Nat.Prime k
  set q := Nat.nth Nat.Prime (k + 1)
  have hp : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hden : 0 < 25 * (Real.log p) ^ 2 := mul_pos (by norm_num) (pow_pos (Real.log_pos hp) 2)
  have hqr : (q : ℝ) ≤ s := by exact_mod_cast hnext
  have hgap : (q : ℝ) - p ≤ (p : ℝ) / (25 * (Real.log p) ^ 2) := by linarith
  rw [Nat.cast_sub hmono, mul_comm]
  exact (le_div_iff₀ hden).mp hgap

private lemma gap_product (hd : H1) (hlong : H3) (k : ℕ)
    (hk : 396738 ≤ Nat.nth Nat.Prime k) :
    (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 1) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq := hmono (Nat.lt_succ_self k)
  have hqr := hmono (Nat.lt_succ_self (k + 1))
  have hleft := dusart_gap hd k hk
  have hright := dusart_gap hd (k + 1) (hk.trans hpq.le)
  specialize hlong k hk
  set p := Nat.nth Nat.Prime k
  set q := Nat.nth Nat.Prime (k + 1)
  set r := Nat.nth Nat.Prime (k + 2)
  set g := q - p
  set h := r - q
  by_cases hsquare : q ≤ g ^ 2 ∨ r ≤ h ^ 2
  · by_cases hsmall : 25 * (Real.log p) ^ 2 ≤ min (g : ℝ) (h : ℝ)
    · exact hlong hsmall hsquare
    · set t := 25 * (Real.log p) ^ 2
      have hp : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq.le
      have hlog := Real.log_le_log (by linarith : 0 < (p : ℝ)) hpqR
      have hlogp : 0 ≤ Real.log p := (Real.log_pos hp).le
      have hsq := pow_le_pow_left₀ hlogp hlog 2
      have hright' : t * (h : ℝ) ≤ q :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (Nat.cast_nonneg h)).trans hright
      have hleft' : t * (g : ℝ) ≤ q := hleft.trans (by exact_mod_cast hpq.le)
      have hmin : min (g : ℝ) (h : ℝ) < t := lt_of_not_ge hsmall
      rcases le_total (g : ℝ) (h : ℝ) with hgh | hhg
      · rw [min_eq_left hgh] at hmin
        have hh : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
        exact_mod_cast (mul_lt_mul_of_pos_right hmin hh).trans_le hright'
      · rw [min_eq_right hhg] at hmin
        have hg : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
        rw [mul_comm]
        exact_mod_cast (mul_lt_mul_of_pos_right hmin hg).trans_le hleft'
  · apply product_lt_of_square_bounds hqr
    · change g ^ 2 < q
      omega
    · change h ^ 2 < r
      omega

/-- The proposed representative is the middle prime minus the gap product. -/
private lemma mod_formula {p q r : ℕ} (hpq : p < q) (hqr : q < r)
    (hgap : (q - p) * (r - q) < q) :
    ((p * r % q : ℕ) : ℤ) =
      (p : ℤ) * r - (q : ℤ) * ((p : ℤ) + r - q - 1) := by
  have hgapZ : ((q : ℤ) - p) * ((r : ℤ) - q) < q := by
    rw [← Nat.cast_sub hpq.le, ← Nat.cast_sub hqr.le, ← Nat.cast_mul]
    exact_mod_cast hgap
  have hgpos : 0 < ((q : ℤ) - p) * ((r : ℤ) - q) :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hpq)) (sub_pos.mpr (by exact_mod_cast hqr))
  let a : ℤ := q - ((q : ℤ) - p) * ((r : ℤ) - q)
  have ha : 0 ≤ a := by dsimp [a]; omega
  have haq : a < q := by dsimp [a]; omega
  have hid : (p : ℤ) * r = a + (q : ℤ) * ((p : ℤ) + r - q - 1) := by
    dsimp [a]
    ring
  calc
    ((p * r % q : ℕ) : ℤ) = ((p : ℤ) * r) % q := by push_cast; rfl
    _ = a := by rw [hid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha haq]
    _ = _ := by rw [hid]; ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a022462.main := by
  intro hd hfinite hlong n hn hn3 hn8
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq := hmono (Nat.lt_succ_self k)
  have hqr := hmono (Nat.lt_succ_self (k + 1))
  have hgap : (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 1) := by
    rcases lt_or_ge (Nat.nth Nat.Prime k) 396738 with hs | hs
    · exact hfinite k (by omega) (by omega) hs
    · exact gap_product hd hlong k hs
  exact mod_formula hpq hqr hgap

end OMA.R_oeis_a022462_R1
