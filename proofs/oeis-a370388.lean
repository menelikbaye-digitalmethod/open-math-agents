import OMAStatements.S_oeis_a370388
import Mathlib

/-!
Proof of Oudra's three formulas for A370388.

Closed form of the tails of the continued fraction (downward induction), which gives
cf n = ((3n-2) * L(n-2) + n * (n-2)!) / (2 * (3n-2)) with L the left factorial; then the
denominator divides 2 * (3n-2), and at the least m with p | 3m-2 (3m-2 = p or 2p) it equals p.
-/

namespace OMA.P370388

open OMA.S_oeis_a370388

/-- Left factorial. -/
def LN (i : ℕ) : ℕ := ∑ t ∈ Finset.range i, t.factorial

lemma LN_succ (i : ℕ) : LN (i + 1) = LN i + i.factorial := Finset.sum_range_succ _ _

lemma LN_mono {i j : ℕ} (h : i ≤ j) : LN i ≤ LN j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [LN_succ]; omega

lemma LN_even (j : ℕ) : 2 ∣ LN (j + 2) := by
  induction j with
  | zero => simp [LN, Finset.sum_range_succ]
  | succ j ih =>
    rw [LN_succ]
    exact Nat.dvd_add ih (Nat.dvd_factorial (by norm_num) (by omega))

def E (n i : ℕ) : ℚ :=
  (n : ℚ) * ((n - 2).factorial : ℚ) + (3 * (n : ℚ) - 2) * ((LN (n - 2) : ℚ) - (LN i : ℚ))

lemma E_pos {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n - 2) : 0 < E n i := by
  unfold E
  have h1 : (LN i : ℚ) ≤ (LN (n - 2) : ℚ) := by exact_mod_cast LN_mono hi
  have h2 : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have h3 : 0 ≤ (3 * (n : ℚ) - 2) * ((LN (n - 2) : ℚ) - (LN i : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 < (n : ℚ) * ((n - 2).factorial : ℚ) := by positivity
  linarith

lemma E_rec (n i : ℕ) : ((i : ℚ) + 2) * E n (i + 1) - E n (i + 2) = ((i : ℚ) + 1) * E n i := by
  unfold E
  rw [LN_succ (i + 1), LN_succ i, Nat.factorial_succ]
  push_cast
  ring

lemma g_closed : ∀ j i : ℕ, g (i + 3) j =
    ((i : ℚ) + 3) * ((i : ℚ) + 1) * E (i + 3 + j) i / (((i : ℚ) + 2) * E (i + 3 + j) (i + 1)) := by
  intro j
  induction j with
  | zero =>
    intro i
    have hf : (0 : ℚ) < (i.factorial : ℚ) := by positivity
    have hi : (0 : ℚ) ≤ (i : ℚ) := by positivity
    have e1 : E (i + 3) (i + 1) = ((i : ℚ) + 3) * (((i : ℚ) + 1) * (i.factorial : ℚ)) := by
      unfold E
      have : i + 3 - 2 = i + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have e0 : E (i + 3) i = ((i : ℚ) + 3) * (((i : ℚ) + 1) * (i.factorial : ℚ))
        + (3 * ((i : ℚ) + 3) - 2) * (i.factorial : ℚ) := by
      unfold E
      have : i + 3 - 2 = i + 1 := by omega
      rw [this, LN_succ, Nat.factorial_succ]; push_cast; ring
    show ((i + 3 : ℕ) : ℚ) + 2 = _
    rw [Nat.add_zero, e1, e0, eq_div_iff (by positivity)]
    push_cast
    ring
  | succ j ih =>
    intro i
    have hn : i + 3 + (j + 1) = i + 1 + 3 + j := by omega
    have h := ih (i + 1)
    rw [← hn] at h
    have p1 : 0 < E (i + 3 + (j + 1)) (i + 1) := E_pos (by omega) (by omega)
    have p2 : 0 < E (i + 3 + (j + 1)) (i + 1 + 1) := E_pos (by omega) (by omega)
    have hr := E_rec (i + 3 + (j + 1)) i
    show ((i + 3 : ℕ) : ℚ) - (((i + 3 : ℕ) : ℚ) + 1) / g (i + 3 + 1) j = _
    have hg : g (i + 3 + 1) j = g (i + 1 + 3) j := rfl
    rw [hg, h]
    generalize E (i + 3 + (j + 1)) (i + 1) = e1 at *
    generalize E (i + 3 + (j + 1)) (i + 1 + 1) = e2 at *
    generalize E (i + 3 + (j + 1)) i = e0 at *
    have hi : (0 : ℚ) ≤ (i : ℚ) := by positivity
    have hi2 : ((i : ℚ) + 2) ≠ 0 := by positivity
    have hi3 : ((i : ℚ) + 3) ≠ 0 := by positivity
    have hi4 : ((i : ℚ) + 4) ≠ 0 := by positivity
    have he1 : e1 ≠ 0 := p1.ne'
    have he2 : e2 ≠ 0 := p2.ne'
    push_cast
    have hx : ((i : ℚ) + 3 + 1) / (((i : ℚ) + 1 + 3) * ((i : ℚ) + 1 + 1) * e1 / (((i : ℚ) + 1 + 2) * e2))
        = ((i : ℚ) + 3) * e2 / (((i : ℚ) + 2) * e1) := by
      field_simp
      ring
    rw [hx]
    field_simp
    linear_combination hr

/-- Twice the numerator: N(n) = (3n-2) L(n-2) + n (n-2)!, written for n = j + 3. -/
def N (j : ℕ) : ℕ := (3 * j + 7) * LN (j + 1) + (j + 3) * (j + 1).factorial

lemma cf_closed (j : ℕ) : cf (j + 3) = (N j : ℚ) / (2 * (3 * (j : ℚ) + 7)) := by
  have h := g_closed j 0
  have p0 : 0 < E (0 + 3 + j) 0 := E_pos (by omega) (by omega)
  have p1 : 0 < E (0 + 3 + j) (0 + 1) := E_pos (by omega) (by omega)
  have hr : E (0 + 3 + j) 0 - E (0 + 3 + j) (0 + 1) = 3 * (j : ℚ) + 7 := by
    unfold E
    rw [LN_succ 0]; push_cast; simp; ring
  have hN : E (0 + 3 + j) 0 = (N j : ℚ) := by
    unfold E N
    have : 0 + 3 + j - 2 = j + 1 := by omega
    rw [this]
    simp [LN]
    ring
  have hj : (0 : ℚ) ≤ (j : ℚ) := by positivity
  have hd : (3 * (j : ℚ) + 7) ≠ 0 := by positivity
  unfold cf
  have h1 : j + 3 - 2 = j + 1 := by omega
  rw [h1]
  show 1 / (((2 : ℕ) : ℚ) - (((2 : ℕ) : ℚ) + 1) / g (0 + 3) j) = _
  rw [h, ← hN]
  generalize E (0 + 3 + j) 0 = e0 at *
  generalize E (0 + 3 + j) (0 + 1) = e1 at *
  have he0 : e0 ≠ 0 := p0.ne'
  have he1 : e1 ≠ 0 := p1.ne'
  have e1eq : e1 = e0 - (3 * (j : ℚ) + 7) := by linarith
  have hy : (((2 : ℕ) : ℚ) + 1) / ((((0 : ℕ) : ℚ) + 3) * (((0 : ℕ) : ℚ) + 1) * e0 / ((((0 : ℕ) : ℚ) + 2) * e1))
      = 2 * e1 / e0 := by
    push_cast; field_simp; ring
  have hz : ((2 : ℕ) : ℚ) - 2 * (e0 - (3 * (j : ℚ) + 7)) / e0 = 2 * (3 * (j : ℚ) + 7) / e0 := by
    push_cast; field_simp; ring
  rw [hy, e1eq, hz, one_div, inv_div]

lemma N_even (j : ℕ) : 2 ∣ N j := by
  unfold N
  cases j with
  | zero => simp [LN]
  | succ j =>
    exact Nat.dvd_add (Dvd.dvd.mul_left (LN_even j) _)
      (Dvd.dvd.mul_left (Nat.dvd_factorial (by norm_num) (by omega)) _)

lemma N_four (j : ℕ) (hj : j % 2 = 1) : 4 ∣ N j := by
  unfold N
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩
  obtain ⟨u, hu⟩ := LN_even (2 * t)
  obtain ⟨v, hv⟩ : 2 ∣ (2 * t + 1 + 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
  have h1 : 2 * t + 1 + 1 = 2 * t + 2 := by omega
  rw [h1] at hv ⊢
  rw [hu, hv]
  exact ⟨(3 * t + 5) * u + (t + 2) * v, by ring⟩

lemma N_not_dvd (j p : ℕ) (hp : p.Prime) (hlt : j + 3 < p) (h7 : p ∣ 3 * j + 7) : ¬ p ∣ N j := by
  intro h
  unfold N at h
  have h2 : p ∣ (j + 3) * (j + 1).factorial :=
    (Nat.dvd_add_right (Dvd.dvd.mul_right h7 _)).mp h
  rcases hp.dvd_mul.mp h2 with h3 | h3
  · exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
  · exact absurd (hp.dvd_factorial.mp h3) (by omega)

lemma den_eq (x : ℚ) (c p : ℕ) (hp : p.Prime) (hc : ¬ p ∣ c) (hx : x = (c : ℚ) / (p : ℚ)) :
    x.den = p := by
  have h := Rat.den_div_eq_of_coprime (a := (c : ℤ)) (b := (p : ℤ))
    (by exact_mod_cast hp.pos)
    (by simpa using ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc).symm)
  have hx' : x = ((c : ℤ) : ℚ) / ((p : ℤ) : ℚ) := by simpa using hx
  rw [← hx'] at h
  exact_mod_cast h

/-- At the right index the denominator is p. -/
lemma den_at (p m : ℕ) (hp : p.Prime) (hm3 : 3 ≤ m) (hmp : m < p)
    (h : 3 * m = p + 2 ∨ 3 * m = 2 * p + 2) : A369797 m = p := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  unfold A369797
  obtain ⟨c, hc⟩ := N_even j
  rcases h with h | h
  · have h7 : 3 * j + 7 = p := by omega
    have hnd := N_not_dvd j p hp hmp (by rw [h7])
    apply den_eq _ c p hp
    · intro hd; exact hnd (hc ▸ Dvd.dvd.mul_left hd 2)
    · rw [cf_closed, hc, ← h7]; push_cast
      have : (3 * (j : ℚ) + 7) ≠ 0 := by positivity
      field_simp
  · have h7 : 3 * j + 7 = 2 * p := by omega
    have hnd := N_not_dvd j p hp hmp (by rw [h7]; exact Dvd.intro_left 2 rfl)
    obtain ⟨d, hd4⟩ := N_four j (by omega)
    apply den_eq _ d p hp
    · intro hd; exact hnd (hd4 ▸ Dvd.dvd.mul_left hd 4)
    · have h7q : 3 * (j : ℚ) + 7 = 2 * (p : ℚ) := by exact_mod_cast h7
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      rw [cf_closed, hd4, h7q]; push_cast
      field_simp
      ring

/-- If the denominator at m is the prime p ≥ 5 then p divides 3m - 2. -/
lemma dvd_of_den (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm3 : 3 ≤ m) (h : A369797 m = p) :
    p ∣ 3 * m - 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  unfold A369797 at h
  have hd := Rat.den_dvd (N j : ℤ) ((2 * (3 * j + 7) : ℕ) : ℤ)
  rw [Rat.divInt_eq_div] at hd
  have he : cf (j + 3) = (((N j : ℤ)) : ℚ) / (((2 * (3 * j + 7) : ℕ) : ℤ) : ℚ) := by
    rw [cf_closed]; push_cast; ring
  rw [← he, h] at hd
  have hd' : p ∣ 2 * (3 * j + 7) := by exact_mod_cast hd
  have h2 : 3 * (j + 3) - 2 = 3 * j + 7 := by omega
  rw [h2]
  rcases hp.dvd_mul.mp hd' with h3 | h3
  · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
  · exact h3

/-- The arithmetic of r = (2/3) mod p. -/
lemma resid (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    let r := ((2 : ZMod p) * (3 : ZMod p)⁻¹).val
    r < p ∧ (3 * r = p + 2 ∨ 3 * r = 2 * p + 2) ∧
      (∀ m : ℕ, p ∣ 3 * m - 2 → 1 ≤ m → r ≤ m) ∧ ((3 : ZMod p)⁻¹).val = p + 1 - r := by
  intro r
  have hp : p.Prime := Fact.out
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hinv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3
  have hrlt : r < p := ZMod.val_lt _
  have hr : ((r : ℕ) : ZMod p) = (2 : ZMod p) * (3 : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
  have h3r : ((3 * r : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    push_cast; rw [hr]; linear_combination 2 * hinv
  rw [ZMod.natCast_eq_natCast_iff] at h3r
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0] at h3r
      have : p ∣ 2 := by
        have := (Nat.modEq_iff_dvd' (Nat.zero_le 2)).mp h3r
        simpa using this
      exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
    · exact h0
  have hdvd : p ∣ 3 * r - 2 := (Nat.modEq_iff_dvd' (by omega)).mp h3r.symm
  obtain ⟨k, hk⟩ := hdvd
  have hcase : 3 * r = p + 2 ∨ 3 * r = 2 * p + 2 := by
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; omega
      · exact h0
    have hk3 : k < 3 := by
      by_contra hcon
      have : p * 3 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> omega
  refine ⟨hrlt, hcase, ?_, ?_⟩
  · intro m hm hm1
    have hmm : (2 : ℕ) ≡ 3 * m [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hm
    have hz : ((2 : ℕ) : ZMod p) = ((3 * m : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmm
    push_cast at hz
    have hmr : ((m : ℕ) : ZMod p) = ((r : ℕ) : ZMod p) := by
      rw [hr]
      linear_combination (-(3 : ZMod p)⁻¹) * hz - (m : ZMod p) * hinv
    rw [ZMod.natCast_eq_natCast_iff] at hmr
    have : m % p = r % p := hmr
    rw [Nat.mod_eq_of_lt hrlt] at this
    rw [← this]
    exact Nat.mod_le _ _
  · have hc : (((p + 1 - r : ℕ)) : ZMod p) = (3 : ZMod p)⁻¹ := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [ZMod.natCast_self, hr]
      linear_combination (-1 : ZMod p) * hinv
    rw [← hc]
    exact ZMod.val_natCast_of_lt (by omega)

lemma prime_ge (n : ℕ) (hn : 2 < n) : 5 ≤ prime n := by
  unfold prime
  rw [← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

end OMA.P370388

open OMA.S_oeis_a370388 OMA.P370388 in
theorem OMA.solution : type_of% @OMA.S_oeis_a370388.main := by
  intro n hn
  have hp5 := prime_ge n hn
  have hp : (prime n).Prime := by unfold prime; exact Nat.prime_nth_prime _
  have : Fact (prime n).Prime := ⟨hp⟩
  obtain ⟨hrlt, hcase, hmin, hinv⟩ := resid (prime n) hp5
  have ha : a n = ((2 : ZMod (prime n)) * (3 : ZMod (prime n))⁻¹).val := by
    unfold a
    rw [if_neg (by omega)]
    apply le_antisymm
    · apply Nat.sInf_le
      exact ⟨by omega, den_at _ _ hp (by omega) hrlt hcase⟩
    · apply le_csInf
      · exact ⟨_, by omega, den_at _ _ hp (by omega) hrlt hcase⟩
      · rintro m ⟨hm3, hm⟩
        exact hmin m (dvd_of_den _ m hp hp5 hm3 hm) (by omega)
  refine ⟨ha, ?_, ?_⟩
  · rw [ha]
    unfold A039701
    rcases hcase with h | h
    · have : prime n % 3 = 1 := by omega
      rw [this]; omega
    · have : prime n % 3 = 2 := by omega
      rw [this]; omega
  · rw [ha]
    unfold A008864 A283419
    rw [hinv]
    rcases hcase with h | h <;> omega
