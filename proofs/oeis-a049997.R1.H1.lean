import OMAReductions.R_oeis_a049997_R1

/-!
# OEIS A049997 (R1.H1): Ribenboim square classes for Fibonacci quotients

Proves `OMA.R_oeis_a049997_R1.H1`: if `0 < d < n`, `d ∣ n`, and `fib n / fib d = y ^ 2`,
then `n ≤ 12`.
-/

namespace OMA.S_oeis_a049997.ProofH1

open Nat (fib)

section FibLucas

private def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

private lemma luc_pos : ∀ n, 0 < luc n
  | 0 => by simp [luc]
  | 1 => by simp [luc]
  | n + 2 => by
      rw [luc]
      exact Nat.add_pos_left (luc_pos (n + 1)) _

private lemma luc_eq_fibZ (n : ℕ) :
    (luc n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [luc]
  | one => simp [luc]
  | more n ih0 ih1 =>
      have h1 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
      have h2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
      rw [show n + 1 + 1 = n + 2 by omega, h2] at ih1
      rw [luc, show n + 2 + 1 = n + 3 by omega, h1, h2]
      push_cast
      rw [ih0, ih1]
      push_cast
      ring

private def fibZ : ℤ → ℤ
  | Int.ofNat n => (fib n : ℤ)
  | Int.negSucc n => if Even (n + 1) then -(fib (n + 1) : ℤ) else (fib (n + 1) : ℤ)

private lemma fibZ_nat (n : ℕ) : fibZ (n : ℤ) = (fib n : ℤ) := rfl

private lemma fibZ_neg_nat (n : ℕ) :
    fibZ (-(n : ℤ)) = if Even n then -(fib n : ℤ) else (fib n : ℤ) := by
  cases n with
  | zero => simp [fibZ]
  | succ n =>
      change fibZ (Int.negSucc n) = _
      rfl

private lemma fibZ_add_two (m : ℤ) : fibZ (m + 2) = fibZ (m + 1) + fibZ m := by
  cases m with
  | ofNat n =>
      change (fib (n + 2) : ℤ) = (fib (n + 1) : ℤ) + (fib n : ℤ)
      rw [Nat.fib_add_two]
      push_cast
      ring
  | negSucc n =>
      rcases n with _ | _ | n
      · simp [fibZ]
      · have h0 : Int.negSucc 1 + 2 = Int.ofNat 0 := rfl
        have h1 : Int.negSucc 1 + 1 = Int.negSucc 0 := rfl
        rw [h0, h1]
        simp [fibZ]
      · have h1 : Int.negSucc (n + 2) + 2 = Int.negSucc n := by omega
        have h2 : Int.negSucc (n + 2) + 1 = Int.negSucc (n + 1) := by omega
        rw [h1, h2]
        simp only [fibZ]
        have hfib : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
        have hpar2 : Even (n + 2 + 1) ↔ Even (n + 1) := by
          rw [show n + 2 + 1 = n + 1 + 2 by omega, Nat.even_add]
          simp
        by_cases h : Even (n + 1)
        · have h' : ¬ Even (n + 2) := by
            rw [show n + 2 = n + 1 + 1 by omega, Nat.even_add_one]
            exact not_not.mpr h
          have h'' : Even (n + 3) := hpar2.mpr h
          simp [h, h', h'', hfib]
        · have h' : Even (n + 2) := by
            rw [show n + 2 = n + 1 + 1 by omega, Nat.even_add_one]
            exact h
          have h'' : ¬ Even (n + 3) := mt hpar2.mp h
          simp [h, h', h'', hfib]

private def lucZ (m : ℤ) : ℤ := 2 * fibZ (m + 1) - fibZ m

private lemma lucZ_nat (n : ℕ) : lucZ (n : ℤ) = (luc n : ℤ) := by
  unfold lucZ
  rw [← Nat.cast_add_one, fibZ_nat, fibZ_nat, luc_eq_fibZ]

private lemma lucZ_neg_nat (n : ℕ) :
    lucZ (-(n : ℤ)) = if Even n then (luc n : ℤ) else -(luc n : ℤ) := by
  cases n with
  | zero => simp [lucZ, luc, fibZ]
  | succ n =>
      have h1 : (-(↑(n + 1) : ℤ)) + 1 = -(n : ℤ) := by push_cast; ring
      unfold lucZ
      rw [h1, fibZ_neg_nat, fibZ_neg_nat, luc_eq_fibZ]
      have hfib : (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := n))
      by_cases h : Even n
      · have h' : ¬ Even (n + 1) := fun hn1 => Nat.even_add_one.mp hn1 h
        simp [h, h']
        linarith
      · have h' : Even (n + 1) := Nat.even_add_one.mpr h
        simp [h, h']
        linarith

private lemma fib_two_mul (n : ℕ) : fib (2 * n) = fib n * luc n := by
  cases n with
  | zero => simp
  | succ k =>
      have h1 : 2 * (k + 1) = k + (k + 1) + 1 := by omega
      rw [h1, Nat.fib_add]
      have h2 : (luc (k + 1) : ℤ) = (fib (k + 2) : ℤ) + (fib k : ℤ) := by
        rw [luc_eq_fibZ]
        have hfib : (fib (k + 2) : ℤ) = (fib k : ℤ) + (fib (k + 1) : ℤ) := by
          exact_mod_cast (Nat.fib_add_two (n := k))
        linarith
      have h2nat : luc (k + 1) = fib (k + 2) + fib k := by exact_mod_cast h2
      rw [h2nat]
      ring

private lemma cassiniZ (n : ℕ) :
    (fib (n + 1) : ℤ) ^ 2 - (fib (n + 2) : ℤ) * (fib n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hfib : (fib (n + 3) : ℤ) = (fib (n + 1) : ℤ) + (fib (n + 2) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := n + 1))
      have hfib2 : (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := n))
      calc
        (fib (n + 1 + 1) : ℤ) ^ 2 - (fib (n + 1 + 2) : ℤ) * (fib (n + 1) : ℤ)
            = (fib (n + 2) : ℤ) ^ 2 - (fib (n + 3) : ℤ) * (fib (n + 1) : ℤ) := rfl
        _ = (fib (n + 2) : ℤ) ^ 2 - ((fib (n + 1) : ℤ) + (fib (n + 2) : ℤ)) * (fib (n + 1) : ℤ) := by
              rw [hfib]
        _ = (fib (n + 2) : ℤ) * (fib n : ℤ) - (fib (n + 1) : ℤ) ^ 2 := by
              rw [hfib2]; ring
        _ = -((fib (n + 1) : ℤ) ^ 2 - (fib (n + 2) : ℤ) * (fib n : ℤ)) := by ring
        _ = -(-1 : ℤ) ^ n := by rw [ih]
        _ = (-1 : ℤ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma luc_two_mul (n : ℕ) :
    (luc (2 * n) : ℤ) = (luc n : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ n := by
  have hL : (luc n : ℤ) = 2 * (fib (n + 1) : ℤ) - (fib n : ℤ) := luc_eq_fibZ n
  have h2L : (luc (2 * n) : ℤ) = 2 * (fib (2 * n + 1) : ℤ) - (fib (2 * n) : ℤ) :=
    luc_eq_fibZ (2 * n)
  have hfib21 : fib (2 * n + 1) = fib n ^ 2 + fib (n + 1) ^ 2 := by
    rw [show 2 * n = n + n by omega, Nat.fib_add n n]
    ring
  have hcass := cassiniZ n
  have hfib20 : fib (2 * n) = fib n * luc n := fib_two_mul n
  have hfib2 : (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
    exact_mod_cast (Nat.fib_add_two (n := n))
  rw [h2L, ← hcass]
  push_cast [hfib21, hfib20]
  rw [hfib2, hL]
  ring

private lemma fib_three_mul (n : ℕ) :
    (fib (3 * n) : ℤ) = (fib n : ℤ) * (5 * (fib n : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ n) := by
  cases n with
  | zero => simp
  | succ k =>
      have h1 : 3 * (k + 1) = 2 * (k + 1) + k + 1 := by omega
      rw [h1, Nat.fib_add]
      have h20 := fib_two_mul (k + 1)
      have h21 : fib (2 * (k + 1) + 1) = fib (k + 1) ^ 2 + fib (k + 2) ^ 2 := by
        rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, Nat.fib_add]
        ring
      have hL := luc_eq_fibZ (k + 1)
      have hcass := cassiniZ (k + 1)
      have hfib3 : (fib (k + 3) : ℤ) = (fib (k + 1) : ℤ) + (fib (k + 2) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 1))
      have hfib2 : (fib (k + 2) : ℤ) = (fib k : ℤ) + (fib (k + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k))
      have hL_rw : (luc (k + 1) : ℤ) = 2 * (fib (k + 2) : ℤ) - (fib (k + 1) : ℤ) := hL
      have hcass_rw : (-1 : ℤ) ^ (k + 1) = (fib (k + 2) : ℤ) ^ 2 - (fib (k + 3) : ℤ) * (fib (k + 1) : ℤ) :=
        hcass.symm
      push_cast [h20, h21]
      rw [hcass_rw, hfib3, hL_rw, hfib2]
      ring

private lemma luc_three_mul (n : ℕ) :
    (luc (3 * n) : ℤ) = (luc n : ℤ) * ((luc n : ℤ) ^ 2 - 3 * (-1 : ℤ) ^ n) := by
  have h3L := luc_eq_fibZ (3 * n)
  have hL := luc_eq_fibZ n
  have h30 := fib_three_mul n
  have h31 : (fib (3 * n + 1) : ℤ) = (fib (2 * n) : ℤ) * (fib n : ℤ) +
      (fib (2 * n + 1) : ℤ) * (fib (n + 1) : ℤ) := by
    rw [show 3 * n + 1 = 2 * n + n + 1 by omega, Nat.fib_add]
    push_cast
    rfl
  have h20 := fib_two_mul n
  have h21 : fib (2 * n + 1) = fib n ^ 2 + fib (n + 1) ^ 2 := by
    rw [show 2 * n = n + n by omega, Nat.fib_add]
    ring
  have hcass := cassiniZ n
  have hfib2 : (fib (n + 2) : ℤ) = (fib n : ℤ) + (fib (n + 1) : ℤ) := by
    exact_mod_cast (Nat.fib_add_two (n := n))
  rw [h3L, h31, h30, ← hcass]
  push_cast [h20, h21]
  rw [hL, hfib2]
  ring

private lemma gcd_fib_luc_dvd_two (n : ℕ) : (fib n).gcd (luc n) ∣ 2 := by
  have h1 : (fib n).gcd (luc n) ∣ fib n := Nat.gcd_dvd_left _ _
  have h2 : (fib n).gcd (luc n) ∣ luc n := Nat.gcd_dvd_right _ _
  have hcop : (fib n).Coprime (fib (n + 1)) := Nat.fib_coprime_fib_succ n
  have hZ : ((fib n).gcd (luc n) : ℤ) ∣ 2 * (fib (n + 1) : ℤ) := by
    have hsum : 2 * (fib (n + 1) : ℤ) = (luc n : ℤ) + (fib n : ℤ) := by
      rw [luc_eq_fibZ]; ring
    rw [hsum]
    exact dvd_add (Int.natCast_dvd_natCast.mpr h2) (Int.natCast_dvd_natCast.mpr h1)
  have hN : (fib n).gcd (luc n) ∣ 2 * fib (n + 1) := Int.natCast_dvd.mp hZ
  exact (hcop.coprime_dvd_left h1).dvd_of_dvd_mul_right hN

end FibLucas

section Periodicity

private def fibMod (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1 % M
  | n + 2 => (fibMod M (n + 1) + fibMod M n) % M

private lemma fib_mod_eq_fibMod (M : ℕ) (_hM : 0 < M) (n : ℕ) :
    fib n % M = fibMod M n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibMod]
  | one => simp [fibMod]
  | more n ih0 ih1 =>
      rw [Nat.fib_add_two, fibMod, Nat.add_mod, ih0, ih1, add_comm]

private lemma fibMod_periodic (M P : ℕ) (_hM : 0 < M)
    (h0 : fibMod M P = 0) (h1 : fibMod M (P + 1) = 1 % M) (n : ℕ) :
    fibMod M (n + P) = fibMod M n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [fibMod] using h0
  | one => simpa [fibMod, Nat.add_comm 1 P] using h1
  | more n ih0 ih1 =>
      have ha : n + 2 + P = (n + P) + 2 := by omega
      have hb : n + 1 + P = (n + P) + 1 := by omega
      rw [ha, fibMod, fibMod, ← hb, ih0, ih1]

private lemma fib_mod_periodic (M P : ℕ) (hM : 0 < M)
    (h0 : fib P % M = 0) (h1 : fib (P + 1) % M = 1 % M) (n : ℕ) :
    fib n % M = fib (n % P) % M := by
  rw [fib_mod_eq_fibMod M hM, fib_mod_eq_fibMod M hM]
  have hp0 : fibMod M P = 0 := by rwa [← fib_mod_eq_fibMod M hM]
  have hp1 : fibMod M (P + 1) = 1 % M := by rwa [← fib_mod_eq_fibMod M hM]
  have hdiv : ∀ q r : ℕ, fibMod M (r + P * q) = fibMod M r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        rw [Nat.mul_succ, ← Nat.add_assoc, fibMod_periodic M P hM hp0 hp1, ih]
  have hmod := hdiv (n / P) (n % P)
  rwa [Nat.mod_add_div] at hmod

private lemma luc_mod_eq (M : ℕ) (hM : 0 < M) (n : ℕ) :
    luc n % M = (2 * fib (n + 1) + (M - fib n % M)) % M := by
  have hZ : ((luc n : ℤ) - (2 * (fib (n + 1) : ℤ) + ((M - fib n % M : ℕ) : ℤ))) % (M : ℤ) = 0 := by
    rw [luc_eq_fibZ]
    have hlt : fib n % M < M := Nat.mod_lt _ hM
    have hcast : ((M - fib n % M : ℕ) : ℤ) = (M : ℤ) - ((fib n % M : ℕ) : ℤ) :=
      Int.ofNat_sub (le_of_lt hlt)
    have hdivZ : (fib n : ℤ) = (M : ℤ) * ((fib n / M : ℕ) : ℤ) + ((fib n % M : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (fib n) M).symm
    rw [hcast]
    have hsub : (2 * (fib (n + 1) : ℤ) - (fib n : ℤ) -
        (2 * (fib (n + 1) : ℤ) + ((M : ℤ) - ((fib n % M : ℕ) : ℤ)))) =
        -(((fib n / M : ℕ) : ℤ) + 1) * (M : ℤ) := by
      linarith [hdivZ]
    rw [hsub]
    simp
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hZ
  exact_mod_cast hmod

private lemma luc_mod_periodic (M P : ℕ) (hM : 0 < M) (_hP : 0 < P)
    (h0 : fib P % M = 0) (h1 : fib (P + 1) % M = 1 % M) (n : ℕ) :
    luc n % M = luc (n % P) % M := by
  rw [luc_mod_eq M hM n, luc_mod_eq M hM (n % P)]
  have hf0 := fib_mod_periodic M P hM h0 h1 n
  have hf1 : fib (n + 1) % M = fib (n % P + 1) % M := by
    rw [fib_mod_periodic M P hM h0 h1 (n + 1), fib_mod_periodic M P hM h0 h1 (n % P + 1)]
    congr 2
    rw [Nat.add_mod n 1 P, Nat.add_mod (n % P) 1 P, Nat.mod_mod_of_dvd _ dvd_rfl]
  rw [Nat.add_mod, Nat.mul_mod, hf1, ← Nat.mul_mod, hf0, ← Nat.add_mod]

private lemma three_dvd_fib_iff (n : ℕ) : 3 ∣ fib n ↔ 4 ∣ n := by
  have hper := fib_mod_periodic 3 8 (by decide) (by decide) (by decide) n
  rw [Nat.dvd_iff_mod_eq_zero, hper, ← Nat.dvd_iff_mod_eq_zero]
  have h8 : ∀ r : Fin 8, (3 ∣ fib r.val ↔ 4 ∣ r.val) := by decide
  have hr := h8 ⟨n % 8, Nat.mod_lt n (by decide)⟩
  simpa [Nat.dvd_iff_mod_eq_zero, Nat.dvd_mod_iff (by decide : 4 ∣ 8)] using hr

private lemma two_dvd_luc_iff (n : ℕ) : 2 ∣ luc n ↔ 3 ∣ n := by
  have hper := luc_mod_periodic 2 3 (by decide) (by decide) (by decide) (by decide) n
  rw [Nat.dvd_iff_mod_eq_zero, hper]
  have h3 : ∀ r : Fin 3, (luc r.val % 2 = 0 ↔ r.val = 0) := by decide
  rw [h3 ⟨n % 3, Nat.mod_lt n (by decide)⟩]
  exact (Nat.dvd_iff_mod_eq_zero).symm

private lemma three_dvd_luc_iff (n : ℕ) : 3 ∣ luc n ↔ n % 4 = 2 := by
  have hper := luc_mod_periodic 3 8 (by decide) (by decide) (by decide) (by decide) n
  rw [Nat.dvd_iff_mod_eq_zero, hper]
  have h8 : ∀ r : Fin 8, (luc r.val % 3 = 0 ↔ r.val % 4 = 2) := by decide
  have hr := h8 ⟨n % 8, Nat.mod_lt n (by decide)⟩
  simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using hr

private lemma luc_mod_four_of_even_not_three_dvd {k : ℕ} (hk2 : Even k) (hk3 : ¬ 3 ∣ k) :
    luc k % 4 = 3 := by
  have hper := luc_mod_periodic 4 6 (by decide) (by decide) (by decide) (by decide) k
  rw [hper]
  have hk2' : k % 2 = 0 := Nat.even_iff.mp hk2
  have hk3' : k % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hk3
  have h6 : ∀ r : Fin 6, r.val % 2 = 0 → r.val % 3 ≠ 0 → luc r.val % 4 = 3 := by decide
  apply h6 ⟨k % 6, Nat.mod_lt k (by decide)⟩
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] using hk2'
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)] using hk3'

private lemma luc_mod_eight_of_four_dvd_not_three_dvd {k : ℕ} (hk4 : 4 ∣ k) (hk3 : ¬ 3 ∣ k) :
    luc k % 8 = 7 := by
  have hper := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) k
  rw [hper]
  have hk4' : k % 4 = 0 := Nat.mod_eq_zero_of_dvd hk4
  have hk3' : k % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hk3
  have h12 : ∀ r : Fin 12, r.val % 4 = 0 → r.val % 3 ≠ 0 → luc r.val % 8 = 7 := by decide
  apply h12 ⟨k % 12, Nat.mod_lt k (by decide)⟩
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)] using hk4'
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using hk3'

end Periodicity

section ModLucas

private lemma fibZ_add_two_mul_mod_luc_gen (k : ℕ) :
    ∀ m : ℤ, (fibZ (m + 2 * k) : ZMod (luc k)) =
      -((-1 : ZMod (luc k)) ^ k) * (fibZ m : ZMod (luc k)) := by
  have hnat : ∀ m : ℕ, (fibZ ((m : ℤ) + 2 * k) : ZMod (luc k)) =
      -((-1 : ZMod (luc k)) ^ k) * (fibZ (m : ℤ) : ZMod (luc k)) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
        rw [Nat.cast_zero, zero_add]
        have hfib : (fib (2 * k) : ℤ) = (fib k : ℤ) * (luc k : ℤ) := by
          exact_mod_cast fib_two_mul k
        rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, fibZ_nat, hfib]
        simp [fibZ]
    | one =>
        rw [Nat.cast_one]
        have hfib21 : fib (2 * k + 1) = fib k ^ 2 + fib (k + 1) ^ 2 := by
          rw [show 2 * k = k + k by omega, Nat.fib_add]
          ring
        have hcass := cassiniZ k
        have hL := luc_eq_fibZ k
        have hfib2 : (fib (k + 2) : ℤ) = (fib k : ℤ) + (fib (k + 1) : ℤ) := by
          exact_mod_cast (Nat.fib_add_two (n := k))
        have hid : (fib (2 * k + 1) : ℤ) + (-1 : ℤ) ^ k = (fib (k + 1) : ℤ) * (luc k : ℤ) := by
          rw [← hcass]
          push_cast [hfib21]
          rw [hL, hfib2]
          ring
        have h1 : (1 : ℤ) + 2 * (k : ℤ) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, fibZ_nat, show fibZ (1 : ℤ) = (fib 1 : ℤ) by rfl]
        have hz : ((fib (2 * k + 1) : ZMod (luc k)) + (-1 : ZMod (luc k)) ^ k) = 0 := by
          have := congrArg (fun z : ℤ => (z : ZMod (luc k))) hid
          push_cast at this
          rw [this]
          simp
        have hfib1 : (fib 1 : ZMod (luc k)) = 1 := by simp
        simpa [hfib1] using add_eq_zero_iff_eq_neg.mp hz
    | more m ih0 ih1 =>
        have h2 : ((m + 2 : ℕ) : ℤ) + 2 * (k : ℤ) = ((m : ℤ) + 2 * (k : ℤ)) + 2 := by push_cast; ring
        have h1 : ((m : ℤ) + 2 * (k : ℤ)) + 1 = ((m + 1 : ℕ) : ℤ) + 2 * (k : ℤ) := by push_cast; ring
        have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2, fibZ_add_two, h1, hm2, fibZ_add_two, hm1, Int.cast_add, Int.cast_add, ih0, ih1]
        ring
  have hneg : ∀ m : ℕ, (fibZ (-(m : ℤ) + 2 * k) : ZMod (luc k)) =
      -((-1 : ZMod (luc k)) ^ k) * (fibZ (-(m : ℤ)) : ZMod (luc k)) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simpa using hnat 0
    | one =>
        have h0 := hnat 0
        have h1 := hnat 1
        have hstep : fibZ ((-1 : ℤ) + 2 * k) =
            fibZ ((1 : ℤ) + 2 * k) - fibZ ((0 : ℤ) + 2 * k) := by
          have h := fibZ_add_two ((-1 : ℤ) + 2 * k)
          rw [show (-1 : ℤ) + 2 * k + 2 = (1 : ℤ) + 2 * k by ring,
              show (-1 : ℤ) + 2 * k + 1 = (0 : ℤ) + 2 * k by ring] at h
          linarith [h]
        have hstep0 : fibZ (-1 : ℤ) = fibZ (1 : ℤ) - fibZ (0 : ℤ) := by
          have h := fibZ_add_two (-1 : ℤ)
          rw [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring] at h
          linarith [h]
        change (fibZ ((-1 : ℤ) + 2 * k) : ZMod (luc k)) =
          -((-1 : ZMod (luc k)) ^ k) * (fibZ (-1 : ℤ) : ZMod (luc k))
        rw [hstep, hstep0]
        simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
        push_cast [h0, h1]
        ring
    | more m ih0 ih1 =>
        have h2a : fibZ (-((m + 2 : ℕ) : ℤ) + 2 * k) =
            fibZ (-(m : ℤ) + 2 * k) - fibZ (-((m + 1 : ℕ) : ℤ) + 2 * k) := by
          have h := fibZ_add_two (-((m + 2 : ℕ) : ℤ) + 2 * k)
          rw [show -((m + 2 : ℕ) : ℤ) + 2 * k + 2 = -(m : ℤ) + 2 * k by push_cast; ring,
              show -((m + 2 : ℕ) : ℤ) + 2 * k + 1 = -((m + 1 : ℕ) : ℤ) + 2 * k by push_cast; ring] at h
          linarith [h]
        have h2b : fibZ (-((m + 2 : ℕ) : ℤ)) = fibZ (-(m : ℤ)) - fibZ (-((m + 1 : ℕ) : ℤ)) := by
          have h := fibZ_add_two (-((m + 2 : ℕ) : ℤ))
          rw [show -((m + 2 : ℕ) : ℤ) + 2 = -(m : ℤ) by push_cast; ring,
              show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at h
          linarith [h]
        change (fibZ (-((m + 2 : ℕ) : ℤ) + 2 * k) : ZMod (luc k)) = _
        rw [h2a, h2b, Int.cast_sub, Int.cast_sub, ih0, ih1]
        ring
  intro m
  cases m with
  | ofNat n => exact hnat n
  | negSucc n => simpa [Int.negSucc_eq] using hneg (n + 1)

private lemma fibZ_add_two_mul_mod_luc (k : ℕ) (hk : Even k) :
    ∀ m : ℤ, (fibZ (m + 2 * k) : ZMod (luc k)) = -(fibZ m : ZMod (luc k)) := by
  intro m
  rw [fibZ_add_two_mul_mod_luc_gen k m, hk.neg_one_pow]
  ring

private lemma lucZ_add_two_mul_mod_luc_gen (k : ℕ) (m : ℤ) :
    (lucZ (m + 2 * k) : ZMod (luc k)) =
      -((-1 : ZMod (luc k)) ^ k) * (lucZ m : ZMod (luc k)) := by
  unfold lucZ
  have h1 : m + 2 * (k : ℤ) + 1 = (m + 1) + 2 * (k : ℤ) := by ring
  rw [h1]
  push_cast [fibZ_add_two_mul_mod_luc_gen k (m + 1), fibZ_add_two_mul_mod_luc_gen k m]
  ring

private lemma luc_dvd_luc_of_odd_mul {c t : ℕ} (ht : Odd t) : luc c ∣ luc (t * c) := by
  obtain ⟨s, rfl⟩ := ht
  have hmod : (luc ((2 * s + 1) * c) : ZMod (luc c)) = 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
        have h1 : (luc ((2 * (s + 1) + 1) * c) : ZMod (luc c)) =
            (lucZ (((2 * (s + 1) + 1) * c : ℕ) : ℤ) : ZMod (luc c)) := by
          rw [lucZ_nat, Int.cast_natCast]
        have h2 : (((2 * (s + 1) + 1) * c : ℕ) : ℤ) =
            (((2 * s + 1) * c : ℕ) : ℤ) + 2 * (c : ℤ) := by push_cast; ring
        have h3 : (lucZ (((2 * s + 1) * c : ℕ) : ℤ) : ZMod (luc c)) =
            (luc ((2 * s + 1) * c) : ZMod (luc c)) := by
          rw [lucZ_nat, Int.cast_natCast]
        rw [h1, h2, lucZ_add_two_mul_mod_luc_gen, h3, ih, mul_zero]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hmod

private lemma fibZ_add_two_mul_odd_mod_luc (k s : ℕ) (hk : Even k) (hs : Odd s) :
    ∀ m : ℤ, (fibZ (m + 2 * k * s) : ZMod (luc k)) = -(fibZ m : ZMod (luc k)) := by
  have hall : ∀ t : ℕ, ∀ m : ℤ,
      (fibZ (m + 2 * k * t) : ZMod (luc k)) = (-1 : ZMod (luc k)) ^ t * (fibZ m : ZMod (luc k)) := by
    intro t
    induction t with
    | zero => intro m; simp
    | succ t ih =>
        intro m
        have heq : m + 2 * k * ((t + 1 : ℕ) : ℤ) = (m + 2 * k * (t : ℤ)) + 2 * (k : ℤ) := by
          push_cast; ring
        rw [heq, fibZ_add_two_mul_mod_luc k hk, ih m, pow_succ]
        ring
  intro m
  rw [hall s m, hs.neg_one_pow]
  ring

private lemma lucZ_add_two_mul_odd_mod_luc (k s : ℕ) (hk : Even k) (hs : Odd s) :
    ∀ m : ℤ, (lucZ (m + 2 * k * s) : ZMod (luc k)) = -(lucZ m : ZMod (luc k)) := by
  intro m
  unfold lucZ
  have h1 : m + 2 * (k : ℤ) * (s : ℤ) + 1 = (m + 1) + 2 * (k : ℤ) * (s : ℤ) := by ring
  rw [h1]
  push_cast [fibZ_add_two_mul_odd_mod_luc k s hk hs (m + 1),
    fibZ_add_two_mul_odd_mod_luc k s hk hs m]
  ring

end ModLucas

section CoprimeAndPrimes

private lemma gcd_two_mul_eq_gcd {m n b : ℕ} (hm : 0 < m)
    (hbm : ¬ 2 ^ (b + 1) ∣ m) (hbn : 2 ^ b ∣ n) :
    m.gcd (2 * n) = m.gcd n := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left n 2)))
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  set g := m.gcd (2 * n)
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgn : g ∣ 2 * n := Nat.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hgm
    omega
  obtain ⟨c, g', hg'odd, hcg⟩ := Nat.exists_eq_two_pow_mul_odd hg0
  have h2cm : 2 ^ c ∣ m := Nat.dvd_trans ⟨g', hcg⟩ hgm
  have hcb : c ≤ b := by
    by_contra hge
    have hbc : b + 1 ≤ c := by omega
    exact hbm ((Nat.pow_dvd_pow 2 hbc).trans h2cm)
  have h2cn : 2 ^ c ∣ n := (Nat.pow_dvd_pow 2 hcb).trans hbn
  have hg'n : g' ∣ n := by
    have hg'2n : g' ∣ 2 * n := Nat.dvd_trans ⟨2 ^ c, by rw [hcg, mul_comm]⟩ hgn
    exact (hg'odd.coprime_two_left).symm.dvd_of_dvd_mul_left hg'2n
  have hcop : (2 ^ c).Coprime g' := hg'odd.coprime_two_left.pow_left c
  rw [hcg]
  exact hcop.mul_dvd_of_dvd_of_dvd h2cn hg'n

private lemma coprime_fib_luc_of_two_pow {m n b : ℕ} (hm : 0 < m) (_hn : 0 < n) (_hb : 0 < b)
    (hbm : ¬ 2 ^ b ∣ m) (hbn : 2 ^ b ∣ n) (hn3 : ¬ 3 ∣ n) :
    (fib m).Coprime (luc n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := (fib m).gcd (luc n)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (luc_pos n)
  have hg1 : 1 < g := by omega
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg1.ne'
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpm : p ∣ fib m := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ luc n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hodd : ¬ 2 ∣ luc n := (two_dvd_luc_iff n).not.mpr hn3
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpn
    exact hodd hpn
  have hp2n : p ∣ fib (2 * n) := hpn.trans ⟨fib n, by rw [fib_two_mul, mul_comm]⟩
  have hpgcd : p ∣ (fib m).gcd (fib (2 * n)) := Nat.dvd_gcd hpm hp2n
  have hbm' : ¬ 2 ^ (b + 1) ∣ m := fun h => hbm ((Nat.pow_dvd_pow 2 (Nat.le_succ b)).trans h)
  rw [← Nat.fib_gcd, gcd_two_mul_eq_gcd hm hbm' hbn] at hpgcd
  have hpfn : p ∣ fib n := hpgcd.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_right m n))
  have hpdvd2 : p ∣ 2 := (Nat.dvd_gcd hpfn hpn).trans (gcd_fib_luc_dvd_two n)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpdvd2 |>.resolve_left hp.ne_one)

private lemma coprime_luc_luc_of_two_pow {c n b : ℕ} (hc : 0 < c) (_hn : 0 < n) (_hb : 0 < b)
    (hbc : ¬ 2 ^ (b + 1) ∣ 2 * c) (hbn : 2 ^ b ∣ n) (hn3 : ¬ 3 ∣ n) :
    (luc c).Coprime (luc n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := (luc c).gcd (luc n)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (luc_pos n)
  have hg1 : 1 < g := by omega
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg1.ne'
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpc : p ∣ luc c := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ luc n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hodd : ¬ 2 ∣ luc n := (two_dvd_luc_iff n).not.mpr hn3
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpn
    exact hodd hpn
  have hp2c : p ∣ fib (2 * c) := hpc.trans ⟨fib c, by rw [fib_two_mul, mul_comm]⟩
  have hp2n : p ∣ fib (2 * n) := hpn.trans ⟨fib n, by rw [fib_two_mul, mul_comm]⟩
  have hpgcd : p ∣ (fib (2 * c)).gcd (fib (2 * n)) := Nat.dvd_gcd hp2c hp2n
  rw [← Nat.fib_gcd, gcd_two_mul_eq_gcd (by omega : 0 < 2 * c) hbc hbn] at hpgcd
  have hpfn : p ∣ fib n := hpgcd.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_right (2 * c) n))
  have hpdvd2 : p ∣ 2 := (Nat.dvd_gcd hpfn hpn).trans (gcd_fib_luc_dvd_two n)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpdvd2 |>.resolve_left hp.ne_one)

private lemma exists_prime_mod_four_eq_three :
    ∀ N : ℕ, N % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro hN
      have hN1 : N ≠ 1 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpN : p ∣ N := Nat.minFac_dvd N
      have hodd : p ≠ 2 := by
        intro h2
        rw [h2] at hpN
        omega
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have := hp.eq_two_or_odd
        omega
      rcases hp_mod with hp1 | hp3
      · let M := N / p
        have hM_mul : p * M = N := Nat.mul_div_cancel' hpN
        have hM_lt : M < N := Nat.div_lt_self (by omega) hp.one_lt
        have hM_mod : M % 4 = 3 := by
          have h1 : (p * M) % 4 = 3 := by rw [hM_mul, hN]
          rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at h1
          exact h1
        rcases ih M hM_lt hM_mod with ⟨q, hq, hqM, hq3⟩
        exact ⟨q, hq, hqM.trans ⟨p, by rw [mul_comm, hM_mul]⟩, hq3⟩
      · exact ⟨p, hp, hpN, hp3⟩

private lemma exists_prime_mod_eight_five_or_seven :
    ∀ N : ℕ, N % 8 = 5 ∨ N % 8 = 7 →
      ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro hN
      have hN1 : N ≠ 1 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpN : p ∣ N := Nat.minFac_dvd N
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpN
        omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | h
        · exact absurd h2 hp2
        · exact h
      have hp_mod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hp_mod with hp1 | hp3 | hp5 | hp7
      · let M := N / p
        have hM_mul : p * M = N := Nat.mul_div_cancel' hpN
        have hM_lt : M < N := Nat.div_lt_self (by omega) hp.one_lt
        have hM_mod : M % 8 = 5 ∨ M % 8 = 7 := by
          have h1 : (p * M) % 8 = N % 8 := by rw [hM_mul]
          rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at h1
          omega
        rcases ih M hM_lt hM_mod with ⟨q, hq, hqM, hq57⟩
        exact ⟨q, hq, hqM.trans ⟨p, by rw [mul_comm, hM_mul]⟩, hq57⟩
      · let M := N / p
        have hM_mul : p * M = N := Nat.mul_div_cancel' hpN
        have hM_lt : M < N := Nat.div_lt_self (by omega) hp.one_lt
        have hM_mod : M % 8 = 5 ∨ M % 8 = 7 := by
          have h1 : (p * M) % 8 = N % 8 := by rw [hM_mul]
          rw [Nat.mul_mod, hp3] at h1
          have : M % 8 < 8 := Nat.mod_lt M (by decide)
          omega
        rcases ih M hM_lt hM_mod with ⟨q, hq, hqM, hq57⟩
        exact ⟨q, hq, hqM.trans ⟨p, by rw [mul_comm, hM_mul]⟩, hq57⟩
      · exact ⟨p, hp, hpN, Or.inl hp5⟩
      · exact ⟨p, hp, hpN, Or.inr hp7⟩

private lemma not_sq_neg_one_mod_of_mod_four_eq_three {N : ℕ} (hN : N % 4 = 3)
    {a b : ℕ} (hcop : a.Coprime N) (hcong : (b : ZMod N) ^ 2 = -((a : ZMod N) ^ 2)) :
    False := by
  obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_mod_four_eq_three N hN
  have : Fact p.Prime := ⟨hp⟩
  have hcast := congrArg (ZMod.castHom hpN (ZMod p)) hcong
  simp only [map_pow, map_neg, map_natCast] at hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hd : p ∣ a.gcd N := Nat.dvd_gcd h0 hpN
    rw [hcop.gcd_eq_one] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    calc
      (-1 : ZMod p) = -((a : ZMod p) ^ 2) * ((a : ZMod p) ^ 2)⁻¹ := by
            rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
      _ = (b : ZMod p) ^ 2 * ((a : ZMod p) ^ 2)⁻¹ := by rw [hcast]
      _ = ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) := by ring
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3

private lemma not_two_mul_sq_neg_one_mod_of_mod_eight_eq_seven {N : ℕ} (hN : N % 8 = 7)
    {a b : ℕ} (hcop : a.Coprime N) (hcong : 2 * (b : ZMod N) ^ 2 = -((a : ZMod N) ^ 2)) :
    False := by
  obtain ⟨p, hp, hpN, hp57⟩ := exists_prime_mod_eight_five_or_seven N (Or.inr hN)
  have : Fact p.Prime := ⟨hp⟩
  have hcast := congrArg (ZMod.castHom hpN (ZMod p)) hcong
  simp only [map_mul, map_ofNat, map_pow, map_neg, map_natCast] at hcast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hd : p ∣ a.gcd N := Nat.dvd_gcd h0 hpN
    rw [hcop.gcd_eq_one] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 * (b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    calc
      (-2 : ZMod p) = 2 * -((a : ZMod p) ^ 2) * ((a : ZMod p) ^ 2)⁻¹ := by
            rw [mul_neg, neg_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha0), mul_one]
      _ = 2 * (2 * (b : ZMod p) ^ 2) * ((a : ZMod p) ^ 2)⁻¹ := by rw [hcast]
      _ = (2 * (b : ZMod p) * (a : ZMod p)⁻¹) * (2 * (b : ZMod p) * (a : ZMod p)⁻¹) := by ring
  have hp2 : p ≠ 2 := by omega
  have h13 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
  omega

end CoprimeAndPrimes

section LucasSquares

private lemma luc_gt_one_of_gt_one {m : ℕ} (hm : 1 < m) : 1 < luc m := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ m =>
          rw [luc]
          have h1 := luc_pos (m + 1)
          have h2 := luc_pos m
          omega

private lemma luc_sq_eq {M u : ℕ} (hM : 0 < M) (h : luc M = u ^ 2) : M = 1 ∨ M = 3 := by
  by_contra hnot
  have hne1 : M ≠ 1 := fun h1 => hnot (Or.inl h1)
  have hne3 : M ≠ 3 := fun h3 => hnot (Or.inr h3)
  have h24 : M = 2 → False := by
    rintro rfl
    have h2 : luc 2 = 3 := by decide
    rw [h2] at h
    have hu : u ≤ 2 := by nlinarith
    interval_cases u <;> omega
  have h4f : M = 4 → False := by
    rintro rfl
    have h4 : luc 4 = 7 := by decide
    rw [h4] at h
    have hu : u ≤ 3 := by nlinarith
    interval_cases u <;> omega
  by_cases hM2 : M = 2
  · exact h24 hM2
  by_cases hM4 : M = 4
  · exact h4f hM4
  have hM5 : 5 ≤ M := by omega
  rcases Nat.even_or_odd M with hMeven | hModd
  · obtain ⟨j, hj⟩ := hMeven
    have hMj : M = 2 * j := by omega
    have hj2 : 2 ≤ j := by omega
    have hL2 := luc_two_mul j
    rw [← hMj, h] at hL2
    have hj1 : 1 < luc j := luc_gt_one_of_gt_one (by omega)
    rcases Nat.even_or_odd j with hje | hjo
    · rw [hje.neg_one_pow, mul_one] at hL2
      push_cast at hL2
      have hsqdiff : (luc j : ℤ) ^ 2 - (u : ℤ) ^ 2 = 2 := by linarith
      have hdiff : ((luc j : ℤ) - (u : ℤ)) * ((luc j : ℤ) + (u : ℤ)) = 2 := by
        linarith [hsqdiff, show ((luc j : ℤ) - (u : ℤ)) * ((luc j : ℤ) + (u : ℤ)) =
          (luc j : ℤ) ^ 2 - (u : ℤ) ^ 2 by ring]
      have hnonneg : 0 ≤ (luc j : ℤ) + (u : ℤ) := by omega
      have hpos1 : 0 < (luc j : ℤ) - (u : ℤ) := by
        by_contra hle
        have hnp := mul_nonpos_of_nonpos_of_nonneg (by omega : (luc j : ℤ) - (u : ℤ) ≤ 0) hnonneg
        omega
      have hle2 : (luc j : ℤ) + (u : ℤ) ≤ 2 := by nlinarith
      have hlj2 : luc j = 2 := by omega
      have hu0 : u = 0 := by omega
      rw [hlj2, hu0] at hdiff
      norm_num at hdiff
    · rw [hjo.neg_one_pow] at hL2
      push_cast at hL2
      have hsqdiff : (u : ℤ) ^ 2 - (luc j : ℤ) ^ 2 = 2 := by linarith
      have hdiff : ((u : ℤ) - (luc j : ℤ)) * ((u : ℤ) + (luc j : ℤ)) = 2 := by
        linarith [hsqdiff, show ((u : ℤ) - (luc j : ℤ)) * ((u : ℤ) + (luc j : ℤ)) =
          (u : ℤ) ^ 2 - (luc j : ℤ) ^ 2 by ring]
      have hnonneg : 0 ≤ (u : ℤ) + (luc j : ℤ) := by omega
      have hpos1 : 0 < (u : ℤ) - (luc j : ℤ) := by
        by_contra hle
        have hnp := mul_nonpos_of_nonpos_of_nonneg (by omega : (u : ℤ) - (luc j : ℤ) ≤ 0) hnonneg
        omega
      have hle2 : (u : ℤ) + (luc j : ℤ) ≤ 2 := by nlinarith
      omega
  · -- Odd M >= 5: either M % 4 = 1 or M % 4 = 3
    by_cases hM4_1 : M % 4 = 1
    · have hm1 : M - 1 ≠ 0 := by omega
      obtain ⟨r', s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hm1
      have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
      have hr2 : 2 ≤ r' := by
        rcases r' with _ | _ | r'
        · simp at hrs; omega
        · simp at hrs; omega
        · omega
      let r := r' - 1
      have hr1 : 1 ≤ r := by omega
      let k := 2 ^ r
      have hk_even : Even k := even_two.pow_of_ne_zero (by omega)
      have hk3 : ¬ 3 ∣ k := by
        intro hd
        have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
        omega
      have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
      have hMeq : (M : ℤ) = 1 + 2 * (k : ℤ) * (s : ℤ) := by
        have hpow : 2 ^ r' = 2 * 2 ^ r := by
          rw [← pow_succ', show r + 1 = r' by omega]
        have hM1 : M - 1 = 2 * k * s := by
          rw [hrs, hpow]
        have hM' : M = 1 + 2 * k * s := by omega
        exact_mod_cast hM'
      have hcong := lucZ_add_two_mul_odd_mod_luc k s hk_even hs_odd 1
      have hl1 : lucZ (1 : ℤ) = (luc 1 : ℤ) := lucZ_nat 1
      rw [← hMeq, lucZ_nat, hl1, show luc 1 = 1 by decide, h] at hcong
      have hcong' : (u : ZMod (luc k)) ^ 2 = -(((1 : ℕ) : ZMod (luc k)) ^ 2) := by
        simpa using hcong
      exact not_sq_neg_one_mod_of_mod_four_eq_three hk_mod4 (Nat.coprime_one_left _) hcong'
    · have hM4_3 : M % 4 = 3 := by
        have := Nat.odd_iff.mp hModd
        omega
      have hm3 : M - 3 ≠ 0 := by omega
      obtain ⟨r', s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hm3
      have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
      have hr2 : 2 ≤ r' := by
        rcases r' with _ | _ | r'
        · simp at hrs; omega
        · simp at hrs; omega
        · omega
      let r := r' - 1
      have hr1 : 1 ≤ r := by omega
      let k := 2 ^ r
      have hk_even : Even k := even_two.pow_of_ne_zero (by omega)
      have hk3 : ¬ 3 ∣ k := by
        intro hd
        have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
        omega
      have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
      have hMeq : (M : ℤ) = 3 + 2 * (k : ℤ) * (s : ℤ) := by
        have hpow : 2 ^ r' = 2 * 2 ^ r := by
          rw [← pow_succ', show r + 1 = r' by omega]
        have hM3 : M - 3 = 2 * k * s := by
          rw [hrs, hpow]
        have hM' : M = 3 + 2 * k * s := by omega
        exact_mod_cast hM'
      have hcong := lucZ_add_two_mul_odd_mod_luc k s hk_even hs_odd 3
      have hl3 : lucZ (3 : ℤ) = (luc 3 : ℤ) := lucZ_nat 3
      rw [← hMeq, lucZ_nat, hl3, show luc 3 = 4 by decide, h] at hcong
      have hcong' : (u : ZMod (luc k)) ^ 2 = -((2 : ZMod (luc k)) ^ 2) := by
        simpa [show (4 : ZMod (luc k)) = (2 : ZMod (luc k)) ^ 2 by norm_num] using hcong
      have hcop2 : Nat.Coprime 2 (luc k) := by
        rw [Nat.prime_two.coprime_iff_not_dvd]
        intro h2
        omega
      exact not_sq_neg_one_mod_of_mod_four_eq_three hk_mod4 hcop2 hcong'

private lemma luc_gt_two_of_ge_four {m : ℕ} (hm : 4 ≤ m) : 2 < luc m := by
  have h4 : luc 4 = 7 := by decide
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rcases le_or_gt m 4 with hle | hgt
      · have : m = 4 := by omega
        subst this; omega
      · rcases eq_or_lt_of_le (by omega : 5 ≤ m) with rfl | hgt5
        · have h5 : luc 5 = 11 := by decide
          omega
        · rw [show m = (m - 2) + 2 by omega, luc]
          have h1 := luc_pos (m - 1)
          have h2 := ih (m - 2) (by omega) (by omega)
          omega

private lemma coprime_sq_three_sub_one {A : ℕ} (hA : 0 < A) : A.Coprime (3 * A ^ 2 - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := A.gcd (3 * A ^ 2 - 1)
  have hg1 : g ∣ A := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 3 * A ^ 2 - 1 := Nat.gcd_dvd_right _ _
  have hgA2 : g ∣ 3 * A ^ 2 := hg1.trans ⟨3 * A, by ring⟩
  have h1le : 1 ≤ 3 * A ^ 2 := by nlinarith only [hA]
  have hg_one : g ∣ 1 := by
    have : (g : ℤ) ∣ (3 * (A : ℤ) ^ 2 - ((3 * A ^ 2 - 1 : ℕ) : ℤ)) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr hgA2) (Int.natCast_dvd_natCast.mpr hg2)
    have hsub : 3 * (A : ℤ) ^ 2 - ((3 * A ^ 2 - 1 : ℕ) : ℤ) = 1 := by
      have hcast : ((3 * A ^ 2 - 1 : ℕ) : ℤ) = 3 * (A : ℤ) ^ 2 - 1 := by
        rw [Nat.cast_sub h1le]
        push_cast
        ring
      linarith
    rw [hsub] at this
    exact Int.natCast_dvd.mp this
  exact hne (Nat.dvd_one.mp hg_one)

private lemma mul_eq_two_mul_sq_of_coprime {a b u : ℕ} (hcop : a.Coprime b)
    (h : a * b = 2 * u ^ 2) :
    (∃ x, a = x ^ 2) ∨ (∃ x, a = 2 * x ^ 2) := by
  by_cases ha : Even a
  · obtain ⟨a', ha'⟩ := ha
    have ha_eq : a = 2 * a' := by omega
    have hb_odd : ¬ 2 ∣ b := by
      intro hb2
      have hd : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a', ha_eq⟩ hb2
      rw [hcop.gcd_eq_one] at hd
      omega
    have h2u : 2 * (a' * b) = 2 * u ^ 2 := by rw [← mul_assoc, ← ha_eq, h]
    have hau : a' * b = u ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) h2u
    have hcop' : a'.Coprime b := hcop.coprime_dvd_left ⟨2, by rw [ha_eq, mul_comm]⟩
    obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop') hau
    exact Or.inr ⟨x, by rw [ha_eq, hx]⟩
  · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha
    have h2b : 2 ∣ 2 * u ^ 2 := dvd_mul_right _ _
    rw [← h] at h2b
    have hb2 : 2 ∣ b := ha_odd.coprime_two_left.dvd_of_dvd_mul_left h2b
    obtain ⟨b', hb'⟩ := hb2
    have hb_eq : b = 2 * b' := by omega
    have h2u : 2 * (a * b') = 2 * u ^ 2 := by
      calc
        2 * (a * b') = a * (2 * b') := by ring
        _ = a * b := by rw [hb_eq]
        _ = 2 * u ^ 2 := h
    have hab : a * b' = u ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) h2u
    have hcop' : a.Coprime b' := hcop.coprime_dvd_right ⟨2, by rw [hb_eq, mul_comm]⟩
    obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop') hab
    exact Or.inl ⟨x, hx⟩

private lemma luc_eq_two_mul_sq {M u : ℕ} (hM : 0 < M) (h : luc M = 2 * u ^ 2) : M = 6 := by
  by_contra hne6
  have hsmall : ∀ m : Fin 6, 0 < m.val → luc m.val = 2 * u ^ 2 → False := by
    intro m hm hlm
    have hu : u ≤ 3 := by
      have : luc m.val ≤ 11 := by
        fin_cases m <;> decide
      nlinarith
    have hm6 : m.val < 6 := m.isLt
    interval_cases hmv : m.val <;> interval_cases u <;> simp_all [luc]
  by_cases hlt6 : M < 6
  · exact hsmall ⟨M, hlt6⟩ hM h
  have hM6 : 6 < M := by omega
  have hmod8 : luc M % 8 = 0 ∨ luc M % 8 = 2 := by
    rw [h, Nat.mul_mod]
    have : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := by simp [pow_two, Nat.mul_mod]
    rw [this]
    have h8 : ∀ r : Fin 8, (2 * (r.val ^ 2 % 8)) % 8 = 0 ∨ (2 * (r.val ^ 2 % 8)) % 8 = 2 := by
      decide
    exact h8 ⟨u % 8, Nat.mod_lt u (by decide)⟩
  have h6dvd : 6 ∣ M := by
    have hper := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) M
    rw [hper] at hmod8
    have h12 : ∀ r : Fin 12, luc r.val % 8 = 0 ∨ luc r.val % 8 = 2 → 6 ∣ r.val := by decide
    have hdvd12 := h12 ⟨M % 12, Nat.mod_lt M (by decide)⟩ hmod8
    exact (Nat.dvd_mod_iff (by decide : 6 ∣ 12)).mp hdvd12
  obtain ⟨j, rfl⟩ := h6dvd
  have hj2 : 2 ≤ j := by omega
  rcases Nat.even_or_odd j with hje | hjo
  · obtain ⟨j', hj'⟩ := hje
    have hMj : 6 * j = 3 * (4 * j') := by omega
    have hj'1 : 1 ≤ j' := by omega
    let m := 4 * j'
    have hm4 : 4 ≤ m := by omega
    have hL3 := luc_three_mul m
    rw [← hMj, h] at hL3
    have hm3 : ¬ 3 ∣ luc m := by
      rw [three_dvd_luc_iff]
      omega
    have hcop : (luc m).Coprime (luc m ^ 2 - 3) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let g := (luc m).gcd (luc m ^ 2 - 3)
      have hg1 : g ∣ luc m := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ luc m ^ 2 - 3 := Nat.gcd_dvd_right _ _
      have hmgt : 2 < luc m := luc_gt_two_of_ge_four hm4
      have h3le : 3 ≤ luc m ^ 2 := by nlinarith
      have hg3 : g ∣ 3 := by
        have : (g : ℤ) ∣ ((luc m : ℤ) ^ 2 - ((luc m ^ 2 - 3 : ℕ) : ℤ)) :=
          dvd_sub (Int.natCast_dvd_natCast.mpr (hg1.trans ⟨luc m, by ring⟩))
            (Int.natCast_dvd_natCast.mpr hg2)
        have hsub : (luc m : ℤ) ^ 2 - ((luc m ^ 2 - 3 : ℕ) : ℤ) = 3 := by
          have hcast : ((luc m ^ 2 - 3 : ℕ) : ℤ) = (luc m : ℤ) ^ 2 - 3 := by
            rw [Nat.cast_sub h3le]
            push_cast
            ring
          linarith
        rw [hsub] at this
        exact Int.natCast_dvd.mp this
      have := (Nat.dvd_prime Nat.prime_three).mp hg3
      rcases this with h1 | h3
      · exact hne (by simpa [g] using h1)
      · exact hm3 (h3 ▸ hg1)
    have hmulN : luc m * (luc m ^ 2 - 3) = 2 * u ^ 2 := by
      have h3le : 3 ≤ luc m ^ 2 := by
        have := luc_gt_two_of_ge_four hm4
        nlinarith
      have hcast : ((luc m ^ 2 - 3 : ℕ) : ℤ) = (luc m : ℤ) ^ 2 - 3 := by
        rw [Nat.cast_sub h3le]
        push_cast
        ring
      have hevenm : (-1 : ℤ) ^ m = 1 :=
        (even_iff_two_dvd.mpr ⟨2 * j', by omega⟩).neg_one_pow
      rw [hevenm, mul_one, ← hcast] at hL3
      exact_mod_cast hL3.symm
    rcases mul_eq_two_mul_sq_of_coprime hcop hmulN with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hm_eq := luc_sq_eq (by omega) hx
      omega
    · have h2m : Even (luc m) := by rw [hx]; exact even_two.mul_right _
      have hodd_rhs : Odd (luc m ^ 2 - 3) := by
        obtain ⟨k, hk⟩ := h2m
        have hk1 : 1 ≤ k := by
          have := luc_gt_two_of_ge_four hm4
          omega
        have h4k : 4 ≤ 4 * k ^ 2 := by nlinarith only [hk1]
        have hsub : luc m ^ 2 - 3 = 4 * k ^ 2 - 3 := by
          rw [show luc m = 2 * k by omega]
          ring
        rw [Nat.odd_iff, hsub]
        omega
      have hcop' : (luc m ^ 2 - 3).Coprime (luc m) := hcop.symm
      have hx2 : 2 * ((x ^ 2) * (luc m ^ 2 - 3)) = 2 * u ^ 2 := by
        rw [← hmulN, hx]; ring
      have hxb : x ^ 2 * (luc m ^ 2 - 3) = u ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) hx2
      have hcop'' : (luc m ^ 2 - 3).Coprime (x ^ 2) :=
        hcop'.coprime_dvd_right ⟨2, by rw [hx, mul_comm]⟩
      obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop'') (by rw [mul_comm]; exact hxb)
      have hdiff : ((luc m : ℤ) - (b : ℤ)) * ((luc m : ℤ) + (b : ℤ)) = 3 := by
        have h3le : 3 ≤ luc m ^ 2 := by
          have := luc_gt_two_of_ge_four hm4
          nlinarith
        have hb' : (luc m : ℤ) ^ 2 - 3 = (b : ℤ) ^ 2 := by
          have := congrArg (Nat.cast : ℕ → ℤ) hb
          rw [Nat.cast_sub h3le] at this
          push_cast at this
          exact this
        linarith
      have hgt2 := luc_gt_two_of_ge_four hm4
      have hnonneg : 0 ≤ (luc m : ℤ) + (b : ℤ) := by omega
      have hpos : 0 < (luc m : ℤ) - (b : ℤ) := by
        by_contra hle
        have hnp := mul_nonpos_of_nonpos_of_nonneg (by omega : (luc m : ℤ) - (b : ℤ) ≤ 0) hnonneg
        omega
      have hle3 : (luc m : ℤ) + (b : ℤ) ≤ 3 := by nlinarith only [hdiff, hpos, hnonneg]
      have hb0 : 0 ≤ (b : ℤ) := Int.natCast_nonneg b
      have hgt2Z : (2 : ℤ) < (luc m : ℤ) := by exact_mod_cast hgt2
      have hlm3 : luc m = 3 := by omega
      have hb0' : b = 0 := by omega
      rw [hlm3, hb0'] at hdiff
      norm_num at hdiff
  · have hj3 : 3 ≤ j := by
      have := Nat.odd_iff.mp hjo
      omega
    let m := 2 * j
    have hm_even : Even m := even_two.mul_right j
    have hL3 := luc_three_mul m
    rw [show 3 * m = 6 * j by omega, h, hm_even.neg_one_pow, mul_one] at hL3
    have hm3 : 3 ∣ luc m := by
      rw [three_dvd_luc_iff]
      obtain ⟨t, ht⟩ := hjo
      omega
    obtain ⟨A, hA⟩ := hm3
    have hApos : 0 < A := by
      have := luc_pos m
      omega
    have hA_eq : 9 * A * (3 * A ^ 2 - 1) = 2 * u ^ 2 := by
      have h1le : 1 ≤ 3 * A ^ 2 := by nlinarith only [hApos]
      have hcast : ((3 * A ^ 2 - 1 : ℕ) : ℤ) = 3 * (A : ℤ) ^ 2 - 1 := by
        rw [Nat.cast_sub h1le]
        push_cast
        ring
      have hZ : (9 * A * (3 * A ^ 2 - 1) : ℤ) = (2 * u ^ 2 : ℤ) := by
        push_cast [hcast]
        rw [hA] at hL3
        push_cast at hL3
        linarith
      exact_mod_cast hZ
    have h3u : 3 ∣ u := by
      have : 3 ∣ u ^ 2 := by
        have h3dvd : 9 ∣ 2 * u ^ 2 := ⟨A * (3 * A ^ 2 - 1), by rw [← hA_eq]; ring⟩
        have h3 : 3 ∣ 2 * u ^ 2 := (by decide : 3 ∣ 9).trans h3dvd
        exact (Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide)
      exact Nat.prime_three.dvd_of_dvd_pow this
    obtain ⟨u₁, rfl⟩ := h3u
    have hA_eq' : A * (3 * A ^ 2 - 1) = 2 * u₁ ^ 2 := by
      have : 9 * (A * (3 * A ^ 2 - 1)) = 9 * (2 * u₁ ^ 2) := by
        calc
          9 * (A * (3 * A ^ 2 - 1)) = 9 * A * (3 * A ^ 2 - 1) := by ring
          _ = 2 * (3 * u₁) ^ 2 := hA_eq
          _ = 9 * (2 * u₁ ^ 2) := by ring
      exact Nat.mul_left_cancel (by decide : 0 < 9) this
    have hcopA := coprime_sq_three_sub_one hApos
    rcases mul_eq_two_mul_sq_of_coprime hcopA hA_eq' with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hA_odd : ¬ 2 ∣ A := by
        intro hA2
        have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (hb ▸ hA2)
        obtain ⟨b', hb'⟩ := h2b
        have h4A : 4 ∣ A := ⟨b' ^ 2, by rw [hb, hb']; ring⟩
        have h4L : 4 ∣ luc m := hA ▸ dvd_mul_of_dvd_right h4A 3
        have hper := luc_mod_periodic 4 6 (by decide) (by decide) (by decide) (by decide) m
        have h6 : ∀ r : Fin 6, r.val % 2 = 0 → luc r.val % 4 ≠ 0 := by decide
        have hm2 : m % 2 = 0 := Nat.even_iff.mp hm_even
        have hneq := h6 ⟨m % 6, Nat.mod_lt m (by decide)⟩ (by
          simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] using hm2)
        rw [← hper] at hneq
        exact hneq (Nat.mod_eq_zero_of_dvd h4L)
      have hj_not_3 : ¬ 3 ∣ j := by
        intro hj3'
        have h3m : 3 ∣ m := hj3'.trans ⟨2, by omega⟩
        have h2m : 2 ∣ luc m := (two_dvd_luc_iff m).mpr h3m
        rw [hA] at h2m
        exact hA_odd ((Nat.prime_two.dvd_mul.mp h2m).resolve_left (by decide))
      have hLm : luc m = 3 * b ^ 2 := by rw [hA, hb]
      have hj_mod4 : j % 4 = 1 ∨ j % 4 = 3 := by
        have := Nat.odd_iff.mp hjo
        omega
      rcases hj_mod4 with hj1 | hj3_4
      · have hj1_ne : j - 1 ≠ 0 := by omega
        obtain ⟨r, s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hj1_ne
        have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
        have hr2 : 2 ≤ r := by
          rcases r with _ | _ | r
          · simp at hrs; omega
          · simp at hrs; omega
          · omega
        let k := 2 ^ r
        have hk_even : Even k := even_two.pow_of_ne_zero (by omega)
        have hk3 : ¬ 3 ∣ k := by
          intro hd
          have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
          omega
        have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
        have hmeq : (m : ℤ) = 2 + 2 * (k : ℤ) * (s : ℤ) := by
          have hm' : m = 2 + 2 * k * s := by
            dsimp [m, k]
            rw [mul_assoc, ← hrs]
            omega
          exact_mod_cast hm'
        have hcong := lucZ_add_two_mul_odd_mod_luc k s hk_even hs_odd 2
        have hl2 : lucZ (2 : ℤ) = (luc 2 : ℤ) := lucZ_nat 2
        rw [← hmeq, lucZ_nat, hl2, show luc 2 = 3 by decide, hLm] at hcong
        have h3b : (3 : ZMod (luc k)) * (b : ZMod (luc k)) ^ 2 = -(3 : ZMod (luc k)) := by
          simpa using hcong
        have hcop3 : Nat.Coprime 3 (luc k) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
          rw [three_dvd_luc_iff]
          have : 4 ∣ k := ⟨2 ^ (r - 2), by
            rw [show k = 2 ^ r by rfl, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add,
                show 2 + (r - 2) = r by omega]⟩
          omega)
        obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_mod_four_eq_three (luc k) hk_mod4
        have : Fact p.Prime := ⟨hp⟩
        have hcast := congrArg (ZMod.castHom hpN (ZMod p)) h3b
        simp only [map_mul, map_ofNat, map_pow, map_neg, map_natCast] at hcast
        have hp_ne3 : (3 : ZMod p) ≠ 0 := by
          intro h0
          rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff] at h0
          have h3p : p = 3 := (Nat.dvd_prime Nat.prime_three).mp h0 |>.resolve_left hp.ne_one
          have hd : 3 ∣ luc k := h3p ▸ hpN
          have : 3 ∣ (3 : ℕ).gcd (luc k) := Nat.dvd_gcd dvd_rfl hd
          rw [hcop3.gcd_eq_one] at this
          omega
        have hsq : IsSquare (-1 : ZMod p) := by
          refine ⟨(b : ZMod p), ?_⟩
          have hmul : (3 : ZMod p) * ((b : ZMod p) ^ 2 + 1) = 0 := by
            linear_combination hcast
          rcases mul_eq_zero.mp hmul with h30 | hb1
          · exact (hp_ne3 h30).elim
          · linear_combination -hb1
        exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3
      · have hj1_ne : j + 1 ≠ 0 := by omega
        obtain ⟨r, s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hj1_ne
        have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
        have hr2 : 2 ≤ r := by
          rcases r with _ | _ | r
          · simp at hrs; omega
          · simp at hrs; omega
          · omega
        let k := 2 ^ r
        have hk_even : Even k := even_two.pow_of_ne_zero (by omega)
        have hk3 : ¬ 3 ∣ k := by
          intro hd
          have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
          omega
        have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
        have hmeq : (m : ℤ) = (-2 : ℤ) + 2 * (k : ℤ) * (s : ℤ) := by
          have hm2 : m + 2 = 2 * k * s := by
            dsimp [m, k]
            rw [mul_assoc, ← hrs]
            omega
          have hmZ : (m : ℤ) + 2 = 2 * (k : ℤ) * (s : ℤ) := by exact_mod_cast hm2
          linarith
        have hcong := lucZ_add_two_mul_odd_mod_luc k s hk_even hs_odd (-2)
        have hl2 : lucZ (-2 : ℤ) = lucZ (-(2 : ℕ) : ℤ) := rfl
        rw [← hmeq, lucZ_nat, hl2, lucZ_neg_nat 2, if_pos (by decide), show luc 2 = 3 by decide, hLm] at hcong
        have h3b : (3 : ZMod (luc k)) * (b : ZMod (luc k)) ^ 2 = -(3 : ZMod (luc k)) := by
          simpa using hcong
        have hcop3 : Nat.Coprime 3 (luc k) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
          rw [three_dvd_luc_iff]
          have : 4 ∣ k := ⟨2 ^ (r - 2), by
            rw [show k = 2 ^ r by rfl, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add,
                show 2 + (r - 2) = r by omega]⟩
          omega)
        obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_mod_four_eq_three (luc k) hk_mod4
        have : Fact p.Prime := ⟨hp⟩
        have hcast := congrArg (ZMod.castHom hpN (ZMod p)) h3b
        simp only [map_mul, map_ofNat, map_pow, map_neg, map_natCast] at hcast
        have hp_ne3 : (3 : ZMod p) ≠ 0 := by
          intro h0
          rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff] at h0
          have h3p : p = 3 := (Nat.dvd_prime Nat.prime_three).mp h0 |>.resolve_left hp.ne_one
          have hd : 3 ∣ luc k := h3p ▸ hpN
          have : 3 ∣ (3 : ℕ).gcd (luc k) := Nat.dvd_gcd dvd_rfl hd
          rw [hcop3.gcd_eq_one] at this
          omega
        have hsq : IsSquare (-1 : ZMod p) := by
          refine ⟨(b : ZMod p), ?_⟩
          have hmul : (3 : ZMod p) * ((b : ZMod p) ^ 2 + 1) = 0 := by
            linear_combination hcast
          rcases mul_eq_zero.mp hmul with h30 | hb1
          · exact (hp_ne3 h30).elim
          · linear_combination -hb1
        exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3
    · have h2A : 2 ∣ A := by rw [hb]; exact dvd_mul_right _ _
      have hodd3 : Odd (3 * A ^ 2 - 1) := by
        obtain ⟨a', ha'⟩ := h2A
        have ha'1 : 1 ≤ a' := by omega
        have h4a : 4 ≤ 4 * (3 * a' ^ 2) := by nlinarith only [ha'1]
        have hsub : 3 * A ^ 2 - 1 = 4 * (3 * a' ^ 2) - 1 := by
          rw [ha']
          ring
        rw [Nat.odd_iff, hsub]
        omega
      have hc2 : 2 * (b ^ 2 * (3 * A ^ 2 - 1)) = 2 * u₁ ^ 2 := by
        rw [← hA_eq', hb]; ring
      have hbu : b ^ 2 * (3 * A ^ 2 - 1) = u₁ ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) hc2
      have hcop' : (3 * A ^ 2 - 1).Coprime (b ^ 2) :=
        hcopA.symm.coprime_dvd_right ⟨2, by rw [hb, mul_comm]⟩
      obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop') (by rw [mul_comm]; exact hbu)
      obtain ⟨a', ha'⟩ := h2A
      have hmod4 : (3 * A ^ 2 - 1) % 4 = 3 := by
        have ha'1 : 1 ≤ a' := by omega
        have h4a : 4 ≤ 4 * (3 * a' ^ 2) := by nlinarith only [ha'1]
        have hsub : 3 * A ^ 2 - 1 = 4 * (3 * a' ^ 2) - 1 := by rw [ha']; ring
        rw [hsub]
        omega
      have hc4 : c ^ 2 % 4 = 3 := by rw [← hc, hmod4]
      have : (c % 4) ^ 2 % 4 = 3 := by simpa [pow_two, Nat.mul_mod] using hc4
      have h4 : ∀ r : Fin 4, r.val ^ 2 % 4 ≠ 3 := by decide
      exact h4 ⟨c % 4, Nat.mod_lt c (by decide)⟩ this

end LucasSquares

private lemma exists_three_pow_mul_not_three_dvd (n : ℕ) (hn : n ≠ 0) :
    ∃ a n' : ℕ, ¬ 3 ∣ n' ∧ n = 3 ^ a * n' := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h3 : 3 ∣ n
      · obtain ⟨m, hm⟩ := h3
        have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hn hm
        have hmlt : m < n := by
          have : 0 < m := Nat.pos_of_ne_zero hm0
          omega
        obtain ⟨a, n', hn'3, hmn'⟩ := ih m hmlt hm0
        exact ⟨a + 1, n', hn'3, by rw [hm, hmn', pow_succ']; ring⟩
      · exact ⟨0, n, h3, by simp⟩

private lemma fib_quot_odd_eq_false_of_three_eq (d y : ℕ) (hd : 0 < d)
    (hy : fib (3 * d) / fib d = y ^ 2) : False := by
  have hmul : fib d * (fib (3 * d) / fib d) = fib (3 * d) :=
    Nat.mul_div_cancel' (Nat.fib_dvd _ _ (dvd_mul_left d 3))
  have hfd_pos : 0 < fib d := Nat.fib_pos.mpr hd
  have h3 := fib_three_mul d
  have hZ : (fib d : ℤ) * (y : ℤ) ^ 2 =
      (fib d : ℤ) * (5 * (fib d : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ d) := by
    rw [← Nat.cast_pow, ← hy, ← Nat.cast_mul, hmul]
    exact h3
  have hq : (y : ℤ) ^ 2 = 5 * (fib d : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ d :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hfd_pos.ne') hZ
  by_cases h3fd : 3 ∣ fib d
  · have h4d : 4 ∣ d := (three_dvd_fib_iff d).mp h3fd
    have hdeven : Even d := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4d)
    rw [hdeven.neg_one_pow, mul_one] at hq
    obtain ⟨m, hm⟩ := h3fd
    have h9 : 9 ∣ 5 * (fib d) ^ 2 := ⟨5 * m ^ 2, by rw [hm]; ring⟩
    have hZ9 : (9 : ℤ) ∣ 5 * (fib d : ℤ) ^ 2 := by exact_mod_cast h9
    have h3y2 : 3 ∣ y ^ 2 := by
      have hZ3 : (3 : ℤ) ∣ (y : ℤ) ^ 2 := by
        rw [hq]
        exact dvd_add ((by decide : (3 : ℤ) ∣ 9).trans hZ9) dvd_rfl
      exact Int.natCast_dvd.mp hZ3
    have h3y : 3 ∣ y := Nat.prime_three.dvd_of_dvd_pow h3y2
    obtain ⟨u, rfl⟩ := h3y
    push_cast at hq
    have hZ9' : (9 : ℤ) ∣ 3 := by
      have : (3 : ℤ) = (3 * (u : ℤ)) ^ 2 - 5 * (fib d : ℤ) ^ 2 := by linarith
      rw [this]
      exact dvd_sub ⟨(u : ℤ) ^ 2, by ring⟩ hZ9
    have hN9 : 9 ∣ 3 := Int.natCast_dvd.mp hZ9'
    omega
  · have hZ3 : ((y : ZMod 3)) ^ 2 = 2 * ((fib d : ZMod 3)) ^ 2 := by
      have hc := congrArg (Int.cast : ℤ → ZMod 3) hq
      push_cast at hc
      have h30 : (3 : ZMod 3) = 0 := by decide
      have h52 : (5 : ZMod 3) = 2 := by decide
      rw [h30, zero_mul, add_zero, h52] at hc
      exact hc
    have hfd0 : (fib d : ZMod 3) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact h3fd h0
    have hy_mod : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have hfd_mod : fib d % 3 = 0 ∨ fib d % 3 = 1 ∨ fib d % 3 = 2 := by omega
    have hmod_y : (y : ZMod 3) = ((y % 3 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_mod]
    have hmod_fd : (fib d : ZMod 3) = ((fib d % 3 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_mod]
    rw [hmod_y, hmod_fd] at hZ3
    rcases hy_mod with hy0 | hy1 | hy2 <;> rcases hfd_mod with h0 | h1 | h2
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) h3fd
    · rw [hy0, h1] at hZ3; revert hZ3; decide
    · rw [hy0, h2] at hZ3; revert hZ3; decide
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) h3fd
    · rw [hy1, h1] at hZ3; revert hZ3; decide
    · rw [hy1, h2] at hZ3; revert hZ3; decide
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) h3fd
    · rw [hy2, h1] at hZ3; revert hZ3; decide
    · rw [hy2, h2] at hZ3; revert hZ3; decide

private lemma fib_quot_odd_mod_four_eq_one_false {d t y : ℕ} (hd : 0 < d) (ht5 : 5 ≤ t)
    (ht1 : t % 4 = 1) (hy : fib (t * d) / fib d = y ^ 2) : False := by
  have hm1 : t - 1 ≠ 0 := by omega
  obtain ⟨r, s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hm1
  have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
  have hr2 : 2 ≤ r := by
    rcases r with _ | _ | r
    · simp at hrs; omega
    · simp at hrs; omega
    · omega
  obtain ⟨a, d', hd'3, hdd'⟩ := exists_three_pow_mul_not_three_dvd d hd.ne'
  have hd'_pos : 0 < d' := by
    by_contra h0
    have : d' = 0 := by omega
    rw [this, mul_zero] at hdd'
    omega
  let r' := r - 1
  have hr'1 : 1 ≤ r' := by omega
  let k := 2 ^ r' * d'
  have hk_pos : 0 < k := Nat.mul_pos (pow_pos (by decide) _) hd'_pos
  have hk_even : Even k := (even_two.pow_of_ne_zero (by omega)).mul_right d'
  have hk3 : ¬ 3 ∣ k := by
    intro hd3
    rcases Nat.prime_three.dvd_mul.mp hd3 with hpow | hd'
    · have := Nat.prime_three.dvd_of_dvd_pow hpow
      omega
    · exact hd'3 hd'
  have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
  obtain ⟨b, d_odd, hd_odd, hbd⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hb_d' : 2 ^ b ∣ d' := by
    have h2b : 2 ^ b ∣ 3 ^ a * d' := hdd' ▸ ⟨d_odd, hbd⟩
    have hcop : (2 ^ b).Coprime (3 ^ a) := (by decide : Nat.Coprime 2 3).pow b a
    exact hcop.dvd_of_dvd_mul_left h2b
  have h2_k : 2 ^ (b + 1) ∣ k := by
    have hr'_eq : 2 ^ r' = 2 ^ 1 * 2 ^ (r' - 1) := by
      rw [← pow_add, show 1 + (r' - 1) = r' by omega]
    calc
      2 ^ (b + 1) = 2 ^ 1 * 2 ^ b := by rw [pow_add, mul_comm]
      _ ∣ 2 ^ r' * d' := mul_dvd_mul ⟨2 ^ (r' - 1), hr'_eq⟩ hb_d'
  have hnot_d : ¬ 2 ^ (b + 1) ∣ d := by
    intro h2d
    rw [hbd] at h2d
    have hcop : (2 ^ (b + 1)).Coprime d_odd := hd_odd.coprime_two_left.pow_left _
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hcop.dvd_of_dvd_mul_right h2d)
    omega
  have hcop_fk : (fib d).Coprime (luc k) :=
    coprime_fib_luc_of_two_pow hd hk_pos (by omega) hnot_d h2_k hk3
  let s' := 3 ^ a * s
  have hs'_odd : Odd s' := (Odd.pow (by decide : Odd 3)).mul hs_odd
  have htd_eq : (t * d : ℤ) = (d : ℤ) + 2 * (k : ℤ) * (s' : ℤ) := by
    have ht_eq : t = 1 + 2 * 2 ^ r' * s := by
      have hpow : 2 ^ r = 2 * 2 ^ r' := by rw [← pow_succ', show r' + 1 = r by omega]
      rw [hpow] at hrs
      omega
    have hN : t * d = d + 2 * k * s' := by
      calc
        t * d = (1 + 2 * 2 ^ r' * s) * d := by rw [ht_eq]
        _ = d + 2 * (2 ^ r' * s) * d := by ring
        _ = d + 2 * (2 ^ r' * s) * (3 ^ a * d') := by nth_rw 2 [hdd']
        _ = d + 2 * k * s' := by simp only [k, s']; ring
    exact_mod_cast hN
  have hcong := fibZ_add_two_mul_odd_mod_luc k s' hk_even hs'_odd (d : ℤ)
  rw [← htd_eq, ← Nat.cast_mul t d, fibZ_nat, fibZ_nat] at hcong
  push_cast at hcong
  have hmul : fib d * (fib (t * d) / fib d) = fib (t * d) :=
    Nat.mul_div_cancel' (Nat.fib_dvd _ _ (dvd_mul_left d t))
  have hsq : (fib d * y) ^ 2 = fib (t * d) * fib d := by
    calc
      (fib d * y) ^ 2 = fib d * (fib d * y ^ 2) := by ring
      _ = fib d * (fib d * (fib (t * d) / fib d)) := by rw [hy]
      _ = fib (t * d) * fib d := by rw [hmul, mul_comm]
  have hcong2 : ((fib d * y : ℕ) : ZMod (luc k)) ^ 2 = -((fib d : ZMod (luc k)) ^ 2) := by
    have hcast := congrArg (fun z : ℕ => (z : ZMod (luc k))) hsq
    push_cast at hcast ⊢
    rw [hcast, hcong]
    ring
  exact not_sq_neg_one_mod_of_mod_four_eq_three hk_mod4 hcop_fk hcong2

private lemma fib_quot_odd_mod_four_eq_three_odd_d_false {d t y : ℕ} (hd : 0 < d) (ht7 : 7 ≤ t)
    (ht3 : t % 4 = 3) (hd_odd : Odd d) (hy : fib (t * d) / fib d = y ^ 2) : False := by
  have hp1 : t + 1 ≠ 0 := by omega
  obtain ⟨r, s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hp1
  have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
  have hr2 : 2 ≤ r := by
    rcases r with _ | _ | r
    · simp at hrs; omega
    · simp at hrs; omega
    · omega
  obtain ⟨a, d', hd'3, hdd'⟩ := exists_three_pow_mul_not_three_dvd d hd.ne'
  have hd'_pos : 0 < d' := by
    by_contra h0
    have : d' = 0 := by omega
    rw [this, mul_zero] at hdd'
    omega
  let r' := r - 1
  have hr'1 : 1 ≤ r' := by omega
  let k := 2 ^ r' * d'
  have hk_pos : 0 < k := Nat.mul_pos (pow_pos (by decide) _) hd'_pos
  have hk_even : Even k := (even_two.pow_of_ne_zero (by omega)).mul_right d'
  have hk3 : ¬ 3 ∣ k := by
    intro hd3
    rcases Nat.prime_three.dvd_mul.mp hd3 with hpow | hd'
    · have := Nat.prime_three.dvd_of_dvd_pow hpow
      omega
    · exact hd'3 hd'
  have hk_mod4 : luc k % 4 = 3 := luc_mod_four_of_even_not_three_dvd hk_even hk3
  have h2_k : 2 ^ 1 ∣ k := ⟨2 ^ (r' - 1) * d', by
    rw [show k = 2 ^ r' * d' by rfl, ← mul_assoc, ← pow_add, show 1 + (r' - 1) = r' by omega]⟩
  have hnot_d : ¬ 2 ^ 1 ∣ d := by
    simpa [pow_one] using Nat.not_even_iff_odd.mpr hd_odd |> mt even_iff_two_dvd.mpr
  have hcop_fk : (fib d).Coprime (luc k) :=
    coprime_fib_luc_of_two_pow hd hk_pos (by omega) hnot_d h2_k hk3
  let s' := 3 ^ a * s
  have hs'_odd : Odd s' := (Odd.pow (by decide : Odd 3)).mul hs_odd
  have htd_eq : (t * d : ℤ) = -(d : ℤ) + 2 * (k : ℤ) * (s' : ℤ) := by
    have ht_eq : t + 1 = 2 * 2 ^ r' * s := by
      have hpow : 2 ^ r = 2 * 2 ^ r' := by rw [← pow_succ', show r' + 1 = r by omega]
      rw [hpow] at hrs
      omega
    have hN : (t + 1) * d = 2 * k * s' := by
      calc
        (t + 1) * d = (2 * 2 ^ r' * s) * d := by rw [ht_eq]
        _ = 2 * (2 ^ r' * s) * (3 ^ a * d') := by rw [hdd']; ring
        _ = 2 * k * s' := by simp only [k, s']; ring
    have hZ : ((t + 1) * d : ℤ) = (2 * k * s' : ℤ) := by exact_mod_cast hN
    linarith
  have hcong := fibZ_add_two_mul_odd_mod_luc k s' hk_even hs'_odd (-(d : ℤ))
  rw [← htd_eq, ← Nat.cast_mul t d, fibZ_nat, fibZ_neg_nat,
      if_neg (Nat.not_even_iff_odd.mpr hd_odd)] at hcong
  push_cast at hcong
  have hmul : fib d * (fib (t * d) / fib d) = fib (t * d) :=
    Nat.mul_div_cancel' (Nat.fib_dvd _ _ (dvd_mul_left d t))
  have hsq : (fib d * y) ^ 2 = fib (t * d) * fib d := by
    calc
      (fib d * y) ^ 2 = fib d * (fib d * y ^ 2) := by ring
      _ = fib d * (fib d * (fib (t * d) / fib d)) := by rw [hy]
      _ = fib (t * d) * fib d := by rw [hmul, mul_comm]
  have hcong2 : ((fib d * y : ℕ) : ZMod (luc k)) ^ 2 = -((fib d : ZMod (luc k)) ^ 2) := by
    have hcast := congrArg (fun z : ℕ => (z : ZMod (luc k))) hsq
    push_cast at hcast ⊢
    rw [hcast, hcong]
    ring
  exact not_sq_neg_one_mod_of_mod_four_eq_three hk_mod4 hcop_fk hcong2

private lemma fib_quot_odd_mod_four_eq_three_even_d_false {c t y : ℕ} (hc : 0 < c) (ht7 : 7 ≤ t)
    (ht3 : t % 4 = 3) (hy : fib (t * (2 * c)) / fib (2 * c) = y ^ 2) : False := by
  let Fq := fib (t * c) / fib c
  let Lq := luc (t * c) / luc c
  have htc_dvd_F : fib c ∣ fib (t * c) := Nat.fib_dvd _ _ (dvd_mul_left c t)
  have ht_odd : Odd t := by rw [Nat.odd_iff]; omega
  have htc_dvd_L : luc c ∣ luc (t * c) := luc_dvd_luc_of_odd_mul ht_odd
  have hfc_pos : 0 < fib c := Nat.fib_pos.mpr hc
  have hlc_pos : 0 < luc c := luc_pos c
  have hF2c_pos : 0 < fib (2 * c) := Nat.fib_pos.mpr (by omega)
  have hprod_FL : Fq * Lq = y ^ 2 := by
    have hmul1 : Fq * fib c = fib (t * c) := Nat.div_mul_cancel htc_dvd_F
    have hmul2 : Lq * luc c = luc (t * c) := Nat.div_mul_cancel htc_dvd_L
    have hmul3 : (fib (t * (2 * c)) / fib (2 * c)) * fib (2 * c) = fib (t * (2 * c)) :=
      Nat.div_mul_cancel (Nat.fib_dvd _ _ (dvd_mul_left (2 * c) t))
    have hEq : (Fq * Lq) * fib (2 * c) = y ^ 2 * fib (2 * c) := by
      calc
        (Fq * Lq) * fib (2 * c) = (Fq * fib c) * (Lq * luc c) := by
          rw [fib_two_mul c]; ring
        _ = fib (t * c) * luc (t * c) := by rw [hmul1, hmul2]
        _ = fib (2 * (t * c)) := (fib_two_mul (t * c)).symm
        _ = fib (t * (2 * c)) := by rw [show 2 * (t * c) = t * (2 * c) by ring]
        _ = y ^ 2 * fib (2 * c) := by rw [← hy, hmul3]
    exact Nat.mul_right_cancel hF2c_pos hEq
  have hgcd_dvd_2 : Fq.gcd Lq ∣ 2 := by
    have h1 : Fq.gcd Lq ∣ fib (t * c) :=
      (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd htc_dvd_F)
    have h2 : Fq.gcd Lq ∣ luc (t * c) :=
      (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd htc_dvd_L)
    exact (Nat.dvd_gcd h1 h2).trans (gcd_fib_luc_dvd_two (t * c))
  have hLq_cases : (∃ u, Lq = u ^ 2) ∨ (∃ u, Lq = 2 * u ^ 2) := by
    have h12 : Fq.gcd Lq = 1 ∨ Fq.gcd Lq = 2 := (Nat.dvd_prime Nat.prime_two).mp hgcd_dvd_2
    rcases h12 with h1 | h2
    · have hcop : Lq.Coprime Fq := Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, h1])
      exact Or.inl (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) (by rw [mul_comm, hprod_FL]))
    · have h2F : 2 ∣ Fq := h2 ▸ Nat.gcd_dvd_left _ _
      have h2L : 2 ∣ Lq := h2 ▸ Nat.gcd_dvd_right _ _
      obtain ⟨F', hF'⟩ := h2F
      obtain ⟨L', hL'⟩ := h2L
      have hcop' : L'.Coprime F' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : 2 * F'.gcd L' = Fq.gcd Lq := by
          rw [hF', hL', Nat.gcd_mul_left]
        rw [h2, Nat.gcd_comm] at hg
        omega
      have h4y : 4 ∣ y ^ 2 := by
        rw [← hprod_FL, hF', hL']
        exact ⟨F' * L', by ring⟩
      have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 4).trans h4y)
      obtain ⟨y', rfl⟩ := h2y
      have hFL' : L' * F' = y' ^ 2 := by
        have : 4 * (L' * F') = 4 * y' ^ 2 := by
          calc
            4 * (L' * F') = Fq * Lq := by rw [hF', hL']; ring
            _ = (2 * y') ^ 2 := hprod_FL
            _ = 4 * y' ^ 2 := by ring
        exact Nat.mul_left_cancel (by decide : 0 < 4) this
      obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop') hFL'
      exact Or.inr ⟨u, by rw [hL', hu]⟩
  rcases Nat.even_or_odd c with hc_even | hc_odd
  · have hp1 : t + 1 ≠ 0 := by omega
    obtain ⟨r, s, hs_odd, hrs⟩ := Nat.exists_eq_two_pow_mul_odd hp1
    have hs_mod : s % 2 = 1 := Nat.odd_iff.mp hs_odd
    have hr2 : 2 ≤ r := by
      rcases r with _ | _ | r
      · simp at hrs; omega
      · simp at hrs; omega
      · omega
    obtain ⟨a, c', hc'3, hcc'⟩ := exists_three_pow_mul_not_three_dvd c hc.ne'
    have hc'_pos : 0 < c' := by
      by_contra h0
      have : c' = 0 := by omega
      rw [this, mul_zero] at hcc'
      omega
    let r' := r - 1
    have hr'1 : 1 ≤ r' := by omega
    let k := 2 ^ r' * c'
    have hk_pos : 0 < k := Nat.mul_pos (pow_pos (by decide) _) hc'_pos
    have hk_even : Even k := (even_two.pow_of_ne_zero (by omega)).mul_right c'
    have hk3 : ¬ 3 ∣ k := by
      intro hd3
      rcases Nat.prime_three.dvd_mul.mp hd3 with hpow | hc'
      · have := Nat.prime_three.dvd_of_dvd_pow hpow
        omega
      · exact hc'3 hc'
    have h2c' : 2 ∣ c' := by
      have : 2 ∣ 3 ^ a * c' := hcc' ▸ (even_iff_two_dvd.mp hc_even)
      exact (by decide : Nat.Coprime 2 3).pow_right a |>.dvd_of_dvd_mul_left this
    have hk4 : 4 ∣ k := by
      obtain ⟨c'', hc''⟩ := h2c'
      have : 2 ^ r' = 2 * 2 ^ (r' - 1) := by rw [← pow_succ', show r' - 1 + 1 = r' by omega]
      exact ⟨2 ^ (r' - 1) * c'', by rw [show k = 2 ^ r' * c' by rfl, this, hc'']; ring⟩
    have hk_mod8 : luc k % 8 = 7 := luc_mod_eight_of_four_dvd_not_three_dvd hk4 hk3
    have hk_mod4 : luc k % 4 = 3 := by omega
    obtain ⟨b, c_odd, hc_odd', hbc⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, one_mul] at hbc
      rw [hbc] at hc_even
      exact Nat.not_even_iff_odd.mpr hc_odd' hc_even
    have hb_c' : 2 ^ b ∣ c' := by
      have h2b : 2 ^ b ∣ 3 ^ a * c' := hcc' ▸ ⟨c_odd, hbc⟩
      exact ((by decide : Nat.Coprime 2 3).pow b a).dvd_of_dvd_mul_left h2b
    have h2_k : 2 ^ (b + 1) ∣ k := by
      have hr'_eq : 2 ^ r' = 2 ^ 1 * 2 ^ (r' - 1) := by
        rw [← pow_add, show 1 + (r' - 1) = r' by omega]
      obtain ⟨c'', hc''⟩ := hb_c'
      exact ⟨2 ^ (r' - 1) * c'', by
        rw [show k = 2 ^ r' * c' by rfl, hr'_eq, hc'', pow_succ]; ring⟩
    have hnot_2c : ¬ 2 ^ (b + 2) ∣ 2 * c := by
      intro h2c
      have h2c' : 2 ^ (b + 2) ∣ 2 ^ (b + 1) * c_odd := by
        rw [hbc, show 2 * (2 ^ b * c_odd) = 2 ^ (b + 1) * c_odd by rw [pow_succ]; ring] at h2c
        exact h2c
      have hcop : (2 ^ (b + 2)).Coprime c_odd := hc_odd'.coprime_two_left.pow_left _
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        (hcop.dvd_of_dvd_mul_right h2c')
      omega
    have hcop_lk : (luc c).Coprime (luc k) :=
      coprime_luc_luc_of_two_pow hc hk_pos (by omega : 0 < b + 1) hnot_2c h2_k hk3
    let s' := 3 ^ a * s
    have hs'_odd : Odd s' := (Odd.pow (by decide : Odd 3)).mul hs_odd
    have htc_eq : (t * c : ℤ) = -(c : ℤ) + 2 * (k : ℤ) * (s' : ℤ) := by
      have ht_eq : t + 1 = 2 * 2 ^ r' * s := by
        have hpow : 2 ^ r = 2 * 2 ^ r' := by rw [← pow_succ', show r' + 1 = r by omega]
        rw [hpow] at hrs
        omega
      have hN : (t + 1) * c = 2 * k * s' := by
        calc
          (t + 1) * c = (2 * 2 ^ r' * s) * c := by rw [ht_eq]
          _ = 2 * (2 ^ r' * s) * (3 ^ a * c') := by rw [hcc']; ring
          _ = 2 * k * s' := by simp only [k, s']; ring
      have hZ : ((t + 1) * c : ℤ) = (2 * k * s' : ℤ) := by exact_mod_cast hN
      linarith
    have hcong := lucZ_add_two_mul_odd_mod_luc k s' hk_even hs'_odd (-(c : ℤ))
    rw [← htc_eq, ← Nat.cast_mul t c, lucZ_nat, lucZ_neg_nat, if_pos hc_even] at hcong
    push_cast at hcong
    have hmul2 : Lq * luc c = luc (t * c) := Nat.div_mul_cancel htc_dvd_L
    rcases hLq_cases with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hsq : (luc c * u) ^ 2 = luc (t * c) * luc c := by
        calc
          (luc c * u) ^ 2 = luc c * (u ^ 2 * luc c) := by ring
          _ = luc c * (Lq * luc c) := by rw [hu]
          _ = luc (t * c) * luc c := by rw [hmul2, mul_comm]
      have hcong2 : ((luc c * u : ℕ) : ZMod (luc k)) ^ 2 = -((luc c : ZMod (luc k)) ^ 2) := by
        have hcast := congrArg (fun z : ℕ => (z : ZMod (luc k))) hsq
        push_cast at hcast ⊢
        rw [hcast, hcong]
        ring
      exact not_sq_neg_one_mod_of_mod_four_eq_three hk_mod4 hcop_lk hcong2
    · have hsq : 2 * (luc c * u) ^ 2 = luc (t * c) * luc c := by
        calc
          2 * (luc c * u) ^ 2 = luc c * (2 * u ^ 2 * luc c) := by ring
          _ = luc c * (Lq * luc c) := by rw [hu]
          _ = luc (t * c) * luc c := by rw [hmul2, mul_comm]
      have hcong2 :
          2 * ((luc c * u : ℕ) : ZMod (luc k)) ^ 2 = -((luc c : ZMod (luc k)) ^ 2) := by
        have hcast := congrArg (fun z : ℕ => (z : ZMod (luc k))) hsq
        push_cast at hcast ⊢
        rw [hcast, hcong]
        ring
      exact not_two_mul_sq_neg_one_mod_of_mod_eight_eq_seven hk_mod8 hcop_lk hcong2
  · -- Odd c
    by_cases h3c : 3 ∣ c
    · -- 3 | c and Odd c -> Lq is odd, so Lq = u^2, and luc (t*c) % 32 = luc c % 32!
      have h4L : luc c % 8 = 4 := by
        have hper := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) c
        rw [hper]
        have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc_odd
        have hc3 : c % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c
        have h12 : ∀ r : Fin 12, r.val % 2 = 1 → r.val % 3 = 0 → luc r.val % 8 = 4 := by decide
        apply h12 ⟨c % 12, Nat.mod_lt c (by decide)⟩
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 12)] using hc2
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using hc3
      have h4Ltc : luc (t * c) % 8 = 4 := by
        have hper := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) (t * c)
        rw [hper]
        have htc2 : (t * c) % 2 = 1 := Nat.odd_iff.mp (ht_odd.mul hc_odd)
        have htc3 : (t * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3c.trans (dvd_mul_left c t))
        have h12 : ∀ r : Fin 12, r.val % 2 = 1 → r.val % 3 = 0 → luc r.val % 8 = 4 := by decide
        apply h12 ⟨(t * c) % 12, Nat.mod_lt _ (by decide)⟩
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 12)] using htc2
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using htc3
      have hLq_odd : Odd Lq := by
        by_contra hnot
        have h2Lq : 2 ∣ Lq := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
        have h4Lc : 4 ∣ luc c := by omega
        have h8Ltc : 8 ∣ luc (t * c) := by
          rw [← Nat.div_mul_cancel htc_dvd_L]
          exact mul_dvd_mul h2Lq h4Lc
        omega
      rcases hLq_cases with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu_odd : Odd u := by
          rw [Nat.odd_iff]
          by_contra h
          have : 2 ∣ u := by omega
          have : 2 ∣ Lq := hu ▸ (dvd_pow this (by decide : 2 ≠ 0))
          exact (Nat.not_even_iff_odd.mpr hLq_odd) (even_iff_two_dvd.mpr this)
        have hu8 : u ^ 2 % 8 = 1 := by
          have h8 : ∀ r : Fin 8, (r.val % 2 = 1 → r.val ^ 2 % 8 = 1) := by decide
          have h1 := h8 ⟨u % 8, Nat.mod_lt u (by decide)⟩
            (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using Nat.odd_iff.mp hu_odd)
          simpa [Nat.pow_mod] using h1
        have hmod32 : luc (t * c) % 32 = luc c % 32 := by
          have hmul : luc (t * c) = Lq * luc c := (Nat.div_mul_cancel htc_dvd_L).symm
          rw [hmul, hu]
          have h4c : 4 ∣ luc c := by omega
          obtain ⟨A, hA⟩ := h4c
          have h8u : 8 ∣ u ^ 2 - 1 := by omega
          obtain ⟨B, hB⟩ := h8u
          have h1le : 1 ≤ u ^ 2 := by
            have : 0 < u := by
              by_contra h0; have : u = 0 := by omega
              rw [this] at hu_odd; simp at hu_odd
            nlinarith
          have : u ^ 2 * luc c = luc c + 32 * (A * B) := by
            rw [hA]
            have : u ^ 2 = 8 * B + 1 := by omega
            rw [this]; ring
          rw [this]
          omega
        have hper1 := luc_mod_periodic 32 48 (by decide) (by decide) (by decide) (by decide) (t * c)
        have hper2 := luc_mod_periodic 32 48 (by decide) (by decide) (by decide) (by decide) c
        rw [hper1, hper2] at hmod32
        have h48 : ∀ c0 t0 : Fin 48, c0.val % 2 = 1 → c0.val % 3 = 0 → t0.val % 4 = 3 →
            luc ((t0.val * c0.val) % 48) % 32 ≠ luc c0.val % 32 := by decide
        have htc48 : (t * c) % 48 = ((t % 48) * (c % 48)) % 48 := by simp [Nat.mul_mod]
        rw [htc48] at hmod32
        apply h48 ⟨c % 48, Nat.mod_lt c (by decide)⟩ ⟨t % 48, Nat.mod_lt t (by decide)⟩
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 48)] using Nat.odd_iff.mp hc_odd
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48)] using Nat.mod_eq_zero_of_dvd h3c
        · simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 48)] using ht3
        · exact hmod32
      · have h2Lq : 2 ∣ Lq := ⟨u ^ 2, hu⟩
        exact (Nat.not_even_iff_odd.mpr hLq_odd) (even_iff_two_dvd.mpr h2Lq)
    · by_cases h3t : 3 ∣ t
      · -- 3 | t, 3 nmid c, Odd c -> fib(tc) % 4 = 2, luc(tc) % 8 = 4, fib(2c) odd -> 16 | fib(tc)*luc(tc), false!
        have hF2c_odd : Odd (fib (2 * c)) := by
          rw [fib_two_mul]
          have hfc_odd : Odd (fib c) := by
            have := (two_dvd_luc_iff c).not.mpr h3c
            have hper := fib_mod_periodic 2 3 (by decide) (by decide) (by decide) c
            have h3 : ∀ r : Fin 3, r.val % 3 ≠ 0 → fib r.val % 2 = 1 := by decide
            rw [Nat.odd_iff, hper]
            simpa using h3 ⟨c % 3, Nat.mod_lt c (by decide)⟩ (by simpa using mt Nat.dvd_of_mod_eq_zero h3c)
          have hlc_odd : Odd (luc c) := by
            rw [Nat.odd_iff]
            have := (two_dvd_luc_iff c).not.mpr h3c
            omega
          exact hfc_odd.mul hlc_odd
        have hFtc4 : fib (t * c) % 4 = 2 := by
          have hper := fib_mod_periodic 4 6 (by decide) (by decide) (by decide) (t * c)
          rw [hper]
          have htc2 : (t * c) % 2 = 1 := Nat.odd_iff.mp (ht_odd.mul hc_odd)
          have htc3 : (t * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3t.trans (dvd_mul_right t c))
          have h6 : ∀ r : Fin 6, r.val % 2 = 1 → r.val % 3 = 0 → fib r.val % 4 = 2 := by decide
          apply h6 ⟨(t * c) % 6, Nat.mod_lt _ (by decide)⟩
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)] using htc2
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)] using htc3
        have hLtc8 : luc (t * c) % 8 = 4 := by
          have hper := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) (t * c)
          rw [hper]
          have htc2 : (t * c) % 2 = 1 := Nat.odd_iff.mp (ht_odd.mul hc_odd)
          have htc3 : (t * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3t.trans (dvd_mul_right t c))
          have h12 : ∀ r : Fin 12, r.val % 2 = 1 → r.val % 3 = 0 → luc r.val % 8 = 4 := by decide
          apply h12 ⟨(t * c) % 12, Nat.mod_lt _ (by decide)⟩
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 12)] using htc2
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using htc3
        have hmul3 : y ^ 2 * fib (2 * c) = fib (t * c) * luc (t * c) := by
          have h3 := Nat.div_mul_cancel (Nat.fib_dvd _ _ (dvd_mul_left (2 * c) t))
          rw [← hy, h3, show t * (2 * c) = 2 * (t * c) by ring, fib_two_mul]
        have h8dvd : 8 ∣ y ^ 2 * fib (2 * c) := by
          rw [hmul3]
          have h2F : 2 ∣ fib (t * c) := by omega
          have h4L : 4 ∣ luc (t * c) := by omega
          exact mul_dvd_mul h2F h4L
        have h8y : 8 ∣ y ^ 2 := (hF2c_odd.coprime_two_left.pow_left 3).dvd_of_dvd_mul_right h8dvd
        have h4y : 4 ∣ y := by
          have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 8).trans h8y)
          obtain ⟨y', rfl⟩ := h2y
          have : 2 ∣ y' ^ 2 := by
            have : 4 * (2 : ℕ) ∣ 4 * y' ^ 2 := by
              calc
                4 * 2 = 8 := by decide
                _ ∣ (2 * y') ^ 2 := h8y
                _ = 4 * y' ^ 2 := by ring
            exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
          have h2y' : 2 ∣ y' := Nat.prime_two.dvd_of_dvd_pow this
          obtain ⟨y'', rfl⟩ := h2y'
          exact ⟨y'', by ring⟩
        have h16y : 16 ∣ y ^ 2 := by obtain ⟨y', rfl⟩ := h4y; exact ⟨y' ^ 2, by ring⟩
        have h16prod : 16 ∣ fib (t * c) * luc (t * c) := hmul3 ▸ h16y.mul_right _
        have hmod16 : (fib (t * c) * luc (t * c)) % 16 = 8 := by
          have ha : fib (t * c) = 4 * (fib (t * c) / 4) + 2 := by omega
          have hb : luc (t * c) = 8 * (luc (t * c) / 8) + 4 := by omega
          rw [ha, hb]
          ring_nf
          omega
        omega
      · -- 3 nmid t, 3 nmid c, Odd c -> Lq odd -> Lq = u^2 -> (luc (t*c) * luc c) % 8 = 1 -> false!
        have h3tc : ¬ 3 ∣ t * c := by
          intro h
          rcases Nat.prime_three.dvd_mul.mp h with ht3' | hc3'
          · exact h3t ht3'
          · exact h3c hc3'
        have hLtc_odd : Odd (luc (t * c)) := by
          rw [Nat.odd_iff]
          have := (two_dvd_luc_iff (t * c)).not.mpr h3tc
          omega
        have hLq_odd : Odd Lq := by
          by_contra hnot
          have h2Lq : 2 ∣ Lq := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
          have h2Ltc : 2 ∣ luc (t * c) := h2Lq.trans (Nat.div_dvd_of_dvd htc_dvd_L)
          rw [Nat.odd_iff] at hLtc_odd
          omega
        rcases hLq_cases with ⟨u, hu⟩ | ⟨u, hu⟩
        · have hu_odd : Odd u := by
            rw [Nat.odd_iff]
            by_contra h
            have : 2 ∣ u := by omega
            have : 2 ∣ Lq := hu ▸ (dvd_pow this (by decide : 2 ≠ 0))
            exact (Nat.not_even_iff_odd.mpr hLq_odd) (even_iff_two_dvd.mpr this)
          have hLc_odd : Odd (luc c) := by
            rw [Nat.odd_iff]
            have := (two_dvd_luc_iff c).not.mpr h3c
            omega
          have hprod_odd : Odd (luc c * u) := hLc_odd.mul hu_odd
          have hprod_eq : luc (t * c) * luc c = (luc c * u) ^ 2 := by
            have hmul : luc (t * c) = Lq * luc c := (Nat.div_mul_cancel htc_dvd_L).symm
            rw [hmul, hu]
            ring
          have hmod8 : (luc (t * c) * luc c) % 8 = 1 := by
            rw [hprod_eq]
            have h8 : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
            have h1 := h8 ⟨(luc c * u) % 8, Nat.mod_lt _ (by decide)⟩
              (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using Nat.odd_iff.mp hprod_odd)
            simpa [Nat.pow_mod] using h1
          have hper1 := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) (t * c)
          have hper2 := luc_mod_periodic 8 12 (by decide) (by decide) (by decide) (by decide) c
          rw [Nat.mul_mod, hper1, hper2, ← Nat.mul_mod] at hmod8
          have h12 : ∀ c0 t0 : Fin 12, c0.val % 2 = 1 → c0.val % 3 ≠ 0 →
              t0.val % 4 = 3 → t0.val % 3 ≠ 0 →
              (luc ((t0.val * c0.val) % 12) * luc c0.val) % 8 ≠ 1 := by decide
          have htc12 : (t * c) % 12 = ((t % 12) * (c % 12)) % 12 := by simp [Nat.mul_mod]
          rw [htc12] at hmod8
          apply h12 ⟨c % 12, Nat.mod_lt c (by decide)⟩ ⟨t % 12, Nat.mod_lt t (by decide)⟩
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 12)] using Nat.odd_iff.mp hc_odd
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using mt Nat.dvd_of_mod_eq_zero h3c
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)] using ht3
          · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12)] using mt Nat.dvd_of_mod_eq_zero h3t
          · exact hmod8
        · exact (Nat.not_even_iff_odd.mpr hLq_odd) (even_iff_two_dvd.mpr ⟨u ^ 2, hu⟩)

end OMA.S_oeis_a049997.ProofH1

theorem OMA.solution : OMA.R_oeis_a049997_R1.H1 := by
  intro d n y hd hdn hd_dvd hy
  obtain ⟨t, rfl⟩ := hd_dvd
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | t
    · simp at hdn
    · simp at hdn
    · omega
  rw [mul_comm d t] at hy
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · obtain ⟨m, hm⟩ := ht_even
    have hm1 : 1 ≤ m := by omega
    have htd : t * d = 2 * (m * d) := by
      rw [show t = 2 * m by omega, mul_assoc]
    rw [htd, OMA.S_oeis_a049997.ProofH1.fib_two_mul] at hy
    have hdm : Nat.fib d ∣ Nat.fib (m * d) := Nat.fib_dvd _ _ (dvd_mul_left d m)
    have hmul : (Nat.fib (m * d) / Nat.fib d) * OMA.S_oeis_a049997.ProofH1.luc (m * d) = y ^ 2 := by
      have h1 : (Nat.fib (m * d) / Nat.fib d) * Nat.fib d = Nat.fib (m * d) :=
        Nat.div_mul_cancel hdm
      have h2 : (Nat.fib (m * d) * OMA.S_oeis_a049997.ProofH1.luc (m * d)) / Nat.fib d *
          Nat.fib d = Nat.fib (m * d) * OMA.S_oeis_a049997.ProofH1.luc (m * d) :=
        Nat.div_mul_cancel (hdm.trans (dvd_mul_right _ _))
      have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr hd
      have hEq : ((Nat.fib (m * d) / Nat.fib d) * OMA.S_oeis_a049997.ProofH1.luc (m * d)) *
          Nat.fib d = y ^ 2 * Nat.fib d := by
        calc
          ((Nat.fib (m * d) / Nat.fib d) * OMA.S_oeis_a049997.ProofH1.luc (m * d)) * Nat.fib d
              = ((Nat.fib (m * d) / Nat.fib d) * Nat.fib d) *
                  OMA.S_oeis_a049997.ProofH1.luc (m * d) := by ring
          _ = Nat.fib (m * d) * OMA.S_oeis_a049997.ProofH1.luc (m * d) := by rw [h1]
          _ = y ^ 2 * Nat.fib d := by rw [← hy, h2]
      exact Nat.mul_right_cancel hfd_pos hEq
    have hgcd : (Nat.fib (m * d) / Nat.fib d).gcd (OMA.S_oeis_a049997.ProofH1.luc (m * d)) ∣ 2 := by
      have h1 : (Nat.fib (m * d) / Nat.fib d).gcd (OMA.S_oeis_a049997.ProofH1.luc (m * d)) ∣
          Nat.fib (m * d) := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hdm)
      have h2 : (Nat.fib (m * d) / Nat.fib d).gcd (OMA.S_oeis_a049997.ProofH1.luc (m * d)) ∣
          OMA.S_oeis_a049997.ProofH1.luc (m * d) := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_gcd h1 h2).trans (OMA.S_oeis_a049997.ProofH1.gcd_fib_luc_dvd_two (m * d))
    have hcases : (∃ u, OMA.S_oeis_a049997.ProofH1.luc (m * d) = u ^ 2) ∨
        (∃ u, OMA.S_oeis_a049997.ProofH1.luc (m * d) = 2 * u ^ 2) := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hgcd with h1 | h2
      · have hcop : (OMA.S_oeis_a049997.ProofH1.luc (m * d)).Coprime (Nat.fib (m * d) / Nat.fib d) :=
          Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, h1])
        exact Or.inl (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) (by rw [mul_comm, hmul]))
      · have h2F : 2 ∣ Nat.fib (m * d) / Nat.fib d := h2 ▸ Nat.gcd_dvd_left _ _
        have h2L : 2 ∣ OMA.S_oeis_a049997.ProofH1.luc (m * d) := h2 ▸ Nat.gcd_dvd_right _ _
        obtain ⟨F', hF'⟩ := h2F
        obtain ⟨L', hL'⟩ := h2L
        have hcop' : L'.Coprime F' := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : 2 * F'.gcd L' =
              (Nat.fib (m * d) / Nat.fib d).gcd (OMA.S_oeis_a049997.ProofH1.luc (m * d)) := by
            rw [hF', hL', Nat.gcd_mul_left]
          rw [h2, Nat.gcd_comm] at hg
          omega
        have h4y : 4 ∣ y ^ 2 := by
          rw [← hmul, hF', hL']
          exact ⟨F' * L', by ring⟩
        have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 4).trans h4y)
        obtain ⟨y', rfl⟩ := h2y
        have hFL' : L' * F' = y' ^ 2 := by
          have : 4 * (L' * F') = 4 * y' ^ 2 := by
            calc
              4 * (L' * F') = (Nat.fib (m * d) / Nat.fib d) * OMA.S_oeis_a049997.ProofH1.luc (m * d) := by
                rw [hF', hL']; ring
              _ = (2 * y') ^ 2 := hmul
              _ = 4 * y' ^ 2 := by ring
          exact Nat.mul_left_cancel (by decide : 0 < 4) this
        obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop') hFL'
        exact Or.inr ⟨u, by rw [hL', hu]⟩
    have hmd_pos : 0 < m * d := Nat.mul_pos hm1 hd
    rcases hcases with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases OMA.S_oeis_a049997.ProofH1.luc_sq_eq hmd_pos hu with h1 | h3
      · rw [mul_comm d t, htd, h1]
        omega
      · rw [mul_comm d t, htd, h3]
        omega
    · have h6 := OMA.S_oeis_a049997.ProofH1.luc_eq_two_mul_sq hmd_pos hu
      rw [mul_comm d t, htd, h6]
  · by_cases ht3 : t = 3
    · subst ht3
      exact (OMA.S_oeis_a049997.ProofH1.fib_quot_odd_eq_false_of_three_eq d y hd hy).elim
    · have ht5 : 5 ≤ t := by
        have := Nat.odd_iff.mp ht_odd
        omega
      have ht_mod4 : t % 4 = 1 ∨ t % 4 = 3 := by
        have := Nat.odd_iff.mp ht_odd
        omega
      rcases ht_mod4 with ht1 | ht3_4
      · exact (OMA.S_oeis_a049997.ProofH1.fib_quot_odd_mod_four_eq_one_false hd ht5 ht1 hy).elim
      · have ht7 : 7 ≤ t := by omega
        rcases Nat.even_or_odd d with hd_even | hd_odd
        · obtain ⟨c, hc⟩ := hd_even
          have hcpos : 0 < c := by omega
          have hd2c : d = 2 * c := by omega
          rw [hd2c] at hy
          exact (OMA.S_oeis_a049997.ProofH1.fib_quot_odd_mod_four_eq_three_even_d_false
            hcpos ht7 ht3_4 hy).elim
        · exact (OMA.S_oeis_a049997.ProofH1.fib_quot_odd_mod_four_eq_three_odd_d_false
            hd ht7 ht3_4 hd_odd hy).elim


