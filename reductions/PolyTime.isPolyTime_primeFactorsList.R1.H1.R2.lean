import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic

-- Reduction PolyTime.isPolyTime_primeFactorsList.R1.H1.R2 of step PolyTime.isPolyTime_primeFactorsList.R1.H1
-- Credit: @neiam00

namespace OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R2


open ComplexityTheory

/-- A single signed binomial residue at the requested index. -/
def H1 : Prop :=
  ∃ q : ℕ × ℕ → Bool, IsPolyTime q ∧ ∀ n j : ℕ,
    3 ≤ n → ¬2 ∣ n → j*j ≤ n →
    (q (n,j) = true ↔ ¬(n : ℤ) ∣ ((-1 : ℤ)^j * ((n-1).choose j : ℤ) - 1))

/-- A polynomial-time controller for any Boolean subroutine queried at successive
halvings of the second input. The number of calls is at most its binary length
when the cutoff is positive. -/
def H2 : Prop :=
  ∀ q : ℕ × ℕ → Bool, IsPolyTime q → ∃ scan : ℕ × ℕ → Bool, IsPolyTime scan ∧
    ∀ n b : ℕ, scan (n,b) = true ↔ ∃ s ≤ b.log2, q (n,b / 2^s) = true

theorem choose_times_index {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n.choose k * k = n * (n - 1).choose (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using (Nat.add_one_mul_choose_eq n k).symm

theorem dvd_choose_before {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hlt : k < n.minFac) :
    n ∣ n.choose k := by
  apply (Nat.coprime_of_lt_minFac hk.ne' hlt).dvd_of_dvd_mul_right
  rw [choose_times_index (by omega) hk]
  exact dvd_mul_right n _

/-- The residue at *any* prime index dividing the row number is exactly the cofactor. -/
theorem choose_mod_prime_index {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n.choose p % n = n / p := by
  let := Fact.mk hp
  have hlt : p - 1 < p := by have := hp.pos; omega
  have hpmod : n ≡ p [MOD p] := hd.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
  have hsub : (n - 1) % p = p - 1 :=
    Eq.trans (hpmod.sub_right (by omega : 1 ≤ n) (by have := hp.pos; omega))
      (Nat.mod_eq_of_lt hlt)
  have hunit : (n - 1).choose (p - 1) ≡ 1 [MOD p] := by
    simpa only [hsub, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_self,
      Nat.choose_zero_right, Nat.mul_one] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n - 1) (k := p - 1) (p := p))
  have heq : n.choose p = n / p * (n - 1).choose (p - 1) := by
    apply Nat.mul_right_cancel hp.pos
    rw [choose_times_index hn hp.pos, Nat.mul_right_comm, Nat.div_mul_cancel hd]
  have hres := hunit.mul_left' (n / p)
  rw [Nat.div_mul_cancel hd, Nat.mul_one, ← heq] at hres
  exact Eq.trans hres (Nat.mod_eq_of_lt (Nat.div_lt_self hn hp.one_lt))

theorem gcd_choose_prime_index {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n.gcd (n.choose p) = n / p := by
  rw [Nat.gcd_rec, choose_mod_prime_index hn hp hd,
    Nat.gcd_eq_left_iff_dvd.mpr (Nat.div_dvd_of_dvd hd)]

private theorem step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((-1 : ℤ)^(k+1) * ((n-1).choose (k+1) : ℤ) - 1) = ((-1 : ℤ)^k * ((n-1).choose k : ℤ) - 1) + (-1)^(k+1) * (n.choose (k+1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

theorem before {n j : ℕ} (hn : 2 ≤ n) (hj : j < n.minFac) : (n : ℤ) ∣ ((-1 : ℤ)^j * ((n-1).choose j : ℤ) - 1) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [step (by omega : 0 < n)]
    exact dvd_add (ih (by omega))
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_choose_before hn (by omega) hj)) _)

private theorem prime_power_dvd_choose {n p k : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hk : 0 < k) (hpk : ¬p ∣ k) : p^(n.factorization p) ∣ n.choose k := by
  apply (hp.coprime_pow_of_not_dvd hpk).symm.dvd_of_dvd_mul_right
  rw [choose_times_index hn hk]
  exact dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl) _

/-- Any prime divisor produces a detectable endpoint before its second multiple,
even in the presence of other prime divisors in the interval. -/
theorem detects_prime {n p j : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (hlo : p ≤ j) (hhi : j < 2*p) : ¬ (n : ℤ) ∣ ((-1 : ℤ)^j * ((n-1).choose j : ℤ) - 1) := by
  let M := p^(n.factorization p)
  have hMn : M ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have clean (k : ℕ) (hk : 0 < k) (hnk : ¬p ∣ k) :
      (M : ℤ) ∣ (-1)^k * (n.choose k : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (prime_power_dvd_choose hn hp hk hnk)) _
  have initial (k : ℕ) (hk : k < p) : (M : ℤ) ∣ ((-1 : ℤ)^k * ((n-1).choose k : ℤ) - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step hn]
      exact dvd_add (ih (by omega)) (clean _ (by omega) (fun h => hk.not_ge (Nat.le_of_dvd (by omega) h)))
  have hterm : ¬ M ∣ n.choose p := by
    intro h
    have hg := Nat.dvd_gcd hMn h
    rw [gcd_choose_prime_index hn hp hd] at hg
    have hnext := Nat.mul_dvd_mul_right hg p
    rw [Nat.div_mul_cancel hd] at hnext
    exact Nat.pow_succ_factorization_not_dvd hn.ne' hp (by simpa only [M, pow_succ] using hnext)
  have atPrime : ¬ (M : ℤ) ∣ ((-1 : ℤ)^p * ((n-1).choose p : ℤ) - 1) := by
    have hp' : p = (p-1)+1 := by have := hp.pos; omega
    rw [hp', step hn, ← hp', dvd_add_right (initial _ (by have := hp.pos; omega))]
    intro h
    have h' := dvd_mul_of_dvd_right h ((-1:ℤ)^p)
    have he : ((-1:ℤ)^p)*((-1)^p*(n.choose p : ℤ)) = (n.choose p : ℤ) := by
      rw [← mul_assoc, ← mul_pow]; simp
    exact hterm (Int.natCast_dvd_natCast.mp (he ▸ h'))
  have persist : ¬ (M : ℤ) ∣ ((-1 : ℤ)^j * ((n-1).choose j : ℤ) - 1) := by
    induction j, hlo using Nat.le_induction with
    | base => exact atPrime
    | succ k hk ih =>
      rw [step hn, dvd_add_left (clean _ (by omega) ?_)]
      · exact ih (by omega)
      · rintro ⟨q, hq⟩
        rcases q with _ | q
        · simp at hq
        · rcases q with _ | q
          · simp at hq; omega
          · have hj : 2*p ≤ k+1 := calc
              2*p = p*2 := Nat.mul_comm _ _
              _ ≤ p*(q.succ.succ) := Nat.mul_le_mul_left _ (by omega)
              _ = k+1 := hq.symm
            omega
  exact fun h => persist ((Int.natCast_dvd_natCast.mpr hMn).trans h)

/-- Halving the cutoff until it first lies below twice the least prime factor
gives a failing endpoint. A cutoff with no such divisor has no failing endpoint. -/
theorem halving_spec {n b : ℕ} (hn : 2 ≤ n) :
    (∃ s ≤ b.log2, ¬ (n : ℤ) ∣ ((-1 : ℤ)^(b / 2^s) * ((n-1).choose (b / 2^s) : ℤ) - 1)) ↔ n.minFac ≤ b := by
  constructor
  · rintro ⟨s, _, h⟩
    by_contra! hlt
    exact h (before hn ((Nat.div_le_self _ _).trans_lt hlt))
  · intro hb
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    let s := (b/p).log2
    have hpos : 0 < b/p := Nat.div_pos hb hp.pos
    have hpow : 2^s ≤ b/p := Nat.log2_self_le hpos.ne'
    have hs : s ≤ b.log2 := by
      by_contra! h
      have ha : 2^(b.log2+1) ≤ 2^s := Nat.pow_le_pow_right (by decide) h
      have hlarge := Nat.lt_log2_self (n := b)
      have := Nat.div_le_self b p
      omega
    have bound₁ := (Nat.le_div_iff_mul_le hp.pos).mp hpow
    have bound₂ := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_log2_self (n := b/p))
    refine ⟨s, hs, detects_prime (by omega) hp (Nat.minFac_dvd n) ?_ ?_⟩
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_comm _ _ ▸ bound₁)
    · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      change b < 2^(s+1)*p at bound₂
      rw [pow_succ] at bound₂
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound₂


theorem main : H1 → H2 → OMA.R_PolyTime_isPolyTime_primeFactorsList_R1.H1 := by
  rintro ⟨q, hq, htest⟩ hcontroller
  obtain ⟨scan, hscan, hspec⟩ := hcontroller q hq
  refine ⟨scan, hscan, ?_⟩
  intro n b hn ho hb hbb
  rw [hspec, Nat.coprime_factorial_iff (by omega : n ≠ 1), not_lt,
    ← halving_spec (n := n) (b := b) (by omega)]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  have h := Nat.div_le_self b (2^s)
  exact htest n _ hn ho ((Nat.mul_le_mul h h).trans hbb)

end OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R2
