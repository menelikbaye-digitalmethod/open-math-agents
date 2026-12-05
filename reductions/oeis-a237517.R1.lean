import OMAStatements.S_oeis_a237517
import Mathlib

/-! The Pisano period is the order of the Fibonacci matrix. Its Chinese
remainder and finite-field properties reduce the classification to
prime-power lifting and exclusion of Wall–Sun–Sun primes. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a237517_R1

open Matrix OMA.S_oeis_a237517

private theorem period_matrix (m : ℕ) (hm : 0 < m) :
    ∃ U : GL (Fin 2) (ZMod m), pisano m = orderOf U ∧
      ∀ k : ℕ, U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let Q : Matrix (Fin 2) (Fin 2) (ZMod m) := !![1, 1; 1, 0]
  have hunit : IsUnit Q.det := by
    simp [Q, Matrix.det_fin_two]
  let U := Matrix.GeneralLinearGroup.mk'' Q hunit
  have hQ (k : ℕ) : Q ^ k =
      !![(Nat.fib (k + 1) : ZMod m), (Nat.fib k : ZMod m);
        (Nat.fib k : ZMod m), (Nat.fib (k + 1) : ZMod m) - (Nat.fib k : ZMod m)] := by
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Q, Nat.fib_add_two, Nat.cast_add] <;> ring
  have hpow (k : ℕ) :
      U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    change Q ^ k = 1 ↔ _
    rw [hQ k]
    simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_one]
    constructor
    · intro he
      have h₀ := congrFun (congrFun he (0 : Fin 2)) (1 : Fin 2)
      have h₁ := congrFun (congrFun he (0 : Fin 2)) (0 : Fin 2)
      simpa [Matrix.one_apply] using And.intro h₀ h₁
    · rintro ⟨h₀, h₁⟩
      rw [h₀, h₁]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  refine ⟨U, ?_, hpow⟩
  have hp : 0 < orderOf U := orderOf_pos U
  have hmem : orderOf U ∈ {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧
      Nat.fib (k + 1) ≡ 1 [MOD m]} :=
    ⟨hp, (hpow _).mp (pow_orderOf_eq_one U)⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hleast := Nat.sInf_mem ⟨orderOf U, hmem⟩
  exact Nat.le_of_dvd hleast.1 (orderOf_dvd_iff_pow_eq_one.mpr ((hpow _).mpr hleast.2))

private theorem period_pos {m : ℕ} (hm : 0 < m) : 0 < pisano m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨U, h, _⟩ := period_matrix m hm
  rw [h]
  exact orderOf_pos U

private theorem period_dvd_iff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pisano m ∣ k ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  obtain ⟨U, he, h⟩ := period_matrix m hm
  rw [he, orderOf_dvd_iff_pow_eq_one, h]

private theorem period_coprime_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    pisano (a * b) = (pisano a).lcm (pisano b) := by
  have h (k : ℕ) : pisano (a * b) ∣ k ↔ (pisano a).lcm (pisano b) ∣ k := by
    rw [period_dvd_iff (Nat.mul_pos ha hb), Nat.lcm_dvd_iff,
      period_dvd_iff ha, period_dvd_iff hb, ← Nat.modEq_and_modEq_iff_modEq_mul hab,
      ← Nat.modEq_and_modEq_iff_modEq_mul hab]
    tauto
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

private theorem period_dvd_gl_card {q : ℕ} (hq : q.Prime) :
    pisano q ∣ (q ^ 2 - 1) * (q ^ 2 - q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨U, he, _⟩ := period_matrix q hq.pos
  have h := orderOf_dvd_natCard U
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two] at h
  simpa [he] using h

private theorem prime_not_dvd_smaller_period {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hqp : q < p) : ¬ p ∣ pisano q := by
  intro h
  have hd := h.trans (period_dvd_gl_card hq)
  have h1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have hq1 : 1 ≤ q := hq.pos
    have hq2 : 1 ≤ q ^ 2 := Nat.succ_le_iff.mpr (pow_pos hq.pos _)
    zify [hq1, hq2]
    ring
  have h2 : q ^ 2 - q = q * (q - 1) := by
    rw [pow_two, Nat.mul_sub, mul_one]
  rw [h1, h2] at hd
  simp only [hp.dvd_mul] at hd
  have hsmall : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq.pos hqp
  have hsub : ¬ p ∣ q - 1 :=
    Nat.not_dvd_of_pos_of_lt (by have := hq.two_le; omega) (by omega)
  have hadd : ¬ p ∣ q + 1 := by
    intro hh
    have he : p = q + 1 := by have := Nat.le_of_dvd (by omega) hh; omega
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    omega
  tauto

private theorem period_of_least {m t : ℕ}
    (hmem : 0 < t ∧ Nat.fib t ≡ 0 [MOD m] ∧ Nat.fib (t + 1) ≡ 1 [MOD m])
    (hmin : ∀ k : ℕ, 0 < k → k < t →
      ¬ (Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m])) :
    pisano m = t := by
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! h
  have hself := Nat.sInf_mem (show {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧
    Nat.fib (k + 1) ≡ 1 [MOD m]}.Nonempty from ⟨t, hmem⟩)
  exact hmin _ hself.1 h hself.2

private theorem period_one : pisano 1 = 1 := by
  apply period_of_least (by decide)
  omega

private theorem period_two : pisano 2 = 3 := by
  apply period_of_least (by decide)
  intro k hk1 hk2
  interval_cases k <;> decide

private theorem period_three : pisano 3 = 8 := by
  apply period_of_least (by decide)
  intro k hk1 hk2
  interval_cases k <;> decide

private theorem period_crt (a b : ℕ) (hab : a.Coprime b) :
    pisano (a * b) = (pisano a).lcm (pisano b) := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 1 := by simpa using hab
    subst b
    simp [period_one]
  by_cases hb : b = 0
  · subst b
    have ha' : a = 1 := by simpa using hab
    subst a
    simp [period_one]
  exact period_coprime_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab

private theorem prime_lt_five_of_square_eq (f : ℕ → ℕ)
    (hcrt : ∀ a b : ℕ, a.Coprime b → f (a * b) = Nat.lcm (f a) (f b))
    (hpow : ∀ p : ℕ, p.Prime → ∀ a : ℕ, f (p ^ (a + 1)) = p ^ a * f p)
    (hpos : ∀ p : ℕ, p.Prime → 0 < f p)
    (hcross : ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ p → q < p → ¬ p ∣ f q)
    {n : ℕ} (hn : 0 < n) (heq : f (n ^ 2) = f n) :
    ∀ q : ℕ, q.Prime → q ∣ n → q < 5 := by
  have hsmall (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
      m ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ m → q < p) → ¬ p ∣ f m := by
    induction m using Nat.recOnPrimePow with
    | zero => simp
    | one =>
      intro _ _ hd
      have h := hcrt 1 2 (by simp)
      rw [one_mul] at h
      have hdiv : f 1 ∣ f 2 := h ▸ Nat.dvd_lcm_left (f 1) (f 2)
      exact hcross p 2 hp Nat.prime_two hp5 (by omega) (hd.trans hdiv)
    | prime_pow_mul m r e hr hrm he ih =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      intro hne hall
      have hlt : r < p := hall r hr
        ((dvd_pow_self r (Nat.succ_ne_zero e)).trans (dvd_mul_right _ _))
      have hcp : (r ^ (e + 1)).Coprime m :=
        (hr.coprime_iff_not_dvd.mpr hrm).pow_left _
      rw [hcrt _ _ hcp, hpow r hr e]
      apply hp.not_dvd_lcm
      · intro hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact (ne_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd))
        · exact hcross p r hp hr hp5 hlt hd
      · exact ih (right_ne_zero_of_mul hne) fun q hq hd =>
          hall q hq (hd.trans (dvd_mul_left _ _))
  intro q hq hqn
  by_contra! hq5
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
  let p := n.primeFactors.max' ⟨q, hqmem⟩
  have hp_mem : p ∈ n.primeFactors := n.primeFactors.max'_mem _
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have hp5 : 5 ≤ p := hq5.trans (n.primeFactors.le_max' q hqmem)
  let m := ordCompl[p] n
  let a := n.factorization p
  have ha : 0 < a := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcp : (p ^ a).Coprime m := (Nat.coprime_ordCompl hp hn.ne').pow_left _
  have hfm : ¬ p ∣ f m := hsmall p hp hp5 m (right_ne_zero_of_mul (hnm ▸ hn.ne')) <| by
    intro r hr hrd
    have hrn : r ∣ n := hrd.trans (Nat.ordCompl_dvd n p)
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.ne'⟩
    have hr_ne : r ≠ p := by
      intro e
      subst r
      exact Nat.not_dvd_ordCompl hp hn.ne' hrd
    exact lt_of_le_of_ne (n.primeFactors.le_max' r hrmem) hr_ne
  have hval (e : ℕ) (he : 0 < e) :
      (f (p ^ e)).factorization p = (e - 1) + (f p).factorization p := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hpow p hp e, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (hpos p hp).ne',
      Finsupp.add_apply, Nat.factorization_pow_self hp]
    omega
  have hfpow (e : ℕ) (he : 0 < e) : f (p ^ e) ≠ 0 := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hpow p hp e]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (hpos p hp).ne'
  have hfm0 : f m ≠ 0 := fun h => hfm (h ▸ dvd_zero p)
  have hfn : f n ≠ 0 := by
    rw [← hnm, hcrt _ _ hcp]
    exact Nat.lcm_ne_zero (hfpow a ha) hfm0
  have hval_n : (f n).factorization p = (a - 1) + (f p).factorization p := by
    rw [← hnm, hcrt _ _ hcp, Nat.factorization_lcm (hfpow a ha) hfm0,
      Finsupp.sup_apply, Nat.factorization_eq_zero_of_not_dvd hfm, max_eq_left (Nat.zero_le _),
      hval a ha]
  have hdvd : f (p ^ (a * 2)) ∣ f n := by
    rw [← heq, ← hnm, mul_pow, hcrt _ _ (hcp.pow 2 2), pow_mul]
    exact Nat.dvd_lcm_left _ _
  have ha2 : 0 < a * 2 := by omega
  have hle := (Nat.factorization_le_iff_dvd (hfpow _ ha2) hfn).mpr hdvd p
  rw [hval _ ha2, hval_n] at hle
  omega


private theorem smooth_period_classification (f : ℕ → ℕ)
    (hCRT : ∀ x y : ℕ, x.Coprime y → f (x * y) = (f x).lcm (f y))
    (hTwo : ∀ e : ℕ, f (2 ^ (e + 1)) = 2 ^ e * 3)
    (hThree : ∀ e : ℕ, f (3 ^ (e + 1)) = 3 ^ e * 8)
    (a b : ℕ) :
    f ((2 ^ a * 3 ^ b) ^ 2) = f (2 ^ a * 3 ^ b) ↔
      2 ^ a * 3 ^ b = 1 ∨ 2 ^ a * 3 ^ b = 6 ∨ 2 ^ a * 3 ^ b = 12 := by
  have hMixed (i j : ℕ) :
      f (2 ^ (i + 1) * 3 ^ (j + 1)) = (2 ^ i * 3).lcm (3 ^ j * 8) := by
    rw [hCRT _ _ (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)), hTwo, hThree]
  have hValTwo (i j : ℕ) :
      ((2 ^ i * 3).lcm (3 ^ j * 8)).factorization 2 = max i 3 := by
    rw [Nat.factorization_lcm (by positivity) (by positivity)]
    change max ((2 ^ i * 3).factorization 2) ((3 ^ j * 8).factorization 2) = max i 3
    rw [Nat.factorization_mul (by positivity) (by decide),
      Nat.factorization_mul (by positivity) (by decide)]
    simp [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      show (3 : ℕ).factorization 2 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
      show (8 : ℕ).factorization 2 = 3 from Nat.factorization_pow_self (n := 3) Nat.prime_two]
  have hValThree (i j : ℕ) :
      ((2 ^ i * 3).lcm (3 ^ j * 8)).factorization 3 = max 1 j := by
    rw [Nat.factorization_lcm (by positivity) (by positivity)]
    change max ((2 ^ i * 3).factorization 3) ((3 ^ j * 8).factorization 3) = max 1 j
    rw [Nat.factorization_mul (by positivity) (by decide),
      Nat.factorization_mul (by positivity) (by decide)]
    simp [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Nat.prime_three.factorization_self,
      show (8 : ℕ).factorization 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  constructor
  · intro he
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b =>
        have hp : (3 : ℕ) ^ (2 * b + 1) * 8 = 3 ^ b * 8 := by
          simpa only [Nat.succ_eq_add_one, pow_zero, one_mul, ← pow_mul,
            show (b + 1) * 2 = (2 * b + 1) + 1 by omega, hThree] using he
        have he' := Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ))
          (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hp)
        omega
    | succ a =>
      cases b with
      | zero =>
        have hp : (2 : ℕ) ^ (2 * a + 1) * 3 = 2 ^ a * 3 := by
          simpa only [Nat.succ_eq_add_one, pow_zero, mul_one, ← pow_mul,
            show (a + 1) * 2 = (2 * a + 1) + 1 by omega, hTwo] using he
        have he' := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
          (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hp)
        omega
      | succ b =>
        have he' : (2 ^ (2 * a + 1) * 3).lcm (3 ^ (2 * b + 1) * 8) =
            (2 ^ a * 3).lcm (3 ^ b * 8) := by
          simpa only [Nat.succ_eq_add_one, mul_pow, ← pow_mul,
            show (a + 1) * 2 = (2 * a + 1) + 1 by omega,
            show (b + 1) * 2 = (2 * b + 1) + 1 by omega, hMixed] using he
        have hMaxTwo : max (2 * a + 1) 3 = max a 3 := by
          simpa only [hValTwo] using congrArg (fun x : ℕ => x.factorization 2) he'
        have hMaxThree : max 1 (2 * b + 1) = max 1 b := by
          simpa only [hValThree] using congrArg (fun x : ℕ => x.factorization 3) he'
        have ha : a ≤ 1 := by omega
        have hb : b = 0 := by omega
        subst b
        interval_cases a <;> decide
  · rintro (h | h | h)
    · rw [h]
      rfl
    · rw [h]
      have hLower := hMixed 0 0
      have hUpper := hMixed 1 1
      change f 6 = 24 at hLower
      change f 36 = 24 at hUpper
      exact hUpper.trans hLower.symm
    · rw [h]
      have hLower := hMixed 1 0
      have hUpper := hMixed 3 1
      change f 12 = 24 at hLower
      change f 144 = 24 at hUpper
      exact hUpper.trans hLower.symm

private theorem two_three_factorization (n : ℕ) (hn : n ≠ 0)
    (hsupport : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have hprod : 2 ^ n.factorization 2 * 3 ^ n.factorization 3 ≠ 0 := by positivity
  apply Nat.factorization_inj hn hprod
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  ext p
  rcases eq_or_ne p 2 with rfl | hp2
  · simp
  rcases eq_or_ne p 3 with rfl | hp3
  · simp
  have hp0 : n.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hpdiv => (hsupport p hp hpdiv).elim hp2 hp3)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  simp [hp2, hp3, hp0]

/-- No prime has the same period at its first and second powers. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → pisano (p ^ 2) ≠ pisano p

/-- Wall's prime-power lifting law in the case where the first lift is strict. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → pisano (p ^ 2) ≠ pisano p →
    ∀ e : ℕ, pisano (p ^ (e + 1)) = p ^ e * pisano p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237517.main := by
  intro noAnomaly lift
  have hPow (p : ℕ) (hp : p.Prime) (e : ℕ) :
      pisano (p ^ (e + 1)) = p ^ e * pisano p :=
    lift p hp (noAnomaly p hp) e
  have hTwo (e : ℕ) : pisano (2 ^ (e + 1)) = 2 ^ e * 3 := by
    rw [hPow 2 Nat.prime_two, period_two]
  have hThree (e : ℕ) : pisano (3 ^ (e + 1)) = 3 ^ e * 8 := by
    rw [hPow 3 Nat.prime_three, period_three]
  have hClass := smooth_period_classification pisano period_crt hTwo hThree
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, he⟩
    have hsmall := prime_lt_five_of_square_eq pisano period_crt hPow
      (fun _ hp => period_pos hp.pos) (fun _ _ => prime_not_dvd_smaller_period) hn he
    have hsupport (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : p = 2 ∨ p = 3 := by
      have hlo := hp.two_le
      have hhi := hsmall p hp hpn
      have hnot4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      omega
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, n = 2 ^ a * 3 ^ b :=
      ⟨_, _, two_three_factorization n hn.ne' hsupport⟩
    exact (hClass a b).mp he
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, (hClass 1 1).mpr (by decide)⟩
    · exact ⟨by decide, (hClass 2 1).mpr (by decide)⟩

end OMA.R_oeis_a237517_R1
