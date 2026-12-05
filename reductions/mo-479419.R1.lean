import OMAStatements.S_mo_479419

/-!
# Small prime factors of shifted power towers

Write `T n` for the tower of twos of height `n`. We prove that for every positive
modulus `m`, the tower of height `n` already has its limiting residue
modulo `m` whenever `m ≤ 2^n`. The proof gives a recursion along Euler
totients. For each prime power in the modulus, Euler's theorem applies
when the base is a unit, and sufficiently high powers vanish otherwise.

Consequently a single prime divisor at most `2^n` of `T n + 3`
divides every shifted tower from height `n` onward. If the least prime
factor meets this bound, it remains the least prime factor at every later
height. The original question is equivalent to the conjunction of two
assertions. Infinitely many shifts are composite, and eventually each
composite shift at height `n` has a prime factor at most `2^n`.

The lifted-totient recursion is also used in the computation in the original
question, https://mathoverflow.net/questions/479419.
-/

namespace OMA.R_mo_479419_R1

open OMA.S_mo_479419 (tower2)
open Filter

/-- Euler reduction above the preperiod, including bases sharing factors with the modulus. -/
theorem pow_congr_above_preperiod (a m : ℕ) (hm : 0 < m) {x y : ℕ}
    (hx : min (Nat.log 2 m) m.totient ≤ x) (hy : min (Nat.log 2 m) m.totient ≤ y)
    (hxy : x ≡ y [MOD m.totient]) :
    a ^ x ≡ a ^ y [MOD m] := by
  induction m using Nat.recOnPrimeCoprime generalizing x y with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa only [pow_zero] using (Nat.modEq_one : a ^ x ≡ a ^ y [MOD 1])
    | succ k =>
      have hmod : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
      by_cases hd : p ∣ a
      · have hk : k + 1 ≤ (p ^ (k + 1)).totient := by
          rw [Nat.totient_prime_pow_succ hp]
          calc
            k + 1 ≤ 2 ^ k := k.lt_two_pow_self
            _ ≤ p ^ k := Nat.pow_le_pow_left hp.two_le _
            _ ≤ p ^ k * (p - 1) := Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)
        have hlog : k + 1 ≤ Nat.log 2 (p ^ (k + 1)) :=
          Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hp.two_le _)
        have hboth := le_min hlog hk
        have vanish (z : ℕ) (hz : k + 1 ≤ z) : p ^ (k + 1) ∣ a ^ z :=
          (pow_dvd_pow_of_dvd hd _).trans (Nat.pow_dvd_pow a hz)
        exact (vanish x (hboth.trans hx)).modEq_zero_nat.trans
          (vanish y (hboth.trans hy)).zero_modEq_nat
      · have hc : a.Coprime (p ^ (k + 1)) :=
          (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _
        change a ^ x % _ = a ^ y % _
        rw [Nat.pow_totient_mod (k := x) hmod hc, Nat.pow_totient_mod (k := y) hmod hc]
        exact congrArg (fun t => a ^ t % (p ^ (k + 1))) hxy
  | coprime u v hu hv huv ihu ihv =>
    have transfer (d : ℕ) (hd : d ∣ u * v) :
        min (Nat.log 2 d) d.totient ≤ min (Nat.log 2 (u * v)) (u * v).totient ∧
          x ≡ y [MOD d.totient] := by
      have h := Nat.totient_dvd_of_dvd hd
      exact ⟨min_le_min (Nat.log_monotone (Nat.le_of_dvd hm hd))
        (Nat.le_of_dvd (Nat.totient_pos.mpr hm) h), hxy.of_dvd h⟩
    obtain ⟨hux, huc⟩ := transfer u (dvd_mul_right _ _)
    obtain ⟨hvx, hvc⟩ := transfer v (dvd_mul_left _ _)
    apply (Nat.modEq_and_modEq_iff_modEq_mul huv).mp
    exact ⟨ihu (by omega) (hux.trans hx) (hux.trans hy) huc,
      ihv (by omega) (hvx.trans hx) (hvx.trans hy) hvc⟩

private theorem totient_le_half (q : ℕ) : (2 * q).totient ≤ q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q = 0
    · simp [hq]
    rcases Nat.even_or_odd q with he | ho
    · obtain ⟨r, hr⟩ := he
      have h := ih r (by omega)
      rw [Nat.totient_two_mul_of_even ⟨r, hr⟩]
      have hqr : q = 2 * r := by omega
      rw [hqr]
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le _

/-- The totient halves an even modulus at least, and takes an odd modulus above two to an even one. -/
private theorem height_totient_lt {m : ℕ} (hm : 2 < m) :
    Nat.log 2 m.totient + m.totient % 2 < Nat.log 2 m + m % 2 := by
  have heven := Nat.even_iff.mp (Nat.totient_even hm)
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨q, hq⟩ := he
    have hm' : m = 2 * q := by omega
    have hhalf : m.totient ≤ q := hm' ▸ totient_le_half q
    have hlog : Nat.log 2 m.totient ≤ Nat.log 2 q := Nat.log_monotone hhalf
    have hstep : Nat.log 2 m = Nat.log 2 q + 1 := by
      rw [show m = q * 2 by omega, Nat.log_mul_base (by decide) (by omega)]
    omega
  · have hlog : Nat.log 2 m.totient ≤ Nat.log 2 m := Nat.log_monotone (Nat.totient_le m)
    have hodd := Nat.odd_iff.mp ho
    omega

private theorem height_le_tower (n : ℕ) : n + 1 ≤ tower2 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 1 ≤ 2 ^ tower2 n
    exact (Nat.succ_le_succ ih).trans Nat.lt_two_pow_self

/-- The lifted-totient recurrence computes all stabilized residues. -/
theorem stable_residues :
    ∃ r : ℕ → ℕ, r 1 = 0 ∧
      (∀ m, 1 < m → r m = 2 ^ (m.totient + r m.totient) % m) ∧
      ∀ m, 0 < m → ∀ n, Nat.log 2 m + m % 2 ≤ n → tower2 n ≡ r m [MOD m] := by
  let step (m : ℕ) (prev : ∀ d : ℕ, d < m → ℕ) : ℕ :=
    if hm : 1 < m then 2 ^ (m.totient + prev m.totient (Nat.totient_lt m hm)) % m else 0
  let r : ℕ → ℕ := Nat.lt_wfRel.wf.fix step
  have unfold_r (m : ℕ) : r m = step m (fun d _ => r d) := WellFounded.fix_eq _ _ _
  have hstep (m : ℕ) (hm : 1 < m) : r m = 2 ^ (m.totient + r m.totient) % m := by
    rw [unfold_r m]
    simp only [step, dif_pos hm]
  refine ⟨r, ?_, hstep, ?_⟩
  · rw [unfold_r 1]
    simp only [step, lt_self_iff_false, dite_false]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm n hn
    by_cases hbig : 1 < m
    · have hlog : 1 ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ m by omega))
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hind : tower2 j ≡ r m.totient [MOD m.totient] := by
        by_cases htwo : m = 2
        · subst m
          rw [Nat.totient_two]
          exact Nat.modEq_one
        · apply ih m.totient (Nat.totient_lt m hbig) (Nat.totient_pos.mpr hm)
          have := height_totient_lt (show 2 < m by omega)
          omega
      have hlarge : Nat.log 2 m ≤ tower2 j :=
        (show Nat.log 2 m ≤ j + 1 by omega).trans (height_le_tower j)
      have hexp : tower2 j ≡ m.totient + r m.totient [MOD m.totient] :=
        hind.trans Nat.add_modEq_left.symm
      rw [hstep m hbig]
      exact (pow_congr_above_preperiod 2 m hm ((min_le_left _ _).trans hlarge)
        ((min_le_right _ _).trans (Nat.le_add_right _ _)) hexp).trans
        (Nat.mod_modEq _ _).symm
    · have hm1 : m = 1 := by omega
      subst m
      exact Nat.modEq_one

private theorem height_bound {m n : ℕ} (hm : 1 < m) (h : m ≤ 2 ^ n) :
    Nat.log 2 m + m % 2 ≤ n := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · have := Nat.log_lt_of_lt_pow (show m ≠ 0 by omega) hlt
    omega
  · cases n with
    | zero => simp at hm
    | succ n => rw [Nat.log_pow (by decide), pow_succ]; simp

/-- Height n determines every residue of the limiting tower modulo m ≤ 2^n. -/
theorem tower_stabilizes {m n j : ℕ} (hm : 0 < m) (hsize : m ≤ 2 ^ n) (hj : n ≤ j) :
    tower2 n ≡ tower2 j [MOD m] := by
  by_cases hbig : 1 < m
  · obtain ⟨r, -, -, hr⟩ := stable_residues
    have h := height_bound hbig hsize
    exact (hr m hm n h).trans (hr m hm j (h.trans hj)).symm
  · have hm1 : m = 1 := by omega
    subst m
    exact Nat.modEq_one

/-- Any sufficiently small divisor of a shifted tower is permanent from that height on. -/
theorem persist {d n : ℕ} (hd : 0 < d) (hsize : d ≤ 2 ^ n) (hdiv : d ∣ tower2 n + 3) :
    ∀ j ≥ n, d ∣ tower2 j + 3 := by
  intro j hj
  exact (((tower_stabilizes hd hsize hj).add_right 3).dvd_iff (dvd_refl d)).mp hdiv

/-- Once its least prime factor meets the cutoff, no smaller prime can appear later. -/
theorem least_factor_stabilizes {n j : ℕ} (h : (tower2 n + 3).minFac ≤ 2 ^ n) (hj : n ≤ j) :
    (tower2 j + 3).minFac = (tower2 n + 3).minFac := by
  have hp : (tower2 n + 3).minFac.Prime := Nat.minFac_prime (by omega)
  have hq : (tower2 j + 3).minFac.Prime := Nat.minFac_prime (by omega)
  have hle := Nat.minFac_le_of_dvd hp.two_le (persist hp.pos h (Nat.minFac_dvd _) j hj)
  apply le_antisymm hle
  have hcongr := (tower_stabilizes hq.pos (hle.trans h) hj).add_right 3
  exact Nat.minFac_le_of_dvd hq.two_le ((hcongr.dvd_iff (dvd_refl _)).mpr (Nat.minFac_dvd _))

/-- Characterization by a single finite least-prime-factor test. -/
theorem finite_certificate :
    (type_of% @OMA.S_mo_479419.main) ↔
      ∃ n : ℕ, (tower2 n + 3).minFac ≤ 2 ^ n := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp h
    let n := max k p
    have hmin := Nat.minFac_le_of_dvd hp.two_le (hk n (le_max_left _ _))
    exact ⟨n, hmin.trans ((le_max_right k p).trans (Nat.lt_two_pow_self.le : n ≤ 2 ^ n))⟩
  · rintro ⟨n, hn⟩
    let d := (tower2 n + 3).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    refine ⟨d, hd, eventually_atTop.mpr ⟨n, fun j hj => ?_⟩⟩
    change (tower2 n + 3).minFac ∣ tower2 j + 3
    rw [← least_factor_stabilizes hn hj]
    exact Nat.minFac_dvd _

/-- Arbitrarily tall shifted towers are composite. -/
def H1 : Prop := ∀ k : ℕ, ∃ n ≥ k, ¬ (tower2 n + 3).Prime

/-- Eventually each composite shift has a prime factor at most exponential in height. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  ¬ (tower2 n + 3).Prime → (tower2 n + 3).minFac ≤ 2 ^ n

/-- Any permanent prime forces both compositeness and bounded least factors in the tail. -/
theorem necessary (h : type_of% @OMA.S_mo_479419.main) : H1 ∧ H2 := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  have tail (n : ℕ) (hn : max k p ≤ n) :
      ¬ (tower2 n + 3).Prime ∧ (tower2 n + 3).minFac ≤ 2 ^ n := by
    have hmin := Nat.minFac_le_of_dvd hp.two_le (hk n (by omega))
    have hg := height_le_tower n
    exact ⟨(Nat.not_prime_iff_minFac_lt (by omega)).mpr (by omega),
      hmin.trans ((show p ≤ n by omega).trans Nat.lt_two_pow_self.le)⟩
  constructor
  · intro K
    exact ⟨max K (max k p), le_max_left _ _, (tail _ (le_max_right _ _)).1⟩
  · exact eventually_atTop.mpr ⟨max k p, fun n hn _ => (tail n hn).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_479419.main := by
  intro hcomp hbound
  obtain ⟨k, hk⟩ := eventually_atTop.mp hbound
  obtain ⟨n, hn, hcomposite⟩ := hcomp k
  exact finite_certificate.mpr ⟨n, hk n hn hcomposite⟩

end OMA.R_mo_479419_R1
