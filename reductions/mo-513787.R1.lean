import OMAStatements.S_mo_513787

/-!
# Consecutive sums of two squares from prime progressions

Two special cases of Dickson's conjecture suffice. For the consecutive-term
assertion we take a step divisible by four and by every prime up to the
length. At each unwanted offset we refine the starting residue by a fresh
prime square. This forces valuation exactly one at a prime congruent to
three modulo four. The desired offsets remain coprime to the growing
modulus, and the factorial step gives local admissibility at all other primes.
-/

namespace OMA.R_mo_513787_R1

open OMA.S_mo_513787

private theorem prime_mem {p : ℕ} (hp : p.Prime) (h : p ≡ 1 [MOD 4]) : p ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  change p % 4 = 1 at h
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨a, b, by exact_mod_cast hab.symm⟩

/-- Every member of the class q modulo q² has valuation exactly one at q. -/
private theorem excluded {q n : ℕ} (hp : q.Prime) (h3 : q % 4 = 3)
    (h : n ≡ q [MOD q ^ 2]) : n ∉ S := by
  have hq : q ∣ n := (h.dvd_iff (dvd_pow_self q (by decide : 2 ≠ 0))).2 dvd_rfl
  have hqq : ¬ q ^ 2 ∣ n := by
    intro hd
    have := (h.dvd_iff dvd_rfl).1 hd
    exact Nat.not_dvd_of_pos_of_lt hp.pos (by nlinarith [hp.two_le]) this
  have hn : n ≠ 0 := by rintro rfl; exact hqq (dvd_zero _)
  rintro ⟨x, y, hxy⟩
  have hnat : ∃ u v : ℕ, n = u ^ 2 + v ^ 2 := by
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    exact_mod_cast (show (n : ℤ) = (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 by
      simpa only [Int.natAbs_sq] using hxy)
  have he := Nat.eq_sq_add_sq_iff.mp hnat q (Nat.mem_primeFactors.mpr ⟨hp, hq, hn⟩) h3
  have hlo : 1 ≤ padicValNat q n :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hq)
  have hhi : ¬ 2 ≤ padicValNat q n :=
    fun hh => hqq ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mpr hh)
  obtain ⟨k, hk⟩ := he
  omega

/-- Sieve out the nonmultiples of d below any cutoff while keeping all
protected offsets coprime to the modulus. -/
private theorem sieve (l d : ℕ) (hd : 0 < d) (cut : ℕ) :
    ∃ m a : ℕ, 0 < m ∧ d ∣ m ∧ a ≡ 1 [MOD d] ∧
      (∀ i < l, (a + i * d).Coprime m) ∧
      ∀ x : ℕ, x ≡ a [MOD m] → ∀ j < cut, ¬ d ∣ j → x + j ∉ S := by
  induction cut with
  | zero =>
    exact ⟨d, 1, hd, dvd_rfl, Nat.ModEq.rfl,
      fun i _ => by simp [Nat.coprime_add_mul_right_left], by simp⟩
  | succ j ih =>
    obtain ⟨m, a, hm, hdm, ha, hcop, hgap⟩ := ih
    by_cases hj : d ∣ j
    · exact ⟨m, a, hm, hdm, ha, hcop, fun x hx k hk hnk =>
        hgap x hx k (by by_contra! h; exact hnk ((by omega : k = j) ▸ hj)) hnk⟩
    obtain ⟨q, hlarge, hprime, hthree⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (m + l * d + j) (q := 4) (a := 3)
        (by decide) (by decide)
    have hmprime := (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (by omega : m < q))).symm
    obtain ⟨b, hbm, hbq⟩ := Nat.chineseRemainder (hmprime.pow_right 2) a (q - j)
    have hjq : j ≤ q := by omega
    have hb : b + j ≡ q [MOD q ^ 2] := by
      simpa only [Nat.sub_add_cancel hjq] using hbq.add_right j
    have hqdiv : q ∣ q ^ 2 := dvd_pow_self q (by decide)
    refine ⟨m * q ^ 2, b, Nat.mul_pos hm (pow_pos hprime.pos _), hdm.trans (dvd_mul_right _ _),
      (hbm.of_dvd hdm).trans ha, ?_, ?_⟩
    · intro i hi
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨?_, Nat.Coprime.pow_right 2 ?_⟩
      · exact ((hbm.add_right (i * d)).gcd_eq).trans (hcop i hi)
      · apply Nat.Coprime.symm
        apply hprime.coprime_iff_not_dvd.mpr
        intro hdiv
        have hz : b + j ≡ 0 [MOD q] := (hb.of_dvd hqdiv).trans dvd_rfl.modEq_zero_nat
        have hsame := Nat.ModEq.add_left_cancel' b (hdiv.modEq_zero_nat.trans hz.symm)
        have hlt : i * d < q := lt_of_le_of_lt (Nat.mul_le_mul_right d hi.le) (by omega)
        have heq := hsame.eq_of_lt_of_lt hlt (by omega)
        exact hj (heq ▸ dvd_mul_left d i)
    · intro x hx k hk hnk
      by_cases heq : k = j
      · subst k
        exact excluded hprime hthree (((hx.of_dvd (dvd_mul_left _ _)).add_right j).trans hb)
      · exact hgap x ((hx.of_dvd (dvd_mul_right _ _)).trans hbm) k (by omega) hnk

/-- A small prime divides the step. At a larger prime not dividing the
modulus or the step, start at d, so the offsets become d, 2d, …, ld. -/
private theorem admissible {l d m a : ℕ} (hsmall : l.factorial ∣ d) (hdm : d ∣ m)
    (hc : ∀ i < l, (a + i * d).Coprime m) (p : ℕ) (hp : p.Prime) :
    ∃ x : ℕ, x ≡ a [MOD m] ∧ ∀ i < l, ¬ p ∣ x + i * d := by
  by_cases hpm : p ∣ m
  · exact ⟨a, Nat.ModEq.rfl, fun i hi =>
      hp.coprime_iff_not_dvd.mp ((hc i hi).of_dvd_right hpm).symm⟩
  have hpd : ¬ p ∣ d := fun h => hpm (h.trans hdm)
  have hpl : l < p := by
    by_contra! h
    exact hpd ((Nat.dvd_factorial hp.pos h).trans hsmall)
  obtain ⟨x, hxa, hxd⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpm).symm a d
  refine ⟨x, hxa, ?_⟩
  intro i hi hx
  have hprod := ((hxd.add_right (i * d)).dvd_iff dvd_rfl).1 hx
  rw [show d + i * d = (i + 1) * d by ring] at hprod
  exact (hp.dvd_mul.mp hprod).elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hpd

private theorem count_gap {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a < b) (ha : P a) (hg : ∀ z, a < z → z < b → ¬ P z) :
    Nat.count P b = Nat.count P a + 1 := by
  have hm := Nat.count_monotone P (show a + 1 ≤ b by omega)
  have he : Nat.count P b = Nat.count P (a + 1) := by
    apply le_antisymm _ hm
    by_contra! h
    obtain ⟨z, hz, hp⟩ := Nat.exists_of_count_lt_count h
    exact hg z hz.1 hz.2 hp
  exact he.trans (Nat.count_succ_eq_succ_count_iff.mpr ha)

private theorem consecutive {x l d : ℕ} (hd : 0 < d) (h0 : x ∈ S)
    (hon : ∀ i < l, x + i * d ∈ S)
    (hoff : ∀ j < l * d, ¬ d ∣ j → x + j ∉ S) :
    ∃ n : ℕ, ∀ i < l, s (n + i) = s n + i * d := by
  classical
  let n := Nat.count (· ∈ S) x
  have hs : s n = x := Nat.nth_count h0
  refine ⟨n, ?_⟩
  have count_at (i : ℕ) (hi : i < l) :
      Nat.count (· ∈ S) (x + i * d) = n + i := by
    induction i with
    | zero => simp [n]
    | succ i ih =>
      have step : Nat.count (· ∈ S) (x + (i + 1) * d) =
          Nat.count (· ∈ S) (x + i * d) + 1 := by
        apply count_gap (by simp [Nat.add_mul, hd]) (hon i (by omega))
        intro z hz hz' hzS
        let j := z - x
        have hzj : z = x + j := by dsimp [j]; omega
        have hj : j < l * d := by
          have := Nat.mul_le_mul_right d (show i + 1 ≤ l by omega)
          omega
        apply hoff j hj _ (hzj ▸ hzS)
        rintro ⟨k, hk⟩
        rw [mul_comm d k] at hk
        have h₁ : i * d < k * d := by omega
        have h₂ : k * d < (i + 1) * d := by omega
        have := Nat.lt_of_mul_lt_mul_right h₁
        have := Nat.lt_of_mul_lt_mul_right h₂
        omega
      rw [step, ih (by omega), Nat.add_assoc]
  intro i hi
  rw [hs, ← count_at i hi]
  exact Nat.nth_count (hon i hi)

/-- Dickson's conjecture for parallel forms whose constant terms are in
arithmetic progression, with the starting value in a prescribed residue class. -/
def H1 : Prop :=
  ∀ l d m a : ℕ, 0 < d → 0 < m →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, x ≡ a [MOD m] ∧ ∀ i < l, ¬ p ∣ x + i * d) →
    ∃ x : ℕ, x ≡ a [MOD m] ∧ ∀ i < l, (x + i * d).Prime

/-- The common-constant-term instance of Dickson for the forms
`1 + 4t, 1 + 8t, …, 1 + 4lt`. Their value at zero certifies admissibility. -/
def H2 : Prop :=
  ∀ l : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ i < l, (1 + 4 * (i + 1) * t).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_513787.main := by
  intro h1 h2
  constructor
  · intro l
    let L := l + 1
    let d := 4 * L.factorial
    have hd : 0 < d := Nat.mul_pos (by decide) (Nat.factorial_pos _)
    have h4 : 4 ∣ d := dvd_mul_right _ _
    obtain ⟨m, a, hm, hdm, ha, hc, hgap⟩ := sieve L d hd (L * d)
    obtain ⟨x, hx, hpr⟩ := h1 L d m a hd hm
      (admissible (dvd_mul_left _ _) hdm hc)
    have hon (i : ℕ) (hi : i < L) : x + i * d ∈ S := by
      apply prime_mem (hpr i hi)
      have hx4 := ((hx.of_dvd hdm).trans ha).of_dvd h4
      have hi4 : 4 ∣ i * d := h4.trans (dvd_mul_left _ _)
      simpa only [add_zero] using hx4.add hi4.modEq_zero_nat
    have hzero : x ∈ S := by simpa using hon 0 (Nat.zero_lt_succ l)
    obtain ⟨n, hn⟩ := consecutive hd hzero hon (hgap x hx)
    exact ⟨n, d, fun i hi => hn i (by dsimp [L]; omega)⟩
  · intro l
    obtain ⟨t, ht, hprime⟩ := h2 l
    refine ⟨4 * t, by omega, ?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨1, 0, by norm_num⟩
    | succ i =>
      have hpr := hprime i (by omega)
      rw [show 4 * (i + 1) * t = (i + 1) * (4 * t) by ring] at hpr
      apply prime_mem hpr
      have hdiv : 4 ∣ (i + 1) * (4 * t) :=
        (dvd_mul_right 4 t).trans (dvd_mul_left _ _)
      simpa only [add_zero] using hdiv.modEq_zero_nat.add_left 1

end OMA.R_mo_513787_R1
