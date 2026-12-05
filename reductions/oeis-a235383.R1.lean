import OMAStatements.S_oeis_a235383

-- Reduction oeis-a235383.R1 of A235383: Fibonacci numbers that are the product of other Fibonacci numbers.
-- Credit: @jagraj28
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `π(k)` for the Pisano period `OMA.S_oeis_a235383.pisano k`. Everything except the absence
of Wall-Sun-Sun primes is reduced to two classical theorems of Wall; the rest is proved here.

* Groundwork, proved here. For `k ≥ 1` the set of `t` with `F(t) ≡ 0` and `F(t + 1) ≡ 1 (mod k)`
  is exactly the set of multiples of `π(k)`, and `π(k) > 0`. A period exists because the step
  `(a, b) ↦ (b, a + b)` is a permutation of `ZMod k × ZMod k`, so it has finite order; the set is
  closed under sums and differences by `Nat.fib_add`. Consequences: `a ∣ b` gives `π(a) ∣ π(b)`,
  and for coprime `a, b` we get `π(a b) ∣ lcm (π(a), π(b)) ∣ π(a) π(b)`.
* Small values by a bounded kernel check: `π(2) = 3`, `π(3) = 8`, `π(5) = 20`,
  `π(6) = π(12) = π(24) = π(36) = π(144) = 24`.
* With H1 and H2, `π(q ^ (n + 1)) = q ^ n π(q)` for every prime `q`. With H3, a prime `p ≥ 5`
  never divides `π(m)` when every prime factor of `m` is below `p` (induction over the coprime
  factorization: for a prime `q < p`, `p ∤ q - 1`, and `p ∣ 2 (q + 1)` would force `p = q + 1`).
* If `π(k ^ 2) = π(k)` and `P ≥ 5` is the largest prime factor of `k = P ^ (e + 1) m`, then
  `P ^ e π(P) P ^ (e + 1) = π(P ^ (2 e + 2))` divides `π(k) ∣ P ^ e π(P) π(m)`, so `P ∣ π(m)`,
  which is impossible. So `k = 2 ^ a 3 ^ b`, and comparing powers of 2 and 3 in
  `π(2 ^ a) = 3 · 2 ^ (a - 1)`, `π(3 ^ b) = 8 · 3 ^ (b - 1)` leaves `k = 6`, `12` or `24`;
  `24` fails since `π(64) = 96` does not divide `π(24) = 24`. Conversely
  `π(36) = π(6)` and `π(144) = π(12)`.

Hypotheses:
* H1 (open): there is no Wall-Sun-Sun prime, i.e. `π(p ^ 2) ≠ π(p)` for every prime `p`. The
  target statement implies H1 (take `k = p`), so H1 is exactly the open content of the problem.
* H2 (Wall 1960, Theorem 5): if `π(p ^ 2) ≠ π(p)` then `π(p ^ e) = p ^ (e - 1) π(p)` for `e ≥ 1`.
* H3 (Wall 1960): for primes `p ≠ 2, 5`, `π(p) ∣ p - 1` (when `p ≡ ±1 mod 5`) or
  `π(p) ∣ 2 (p + 1)` (when `p ≡ ±2 mod 5`).
-/

namespace OMA.R_oeis_a235383_R1

/-- H1 (open: no Wall-Sun-Sun primes). For every prime `p`, the Pisano period of `p ^ 2` differs
from that of `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → OMA.S_oeis_a235383.pisano (p ^ 2) ≠ OMA.S_oeis_a235383.pisano p

/-- H2 (known, Wall 1960). If `π(p ^ 2) ≠ π(p)` for a prime `p`, then `π(p ^ e) = p ^ (e - 1) π(p)`
for every `e ≥ 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → OMA.S_oeis_a235383.pisano (p ^ 2) ≠ OMA.S_oeis_a235383.pisano p →
    ∀ e : ℕ, 1 ≤ e → OMA.S_oeis_a235383.pisano (p ^ e) = p ^ (e - 1) * OMA.S_oeis_a235383.pisano p

/-- H3 (known, Wall 1960). For a prime `p ≠ 2, 5`, `π(p)` divides `p - 1` or `2 (p + 1)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    OMA.S_oeis_a235383.pisano p ∣ p - 1 ∨ OMA.S_oeis_a235383.pisano p ∣ 2 * (p + 1)

open OMA.S_oeis_a235383

lemma isPer_iff (k t : ℕ) : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k]) ↔ Nat.fib t % k = 0 ∧ Nat.fib (t + 1) % k = 1 % k := by
  simp [Nat.ModEq]

lemma isPer_zero (k : ℕ) : (Nat.fib 0 ≡ 0 [MOD k] ∧ Nat.fib (0 + 1) ≡ 1 [MOD k]) := by
  simp [Nat.ModEq.refl]

lemma isPer_shift {k t : ℕ} (h : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k])) (n : ℕ) : Nat.fib (n + t) ≡ Nat.fib n [MOD k] := by
  cases n with
  | zero => simpa using h.1
  | succ m =>
    have e : m + 1 + t = m + t + 1 := by ring
    rw [e, Nat.fib_add]
    have h1 := (h.1.mul_left (Nat.fib m)).add (h.2.mul_left (Nat.fib (m + 1)))
    simpa using h1

lemma isPer_add {k s t : ℕ} (hs : (Nat.fib s ≡ 0 [MOD k] ∧ Nat.fib (s + 1) ≡ 1 [MOD k])) (ht : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k])) : (Nat.fib (s + t) ≡ 0 [MOD k] ∧ Nat.fib ((s + t) + 1) ≡ 1 [MOD k]) := by
  refine ⟨(isPer_shift ht s).trans hs.1, ?_⟩
  have e : s + t + 1 = (s + 1) + t := by ring
  rw [e]
  exact (isPer_shift ht (s + 1)).trans hs.2

lemma isPer_sub {k s t : ℕ} (hs : (Nat.fib s ≡ 0 [MOD k] ∧ Nat.fib (s + 1) ≡ 1 [MOD k])) (ht : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k])) (hst : s ≤ t) :
    (Nat.fib (t - s) ≡ 0 [MOD k] ∧ Nat.fib ((t - s) + 1) ≡ 1 [MOD k]) := by
  refine ⟨?_, ?_⟩
  · have := isPer_shift hs (t - s)
    rw [Nat.sub_add_cancel hst] at this
    exact this.symm.trans ht.1
  · have := isPer_shift hs (t - s + 1)
    rw [show t - s + 1 + s = t + 1 by omega] at this
    exact this.symm.trans ht.2

lemma isPer_mul {k t : ℕ} (ht : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k])) (q : ℕ) : (Nat.fib (t * q) ≡ 0 [MOD k] ∧ Nat.fib ((t * q) + 1) ≡ 1 [MOD k]) := by
  induction q with
  | zero => simpa using isPer_zero k
  | succ q ih => rw [Nat.mul_succ]; exact isPer_add ih ht

/-- The Fibonacci step `(a, b) ↦ (b, a + b)` is a permutation of pairs modulo `k`. -/
lemma exists_fibPerm (k : ℕ) :
    ∃ σ : Equiv.Perm (ZMod k × ZMod k), ∀ x, σ x = (x.2, x.1 + x.2) :=
  ⟨{ toFun := fun x => (x.2, x.1 + x.2)
     invFun := fun x => (x.2 - x.1, x.1)
     left_inv := fun x => by simp
     right_inv := fun x => by simp }, fun _ => rfl⟩

lemma fibPerm_pow {k : ℕ} {σ : Equiv.Perm (ZMod k × ZMod k)} (hσ : ∀ x, σ x = (x.2, x.1 + x.2))
    (n : ℕ) : (σ ^ n) (0, 1) = ((Nat.fib n : ZMod k), (Nat.fib (n + 1) : ZMod k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ]
    simp [Nat.fib_add_two]

lemma exists_isPer {k : ℕ} (hk : 1 ≤ k) : ∃ t, 0 < t ∧ (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k]) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_fibPerm k
  refine ⟨orderOf σ, orderOf_pos _, ?_⟩
  have h := fibPerm_pow hσ (orderOf σ)
  rw [pow_orderOf_eq_one] at h
  simp only [Equiv.Perm.coe_one, id, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]; simpa using h1.symm
  · rw [← ZMod.natCast_eq_natCast_iff]; simpa using h2.symm

lemma pisano_spec {k : ℕ} (hk : 1 ≤ k) : 0 < pisano k ∧ (Nat.fib (pisano k) ≡ 0 [MOD k] ∧ Nat.fib ((pisano k) + 1) ≡ 1 [MOD k]) := by
  obtain ⟨t, ht0, ht⟩ := exists_isPer hk
  have hne : ({t : ℕ | 0 < t ∧ Nat.fib t % k = 0 ∧ Nat.fib (t + 1) % k = 1 % k}).Nonempty :=
    ⟨t, ht0, (isPer_iff k t).1 ht⟩
  have := Nat.sInf_mem hne
  exact ⟨this.1, (isPer_iff k _).2 this.2⟩

lemma pisano_dvd_iff {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : pisano k ∣ t ↔ (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k]) := by
  obtain ⟨hpos, hper⟩ := pisano_spec hk
  constructor
  · rintro ⟨q, rfl⟩; exact isPer_mul hper q
  · intro ht
    have hr : (Nat.fib (t % pisano k) ≡ 0 [MOD k] ∧ Nat.fib ((t % pisano k) + 1) ≡ 1 [MOD k]) := by
      have h1 := isPer_sub (isPer_mul hper (t / pisano k)) ht (Nat.mul_div_le t _)
      rwa [← Nat.mod_eq_sub_mul_div] at h1
    by_contra hnd
    have hr0 : 0 < t % pisano k := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have : pisano k ≤ t % pisano k :=
      Nat.sInf_le ⟨hr0, (isPer_iff k _).1 hr⟩
    exact absurd (Nat.mod_lt t hpos) (not_lt.2 this)

lemma pisano_pos {k : ℕ} (hk : 1 ≤ k) : 0 < pisano k := (pisano_spec hk).1

lemma pisano_dvd_of_dvd {a b : ℕ} (hb : 1 ≤ b) (hab : a ∣ b) : pisano a ∣ pisano b := by
  have ha : 1 ≤ a := Nat.pos_of_dvd_of_pos hab hb
  have h := (pisano_spec hb).2
  rw [pisano_dvd_iff ha]
  exact ⟨Nat.ModEq.of_dvd hab h.1, Nat.ModEq.of_dvd hab h.2⟩

lemma pisano_mul_dvd_lcm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    pisano (a * b) ∣ Nat.lcm (pisano a) (pisano b) := by
  have hA := (pisano_dvd_iff ha _).1 (Nat.dvd_lcm_left (pisano a) (pisano b))
  have hB := (pisano_dvd_iff hb _).1 (Nat.dvd_lcm_right (pisano a) (pisano b))
  rw [pisano_dvd_iff (Nat.mul_pos ha hb)]
  exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨hA.1, hB.1⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨hA.2, hB.2⟩⟩

lemma pisano_mul_dvd_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    pisano (a * b) ∣ pisano a * pisano b :=
  (pisano_mul_dvd_lcm ha hb hab).trans (Nat.lcm_dvd_mul _ _)

lemma pisano_eq_of {k t : ℕ} (hk : 1 ≤ k) (ht : 0 < t) (hper : (Nat.fib t ≡ 0 [MOD k] ∧ Nat.fib (t + 1) ≡ 1 [MOD k]))
    (hmin : ∀ s, 0 < s → s < t → ¬ (Nat.fib s ≡ 0 [MOD k] ∧ Nat.fib (s + 1) ≡ 1 [MOD k])) : pisano k = t := by
  obtain ⟨hpos, hp⟩ := pisano_spec hk
  have h1 : pisano k ≤ t := Nat.sInf_le ⟨ht, (isPer_iff k t).1 hper⟩
  by_contra hne
  exact hmin _ hpos (lt_of_le_of_ne h1 hne) hp


lemma small_check {k t : ℕ} (hk : 1 ≤ k) (ht : 0 < t)
    (h : (Nat.fib t % k = 0 ∧ Nat.fib (t + 1) % k = 1 % k) ∧
      ∀ s < t, 0 < s → ¬ (Nat.fib s % k = 0 ∧ Nat.fib (s + 1) % k = 1 % k)) :
    pisano k = t :=
  pisano_eq_of hk ht ((isPer_iff k t).2 h.1)
    (fun s hs hst hp => h.2 s hst hs ((isPer_iff k s).1 hp))

lemma pisano_two : pisano 2 = 3 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_three : pisano 3 = 8 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_five : pisano 5 = 20 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_six : pisano 6 = 24 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_twelve : pisano 12 = 24 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_24 : pisano 24 = 24 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_36 : pisano 36 = 24 := small_check (by norm_num) (by norm_num) (by decide)
lemma pisano_144 : pisano 144 = 24 := small_check (by norm_num) (by norm_num) (by decide)

lemma pisano_one : pisano 1 = 1 := small_check (by norm_num) (by norm_num) (by decide)

lemma pisano_pow (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    pisano (p ^ (e + 1)) = p ^ e * pisano p := by
  simpa using h2 p hp (h1 p hp) (e + 1) (by omega)

lemma not_dvd_pisano (h1 : H1) (h2 : H2) (h3 : H3) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ m, (∀ q, q.Prime → q ∣ m → q < p) → ¬ p ∣ pisano m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow q n hq hn =>
    intro hlt hdvd
    have hqp : q < p := hlt q hq (dvd_pow_self q hn.ne')
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [pisano_pow h1 h2 hq n'] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)
      omega
    · by_cases hq2 : q = 2
      · subst hq2
        rw [pisano_two] at h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      by_cases hq5 : q = 5
      · subst hq5
        rw [pisano_five, show (20 : ℕ) = 4 * 5 by norm_num] at h
        rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
        · have := Nat.le_of_dvd (by norm_num) h'
          omega
        · have := Nat.le_of_dvd (by norm_num) h'
          omega
      have hq3 := hq.two_le
      rcases h3 q hq hq2 hq5 with h' | h'
      · have := Nat.le_of_dvd (by omega) (h.trans h')
        omega
      · rcases (Nat.Prime.dvd_mul hp).1 (h.trans h') with h'' | h''
        · have := Nat.le_of_dvd (by norm_num) h''
          omega
        · have hle := Nat.le_of_dvd (by omega) h''
          rcases hq.eq_two_or_odd' with h4 | ⟨r, hr⟩
          · exact hq2 h4
          rcases hp.eq_two_or_odd' with h5 | ⟨s, hs⟩
          · omega
          omega
  | zero => intro hlt _; exact absurd (hlt p hp (dvd_zero p)) (lt_irrefl p)
  | one => intro _ h; rw [pisano_one] at h; exact hp.one_lt.ne' (Nat.dvd_one.1 h)
  | coprime a b ha hb hab iha ihb =>
    intro hlt hdvd
    have := pisano_mul_dvd_mul (by omega) (by omega) hab
    rcases (Nat.Prime.dvd_mul hp).1 (hdvd.trans this) with h | h
    · exact iha (fun q hq hqa => hlt q hq (hqa.trans (dvd_mul_right a b))) h
    · exact ihb (fun q hq hqb => hlt q hq (hqb.trans (dvd_mul_left b a))) h

lemma primes_le_three (h1 : H1) (h2 : H2) (h3 : H3) {k : ℕ} (hk : 2 ≤ k)
    (heq : pisano (k ^ 2) = pisano k) : ∀ q, q.Prime → q ∣ k → q ≤ 3 := by
  by_contra hcon
  push Not at hcon
  have hk0 : k ≠ 0 := by omega
  have hne : k.primeFactors.Nonempty := by
    obtain ⟨q, hq, hqk, _⟩ := hcon
    exact ⟨q, Nat.mem_primeFactors.2 ⟨hq, hqk, hk0⟩⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = k.primeFactors.max' hne := ⟨_, rfl⟩
  have hPmem : P ∈ k.primeFactors := hPdef ▸ k.primeFactors.max'_mem hne
  have hPmax : ∀ q, q.Prime → q ∣ k → q ≤ P := fun q hq hqk =>
    hPdef ▸ k.primeFactors.le_max' q (Nat.mem_primeFactors.2 ⟨hq, hqk, hk0⟩)
  obtain ⟨hPp, hPk, -⟩ := Nat.mem_primeFactors.1 hPmem
  have hP5 : 5 ≤ P := by
    obtain ⟨q, hq, hqk, hq3⟩ := hcon
    have := hPmax q hq hqk
    have : P ≠ 4 := by
      rintro rfl
      norm_num at hPp
    omega
  have he : 0 < k.factorization P := hPp.factorization_pos_of_dvd hk0 hPk
  obtain ⟨e, he'⟩ : ∃ e, k.factorization P = e + 1 := ⟨k.factorization P - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k / P ^ k.factorization P := ⟨_, rfl⟩
  have hkm : P ^ (e + 1) * m = k := by
    rw [← he', hm]
    exact Nat.ordProj_mul_ordCompl_eq_self k P
  have hcop : Nat.Coprime (P ^ (e + 1)) m := by
    rw [hm]
    exact (Nat.coprime_ordCompl hPp hk0).pow_left _
  have hPm : ¬ P ∣ m := hm ▸ Nat.not_dvd_ordCompl hPp hk0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hkm
      omega
    · exact h
  have hlt : ∀ q, q.Prime → q ∣ m → q < P := by
    intro q hq hqm
    have hqk : q ∣ k := hqm.trans (Dvd.intro_left _ hkm)
    have hle := hPmax q hq hqk
    have hne : q ≠ P := by
      rintro rfl
      exact hPm hqm
    omega
  have hnd := not_dvd_pisano h1 h2 h3 hPp hP5 m hlt
  have hA : pisano (P ^ (2 * e + 2)) ∣ pisano (k ^ 2) :=
    pisano_dvd_of_dvd (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 hk0)) ⟨m ^ 2, by rw [← hkm]; ring⟩
  have hA2 : pisano (P ^ (2 * e + 2)) = P ^ e * pisano P * P ^ (e + 1) := by
    rw [show 2 * e + 2 = (2 * e + 1) + 1 by ring, pisano_pow h1 h2 hPp]
    ring
  have hB : pisano k ∣ P ^ e * pisano P * pisano m := by
    have := pisano_mul_dvd_mul (Nat.one_le_pow _ _ hPp.pos) hm1 hcop
    rwa [hkm, pisano_pow h1 h2 hPp] at this
  rw [hA2, heq] at hA
  have hpos : P ^ e * pisano P ≠ 0 :=
    (Nat.mul_pos (pow_pos hPp.pos e) (pisano_pos hPp.one_lt.le)).ne'
  have key := (mul_dvd_mul_iff_left hpos).1 (hA.trans hB)
  exact hnd ((dvd_pow_self P (Nat.succ_ne_zero e)).trans key)

lemma forward (h1 : H1) (h2 : H2) (h3 : H3) {k : ℕ} (hk : 2 ≤ k)
    (heq : pisano (k ^ 2) = pisano k) : k = 6 ∨ k = 12 := by
  have h23 := primes_le_three h1 h2 h3 hk heq
  have hk0 : k ≠ 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = k / 2 ^ k.factorization 2 := ⟨_, rfl⟩
  have hkm : 2 ^ k.factorization 2 * m = k := by
    rw [hm]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hkm
    omega
  have hm3 : m = 3 ^ m.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd (p := 3) hm0 (@fun d hd hdm => by
    have hdk : d ∣ k := hdm.trans (Dvd.intro_left _ hkm)
    have h2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hk0 (hm ▸ hdm)
    have := h23 d hd hdk
    have := hd.two_le
    omega)
  clear hm
  generalize k.factorization 2 = a at hkm
  generalize m.primeFactorsList.length = b at hm3
  subst hm3
  subst hkm
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by norm_num)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; norm_num at hk
      · omega⟩
    rw [pow_zero, mul_one, ← pow_mul, show (a' + 1) * 2 = (2 * a' + 1) + 1 by ring,
      pisano_pow h1 h2 Nat.prime_two, pisano_pow h1 h2 Nat.prime_two, pisano_two] at heq
    have := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (by norm_num) heq)
    omega
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exfalso
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [pow_zero, one_mul, ← pow_mul, show (b' + 1) * 2 = (2 * b' + 1) + 1 by ring,
      pisano_pow h1 h2 Nat.prime_three, pisano_pow h1 h2 Nat.prime_three, pisano_three] at heq
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 3)
      (Nat.eq_of_mul_eq_mul_right (by norm_num) heq)
    omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hsq : (2 ^ (a' + 1) * 3 ^ (b' + 1)) ^ 2 = 2 ^ (2 * a' + 2) * 3 ^ (2 * b' + 2) := by ring
  have hpos : 1 ≤ (2 ^ (a' + 1) * 3 ^ (b' + 1)) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA : pisano (2 ^ (2 * a' + 2)) ∣ pisano (2 ^ (a' + 1) * 3 ^ (b' + 1)) := by
    rw [← heq]
    exact pisano_dvd_of_dvd hpos ⟨3 ^ (2 * b' + 2), hsq⟩
  have hB : pisano (3 ^ (2 * b' + 2)) ∣ pisano (2 ^ (a' + 1) * 3 ^ (b' + 1)) := by
    rw [← heq]
    exact pisano_dvd_of_dvd hpos ⟨2 ^ (2 * a' + 2), by rw [hsq]; ring⟩
  have hC := pisano_mul_dvd_mul (Nat.one_le_two_pow) (Nat.one_le_pow _ _ (by norm_num)) hcop
  rw [pisano_pow h1 h2 Nat.prime_two, pisano_pow h1 h2 Nat.prime_three, pisano_two,
    pisano_three] at hC
  have hprod : 2 ^ a' * 3 * (3 ^ b' * 8) = 2 ^ (a' + 3) * 3 ^ (b' + 1) := by ring
  rw [hprod] at hC
  have hb' : b' = 0 := by
    rw [show 2 * b' + 2 = (2 * b' + 1) + 1 by ring, pisano_pow h1 h2 Nat.prime_three] at hB
    have h3d : 3 ^ (2 * b' + 1) ∣ 2 ^ (a' + 3) * 3 ^ (b' + 1) :=
      (dvd_mul_right _ _).trans (hB.trans hC)
    have hc : Nat.Coprime (3 ^ (2 * b' + 1)) (2 ^ (a' + 3)) := Nat.Coprime.pow _ _ (by norm_num)
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).1
      (hc.dvd_of_dvd_mul_left h3d)
    omega
  have ha' : a' ≤ 2 := by
    rw [show 2 * a' + 2 = (2 * a' + 1) + 1 by ring, pisano_pow h1 h2 Nat.prime_two] at hA
    have h2d : 2 ^ (2 * a' + 1) ∣ 2 ^ (a' + 3) * 3 ^ (b' + 1) :=
      (dvd_mul_right _ _).trans (hA.trans hC)
    have hc : Nat.Coprime (2 ^ (2 * a' + 1)) (3 ^ (b' + 1)) := Nat.Coprime.pow _ _ (by norm_num)
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1
      (hc.dvd_of_dvd_mul_right h2d)
    omega
  subst hb'
  interval_cases a'
  · norm_num
  · norm_num
  · exfalso
    rw [pisano_pow h1 h2 Nat.prime_two, pisano_two] at hA
    norm_num at hA
    rw [pisano_24] at hA
    norm_num at hA

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a235383.main := by
  intro h1 h2 h3 k hk
  constructor
  · exact forward h1 h2 h3 hk
  · rintro (rfl | rfl)
    · rw [show (6 : ℕ) ^ 2 = 36 by norm_num, pisano_36, pisano_six]
    · rw [show (12 : ℕ) ^ 2 = 144 by norm_num, pisano_144, pisano_twelve]


end OMA.R_oeis_a235383_R1
