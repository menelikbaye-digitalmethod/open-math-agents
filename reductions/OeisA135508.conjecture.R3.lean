import FormalConjectures.OEIS.«135508»
import Mathlib

/-!
A fourth-power deadline and two short prime factorizations.

The recurrence identities below follow the merged reduction R2. By strong
induction a smaller prime whose predecessor by two is nonprime contributes
its successor by two to the stock. An arithmetic-progression witness below
the fourth power of the least prime factor then handles every predecessor
with at least four prime factors counted with multiplicity. Two separate
witness problems cover the shorter factorizations below that threshold.
-/

namespace OMA.R_OeisA135508_conjecture_R3

open OeisA135508

lemma x_pos (n : ℕ) (hn : 1 ≤ n) : 0 < x n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      change 0 < 2 * x (n + 1) + Nat.lcm (x (n + 1)) (n + 2)
      omega

lemma x_succ_fact (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = x n * (2 + (n + 1) / Nat.gcd (x n) (n + 1)) := by
  cases n with
  | zero => omega
  | succ k =>
    change 2 * x (k + 1) + Nat.lcm (x (k + 1)) (k + 2) = _
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    ring

lemma a_eq_div_gcd (n : ℕ) (hn : 1 ≤ n) :
    a n = (n + 1) / Nat.gcd (x n) (n + 1) := by
  rw [a, if_neg (by omega), x_succ_fact n hn]
  simp [x_pos n hn]

lemma a_le (n : ℕ) (hn : 1 ≤ n) : a n ≤ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_le_self _ _

lemma x_dvd_succ (n : ℕ) (hn : 1 ≤ n) : x n ∣ x (n + 1) := by
  rw [x_succ_fact n hn]
  exact Nat.dvd_mul_right _ _

lemma prime_not_dvd_x_before {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (hsmall : n + 2 < p) : ¬ p ∣ x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [x, hp.not_dvd_one]
    · rw [x_succ_fact (k + 1) (by omega)]
      intro hd
      rcases hp.dvd_mul.mp hd with hleft | hright
      · exact ih (k + 1) (by omega) (by omega) (by omega) hleft
      · have hpos : 0 < (2 + (k + 2) / Nat.gcd (x (k + 1)) (k + 2) : ℕ) := by positivity
        have hle := Nat.div_le_self (k + 2) (Nat.gcd (x (k + 1)) (k + 2))
        exact Nat.not_dvd_of_pos_of_lt hpos (by omega) hright

lemma a_at_prime (p : ℕ) (hp : p.Prime) :
    a (p - 1) = if p ∣ x (p - 1) then 1 else p := by
  rw [a_eq_div_gcd _ (by have := hp.two_le; omega), Nat.sub_add_cancel hp.one_le]
  split_ifs with hd
  · rw [Nat.gcd_eq_right hd, Nat.div_self hp.pos]
  · have hc : Nat.Coprime (x (p - 1)) p := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [hc.gcd_eq_one, Nat.div_one]

lemma a_dvd (n : ℕ) (hn : 1 ≤ n) : a n ∣ n + 1 := by
  rw [a_eq_div_gcd n hn]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

lemma x_succ_mul_a (n : ℕ) (hn : 1 ≤ n) : x (n + 1) = x n * (a n + 2) := by
  rw [x_succ_fact n hn, a_eq_div_gcd n hn, Nat.add_comm 2]

lemma prime_dvd_x_at_next {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ p ∣ x (p - 2) := by
  have he : p - 1 = (p - 2) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exact h
    · have hb := a_le (p - 2) (by omega)
      have ha := a_dvd (p - 2) (by omega)
      have hupper : a (p - 2) + 2 < 2 * p := by omega
      have heq : a (p - 2) + 2 = p := by
        obtain ⟨k, hk⟩ := h
        have hkpos : 0 < k := by nlinarith
        have hkone : k = 1 := by nlinarith
        simpa only [hkone, Nat.mul_one] using hk
      have hane : a (p - 2) = p - 2 := by omega
      rw [hane] at ha
      have hh : p - 2 ∣ 1 := by
        have ha' : p - 2 ∣ (p - 2) + 1 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using ha
        exact (Nat.dvd_add_iff_right (dvd_refl (p - 2))).mpr ha'
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hh
      omega
  · exact Or.inl

lemma prime_dvd_x_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ x (p - 1) ↔ a (p - 3) = p - 2 := by
  rw [prime_dvd_x_at_next hp hp5]
  have he : p - 2 = (p - 3) + 1 := by omega
  rw [he, x_succ_mul_a _ (by omega), hp.dvd_mul]
  have hpre := prime_not_dvd_x_before hp (p - 3) (by omega) (by omega)
  rw [or_iff_right hpre]
  constructor
  · intro hd
    have hb := a_le (p - 3) (by omega)
    have hl := Nat.le_of_dvd (by omega : 0 < a (p - 3) + 2) hd
    omega
  · intro ha
    have heq : a (p - 3) + 2 = p := by omega
    rw [heq]

lemma prime_target_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    a (p - 1) = p ↔ a (p - 3) ≠ p - 2 := by
  constructor
  · intro ha heq
    have hd := (prime_dvd_x_iff hp hp5).mpr heq
    rw [a_at_prime p hp, if_pos hd] at ha
    omega
  · intro heq
    have hd : ¬ p ∣ x (p - 1) := fun hd => heq ((prime_dvd_x_iff hp hp5).mp hd)
    rw [a_at_prime p hp, if_neg hd]

lemma divides_later {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : d ∣ x m) :
    d ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hd
  | succ k hk ih => exact ih.trans (x_dvd_succ k (by omega))

lemma target_of_noncoprime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hnot : ¬ Nat.Coprime (x (p - 3)) (p - 2)) : a (p - 1) = p := by
  rw [prime_target_iff hp h5]
  intro ha
  apply hnot
  have hmul : a (p - 3) * Nat.gcd (x (p - 3)) ((p - 3) + 1) = (p - 3) + 1 := by
    rw [a_eq_div_gcd _ (by omega)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : (p - 3) + 1 = p - 2 := by omega
  rw [he, ha] at hmul
  change Nat.gcd (x (p - 3)) (p - 2) = 1
  nlinarith [Nat.zero_le (Nat.gcd (x (p - 3)) (p - 2))]

/-- Prime witnesses in the residue class that has a nonprime predecessor by two.
The exponent 3.99 reported by Naslund would give the bound for sufficiently
large prime moduli after combining the congruences modulo 3 and q. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q →
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ s < q^4 ∧ q ∣ s + 2

/-- In the short two-factor range, some factor has an earlier eligible prime witness. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ¬ m.Prime → (m + 2).Prime →
    m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

/-- The corresponding witness problem for three prime factors, with multiplicity. -/
def H3 : Prop :=
  ∀ m : ℕ, 5 ≤ m → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem main : H1 → H2 → H3 → type_of% @OeisA135508.conjecture := by
  intro quartic twoFactors threeFactors p
  induction p using Nat.strong_induction_on with
  | h p earlier =>
    intro hp hnot
    by_cases hp5 : 5 ≤ p
    · have hpne5 : p ≠ 5 := fun h => by subst p; exact hnot (by decide)
      have hpne6 : p ≠ 6 := fun h => by subst p; exact (by decide : ¬ Nat.Prime 6) hp
      have hp7 : 7 ≤ p := by omega
      let m := p - 2
      have hm5 : 5 ≤ m := by dsimp [m]; omega
      have hmplus : m + 2 = p := by dsimp [m]; omega
      have hmPrev : m - 1 = p - 3 := by dsimp [m]; omega
      have hmprime : (m + 2).Prime := hmplus.symm ▸ hp
      apply target_of_noncoprime hp hp5
      change ¬ Nat.Coprime (x (p - 3)) m
      rw [← hmPrev]
      intro coprime
      have exclude {q : ℕ} (hq : q.Prime) (hqm : q ∣ m) (hqx : q ∣ x (m - 1)) : False := by
        have hd := Nat.dvd_gcd hqx hqm
        rw [coprime.gcd_eq_one] at hd
        exact hq.not_dvd_one hd
      have exclude_witness {q s : ℕ} (hq : q.Prime) (hqm : q ∣ m)
          (hs : s.Prime) (hsm : s < m) (hsnot : ¬ (s - 2).Prime) (hqs : q ∣ s + 2) : False := by
        have hs2 := hs.two_le
        have ha := earlier s (by omega) hs hsnot
        have hsFactor := x_succ_mul_a (s - 1) (by omega)
        rw [Nat.sub_add_cancel hs.one_le, ha] at hsFactor
        have hsEntry : q ∣ x s := by
          rw [hsFactor]
          exact dvd_mul_of_dvd_right hqs _
        exact exclude hq hqm (divides_later (by omega) (by omega) hsEntry)
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq5 : 5 ≤ q := by
        by_contra! hsmall
        have hq2 := hq.two_le
        have hq4 : q ≠ 4 := fun he => by rw [he] at hq; exact (by decide : ¬ Nat.Prime 4) hq
        have h23 : q = 2 ∨ q = 3 := by omega
        apply exclude hq hqm
        apply divides_later (m := 4) (by decide) (by omega)
        rcases h23 with he | he <;> rw [he] <;> decide
      by_cases hlarge : q^4 ≤ m
      · obtain ⟨s, hs, hs5, hsmod, hsmall, hqs⟩ := quartic q hq hq5
        have hsnot : ¬ (s - 2).Prime := by
          intro ht
          have hd : 3 ∣ s - 2 := Nat.dvd_of_mod_eq_zero (by omega)
          have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ht).mp hd
          omega
        exact exclude_witness hq hqm hs (hsmall.trans_le hlarge) hsnot hqs
      · have hsmall : m < q^4 := Nat.lt_of_not_ge hlarge
        have hpow : q ^ m.primeFactorsList.length ≤ m := by
          calc
            q ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
              List.pow_card_le_prod _ _ fun t ht =>
                Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ht).two_le
                  (Nat.dvd_of_mem_primeFactorsList ht)
            _ = m := Nat.prod_primeFactorsList (by omega)
        have hlen : m.primeFactorsList.length < 4 := by
          by_contra! ht
          exact hlarge ((pow_le_pow_right₀ hq.one_le ht).trans hpow)
        by_cases htwo : m.primeFactorsList.length ≤ 2
        · obtain ⟨d, s, hd, hdm, hs, hsm, hsnot, hds⟩ :=
            twoFactors m hm5 hnot hmprime htwo hsmall
          exact exclude_witness hd hdm hs hsm hsnot hds
        · obtain ⟨d, s, hd, hdm, hs, hsm, hsnot, hds⟩ :=
            threeFactors m hm5 hmprime (by omega) hsmall
          exact exclude_witness hd hdm hs hsm hsnot hds
    · have hpne4 : p ≠ 4 := fun h => by subst p; exact (by decide : ¬ Nat.Prime 4) hp
      have h : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases h with rfl | rfl <;> decide

end OMA.R_OeisA135508_conjecture_R3
