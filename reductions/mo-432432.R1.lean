import OMAStatements.S_mo_432432
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction `mo-432432.R1` of "Can `z^3 + 1` be powerful for `z ∉ {-1, 0, 2, 23}`?" (MO 432432)

Credit: @mwiederrecht

We prove unconditionally in Lean:
1. The reverse direction (`z ∈ {-1, 0, 2, 23}` all yield powerful `z^3 + 1`:
   `0`, `1`, `3^2`, `2^3 * 3^2 * 13^2`).
2. The structure theorem for positive powerful integers: every powerful `n > 0`
   can be written as `a^2 * b^3` with `a > 0`, `b > 0`, and `Squarefree b`.
3. The exact order-3 theorem in `(ZMod p)ˣ`: every prime `p ≠ 3` dividing
   `z^2 - z + 1` satisfies `p % 6 = 1`.
4. Complete factorization and 3-adic analysis of `z^3 + 1 = (z + 1) * (z^2 - z + 1)`:
   - **Branch 1 (`¬ 3 ∣ z + 1`):** `gcd(z + 1, z^2 - z + 1) = 1`, both `|z + 1|` and
     `z^2 - z + 1` are positive powerful integers coprime to 3. Moreover, we prove
     unconditionally that `z^2 - z + 1 = u^2` (`v = 1`) forces `z ∈ {0, 1}`, eliminating
     `z = 1` (since `z + 1 = 2` is not powerful) and proving `v ≥ 7` (all prime factors
     of `u * v` are `≡ 1 (mod 6)`) and `|z + 1| ≥ 4` for every solution `z ≠ 0`.
   - **Branch 2 (`3 ∣ z + 1`, `z = 3 * k - 1`):** `z^3 + 1 = 9 * k * (3 * k^2 - 3 * k + 1)`
     with `gcd(k, 3 * k^2 - 3 * k + 1) = 1` and `3 ∤ (3 * k^2 - 3 * k + 1)`. Thus `k` is
     powerful away from `3` and `3 * k^2 - 3 * k + 1 = u^2 * v^3` with `Squarefree v` and
     every prime factor of `u * v` satisfying `p % 6 = 1`. We eliminate `k ∈ {0, 1}`
     (`z ∈ {-1, 2}`) and split into the centered-hexagonal square Pell family `v = 1`
     (`H2`) versus the non-square cube-part regime `v ≥ 7` (`H3`).

Each hypothesis `H1`, `H2`, `H3` is logically equivalent to a disjoint slice of
`OMA.S_mo_432432.main` (`main ↔ H1 ∧ H2 ∧ H3`), with zero over-strengthening.
-/

namespace OMA.R_mo_432432_R1

/-- Branch 1 (coprime-to-3 powerful pair, `v ≥ 7`): no integer `z` with `¬ (3 : ℤ) ∣ z + 1`
    has both `|z + 1| = a^2 * b^3 ≥ 4` and `z^2 - z + 1 = u^2 * v^3` with `Squarefree b`,
    `Squarefree v`, `7 ≤ v`, and all prime factors of `u * v` congruent to `1 (mod 6)`. -/
def H1 : Prop :=
  ∀ z : ℤ, ¬ ((3 : ℤ) ∣ z + 1) →
    ¬ (∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 7 ≤ v ∧
      Squarefree b ∧ Squarefree v ∧
      4 ≤ a ^ 2 * b ^ 3 ∧
      (∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1) ∧
      (z + 1 = (a : ℤ) ^ 2 * (b : ℤ) ^ 3 ∨ z + 1 = -((a : ℤ) ^ 2 * (b : ℤ) ^ 3)) ∧
      z ^ 2 - z + 1 = (u : ℤ) ^ 2 * (v : ℤ) ^ 3)

/-- Branch 2a (centered-hexagonal square Pell family `v = 1`): in the Pell equation
    `3 * k^2 - 3 * k + 1 = u^2`, the only solutions `k` whose prime-to-3 part is powerful
    are `k = 0` (`z = -1`), `k = 1` (`z = 2`), and `k = 8` (`z = 23`). -/
def H2 : Prop :=
  ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ 8 →
    (∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ k → (p : ℤ) ^ 2 ∣ k) →
    ¬ (∃ u : ℕ, 3 * k ^ 2 - 3 * k + 1 = (u : ℤ) ^ 2)

/-- Branch 2b (divisible-by-3 non-square regime `v ≥ 7`): no nonzero integer `k` powerful
    away from `3` satisfies `3 * k^2 - 3 * k + 1 = u^2 * v^3` with `7 ≤ v`, `Squarefree v`,
    and all prime factors of `u * v` congruent to `1 (mod 6)`. -/
def H3 : Prop :=
  ∀ k : ℤ, k ≠ 0 →
    (∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ k → (p : ℤ) ^ 2 ∣ k) →
    ¬ (∃ u v : ℕ, 0 < u ∧ 7 ≤ v ∧ Squarefree v ∧
      (∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1) ∧
      3 * k ^ 2 - 3 * k + 1 = (u : ℤ) ^ 2 * (v : ℤ) ^ 3)

/-! ### Part 1: Reverse direction (`z ∈ {-1, 0, 2, 23}`) -/

lemma powerful_of_mem_known (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1 := by
  intro p hp hdvd
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num at hdvd
    have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    exact absurd (Nat.le_of_dvd (by decide) h1) (not_le.mpr hp.one_lt)
  · have h9 : p ∣ 9 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 by simpa using h9)
    have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one
    subst hp3
    norm_num
  · have h12168 : p ∣ 2 ^ 3 * 3 ^ 2 * 13 ^ 2 :=
      Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    have hcases : p ∣ 2 ^ 3 ∨ p ∣ 3 ^ 2 ∨ p ∣ 13 ^ 2 := by
      rcases hp.dvd_mul.mp h12168 with h12 | h13
      · rcases hp.dvd_mul.mp h12 with h2 | h3
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h13)
    rcases hcases with h2 | h3 | h13
    · have hp2 : p = 2 :=
        (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one
      subst hp2; norm_num
    · have hp3 : p = 3 :=
        (Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
      subst hp3; norm_num
    · have hprime13 : Nat.Prime 13 := by decide
      have hp13 : p = 13 :=
        (Nat.dvd_prime hprime13).mp (hp.dvd_of_dvd_pow h13) |>.resolve_left hp.ne_one
      subst hp13; norm_num

/-! ### Part 2: Structure theorem for positive powerful natural numbers -/

lemma powerful_nat_eq_sq_mul_cube (n : ℕ) (hn : 0 < n)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, 1, by omega, by omega, squarefree_one, by ring⟩
    · set p := n.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp2n : p ^ 2 ∣ n := hpow p hp hpn
      set m := n / p ^ 2 with hm_def
      have hnm : n = p ^ 2 * m := (Nat.mul_div_cancel' hp2n).symm
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
      have hm_lt : m < n := by
        have hp2_gt : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        nlinarith
      by_cases hpm : p ∣ m ∧ ¬ p ^ 2 ∣ m
      · set m' := m / p with hm'_def
        have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm.1).symm
        have hnm' : n = p ^ 3 * m' := by rw [hnm, hmm']; ring
        have hm'_pos : 0 < m' :=
          Nat.pos_of_ne_zero fun hm'0 => by rw [hm'0, mul_zero] at hmm'; omega
        have hm'_lt : m' < n := by
          have hp3_gt : 1 < p ^ 3 := by
            have := hp.two_le
            nlinarith
          nlinarith
        have hnotpm' : ¬ p ∣ m' := by
          intro hd
          apply hpm.2
          rcases hd with ⟨t, ht⟩
          exact ⟨t, by rw [hmm', ht]; ring⟩
        have hm'_pow : ∀ q : ℕ, q.Prime → q ∣ m' → q ^ 2 ∣ m' := by
          intro q hq hqm'
          have hqp : q ≠ p := fun h => hnotpm' (h ▸ hqm')
          have hqn : q ∣ n := dvd_trans hqm' ⟨p ^ 3, by rw [hnm']; ring⟩
          have hq2n : q ^ 2 ∣ p ^ 3 * m' := by rw [← hnm']; exact hpow q hq hqn
          have hcop : Nat.Coprime (q ^ 2) (p ^ 3) :=
            ((Nat.coprime_primes hq hp).mpr hqp).pow 2 3
          exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm'_eq⟩ := ih m' hm'_lt hm'_pos hm'_pow
        have hnotpb : ¬ p ∣ b := by
          intro hpb
          apply hnotpm'
          rw [hm'_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) _
        have hcop_pb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnotpb
        have hsqf_pb : Squarefree (p * b) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_pb, hp.squarefree, hbsqf⟩
        refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, hsqf_pb, ?_⟩
        rw [hnm', hm'_eq]; ring
      · have hm_pow : ∀ q : ℕ, q.Prime → q ∣ m → q ^ 2 ∣ m := by
          intro q hq hqm
          by_cases hqp : q = p
          · subst hqp
            by_contra hnot
            exact hpm ⟨hqm, hnot⟩
          · have hqn : q ∣ n := dvd_trans hqm ⟨p ^ 2, by rw [hnm]; ring⟩
            have hq2n : q ^ 2 ∣ p ^ 2 * m := by rw [← hnm]; exact hpow q hq hqn
            have hcop : Nat.Coprime (q ^ 2) (p ^ 2) :=
              ((Nat.coprime_primes hq hp).mpr hqp).pow 2 2
            exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm_eq⟩ := ih m hm_lt hm_pos hm_pow
        refine ⟨p * a, b, Nat.mul_pos hp.pos ha, hb, hbsqf, ?_⟩
        rw [hnm, hm_eq]; ring

/-! ### Part 3: Order-3 congruence `p % 6 = 1` for primes `p ≠ 3` dividing `z^2 - z + 1` -/

lemma prime_mod_six_of_dvd_quad (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (z : ℤ)
    (hdvd : (p : ℤ) ∣ z ^ 2 - z + 1) : p % 6 = 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    rcases hdvd with ⟨t, ht⟩
    have hpar : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have hz : z = 2 * (z / 2) := by omega
      rw [hz] at ht
      have hodd : (2 * (z / 2)) ^ 2 - (2 * (z / 2)) + 1 =
          2 * (2 * (z / 2) ^ 2 - (z / 2)) + 1 := by ring
      rw [hodd] at ht
      omega
    · have hz : z = 2 * (z / 2) + 1 := by omega
      rw [hz] at ht
      have hodd : (2 * (z / 2) + 1) ^ 2 - (2 * (z / 2) + 1) + 1 =
          2 * (2 * (z / 2) ^ 2 + (z / 2)) + 1 := by ring
      rw [hodd] at ht
      omega
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((z ^ 2 - z + 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 2 - z + 1) p).mpr hdvd
  set y : ZMod p := -(z : ZMod p) with hy_def
  have hy_quad : y ^ 2 + y + 1 = 0 := by
    have h1 : y ^ 2 + y + 1 = ((z ^ 2 - z + 1 : ℤ) : ZMod p) := by
      rw [hy_def]; push_cast; ring
    rw [h1, hzero]
  have hy3 : y ^ 3 = 1 := by
    have h1 : y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
    rw [hy_quad, mul_zero] at h1
    exact sub_eq_zero.mp h1
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1] at hy_quad
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      have : ((3 : ℕ) : ZMod p) = (1 : ZMod p) ^ 2 + 1 + 1 := by norm_num
      rw [this, hy_quad]
    have hp_dvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have hp_le3 : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd3
    have := hp.two_le
    omega
  set u : (ZMod p)ˣ := ⟨y, y ^ 2, by rw [← pow_succ', hy3], by rw [← pow_succ, hy3]⟩ with hu_def
  have hu3 : u ^ 3 = 1 := by
    apply Units.ext
    simpa [hu_def] using hy3
  have hu1 : u ≠ 1 := by
    intro h1
    apply hy1
    have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
    simpa [hu_def] using this
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have hord3 : orderOf u = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hord_dvd3).resolve_left hord_ne1
  have h3_dvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord3]
    exact orderOf_dvd_card
  have h3_dvd : 3 ∣ p - 1 := by
    rwa [ZMod.card_units p] at h3_dvd_card
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have := hp.two_le
  rcases h3_dvd with ⟨t, ht⟩
  omega

lemma ge_seven_of_gt_one_mod_six {v : ℕ} (hv : 1 < v)
    (hmod : ∀ p : ℕ, p.Prime → p ∣ v → p % 6 = 1) : 7 ≤ v := by
  set p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ v := Nat.minFac_dvd v
  have hp6 : p % 6 = 1 := hmod p hp hpdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp7 : 7 ≤ p := by omega
  exact le_trans hp7 (Nat.le_of_dvd (by omega) hpdvd)

lemma ge_four_of_powerful_gt_one_not_dvd_three {n : ℕ} (hn : 1 < n) (hn3 : ¬ 3 ∣ n)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) : 4 ≤ n := by
  by_contra hlt
  have hcases : n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl
  · have h4 : 2 ^ 2 ∣ 2 := hpow 2 Nat.prime_two (dvd_refl 2)
    omega
  · exact hn3 (dvd_refl 3)

/-! ### Part 4: Unconditional elimination of `v = 1` in Branch 1 -/

lemma quad_eq_sq_iff (z : ℤ) (u : ℕ) (h : z ^ 2 - z + 1 = (u : ℤ) ^ 2) :
    z = 0 ∨ z = 1 := by
  by_contra hne
  push Not at hne
  by_cases hpos : 2 ≤ z
  · have hlo : (z - 1) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hhi : (u : ℤ) ^ 2 < z ^ 2 := by nlinarith
    have hu1 : z - 1 < (u : ℤ) := by nlinarith
    have hu2 : (u : ℤ) < z := by nlinarith
    omega
  · have hneg : z ≤ -1 := by omega
    have hlo : (-z) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hhi : (u : ℤ) ^ 2 < (-z + 1) ^ 2 := by nlinarith
    have hu1 : -z < (u : ℤ) := by nlinarith
    have hu2 : (u : ℤ) < -z + 1 := by nlinarith
    omega

/-! ### Part 5: Factorization, 3-adic splitting, and assembly of `OMA.S_mo_432432.main` -/

lemma quad_pos (z : ℤ) : 0 < z ^ 2 - z + 1 := by
  nlinarith [sq_nonneg (2 * z - 1)]

lemma prime_dvd_mul_int {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp h
  rcases hp.dvd_mul.mp hnat with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

lemma prime_dvd_factor_coprime (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a → (q : ℤ) ∣ b → q ≠ p)
    (hpow : (p : ℤ) ∣ a * b → (p : ℤ) ^ 2 ∣ a * b)
    (hpa : (p : ℤ) ∣ a) : (p : ℤ) ^ 2 ∣ a := by
  have hpab : (p : ℤ) ^ 2 ∣ a * b := hpow (dvd_mul_of_dvd_left hpa b)
  have hnotpb : ¬ (p : ℤ) ∣ b := fun hpb => hcop p hp hpa hpb rfl
  rcases hpa with ⟨c, rfl⟩
  have hpc : (p : ℤ) ∣ c * b := by
    rcases hpab with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    have hne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hne
    calc
      (p : ℤ) * (c * b) = (p : ℤ) * c * b := by ring
      _ = (p : ℤ) ^ 2 * d := hd
      _ = (p : ℤ) * ((p : ℤ) * d) := by ring
  rcases prime_dvd_mul_int hp hpc with hpc' | hpb
  · rcases hpc' with ⟨e, rfl⟩
    exact ⟨e, by ring⟩
  · exact absurd hpb hnotpb

lemma int_abs_pow_of_powerful (m : ℤ)
    (hpow : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m) :
    ∀ p : ℕ, p.Prime → p ∣ m.natAbs → p ^ 2 ∣ m.natAbs := by
  intro p hp hdvd
  have h1 : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hdvd
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ m := by simpa using hpow p hp h1
  exact Int.natCast_dvd.mp h2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_432432.main := by
  intro h1 h2 h3 z
  constructor
  · intro hpow
    have hfac : z ^ 3 + 1 = (z + 1) * (z ^ 2 - z + 1) := by ring
    by_cases h3dvd : (3 : ℤ) ∣ z + 1
    · -- Branch 2: 3 ∣ z + 1, write z + 1 = 3 * k
      rcases h3dvd with ⟨k, hk⟩
      have hz_eq : z = 3 * k - 1 := by omega
      by_cases hk0 : k = 0
      · left; omega
      · by_cases hk1 : k = 1
        · right; right; left; omega
        · by_cases hk8 : k = 8
          · right; right; right; omega
          · exfalso
            have hfac2 : z ^ 3 + 1 = 9 * k * (3 * k ^ 2 - 3 * k + 1) := by
              rw [hz_eq]; ring
            have hquad_eq : z ^ 2 - z + 1 = 3 * (3 * k ^ 2 - 3 * k + 1) := by
              rw [hz_eq]; ring
            set Q : ℤ := 3 * k ^ 2 - 3 * k + 1 with hQ_def
            have hQ_pos : 0 < Q := by
              have := quad_pos z
              linarith
            have hQ_not3 : ¬ (3 : ℤ) ∣ Q := by
              intro h3Q
              rcases h3Q with ⟨t, ht⟩
              omega
            have hQ_cop_k : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → (p : ℤ) ∣ Q → False := by
              intro p hp hpk hpQ
              have h1dvd : (p : ℤ) ∣ 1 := by
                have : (1 : ℤ) = Q - k * (3 * k - 3) := by rw [hQ_def]; ring
                rw [this]
                exact dvd_sub hpQ (dvd_mul_of_dvd_left hpk _)
              have h1nat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1dvd)
              exact absurd (Nat.le_of_dvd (by decide) h1nat) (not_le.mpr hp.one_lt)
            have hk_pow : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ k → (p : ℤ) ^ 2 ∣ k := by
              intro p hp hp3 hpk
              have hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ k → (q : ℤ) ∣ 9 * Q → q ≠ p := by
                intro q hq hqk hq9Q hqp
                subst hqp
                rcases prime_dvd_mul_int hq hq9Q with hq9 | hqQ
                · have h9 : q ∣ 3 ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hq9)
                  have h3q : q ∣ 3 := hq.dvd_of_dvd_pow h9
                  exact hp3 (((Nat.dvd_prime Nat.prime_three).mp h3q).resolve_left hq.ne_one)
                · exact hQ_cop_k q hq hqk hqQ
              apply prime_dvd_factor_coprime p hp k (9 * Q) hcop
              · intro h
                have : z ^ 3 + 1 = k * (9 * Q) := by rw [hfac2]; ring
                rw [← this] at h ⊢
                exact hpow p hp h
              · exact hpk
            have hQ_pow : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ Q → (p : ℤ) ^ 2 ∣ Q := by
              intro p hp hpQ
              have hp3 : p ≠ 3 := fun h => hQ_not3 (by subst h; simpa using hpQ)
              have hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Q → (q : ℤ) ∣ 9 * k → q ≠ p := by
                intro q hq hqQ hq9k hqp
                subst hqp
                rcases prime_dvd_mul_int hq hq9k with hq9 | hqk
                · have h9 : q ∣ 3 ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hq9)
                  have h3q : q ∣ 3 := hq.dvd_of_dvd_pow h9
                  exact hp3 (((Nat.dvd_prime Nat.prime_three).mp h3q).resolve_left hq.ne_one)
                · exact hQ_cop_k q hq hqk hqQ
              apply prime_dvd_factor_coprime p hp Q (9 * k) hcop
              · intro h
                have : z ^ 3 + 1 = Q * (9 * k) := by rw [hfac2]; ring
                rw [← this] at h ⊢
                exact hpow p hp h
              · exact hpQ
            have hQn_pos : 0 < Q.natAbs := Int.natAbs_pos.mpr (ne_of_gt hQ_pos)
            have hQn_pow := int_abs_pow_of_powerful Q hQ_pow
            obtain ⟨u, v, hu, hv, hvsqf, hQn_eq⟩ :=
              powerful_nat_eq_sq_mul_cube Q.natAbs hQn_pos hQn_pow
            have hQ_eq : Q = (u : ℤ) ^ 2 * (v : ℤ) ^ 3 := by
              have hcast : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (le_of_lt hQ_pos)
              rw [← hcast, hQn_eq]; push_cast; ring
            have huv_mod6 : ∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1 := by
              intro p hp hpuv
              have hpQ_nat : p ∣ Q.natAbs := by
                rw [hQn_eq]
                rcases hp.dvd_mul.mp hpuv with hpu | hpv
                · exact dvd_mul_of_dvd_left (dvd_pow hpu (by decide)) _
                · exact dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) _
              have hpQ : (p : ℤ) ∣ Q := Int.natCast_dvd.mpr hpQ_nat
              have hp3 : p ≠ 3 := fun h => hQ_not3 (by subst h; simpa using hpQ)
              have hpquad : (p : ℤ) ∣ z ^ 2 - z + 1 := by
                rw [hquad_eq]; exact dvd_mul_of_dvd_right hpQ 3
              exact prime_mod_six_of_dvd_quad p hp hp3 z hpquad
            by_cases hv1 : v = 1
            · subst hv1
              apply h2 k hk0 hk1 hk8 hk_pow
              refine ⟨u, ?_⟩
              simpa [hQ_def] using hQ_eq
            · have hv7 : 7 ≤ v := ge_seven_of_gt_one_mod_six (by omega) fun p hp hpv =>
                huv_mod6 p hp (dvd_mul_of_dvd_right hpv u)
              apply h3 k hk0 hk_pow
              exact ⟨u, v, hu, hv7, hvsqf, huv_mod6, by simpa [hQ_def] using hQ_eq⟩
    · -- Branch 1: ¬ (3 : ℤ) ∣ z + 1
      by_cases hz0 : z = 0
      · right; left; exact hz0
      · exfalso
        have hz_ne_neg1 : z + 1 ≠ 0 := by
          intro h0; exact h3dvd (h0 ▸ dvd_zero 3)
        have hcop_factors : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z + 1 → (p : ℤ) ∣ z ^ 2 - z + 1 →
            False := by
          intro p hp hp1 hp2
          have h3p : (p : ℤ) ∣ 3 := by
            have : (3 : ℤ) = (z ^ 2 - z + 1) - (z + 1) * (z - 2) := by ring
            rw [this]
            exact dvd_sub hp2 (dvd_mul_of_dvd_left hp1 _)
          have h3nat : p ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using h3p)
          have hp3 : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp h3nat).resolve_left hp.ne_one
          exact h3dvd (by subst hp3; simpa using hp1)
        have hlin_pow : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z + 1 → (p : ℤ) ^ 2 ∣ z + 1 := by
          intro p hp hp1
          apply prime_dvd_factor_coprime p hp (z + 1) (z ^ 2 - z + 1)
            (fun q hq hq1 hq2 _ => hcop_factors q hq hq1 hq2)
          · intro h; rw [← hfac] at h ⊢; exact hpow p hp h
          · exact hp1
        have hquad_pow : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 2 - z + 1 →
            (p : ℤ) ^ 2 ∣ z ^ 2 - z + 1 := by
          intro p hp hp2
          apply prime_dvd_factor_coprime p hp (z ^ 2 - z + 1) (z + 1)
            (fun q hq hq2 hq1 _ => hcop_factors q hq hq1 hq2)
          · intro h
            have hfac' : z ^ 3 + 1 = (z ^ 2 - z + 1) * (z + 1) := by ring
            rw [← hfac'] at h ⊢; exact hpow p hp h
          · exact hp2
        have hlin_pos : 0 < (z + 1).natAbs := Int.natAbs_pos.mpr hz_ne_neg1
        have hlin_npow := int_abs_pow_of_powerful (z + 1) hlin_pow
        obtain ⟨a, b, ha, hb, hbsqf, hlin_eq⟩ :=
          powerful_nat_eq_sq_mul_cube (z + 1).natAbs hlin_pos hlin_npow
        have hquad_pos_z : 0 < z ^ 2 - z + 1 := quad_pos z
        have hquad_pos : 0 < (z ^ 2 - z + 1).natAbs :=
          Int.natAbs_pos.mpr (ne_of_gt hquad_pos_z)
        have hquad_npow := int_abs_pow_of_powerful (z ^ 2 - z + 1) hquad_pow
        obtain ⟨u, v, hu, hv, hvsqf, hquad_eq_nat⟩ :=
          powerful_nat_eq_sq_mul_cube (z ^ 2 - z + 1).natAbs hquad_pos hquad_npow
        have hquad_eq : z ^ 2 - z + 1 = (u : ℤ) ^ 2 * (v : ℤ) ^ 3 := by
          have hcast : ((z ^ 2 - z + 1).natAbs : ℤ) = z ^ 2 - z + 1 :=
            Int.natAbs_of_nonneg (le_of_lt hquad_pos_z)
          rw [← hcast, hquad_eq_nat]; push_cast; ring
        have hquad_not3 : ¬ (3 : ℤ) ∣ z ^ 2 - z + 1 := by
          intro h3q
          apply h3dvd
          have : ((3 : ℕ) : ℤ) ∣ (z + 1) * (z - 2) := by
            have heq : (z + 1) * (z - 2) = (z ^ 2 - z + 1) - 3 := by ring
            rw [heq]; exact dvd_sub h3q (dvd_refl 3)
          rcases prime_dvd_mul_int Nat.prime_three this with h | h
          · simpa using h
          · have heq : z + 1 = (z - 2) + 3 := by ring
            rw [heq]; exact dvd_add (by simpa using h) (dvd_refl 3)
        have huv_mod6 : ∀ p : ℕ, p.Prime → p ∣ u * v → p % 6 = 1 := by
          intro p hp hpuv
          have hpq_nat : p ∣ (z ^ 2 - z + 1).natAbs := by
            rw [hquad_eq_nat]
            rcases hp.dvd_mul.mp hpuv with hpu | hpv
            · exact dvd_mul_of_dvd_left (dvd_pow hpu (by decide)) _
            · exact dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) _
          have hpq : (p : ℤ) ∣ z ^ 2 - z + 1 := Int.natCast_dvd.mpr hpq_nat
          have hp3 : p ≠ 3 := fun h => hquad_not3 (by subst h; simpa using hpq)
          exact prime_mod_six_of_dvd_quad p hp hp3 z hpq
        have hv_ne1 : v ≠ 1 := by
          intro hv1
          subst hv1
          have hsq : z ^ 2 - z + 1 = (u : ℤ) ^ 2 := by simpa using hquad_eq
          rcases quad_eq_sq_iff z u hsq with hz0' | hz1
          · exact hz0 hz0'
          · subst hz1
            have h4 : (2 : ℤ) ^ 2 ∣ 1 + 1 := hlin_pow 2 Nat.prime_two (by norm_num)
            norm_num at h4
        have hv7 : 7 ≤ v := ge_seven_of_gt_one_mod_six (by omega) fun p hp hpv =>
          huv_mod6 p hp (dvd_mul_of_dvd_right hpv u)
        have hlin_gt1 : 1 < (z + 1).natAbs := by
          by_contra hle
          have h1 : (z + 1).natAbs = 1 := by omega
          rcases Int.natAbs_eq (z + 1) with hpos | hneg
          · rw [h1] at hpos; exact hz0 (by omega)
          · rw [h1] at hneg
            have hzneg2 : z = -2 := by omega
            subst hzneg2
            have h49 : (7 : ℤ) ^ 2 ∣ (-2) ^ 2 - (-2) + 1 :=
              hquad_pow 7 (by decide) (by norm_num)
            norm_num at h49
        have hlin_not3 : ¬ 3 ∣ (z + 1).natAbs := fun h => h3dvd (Int.natCast_dvd.mpr h)
        have hlin_ge4 : 4 ≤ a ^ 2 * b ^ 3 := by
          rw [← hlin_eq]
          exact ge_four_of_powerful_gt_one_not_dvd_three hlin_gt1 hlin_not3 hlin_npow
        have hsign : z + 1 = (a : ℤ) ^ 2 * (b : ℤ) ^ 3 ∨
            z + 1 = -((a : ℤ) ^ 2 * (b : ℤ) ^ 3) := by
          rcases Int.natAbs_eq (z + 1) with hpos | hneg
          · left; rw [hpos, hlin_eq]; push_cast; ring
          · right; rw [hneg, hlin_eq]; push_cast; ring
        exact h1 z h3dvd ⟨a, b, u, v, ha, hb, hu, hv7, hbsqf, hvsqf, hlin_ge4, huv_mod6,
          hsign, hquad_eq⟩
  · exact powerful_of_mem_known z

end OMA.R_mo_432432_R1
