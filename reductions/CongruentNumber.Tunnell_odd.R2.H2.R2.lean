import OMAReductions.R_CongruentNumber_Tunnell_odd_R2
import Mathlib

-- Reduction CongruentNumber.Tunnell_odd.R2.H2.R2 of step CongruentNumber.Tunnell_odd.R2.H2
-- Credit: @tanaeem-moosa

/-!
# Arithmetic Exclusion and Nonvanishing-Equivalence Reduction for Odd Tunnell (`n ≡ 1, 3 mod 8`)

Reduces `CongruentNumber.Tunnell_odd.R2.H2` (Tunnell/Waldspurger special-value formula
`L(E_n, 1) = Ω * (2 * |A_n| - |B_n|)²` for odd squarefree `n % 8 ∈ {1, 3}`) into three clean
components while unconditionally discharging the full prime `p ≡ 3 (mod 8)` arithmetic obstruction
and the `n = 1` counting calculation inside Lean:

- In `two_mul_A_one_ne_B_one`, we prove `2 * |A 1| ≠ |B 1|` (specifically `4 ≠ 2`).
- In `card_mod_eight_eq_four_of_prime_mod_eight_eq_three` and `two_mul_A_sub_B_mod_eight_of_prime`,
  we prove unconditionally via `ZMod.exists_sq_eq_neg_two_iff`, Thue's pigeonhole lemma,
  uniqueness of `p = 2 x² + y²` for odd primes, and sign-orbit counting (`z = 0` contributes `4`,
  `z ≠ 0` occurs in orbits of `8`) that every prime `p ≡ 3 (mod 8)` satisfies
  `(2 * |A p| - |B p|) % 8 = 4`, hence `2 * |A p| ≠ |B p|`.

The remaining obligations are:
- `H1`: Analytic continuation of `E_n.LSeries` to `{s : ℂ | 1 / 2 < s.re}` for odd squarefree
  `n % 8 ∈ {1, 3}` (CM modularity / Hecke grossencharakter).
- `H2`: Central nonvanishing `L(E_n, 1) ≠ 0` at `n = 1` and at every prime `p ≡ 3 (mod 8)`
  (where we prove `2 * |A n| - |B n| ≠ 0`, so `Ω = L(E_n, 1) / (2 * |A n| - |B n|)²` works).
- `H3`: The Tunnell/Waldspurger zero equivalence `L(E_n, 1) = 0 ↔ 2 * |A n| = |B n|` for the
  remaining odd squarefree indices (`1 < n` with `n % 8 = 1`, or composite `n % 8 = 3`).
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R2

open OMA.R_CongruentNumber_Tunnell_odd_R2

/-- Analytic continuation to `{s : ℂ | 1 / 2 < s.re}` for odd squarefree `n % 8 ∈ {1, 3}`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 2 < s.re → L s = W.LSeries s

/-- Central nonvanishing `L(E_n, 1) ≠ 0` at `n = 1` and at every prime `p ≡ 3 (mod 8)`. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ (n.Prime ∧ n % 8 = 3)) →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∀ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | (1 / 2 : ℝ) < s.re} →
      (∀ s : ℂ, 2 < s.re → L s = W.LSeries s) → L 1 ≠ 0

/-- Central zero equivalence `L(E_n, 1) = 0 ↔ 2 * |A n| = |B n|` for odd squarefree `n` with
`1 < n ∧ n % 8 = 1` or composite `n % 8 = 3`. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → ((1 < n ∧ n % 8 = 1) ∨ (n % 8 = 3 ∧ ¬ n.Prime)) →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∀ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | (1 / 2 : ℝ) < s.re} →
      (∀ s : ℂ, 2 < s.re → L s = W.LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

/-- Existence of a positive representation `p = 2 * x² + y²` for every prime `p ≡ 3 (mod 8)`,
via `ZMod.exists_sq_eq_neg_two_iff` and Thue's pigeonhole lemma. -/
lemma exists_two_mul_sq_add_sq_of_prime_mod_eight_eq_three {p : ℕ}
    (hp : p.Prime) (hp3 : p % 8 = 3) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 2 * x ^ 2 + y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr (Or.inr hp3)
  let K : ℕ := Nat.sqrt p + 1
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin K × Fin K) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  let f : Fin K × Fin K → ZMod p := fun q => a * (q.1 : ZMod p) + (q.2 : ZMod p)
  obtain ⟨q₁, q₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let dx : ℤ := (q₁.1 : ℤ) - (q₂.1 : ℤ)
  let dy : ℤ := (q₁.2 : ℤ) - (q₂.2 : ℤ)
  have hneq : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! hboth
    apply hne
    ext <;> omega
  let u : ℕ := dx.natAbs
  let v : ℕ := dy.natAbs
  have huv_pos : 0 < u ∨ 0 < v := by
    rcases hneq with hx | hy
    · left; exact Int.natAbs_pos.mpr hx
    · right; exact Int.natAbs_pos.mpr hy
  have hu_le : u ≤ Nat.sqrt p := by
    have h1 : (q₁.1 : ℕ) < K := q₁.1.isLt
    have h2 : (q₂.1 : ℕ) < K := q₂.1.isLt
    dsimp [u, dx, K] at *
    omega
  have hv_le : v ≤ Nat.sqrt p := by
    have h1 : (q₁.2 : ℕ) < K := q₁.2.isLt
    have h2 : (q₂.2 : ℕ) < K := q₂.2.isLt
    dsimp [v, dy, K] at *
    omega
  have hu_sq : u ^ 2 < p := by
    have hle : u ^ 2 ≤ p := by
      calc u ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hu_le 2
        _ ≤ p := Nat.sqrt_le' p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdvd : u ∣ p := ⟨u, by rw [← sq, heq]⟩
    rcases hp.eq_one_or_self_of_dvd u hdvd with hu1 | hup
    · rw [hu1] at heq; omega
    · rw [hup] at heq; have : 1 < p := hp.one_lt; nlinarith
  have hv_sq : v ^ 2 < p := by
    have hle : v ^ 2 ≤ p := by
      calc v ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hv_le 2
        _ ≤ p := Nat.sqrt_le' p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdvd : v ∣ p := ⟨v, by rw [← sq, heq]⟩
    rcases hp.eq_one_or_self_of_dvd v hdvd with hv1 | hvp
    · rw [hv1] at heq; omega
    · rw [hvp] at heq; have : 1 < p := hp.one_lt; nlinarith
  have hzmod : ((2 * u ^ 2 + v ^ 2 : ℕ) : ZMod p) = 0 := by
    have h1 : a * (dx : ZMod p) = -(dy : ZMod p) := by
      dsimp [dx, dy]
      push_cast
      have h0 : a * (q₁.1 : ZMod p) + (q₁.2 : ZMod p) =
          a * (q₂.1 : ZMod p) + (q₂.2 : ZMod p) := hfeq
      linear_combination h0
    have h2 : (a * a) * (dx : ZMod p) ^ 2 = (dy : ZMod p) ^ 2 := by
      calc (a * a) * (dx : ZMod p) ^ 2 = (a * (dx : ZMod p)) ^ 2 := by ring
        _ = (-(dy : ZMod p)) ^ 2 := by rw [h1]
        _ = (dy : ZMod p) ^ 2 := by ring
    rw [← ha] at h2
    have h3 : (2 * dx ^ 2 + dy ^ 2 : ZMod p) = 0 := by linear_combination -h2
    have hcast : ((2 * u ^ 2 + v ^ 2 : ℕ) : ZMod p) = (2 * dx ^ 2 + dy ^ 2 : ZMod p) := by
      have hu2 : (u : ℤ) ^ 2 = dx ^ 2 := Int.natAbs_sq dx
      have hv2 : (v : ℤ) ^ 2 = dy ^ 2 := Int.natAbs_sq dy
      have hZ : ((2 * u ^ 2 + v ^ 2 : ℕ) : ℤ) = 2 * dx ^ 2 + dy ^ 2 := by
        push_cast
        rw [hu2, hv2]
      rw [← Int.cast_natCast, hZ]
      push_cast
      rfl
    rw [hcast]
    exact h3
  have hdvd : p ∣ 2 * u ^ 2 + v ^ 2 := (ZMod.natCast_eq_zero_iff (2 * u ^ 2 + v ^ 2) p).mp hzmod
  have hpos : 0 < 2 * u ^ 2 + v ^ 2 := by
    rcases huv_pos with hu | hv <;> nlinarith
  have hlt : 2 * u ^ 2 + v ^ 2 < 3 * p := by omega
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    by_contra! hmle
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hm3 : m < 3 := by nlinarith
  have hm_bounds : m = 1 ∨ m = 2 := by omega
  have hpos_of_eq : ∀ a b : ℕ, 2 * a ^ 2 + b ^ 2 = p → 0 < a ∧ 0 < b := by
    intro a b hab
    constructor
    · by_contra! ha0
      have : a = 0 := by omega
      subst a
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hab
      have hbdvd : b ∣ p := ⟨b, by rw [← sq, hab]⟩
      rcases hp.eq_one_or_self_of_dvd b hbdvd with rfl | rfl
      · omega
      · nlinarith [hp.one_lt]
    · by_contra! hb0
      have : b = 0 := by omega
      subst b
      omega
  rcases hm_bounds with rfl | rfl
  · rw [mul_one] at hm
    obtain ⟨hup, hvp⟩ := hpos_of_eq u v hm
    exact ⟨u, v, hup, hvp, hm⟩
  · have hv_even : 2 ∣ v := by
      have h2v2 : 2 ∣ v ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp2_dvd_self_of_sq h2v2
    rcases hv_even with ⟨w, hw⟩
    rw [hw] at hm
    have h4w : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
    have hwu : 2 * w ^ 2 + u ^ 2 = p := by linarith
    obtain ⟨hwp, hup⟩ := hpos_of_eq w u hwu
    exact ⟨w, u, hwp, hup, hwu⟩
where
  hp2_dvd_self_of_sq {v : ℕ} (h : 2 ∣ v ^ 2) : 2 ∣ v :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two h

/-- Uniqueness of the positive representation `p = 2 * x² + y²` for any odd prime `p`. -/
lemma unique_two_mul_sq_add_sq_of_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (h₁ : 2 * x₁ ^ 2 + y₁ ^ 2 = p) (h₂ : 2 * x₂ ^ 2 + y₂ ^ 2 = p) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let A : ℤ := (x₁ : ℤ) * y₂ - (x₂ : ℤ) * y₁
  let B : ℤ := (x₁ : ℤ) * y₂ + (x₂ : ℤ) * y₁
  have hz₁ : 2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = p := by exact_mod_cast h₁
  have hz₂ : 2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = p := by exact_mod_cast h₂
  have hBpos : 0 < B := by positivity
  have hidB : ((y₁ : ℤ) * y₂ - 2 * x₁ * x₂) ^ 2 + 2 * B ^ 2 = (p : ℤ) ^ 2 := by
    have hprod : (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) = (p : ℤ) ^ 2 := by
      rw [hz₁, hz₂, sq]
    dsimp [B]
    linarith [hprod]
  have hidA : ((y₁ : ℤ) * y₂ + 2 * x₁ * x₂) ^ 2 + 2 * A ^ 2 = (p : ℤ) ^ 2 := by
    have hprod : (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) = (p : ℤ) ^ 2 := by
      rw [hz₁, hz₂, sq]
    dsimp [A]
    linarith [hprod]
  have hdvd : (p : ℤ) ∣ A * B := by
    refine ⟨(x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2, ?_⟩
    dsimp [A, B]
    nlinarith [hz₁, hz₂]
  have hB_lt : B < p := by
    have hB2 : 2 * B ^ 2 ≤ (p : ℤ) ^ 2 := by linarith [sq_nonneg ((y₁ : ℤ) * y₂ - 2 * x₁ * x₂)]
    nlinarith [show (0 : ℤ) < p by omega]
  have hB_not_dvd : ¬ (p : ℤ) ∣ B := by
    intro ⟨k, hk⟩
    have hk0 : 0 < k := by nlinarith
    nlinarith
  have hdvdA : (p : ℤ) ∣ A := (hpZ.dvd_or_dvd hdvd).resolve_right hB_not_dvd
  have hA_lt : A ^ 2 < (p : ℤ) ^ 2 := by
    have hA2 : 2 * A ^ 2 ≤ (p : ℤ) ^ 2 := by linarith [sq_nonneg ((y₁ : ℤ) * y₂ + 2 * x₁ * x₂)]
    nlinarith [show (0 : ℤ) < p by omega]
  have hA0 : A = 0 := by
    rcases hdvdA with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 1 ≤ k ^ 2 := by
        rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with hk1 | hk1 <;> nlinarith only [hk1]
      rw [hk, mul_pow] at hA_lt
      nlinarith only [hA_lt, h1, show (0 : ℤ) < p by omega]
    simp [hk, hk0]
  have hxy : (x₁ : ℤ) * y₂ = (x₂ : ℤ) * y₁ := by linarith [show A = (x₁ : ℤ) * y₂ - (x₂ : ℤ) * y₁ from rfl]
  have hy_sq : (p : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) * (y₂ : ℤ) ^ 2 := by
    calc (p : ℤ) * (y₁ : ℤ) ^ 2 = (2 * (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2) * (y₁ : ℤ) ^ 2 := by rw [hz₂]
      _ = 2 * ((x₂ : ℤ) * y₁) ^ 2 + ((y₁ : ℤ) * y₂) ^ 2 := by ring
      _ = 2 * ((x₁ : ℤ) * y₂) ^ 2 + ((y₁ : ℤ) * y₂) ^ 2 := by rw [hxy]
      _ = (2 * (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2) * (y₂ : ℤ) ^ 2 := by ring
      _ = (p : ℤ) * (y₂ : ℤ) ^ 2 := by rw [hz₁]
  have hy_eq_sq : (y₁ : ℤ) ^ 2 = (y₂ : ℤ) ^ 2 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hy_sq
  have hy_eq : y₁ = y₂ := by
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg y₁) (Nat.cast_nonneg y₂)).mp hy_eq_sq
  have hx_eq : x₁ = x₂ := by
    have : (x₁ : ℤ) * y₁ = (x₂ : ℤ) * y₁ := by simpa [hy_eq] using hxy
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hy₁.ne') this
  exact ⟨hx_eq, hy_eq⟩

/-- For any prime `p ≡ 3 (mod 8)` and any multiple `c` of `8`, the finite ternary set
`{t : ℤ × ℤ × ℤ | p = 2 * t.1² + t.2.1² + c * t.2.2²}` has cardinality congruent to `4` mod `8`. -/
lemma card_mod_eight_eq_four_of_prime_mod_eight_eq_three {p : ℕ} {c : ℤ}
    (hp : p.Prime) (hp3 : p % 8 = 3) (hc : (8 : ℤ) ∣ c)
    (hfin : ({t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}).Finite) :
    ({t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}).ncard % 8 = 4 := by
  let S : Set (ℤ × ℤ × ℤ) :=
    {t : ℤ × ℤ × ℤ | (p : ℤ) = 2 * t.1 ^ 2 + t.2.1 ^ 2 + c * t.2.2 ^ 2}
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := exists_two_mul_sq_add_sq_of_prime_mod_eight_eq_three hp hp3
  have hxy₀Z : (p : ℤ) = 2 * (x₀ : ℤ) ^ 2 + (y₀ : ℤ) ^ 2 := by exact_mod_cast hxy₀.symm
  have hmem_coords : ∀ {x y z : ℤ}, (x, y, z) ∈ S → x ≠ 0 ∧ y ≠ 0 := by
    intro x y z hmem
    have heq : (p : ℤ) = 2 * x ^ 2 + y ^ 2 + c * z ^ 2 := hmem
    have hy_odd : y % 2 ≠ 0 := by
      intro hy0
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, y = 2 * m := ⟨y / 2, by omega⟩
      rcases hc with ⟨k, rfl⟩
      have hp2 : (p : ℤ) = 2 * (x ^ 2 + 2 * m ^ 2 + 4 * k * z ^ 2) := by rw [heq]; ring
      omega
    have hy_ne : y ≠ 0 := fun h => by simp [h] at hy_odd
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst x
      rcases hc with ⟨k, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, y = 2 * m + 1 := ⟨(y - 1) / 2, by omega⟩
      have hy_sq_mod8 : ∃ Q : ℤ, (2 * m + 1) ^ 2 = 8 * Q + 1 := by
        have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hm with hm0 | hm1
        · obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r := ⟨m / 2, by omega⟩
          exact ⟨2 * r ^ 2 + r, by ring⟩
        · obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
          exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩
      obtain ⟨Q, hQ⟩ := hy_sq_mod8
      have hp8 : (p : ℤ) = 8 * (Q + k * z ^ 2) + 1 := by
        calc (p : ℤ) = 2 * (0 : ℤ) ^ 2 + (2 * m + 1) ^ 2 + (8 * k) * z ^ 2 := heq
          _ = (8 * Q + 1) + 8 * (k * z ^ 2) := by rw [hQ]; ring
          _ = 8 * (Q + k * z ^ 2) + 1 := by ring
      omega
    exact ⟨hx_ne, hy_ne⟩
  let S₀ : Set (ℤ × ℤ × ℤ) := {t ∈ S | t.2.2 = 0}
  let S₁ : Set (ℤ × ℤ × ℤ) := {t ∈ S | t.2.2 ≠ 0}
  have hS_split : S = S₀ ∪ S₁ := by
    ext t
    simp [S₀, S₁]
    tauto
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    intro t ht0 ht1
    exact ht1.2 ht0.2
  have hS₀_eq : S₀ = ({((x₀ : ℤ), (y₀ : ℤ), 0), (-(x₀ : ℤ), (y₀ : ℤ), 0),
      ((x₀ : ℤ), -(y₀ : ℤ), 0), (-(x₀ : ℤ), -(y₀ : ℤ), 0)} : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [S₀, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, rfl⟩
      obtain ⟨hx_ne, hy_ne⟩ := hmem_coords hmem
      have hpos : 0 < x.natAbs ∧ 0 < y.natAbs :=
        ⟨Int.natAbs_pos.mpr hx_ne, Int.natAbs_pos.mpr hy_ne⟩
      have heqZ : (p : ℤ) = 2 * x ^ 2 + y ^ 2 + c * 0 ^ 2 := hmem
      have heqN : 2 * x.natAbs ^ 2 + y.natAbs ^ 2 = p := by
        have : 2 * (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 = p := by
          rw [Int.natAbs_sq, Int.natAbs_sq]
          linarith
        exact_mod_cast this
      obtain ⟨hx_eq, hy_eq⟩ :=
        unique_two_mul_sq_add_sq_of_prime hp (by omega) hpos.1 hpos.2 hx₀ hy₀ heqN hxy₀
      rcases Int.natAbs_eq x with hx1 | hx2 <;> rcases Int.natAbs_eq y with hy1 | hy2
      · left; exact ⟨by rw [hx1, hx_eq], by rw [hy1, hy_eq], rfl⟩
      · right; right; left; exact ⟨by rw [hx1, hx_eq], by rw [hy2, hy_eq], rfl⟩
      · right; left; exact ⟨by rw [hx2, hx_eq], by rw [hy1, hy_eq], rfl⟩
      · right; right; right; exact ⟨by rw [hx2, hx_eq], by rw [hy2, hy_eq], rfl⟩
    · intro hcases
      have hsq : ∀ (a b : ℤ), a ^ 2 = (x₀ : ℤ) ^ 2 → b ^ 2 = (y₀ : ℤ) ^ 2 →
          ((a, b, (0 : ℤ)) ∈ S ∧ (0 : ℤ) = 0) := by
        intro a b ha hb
        refine ⟨?_, rfl⟩
        change (p : ℤ) = 2 * a ^ 2 + b ^ 2 + c * 0 ^ 2
        rw [ha, hb]
        linarith [hxy₀Z]
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hsq _ _ rfl rfl
      · exact hsq _ _ (neg_sq _) rfl
      · exact hsq _ _ rfl (neg_sq _)
      · exact hsq _ _ (neg_sq _) (neg_sq _)
  have hx₀0 : (x₀ : ℤ) ≠ 0 := by omega
  have hy₀0 : (y₀ : ℤ) ≠ 0 := by omega
  have hS₀_card : S₀.ncard = 4 := by
    rw [hS₀_eq]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp; omega
    · simp; omega
    · simp; omega
  let P : Set (ℤ × ℤ × ℤ) := {t ∈ S₁ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2}
  have hP_fin : P.Finite := hfin.subset fun _ h => h.1.1
  have hS₁_card : S₁.ncard = 8 * P.ncard := by
    let e : S₁ ≃ P × (Bool × Bool × Bool) :=
      { toFun := fun a =>
          (⟨(|a.1.1|, |a.1.2.1|, |a.1.2.2|),
            ⟨by change (p : ℤ) = 2 * |a.1.1| ^ 2 + |a.1.2.1| ^ 2 + c * |a.1.2.2| ^ 2
                rw [sq_abs, sq_abs, sq_abs]; exact a.2.1,
             abs_ne_zero.mpr a.2.2⟩,
            abs_pos.mpr (hmem_coords a.2.1).1,
            abs_pos.mpr (hmem_coords a.2.1).2,
            abs_pos.mpr a.2.2⟩,
            (decide (a.1.1 < 0), decide (a.1.2.1 < 0), decide (a.1.2.2 < 0)))
        invFun := fun ⟨pt, sx, sy, sz⟩ =>
          ⟨(cond sx (-pt.1.1) pt.1.1,
            cond sy (-pt.1.2.1) pt.1.2.1,
            cond sz (-pt.1.2.2) pt.1.2.2),
            ⟨by change (p : ℤ) = 2 * (cond sx (-pt.1.1) pt.1.1) ^ 2 +
                  (cond sy (-pt.1.2.1) pt.1.2.1) ^ 2 +
                  c * (cond sz (-pt.1.2.2) pt.1.2.2) ^ 2
                have hxsq : (cond sx (-pt.1.1) pt.1.1) ^ 2 = pt.1.1 ^ 2 := by cases sx <;> simp
                have hysq : (cond sy (-pt.1.2.1) pt.1.2.1) ^ 2 = pt.1.2.1 ^ 2 := by cases sy <;> simp
                have hzsq : (cond sz (-pt.1.2.2) pt.1.2.2) ^ 2 = pt.1.2.2 ^ 2 := by cases sz <;> simp
                rw [hxsq, hysq, hzsq]; exact pt.2.1.1,
             by have hzp : pt.1.2.2 ≠ 0 := pt.2.2.2.2.ne'
                cases sz <;> simp [hzp]⟩⟩
        left_inv := fun ⟨⟨x, y, z⟩, hmem, hz⟩ => by
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · by_cases hx : x < 0
            · simp [hx, abs_of_neg hx]
            · simp [hx, abs_of_nonneg (by omega : 0 ≤ x)]
          · by_cases hy : y < 0
            · simp [hy, abs_of_neg hy]
            · simp [hy, abs_of_nonneg (by omega : 0 ≤ y)]
          · by_cases hz' : z < 0
            · simp [hz', abs_of_neg hz']
            · simp [hz', abs_of_nonneg (by omega : 0 ≤ z)]
        right_inv := fun ⟨⟨⟨x, y, z⟩, hS₁, hx, hy, hz⟩, (sx, sy, sz)⟩ => by
          change 0 < x at hx
          change 0 < y at hy
          change 0 < z at hz
          refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) (Prod.ext ?_ (Prod.ext ?_ ?_))
          · cases sx
            · exact abs_of_pos hx
            · exact (abs_neg x).trans (abs_of_pos hx)
          · cases sy
            · exact abs_of_pos hy
            · exact (abs_neg y).trans (abs_of_pos hy)
          · cases sz
            · exact abs_of_pos hz
            · exact (abs_neg z).trans (abs_of_pos hz)
          · cases sx
            · exact decide_eq_false (not_lt.mpr hx.le)
            · exact decide_eq_true (neg_lt_zero.mpr hx)
          · cases sy
            · exact decide_eq_false (not_lt.mpr hy.le)
            · exact decide_eq_true (neg_lt_zero.mpr hy)
          · cases sz
            · exact decide_eq_false (not_lt.mpr hz.le)
            · exact decide_eq_true (neg_lt_zero.mpr hz) }
    have hcard_eq : S₁.ncard = Nat.card S₁ := (Nat.card_coe_set_eq S₁).symm
    have hPcard_eq : P.ncard = Nat.card P := (Nat.card_coe_set_eq P).symm
    rw [hcard_eq, hPcard_eq, Nat.card_congr e, Nat.card_prod]
    have hbool : Nat.card (Bool × Bool × Bool) = 8 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hbool, mul_comm]
  have hS_card : S.ncard = S₀.ncard + S₁.ncard := by
    rw [hS_split]
    exact Set.ncard_union_eq hS_disj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)
  rw [hS_card, hS₀_card, hS₁_card]
  omega

/-- For every prime `p ≡ 3 (mod 8)`, `(2 * |A p| - |B p|) % 8 = 4`, so `2 * |A p| ≠ |B p|`. -/
lemma two_mul_A_ne_B_of_prime_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 8 = 3) :
    2 * (CongruentNumber.A p).ncard ≠ (CongruentNumber.B p).ncard := by
  have hA4 : (CongruentNumber.A p).ncard % 8 = 4 :=
    card_mod_eight_eq_four_of_prime_mod_eight_eq_three (c := 32) hp hp3 ⟨4, by norm_num⟩ (A_finite p)
  have hB4 : (CongruentNumber.B p).ncard % 8 = 4 :=
    card_mod_eight_eq_four_of_prime_mod_eight_eq_three (c := 8) hp hp3 ⟨1, by norm_num⟩ (B_finite p)
  omega

/-- Direct calculation at `n = 1`: `|A 1| = 2` and `|B 1| = 2`, so `2 * |A 1| ≠ |B 1|`. -/
lemma two_mul_A_one_ne_B_one :
    2 * (CongruentNumber.A 1).ncard ≠ (CongruentNumber.B 1).ncard := by
  have hA : CongruentNumber.A 1 = ({(0, 1, 0), (0, -1, 0)} : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.A, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      simp only [Nat.cast_one] at h
      have h2x : 2 * x ^ 2 ≤ 1 := by linarith [sq_nonneg y, sq_nonneg z]
      have hx0 : x = 0 := by
        have hx2 : x ^ 2 = 0 := by have := sq_nonneg x; omega
        exact sq_eq_zero_iff.mp hx2
      have hcz : 32 * z ^ 2 ≤ 1 := by linarith [sq_nonneg x, sq_nonneg y]
      have hz0 : z = 0 := by
        have hz2 : z ^ 2 = 0 := by have := sq_nonneg z; omega
        exact sq_eq_zero_iff.mp hz2
      subst x; subst z
      have hy2 : y ^ 2 = 1 := by linarith
      have hy1 : y = 1 ∨ y = -1 := by
        rcases mul_eq_zero.mp (show (y - 1) * (y + 1) = 0 by linear_combination hy2) with h1 | h2
        · left; linarith
        · right; linarith
      rcases hy1 with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  have hB : CongruentNumber.B 1 = ({(0, 1, 0), (0, -1, 0)} : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.B, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      simp only [Nat.cast_one] at h
      have h2x : 2 * x ^ 2 ≤ 1 := by linarith [sq_nonneg y, sq_nonneg z]
      have hx0 : x = 0 := by
        have hx2 : x ^ 2 = 0 := by have := sq_nonneg x; omega
        exact sq_eq_zero_iff.mp hx2
      have hcz : 8 * z ^ 2 ≤ 1 := by linarith [sq_nonneg x, sq_nonneg y]
      have hz0 : z = 0 := by
        have hz2 : z ^ 2 = 0 := by have := sq_nonneg z; omega
        exact sq_eq_zero_iff.mp hz2
      subst x; subst z
      have hy2 : y ^ 2 = 1 := by linarith
      have hy1 : y = 1 ∨ y = -1 := by
        rcases mul_eq_zero.mp (show (y - 1) * (y + 1) = 0 by linear_combination hy2) with h1 | h2
        · left; linarith
        · right; linarith
      rcases hy1 with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  have hAc : (CongruentNumber.A 1).ncard = 2 := by
    rw [hA, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    simp
  have hBc : (CongruentNumber.B 1).ncard = 2 := by
    rw [hB, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    simp
  rw [hAc, hBc]
  norm_num

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R2.H2 := by
  intro hcont hnonvanish hzero n hsq hodd hmod
  obtain ⟨L, hLan, hLser⟩ := hcont n hsq hodd hmod
  refine ⟨L, hLan, hLser, ?_⟩
  have hconst_of_iff :
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard) →
      ∃ Ω : ℂ, Ω ≠ 0 ∧
        L 1 = Ω * ((2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard) ^ 2 := by
    intro hiff
    by_cases hcount : 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hiff.mpr hcount]
      have hcast : ((2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard) = 0 := by
        rw [sub_eq_zero]
        exact_mod_cast hcount
      rw [hcast]
      ring
    · have hLne : L 1 ≠ 0 := fun h => hcount (hiff.mp h)
      let D : ℂ := ((2 * (CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard : ℤ)
      have hDZ : (2 * (CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard ≠ 0 := by omega
      have hDne : D ≠ 0 := Int.cast_ne_zero.mpr hDZ
      have hDne' : (2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard ≠ 0 := by
        simpa [D] using hDne
      refine ⟨L 1 / D ^ 2, div_ne_zero hLne (pow_ne_zero 2 hDne), ?_⟩
      dsimp [D]
      push_cast
      field_simp [hDne']
  by_cases h1 : n = 1
  · subst n
    have hLne : L 1 ≠ 0 := hnonvanish 1 (Or.inl rfl) L hLan hLser
    exact hconst_of_iff ⟨fun h => (hLne h).elim, fun h => (two_mul_A_one_ne_B_one h).elim⟩
  · by_cases hp3 : n.Prime ∧ n % 8 = 3
    · have hLne : L 1 ≠ 0 := hnonvanish n (Or.inr hp3) L hLan hLser
      have hne_count := two_mul_A_ne_B_of_prime_mod_eight_eq_three hp3.1 hp3.2
      exact hconst_of_iff ⟨fun h => (hLne h).elim, fun h => (hne_count h).elim⟩
    · have hn1 : 1 < n := by
        have hne0 := hsq.ne_zero
        omega
      have hcase : (1 < n ∧ n % 8 = 1) ∨ (n % 8 = 3 ∧ ¬ n.Prime) := by
        rcases hmod with hm1 | hm3
        · exact Or.inl ⟨hn1, hm1⟩
        · exact Or.inr ⟨hm3, fun hp => hp3 ⟨hp, hm3⟩⟩
      exact hconst_of_iff (hzero n hsq hodd hcase L hLan hLser)

end OMA.R_CongruentNumber_Tunnell_odd_R2_H2_R2
