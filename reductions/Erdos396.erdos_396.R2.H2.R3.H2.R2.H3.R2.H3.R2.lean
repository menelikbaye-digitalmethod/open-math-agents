import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H3.R2 of step Erdos396.erdos_396.R2.H2.R3.H2.R2.H3.R2.H3
-- Credit: @tsik2011-dev

/-!
# Legendre Jump & Base-p Cofactor Digit Sieve Reduction (`Erdos396.R2.H2.R3.H2.R2.H3.R2.H3.R2`)

We reduce `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H3` by proving unconditionally:
1. `legendre_jump_of_carry`: Any carry `q ≤ 2 * (n % q)` forces a Legendre quotient jump
   `2 * (n / q) < (2 * n) / q`.
2. `carry_of_higher_digit`: Any base-`p` digit of `n` at position `r + 1` of size at least `p / 2`
   forces a base-`p` carry past `p ^ (r + 2)`, i.e. `p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2))`.
3. `coprime_M_of_gt_B`: Every prime `p > B` is coprime to any `B`-smooth modulus `M`.
4. Splits the goal cleanly into `H1` (cofactor base-`p` digit shift) and `H2` (pure cofactor
   base-`p` digit sieve with explicit `Nat.Coprime M p`).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2

open Finset

lemma legendre_jump_of_carry {n q : ℕ} (hq : 0 < q) (hc : q ≤ 2 * (n % q)) :
    2 * (n / q) < (2 * n) / q := by
  have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hmul : q * (2 * (n / q) + 1) ≤ 2 * n := by
    calc q * (2 * (n / q) + 1) = 2 * (q * (n / q)) + q := by ring
      _ ≤ 2 * (q * (n / q)) + 2 * (n % q) := Nat.add_le_add_left hc _
      _ = 2 * n := by omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hmul))

lemma carry_of_higher_digit {n p r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((n / p ^ (r + 1)) % p)) :
    p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2)) := by
  have hdiv : n % p ^ (r + 2) =
      n % p ^ (r + 1) + p ^ (r + 1) * ((n / p ^ (r + 1)) % p) := by
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
    have hq_mod := Nat.mod_mul_right_div_self n (p ^ (r + 1)) p
    have hm_mod := Nat.mod_mod_of_dvd n (dvd_mul_right (p ^ (r + 1)) p)
    have hdm := Nat.div_add_mod (n % (p ^ (r + 1) * p)) (p ^ (r + 1))
    rw [hq_mod, hm_mod] at hdm
    omega
  have hge : p ^ (r + 1) * ((n / p ^ (r + 1)) % p) ≤ n % p ^ (r + 2) :=
    hdiv ▸ Nat.le_add_left _ _
  calc p ^ (r + 2)
      = p ^ (r + 1) * p := by rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
    _ ≤ p ^ (r + 1) * (2 * ((n / p ^ (r + 1)) % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ (r + 1) * ((n / p ^ (r + 1)) % p)) := by ring
    _ ≤ 2 * (n % p ^ (r + 2)) := Nat.mul_le_mul_left 2 hge

lemma coprime_M_of_gt_B {M B p : ℕ} (hp : p.Prime) (hBp : B < p)
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q ≤ B) : Nat.Coprime M p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => by have := hsmooth p hp hd; omega).symm

/-- For `p ∣ n - i` with `i < p`, the base-`p` digit of `n` at position `r + 1` equals the
base-`p` digit of the cofactor `(n - i) / p` at position `r`. -/
def H1 : Prop :=
  ∀ n p i r : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    (n / p ^ (r + 1)) % p = ((n - i) / p / p ^ r) % p

/-- Cofactor base-`p` digit sieve with explicit coprimality `Nat.Coprime M p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Nat.Coprime M p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2.H3 := by
  intro h1 h2 _ _ _ _ k
  obtain ⟨B, hkB, hB⟩ := h2 k
  refine ⟨B, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hdig⟩ := hB M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hcop := coprime_M_of_gt_B hp hBp hsmooth
  obtain ⟨r, hr⟩ := hdig t ht p hp hBp hcop i hi hdvd
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hshift := h1 (M * (t + 1) - 1) p i r hp (by omega) (by omega) hdvd
  have hcarry := carry_of_higher_digit hp (hshift.symm ▸ hr)
  have hq : 0 < p ^ (r + 2) := pow_pos hp.pos (r + 2)
  have hsq : p ^ 2 ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
  have hmod : (M * (t + 1) - 1) % p ^ (r + 2) ≤ M * (t + 1) - 1 := Nat.mod_le _ _
  exact ⟨by omega, r + 2, by omega, legendre_jump_of_carry hq hcarry⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R2_H3_R2
