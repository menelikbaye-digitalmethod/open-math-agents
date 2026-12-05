import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib.Tactic

/-!
Erdos 396, step `R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H1` (the medium-prime Lucas carry).

Statement: for a prime `p`, `i < p`, `i ≤ n`, `p ∣ n - i` and `p ≤ 2 i`, the prime `p` divides the
central binomial coefficient `C(2n, n)`.

This is Kummer's theorem read at the unit digit: writing `n = p*k + i` (possible because `p ∣ n - i`
and `i < p`), the units digit of `n` in base `p` is `i`, so doubling `n` carries at the units digit
because `2i ≥ p`. Kummer expresses `v_p(choose (2n) n)` as the number of base-`p` carries, and the
`j = 1` term of that count is already at least one. Everything below is elementary: no analysis, no
case distinction on `p` versus `2k`.
-/

namespace OMA.Erdos396H1

/-- Kummer's theorem specialised to `v_p(choose (n+n) n)`: the valuation counts the digits `j` for
which `p^j ≤ n % p^j + n % p^j` (a carry at position `j`). -/
theorem padicValNat_centralBinom_eq_card (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    padicValNat p n.centralBinom
      = ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact padicValNat_choose' (p := p) (n := n) (k := n) (b := b) hb

/-- If `p` is prime, `i < p`, `i ≤ n` and `p ∣ n - i`, then the units digit of `n` in base `p` is `i`. -/
theorem mod_eq_of_dvd_sub {p n i : ℕ} (hip : i < p) (hin : i ≤ n) (hdvd : p ∣ n - i) :
    n % p = i := by
  obtain ⟨k, hk⟩ : ∃ k, n - i = p * k := ⟨(n - i) / p, (Nat.mul_div_cancel' hdvd).symm⟩
  have hn : n = p * k + i := by omega
  rw [hn, show p * k + i = i + p * k by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]

/-- **The medium-prime carry.** For `p` prime with `i < p ≤ 2i`, `i ≤ n` and `p ∣ n - i`, the prime
`p` divides `centralBinom n`. -/
theorem dvd_centralBinom_of_le_two_mul (p n i : ℕ) (hp : p.Prime) (hip : i < p) (hin : i ≤ n)
    (hdvd : p ∣ n - i) (hpi : p ≤ 2 * i) : p ∣ n.centralBinom := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : n % p = i := mod_eq_of_dvd_sub hip hin hdvd
  have hmem : 1 ∈ (Finset.Ico 1 (Nat.log p (n + n) + 2)).filter
      (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_rfl, by omega⟩, ?_⟩
    simp only [Nat.pow_one, hmod]
    omega
  have hcard : 0 < ((Finset.Ico 1 (Nat.log p (n + n) + 2)).filter
      (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card :=
    Finset.card_pos.mpr ⟨1, hmem⟩
  have hv : 1 ≤ padicValNat p n.centralBinom := by
    rw [padicValNat_centralBinom_eq_card p n (Nat.log p (n + n) + 2) hp (by omega)]
    omega
  have := (padicValNat_dvd_iff_le (p := p) (a := n.centralBinom) (n := 1)
    (Nat.centralBinom_ne_zero n)).mpr hv
  simpa using this

end OMA.Erdos396H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 :=
  fun p n i hp hip hin hdvd hpi =>
    OMA.Erdos396H1.dvd_centralBinom_of_le_two_mul p n i hp hip hin hdvd hpi
