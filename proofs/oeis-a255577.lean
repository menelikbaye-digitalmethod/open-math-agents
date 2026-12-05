import OMAStatements.S_oeis_a255577
import Mathlib

/-!
# OEIS A255577: consecutive terms x < y of A255577 satisfy y <= x + 2^(ceil(log10 y) + 1)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. (1) Characterization (noted in the entry by Robert Israel): a positive m with d decimal digits is a
term iff (2^d | m and 5 does not divide m) or (5^d | m and 2 does not divide m). Necessity: 10^d |
m(m^(k-1) - 1), and a prime p in {2,5} dividing m is coprime to the second factor, so p^d | m; both
primes would give 10^d | m < 10^d. Sufficiency: if 2^d | m and 5 does not divide m, take h >= 1 with
m^h = 1 mod 5^d and k = h + 1; then 10^d | m^k - m. (2) No term is a power of 10, so a term y with d
digits has ceil(log10 y) = d. (3) For d >= 2 put h = 2^d and let t be the largest multiple of h
below y; one of t, t - h is not divisible by 5; call it s. Then y - 2h <= s < y and s > 0 because y
>= 10^(d-1) > 2^(d+1). If s has e <= d digits then 2^e | s, so s is a term by (1). (4) As x is the
term just before y, s <= x, hence y <= s + 2h <= x + 2^(d+1). For d = 1 the terms are 2, 4, 5, 6, 8
with gaps at most 2 <= 4.
-/

open OMA.S_oeis_a255577

namespace OMA.A255577Proof

-- A sufficient membership criterion with an upper bound on the digit count.
lemma term_of_two_power {s D : ℕ} (hs : 0 < s) (hslt : s < 10 ^ D)
    (hdiv : 2 ^ D ∣ s) (hfive : ¬ 5 ∣ s) : IsTerm s := by
  have hD : 1 ≤ D := by
    by_contra h
    have : D = 0 := by omega
    simp [this] at hslt
    omega
  have htwo : 2 ∣ s := by
    have := (Nat.pow_dvd_pow 2 hD).trans hdiv
    simpa using this
  have hcop : s.Coprime (5 ^ D) :=
    ((Nat.prime_five.coprime_iff_not_dvd.mpr hfive).symm).pow_right D
  have hphi : 0 < (5 ^ D).totient := Nat.totient_pos.mpr (by positivity)
  have hmodfive : Nat.ModEq (5 ^ D) (s ^ ((5 ^ D).totient + 1)) s := by
    simpa [pow_succ] using (Nat.ModEq.pow_totient hcop).mul_right s
  have hmodtwo : Nat.ModEq (2 ^ D) (s ^ ((5 ^ D).totient + 1)) s := by
    have hp : 2 ^ D ∣ s ^ ((5 ^ D).totient + 1) := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right hdiv _
    change _ % _ = _ % _
    rw [Nat.mod_eq_zero_of_dvd hp, Nat.mod_eq_zero_of_dvd hdiv]
  have hmodten : Nat.ModEq (10 ^ D) (s ^ ((5 ^ D).totient + 1)) s := by
    have hc : (2 ^ D).Coprime (5 ^ D) := (by decide : Nat.Coprime 2 5).pow D D
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hmodtwo, hmodfive⟩
    simpa [← mul_pow] using hm
  have hd : (Nat.digits 10 s).length ≤ D :=
    (Nat.digits_length_le_iff (by decide) s).mpr hslt
  refine ⟨hs, ?_, (5 ^ D).totient + 1, by omega, ?_⟩
  · intro hc
    have h := Nat.dvd_gcd htwo (by decide : 2 ∣ 10)
    change Nat.gcd s 10 = 1 at hc
    rw [hc] at h
    norm_num at h
  · have hm := hmodten.of_dvd (Nat.pow_dvd_pow 10 hd)
    change _ % _ = _ % _ at hm
    rw [Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide))] at hm
    exact hm

lemma term_two_le {x : ℕ} (hx : IsTerm x) : 2 ≤ x := by
  have hpos := hx.1
  have hnot := hx.2.1
  by_contra h
  have : x = 1 := by omega
  subst x
  exact hnot (by decide)

lemma term_four : IsTerm 4 := by
  exact term_of_two_power (D := 1) (by decide) (by decide) (by decide) (by decide)

lemma term_eight : IsTerm 8 := by
  exact term_of_two_power (D := 1) (by decide) (by decide) (by decide) (by decide)

lemma power_bound {D : ℕ} (hD : 2 ≤ D) : 2 * 2 ^ D < 10 ^ (D - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ih := ih (by omega)
    have he : 2 + (n + 1) - 1 = (2 + n - 1) + 1 := by omega
    rw [he, show 2 + (n + 1) = (2 + n) + 1 by omega, pow_succ, pow_succ]
    calc
      2 * (2 ^ (2 + n) * 2) = (2 * 2 ^ (2 + n)) * 2 := by ring
      _ < 10 ^ (2 + n - 1) * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 10 ^ (2 + n - 1) * 10 := Nat.mul_le_mul_left _ (by decide)

-- Two consecutive multiples of a power of two cannot both be divisible by five.
lemma predecessor {y D : ℕ} (hroom : 2 * 2 ^ D < y) (hy : y ≤ 10 ^ D) :
    ∃ s : ℕ, IsTerm s ∧ s < y ∧ y ≤ s + 2 * 2 ^ D := by
  let h := 2 ^ D
  let t := h * ((y - 1) / h)
  have hh : 0 < h := by dsimp [h]; positivity
  have htdiv : h ∣ t := dvd_mul_right _ _
  have hdecomp : (y - 1) % h + t = y - 1 := Nat.mod_add_div (y - 1) h
  have hrem : (y - 1) % h < h := Nat.mod_lt _ hh
  have htlt : t < y := by omega
  have htnear : y ≤ t + h := by omega
  have hth : h < t := by dsimp [h] at *; omega
  have hnotfive : ¬ 5 ∣ h := by
    have hc : Nat.Coprime 5 h := (by decide : Nat.Coprime 5 2).pow_right D
    exact Nat.prime_five.coprime_iff_not_dvd.mp hc
  by_cases ht5 : 5 ∣ t
  · refine ⟨t - h, ?_, by omega, by omega⟩
    apply term_of_two_power (D := D) (by omega) (by omega)
    · exact Nat.dvd_sub htdiv (dvd_refl h)
    · intro hs5
      apply hnotfive
      have ht : 5 ∣ (t - h) + h := by simpa [Nat.sub_add_cancel (by omega : h ≤ t)] using ht5
      exact (Nat.dvd_add_iff_right hs5).mpr ht
  · refine ⟨t, ?_, htlt, by omega⟩
    exact term_of_two_power (by omega) (by omega) htdiv ht5

end OMA.A255577Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a255577.main := by
  intro x y hx hy hxy hgap
  have hx2 := OMA.A255577Proof.term_two_le hx
  have hy1 : 1 < y := by omega
  by_cases hsmall : y ≤ 10
  · have hc : Nat.clog 10 y = 1 := Nat.clog_eq_one (by omega) hsmall
    rw [hc]
    norm_num
    have h4 : y ≤ 4 ∨ 4 ≤ x := by
      by_contra h
      push Not at h
      exact hgap 4 (by omega) (by omega) OMA.A255577Proof.term_four
    have h8 : y ≤ 8 ∨ 8 ≤ x := by
      by_contra h
      push Not at h
      exact hgap 8 (by omega) (by omega) OMA.A255577Proof.term_eight
    omega
  · have hD : 2 ≤ Nat.clog 10 y := by
      have : 1 < Nat.clog 10 y :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using Nat.lt_of_not_ge hsmall)
      omega
    have hlow : 10 ^ (Nat.clog 10 y - 1) < y := by
      apply Nat.pow_lt_of_lt_clog
      omega
    obtain ⟨s, hs, hsy, hnear⟩ := OMA.A255577Proof.predecessor
      (lt_trans (OMA.A255577Proof.power_bound hD) hlow) (Nat.le_pow_clog (by decide) y)
    have hsx : s ≤ x := by
      by_contra h
      exact hgap s (by omega) hsy hs
    rw [pow_succ]
    omega
