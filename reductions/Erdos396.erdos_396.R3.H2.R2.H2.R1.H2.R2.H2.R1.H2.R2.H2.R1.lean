import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R2.H2
-- Credit: @muhuuh

/-!
# Self-dividing runs give the carry endpoint

Call `m` self-dividing when `m ∣ C(2m, m)`.

`H1` is Kummer's upper bound: `v_p(C(2m, m))` is at most the number of base-`p` carry
positions `r ∈ [1, 2m]` of `m + m` (Kummer's theorem gives equality).

`H2` asks for arbitrarily long runs of consecutive self-dividing integers.

`main`: given `K`, put `k = K`, `L = k + 1`, `B = (L!)^L` and take a self-dividing run of
length `B + L`. Inside it choose `n ≡ -1 (mod B)` with `n - k, ..., n` in the run. Every
prime `p ≤ k + 1` divides `L!`, so `p ^ (k + 1) ∣ B ∣ n + 1`. For a prime `p > k + 1`
dividing `x = n - i` (`i ≤ k < p`), the residues satisfy `n mod p^r = x mod p^r + i` with no
wrap-around (since `p ∣ x mod p^r`), so every carry position of `x + x` is a carry position
of `n + n`. Hence `v_p(x) ≤ v_p(C(2x, x)) ≤ carries(x) ≤ carries(n)`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset

/-- Kummer (upper bound): `v_p(C(2m, m))` is at most the number of carry positions of `m + m`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    m.centralBinom.factorization p ≤
      ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card

/-- Arbitrarily long runs of consecutive integers `m` with `m ∣ C(2m, m)`. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

/-- Carry positions of `x + x` are carry positions of `(x + i) + (x + i)` when `p ∣ x`, `i < p`. -/
theorem carries_shift {p x i : ℕ} (hp : p.Prime) (hpx : p ∣ x) (hip : i < p) :
    ((Finset.Ico 1 (2 * x + 1)).filter fun r => p ^ r ≤ 2 * (x % p ^ r)).card ≤
      ((Finset.Ico 1 (2 * (x + i) + 1)).filter fun r => p ^ r ≤ 2 * ((x + i) % p ^ r)).card := by
  refine Finset.card_le_card fun r hr => ?_
  obtain ⟨hr, hcarry⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, by omega⟩, ?_⟩
  have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hpow : p ≤ p ^ r := Nat.le_self_pow (by omega) p
  have hrem : x % p ^ r < p ^ r := Nat.mod_lt _ (pow_pos hp.pos _)
  have hdm : p ∣ x % p ^ r := (Nat.dvd_mod_iff hpr).mpr hpx
  have hgap : p ≤ p ^ r - x % p ^ r :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hrem) (Nat.dvd_sub hpr hdm)
  have hiq : i < p ^ r := lt_of_lt_of_le hip hpow
  have hnowrap : x % p ^ r + i % p ^ r < p ^ r := by
    rw [Nat.mod_eq_of_lt hiq]
    omega
  rw [Nat.add_mod_of_add_mod_lt hnowrap, Nat.mod_eq_of_lt hiq]
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro kummer runs K
  set L := K + 1 with hL
  set B := L.factorial ^ L with hBdef
  have hB : 0 < B := pow_pos (Nat.factorial_pos L) L
  obtain ⟨v, hrun⟩ := runs (B + L)
  set a := v + L with ha
  set n := B * (a / B) + B - 1 with hn
  have hmod := Nat.mod_add_div a B
  have hr := Nat.mod_lt a hB
  have hn₁ : a ≤ n := by rw [hn]; omega
  have hn₂ : n < a + B := by rw [hn]; omega
  have hnB : B ∣ n + 1 := by
    refine ⟨a / B + 1, ?_⟩
    rw [hn, Nat.mul_add, Nat.mul_one]
    have : 1 ≤ B * (a / B) + B := by omega
    omega
  refine ⟨K, le_rfl, n, by omega, ?_, ?_⟩
  · intro p hp hple
    have h1 : p ∣ L.factorial := Nat.dvd_factorial hp.pos (by omega)
    exact (pow_dvd_pow_of_dvd h1 L).trans hnB
  · intro p hp hlt i hi
    by_cases hpx : p ∣ n - i
    · set x := n - i with hx
      have hxi : x + i = n := by omega
      have hx0 : x ≠ 0 := by omega
      have hself : x ∣ x.centralBinom := by
        have := hrun (x - v - 1) (by omega)
        rwa [show v + (x - v - 1) + 1 = x by omega] at this
      have hle := (Nat.factorization_le_iff_dvd hx0 (Nat.centralBinom_ne_zero x)).mpr hself p
      rw [← Nat.factorization_def x hp]
      have hs := carries_shift hp hpx (show i < p by omega)
      rw [hxi] at hs
      exact hle.trans ((kummer p x hp).trans hs)
    · rw [padicValNat.eq_zero_of_not_dvd hpx]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
