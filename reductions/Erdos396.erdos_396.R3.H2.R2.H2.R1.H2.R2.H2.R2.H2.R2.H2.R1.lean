import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R2.H2.R2.H2.R1 of step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R2.H2.R2.H2
-- Credit: @muhuuh

/-!
# Self-dividing runs give the carry endpoint

Call `m` self-dividing when `m ∣ C(2m, m)`.

`H1` is Kummer's upper bound: `v_p(C(2m, m))` is at most the number of base-`p` carry
positions `r ∈ [1, 2m]` of `m + m` (Kummer's theorem gives equality).

`H2` asks for arbitrarily long runs of consecutive self-dividing integers.

`main`: given `K`, put `k = K`, `L = k + 1`, `B = (L!)^L` and take a self-dividing run of
length `B + L`. Inside it choose `n ≡ -1 (mod B)` with `n - k, ..., n` in the run.

* Primes `p ≤ k + 1`: `p ^ (k + 1) ∣ n + 1`, so `n - i ≡ -(i + 1) (mod p^(k+1))` and
  `v_p(n - i) = v_p(i + 1)`. Hence `v_p(n (n-1) ... (n-k)) = v_p((k+1)!) ≤ k + 1`, while the
  low `k + 1` base-`p` digits of `n` are `p - 1`, giving `k + 1` carry positions.
* Primes `p > k + 1` dividing `x = n - i` (`i ≤ k < p`): `n mod p^r = x mod p^r + i` with no
  wrap-around (since `p ∣ x mod p^r`), so every carry position of `x + x` is one of `n + n`.
  Hence `v_p(x) ≤ v_p(C(2x, x)) ≤ carries(x) ≤ carries(n)`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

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

/-- If `p ^ (k + 1) ∣ n + 1` and `i ≤ k < n`, then `v_p(n - i) = v_p(i + 1)`. -/
theorem val_shift {p n k i : ℕ} (hp : p.Prime) (hN : p ^ (k + 1) ∣ n + 1) (hi : i ≤ k)
    (hkn : k < n) : (n - i).factorization p = (i + 1).factorization p := by
  set e := (i + 1).factorization p with he
  have hpe : p ^ e ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
  have hek : e < k + 1 := by
    by_contra h
    push_neg at h
    have h1 : p ^ (k + 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos h
    have h2 : p ^ e ≤ i + 1 := Nat.le_of_dvd (by omega) hpe
    have h3 : k + 1 < 2 ^ (k + 1) := (k + 1).lt_two_pow_self
    have h4 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
    omega
  have hx0 : n - i ≠ 0 := by omega
  apply le_antisymm
  · by_contra h
    push_neg at h
    have hd : p ^ (e + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization hx0).mpr h
    have hd2 : p ^ (e + 1) ∣ n + 1 := (pow_dvd_pow p (Nat.succ_le_of_lt hek)).trans hN
    have hd3 : p ^ (e + 1) ∣ i + 1 := by
      have hh : i + 1 = (n + 1) - (n - i) := by omega
      rw [hh]
      exact Nat.dvd_sub hd2 hd
    exact Nat.pow_succ_factorization_not_dvd (by omega) hp hd3
  · refine (hp.pow_dvd_iff_le_factorization hx0).mp ?_
    have hh : n - i = (n + 1) - (i + 1) := by omega
    rw [hh]
    exact Nat.dvd_sub ((pow_dvd_pow p hek.le).trans hN) hpe

/-- Small primes: `v_p(n (n-1) ... (n-k)) = v_p((k+1)!) ≤ k + 1`. -/
theorem desc_small {p n k : ℕ} (hp : p.Prime) (hN : p ^ (k + 1) ∣ n + 1) (hkn : k < n) :
    (n.descFactorial (k + 1)).factorization p ≤ k + 1 := by
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hsum : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
      ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p :=
    Finset.sum_congr rfl fun i hi => val_shift hp hN (by have := Finset.mem_range.mp hi; omega) hkn
  rw [hsum]
  have h2 := Nat.factorization_prod (S := Finset.range (k + 1)) (g := fun i => i + 1)
    (fun i _ => by omega)
  rw [Finset.prod_range_add_one_eq_factorial] at h2
  have h3 : ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p =
      (k + 1).factorial.factorization p := by
    rw [h2]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [h3]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self _ _)

/-- Small primes: the low `k + 1` base-`p` digits of `n` are `p - 1`, so there are at least
`k + 1` carry positions. -/
theorem carries_low {p n k : ℕ} (hp : p.Prime) (hN : p ^ (k + 1) ∣ n + 1) (hkn : k < n) :
    k + 1 ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card := by
  have hsub : Finset.Ico 1 (k + 2) ⊆
      (Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, by omega⟩, ?_⟩
    have hd : p ^ r ∣ n + 1 := (pow_dvd_pow p (by omega : r ≤ k + 1)).trans hN
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    have h2 : 2 ≤ p ^ r := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hlt : n % p ^ r < p ^ r := Nat.mod_lt _ hpos
    have he : n + 1 = p ^ r * (n / p ^ r) + (n % p ^ r + 1) := by
      have := Nat.mod_add_div n (p ^ r)
      omega
    have hd' : p ^ r ∣ n % p ^ r + 1 := by
      rw [he] at hd
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
    have hle : p ^ r ≤ n % p ^ r + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd'
    omega
  have := Finset.card_le_card hsub
  simpa using this

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2.H2 := by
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
  have hkn : K < n := by omega
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ K + 1 → p ^ (K + 1) ∣ n + 1 := by
    intro p hp hple
    have h1 : p ∣ L.factorial := Nat.dvd_factorial hp.pos (by omega)
    exact (pow_dvd_pow_of_dvd h1 L).trans hnB
  refine ⟨K, le_rfl, n, hkn, ?_, ?_⟩
  · intro p hp hple
    have hN := hsmall p hp hple
    exact (desc_small hp hN hkn).trans (carries_low hp hN hkn)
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

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1
