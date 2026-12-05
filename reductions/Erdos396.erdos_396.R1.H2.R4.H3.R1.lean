import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4

/-!
In a run of length D + L of integers N dividing their own central binomial
coefficient, choose a block of length L ending just before a multiple of D.
Taking D = (2L)!² lets H1 handle all primes up to 2L. For larger primes,
each carry of a block member m + j occurs above its valuation and survives
the shift back to m. This gives the excess carries required by the target.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

/-- Just below a multiple of the squared factorial, the window has the same
small-prime valuations as L!, and the terminal digits supply the needed carries. -/
def H1 : Prop :=
  ∀ L n : ℕ, 0 < L → L ≤ n → (2 * L).factorial ^ 2 ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ 2 * L →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

/-- The consecutive-run hypothesis also used in Erdos396.erdos_396.R3.H2.R4.H3.R1. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a : ℕ, ∀ j < K, (a + 1 + j) ∣ (a + 1 + j).centralBinom

/-- A carry of m+j survives subtraction of j. At a carrying position, the
distance of twice the residue from the odd prime power is a positive multiple
of p, so subtracting 2j cannot cross the threshold. -/
theorem carry_sub_shift {m j p s : ℕ} (hp : p.Prime) (hj : 2 * j < p)
    (hd : p ∣ m + j) (hs : 0 < s) (hc : p ^ s ≤ 2 * ((m + j) % p ^ s)) :
    p ^ s ≤ 2 * (m % p ^ s) := by
  let q := p ^ s
  let u := (m + j) % q
  have hq : 0 < q := pow_pos hp.pos _
  have hpq : p ∣ q := dvd_pow_self _ hs.ne'
  have hpu : p ∣ u := (Nat.dvd_mod_iff hpq).2 hd
  have hqu : q ≤ 2 * u := hc
  by_cases hj0 : j = 0
  · simpa [hj0] using hc
  have hodd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨z, hz⟩ := hodd
  have hgap : p ∣ 2 * u - q := Nat.dvd_sub (dvd_mul_of_dvd_right hpu 2) hpq
  have hmargin := Nat.le_of_dvd (by omega : 0 < 2 * u - q) hgap
  have huj : j ≤ u := by omega
  have hrepr : m = (u - j) + q * ((m + j) / q) := by
    have h := Nat.mod_add_div (m + j) q
    change u + q * ((m + j) / q) = m + j at h
    omega
  have hmod : m % q = u - j := by
    conv_lhs => rw [hrepr]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hq)
  change q ≤ 2 * (m % q)
  omega

theorem excess_of_self_dvd {m j p : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjp : 2 * j < p) (hd : p ∣ m + j)
    (hself : m + j ∣ (m + j).centralBinom) :
    (m + j).factorization p ≤
      ((Finset.Ioc ((m + j).factorization p) (Nat.log p (2 * m))).filter
        fun s => p ^ s ≤ 2 * (m % p ^ s)).card := by
  let N := m + j
  have hN : N ≠ 0 := by dsimp [N]; omega
  have hval := (Nat.factorization_le_iff_dvd hN (Nat.centralBinom_ne_zero N)).2 hself p
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (N + N)))] at hval
  apply hval.trans
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hs
  have hspos := (Finset.mem_Ico.mp hI).1
  have he : N.factorization p < s := by
    by_contra! hle
    have hz := Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hN).2 hle)
    rw [hz] at hc
    have := pow_pos hp.pos s
    omega
  have hc' := carry_sub_shift hp hjp hd hspos (by simpa [two_mul, N] using hc)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨he, Nat.le_log_of_pow_le hp.one_lt ?_⟩, hc'⟩
  exact hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4.H3 := by
  intro hsmall hruns k hk
  let L := k + 1
  let D := (2 * L).factorial ^ 2
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a, ha⟩ := hruns (D + L)
  let b := a + L + 1
  let t := D * (b / D + 1)
  have hbt : b < t := Nat.lt_mul_div_succ _ hD
  have htb : t ≤ b + D := by
    dsimp [t]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let m := t - (L + 1)
  have hem : m + L + 1 = t := by dsimp [m, b] at *; omega
  refine ⟨m, ?_, ?_⟩
  · apply hsmall L (m + L) (Nat.succ_pos k) (by omega)
    change D ∣ m + L + 1
    rw [hem]
    exact dvd_mul_right _ _
  · intro p hp hlarge j hj hjL hd
    change j ≤ L at hjL
    change 2 * L < p at hlarge
    apply excess_of_self_dvd hp hj (by omega) hd
    have hlo : a + 1 ≤ m + j := by dsimp [b] at hbt; omega
    have hhi : m + j - (a + 1) < D + L := by dsimp [b] at htb; omega
    have h := ha _ hhi
    rwa [show a + 1 + (m + j - (a + 1)) = m + j by omega] at h

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1
