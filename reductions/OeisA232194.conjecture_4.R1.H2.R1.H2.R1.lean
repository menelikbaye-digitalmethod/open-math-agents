import OMAReductions.R_OeisA232194_conjecture_4_R1_H2_R1

-- Reduction OeisA232194.conjecture_4.R1.H2.R1.H2.R1 of step OeisA232194.conjecture_4.R1.H2.R1.H2
-- Credit: @Alewawa

/-!
# Criba de los valores cuadráticos para `n > 4000`

Por debajo de `(n + 1)^3`, un compuesto sin factores primos hasta `n`
es producto de dos primos mayores que `n`.
-/

namespace OMA.R_OeisA232194_conjecture_4_R1_H2_R1_H2_R1

private def candidate (n x : ℕ) : ℕ :=
  n * x ^ 2 + (n - x)

private def sifted (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun x => n < (candidate n x).minFac

private def largeSemiprime (n x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ n < q ∧ p * q = candidate n x

private noncomputable def semiprimes (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (largeSemiprime n)

/-- La criba hasta `n` deja al menos un candidato. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < (sifted n).card

/-- Los productos de dos primos mayores que `n` ocupan a lo sumo tres cuartos de la criba. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 4 * (semiprimes n).card ≤ 3 * (sifted n).card

private theorem largeSemiprime_of_not_prime {n m : ℕ}
    (hm : 1 < m) (hbound : m < (n + 1) ^ 3)
    (hsift : n < m.minFac) (hcomp : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ n < q ∧ p * q = m := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p * q = m := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hnp : n < p := hsift
  have hp_le_q : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have hq : 1 < q := lt_of_lt_of_le hp.two_le hp_le_q
  have hqmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd q) (hpq ▸ dvd_mul_left q p))
  have hnq : n < q := hnp.trans_le hp_le_q
  have hqp : q.Prime := by
    by_contra hqc
    have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqc
    have hp' : n + 1 ≤ p := by omega
    have hmin' : n + 1 ≤ q.minFac := hp'.trans hqmin
    have hcub : (n + 1) ^ 3 ≤ p * q := by
      calc
        (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
        _ ≤ p * q.minFac ^ 2 := Nat.mul_le_mul hp' (Nat.pow_le_pow_left hmin' 2)
        _ ≤ p * q := Nat.mul_le_mul_left p hsq
    exact (not_le_of_gt hbound) (hpq ▸ hcub)
  exact ⟨p, q, hp, hqp, hnp, hnq, hpq⟩

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_4_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn
  have hcard : (semiprimes n).card < (sifted n).card := by
    have hsurv := h1 n hn
    have hsemi := h2 n hn
    omega
  obtain ⟨x, hx, hxsemi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hxrange, hxsift⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxpos, hxlt⟩ := Finset.mem_Ico.mp hxrange
  have hbound : candidate n x < (n + 1) ^ 3 := by
    have hsq : x ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hxlt.le 2
    have hprod := Nat.mul_le_mul_left n hsq
    unfold candidate
    have hsub : n - x ≤ n := Nat.sub_le _ _
    nlinarith
  have hp : (candidate n x).Prime := by
    by_contra hcomp
    have hm : 1 < candidate n x := by
      have hfac : 1 ≤ x ^ 2 := one_le_pow₀ hxpos
      have hprod : n ≤ n * x ^ 2 := Nat.le_mul_of_pos_right n hfac
      unfold candidate
      omega
    have hlarge : largeSemiprime n x :=
      largeSemiprime_of_not_prime hm hbound hxsift hcomp
    apply hxsemi
    unfold semiprimes
    exact Finset.mem_filter.mpr ⟨hxrange, hlarge⟩
  exact ⟨x, n - x, hxpos, by omega, by omega, hp⟩

end OMA.R_OeisA232194_conjecture_4_R1_H2_R1_H2_R1
