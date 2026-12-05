import FormalConjectures.Wikipedia.BrocardConjecture

/-! A reduction of Brocard's conjecture to a finite verification and a local variance bound. -/

-- Credit: @perturbedmuffin
namespace OMA.R_Brocard_brocard_conjecture_R3

open Finset

/-- The finite Oppermann verification of Sorenson and Webster,
https://doi.org/10.1007/s40993-024-00589-4. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → m ≤ 70500000000000 →
  (∃ a : ℕ, a.Prime ∧ m^2 < a ∧ a < m*(m+1)) ∧
  (∃ b : ℕ, b.Prime ∧ m*(m+1) < b ∧ b < (m+1)^2)

/-- A localized variance bound for the prime Chebyshev function in length-`3p`
windows with starting points in the first `p` integers at and above `p^2`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 70500000000000 ≤ p →
  ∑ j ∈ range p,
    ((∑ r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime, Real.log r)
      - 3*(p : ℝ))^2 < (p : ℝ)^3

theorem four_primes {lo hi a b c d : ℕ} (la : lo < a)
    (ab : a < b) (bc : b < c) (cd : c < d) (dh : d < hi)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) :
    4 ≤ ((Ioo lo hi).filter Nat.Prime).card := by
  have hsub : ({a,b,c,d} : Finset ℕ) ⊆ (Ioo lo hi).filter Nat.Prime := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, by assumption⟩
  have hcard : ({a,b,c,d} : Finset ℕ).card = 4 := by
    simp [ab.ne, (ab.trans bc).ne, ((ab.trans bc).trans cd).ne, bc.ne, (bc.trans cd).ne, cd.ne]
  exact hcard ▸ card_le_card hsub

theorem log_bound {p : ℕ} (hp : 122 ≤ p) :
    3 * Real.log (((p+2)^2 : ℕ) : ℝ) ≤ p := by
  have hp' : (122 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 < (p : ℝ) + 2 := by linarith
  have h12 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
  have hscale := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 12))
  rw [Real.log_div hx.ne' (by norm_num)] at hscale
  push_cast
  rw [Real.log_pow]
  norm_num
  linarith

theorem four_primes_of_variance {p q : ℕ} (hp : 122 ≤ p) (hpq : p+2 ≤ q)
    (hvar : ∑ j ∈ range p,
    ((∑ r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime, Real.log r)
      - 3*(p : ℝ))^2 < (p : ℝ)^3) :
    4 ≤ ((Ioo (p^2) (q^2)).filter Nat.Prime).card := by
  let windowMass (j : ℕ) : ℝ :=
    ∑ r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime, Real.log r
  change ∑ j ∈ range p, (windowMass j - 3*(p : ℝ))^2 < (p : ℝ)^3 at hvar
  by_contra! hcard
  have hq2 : (p+2)^2 ≤ q^2 := Nat.pow_le_pow_left hpq 2
  have hwidth : p^2 + 4*p < (p+2)^2 := by nlinarith
  have hlog := log_bound hp
  have hlogpos : 0 ≤ Real.log (((p+2)^2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 1 ≤ p+2) 2)
  have hterm (j : ℕ) (hj : j ∈ range p) :
      (p : ℝ)^2 ≤ (windowMass j - 3*(p : ℝ))^2 := by
    have hj' : j < p := mem_range.mp hj
    have hsub : (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime ⊆
        (Ioo (p^2) (q^2)).filter Nat.Prime := by
      intro r hr
      simp only [mem_filter, mem_Ioc, mem_Ioo] at hr ⊢
      exact ⟨⟨by omega, by omega⟩, hr.2⟩
    have hwindow : ((Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime).card ≤ 3 :=
      (card_le_card hsub).trans (by omega)
    have hmass : windowMass j ≤ 3 * Real.log (((p+2)^2 : ℕ) : ℝ) := by
      unfold windowMass
      calc
        _ ≤ ∑ _r ∈ (Ioc (p^2+j) (p^2+j+3*p)).filter Nat.Prime,
            Real.log (((p+2)^2 : ℕ) : ℝ) := by
          apply sum_le_sum
          intro r hr
          simp only [mem_filter, mem_Ioc] at hr
          apply Real.log_le_log
          · exact_mod_cast hr.2.pos
          · exact_mod_cast (show r ≤ (p+2)^2 by omega)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast hwindow
    have hpnonneg : (0 : ℝ) ≤ p := by positivity
    nlinarith [sq_nonneg (windowMass j - 2*(p : ℝ)),
      mul_nonneg hpnonneg (sub_nonneg.mpr (hmass.trans hlog))]
  have hs := sum_le_sum hterm
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  rw [← pow_succ'] at hs
  exact (not_lt_of_ge hs) hvar

theorem main : H1 → H2 → type_of% @Brocard.brocard_conjecture := by
  intro finite variance n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  change 4 ≤ ((Ioo (p^2) (q^2)).filter Nat.Prime).card
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : 3 ≤ p := Nat.nth_prime_one_eq_three ▸ mono.monotone hn
  have hpq : p < q := mono (Nat.lt_succ_self n)
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have qp : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n+1)
  obtain ⟨i, hi⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := qp.odd_of_ne_two (by omega)
  have hgap : p+2 ≤ q := by omega
  by_cases hsmall : p < 70500000000000
  · obtain ⟨⟨a, pa, la, ua⟩, ⟨b, pb, lb, ub⟩⟩ := finite p (by omega) (by omega)
    obtain ⟨⟨c, pc, lc, uc⟩, ⟨d, pd, ld, ud⟩⟩ := finite (p+1) (by omega) (by omega)
    have hbound : (p+1+1)^2 ≤ q^2 := Nat.pow_le_pow_left hgap 2
    exact four_primes la (ua.trans lb) (ub.trans lc) (uc.trans ld) (ud.trans_le hbound)
      pa pb pc pd
  · exact four_primes_of_variance (by omega) hgap (variance p pp (by omega))

end OMA.R_Brocard_brocard_conjecture_R3
