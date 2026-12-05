import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-! Recover a simple prime and a repeated prime power from their common cofactor
using the reduced unitary divisor sum. -/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2

-- Cancel the common scale of sigma*(m) and 2m.  The two deleted components
-- are uniquely recoverable from this reduced fraction.
lemma recover_pair {s m p k x : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hk : 2 ≤ k) (hx : 2 < x) (hpx : p + 1 = k * x)
    (hbal : s * (k * (x + 1)) = (2*m) * p) :
    let g := s.gcd (2*m)
    s / g = p ∧ 2*m / g = k*(x+1) ∧ 2*m / g - s / g - 1 = k ∧
      (s / g + 1) / (2*m / g - s / g - 1) = x := by
  have hkp : k < p := by nlinarith [Nat.mul_le_mul_left k (show 3 ≤ x by omega)]
  have hxp : x+1 < p := by nlinarith [Nat.mul_le_mul_right x hk]
  have hc : p.Coprime (k*(x+1)) := Nat.coprime_mul_iff_right.mpr
    ⟨hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega : 0 < k) h; omega),
     hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (Nat.succ_pos x) h; omega)⟩
  obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_right
    (show p ∣ s * (k*(x+1)) by rw [hbal]; exact dvd_mul_left _ _)
  have hscale : 2*m = k*(x+1)*t := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← hbal, ht]
    ring
  have ht0 : 0 < t := by by_contra! h; interval_cases t; simp_all
  have hg : s.gcd (2*m) = t := by rw [ht, hscale, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
  dsimp only
  rw [hg, ht, hscale, Nat.mul_div_cancel _ ht0, Nat.mul_div_cancel _ ht0]
  have hsub : k*(x+1)-p-1 = k := by rw [Nat.mul_add, Nat.mul_one, ← hpx]; omega
  rw [hsub, hpx, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The reduced numerator is supplied by the power of two.
def H1 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ,
    let s := ∏ r ∈ m.primeFactors, (1 + r ^ m.factorization r)
    let g := s.gcd (2*m)
    let p := s/g
    let k := 2*m/g - p - 1
    let x := (p+1)/k
    let n := m*p*x
    p.Prime → 2 ≤ k → 2 ∣ k → p+1 = k*x → p ∉ m.primeFactors →
    4 ≤ n.factorization 2 →
    4 ≤ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)).card →
    ordCompl[2] (p+1) ∣ (∏ t ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1), t ^ n.factorization t) →
    (∃ d : ℕ, 0 < d ∧ d ∣ m.factorization 2 ∧ Odd (m.factorization 2 / d) ∧
      orderOf (2 : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ 2^d+1) →
    ∀ q e : ℕ, q.Prime → 2 ≤ e → x = q^e → q ∉ m.primeFactors → q ≤ B

-- An odd component supplies the reduced numerator.
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ,
    let s := ∏ r ∈ m.primeFactors, (1 + r ^ m.factorization r)
    let g := s.gcd (2*m)
    let p := s/g
    let k := 2*m/g - p - 1
    let x := (p+1)/k
    let n := m*p*x
    p.Prime → 2 ≤ k → 2 ∣ k → p+1 = k*x → p ∉ m.primeFactors →
    4 ≤ n.factorization 2 →
    4 ≤ (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)).card →
    ordCompl[2] (p+1) ∣ (∏ t ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1), t ^ n.factorization t) →
    (¬ p ∣ 2^m.factorization 2 + 1) →
    (∃ r ∈ m.primeFactors, r ≠ 2 ∧ ∃ d : ℕ, 0 < d ∧ d ∣ m.factorization r ∧ Odd (m.factorization r / d) ∧
      orderOf (r : ZMod p) = 2*d ∧ 2*d ∣ p-1 ∧ p ∣ r^d+1) →
    ∀ q e : ℕ, q.Prime → 2 ≤ e → x = q^e → q ∉ m.primeFactors → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨B, htwo⟩ ⟨C, hodd⟩
  refine ⟨max B C, ?_⟩
  intro n hn S R c T hS _ htwoExp p hp q hq hshift
  obtain ⟨hpS, _, hcore⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, hp2, hpe⟩ := Finset.mem_filter.mp hpS
  obtain ⟨hqn, hq2, hqe⟩ := Finset.mem_filter.mp hq
  have pp := Nat.prime_of_mem_primeFactors hpn
  have qp := Nat.prime_of_mem_primeFactors hqn
  have hpq : p ≠ q := fun h => hqe (h ▸ hpe)
  have hqpos := (qp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hqn)
  have he : 2 ≤ n.factorization q := by omega
  let x := q ^ n.factorization q
  have hx : 2 < x := by
    have h := Nat.pow_le_pow_right qp.pos he
    have := qp.two_le
    dsimp [x]
    nlinarith [sq_nonneg (q:ℤ)]
  obtain ⟨j, hj⟩ := hshift
  let k := 2*j
  have hpx : p+1 = k*x := by simpa [k,x,mul_assoc,mul_left_comm,mul_comm] using hj
  have hjpos : 0 < j := by
    by_contra! hj0
    have hz : j = 0 := by omega
    rw [hz,mul_zero] at hj
    omega
  have hk : 2 ≤ k := by dsimp [k]; omega
  let U := (n.primeFactors.erase p).erase q
  have hU : U ⊆ n.primeFactors := fun r hr => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hqmem : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hqn⟩
  let m := ∏ r ∈ U, r ^ n.factorization r
  let s := ∏ r ∈ U, (1+r ^ n.factorization r)
  have hm : 0 < m := Nat.pos_of_ne_zero (ppart_ne_zero hU)
  have hfac : m.primeFactors = U := primeFactors_ppart hU
  have hem (r : ℕ) (hr : r ∈ U) : m.factorization r = n.factorization r := by
    simpa [m,hr] using factorization_ppart hU r
  have hsig : (∏ r ∈ m.primeFactors, (1+r ^ m.factorization r)) = s := by
    rw [hfac]
    exact Finset.prod_congr rfl (fun r hr => by rw [hem r hr])
  have hprod (f : ℕ → ℕ) : f p * (f q * ∏ r ∈ U, f r) = ∏ r ∈ n.primeFactors, f r := by
    rw [Finset.mul_prod_erase _ _ hqmem, Finset.mul_prod_erase _ _ hpn]
  have hnfac : m*p*x = n := by
    have h := (hprod (fun r => r ^ n.factorization r)).trans (prod_primeFactors_pow_self hn.2.ne')
    simpa [m,x,hpe,mul_comm,mul_left_comm,mul_assoc] using h
  have hsum := (hprod (fun r => 1+r ^ n.factorization r)).trans
    ((sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2)
  change (1+p^n.factorization p)*((1+x)*s) = 2*n at hsum
  rw [hpe,pow_one,add_comm 1 p,hpx,← hnfac] at hsum
  have hbal : s*(k*(x+1)) = (2*m)*p := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < x)
    calc
      _ = (k*x)*((1+x)*s) := by ring
      _ = _ := by rw [hsum]; ring
  obtain ⟨hnum,hden,hgap,hcand⟩ := recover_pair hm pp hk hx hpx hbal
  have hquot : (p+1)/k = x := Nat.div_eq_of_eq_mul_left (by omega) (hpx.trans (Nat.mul_comm _ _))
  have hpdiv : p ∣ s := by
    rw [← hnum]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hpnm : p ∉ m.primeFactors := by simp [hfac,U]
  have hqnm : q ∉ m.primeFactors := by simp [hfac,U]
  have bridge (D : ℕ)
      (bound : ∀ q e : ℕ, q.Prime → 2 ≤ e → x = q ^ e →
        q ∉ m.primeFactors → q ≤ D) : q ≤ D :=
    bound q _ qp he rfl hqnm
  have hh (r : ℕ) (hdiv : p ∣ r ^ m.factorization r + 1)
      (hr : r ∈ m.primeFactors) :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1.half_order pp hp2
      ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hm.ne' |>.mp
        (Nat.dvd_of_mem_primeFactors hr)) hdiv
  by_cases ht : p ∣ 2 ^ m.factorization 2 + 1
  · have h2mem : 2 ∈ m.primeFactors := by
      rw [hfac]
      exact Finset.mem_erase.mpr ⟨hq2.symm, Finset.mem_erase.mpr ⟨hp2.symm,
        (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega))⟩⟩
    specialize htwo m
    dsimp only at htwo
    rw [hsig, hgap, hnum, hquot] at htwo
    apply le_trans (bridge B ?_) (le_max_left _ _)
    apply htwo pp hk (by exact ⟨j,rfl⟩) hpx hpnm
    · simpa only [hnfac] using htwoExp
    · simpa only [hnfac] using hS
    · simpa only [hnfac] using hcore
    · exact hh 2 ht h2mem
  · obtain ⟨r,hr,hrdiv⟩ := (pp.prime.dvd_finsetProd_iff (fun r => 1+r ^ n.factorization r)).mp hpdiv
    have hrm : r ∈ m.primeFactors := hfac ▸ hr
    have hd : p ∣ r ^ m.factorization r+1 := by simpa [hem r hr,add_comm] using hrdiv
    have hr2 : r ≠ 2 := fun h => ht (h ▸ hd)
    specialize hodd m
    dsimp only at hodd
    rw [hsig, hgap, hnum, hquot] at hodd
    apply le_trans (bridge C ?_) (le_max_right _ _)
    apply hodd pp hk (by exact ⟨j,rfl⟩) hpx hpnm
    · simpa only [hnfac] using htwoExp
    · simpa only [hnfac] using hS
    · simpa only [hnfac] using hcore
    · exact ht
    · exact ⟨r,hrm,hr2,hh r hd hrm⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2
