import OMAStatements.S_oeis_a006512

-- Credit: @econman-aristotle
-- Uses: board notes 902120 and 902121 (own overlap argument). Distinct from the GPY and prime-power reductions.
-- For the one-divisor comparison at fifth-power sifting depth, see Angel Calzado,
-- Integers 26 (2026), A117, https://math.colgate.edu/~integers/aa117/aa117.pdf .
-- We do not invoke that paper as a Lean theorem or assert either analytic estimate.
namespace OMA.R_oeis_a006512_R3
open Finset

/-- Lower-bound sieve for the rough shifted-prime population in the half-window.
The fixed positive density constant is encoded by its reciprocal upper bound a. -/
def H1 : Prop := ∃ a z₀ : ℕ, 0 < a ∧ ∀ z ≥ z₀,
  let S := ((Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card
  z^5 ≤ a * (Nat.log 2 (z+1)+1)^2 * S

/-- One-sided distribution estimate for the first two medium-divisor incidences,
with benchmark 19/20 per rough start, half credit for double hits, and an
arbitrarily small additive error relative to z^5/(1+log₂(z+1))² cofinally. -/
def H2 : Prop := ∀ K Z : ℕ, 0 < K → ∃ z ≥ Z,
  let R := (Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  let L := (Nat.log 2 (z+1)+1)^2
  K*L*(20*(∑ n ∈ R, m n)) ≤ K*L*(19*R.card+10*(∑ n ∈ R, (m n).choose 2))+z^5

theorem force_excess {a L S I J Y : ℕ} (hy : 0 < Y) (hs : Y ≤ a*L*S)
    (hd : (a+1)*L*(20*I) ≤ (a+1)*L*(19*S+10*J)+Y) : 2*I < 2*S+J := by
  by_contra! hh
  have hbad : 20*S+10*J ≤ 20*I := by omega
  have hm := (Nat.mul_le_mul_left ((a+1)*L) hbad).trans hd
  have hpos : 0 < L*S := by
    by_contra! h
    have he : L*S=0 := by omega
    rw [Nat.mul_assoc,he,Nat.mul_zero] at hs
    omega
  nlinarith only [hm,hs,hpos]

theorem at_most_four {z n : ℕ} (hn : 0<n) (hi : n≤z^5)
    (hr : ∀ q ∈ n.primeFactors, z < q) : (n.primeFactors.filter fun q => q^2 ≤ z^5).card ≤ 4 := by
  let D := n.primeFactors.filter fun q => q^2 ≤ z^5
  change D.card ≤ 4
  have hsub : D ⊆ n.primeFactors := filter_subset ..
  have hdiv : (∏ q ∈ D, q) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hp : (z+1)^D.card ≤ ∏ q ∈ D, q := by
    simpa using (Finset.prod_le_prod' (s := D) (f := fun _ => z+1) (g := fun q => q)
      (fun q hq => show z+1 ≤ q from hr q (hsub hq)))
  by_contra! h
  have hz : z^5 < (z+1)^5 := Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by decide : 5 ≠ 0)
  exact hz.not_ge ((Nat.pow_le_pow_right (Nat.zero_lt_succ z) (show 5≤D.card by omega)).trans
    (hp.trans ((Nat.le_of_dvd hn hdiv).trans hi)))

theorem incidence_bound (R : Finset ℕ) (m : ℕ → ℕ) (h : ∀ n ∈ R, 1 ≤ m n ∧ m n ≤ 4) :
    2*R.card + (∑ n ∈ R, (m n).choose 2) ≤ 2*(∑ n ∈ R, m n) := by
  have local_bound (u : ℕ) (hu : 1≤u ∧ u≤4) : 2+u.choose 2 ≤ 2*u := by
    obtain ⟨_,_⟩ := hu; interval_cases u <;> decide
  calc _ = ∑ n ∈ R, (2+(m n).choose 2) := by rw [sum_add_distrib]; simp [Nat.mul_comm]
       _ ≤ ∑ n ∈ R, 2*m n := sum_le_sum (fun n hn => local_bound (m n) (h n hn))
       _ = _ := (Finset.mul_sum ..).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006512.main := by
  intro h₁ h₂ hf
  obtain ⟨a,z₀,_,hS⟩ := h₁
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨z,hz,hI⟩ := h₂ (a+1) (max z₀ (2*B+2)) (Nat.zero_lt_succ a)
  have hs := hS z ((le_max_left ..).trans hz)
  have hlarge : 2*B+2 ≤ z := (le_max_right ..).trans hz
  have hzpos : 0<z := by omega
  have hpow : z≤z^5 := by
    calc z = z^1 := by simp
         _ ≤ z^5 := Nat.pow_le_pow_right hzpos (by decide)
  let R := (Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  let L := (Nat.log 2 (z+1)+1)^2
  change z^5 ≤ a*L*R.card at hs
  change (a+1)*L*(20*(∑ n ∈ R, m n)) ≤ (a+1)*L*(19*R.card+10*(∑ n ∈ R, (m n).choose 2))+z^5 at hI
  have hex := force_excess (Nat.pow_pos hzpos) hs hI
  refine hex.not_ge (incidence_bound R m ?_)
  intro n hn
  obtain ⟨hw,h3,hp,hr⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hw
  have hc : ¬n.Prime := by
    intro hp'
    have := hB (show n ∈ OMA.S_oeis_a006512.S from ⟨h3,hp',hp⟩)
    omega
  have hq : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
  exact ⟨card_pos.mpr ⟨n.minFac,mem_filter.mpr ⟨hq,(Nat.minFac_sq_le_self (by omega) hc).trans hhi⟩⟩,
    at_most_four (by omega) hhi hr⟩

end OMA.R_oeis_a006512_R3
