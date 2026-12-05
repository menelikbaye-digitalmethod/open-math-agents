import FormalConjectures.Wikipedia.EllipticDivisibilitySequence
import Mathlib

/-!
A one-sided quadratic height band suffices for Silverman's theorem. Charge an
old prime only to a prime divisor of the index. The sum of the inverse squares
of any such divisors is less than one half, so the lower growth bound need
only be half the upper coefficient, without any assumption of a limit.
-/

namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2

open EllipticDivisibilitySequence Filter Finset Real

private lemma primeWeight (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, 1 / (p : ℝ)^2 ≤ 35/72 := by
  let f (i : ℕ) : ℝ := if i = 2 ∨ (3 ≤ i ∧ i % 2 = 1) then 1/(i:ℝ)^2 else 0
  have nn (i : ℕ) : 0 ≤ f i := by dsimp [f]; split <;> positivity
  have bound (k : ℕ) : ∑ i ∈ range (2*k+4), f i ≤ 35/72 - 1/(4*((k:ℝ)+2)) := by
    induction k with
    | zero => norm_num [f, sum_range_succ]
    | succ k ih =>
        have he : f (2*k+4) = 0 := if_neg (by omega)
        have ho : f (2*k+5) = 1/((2*k+5:ℕ):ℝ)^2 := if_pos (by omega)
        rw [show 2*(k+1)+4 = (2*k+5)+1 by omega, sum_range_succ,
          show 2*k+5 = (2*k+4)+1 by omega, sum_range_succ, he, add_zero]
        rw [show 2*k+4+1 = 2*k+5 by omega, ho]
        push_cast
        have hk : 0 ≤ (k:ℝ) := by positivity
        have h₁ : (0:ℝ) < 4*((k:ℝ)+2)*((k:ℝ)+3) := by positivity
        have h₂ : 4*((k:ℝ)+2)*((k:ℝ)+3) ≤ (2*(k:ℝ)+5)^2 := by nlinarith
        have hm := one_div_le_one_div_of_le h₁ h₂
        have htel : 1/(4*((k:ℝ)+2)*((k:ℝ)+3)) =
            1/(4*((k:ℝ)+2)) - 1/(4*((k:ℝ)+3)) := by
          field_simp
          ring
        rw [htel] at hm
        rw [show (k:ℝ)+1+2 = (k:ℝ)+3 by ring]
        linarith only [hm, ih]
  classical
  let k := P.sup id
  have sub : P ⊆ range (2*k+4) := fun p h => mem_range.mpr (by
    have hpk : p ≤ k := le_sup (f := id) h
    omega)
  have eqn : ∑ p ∈ P, 1/(p:ℝ)^2 = ∑ p ∈ P, f p := by
    apply sum_congr rfl
    intro p h
    have h2 := (hp p h).two_le
    rcases (hp p h).eq_two_or_odd with e | e
    · exact (if_pos (Or.inl e)).symm
    · exact (if_pos (Or.inr ⟨by omega, e⟩)).symm
  rw [eqn]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)).trans
    ((bound k).trans (sub_le_self _ (by positivity)))

private lemma heightGap {L : ℕ → ℝ} {C D K : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (sep : C * (35/72) < K)
    (upper : ∀ m : ℕ, 0 < m → L m ≤ C*(m:ℝ)^2 + D)
    (lower : ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^2 ≤ L n) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ n) →
      log n + ∑ q ∈ P, L (n/q) < L n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1+D)/(K-C*(35/72)))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1, lower] with n hNn hn lo
  intro P hp
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlarge : 1+D < (K-C*(35/72))*(n:ℝ) := by
    have h := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hNn)
    linarith only [(div_lt_iff₀ (sub_pos.mpr sep)).mp h]
  have step (q : ℕ) (hq : q ∈ P) : L (n/q) ≤ C*(n:ℝ)^2 * (1/(q:ℝ)^2) + D := by
    obtain ⟨qprime, qn⟩ := hp q hq
    have qR : (0:ℝ) < q := by exact_mod_cast qprime.pos
    have divR : (↑(n/q):ℝ) ≤ (n:ℝ)/q := (le_div_iff₀ qR).mpr (by
      exact_mod_cast Nat.div_mul_le_self n q)
    have prod := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) divR 2) hC
    rw [div_pow] at prod
    have heq : C*((n:ℝ)^2/(q:ℝ)^2) = C*(n:ℝ)^2*(1/(q:ℝ)^2) := by ring
    exact (upper _ (Nat.div_pos qn qprime.pos)).trans (by linarith only [prod, heq])
  have sums := sum_le_sum step
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at sums
  have weighted := mul_le_mul_of_nonneg_left (primeWeight P (fun p h => (hp p h).1))
    (show 0 ≤ C*(n:ℝ)^2 by positivity)
  have card : P.card ≤ n := (card_le_card (t := Icc 1 n) (fun q hq =>
    mem_Icc.mpr ⟨(hp q hq).1.pos, (hp q hq).2⟩)).trans (by simp [Nat.card_Icc])
  have drift := mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ n by exact_mod_cast card) hD
  have logn := (log_le_sub_one_of_pos hnR).trans (sub_le_self _ zero_le_one)
  have gap := mul_lt_mul_of_pos_right hlarge hnR
  nlinarith only [sums, weighted, drift, logn, gap, lo]

private lemma oldCharge {w : ℕ → ℕ} {p r n k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hkn : k < n) (hpk : p ∣ w k) (hpn : p ∣ w n)
    (rank : ∀ m, 0 < m → (p ∣ w m ↔ r ∣ m))
    (lift : ∀ m q, 0 < m → p ∣ w m → q.Prime →
      (w (m*q)).factorization p ≤ (w m).factorization p + q.factorization p) :
    ∃ q ∈ n.primeFactors, (w n).factorization p ≤
      n.factorization p + (w (n/q)).factorization p := by
  have hn := hk.trans hkn
  have rk := Nat.le_of_dvd hk ((rank k hk).mp hpk)
  obtain ⟨a, ha⟩ := (rank n hn).mp hpn
  have ha1 : a ≠ 1 := by
    rintro rfl
    rw [mul_one] at ha
    omega
  obtain ⟨q, hq, b, hb⟩ := Nat.exists_prime_and_dvd ha1
  have hprod : n = (r*b)*q := by rw [ha, hb]; ring
  have hm : 0 < r*b := by
    have hbpos : 0 < b := by by_contra! h; simp_all
    exact Nat.mul_pos hr hbpos
  have hqdiv : q ∣ n := ⟨r*b, by simpa [Nat.mul_comm] using hprod⟩
  have he : n/q = r*b := by rw [hprod, Nat.mul_div_cancel _ hq.pos]
  have hpdiv := (rank _ hm).mpr (dvd_mul_right r b)
  have bound := lift (r*b) q hm hpdiv hq
  rw [← hprod] at bound
  have val := (Nat.factorization_le_iff_dvd hq.ne_zero hn.ne').mpr hqdiv p
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqdiv, hn.ne'⟩, by rw [he]; omega⟩

private lemma weightSubset (z : ℕ) (U S : Finset ℕ) (away : ∀ p ∈ U, p ∉ S) :
    ∑ p ∈ U, (z.factorization p:ℝ)*log p ≤
    ∑ p ∈ z.primeFactors \ S, (z.factorization p:ℝ)*log p := by
  classical
  let V := z.primeFactors \ S
  let f (p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  have non (p : ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have eqn : ∑ p ∈ U ∩ V, f p = ∑ p ∈ U, f p := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    have nf : p ∉ z.primeFactors := by
      intro hf
      exact hnot (Finset.mem_inter.mpr ⟨hp,Finset.mem_sdiff.mpr ⟨hf,away p hp⟩⟩)
    have zero : z.factorization p = 0 := by
      by_contra h
      exact nf (by change p ∈ z.factorization.support; exact Finsupp.mem_support_iff.mpr h)
    simp [f,zero]
  change ∑ p ∈ U, f p ≤ ∑ p ∈ V, f p
  rw [←eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => non p)

private lemma oldSum (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ)
    (charge : ∀ p ∈ (w n).primeFactors \ S, ∃ q ∈ n.primeFactors,
      (w n).factorization p ≤ n.factorization p + (w (n/q)).factorization p) :
    let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, ((w m).factorization p:ℝ)*log p
    L n ≤ log n + ∑ q ∈ n.primeFactors, L (n/q) := by
  classical
  let U := (w n).primeFactors \ S
  let Q := n.primeFactors
  let f (z p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, f (w m) p
  have non (z p : ℕ) : 0 ≤ f z p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have away : ∀ p ∈ U, p ∉ S := fun _ hp => (Finset.mem_sdiff.mp hp).2
  have single (p : ℕ) (hp : p ∈ U) :
      f (w n) p ≤ f n p + ∑ q ∈ Q, f (w (n/q)) p := by
    obtain ⟨q,hq,h⟩ := charge p hp
    have v : ((w n).factorization p:ℝ) ≤ (n.factorization p:ℝ)+((w (n/q)).factorization p:ℝ) := by exact_mod_cast h
    have pick := Finset.single_le_sum (f := fun i => f (w (n/i)) p) (fun i _ => non _ _) hq
    calc f (w n) p ≤ f n p + f (w (n/q)) p := by
            simpa [f,add_mul] using mul_le_mul_of_nonneg_right v (log_natCast_nonneg p)
         _ ≤ _ := add_le_add_right pick _
  have correction : ∑ p ∈ U, f n p ≤ log n := by
    have t := weightSubset n U ∅ (by simp)
    simpa [f,Real.log_nat_eq_sum_factorization n,Finsupp.sum,Nat.support_factorization] using t
  change ∑ p ∈ U, f (w n) p ≤ log n + ∑ q ∈ Q, L (n/q)
  calc
    _ ≤ ∑ p ∈ U, (f n p + ∑ q ∈ Q, f (w (n/q)) p) := Finset.sum_le_sum single
    _ = (∑ p ∈ U, f n p) + ∑ q ∈ Q, ∑ p ∈ U, f (w (n/q)) p := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s := U) (t := Q)]
    _ ≤ _ := add_le_add correction (Finset.sum_le_sum fun q _ => weightSubset (w (n/q)) U S away)

/-- Outside finitely many primes, the rank of apparition controls divisibility,
and moving from an index of apparition to its prime multiple gives an upper
bound on the increase in valuation. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S : Finset ℕ,
    ∀ p ∉ S, p.Prime → (∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) →
    (∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n)) ∧
    ∀ m q : ℕ, 0 < m → p ∣ (W m).natAbs → q.Prime →
      (W (↑(m*q):ℤ)).natAbs.factorization p ≤
        (W (m:ℤ)).natAbs.factorization p + q.factorization p

/-- After omitting a suitable finite set of primes and allowing further finite
exclusions, the remaining logarithmic size has an upper quadratic coefficient
and an eventual lower coefficient that is at least half as large. -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S₀ : Finset ℕ, ∀ S : Finset ℕ, S₀ ⊆ S →
    let L (n : ℕ) := ∑ p ∈ (W n).natAbs.primeFactors \ S,
      ((W n).natAbs.factorization p:ℝ)*log p
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ (∀ m : ℕ, 0 < m → L m ≤ C*(m:ℝ)^2 + D) ∧
      ∀ᶠ n : ℕ in atTop, C/2*(n:ℝ)^2 ≤ L n

theorem main : H1 → H2 → type_of% @EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors := by
  classical
  intro localLaw band W hW hz
  obtain ⟨A, good⟩ := localLaw W hW hz
  obtain ⟨B, measure⟩ := band W hW hz
  let S := A ∪ B
  obtain ⟨C, D, hC, hD, upper, lower⟩ := measure S Finset.subset_union_right
  let w (n : ℕ) := (W n).natAbs
  let L (n : ℕ) := ∑ p ∈ (w n).primeFactors \ S, ((w n).factorization p:ℝ)*log p
  have gap : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ n) →
      log n + ∑ q ∈ P, L (n/q) < L n :=
    heightGap hC.le hD (by linarith only [hC]) upper lower
  filter_upwards [gap, eventually_ge_atTop 1] with n top hn
  by_contra none
  apply (not_le.mpr (top n.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩)))
  apply oldSum w S n
  intro p hp
  obtain ⟨member, away⟩ := Finset.mem_sdiff.mp hp
  have prime := Nat.prime_of_mem_primeFactors member
  have divides := Nat.dvd_of_mem_primeFactors member
  have outside : p ∉ A := fun h => away (Finset.mem_union_left _ h)
  obtain ⟨⟨r, hr, rank⟩, lift⟩ := good p outside prime ⟨n, hn, divides⟩
  have earlier : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ w k := by
    by_contra! no
    apply none
    exact ⟨p, prime, Int.natCast_dvd.mpr divides, fun k hk lt dvd =>
      no k hk lt (Int.natCast_dvd.mp dvd)⟩
  obtain ⟨k, hk, lt, prev⟩ := earlier
  exact oldCharge (w := w) hr hk lt prev divides rank lift

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2
