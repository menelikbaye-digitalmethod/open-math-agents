import OMAStatements.S_oeis_a097267

/-!
# The two missing primitive-cuboid counts in OEIS A097267

Ray Chandler posed the question and Julian Ibarz contributed the Lean statement.
Michael Somos recorded the even-diagonal observation and the ordered-edge enumeration
in A097266. Xianwen Wang tabulated that sequence.
The large-diagonal estimates below follow on paper from Daniel Shanks's prime formula
and Werner Hürlimann's Lemma 4 (J. Integer Seq. 18, 2015, article 15.2.5).
The bounds are the two remaining formalization steps. The parity, finite geometric
counts and arithmetic cutoff are proved here against the catalogue definition.

https://oeis.org/A097267
https://oeis.org/A097266
https://cs.uwaterloo.ca/journals/JIS/VOL18/Huerlimann/huerli6.pdf

-- Credit: @bdolan02
-/

namespace OMA.R_oeis_a097267_R1

open Finset OMA.S_oeis_a097267

private theorem square_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hr : n % 2 = n % 4 % 2 := by omega
  rw [Nat.pow_mod, hr]
  interval_cases n % 4 <;> decide

theorem even_diagonal_count {d : ℕ} (hd : 2 ∣ d) : primitiveQuadrupleCount d = 0 := by
  unfold primitiveQuadrupleCount
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x _ h
  obtain ⟨hs, hg⟩ := h
  have hm := congrArg (fun a : ℕ => a % 4) hs
  change (x ^ 2 + y ^ 2 + z ^ 2) % 4 = d ^ 2 % 4 at hm
  rw [Nat.add_mod, Nat.add_mod (x ^ 2), square_mod_four, square_mod_four,
    square_mod_four, square_mod_four] at hm
  have hd0 := Nat.mod_eq_zero_of_dvd hd
  have hx : 2 ∣ x := by omega
  have hy : 2 ∣ y := by omega
  have hz : 2 ∣ z := by omega
  have hb := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hx hy) hz) hd
  rw [hg] at hb
  omega

theorem count_by_two_edges (d : ℕ) :
    primitiveQuadrupleCount d =
      ∑ z ∈ Finset.Icc 1 (d - 1), ∑ y ∈ Finset.Icc 1 z,
        let x := Nat.sqrt (d ^ 2 - (y ^ 2 + z ^ 2))
        if 1 ≤ x ∧ x ≤ y ∧ x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧
          Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1 then 1 else 0 := by
  unfold primitiveQuadrupleCount
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  let x := Nat.sqrt (d ^ 2 - (y ^ 2 + z ^ 2))
  have unique_root (u : ℕ) (he : u ^ 2 + y ^ 2 + z ^ 2 = d ^ 2) : u = x := by
    have hr : d ^ 2 - (y ^ 2 + z ^ 2) = u ^ 2 := by omega
    simp [x, hr]
  dsimp only
  by_cases h : 1 ≤ x ∧ x ≤ y ∧ x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧
      Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1
  · rw [if_pos h]
    apply Finset.card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro hu
      exact unique_root u hu.2.1
    · rintro rfl
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu hp
    obtain rfl := unique_root u hp.1
    exact h ⟨(Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2, hp⟩

/-- In a sorted triple the middle edge lies between the square roots of half the
remaining sum of squares and the entire remaining sum of squares. -/
theorem count_by_bounded_edges (d : ℕ) :
    primitiveQuadrupleCount d =
      ∑ z ∈ Finset.Icc 1 (d - 1),
        let rem := d ^ 2 - z ^ 2
        ∑ y ∈ Finset.Icc (max 1 (Nat.sqrt (rem / 2))) (min z (Nat.sqrt rem)),
          let x := Nat.sqrt (d ^ 2 - (y ^ 2 + z ^ 2))
          if 1 ≤ x ∧ x ≤ y ∧ x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧
            Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1 then 1 else 0 := by
  rw [count_by_two_edges]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  symm
  apply Finset.sum_subset
  · intro y hy
    rw [Finset.mem_Icc] at hy ⊢
    exact ⟨(le_max_left ..).trans hy.1, hy.2.trans (min_le_left ..)⟩
  · intro y hy hout
    rw [Finset.mem_Icc] at hy
    split
    · rename_i h
      exfalso
      apply hout
      rw [Finset.mem_Icc]
      let x := Nat.sqrt (d ^ 2 - (y ^ 2 + z ^ 2))
      have hs : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 := h.2.2.1
      have hxy : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h.2.1 2
      have hlo : (d ^ 2 - z ^ 2) / 2 ≤ y ^ 2 := by omega
      have hhi : y ^ 2 ≤ d ^ 2 - z ^ 2 := by omega
      exact ⟨max_le hy.1 ((Nat.sqrt_le_sqrt hlo).trans_eq (Nat.sqrt_eq' y)),
        le_min hy.2 ((Nat.sqrt_eq' y).symm.le.trans (Nat.sqrt_le_sqrt hhi))⟩
    · rfl

/-- The set bits list all square residues modulo 64 and 63. -/
private theorem possibleSquare_sq (x : ℕ) :
    ((0x202021202030213 : ℕ).testBit (x ^ 2 % 64) &&
      (0x402483012450293 : ℕ).testBit (x ^ 2 % 63)) = true := by
  have h64 : ∀ i : Fin 64, (0x202021202030213 : ℕ).testBit ((i : ℕ) ^ 2 % 64) = true := by
    decide +kernel
  have h63 : ∀ i : Fin 63, (0x402483012450293 : ℕ).testBit ((i : ℕ) ^ 2 % 63) = true := by
    decide +kernel
  rw [Bool.and_eq_true, Nat.pow_mod x 2 64, Nat.pow_mod x 2 63]
  exact ⟨h64 ⟨x % 64, Nat.mod_lt _ (by decide)⟩,
    h63 ⟨x % 63, Nat.mod_lt _ (by decide)⟩⟩

private theorem count_screened (d : ℕ) :
    primitiveQuadrupleCount d =
      ∑ z ∈ Finset.Icc 1 (d - 1),
        let rem := d ^ 2 - z ^ 2
        ∑ y ∈ Finset.Icc (max 1 (Nat.sqrt (rem / 2))) (min z (Nat.sqrt rem)),
          let s := d ^ 2 - (y ^ 2 + z ^ 2)
          let x := Nat.sqrt s
          if ((0x202021202030213 : ℕ).testBit (s % 64) &&
            (0x402483012450293 : ℕ).testBit (s % 63)) = true ∧ 1 ≤ x ∧ x ≤ y ∧
            x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 ∧ Nat.gcd (Nat.gcd (Nat.gcd x y) z) d = 1 then 1 else 0 := by
  rw [count_by_bounded_edges]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  apply Finset.sum_congr rfl
  intro y _
  apply if_congr ?_ rfl rfl
  constructor
  · intro h
    refine ⟨?_, h⟩
    let x := Nat.sqrt (d ^ 2 - (y ^ 2 + z ^ 2))
    have hs : x ^ 2 + y ^ 2 + z ^ 2 = d ^ 2 := h.2.2.1
    have he : d ^ 2 - (y ^ 2 + z ^ 2) = x ^ 2 := by omega
    rw [he]
    exact possibleSquare_sq x
  · exact fun h => h.2

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_47 (k : ℕ) (hhi : k ≤ 47) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_95 (k : ℕ) (hlo : 48 ≤ k) (hhi : k ≤ 95) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_127 (k : ℕ) (hlo : 96 ≤ k) (hhi : k ≤ 127) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_151 (k : ℕ) (hlo : 128 ≤ k) (hhi : k ≤ 151) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_167 (k : ℕ) (hlo : 152 ≤ k) (hhi : k ≤ 167) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
private theorem odd_block_182 (k : ℕ) (hlo : 168 ≤ k) (hhi : k ≤ 182) :
    primitiveQuadrupleCount (2 * k + 1) ≠ 15 ∧ primitiveQuadrupleCount (2 * k + 1) ≠ 38 := by
  interval_cases k <;> rw [count_screened] <;> decide +kernel

/-- Direct geometric enumeration excludes both multiplicities for every odd diagonal through 365. -/
theorem small_odd_exclusion {d : ℕ} (hd : d ≤ 365) (ho : Odd d) :
    primitiveQuadrupleCount d ≠ 15 ∧ primitiveQuadrupleCount d ≠ 38 := by
  obtain ⟨k, hk⟩ := ho
  have he : d = 2 * k + 1 := by omega
  rw [he]
  by_cases h47 : k ≤ 47
  · exact odd_block_47 k h47
  by_cases h95 : k ≤ 95
  · exact odd_block_95 k (by omega) h95
  by_cases h127 : k ≤ 127
  · exact odd_block_127 k (by omega) h127
  by_cases h151 : k ≤ 151
  · exact odd_block_151 k (by omega) h151
  by_cases h167 : k ≤ 167
  · exact odd_block_167 k (by omega) h167
  exact odd_block_182 k (by omega) (by omega)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_365 : primitiveQuadrupleCount 365 = 35 := by
  rw [count_screened]
  decide +kernel

/-- If the twisted product is small enough to allow 38 cuboids, the diagonal is at most 820. -/
theorem arithmetic_cutoff {d : ℕ} (hd : 0 < d) (hodd : Odd d)
    (ht : ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1)) ≤
        304 + 2 ^ (d.primeFactors.card + 1)) : d ≤ 820 := by
  let S := d.primeFactors
  let L := fun p : ℕ => if p % 4 = 1 then p - 1 else p + 1
  let u := d / ∏ p ∈ S, p
  let t := u * ∏ p ∈ S, L p
  let r := S.card
  have hrec : u * (∏ p ∈ S, p) = d := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd d)
  have hu : 1 ≤ u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hrec
    exact (Nat.ne_of_gt hd) hrec.symm
  have local_bounds (p : ℕ) (hp : p ∈ S) : 4 ≤ L p ∧ 4 * p ≤ 5 * L p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : p ≠ 2 := by
      rintro rfl
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have ho := Nat.odd_iff.mp hodd
      omega
    dsimp [L]
    split <;> omega
  have hpow : 4 ^ r ≤ t := calc
    4 ^ r = ∏ _p ∈ S, (4 : ℕ) := by simp [r]
    _ ≤ ∏ p ∈ S, L p := Finset.prod_le_prod' fun p hp => (local_bounds p hp).1
    _ = 1 * (∏ p ∈ S, L p) := by simp
    _ ≤ t := Nat.mul_le_mul_right _ hu
  have weighted : 4 ^ r * (∏ p ∈ S, p) ≤ 5 ^ r * (∏ p ∈ S, L p) := by
    calc
      4 ^ r * (∏ p ∈ S, p) = (∏ _p ∈ S, (4 : ℕ)) * ∏ p ∈ S, p := by simp [r]
      _ = ∏ p ∈ S, 4 * p := Finset.prod_mul_distrib.symm
      _ ≤ ∏ p ∈ S, 5 * L p := Finset.prod_le_prod' fun p hp => (local_bounds p hp).2
      _ = (∏ _p ∈ S, (5 : ℕ)) * ∏ p ∈ S, L p := Finset.prod_mul_distrib
      _ = _ := by simp [r]
  have scale : 4 ^ r * d ≤ 5 ^ r * t := calc
    4 ^ r * d = u * (4 ^ r * ∏ p ∈ S, p) := by rw [← hrec]; ring
    _ ≤ u * (5 ^ r * ∏ p ∈ S, L p) := Nat.mul_le_mul_left _ weighted
    _ = 5 ^ r * t := by dsimp [t]; ring
  change t ≤ 304 + 2 ^ (r + 1) at ht
  have hr : r ≤ 4 := by
    by_contra! h
    have high : 32 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hsq : (4 : ℕ) ^ r = (2 ^ r) ^ 2 := by
      calc
        (4 : ℕ) ^ r = ((2 : ℕ) ^ 2) ^ r := by norm_num
        _ = (2 ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 r]
    rw [hsq, pow_two] at hpow
    rw [pow_succ] at ht
    have product := Nat.mul_le_mul_right (2 ^ r) high
    omega
  have hweight : 2 ^ (r + 1) ≤ 32 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ 5 by omega)
  have htotal : t ≤ 336 := by omega
  interval_cases r <;> norm_num at scale <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem finite_growth : ∀ n : Fin 821, 365 < (n : ℕ) → (n : ℕ) % 2 = 1 →
    let d : ℕ := n
    304 + 2 ^ (d.primeFactors.card + 1) < ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1)) := by
  decide +kernel

/-- Beyond 365 even the maximum possible correction leaves more than 38 cuboids
when the representation estimate is available. -/
theorem arithmetic_growth {d : ℕ} (hd : 365 < d) (ho : Odd d) :
    304 + 2 ^ (d.primeFactors.card + 1) < ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1)) := by
  by_contra! h
  have h820 := arithmetic_cutoff (by omega : 0 < d) ho h
  exact (Nat.not_lt_of_ge h) (finite_growth ⟨d, by omega⟩ hd (Nat.odd_iff.mp ho))

/-- Shanks's exact count implies the first lower estimate. -/
theorem prime_bound_of_formula {p : ℕ}
    (hf : 8 * primitiveQuadrupleCount p + (if p % 4 = 1 then 4 else 0) =
      (if p % 4 = 1 then p - 1 else p + 1) +
        (if p % 8 = 1 ∨ p % 8 = 3 then 4 else 0)) :
    p ≤ 8 * primitiveQuadrupleCount p + 5 := by
  split_ifs at hf <;> omega

/-- In Hürlimann's exact formula the equal-leg correction is nonnegative, and the
zero-coordinate correction is at most twice two to the number of prime factors. -/
theorem composite_bound_of_formula {d : ℕ}
    (hf :
      let primes := d.primeFactors
      let twisted := (d / ∏ p ∈ primes, p) *
        ∏ p ∈ primes, (if p % 4 = 1 then p - 1 else p + 1)
      let weight := 2 ^ (primes.card + 1)
      let planar := if ∀ p ∈ primes, p % 4 = 1 then weight else 0
      let repeated := if ∀ p ∈ primes, p % 8 = 1 ∨ p % 8 = 3 then weight else 0
      8 * primitiveQuadrupleCount d + planar = twisted + repeated) :
    ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1)) ≤
        8 * primitiveQuadrupleCount d + 2 ^ (d.primeFactors.card + 1) := by
  let t := ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1))
  let w := 2 ^ (d.primeFactors.card + 1)
  have upper : (if ∀ p ∈ d.primeFactors, p % 4 = 1 then w else 0) ≤ w := by
    split
    · exact le_rfl
    · exact Nat.zero_le _
  calc
    t ≤ t +
        (if ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 3 then w else 0) :=
      Nat.le_add_right _ _
    _ = 8 * primitiveQuadrupleCount d +
        (if ∀ p ∈ d.primeFactors, p % 4 = 1 then w else 0) := hf.symm
    _ ≤ _ := Nat.add_le_add_left upper _

/-- The lower estimate given by Shanks's four residue classes for a prime diagonal. -/
def H1 : Prop :=
  ∀ p : ℕ, 365 < p → p.Prime → p ≤ 8 * primitiveQuadrupleCount p + 5

/-- Hürlimann's odd composite estimate with the largest possible zero-coordinate correction. -/
def H2 : Prop :=
  ∀ d : ℕ, 365 < d → Odd d → ¬ d.Prime →
    let primes := d.primeFactors
    (d / ∏ p ∈ primes, p) * ∏ p ∈ primes, (if p % 4 = 1 then p - 1 else p + 1)
      ≤ 8 * primitiveQuadrupleCount d + 2 ^ (primes.card + 1)

theorem count_excludes (hp : H1) (hc : H2) (d : ℕ) :
    primitiveQuadrupleCount d ≠ 15 ∧ primitiveQuadrupleCount d ≠ 38 := by
  rcases Nat.even_or_odd d with he | ho
  · rw [even_diagonal_count (even_iff_two_dvd.mp he)]
    decide
  · by_cases small : d ≤ 365
    · exact small_odd_exclusion small ho
    have hd : 365 < d := by omega
    by_cases prime : d.Prime
    · have := hp d hd prime
      omega
    · let t := ((d / ∏ p ∈ d.primeFactors, p) *
      ∏ p ∈ d.primeFactors, (if p % 4 = 1 then p - 1 else p + 1))
      have hlow : t ≤ 8 * primitiveQuadrupleCount d +
          2 ^ (d.primeFactors.card + 1) := hc d hd ho prime
      have hg : 304 + 2 ^ (d.primeFactors.card + 1) < t := arithmetic_growth hd ho
      omega

theorem least_eq_zero_iff (n : ℕ) :
    a n = 0 ↔ ∀ d : ℕ, 0 < d → primitiveQuadrupleCount d ≠ n := by
  rw [a, Nat.sInf_eq_zero]
  simp [Set.eq_empty_iff_forall_notMem]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a097267.main := by
  intro hp hc
  exact ⟨(least_eq_zero_iff _).2 fun d _ => (count_excludes hp hc d).1,
    (least_eq_zero_iff _).2 fun d _ => (count_excludes hp hc d).2⟩

end OMA.R_oeis_a097267_R1
