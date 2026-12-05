import OMAReductions.R_oeis_a300984_R1


namespace A300984Cert

/-- For a proper divisor pair, one member is at most the square root. -/
theorem noSmallerOfDivisorPairs (p limit : ℕ)
    (hbound : p + 1 < limit * limit)
    (h : ∀ d : Fin limit, 1 < d.val → d.val ∣ p+1 →
      ¬ (d.val - 1).Prime ∧ ¬ ((p+1) / d.val - 1).Prime) :
    ∀ q : ℕ, q.Prime → q < p → ¬ q+1 ∣ p+1 := by
  intro q hq hlt hd
  obtain ⟨k, hk⟩ := hd
  have k2 : 2 ≤ k := by
    by_contra! hn
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp_all
  by_cases hsmall : q + 1 < limit
  · exact (h ⟨q + 1, hsmall⟩ (show 1 < q + 1 from by have := hq.two_le; omega) ⟨k, hk⟩).1
      (by simpa using hq)
  · have hklt : k < limit := by
      by_contra! hkl
      have hmul := Nat.mul_le_mul (Nat.not_lt.mp hsmall) hkl
      omega
    have hdiv : (p + 1) / k = q + 1 := by
      rw [hk, Nat.mul_div_cancel _ (by omega : 0 < k)]
    have hbad := (h ⟨k, hklt⟩ (by exact k2)
      ⟨q+1, by rw [hk, Nat.mul_comm]⟩).2
    exact hbad (by change Nat.Prime ((p+1)/k - 1); simpa [hdiv] using hq)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good13 :
    13 ≤ 10^8 ∧ (13 : ℕ).Prime ∧ 13 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 13 → ¬ q+1 ∣ 13+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*13^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+13)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 13^b) - (if i=0 then 1 else 3)*(1+13)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 13 4 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 42
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 13^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+13) =
        3 * (7 * (59)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 7).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 59).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good37 :
    37 ≤ 10^8 ∧ (37 : ℕ).Prime ∧ 37 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 37 → ¬ q+1 ∣ 37+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*37^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+37)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 37^b) - (if i=0 then 1 else 3)*(1+37)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 37 7 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 114
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 37^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+37) =
        3 * (5 * (11 * (59))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 59).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good61 :
    61 ≤ 10^8 ∧ (61 : ℕ).Prime ∧ 61 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 61 → ¬ q+1 ∣ 61+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*61^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+61)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 61^b) - (if i=0 then 1 else 3)*(1+61)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 61 8 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 186
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 61^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+61) =
        3 * (5 * (1753)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1753).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good73 :
    73 ≤ 10^8 ∧ (73 : ℕ).Prime ∧ 73 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 73 → ¬ q+1 ∣ 73+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*73^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+73)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 73^b) - (if i=0 then 1 else 3)*(1+73)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 73 9 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 222
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 73^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+73) =
        3 * (83 * (151)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 83).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 151).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good109 :
    109 ≤ 10^8 ∧ (109 : ℕ).Prime ∧ 109 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 109 → ¬ q+1 ∣ 109+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*109^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+109)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 109^b) - (if i=0 then 1 else 3)*(1+109)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 109 11 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 330
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 109^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+109) =
        3 * (5 * (11969)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11969).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good157 :
    157 ≤ 10^8 ∧ (157 : ℕ).Prime ∧ 157 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 157 → ¬ q+1 ∣ 157+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*157^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+157)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 157^b) - (if i=0 then 1 else 3)*(1+157)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 157 13 (by decide) (by decide +kernel),
    4, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 474
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (4+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 157^b) - (if (4 : ℕ)=0 then 1 else 3)*(1+157) =
        3 * (256181) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 256181).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good193 :
    193 ≤ 10^8 ∧ (193 : ℕ).Prime ∧ 193 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 193 → ¬ q+1 ∣ 193+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*193^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+193)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 193^b) - (if i=0 then 1 else 3)*(1+193)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 193 14 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 582
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 193^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+193) =
        3 * (179 * (487)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 179).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 487).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good229 :
    229 ≤ 10^8 ∧ (229 : ℕ).Prime ∧ 229 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 229 → ¬ q+1 ∣ 229+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*229^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+229)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 229^b) - (if i=0 then 1 else 3)*(1+229)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 229 16 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 690
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 229^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+229) =
        3 * (241 * (509)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 241).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 509).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good277 :
    277 ≤ 10^8 ∧ (277 : ℕ).Prime ∧ 277 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 277 → ¬ q+1 ∣ 277+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*277^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+277)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 277^b) - (if i=0 then 1 else 3)*(1+277)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 277 17 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 834
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 277^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+277) =
        3 * (5 * (53 * (677))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 53).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 677).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good313 :
    313 ≤ 10^8 ∧ (313 : ℕ).Prime ∧ 313 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 313 → ¬ q+1 ∣ 313+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*313^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+313)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 313^b) - (if i=0 then 1 else 3)*(1+313)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 313 18 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 942
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 313^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+313) =
        3 * (29 * (53 * (149))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 53).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 149).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good373 :
    373 ≤ 10^8 ∧ (373 : ℕ).Prime ∧ 373 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 373 → ¬ q+1 ∣ 373+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*373^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+373)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 373^b) - (if i=0 then 1 else 3)*(1+373)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 373 20 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1122
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 373^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+373) =
        3 * (325133) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 325133).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good397 :
    397 ≤ 10^8 ∧ (397 : ℕ).Prime ∧ 397 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 397 → ¬ q+1 ∣ 397+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*397^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+397)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 397^b) - (if i=0 then 1 else 3)*(1+397)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 397 20 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1194
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 397^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+397) =
        3 * (5 * (73 * (1009))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 73).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1009).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good409 :
    409 ≤ 10^8 ∧ (409 : ℕ).Prime ∧ 409 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 409 → ¬ q+1 ∣ 409+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*409^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+409)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 409^b) - (if i=0 then 1 else 3)*(1+409)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 409 21 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1230
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 409^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+409) =
        3 * (390869) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 390869).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good421 :
    421 ≤ 10^8 ∧ (421 : ℕ).Prime ∧ 421 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 421 → ¬ q+1 ∣ 421+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*421^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+421)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 421^b) - (if i=0 then 1 else 3)*(1+421)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 421 21 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1266
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 421^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+421) =
        3 * (17 * (29 * (1801))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 17).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1801).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good457 :
    457 ≤ 10^8 ∧ (457 : ℕ).Prime ∧ 457 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 457 → ¬ q+1 ∣ 457+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*457^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+457)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 457^b) - (if i=0 then 1 else 3)*(1+457)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 457 22 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1374
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 457^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+457) =
        3 * (1046077) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1046077).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good541 :
    541 ≤ 10^8 ∧ (541 : ℕ).Prime ∧ 541 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 541 → ¬ q+1 ∣ 541+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*541^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+541)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 541^b) - (if i=0 then 1 else 3)*(1+541)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 541 24 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1626
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 541^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+541) =
        3 * (5 * (73 * (1873))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 73).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1873).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good613 :
    613 ≤ 10^8 ∧ (613 : ℕ).Prime ∧ 613 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 613 → ¬ q+1 ∣ 613+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*613^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+613)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 613^b) - (if i=0 then 1 else 3)*(1+613)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 613 25 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1842
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 613^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+613) =
        3 * (61 * (30841)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 61).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 30841).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good661 :
    661 ≤ 10^8 ∧ (661 : ℕ).Prime ∧ 661 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 661 → ¬ q+1 ∣ 661+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*661^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+661)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 661^b) - (if i=0 then 1 else 3)*(1+661)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 661 26 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 1986
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 661^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+661) =
        3 * (5 * (29 * (31 * (227)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 31).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 227).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good673 :
    673 ≤ 10^8 ∧ (673 : ℕ).Prime ∧ 673 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 673 → ¬ q+1 ∣ 673+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*673^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+673)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 673^b) - (if i=0 then 1 else 3)*(1+673)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 673 26 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2022
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 673^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+673) =
        3 * (827 * (1279)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 827).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1279).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good709 :
    709 ≤ 10^8 ∧ (709 : ℕ).Prime ∧ 709 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 709 → ¬ q+1 ∣ 709+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*709^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+709)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 709^b) - (if i=0 then 1 else 3)*(1+709)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 709 27 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2130
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 709^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+709) =
        3 * (83 * (14143)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 83).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 14143).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good733 :
    733 ≤ 10^8 ∧ (733 : ℕ).Prime ∧ 733 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 733 → ¬ q+1 ∣ 733+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*733^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+733)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 733^b) - (if i=0 then 1 else 3)*(1+733)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 733 28 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2202
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 733^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+733) =
        3 * (1254653) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1254653).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good757 :
    757 ≤ 10^8 ∧ (757 : ℕ).Prime ∧ 757 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 757 → ¬ q+1 ∣ 757+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*757^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+757)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 757^b) - (if i=0 then 1 else 3)*(1+757)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 757 28 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2274
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 757^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+757) =
        3 * (37 * (77521)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 37).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 77521).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good829 :
    829 ≤ 10^8 ∧ (829 : ℕ).Prime ∧ 829 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 829 → ¬ q+1 ∣ 829+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*829^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+829)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 829^b) - (if i=0 then 1 else 3)*(1+829)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 829 29 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2490
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 829^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+829) =
        3 * (11 * (145879)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 145879).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good877 :
    877 ≤ 10^8 ∧ (877 : ℕ).Prime ∧ 877 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 877 → ¬ q+1 ∣ 877+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*877^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+877)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 877^b) - (if i=0 then 1 else 3)*(1+877)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 877 30 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2634
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 877^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+877) =
        3 * (5 * (11 * (103 * (317)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 103).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 317).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good997 :
    997 ≤ 10^8 ∧ (997 : ℕ).Prime ∧ 997 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 997 → ¬ q+1 ∣ 997+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*997^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+997)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 997^b) - (if i=0 then 1 else 3)*(1+997)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 997 32 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 2994
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 997^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+997) =
        3 * (5 * (464137)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 464137).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1009 :
    1009 ≤ 10^8 ∧ (1009 : ℕ).Prime ∧ 1009 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1009 → ¬ q+1 ∣ 1009+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1009^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1009)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1009^b) - (if i=0 then 1 else 3)*(1+1009)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1009 32 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3030
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1009^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1009) =
        3 * (11 * (29 * (7451))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 7451).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1033 :
    1033 ≤ 10^8 ∧ (1033 : ℕ).Prime ∧ 1033 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1033 → ¬ q+1 ∣ 1033+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1033^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1033)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1033^b) - (if i=0 then 1 else 3)*(1+1033)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1033 33 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3102
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1033^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1033) =
        3 * (31 * (80363)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 31).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 80363).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1069 :
    1069 ≤ 10^8 ∧ (1069 : ℕ).Prime ∧ 1069 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1069 → ¬ q+1 ∣ 1069+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1069^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1069)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1069^b) - (if i=0 then 1 else 3)*(1+1069)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1069 33 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3210
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1069^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1069) =
        3 * (83 * (32143)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 83).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 32143).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1093 :
    1093 ≤ 10^8 ∧ (1093 : ℕ).Prime ∧ 1093 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1093 → ¬ q+1 ∣ 1093+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1093^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1093)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1093^b) - (if i=0 then 1 else 3)*(1+1093)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1093 34 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3282
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1093^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1093) =
        3 * (11 * (253543)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 253543).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1117 :
    1117 ≤ 10^8 ∧ (1117 : ℕ).Prime ∧ 1117 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1117 → ¬ q+1 ∣ 1117+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1117^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1117)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1117^b) - (if i=0 then 1 else 3)*(1+1117)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1117 34 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3354
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1117^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1117) =
        3 * (5 * (439 * (1327))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 439).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1327).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1129 :
    1129 ≤ 10^8 ∧ (1129 : ℕ).Prime ∧ 1129 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1129 → ¬ q+1 ∣ 1129+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1129^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1129)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1129^b) - (if i=0 then 1 else 3)*(1+1129)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1129 34 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3390
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1129^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1129) =
        3 * (97 * (30677)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 97).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 30677).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1153 :
    1153 ≤ 10^8 ∧ (1153 : ℕ).Prime ∧ 1153 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1153 → ¬ q+1 ∣ 1153+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1153^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1153)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1153^b) - (if i=0 then 1 else 3)*(1+1153)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1153 34 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3462
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1153^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1153) =
        3 * (29 * (103 * (1039))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 103).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1039).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1201 :
    1201 ≤ 10^8 ∧ (1201 : ℕ).Prime ∧ 1201 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1201 → ¬ q+1 ∣ 1201+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1201^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1201)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1201^b) - (if i=0 then 1 else 3)*(1+1201)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1201 35 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3606
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1201^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1201) =
        3 * (5 * (673441)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 673441).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1213 :
    1213 ≤ 10^8 ∧ (1213 : ℕ).Prime ∧ 1213 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1213 → ¬ q+1 ∣ 1213+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1213^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1213)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1213^b) - (if i=0 then 1 else 3)*(1+1213)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1213 35 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3642
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1213^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1213) =
        3 * (3434813) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3434813).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1237 :
    1237 ≤ 10^8 ∧ (1237 : ℕ).Prime ∧ 1237 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1237 → ¬ q+1 ∣ 1237+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1237^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1237)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1237^b) - (if i=0 then 1 else 3)*(1+1237)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1237 36 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3714
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1237^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1237) =
        3 * (5 * (463 * (1543))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 463).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1543).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1297 :
    1297 ≤ 10^8 ∧ (1297 : ℕ).Prime ∧ 1297 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1297 → ¬ q+1 ∣ 1297+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1297^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1297)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1297^b) - (if i=0 then 1 else 3)*(1+1297)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1297 37 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3894
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1297^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1297) =
        3 * (5 * (785377)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 785377).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1321 :
    1321 ≤ 10^8 ∧ (1321 : ℕ).Prime ∧ 1321 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1321 → ¬ q+1 ∣ 1321+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1321^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1321)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1321^b) - (if i=0 then 1 else 3)*(1+1321)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1321 37 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 3966
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1321^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+1321) =
        3 * (113 * (77261)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 113).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 77261).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1381 :
    1381 ≤ 10^8 ∧ (1381 : ℕ).Prime ∧ 1381 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1381 → ¬ q+1 ∣ 1381+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1381^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1381)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1381^b) - (if i=0 then 1 else 3)*(1+1381)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1381 38 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4146
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1381^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1381) =
        3 * (5 * (890377)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 890377).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1453 :
    1453 ≤ 10^8 ∧ (1453 : ℕ).Prime ∧ 1453 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1453 → ¬ q+1 ∣ 1453+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1453^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1453)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1453^b) - (if i=0 then 1 else 3)*(1+1453)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1453 39 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4362
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1453^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1453) =
        3 * (59 * (101 * (827))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 59).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 101).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 827).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1489 :
    1489 ≤ 10^8 ∧ (1489 : ℕ).Prime ∧ 1489 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1489 → ¬ q+1 ∣ 1489+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1489^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1489)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1489^b) - (if i=0 then 1 else 3)*(1+1489)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1489 39 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4470
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1489^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1489) =
        3 * (11 * (107 * (4397))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 107).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 4397).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1597 :
    1597 ≤ 10^8 ∧ (1597 : ℕ).Prime ∧ 1597 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1597 → ¬ q+1 ∣ 1597+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1597^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1597)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1597^b) - (if i=0 then 1 else 3)*(1+1597)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1597 40 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4794
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1597^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1597) =
        3 * (5 * (31 * (193 * (199)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 31).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 193).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 199).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1621 :
    1621 ≤ 10^8 ∧ (1621 : ℕ).Prime ∧ 1621 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1621 → ¬ q+1 ∣ 1621+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1621^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1621)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1621^b) - (if i=0 then 1 else 3)*(1+1621)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1621 41 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4866
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1621^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+1621) =
        3 * (13144693) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 13144693).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1657 :
    1657 ≤ 10^8 ∧ (1657 : ℕ).Prime ∧ 1657 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1657 → ¬ q+1 ∣ 1657+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1657^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1657)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1657^b) - (if i=0 then 1 else 3)*(1+1657)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1657 41 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 4974
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1657^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+1657) =
        3 * (13 * (41 * (73 * (353)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 13).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 41).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 73).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 353).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1669 :
    1669 ≤ 10^8 ∧ (1669 : ℕ).Prime ∧ 1669 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1669 → ¬ q+1 ∣ 1669+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1669^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1669)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1669^b) - (if i=0 then 1 else 3)*(1+1669)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1669 41 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5010
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1669^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1669) =
        3 * (11 * (591079)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 591079).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1741 :
    1741 ≤ 10^8 ∧ (1741 : ℕ).Prime ∧ 1741 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1741 → ¬ q+1 ∣ 1741+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1741^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1741)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1741^b) - (if i=0 then 1 else 3)*(1+1741)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1741 42 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5226
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1741^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1741) =
        3 * (5 * (79 * (17911))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 79).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 17911).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1753 :
    1753 ≤ 10^8 ∧ (1753 : ℕ).Prime ∧ 1753 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1753 → ¬ q+1 ∣ 1753+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1753^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1753)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1753^b) - (if i=0 then 1 else 3)*(1+1753)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1753 42 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5262
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1753^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1753) =
        3 * (11 * (652063)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 652063).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1789 :
    1789 ≤ 10^8 ∧ (1789 : ℕ).Prime ∧ 1789 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1789 → ¬ q+1 ∣ 1789+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1789^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1789)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1789^b) - (if i=0 then 1 else 3)*(1+1789)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1789 43 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5370
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1789^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1789) =
        3 * (1249 * (5981)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1249).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5981).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1801 :
    1801 ≤ 10^8 ∧ (1801 : ℕ).Prime ∧ 1801 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1801 → ¬ q+1 ∣ 1801+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1801^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1801)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1801^b) - (if i=0 then 1 else 3)*(1+1801)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1801 43 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5406
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1801^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1801) =
        3 * (5 * (11 * (179 * (769)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 179).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 769).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1873 :
    1873 ≤ 10^8 ∧ (1873 : ℕ).Prime ∧ 1873 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1873 → ¬ q+1 ∣ 1873+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1873^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1873)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1873^b) - (if i=0 then 1 else 3)*(1+1873)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1873 44 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5622
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1873^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1873) =
        3 * (8188133) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 8188133).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1933 :
    1933 ≤ 10^8 ∧ (1933 : ℕ).Prime ∧ 1933 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1933 → ¬ q+1 ∣ 1933+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1933^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1933)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1933^b) - (if i=0 then 1 else 3)*(1+1933)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1933 44 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5802
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1933^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1933) =
        3 * (11 * (433 * (1831))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 433).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1831).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good1993 :
    1993 ≤ 10^8 ∧ (1993 : ℕ).Prime ∧ 1993 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 1993 → ¬ q+1 ∣ 1993+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*1993^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+1993)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 1993^b) - (if i=0 then 1 else 3)*(1+1993)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 1993 45 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 5982
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 1993^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+1993) =
        3 * (9270773) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 9270773).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2017 :
    2017 ≤ 10^8 ∧ (2017 : ℕ).Prime ∧ 2017 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2017 → ¬ q+1 ∣ 2017+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2017^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2017)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2017^b) - (if i=0 then 1 else 3)*(1+2017)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2017 45 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 6054
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2017^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2017) =
        3 * (5 * (11 * (172643))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 172643).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2137 :
    2137 ≤ 10^8 ∧ (2137 : ℕ).Prime ∧ 2137 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2137 → ¬ q+1 ∣ 2137+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2137^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2137)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2137^b) - (if i=0 then 1 else 3)*(1+2137)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2137 47 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 6414
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2137^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2137) =
        3 * (5 * (59 * (36131))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 59).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 36131).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2161 :
    2161 ≤ 10^8 ∧ (2161 : ℕ).Prime ∧ 2161 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2161 → ¬ q+1 ∣ 2161+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2161^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2161)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2161^b) - (if i=0 then 1 else 3)*(1+2161)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2161 47 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 6486
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2161^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2161) =
        3 * (5 * (59 * (36947))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 59).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 36947).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2221 :
    2221 ≤ 10^8 ∧ (2221 : ℕ).Prime ∧ 2221 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2221 → ¬ q+1 ∣ 2221+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2221^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2221)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2221^b) - (if i=0 then 1 else 3)*(1+2221)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2221 48 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 6666
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2221^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+2221) =
        3 * (24673093) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 24673093).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2269 :
    2269 ≤ 10^8 ∧ (2269 : ℕ).Prime ∧ 2269 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2269 → ¬ q+1 ∣ 2269+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2269^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2269)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2269^b) - (if i=0 then 1 else 3)*(1+2269)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2269 48 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 6810
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2269^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2269) =
        3 * (101 * (271 * (439))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 101).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 271).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 439).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2341 :
    2341 ≤ 10^8 ∧ (2341 : ℕ).Prime ∧ 2341 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2341 → ¬ q+1 ∣ 2341+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2341^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2341)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2341^b) - (if i=0 then 1 else 3)*(1+2341)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2341 49 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7026
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2341^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2341) =
        3 * (5 * (31 * (179 * (461)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 31).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 179).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 461).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2377 :
    2377 ≤ 10^8 ∧ (2377 : ℕ).Prime ∧ 2377 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2377 → ¬ q+1 ∣ 2377+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2377^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2377)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2377^b) - (if i=0 then 1 else 3)*(1+2377)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2377 49 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7134
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2377^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2377) =
        3 * (5 * (2637361)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 2637361).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2389 :
    2389 ≤ 10^8 ∧ (2389 : ℕ).Prime ∧ 2389 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2389 → ¬ q+1 ∣ 2389+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2389^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2389)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2389^b) - (if i=0 then 1 else 3)*(1+2389)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2389 49 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7170
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2389^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2389) =
        3 * (79 * (103 * (1637))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 79).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 103).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1637).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2437 :
    2437 ≤ 10^8 ∧ (2437 : ℕ).Prime ∧ 2437 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2437 → ¬ q+1 ∣ 2437+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2437^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2437)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2437^b) - (if i=0 then 1 else 3)*(1+2437)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2437 50 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7314
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2437^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2437) =
        3 * (5 * (607 * (4567))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 607).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 4567).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2473 :
    2473 ≤ 10^8 ∧ (2473 : ℕ).Prime ∧ 2473 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2473 → ¬ q+1 ∣ 2473+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2473^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2473)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2473^b) - (if i=0 then 1 else 3)*(1+2473)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2473 50 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7422
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2473^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2473) =
        3 * (14273333) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 14273333).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2557 :
    2557 ≤ 10^8 ∧ (2557 : ℕ).Prime ∧ 2557 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2557 → ¬ q+1 ∣ 2557+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2557^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2557)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2557^b) - (if i=0 then 1 else 3)*(1+2557)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2557 51 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7674
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2557^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+2557) =
        3 * (41 * (53 * (101 * (149)))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 41).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 53).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 101).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 149).2 (by norm_num))⟩⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2593 :
    2593 ≤ 10^8 ∧ (2593 : ℕ).Prime ∧ 2593 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2593 → ¬ q+1 ∣ 2593+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2593^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2593)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2593^b) - (if i=0 then 1 else 3)*(1+2593)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2593 51 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 7782
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2593^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2593) =
        3 * (11 * (1426543)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1426543).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2677 :
    2677 ≤ 10^8 ∧ (2677 : ℕ).Prime ∧ 2677 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2677 → ¬ q+1 ∣ 2677+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2677^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2677)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2677^b) - (if i=0 then 1 else 3)*(1+2677)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2677 52 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8034
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2677^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2677) =
        3 * (5 * (11 * (304091))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 304091).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2689 :
    2689 ≤ 10^8 ∧ (2689 : ℕ).Prime ∧ 2689 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2689 → ¬ q+1 ∣ 2689+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2689^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2689)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2689^b) - (if i=0 then 1 else 3)*(1+2689)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2689 52 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8070
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2689^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2689) =
        3 * (79 * (213611)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 79).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 213611).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2713 :
    2713 ≤ 10^8 ∧ (2713 : ℕ).Prime ∧ 2713 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2713 → ¬ q+1 ∣ 2713+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2713^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2713)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2713^b) - (if i=0 then 1 else 3)*(1+2713)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2713 53 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8142
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2713^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2713) =
        3 * (31 * (554123)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 31).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 554123).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2797 :
    2797 ≤ 10^8 ∧ (2797 : ℕ).Prime ∧ 2797 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2797 → ¬ q+1 ∣ 2797+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2797^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2797)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2797^b) - (if i=0 then 1 else 3)*(1+2797)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2797 53 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8394
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2797^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2797) =
        3 * (5 * (1091 * (3347))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1091).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3347).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2833 :
    2833 ≤ 10^8 ∧ (2833 : ℕ).Prime ∧ 2833 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2833 → ¬ q+1 ∣ 2833+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2833^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2833)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2833^b) - (if i=0 then 1 else 3)*(1+2833)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2833 54 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8502
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2833^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2833) =
        3 * (3361 * (5573)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3361).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5573).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2857 :
    2857 ≤ 10^8 ∧ (2857 : ℕ).Prime ∧ 2857 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2857 → ¬ q+1 ∣ 2857+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2857^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2857)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2857^b) - (if i=0 then 1 else 3)*(1+2857)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2857 54 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8574
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2857^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+2857) =
        3 * (29 * (89 * (15817))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 29).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 89).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 15817).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good2917 :
    2917 ≤ 10^8 ∧ (2917 : ℕ).Prime ∧ 2917 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 2917 → ¬ q+1 ∣ 2917+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*2917^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+2917)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 2917^b) - (if i=0 then 1 else 3)*(1+2917)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 2917 55 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 8754
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 2917^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+2917) =
        3 * (5 * (1423 * (2791))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 1423).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 2791).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3061 :
    3061 ≤ 10^8 ∧ (3061 : ℕ).Prime ∧ 3061 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3061 → ¬ q+1 ∣ 3061+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3061^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3061)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3061^b) - (if i=0 then 1 else 3)*(1+3061)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3061 56 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9186
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3061^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3061) =
        3 * (5 * (83 * (52691))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 83).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 52691).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3109 :
    3109 ≤ 10^8 ∧ (3109 : ℕ).Prime ∧ 3109 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3109 → ¬ q+1 ∣ 3109+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3109^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3109)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3109^b) - (if i=0 then 1 else 3)*(1+3109)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3109 56 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9330
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3109^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3109) =
        3 * (22557869) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 22557869).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3169 :
    3169 ≤ 10^8 ∧ (3169 : ℕ).Prime ∧ 3169 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3169 → ¬ q+1 ∣ 3169+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3169^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3169)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3169^b) - (if i=0 then 1 else 3)*(1+3169)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3169 57 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9510
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3169^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3169) =
        3 * (73 * (321053)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 73).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 321053).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3217 :
    3217 ≤ 10^8 ∧ (3217 : ℕ).Prime ∧ 3217 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3217 → ¬ q+1 ∣ 3217+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3217^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3217)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3217^b) - (if i=0 then 1 else 3)*(1+3217)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3217 57 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9654
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3217^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3217) =
        3 * (5 * (269 * (17957))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 269).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 17957).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3253 :
    3253 ≤ 10^8 ∧ (3253 : ℕ).Prime ∧ 3253 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3253 → ¬ q+1 ∣ 3253+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3253^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3253)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3253^b) - (if i=0 then 1 else 3)*(1+3253)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3253 58 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9762
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3253^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3253) =
        3 * (11 * (2245063)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 2245063).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3301 :
    3301 ≤ 10^8 ∧ (3301 : ℕ).Prime ∧ 3301 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3301 → ¬ q+1 ∣ 3301+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3301^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3301)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3301^b) - (if i=0 then 1 else 3)*(1+3301)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3301 58 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9906
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3301^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3301) =
        3 * (5 * (223 * (22807))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 5).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 223).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 22807).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3313 :
    3313 ≤ 10^8 ∧ (3313 : ℕ).Prime ∧ 3313 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3313 → ¬ q+1 ∣ 3313+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3313^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3313)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3313^b) - (if i=0 then 1 else 3)*(1+3313)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3313 58 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 9942
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3313^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3313) =
        3 * (25615013) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 25615013).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3433 :
    3433 ≤ 10^8 ∧ (3433 : ℕ).Prime ∧ 3433 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3433 → ¬ q+1 ∣ 3433+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3433^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3433)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3433^b) - (if i=0 then 1 else 3)*(1+3433)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3433 59 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 10302
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3433^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3433) =
        3 * (27504053) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 27504053).2 (by norm_num))⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3469 :
    3469 ≤ 10^8 ∧ (3469 : ℕ).Prime ∧ 3469 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3469 → ¬ q+1 ∣ 3469+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3469^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3469)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3469^b) - (if i=0 then 1 else 3)*(1+3469)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3469 59 (by decide) (by decide +kernel),
    2, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 10410
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (2+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3469^b) - (if (2 : ℕ)=0 then 1 else 3)*(1+3469) =
        3 * (11 * (269 * (9491))) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 11).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 269).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 9491).2 (by norm_num))⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem good3517 :
    3517 ≤ 10^8 ∧ (3517 : ℕ).Prime ∧ 3517 ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < 3517 → ¬ q+1 ∣ 3517+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*3517^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+3517)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), 3517^b) - (if i=0 then 1 else 3)*(1+3517)) := by
  refine ⟨by decide, by norm_num, by decide, noSmallerOfDivisorPairs 3517 60 (by decide) (by decide +kernel),
    3, 2, by decide, by decide, ?_, ?_⟩
  · change Squarefree 10554
    decide +kernel
  · rw [show (∑ a ∈ Finset.range (3+1), 2^a) *
      (∑ b ∈ Finset.range (2+1), 3517^b) - (if (3 : ℕ)=0 then 1 else 3)*(1+3517) =
        3 * (4889 * (12653)) by norm_num [Finset.sum_range_succ]]
    exact (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 3).2 (by norm_num)), (Nat.squarefree_mul (by decide)).2 ⟨Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 4889).2 (by norm_num)), Irreducible.squarefree ((Nat.irreducible_iff_nat_prime 12653).2 (by norm_num))⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem goodEighty : ∃ L : Finset ℕ, 80 ≤ L.card ∧ ∀ p ∈ L,
    p ≤ 10^8 ∧ (p : ℕ).Prime ∧ p ≠ 2 ∧
    (∀ q : ℕ, q.Prime → q < p → ¬ q+1 ∣ p+1) ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ 10^8 ∧
      Squarefree ((if i=0 then 1 else 3)*(1+p)) ∧
      Squarefree ((∑ a ∈ Finset.range (i+1), 2^a) *
        (∑ b ∈ Finset.range (j+1), p^b) - (if i=0 then 1 else 3)*(1+p)) := by
  refine ⟨{13, 37, 61, 73, 109, 157, 193, 229, 277, 313, 373, 397, 409, 421, 457, 541, 613, 661, 673, 709, 733, 757, 829, 877, 997, 1009, 1033, 1069, 1093, 1117, 1129, 1153, 1201, 1213, 1237, 1297, 1321, 1381, 1453, 1489, 1597, 1621, 1657, 1669, 1741, 1753, 1789, 1801, 1873, 1933, 1993, 2017, 2137, 2161, 2221, 2269, 2341, 2377, 2389, 2437, 2473, 2557, 2593, 2677, 2689, 2713, 2797, 2833, 2857, 2917, 3061, 3109, 3169, 3217, 3253, 3301, 3313, 3433, 3469, 3517}, by decide +kernel, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good13
  · exact good37
  · exact good61
  · exact good73
  · exact good109
  · exact good157
  · exact good193
  · exact good229
  · exact good277
  · exact good313
  · exact good373
  · exact good397
  · exact good409
  · exact good421
  · exact good457
  · exact good541
  · exact good613
  · exact good661
  · exact good673
  · exact good709
  · exact good733
  · exact good757
  · exact good829
  · exact good877
  · exact good997
  · exact good1009
  · exact good1033
  · exact good1069
  · exact good1093
  · exact good1117
  · exact good1129
  · exact good1153
  · exact good1201
  · exact good1213
  · exact good1237
  · exact good1297
  · exact good1321
  · exact good1381
  · exact good1453
  · exact good1489
  · exact good1597
  · exact good1621
  · exact good1657
  · exact good1669
  · exact good1741
  · exact good1753
  · exact good1789
  · exact good1801
  · exact good1873
  · exact good1933
  · exact good1993
  · exact good2017
  · exact good2137
  · exact good2161
  · exact good2221
  · exact good2269
  · exact good2341
  · exact good2377
  · exact good2389
  · exact good2437
  · exact good2473
  · exact good2557
  · exact good2593
  · exact good2677
  · exact good2689
  · exact good2713
  · exact good2797
  · exact good2833
  · exact good2857
  · exact good2917
  · exact good3061
  · exact good3109
  · exact good3169
  · exact good3217
  · exact good3253
  · exact good3301
  · exact good3313
  · exact good3433
  · exact good3469
  · exact good3517


end A300984Cert

/-! Modular restrictions on the search space for OEIS A300984. -/
namespace A300984Arith

open Finset

private theorem sum_head (p j : ℕ) (hj : 0 < j) :
    ∃ a : ℕ, (∑ b ∈ range (j+1), p^b) = 1+p+p^2*a := by
  refine ⟨∑ b ∈ range (j-1), p^b, ?_⟩
  rw [show j+1 = 2+(j-1) by omega, sum_range_add]
  have h : (∑ b ∈ range (j-1), p^(2+b)) = p^2 * ∑ b ∈ range (j-1), p^b := by
    simp only [pow_add, mul_sum]
  rw [h]
  norm_num [sum_range_succ]

theorem restrictions {p i j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hj : 0 < j)
    (hs : Squarefree ((if i = 0 then 1 else 3)*(1+p)))
    (ht : Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b)
      - (if i = 0 then 1 else 3)*(1+p))) :
    2 ≤ i ∧ 2 ≤ j ∧ p % 12 = 1 := by
  have hi : 2 ≤ i := by
    by_contra! hi
    obtain ⟨a, hsum⟩ := sum_head p j hj
    have hnot := (Nat.squarefree_iff_prime_squarefree.mp ht) p hp
    apply hnot
    interval_cases i
    · simp only [zero_add, sum_range_one, pow_zero, one_mul, if_true, hsum]
      refine ⟨a, ?_⟩
      rw [Nat.add_sub_cancel_left, pow_two]
    · simp only [one_ne_zero, if_false, hsum]
      norm_num [sum_range_succ]
      refine ⟨3*a, ?_⟩
      apply Nat.sub_eq_of_eq_add
      ring
  simp only [if_neg (by omega : i ≠ 0)] at hs ht
  have hj' : 2 ≤ j := by
    by_contra! hj'
    have heq : j = 1 := by omega
    subst j
    obtain ⟨a, hsum⟩ := sum_head 2 i (by omega)
    apply (Nat.squarefree_iff_prime_squarefree.mp ht) 2 Nat.prime_two
    refine ⟨a*(1+p), ?_⟩
    rw [hsum]
    norm_num [sum_range_succ]
    apply Nat.sub_eq_of_eq_add
    ring
  have hmod4 : p % 4 = 1 := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    have hnot := (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two
    by_contra! hn
    apply hnot
    have h : 4 ∣ 1+p := by omega
    simpa only [show 2*2 = 4 by decide] using dvd_mul_of_dvd_right h 3
  have hmod3 : p % 3 = 1 := by
    have h₀ : p % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have : p = 3 := (Nat.dvd_prime_two_le hp (by decide)).mp h3 |>.symm
      omega
    have h₂ : p % 3 ≠ 2 := by
      intro h
      apply (Nat.squarefree_iff_prime_squarefree.mp hs) 3 (by decide)
      have hd : 3 ∣ 1+p := by omega
      exact Nat.mul_dvd_mul_left 3 hd
    omega
  exact ⟨hi, hj', by omega⟩

theorem sqrt_bound {B p i j : ℕ} (hp : p.Prime) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hB : 2^i*p^j ≤ B) : p ≤ Nat.sqrt (B/4) := by
  apply Nat.le_sqrt'.2
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have h₂ := Nat.pow_le_pow_right hp.pos hj
  have hpB : 2^2*p^2 ≤ B := (Nat.mul_le_mul h₁ h₂).trans hB
  omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem count_primes :
    ((range 5001).filter fun p => p % 12 = 1 ∧ p.Prime).card ≤ 159 := by
  let divisors : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
  let P := (range 417).filter fun k => 1 < 12*k+1 ∧
    divisors.all (fun d => decide (12*k+1 = d ∨ ¬d ∣ 12*k+1)) = true
  have hP : P.card = 159 := by
    dsimp only [P, divisors]
    decide +kernel
  have ht : ∀ d ∈ divisors, 2 ≤ d := by
    intro d hd
    simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  calc
    _ ≤ (P.image (fun k => 12*k+1)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hpbound, hpmod, hprime⟩ := mem_filter.mp hp
      have hpmax := mem_range.mp hpbound
      have hf : 12*(p/12)+1 = p := by omega
      apply mem_image.mpr
      refine ⟨p/12, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩, hf⟩
      · rw [hf]
        exact hprime.one_lt
      · rw [hf]
        apply List.all_eq_true.mpr
        intro d hd
        apply decide_eq_true
        by_cases h : d ∣ p
        · exact Or.inl ((Nat.dvd_prime_two_le hprime (ht d hd)).mp h).symm
        · exact Or.inr h
    _ ≤ P.card := card_image_le
    _ = 159 := hP

end A300984Arith

open Finset OMA.S_oeis_a300984

namespace OMA.R_oeis_a300984_R1_H2_R1

private theorem normalized (B : ℕ) : (by
  classical
  exact
    let F : Finset ℕ := (range (B+1)).filter fun p ↦ p.Prime ∧ p ≠ 2 ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ B ∧
    Squarefree ((if i = 0 then 1 else 3)*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - (if i = 0 then 1 else 3)*(1+p))
    let G : Finset ℕ := (range (Nat.sqrt (B/4)+1)).filter fun p ↦ p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ B ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))
    F = G : Prop) := by
  classical
  dsimp only
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hp, hp2, i, j, hj, hb, hs, ht⟩
    obtain ⟨hi, hj', hres⟩ := A300984Arith.restrictions hp hp2 hj hs ht
    have hsqrt := A300984Arith.sqrt_bound hp hi hj' hb
    refine ⟨by omega, hres, hp, i, j, hi, hj', hb, ?_, ?_⟩
    · simpa only [if_neg (by omega : i ≠ 0)] using hs
    · simpa only [if_neg (by omega : i ≠ 0)] using ht
  · rintro ⟨hsqrt, hres, hp, i, j, hi, hj, hb, hs, ht⟩
    have hpB : p ≤ B := (Nat.le_of_lt_succ hsqrt).trans
      ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
    refine ⟨by omega, hp, by omega, i, j, by omega, hb, ?_, ?_⟩
    · simpa only [if_neg (by omega : i ≠ 0)] using hs
    · simpa only [if_neg (by omega : i ≠ 0)] using ht

private theorem small_case (B : ℕ) (hB : B = 10^8) (F : Finset ℕ)
    (membership : ∀ p, p ∈ F ↔ p ≤ B ∧ p.Prime ∧ p ≠ 2 ∧
      ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ B ∧
      Squarefree ((if i = 0 then 1 else 3)*(1+p)) ∧
      Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b)
        - (if i = 0 then 1 else 3)*(1+p)))
    (certificate : ∃ L : Finset ℕ, 80 ≤ L.card ∧ ∀ p ∈ L,
      p ≤ 10^8 ∧ p.Prime ∧ p ≠ 2 ∧ (∀ q : ℕ, q.Prime → q < p → ¬ q+1 ∣ p+1) ∧
      ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ 10^8 ∧
      Squarefree ((if i = 0 then 1 else 3)*(1+p)) ∧
      Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b)
        - (if i = 0 then 1 else 3)*(1+p))) :
    (by classical exact F.card < 2*(F.filter isA082539).card : Prop) := by
  classical
  have hupper : F.card ≤ 159 := by
    apply le_trans ?_ A300984Arith.count_primes
    apply card_le_card
    intro p hp
    obtain ⟨_, hp, hp2, i, j, hj, hb, hs, ht⟩ := (membership p).mp hp
    obtain ⟨hi, hj', hres⟩ := A300984Arith.restrictions hp hp2 hj hs ht
    have hbound := A300984Arith.sqrt_bound hp hi hj' hb
    have hsqrt : Nat.sqrt (B/4) = 5000 := by rw [hB]; decide +kernel
    rw [hsqrt] at hbound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hres, hp⟩
  obtain ⟨L, hL, hall⟩ := certificate
  have hlower : 80 ≤ (F.filter isA082539).card := by
    apply hL.trans
    apply card_le_card
    intro p hp
    obtain ⟨hpB, hp', hp2, hgood, i, j, hj, hab, hs, ht⟩ := hall p hp
    refine mem_filter.mpr ⟨(membership p).mpr ?_, hp', hgood⟩
    rw [hB]
    exact ⟨hpB, hp', hp2, i, j, hj, hab, hs, ht⟩
  omega

/-- The next finite counting test, at the bound 10^9. -/
def H1 : Prop := by
  classical
  let G (B : ℕ) : Finset ℕ := (range (Nat.sqrt (B/4)+1)).filter fun p ↦ p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ B ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))
  exact (G (10^9)).card < 2*((G (10^9)).filter isA082539).card

/-- The remaining counting estimate for bounds 10^m with m at least 10. -/
def H2 : Prop := by
  classical
  let G (B : ℕ) : Finset ℕ := (range (Nat.sqrt (B/4)+1)).filter fun p ↦ p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ B ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))
  exact ∀ m : ℕ, 10 ≤ m → (G (10^m)).card < 2*((G (10^m)).filter isA082539).card

theorem main : H1 → H2 → OMA.R_oeis_a300984_R1.H2 := by
  classical
  intro hmid htail
  intro m hm
  let F (B : ℕ) : Finset ℕ := (range (B+1)).filter fun p ↦ p.Prime ∧ p ≠ 2 ∧
    ∃ i j : ℕ, 0 < j ∧ 2^i*p^j ≤ B ∧
    Squarefree ((if i = 0 then 1 else 3)*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - (if i = 0 then 1 else 3)*(1+p))
  let G (B : ℕ) : Finset ℕ := (range (Nat.sqrt (B/4)+1)).filter fun p ↦ p % 12 = 1 ∧ p.Prime ∧
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ 2^i*p^j ≤ B ∧
    Squarefree (3*(1+p)) ∧
    Squarefree ((∑ a ∈ range (i+1), 2^a) * (∑ b ∈ range (j+1), p^b) - 3*(1+p))
  have first (B : ℕ) (hB : B = 10^8) :
      (F B).card < 2*((F B).filter isA082539).card := by
    apply small_case B hB (F B) ?_ A300984Cert.goodEighty
    intro p
    simp only [F, mem_filter, mem_range, Nat.lt_succ_iff]
  change (F (10^m)).card < 2*((F (10^m)).filter isA082539).card
  by_cases hm8 : m = 8
  · subst m
    exact first (10^8) rfl
  · have hnorm : F (10^m) = G (10^m) := normalized (10^m)
    rw [hnorm]
    by_cases hm9 : m = 9
    · subst m
      exact hmid
    · exact htail m (by omega)

end OMA.R_oeis_a300984_R1_H2_R1
