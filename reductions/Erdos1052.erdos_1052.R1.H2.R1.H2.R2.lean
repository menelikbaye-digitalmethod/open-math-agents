import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! # A multiplicity-one criterion for the sparse repeated-prime family

The proof uses the unitary divisor product identity and the fixed prime-count
finiteness theorem of Subbarao and Warren formalized by @adammcarter.
The new estimate allows the number of repeated primes to be unbounded. -/

-- Credit: @hkvst

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2

private theorem gap_mono {u v Q R : ℕ} (hu : u ≤ 2 * v) (h : Q * u + v ≤ 2 * Q * v)
    (hQR : Q ≤ R) : R * u + v ≤ 2 * R * v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hQR
  nlinarith only [h, Nat.mul_le_mul_left d hu]

/-- Products of at most `k` fractions `(p+1)/p` below two stay uniformly
away from two. The statement uses integer numerators and denominators. -/
theorem simple_gap (k : ℕ) : ∃ Q : ℕ, 0 < Q ∧ ∀ P : Finset ℕ, P.card ≤ k →
    let u := ∏ p ∈ P, (p + 1)
    let v := ∏ p ∈ P, p
    u < 2 * v → Q * u + v ≤ 2 * Q * v := by
  induction k with
  | zero =>
    refine ⟨1, by decide, fun P hP => ?_⟩
    have h := Finset.card_eq_zero.mp (by omega : P.card = 0)
    subst P
    simp
  | succ k ih =>
    obtain ⟨Q, hQ, hprev⟩ := ih
    let M := (4 * Q) ^ (k + 1) + 2 * Q
    refine ⟨M, by dsimp [M]; positivity, fun P hcard => ?_⟩
    dsimp only
    intro hsub
    by_cases hsmall : ∀ p ∈ P, p ≤ 4 * Q
    · have hden : ∏ p ∈ P, p ≤ M := calc
        ∏ p ∈ P, p ≤ ∏ _p ∈ P, 4 * Q := Finset.prod_le_prod' hsmall
        _ = (4 * Q) ^ P.card := by simp
        _ ≤ (4 * Q) ^ (k + 1) := Nat.pow_le_pow_right (by omega) hcard
        _ ≤ M := Nat.le_add_right _ _
      have ht := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hsub)
      nlinarith only [hden, ht]
    · push Not at hsmall
      obtain ⟨p, hp, hlarge⟩ := hsmall
      let T := P.erase p
      let u := ∏ r ∈ T, (r + 1)
      let v := ∏ r ∈ T, r
      have hcardT : T.card ≤ k := by have := Finset.card_erase_add_one hp; dsimp [T]; omega
      have hU : ∏ r ∈ P, (r + 1) = (p + 1) * u := (Finset.mul_prod_erase _ _ hp).symm
      have hV : ∏ r ∈ P, r = p * v := (Finset.mul_prod_erase _ _ hp).symm
      rw [hU, hV] at hsub ⊢
      have hu : u < 2 * v := by
        by_contra! hf
        nlinarith only [hsub, Nat.mul_le_mul_left p hf]
      have h := hprev T hcardT hu
      change Q * u + v ≤ 2 * Q * v at h
      apply gap_mono hsub.le (Q := 2 * Q) _ (Nat.le_add_left _ _)
      have hcost : 2 * Q * u ≤ p * v := calc
        2 * Q * u ≤ 2 * Q * (2 * v) := Nat.mul_le_mul_left _ hu.le
        _ = 4 * Q * v := by ring
        _ ≤ p * v := Nat.mul_le_mul_right _ hlarge.le
      nlinarith only [Nat.mul_le_mul_left (2 * p) h, hcost]

/-- Multiplying the lower bounds `f/(f+1) ≥ 1-1/d` costs at most `card s / d`.
No bound on the largest member or its exponent enters this estimate. -/
private theorem product_loss {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (d : ℕ)
    (hfd : ∀ z ∈ s, d ≤ f z + 1) (hcard : s.card ≤ d) :
    (d - s.card) * (∏ z ∈ s, (1 + f z)) ≤ d * ∏ z ∈ s, f z := by
  induction s using Finset.induction with
  | empty => simp
  | insert z t hz ih =>
    have hct : t.card + 1 ≤ d := by simpa [Finset.card_insert_of_notMem hz] using hcard
    have hf := hfd z (Finset.mem_insert_self _ _)
    have ht := ih (fun i hi => hfd i (Finset.mem_insert_of_mem hi)) (by omega)
    rw [Finset.card_insert_of_notMem hz, Finset.prod_insert hz, Finset.prod_insert hz]
    have hdiff : d - t.card = (d - (t.card + 1)) + 1 := by omega
    have hstep : (d - (t.card + 1)) * (1 + f z) ≤ f z * (d - t.card) := by
      rw [hdiff]
      have : d - (t.card + 1) ≤ f z := by omega
      nlinarith only [this]
    calc
      _ = ((d - (t.card + 1)) * (1 + f z)) * ∏ i ∈ t, (1 + f i) := by ring
      _ ≤ (f z * (d - t.card)) * ∏ i ∈ t, (1 + f i) := Nat.mul_le_mul_right _ hstep
      _ = f z * ((d - t.card) * ∏ i ∈ t, (1 + f i)) := by ring
      _ ≤ f z * (d * ∏ i ∈ t, f i) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

private theorem repeated_product_bound {S : Finset ℕ} {e : ℕ → ℕ} {B : ℕ}
    (hB : 0 < B) (hcount : B ≤ S.card) (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hexp : ∀ z ∈ S, 2 ≤ e z) :
    B * (∏ z ∈ S, (1 + z ^ e z)) ≤ (B + 1) * ∏ z ∈ S, z ^ e z := by
  let b := S.card
  have hb : 0 < b := hB.trans_le hcount
  have h := product_loss S (fun z => z ^ e z) ((B + 1) * b) (by
    intro z hz
    have hz' : b + 3 ≤ z := hmin z hz
    have hden : (B + 1) * b ≤ z * z := Nat.mul_le_mul (by dsimp [b] at *; omega) (by omega)
    have hpow := Nat.pow_le_pow_right (by omega : 0 < z) (hexp z hz)
    rw [pow_two] at hpow
    omega) (by change b ≤ (B + 1) * b; nlinarith)
  have hd : (B + 1) * b - S.card = B * b := by change (B + 1) * b - b = B * b; rw [Nat.add_mul]; simp
  rw [hd] at h
  apply Nat.le_of_mul_le_mul_right (c := b) _ hb
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem coefficient_gap {Q : ℕ} (hQ : 0 < Q) :
    (8 * Q + 1) ^ 2 * (2 * Q - 1) < 2 * Q * (8 * Q) ^ 2 := by
  cases Q with
  | zero => omega
  | succ q =>
    have h : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [h]
    nlinarith only [Nat.zero_le (q * q), Nat.zero_le q]

private theorem total_count_bound (L : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ L → padicValNat 2 n ≤ A := by
  let T := ⋃ k ∈ Set.Iic L, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hf : T.Finite := (Set.finite_Iic L).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (fun n => padicValNat 2 n)).bddAbove
  exact ⟨A, fun n hn hk => hA ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩⟩

/-- A subcritical simple-prime product cannot be made critical by both a
sufficiently dilute repeated-prime product and a sufficiently large power of two. -/
private theorem excludes_large_kernel {Q t x y u v : ℕ} (hQ : 0 < Q) (ht : 0 < t)
    (hx : 0 < x) (hv : 0 < v) (hgap : Q * u + v ≤ 2 * Q * v)
    (hbal : (t + 1) * y * u = (t * 2) * x * v) (htB : 8 * Q ≤ t)
    (hrep : (8 * Q) * y ≤ (8 * Q + 1) * x) : False := by
  let B := 8 * Q
  have hstep : B * (t + 1) ≤ (B + 1) * t := by dsimp [B]; nlinarith only [htB]
  have hpred : 2 * Q-1 + 1 = 2 * Q := by omega
  have hsplit : (2 * Q-1) * v + v = 2 * Q * v := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hpred]
  have hg : Q * u ≤ (2 * Q-1) * v := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right (coefficient_gap hQ) (Nat.mul_pos (Nat.mul_pos ht hx) hv)
  change (B + 1) ^ 2 * (2 * Q-1) * (t * x * v) < 2 * Q * B ^ 2 * (t * x * v) at hlt
  apply (Nat.not_le_of_gt hlt)
  calc
    2 * Q * B ^ 2 * (t * x * v) = (B ^ 2 * Q) * ((t * 2) * x * v) := by ring
    _ = (B * (t + 1)) * (B * y) * (Q * u) := by rw [← hbal]; ring
    _ ≤ ((B + 1) * t) * ((B + 1) * x) * ((2 * Q-1) * v) := Nat.mul_le_mul (Nat.mul_le_mul hstep hrep) hg
    _ = (B + 1) ^ 2 * (2 * Q-1) * (t * x * v) := by ring

/-- For the sparse repeated-prime family, a bound for the number of odd primes
of exponent one already bounds the 2-adic valuation. No cardinality bound on
the set of repeated primes is assumed. -/
theorem bounded_of_simple_count (k : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, S.card + 3 ≤ z) → ((n.primeFactors.erase 2) \ S).card ≤ k → padicValNat 2 n ≤ A := by
  obtain ⟨Q, hQ, gap⟩ := simple_gap k
  obtain ⟨A, hA⟩ := total_count_bound (k + 8 * Q + 1)
  refine ⟨max (8 * Q) A, ?_⟩
  intro n hn S hS hmin hk
  by_cases ha : padicValNat 2 n ≤ 8 * Q
  · exact ha.trans (le_max_left _ _)
  have hn0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  let P := (n.primeFactors.erase 2) \ S
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨hp, hne, hd⟩ := (hS z).mp hz
    exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)).trans hd, hn0⟩⟩
  have hR : (n.primeFactors.erase 2).filter (fun z => z ∈ S) = S := by
    ext z
    exact Finset.mem_filter.trans ⟨And.right, fun hz => ⟨hSsub hz, hz⟩⟩
  have hP : (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ S) = P := by
    ext z
    simp [P]
  have hparts := Finset.card_filter_add_card_filter_not (s := n.primeFactors.erase 2) (fun z => z ∈ S)
  rw [hR, hP] at hparts
  by_cases hcount : S.card < 8 * Q
  · apply le_trans (hA n hn ?_) (le_max_right _ _)
    have := Finset.card_erase_add_one h2mem
    change P.card ≤ k at hk
    omega
  have hexp : ∀ z ∈ S, 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨hp, _, hd⟩ := (hS z).mp hz
    exact (hp.pow_dvd_iff_le_factorization hn0).mp hd
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hne hout
    have hp := Nat.prime_of_mem_primeFactors hr
    have hp0 := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hout ((hS r).mpr ⟨hp, hne, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  rw [hR, hP, hfac, pow_succ] at E
  let t := 2 ^ padicValNat 2 n
  let x := ∏ z ∈ S, z ^ n.factorization z
  let y := ∏ z ∈ S, (1 + z ^ n.factorization z)
  let u := ∏ p ∈ P, (p + 1)
  let v := ∏ p ∈ P, p
  change (t + 1) * y * u = (t * 2) * x * v at E
  have ht : 0 < t := pow_pos (by decide : (0:ℕ)<2) _
  have hx : 0 < x := Finset.prod_pos fun z hz => pow_pos (by have := hmin z hz; omega) _
  have hv : 0 < v := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)).pos
  have hxy : x ≤ y := Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hsub : u < 2 * v := by
    by_contra! hu
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left (t + 1) hxy) hu
    nlinarith only [h, E, Nat.mul_pos hx hv]
  have hgap := gap P hk hsub
  have hrep := repeated_product_bound (e := n.factorization) (B := 8 * Q) (by omega) (by omega) hmin hexp
  have htB : 8 * Q ≤ t := by have ht' := Nat.lt_two_pow_self (n := padicValNat 2 n); dsimp [t]; omega
  exact (excludes_large_kernel hQ ht hx hv hgap E htB hrep).elim

-- Bound the number of odd multiplicity-one primes for which the unitary factor is a pure power of two.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ K

-- Bound the number of odd multiplicity-one primes whose unitary factor has an odd prime divisor.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  obtain ⟨A, hA⟩ := bounded_of_simple_count (K + L)
  refine ⟨A, ?_⟩
  intro n hn hns S hS hz hprod h4 h3 hN
  apply hA n hn S hS (fun z h => (hz z h).2)
  have hM := hK n hn hns S hS hz hprod h4 h3 hN
  have hO := hL n hn hns S hS hz hprod h4 h3 hN
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (n.primeFactors.erase 2) \ S) (fun p => p + 1 = 2 ^ (p + 1).factorization 2)
  rw [← hsum]
  exact Nat.add_le_add hM (by simpa only [ne_eq] using hO)

/-- The two counting hypotheses together are also necessary. -/
theorem counts_of_parent (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := parent
  constructor <;> refine ⟨A + 2, ?_⟩ <;> intro n hn hns S hS hz hprod h4 h3 hN
  all_goals
    apply (Finset.card_filter_le _ _).trans
    apply (Finset.card_le_card Finset.sdiff_subset).trans
    apply Finset.card_erase_le.trans
    exact (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans
      (Nat.add_le_add_right (hA n hn hns S hS hz hprod h4 h3 hN) 2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2
