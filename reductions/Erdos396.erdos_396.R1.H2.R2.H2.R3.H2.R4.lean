import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3

/-!
# Downward windows and prime divisors of the central binomial coefficient

For a fixed window length, consider endpoints at which each integer in the window
has all its prime divisors in its own central binomial coefficient. A positive
upper density of these endpoints suffices, given the fixed-prime carry estimate
below. The large-prime argument only needs one carry per prime. The loss from
prime squares above a cutoff is bounded by an explicit telescoping sum.
-/

-- Credit: @yuka30240
-- Desk note #239039 suggested using density to separate the finitely many small primes.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4

open Finset

/-- For a fixed prime, endpoints with fewer than any fixed number of carries
have natural density zero. The integer parameter specifies a reciprocal error bound. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ L A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
    A * ((range X).filter (fun n => (Nat.centralBinom n).factorization p < L)).card ≤ X

/-- Positive upper density of windows where each term's prime divisors
also divide the central binomial coefficient of that term. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

lemma carry_sum (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have intervals : Ico 1 (Nat.log p (n + n)).succ = Icc 1 (Nat.log p (n + n)) := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _), intervals]
  symm
  calc
    _ = ∑ j ∈ Icc 1 (Nat.log p (n + n)),
        (if p ^ j ≤ n % p ^ j + n % p ^ j then 1 else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.add_div (pow_pos hp.pos _), two_mul]
      omega
    _ = _ := by rw [sum_boole, Nat.cast_id]

/-- A prime divisor of both a term and its central binomial coefficient continues
to divide the central binomial coefficients at the next fewer than p positions. -/
lemma prime_dvd_central_shift {p m : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (hc : p ∣ Nat.centralBinom m) {i : ℕ} (hi : i < p) :
    p ∣ Nat.centralBinom (m + i) := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    have hprod : p ∣ (m + i + 1) * Nat.centralBinom (m + i + 1) := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_of_dvd_right (ih (by omega)) _
    apply (hp.dvd_mul.mp hprod).resolve_left
    intro h
    have hd : p ∣ i + 1 := (Nat.dvd_add_right hm).mp (by simpa [Nat.add_assoc] using h)
    have := Nat.le_of_dvd (by omega : 0 < i + 1) hd
    omega

/-- One term of the square-divisor bound, with the floors kept throughout. -/
lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]

lemma window_valuation_bound {k n p T : ℕ} (hkn : k < n)
    (hsmall : ∀ i ∈ range (k + 1), (n - i).factorization p ≤ T) :
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
      (k + 1) * T := by
  have hsum := OMA.R_Erdos396_erdos_396_R1_H2_R2.factorization_descFactorial_eq_sum
    (n := n) (m := k + 1) (by omega) p
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.coe_add, Pi.add_apply] at hsum
  rw [hsum]
  simpa using (sum_le_card_nsmul (range (k + 1)) (fun i => (n - i).factorization p) T hsmall)

/-- The union bound over all shifts and all possible square divisors above B. -/
lemma square_window_count {X : ℕ} (F : ℕ → ℕ → Finset ℕ)
    (hF : ∀ i q, (F i q).card ≤ X / q) (w B : ℕ) (hB : 0 < B) :
    ((range w).biUnion (fun i =>
      (range X).biUnion (fun j => F i ((B + j + 1) ^ 2)))).card ≤ w * (X / B) := by
  apply (card_biUnion_le_card_mul _ _ (X / B) ?_).trans_eq (by rw [card_range])
  intro i hi
  calc
    _ ≤ ∑ j ∈ range X, (F i ((B + j + 1) ^ 2)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range X, X / (B + j + 1) ^ 2 := sum_le_sum (fun j _ => hF _ _)
    _ ≤ X / B := (Nat.le_add_right _ _).trans (square_quotient_tail X B X hB)

lemma high_power_window_count {X : ℕ} (F : ℕ → ℕ → Finset ℕ)
    (hF : ∀ i q, (F i q).card ≤ X / q) (w T : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (s.biUnion (fun p => (range w).biUnion (fun i => F i (p ^ T)))).card ≤
      s.card * (w * (X / 2 ^ T)) := by
  apply card_biUnion_le_card_mul
  intro p hp
  apply (card_biUnion_le_card_mul _ _ (X / 2 ^ T) ?_).trans_eq (by rw [card_range])
  intro i hi
  exact (hF _ _).trans (Nat.div_le_div_left (Nat.pow_le_pow_left (hs p hp) _) (by positivity))

lemma common_threshold (h : H1) (L A : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ p ∈ s,
      A * ((range X).filter (fun n => (Nat.centralBinom n).factorization p < L)).card ≤ X := by
  classical
  let threshold (p : ℕ) := if hp : p.Prime then (h p hp L A).choose else 0
  refine ⟨s.sup threshold, ?_⟩
  intro X hX p hps
  have hp := hs p hps
  have hN : threshold p ≤ X := (le_sup (f := threshold) hps).trans hX
  exact (h p hp L A).choose_spec X (by simpa [threshold, hp] using hN)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3.H2 := by
  classical
  intro hcarry hruns k hk
  obtain ⟨D, hD, hdense⟩ := hruns k hk
  let w := k + 1
  let B := 4 * D * w + w
  let A := 4 * D * (B + 1)
  let T := A * w
  let L := w * T
  let primes := (range (B + 1)).filter Nat.Prime
  have hw : 0 < w := Nat.succ_pos k
  have hB : 0 < B := by dsimp [B]; omega
  have hwB : w ≤ B := Nat.le_add_left _ _
  have hDw : 4 * D * w ≤ B := Nat.le_add_right _ _
  have hA : 0 < A := by dsimp [A]; positivity
  have hpCard : primes.card ≤ B + 1 := (card_filter_le _ _).trans_eq (card_range _)
  have hprimes (p) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2
  have inPrimes {p : ℕ} (hp : p.Prime) (hpB : p ≤ B) : p ∈ primes :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  obtain ⟨N, hthreshold⟩ := common_threshold hcarry L A primes hprimes
  obtain ⟨X, hX, hden⟩ := hdense (max N 1)
  have hXpos : 0 < X := by omega
  let candidates := (range X).filter (fun n => k < n ∧ ∀ i ∈ range w,
    (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)
  change X ≤ D * candidates.card at hden
  let multiples (i q : ℕ) := (range X).filter (fun n => i < n ∧ q ∣ n - i)
  let low := primes.biUnion (fun p =>
    (range X).filter (fun n => (Nat.centralBinom n).factorization p < L))
  let powers := primes.biUnion (fun p => (range w).biUnion (fun i => multiples i (p ^ T)))
  let squares := (range w).biUnion (fun i =>
    (range X).biUnion (fun j => multiples i ((B + j + 1) ^ 2)))
  have hlow : low.card ≤ (B + 1) * (X / A) := by
    apply (card_biUnion_le_card_mul _ _ (X / A) ?_).trans (Nat.mul_le_mul_right _ hpCard)
    intro p hp
    apply (Nat.le_div_iff_mul_le hA).mpr
    simpa [Nat.mul_comm] using hthreshold X (by omega) p hp
  have hpowers : powers.card ≤ (B + 1) * (w * (X / 2 ^ T)) :=
    (high_power_window_count multiples (shifted_multiples_bound X) w T primes
      (fun p hp => (hprimes p hp).two_le)).trans (Nat.mul_le_mul_right _ hpCard)
  have hsquares : squares.card ≤ w * (X / B) :=
    square_window_count multiples (shifted_multiples_bound X) w B hB
  have errorLow : (4 * D) * low.card ≤ X := calc
    _ ≤ (4 * D) * ((B + 1) * (X / A)) := Nat.mul_le_mul_left _ hlow
    _ = A * (X / A) := (Nat.mul_assoc _ _ _).symm
    _ ≤ X := Nat.mul_div_le _ _
  have errorPowers : (4 * D) * powers.card ≤ X := calc
    _ ≤ (4 * D) * ((B + 1) * (w * (X / 2 ^ T))) := Nat.mul_le_mul_left _ hpowers
    _ = T * (X / 2 ^ T) := by dsimp [T, A]; ac_rfl
    _ ≤ 2 ^ T * (X / 2 ^ T) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ ≤ X := Nat.mul_div_le _ _
  have errorSquares : (4 * D) * squares.card ≤ X := calc
    _ ≤ (4 * D) * (w * (X / B)) := Nat.mul_le_mul_left _ hsquares
    _ = (4 * D * w) * (X / B) := (Nat.mul_assoc _ _ _).symm
    _ ≤ B * (X / B) := Nat.mul_le_mul_right _ hDw
    _ ≤ X := Nat.mul_div_le _ _
  have smallUnion : (4 * D) * ((low ∪ powers) ∪ squares).card ≤ 3 * X := calc
    _ ≤ (4 * D) * ((low.card + powers.card) + squares.card) := by
      apply Nat.mul_le_mul_left
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 3 * X := by rw [Nat.mul_add, Nat.mul_add]; omega
  have more : ((low ∪ powers) ∪ squares).card < candidates.card := by
    by_contra! h
    have bound := (Nat.mul_le_mul_left _ h).trans smallUnion
    rw [Nat.mul_assoc] at bound
    omega
  obtain ⟨n, hn, hclean⟩ := exists_mem_notMem_of_card_lt_card more
  obtain ⟨hnX, hkn, hsupport⟩ := mem_filter.mp hn
  have hnlt : n < X := mem_range.mp hnX
  simp only [mem_union, not_or] at hclean
  obtain ⟨⟨noLow, noPower⟩, noSquare⟩ := hclean
  have enough (p) (hp : p ∈ primes) : L ≤ (Nat.centralBinom n).factorization p := by
    by_contra! h
    exact noLow (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnX, h⟩⟩)
  have bounded (p) (hp : p ∈ primes) (i) (hi : i ∈ range w) :
      (n - i).factorization p ≤ T := by
    have ilt : i < k + 1 := mem_range.mp hi
    by_contra! h
    have hd := ((hprimes p hp).pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).mpr h.le
    exact noPower (mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr
      ⟨i, hi, mem_filter.mpr ⟨hnX, by omega, hd⟩⟩⟩)
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hmem := inPrimes hp (hpk.trans hwB)
    rw [← carry_sum p n hp]
    exact (window_valuation_bound hkn (bounded p hmem)).trans (enough p hmem)
  · intro p hp hpk i hik
    have hi : i ∈ range w := mem_range.mpr (show i < k + 1 by omega)
    rw [← carry_sum p n hp]
    by_cases hpB : p ≤ B
    · have hmem := inPrimes hp hpB
      have hTL : T ≤ L := by
        calc T = 1 * T := (Nat.one_mul _).symm
             _ ≤ w * T := Nat.mul_le_mul_right _ hw
      exact ((bounded p hmem i hi).trans hTL).trans (enough p hmem)
    by_cases hd : p ∣ n - i
    · have hni : 0 < n - i := by omega
      have hpn := Nat.le_of_dvd hni hd
      have hstep : B + (p - (B + 1)) + 1 = p := by omega
      have hv : (n - i).factorization p ≤ 1 := by
        by_contra! h
        have hs := (hp.pow_dvd_iff_le_factorization hni.ne').mpr (show 2 ≤ _ by omega)
        apply noSquare (mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr
          ⟨p - (B + 1), mem_range.mpr (by omega), ?_⟩⟩)
        rw [hstep]
        exact mem_filter.mpr ⟨hnX, by omega, hs⟩
      have hrad := hsupport i hi (Nat.mem_primeFactors.mpr ⟨hp, hd, hni.ne'⟩)
      have hdiv := prime_dvd_central_shift hp hd (Nat.mem_primeFactors.mp hrad).2.1
        (i := i) (by omega)
      rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hdiv
      exact hv.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hdiv)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4
