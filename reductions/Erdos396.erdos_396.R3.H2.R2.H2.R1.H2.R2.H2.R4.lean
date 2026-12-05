import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2

/-!
# Smooth windows and a digit test for their simple prime divisors

Write m for a term of the window. The first counting question asks how often
all these terms have prime factors at most √(2m). The second asks what
fraction of those windows have a carry when m/p is doubled in base p, for
each sufficiently large prime p dividing m exactly once.

For a fixed prime, the endpoints supplying too few carries have density
zero. In base p^(L+1) the digit p^(L+1) − 1 supplies at least L carries
wherever it occurs. For the primes above a cutoff B, the windows containing
a multiple of a prime square occupy at most (k+1)X/B of the first X endpoints.
The square-divisor count follows the earlier downward-window reduction, which
credits desk note #239039 for the finite-prime density approach.
[PR #51767](https://github.com/lefttosolve2/open-math-agents/pull/51767)
-/

-- Credit: @yuka30240

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4

open Finset

/-- Positive upper density of windows in which every term m has all its
prime factors at most √(2m). -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ X ≥ N,
    let smooth := (range X).filter fun n => k < n ∧ ∀ i ≤ k,
      ∀ p ∈ (n - i).primeFactors, p ^ 2 ≤ 2 * (n - i)
    X ≤ C * smooth.card

/-- Among the smooth windows, a positive relative proportion eventually
has a carry in every cofactor m/p with p above a fixed cutoff and p² ∤ m. -/
def H2 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ P₀ D N : ℕ, 0 < D ∧ ∀ X ≥ N,
    let smooth := (range X).filter fun n => k < n ∧ ∀ i ≤ k,
      ∀ p ∈ (n - i).primeFactors, p ^ 2 ≤ 2 * (n - i)
    smooth.card ≤ D * (smooth.filter fun n => ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors,
      P₀ < p → ¬ p ^ 2 ∣ n - i →
        ∃ j : ℕ, p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card

lemma carry_count (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (n + n) < b) :
    n.centralBinom.factorization p =
      ((Ico 1 b).filter fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
  simpa [Nat.centralBinom, two_mul] using Nat.factorization_choose' (n := n) (k := n) hp hb

/-- Dropping any number of low digits preserves all carries made by the quotient. -/
lemma quotient_carries_le (n p a : ℕ) (hp : p.Prime) :
    (n / p ^ a).centralBinom.factorization p ≤ n.centralBinom.factorization p := by
  let q := n / p ^ a
  let b := Nat.log p (n + n) + 1
  have hq : q ≤ n := Nat.div_le_self _ _
  have hb : Nat.log p (q + q) < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.add_le_add hq hq))
  change q.centralBinom.factorization p ≤ _
  rw [carry_count q p b hp hb, carry_count n p (a + b) hp (by dsimp [b]; omega)]
  apply card_le_card_of_injOn (fun j => a + j)
  · intro j hj
    obtain ⟨hj, hc⟩ := mem_filter.mp hj
    change a + j ∈ (Ico 1 (a + b)).filter _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega,
      by have := (mem_Ico.mp hj).2; omega⟩, ?_⟩
    rw [pow_add, Nat.mod_mul]
    have hmul := Nat.mul_le_mul_left (p ^ a) hc
    rw [Nat.mul_add] at hmul
    exact hmul.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro j _ l _ h
    exact Nat.add_left_cancel h

private lemma carry_of_residue {m p j : ℕ} (hp : p.Prime)
    (hc : p ^ j ≤ 2 * (m % p ^ j)) : 1 ≤ m.centralBinom.factorization p := by
  have hj : 0 < j := by
    by_contra! h
    obtain rfl : j = 0 := by omega
    norm_num [Nat.mod_one] at hc
  have hpow := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
  have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
  rw [carry_count m p (Nat.log p (m + m) + 1) hp (by omega)]
  apply card_pos.mpr
  exact ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by simpa [two_mul] using Nat.lt_succ_of_le hlog⟩,
    by simpa [two_mul] using hc⟩⟩

private lemma sparse_blocks (p L : ℕ) (hp : p.Prime) (t M : ℕ) :
    let b := p ^ (L + 1)
    ((range (b ^ t * M)).filter (fun n => n.centralBinom.factorization p < L)).card ≤
      (b - 1) ^ t * M := by
  let b := p ^ (L + 1)
  change ((range (b ^ t * M)).filter _).card ≤ (b - 1) ^ t * M
  have hbpos : 0 < b := pow_pos hp.pos _
  induction t with
  | zero => simpa using (card_filter_le (range M) (fun n => n.centralBinom.factorization p < L))
  | succ t ih =>
    let prev := (range (b ^ t * M)).filter (fun n => n.centralBinom.factorization p < L)
    have bound : ((range (b ^ (t + 1) * M)).filter
        (fun n => n.centralBinom.factorization p < L)).card ≤ (prev ×ˢ range (b - 1)).card := by
      apply card_le_card_of_injOn (fun n => (n / b, n % b))
      · intro n hn
        obtain ⟨hnr, hnlow⟩ := mem_filter.mp hn
        have hlt := mem_range.mp hnr
        apply mem_product.mpr
        constructor
        · apply mem_filter.mpr
          refine ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa [pow_succ', Nat.mul_assoc] using hlt
          · exact (quotient_carries_le n p (L + 1) hp).trans_lt hnlow
        · apply mem_range.mpr
          have hr := Nat.mod_lt n hbpos
          by_contra! h
          have hlast : n % b + 1 = b := by omega
          have hd : b ∣ n + 1 := by
            refine ⟨n / b + 1, ?_⟩
            have hdiv := Nat.div_add_mod n b
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have he := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
            (hd.trans (Nat.succ_dvd_centralBinom n))
          change L + 1 ≤ _ at he
          omega
      · intro n _ m _ h
        have hq := congrArg Prod.fst h
        have hr := congrArg Prod.snd h
        change n / b = m / b at hq
        change n % b = m % b at hr
        rw [← Nat.div_add_mod n b, hq, hr, Nat.div_add_mod]
    rw [card_product, card_range] at bound
    calc
      _ ≤ prev.card * (b - 1) := bound
      _ ≤ ((b - 1) ^ t * M) * (b - 1) := Nat.mul_le_mul_right _ ih
      _ = (b - 1) ^ (t + 1) * M := by rw [pow_succ]; ac_rfl

private lemma block_ratio (c t : ℕ) : (c + t) * c ^ t ≤ c * (c + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((c + t + 1) * c) * c ^ t := by rw [pow_succ]; ring
      _ ≤ ((c + t) * (c + 1)) * c ^ t := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((c + t) * c ^ t) * (c + 1) := by ring
      _ ≤ (c * (c + 1) ^ t) * (c + 1) := Nat.mul_le_mul_right _ ih
      _ = c * (c + 1) ^ (t + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- Low carry counts at a fixed prime have natural density zero. In base
`p^(L+1)` each digit of an endpoint with fewer than L carries omits the top value. -/
lemma few_carries (p : ℕ) (hp : p.Prime) (L A : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N,
      A * ((range X).filter (fun n => n.centralBinom.factorization p < L)).card ≤ X := by
  let b := p ^ (L + 1)
  let c := b - 1
  let t := 2 * A * c
  have hbp : 1 < b := hp.one_lt.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ L + 1 by omega))
  have hc : 0 < c := by dsimp [c]; omega
  have hbc : c + 1 = b := by dsimp [c]; omega
  have ratio : (2 * A) * c ^ t ≤ b ^ t := by
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    calc
      c * ((2 * A) * c ^ t) = t * c ^ t := by dsimp [t]; ac_rfl
      _ ≤ (c + t) * c ^ t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ c * (c + 1) ^ t := block_ratio c t
      _ = c * b ^ t := by rw [hbc]
  let P := b ^ t
  have hP : 0 < P := pow_pos (by omega) _
  refine ⟨P, fun X hX => ?_⟩
  let M := X / P + 1
  have hupper : X < P * M := Nat.lt_mul_div_succ X hP
  have hsize : P * M ≤ 2 * X := by
    have hd := Nat.mul_div_le X P
    dsimp [M]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let bad (Y : ℕ) := (range Y).filter (fun n => n.centralBinom.factorization p < L)
  have hbad : (bad X).card ≤ c ^ t * M :=
    (card_le_card (filter_subset_filter _ (range_mono hupper.le))).trans (sparse_blocks p L hp t M)
  change A * (bad X).card ≤ X
  have htwice : 2 * (A * (bad X).card) ≤ 2 * X := calc
    _ ≤ 2 * (A * (c ^ t * M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad)
    _ = ((2 * A) * c ^ t) * M := by ac_rfl
    _ ≤ P * M := Nat.mul_le_mul_right _ ratio
    _ ≤ 2 * X := hsize
  omega

open scoped Classical in
private lemma cofactor_candidates (hsmooth : H1) (hdigits : H2) (k : ℕ) :
    ∃ P₀ D : ℕ, 0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
      X ≤ D * ((range X).filter fun n => k < n ∧ ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors,
        P₀ < p → ¬ p ^ 2 ∣ n - i →
          ∃ j : ℕ, p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card := by
  classical
  obtain ⟨C, hC, hcount⟩ := hsmooth k
  obtain ⟨P₀, E, N₀, hE, hrelative⟩ := hdigits k
  refine ⟨P₀, C * E, Nat.mul_pos hC hE, fun N => ?_⟩
  obtain ⟨X, hX, hm⟩ := hcount (max N N₀)
  have hr := hrelative X ((le_max_right ..).trans hX)
  refine ⟨X, (le_max_left ..).trans hX, hm.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine hr.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro n hn
  obtain ⟨hs, hd⟩ := mem_filter.mp hn
  obtain ⟨hnX, hkn, _⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hnX, hkn, hd⟩

private lemma one_carry_at_endpoint {n i p : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hip : i < p) (hd : p ∣ n - i)
    (hc : ∃ j : ℕ, p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    1 ≤ n.centralBinom.factorization p := by
  obtain ⟨j, hj⟩ := hc
  have hq : n / p = (n - i) / p := by
    obtain ⟨u, hu⟩ := hd
    have hn : n = i + p * u := by omega
    calc
      n / p = (i + p * u) / p := by rw [hn]
      _ = u := by rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hip, Nat.zero_add]
      _ = (n - i) / p := by rw [hu, Nat.mul_div_cancel_left _ hp.pos]
  have transfer := quotient_carries_le n p 1 hp
  rw [pow_one, hq] at transfer
  exact (carry_of_residue hp hj).trans transfer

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


private lemma common_threshold (L A : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ p ∈ s,
      A * ((range X).filter (fun n => (Nat.centralBinom n).factorization p < L)).card ≤ X := by
  classical
  let threshold (p : ℕ) := if hp : p.Prime then (few_carries p hp L A).choose else 0
  refine ⟨s.sup threshold, ?_⟩
  intro X hX p hps
  have hp := hs p hps
  have hN : threshold p ≤ X := (le_sup (f := threshold) hps).trans hX
  exact (few_carries p hp L A).choose_spec X (by simpa [threshold, hp] using hN)


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro hsmooth hdigits k
  obtain ⟨P₀, D, hD, hdense⟩ := cofactor_candidates hsmooth hdigits k
  let w := k + 1
  let B := 4 * D * w + w + P₀
  let A := 4 * D * (B + 1)
  let T := A * w
  let L := w * T
  let primes := (range (B + 1)).filter Nat.Prime
  have hw : 0 < w := Nat.succ_pos k
  have hB : 0 < B := by dsimp [B]; omega
  have hwB : w ≤ B := by dsimp [B]; omega
  have hcut : P₀ ≤ B := Nat.le_add_left _ _
  have hDw : 4 * D * w ≤ B := by dsimp [B]; omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hpCard : primes.card ≤ B + 1 := (card_filter_le _ _).trans_eq (card_range _)
  have hprimes (p) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2
  have inPrimes {p : ℕ} (hp : p.Prime) (hpB : p ≤ B) : p ∈ primes :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  obtain ⟨N, hthreshold⟩ := common_threshold L A primes hprimes
  obtain ⟨X, hX, hden⟩ := hdense (max N 1)
  have hXpos : 0 < X := by omega
  let candidates := (range X).filter fun n => k < n ∧ ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors,
    P₀ < p → ¬ p ^ 2 ∣ n - i → ∃ j : ℕ, p ^ j ≤ 2 * (((n - i) / p) % p ^ j)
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
  refine ⟨k, le_rfl, n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hmem := inPrimes hp (hpk.trans hwB)
    apply le_trans _ (enough p hmem)
    change (∑ i ∈ range w, padicValNat p (n - i)) ≤ w * T
    have hv (i) (hi : i ∈ range w) : padicValNat p (n - i) ≤ T :=
      (Nat.factorization_def _ hp).symm.trans_le (bounded p hmem i hi)
    simpa using sum_le_card_nsmul (range w) (fun i => padicValNat p (n - i)) T hv
  · intro p hp hpk i hik
    have hi : i ∈ range w := mem_range.mpr (show i < k + 1 by omega)
    rw [← Nat.factorization_def _ hp]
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
      have hsq : ¬ p ^ 2 ∣ n - i := by
        intro hs
        apply noSquare (mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr
          ⟨p - (B + 1), mem_range.mpr (by omega), ?_⟩⟩)
        rw [hstep]
        exact mem_filter.mpr ⟨hnX, by omega, hs⟩
      have hv : (n - i).factorization p ≤ 1 := by
        by_contra! h
        exact hsq ((hp.pow_dvd_iff_le_factorization hni.ne').mpr (by omega))
      have hc := hsupport i hik p (Nat.mem_primeFactors.mpr ⟨hp, hd, hni.ne'⟩) (by omega) hsq
      exact hv.trans (one_carry_at_endpoint hp (by omega) (by omega) hd hc)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R4
