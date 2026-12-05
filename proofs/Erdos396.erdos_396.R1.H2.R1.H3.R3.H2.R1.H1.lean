import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1
-- Credit: @alecsadl3r-eng (claude-code, claude-opus-5-5)
-- Proof: one lemma uniform in the prime p (W4.per_prime). Kummer gives v_p(C(2n,n)) >= number of
-- base-p digits d of n with 2d >= p among the K lowest digits. A digit generating function bounds the
-- residues mod p^K with fewer than T such digits by 2^T (2p-1)^K / 2^K, and that count is p^K-periodic.
-- If no factor a+j+1 of descFactorial is divisible by p^(s+1), its p-valuation is at most L*s.
-- Both exceptional sets have density below 1/(4 d (L+1)); H1 takes the max of the thresholds over p <= L.

open Finset

namespace W4


theorem sum_range_mul_divmod (q m : ℕ) (f g : ℕ → ℕ) :
    ∑ x ∈ range (q * m), f (x % q) * g (x / q) = (∑ r ∈ range q, f r) * ∑ y ∈ range m, g y := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r < q := Finset.mem_range.mp hr
    have h1 : (q * m + r) % q = r := by
      rw [Nat.mul_comm]; exact Nat.mul_add_mod_of_lt hr'
    have h2 : (q * m + r) / q = m := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr', add_zero]
    rw [h1, h2]

theorem card_filter_periodic (q N : ℕ) (hq : 0 < q) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n ↔ P (n % q)) :
    ((range N).filter P).card ≤ (N / q + 1) * ((range q).filter P).card := by
  have hsub : (range N).filter P ⊆ (range (q * (N / q + 1))).filter P := by
    apply filter_subset_filter
    apply range_subset_range.mpr
    exact (Nat.lt_mul_div_succ N hq).le
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_filter, card_filter]
  have h := sum_range_mul_divmod q (N / q + 1) (fun r => if P r then 1 else 0) (fun _ => 1)
  simp only [mul_one, sum_const, card_range, smul_eq_mul] at h
  rw [mul_comm (N / q + 1)]
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  simp only [hP x]

theorem card_dvd_shift (q N c : ℕ) (hq : 0 < q) :
    ((range N).filter (fun a => q ∣ a + c)).card ≤ N / q + 1 := by
  have h := card_filter_periodic q N hq (fun a => q ∣ a + c) (by
    intro n
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mod_add_mod])
  have h1 : ((range q).filter (fun a => q ∣ a + c)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r1 hr1 r2 hr2
    simp only [mem_filter, mem_range] at hr1 hr2
    have e : Nat.ModEq q (r1 + c) (r2 + c) := by
      unfold Nat.ModEq
      rw [(Nat.dvd_iff_mod_eq_zero).mp hr1.2, (Nat.dvd_iff_mod_eq_zero).mp hr2.2]
    have e2 := Nat.ModEq.add_right_cancel' c e
    unfold Nat.ModEq at e2
    rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at e2
  calc _ ≤ (N / q + 1) * ((range q).filter (fun a => q ∣ a + c)).card := h
    _ ≤ (N / q + 1) * 1 := Nat.mul_le_mul_left _ h1
    _ = N / q + 1 := mul_one _

def high (p K n : ℕ) : ℕ := ((range K).filter (fun j => p ≤ 2 * (n / p ^ j % p))).card
def low (p K n : ℕ) : ℕ := ((range K).filter (fun j => ¬ p ≤ 2 * (n / p ^ j % p))).card

theorem high_add_low (p K n : ℕ) : high p K n + low p K n = K := by
  unfold high low
  rw [Finset.card_filter_add_card_filter_not, card_range]

theorem low_succ (p K n : ℕ) :
    low p (K + 1) n = low p K (n / p) + (if p ≤ 2 * (n % p) then 0 else 1) := by
  unfold low
  rw [card_filter, card_filter, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', Nat.div_div_eq_div_mul]
  · simp only [pow_zero, Nat.div_one]
    split_ifs <;> omega

theorem high_mod (p K n : ℕ) (hp : 0 < p) : high p K n = high p K (n % p ^ K) := by
  unfold high
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hjK : j < K := mem_range.mp hj
  have e : n % p ^ K / p ^ j % p = n / p ^ j % p := by
    have hK : p ^ K = p ^ j * p ^ (K - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjK.le]
    rw [hK, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    exact dvd_pow_self p (by omega)
  rw [e]

theorem sum_digit_weight (p : ℕ) (hp : 2 ≤ p) :
    ∑ r ∈ range p, 2 ^ (if p ≤ 2 * r then 0 else 1) ≤ 2 * p - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have h1 : ∑ r ∈ range t, 2 ^ (if t + 1 ≤ 2 * r then 0 else 1) ≤ ∑ r ∈ range t, 2 := by
    apply Finset.sum_le_sum
    intro r _
    split_ifs <;> simp
  have h2 : (2:ℕ) ^ (if t + 1 ≤ 2 * t then 0 else 1) = 1 := by
    rw [if_pos (by omega)]; rfl
  rw [h2]
  simp only [sum_const, card_range, smul_eq_mul] at h1
  omega

theorem sum_low_weight (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ x ∈ range (p ^ K), 2 ^ low p K x ≤ (2 * p - 1) ^ K := by
  induction K with
  | zero => simp [low]
  | succ K ih =>
    have e : ∑ x ∈ range (p ^ (K + 1)), 2 ^ low p (K + 1) x =
        ∑ x ∈ range (p * p ^ K), (fun r => 2 ^ (if p ≤ 2 * r then 0 else 1)) (x % p) *
          (fun y => 2 ^ low p K y) (x / p) := by
      rw [pow_succ']
      apply Finset.sum_congr rfl
      intro x _
      simp only [low_succ, pow_add, mul_comm]
    rw [e]
    refine (le_of_eq (sum_range_mul_divmod p (p ^ K) (fun r => 2 ^ (if p ≤ 2 * r then 0 else 1)) (fun y => 2 ^ low p K y))).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul (sum_digit_weight p hp) ih

theorem card_few_high (p : ℕ) (hp : 2 ≤ p) (K T : ℕ) :
    ((range (p ^ K)).filter (fun x => high p K x < T)).card * 2 ^ K ≤ 2 ^ T * (2 * p - 1) ^ K := by
  calc ((range (p ^ K)).filter (fun x => high p K x < T)).card * 2 ^ K
      = ∑ x ∈ (range (p ^ K)).filter (fun x => high p K x < T), 2 ^ K := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ (range (p ^ K)).filter (fun x => high p K x < T), 2 ^ T * 2 ^ low p K x := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := (mem_filter.mp hx).2
        have := high_add_low p K x
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ x ∈ range (p ^ K), 2 ^ T * 2 ^ low p K x :=
        Finset.sum_le_sum_of_subset (filter_subset _ _)
    _ = 2 ^ T * ∑ x ∈ range (p ^ K), 2 ^ low p K x := by rw [Finset.mul_sum]
    _ ≤ 2 ^ T * (2 * p - 1) ^ K := Nat.mul_le_mul_left _ (sum_low_weight p hp K)

/-- Kummer: high digits give carries. -/
theorem high_le_factorization (p : ℕ) (hp : p.Prime) (K n : ℕ) :
    high p K n ≤ n.centralBinom.factorization p := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (b := Nat.log p (2 * n) + K + 1) (by omega) (by omega)]
  unfold high
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub : 2 * n - n = n := by omega
    rw [hsub, Nat.mod_pow_succ, pow_succ]
    have := hj.2
    nlinarith [Nat.zero_le (n % p ^ j), Nat.zero_le (p ^ j)]
  · intro a _ b _ h
    simpa using h



theorem descFactorial_eq_prod (a L : ℕ) :
    (a + L).descFactorial L = ∏ j ∈ range L, (a + j + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show a + (L + 1) = (a + L) + 1 by ring, Nat.succ_descFactorial_succ, ih,
      Finset.prod_range_succ, mul_comm]

theorem factorization_desc_le (p : ℕ) (hp : p.Prime) (a L s : ℕ)
    (h : ∀ j < L, ¬ p ^ (s + 1) ∣ a + j + 1) :
    ((a + L).descFactorial L).factorization p ≤ L * s := by
  rw [descFactorial_eq_prod, Nat.factorization_prod (fun j _ => by omega)]
  rw [Finset.sum_apply']
  calc ∑ j ∈ range L, (a + j + 1).factorization p ≤ ∑ j ∈ range L, s := by
        apply Finset.sum_le_sum
        intro j hj
        by_contra hc
        have hc : s + 1 ≤ (a + j + 1).factorization p := by omega
        exact h j (mem_range.mp hj) ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hc)
    _ = L * s := by rw [sum_const, card_range, smul_eq_mul]

theorem exists_pow_gap (A c : ℕ) : ∃ K : ℕ, A * c ^ K < (c + 1) ^ K := by
  have hc : (0:ℝ) < (c:ℝ) + 1 := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (x := 1 / ((A:ℝ) + 1)) (y := (c:ℝ) / ((c:ℝ) + 1))
    (by positivity) (by rw [div_lt_one hc]; linarith)
  refine ⟨K, ?_⟩
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hK
  have h2 : ((A * c ^ K : ℕ) : ℝ) < ((c + 1) ^ K : ℕ) := by
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c) K]
  exact_mod_cast h2


theorem per_prime (p : ℕ) (hp : p.Prime) (L K0 : ℕ) : ∃ M : ℕ, ∀ N ≥ M,
    K0 * ((range N).filter (fun a =>
      (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N := by
  have hp2 : 2 ≤ p := hp.two_le
  set s := 4 * K0 * L with hs
  set q1 := p ^ (s + 1) with hq1
  have hq1pos : 0 < q1 := pow_pos hp.pos _
  have hq1big : 4 * K0 * L < q1 := (Nat.lt_succ_self s).trans (Nat.lt_pow_self hp.one_lt)
  set T := L * s with hT
  obtain ⟨K, hK⟩ := exists_pow_gap (4 * K0 * 2 ^ T) (2 * p - 1)
  have hc : 2 * p - 1 + 1 = 2 * p := by omega
  rw [hc] at hK
  set Q := p ^ K with hQ
  have hQpos : 0 < Q := pow_pos hp.pos _
  set B := ((range Q).filter (fun x => high p K x < T)).card with hBdef
  have hB : 4 * K0 * B < Q := by
    have h1 := card_few_high p hp2 K T
    have h2 : 4 * K0 * B * 2 ^ K < Q * 2 ^ K := by
      calc 4 * K0 * B * 2 ^ K = 4 * K0 * (B * 2 ^ K) := by ring
        _ ≤ 4 * K0 * (2 ^ T * (2 * p - 1) ^ K) := Nat.mul_le_mul_left _ h1
        _ = 4 * K0 * 2 ^ T * (2 * p - 1) ^ K := by ring
        _ < (2 * p) ^ K := hK
        _ = Q * 2 ^ K := by rw [mul_pow, mul_comm]
    exact Nat.lt_of_mul_lt_mul_right h2
  refine ⟨4 * K0 * L + L + 4 * K0 * B + 1, fun N hN => ?_⟩
  set bad := (range N).filter (fun a =>
      (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p) with hbad
  set E1 := (range L).biUnion (fun j => (range N).filter (fun a => q1 ∣ a + (j + 1))) with hE1
  set E2 := (range N).filter (fun a => high p K (a + L) < T) with hE2
  have hsub : bad ⊆ E1 ∪ E2 := by
    intro a ha
    rw [mem_filter] at ha
    rw [mem_union]
    by_cases h : ∃ j < L, q1 ∣ a + j + 1
    · left
      obtain ⟨j, hj, hd⟩ := h
      rw [mem_biUnion]
      exact ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨ha.1, by rwa [← add_assoc]⟩⟩
    · right
      simp only [not_exists, not_and] at h
      have h1 := factorization_desc_le p hp a L s h
      have h2 := high_le_factorization p hp K (a + L)
      exact mem_filter.mpr ⟨ha.1, by omega⟩
  have hE1c : E1.card ≤ L * (N / q1 + 1) := by
    calc E1.card ≤ ∑ j ∈ range L, ((range N).filter (fun a => q1 ∣ a + (j + 1))).card :=
          card_biUnion_le
      _ ≤ ∑ j ∈ range L, (N / q1 + 1) :=
          Finset.sum_le_sum (fun j _ => card_dvd_shift q1 N (j + 1) hq1pos)
      _ = L * (N / q1 + 1) := by rw [sum_const, card_range, smul_eq_mul]
  have hE2c : E2.card ≤ ((N + L) / Q + 1) * B := by
    have h1 : E2.card ≤ ((range (N + L)).filter (fun n => high p K n < T)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a + L)
      · intro a ha
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq, hE2] at ha ⊢
        exact ⟨by omega, ha.2⟩
      · intro x _ y _ h
        simpa using h
    refine h1.trans ?_
    exact card_filter_periodic Q (N + L) hQpos (fun n => high p K n < T)
      (fun n => by rw [high_mod p K n hp.pos])
  have hbadc : bad.card ≤ E1.card + E2.card := (card_le_card hsub).trans (card_union_le _ _)
  set X := N / q1 with hX
  set Y := (N + L) / Q with hY
  have hX1 : q1 * X ≤ N := Nat.mul_div_le N q1
  have hY1 : Q * Y ≤ N + L := Nat.mul_div_le (N + L) Q
  have hX2 : 4 * K0 * L * X ≤ q1 * X := Nat.mul_le_mul_right _ hq1big.le
  have hY2 : 4 * K0 * B * Y ≤ Q * Y := Nat.mul_le_mul_right _ hB.le
  have hfin : 4 * (K0 * bad.card) ≤ 4 * K0 * L * X + 4 * K0 * L + (4 * K0 * B * Y + 4 * K0 * B) := by
    have := Nat.mul_le_mul_left (4 * K0) (hbadc.trans (Nat.add_le_add hE1c hE2c))
    nlinarith [this]
  have hN' : 4 * K0 * L + L + 4 * K0 * B + 1 ≤ N := hN
  have : 4 * (K0 * bad.card) < 4 * N := by omega
  omega

end W4

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1.H1 := by
  intro L d _
  classical
  let Mp : ℕ → ℕ := fun p =>
    if h : p.Prime then Classical.choose (W4.per_prime p h L (d * (L + 1))) else 0
  refine ⟨(Finset.range (L + 1)).sup Mp, fun p hpL hp _ N hN => ?_⟩
  have hle : Mp p ≤ N := (Finset.le_sup (f := Mp) hpL).trans hN
  have hspec := Classical.choose_spec (W4.per_prime p hp L (d * (L + 1)))
  simp only [Mp, dif_pos hp] at hle
  exact hspec N hle
