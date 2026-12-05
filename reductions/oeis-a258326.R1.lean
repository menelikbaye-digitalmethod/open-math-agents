import OMAStatements.S_oeis_a258326

/-!
# A258326 and the product of two consecutive prime gaps

Telescoping the defining recurrence reduces equality of the two sequences at an index
exactly to the product of its adjacent gaps being at most the middle prime. Bertrand’s
postulate handles a gap of two on the right. Any disagreement forces a perfect square
in one of the two gaps. H1 and H2 ask for a nearby prime on the other side of a gap
which crosses a square. The first forty indices are checked in the kernel.

The accompanying bound is unconditional. With middle prime at most X there are at most
2⌊√X⌋ disagreements. Each exception crosses an integer square, and a given square can
belong to a gap in at most two neighboring triples.

Source: https://oeis.org/A258326
Credit: @liquidk
-/

namespace OMA.R_oeis_a258326_R1

open OMA.S_oeis_a258326

/-- The expression whose first differences give the recurrence for A258326. -/
lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    a n = (pr n : ℤ) + pr (n + 2) - pr (n + 1) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  clear hn
  induction k with
  | zero => norm_num [a, pr, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k ih =>
    rw [a, ih]
    ring

lemma quotient_eq_iff_gap_product (p q r : ℤ) (hq : 0 < q) (hpq : p < q) (hqr : q < r) :
    p + r - q - 1 = p * r / q ↔ (q - p) * (r - q) ≤ q := by
  rw [eq_comm, Int.ediv_eq_iff_of_pos hq]
  have hpos := mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hqr)
  constructor
  · rintro ⟨hlo, _⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

lemma pr_lt_next (n : ℕ) (hn : 1 ≤ n) : pr n < pr (n + 1) := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

/-- Equality at every positive index is exactly the product bound for its two adjacent prime gaps. -/
lemma eq_iff_gap_product (n : ℕ) (hn : 1 ≤ n) :
    a n = (b n : ℤ) ↔ (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  have hpq := pr_lt_next n hn
  have hqr := pr_lt_next (n + 1) (by omega)
  have hq : 0 < pr (n + 1) := by omega
  rw [a_closed n hn, b, Int.natCast_ediv, Nat.cast_mul,
    quotient_eq_iff_gap_product _ _ _ (by exact_mod_cast hq) (by exact_mod_cast hpq)
      (by exact_mod_cast hqr)]
  rw [← Nat.cast_sub hpq.le, ← Nat.cast_sub hqr.le, ← Nat.cast_mul]
  norm_cast





/-- A block of two-step differences telescopes into the spans of two overlapping blocks. -/
lemma sum_two_step_spans (x : ℕ → ℕ) (hx : Monotone x) (m : ℕ) :
    ∑ k ∈ Finset.range m, (x (k + 2) - x k) = (x m - x 0) + (x (m + 1) - x 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 := hx (Nat.zero_le m)
    have h1 := hx (show 1 ≤ m + 1 by omega)
    have h2 := hx (show m ≤ m + 1 by omega)
    have h3 := hx (show m + 1 ≤ m + 2 by omega)
    rw [Finset.sum_range_succ, ih]
    change (x m - x 0 + (x (m + 1) - x 1)) + (x (m + 2) - x m) =
      (x (m + 1) - x 0) + (x (m + 2) - x 1)
    omega

/-- Every selected index consumes `cost` units of its two-neighbor span. -/
lemma block_packing (x : ℕ → ℕ) (hx : Monotone x) (bad : ℕ → Prop) [DecidablePred bad]
    (m cost : ℕ) (hcost : ∀ k < m, bad k → cost ≤ x (k + 2) - x k) :
    ((Finset.range m).filter bad).card * cost ≤ (x m - x 0) + (x (m + 1) - x 1) := by
  calc
    _ = ∑ k ∈ (Finset.range m).filter bad, cost := by simp
    _ ≤ ∑ k ∈ (Finset.range m).filter bad, (x (k + 2) - x k) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk, hb⟩ := Finset.mem_filter.mp hk
      exact hcost k (Finset.mem_range.mp hk) hb
    _ ≤ ∑ k ∈ Finset.range m, (x (k + 2) - x k) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_two_step_spans x hx m

/-- A product greater than `L²` forces the sum of both gaps to exceed `2L`. -/
lemma sum_large_of_product_large (u v L : ℕ) (h : L ^ 2 < u * v) : 2 * L + 1 ≤ u + v := by
  by_contra! hsmall
  have hs := Nat.pow_le_pow_left (show u + v ≤ 2 * L by omega) 2
  nlinarith only [hs, four_mul_le_sq_add u v, h]

/-- A violating pair of adjacent gaps forces a jump of the integer square root. -/
lemma sqrt_jump_of_gap_product (p q r : ℕ) (hpq : p ≤ q) (hqr : q < r)
    (hfail : q < (q - p) * (r - q)) : p.sqrt + 1 ≤ r.sqrt := by
  have hsub : r - q = (r - q - 1) + 1 := by omega
  have hprod : p < (q - p) * (r - q - 1) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hfail
    omega
  have hsum := sum_large_of_product_large _ _ p.sqrt ((Nat.sqrt_le' p).trans_lt hprod)
  have hspan : p + (q - p) + (r - q - 1) + 1 = r := by omega
  apply Nat.le_sqrt'.mpr
  nlinarith only [hsum, hspan, Nat.sqrt_le' p]

/-- Two-step spans in square-root coordinates bound the total number of disagreements. -/
lemma prime_sqrt_block_bound (s m : ℕ) (hs : 1 ≤ s) :
    ((Finset.range m).filter fun k => a (s + k) ≠ (b (s + k) : ℤ)).card ≤
      ((pr (s + m)).sqrt - (pr s).sqrt) + ((pr (s + m + 1)).sqrt - (pr (s + 1)).sqrt) := by
  have hpr : Monotone pr := fun i j hij =>
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hij 1)
  have hx : Monotone (fun k => (pr (s + k)).sqrt) := fun i j hij => Nat.sqrt_le_sqrt (hpr (by omega))
  have pack := block_packing (fun k => (pr (s + k)).sqrt) hx
    (fun k => a (s + k) ≠ (b (s + k) : ℤ)) m 1 (by
      intro k hk hb
      have hfail := lt_of_not_ge (mt (eq_iff_gap_product (s + k) (by omega)).mpr hb)
      have jump := sqrt_jump_of_gap_product (pr (s + k)) (pr (s + k + 1)) (pr (s + k + 2))
        (pr_lt_next (s + k) (by omega)).le (pr_lt_next (s + k + 1) (by omega)) hfail
      change 1 ≤ (pr (s + k + 2)).sqrt - (pr (s + k)).sqrt
      omega)
  simpa [Nat.add_assoc] using pack

/-- At most twice the integer square root of `X` disagreements occur in any block of
positive indices with final middle prime at most `X`. -/
lemma failures_up_to_middle_prime (s m X : ℕ) (hs : 1 ≤ s) (hX : pr (s + m) ≤ X) :
    ((Finset.range m).filter fun k => a (s + k) ≠ (b (s + k) : ℤ)).card ≤ 2 * X.sqrt := by
  cases m with
  | zero => simp
  | succ m =>
    let P (k : ℕ) := a (s + k) ≠ (b (s + k) : ℤ)
    have hlast : ((Finset.range (m + 1)).filter P).card ≤ ((Finset.range m).filter P).card + 1 := by
      classical
      by_cases hm : P m <;> simp [Finset.range_add_one, hm, Finset.filter_insert]
    have hpack := prime_sqrt_block_bound s m hs
    change ((Finset.range m).filter P).card ≤ _ at hpack
    have hend : (pr (s + m + 1)).sqrt ≤ X.sqrt := Nat.sqrt_le_sqrt hX
    have hend' := Nat.sqrt_le_sqrt (pr_lt_next (s + m) (by omega)).le
    have hpos : 1 ≤ (pr (s + 1)).sqrt := Nat.le_sqrt'.mpr (by
      simpa [pr] using Nat.succ_le_of_lt (Nat.prime_nth_prime ((s + 1) - 1)).pos)
    have hpr : Monotone pr := fun i j hij =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hij 1)
    have hlo := Nat.sqrt_le_sqrt (hpr (show s ≤ s + m by omega))
    have hhi := Nat.sqrt_le_sqrt (hpr (show s + 1 ≤ s + m + 1 by omega))
    change ((Finset.range (m + 1)).filter P).card ≤ _
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The gaps satisfy the product bound through index 40, outside the two exceptions. -/
lemma gap_product_le_forty (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 40) (h3 : n ≠ 3) (h8 : n ≠ 8) :
    (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  let table : List ℕ := [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
  let p (i : ℕ) := table.getD i 0
  -- Primality and the count certify each entry against the source definition.
  have certify : ∀ i : Fin 43, 1 ≤ i.val →
      (p i.val).Prime ∧ Nat.count Nat.Prime (p i.val) = i.val - 1 := by decide
  have entry (k : ℕ) (hk : 1 ≤ k) (hb : k < 43) : pr k = p k := by
    obtain ⟨hp, hc⟩ := certify ⟨k, hb⟩ hk
    change Nat.nth Nat.Prime (k - 1) = p k
    rw [← hc]
    exact Nat.nth_count hp
  have bounds : ∀ i : Fin 41, 1 ≤ i.val → i.val ≠ 3 → i.val ≠ 8 →
      (p (i.val + 1) - p i.val) * (p (i.val + 2) - p (i.val + 1)) ≤ p (i.val + 1) := by decide
  rw [entry n hn (by omega), entry (n + 1) (by omega) (by omega), entry (n + 2) (by omega) (by omega)]
  exact bounds ⟨n, by omega⟩ hn h3 h8

/-- A prime gap which crosses a square and ends at q is followed by a prime in a short interval above q.
Bertrand's postulate handles this conclusion whenever q+2 is prime. -/
def H1 : Prop := ∀ n : ℕ, 41 ≤ n →
  let q := pr (n + 1)
  let g := q - pr n
  (pr n).sqrt < q.sqrt → ¬ (q + 2).Prime → ∃ s : ℕ, s.Prime ∧ q < s ∧ g * (s - q) ≤ q

/-- A prime gap which crosses a square and starts at q is preceded by a prime in a short interval below q. -/
def H2 : Prop := ∀ n : ℕ, 41 ≤ n →
  let q := pr (n + 1)
  let h := pr (n + 2) - q
  q.sqrt < (pr (n + 2)).sqrt → ∃ s : ℕ, s.Prime ∧ s < q ∧ (q - s) * h ≤ q

lemma le_previous {n s : ℕ} (hn : 1 ≤ n) (hs : s.Prime) (hlt : s < pr (n + 1)) : s ≤ pr n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simpa [pr] using Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := k) (a := s) (by simpa [pr] using hlt) hs

lemma next_le_prime {n s : ℕ} (hn : 1 ≤ n) (hs : s.Prime) (hlt : pr n < s) : pr (n + 1) ≤ s := by
  by_contra! h
  exact hlt.not_ge (le_previous hn hs h)

lemma gap_left_twice_le_middle (n : ℕ) (hn : 1 ≤ n) : 2 * (pr (n + 1) - pr n) ≤ pr (n + 1) := by
  have hp := Nat.prime_nth_prime (n - 1)
  have ppos : 0 < pr n := hp.pos
  obtain ⟨s, hs, hps, hs2⟩ := Nat.exists_prime_lt_and_le_two_mul (pr n) ppos.ne'
  have := next_le_prime hn hs hps
  omega

lemma gaps_bound_large (front : H1) (back : H2) (n : ℕ) (hn : 41 ≤ n) :
    (pr (n + 1) - pr n) * (pr (n + 2) - pr (n + 1)) ≤ pr (n + 1) := by
  let q := pr (n + 1)
  let g := q - pr n
  let h := pr (n + 2) - q
  change g * h ≤ q
  have hn1 : 1 ≤ n := by omega
  have hn2 : 1 ≤ n + 1 := by omega
  by_cases ht : (q + 2).Prime
  · have hle : pr (n + 2) ≤ q + 2 := next_le_prime hn2 ht (by dsimp [q]; omega)
    have hh : h ≤ 2 := by dsimp [h]; omega
    calc g * h ≤ g * 2 := Nat.mul_le_mul_left _ hh
         _ = 2 * g := Nat.mul_comm _ _
         _ ≤ q := gap_left_twice_le_middle n hn1
  by_cases hg : (pr n).sqrt < q.sqrt
  · obtain ⟨s, hs, hqs, hbound⟩ := front n hn hg ht
    have hle : pr (n + 2) ≤ s := next_le_prime hn2 hs hqs
    exact (Nat.mul_le_mul_left g (Nat.sub_le_sub_right hle q)).trans hbound
  by_contra! hbad
  have hleft := pr_lt_next n hn1
  have hright := pr_lt_next (n + 1) hn2
  have hjump := sqrt_jump_of_gap_product (pr n) q (pr (n + 2)) hleft.le hright hbad
  have hh : q.sqrt < (pr (n + 2)).sqrt := by omega
  obtain ⟨s, hs, hsq, hbound⟩ := back n hn hh
  have hle : s ≤ pr n := le_previous hn1 hs hsq
  exact hbad.not_ge ((Nat.mul_le_mul_right h (Nat.sub_le_sub_left hle q)).trans hbound)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258326.main := by
  intro front back n hn h3 h8
  apply (eq_iff_gap_product n hn).mpr
  by_cases h : n ≤ 40
  · exact gap_product_le_forty n hn h h3 h8
  · exact gaps_bound_large front back n (by omega)

end OMA.R_oeis_a258326_R1
