import OMAStatements.S_oeis_a110700

-- A two-hole prime already gives the desired bit-length bound. At widths
-- for which this search fails, sift the three-hole family up to half of
-- the square root. Composite survivors above 64 must be the product of
-- two primes lying within a factor of four of one another.

namespace OMA.R_oeis_a110700_R1

open scoped Classical

/-- Lower sieve bound on the distinct three-hole words left after trial
division by primes through half their square root. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 < n →
    let C₂ := ((Finset.range (n + 2)).powersetCard 2).image
      (fun holes ↦ 2 ^ (n + 2) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    let C₃ := ((Finset.range (n + 3)).powersetCard 3).image
      (fun holes ↦ 2 ^ (n + 3) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    (∀ q ∈ C₂, ¬ q.Prime) →
    n * n.sqrt ≤ (C₃.filter (fun q ↦ 64 ≤ q ∧ q < (2 * q.minFac) ^ 2)).card

/-- Upper bound on the balanced semiprimes among three-hole words. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 < n →
    let C₂ := ((Finset.range (n + 2)).powersetCard 2).image
      (fun holes ↦ 2 ^ (n + 2) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    let C₃ := ((Finset.range (n + 3)).powersetCard 3).image
      (fun holes ↦ 2 ^ (n + 3) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    (∀ q ∈ C₂, ¬ q.Prime) →
    (C₃.filter (fun q ↦ ∃ u v : ℕ,
      u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < 4 * u ∧ u * v = q)).card < n * n.sqrt

lemma binary_counts (l : List ℕ) (h : ∀ d ∈ l, d < 2) :
    l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (List.mem_cons_self ..)
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem d hv))
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl <;> simp at * <;> omega

theorem least_bound_iff (n p : ℕ)
    (hp : IsLeast {q : ℕ | q.Prime ∧ (Nat.digits 2 q).count 1 = n} p) :
    (Nat.digits 2 p).count 0 ≤ 3 ↔
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 2 q).count 1 = n ∧ q < 2^(n+3) := by
  have hcount := binary_counts (Nat.digits 2 p) (fun _ hd => Nat.digits_lt_base (by decide) hd)
  have hone := hp.1.2
  constructor
  · intro h
    exact ⟨p,hp.1.1,hone, (Nat.digits_length_le_iff (by decide : 1 < 2) p).mp (by omega)⟩
  · rintro ⟨q,hq,hw,hs⟩
    have hle := hp.2 (show q ∈ {q : ℕ | q.Prime ∧ (Nat.digits 2 q).count 1 = n} from ⟨hq,hw⟩)
    have := (Nat.digits_length_le_iff (by decide : 1 < 2) p).mpr (lt_of_le_of_lt hle hs)
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem small_weight (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 24) :
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 2 q).count 1 = n ∧ q < 2^(n+3) := by
  interval_cases n
  · exact ⟨2, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨3, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨7, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨23, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨31, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨311, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨127, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨383, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨991, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨2039, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨3583, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨6143, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨8191, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨73727, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨63487, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨129023, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨131071, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨522239, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨524287, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨1966079, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨4128767, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨16250879, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨14680063, by norm_num, by decide +kernel, by decide⟩
  · exact ⟨33546239, by norm_num, by decide +kernel, by decide⟩

/-- Hamming weight in the OEIS convention agrees with the number of set bit indices. -/
theorem count_one_eq_bitIndices_length (n : ℕ) :
    (Nat.digits 2 n).count 1 = n.bitIndices.length := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => decide
  | bit b n hn ih =>
    rw [Nat.digits_two_eq_bits, Nat.bits_append_bit _ _ (fun h => (hn h).elim)]
    cases b <;> simp [← Nat.digits_two_eq_bits, ih]

/-- Distinct powers of two produce one set bit per summand. -/
theorem count_one_sum_two_pow (s : Finset ℕ) :
    (Nat.digits 2 (∑ j ∈ s, 2 ^ j)).count 1 = s.card := by
  rw [count_one_eq_bitIndices_length,
    ← List.toFinset_card_of_nodup Nat.bitIndices_nodup, Finset.toFinset_bitIndices_sum_two_pow]

/-- The Hamming weight remaining after deleting any specified set of bit positions. -/
theorem count_one_mask (L : ℕ) (holes : Finset ℕ) (hh : holes ⊆ Finset.range L) :
    (Nat.digits 2 (2 ^ L - 1 - ∑ j ∈ holes, 2 ^ j)).count 1 = L - holes.card := by
  have hgeom : ∑ j ∈ Finset.range L, 2 ^ j = 2 ^ L - 1 := by
    clear hh
    induction L with
    | zero => simp
    | succ L ih =>
      have hp : 0 < (2 : ℕ) ^ L := by positivity
      rw [Finset.sum_range_succ, ih, pow_succ]
      omega
  have hsum := Finset.sum_sdiff hh (f := fun j : ℕ => 2 ^ j)
  have he : 2 ^ L - 1 - (∑ j ∈ holes, 2 ^ j) = ∑ j ∈ Finset.range L \ holes, 2 ^ j := by omega
  rw [he, count_one_sum_two_pow, Finset.card_sdiff_of_subset hh, Finset.card_range]

theorem rough_composite {q : ℕ} (hq : 64 ≤ q) (hcomp : ¬ q.Prime)
    (hrough : ∀ t : ℕ, t.Prime → t ∣ q → q < (2*t)^2) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < 4*u ∧ u*v = q := by
  let u := q.minFac
  let v := q / u
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have hd : u ∣ q := Nat.minFac_dvd q
  have huv : u*v = q := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  have hlo : u ≤ v := Nat.minFac_le_div (by omega) hcomp
  have hclose := hrough u hu hd
  have h4 : 4 < u := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 2*u ≤ 8 by omega) 2
    omega
  have hhi : v < 4*u :=
    Nat.lt_of_mul_lt_mul_left (show u*v < u*(4*u) from
      calc u*v = q := huv
           _ < (2*u)^2 := hclose
           _ = u*(4*u) := by ring)
  refine ⟨u,v,hu,?_,hlo,hhi,huv⟩
  by_contra hc
  have hv : 0 < v := by omega
  have hdiv : v ∣ q := huv ▸ dvd_mul_left _ _
  have hle : u ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le ((Nat.minFac_dvd v).trans hdiv)
  have hvhi := Nat.minFac_sq_le_self hv hc
  have hlower := Nat.pow_le_pow_left hle 2
  have hfour := Nat.mul_le_mul_right u (show 4 ≤ u by omega)
  nlinarith


theorem small_mask_witness {n t q : ℕ} (ht : t ≤ 3)
    (hq : q ∈ ((Finset.range (n + t)).powersetCard t).image
      (fun holes ↦ 2 ^ (n + t) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)) :
    (Nat.digits 2 q).count 1 = n ∧ q < 2 ^ (n + 3) := by
  obtain ⟨holes, hmem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hmem
  refine ⟨?_, ?_⟩
  · rw [count_one_mask _ holes hsub, hcard]
    omega
  · have hpos : 0 < (2 : ℕ) ^ (n + t) := by positivity
    have hle : (2 : ℕ) ^ (n + t) ≤ 2 ^ (n + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110700.main := by
  intro h1 h2 n p hn hp
  apply (least_bound_iff n p hp).mpr
  by_cases hsmall : n ≤ 24
  · exact small_weight n hn hsmall
  have hlarge : 24 < n := by omega
  let C₂ := ((Finset.range (n + 2)).powersetCard 2).image
      (fun holes ↦ 2 ^ (n + 2) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
  let C₃ := ((Finset.range (n + 3)).powersetCard 3).image
      (fun holes ↦ 2 ^ (n + 3) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
  by_cases htwo : ∃ q ∈ C₂, q.Prime
  · obtain ⟨q,hq,prime⟩ := htwo
    exact ⟨q,prime,small_mask_witness (t := 2) (by decide) hq⟩
  have hfail : ∀ q ∈ C₂, ¬ q.Prime := fun q hq prime => htwo ⟨q,hq,prime⟩
  let R := C₃.filter (fun q ↦ 64 ≤ q ∧ q < (2 * q.minFac) ^ 2)
  let B := C₃.filter (fun q ↦ ∃ u v : ℕ,
      u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < 4 * u ∧ u * v = q)
  have hR : n * n.sqrt ≤ R.card := h1 n hlarge hfail
  have hB : B.card < n * n.sqrt := h2 n hlarge hfail
  have hns : ¬ R ⊆ B := fun hs => (Finset.card_le_card hs).not_gt (hB.trans_le hR)
  obtain ⟨q,hq,hnot⟩ := Finset.not_subset.mp hns
  obtain ⟨hC,h64,htrial⟩ := Finset.mem_filter.mp hq
  have hprime : q.Prime := by
    by_contra hcomp
    apply hnot
    apply Finset.mem_filter.mpr
    refine ⟨hC, rough_composite h64 hcomp ?_⟩
    intro t ht hdiv
    have hmin := Nat.minFac_le_of_dvd ht.two_le hdiv
    exact htrial.trans_le (Nat.pow_le_pow_left (by omega) _)
  exact ⟨q,hprime,small_mask_witness (t := 3) (by decide) hC⟩

end OMA.R_oeis_a110700_R1
