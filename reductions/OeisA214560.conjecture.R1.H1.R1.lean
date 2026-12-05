import OMAReductions.R_OeisA214560_conjecture_R1
import Mathlib

/-!
# Binary zeros in squares of numbers congruent to one modulo four

Split each dyadic interval at its midpoint. In each half the square has
the same low block as the square of its distance to the nearer endpoint.
After accounting for its leading padding, the low block determines exactly
how many more zeros the high block needs. The two assertions below together
are equivalent to the parent step.

An exceptional root also stays away from multiples of every admissible
power of two. A weighted count of binary words shows that the roots whose
squares have at most floor(11 * floor(log base 2 of n) / 50) zeros have
natural density zero.

The two-zero classification below uses the exponent bound in the
Ramanujan–Nagell theorem. Barinder S. Banwait formalized this theorem, and
@DomTheDeveloper identified its exact application in desk note #465465.
For exactly three zeros, unconditional certificates cover every root below
2^2048. At each square length the smaller missing powers leave at most one
candidate root, and the larger powers leave at most eight. These candidates
are checked by exact integer arithmetic.

The parent reduction is due to @BetAdmin237. @SantaDemolisher observed in
desk note #487623 that fixed offsets from a power of two force zeros in the
low block. The congruence estimate here also applies to growing offsets.
-/

-- Credit: @csjune
-- uses note #487623
-- uses note #465465

namespace OMA.R_OeisA214560_conjecture_R1_H1_R1

theorem digits_with_low_block {b h : ℕ} (hb : 1 < b) (hh : 0 < h) (L : List ℕ)
    (hL : ∀ d ∈ L, d < b) :
    Nat.digits b (Nat.ofDigits b L + b ^ L.length * h) = L ++ Nat.digits b h := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have htail : 0 < Nat.ofDigits b L + b ^ L.length * h := by positivity
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ',
      show d + b * Nat.ofDigits b L + b * b ^ L.length * h =
        d + b * (Nat.ofDigits b L + b ^ L.length * h) by ring,
      Nat.digits_add b hb _ _ (hL d (by simp)) (Or.inr htail.ne'),
      ih (fun e he => hL e (List.mem_cons_of_mem _ he))]
    rfl

theorem binary_count_split {N k : ℕ} (hN : 2 ^ k ≤ N) :
    (Nat.digits 2 N).count 0 =
      (Nat.digits 2 (N % 2 ^ k)).count 0 + (k - (Nat.digits 2 (N % 2 ^ k)).length) +
        (Nat.digits 2 (N / 2 ^ k)).count 0 := by
  let v := N % 2 ^ k
  let h := N / 2 ^ k
  have hv : v < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hh : 0 < h := (Nat.div_pos hN (by positivity))
  have hr := digits_with_low_block (b := 2) (by decide) hh (Nat.digitsAppend 2 k v)
    (fun d hd => Nat.lt_of_mem_digitsAppend (by decide) _ _ hd)
  rw [Nat.length_digitsAppend (by decide) k hv, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero,
    Nat.ofDigits_digits] at hr
  have hvh : v + 2 ^ k * h = N := Nat.mod_add_div _ _
  rw [hvh] at hr
  rw [hr]
  simp only [List.count_append, List.count_replicate_self]
  rfl

theorem binary_zero_block {N k l : ℕ} (hN : 2 ^ k ≤ N) (hl : N % 2 ^ k < 2 ^ l) :
    k - l ≤ (Nat.digits 2 N).count 0 := by
  rw [binary_count_split hN]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (N % 2 ^ k)).2 hl
  omega

theorem square_zero_block {n d k l : ℕ} (hn : 2 ^ k ≤ n ^ 2)
    (hc : n ^ 2 ≡ d ^ 2 [MOD 2 ^ k]) (hd : d ^ 2 < 2 ^ l) :
    k - l ≤ OeisA214560.a n := by
  have hpos : n ≠ 0 := by
    rintro rfl
    have : 0 < (2 : ℕ) ^ k := by positivity
    simp at hn
  rw [OeisA214560.a, if_neg hpos]
  apply binary_zero_block hn
  exact hc.trans_lt ((Nat.mod_le _ _).trans_lt hd)

theorem square_modEq_of_near {n d M : ℕ} (hc : n ≡ d [MOD M] ∨ M ∣ n + d) :
    n ^ 2 ≡ d ^ 2 [MOD M] := by
  rcases hc with hc | ⟨t, ht⟩
  · exact hc.pow 2
  · apply Nat.modEq_iff_dvd.mpr
    refine ⟨(t : ℤ) * (d - n), ?_⟩
    have he : (n : ℤ) + d = (M : ℤ) * t := by exact_mod_cast ht
    push_cast
    linear_combination ((d : ℤ) - n) * he

theorem count_square_from_expansion {n d k c : ℕ} (hn : 2 ^ k ≤ n ^ 2)
    (he : n ^ 2 = d ^ 2 + 2 ^ k * c) :
    OeisA214560.a n = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (c + d ^ 2 / 2 ^ k)).count 0 := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have hpos : n ≠ 0 := by rintro rfl; simp at hn
  have hm : n ^ 2 % 2 ^ k = d ^ 2 % 2 ^ k := by rw [he, Nat.add_mul_mod_self_left]
  have hq : n ^ 2 / 2 ^ k = c + d ^ 2 / 2 ^ k := by
    rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
  rw [OeisA214560.a, if_neg hpos, binary_count_split hn, hm, hq]

theorem count_square_above (k d : ℕ) :
    OeisA214560.a (2 ^ k + d) = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (2 ^ k + 2 * d + d ^ 2 / 2 ^ k)).count 0 := by
  apply count_square_from_expansion
  · have hp : 0 < (2 : ℕ) ^ k := by positivity
    nlinarith [Nat.le_self_pow (n := 2) (by decide : 2 ≠ 0) (2 ^ k + d)]
  · ring

theorem count_square_below {k d : ℕ} (hd : d ≤ 2 ^ k) :
    OeisA214560.a (2 * 2 ^ k - d) = (Nat.digits 2 (d ^ 2 % 2 ^ k)).count 0 +
      (k - (Nat.digits 2 (d ^ 2 % 2 ^ k)).length) +
      (Nat.digits 2 (4 * (2 ^ k - d) + d ^ 2 / 2 ^ k)).count 0 := by
  apply count_square_from_expansion
  · have hl : 2 ^ k ≤ 2 * 2 ^ k - d := by omega
    exact hl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · generalize 2 ^ k = b at *
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 * (d + u) - d = d + 2 * u by omega, Nat.add_sub_cancel_left]
    ring

theorem exceptional_roots_avoid_dyadic_multiples {x n d k : ℕ}
    (hx : OeisA214560.a n ≤ x) (hk : x < k) (hn : 2 ^ k ≤ n ^ 2)
    (hc : n ≡ d [MOD 2 ^ k] ∨ 2 ^ k ∣ n + d) :
    2 ^ (k - (x + 1)) ≤ d ^ 2 := by
  by_contra! hs
  have hb := square_zero_block hn (square_modEq_of_near hc) hs
  omega

theorem fixed_offsets {x d k : ℕ} (hk : x + 1 + (Nat.digits 2 (d ^ 2)).length ≤ k) :
    x < OeisA214560.a (2 ^ k + d) ∧ x < OeisA214560.a (2 * 2 ^ k - d) := by
  have hlt := Nat.lt_base_pow_length_digits (b := 2) (m := d ^ 2) (by decide)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Nat.digits 2 (d ^ 2)).length ≤ k by omega)
  have hd : d ^ 2 < 2 ^ k := hlt.trans_le hpow
  have hdb : d ≤ 2 ^ k := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hd.le
  rw [count_square_above, count_square_below hdb, Nat.mod_eq_of_lt hd]
  omega

open Finset

theorem binary_counts (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    L.count 0 + L.count 1 = L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have h := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hd := hL d (by simp)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] <;>
      simp_all <;> omega

theorem fixed_binary_weight (t l : ℕ) :
    ∑ L ∈ List.fixedLengthDigits (by decide : 1 < 2) l, t ^ L.count 1 = (1 + t) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.fixedLengthDigits_succ_eq_disjiUnion, Finset.sum_disjiUnion]
    simp only [List.consFixedLengthDigits, List.cons.injEq, true_and, implies_true,
      Set.injOn_of_eq_iff_eq, Finset.sum_image]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, List.count_cons]
    simp [pow_succ, ← Finset.sum_mul, ih, Nat.mul_add]

theorem few_zero_words (l x t : ℕ) (ht : 0 < t) :
    ((List.fixedLengthDigits (by decide : 1 < 2) l).filter
      (fun L => L.count 0 ≤ x)).card * t ^ (l - x) ≤ (1 + t) ^ l := by
  classical
  let W := List.fixedLengthDigits (by decide : 1 < 2) l
  let S := W.filter (fun L => L.count 0 ≤ x)
  change S.card * t ^ (l - x) ≤ _
  calc
    S.card * t ^ (l - x) = ∑ _L ∈ S, t ^ (l - x) := by simp
    _ ≤ ∑ L ∈ S, t ^ L.count 1 := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hw, hx⟩ := Finset.mem_filter.mp hL
      obtain ⟨hlen, hd⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).mp hw
      have hc := binary_counts L hd
      apply Nat.pow_le_pow_right ht
      omega
    _ ≤ ∑ L ∈ W, t ^ L.count 1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun _ _ _ => Nat.zero_le _
    _ = (1 + t) ^ l := fixed_binary_weight t l

theorem strip_pad (k : ℕ) (L : List ℕ) :
    (List.replicate k 1 ++ 0 :: L).dropWhile (fun d => d == 1) = 0 :: L := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem square_word_card (m x : ℕ) :
    ((Finset.range (2 ^ m)).filter (fun n => OeisA214560.a n ≤ x)).card ≤
      ((List.fixedLengthDigits (by decide : 1 < 2) (2 * m + 1)).filter
        (fun L => L.count 0 ≤ x + 1)).card := by
  classical
  let F (n : ℕ) := List.replicate (2 * m - (Nat.digits 2 (n ^ 2)).length) 1 ++
    0 :: Nat.digits 2 (n ^ 2)
  apply Finset.card_le_card_of_injOn F
  · intro n hn
    obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hn
    have hpow : n ^ 2 < 2 ^ (2 * m) := by
      calc
        n ^ 2 < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left (Finset.mem_range.mp hr) (by decide)
        _ = _ := by rw [← pow_mul, Nat.mul_comm m 2]
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n ^ 2)).2 hpow
    apply Finset.mem_filter.mpr
    constructor
    · apply (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).2
      constructor
      · simp only [F, List.length_append, List.length_replicate, List.length_cons]
        omega
      · intro d hd
        rcases List.mem_append.mp hd with h | h
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
          decide
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · exact Nat.digits_lt_base (by decide) h
    · have hz : (Nat.digits 2 (n ^ 2)).count 0 ≤ x := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · simpa [OeisA214560.a, hn0] using hx
      simpa [F, List.count_replicate] using hz
  · intro n _ n' _ he
    have h := congrArg (fun L : List ℕ => L.dropWhile (fun d => d == 1)) he
    simp only [F, strip_pad, List.cons.injEq, true_and] at h
    have e := congrArg (Nat.ofDigits 2) h
    simp only [Nat.ofDigits_digits] at e
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) e

theorem root_weight_bound (m x t : ℕ) (ht : 0 < t) :
    ((Finset.range (2 ^ m)).filter (fun n => OeisA214560.a n ≤ x)).card *
      t ^ (2 * m - x) ≤ (1 + t) ^ (2 * m + 1) := by
  have h := Nat.mul_le_mul_right (t ^ ((2 * m + 1) - (x + 1))) (square_word_card m x)
  simpa using h.trans (few_zero_words (2 * m + 1) (x + 1) t ht)

theorem weighted_block_bound {a b t c : ℕ} (ht : 0 < t)
    (hbase : (1 + t) ^ (2*b) ≤ c * t ^ (2*b-a)) (r : ℕ) :
    ((Finset.range ((2^b)^r)).filter (fun n => OeisA214560.a n ≤ a*r)).card ≤ (1+t)*c^r := by
  have h := root_weight_bound (b*r) (a*r) t ht
  rw [show 2*(b*r)-a*r = (2*b-a)*r by rw [Nat.sub_mul, Nat.mul_assoc],
    show 2*(b*r)+1 = (2*b)*r+1 by ring, pow_mul 2 b r] at h
  refine Nat.le_of_mul_le_mul_right (c := t ^ ((2*b-a)*r)) ?_ (pow_pos ht _)
  calc
    _ ≤ (1+t)^((2*b)*r+1) := h
    _ = (1+t) * ((1+t)^(2*b))^r := by rw [pow_succ, pow_mul, Nat.mul_comm]
    _ ≤ (1+t) * (c * t^(2*b-a))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = (1+t)*c^r * t^((2*b-a)*r) := by rw [mul_pow, pow_mul]; ring

theorem weighted_proportion {a b t c N : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hbase : (1+t)^(2*b) ≤ c * t^(2*b-a)) (hN : 0 < N) :
    (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ) / N ≤
      ((1+(t:ℝ))*c) * ((c:ℝ) / 2^b) ^ Nat.log (2^b) N := by
  let k := Nat.log (2^b) N
  have hb' : 1 < (2:ℕ)^b := Nat.one_lt_two_pow hb.ne'
  have hlo : (2^b)^k ≤ N := Nat.pow_log_le_self _ hN.ne'
  have hhi : N < (2^b)^(k+1) := Nat.lt_pow_succ_log_self hb' N
  have hsub : (Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b) ⊆
      (Finset.range ((2^b)^(k+1))).filter (fun n => OeisA214560.a n ≤ a*(k+1)) := by
    intro n hn
    obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hn
    have hn := (Finset.mem_range.mp hr).trans hhi
    have hlog := Nat.log_mono_right (b := 2) hn.le
    rw [← pow_mul, Nat.log_pow (by decide)] at hlog
    have hp : a * Nat.log 2 n ≤ a*(k+1)*b := by
      calc
        _ ≤ a*(b*(k+1)) := Nat.mul_le_mul_left _ hlog
        _ = _ := by ring
    have hdiv : a * Nat.log 2 n / b ≤ a*(k+1)*b / b := Nat.div_le_div_right hp
    rw [Nat.mul_div_cancel _ hb] at hdiv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hx.trans hdiv⟩
  have hcard := (Finset.card_le_card hsub).trans (weighted_block_bound ht hbase (k+1))
  have hcast : (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ)
      ≤ (1+(t:ℝ)) * (c:ℝ) ^ (k+1) := by exact_mod_cast hcard
  have hden : ((2:ℝ)^b)^k ≤ (N:ℝ) := by exact_mod_cast hlo
  calc
    _ ≤ ((1+(t:ℝ)) * (c:ℝ)^(k+1)) / ((2:ℝ)^b)^k :=
      div_le_div₀ (by positivity) hcast (by positivity) hden
    _ = _ := by change _ = ((1+(t:ℝ))*c)*((c:ℝ)/2^b)^k; rw [pow_succ, div_pow]; ring

open Filter Topology in
theorem weighted_density_zero {a b t c : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hc : c < 2^b) (hbase : (1+t)^(2*b) ≤ c*t^(2*b-a)) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ a * Nat.log 2 n / b)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hl : Tendsto (Nat.log (2^b)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((2^b)^k)] with n hn
    exact Nat.le_log_of_pow_le (Nat.one_lt_two_pow hb.ne') hn
  have hr : (c:ℝ) / 2^b < 1 := by
    apply (div_lt_one (by positivity)).2
    exact_mod_cast hc
  have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (c:ℝ)/2^b) hr).comp hl
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_
    (by simpa using hT.const_mul ((1+(t:ℝ))*c))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [Nat.log_pow_left] using weighted_proportion hb ht hbase hn

theorem block_exception_bound (r : ℕ) :
    ((Finset.range (256 ^ r)).filter (fun n => OeisA214560.a n ≤ r)).card ≤ 5 * 144 ^ r := by
  simpa only [one_mul, show (2:ℕ)^8 = 256 by decide, show (1:ℕ)+4 = 5 by decide] using
    weighted_block_bound (a := 1) (b := 8) (t := 4) (c := 144)
    (by decide) (by decide) r

open Filter Topology in
theorem natural_density_zero :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ Nat.log 256 n)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have h := weighted_density_zero (a := 1) (b := 8) (t := 4) (c := 144)
    (by decide) (by decide) (by decide) (by decide)
  simpa only [one_mul, ← Nat.log_pow_left] using h

open Filter Topology in
theorem density_zero_eleven_fiftieths :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => OeisA214560.a n ≤ 11 * Nat.log 2 n / 50)).card : ℝ) / N)
      atTop (𝓝 0) := by
  exact weighted_density_zero (t := 8) (c := 255 * 2^42) (by decide) (by decide)
    (by decide) (by decide)

theorem all_ones_value (L : List ℕ) (hd : ∀ i ∈ L, i < 2) (hz : L.count 0 = 0) :
    Nat.ofDigits 2 L + 1 = 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hlt := hd d (by simp)
    have hne : d ≠ 0 := by rintro rfl; simp at hz
    have heq : d = 1 := by omega
    subst d
    have hr := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) (by simpa using hz)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ, ← hr]
    omega

theorem odd_square_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hh : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases hh with h | h | h | h <;> rw [h]

theorem odd_square_count {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) :
    OeisA214560.a n = 2 + (Nat.digits 2 (n ^ 2 / 8)).count 0 := by
  have hn3 : 3 ≤ n := by omega
  have h8 : 2 ^ 3 ≤ n ^ 2 := by nlinarith
  rw [OeisA214560.a, if_neg (by omega), binary_count_split h8]
  change (Nat.digits 2 (n ^ 2 % 8)).count 0 + (3 - (Nat.digits 2 (n ^ 2 % 8)).length) +
    (Nat.digits 2 (n ^ 2 / 8)).count 0 = _
  rw [odd_square_mod_eight ho]
  rfl

theorem two_le_square_count {n : ℕ} (hn : 2 ≤ n) : 2 ≤ OeisA214560.a n := by
  by_cases h : n % 2 = 1
  · rw [odd_square_count hn h]
    omega
  · have he : n = 2 * (n / 2) := by omega
    conv_rhs => rw [he, OMA.R_OeisA214560_conjecture_R1.a_two_mul _ (by omega)]
    omega

theorem low_zero_ramanujan {n : ℕ} (hn : 2 < n) (hz : OeisA214560.a n ≤ 2) :
    ∃ k : ℕ, n ^ 2 + 7 = 2 ^ (k + 3) := by
  have ho : n % 2 = 1 := by
    by_contra h
    have he : n = 2 * (n / 2) := by omega
    have hq := two_le_square_count (show 2 ≤ n / 2 by omega)
    conv_lhs at hz => rw [he, OMA.R_OeisA214560_conjecture_R1.a_two_mul _ (by omega)]
    omega
  have he := odd_square_count (by omega : 1 < n) ho
  have hq := all_ones_value (Nat.digits 2 (n ^ 2 / 8))
    (fun _ h => Nat.digits_lt_base (by decide) h) (by omega)
  rw [Nat.ofDigits_digits] at hq
  have hm := odd_square_mod_eight ho
  refine ⟨(Nat.digits 2 (n ^ 2 / 8)).length, ?_⟩
  rw [pow_add, ← hq]
  omega

set_option maxRecDepth 8192 in
/-- The exponent bound in the Ramanujan–Nagell theorem suffices to classify
every root, including the sequence's special value at zero. -/
theorem low_zero_classification
    (hRN : ∀ t k : ℕ, t ^ 2 + 7 = 2 ^ (k + 3) → k ≤ 12) (n : ℕ) :
    OeisA214560.a n ≤ 2 ↔ n ∈ ([0, 1, 2, 3, 5, 11, 181] : List ℕ) := by
  constructor
  · intro h
    by_cases hn : 2 < n
    · obtain ⟨k, hk⟩ := low_zero_ramanujan hn h
      have hb := hRN n k hk
      have hp : 2 ^ (k + 3) ≤ (2 : ℕ) ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      have hn' : n < 182 := by
        by_contra! hh
        have hc := Nat.pow_le_pow_left hh 2
        norm_num at hc hp
        omega
      have hf : ∀ t : Fin 182, OeisA214560.a t ≤ 2 →
          t.val ∈ ([0, 1, 2, 3, 5, 11, 181] : List ℕ) := by decide
      exact hf ⟨n, hn'⟩ h
    · interval_cases n <;> simp
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem one_zero_value (L : List ℕ) (hd : ∀ i ∈ L, i < 2) (hz : L.count 0 = 1) :
    ∃ e < L.length, Nat.ofDigits 2 L + 1 + 2 ^ e = 2 ^ L.length := by
  induction L with
  | nil => simp at hz
  | cons d L ih =>
    have hlt := hd d (by simp)
    have htail (i) (hi : i ∈ L) := hd i (List.mem_cons_of_mem _ hi)
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have h0 : L.count 0 = 0 := by simpa using hz
      have h := all_ones_value L htail h0
      refine ⟨0, by simp, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, ← h]
      omega
    · obtain ⟨e, he, hv⟩ := ih htail (by simpa using hz)
      refine ⟨e + 1, by simpa using he, ?_⟩
      rw [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_succ, ← hv]
      omega

theorem three_zero_shape {n : ℕ} (hz : OeisA214560.a n = 3) :
    ∃ e, e + 1 < (Nat.digits 2 (n ^ 2 / 8)).length ∧
      n ^ 2 + 7 + 2 ^ (e + 3) = 2 ^ ((Nat.digits 2 (n ^ 2 / 8)).length + 3) := by
  have hn : 2 < n := by
    by_contra! h
    interval_cases n <;> contradiction
  have ho : n % 2 = 1 := by
    by_contra h
    have he : n = 2 * (n / 2) := by omega
    have hq := two_le_square_count (show 2 ≤ n / 2 by omega)
    conv_lhs at hz => rw [he, OMA.R_OeisA214560_conjecture_R1.a_two_mul _ (by omega)]
    omega
  have hc := odd_square_count (by omega : 1 < n) ho
  obtain ⟨e, he, hv⟩ := one_zero_value (Nat.digits 2 (n ^ 2 / 8))
    (fun _ hi => Nat.digits_lt_base (by decide) hi) (by omega)
  rw [Nat.ofDigits_digits] at hv
  refine ⟨e, ?_, ?_⟩
  · by_contra! h
    have heq : (Nat.digits 2 (n ^ 2 / 8)).length = e + 1 := by omega
    rw [heq, pow_succ 2 e] at hv
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n ^ 2 / 8)).2
      (show n ^ 2 / 8 < 2 ^ e by omega)
    omega
  · have hm := odd_square_mod_eight ho
    rw [pow_add, pow_add, ← hv]
    omega

theorem lift_ascending {a n k : ℕ} (hle : a ≤ n) (ha : Odd a) (hn : Odd n)
    (hs : n ^ 2 ≡ a ^ 2 [MOD 2 ^ (k + 2)]) :
    n ≡ a [MOD 2 ^ (k + 1)] ∨ 2 ^ (k + 1) ∣ n + a := by
  have ha2 := Nat.odd_iff.mp ha
  have hn2 := Nat.odd_iff.mp hn
  let u := (n - a) / 2
  let v := (n + a) / 2
  have hnu : n = a + 2*u := by dsimp [u]; omega
  have hv : v = a + u := by dsimp [u, v]; omega
  have hn2a : n ^ 2 = a ^ 2 + 4 * (u*v) := by rw [hnu, hv]; ring
  have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 2)).mp hs.symm
  rw [hn2a, Nat.add_sub_cancel_left] at hd
  have hd4 : 4 * 2 ^ k ∣ 4 * (u*v) := by
    simpa only [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_comm (2^k) 4] using hd
  have huv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd4
  have hor : Odd u ∨ Odd v := by simp only [Nat.odd_iff]; omega
  rcases hor with hu | hodd
  · right
    obtain ⟨t, ht⟩ := (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hu)).dvd_of_dvd_mul_left huv
    refine ⟨t, ?_⟩
    calc n + a = 2 * v := by omega
         _ = 2 ^ (k+1) * t := by rw [ht, pow_succ]; ring
  · left
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hle).2
    obtain ⟨t, ht⟩ := (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)).dvd_of_dvd_mul_right huv
    refine ⟨t, ?_⟩
    calc n - a = 2 * u := by omega
         _ = 2 ^ (k+1) * t := by rw [ht, pow_succ]; ring

theorem signed_square_lift {n a k : ℕ} (hn : Odd n) (ha : Odd a)
    (hs : n ^ 2 ≡ a ^ 2 [MOD 2 ^ (k + 1)]) :
    n ≡ a [MOD 2 ^ k] ∨ 2 ^ k ∣ n+a := by
  cases k with
  | zero => simp
  | succ k =>
    rcases le_total a n with h | h
    · exact lift_ascending h ha hn hs
    · rcases lift_ascending h hn ha hs.symm with he | he
      · exact Or.inl he.symm
      · exact Or.inr (by simpa only [Nat.add_comm] using he)

theorem small_deficit_unique {n m B C u v : ℕ}
    (hn : B ≤ 2*n) (hm : B ≤ 2*m) (hu : u ≤ B) (hv : v ≤ B)
    (he : n ^ 2 + u = C) (hf : m ^ 2 + v = C) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · have hh := Nat.pow_le_pow_left (show n+1 ≤ m by omega) 2
    nlinarith
  · exact h
  · have hh := Nat.pow_le_pow_left (show m+1 ≤ n by omega) 2
    nlinarith

/-- When the missing exponent is small, any root is the integer square root
of the top of the candidate interval. -/
theorem small_missing_candidate {n k e h : ℕ} (he : 3 ≤ e) (eh : e ≤ h)
    (hn : 2 ^ h ≤ 2*n) (hs : n ^ 2 + 7 + 2 ^ e = 2 ^ k) :
    n = Nat.sqrt (2 ^ k - 15) := by
  have h₁ : 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have h₂ : 2 ^ e ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) eh
  apply Nat.eq_sqrt'.2
  constructor
  · omega
  · have hnext : (n+1)^2 = n^2 + 2*n + 1 := by ring
    omega

theorem signed_residue_indices {n a D : ℕ} (hD : 0 < D) (ha : a < D) (hn : n < 4*D)
    (hc : n ≡ a [MOD D] ∨ D ∣ n+a) :
    ∃ t < 4, n = a + t*D ∨ n = (D-a) % D + t*D := by
  refine ⟨n/D, (Nat.div_lt_iff_lt_mul hD).2 hn, ?_⟩
  have hsum := Nat.mod_add_div n D
  rw [Nat.mul_comm D] at hsum
  rcases hc with hp | hm
  · left
    have hval : n % D = a % D := hp
    rw [Nat.mod_eq_of_lt ha] at hval
    rw [← hval]
    exact hsum.symm
  · right
    have hneg : n ≡ D-a [MOD D] := Nat.ModEq.add_right_cancel' a
      ((Nat.modEq_zero_iff_dvd.mpr hm).trans
        (Nat.modEq_zero_iff_dvd.mpr (show D ∣ D-a+a by rw [Nat.sub_add_cancel ha.le])).symm)
    have heq : n % D = (D-a) % D := hneg
    rw [← heq]
    exact hsum.symm

/-- Above the midpoint exponent, eight explicitly indexed residues cover
all roots in the band. A single root of -7 modulo the power of two supplies
representatives for every square root. -/
theorem large_missing_candidates {n a k e h : ℕ} (hn : Odd n) (ha : Odd a)
    (haD : a < 2 ^ h) (hbound : n < 4 * 2 ^ h)
    (he : h + 1 ≤ e) (hk : h + 1 ≤ k) (hr : 2 ^ (h+1) ∣ a ^ 2 + 7)
    (hs : n ^ 2 + 7 + 2 ^ e = 2 ^ k) :
    ∃ t < 4, n = a + t * 2 ^ h ∨ n = (2 ^ h - a) % 2 ^ h + t * 2 ^ h := by
  have hp : 2 ^ (h+1) ∣ n ^ 2 + 7 + 2 ^ e := hs ▸ pow_dvd_pow 2 hk
  have hd := (Nat.dvd_add_iff_left (pow_dvd_pow 2 he)).2 hp
  have hm : n ^ 2 ≡ a ^ 2 [MOD 2 ^ (h+1)] := Nat.ModEq.add_right_cancel' 7
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  exact signed_residue_indices (by positivity) haD hbound (signed_square_lift hn ha hm)

/-- If a square root of -7 is known modulo 2^(s+3), one parity test lifts
it by another binary digit. The quotient is carried along exactly. -/
theorem minus_seven_next {a q s : ℕ} (ha : Odd a)
    (he : a ^ 2 + 7 = 2 ^ (s+3) * q) :
    let a' := if q % 2 = 0 then a else a + 2 ^ (s+2)
    let q' := if q % 2 = 0 then q/2 else (q+a+2^(s+1))/2
    a' ^ 2 + 7 = 2 ^ (s+4) * q' := by
  by_cases hq : q % 2 = 0
  · simp only [hq, ↓reduceIte]
    calc a^2 + 7 = 2^(s+3) * q := he
         _ = 2^(s+3) * (2*(q/2)) := by congr 1; omega
         _ = 2^(s+4) * (q/2) := by rw [show s+4 = (s+3)+1 by omega, pow_succ]; ring
  · simp only [hq, ↓reduceIte]
    have hao := Nat.odd_iff.mp ha
    have hh : 2 ∣ 2^(s+1) := dvd_pow_self _ (by omega)
    have hq' : q + a + 2^(s+1) = 2*((q+a+2^(s+1))/2) := by omega
    calc
      (a+2^(s+2))^2 + 7 = (a^2+7) + 2*a*2^(s+2) + (2^(s+2))^2 := by ring
      _ = 2^(s+3) * (q+a+2^(s+1)) := by rw [he]; simp only [pow_add]; ring
      _ = 2^(s+4) * ((q+a+2^(s+1))/2) := by
        conv_lhs => rw [hq']
        rw [show s+4 = (s+3)+1 by omega, pow_succ]; ring

/-- Bits of each mask indicate exactly which residues can be squares.
The two finite verifications cover a complete period for arbitrary roots. -/
theorem square_sieve (n : ℕ) :
    (0x1808328041100a409042218213 : ℕ).testBit (n ^ 2 % 105) = true ∧
    (0x24420611901906682501a304500ec1521b : ℕ).testBit (n ^ 2 % 143) = true := by
  have h₁ : ∀ i : Fin 105,
      (0x1808328041100a409042218213 : ℕ).testBit (i.val ^ 2 % 105) = true := by decide +kernel
  have h₂ : ∀ i : Fin 143,
      (0x24420611901906682501a304500ec1521b : ℕ).testBit (i.val ^ 2 % 143) = true := by decide +kernel
  constructor
  · rw [Nat.pow_mod]
    exact h₁ ⟨n % 105, Nat.mod_lt _ (by decide)⟩
  · rw [Nat.pow_mod]
    exact h₂ ⟨n % 143, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- For each possible pair of exponents, either a modulus excludes a square,
or an integer witness places the candidate between consecutive squares or
identifies its root. The inequalities themselves certify the witness. -/
theorem square_check :
    ∀ k : Fin 129, ∀ e : Fin k.val, 3 ≤ e.val → e.val + 1 < k.val →
      let s := 2 ^ k.val - 2 ^ e.val - 7
      (0x1808328041100a409042218213 : ℕ).testBit (s % 105) = false ∨
      (0x24420611901906682501a304500ec1521b : ℕ).testBit (s % 143) = false ∨
      let step := fun z : ℕ => min z ((z + s / z) / 2)
      let w := step^[12] (2 ^ (k.val / 2 + 1))
      (w ^ 2 < s ∧ s < (w+1) ^ 2) ∨
        (w ^ 2 = s ∧ w ∈ ([7, 21, 45] : List ℕ)) := by decide +kernel

theorem candidate_root {n w : ℕ}
    (hc : (w ^ 2 < n ^ 2 ∧ n ^ 2 < (w + 1) ^ 2) ∨
      (w ^ 2 = n ^ 2 ∧ w ∈ ([7, 21, 45] : List ℕ))) :
    n ∈ ([7, 21, 45] : List ℕ) := by
  rcases hc with ⟨hl, hr⟩ | ⟨he, hm⟩
  · by_cases h : n ≤ w
    · exact False.elim ((not_lt_of_ge (Nat.pow_le_pow_left h 2)) hl)
    · exact False.elim ((not_lt_of_ge (Nat.pow_le_pow_left (show w+1 ≤ n by omega) 2)) hr)
  · have eq := Nat.pow_left_injective (by decide : 2 ≠ 0) he
    simpa only [← eq] using hm

theorem three_zero_below (n : ℕ) (hn : n < 2 ^ 64) :
    OeisA214560.a n = 3 ↔ n ∈ ([7, 21, 45] : List ℕ) := by
  constructor
  · intro hz
    obtain ⟨e, he, hs⟩ := three_zero_shape hz
    let k := (Nat.digits 2 (n ^ 2 / 8)).length + 3
    let j := e + 3
    have hn2 : n ^ 2 < (2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hn (by decide)
    have hdiv : n ^ 2 / 8 < 2 ^ 125 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2
      exact hn2.trans_eq (by decide)
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n ^ 2 / 8)).2 hdiv
    have hk : k < 129 := by dsimp [k]; omega
    have hj : j + 1 < k := by dsimp [k, j]; omega
    have h := square_check ⟨k, hk⟩ ⟨j, (show j < k by omega)⟩
      (show 3 ≤ j by dsimp [j]; omega) hj
    have hs0 : 2 ^ k - 2 ^ j - 7 = n ^ 2 := by dsimp [k, j]; omega
    dsimp only at h
    rw [hs0] at h
    obtain ⟨h₁, h₂⟩ := square_sieve n
    rcases h with h | h | h
    · rw [h₁] at h
      contradiction
    · rw [h₂] at h
      contradiction
    · exact candidate_root h
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide

theorem six_le_of_shape {n j k : ℕ} (hj : 3 ≤ j) (hk : j+1 < k)
    (hs : n^2+7+2^j = 2^k) : 6 ≤ k := by
  by_contra! h
  have hj3 : j = 3 := by omega
  have hk5 : k = 5 := by omega
  rw [hj3, hk5] at hs
  norm_num at hs
  by_cases hn : n ≤ 4
  · have hb : n^2 ≤ 16 := Nat.pow_le_pow_left hn 2
    omega
  · have hb : 25 ≤ n^2 := Nat.pow_le_pow_left (show 5 ≤ n by omega) 2
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- A block certificate checks every square length through 4096. Each row supplies
a modular square root and an integer bracket for its smallest deficit. -/
theorem three_zero_below_2048 (n : ℕ) (hn : n < 2^2048) :
    OeisA214560.a n = 3 ↔ n ∈ ([7,21,45] : List ℕ) := by
  -- A genuine third missing bit leaves one power of two in the indicated range.
  let admissible (k r : ℕ) : Prop :=
    let d := 2 ^ k - 7 - r ^ 2
    d < 8 ∨ 2 ^ (k-1) ≤ d ∨ d &&& (d-1) ≠ 0 ∨ r ∈ ([7,21,45] : List ℕ)
  let row (k h a w : ℕ) : Prop :=
    let D := 2^h
    let T := 2^k
    2 * D^2 ≤ T ∧ T ≤ (4*D)^2 ∧ h+1 ≤ k ∧ a%2 = 1 ∧ a < D ∧
    (a^2+7) % (2*D) = 0 ∧ w^2 ≤ T-15 ∧ T-15 < (w+1)^2 ∧ admissible k w ∧
    ∀ t : Fin 4, admissible k (a+t.val*D) ∧ admissible k ((D-a)%D+t.val*D)
  let instAd (k r : ℕ) : Decidable (admissible k r) := by dsimp only [admissible]; infer_instance
  let instRow (k h a w : ℕ) : Decidable (row k h a w) := by dsimp only [row]; infer_instance
  -- Integer Newton iteration supplies a modular root of -7 and a square-root bracket.
  -- Each row checks the resulting congruence and inequalities directly.
  let witness (k : ℕ) : ℕ × ℕ × ℕ :=
    let h := k/2 - 1
    let D := 2^h
    let T := 2^k - 15
    let inverse := (fun z : ℕ => (z * (3 + 7*z^2) / 2) % (2*D))^[12] 1
    let root := (7*inverse) % D
    let w := (fun z : ℕ => min z ((z + T/z)/2))^[15] (2^(k/2+1))
    (h, root, w)
  let verified (k : ℕ) : Bool :=
    if k < 6 then true else
      let (h,a,w) := witness k
      decide (row k h a w)
  have eligible_root {n k j : ℕ} (hj : 3 ≤ j) (hjk : j+1 < k)
      (hs : n^2+7+2^j = 2^k) (hc : admissible k n) :
      n ∈ ([7,21,45] : List ℕ) := by
    have hh : (2:ℕ)^k-7-n^2 = 2^j := by
      rw [← hs, show n^2+7+2^j = 2^j+n^2+7 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hlo : 8 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hhi : (2:ℕ)^j < 2^(k-1) := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold admissible at hc
    dsimp only at hc
    rw [hh, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self] at hc
    rcases hc with h | h | h | h
    · omega
    · omega
    · contradiction
    · exact h
  have row_complete {n k j h a w : ℕ} (hn : Odd n) (hj : 3 ≤ j)
      (hjk : j+1 < k) (hs : n^2+7+2^j = 2^k) (check : row k h a w) :
      n ∈ ([7,21,45] : List ℕ) := by
    obtain ⟨hdlo, hdhi, hh, ha, had, hr, hw₁, hw₂, hw, ht⟩ := check
    have hf : 4 * 2^j ≤ (2 : ℕ)^k := by
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+2 ≤ k by omega)
      simpa only [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_comm 4] using hpow
    have hlo : 8 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hns : (2^h)^2 ≤ n^2 := by omega
    have hns' : 2^h ≤ n := by
      by_contra! hl
      exact (not_lt_of_ge hns) (Nat.pow_lt_pow_left hl (by decide))
    have hbound : n < 4*2^h := by
      by_contra! hl
      have he := Nat.pow_le_pow_left hl 2
      omega
    apply eligible_root hj hjk hs
    by_cases hm : j ≤ h+1
    · have he := small_missing_candidate hj hm
        (show 2^(h+1) ≤ 2*n by rw [pow_succ']; omega) hs
      have he' := Nat.eq_sqrt'.2 ⟨hw₁,hw₂⟩
      rwa [he, ← he']
    · have hroot : 2^(h+1) ∣ a^2+7 := by
        rw [pow_succ', Nat.dvd_iff_mod_eq_zero]
        exact hr
      obtain ⟨t, hT, he | he⟩ := large_missing_candidates hn
        (Nat.odd_iff.mpr ha) had hbound (by omega) hh hroot hs
      · exact he ▸ (ht ⟨t,hT⟩).1
      · exact he ▸ (ht ⟨t,hT⟩).2
  have verified_root {n k j : ℕ} (hn : Odd n) (hj : 3 ≤ j) (hjk : j+1 < k)
      (hk : 6 ≤ k) (hs : n^2+7+2^j = 2^k) (hv : verified k = true) :
      n ∈ ([7,21,45] : List ℕ) := by
    unfold verified at hv
    rw [if_neg (by omega)] at hv
    generalize wh : witness k = v at hv
    rcases v with ⟨h,a,w⟩
    exact row_complete hn hj hjk hs (of_decide_eq_true hv : row k h a w)
  -- The 128 consecutive blocks cover square lengths 1 through 4096.
  have checked_blocks (b : Fin 128) :
      (List.range' (32*b.val+1) 32).all verified = true := by
    dsimp only [verified, witness, instRow, instAd, row, admissible]
    fin_cases b <;> decide +kernel
  constructor
  · intro hz
    obtain ⟨e, he, hs⟩ := three_zero_shape hz
    let k := (Nat.digits 2 (n^2/8)).length + 3
    let j := e + 3
    have hj : 3 ≤ j := by dsimp [j]; omega
    have hjk : j+1 < k := by dsimp [j,k]; omega
    have hs' : n^2+7+2^j = 2^k := hs
    have hdiv : n^2/8 < 2^4093 := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).2
      have heq : ((2:ℕ)^2048)^2 = 2^4093 * 8 := by
        rw [← pow_mul, show 2048*2 = 4093+3 by decide, pow_add, show (2:ℕ)^3=8 by decide]
      exact (Nat.pow_lt_pow_left hn (by decide : (2:ℕ) ≠ 0)).trans_eq heq
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n^2/8)).2 hdiv
    have hk : k ≤ 4096 := by dsimp [k]; omega
    clear hn hdiv
    have hk6 : 6 ≤ k := six_le_of_shape hj hjk hs'
    have hodd : Odd n := by
      rw [Nat.odd_iff]
      by_contra h
      have heven : n^2 % 2 = 0 := by rw [Nat.pow_mod, show n%2 = 0 by omega]
      have hJ : 2 ∣ 2^j := dvd_pow_self _ (by omega)
      have hK : 2 ∣ 2^k := dvd_pow_self _ (by omega)
      omega
    have hb : (k-1)/32 < 128 := by omega
    have hm : k ∈ List.range' (32*((k-1)/32)+1) 32 := List.mem_range'_1.mpr (by omega)
    have hv := List.all_eq_true.mp (checked_blocks ⟨(k-1)/32,hb⟩) k hm
    exact verified_root hodd hj hjk hk6 hs' hv
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide

/-- Lower half of each dyadic interval. An offset with an inexpensive low block
must have more than the remaining zero budget in the explicit high block. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ K : ℕ, ∀ k ≥ K, ∀ d ≤ 2 ^ k / 2, d % 4 = 1 →
    let v := d ^ 2 % 2 ^ k
    let w := (Nat.digits 2 v).count 0 + (k - (Nat.digits 2 v).length)
    w ≤ x → x - w < (Nat.digits 2 (2 ^ k + 2 * d + d ^ 2 / 2 ^ k)).count 0

/-- Upper half, with the offset measured downward from the next power of two. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ K : ℕ, ∀ k ≥ K, ∀ d ≤ 2 ^ k / 2, d % 4 = 3 →
    let v := d ^ 2 % 2 ^ k
    let w := (Nat.digits 2 v).count 0 + (k - (Nat.digits 2 v).length)
    w ≤ x → x - w < (Nat.digits 2 (4 * (2 ^ k - d) + d ^ 2 / 2 ^ k)).count 0

theorem four_dvd_base {k : ℕ} (hk : 2 ≤ k) : 4 ∣ 2 ^ k :=
  pow_dvd_pow 2 hk

theorem above_of_target (h : OMA.R_OeisA214560_conjecture_R1.H1) : H1 := by
  intro x _
  obtain ⟨i, hi⟩ := h x
  refine ⟨max 2 i, ?_⟩
  intro k hk d _ hr
  have h4 := four_dvd_base ((le_max_left 2 i).trans hk)
  have hk' := (le_max_right 2 i).trans hk
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hv := hi (2^k+d) (by omega) (by omega)
  rw [count_square_above] at hv
  dsimp only
  omega

theorem below_of_target (h : OMA.R_OeisA214560_conjecture_R1.H1) : H2 := by
  intro x _
  obtain ⟨i, hi⟩ := h x
  refine ⟨max 2 i, ?_⟩
  intro k hk d hd hr
  have h4 := four_dvd_base ((le_max_left 2 i).trans hk)
  have hk' := (le_max_right 2 i).trans hk
  have hpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hb : d ≤ 2 ^ k := hd.trans (Nat.div_le_self _ _)
  have hv := hi (2 * 2^k-d) (by omega) (by omega)
  rw [count_square_below hb] at hv
  dsimp only
  omega

theorem main : H1 → H2 → OMA.R_OeisA214560_conjecture_R1.H1 := by
  intro h1 h2 x
  by_cases hx : 2 ≤ x
  swap
  · refine ⟨1, fun n hn _ => ?_⟩
    have hb := two_le_square_count (show 2 ≤ n by omega)
    omega
  obtain ⟨K1, h1⟩ := h1 x hx
  obtain ⟨K2, h2⟩ := h2 x hx
  let K := max 2 (max K1 K2)
  refine ⟨2 ^ K, ?_⟩
  intro n hn hr
  let k := Nat.log 2 n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hn.le
  have h4 := four_dvd_base ((le_max_left 2 (max K1 K2)).trans hk)
  have h1k := ((le_max_left K1 K2).trans (le_max_right 2 (max K1 K2))).trans hk
  have h2k := ((le_max_right K1 K2).trans (le_max_right 2 (max K1 K2))).trans hk
  have hlow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhigh : n < 2 * 2 ^ k := by
    simpa only [k, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_cases half : n - 2 ^ k ≤ 2 ^ k / 2
  · let d := n - 2^k
    have e : n = 2^k+d := by dsimp [d]; omega
    have h := h1 k h1k d half (by omega)
    dsimp only at h
    rw [e, count_square_above]
    omega
  · let d := 2*2^k-n
    have hd : d ≤ 2^k/2 := by dsimp [d]; omega
    have hb := hd.trans (Nat.div_le_self _ _)
    have e : n = 2*2^k-d := by dsimp [d]; omega
    have h := h2 k h2k d hd (by omega)
    dsimp only at h
    rw [e, count_square_below hb]
    omega

end OMA.R_OeisA214560_conjecture_R1_H1_R1
