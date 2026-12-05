import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H2_R1
import Mathlib

/-!
Proof of `OeisA41.noPowerPartitionNumber.R1.H2.R1.H1`: no partition number `p(k)` with `k ≤ 5000`
is a perfect cube.

All of `p(0), …, p(5000)` are computed at once, exactly, inside the kernel. From Mathlib's
generating function for partitions (`Nat.Partition.powerSeriesMk_card_restricted_eq_tprod`) and
Euler's pentagonal number theorem, `(∑ p(n) Xⁿ) * (pentagonal series) = 1`. Truncate both at
degree `N = 5000` and evaluate at `X = b = 2^10000` (Kronecker substitution): the integer
`P(b) = ∑ p(k) bᵏ` is the inverse of `E(b)` modulo `b^(N+1)`. A candidate inverse is found by
Newton iteration and checked by one multiplication. Since `p(n) ≤ C(2n-1, n) < b` (partitions
inject into `(Icc 1 n).finsuppAntidiag n`), its base-`b` digits are exactly the `p(k)`. Each
digit is then shown not to be a cube by an integer cube root `s` with `s³ ≤ d < (s+1)³`,
`s³ ≠ d`. All arithmetic is `Nat`/`Int` arithmetic on big numbers, which the kernel evaluates
with GMP (`decide +kernel`, no `native_decide`).
-/

-- Credit: @prathameshnium

namespace OMA.OeisA41_R1_H2_R1_H1

open PowerSeries PowerSeries.WithPiTopology

/-- `(-1)^j`. -/
def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/-! ## Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/-! ## The pentagonal series, truncated and evaluated -/

lemma neg_one_pow_eq_sgn (j : ℕ) : (-1 : ℤ) ^ j = sgn j := by
  unfold sgn
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [neg_one_pow_eq_sgn, negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [neg_one_pow_eq_sgn, negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

lemma eval_trunc (N : ℕ) (x : ℤ) :
    (trunc (N + 1) (pentagonalSeries ℤ)).eval x =
      ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-! ## Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/-! ## The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (Nat.partitionNumber n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [Nat.partitionNumber, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

/-- A crude bound: a partition is determined by its part counts. -/
lemma pn_le (n : ℕ) : Nat.partitionNumber n ≤ 2 ^ (n + n - 1) := by
  have h1 : Nat.partitionNumber n = (Finset.univ : Finset n.Partition).card := by
    simp [Nat.partitionNumber]
  have h2 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset n.Partition))
    (t := (Finset.Icc 1 n).finsuppAntidiag n) Nat.Partition.toFinsuppAntidiag
    (fun p _ => Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    ((Nat.Partition.toFinsuppAntidiag_injective n).injOn)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.card_Icc, Nat.add_sub_cancel] at h2
  rw [h1]
  exact h2.trans (Nat.choose_le_two_pow _ _)

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (Nat.partitionNumber i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

/-! ## The computation -/

/-- Newton iteration for an inverse modulo `b ^ m`, doubling `m` up to `N + 1`. -/
def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

/-- The number of 64-bit words of `d`. -/
def words : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, d => if d = 0 then 0 else words f (d / 2 ^ 64) + 1

/-- Newton's method for the integer cube root, from above. -/
def nwt (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x =>
    if (2 * x + d / (x * x)) / 3 < x then nwt d f ((2 * x + d / (x * x)) / 3) else x

/-- A candidate integer cube root. Its correctness is checked, not proved. -/
def icb (d : ℕ) : ℕ := nwt d 200 (2 ^ (22 * words 200 d))

/-- `d` is at most `1`, or `s` brackets the cube root of `d` strictly. -/
def okS (d s : ℕ) : Bool :=
  decide (d ≤ 1) || (decide (s ^ 3 ≤ d) && decide (d < (s + 1) ^ 3) && !decide (s ^ 3 = d))

/-- `d` is not the cube of a number `> 1`. -/
def okSq (d : ℕ) : Bool := okS d (icb d)

/-- Check `okSq` on the base-`b` digits `0, …, len - 1` of `y`, splitting in halves. -/
def chk (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, len, y =>
    if len ≤ 1 then okSq (y % b)
    else chk b f (len / 2) (y % b ^ (len / 2)) && chk b f (len - len / 2) (y / b ^ (len / 2))

/-- The degree. -/
def N0 : ℕ := 5000

/-- The number of pentagonal index pairs below the degree. -/
def J0 : ℕ := 57

/-- The base of the substitution. -/
def bb : ℕ := 2 ^ 10000

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

/-- The inverse of `E(bb)` modulo `BB`. -/
def xinv : ℤ := newt Ev bb N0 13 1 1

/-- Everything the kernel checks. -/
def cert : Bool :=
  decide (0 ≤ xinv) && decide (xinv < BB) && decide (Ev * xinv % BB = 1) &&
    chk bb 20 (N0 + 1) xinv.toNat

theorem cert_true : cert = true := by
  decide +kernel

/-! ## Correctness of the checks -/

lemma okS_spec (d s : ℕ) (h : okS d s = true) : ¬ ∃ c, 1 < c ∧ c ^ 3 = d := by
  rintro ⟨c, hc, rfl⟩
  simp only [okS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · have : 2 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
    omega
  · have hs : s ≤ c := by
      by_contra hlt
      push_neg at hlt
      have := Nat.pow_lt_pow_left hlt (by norm_num : (3 : ℕ) ≠ 0)
      omega
    have hs' : c ≤ s := by
      by_contra hlt
      push_neg at hlt
      have := Nat.pow_le_pow_left (show s + 1 ≤ c by omega) 3
      omega
    exact h3 (by rw [show s = c by omega])

lemma mod_pow_digit (b y h m : ℕ) (hm : m < h) : y % b ^ h / b ^ m % b = y / b ^ m % b := by
  have e : b ^ h = b ^ m * b ^ (h - m) := by rw [← pow_add, Nat.add_sub_of_le hm.le]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]

lemma chk_spec (b : ℕ) : ∀ f len y, chk b f len y = true →
    ∀ m < len, okSq (y / b ^ m % b) = true := by
  intro f
  induction f with
  | zero => intro len y h; simp [chk] at h
  | succ f ih =>
    intro len y h m hm
    simp only [chk] at h
    split_ifs at h with hl
    · obtain rfl : m = 0 := by omega
      simpa using h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hmh : m < len / 2
      · have := ih _ _ h1 m hmh
        rwa [mod_pow_digit b y (len / 2) m hmh] at this
      · have := ih _ _ h2 (m - len / 2) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega)] at this

/-! ## The bridge -/

lemma bb_pos : 1 < bb := Nat.one_lt_two_pow (by norm_num)

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h

theorem no_cube (k : ℕ) (hk : k ≤ 5000) :
    ¬ ∃ c : ℕ, 1 < c ∧ c ^ 3 = Nat.partitionNumber k := by
  have hc := cert_true
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
  set xn := xinv.toNat with hxn
  have hx : (xn : ℤ) = xinv := Int.toNat_of_nonneg h0
  have hb : (0 : ℤ) < bb := by exact_mod_cast (show 0 < bb by have := bb_pos; omega)
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB, Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  -- the digits of `P(bb)` are the partition numbers
  have hd : ∀ i < N0 + 1,
      0 ≤ (Nat.partitionNumber i : ℤ) ∧ (Nat.partitionNumber i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : 2 ^ (i + i - 1) < bb := by
      unfold bb
      exact Nat.pow_lt_pow_right (by norm_num) (by simp only [N0] at hi; omega)
    exact_mod_cast (pn_le i).trans_lt hlt
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (bb : ℤ) hb (N0 + 1) (fun i => (Nat.partitionNumber i : ℤ)) hd
  set Pb := ∑ i ∈ Finset.range (N0 + 1), (Nat.partitionNumber i : ℤ) * (bb : ℤ) ^ i with hPb
  -- `P(bb) * E(bb) ≡ 1` and `E(bb) * xinv ≡ 1`, so `P(bb) ≡ xinv`
  have e1 : Pb * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB, Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2, Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : Pb ≡ xinv [ZMOD BB] := by
    calc Pb = Pb * 1 := (mul_one _).symm
      _ ≡ Pb * (Ev * xinv) [ZMOD BB] := (e2.mul_left Pb).symm
      _ = (Pb * Ev) * xinv := by ring
      _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
      _ = xinv := one_mul _
  have hPx : Pb = xinv := by
    have h := e3
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt g0 (hBB ▸ g1), Int.emod_eq_of_lt h0 h1] at h
  -- read off digit `k`
  have hk' : k < N0 + 1 := by simp only [N0]; omega
  have hdig := g2 k hk'
  rw [hPx, ← hx] at hdig
  have hnat : Nat.partitionNumber k = xn / bb ^ k % bb := by
    have : ((xn / bb ^ k % bb : ℕ) : ℤ) = (Nat.partitionNumber k : ℤ) := by
      push_cast
      exact hdig
    exact_mod_cast this.symm
  have hok := chk_spec bb 20 (N0 + 1) xn h3 k hk'
  rw [← hnat] at hok
  exact okS_spec _ _ hok

end OMA.OeisA41_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R1.H1 := by
  intro k hk
  exact OMA.OeisA41_R1_H2_R1_H1.no_cube k hk
