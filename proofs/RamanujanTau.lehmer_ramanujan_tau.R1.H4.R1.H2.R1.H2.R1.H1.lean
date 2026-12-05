import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1
-- Credit: @prathameshnium.
-- `τ n ≠ 0` for every `n ≡ 690 (mod 691)` with `125000 < n ≤ 250000` (prime or not), so the mod 23
-- hypothesis is not needed. The coefficients of `X * (pentagonal series)^24` up to degree 249999
-- are computed exactly by Kronecker substitution at `X = 2^414` (one big-integer power, reduced
-- modulo `2^(414 * 250000)`), and the Lean kernel reads each coefficient off as a base-`2^414`
-- digit (decide +kernel, no native_decide). The bound `250000^23 < 2^413` makes the digits exact.

/-! Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H1. -/

namespace OMA.LehmerKron

open PowerSeries PowerSeries.WithPiTopology RamanujanTau

/-! ## The computation -/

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

/-- `e ^ 24 % B`, by squaring. -/
def pow24mod (e B : ℕ) : ℕ :=
  let e2 := e * e % B
  let e4 := e2 * e2 % B
  let e8 := e4 * e4 % B
  let e16 := e8 * e8 % B
  e16 * e8 % B

/-- The Kronecker substitution of `X = b` into `(pentagonal series) ^ 24`, truncated at degree
`N`, with every coefficient shifted by `h`, reduced modulo `b ^ (N + 1)`. -/
def RvB (N J b h : ℕ) : ℕ :=
  let t := node N b 20 0 (J + 1)
  let e := ((t.1 * ((b ^ t.2 : ℕ) : ℤ)) % ((b ^ (N + 1) : ℕ) : ℤ)).toNat
  (pow24mod e (b ^ (N + 1)) + h * ((b ^ (N + 1) - 1) / (b - 1))) % b ^ (N + 1)

/-- The `m`-th digit of `RvB` in base `2 ^ k`, shifted back. -/
def dig (N J k m : ℕ) : ℤ :=
  ((RvB N J (2 ^ k) (2 ^ (k - 1)) / (2 ^ k) ^ m % 2 ^ k : ℕ) : ℤ) - ((2 ^ (k - 1) : ℕ) : ℤ)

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

lemma coeff_pow_trunc (N m : ℕ) (hm : m ≤ N) :
    coeff m (pentagonalSeries ℤ ^ 24) =
      ((trunc (N + 1) (pentagonalSeries ℤ)) ^ 24).coeff m := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff m)
    (trunc_trunc_pow (pentagonalSeries ℤ) (N + 1) 24)
  simp only [coeff_trunc, if_pos (Nat.lt_succ_of_le hm)] at h
  rw [← h, ← Polynomial.coe_pow, Polynomial.coeff_coe]

/-! ## A coefficient bound -/

lemma abs_coeff_mul_le (N : ℕ) (f g : Polynomial ℤ) (C : ℤ)
    (hf0 : ∀ i, N < i → f.coeff i = 0) (hf1 : ∀ i, |f.coeff i| ≤ 1)
    (hg : ∀ i, |g.coeff i| ≤ C) (i : ℕ) : |(f * g).coeff i| ≤ (N + 1) * C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hg 0)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc |∑ a ∈ Finset.range (i + 1), f.coeff a * g.coeff (i - a)|
      ≤ ∑ a ∈ Finset.range (i + 1), |f.coeff a * g.coeff (i - a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.range (i + 1), (if a ≤ N then (1 : ℤ) else 0) * C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        split_ifs with h
        · exact mul_le_mul (hf1 _) (hg _) (abs_nonneg _) zero_le_one
        · rw [hf0 _ (by omega)]; simp
    _ = (∑ a ∈ Finset.range (i + 1), (if a ≤ N then (1 : ℤ) else 0)) * C := by
        rw [Finset.sum_mul]
    _ ≤ (N + 1) * C := by
        refine mul_le_mul_of_nonneg_right ?_ hC
        rw [Finset.sum_boole]
        have : ((Finset.range (i + 1)).filter (fun a => a ≤ N)) ⊆ Finset.range (N + 1) := by
          intro a ha; have := (Finset.mem_filter.1 ha).2; exact Finset.mem_range.2 (by omega)
        have := Finset.card_le_card this
        simp only [Finset.card_range] at this
        exact_mod_cast this

lemma abs_coeff_pow_le (N : ℕ) (n : ℕ) (i : ℕ) :
    |((trunc (N + 1) (pentagonalSeries ℤ)) ^ (n + 1)).coeff i| ≤ ((N : ℤ) + 1) ^ n := by
  set Q := trunc (N + 1) (pentagonalSeries ℤ)
  have hQ0 : ∀ i, N < i → Q.coeff i = 0 := fun i hi => by
    rw [coeff_trunc, if_neg (by omega)]
  have hQ1 : ∀ i, |Q.coeff i| ≤ 1 := fun i => by
    rw [coeff_trunc]; split_ifs
    · exact abs_coeff_le_one i
    · simp
  induction n generalizing i with
  | zero => simpa using hQ1 i
  | succ n ih =>
    rw [pow_succ']
    calc |(Q * Q ^ (n + 1)).coeff i| ≤ (N + 1) * ((N : ℤ) + 1) ^ n :=
          abs_coeff_mul_le N Q _ _ hQ0 hQ1 ih i
      _ = ((N : ℤ) + 1) ^ (n + 1) := by ring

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

lemma digit_extract (F : Polynomial ℤ) (N : ℕ) (h : ℤ) (hh : 0 < h)
    (hc : ∀ i ≤ N, |F.coeff i| < h) (m : ℕ) (hm : m ≤ N) :
    ((F.eval (2 * h) + ∑ i ∈ Finset.range (N + 1), h * (2 * h) ^ i) % (2 * h) ^ (N + 1)) /
      (2 * h) ^ m % (2 * h) - h = F.coeff m := by
  set b := 2 * h
  have hb : 0 < b := by omega
  set n := max (F.natDegree + 1) (N + 1)
  rw [Polynomial.eval_eq_sum_range' (n := n) (by omega)]
  rw [← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ n by omega)]
  have hdvd : b ^ (N + 1) ∣ ∑ i ∈ Finset.Ico (N + 1) n, F.coeff i * b ^ i := by
    refine Finset.dvd_sum fun i hi => ?_
    exact Dvd.dvd.mul_left (pow_dvd_pow b (Finset.mem_Ico.1 hi).1) _
  obtain ⟨T, hT⟩ := hdvd
  have hd : ∀ i < N + 1, 0 ≤ F.coeff i + h ∧ F.coeff i + h < b := by
    intro i hi
    have := abs_lt.1 (hc i (by omega))
    constructor <;> omega
  obtain ⟨g0, g1, g2⟩ := digits_aux b hb (N + 1) (fun i => F.coeff i + h) hd
  have hre : ∑ i ∈ Finset.range (N + 1), F.coeff i * b ^ i + ∑ i ∈ Finset.Ico (N + 1) n,
      F.coeff i * b ^ i + ∑ i ∈ Finset.range (N + 1), h * b ^ i =
      ∑ i ∈ Finset.range (N + 1), (F.coeff i + h) * b ^ i + b ^ (N + 1) * T := by
    rw [hT, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hre, Int.add_mul_emod_self_left, Int.emod_eq_of_lt g0 g1, g2 m (by omega)]
  ring

/-! ## The bridge -/

lemma pow24mod_eq (e B : ℕ) : pow24mod e B = e ^ 24 % B := by
  unfold pow24mod
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1
  ring

lemma RvB_eq (N J b h : ℕ) (hb : 2 ≤ b) :
    ((RvB N J b h : ℕ) : ℤ) =
      (((node N b 20 0 (J + 1)).1 * ((b ^ (node N b 20 0 (J + 1)).2 : ℕ) : ℤ)) ^ 24 +
        ∑ i ∈ Finset.range (N + 1), (h : ℤ) * (b : ℤ) ^ i) % (b : ℤ) ^ (N + 1) := by
  have hB : ((b : ℤ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show b ≠ 0 by omega))
  unfold RvB
  dsimp only
  rw [pow24mod_eq, ← Nat.geomSum_eq hb (N + 1), Finset.mul_sum]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hB), Int.emod_add_emod]
  exact ((Int.mod_modEq _ _).pow 24).add_right _

theorem tau_eq_dig (N J k : ℕ) (hk : 0 < k) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) (hbd : ((N : ℤ) + 1) ^ 23 < 2 ^ (k - 1))
    (m : ℕ) (hm : m ≤ N) : τ (m + 1) = dig N J k m := by
  have hτ : τ (m + 1) = ((trunc (N + 1) (pentagonalSeries ℤ)) ^ 24).coeff m := by
    rw [τ, OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.euler_product, coeff_succ_X_mul, coeff_pow_trunc N m hm]
  have hh : (0 : ℤ) < ((2 ^ (k - 1) : ℕ) : ℤ) := by positivity
  have hc : ∀ i ≤ N, |((trunc (N + 1) (pentagonalSeries ℤ)) ^ 24).coeff i| <
      ((2 ^ (k - 1) : ℕ) : ℤ) := fun i _ => by
    have := abs_coeff_pow_le N 23 i
    push_cast
    linarith
  have key := digit_extract _ N _ hh hc m hm
  have h2 : 2 * ((2 ^ (k - 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
    push_cast
    rw [← pow_succ']
    congr 1
    omega
  have hb2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hE : ∑ j ∈ Finset.range (J + 1), term N (2 ^ k) j =
      (node N (2 ^ k) 20 0 (J + 1)).1 * (((2 ^ k) ^ (node N (2 ^ k) 20 0 (J + 1)).2 : ℕ) : ℤ) := by
    rw [node_spec]
    simp
  rw [h2, Polynomial.eval_pow, eval_trunc, sum_reindex N J _ hJ1 hJ2, hE,
    ← RvB_eq N J (2 ^ k) (2 ^ (k - 1)) hb2] at key
  rw [hτ, ← key]
  unfold dig
  push_cast
  try rfl

/-! ## The numbers -/

/-- Every `n = 691 * (k + 180) + 690` with `k < 181` has a nonzero coefficient digit. The kernel
evaluates the Kronecker number `RvB 249999 408 (2 ^ 414) (2 ^ 413)` once (cached) and reads 181
digits off it. -/
theorem dig_ne : ∀ k < 181, dig 249999 408 414 (691 * (k + 180) + 689) ≠ 0 := by
  decide +kernel

theorem tau_ne (n : ℕ) (hlo : 125000 < n) (hhi : n ≤ 250000) (hres : n % 691 = 690) : τ n ≠ 0 := by
  have hbd : (((249999 : ℕ) : ℤ) + 1) ^ 23 < 2 ^ (414 - 1) := by
    have h : (250000 : ℕ) ^ 23 < 2 ^ 413 := by decide
    have h' : ((250000 : ℕ) : ℤ) ^ 23 < 2 ^ 413 := by exact_mod_cast h
    simpa using h'
  have h := tau_eq_dig 249999 408 414 (by norm_num) (by decide) (by decide) hbd (n - 1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  rw [h]
  have := dig_ne (n / 691 - 180) (by omega)
  rwa [show 691 * (n / 691 - 180 + 180) + 689 = n - 1 by omega] at this

end OMA.LehmerKron

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p _ hlo hhi hres _
  exact OMA.LehmerKron.tau_ne p hlo hhi hres
