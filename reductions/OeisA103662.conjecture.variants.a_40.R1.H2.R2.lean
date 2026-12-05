import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
A sparse search for zeroless fortieth powers. In the base decade starting at
10^j the power has only 40 possible decimal lengths. Its leading j+1 digits
determine the base once the length is fixed. Taking the integer fortieth root
of the upper endpoint of the prefix interval recovers that base. Consequently
there are at most 40 times 9^(j+1) candidates per decade, even before using
the restrictions on the base or testing the omitted digits.
-/

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2

private theorem encode_digits {l : List ℕ} {n : ℕ} (length_eq : l.length = n)
    (digits : ∀ a ∈ l, 1 ≤ a ∧ a < 10) :
    ∃ w : Fin n → Fin 9, List.ofFn (fun i => (w i).val + 1) = l := by
  subst n
  have valid (i : Fin l.length) : 1 ≤ l[i.val] ∧ l[i.val] < 10 :=
    digits _ (List.getElem_mem i.isLt)
  let w (i : Fin l.length) : Fin 9 := ⟨l[i.val] - 1, by have := valid i; omega⟩
  refine ⟨w, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    simp only [List.getElem_ofFn]
    change l[i] - 1 + 1 = l[i]
    exact Nat.sub_add_cancel (valid ⟨i, hright⟩).1

private theorem root_from_prefix {b j d q : ℕ} (base_hi : b < 10 ^ (j + 1))
    (power_lo : 10 ^ j * 10 ^ d ≤ b ^ 40) (prefix_eq : b ^ 40 / 10 ^ d = q) :
    Nat.nthRoot 40 ((q + 1) * 10 ^ d - 1) = b := by
  have width_pos : 0 < 10 ^ d := by positivity
  have base_bound : b ≤ 10 ^ j * 10 := by simpa only [pow_succ] using base_hi.le
  have scale : 10 ^ j * 10 ^ d ≤ 10 ^ j * (10 * b ^ 39) := calc
    _ ≤ b ^ 40 := power_lo
    _ = b * b ^ 39 := by ring
    _ ≤ (10 ^ j * 10) * b ^ 39 := Nat.mul_le_mul_right _ base_bound
    _ = _ := by ac_rfl
  have width_le : 10 ^ d ≤ 10 * b ^ 39 := Nat.le_of_mul_le_mul_left scale (by positivity)
  have bern := pow_add_mul_le_add_pow (a := b) (b := 1) (Nat.zero_le _) (Nat.zero_le _) 40
  norm_num at bern
  have gap : b ^ 40 + 10 ^ d ≤ (b + 1) ^ 40 := by omega
  have lo : q * 10 ^ d ≤ b ^ 40 := by rw [← prefix_eq]; exact Nat.div_mul_le_self _ _
  have hi : b ^ 40 < (q + 1) * 10 ^ d := (Nat.div_lt_iff_lt_mul width_pos).mp (by omega)
  rw [Nat.add_mul, one_mul] at hi ⊢
  apply Nat.nthRoot_eq_of_le_of_lt <;> omega

/-- The power length and its first j+1 digits give an explicit sparse cover. -/
def H1 : Prop :=
  ∀ j b : ℕ, 10 ^ j ≤ b → b < 10 ^ (j + 1) → 0 ∉ Nat.digits 10 (b ^ 40) →
    ∃ (e : Fin 40) (w : Fin (j + 1) → Fin 9),
      let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val + 1)
      let W := 10 ^ (39 * j + e.val)
      10 ^ j ≤ q ∧ b ^ 40 / W = q ∧ Nat.nthRoot 40 ((q + 1) * W - 1) = b

theorem prefix_cover : H1 := by
  intro j b base_lo base_hi no_zero
  let n := b ^ 40
  let L := Nat.log 10 n
  have bpos : 0 < b := lt_of_lt_of_le (by positivity : 0 < 10 ^ j) base_lo
  have npos : n ≠ 0 := pow_ne_zero _ bpos.ne'
  have low_exp : 40 * j ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 10)
    simpa only [← pow_mul, Nat.mul_comm j 40] using Nat.pow_le_pow_left base_lo 40
  have high_exp : L < 40 * (j + 1) := by
    apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) npos).mpr
    simpa only [← pow_mul, Nat.mul_comm (j + 1) 40] using
      Nat.pow_lt_pow_left base_hi (by decide : 40 ≠ 0)
  let e : Fin 40 := ⟨L - 40 * j, by omega⟩
  let d := 39 * j + e.val
  have exponent_eq : j + d = L := by dsimp [d, e]; omega
  have large : 10 ^ j * 10 ^ d ≤ n := by
    rw [← pow_add, exponent_eq]
    exact Nat.pow_log_le_self 10 npos
  have len : ((Nat.digits 10 n).drop d).length = j + 1 := by
    rw [List.length_drop, Nat.length_digits 10 n (by decide) npos]
    change L + 1 - d = j + 1
    omega
  obtain ⟨w, word_eq⟩ := encode_digits len (by
    intro a ha
    have mem := List.mem_of_mem_drop ha
    have nz : a ≠ 0 := by rintro rfl; exact no_zero mem
    exact ⟨by omega, Nat.digits_lt_base (by decide) mem⟩)
  let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val + 1)
  have prefix_eq : n / 10 ^ d = q := by
    dsimp only [q]
    rw [word_eq]
    exact Nat.self_div_pow_eq_ofDigits_drop d n (by decide)
  have bound : 10 ^ j ≤ q := by
    rw [← prefix_eq]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ d)).mpr large
  exact ⟨e, w, bound, prefix_eq, root_from_prefix base_hi large prefix_eq⟩

/-- Count all surviving bases, including ones outside the arithmetic class of
the assigned problem. The finite search runs over 40 lengths and j+1 digits
from a nine-element alphabet. -/
theorem decade_count (j : ℕ) :
    ((Finset.Ico (10 ^ j) (10 ^ (j + 1))).filter
      (fun b : ℕ => 0 ∉ Nat.digits 10 (b ^ 40))).card ≤ 40 * 9 ^ (j + 1) := by
  classical
  let root (p : Fin 40 × (Fin (j + 1) → Fin 9)) : ℕ :=
    let q := Nat.ofDigits 10 (List.ofFn fun i => (p.2 i).val + 1)
    Nat.nthRoot 40 ((q + 1) * 10 ^ (39 * j + p.1.val) - 1)
  have sub : ((Finset.Ico (10 ^ j) (10 ^ (j + 1))).filter
      (fun b : ℕ => 0 ∉ Nat.digits 10 (b ^ 40))) ⊆ Finset.univ.image root := by
    intro b hb
    obtain ⟨interval, nz⟩ := Finset.mem_filter.mp hb
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp interval
    obtain ⟨e, w, _, _, eq⟩ := prefix_cover j b lo hi nz
    exact Finset.mem_image.mpr ⟨(e, w), Finset.mem_univ _, eq⟩
  apply (Finset.card_le_card sub).trans
  exact Finset.card_image_le.trans (by simp)

/-- Summing the decade estimates gives a power saving at every decimal scale. -/
theorem count_below_decade (j : ℕ) :
    ((Finset.range (10 ^ j)).filter (fun b : ℕ => 0 ∉ Nat.digits 10 (b ^ 40))).card + 44
      ≤ 45 * 9 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    let ok (b : ℕ) := 0 ∉ Nat.digits 10 (b ^ 40)
    have sub : (Finset.range (10 ^ (j + 1))).filter ok ⊆
        (Finset.range (10 ^ j)).filter ok ∪ (Finset.Ico (10 ^ j) (10 ^ (j + 1))).filter ok := by
      intro b hb
      obtain ⟨hb, good⟩ := Finset.mem_filter.mp hb
      by_cases small : b < 10 ^ j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small, good⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt small, Finset.mem_range.mp hb⟩, good⟩)
    have total := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    dsimp only [ok] at total
    have increment := decade_count j
    rw [pow_succ 9 j] at increment ⊢
    omega

/-- The bases with a zeroless fortieth power have natural density zero. -/
theorem density_zero : {b : ℕ | 0 ∉ Nat.digits 10 (b ^ 40)}.HasDensity 0 := by
  let S := {b : ℕ | 0 ∉ Nat.digits 10 (b ^ 40)}
  let C (n : ℕ) := ((Finset.range n).filter (fun b : ℕ => 0 ∉ Nat.digits 10 (b ^ 40))).card
  have count_eq (n : ℕ) : (S ∩ Set.Iio n).ncard = C n := by
    have eq : S ∩ Set.Iio n = ↑((Finset.range n).filter
        (fun b : ℕ => 0 ∉ Nat.digits 10 (b ^ 40))) := by
      ext b
      simp [S, and_comm]
    exact eq ▸ Set.ncard_coe_finset _
  change S.HasDensity 0
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Nat.ncard_Iio, count_eq]
  have log_grows : Filter.Tendsto (Nat.log 10) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [Filter.eventually_ge_atTop ((10 : ℕ) ^ k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have geom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 : ℝ) / 10 < 1)).comp log_grows
  have limit : Filter.Tendsto (fun n : ℕ => (405 : ℝ) * (9 / 10 : ℝ) ^ Nat.log 10 n)
      Filter.atTop (nhds 0) := by simpa [Function.comp_def] using geom.const_mul 405
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) _ limit
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  let j := Nat.log 10 n
  have small : n ≤ 10 ^ (j + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have sub : C n ≤ C (10 ^ (j + 1)) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono small))
  have bound : C n ≤ 45 * 9 ^ (j + 1) := by
    have cap := count_below_decade (j + 1)
    change C (10 ^ (j + 1)) + 44 ≤ _ at cap
    omega
  have numerator : (C n : ℝ) ≤ 45 * (9 : ℝ) ^ (j + 1) := by exact_mod_cast bound
  have denominator : (10 : ℝ) ^ j ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 10 (by omega : n ≠ 0)
  calc
    (C n : ℝ) / n ≤ (45 * (9 : ℝ) ^ (j + 1)) / 10 ^ j :=
      div_le_div₀ (by positivity) numerator (by positivity) denominator
    _ = 405 * (9 / 10 : ℝ) ^ j := by rw [pow_succ, div_pow]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- Direct finite certificate for all nontrivial bases below one thousand. -/
theorem below_thousand (b : Fin 1000) (lo : 2 ≤ b.val) :
    0 ∈ Nat.digits 10 (b.val ^ 40) := by
  revert lo b
  decide +kernel

private theorem not_pure {k m : ℕ} (hm : 1 < m) (odd : ¬2 ∣ m) (a : ℕ) :
    2 ^ k * m ≠ 2 ^ a := by
  intro eq
  have divides : m ∣ 2 ^ a := eq ▸ dvd_mul_left m (2 ^ k)
  obtain ⟨t, _, eqt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
  cases t with
  | zero => simp_all
  | succ t => exact odd (eqt ▸ dvd_pow_self 2 (by omega))

/-- Only the omitted low digits need to be tested at an occupied prefix slot.
The three numerical conditions select the even, non-pure-power bases coprime
to five. The entire assertion at each fixed j is finite. -/
def H2 : Prop :=
  ∀ (j : ℕ) (e : Fin 40) (w : Fin (j + 1) → Fin 9), 3 ≤ j →
    let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val + 1)
    let d := 39 * j + e.val
    let b := Nat.nthRoot 40 ((q + 1) * 10 ^ d - 1)
    b % 2 = 0 → b % 5 ≠ 0 → b ≠ 2 ^ Nat.log 2 b → q * 10 ^ d ≤ b ^ 40 →
      ∃ i < d, b ^ 40 / 10 ^ i % 10 = 0

theorem main : H1 → H2 → OMA.R_OeisA103662_conjecture_variants_a_40_R1.H2 := by
  intro cover tail k m hk hm odd five
  let b := 2 ^ k * m
  have bpos : 0 < b := by dsimp only [b]; positivity
  let j := Nat.log 10 b
  by_contra no_zero
  have jbig : 3 ≤ j := by
    by_contra! small
    have below : b < 1000 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) bpos.ne').mp small
    have two : 2 ≤ b := (show 2 ≤ m by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact no_zero (below_thousand ⟨b, below⟩ two)
  obtain ⟨e, w, qb, prefix_eq, root_eq⟩ :=
    cover j b (Nat.pow_log_le_self 10 bpos.ne') (Nat.lt_pow_succ_log_self (by decide) b) no_zero
  let q := Nat.ofDigits 10 (List.ofFn fun i => (w i).val + 1)
  let d := 39 * j + e.val
  change Nat.nthRoot 40 ((q + 1) * 10 ^ d - 1) = b at root_eq
  change b ^ 40 / 10 ^ d = q at prefix_eq
  have tail_test := tail j e w jbig
  dsimp only at tail_test
  rw [root_eq] at tail_test
  have even_b : b % 2 = 0 := Nat.mod_eq_zero_of_dvd
    ((dvd_pow_self 2 (by omega : k ≠ 0)).trans (dvd_mul_right _ _))
  have five_b : b % 5 ≠ 0 := by
    intro hz
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp (Nat.dvd_of_mod_eq_zero hz) with h | h
    · exact (by decide : ¬5 ∣ 2) ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5)) h)
    · exact five h
  have qlo : q * 10 ^ d ≤ b ^ 40 := by rw [← prefix_eq]; exact Nat.div_mul_le_self _ _
  obtain ⟨i, hi, digit⟩ := tail_test even_b five_b (not_pure hm odd _) qlo
  apply no_zero
  apply OMA.R_OeisA103662_conjecture_variants_a_40_R1.zero_mem_digits_of_div_mod_zero _ digit
  apply Nat.div_pos _ (by positivity)
  have qpos : 1 ≤ q := (by positivity : 0 < 10 ^ j).trans_le qb
  calc
    10 ^ i ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hi.le
    _ ≤ q * 10 ^ d := by simpa only [one_mul] using Nat.mul_le_mul_right (10 ^ d) qpos
    _ ≤ b ^ 40 := qlo

private theorem zero_before_prefix {n d : ℕ} (bad : 0 ∈ Nat.digits 10 n)
    (good : 0 ∉ Nat.digits 10 (n / 10 ^ d)) : ∃ i < d, n / 10 ^ i % 10 = 0 := by
  induction d generalizing n with
  | zero => simp_all
  | succ d ih =>
    have nz : n ≠ 0 := by rintro rfl; simp at bad
    rw [Nat.digits_eq_cons_digits_div (by decide) nz, List.mem_cons] at bad
    rcases bad with unit | rest
    · exact ⟨0, by omega, by simpa [eq_comm] using unit⟩
    · have cut (i : ℕ) : n / 10 / 10 ^ i = n / 10 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      obtain ⟨i, hi, digit⟩ := ih rest (by rwa [cut])
      exact ⟨i + 1, by omega, by rwa [← cut]⟩

/-- The finite suffix assertions together are equivalent to the original
step. In an occupied interval the encoded leading digits cannot supply zero. -/
theorem suffix_iff_original : H2 ↔ OMA.R_OeisA103662_conjecture_variants_a_40_R1.H2 := by
  refine ⟨main prefix_cover, ?_⟩
  intro original j e w _
  let L := List.ofFn fun i => (w i).val + 1
  let q := Nat.ofDigits 10 L
  let d := 39 * j + e.val
  let W := 10 ^ d
  let b := Nat.nthRoot 40 ((q + 1) * W - 1)
  change b % 2 = 0 → b % 5 ≠ 0 → b ≠ 2 ^ Nat.log 2 b → q * W ≤ b ^ 40 →
    ∃ i < d, b ^ 40 / 10 ^ i % 10 = 0
  intro even_b five_b not_pure_b occupied
  have valid (a : ℕ) (ha : a ∈ L) : 1 ≤ a ∧ a < 10 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have := (w i).isLt
    omega
  have digits_q : Nat.digits 10 q = L := by
    apply Nat.digits_ofDigits 10 (by decide) L (fun a h => (valid a h).2)
    intro h
    have ht := (valid _ (List.getLast_mem h)).1
    omega
  have good : 0 ∉ Nat.digits 10 q := by rw [digits_q]; exact fun h => (by have := valid 0 h; omega)
  have pos : 0 < b := by
    change b % 5 ≠ 0 at five_b
    by_contra! h
    have hb : b = 0 := by omega
    simp [hb] at five_b
  obtain ⟨k, m, hk, hm, odd, five, factor⟩ :=
    OMA.R_OeisA103662_conjecture_variants_a_40_R1.exists_two_adic_split b pos
      (Nat.dvd_of_mod_eq_zero even_b) (fun h => five_b (Nat.mod_eq_zero_of_dvd h))
  have large_m : 1 < m := by
    by_contra! h
    have m_one : m = 1 := by omega
    have pure : b = 2 ^ k := by simpa only [m_one, mul_one] using factor
    change b ≠ 2 ^ Nat.log 2 b at not_pure_b
    rw [pure, Nat.log_pow (by decide : 1 < 2)] at not_pure_b
    exact not_pure_b rfl
  have bad : 0 ∈ Nat.digits 10 (b ^ 40) := factor ▸ original k m hk large_m odd five
  have wpos : 0 < W := by dsimp only [W]; positivity
  have upper : b ^ 40 ≤ (q + 1) * W - 1 := Nat.pow_nthRoot_le (.inl (by decide : 40 ≠ 0))
  have top_pos : 0 < (q + 1) * W := Nat.mul_pos (by omega) wpos
  have bound : b ^ 40 < (q + 1) * W := by omega
  have eq : b ^ 40 / W = q := by
    have h₁ := (Nat.le_div_iff_mul_le wpos).mpr occupied
    have h₂ := (Nat.div_lt_iff_lt_mul wpos).mpr bound
    omega
  exact zero_before_prefix bad (by rwa [show b ^ 40 / 10 ^ d = q from eq])

end OMA.R_OeisA103662_conjecture_variants_a_40_R1_H2_R2
