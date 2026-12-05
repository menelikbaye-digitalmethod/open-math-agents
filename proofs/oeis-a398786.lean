import OMAStatements.S_oeis_a398786

open OMA.S_oeis_a398786
open Finset
open scoped BigOperators

namespace A398786Proof

/-- The number of divisors available to the division branch, before testing coprimality. -/
def D (j : ℕ) : ℕ := j.divisors.card - 1

/-- The weighted branching bound at step j. -/
noncomputable def branch (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 4 ≤ j then (5 / 6 : ℝ) * D j else (D j : ℝ) + 4

private def w (x : ℕ) : ℝ := if x % 2 = 0 then 1 else 4

private theorem one_le_w (x : ℕ) : 1 ≤ w x := by unfold w; split <;> norm_num
private theorem w_nonneg (x : ℕ) : 0 ≤ w x := le_trans zero_le_one (one_le_w x)
private theorem w_le_four (x : ℕ) : w x ≤ 4 := by unfold w; split <;> norm_num

theorem D_pos {j : ℕ} (hj : 2 ≤ j) : 0 < D j := by
  have hn : j ≠ 0 := by omega
  have hm : j ∈ j.divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self j hn⟩
  have hcard := Finset.card_pos.mpr ⟨j, hm⟩
  simpa only [D, Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hn)] using hcard

private theorem branch_nonneg (j : ℕ) : 0 ≤ branch j := by
  unfold branch
  split <;> positivity

private def pre (j y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (j * y + y)).filter fun x => step j x = y

private def divisionCandidates (j y : ℕ) : Finset ℕ :=
  (j.divisors.erase 1).filter fun d => y % 2 = 0 → (j / d) % 2 = 1

private def addition (j y : ℕ) : Finset ℕ :=
  if j < y ∧ Nat.gcd j (y - j) = 1 then {y - j} else ∅

private theorem mem_pre_of_step {j x y : ℕ} (hj : 1 ≤ j) (hx : 0 < x) (h : step j x = y) :
    x ∈ pre j y := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hx, ?_⟩, h⟩
  unfold step at h
  split at h
  · omega
  · let d := Nat.gcd j x
    have hd : d ∣ x := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.gcd_dvd_left _ _
    have he : y * d = x := by rw [← h]; exact Nat.div_mul_cancel hd
    have hle : d ≤ j := Nat.le_of_dvd (by omega) hdj
    calc
      x = y * d := he.symm
      _ ≤ y * j := Nat.mul_le_mul_left y hle
      _ = j * y := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _

private theorem candidate_cover {j y : ℕ} (hj : 2 ≤ j) :
    pre j y ⊆ (divisionCandidates j y).image (· * y) ∪ addition j y := by
  intro x hx
  obtain ⟨hxrange, h⟩ := Finset.mem_filter.mp hx
  have hxp : 0 < x := (Finset.mem_Icc.mp hxrange).1
  unfold step at h
  split at h
  next hg =>
    apply Finset.mem_union_right
    have he : y - j = x := by omega
    simp [addition, show j < y by omega, he, hg]
  next hg =>
    apply Finset.mem_union_left
    let d := Nat.gcd j x
    have hd : d ∣ x := Nat.gcd_dvd_right _ _
    have hdj : d ∣ j := Nat.gcd_dvd_left _ _
    have he : d * y = x := by rw [← h, Nat.mul_comm d]; exact Nat.div_mul_cancel hd
    have hjd : d * (j / d) = j := by
      rw [Nat.mul_comm d]
      exact Nat.div_mul_cancel hdj
    have hdp : 0 < d := Nat.gcd_pos_of_pos_right j hxp
    have hcop : Nat.gcd (j / d) y = 1 := by
      have hmul := Nat.gcd_mul_left d (j / d) y
      rw [hjd, he] at hmul
      have h' : d * 1 = d * Nat.gcd (j / d) y := by simpa [d] using hmul
      exact (Nat.eq_of_mul_eq_mul_left hdp h').symm
    refine Finset.mem_image.mpr ⟨d, ?_, he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hg, Nat.mem_divisors.mpr ⟨hdj, by omega⟩⟩, ?_⟩
    intro hy
    have hn : ¬ 2 ∣ j / d := by
      intro hdiv
      have h₂ : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
      have he₂ := Nat.dvd_gcd hdiv h₂
      rw [hcop] at he₂
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    omega

private theorem addition_weight_le (j y : ℕ) : (∑ x ∈ addition j y, w x) ≤ 4 := by
  unfold addition
  split
  · simpa using w_le_four (y - j)
  · simp

private theorem addition_empty_of_even {j y : ℕ} (hj : j % 2 = 0) (hy : y % 2 = 0) :
    addition j y = ∅ := by
  unfold addition
  split
  next h =>
    have hp : (y - j) % 2 = 0 := by omega
    have hd := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hj) (Nat.dvd_iff_mod_eq_zero.mpr hp)
    rw [h.2] at hd
    omega
  · rfl

private theorem w_mul_le (d y : ℕ) : w (d * y) ≤ w y := by
  by_cases hy : y % 2 = 0
  · have hd : (d * y) % 2 = 0 := by rw [Nat.mul_mod, hy]; simp
    simp [w, hd, hy]
  · simpa [w, hy] using w_le_four (d * y)

private theorem pre_weight_le_candidates {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤
      (∑ d ∈ divisionCandidates j y, w (d * y)) + ∑ x ∈ addition j y, w x := by
  calc
    _ ≤ ∑ x ∈ (divisionCandidates j y).image (· * y) ∪ addition j y, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg (candidate_cover hj) fun x _ _ => w_nonneg x
    _ ≤ (∑ x ∈ (divisionCandidates j y).image (· * y), w x) + ∑ x ∈ addition j y, w x := by
      have h := Finset.sum_union_inter (s₁ := (divisionCandidates j y).image (· * y))
        (s₂ := addition j y) (f := w)
      have hnon : 0 ≤ ∑ x ∈ (divisionCandidates j y).image (· * y) ∩ addition j y, w x :=
        Finset.sum_nonneg fun x _ => w_nonneg x
      linarith
    _ ≤ _ := add_le_add (Finset.sum_image_le_of_nonneg fun x _ => w_nonneg x) le_rfl

private theorem universal_weight {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ ((D j : ℝ) + 4) * w y := by
  have hc : (divisionCandidates j y).card ≤ D j := by
    unfold divisionCandidates D
    rw [← Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr (by omega : j ≠ 0))]
    exact Finset.card_filter_le _ _
  have hdiv : (∑ d ∈ divisionCandidates j y, w (d * y)) ≤ (D j : ℝ) * w y := by
    calc
      _ ≤ ∑ _d ∈ divisionCandidates j y, w y :=
        Finset.sum_le_sum fun _ _ => w_mul_le _ _
      _ = ((divisionCandidates j y).card : ℝ) * w y := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (w_nonneg y)
  have hadd : (∑ x ∈ addition j y, w x) ≤ 4 * w y :=
    (addition_weight_le j y).trans (by linarith [one_le_w y])
  calc
    _ ≤ _ := pre_weight_le_candidates hj
    _ ≤ (D j : ℝ) * w y + 4 * w y := add_le_add hdiv hadd
    _ = _ := by ring

private def oddDiv (j : ℕ) : Finset ℕ := j.divisors.filter fun d => d % 2 = 1
private def evenDiv (j : ℕ) : Finset ℕ := j.divisors.filter fun d => d % 2 = 0

private theorem divisor_card_split (j : ℕ) : (oddDiv j).card + (evenDiv j).card = j.divisors.card := by
  have he : j.divisors.filter (fun d => ¬ d % 2 = 1) = evenDiv j := by
    ext d
    have he : (¬ d % 2 = 1) ↔ d % 2 = 0 := by omega
    simp only [evenDiv, Finset.mem_filter, he]
  rw [← he]
  exact Finset.card_filter_add_card_filter_not _

private theorem even_card_ge_odd {j : ℕ} (hj : j % 2 = 0) :
    (oddDiv j).card ≤ (evenDiv j).card := by
  apply Finset.card_le_card_of_injOn (fun d => 2 * d)
  · intro d hd
    obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hd
    have hcop : Nat.Coprime 2 d :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hj) (Nat.dvd_of_mem_divisors hm)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_zero_of_mem_divisors hm⟩,
        by change (2 * d) % 2 = 0; omega⟩
  · intro a _ b _ hab
    change 2 * a = 2 * b at hab
    omega

private theorem even_card_ge_two {j : ℕ} (hj : j % 2 = 0) (hl : 4 ≤ j) :
    2 ≤ (evenDiv j).card := by
  have h₂ : 2 ∈ evenDiv j := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr hj, by omega⟩, by decide⟩
  have hjm : j ∈ evenDiv j := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors_self j (by omega), hj⟩
  exact (Finset.one_lt_card.mpr ⟨2, h₂, j, hjm, by omega⟩)

private theorem odd_card_pos {j : ℕ} (hj : j ≠ 0) : 0 < (oddDiv j).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hj, by decide⟩⟩

private theorem division_even_bound {j y : ℕ} (hy : y % 2 = 0) :
    (divisionCandidates j y).card ≤ (oddDiv j).card := by
  apply Finset.card_le_card_of_injOn (fun d => j / d)
  · intro d hd
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp hd
    have hmem := Finset.mem_of_mem_erase hm
    have hdiv := Nat.dvd_of_mem_divisors hmem
    have hdv : j / d ∣ j := ⟨d, (Nat.div_mul_cancel hdiv).symm⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, Nat.ne_zero_of_mem_divisors hmem⟩, h hy⟩
  · intro a ha b hb he
    have ha' := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1
    have haD := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha')
    have hbD := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb')
    change j / a = j / b at he
    rw [← he] at hbD
    have hz : 0 < j / a := Nat.div_pos (Nat.divisor_le ha') (Nat.pos_of_mem_divisors ha')
    exact Nat.eq_of_mul_eq_mul_left hz (haD.trans hbD.symm)

private theorem division_odd_weight {j y : ℕ} (hj : j ≠ 0) (hy : y % 2 ≠ 0) :
    (∑ d ∈ divisionCandidates j y, w (d * y)) =
      4 * ((oddDiv j).card - 1 : ℕ) + (evenDiv j).card := by
  have hy₁ : y % 2 = 1 := by omega
  have hp : divisionCandidates j y = j.divisors.erase 1 := by
    unfold divisionCandidates
    apply Finset.filter_true_of_mem
    simp [hy]
  have hw : ∀ d, w (d * y) = w d := by
    intro d
    have he : (d * y) % 2 = d % 2 := by rw [Nat.mul_mod, hy₁, mul_one, Nat.mod_mod]
    simp only [w, he]
  have hEq : (oddDiv j).card - 1 = ((oddDiv j).erase 1).card := by
    rw [Finset.card_erase_of_mem]
    exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hj, by decide⟩
  have hO : (j.divisors.erase 1).filter (fun d => d % 2 = 1) = (oddDiv j).erase 1 := by
    ext d
    simp [oddDiv, and_left_comm, and_assoc]
  have hE : (j.divisors.erase 1).filter (fun d => ¬ d % 2 = 1) = evenDiv j := by
    ext d
    simp only [evenDiv, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hd⟩, hp⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hp⟩
      exact ⟨⟨by omega, hd⟩, by omega⟩
  rw [hp, hEq]
  simp_rw [hw]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1), hO, hE]
  have hOdd : (∑ d ∈ (oddDiv j).erase 1, w d) =
      4 * (((oddDiv j).erase 1).card : ℝ) := by
    calc
      _ = ∑ _d ∈ (oddDiv j).erase 1, (4 : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        have ht := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).2
        unfold w
        aesop
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hEven : (∑ d ∈ evenDiv j, w d) = ((evenDiv j).card : ℝ) := by
    calc
      _ = ∑ _d ∈ evenDiv j, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [w, (Finset.mem_filter.mp hd).2]
      _ = _ := by simp
  rw [hOdd, hEven]

private theorem even_weight {j y : ℕ} (hj : j % 2 = 0) (hl : 4 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ (5 / 6 : ℝ) * D j * w y := by
  have h₀ : j ≠ 0 := by omega
  have hsplit := divisor_card_split j
  have hE₁ := even_card_ge_odd hj
  have hE₂ := even_card_ge_two hj hl
  have hO := odd_card_pos h₀
  have hD : D j + 1 = (oddDiv j).card + (evenDiv j).card := by unfold D; omega
  have hI₁ : (4 : ℝ) * (oddDiv j).card + (evenDiv j).card ≤ (5 / 6 : ℝ) * D j * 4 := by
    have hb : 24 * (oddDiv j).card + 6 * (evenDiv j).card ≤ 20 * D j := by omega
    have hcast : (24 : ℝ) * (oddDiv j).card + 6 * (evenDiv j).card ≤ 20 * D j := by exact_mod_cast hb
    linarith
  have hI₂ : ((oddDiv j).card : ℝ) ≤ (5 / 6 : ℝ) * D j := by
    have hb : 6 * (oddDiv j).card ≤ 5 * D j := by omega
    have hcast : (6 : ℝ) * (oddDiv j).card ≤ 5 * D j := by exact_mod_cast hb
    linarith
  have hpre := pre_weight_le_candidates (show 2 ≤ j by omega) (y := y)
  by_cases hy : y % 2 = 0
  · have hwt : (∑ d ∈ divisionCandidates j y, w (d * y)) = ((divisionCandidates j y).card : ℝ) := by
      calc
        _ = ∑ _d ∈ divisionCandidates j y, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro d _
          have he : (d * y) % 2 = 0 := by rw [Nat.mul_mod, hy]; simp
          simp [w, he]
        _ = _ := by simp
    rw [hwt, addition_empty_of_even hj hy, Finset.sum_empty, add_zero] at hpre
    simpa [w, hy] using hpre.trans
      ((show ((divisionCandidates j y).card : ℝ) ≤ (oddDiv j).card by
        exact_mod_cast division_even_bound (j := j) hy).trans hI₂)
  · rw [division_odd_weight h₀ hy] at hpre
    have hcard : (1 : ℕ) ≤ (oddDiv j).card := by omega
    have ht := addition_weight_le j y
    rw [Nat.cast_sub hcard, Nat.cast_one] at hpre
    rw [show w y = 4 from if_neg hy]
    linarith

private theorem pre_weight_bound {j y : ℕ} (hj : 2 ≤ j) :
    (∑ x ∈ pre j y, w x) ≤ branch j * w y := by
  unfold branch
  split
  next h => exact even_weight h.1 h.2
  next _ => exact universal_weight hj

end A398786Proof

namespace A398786Proof

private def reverse (n : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k + 1 => (reverse n k).biUnion (pre (n - k))

private theorem b_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < b x k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact hx
    | succ k =>
      cases k with
      | zero => exact hx
      | succ k =>
        rw [b]
        let z := b x (k + 1)
        have hz : 0 < z := ih _ (by omega)
        unfold step
        split
        · omega
        · apply Nat.div_pos
          exact Nat.le_of_dvd hz (Nat.gcd_dvd_right _ _)
          exact Nat.gcd_pos_of_pos_right _ hz

private theorem b_step {j x : ℕ} (hj : 2 ≤ j) :
    b x j = step j (b x (j - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 k]
  change step (k + 2) (b x (k + 1)) = step (k + 2) (b x (k + 2 - 1))
  rw [show k + 2 - 1 = k + 1 by omega]

private theorem b_mem_reverse {x n k : ℕ} (hx : 0 < x) (h : b x n = 1) (hk : k < n) :
    b x (n - k) ∈ reverse n k := by
  induction k with
  | zero => simp [reverse, h]
  | succ k ih =>
    have hj : 2 ≤ n - k := by omega
    have he : n - k - 1 = n - (k + 1) := by omega
    refine Finset.mem_biUnion.mpr ⟨b x (n - k), ih (by omega), ?_⟩
    apply mem_pre_of_step (by omega) (b_pos hx _)
    rw [← he, ← b_step hj]

private theorem weight_reverse (n k : ℕ) (hk : k < n) :
    (∑ x ∈ reverse n k, w x) ≤ 4 * ∏ j ∈ Finset.Icc (n - k + 1) n, branch j := by
  induction k with
  | zero => simp [reverse, w]
  | succ k ih =>
    have hks : k < n := by omega
    have hnl : 2 ≤ n - k := by omega
    have hf : Set.PairwiseDisjoint (↑(reverse n k) : Set ℕ) (pre (n - k)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact hab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2)
    have hrec : (∑ x ∈ reverse n (k + 1), w x) ≤ branch (n - k) * ∑ x ∈ reverse n k, w x := by
      rw [reverse, Finset.sum_biUnion hf, Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => pre_weight_bound hnl
    have hib := mul_le_mul_of_nonneg_left (ih hks) (branch_nonneg (n - k))
    have hs : n - (k + 1) + 1 = n - k := by omega
    have hins : insert (n - k) (Finset.Icc (n - k + 1) n) = Finset.Icc (n - k) n := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnmem : n - k ∉ Finset.Icc (n - k + 1) n := by simp
    rw [hs, ← hins, Finset.prod_insert hnmem]
    exact hrec.trans (by simpa only [mul_left_comm] using hib)

theorem a_le_branch_product (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ 4 * ∏ j ∈ Finset.Icc 2 n, branch j := by
  let S := reverse n (n - 1)
  have hsub : {m : ℕ | 1 ≤ m ∧ Hits m n} ⊆ (S : Set ℕ) := by
    intro m hm
    obtain ⟨hm, ht, _⟩ := hm
    have hmem := b_mem_reverse (x := m) (k := n - 1) hm ht (by omega)
    simpa [S, show n - (n - 1) = 1 by omega, b] using hmem
  have hcard : a n ≤ S.card := by
    unfold a
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet S)).trans_eq (by simp)
  calc
    (a n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, w x := Finset.sum_le_sum fun x _ => one_le_w x
    _ ≤ _ := by
      simpa only [S, show n - (n - 1) + 1 = 2 by omega] using
        weight_reverse n (n - 1) (by omega)

end A398786Proof

namespace A398786Proof

section Density

private theorem prime_reciprocals_large :
    ∃ S : Finset Nat.Primes, 1024 ≤ ∑ p ∈ S, (1 : ℝ) / (p.val : ℝ) := by
  classical
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (c := 1024) (fun _ => by positivity) (fun S => (h S).le))

private theorem count_multiples (n d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 n).filter (fun j => d ∣ j)).card = n / d := by
  have he : (Finset.Icc 1 n).filter (fun j => d ∣ j) =
      (Finset.Icc 1 (n / d)).image (fun j => d * j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx', k, rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hx'
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra! hz
        have e : k = 0 := by omega
        simp [e] at hp
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hl)
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · exact Nat.mul_pos hd hk₁
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hk₂
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp

private def primeInd (p j : ℕ) : ℝ := if p ∣ j then 1 else 0

private theorem sum_primeInd (n p : ℕ) (hp : 0 < p) (hn : p ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, primeInd p j) = (n : ℝ) / p := by
  unfold primeInd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, count_multiples n p hp]
  apply (eq_div_iff (by exact_mod_cast hp.ne')).mpr
  exact_mod_cast Nat.div_mul_cancel hn

private def countPrimes (S : Finset Nat.Primes) (j : ℕ) : ℝ :=
  ∑ p ∈ S, primeInd p.val j

private noncomputable def primeMean (S : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ S, (1 : ℝ) / (p.val : ℝ)

private theorem sum_countPrimes (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, countPrimes S j) = (n : ℝ) * primeMean S := by
  unfold countPrimes primeMean
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sum_primeInd n p.val p.property.pos (h p hp)]
  ring

private theorem sum_pair_bound (n : ℕ) (p q : Nat.Primes)
    (hp : p.val ∣ n) (hq : q.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, primeInd p.val j * primeInd q.val j) ≤
      (n : ℝ) * (((1 : ℝ) / p.val) * ((1 : ℝ) / q.val)) +
        if q = p then (n : ℝ) * ((1 : ℝ) / p.val) else 0 := by
  classical
  by_cases he : q = p
  · subst q
    have hsq (j : ℕ) : primeInd p.val j * primeInd p.val j = primeInd p.val j := by
      unfold primeInd
      split <;> norm_num
    simp only [hsq, if_true]
    rw [sum_primeInd n p.val p.property.pos hp]
    have hnon : 0 ≤ (n : ℝ) * (1 / p.val * (1 / p.val)) := by positivity
    calc
      (n : ℝ) / p.val = (n : ℝ) * (1 / (p.val : ℝ)) := by ring
      _ ≤ _ := le_add_of_nonneg_left hnon
  · have hep : p.val ≠ q.val := fun hh => he (Subtype.ext hh.symm)
    have hc : p.val.Coprime q.val := (Nat.coprime_primes p.property q.property).mpr hep
    have hdiv := hc.mul_dvd_of_dvd_of_dvd hp hq
    have hind (j : ℕ) :
        primeInd p.val j * primeInd q.val j = primeInd (p.val * q.val) j := by
      have hiff : p.val * q.val ∣ j ↔ p.val ∣ j ∧ q.val ∣ j :=
        ⟨fun hj => ⟨(dvd_mul_right _ _).trans hj, (dvd_mul_left _ _).trans hj⟩,
         fun hj => hc.mul_dvd_of_dvd_of_dvd hj.1 hj.2⟩
      by_cases h₁ : p.val ∣ j <;> by_cases h₂ : q.val ∣ j <;> simp [primeInd, hiff, h₁, h₂]
    simp only [hind, he, if_false, add_zero]
    rw [sum_primeInd n (p.val * q.val) (Nat.mul_pos p.property.pos q.property.pos) hdiv, Nat.cast_mul]
    ring_nf
    exact le_rfl

private theorem sum_square_bound (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) ≤
      (n : ℝ) * (primeMean S) ^ 2 + (n : ℝ) * primeMean S := by
  classical
  let R : Nat.Primes → ℝ := fun p => 1 / (p.val : ℝ)
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ j ∈ Finset.Icc 1 n, primeInd p.val j * primeInd q.val j := by
      simp_rw [countPrimes, pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((n : ℝ) * (R p * R q) +
          if q = p then (n : ℝ) * R p else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      exact sum_pair_bound n p q (h p hp) (h q hq)
    _ = _ := by
      have hrow (p : Nat.Primes) (hp : p ∈ S) :
          (∑ q ∈ S, ((n : ℝ) * (R p * R q) +
            if q = p then (n : ℝ) * R p else 0)) =
            (n : ℝ) * (R p * primeMean S) + (n : ℝ) * R p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_ite_eq', if_pos hp]
        rfl
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum]
      change (n : ℝ) * (primeMean S * primeMean S) + (n : ℝ) * primeMean S = _
      rw [pow_two]

private theorem variance_bound (n : ℕ) (S : Finset Nat.Primes)
    (h : ∀ p ∈ S, p.val ∣ n) :
    (∑ j ∈ Finset.Icc 1 n, (countPrimes S j - primeMean S) ^ 2) ≤ (n : ℝ) * primeMean S := by
  let μ := primeMean S
  change (∑ j ∈ Finset.Icc 1 n, (countPrimes S j - μ) ^ 2) ≤ (n : ℝ) * μ
  have hlin : (∑ j ∈ Finset.Icc 1 n, countPrimes S j) = n * μ := sum_countPrimes n S h
  have hsq : (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) ≤
      (n : ℝ) * μ ^ 2 + n * μ := sum_square_bound n S h
  calc
    _ = (∑ j ∈ Finset.Icc 1 n, (countPrimes S j) ^ 2) - (2 * μ) * ((n : ℝ) * μ) +
        n * μ ^ 2 := by
      simp_rw [show ∀ x : ℝ, (x - μ) ^ 2 = x ^ 2 - (2 * μ) * x + μ ^ 2 by intro x; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ ((n : ℝ) * μ ^ 2 + n * μ) - (2 * μ) * ((n : ℝ) * μ) + n * μ ^ 2 := by gcongr
    _ = _ := by ring

private theorem countPrimes_le_D (S : Finset Nat.Primes) {j : ℕ} (hj : 2 ≤ j) :
    countPrimes S j ≤ D j := by
  let T := S.filter fun p : Nat.Primes => p.val ∣ j
  have hcard : T.card ≤ D j := by
    unfold D
    rw [← Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr (by omega : j ≠ 0))]
    apply Finset.card_le_card_of_injOn (fun p : Nat.Primes => p.val)
    · intro p hp
      exact Finset.mem_erase.mpr ⟨p.property.ne_one,
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, by omega⟩⟩
    · intro p _ q _ he
      exact Subtype.ext he
  unfold countPrimes primeInd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

theorem exists_small_reciprocal_sum :
    ∃ n : ℕ, 1000 ≤ n ∧ 2 ∣ n ∧
      ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (D j : ℝ) ≤ 3 * (n : ℝ) / 256 := by
  classical
  obtain ⟨S, hS⟩ := prime_reciprocals_large
  let μ := primeMean S
  have hμ : 1024 ≤ μ := hS
  let P := ∏ p ∈ S, p.val
  have hP : 0 < P := Finset.prod_pos fun p _ => p.property.pos
  let n := 2000 * P
  have hn : 1000 ≤ n := by unfold n; omega
  have hn2 : 2 ∣ n := ⟨1000 * P, by unfold n; ring⟩
  have hdiv (p : Nat.Primes) (hp : p ∈ S) : p.val ∣ n :=
    (Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val) hp).trans (dvd_mul_left _ _)
  let B := (Finset.Icc 2 n).filter fun j => countPrimes S j < 128
  have hVariance := variance_bound n S hdiv
  have hB : (B.card : ℝ) ≤ (n : ℝ) / 256 := by
    have hv : (B.card : ℝ) * (μ / 2) ^ 2 ≤ (n : ℝ) * μ := by
      calc
        _ = ∑ _j ∈ B, (μ / 2) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ B, (countPrimes S j - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hb := (Finset.mem_filter.mp hj).2
          have hdiff : (μ / 2) ^ 2 ≤ (μ - countPrimes S j) ^ 2 := by (gcongr; linarith)
          calc
            _ ≤ _ := hdiff
            _ = _ := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 n, (countPrimes S j - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (by
            intro j hj
            have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩) (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := hVariance
    have hsq : (256 : ℝ) * μ ≤ (μ / 2) ^ 2 := by
      calc
        _ ≤ (μ / 4) * μ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = _ := by ring
    have hh := (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ B.card by positivity)).trans hv
    have hcancel : ((B.card : ℝ) * 256) * μ ≤ (n : ℝ) * μ := by
      simpa only [mul_assoc] using hh
    exact (le_div_iff₀ (by norm_num)).mpr (le_of_mul_le_mul_right hcancel (by linarith))
  refine ⟨n, hn, hn2, ?_⟩
  have hrecip (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      (1 : ℝ) / (D j : ℝ) ≤ 1 / 128 + if countPrimes S j < 128 then 1 else 0 := by
    have hj2 := (Finset.mem_Icc.mp hj).1
    have hD : (1 : ℝ) ≤ D j := by exact_mod_cast D_pos hj2
    split
    · have ht := one_div_le_one_div_of_le zero_lt_one hD
      simpa using ht.trans (by norm_num : (1 : ℝ) / 1 ≤ 1 / 128 + 1)
    next h =>
      have hD' : (128 : ℝ) ≤ D j := (le_of_not_gt h).trans (countPrimes_le_D S hj2)
      simpa only [add_zero] using one_div_le_one_div_of_le (by norm_num) hD'
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 n, ((1 : ℝ) / 128 + if countPrimes S j < 128 then 1 else 0) :=
      Finset.sum_le_sum hrecip
    _ = ((Finset.Icc 2 n).card : ℝ) * (1 / 128) + (B.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
      simp [B]
    _ ≤ (n : ℝ) * (1 / 128) + (n : ℝ) / 256 := by
      apply add_le_add _ hB
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show (Finset.Icc 2 n).card ≤ n by rw [Nat.card_Icc]; omega)
    _ = _ := by ring

end Density
end A398786Proof

open OMA.S_oeis_a398786

namespace A398786Proof

private noncomputable def decay (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 4 ≤ j then 1 / 6 else 0

private theorem bound_by_exp {j : ℕ} (hj : 2 ≤ j) :
    branch j ≤ (D j : ℝ) * Real.exp (4 / (D j : ℝ) - decay j) := by
  have hp : (0 : ℝ) < D j := by exact_mod_cast D_pos hj
  have h₀ : 0 ≤ (4 : ℝ) / (D j : ℝ) := by positivity
  unfold branch decay
  by_cases h : j % 2 = 0 ∧ 4 ≤ j
  · simp only [if_pos h]
    have hbase : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6) : ℝ) := by
      convert Real.add_one_le_exp (-(1 / 6) : ℝ) using 1
      norm_num
    have he : (5 / 6 : ℝ) ≤ Real.exp (4 / (D j : ℝ) - 1 / 6) :=
      hbase.trans (Real.exp_le_exp.mpr (by linarith))
    rw [mul_comm (5 / 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left he hp.le
  · simp only [if_neg h, sub_zero]
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((4 : ℝ) / D j)) hp.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hp.ne', add_comm] at hm

private theorem sum_decay {n : ℕ} (hn : 1000 ≤ n) (he : 2 ∣ n) :
    (∑ j ∈ Finset.Icc 2 n, decay j) = ((n : ℝ) / 2 - 1) / 6 := by
  let E := (Finset.Icc 2 n).filter fun j => j % 2 = 0 ∧ 4 ≤ j
  have hE : insert 2 E = (Finset.Icc 1 n).filter (fun j => 2 ∣ j) := by
    ext j
    simp only [E, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_iff_mod_eq_zero]
    omega
  have h₂ : 2 ∉ E := by simp [E]
  have hcard : E.card + 1 = n / 2 := by
    rw [← Finset.card_insert_of_notMem h₂, hE, count_multiples n 2 (by decide)]
  have hh : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    exact_mod_cast Nat.div_mul_cancel he
  have hc : (E.card : ℝ) + 1 = (n : ℝ) / 2 := by
    rw [← hh]
    exact_mod_cast hcard
  unfold decay
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (E.card : ℝ) * (1 / 6) = _
  linarith

private theorem bracket_lt {n : ℕ} (hn : 1000 ≤ n) (hne : 2 ∣ n)
    (hmean : ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (D j : ℝ) ≤ 3 * (n : ℝ) / 256) :
    4 * (∏ j ∈ Finset.Icc 2 n, branch j) < ∏ j ∈ Finset.Icc 2 n, (D j : ℝ) := by
  let I := Finset.Icc 2 n
  let P := ∏ j ∈ I, (D j : ℝ)
  let F : ℕ → ℝ := fun j => 4 / (D j : ℝ) - decay j
  have hP : 0 < P := Finset.prod_pos fun j hj => by
    exact_mod_cast D_pos (Finset.mem_Icc.mp hj).1
  have hmul : ∏ j ∈ I, branch j ≤ P * Real.exp (∑ j ∈ I, F j) := by
    calc
      _ ≤ ∏ j ∈ I, (D j : ℝ) * Real.exp (F j) := by
        apply Finset.prod_le_prod
        · intro j _
          exact branch_nonneg j
        · intro j hj
          exact bound_by_exp (Finset.mem_Icc.mp hj).1
      _ = _ := by rw [Finset.prod_mul_distrib, Real.exp_sum]
  have hsum : (∑ j ∈ I, F j) ≤ -4 := by
    have hnn : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [I, F, Finset.sum_sub_distrib, sum_decay hn hne]
    simp_rw [show ∀ j, (4 : ℝ) / (D j : ℝ) = 4 * (1 / (D j : ℝ)) by intro j; ring]
    rw [← Finset.mul_sum]
    linarith
  have hsm : (4 : ℝ) * Real.exp (∑ j ∈ I, F j) < 1 := by
    calc
      _ ≤ 4 * Real.exp (-4) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by norm_num)
      _ < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
        linarith [Real.add_one_le_exp (4 : ℝ)]
  show 4 * (∏ j ∈ I, branch j) < P
  calc
    _ ≤ 4 * (P * Real.exp (∑ j ∈ I, F j)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = P * (4 * Real.exp (∑ j ∈ I, F j)) := by ring
    _ < P * 1 := mul_lt_mul_of_pos_left hsm hP
    _ = P := mul_one _

private theorem strict_counterexample :
    ∃ n : ℕ, 1 ≤ n ∧ a n < ∏ j ∈ Finset.Icc 2 n, D j := by
  obtain ⟨n, hn, hne, hmean⟩ := exists_small_reciprocal_sum
  have hnp : 1 ≤ n := by omega
  have h := (a_le_branch_product n hnp).trans_lt (bracket_lt hn hne hmean)
  refine ⟨n, hnp, ?_⟩
  exact_mod_cast h

end A398786Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a398786.main) := by
  intro h
  obtain ⟨n, hn, hc⟩ := A398786Proof.strict_counterexample
  exact (not_le_of_gt hc) (h n hn)
