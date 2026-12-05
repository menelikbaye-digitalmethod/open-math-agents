import FormalConjectures.ErdosProblems.«208»

/-!
# Counting prime-square divisors on either side of the cube-root scale
The two middle ranges are sufficient for the gap bound. The proof independently
budgets positions with small square divisors and positions with small cofactors.
Credit: @perturbedmuffin.
-/
namespace OMA.R_Erdos208_erdos_208_parts_i_R2

open Finset Filter Classical

/-- Count positions with a prime-square divisor d² above the elementary small-square
cutoff, where d is at most the cofactor or still at most the interval length. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ) ^ ε⌉₊
    ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k)).card ≤ L

/-- Count positions on the opposite side of d³ = y. The lower bound on the
cofactor removes the range controlled by spacing of consecutive squares. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x : ℝ) ^ ε⌉₊
    ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ L < k ∧ max (32*L) k < d)).card ≤ L

lemma find_squarefree (x L : ℕ) (hL : 0 < L)
    (hsmall : ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ d ∈ Icc 2 (4*L), d*d ∣ y)).card ≤ 28*L)
    (hcof : ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ k ∈ Icc 1 L, ∃ d ∈ Ioc (32*L) (x+32*L), y = k*(d*d))).card ≤ L)
    (ha : ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k)).card ≤ L)
    (hb : ((Ioc x (x + 32*L)).filter (fun y =>
      ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y, y = k*(d*d) ∧ L < k ∧ max (32*L) k < d)).card ≤ L) :
    ∃ y ∈ Ioc x (x+32*L), Squarefree y := by
  let I := Ioc x (x+32*L)
  let S := I.filter (fun y => ∃ d ∈ Icc 2 (4*L), d*d ∣ y)
  let T := I.filter (fun y => ∃ k ∈ Icc 1 L, ∃ d ∈ Ioc (32*L) (x+32*L), y = k*(d*d))
  let A := I.filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y,
    y = k*(d*d) ∧ 4*L < d ∧ d ≤ max (32*L) k)
  let B := I.filter (fun y => ∃ d ∈ y.primeFactors, ∃ k ∈ Icc 1 y,
    y = k*(d*d) ∧ L < k ∧ max (32*L) k < d)
  by_contra! hall
  have cover : I ⊆ (S ∪ T) ∪ (A ∪ B) := by
    intro y hy
    have hxy := mem_Ioc.mp hy
    have hy0 : 0 < y := by omega
    have hns := hall y hy
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨d, hd, hdvd⟩ := hns
    obtain ⟨k, hk⟩ := hdvd
    have heq : y = k*(d*d) := by rw [hk, Nat.mul_comm]
    have hdvd' : d ∣ y := (dvd_mul_right d d).trans ⟨k,hk⟩
    have hmem : d ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdvd', hy0.ne'⟩
    have hk0 : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
    have hkI : k ∈ Icc 1 y := mem_Icc.mpr ⟨hk0, Nat.le_of_dvd hy0 ⟨_, heq⟩⟩
    by_cases hds : d ≤ 4*L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hy, d, mem_Icc.mpr ⟨hd.two_le,hds⟩, k, hk⟩ : y ∈ S))
    by_cases hmid : d ≤ max (32*L) k
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨hy, d, hmem, k, hkI, heq, by omega, hmid⟩ : y ∈ A))
    by_cases hks : k ≤ L
    · have hdhi : d ≤ x+32*L := (Nat.le_of_dvd hy0 hdvd').trans hxy.2
      have hT : y ∈ T := by
        simp only [T, mem_filter]
        exact ⟨hy, k, mem_Icc.mpr ⟨hk0,hks⟩, d, mem_Ioc.mpr ⟨by omega, hdhi⟩, heq⟩
      exact mem_union_left _ (mem_union_right _ hT)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨hy, d, hmem, k, hkI, heq, by omega, by omega⟩ : y ∈ B))
  have htot := (card_le_card cover).trans (card_union_le _ _)
  have hst := card_union_le S T
  have hab := card_union_le A B
  have hcard : I.card = 32*L := by simp [I]
  change S.card ≤ 28*L at hsmall
  change T.card ≤ L at hcof
  change A.card ≤ L at ha
  change B.card ≤ L at hb
  omega


section


-- The elementary count is from the merged log_bound.R1.H1 proof by @caa1982.
open Finset

private lemma card_filter_dvd_Ioc_le (x m k : ℕ) (hk : 0 < k) :
    ((Finset.Ioc x (x + m)).filter (fun y => k ∣ y)).card ≤ m / k + 1 := by
  have hcard : ((Finset.Ioc x (x + m)).filter (fun y => k ∣ y)).card ≤
      (Finset.Ioc (x / k) ((x + m) / k)).card := by
    apply Finset.card_le_card_of_injOn (fun y => y / k)
    · intro y hy
      obtain ⟨hyI, hdvd⟩ := Finset.mem_filter.mp hy
      obtain ⟨hxy, hyxm⟩ := Finset.mem_Ioc.mp hyI
      have hy_eq : k * (y / k) = y := Nat.mul_div_cancel' hdvd
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hyxm⟩
      have h1 : k * (x / k) ≤ x := Nat.mul_div_le x k
      by_contra! hle
      have h2 : k * (y / k) ≤ k * (x / k) := Nat.mul_le_mul_left k hle
      omega
    · intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hy₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hy₂).2
      rw [← h1, ← h2, heq]
  rw [Nat.card_Ioc] at hcard
  have hdiv : (x + m) / k ≤ x / k + m / k + 1 := by
    have hx := Nat.div_add_mod x k
    have hm := Nat.div_add_mod m k
    have hxm := Nat.div_add_mod (x + m) k
    have hrx := Nat.mod_lt x hk
    have hrm := Nat.mod_lt m hk
    have hlt : x + m < k * (x / k + m / k + 2) := by nlinarith
    have hle : k * ((x + m) / k) ≤ x + m := Nat.mul_div_le (x + m) k
    have : (x + m) / k < x / k + m / k + 2 := by
      by_contra! hge
      have := Nat.mul_le_mul_left k hge
      omega
    omega
  exact le_trans hcard (Nat.sub_le_of_le_add (by linarith))

private lemma sum_telescope_Icc (L : ℕ) (hL : 2 ≤ L) :
    ∑ d ∈ Finset.Icc 3 L, (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) ≤ (1 / 2 : ℚ) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : ∑ d ∈ Finset.Icc 3 (k + 1), (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) =
        1 / 2 - 1 / ((k + 1 : ℕ) : ℚ) := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base =>
        norm_num
      | succ m hm ihm =>
        have hmem : m + 2 ∉ Finset.Icc 3 (m + 1) := by simp
        have hIcc : Finset.Icc 3 (m + 2) = insert (m + 2) (Finset.Icc 3 (m + 1)) := by
          ext d
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert hmem, ihm]
        push_cast
        ring
    rw [hstep]
    have hpos : (0 : ℚ) ≤ 1 / ((k + 1 : ℕ) : ℚ) := by positivity
    linarith

private lemma small_square_count :
    ∀ x L : ℕ,
      #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y} ≤ 7 * L := by
  intro x L
  by_cases hL : L < 2
  · have hemp : Finset.Icc 2 L = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
  push Not at hL
  have hsub : (Finset.Ioc x (x + 8 * L)).filter (fun y => ∃ d ∈ Finset.Icc 2 L, d * d ∣ y) ⊆
      (Finset.Icc 2 L).biUnion (fun d => (Finset.Ioc x (x + 8 * L)).filter (fun y => d * d ∣ y)) := by
    intro y hy
    obtain ⟨hyI, d, hd, hdvd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hyI, hdvd⟩⟩
  have h1 : #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y} ≤
      ∑ d ∈ Finset.Icc 2 L, (8 * L / (d * d) + 1) := by
    calc #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y}
        ≤ ((Finset.Icc 2 L).biUnion
            (fun d => (Finset.Ioc x (x + 8 * L)).filter (fun y => d * d ∣ y))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Icc 2 L, ((Finset.Ioc x (x + 8 * L)).filter (fun y => d * d ∣ y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 2 L, (8 * L / (d * d) + 1) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          exact card_filter_dvd_Ioc_le x (8 * L) (d * d) (by positivity)
  have hIcc : Finset.Icc 2 L = insert 2 (Finset.Icc 3 L) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1' : #{y ∈ Finset.Ioc x (x + 8 * L) | ∃ d ∈ Finset.Icc 2 L, d * d ∣ y} ≤
      (8 * L / (2 * 2) + 1) + ∑ d ∈ Finset.Icc 3 L, (8 * L / (d * d) + 1) := by
    refine le_trans h1 ?_
    rw [hIcc, Finset.sum_insert (by simp)]
  have hsum_q : ((∑ d ∈ Finset.Icc 3 L, (8 * L / (d * d) + 1) : ℕ) : ℚ) ≤
      (4 * L : ℚ) + ((L - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ d ∈ Finset.Icc 3 L,
        ((8 * L / (d * d) + 1 : ℕ) : ℚ) ≤
          (8 * L : ℚ) * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) + 1 := by
      intro d hd
      have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
      have hd1_pos : (0 : ℚ) < (d : ℚ) - 1 := by
        have : (3 : ℚ) ≤ d := by exact_mod_cast hd3
        linarith
      have hdiv_le : ((8 * L / (d * d) : ℕ) : ℚ) ≤ (8 * L : ℚ) / ((d : ℚ) * (d : ℚ)) := by
        rw [le_div_iff₀ (mul_pos hd_pos hd_pos)]
        have : (8 * L / (d * d)) * (d * d) ≤ 8 * L := Nat.div_mul_le_self _ _
        exact_mod_cast this
      have hfrac : (1 : ℚ) / ((d : ℚ) * (d : ℚ)) ≤ 1 / ((d : ℚ) - 1) - 1 / (d : ℚ) := by
        have heq : 1 / ((d : ℚ) - 1) - 1 / (d : ℚ) = 1 / (((d : ℚ) - 1) * (d : ℚ)) := by
          field_simp [hd1_pos.ne', hd_pos.ne']
          ring
        rw [heq, div_le_div_iff₀ (mul_pos hd_pos hd_pos) (mul_pos hd1_pos hd_pos)]
        nlinarith
      push_cast
      have hmul : (8 * (L : ℚ)) / ((d : ℚ) * (d : ℚ)) ≤
          (8 * (L : ℚ)) * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      linarith
    calc ∑ d ∈ Finset.Icc 3 L, ((8 * L / (d * d) + 1 : ℕ) : ℚ)
        ≤ ∑ d ∈ Finset.Icc 3 L, ((8 * L : ℚ) * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) + 1) :=
          Finset.sum_le_sum hterm
      _ = (8 * L : ℚ) * (∑ d ∈ Finset.Icc 3 L, (1 / ((d : ℚ) - 1) - 1 / (d : ℚ))) +
            ((Finset.Icc 3 L).card : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (8 * L : ℚ) * (1 / 2) + ((L - 2 : ℕ) : ℚ) := by
          have hcard : (Finset.Icc 3 L).card = L - 2 := by simp
          rw [hcard]
          linarith [mul_le_mul_of_nonneg_left (sum_telescope_Icc L hL) (show (0 : ℚ) ≤ 8 * L by positivity)]
      _ = (4 * L : ℚ) + ((L - 2 : ℕ) : ℚ) := by ring
  have hsum_nat : ∑ d ∈ Finset.Icc 3 L, (8 * L / (d * d) + 1) ≤ 4 * L + (L - 2) := by
    exact_mod_cast hsum_q
  have h2 : 8 * L / (2 * 2) = 2 * L := by omega
  omega


end


open Finset

open Classical in
lemma small_cofactor (x L : ℕ) :
    ((Finset.Ioc x (x+32*L)).filter (fun y => ∃ k ∈ Finset.Icc 1 L,
      ∃ d ∈ Finset.Ioc (32*L) (x+32*L), y = k*(d*d))).card ≤ L := by
  let I := Finset.Ioc x (x+32*L)
  let C := Finset.Icc 1 L
  let D := Finset.Ioc (32*L) (x+32*L)
  let F (k : ℕ) := I.filter (fun y => ∃ d ∈ D, y = k*(d*d))
  have hsep (k a b : ℕ) (hk : 1 ≤ k) (ha : 32*L < a) (hab : a < b) :
      k*(a*a) + 32*L < k*(b*b) := by
    have h1 : (a+1)*(a+1) ≤ b*b := Nat.mul_le_mul (by omega) (by omega)
    have h2 := Nat.mul_le_mul_left k h1
    have hka : a ≤ k*a := Nat.le_mul_of_pos_left a hk
    calc
      _ < k*(a*a) + k*a := Nat.add_lt_add_left (ha.trans_le hka) _
      _ ≤ k*(a*a) + k*a + k*a + k := by omega
      _ = k*((a+1)*(a+1)) := by ring
      _ ≤ _ := h2
  have hf (k : ℕ) (hk : k ∈ C) : (F k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hyI, a, haD, rfl⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzI, b, hbD, rfl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hay, hay'⟩ := Finset.mem_Ioc.mp hyI
    obtain ⟨hbz, hbz'⟩ := Finset.mem_Ioc.mp hzI
    have hk1 := (Finset.mem_Icc.mp hk).1
    rcases lt_trichotomy a b with hab | hab | hab
    · have := hsep k a b hk1 (Finset.mem_Ioc.mp haD).1 hab
      omega
    · rw [hab]
    · have := hsep k b a hk1 (Finset.mem_Ioc.mp hbD).1 hab
      omega
  calc
    _ ≤ (C.biUnion F).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨hyI,k,hk,d,hd,heq⟩ := hy
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hyI,d,hd,heq⟩⟩
    _ ≤ ∑ k ∈ C, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ C, 1 := Finset.sum_le_sum hf
    _ = L := by simp [C]

open Asymptotics Filter Finset Real
open Erdos208.erdos208

lemma gap_of_interval
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ∃ y ∈ Finset.Ioc x (x + 32 * ⌈(x : ℝ) ^ ε⌉₊), Squarefree y) :
    type_of% @Erdos208.erdos_208.parts.i := by
  intro ε hε
  have hInf : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ hp => (Nat.prime_iff.mp hp).squarefree)
  have hs : StrictMono s := Nat.nth_strictMono hInf
  refine Asymptotics.IsBigO.of_bound 64 ?_
  filter_upwards [hs.tendsto_atTop.eventually (h ε hε),
    hs.tendsto_atTop.eventually_ge_atTop 1] with n hw hsn
  obtain ⟨y, hy, hsq⟩ := hw
  obtain ⟨m, hm⟩ := Nat.subset_range_nth
    (show y ∈ Set.ofPred (Squarefree : ℕ → Prop) from hsq)
  change s m = y at hm
  have hy' := Finset.mem_Ioc.mp hy
  have hnm : n < m := hs.lt_iff_lt.mp (by simpa only [hm] using hy'.1)
  have hgap : s (n + 1) ≤ s n + 32 * ⌈(s n : ℝ) ^ ε⌉₊ :=
    (hs.monotone (by omega : n + 1 ≤ m)).trans (hm ▸ hy'.2)
  have hreal : (s (n + 1) : ℝ) ≤ s n + 32 * (⌈(s n : ℝ) ^ ε⌉₊ : ℝ) := by
    exact_mod_cast hgap
  have hpos : 0 ≤ (s (n + 1) : ℝ) - s n := by
    apply sub_nonneg.mpr
    exact_mod_cast hs.monotone (Nat.le_succ n)
  have hrpow : 1 ≤ (s n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hsn) hε.le
  have hr0 : 0 ≤ (s n : ℝ) ^ ε := by linarith
  have hceil := Nat.ceil_lt_add_one hr0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg hr0]
  linarith

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.i := by
  intro h1 h2
  apply gap_of_interval
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε, eventually_ge_atTop (1 : ℕ)] with x ha hb hx
  let L := ⌈(x : ℝ) ^ ε⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hx) ε)
  apply find_squarefree x L hL _ (small_cofactor x L) ha hb
  simpa only [← Nat.mul_assoc] using small_square_count x (4*L)

end OMA.R_Erdos208_erdos_208_parts_i_R2
