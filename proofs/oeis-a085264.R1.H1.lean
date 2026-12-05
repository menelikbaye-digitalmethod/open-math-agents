import OMAReductions.R_oeis_a085264_R1

-- Step oeis-a085264.R1.H1: hypothesis H1 of reduction oeis-a085264.R1
-- Credit: @Jakeybakeypants

namespace A085264H1

open Finset Real
open scoped Nat.Prime

/-! ### 1. Rational & analytic helper inequalities -/

private lemma sum_Ico_odd_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ico a b, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (a : ℝ)) := by
  by_cases hab : a ≤ b
  · have hstep : ∀ m : ℕ, 1 ≤ m →
        (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hden1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hden3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ hden2.ne' hden3.ne', div_le_div_iff₀ hden1 (by positivity)]
      push_cast
      nlinarith
    have hsum : ∑ m ∈ Finset.Ico a b, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ico a b, ((1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun m hm => hstep m (le_trans ha (Finset.mem_Ico.mp hm).1)
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ m ∈ Finset.Ico a k, ((1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / (2 * (a : ℝ)) - (1 : ℝ) / (2 * (k : ℝ)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        ring
    refine hsum.trans_eq (htele b hab) |>.trans ?_
    have hbpos : (0 : ℝ) ≤ (1 : ℝ) / (2 * (b : ℝ)) := by positivity
    linarith
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [this, Finset.sum_empty]
    positivity

private def oddPrime500 (p : ℕ) : Bool :=
  p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
   p % 11 != 0 && p % 13 != 0 && p % 17 != 0 && p % 19 != 0)

private lemma prime_ne2_oddPrime500 {p : ℕ} (hp : p.Prime) (_hne2 : p ≠ 2) :
    oddPrime500 p = true := by
  by_cases hsmall : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [oddPrime500]
  · push Not at hsmall
    have hnd : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ), p % d ≠ 0 := by
      intro d hd hdvd
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl
      · simp at hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
    have hp2mod : p % 2 = 1 := by
      have := hnd 2 (by simp)
      omega
    simp [oddPrime500, hp2mod, hnd 3 (by simp), hnd 5 (by simp), hnd 7 (by simp),
      hnd 11 (by simp), hnd 13 (by simp), hnd 17 (by simp), hnd 19 (by simp)]

private lemma sum_odd_primes_subset_Ico_le (P : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a)
    (hP : ∀ p ∈ P, p % 2 = 1 ∧ 2 * a + 1 ≤ p ∧ p / 2 < M) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (a : ℝ)) := by
  let img := P.image (· / 2)
  have hinj : Set.InjOn (· / 2) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have ho₁ := (hP p₁ hp₁).1
    have ho₂ := (hP p₂ hp₂).1
    omega
  have hsum_eq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      ∑ m ∈ img, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    dsimp [img]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ho := (hP p hp).1
    rw [show 2 * (p / 2) + 1 = p by omega]
  have hsub : img ⊆ Finset.Ico a M := by
    intro m hm
    simp only [img, Finset.mem_image] at hm
    rcases hm with ⟨p, hp, rfl⟩
    have hpp := hP p hp
    simp only [Finset.mem_Ico]
    omega
  have hle : ∑ m ∈ img, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Ico a M, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact hsum_eq.trans_le (hle.trans (sum_Ico_odd_inv_sq_le a M ha))

private lemma odd_primes_lt500_bound :
    ∑ p ∈ (Finset.Ico 3 500).filter (fun p => oddPrime500 p = true),
      ((200000 + p ^ 2 - 1) / p ^ 2) ≤ 40445 := by
  decide +kernel

private lemma sum_odd_primes_inv_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (4065 : ℝ) / 10000 := by
  let P₁ := P.filter (· < 500)
  let P₂ := P.filter (500 ≤ ·)
  have hsplit : P = P₁ ∪ P₂ := by
    ext p
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge p 500 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp [P₁, P₂] at hp₁ hp₂
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hP₁ : ∑ p ∈ P₁, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (40445 : ℝ) / 100000 := by
    let S500 := (Finset.Ico 3 500).filter (fun p => oddPrime500 p = true)
    have hsub : P₁ ⊆ S500 := by
      intro p hp
      simp only [P₁, Finset.mem_filter] at hp
      obtain ⟨hpP, hlt⟩ := hp
      obtain ⟨hprime, hne2⟩ := hP p hpP
      have h3 : 3 ≤ p := by
        have := hprime.two_le
        omega
      simp only [S500, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨h3, hlt⟩, prime_ne2_oddPrime500 hprime hne2⟩
    have h1 : ∑ p ∈ P₁, (2 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ p ∈ S500, (2 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 : ∑ p ∈ S500, (2 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ S500, (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / 100000 := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [S500, Finset.mem_filter, Finset.mem_Ico] at hp
      have hppos : 0 < p ^ 2 := by
        have : 3 ≤ p := hp.1.1
        positivity
      have hnat : 200000 ≤ ((200000 + p ^ 2 - 1) / p ^ 2) * p ^ 2 := by
        have hlt := Nat.lt_div_mul_add hppos (a := 200000 + p ^ 2 - 1)
        omega
      have hreal : (200000 : ℝ) ≤ (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have hp_real_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hppos
      rw [div_le_div_iff₀ hp_real_pos (by positivity)]
      linarith
    have h3 : ∑ p ∈ S500, (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / 100000 ≤
        (40445 : ℝ) / 100000 := by
      rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
      exact_mod_cast odd_primes_lt500_bound
    exact h1.trans (h2.trans h3)
  have hP₂ : ∑ p ∈ P₂, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (200 : ℝ) / 100000 := by
    let M := P₂.sup id / 2 + 1
    have hmap : ∑ p ∈ P₂, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (250 : ℝ)) := by
      refine sum_odd_primes_subset_Ico_le P₂ 250 M (by omega) fun p hp => ?_
      have hp_mem := hp
      simp only [P₂, Finset.mem_filter] at hp
      obtain ⟨hprime, hne2⟩ := hP p hp.1
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | h
        · exact False.elim (hne2 rfl)
        · exact h
      have hle : p ≤ P₂.sup id := Finset.le_sup (f := id) hp_mem
      exact ⟨hodd, by omega, by omega⟩
    refine hmap.trans ?_
    norm_num
  linarith

private lemma odd_sorted_getElem_ge :
    ∀ (L : List ℕ) (a : ℕ), L.Pairwise (· < ·) → (∀ p ∈ L, a ≤ p ∧ p % 2 = 1) →
      a % 2 = 1 → ∀ i (hi : i < L.length), a + 2 * i ≤ L[i]
  | [], _, _, _, _, _, hi => by simp at hi
  | x :: xs, a, hpair, hprop, haodd, 0, _ => by
    simp only [List.getElem_cons_zero, mul_zero, add_zero]
    exact (hprop x (by simp)).1
  | x :: xs, a, hpair, hprop, haodd, i + 1, hi => by
    rw [List.pairwise_cons] at hpair
    have hx := hprop x (by simp)
    have hxs_prop : ∀ p ∈ xs, a + 2 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      have hxp : x < p := hpair.1 p hp
      have hpprop := hprop p (by simp [hp])
      refine ⟨by omega, hpprop.2⟩
    have ih := odd_sorted_getElem_ge xs (a + 2) hpair.2 hxs_prop (by omega) i (by simpa using hi)
    simp only [List.getElem_cons_succ]
    omega

private lemma prod_one_sub_inv_le_sq_odd :
    ∀ n : ℕ, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤
      (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 3 : ℕ) : ℝ))) ^ 2
  | 0 => by norm_num
  | n + 1 => by
    rw [Finset.prod_range_succ, mul_pow]
    have ih := prod_one_sub_inv_le_sq_odd n
    have h1 : (1 - (1 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ^ 2 ≥
        ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
      rw [ge_iff_le, div_le_iff₀ hpos]
      have hrew : (1 - (1 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) =
          ((2 * n + 2 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by
        rw [one_sub_div hpos.ne']
        congr 1
        push_cast
        ring
      rw [hrew, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hpos_prod : (0 : ℝ) ≤ (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 3 : ℕ) : ℝ))) ^ 2 :=
      sq_nonneg _
    have hpos_frac : (0 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ) := by positivity
    calc
      (1 : ℝ) / ((2 * (n + 1) + 1 : ℕ) : ℝ)
          = (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) := by
            have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp
            ring
      _ ≤ (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 3 : ℕ) : ℝ))) ^ 2 *
            (1 - (1 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) ^ 2 := by
            exact mul_le_mul ih h1 hpos_frac hpos_prod

private lemma prod_one_sub_inv_le_sq_odd5 :
    ∀ n : ℕ, (3 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) ≤
      (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 5 : ℕ) : ℝ))) ^ 2
  | 0 => by norm_num
  | n + 1 => by
    rw [Finset.prod_range_succ, mul_pow]
    have ih := prod_one_sub_inv_le_sq_odd5 n
    have h1 : (1 - (1 : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) ^ 2 ≥
        ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * n + 5 : ℕ) : ℝ) := by positivity
      rw [ge_iff_le, div_le_iff₀ hpos]
      have hrew : (1 - (1 : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) =
          ((2 * n + 4 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ) := by
        rw [one_sub_div hpos.ne']
        congr 1
        push_cast
        ring
      rw [hrew, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hpos_prod : (0 : ℝ) ≤ (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 5 : ℕ) : ℝ))) ^ 2 :=
      sq_nonneg _
    have hpos_frac : (0 : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ) := by positivity
    calc
      (3 : ℝ) / ((2 * (n + 1) + 3 : ℕ) : ℝ)
          = (3 : ℝ) / ((2 * n + 3 : ℕ) : ℝ) * (((2 * n + 3 : ℕ) : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) := by
            have hne1 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne3 : ((2 * n + 5 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp
            ring
      _ ≤ (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((2 * i + 5 : ℕ) : ℝ))) ^ 2 *
            (1 - (1 : ℝ) / ((2 * n + 5 : ℕ) : ℝ)) ^ 2 := by
            exact mul_le_mul ih h1 hpos_frac hpos_prod

private lemma tail_harmonic_log_le (a r : ℕ) (ha : 1 ≤ a) (hr : 2 * (r - 1) ≤ a) :
    ∑ j ∈ Finset.range r, (1 : ℝ) / ((a + 2 * j : ℕ) : ℝ) ≤
      (1 : ℝ) / (a : ℝ) + Real.log 2 / 2 := by
  cases r with
  | zero =>
    simp
    positivity
  | succ r =>
    rw [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    have hstep : ∀ j ∈ Finset.range r,
        (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) ≤
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 := by
      intro j _
      have hy : (0 : ℝ) < ((a + 2 * j : ℕ) : ℝ) := by positivity
      have hx : (0 : ℝ) < ((a + 2 * (j + 1) : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ)) ≤
          ((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy hx)
      rw [Real.log_div hy.ne' hx.ne'] at hlog
      have hnum : (1 : ℝ) - ((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) =
          (2 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) := by
        rw [one_sub_div hx.ne']
        congr 1
        push_cast
        ring
      have hhalf : (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) =
          (2 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) / 2 := by ring
      linarith
    have hsum : ∑ j ∈ Finset.range r, (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range r,
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 :=
      Finset.sum_le_sum hstep
    have htele : ∑ j ∈ Finset.range r,
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 =
        (Real.log ((a + 2 * r : ℕ) : ℝ) - Real.log (a : ℝ)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun j => Real.log ((a + 2 * j : ℕ) : ℝ))]
      simp
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hratio : ((a + 2 * r : ℕ) : ℝ) / (a : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hapos]
      norm_cast
      omega
    have hlog2 : Real.log ((a + 2 * r : ℕ) : ℝ) - Real.log (a : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_div (by positivity) hapos.ne']
      exact Real.log_le_log (by positivity) hratio
    linarith

private lemma exp_bound_42_lt_4472 : (42 : ℝ) / 5 < Real.log (4472 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : (Real.exp (42 / 5 : ℝ)) ^ 5 < (4472 : ℝ) ^ 5 := by
    have h5 : (Real.exp (42 / 5 : ℝ)) ^ 5 = Real.exp (42 : ℝ) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h5]
    have h42 : Real.exp (42 : ℝ) = (Real.exp 1) ^ 42 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h42]
    have hlt : (Real.exp 1) ^ 42 < (2.7182818286 : ℝ) ^ 42 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
    exact hlt.trans (by norm_num)
  by_contra! hle
  have hpos : (0 : ℝ) ≤ 4472 := by norm_num
  have := pow_le_pow_left₀ hpos hle 5
  linarith

private lemma exp_bound_56_lt_78020 : (56 : ℝ) / 5 < Real.log (78020 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : (Real.exp (56 / 5 : ℝ)) ^ 5 < (78020 : ℝ) ^ 5 := by
    have h5 : (Real.exp (56 / 5 : ℝ)) ^ 5 = Real.exp (56 : ℝ) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h5]
    have h56 : Real.exp (56 : ℝ) = (Real.exp 1) ^ 56 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h56]
    have hlt : (Real.exp 1) ^ 56 < (2.7182818286 : ℝ) ^ 56 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
    exact hlt.trans (by norm_num)
  by_contra! hle
  have hpos : (0 : ℝ) ≤ 78020 := by norm_num
  have := pow_le_pow_left₀ hpos hle 5
  linarith

private lemma exp_bound_27_lt_15 : (27 : ℝ) / 10 < Real.log (15 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : (Real.exp (27 / 10 : ℝ)) ^ 10 < (15 : ℝ) ^ 10 := by
    have h10 : (Real.exp (27 / 10 : ℝ)) ^ 10 = Real.exp (27 : ℝ) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h10]
    have h27 : Real.exp (27 : ℝ) = (Real.exp 1) ^ 27 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [h27]
    have hlt : (Real.exp 1) ^ 27 < (2.7182818286 : ℝ) ^ 27 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
    exact hlt.trans (by norm_num)
  by_contra! hle
  have hpos : (0 : ℝ) ≤ 15 := by norm_num
  have := pow_le_pow_left₀ hpos hle 10
  linarith

/-! ### 2. Prefix splitting & modular counting -/

private def takePrefixProd : List ℕ → ℕ → ℕ → List ℕ × List ℕ
  | [], _, _ => ([], [])
  | p :: ps, acc, B =>
    if acc * p ≤ B then
      let res := takePrefixProd ps (acc * p) B
      (p :: res.1, res.2)
    else
      ([], p :: ps)

private lemma takePrefixProd_spec :
    ∀ (ps : List ℕ) (acc B : ℕ), (∀ p ∈ ps, 1 ≤ p) → 1 ≤ acc → acc ≤ B →
      let res := takePrefixProd ps acc B
      res.1 ++ res.2 = ps ∧
      acc * res.1.prod ≤ B ∧
      (∀ q ts, res.2 = q :: ts → B < acc * res.1.prod * q)
  | [], acc, B, _, _, haccB => by
    simp [takePrefixProd, haccB]
  | p :: ps, acc, B, hps, hacc1, haccB => by
    dsimp [takePrefixProd]
    split_ifs with h
    · have hp1 : 1 ≤ p := hps p (by simp)
      have hps' : ∀ q ∈ ps, 1 ≤ q := fun q hq => hps q (by simp [hq])
      have ih := takePrefixProd_spec ps (acc * p) B hps' (by nlinarith) h
      rcases ih with ⟨happ, hprod, hhead⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [happ]
      · simpa [List.prod_cons, mul_assoc] using hprod
      · intro q ts hts
        have := hhead q ts hts
        simpa [List.prod_cons, mul_assoc] using this
    · refine ⟨rfl, by simpa using haccB, ?_⟩
      intro q ts hts
      cases hts
      simpa using Nat.lt_of_not_ge h

private lemma list_prod_sq_dvd_of_nodup_primes (n : ℕ) :
    ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime ∧ p ^ 2 ∣ n) → (L.prod) ^ 2 ∣ n
  | [], _, _ => by simp
  | p :: ps, hnd, hprop => by
    rw [List.nodup_cons] at hnd
    have hp := hprop p (by simp)
    have hps := list_prod_sq_dvd_of_nodup_primes n ps hnd.2 (fun q hq => hprop q (by simp [hq]))
    have hcop_prod : Nat.Coprime p ps.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun q hq => ?_
      have hqp := (hprop q (by simp [hq])).1
      have hne : p ≠ q := fun heq => hnd.1 (heq ▸ hq)
      exact (Nat.coprime_primes hp.1 hqp).mpr hne
    have hcop_sq : Nat.Coprime (p ^ 2) (ps.prod ^ 2) := (hcop_prod.pow 2 2)
    rw [List.prod_cons, mul_pow]
    exact hcop_sq.mul_dvd_of_dvd_of_dvd hp.2 hps

private lemma coprime_two_mul_iff_of_odd {j Q : ℕ} (hQ : Q % 2 = 1) :
    Nat.Coprime j (2 * Q) ↔ j % 2 = 1 ∧ Nat.Coprime j Q := by
  have h2Q : Nat.Coprime 2 Q := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hQ
  rw [Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨h2, hq⟩
    exact ⟨Nat.odd_iff.mp (Nat.coprime_two_right.mp h2), hq⟩
  · rintro ⟨hj, hq⟩
    exact ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hj), hq⟩

private lemma card_S_ge (N n Q₁ : ℕ) (hN : 1 ≤ N) (_hQ₁_pos : 1 ≤ Q₁) (hQ₁_odd : Q₁ % 2 = 1) :
    Q₁.totient * ((N - 1) / (2 * Q₁)) ≤
      ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).card := by
  let S := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)
  let B := (N - 1) / (2 * Q₁)
  have hBQ : 2 * Q₁ * B ≤ N - 1 := Nat.mul_div_le (N - 1) (2 * Q₁)
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · let T := (Finset.range B).biUnion fun t =>
        (Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter (fun j => (2 * Q₁).Coprime j)
    have hsub : T ⊆ S := by
      intro j hj
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hj
      rcases hj with ⟨t, htB, ⟨hlo, hhi⟩, hcop⟩
      have hjlt : j < N := by
        have ht1 : t + 1 ≤ B := htB
        have : 1 + 2 * Q₁ * (t + 1) ≤ 1 + 2 * Q₁ * B := by
          gcongr
        omega
      have hcop' := (coprime_two_mul_iff_of_odd hQ₁_odd).mp hcop.symm
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hjlt⟩, by omega, hcop'.2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) fun t =>
        (Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter
          (fun j => (2 * Q₁).Coprime j) := by
      intro t₁ _ t₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t₁ + 1 ≤ t₂ := hlt
        nlinarith [hj₁.1.2, hj₂.1.1]
      · have : t₂ + 1 ≤ t₁ := hgt
        nlinarith [hj₂.1.2, hj₁.1.1]
    have hcardT : T.card = B * Q₁.totient := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ t ∈ Finset.range B,
          ((Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter
            (fun j => (2 * Q₁).Coprime j)).card = Q₁.totient := by
        intro t _
        have heq : 1 + 2 * Q₁ * (t + 1) = (1 + 2 * Q₁ * t) + 2 * Q₁ := by ring
        rw [heq, Nat.filter_coprime_Ico_eq_totient, Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr hQ₁_odd)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc
      Q₁.totient * B = B * Q₁.totient := mul_comm _ _
      _ = T.card := hcardT.symm
      _ ≤ S.card := Finset.card_le_card hsub
  · let U := (Finset.range B).biUnion fun t =>
        (Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter (fun u => Q₁.Coprime u)
    have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) fun t =>
        (Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter (fun u => Q₁.Coprime u) := by
      intro t₁ _ t₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t₁ + 1 ≤ t₂ := hlt
        nlinarith [hu₁.1.2, hu₂.1.1]
      · have : t₂ + 1 ≤ t₁ := hgt
        nlinarith [hu₂.1.2, hu₁.1.1]
    have hcardU : U.card = B * Q₁.totient := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ t ∈ Finset.range B,
          ((Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter
            (fun u => Q₁.Coprime u)).card = Q₁.totient := by
        intro t _
        have heq : 1 + Q₁ * (t + 1) = (1 + Q₁ * t) + Q₁ := by ring
        rw [heq, Nat.filter_coprime_Ico_eq_totient]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hinj : U.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun u => 2 * u) ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Ico] at hu
        rcases hu with ⟨t, htB, ⟨hlo, hhi⟩, hcop⟩
        have hu_le : u ≤ Q₁ * B := by
          have ht1 : t + 1 ≤ B := htB
          have : 1 + Q₁ * (t + 1) ≤ 1 + Q₁ * B := by gcongr
          omega
        have h2u_le : 2 * u ≤ N - 1 := by
          have : 2 * (Q₁ * B) = 2 * Q₁ * B := by ring
          linarith only [hu_le, hBQ, this]
        have h2u_lt : 2 * u < N := by omega
        have h2cop : Nat.Coprime (2 * u) Q₁ :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ₁_odd)).mul_left hcop.symm
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, h2u_lt⟩, by omega, h2cop⟩
      · intro u₁ _ u₂ _ heq
        dsimp only at heq
        omega
    calc
      Q₁.totient * B = B * Q₁.totient := mul_comm _ _
      _ = U.card := hcardU.symm
      _ ≤ S.card := hinj

private lemma nat_dvd_sub_of_mod_eq {a b M : ℕ} (hle : b ≤ a) (h : a % M = b % M) : M ∣ a - b := by
  have hZ : (a : ℤ) % (M : ℤ) = (b : ℤ) % (M : ℤ) := by exact_mod_cast h
  have hdvd : (M : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
  rw [← Int.ofNat_sub hle] at hdvd
  exact Int.natCast_dvd_natCast.mp hdvd

private lemma card_S_filter_modEq_le (N n Q₁ M r : ℕ)
    (hQ₁_pos : 1 ≤ Q₁) (hQ₁_odd : Q₁ % 2 = 1)
    (hM_pos : 1 ≤ M) (hcop : Nat.Coprime M (2 * Q₁)) :
    (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).filter
      (fun j => j % M = r % M)).card ≤ Q₁.totient * ((N - 1) / (2 * Q₁ * M) + 1) := by
  let Ssub := ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).filter
    (fun j => j % M = r % M)
  by_cases hne : Ssub.Nonempty
  · let j₀ := Ssub.min' hne
    have hj₀ : j₀ ∈ Ssub := Finset.min'_mem Ssub hne
    have hj₀_ge : 1 ≤ j₀ := by
      simp only [Ssub, Finset.mem_filter, Finset.mem_Ico] at hj₀
      exact hj₀.1.1.1
    have hM_odd : M % 2 = 1 := by
      have : Nat.Coprime M 2 := (Nat.coprime_mul_iff_right.mp hcop).1
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp this)
    have h2M_pos : 0 < 2 * M := by omega
    let K := (N - 1) / (2 * Q₁ * M) + 1
    let Blocks := (Finset.range K).biUnion fun b =>
        (Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)
    have hmap_Ssub : Ssub.card ≤ Blocks.card := by
      refine Finset.card_le_card_of_injOn (fun j => (j - j₀) / (2 * M)) ?_ ?_
      · intro j hj
        have hle : j₀ ≤ j := Finset.min'_le Ssub j hj
        simp only [Ssub, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj hj₀
        have hdvd2 : 2 ∣ j - j₀ := by omega
        have hdvdM : M ∣ j - j₀ := nat_dvd_sub_of_mod_eq hle (hj.2.trans hj₀.2.symm)
        have h2M_dvd : 2 * M ∣ j - j₀ :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd2 hdvdM
        have hjeq : j₀ + 2 * M * ((j - j₀) / (2 * M)) = j := by
          rw [Nat.mul_div_cancel' h2M_dvd]
          omega
        have ht_le : (j - j₀) / (2 * M) ≤ (N - 1) / (2 * M) := by
          apply Nat.div_le_div_right
          omega
        have ht_lt : (j - j₀) / (2 * M) < K * Q₁ := by
          have hdiv_div : (N - 1) / (2 * M) / Q₁ = (N - 1) / (2 * Q₁ * M) := by
            rw [Nat.div_div_eq_div_mul, show 2 * M * Q₁ = 2 * Q₁ * M by ring]
          have hlt := Nat.lt_div_mul_add hQ₁_pos (a := (N - 1) / (2 * M))
          rw [hdiv_div] at hlt
          dsimp [K]
          nlinarith
        let t := (j - j₀) / (2 * M)
        let b := t / Q₁
        have hbK : b < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have ht_lo : b * Q₁ ≤ t := by
          rw [mul_comm]
          exact Nat.mul_div_le t Q₁
        have ht_hi : t < (b + 1) * Q₁ := by
          have := Nat.lt_div_mul_add hQ₁_pos (a := t)
          nlinarith [show Q₁ * (t / Q₁) = b * Q₁ by dsimp [b]; ring]
        simp only [Blocks, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Ico]
        exact ⟨b, hbK, ⟨ht_lo, ht_hi⟩, by simpa [t, hjeq] using hj.1.2.2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have hle₁ := Finset.min'_le Ssub j₁ hj₁
        have hle₂ := Finset.min'_le Ssub j₂ hj₂
        simp only [Ssub, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂ hj₀
        have hdvd₂₁ : 2 ∣ j₁ - j₀ := by omega
        have hdvd₂₂ : 2 ∣ j₂ - j₀ := by omega
        have hdvdM₁ : M ∣ j₁ - j₀ := nat_dvd_sub_of_mod_eq hle₁ (hj₁.2.trans hj₀.2.symm)
        have hdvdM₂ : M ∣ j₂ - j₀ := nat_dvd_sub_of_mod_eq hle₂ (hj₂.2.trans hj₀.2.symm)
        have h2M₁ := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd₂₁ hdvdM₁
        have h2M₂ := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd₂₂ hdvdM₂
        have heq₁ : j₁ - j₀ = 2 * M * ((j₁ - j₀) / (2 * M)) := (Nat.mul_div_cancel' h2M₁).symm
        have heq₂ : j₂ - j₀ = 2 * M * ((j₂ - j₀) / (2 * M)) := (Nat.mul_div_cancel' h2M₂).symm
        have hdiff_eq : j₁ - j₀ = j₂ - j₀ := by rw [heq₁, heq₂, heq]
        omega
    have hcop_2MQ₁ : Nat.Coprime (2 * M) Q₁ := by
      have h2Q₁ : Nat.Coprime 2 Q₁ := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ₁_odd)
      have hMQ₁ : Nat.Coprime M Q₁ := (Nat.coprime_mul_iff_right.mp hcop).2
      exact h2Q₁.mul_left hMQ₁
    have hblock : ∀ b : ℕ,
        ((Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter
          (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)).card ≤ Q₁.totient := by
      intro b
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_le_card_of_injOn (fun t => (j₀ + 2 * M * t) % Q₁) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ₁_pos), ?_⟩
        unfold Nat.Coprime
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact ht.2
      · have hinj_le : ∀ t₁ t₂ : ℕ, b * Q₁ ≤ t₁ → t₁ < (b + 1) * Q₁ →
            b * Q₁ ≤ t₂ → t₂ < (b + 1) * Q₁ →
            (j₀ + 2 * M * t₁) % Q₁ = (j₀ + 2 * M * t₂) % Q₁ → t₁ ≤ t₂ → t₁ = t₂ := by
          intro t₁ t₂ ht1l ht1r ht2l ht2r heq hle
          have hdvdQ₁ : Q₁ ∣ 2 * M * (t₂ - t₁) := by
            have hle_sum : j₀ + 2 * M * t₁ ≤ j₀ + 2 * M * t₂ := by nlinarith
            have hsub_eq : (j₀ + 2 * M * t₂) - (j₀ + 2 * M * t₁) = 2 * M * (t₂ - t₁) := by
              have : 2 * M * t₂ = 2 * M * t₁ + 2 * M * (t₂ - t₁) := by
                rw [← mul_add, Nat.add_sub_cancel' hle]
              omega
            rw [← hsub_eq]
            exact nat_dvd_sub_of_mod_eq hle_sum heq.symm
          have hdvd_t : Q₁ ∣ t₂ - t₁ := hcop_2MQ₁.symm.dvd_of_dvd_mul_left hdvdQ₁
          have hlt_Q₁ : t₂ - t₁ < Q₁ := by
            rw [add_mul, one_mul] at ht2r
            omega
          have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t hlt_Q₁
          omega
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
        rcases le_total t₁ t₂ with hle | hle
        · exact hinj_le t₁ t₂ ht₁.1.1 ht₁.1.2 ht₂.1.1 ht₂.1.2 heq hle
        · exact (hinj_le t₂ t₁ ht₂.1.1 ht₂.1.2 ht₁.1.1 ht₁.1.2 heq.symm hle).symm
    have hBlocks : Blocks.card ≤ K * Q₁.totient := by
      calc
        Blocks.card ≤ ∑ b ∈ Finset.range K,
            ((Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter
              (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Finset.range K, Q₁.totient := Finset.sum_le_sum fun b _ => hblock b
        _ = K * Q₁.totient := by simp
    exact hmap_Ssub.trans (hBlocks.trans_eq (mul_comm K Q₁.totient))
  · change Ssub.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_Ico_modEq_le (N M r : ℕ) (_hM : 1 ≤ M) :
    ((Finset.Ico 1 N).filter (fun j => j % M = r % M)).card ≤ (N - 1) / M + 1 := by
  let S := (Finset.Ico 1 N).filter (fun j => j % M = r % M)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
    have hj₀_ge : 1 ≤ j₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀).1).1
    have hinj : S.card ≤ (Finset.range ((N - 1) / M + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun j => (j - j₀) / M) ?_ ?_
      · intro j hj
        have hle := Finset.min'_le S j hj
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj hj₀ ⊢
        have hlt : (j - j₀) / M ≤ (N - 1) / M := by
          apply Nat.div_le_div_right
          omega
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have hle₁ := Finset.min'_le S j₁ hj₁
        have hle₂ := Finset.min'_le S j₂ hj₂
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂ hj₀
        have hdvd₁ : M ∣ j₁ - j₀ := nat_dvd_sub_of_mod_eq hle₁ (hj₁.2.trans hj₀.2.symm)
        have hdvd₂ : M ∣ j₂ - j₀ := nat_dvd_sub_of_mod_eq hle₂ (hj₂.2.trans hj₀.2.symm)
        have h1 : j₁ - j₀ = M * ((j₁ - j₀) / M) := (Nat.mul_div_cancel' hdvd₁).symm
        have h2 : j₂ - j₀ = M * ((j₂ - j₀) / M) := (Nat.mul_div_cancel' hdvd₂).symm
        have hdiff : j₁ - j₀ = j₂ - j₀ := by rw [h1, h2, heq]
        omega
    simpa using hinj
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 3. Quadratic residues mod p^2 -/

private lemma mod_sq_roots_pair {n p r₁ r₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n)
    (hr₁ : r₁ < p ^ 2) (hr₂ : r₂ < p ^ 2)
    (heq₁ : r₁ ^ 2 % p ^ 2 = n % p ^ 2) (heq₂ : r₂ ^ 2 % p ^ 2 = n % p ^ 2) :
    r₁ = r₂ ∨ r₁ + r₂ = p ^ 2 := by
  have hndvd_r₁ : ¬ p ∣ r₁ := by
    intro h
    have hsq : p ^ 2 ∣ r₁ ^ 2 := pow_dvd_pow_of_dvd h 2
    have hmod : n % p ^ 2 = 0 := by
      rw [← heq₁]
      exact Nat.mod_eq_zero_of_dvd hsq
    exact hndvd (Nat.dvd_of_mod_eq_zero hmod)
  have hr₁_pos : 0 < r₁ := by
    by_contra h0
    have : r₁ = 0 := by omega
    subst this
    exact hndvd_r₁ (dvd_zero p)
  have hr₂_pos : 0 < r₂ := by
    by_contra h0
    have : r₂ = 0 := by omega
    subst this
    have : n % p ^ 2 = 0 := by simpa using heq₂.symm
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have hdiffZ : ((p ^ 2 : ℕ) : ℤ) ∣ ((r₁ : ℤ) - r₂) * ((r₁ : ℤ) + r₂) := by
    have hmodZ : ((r₁ : ℤ) ^ 2) % ((p ^ 2 : ℕ) : ℤ) = ((r₂ : ℤ) ^ 2) % ((p ^ 2 : ℕ) : ℤ) := by
      have : r₁ ^ 2 % p ^ 2 = r₂ ^ 2 % p ^ 2 := heq₁.trans heq₂.symm
      exact_mod_cast this
    have hdvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    have hfac : (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 = ((r₁ : ℤ) - r₂) * ((r₁ : ℤ) + r₂) := by ring
    rwa [← hfac]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_both : ¬ ((p : ℤ) ∣ (r₁ : ℤ) - r₂) ∨ ¬ ((p : ℤ) ∣ (r₁ : ℤ) + r₂) := by
    by_contra hboth
    push Not at hboth
    have hsum : (p : ℤ) ∣ 2 * (r₁ : ℤ) := by
      have hsum_eq : ((r₁ : ℤ) - r₂) + ((r₁ : ℤ) + r₂) = 2 * (r₁ : ℤ) := by ring
      rw [← hsum_eq]
      exact dvd_add hboth.1 hboth.2
    rcases hpZ.dvd_or_dvd hsum with h2 | hr1
    · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) this
      have := hp.two_le
      omega
    · exact hndvd_r₁ (Int.natCast_dvd_natCast.mp hr1)
  rcases hnot_both with hcop | hcop
  · have hiscop : IsCoprime ((p : ℤ) ^ 2) ((r₁ : ℤ) - r₂) := by
      rw [IsCoprime.pow_left_iff (by norm_num)]
      exact hpZ.irreducible.coprime_iff_not_dvd.mpr hcop
    have hdvd_add : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁ : ℤ) + r₂ := by
      push_cast at hdiffZ ⊢
      exact hiscop.dvd_of_dvd_mul_left hdiffZ
    have hpos_add : 0 < (r₁ : ℤ) + r₂ := by omega
    have hle_add := Int.le_of_dvd hpos_add hdvd_add
    have hlt_2p2 : (r₁ : ℤ) + r₂ < 2 * ((p ^ 2 : ℕ) : ℤ) := by omega
    rcases hdvd_add with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    have hsumZ : (r₁ : ℤ) + r₂ = ((p ^ 2 : ℕ) : ℤ) := by
      rw [hk1, mul_one] at hk
      exact hk
    right
    exact_mod_cast hsumZ
  · have hiscop : IsCoprime ((p : ℤ) ^ 2) ((r₁ : ℤ) + r₂) := by
      rw [IsCoprime.pow_left_iff (by norm_num)]
      exact hpZ.irreducible.coprime_iff_not_dvd.mpr hcop
    have hdvd_sub : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁ : ℤ) - r₂ := by
      push_cast at hdiffZ ⊢
      exact hiscop.dvd_of_dvd_mul_right hdiffZ
    rcases hdvd_sub with ⟨k, hk⟩
    have hp2_posZ : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
    have hr₁Z : (r₁ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr₁
    have hr₂Z : (r₂ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr₂
    have hr₁_nn : (0 : ℤ) ≤ (r₁ : ℤ) := Int.natCast_nonneg r₁
    have hr₂_nn : (0 : ℤ) ≤ (r₂ : ℤ) := Int.natCast_nonneg r₂
    have hk0 : k = 0 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_le : k ≤ -1 := by omega
        nlinarith only [hk, hk_le, hr₁Z, hr₂Z, hr₁_nn, hr₂_nn, hp2_posZ]
      · have hk_ge : 1 ≤ k := by omega
        nlinarith only [hk, hk_ge, hr₁Z, hr₂Z, hr₁_nn, hr₂_nn, hp2_posZ]
    have heqZ : (r₁ : ℤ) = (r₂ : ℤ) := by
      rw [hk0, mul_zero] at hk
      omega
    left
    exact_mod_cast heqZ

private lemma card_mod_sq_roots_le_two (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n) :
    ((Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)).card ≤ 2 := by
  let R := (Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)
  by_cases hne : R.Nonempty
  · obtain ⟨r₁, hr₁⟩ := hne
    have hsub : R ⊆ ({r₁, p ^ 2 - r₁} : Finset ℕ) := by
      intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_range] at hr hr₁
      rcases mod_sq_roots_pair hp hp2 hndvd hr₁.1 hr.1 hr₁.2 hr.2 with rfl | heq
      · simp
      · simp [show r = p ^ 2 - r₁ by omega]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · change R.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma card_S_bad_prime_le_one (N n Q₁ p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n) (hNp : N < p ^ 2) (hNsq : N ^ 2 ≤ n) :
    ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2)).card ≤ 1 := by
  let B := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2)
  by_cases hle1 : B.card ≤ 1
  · exact hle1
  · exfalso
    have hgt : 1 < B.card := by omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
    have hj₁_lt : j₁ < p ^ 2 := lt_trans hj₁.1.2 hNp
    have hj₂_lt : j₂ < p ^ 2 := lt_trans hj₂.1.2 hNp
    have hmod₁ : j₁ ^ 2 % p ^ 2 = n % p ^ 2 := by
      have hsq : j₁ ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hj₁.1.2 (by norm_num)) hNsq
      rcases hj₁.2.2.2 with ⟨k, hk⟩
      have hn : n = j₁ ^ 2 + p ^ 2 * k := by omega
      rw [hn, Nat.add_mul_mod_self_left]
    have hmod₂ : j₂ ^ 2 % p ^ 2 = n % p ^ 2 := by
      have hsq : j₂ ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hj₂.1.2 (by norm_num)) hNsq
      rcases hj₂.2.2.2 with ⟨k, hk⟩
      have hn : n = j₂ ^ 2 + p ^ 2 * k := by omega
      rw [hn, Nat.add_mul_mod_self_left]
    rcases mod_sq_roots_pair hp hp2 hndvd hj₁_lt hj₂_lt hmod₁ hmod₂ with heq | hsum
    · exact hne heq
    · have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact False.elim (hp2 rfl)
        · exact h
      have hp2odd : p ^ 2 % 2 = 1 := by
        rw [pow_two, Nat.mul_mod, hpodd]
      have hpar1 := hj₁.2.1
      have hpar2 := hj₂.2.1
      omega

/-! ### 4. Jarnik 3-point concavity bound for p > N / 3 -/

private lemma jarnik_grid_sum_le (T w K : ℕ) (hw : 1 ≤ w) (hKw : K * w ≤ T - 1) :
    2 * w * (∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b)) ≤ T ^ 2 := by
  by_cases hK0 : K = 0
  · subst hK0
    simp
  have hK1 : 1 ≤ K := by omega
  have hwT : w ≤ T - 1 := by
    have : 1 * w ≤ K * w := Nat.mul_le_mul_right w hK1
    omega
  have hT1 : 1 ≤ T := by omega
  have hid : ∀ k : ℕ, k * w ≤ T - 1 →
      (2 : ℤ) * (w : ℤ) * (∑ b ∈ Finset.Icc 1 k, ((T : ℤ) - 1 - (w : ℤ) * (b : ℤ))) =
        (w : ℤ) * (k : ℤ) * (2 * ((T : ℤ) - 1) - (w : ℤ) * (k : ℤ) - (w : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k * w ≤ T - 1 := by nlinarith [Nat.zero_le w]
      have ih' := ih hk'
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih']
      push_cast
      ring
  have hcast_sum : ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ) =
      ∑ b ∈ Finset.Icc 1 K, ((T : ℤ) - 1 - (w : ℤ) * (b : ℤ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbK : b ≤ K := (Finset.mem_Icc.mp hb).2
    have hle : w * b ≤ T - 1 := by nlinarith
    omega
  have hidK := hid K hKw
  have h4 : 4 * ((2 : ℤ) * (w : ℤ) * ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ)) ≤
      4 * ((T : ℤ) ^ 2) := by
    rw [hcast_sum, hidK]
    set X : ℤ := (w : ℤ) * (K : ℤ)
    set Y : ℤ := 2 * ((T : ℤ) - 1) - X - (w : ℤ)
    have hX_nonneg : 0 ≤ X := by positivity
    have hX_le : X ≤ (T : ℤ) - 1 := by
      dsimp [X]
      exact_mod_cast (by simpa [mul_comm] using hKw : w * K ≤ T - 1)
    have hw_le : (w : ℤ) ≤ (T : ℤ) - 1 := by exact_mod_cast hwT
    have hY_nonneg : 0 ≤ Y := by dsimp [Y]; omega
    have hXY : X + Y ≤ 2 * (T : ℤ) := by dsimp [X, Y]; omega
    have hsum_nonneg : 0 ≤ X + Y := by omega
    have hsq : 4 * (X * Y) ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have hsq2 : (X + Y) ^ 2 ≤ (2 * (T : ℤ)) ^ 2 := by nlinarith
    linarith
  exact_mod_cast (by linarith : (2 : ℤ) * (w : ℤ) * ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ) ≤ (T : ℤ) ^ 2)

private def hasOddPrimeRep (N n m j : ℕ) : Bool :=
  decide (0 < ((Finset.range (N + 1)).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ j ^ 2 + m * p ^ 2 = n)).card)

private lemma hasOddPrimeRep_iff (N n m j : ℕ) :
    hasOddPrimeRep N n m j = true ↔
      ∃ p ∈ Finset.range (N + 1), p.Prime ∧ p ≠ 2 ∧ j ^ 2 + m * p ^ 2 = n := by
  unfold hasOddPrimeRep
  rw [decide_eq_true_eq, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

private lemma jarnik_bound_m (N n m T : ℕ)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (_hNsq : N ^ 2 ≤ n) (hn_lt : n < (N + 1) ^ 2)
    (hT_pos : 1 ≤ T) (hT_cube : T ^ 3 ≤ m.sqrt * N) :
    ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
      hasOddPrimeRep N n m j = true)).card ≤ 1 + (3 * N) / (2 * T) := by
  let Em := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ hasOddPrimeRep N n m j = true)
  by_cases hcard1 : Em.card ≤ 1
  · exact hcard1.trans (Nat.le_add_right 1 _)
  · let L := Em.sort (· ≤ ·)
    have hL_len : L.length = Em.card := Em.length_sort _
    have hL_nodup : L.Nodup := Em.sort_nodup _
    have hL_sorted : L.Pairwise (· ≤ ·) := Em.pairwise_sort _
    have hL_strict : L.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => by
        have heq : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
          List.nodup_iff_injective_getElem.mp hL_nodup h
        simp only [Fin.mk.injEq] at heq
        omega
      exact lt_of_le_of_ne hle hne
    let t := Em.card - 1
    have ht_pos : 1 ≤ t := by omega
    have hLt : t + 1 = L.length := by omega
    let x : ℕ → ℕ := fun i => L.getD i 0
    let y : ℕ → ℕ := fun i => Nat.sqrt ((n - (x i) ^ 2) / m)
    have hx_mem : ∀ i ≤ t, x i ∈ Em := by
      intro i hi
      have hlt : i < L.length := by omega
      have : x i = L[i] := by simp [x, List.getD_eq_getElem?_getD, hlt]
      rw [this, ← Em.mem_sort (· ≤ ·)]
      exact List.getElem_mem hlt
    have hxy_prop : ∀ i ≤ t, 1 ≤ x i ∧ x i < N ∧ (x i) % 2 ≠ n % 2 ∧
        (y i).Prime ∧ (y i) ≠ 2 ∧ (y i) % 2 = 1 ∧ (x i) ^ 2 + m * (y i) ^ 2 = n := by
      intro i hi
      have hmem := hx_mem i hi
      simp only [Em, Finset.mem_filter, Finset.mem_Ico] at hmem
      rcases hmem with ⟨⟨h1, hN'⟩, hpar, hrep⟩
      rw [hasOddPrimeRep_iff] at hrep
      rcases hrep with ⟨p, _, hp, hp2, heq⟩
      have hdiv : (n - (x i) ^ 2) / m = p ^ 2 := by
        have hsub : n - (x i) ^ 2 = m * p ^ 2 := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      have hy_eq : y i = p := by simp [y, hdiv, Nat.sqrt_eq']
      have hyodd : (y i) % 2 = 1 := by
        rw [hy_eq]
        rcases hp.eq_two_or_odd with rfl | h
        · exact False.elim (hp2 rfl)
        · exact h
      exact ⟨h1, hN', hpar, hy_eq ▸ hp, hy_eq ▸ hp2, hyodd, hy_eq ▸ heq⟩
    have hx_lt : ∀ i j, i < j → j ≤ t → x i < x j := by
      intro i j hij hj
      have hiL : i < L.length := by omega
      have hjL : j < L.length := by omega
      have hxi : x i = L[i] := by simp [x, List.getD_eq_getElem?_getD, hiL]
      have hxj : x j = L[j] := by simp [x, List.getD_eq_getElem?_getD, hjL]
      rw [hxi, hxj]
      exact List.pairwise_iff_getElem.mp hL_strict i j hiL hjL hij
    have hy_gt : ∀ i j, i < j → j ≤ t → y j < y i := by
      intro i j hij hj
      have hi := hxy_prop i (by omega)
      have hj' := hxy_prop j hj
      have hxl := hx_lt i j hij hj
      have hxsq : (x i) ^ 2 < (x j) ^ 2 := Nat.pow_lt_pow_left hxl (by norm_num)
      have hysq : m * (y j) ^ 2 < m * (y i) ^ 2 := by nlinarith [hi.2.2.2.2.2.2, hj'.2.2.2.2.2.2]
      have hysq' : (y j) ^ 2 < (y i) ^ 2 := Nat.lt_of_mul_lt_mul_left hysq
      by_contra! hle
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left hle 2)) hysq'
    let u : ℕ → ℕ := fun i => (x (i + 1) - x i) / 2
    let v : ℕ → ℕ := fun i => (y i - y (i + 1)) / 2
    have huv_step : ∀ i < t, 1 ≤ u i ∧ 1 ≤ v i ∧
        x (i + 1) = x i + 2 * u i ∧ y i = y (i + 1) + 2 * v i := by
      intro i hit
      have hi := hxy_prop i (by omega)
      have hi1 := hxy_prop (i + 1) (by omega)
      have hxl := hx_lt i (i + 1) (by omega) (by omega)
      have hyl := hy_gt i (i + 1) (by omega) (by omega)
      have hx2 : 2 ∣ x (i + 1) - x i := by omega
      have hy2 : 2 ∣ y i - y (i + 1) := by omega
      have hu_def : 2 * u i = x (i + 1) - x i := by
        dsimp [u]; exact Nat.mul_div_cancel' hx2
      have hv_def : 2 * v i = y i - y (i + 1) := by
        dsimp [v]; exact Nat.mul_div_cancel' hy2
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hslope_adj : ∀ i, i + 1 < t → v i * u (i + 1) < u i * v (i + 1) := by
      intro i hi1
      have hs0 := huv_step i (by omega)
      have hs1 := huv_step (i + 1) hi1
      have hp0 := hxy_prop i (by omega)
      have hp1 := hxy_prop (i + 1) (by omega)
      have hp2 := hxy_prop (i + 2) (by omega)
      have hxl := hx_lt i (i + 2) (by omega) (by omega)
      have hyl := hy_gt i (i + 2) (by omega) (by omega)
      have hsq_eq : ∀ a b c d u' v' : ℕ,
          a ^ 2 + m * c ^ 2 = n → b ^ 2 + m * d ^ 2 = n →
          b = a + 2 * u' → c = d + 2 * v' →
          u' * (a + b) = m * v' * (c + d) := by
        intro a b c d u' v' ha hb hbu hcv
        have hL : n = a ^ 2 + m * d ^ 2 + 2 * (m * v' * (c + d)) := by
          rw [← ha, hcv]; ring
        have hR : n = a ^ 2 + m * d ^ 2 + 2 * (u' * (a + b)) := by
          rw [← hb, hbu]; ring
        linarith only [hL, hR]
      have h1 : u i * (x i + x (i + 1)) = m * v i * (y i + y (i + 1)) :=
        hsq_eq (x i) (x (i + 1)) (y i) (y (i + 1)) (u i) (v i)
          hp0.2.2.2.2.2.2 hp1.2.2.2.2.2.2 hs0.2.2.1 hs0.2.2.2
      have h2 : u (i + 1) * (x (i + 1) + x (i + 2)) = m * v (i + 1) * (y (i + 1) + y (i + 2)) :=
        hsq_eq (x (i + 1)) (x (i + 2)) (y (i + 1)) (y (i + 2)) (u (i + 1)) (v (i + 1))
          hp1.2.2.2.2.2.2 hp2.2.2.2.2.2.2 hs1.2.2.1 hs1.2.2.2
      have hsum_x : x i + x (i + 1) < x (i + 1) + x (i + 2) := by omega
      have hsum_y : y (i + 1) + y (i + 2) < y i + y (i + 1) := by omega
      have hpos_y : 0 < y (i + 1) + y (i + 2) := by
        have := hp1.2.2.2.1.pos; omega
      have hpos_x : 0 < x (i + 1) + x (i + 2) := by omega
      have hstrict1 : (x i + x (i + 1)) * (y (i + 1) + y (i + 2)) <
          (x (i + 1) + x (i + 2)) * (y i + y (i + 1)) :=
        ((Nat.mul_lt_mul_right hpos_y).mpr hsum_x).trans ((Nat.mul_lt_mul_left hpos_x).mpr hsum_y)
      have hu_pos : 0 < u i * u (i + 1) := Nat.mul_pos (by omega) (by omega)
      have hmul_u := (Nat.mul_lt_mul_left hu_pos).mpr hstrict1
      have hL : v i * u (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2))) =
          u i * u (i + 1) * ((x i + x (i + 1)) * (y (i + 1) + y (i + 2))) := by
        calc
          v i * u (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2)))
              = (m * v i * (y i + y (i + 1))) * u (i + 1) * (y (i + 1) + y (i + 2)) := by ring
          _ = (u i * (x i + x (i + 1))) * u (i + 1) * (y (i + 1) + y (i + 2)) := by rw [← h1]
          _ = u i * u (i + 1) * ((x i + x (i + 1)) * (y (i + 1) + y (i + 2))) := by ring
      have hR : u i * v (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2))) =
          u i * u (i + 1) * ((x (i + 1) + x (i + 2)) * (y i + y (i + 1))) := by
        calc
          u i * v (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2)))
              = u i * (m * v (i + 1) * (y (i + 1) + y (i + 2))) * (y i + y (i + 1)) := by ring
          _ = u i * (u (i + 1) * (x (i + 1) + x (i + 2))) * (y i + y (i + 1)) := by rw [← h2]
          _ = u i * u (i + 1) * ((x (i + 1) + x (i + 2)) * (y i + y (i + 1))) := by ring
      rw [← hL, ← hR] at hmul_u
      exact Nat.lt_of_mul_lt_mul_right hmul_u
    have hslope : ∀ i j, i < j → j < t → v i * u j < u i * v j := by
      intro i j hij hjt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      induction d with
      | zero => exact hslope_adj i hjt
      | succ d ih =>
        have ih' : v i * u (i + 1 + d) < u i * v (i + 1 + d) := by
          simpa only [show i + 1 + d = i + d + 1 by omega] using ih (by omega) (by omega)
        have hadj := hslope_adj (i + 1 + d) (by omega)
        have hmid := huv_step (i + 1 + d) (by omega)
        have hmul : v i * u (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) <
            u i * v (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) := by
          calc
            v i * u (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d))
                = (v i * u (i + 1 + d)) * (v (i + 1 + d) * u (i + 1 + d + 1)) := by ring
            _ < (u i * v (i + 1 + d)) * (u (i + 1 + d) * v (i + 1 + d + 1)) := by
                exact Nat.mul_lt_mul_of_lt_of_lt ih' hadj
            _ = u i * v (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) := by ring
        simpa only [show i + (d + 1) + 1 = i + 1 + d + 1 by omega] using
          Nat.lt_of_mul_lt_mul_right hmul
    let g : ℕ → ℕ := fun i => Nat.gcd (u i) (v i)
    let red : ℕ → ℕ × ℕ := fun i => (u i / g i, v i / g i)
    have hred_prop : ∀ i < t, 1 ≤ (red i).1 ∧ 1 ≤ (red i).2 ∧
        (red i).1 ≤ u i ∧ (red i).2 ≤ v i ∧
        (red i).1 * g i = u i ∧ (red i).2 * g i = v i := by
      intro i hit
      have hs := huv_step i hit
      have hg_pos : 0 < g i := Nat.gcd_pos_of_pos_left (v i) (by omega)
      have hdu : g i ∣ u i := Nat.gcd_dvd_left (u i) (v i)
      have hdv : g i ∣ v i := Nat.gcd_dvd_right (u i) (v i)
      have h1 : (red i).1 * g i = u i := Nat.div_mul_cancel hdu
      have h2 : (red i).2 * g i = v i := Nat.div_mul_cancel hdv
      refine ⟨?_, ?_, Nat.div_le_self _ _, Nat.div_le_self _ _, h1, h2⟩
      · by_contra! h0
        have : (red i).1 = 0 := by omega
        rw [this, zero_mul] at h1
        omega
      · by_contra! h0
        have : (red i).2 = 0 := by omega
        rw [this, zero_mul] at h2
        omega
    have hred_inj : Set.InjOn red (Finset.range t) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hsl := hslope i j hlt hj
        have hpi := hred_prop i hi
        have hpj := hred_prop j hj
        have heq1 : (red i).1 = (red j).1 := congrArg Prod.fst heq
        have heq2 : (red i).2 = (red j).2 := congrArg Prod.snd heq
        have hcross : v i * u j = u i * v j := by
          calc
            v i * u j = ((red i).2 * g i) * ((red j).1 * g j) := by rw [hpi.2.2.2.2.2, hpj.2.2.2.2.1]
            _ = ((red j).2 * g i) * ((red i).1 * g j) := by rw [heq1, heq2]
            _ = ((red i).1 * g i) * ((red j).2 * g j) := by ring
            _ = u i * v j := by rw [hpi.2.2.2.2.1, hpj.2.2.2.2.2]
        omega
      · rfl
      · exfalso
        have hsl := hslope j i hgt hi
        have hpi := hred_prop i hi
        have hpj := hred_prop j hj
        have heq1 : (red i).1 = (red j).1 := congrArg Prod.fst heq
        have heq2 : (red i).2 = (red j).2 := congrArg Prod.snd heq
        have hcross : v j * u i = u j * v i := by
          calc
            v j * u i = ((red j).2 * g j) * ((red i).1 * g i) := by rw [hpj.2.2.2.2.2, hpi.2.2.2.2.1]
            _ = ((red i).2 * g j) * ((red j).1 * g i) := by rw [heq1, heq2]
            _ = ((red j).1 * g j) * ((red i).2 * g i) := by ring
            _ = u j * v i := by rw [hpj.2.2.2.2.1, hpi.2.2.2.2.2]
        omega
    let w := m.sqrt
    have hw_pos : 1 ≤ w := Nat.le_sqrt.mpr (by simpa using hm)
    have hw_sq : w ^ 2 ≤ m := Nat.sqrt_le' m
    let A := (Finset.range t).filter (fun i => (red i).1 + w * (red i).2 < T)
    let B := (Finset.range t).filter (fun i => T ≤ (red i).1 + w * (red i).2)
    have ht_sum : t = A.card + B.card := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [A, B, Finset.mem_filter] at hi₁ hi₂
        omega
      have hunion : A ∪ B = Finset.range t := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_ge ((red i).1 + w * (red i).2) T with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      rw [← Finset.card_range t, ← hunion, Finset.card_union_of_disjoint hdisj]
    have hA : 2 * w * A.card ≤ T ^ 2 := by
      let K := (T - 1) / w
      let Grid := (Finset.Icc 1 K).biUnion fun b =>
          (Finset.Ico 1 (T - w * b)).image (fun a => (a, b))
      have hA_sub : A.card ≤ Grid.card := by
        refine Finset.card_le_card_of_injOn red ?_ ?_
        · intro i hi
          simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
          have hp := hred_prop i hi.1
          have hbw : w * (red i).2 ≤ T - 1 := by omega
          have hbK : (red i).2 ≤ K := by
            rw [mul_comm] at hbw
            exact Nat.le_div_iff_mul_le hw_pos |>.mpr hbw
          have ha_lt : (red i).1 < T - w * (red i).2 := by omega
          simp only [Grid, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_image, Finset.mem_Ico]
          exact ⟨(red i).2, ⟨hp.2.1, hbK⟩, (red i).1, ⟨hp.1, ha_lt⟩, rfl⟩
        · intro i hi j hj heq
          exact hred_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
      have hGrid_card : Grid.card ≤ ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) := by
        calc
          Grid.card ≤ ∑ b ∈ Finset.Icc 1 K,
              ((Finset.Ico 1 (T - w * b)).image (fun a => (a, b))).card := Finset.card_biUnion_le
          _ ≤ ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hcard_img : ((Finset.Ico 1 (T - w * b)).image (fun a => (a, b))).card ≤
                  (Finset.Ico 1 (T - w * b)).card := Finset.card_image_le
              exact hcard_img.trans (by simp [Nat.card_Ico]; omega)
      have hKw : K * w ≤ T - 1 := Nat.div_mul_le_self (T - 1) w
      have hj := jarnik_grid_sum_le T w K hw_pos hKw
      have hmul : 2 * w * A.card ≤ 2 * w * ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) :=
        Nat.mul_le_mul_left (2 * w) (hA_sub.trans hGrid_card)
      exact hmul.trans hj
    have hB : T * B.card ≤ N := by
      have hsum_B : T * B.card ≤ ∑ i ∈ B, ((red i).1 + w * (red i).2) := by
        calc
          T * B.card = ∑ _i ∈ B, T := by simp [mul_comm]
          _ ≤ ∑ i ∈ B, ((red i).1 + w * (red i).2) := by
              refine Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      have hsum_uv : ∑ i ∈ B, ((red i).1 + w * (red i).2) ≤
          ∑ i ∈ Finset.range t, u i + w * ∑ i ∈ Finset.range t, v i := by
        calc
          ∑ i ∈ B, ((red i).1 + w * (red i).2)
              ≤ ∑ i ∈ B, (u i + w * v i) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi' : i < t := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                have hp := hred_prop i hi'
                nlinarith [hp.2.2.1, hp.2.2.2.1]
          _ ≤ ∑ i ∈ Finset.range t, (u i + w * v i) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
                exact Finset.filter_subset _ _
          _ = ∑ i ∈ Finset.range t, u i + w * ∑ i ∈ Finset.range t, v i := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
      have htele_u : ∀ k ≤ t, 2 * ∑ i ∈ Finset.range k, u i + x 0 = x k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by omega)
          have hs := huv_step k (by omega)
          rw [Finset.sum_range_succ, mul_add]
          omega
      have htele_v : ∀ k ≤ t, 2 * ∑ i ∈ Finset.range k, v i + y k = y 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by omega)
          have hs := huv_step k (by omega)
          rw [Finset.sum_range_succ, mul_add]
          omega
      have hu_bound : 2 * ∑ i ∈ Finset.range t, u i ≤ N - 1 := by
        have ht_u := htele_u t le_rfl
        have hpt := hxy_prop t le_rfl
        have hp0 := hxy_prop 0 (Nat.zero_le t)
        omega
      have hv_bound : 2 * w * ∑ i ∈ Finset.range t, v i ≤ N := by
        have ht_v := htele_v t le_rfl
        have hp0 := hxy_prop 0 (Nat.zero_le t)
        have hwy0_sq : (w * y 0) ^ 2 < (N + 1) ^ 2 := by
          calc
            (w * y 0) ^ 2 = w ^ 2 * (y 0) ^ 2 := by ring
            _ ≤ m * (y 0) ^ 2 := Nat.mul_le_mul_right _ hw_sq
            _ ≤ (x 0) ^ 2 + m * (y 0) ^ 2 := Nat.le_add_left _ _
            _ = n := hp0.2.2.2.2.2.2
            _ < (N + 1) ^ 2 := hn_lt
        have hwy0 : w * y 0 < N + 1 := by
          by_contra! hge
          have := Nat.pow_le_pow_left hge 2
          omega
        have htv' : 2 * ∑ i ∈ Finset.range t, v i ≤ y 0 := by omega
        calc
          2 * w * ∑ i ∈ Finset.range t, v i = w * (2 * ∑ i ∈ Finset.range t, v i) := by ring
          _ ≤ w * y 0 := Nat.mul_le_mul_left w htv'
          _ ≤ N := by omega
      have hu_div : ∑ i ∈ Finset.range t, u i ≤ (N - 1) / 2 :=
        Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
      have hv_div : w * ∑ i ∈ Finset.range t, v i ≤ N / 2 :=
        Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by
          have : 2 * (w * ∑ i ∈ Finset.range t, v i) = 2 * w * ∑ i ∈ Finset.range t, v i := by ring
          omega)
      omega
    have hcomb : 2 * w * T * t ≤ 3 * w * N := by
      calc
        2 * w * T * t = T * (2 * w * A.card) + 2 * w * (T * B.card) := by
            rw [ht_sum]; ring
        _ ≤ T * T ^ 2 + 2 * w * N := by
            exact Nat.add_le_add (Nat.mul_le_mul_left T hA) (Nat.mul_le_mul_left (2 * w) hB)
        _ = T ^ 3 + 2 * w * N := by ring
        _ ≤ m.sqrt * N + 2 * w * N := Nat.add_le_add_right hT_cube _
        _ = 3 * w * N := by dsimp [w]; ring
    have hw_mul : 2 * T * t ≤ 3 * N := by
      have hmul : w * (2 * T * t) ≤ w * (3 * N) := by
        calc
          w * (2 * T * t) = 2 * w * T * t := by ring
          _ ≤ 3 * w * N := hcomb
          _ = w * (3 * N) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hw_pos
    have ht_le : t ≤ (3 * N) / (2 * T) :=
      Nat.le_div_iff_mul_le (by omega) |>.mpr (by
        calc t * (2 * T) = 2 * T * t := by ring
          _ ≤ 3 * N := hw_mul)
    have hEm_le : Em.card ≤ 1 + t := by omega
    exact hEm_le.trans (Nat.add_le_add_left ht_le 1)

/-! ### 5. Prime product helpers & small-s / large-s assembly -/

private lemma prod_primeFactors_of_nodup_primes :
    ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime) → L.prod.primeFactors = L.toFinset
  | [], _, _ => by simp
  | p :: ps, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    have ih := prod_primeFactors_of_nodup_primes ps hnd.2 hps_pr
    have hps_pos : ps.prod ≠ 0 := by
      refine ne_of_gt (List.prod_pos fun q hq => (hps_pr q hq).pos)
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hps_pos, hp.primeFactors, ih]
    ext x
    simp

private lemma list_prod_odd : ∀ (L : List ℕ), (∀ p ∈ L, p % 2 = 1) → L.prod % 2 = 1
  | [], _ => by simp
  | p :: ps, h => by
    have hp : p % 2 = 1 := h p (by simp)
    have hps : ps.prod % 2 = 1 := list_prod_odd ps fun q hq => h q (by simp [hq])
    rw [List.prod_cons, Nat.mul_mod, hp, hps]

private lemma totient_prod_eq_real (L : List ℕ) (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    (L.prod.totient : ℝ) = (L.prod : ℝ) * ∏ p ∈ L.toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hmul := Nat.totient_mul_prod_primeFactors L.prod
  rw [prod_primeFactors_of_nodup_primes L hnd hpr] at hmul
  have hreal : (L.prod.totient : ℝ) * ∏ p ∈ L.toFinset, (p : ℝ) =
      (L.prod : ℝ) * ∏ p ∈ L.toFinset, ((p : ℝ) - 1) := by
    have hcast : ((L.prod.totient * ∏ p ∈ L.toFinset, p : ℕ) : ℝ) =
        ((L.prod * ∏ p ∈ L.toFinset, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hprod_eq : ∏ p ∈ L.toFinset, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ L.toFinset, ((p : ℝ) - 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : 1 ≤ p := (hpr p (List.mem_toFinset.mp hp)).one_le
      rw [Nat.cast_sub h1, Nat.cast_one]
    simpa only [Nat.cast_mul, Nat.cast_prod, hprod_eq] using hcast
  have hprod_pos : (0 : ℝ) < ∏ p ∈ L.toFinset, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (hpr p (List.mem_toFinset.mp hp)).pos
  have hdiv : (L.prod.totient : ℝ) =
      (L.prod : ℝ) * (∏ p ∈ L.toFinset, ((p : ℝ) - 1)) / ∏ p ∈ L.toFinset, (p : ℝ) := by
    rw [eq_div_iff hprod_pos.ne']
    exact hreal
  rw [hdiv, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (hpr p (List.mem_toFinset.mp hp)).pos
  rw [sub_div, div_self hp_pos.ne']

private def basePool (has3 has5 : Bool) : List ℕ :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31].filter
    fun p => (has3 || p != 3) && (has5 || p != 5))

private def smallOddCand (p : ℕ) : Bool :=
  p == 3 || p == 5 || (p % 2 != 0 && p % 3 != 0 && p % 5 != 0)

private lemma prime_ne2_smallOddCand {p : ℕ} (hp : p.Prime) (_hne2 : p ≠ 2) :
    smallOddCand p = true := by
  by_cases h35 : p = 3 ∨ p = 5
  · rcases h35 with rfl | rfl <;> simp [smallOddCand]
  · push Not at h35
    have hnd : ∀ d ∈ ([2, 3, 5] : List ℕ), p % d ≠ 0 := by
      intro d hd hdvd
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with rfl | rfl
      · simp at hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
    have hp2mod : p % 2 = 1 := by
      have := hnd 2 (by simp)
      omega
    simp [smallOddCand, hp2mod, hnd 3 (by simp), hnd 5 (by simp)]

private lemma basePool_count_decide :
    ∀ has3 has5 : Bool, ∀ i ∈ Finset.range 7,
      ((Finset.Ico 3 ((basePool has3 has5).getD i 0)).filter
        (fun p => smallOddCand p = true ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))).card = i := by
  decide +kernel

private lemma basePool_len_decide :
    ∀ has3 has5 : Bool, 7 ≤ (basePool has3 has5).length := by
  decide +kernel

private lemma basePool_pairwise :
    ∀ has3 has5 : Bool, (basePool has3 has5).Pairwise (· < ·) := by
  decide +kernel

private lemma basePool_subset_all :
    ∀ has3 has5 : Bool, basePool has3 has5 ⊆ basePool true true := by
  decide +kernel

private lemma basePool_all_pos :
    ∀ x ∈ basePool true true, 1 ≤ x := by
  decide +kernel

private lemma list_take_succ_eq (A : List ℕ) (m : ℕ) (hm : m < A.length) :
    A.take (m + 1) = A.take m ++ [A[m]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  rfl

private lemma pairwise_lt_nodup : ∀ {L : List ℕ}, L.Pairwise (· < ·) → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => absurd (h.1 x hx) (lt_irrefl x), pairwise_lt_nodup h.2⟩

private lemma list_getD_take_eq (A : List ℕ) (m i : ℕ) (hi : i < m) (hm : m ≤ A.length) :
    (A.take m).getD i 0 = A.getD i 0 := by
  have hi_len : i < A.length := lt_of_lt_of_le hi hm
  have hi_take : i < (A.take m).length := by
    rw [List.length_take, Nat.min_eq_left hm]
    exact hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi_take, List.getElem?_eq_getElem hi_len]
  simp

private lemma list_ge_basePool_at (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (i : ℕ) (hi : i < L.length) (hi7 : i < 7) :
    (basePool has3 has5).getD i 0 ≤ L.getD i 0 := by
  by_contra! hlt
  let K := (basePool has3 has5).getD i 0
  let pref := L.take (i + 1)
  have hlen : pref.length = i + 1 := by simp [pref, hi]
  have hnd : pref.Nodup := pairwise_lt_nodup (hpair.sublist (List.take_sublist _ _))
  have hsub : pref.toFinset ⊆ (Finset.Ico 3 K).filter
      (fun p => smallOddCand p = true ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5)) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hpL : p ∈ L := List.mem_of_mem_take hp
    obtain ⟨hpr, hodd, h3, h5⟩ := hprop p hpL
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    obtain ⟨j, hj, hp_eq⟩ := List.getElem_of_mem hp
    have hj' : j ≤ i := by
      have : j < pref.length := hj
      omega
    have hjL : j < L.length := by omega
    have hpeqL : p = L[j] := by rw [← hp_eq]; exact List.getElem_take
    have hleL : L[j] ≤ L[i] := by
      rcases eq_or_lt_of_le hj' with rfl | hjlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpair j i hjL hi hjlt).le
    have hLget : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hlj_ge3 : 3 ≤ L[j] := hpeqL ▸ hp3
    have hlj_ltK : L[j] < K := by omega
    rw [hpeqL]
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hlj_ge3, hlj_ltK⟩, prime_ne2_smallOddCand (hpeqL ▸ hpr) (by omega),
      hpeqL ▸ h3, hpeqL ▸ h5⟩
  have hcard1 : pref.toFinset.card = i + 1 := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hcard2 := basePool_count_decide has3 has5 i (Finset.mem_range.mpr hi7)
  have hle_card : i + 1 ≤ i := (hcard1.symm.trans_le (Finset.card_le_card hsub)).trans_eq hcard2
  omega

private lemma prod_take_basePool_le (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (hL6 : L.length ≤ 6) :
    ((basePool has3 has5).take L.length).prod ≤ L.prod := by
  have hlen_bp : L.length ≤ (basePool has3 has5).length :=
    hL6.trans (by have := basePool_len_decide has3 has5; omega)
  have hprod_eq : ∀ (A : List ℕ) (m : ℕ), m ≤ A.length →
      (A.take m).prod = ∏ i ∈ Finset.range m, A.getD i 0 := by
    intro A m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ A.length := by omega
      have htake : A.take (m + 1) = A.take m ++ [A[m]] := list_take_succ_eq A m (by omega)
      rw [htake, List.prod_append, List.prod_singleton, ih hm', Finset.prod_range_succ]
      simp [List.getD_eq_getElem?_getD, show m < A.length by omega]
  have hL_eq : L.prod = (L.take L.length).prod := by simp
  rw [hprod_eq _ L.length hlen_bp, hL_eq, hprod_eq L L.length le_rfl]
  have hres : (∏ i ∈ Finset.range L.length, (basePool has3 has5).getD i 0) ≤
      ∏ i ∈ Finset.range L.length, L.getD i 0 := by
    refine Finset.prod_le_prod' fun i hi => ?_
    have hiL : i < L.length := Finset.mem_range.mp hi
    exact list_ge_basePool_at L has3 has5 hpair hprop i hiL (by omega)
  exact hres

private lemma prod_one_sub_basePool_le (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (hL6 : L.length ≤ 6) :
    ∏ p ∈ ((basePool has3 has5).take L.length).toFinset, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ L.toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hndL : L.Nodup := pairwise_lt_nodup hpair
  have hbp_pair : (basePool has3 has5).Pairwise (· < ·) := basePool_pairwise has3 has5
  have hbp_take_pair : ((basePool has3 has5).take L.length).Pairwise (· < ·) :=
    hbp_pair.sublist (List.take_sublist _ _)
  have hnd_bp : ((basePool has3 has5).take L.length).Nodup := pairwise_lt_nodup hbp_take_pair
  have hlen_bp : L.length ≤ (basePool has3 has5).length :=
    hL6.trans (by have := basePool_len_decide has3 has5; omega)
  have hprod_fin : ∀ (A : List ℕ), A.Nodup →
      ∏ p ∈ A.toFinset, (1 - (1 : ℝ) / (p : ℝ)) =
        ∏ i ∈ Finset.range A.length, (1 - (1 : ℝ) / ((A.getD i 0 : ℕ) : ℝ)) := by
    intro A hA
    induction A with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hA
      rw [List.toFinset_cons, Finset.prod_insert (by simp [hA.1]), ih hA.2,
        List.length_cons, Finset.prod_range_succ']
      simp [mul_comm]
  rw [hprod_fin _ hnd_bp, hprod_fin L hndL, List.length_take, Nat.min_eq_left hlen_bp]
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have hiL : i < L.length := Finset.mem_range.mp hi
    have hi_bp : i < (basePool has3 has5).length := lt_of_lt_of_le hiL hlen_bp
    have htake_get : ((basePool has3 has5).take L.length).getD i 0 = (basePool has3 has5).getD i 0 :=
      list_getD_take_eq (basePool has3 has5) L.length i hiL hlen_bp
    rw [htake_get]
    have hmem : (basePool has3 has5).getD i 0 ∈ basePool has3 has5 := by
      simp [List.getD_eq_getElem?_getD, hi_bp, List.getElem_mem]
    have hge1 : 1 ≤ (basePool has3 has5).getD i 0 :=
      basePool_all_pos _ (basePool_subset_all has3 has5 hmem)
    have : (1 : ℝ) ≤ (((basePool has3 has5).getD i 0 : ℕ) : ℝ) := by
      exact_mod_cast hge1
    rw [sub_nonneg]
    exact div_le_one_of_le₀ this (by positivity)
  · have hiL : i < L.length := Finset.mem_range.mp hi
    have hi_bp : i < (basePool has3 has5).length := by omega
    have htake_get : ((basePool has3 has5).take L.length).getD i 0 = (basePool has3 has5).getD i 0 :=
      list_getD_take_eq (basePool has3 has5) L.length i hiL hlen_bp
    rw [htake_get]
    have hle := list_ge_basePool_at L has3 has5 hpair hprop i hiL (by omega)
    have hbp_pos : 0 < (basePool has3 has5).getD i 0 := by
      have hmem : (basePool has3 has5).getD i 0 ∈ basePool has3 has5 := by
        simp [List.getD_eq_getElem?_getD, hi_bp, List.getElem_mem]
      exact basePool_all_pos _ (basePool_subset_all has3 has5 hmem)
    have hbp_real_pos : (0 : ℝ) < ((basePool has3 has5).getD i 0 : ℝ) := by exact_mod_cast hbp_pos
    have hle_real : ((basePool has3 has5).getD i 0 : ℝ) ≤ (L.getD i 0 : ℝ) := by exact_mod_cast hle
    gcongr

private lemma ge6_Q1_and_elem_lb (L : List ℕ) (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, 3 ≤ p ∧ p % 2 = 1) (hge6 : 6 ≤ L.length) :
    135135 * 15 ^ (L.length - 6) ≤ L.prod ∧ 2 * L.length + 3 ≤ L.prod := by
  have hget : ∀ i (hi : i < L.length), 2 * i + 3 ≤ L[i] := by
    intro i hi
    have h := odd_sorted_getElem_ge L 3 hpair hprop rfl i hi
    omega
  have hprod_idx : ∀ m ≤ L.length, (∏ i ∈ Finset.range m, (2 * i + 3)) ≤ (L.take m).prod := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have htake : L.take (m + 1) = L.take m ++ [L[m]] := list_take_succ_eq L m (by omega)
      rw [htake, List.prod_append, List.prod_singleton, Finset.prod_range_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hget m (by omega))
  have hfull := hprod_idx L.length le_rfl
  rw [List.take_length] at hfull
  have hprod6 : ∀ k : ℕ, 135135 * 15 ^ k ≤ ∏ i ∈ Finset.range (6 + k), (2 * i + 3) := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [show 6 + (k + 1) = (6 + k) + 1 by ring, Finset.prod_range_succ, pow_succ, ← mul_assoc]
      refine Nat.mul_le_mul ih ?_
      omega
  have h1 : 135135 * 15 ^ (L.length - 6) ≤ L.prod := by
    have hlen : 6 + (L.length - 6) = L.length := by omega
    have hp := hprod6 (L.length - 6)
    rw [hlen] at hp
    exact hp.trans hfull
  have h2 : 2 * L.length + 3 ≤ L.prod := by
    have hpow : 1 ≤ 15 ^ (L.length - 6) := Nat.one_le_pow _ _ (by norm_num)
    have h2l : 2 * L.length + 3 ≤ 135135 * 15 ^ (L.length - 6) := by
      have aux : ∀ k : ℕ, 2 * (6 + k) + 3 ≤ 135135 * 15 ^ k := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          rw [pow_succ, ← mul_assoc]
          have hpos : 1 ≤ 135135 * 15 ^ k := Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
          omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge6
      rw [hk, show 6 + k - 6 = k by omega]
      exact aux k
    exact h2l.trans h1
  exact ⟨h1, h2⟩

private lemma hdec_surv_small_s :
    ∀ s0 ∈ Finset.Icc 1 6, ∀ b3 b5 : Bool,
      let qm := ((basePool b3 b5).take s0).prod
      let phm : ℚ := ∏ p ∈ ((basePool b3 b5).take s0).toFinset, (1 - (1 : ℚ) / p)
      let pnm := max ((basePool b3 b5).getD s0 0) (if s0 = 1 then 89 else if s0 = 2 then 20 else 0)
      let tlm : ℚ := ∑ j ∈ Finset.range (s0 + 1), (1 : ℚ) / (pnm + 2 * j : ℕ)
      let sqm : ℚ := 4065 / 10000 - (if b3 then 2 / 9 else 0) - (if b5 then 2 / 25 else 0)
      let n14m := max 88 qm.sqrt
      0 ≤ 1 - tlm - sqm ∧
        884 / 10000 + (215 / 100 : ℚ) / (n14m : ℚ) < (1 / 2 : ℚ) * phm * (1 - tlm - sqm) := by
  decide +kernel

private lemma two_mul_add_three_le_17_pow2 (k : ℕ) :
    2 * (k + 7) + 3 ≤ 17 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, mul_comm 2, ← mul_assoc]
    have hge : 17 ≤ 17 * 2 ^ k := Nat.le_mul_of_pos_right 17 (Nat.one_le_pow _ _ (by norm_num))
    omega

private lemma hp0_err_bound (N Q₁ P₀ N14 : ℕ) (hP₀_ge : 62 ≤ P₀)
    (hP₀_def : P₀ = (N / (2 * Q₁)).sqrt) (hQ₁_pos : 1 ≤ Q₁) (hQ₁_sq : Q₁ ^ 2 ≤ N)
    (hN14_pos : 1 ≤ N14) (hN14_pow : N14 ^ 4 ≤ N) :
    (P₀ : ℝ) * (Q₁.totient : ℝ) + (N : ℝ) / (P₀ : ℝ) ≤
      (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
  have hP0_sq : P₀ ^ 2 ≤ N / (2 * Q₁) := by rw [hP₀_def]; exact Nat.sqrt_le' _
  have hN_div_lt : N / (2 * Q₁) < (P₀ + 1) ^ 2 := by rw [hP₀_def]; exact Nat.lt_succ_sqrt' _
  have hPQ4 : ((P₀ : ℝ) * (Q₁.totient : ℝ)) ^ 4 ≤ ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
    have htot_le : (Q₁.totient : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.totient_le Q₁
    have hPQ_le : (P₀ : ℝ) * (Q₁.totient : ℝ) ≤ (P₀ : ℝ) * (Q₁ : ℝ) := by gcongr
    have h1 : ((P₀ : ℝ) * (Q₁.totient : ℝ)) ^ 4 ≤ ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hPQ_le 4
    have h2 : ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2 ≤ (N : ℝ) * (Q₁ : ℝ) / 2 := by
      have hP0_real : (P₀ : ℝ) ^ 2 ≤ (N : ℝ) / (2 * (Q₁ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hP0_mul : P₀ ^ 2 * (2 * Q₁) ≤ N :=
          (Nat.mul_le_mul_right (2 * Q₁) hP0_sq).trans (Nat.div_mul_le_self N (2 * Q₁))
        exact_mod_cast hP0_mul
      calc
        ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2 = (P₀ : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 := by ring
        _ ≤ ((N : ℝ) / (2 * (Q₁ : ℝ))) * (Q₁ : ℝ) ^ 2 := by gcongr
        _ = (N : ℝ) * (Q₁ : ℝ) / 2 := by
          have : (Q₁ : ℝ) ≠ 0 := by positivity
          field_simp
    have h3 : ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 ≤ (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 := by
      calc
        ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 = (((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ ((N : ℝ) * (Q₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 := by ring
    have hQ₁_real : (Q₁ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQ₁_sq
    have hN14_real : (N14 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN14_pow
    have h4 : (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 ≤ (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by
      calc
        (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 ≤ (N : ℝ) ^ 2 * (N : ℝ) / 4 := by gcongr
        _ = (N : ℝ) ^ 3 / 4 := by ring
        _ = (N : ℝ) ^ 3 * (N14 : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by
          have : (N14 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ (N : ℝ) ^ 3 * (N : ℝ) / (4 * (N14 : ℝ) ^ 4) := by gcongr
        _ = (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by ring
    have h5 : (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) ≤ ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
      have hN14_pos_r : (0 : ℝ) < (N14 : ℝ) := by exact_mod_cast hN14_pos
      rw [show ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 =
          ((71 : ℝ) / 100) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      rw [show (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) =
          (1 / 4 : ℝ) * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      gcongr
      norm_num
    exact h1.trans (h3.trans (h4.trans h5))
  have hNP4 : ((N : ℝ) / (P₀ : ℝ)) ^ 4 ≤ ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
    have hP0_1 : (P₀ + 1 : ℕ) * 62 ≤ 63 * P₀ := by omega
    have hN_lt_2Q : N < 2 * Q₁ * (P₀ + 1) ^ 2 := by
      have := Nat.lt_div_mul_add (by omega : 0 < 2 * Q₁) (a := N)
      have hlt1 : N / (2 * Q₁) + 1 ≤ (P₀ + 1) ^ 2 := hN_div_lt
      nlinarith
    have hN_lt_real : (N : ℝ) ≤ 2 * (Q₁ : ℝ) * ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2 := by
      have h1 : (N : ℝ) ≤ 2 * (Q₁ : ℝ) * ((P₀ : ℝ) + 1) ^ 2 := by
        exact_mod_cast hN_lt_2Q.le
      have h2 : ((P₀ : ℝ) + 1) ≤ (63 : ℝ) / 62 * (P₀ : ℝ) := by
        have : ((P₀ + 1 : ℕ) : ℝ) * 62 ≤ 63 * (P₀ : ℝ) := by exact_mod_cast hP0_1
        push_cast at this
        linarith
      have h3 : ((P₀ : ℝ) + 1) ^ 2 ≤ ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [show (0 : ℝ) ≤ 2 * (Q₁ : ℝ) by positivity]
    have hNP_sq : ((N : ℝ) / (P₀ : ℝ)) ^ 2 ≤ 2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ) := by
      have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := by ring
        _ ≤ (2 * (Q₁ : ℝ) * ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2) * (N : ℝ) := by gcongr
        _ = 2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ) * (P₀ : ℝ) ^ 2 := by ring
    have hNP_4 : ((N : ℝ) / (P₀ : ℝ)) ^ 4 ≤
        4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
      calc
        ((N : ℝ) / (P₀ : ℝ)) ^ 4 = (((N : ℝ) / (P₀ : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ (2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hNP_sq 2
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
    have hQ₁_real : (Q₁ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQ₁_sq
    have hN14_real : (N14 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN14_pow
    have h4 : 4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
        4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by
      calc
        4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2
            ≤ 4 * ((63 : ℝ) / 62) ^ 4 * (N : ℝ) * (N : ℝ) ^ 2 := by gcongr
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * (N : ℝ) ^ 3 := by ring
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 3 * (N14 : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by
          have : (N14 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 3 * (N : ℝ) / (N14 : ℝ) ^ 4) := by gcongr
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by ring
    have h5 : 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) ≤
        ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
      rw [show ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 =
          ((144 : ℝ) / 100) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      gcongr
      norm_num
    exact hNP_4.trans (h4.trans h5)
  have hPQ : (P₀ : ℝ) * (Q₁.totient : ℝ) ≤ (71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
    linarith
  have hNP : (N : ℝ) / (P₀ : ℝ) ≤ (144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
    linarith
  have hadd : (71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) + (144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) =
      (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by ring
  linarith

set_option maxHeartbeats 600000 in
private lemma sieve_large_s_core
    (k n N : ℕ) (hk_sq : 30 * k ^ 2 ≤ N)
    (ps₁ ps₂ ps_all : List ℕ) (happ : ps₁ ++ ps₂ = ps_all)
    (hps_strict : ps_all.Pairwise (· < ·)) (hps₁_strict : ps₁.Pairwise (· < ·))
    (hps₂_strict : ps₂.Pairwise (· < ·)) (hps₁_nodup : ps₁.Nodup) (hps₂_nodup : ps₂.Nodup)
    (hps_prop : ∀ p ∈ ps_all, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ N)
    (hQ₁_sq : ps₁.prod ^ 2 ≤ N)
    (hs7 : 7 ≤ ps₁.length) (hr_le : ps₂.length ≤ ps₁.length + 1)
    (tail sq phiProd : ℝ)
    (htail_def : tail = ∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ))
    (hphi_def : phiProd = ∏ p ∈ ps₁.toFinset, (1 - (1 : ℝ) / (p : ℝ)))
    (has3 : Bool) (hnot3 : has3 = false → ¬ 3 ^ 2 ∣ n)
    (hsq_le : sq ≤ (4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0))
    (hcombine : ∀ (N14 a T₁ T₂ : ℕ),
      1 ≤ N14 → N14 ^ 4 ≤ N →
      2 ≤ a → a ^ 2 ≤ N / 3 →
      1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      0 ≤ 1 - tail - sq →
      (k : ℝ) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
        ((ps₂.length + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
          (N.sqrt : ℝ) +
          (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
          (8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ))) → False) : False := by
  let s := ps₁.length
  let r := ps₂.length
  let Q₁ := ps₁.prod
  have hps₁_odd3 : ∀ p ∈ ps₁, 3 ≤ p ∧ p % 2 = 1 := fun p hp =>
    ⟨(hps_prop p (happ ▸ List.mem_append_left _ hp)).2.2.2.1,
     (hps_prop p (happ ▸ List.mem_append_left _ hp)).2.2.2.2.1⟩
  have hge6 := ge6_Q1_and_elem_lb ps₁ hps₁_strict hps₁_odd3 (by omega)
  have hQ₁_lb : 135135 * 15 ^ (s - 6) ≤ Q₁ := hge6.1
  have h2s3_le_Q₁ : 2 * s + 3 ≤ Q₁ := hge6.2
  have hN_lb15 : 18261468225 * 225 ^ (s - 6) ≤ N := by
    calc
      18261468225 * 225 ^ (s - 6) = 135135 ^ 2 * (15 ^ 2) ^ (s - 6) := by
        rw [show 135135 ^ 2 = 18261468225 by norm_num, show 15 ^ 2 = 225 by norm_num]
      _ = 135135 ^ 2 * (15 ^ (s - 6)) ^ 2 := by
        rw [← pow_mul, mul_comm 2 (s - 6), pow_mul]
      _ = (135135 * 15 ^ (s - 6)) ^ 2 := by ring
      _ ≤ Q₁ ^ 2 := Nat.pow_le_pow_left hQ₁_lb 2
      _ ≤ N := hQ₁_sq
  have hN_ge_big : 18261468225 ≤ N :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))).trans hN_lb15
  let a := 78020 * 15 ^ (s - 6)
  let T := 2600 * 6 ^ (s - 6)
  let N14 := 367 * 3 ^ (s - 6)
  have ha2 : 2 ≤ a := by
    have : 1 ≤ 15 ^ (s - 6) := Nat.one_le_pow _ _ (by norm_num)
    dsimp [a]; omega
  have hasq : a ^ 2 ≤ N / 3 := by
    have hmul : 3 * a ^ 2 ≤ N := by
      calc
        3 * a ^ 2 = 3 * 78020 ^ 2 * (15 ^ (s - 6)) ^ 2 := by dsimp [a]; ring
        _ = 18261361200 * 225 ^ (s - 6) := by
          rw [← pow_mul, mul_comm (s - 6) 2, pow_mul,
            show 3 * 78020 ^ 2 = 18261361200 by norm_num, show 15 ^ 2 = 225 by norm_num]
        _ ≤ 18261468225 * 225 ^ (s - 6) := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ N := hN_lb15
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith only [hmul])
  have hT_pos : 1 ≤ T := by
    have : 1 ≤ 6 ^ (s - 6) := Nat.one_le_pow _ _ (by norm_num)
    dsimp [T]; omega
  have hTc1 : T ^ 3 ≤ N := by
    calc
      T ^ 3 = 2600 ^ 3 * (6 ^ (s - 6)) ^ 3 := by dsimp [T]; ring
      _ = 17576000000 * 216 ^ (s - 6) := by
        rw [← pow_mul, mul_comm (s - 6) 3, pow_mul,
          show 2600 ^ 3 = 17576000000 by norm_num, show 6 ^ 3 = 216 by norm_num]
      _ ≤ 18261468225 * 225 ^ (s - 6) := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
      _ ≤ N := hN_lb15
  have hTc2 : T ^ 3 ≤ 2 * N := hTc1.trans (Nat.le_mul_of_pos_left N (by norm_num))
  have hN14_pos : 1 ≤ N14 := by
    have : 1 ≤ 3 ^ (s - 6) := Nat.one_le_pow _ _ (by norm_num)
    dsimp [N14]; omega
  have hN14_4 : N14 ^ 4 ≤ N := by
    calc
      N14 ^ 4 = 367 ^ 4 * (3 ^ (s - 6)) ^ 4 := by dsimp [N14]; ring
      _ = 18141126721 * 81 ^ (s - 6) := by
        rw [← pow_mul, mul_comm (s - 6) 4, pow_mul,
          show 367 ^ 4 = 18141126721 by norm_num, show 3 ^ 4 = 81 by norm_num]
      _ ≤ 18261468225 * 225 ^ (s - 6) := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
      _ ≤ N := hN_lb15
  have htail_le : tail ≤ 1 / ((if has3 then (2 * s + 3 : ℕ) else 2 * s + 5 : ℕ) : ℝ) + Real.log 2 / 2 := by
    rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
    · rw [htail_def, hps2_eq]
      simp
      positivity
    · have hq0_ge : (if has3 then 2 * s + 3 else 2 * s + 5) ≤ q₀ := by
        let extL := ps₁ ++ [q₀]
        have hext_pair : extL.Pairwise (· < ·) := by
          rw [List.pairwise_append]
          refine ⟨hps₁_strict, by simp, fun a' ha' b' hb' => ?_⟩
          simp only [List.mem_singleton] at hb'; rw [hb']
          have hpair_app : (ps₁ ++ (q₀ :: qs)).Pairwise (· < ·) := by rw [← hps2_eq, happ]; exact hps_strict
          exact List.pairwise_append.mp hpair_app |>.2.2 a' ha' q₀ (by simp)
        have hext_prop : ∀ p ∈ extL, (if has3 then 3 else 5) ≤ p ∧ p % 2 = 1 := by
          intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp1 | hp_eq
          · have hpr := hps_prop p (happ ▸ List.mem_append_left _ hp1)
            refine ⟨?_, hpr.2.2.2.2.1⟩
            split_ifs with h3
            · exact hpr.2.2.2.1
            · have hpne3 : p ≠ 3 := by rintro rfl; exact hnot3 (Bool.eq_false_iff.mpr h3) hpr.2.2.1
              have := hpr.2.2.2.1
              have := hpr.2.2.2.2.1
              omega
          · rw [hp_eq]
            have hpr := hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))
            refine ⟨?_, hpr.2.2.2.2.1⟩
            split_ifs with h3
            · exact hpr.2.2.2.1
            · have hqne3 : q₀ ≠ 3 := by rintro rfl; exact hnot3 (Bool.eq_false_iff.mpr h3) hpr.2.2.1
              have := hpr.2.2.2.1
              have := hpr.2.2.2.2.1
              omega
        have hget := odd_sorted_getElem_ge extL (if has3 then 3 else 5) hext_pair hext_prop
          (by split_ifs <;> norm_num) s (by simp [extL, s])
        have heq_ext : extL[s]'(by simp [extL, s]) = q₀ := by
          simp [extL, s]
        rw [heq_ext] at hget
        split_ifs at hget ⊢ <;> omega
      have hps2_get : ∀ i (hi : i < r), (if has3 then 2 * s + 3 else 2 * s + 5) + 2 * i ≤ ps₂[i] := by
        intro i hi
        have hge := odd_sorted_getElem_ge ps₂ q₀ hps₂_strict (fun q hq => by
          have hpr := hps_prop q (happ ▸ List.mem_append_right _ hq)
          have hq0_le : q₀ ≤ q := by
            rw [hps2_eq] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact le_rfl
            · have hpair := hps₂_strict; rw [hps2_eq, List.pairwise_cons] at hpair
              exact (hpair.1 q hq').le
          exact ⟨hq0_le, hpr.2.2.2.2.1⟩)
          (hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))).2.2.2.2.1 i hi
        omega
      have hsum_ps2 : tail = ∑ i ∈ Finset.range r, (1 : ℝ) / ((ps₂.getD i 0 : ℕ) : ℝ) := by
        rw [htail_def]
        have : ∀ (A : List ℕ), A.Nodup →
            ∑ p ∈ A.toFinset, (1 : ℝ) / (p : ℝ) =
              ∑ i ∈ Finset.range A.length, (1 : ℝ) / ((A.getD i 0 : ℕ) : ℝ) := by
          intro A hA
          induction A with
          | nil => simp
          | cons x xs ih =>
            rw [List.nodup_cons] at hA
            rw [List.toFinset_cons, Finset.sum_insert (by simp [hA.1]), ih hA.2,
              List.length_cons, Finset.sum_range_succ']
            simp [add_comm]
        exact this ps₂ hps₂_nodup
      let pbase := if has3 then 2 * s + 3 else 2 * s + 5
      have hsum_le : tail ≤ ∑ i ∈ Finset.range r, (1 : ℝ) / ((pbase + 2 * i : ℕ) : ℝ) := by
        rw [hsum_ps2]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_r : i < r := Finset.mem_range.mp hi
        have hge := hps2_get i hi_r
        have hp_pos : (0 : ℝ) < ((pbase + 2 * i : ℕ) : ℝ) := by
          have : 0 < pbase := by dsimp [pbase]; split_ifs <;> omega
          exact_mod_cast (by omega : 0 < pbase + 2 * i)
        have hget_eq : ps₂.getD i 0 = ps₂[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_r]
          rfl
        rw [hget_eq]
        exact one_div_le_one_div_of_le hp_pos (by exact_mod_cast hge)
      have hharm := tail_harmonic_log_le pbase r (by dsimp [pbase]; split_ifs <;> omega)
        (by dsimp [pbase]; split_ifs <;> omega)
      exact hsum_le.trans hharm
  have hphi_sq_lb : (if has3 then (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ) else (3 : ℝ) / ((2 * s + 3 : ℕ) : ℝ)) ≤
      phiProd ^ 2 := by
    have hphi_prod_idx : phiProd = ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((ps₁.getD i 0 : ℕ) : ℝ)) := by
      rw [hphi_def]
      have : ∀ (A : List ℕ), A.Nodup →
          ∏ p ∈ A.toFinset, (1 - (1 : ℝ) / (p : ℝ)) =
            ∏ i ∈ Finset.range A.length, (1 - (1 : ℝ) / ((A.getD i 0 : ℕ) : ℝ)) := by
        intro A hA
        induction A with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hA
          rw [List.toFinset_cons, Finset.prod_insert (by simp [hA.1]), ih hA.2,
            List.length_cons, Finset.prod_range_succ']
          simp [mul_comm]
      exact this ps₁ hps₁_nodup
    rw [hphi_prod_idx]
    split_ifs with h3
    · have hprod_le : ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((2 * i + 3 : ℕ) : ℝ)) ≤
          ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((ps₁.getD i 0 : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
        · have : (1 : ℝ) ≤ ((2 * i + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 3)
          rw [sub_nonneg]
          exact div_le_one_of_le₀ this (by positivity)
        · have hi_s : i < s := Finset.mem_range.mp hi
          have hge := odd_sorted_getElem_ge ps₁ 3 hps₁_strict hps₁_odd3 rfl i hi_s
          have hget_eq : ps₁.getD i 0 = ps₁[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_s]
            rfl
          rw [hget_eq]
          have hpos : (0 : ℝ) < ((2 * i + 3 : ℕ) : ℝ) := by positivity
          have hle : ((2 * i + 3 : ℕ) : ℝ) ≤ (ps₁[i] : ℝ) := by
            exact_mod_cast (by omega : 2 * i + 3 ≤ ps₁[i])
          exact sub_le_sub_left (one_div_le_one_div_of_le hpos hle) 1
      have hpos_p : 0 ≤ ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((2 * i + 3 : ℕ) : ℝ)) := by
        refine Finset.prod_nonneg fun i _ => ?_
        have : (1 : ℝ) ≤ ((2 * i + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 3)
        rw [sub_nonneg]
        exact div_le_one_of_le₀ this (by positivity)
      exact (prod_one_sub_inv_le_sq_odd s).trans (pow_le_pow_left₀ hpos_p hprod_le 2)
    · have hps₁_odd5 : ∀ p ∈ ps₁, 5 ≤ p ∧ p % 2 = 1 := by
        intro p hp
        have hpr := hps_prop p (happ ▸ List.mem_append_left _ hp)
        have hpne3 : p ≠ 3 := by rintro rfl; exact hnot3 (Bool.eq_false_iff.mpr h3) hpr.2.2.1
        have := hpr.2.2.2.1
        have := hpr.2.2.2.2.1
        exact ⟨by omega, hpr.2.2.2.2.1⟩
      have hprod_le : ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((2 * i + 5 : ℕ) : ℝ)) ≤
          ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((ps₁.getD i 0 : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
        · have : (1 : ℝ) ≤ ((2 * i + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 5)
          rw [sub_nonneg]
          exact div_le_one_of_le₀ this (by positivity)
        · have hi_s : i < s := Finset.mem_range.mp hi
          have hge := odd_sorted_getElem_ge ps₁ 5 hps₁_strict hps₁_odd5 rfl i hi_s
          have hget_eq : ps₁.getD i 0 = ps₁[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_s]
            rfl
          rw [hget_eq]
          have hpos : (0 : ℝ) < ((2 * i + 5 : ℕ) : ℝ) := by positivity
          have hle : ((2 * i + 5 : ℕ) : ℝ) ≤ (ps₁[i] : ℝ) := by
            exact_mod_cast (by omega : 2 * i + 5 ≤ ps₁[i])
          exact sub_le_sub_left (one_div_le_one_div_of_le hpos hle) 1
      have hpos_p : 0 ≤ ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / ((2 * i + 5 : ℕ) : ℝ)) := by
        refine Finset.prod_nonneg fun i _ => ?_
        have : (1 : ℝ) ≤ ((2 * i + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 5)
        rw [sub_nonneg]
        exact div_le_one_of_le₀ this (by positivity)
      exact (prod_one_sub_inv_le_sq_odd5 s).trans (pow_le_pow_left₀ hpos_p hprod_le 2)
  let sc : ℝ := √((2 * s + 3 : ℕ) : ℝ)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsc_sq : sc ^ 2 = ((2 * s + 3 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hlog2 : Real.log 2 / 2 ≤ 3466 / 10000 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  have hsurv_sc : (167 : ℝ) / 1000 ≤ (1 / 2 : ℝ) * (phiProd * sc) * (1 - tail - sq) ∧ 0 ≤ 1 - tail - sq := by
    have hphi_nn : 0 ≤ phiProd := by
      rw [hphi_def]
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 := (hps_prop p (happ ▸ List.mem_append_left _ (List.mem_toFinset.mp hp))).2.2.2.1
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      rw [sub_nonneg]
      exact div_le_one_of_le₀ this (by positivity)
    by_cases h3 : has3 = true
    · simp only [h3, ↓reduceIte] at hphi_sq_lb htail_le hsq_le
      have htail7 : tail ≤ (1 : ℝ) / 17 + 3466 / 10000 := by
        have : (17 : ℝ) ≤ ((2 * s + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 17 ≤ 2 * s + 3)
        have h17 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 17) this
        linarith only [htail_le, h17, hlog2]
      have hsurv_1 : (409 : ℝ) / 1000 ≤ 1 - tail - sq := by linarith only [htail7, hsq_le]
      have hphisc : (93 : ℝ) / 100 ≤ phiProd * sc := by
        have hsq_sc : ((93 : ℝ) / 100) ^ 2 ≤ (phiProd * sc) ^ 2 := by
          rw [mul_pow, hsc_sq]
          have h1 : ((2 * s + 3 : ℕ) : ℝ) / ((2 * s + 1 : ℕ) : ℝ) ≥ 1 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity), one_mul]
            exact_mod_cast (by omega : 2 * s + 1 ≤ 2 * s + 3)
          have h2 : (1 : ℝ) ≤ ((2 * s + 3 : ℕ) : ℝ) * (1 / ((2 * s + 1 : ℕ) : ℝ)) := by
            rw [mul_one_div]; exact h1
          calc
            ((93 : ℝ) / 100) ^ 2 ≤ 1 := by norm_num
            _ ≤ ((2 * s + 3 : ℕ) : ℝ) * (1 / ((2 * s + 1 : ℕ) : ℝ)) := h2
            _ ≤ ((2 * s + 3 : ℕ) : ℝ) * phiProd ^ 2 := by gcongr
            _ = phiProd ^ 2 * ((2 * s + 3 : ℕ) : ℝ) := by ring
        by_contra! hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)
        linarith only [this, hsq_sc]
      refine ⟨?_, by linarith only [hsurv_1]⟩
      nlinarith only [hsurv_1, hphisc]
    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hphi_sq_lb htail_le hsq_le
      have htail7 : tail ≤ (1 : ℝ) / 19 + 3466 / 10000 := by
        have : (19 : ℝ) ≤ ((2 * s + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ 2 * s + 5)
        have h19 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 19) this
        linarith only [htail_le, h19, hlog2]
      have hsurv_1 : (194 : ℝ) / 1000 ≤ 1 - tail - sq := by linarith only [htail7, hsq_le]
      have hphisc : (173 : ℝ) / 100 ≤ phiProd * sc := by
        have hsq_sc : ((173 : ℝ) / 100) ^ 2 ≤ (phiProd * sc) ^ 2 := by
          have h3_le : (3 : ℝ) ≤ (phiProd * sc) ^ 2 := by
            rw [mul_pow, hsc_sq]
            have hden : (0 : ℝ) < ((2 * s + 3 : ℕ) : ℝ) := by positivity
            calc
              (3 : ℝ) = (3 : ℝ) / ((2 * s + 3 : ℕ) : ℝ) * ((2 * s + 3 : ℕ) : ℝ) := by field_simp
              _ ≤ phiProd ^ 2 * ((2 * s + 3 : ℕ) : ℝ) := by gcongr
          exact le_trans (by norm_num) h3_le
        by_contra! hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)
        linarith only [this, hsq_sc]
      refine ⟨?_, by linarith only [hsurv_1]⟩
      nlinarith only [hsurv_1, hphisc]
  have hlog_a : (56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ) ≤ Real.log (a : ℝ) := by
    have ha_r : (a : ℝ) = (78020 : ℝ) * (15 : ℝ) ^ (s - 6) := by dsimp [a]; push_cast; ring
    rw [ha_r, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : (56 : ℝ) / 5 ≤ Real.log (78020 : ℝ) := exp_bound_56_lt_78020.le
    have h2 : ((s - 6 : ℕ) : ℝ) * ((27 : ℝ) / 10) ≤ ((s - 6 : ℕ) : ℝ) * Real.log (15 : ℝ) :=
      mul_le_mul_of_nonneg_left exp_bound_27_lt_15.le (by positivity)
    linarith only [h1, h2]
  have hquad_pi : ((2 * s + 3 : ℕ) : ℝ) * ((139 : ℝ) / 10) ^ 2 ≤
      17 * ((56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ)) ^ 2 := by
    have hss6 : ((s - 6 : ℕ) : ℝ) = (s : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega : 6 ≤ s)]; norm_num
    rw [hss6]
    have hs7r : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs7
    have hs7_nn : (0 : ℝ) ≤ (s : ℝ) - 7 := sub_nonneg.mpr hs7r
    push_cast
    nlinarith only [hs7_nn]
  have h2s3_exp : 2 * s + 3 ≤ 17 * 2 ^ (s - 7) := by
    have := two_mul_add_three_le_17_pow2 (s - 7)
    rwa [show s - 7 + 7 = s by omega] at this
  have hsqrt17 : √(17 : ℝ) ≤ 413 / 100 := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by omega : 2 ≠ 0)
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have hsc_pow2 : sc ≤ 413 / 100 * (2 : ℝ) ^ (s - 7) := by
    have h1 : sc ^ 2 ≤ (17 : ℝ) * ((2 : ℝ) ^ (s - 7)) ^ 2 := by
      rw [hsc_sq]
      have h2le : (2 : ℕ) ^ (s - 7) ≤ (2 ^ (s - 7)) ^ 2 := by
        nlinarith [Nat.one_le_pow (s - 7) 2 (by norm_num)]
      exact_mod_cast h2s3_exp.trans (Nat.mul_le_mul_left 17 h2le)
    have h2 : sc ≤ √(17 : ℝ) * (2 : ℝ) ^ (s - 7) := by
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
      linarith only [this, h1]
    have hpow2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (s - 7) := by positivity
    exact h2.trans (mul_le_mul_of_nonneg_right hsqrt17 hpow2_nn)
  have hpi_sc : ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) * sc ≤ 140 / 1000 := by
    have hsc_div : sc / Real.log (a : ℝ) ≤ √(17 : ℝ) / ((139 : ℝ) / 10) := by
      have hlog_pos : (0 : ℝ) < (56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ) := by positivity
      have hsq_le : (sc / ((56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ))) ^ 2 ≤
          (√(17 : ℝ) / ((139 : ℝ) / 10)) ^ 2 := by
        rw [div_pow, div_pow, hsc_sq, Real.sq_sqrt (by norm_num)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hquad_pi
      have hle1 : sc / ((56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ)) ≤ √(17 : ℝ) / ((139 : ℝ) / 10) := by
        by_contra! hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 2 ≠ 0)
        linarith only [this, hsq_le]
      have hle2 : sc / Real.log (a : ℝ) ≤ sc / ((56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ)) := by
        gcongr
      exact hle2.trans hle1
    have ha_pow : (78020 : ℝ) * 15 * (2 : ℝ) ^ (s - 7) ≤ (a : ℝ) := by
      have hs_eq : s - 6 = (s - 7) + 1 := by omega
      have h2_15 : (2 : ℕ) ^ (s - 7) ≤ 15 ^ (s - 7) := Nat.pow_le_pow_left (by norm_num) _
      have : 78020 * 15 * 2 ^ (s - 7) ≤ a := by
        calc
          78020 * 15 * 2 ^ (s - 7) ≤ 78020 * 15 * 15 ^ (s - 7) := Nat.mul_le_mul_left _ h2_15
          _ = 78020 * (15 * 15 ^ (s - 7)) := by ring
          _ = a := by dsimp [a]; rw [hs_eq, pow_succ']
      exact_mod_cast this
    have hdiv_a : sc / (3 * (a : ℝ)) ≤ 1 / 1000 := by
      have h3a_pos : (0 : ℝ) < 3 * ((78020 : ℝ) * 15 * (2 : ℝ) ^ (s - 7)) := by positivity
      have h3a_le : 3 * ((78020 : ℝ) * 15 * (2 : ℝ) ^ (s - 7)) ≤ 3 * (a : ℝ) := by linarith only [ha_pow]
      have h1 : sc / (3 * (a : ℝ)) ≤ (413 / 100 * (2 : ℝ) ^ (s - 7)) / (3 * ((78020 : ℝ) * 15 * (2 : ℝ) ^ (s - 7))) :=
        div_le_div₀ (by positivity) hsc_pow2 h3a_pos h3a_le
      have hpow_ne : (2 : ℝ) ^ (s - 7) ≠ 0 := by positivity
      rw [show (413 / 100 * (2 : ℝ) ^ (s - 7)) / (3 * ((78020 : ℝ) * 15 * (2 : ℝ) ^ (s - 7))) =
          413 / (100 * 3 * 78020 * 15) by field_simp] at h1
      linarith only [h1]
    have hterm1 : (13863 : ℝ) / 10000 / 3 * (sc / Real.log (a : ℝ)) ≤
        (13863 : ℝ) / 10000 / 3 * (413 / 100 / (139 / 10)) := by
      have hsc_bd : sc / Real.log (a : ℝ) ≤ 413 / 100 / (139 / 10) :=
        hsc_div.trans (div_le_div_of_nonneg_right hsqrt17 (by norm_num))
      gcongr
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hsum_eq : ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) * sc =
        (13863 : ℝ) / 10000 / 3 * (sc / Real.log (a : ℝ)) + sc / (3 * (a : ℝ)) := by
      field_simp
    rw [hsum_eq]
    linarith only [hterm1, hdiv_a]
  have hj_sc : (8 + 12 / (T : ℝ) * (N : ℝ)) * sc / (N : ℝ) ≤ 4 / 1000 := by
    have hT_pow : (2600 : ℝ) * 6 * (2 : ℝ) ^ (s - 7) ≤ (T : ℝ) := by
      have hs_eq : s - 6 = (s - 7) + 1 := by omega
      have h2_6 : (2 : ℕ) ^ (s - 7) ≤ 6 ^ (s - 7) := Nat.pow_le_pow_left (by norm_num) _
      have : 2600 * 6 * 2 ^ (s - 7) ≤ T := by
        calc
          2600 * 6 * 2 ^ (s - 7) ≤ 2600 * 6 * 6 ^ (s - 7) := Nat.mul_le_mul_left _ h2_6
          _ = 2600 * (6 * 6 ^ (s - 7)) := by ring
          _ = T := by dsimp [T]; rw [hs_eq, pow_succ']
      exact_mod_cast this
    have h1 : 12 * sc / (T : ℝ) ≤ 12 * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (2600 * 6 * (2 : ℝ) ^ (s - 7)) := by
      gcongr
    have hpow_ne : (2 : ℝ) ^ (s - 7) ≠ 0 := by positivity
    rw [show 12 * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (2600 * 6 * (2 : ℝ) ^ (s - 7)) =
        12 * 413 / (100 * 2600 * 6) by field_simp] at h1
    have hN_pow : (18261468225 : ℝ) * 225 * (2 : ℝ) ^ (s - 7) ≤ (N : ℝ) := by
      have hs_eq : s - 6 = (s - 7) + 1 := by omega
      have h2_225 : (2 : ℕ) ^ (s - 7) ≤ 225 ^ (s - 7) := Nat.pow_le_pow_left (by norm_num) _
      have : 18261468225 * 225 * 2 ^ (s - 7) ≤ N := by
        calc
          18261468225 * 225 * 2 ^ (s - 7) ≤ 18261468225 * 225 * 225 ^ (s - 7) := Nat.mul_le_mul_left _ h2_225
          _ = 18261468225 * (225 * 225 ^ (s - 7)) := by ring
          _ = 18261468225 * 225 ^ (s - 6) := by rw [← pow_succ', ← hs_eq]
          _ ≤ N := hN_lb15
      exact_mod_cast this
    have h8N : 8 * sc / (N : ℝ) ≤ 1 / 10000 := by
      have h2 : 8 * sc / (N : ℝ) ≤ 8 * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (18261468225 * 225 * (2 : ℝ) ^ (s - 7)) := by
        gcongr
      rw [show 8 * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (18261468225 * 225 * (2 : ℝ) ^ (s - 7)) =
          8 * 413 / (100 * 18261468225 * 225) by field_simp] at h2
      linarith only [h2]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    rw [show (8 + 12 / (T : ℝ) * (N : ℝ)) * sc / (N : ℝ) = 8 * sc / (N : ℝ) + 12 * sc / (T : ℝ) by field_simp]
    linarith only [h1, h8N]
  have hp0_sc : (215 / 100 : ℝ) * sc / (N14 : ℝ) ≤ 9 / 1000 := by
    have hN14_pow : (367 : ℝ) * 3 * (2 : ℝ) ^ (s - 7) ≤ (N14 : ℝ) := by
      have hs_eq : s - 6 = (s - 7) + 1 := by omega
      have h2_3 : (2 : ℕ) ^ (s - 7) ≤ 3 ^ (s - 7) := Nat.pow_le_pow_left (by norm_num) _
      have : 367 * 3 * 2 ^ (s - 7) ≤ N14 := by
        calc
          367 * 3 * 2 ^ (s - 7) ≤ 367 * 3 * 3 ^ (s - 7) := Nat.mul_le_mul_left _ h2_3
          _ = 367 * (3 * 3 ^ (s - 7)) := by ring
          _ = N14 := by dsimp [N14]; rw [hs_eq, pow_succ']
      exact_mod_cast this
    have h1 : (215 / 100 : ℝ) * sc / (N14 : ℝ) ≤
        (215 / 100 : ℝ) * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (367 * 3 * (2 : ℝ) ^ (s - 7)) := by
      gcongr
    have hpow_ne : (2 : ℝ) ^ (s - 7) ≠ 0 := by positivity
    rw [show (215 / 100 : ℝ) * (413 / 100 * (2 : ℝ) ^ (s - 7)) / (367 * 3 * (2 : ℝ) ^ (s - 7)) =
        215 * 413 / (100 * 100 * 367 * 3) by field_simp] at h1
    linarith only [h1]
  have hsqrt_sc : ((r + 3 : ℝ) * (N.sqrt : ℝ) * sc) / (N : ℝ) ≤ 1 / 1000 := by
    have hr_r : (r : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hr_le
    have hnsq_4 : (N.sqrt : ℝ) * (N14 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h1 : (N.sqrt * N14 ^ 2) ^ 2 ≤ N ^ 2 := by
        calc
          (N.sqrt * N14 ^ 2) ^ 2 = N.sqrt ^ 2 * N14 ^ 4 := by ring
          _ ≤ N * N := Nat.mul_le_mul (Nat.sqrt_le' N) hN14_4
          _ = N ^ 2 := by ring
      have : N.sqrt * N14 ^ 2 ≤ N := by
        by_contra! hgtN
        have hpow := Nat.pow_lt_pow_left hgtN (by norm_num : 2 ≠ 0)
        exact absurd h1 hpow.not_ge
      exact_mod_cast this
    have h1 : (r + 3 : ℝ) * (N.sqrt : ℝ) * sc / (N : ℝ) ≤ (r + 3 : ℝ) * sc / (N14 : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ (r + 3 : ℝ) * sc := by positivity
      nlinarith only [hnsq_4, hnn]
    have hs_pow : ((s : ℝ) + 4) * (2 : ℝ) ^ (s - 7) ≤ 11 * (3 : ℝ) ^ (s - 7) * (2 : ℝ) ^ (s - 7) := by
      have h11 : s + 4 ≤ 11 * 3 ^ (s - 7) := by
        have hbase : ∀ u : ℕ, u + 11 ≤ 11 * 3 ^ u := by
          intro u
          induction u with
          | zero => norm_num
          | succ u ih =>
            rw [pow_succ]
            have hpow1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
            nlinarith only [ih, hpow1]
        have hu := hbase (s - 7)
        have hs_7 : 7 ≤ s := hs7
        omega
      have h11_r : (s : ℝ) + 4 ≤ 11 * (3 : ℝ) ^ (s - 7) := by exact_mod_cast h11
      gcongr
    have hN14_sq : (367 * 3 : ℝ) ^ 2 * ((3 : ℝ) ^ (s - 7)) ^ 2 ≤ (N14 : ℝ) ^ 2 := by
      have hs_eq : s - 6 = (s - 7) + 1 := by omega
      have hN14_eq : (N14 : ℝ) = (367 * 3 : ℝ) * (3 : ℝ) ^ (s - 7) := by
        dsimp [N14]; rw [hs_eq, pow_succ']; push_cast; ring
      rw [hN14_eq]
      exact le_of_eq (by ring)
    have h2_le_3 : (2 : ℝ) ^ (s - 7) ≤ (3 : ℝ) ^ (s - 7) := by exact_mod_cast Nat.pow_le_pow_left (by norm_num) (s - 7)
    have h2 : (r + 3 : ℝ) * sc / (N14 : ℝ) ^ 2 ≤
        11 * (413 / 100) * ((3 : ℝ) ^ (s - 7)) ^ 2 / ((367 * 3 : ℝ) ^ 2 * ((3 : ℝ) ^ (s - 7)) ^ 2) := by
      have hnum : (r + 3 : ℝ) * sc ≤ 11 * (413 / 100) * ((3 : ℝ) ^ (s - 7)) ^ 2 := by
        calc
          (r + 3 : ℝ) * sc ≤ ((s : ℝ) + 4) * (413 / 100 * (2 : ℝ) ^ (s - 7)) := by
            exact mul_le_mul (by linarith only [hr_r]) hsc_pow2 (by positivity) (by positivity)
          _ = 413 / 100 * (((s : ℝ) + 4) * (2 : ℝ) ^ (s - 7)) := by ring
          _ ≤ 413 / 100 * (11 * (3 : ℝ) ^ (s - 7) * (2 : ℝ) ^ (s - 7)) := by gcongr
          _ ≤ 413 / 100 * (11 * (3 : ℝ) ^ (s - 7) * (3 : ℝ) ^ (s - 7)) := by gcongr
          _ = 11 * (413 / 100) * ((3 : ℝ) ^ (s - 7)) ^ 2 := by ring
      exact div_le_div₀ (by positivity) hnum (by positivity) hN14_sq
    have hpow_ne : ((3 : ℝ) ^ (s - 7)) ^ 2 ≠ 0 := by positivity
    rw [show 11 * (413 / 100) * ((3 : ℝ) ^ (s - 7)) ^ 2 / ((367 * 3 : ℝ) ^ 2 * ((3 : ℝ) ^ (s - 7)) ^ 2) =
        11 * 413 / (100 * (367 * 3) ^ 2) by field_simp] at h2
    linarith only [h1, h2]
  have hk_sc : (k : ℝ) * sc / (N : ℝ) ≤ 1 / 1000 := by
    have hk4 : ((k : ℝ) * sc) ^ 4 ≤ ((N : ℝ) / (5 * (N14 : ℝ))) ^ 4 := by
      have hk2 : (k : ℝ) ^ 2 ≤ (N : ℝ) / 30 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by linarith only [hk_sq] : k ^ 2 * 30 ≤ N)
      have hsc4 : sc ^ 4 ≤ (N : ℝ) := by
        rw [show sc ^ 4 = (sc ^ 2) ^ 2 by ring, hsc_sq]
        exact_mod_cast (Nat.pow_le_pow_left h2s3_le_Q₁ 2).trans hQ₁_sq
      have hN14_real : (N14 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN14_4
      calc
        ((k : ℝ) * sc) ^ 4 = ((k : ℝ) ^ 2) ^ 2 * sc ^ 4 := by ring
        _ ≤ ((N : ℝ) / 30) ^ 2 * (N : ℝ) := by gcongr
        _ = (1 / 900 : ℝ) * (N : ℝ) ^ 3 := by ring
        _ = (1 / 900 : ℝ) * ((N : ℝ) ^ 3 * (N14 : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by
          have : (N14 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ (1 / 900 : ℝ) * ((N : ℝ) ^ 3 * (N : ℝ) / (N14 : ℝ) ^ 4) := by gcongr
        _ = (1 / 900 : ℝ) * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by ring
        _ ≤ (1 / 625 : ℝ) * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by gcongr; norm_num
        _ = ((N : ℝ) / (5 * (N14 : ℝ))) ^ 4 := by ring
    have hk_le_div : (k : ℝ) * sc ≤ (N : ℝ) / (5 * (N14 : ℝ)) := by
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
      linarith only [this, hk4]
    have hN14_ge : (367 : ℝ) ≤ (N14 : ℝ) := by
      have : 1 ≤ 3 ^ (s - 6) := Nat.one_le_pow _ _ (by norm_num)
      have : 367 ≤ N14 := by
        calc 367 = 367 * 1 := by ring
          _ ≤ 367 * 3 ^ (s - 6) := Nat.mul_le_mul_left 367 this
      exact_mod_cast this
    have h5 : (N : ℝ) / (5 * (N14 : ℝ)) ≤ (N : ℝ) / 1000 := by
      gcongr
      linarith only [hN14_ge]
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_iff₀ hN_pos_r]
    linarith only [hk_le_div, h5]
  apply hcombine N14 a T T hN14_pos hN14_4 ha2 hasq hT_pos hT_pos hTc1 hTc2 hsurv_sc.2
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos_r.ne'
  have hsc_ne : sc ≠ 0 := hsc_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := by positivity
  have hN14_ne : (N14 : ℝ) ≠ 0 := by positivity
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hlog_ne : Real.log (a : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < a)))
  set E : ℝ := (k : ℝ) + ((r + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
      (N.sqrt : ℝ) + (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
      (8 + (9 / (2 * (T : ℝ)) + 15 / (2 * (T : ℝ))) * (N : ℝ)))
  have herr_sc : E * sc / (N : ℝ) ≤ 155 / 1000 := by
    have hsplit_eq : E * sc / (N : ℝ) =
        (k : ℝ) * sc / (N : ℝ) + ((r + 3 : ℝ) * (N.sqrt : ℝ) * sc) / (N : ℝ) +
        (215 / 100 : ℝ) * sc / (N14 : ℝ) +
        ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) * sc +
        (8 + 12 / (T : ℝ) * (N : ℝ)) * sc / (N : ℝ) := by
      dsimp [E]
      field_simp
      ring
    rw [hsplit_eq]
    linarith only [hk_sc, hsqrt_sc, hp0_sc, hpi_sc, hj_sc]
  have hlt_sc : E * sc / (N : ℝ) < (1 / 2 : ℝ) * (phiProd * sc) * (1 - tail - sq) :=
    lt_of_le_of_lt herr_sc (lt_of_lt_of_le (by norm_num) hsurv_sc.1)
  have hmul_N : E < (N : ℝ) / 2 * phiProd * (1 - tail - sq) := by
    have hmul_lt := mul_lt_mul_of_pos_right hlt_sc (div_pos hN_pos_r hsc_pos)
    have heq1 : E * sc / (N : ℝ) * ((N : ℝ) / sc) = E := by field_simp
    have heq2 : (1 / 2 : ℝ) * (phiProd * sc) * (1 - tail - sq) * ((N : ℝ) / sc) =
        (N : ℝ) / 2 * phiProd * (1 - tail - sq) := by field_simp
    rw [heq1, heq2] at hmul_lt
    exact hmul_lt
  have hmul_N' : (k : ℝ) + ((r + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
      (N.sqrt : ℝ) + (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
      (8 + (9 / (2 * (T : ℝ)) + 15 / (2 * (T : ℝ))) * (N : ℝ))) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) := by
    simpa [E] using hmul_N
  change (k : ℝ) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
    ((r + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
      (N.sqrt : ℝ) + (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
      (8 + (9 / (2 * (T : ℝ)) + 15 / (2 * (T : ℝ))) * (N : ℝ)))
  linarith only [hmul_N']

set_option maxHeartbeats 600000 in
private lemma sieve_contradiction (k n : ℕ) (hn_pos : 0 < n)
    (hrep : OMA.S_oeis_a085264.representations n ≤ k)
    (hgt : (2 * (100 * (k + 300000) + 15 * k ^ 2) + 2) ^ 2 < n) : False := by
  let N := n.sqrt
  have hNsq : N ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_lt : n < (N + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hN_lb : 2 * (100 * (k + 300000) + 15 * k ^ 2) + 2 ≤ N :=
    Nat.le_sqrt'.mpr hgt.le
  have hN_6e7 : 60000002 ≤ N := by nlinarith only [hN_lb]
  have hk_lin : 200 * k < N := by nlinarith only [hN_lb]
  have hk_sq : 30 * k ^ 2 ≤ N := by nlinarith only [hN_lb]
  have hNsqrt_lb : 7745 ≤ N.sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hN_6e7])
  -- Prime square divisors of n (odd)
  let PsqFin := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)
  let ps_all := PsqFin.sort (· ≤ ·)
  have hps_nodup : ps_all.Nodup := PsqFin.sort_nodup _
  have hps_sorted : ps_all.Pairwise (· ≤ ·) := PsqFin.pairwise_sort _
  have hps_strict : ps_all.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hps_sorted i j hi hj hij
    have hne : ps_all[i] ≠ ps_all[j] := fun h => by
      have heq : (⟨i, hi⟩ : Fin ps_all.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hps_nodup h
      simp only [Fin.mk.injEq] at heq
      omega
    exact lt_of_le_of_ne hle hne
  have hps_prop : ∀ p ∈ ps_all, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ N := by
    intro p hp
    rw [Finset.mem_sort] at hp
    simp only [PsqFin, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rcases hp with ⟨⟨hpr, _, _⟩, hp2, hdvd⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · exact False.elim (hp2 rfl)
      · exact h
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hple : p ≤ N := by
      have hsq_le : p ^ 2 ≤ n := Nat.le_of_dvd hn_pos hdvd
      by_contra! hgtN
      have : (N + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hgtN 2
      omega
    exact ⟨hpr, hp2, hdvd, h3, hodd, hple⟩
  -- Split ps_all into ps₁ (prod ≤ N.sqrt) and ps₂
  let split := takePrefixProd ps_all 1 N.sqrt
  let ps₁ := split.1
  let ps₂ := split.2
  have hsplit := takePrefixProd_spec ps_all 1 N.sqrt
    (fun p hp => (hps_prop p hp).1.one_le) le_rfl (Nat.one_le_of_lt (by omega : 0 < N.sqrt))
  have happ : ps₁ ++ ps₂ = ps_all := hsplit.1
  have hQ₁_le_sqrt : ps₁.prod ≤ N.sqrt := by simpa using hsplit.2.1
  have hQ₁_sq : ps₁.prod ^ 2 ≤ N := Nat.le_sqrt'.mp hQ₁_le_sqrt
  let Q₁ := ps₁.prod
  let Q₂ := ps₂.prod
  have hQ₁_pos : 1 ≤ Q₁ := List.prod_pos fun p hp => (hps_prop p (happ ▸ List.mem_append_left _ hp)).1.pos
  have hQ₁_odd : Q₁ % 2 = 1 := list_prod_odd ps₁ fun p hp => (hps_prop p (happ ▸ List.mem_append_left _ hp)).2.2.2.2.1
  have hps₁_nodup : ps₁.Nodup := (happ ▸ hps_nodup).sublist (List.sublist_append_left _ _)
  have hps₂_nodup : ps₂.Nodup := (happ ▸ hps_nodup).sublist (List.sublist_append_right _ _)
  have hps₁_strict : ps₁.Pairwise (· < ·) := (happ ▸ hps_strict).sublist (List.sublist_append_left _ _)
  have hps₂_strict : ps₂.Pairwise (· < ·) := (happ ▸ hps_strict).sublist (List.sublist_append_right _ _)
  have hQ_all_dvd : (Q₁ * Q₂) ^ 2 ∣ n := by
    rw [← List.prod_append, happ]
    exact list_prod_sq_dvd_of_nodup_primes n ps_all hps_nodup fun p hp =>
      ⟨(hps_prop p hp).1, (hps_prop p hp).2.2.1⟩
  have hQ_all_le : Q₁ * Q₂ ≤ N := by
    have hsq : (Q₁ * Q₂) ^ 2 ≤ n := Nat.le_of_dvd hn_pos hQ_all_dvd
    by_contra! hgtN
    have : (N + 1) ^ 2 ≤ (Q₁ * Q₂) ^ 2 := Nat.pow_le_pow_left hgtN 2
    omega
  -- Sieve set S and Good subset
  let S := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)
  let Good := S.filter (fun j => Squarefree (n - j ^ 2))
  have hGood_le_rep : Good.card ≤ OMA.S_oeis_a085264.representations n := by
    unfold OMA.S_oeis_a085264.representations
    refine Finset.card_le_card fun j hj => ?_
    simp only [Good, S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
    have hj_le : j < N + 1 := by omega
    have hj_sq : j ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hj.1.1.2 (by norm_num)) hNsq
    exact ⟨hj_le, hj.1.1.1, hj_sq, hj.2⟩
  have hGood_le_k : Good.card ≤ k := hGood_le_rep.trans hrep
  -- Five bad Finsets covering S \ Good
  let P₀ := (N / (2 * Q₁)).sqrt
  have hP₀_ge : 62 ≤ P₀ := by
    refine Nat.le_sqrt'.mpr ?_
    have hdiv : 3844 * (2 * Q₁) ≤ N := by
      have hsq : (7688 * Q₁) ^ 2 < N ^ 2 := by
        calc
          (7688 * Q₁) ^ 2 = 59105344 * Q₁ ^ 2 := by ring
          _ ≤ 59105344 * N := Nat.mul_le_mul_left _ hQ₁_sq
          _ < N * N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = N ^ 2 := by ring
      have : 7688 * Q₁ < N := by
        by_contra! hge
        have := Nat.pow_le_pow_left hge 2
        omega
      have hmul_eq : 3844 * (2 * Q₁) = 7688 * Q₁ := by ring
      omega
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr hdiv
  let P_small := (Finset.Icc 3 P₀).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let P_med := (Finset.Ioc P₀ N.sqrt).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let P_hi := (Finset.Ioc N.sqrt (N / 3)).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let B₁ := ps₂.toFinset.biUnion fun q => S.filter (fun j => q ∣ j)
  let B₂ := P_small.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₃ := P_med.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₄ := P_hi.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₅ := (Finset.Icc 1 8).biUnion fun m =>
      (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ hasOddPrimeRep N n m j = true)
  have hcover : S \ Good ⊆ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hjS := hj.1
    have hjNot : ¬ Squarefree (n - j ^ 2) := by
      intro hsq
      exact hj.2 (Finset.mem_filter.mpr ⟨hjS, hsq⟩)
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hjS
    have hj_sq : j ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hjS.1.2 (by norm_num)) hNsq
    have hdiff_pos : 0 < n - j ^ 2 := Nat.sub_pos_of_lt hj_sq
    have hdiff_odd : (n - j ^ 2) % 2 = 1 := by
      have hjpar := hjS.2.1
      have : j ^ 2 % 2 = j % 2 := by rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
      omega
    have hnot_sf := (Nat.squarefree_iff_prime_squarefree).not.mp hjNot
    push Not at hnot_sf
    obtain ⟨p, hp, hdvd⟩ := hnot_sf
    rw [← pow_two] at hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h4 : 2 ∣ n - j ^ 2 := dvd_trans (by decide : 2 ∣ 2 ^ 2) hdvd
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp_le_N : p ≤ N := by
      have hle : p ^ 2 ≤ n - j ^ 2 := Nat.le_of_dvd hdiff_pos hdvd
      by_contra! hgtN
      have : (N + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hgtN 2
      omega
    by_cases hpdvdn : p ^ 2 ∣ n
    · have hp_mem : p ∈ ps_all := by
        rw [Finset.mem_sort]
        simp only [PsqFin, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp, dvd_trans (dvd_pow_self p (by norm_num)) hpdvdn, hn_pos.ne'⟩, hp2, hpdvdn⟩
      have hnot_ps1 : p ∉ ps₁ := by
        intro hp1
        have hpdvdQ1 : p ∣ Q₁ := List.dvd_prod hp1
        have hpdvd_j2 : p ^ 2 ∣ j ^ 2 := by
          have : j ^ 2 = n - (n - j ^ 2) := by omega
          rw [this]
          exact Nat.dvd_sub hpdvdn hdvd
        have hpdvd_j : p ∣ j := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by norm_num)) hpdvd_j2)
        have hdiv_g : p ∣ Nat.gcd j Q₁ := Nat.dvd_gcd hpdvd_j hpdvdQ1
        rw [hjS.2.2] at hdiv_g
        have := Nat.le_of_dvd (by norm_num) hdiv_g
        omega
      have hp_ps2 : p ∈ ps₂ := by
        rw [← happ, List.mem_append] at hp_mem
        rcases hp_mem with h1 | h2
        · exact False.elim (hnot_ps1 h1)
        · exact h2
      have hpdvd_j : p ∣ j := by
        have hpdvd_j2 : p ^ 2 ∣ j ^ 2 := by
          have : j ^ 2 = n - (n - j ^ 2) := by omega
          rw [this]
          exact Nat.dvd_sub hpdvdn hdvd
        exact hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by norm_num)) hpdvd_j2)
      refine Finset.mem_union_left _ ?_
      simp only [B₁, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, S, Finset.mem_Ico]
      exact ⟨p, hp_ps2, ⟨hjS.1, hjS.2⟩, hpdvd_j⟩
    · refine Finset.mem_union_right _ ?_
      by_cases hp0 : p ≤ P₀
      · refine Finset.mem_union_left _ ?_
        simp only [B₂, P_small, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S, Finset.mem_Ico]
        exact ⟨p, ⟨⟨hp3, hp0⟩, hp, hpdvdn⟩, ⟨hjS.1, hjS.2⟩, hdvd⟩
      · refine Finset.mem_union_right _ ?_
        by_cases hpsqrt : p ≤ N.sqrt
        · refine Finset.mem_union_left _ ?_
          simp only [B₃, P_med, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, S, Finset.mem_Ico]
          exact ⟨p, ⟨⟨by omega, hpsqrt⟩, hp, hpdvdn⟩, ⟨hjS.1, hjS.2⟩, hdvd⟩
        · refine Finset.mem_union_right _ ?_
          by_cases hplo : p ≤ N / 3
          · refine Finset.mem_union_left _ ?_
            simp only [B₄, P_hi, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, S, Finset.mem_Ico]
            exact ⟨p, ⟨⟨by omega, hplo⟩, hp, hpdvdn⟩, ⟨hjS.1, hjS.2⟩, hdvd⟩
          · refine Finset.mem_union_right _ ?_
            let m := (n - j ^ 2) / p ^ 2
            have hm_eq : j ^ 2 + m * p ^ 2 = n := by
              have : m * p ^ 2 = n - j ^ 2 := Nat.div_mul_cancel hdvd
              omega
            have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hdiff_pos hdvd) (by positivity)
            have hm_le8 : m ≤ 8 := by
              have h3p : N + 1 ≤ 3 * p := by omega
              have h9p : (N + 1) ^ 2 ≤ 9 * p ^ 2 := by
                calc
                  (N + 1) ^ 2 ≤ (3 * p) ^ 2 := Nat.pow_le_pow_left h3p 2
                  _ = 9 * p ^ 2 := by ring
              have hm9 : m * p ^ 2 < 9 * p ^ 2 := by
                have hmn : m * p ^ 2 ≤ n := by omega
                exact hmn.trans_lt (hn_lt.trans_le h9p)
              have : m < 9 := Nat.lt_of_mul_lt_mul_right hm9
              omega
            simp only [B₅, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨m, ⟨hm_pos, hm_le8⟩, hjS.1, hjS.2.1,
              (hasOddPrimeRep_iff N n m j).mpr ⟨p, Finset.mem_range.mpr (by omega), hp, hp2, hm_eq⟩⟩
  have hS_sub_Good : S.card ≤ Good.card + B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by
    have h1 : (S \ Good).card = S.card - Good.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have h2 := Finset.card_le_card hcover
    have h3 : (B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))).card ≤ B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by
      have u1 := Finset.card_union_le B₁ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
      have u2 := Finset.card_union_le B₂ (B₃ ∪ (B₄ ∪ B₅))
      have u3 := Finset.card_union_le B₃ (B₄ ∪ B₅)
      have u4 := Finset.card_union_le B₄ B₅
      omega
    omega
  -- Upper bounds on B₁..B₅ in ℝ
  have hS_lb := card_S_ge N n Q₁ (by omega) hQ₁_pos hQ₁_odd
  let L := (N - 1) / (2 * Q₁)
  have hB₁_le : (B₁.card : ℝ) ≤ (Q₁.totient : ℝ) * (L : ℝ) * (∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ)) +
      (ps₂.length : ℝ) * (Q₁.totient : ℝ) := by
    have hsum : B₁.card ≤ ∑ q ∈ ps₂.toFinset, (S.filter (fun j => q ∣ j)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ q ∈ ps₂.toFinset, ((S.filter (fun j => q ∣ j)).card : ℝ) ≤
        (Q₁.totient : ℝ) * (L : ℝ) * ((1 : ℝ) / (q : ℝ)) + (Q₁.totient : ℝ) := by
      intro q hq
      rw [List.mem_toFinset] at hq
      have hqp := hps_prop q (happ ▸ List.mem_append_right _ hq)
      have hq_not_ps1 : q ∉ ps₁ := by
        intro hq1
        have hdisj_list := List.nodup_append.mp (happ ▸ hps_nodup)
        exact hdisj_list.2.2 q hq1 q hq rfl
      have hcop_qQ1 : Nat.Coprime q Q₁ := by
        refine Nat.coprime_list_prod_right_iff.mpr fun p hp => ?_
        have hpp := hps_prop p (happ ▸ List.mem_append_left _ hp)
        have hne : q ≠ p := fun heq => hq_not_ps1 (heq ▸ hp)
        exact (Nat.coprime_primes hqp.1 hpp.1).mpr hne
      have hcop_q2Q1 : Nat.Coprime q (2 * Q₁) :=
        Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hqp.2.2.2.2.1)) hcop_qQ1
      have hfilt : S.filter (fun j => q ∣ j) = S.filter (fun j => j % q = 0 % q) := by
        refine Finset.filter_congr fun j _ => ?_
        rw [Nat.dvd_iff_mod_eq_zero, Nat.zero_mod]
      rw [hfilt]
      have hle := card_S_filter_modEq_le N n Q₁ q 0 hQ₁_pos hQ₁_odd hqp.1.pos hcop_q2Q1
      have hdiv_eq : (N - 1) / (2 * Q₁ * q) = L / q := by
        dsimp [L]
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv_eq] at hle
      have hle_real : ((S.filter (fun j => j % q = 0 % q)).card : ℝ) ≤
          (Q₁.totient : ℝ) * (((L / q : ℕ) : ℝ) + 1) := by
        exact_mod_cast hle
      have hdiv_real : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.1.pos
        rw [le_div_iff₀ hqpos]
        exact_mod_cast Nat.div_mul_le_self L q
      have htot_nonneg : (0 : ℝ) ≤ (Q₁.totient : ℝ) := by positivity
      calc
        ((S.filter (fun j => j % q = 0 % q)).card : ℝ)
            ≤ (Q₁.totient : ℝ) * (((L / q : ℕ) : ℝ) + 1) := hle_real
        _ ≤ (Q₁.totient : ℝ) * ((L : ℝ) / (q : ℝ) + 1) := by gcongr
        _ = (Q₁.totient : ℝ) * (L : ℝ) * ((1 : ℝ) / (q : ℝ)) + (Q₁.totient : ℝ) := by ring
    calc
      (B₁.card : ℝ) ≤ ∑ q ∈ ps₂.toFinset, ((S.filter (fun j => q ∣ j)).card : ℝ) := by
        exact_mod_cast hsum
      _ ≤ ∑ q ∈ ps₂.toFinset,
          ((Q₁.totient : ℝ) * (L : ℝ) * ((1 : ℝ) / (q : ℝ)) + (Q₁.totient : ℝ)) :=
        Finset.sum_le_sum fun q hq => hterm q hq
      _ = (Q₁.totient : ℝ) * (L : ℝ) * (∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ)) +
          (ps₂.toFinset.card : ℝ) * (Q₁.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = (Q₁.totient : ℝ) * (L : ℝ) * (∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ)) +
          (ps₂.length : ℝ) * (Q₁.totient : ℝ) := by
        rw [List.toFinset_card_of_nodup hps₂_nodup]
  have hB₂_le : (B₂.card : ℝ) ≤ (Q₁.totient : ℝ) * (L : ℝ) * (∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2) +
      (P₀ : ℝ) * (Q₁.totient : ℝ) := by
    have hsum : B₂.card ≤ ∑ p ∈ P_small, (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ p ∈ P_small, ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) ≤
        (Q₁.totient : ℝ) * (L : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q₁.totient : ℝ) := by
      intro p hp
      simp only [P_small, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hp3, hpP₀⟩, hpr, hndvd⟩
      have hp2 : p ≠ 2 := by omega
      have hp_odd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with rfl | h
        · exact False.elim (hp2 rfl)
        · exact h
      have hcop_pQ1 : Nat.Coprime p Q₁ := by
        refine Nat.coprime_list_prod_right_iff.mpr fun q hq => ?_
        have hqp := hps_prop q (happ ▸ List.mem_append_left _ hq)
        have hne : p ≠ q := fun heq => hndvd (heq ▸ hqp.2.2.1)
        exact (Nat.coprime_primes hpr hqp.1).mpr hne
      have hcop_p2Q1 : Nat.Coprime (p ^ 2) (2 * Q₁) := by
        have hp2_odd : (p ^ 2) % 2 = 1 := by rw [pow_two, Nat.mul_mod, hp_odd]
        exact (Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp2_odd))
          (hcop_pQ1.pow_left 2))
      let Rp := (Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)
      have hsub_R : S.filter (fun j => p ^ 2 ∣ n - j ^ 2) ⊆
          Rp.biUnion fun r => S.filter (fun j => j % p ^ 2 = r % p ^ 2) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hjS := hj.1
        have hjIco := (Finset.mem_filter.mp hjS).1
        have hj_sq : j ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left (Finset.mem_Ico.mp hjIco).2 (by norm_num)) hNsq
        rcases hj.2 with ⟨t, ht⟩
        have hn : n = j ^ 2 + p ^ 2 * t := by omega
        have hjmod : (j % p ^ 2) ^ 2 % p ^ 2 = n % p ^ 2 := by
          rw [hn, Nat.add_mul_mod_self_left, ← Nat.pow_mod]
        simp only [Finset.mem_biUnion, Rp, Finset.mem_filter, Finset.mem_range]
        refine ⟨j % p ^ 2, ⟨Nat.mod_lt _ (by positivity), hjmod⟩, hjS, ?_⟩
        rw [Nat.mod_mod]
      have hcard_p : (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card ≤
          Rp.card * (Q₁.totient * (L / p ^ 2 + 1)) := by
        calc
          (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card
              ≤ ∑ r ∈ Rp, (S.filter (fun j => j % p ^ 2 = r % p ^ 2)).card :=
            (Finset.card_le_card hsub_R).trans Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ Rp, Q₁.totient * (L / p ^ 2 + 1) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hle := card_S_filter_modEq_le N n Q₁ (p ^ 2) r hQ₁_pos hQ₁_odd (Nat.one_le_pow _ _ hpr.pos) hcop_p2Q1
            have hdiv_eq : (N - 1) / (2 * Q₁ * p ^ 2) = L / p ^ 2 := by
              dsimp [L]; rw [Nat.div_div_eq_div_mul]
            rwa [hdiv_eq] at hle
          _ = Rp.card * (Q₁.totient * (L / p ^ 2 + 1)) := by simp
      have hRp2 : Rp.card ≤ 2 := card_mod_sq_roots_le_two n p hpr hp2 hndvd
      have hcard_p2 : (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card ≤
          2 * Q₁.totient * (L / p ^ 2 + 1) := by
        have := hcard_p.trans (Nat.mul_le_mul_right _ hRp2)
        nlinarith
      have hreal1 : ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) ≤
          2 * (Q₁.totient : ℝ) * (((L / p ^ 2 : ℕ) : ℝ) + 1) := by
        exact_mod_cast hcard_p2
      have hdiv_real : ((L / p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) / (p : ℝ) ^ 2 := by
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hp2_pos]
        exact_mod_cast Nat.div_mul_le_self L (p ^ 2)
      have htot_nn : (0 : ℝ) ≤ (Q₁.totient : ℝ) := by positivity
      calc
        ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ)
            ≤ 2 * (Q₁.totient : ℝ) * (((L / p ^ 2 : ℕ) : ℝ) + 1) := hreal1
        _ ≤ 2 * (Q₁.totient : ℝ) * ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by gcongr
        _ = (Q₁.totient : ℝ) * (L : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q₁.totient : ℝ) := by ring
    have hP_small_card : 2 * P_small.card ≤ P₀ := by
      have hsub : P_small ⊆ (Finset.Icc 1 (P₀ / 2)).image (fun m => 2 * m + 1) := by
        intro p hp
        simp only [P_small, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_odd : p % 2 = 1 := by
          rcases hp.2.1.eq_two_or_odd with rfl | h
          · omega
          · exact h
        simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Nat.card_Icc] at hle
      omega
    calc
      (B₂.card : ℝ) ≤ ∑ p ∈ P_small, ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) := by
        exact_mod_cast hsum
      _ ≤ ∑ p ∈ P_small,
          ((Q₁.totient : ℝ) * (L : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q₁.totient : ℝ)) :=
        Finset.sum_le_sum fun p hp => hterm p hp
      _ = (Q₁.totient : ℝ) * (L : ℝ) * (∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2) +
          (2 * (P_small.card : ℝ)) * (Q₁.totient : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Q₁.totient : ℝ) * (L : ℝ) * (∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2) +
          (P₀ : ℝ) * (Q₁.totient : ℝ) := by
        have hP_real : 2 * (P_small.card : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP_small_card
        have htot_nn : (0 : ℝ) ≤ (Q₁.totient : ℝ) := by positivity
        gcongr
  have hB₃_le : (B₃.card : ℝ) ≤ (N : ℝ) / (P₀ : ℝ) + (N.sqrt : ℝ) := by
    have hsum : B₃.card ≤ ∑ p ∈ P_med, (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ p ∈ P_med, ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) ≤
        (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      simp only [P_med, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨hpP₀, hpsqrt⟩, hpr, hndvd⟩
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      have hp2 : p ≠ 2 := by omega
      let Rp := (Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)
      have hsub_R : S.filter (fun j => p ^ 2 ∣ n - j ^ 2) ⊆
          Rp.biUnion fun r => (Finset.Ico 1 N).filter (fun j => j % p ^ 2 = r % p ^ 2) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hjIco := (Finset.mem_filter.mp hj.1).1
        have hj_sq : j ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left (Finset.mem_Ico.mp hjIco).2 (by norm_num)) hNsq
        rcases hj.2 with ⟨t, ht⟩
        have hn : n = j ^ 2 + p ^ 2 * t := by omega
        have hjmod : (j % p ^ 2) ^ 2 % p ^ 2 = n % p ^ 2 := by
          rw [hn, Nat.add_mul_mod_self_left, ← Nat.pow_mod]
        simp only [Finset.mem_biUnion, Rp, Finset.mem_filter, Finset.mem_range]
        refine ⟨j % p ^ 2, ⟨Nat.mod_lt _ (by positivity), hjmod⟩, hjIco, ?_⟩
        rw [Nat.mod_mod]
      have hcard_p : (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card ≤
          2 * ((N - 1) / p ^ 2 + 1) := by
        calc
          (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card
              ≤ ∑ r ∈ Rp, ((Finset.Ico 1 N).filter (fun j => j % p ^ 2 = r % p ^ 2)).card :=
            (Finset.card_le_card hsub_R).trans Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ Rp, ((N - 1) / p ^ 2 + 1) :=
            Finset.sum_le_sum fun r _ => card_Ico_modEq_le N (p ^ 2) r (Nat.one_le_pow _ _ hpr.pos)
          _ = Rp.card * ((N - 1) / p ^ 2 + 1) := by simp
          _ ≤ 2 * ((N - 1) / p ^ 2 + 1) := Nat.mul_le_mul_right _ (card_mod_sq_roots_le_two n p hpr hp2 hndvd)
      have hreal1 : ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) ≤
          2 * (((N - 1) / p ^ 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast hcard_p
      have hdiv_real : (((N - 1) / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
        have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hp2_pos]
        have : ((N - 1) / p ^ 2) * p ^ 2 ≤ N := (Nat.div_mul_le_self (N - 1) (p ^ 2)).trans (by omega)
        exact_mod_cast this
      have hmul_comm2 : 2 * ((N : ℝ) / (p : ℝ) ^ 2) = (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by ring
      linarith
    have hP_med_card : 2 * P_med.card ≤ N.sqrt := by
      have hsub : P_med ⊆ (Finset.Icc 1 (N.sqrt / 2)).image (fun m => 2 * m + 1) := by
        intro p hp
        simp only [P_med, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_odd : p % 2 = 1 := by
          rcases hp.2.1.eq_two_or_odd with rfl | h
          · omega
          · exact h
        simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Nat.card_Icc] at hle
      omega
    have htail_med : ∑ p ∈ P_med, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (P₀ : ℝ) := by
      let m₀ := (P₀ + 1) / 2
      let m₁ := N.sqrt / 2 + 1
      have hm₀ : 1 ≤ m₀ := by dsimp [m₀]; omega
      have hmap : ∑ p ∈ P_med, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (m₀ : ℝ)) := by
        refine sum_odd_primes_subset_Ico_le P_med m₀ m₁ hm₀ fun p hp => ?_
        simp only [P_med, Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp_odd : p % 2 = 1 := by
          rcases hp.2.1.eq_two_or_odd with rfl | h
          · omega
          · exact h
        exact ⟨hp_odd, by omega, by omega⟩
      have hm₀_le : (P₀ : ℝ) ≤ 2 * (m₀ : ℝ) := by
        exact_mod_cast (by dsimp [m₀]; omega : P₀ ≤ 2 * m₀)
      have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
      have hdiv_le : (1 : ℝ) / (2 * (m₀ : ℝ)) ≤ (1 : ℝ) / (P₀ : ℝ) :=
        one_div_le_one_div_of_le hP0_pos hm₀_le
      exact hmap.trans hdiv_le
    calc
      (B₃.card : ℝ) ≤ ∑ p ∈ P_med, ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) := by
        exact_mod_cast hsum
      _ ≤ ∑ p ∈ P_med, ((N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) :=
        Finset.sum_le_sum fun p hp => hterm p hp
      _ = (N : ℝ) * (∑ p ∈ P_med, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (P_med.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (N : ℝ) * ((1 : ℝ) / (P₀ : ℝ)) + (N.sqrt : ℝ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        have hmed_r : 2 * (P_med.card : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hP_med_card
        nlinarith [htail_med]
      _ = (N : ℝ) / (P₀ : ℝ) + (N.sqrt : ℝ) := by ring
  have hB₄_bound : ∀ a : ℕ, 2 ≤ a → a ^ 2 ≤ N / 3 →
      (B₄.card : ℝ) ≤ (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) := by
    intro a ha2 hasq
    have hsum : B₄.card ≤ ∑ p ∈ P_hi, (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card :=
      Finset.card_biUnion_le
    have hterm : ∀ p ∈ P_hi, (S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card ≤ 1 := by
      intro p hp
      simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨hpsqrt, _⟩, hpr, hndvd⟩
      have hp2 : p ≠ 2 := by
        have := hNsqrt_lb
        omega
      have hNp : N < p ^ 2 := Nat.sqrt_lt'.mp hpsqrt
      have hfilt_eq : S.filter (fun j => p ^ 2 ∣ n - j ^ 2) =
          (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2) := by
        ext j
        simp only [S, Finset.mem_filter]
        tauto
      rw [hfilt_eq]
      exact card_S_bad_prime_le_one N n Q₁ p hpr hp2 hndvd hNp hNsq
    have hPhi_le : P_hi.card ≤ Nat.primeCounting (N / 3) := by
      have hsub : P_hi ⊆ Nat.primesLE (N / 3) := by
        intro p hp
        simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
        rw [Nat.mem_primesLE]
        exact ⟨hp.1.2, hp.2.1⟩
      simpa [Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card hsub
    have hB4_pi : (B₄.card : ℝ) ≤ (Nat.primeCounting (N / 3) : ℝ) := by
      exact_mod_cast (hsum.trans (Finset.sum_le_sum hterm |>.trans (by simp [hPhi_le])))
    have hx_gt : (1 : ℝ) < ((N / 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < N / 3)
    have hcheb := Chebyshev.pi_le_log4_mul_div hx_gt
    rw [Nat.floor_natCast] at hcheb
    have hlog4 : Real.log 4 ≤ (13863 : ℝ) / 10000 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
      have := Real.log_two_lt_d9
      linarith
    have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have ha_le_sqrt : (a : ℝ) ≤ √((N / 3 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hasq
    have hx_le_N3 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self N 3
    have hsqrt_le : √((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / (3 * (a : ℝ)) := by
      have hsq : √((N / 3 : ℕ) : ℝ) * √((N / 3 : ℕ) : ℝ) = ((N / 3 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      rw [le_div_iff₀ (by positivity)]
      calc
        √((N / 3 : ℕ) : ℝ) * (3 * (a : ℝ)) = 3 * (√((N / 3 : ℕ) : ℝ) * (a : ℝ)) := by ring
        _ ≤ 3 * (√((N / 3 : ℕ) : ℝ) * √((N / 3 : ℕ) : ℝ)) := by gcongr
        _ = 3 * ((N / 3 : ℕ) : ℝ) := by rw [hsq]
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 3
    have hlog_a : Real.log (a : ℝ) ≤ Real.log √((N / 3 : ℕ) : ℝ) :=
      Real.log_le_log ha_real_pos ha_le_sqrt
    have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
    have hlog_sq_pos : 0 < Real.log √((N / 3 : ℕ) : ℝ) := lt_of_lt_of_le hlog_a_pos hlog_a
    have h1 : Real.log 4 * ((N / 3 : ℕ) : ℝ) / Real.log √((N / 3 : ℕ) : ℝ) ≤
        (13863 : ℝ) / 10000 * ((N : ℝ) / 3) / Real.log (a : ℝ) := by
      gcongr
    calc
      (B₄.card : ℝ) ≤ Real.log 4 * ((N / 3 : ℕ) : ℝ) / Real.log √((N / 3 : ℕ) : ℝ) +
          √((N / 3 : ℕ) : ℝ) := hB4_pi.trans hcheb
      _ ≤ (13863 : ℝ) / 10000 * ((N : ℝ) / 3) / Real.log (a : ℝ) + (N : ℝ) / (3 * (a : ℝ)) :=
          add_le_add h1 hsqrt_le
      _ = (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) := by ring
  have hB₅_bound : ∀ T₁ T₂ : ℕ, 1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      (B₅.card : ℝ) ≤ 8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ) := by
    intro T₁ T₂ hT1 hT2 hT1c hT2c
    have hsum : B₅.card ≤ ∑ m ∈ Finset.Icc 1 8,
        ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
          hasOddPrimeRep N n m j = true)).card :=
      Finset.card_biUnion_le
    have hm_bound : ∀ m ∈ Finset.Icc 1 8,
        (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
          hasOddPrimeRep N n m j = true)).card : ℝ) ≤
          1 + (if m ≤ 3 then (3 : ℝ) / (2 * (T₁ : ℝ)) else (3 : ℝ) / (2 * (T₂ : ℝ))) * (N : ℝ) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      split_ifs with hm3
      · have hw1 : 1 ≤ m.sqrt := Nat.le_sqrt.mpr (by simpa using hm.1)
        have hcube : T₁ ^ 3 ≤ m.sqrt * N := hT1c.trans (Nat.le_mul_of_pos_left N hw1)
        have hb := jarnik_bound_m N n m T₁ hm.1 (by omega) hNsq hn_lt hT1 hcube
        have hbr : (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
            hasOddPrimeRep N n m j = true)).card : ℝ) ≤
            1 + (((3 * N) / (2 * T₁) : ℕ) : ℝ) := by exact_mod_cast hb
        have hdiv : (((3 * N) / (2 * T₁) : ℕ) : ℝ) ≤ (3 * (N : ℝ)) / (2 * (T₁ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (3 * N) (2 * T₁)
        linarith [show (3 * (N : ℝ)) / (2 * (T₁ : ℝ)) = (3 / (2 * (T₁ : ℝ))) * (N : ℝ) by ring]
      · have hm4 : 4 ≤ m := by omega
        have hw2 : 2 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
        have hcube : T₂ ^ 3 ≤ m.sqrt * N := hT2c.trans (Nat.mul_le_mul_right N hw2)
        have hb := jarnik_bound_m N n m T₂ hm.1 (by omega) hNsq hn_lt hT2 hcube
        have hbr : (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
            hasOddPrimeRep N n m j = true)).card : ℝ) ≤
            1 + (((3 * N) / (2 * T₂) : ℕ) : ℝ) := by exact_mod_cast hb
        have hdiv : (((3 * N) / (2 * T₂) : ℕ) : ℝ) ≤ (3 * (N : ℝ)) / (2 * (T₂ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (3 * N) (2 * T₂)
        linarith [show (3 * (N : ℝ)) / (2 * (T₂ : ℝ)) = (3 / (2 * (T₂ : ℝ))) * (N : ℝ) by ring]
    have hsum_r : (B₅.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 8,
        (1 + (if m ≤ 3 then (3 : ℝ) / (2 * (T₁ : ℝ)) else (3 : ℝ) / (2 * (T₂ : ℝ))) * (N : ℝ)) :=
      (by exact_mod_cast hsum : (B₅.card : ℝ) ≤ _).trans (Finset.sum_le_sum hm_bound)
    have hsplit : ∑ m ∈ Finset.Icc 1 8,
        (1 + (if m ≤ 3 then (3 : ℝ) / (2 * (T₁ : ℝ)) else (3 : ℝ) / (2 * (T₂ : ℝ))) * (N : ℝ)) =
        8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ) := by
      have h18 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide +kernel
      rw [h18]
      simp [Finset.sum_insert, Finset.sum_singleton]
      ring
    exact hsum_r.trans_eq hsplit
  -- Main inequality combining S, B₁..B₅ and Good ≤ k
  have hp0_err : ∀ N14 : ℕ, 1 ≤ N14 → N14 ^ 4 ≤ N →
      (P₀ : ℝ) * (Q₁.totient : ℝ) + (N : ℝ) / (P₀ : ℝ) ≤
        (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) :=
    fun N14 hN14_pos hN14_pow =>
      hp0_err_bound N Q₁ P₀ N14 hP₀_ge rfl hQ₁_pos hQ₁_sq hN14_pos hN14_pow
  -- Master comparison using S - B₁ - B₂ - B₃ - B₄ - B₅ ≤ k
  let s := ps₁.length
  let r := ps₂.length
  let tail : ℝ := ∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ)
  let sq : ℝ := ∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2
  let phiProd : ℝ := ∏ p ∈ ps₁.toFinset, (1 - (1 : ℝ) / (p : ℝ))
  have hQ₁_tot_eq : (Q₁.totient : ℝ) = (Q₁ : ℝ) * phiProd :=
    totient_prod_eq_real ps₁ hps₁_nodup fun p hp => (hps_prop p (happ ▸ List.mem_append_left _ hp)).1
  have hL_ge : (N : ℝ) / (2 * (Q₁ : ℝ)) - 2 ≤ (L : ℝ) := by
    have hnat : N ≤ (L + 2) * (2 * Q₁) := by
      have h1 := Nat.lt_div_mul_add (by omega : 0 < 2 * Q₁) (a := N - 1)
      have hN1 : N ≤ (N - 1) + 1 := by omega
      dsimp [L] at h1 ⊢
      nlinarith only [h1, hN1]
    have hreal : (N : ℝ) ≤ ((L : ℝ) + 2) * (2 * (Q₁ : ℝ)) := by exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  -- r ≤ s + 1 (or r ≤ 1 if s = 0)
  have hr_bound : (s = 0 → r ≤ 1) ∧ (1 ≤ s → r ≤ s + 1) := by
    constructor
    · intro hs0
      have hps1_nil : ps₁ = [] := List.length_eq_zero_iff.mp hs0
      rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
      · simp [r, hps2_eq]
      · have hhead := hsplit.2.2 q₀ qs hps2_eq
        change N.sqrt < 1 * ps₁.prod * q₀ at hhead
        simp only [hps1_nil, List.prod_nil, one_mul] at hhead
        have hN_lt_q0 : N < q₀ ^ 2 := Nat.sqrt_lt'.mp hhead
        have hq0_le : ∀ q ∈ ps₂, q₀ ≤ q := by
          intro q hq
          rw [hps2_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · have hpair := hps₂_strict
            rw [hps2_eq, List.pairwise_cons] at hpair
            exact (hpair.1 q hq').le
        have hpow_le : q₀ ^ r ≤ Q₂ := by
          dsimp [Q₂, r]
          have : ∀ (A : List ℕ), (∀ q ∈ A, q₀ ≤ q) → q₀ ^ A.length ≤ A.prod := by
            intro A hA
            induction A with
            | nil => simp
            | cons x xs ih =>
              rw [List.length_cons, pow_succ', List.prod_cons]
              exact Nat.mul_le_mul (hA x (by simp)) (ih fun y hy => hA y (by simp [hy]))
          exact this ps₂ hq0_le
        have hq0_pow : q₀ ^ r < q₀ ^ 2 := by
          have : Q₂ ≤ N := by nlinarith only [hQ₁_pos, hQ_all_le]
          omega
        have hq0_gt1 : 1 < q₀ := (hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))).1.one_lt
        have hr2 : r < 2 := Nat.pow_lt_pow_iff_right hq0_gt1 |>.mp hq0_pow
        omega
    · intro hs1
      rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
      · simp [r, hps2_eq]
      · have hhead := hsplit.2.2 q₀ qs hps2_eq
        change N.sqrt < 1 * Q₁ * q₀ at hhead
        rw [one_mul] at hhead
        have hN_lt_q : N < (Q₁ * q₀) ^ 2 := Nat.sqrt_lt'.mp hhead
        have hlt_q0 : ∀ p ∈ ps₁, p < q₀ := by
          intro p hp
          have hpair_app : (ps₁ ++ (q₀ :: qs)).Pairwise (· < ·) := by
            rw [← hps2_eq, happ]; exact hps_strict
          exact List.pairwise_append.mp hpair_app |>.2.2 p hp q₀ (by simp)
        have hQ₁_lt : Q₁ < q₀ ^ s := by
          have : ∀ (A : List ℕ), (∀ p ∈ A, p < q₀) → 1 ≤ A.length → A.prod < q₀ ^ A.length := by
            intro A hA hlen
            induction A with
            | nil => simp at hlen
            | cons x xs ih =>
              rw [List.prod_cons, List.length_cons, pow_succ']
              rcases xs with _ | ⟨y, ys⟩
              · simpa using hA x (by simp)
              · have hx : x < q₀ := hA x (by simp)
                have hxs : (y :: ys).prod < q₀ ^ (y :: ys).length :=
                  ih (fun z hz => hA z (by simp [hz])) (by simp)
                calc
                  x * (y :: ys).prod ≤ q₀ * (y :: ys).prod := Nat.mul_le_mul_right _ hx.le
                  _ < q₀ * q₀ ^ (y :: ys).length :=
                    (Nat.mul_lt_mul_left (by have := hA x (by simp); omega)).mpr hxs
          exact this ps₁ hlt_q0 hs1
        have hq0_le : ∀ q ∈ ps₂, q₀ ≤ q := by
          intro q hq
          rw [hps2_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · have hpair := hps₂_strict
            rw [hps2_eq, List.pairwise_cons] at hpair
            exact (hpair.1 q hq').le
        have hpow_le : q₀ ^ r ≤ Q₂ := by
          dsimp [Q₂, r]
          have : ∀ (A : List ℕ), (∀ q ∈ A, q₀ ≤ q) → q₀ ^ A.length ≤ A.prod := by
            intro A hA
            induction A with
            | nil => simp
            | cons x xs ih =>
              rw [List.length_cons, pow_succ', List.prod_cons]
              exact Nat.mul_le_mul (hA x (by simp)) (ih fun y hy => hA y (by simp [hy]))
          exact this ps₂ hq0_le
        have hmul_pow : q₀ ^ r < Q₁ * q₀ ^ 2 := by
          have h1 : Q₁ * q₀ ^ r ≤ Q₁ * Q₂ := Nat.mul_le_mul_left Q₁ hpow_le
          have h2 : Q₁ * Q₂ ≤ N := hQ_all_le
          have h3 : N < Q₁ ^ 2 * q₀ ^ 2 := by simpa [mul_pow] using hN_lt_q
          have : Q₁ * q₀ ^ r < Q₁ * (Q₁ * q₀ ^ 2) := by nlinarith only [h1, h2, h3, hQ₁_pos]
          exact Nat.lt_of_mul_lt_mul_left this
        have hq0_gt1 : 1 < q₀ := (hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))).1.one_lt
        have hpow_strict : q₀ ^ r < q₀ ^ (s + 2) := by
          have : Q₁ * q₀ ^ 2 < q₀ ^ s * q₀ ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hQ₁_lt (pow_pos (by omega : 0 < q₀) 2)
          rw [← pow_add] at this
          exact hmul_pow.trans this
        have hr_lt : r < s + 2 := (Nat.pow_lt_pow_iff_right hq0_gt1).mp hpow_strict
        omega
  -- Common algebraic step assuming 0 ≤ 1 - tail - sq and combined error bound:
  have hcombine : ∀ (N14 a T₁ T₂ : ℕ),
      1 ≤ N14 → N14 ^ 4 ≤ N →
      2 ≤ a → a ^ 2 ≤ N / 3 →
      1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      0 ≤ 1 - tail - sq →
      (k : ℝ) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
        ((r + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
          (N.sqrt : ℝ) +
          (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
          (8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ))) → False := by
    intro N14 a T₁ T₂ hN14_p hN14_4 ha2 hasq hT1 hT2 hT1c hT2c hsurv_nn hfinal
    have h1_nn : 0 ≤ 1 - tail - sq := hsurv_nn
    have h1_le1 : 1 - tail - sq ≤ 1 := by
      have ht_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ => by positivity
      have hs_nn : 0 ≤ sq := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have htot_le : (Q₁.totient : ℝ) ≤ (N.sqrt : ℝ) := by
      exact_mod_cast (Nat.totient_le Q₁).trans hQ₁_le_sqrt
    have hS_sub : (k : ℝ) + (B₃.card : ℝ) + (B₄.card : ℝ) + (B₅.card : ℝ) ≥
        (S.card : ℝ) - (B₁.card : ℝ) - (B₂.card : ℝ) := by
      have hk_r : (Good.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hGood_le_k
      have htot_r : (S.card : ℝ) ≤ (Good.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) +
          (B₃.card : ℝ) + (B₄.card : ℝ) + (B₅.card : ℝ) := by
        exact_mod_cast hS_sub_Good
      linarith
    have hS_r : (Q₁.totient : ℝ) * (L : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_lb
    have hmain_lb : (Q₁.totient : ℝ) * (L : ℝ) * (1 - tail - sq) -
        ((r : ℝ) + (P₀ : ℝ)) * (Q₁.totient : ℝ) ≤ (S.card : ℝ) - (B₁.card : ℝ) - (B₂.card : ℝ) := by
      have hq : (Q₁.totient : ℝ) * (L : ℝ) * (1 - tail - sq) - ((r : ℝ) + (P₀ : ℝ)) * (Q₁.totient : ℝ) =
          (Q₁.totient : ℝ) * (L : ℝ) -
          ((Q₁.totient : ℝ) * (L : ℝ) * tail + (r : ℝ) * (Q₁.totient : ℝ)) -
          ((Q₁.totient : ℝ) * (L : ℝ) * sq + (P₀ : ℝ) * (Q₁.totient : ℝ)) := by ring
      rw [hq]
      linarith [hS_r, hB₁_le, hB₂_le]
    have hmain_lb2 : (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
        ((r + 2 : ℝ) * (N.sqrt : ℝ) + (P₀ : ℝ) * (Q₁.totient : ℝ)) ≤
        (Q₁.totient : ℝ) * (L : ℝ) * (1 - tail - sq) - ((r : ℝ) + (P₀ : ℝ)) * (Q₁.totient : ℝ) := by
      have htot_nn : (0 : ℝ) ≤ (Q₁.totient : ℝ) := by positivity
      have hprod_mul : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ))) = (N : ℝ) / 2 * phiProd := by
        rw [hQ₁_tot_eq]
        have : (Q₁ : ℝ) ≠ 0 := by positivity
        field_simp
      have h1 : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ)) - 2) * (1 - tail - sq) ≤
          (Q₁.totient : ℝ) * (L : ℝ) * (1 - tail - sq) := by
        gcongr
      have h2 : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ)) - 2) * (1 - tail - sq) =
          (N : ℝ) / 2 * phiProd * (1 - tail - sq) - 2 * (Q₁.totient : ℝ) * (1 - tail - sq) := by
        rw [← hprod_mul]
        ring
      have h3 : 2 * (Q₁.totient : ℝ) * (1 - tail - sq) ≤ 2 * (N.sqrt : ℝ) := by
        calc
          2 * (Q₁.totient : ℝ) * (1 - tail - sq) ≤ 2 * (Q₁.totient : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h1_le1 (by positivity)
          _ = 2 * (Q₁.totient : ℝ) := by ring
          _ ≤ 2 * (N.sqrt : ℝ) := by gcongr
      have h4 : (r : ℝ) * (Q₁.totient : ℝ) ≤ (r : ℝ) * (N.sqrt : ℝ) := by gcongr
      linarith only [h1, h2, h3, h4]
    have hb3 := hB₃_le
    have hb4 := hB₄_bound a ha2 hasq
    have hb5 := hB₅_bound T₁ T₂ hT1 hT2 hT1c hT2c
    have hp0 := hp0_err N14 hN14_p hN14_4
    linarith only [hfinal, hS_sub, hmain_lb, hmain_lb2, hb3, hb4, hb5, hp0]
  -- Split into s = 0, 1 ≤ s ≤ 6, and 7 ≤ s
  rcases Nat.lt_or_ge s 7 with hs7 | hs7
  · have hT1c : 391 ^ 3 ≤ N := by omega
    have hT2c : 493 ^ 3 ≤ 2 * N := by omega
    have ha2sq : 4472 ^ 2 ≤ N / 3 := by omega
    have hpi_4472 : (13863 : ℝ) / 10000 / (3 * Real.log (4472 : ℝ)) + 1 / (3 * (4472 : ℝ)) ≤
        551 / 10000 := by
      have hl := exp_bound_42_lt_4472
      have hpos : (0 : ℝ) < (42 : ℝ) / 5 := by norm_num
      have hdiv : (13863 : ℝ) / 10000 / (3 * Real.log (4472 : ℝ)) ≤
          (13863 : ℝ) / 10000 / (3 * (42 / 5)) := by gcongr
      linarith only [hdiv]
    have hpi_N : (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (4472 : ℝ)) + 1 / (3 * (4472 : ℝ))) ≤
        551 / 10000 * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpi_4472 (by positivity : (0 : ℝ) ≤ (N : ℝ))
      linarith only [this]
    have hjar_391 : 8 + (9 / (2 * (391 : ℝ)) + 15 / (2 * (493 : ℝ))) * (N : ℝ) ≤
        268 / 10000 * (N : ℝ) := by
      have hN_r : (60000002 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_6e7
      linarith only [hN_r]
    have hk_r : (k : ℝ) < (N : ℝ) * (50 / 10000) := by
      have hk200 : 200 * (k : ℝ) < (N : ℝ) := by exact_mod_cast hk_lin
      linarith only [hk200]
    rcases Nat.eq_zero_or_pos s with hs0 | hs1
    · -- Case s = 0
      have hr1 : r ≤ 1 := hr_bound.1 hs0
      have hps1_nil : ps₁ = [] := List.length_eq_zero_iff.mp hs0
      have hphi1 : phiProd = 1 := by simp [phiProd, hps1_nil]
      have htail_le : tail ≤ 1 / 7746 := by
        rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
        · simp [tail, hps2_eq]
        · have hr_le : (q₀ :: qs).length ≤ 1 := by simpa [r, hps2_eq] using hr1
          have hqs : qs = [] := List.length_eq_zero_iff.mp (by simpa using hr_le)
          have hhead := hsplit.2.2 q₀ qs hps2_eq
          change N.sqrt < 1 * ps₁.prod * q₀ at hhead
          simp only [hps1_nil, List.prod_nil, one_mul] at hhead
          have hq0_ge : 7746 ≤ q₀ := by omega
          have hq0_r : (7746 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0_ge
          have htail_eq : tail = 1 / (q₀ : ℝ) := by simp [tail, hps2_eq, hqs]
          rw [htail_eq]
          exact one_div_le_one_div_of_le (by norm_num) hq0_r
      have hsq_le : sq ≤ 4065 / 10000 := by
        refine sum_odd_primes_inv_sq_le P_small fun p hp => ?_
        simp only [P_small, Finset.mem_filter, Finset.mem_Icc] at hp
        exact ⟨hp.2.1, by omega⟩
      have hsurv_nn : 0 ≤ 1 - tail - sq := by linarith only [htail_le, hsq_le]
      have hN14 : 88 ^ 4 ≤ N := by omega
      have hsqrt_le : (r + 3 : ℝ) * (N.sqrt : ℝ) ≤ 4 / 7745 * (N : ℝ) := by
        have hr_r : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
        have hnsq_r : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
        have h7745 : (7745 : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hNsqrt_lb
        nlinarith only [hr_r, hnsq_r, h7745]
      have hp0_s0 : (215 : ℝ) / 100 * (N : ℝ) / (88 : ℝ) ≤ 250 / 10000 * (N : ℝ) := by
        have : (0 : ℝ) ≤ (N : ℝ) := by positivity
        linarith only [this]
      apply hcombine 88 4472 391 493 (by norm_num) hN14 (by norm_num) ha2sq
        (by norm_num) (by norm_num) hT1c hT2c hsurv_nn
      push_cast
      rw [hphi1]
      have hsurv_lb : (1 / 2 : ℝ) * (1 - 1 / 7746 - 4065 / 10000) * (N : ℝ) ≤
          (N : ℝ) / 2 * 1 * (1 - tail - sq) := by
        have h1 : 1 - 1 / 7746 - 4065 / 10000 ≤ 1 - tail - sq := by linarith only [htail_le, hsq_le]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
        linarith only [this]
      linarith only [hsurv_lb, hk_r, hsqrt_le, hp0_s0, hpi_N, hjar_391]
    · -- Case 1 ≤ s ≤ 6
      let has3 := decide (3 ∈ ps₁)
      let has5 := decide (5 ∈ ps₁)
      have hnot3 : has3 = false → ¬ 3 ^ 2 ∣ n := by
        intro hf hd3
        have h3notin : 3 ∉ ps₁ := by simpa [has3] using hf
        have h3all : 3 ∈ ps_all := by
          rw [Finset.mem_sort]
          simp only [PsqFin, Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨Nat.prime_three, dvd_trans (dvd_pow_self 3 (by norm_num)) hd3, hn_pos.ne'⟩,
            by norm_num, hd3⟩
        rw [← happ, List.mem_append] at h3all
        rcases h3all with h1 | h2
        · exact h3notin h1
        · obtain ⟨p₀, hp₀_mem⟩ : ∃ p₀, p₀ ∈ ps₁ := by
            rcases hps1_eq : ps₁ with _ | ⟨p₀, _⟩
            · dsimp [s] at hs1; rw [hps1_eq] at hs1; simp at hs1
            · exact ⟨p₀, by simp⟩
          have hp₀_ge : 3 ≤ p₀ := (hps_prop p₀ (happ ▸ List.mem_append_left _ hp₀_mem)).2.2.2.1
          have hpair_app : (ps₁ ++ ps₂).Pairwise (· < ·) := by rw [happ]; exact hps_strict
          have hp₀_lt3 := List.pairwise_append.mp hpair_app |>.2.2 p₀ hp₀_mem 3 h2
          omega
      have hnot5 : has5 = false → ¬ 5 ^ 2 ∣ n := by
        intro hf hd5
        have h5notin : 5 ∉ ps₁ := by simpa [has5] using hf
        have h5all : 5 ∈ ps_all := by
          rw [Finset.mem_sort]
          simp only [PsqFin, Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨Nat.prime_five, dvd_trans (dvd_pow_self 5 (by norm_num)) hd5, hn_pos.ne'⟩,
            by norm_num, hd5⟩
        rw [← happ, List.mem_append] at h5all
        rcases h5all with h1 | h2
        · exact h5notin h1
        · have hlt5 : ∀ p ∈ ps₁, p < 5 := by
            intro p hp
            have hpair_app : (ps₁ ++ ps₂).Pairwise (· < ·) := by rw [happ]; exact hps_strict
            exact List.pairwise_append.mp hpair_app |>.2.2 p hp 5 h2
          have hQ₁_le3 : Q₁ ≤ 3 := by
            rcases hps1_eq : ps₁ with _ | ⟨p₀, ts⟩
            · dsimp [s] at hs1; rw [hps1_eq] at hs1; simp at hs1
            · have hp₀_lt5 := hlt5 p₀ (by simp [hps1_eq])
              have hp₀_prop := hps_prop p₀ (happ ▸ List.mem_append_left _ (by simp [hps1_eq]))
              have hp₀_eq3 : p₀ = 3 := by omega
              rcases hts_eq : ts with _ | ⟨p₁, _⟩
              · dsimp [Q₁]; rw [hps1_eq, hts_eq, hp₀_eq3]; simp
              · have hp₁_lt5 := hlt5 p₁ (by simp [hps1_eq, hts_eq])
                have hp₁_prop := hps_prop p₁ (happ ▸ List.mem_append_left _ (by simp [hps1_eq, hts_eq]))
                have hpair1 : ps₁.Pairwise (· < ·) := hps₁_strict
                rw [hps1_eq, hts_eq, List.pairwise_cons] at hpair1
                have hp₀_lt1 := hpair1.1 p₁ (by simp)
                omega
          have h5in : 5 ∈ ps₂ := h2
          rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
          · simp [hps2_eq] at h5in
          · have hq0_le5 : q₀ ≤ 5 := by
              rcases List.mem_cons.mp (hps2_eq ▸ h5in) with rfl | hq'
              · exact le_rfl
              · have hpair := hps₂_strict
                rw [hps2_eq, List.pairwise_cons] at hpair
                have := hpair.1 5 hq'
                omega
            have hhead := hsplit.2.2 q₀ qs hps2_eq
            change N.sqrt < 1 * Q₁ * q₀ at hhead
            rw [one_mul] at hhead
            have : Q₁ * q₀ ≤ 3 * 5 := Nat.mul_le_mul hQ₁_le3 hq0_le5
            omega
      have hps₁_bp : ∀ p ∈ ps₁, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5) := by
        intro p hp
        have hpr := hps_prop p (happ ▸ List.mem_append_left _ hp)
        refine ⟨hpr.1, hpr.2.2.2.2.1, ?_, ?_⟩
        · by_cases h3 : has3 = true
          · exact Or.inl h3
          · right; rintro rfl; exact hnot3 (Bool.eq_false_iff.mpr h3) hpr.2.2.1
        · by_cases h5 : has5 = true
          · exact Or.inl h5
          · right; rintro rfl; exact hnot5 (Bool.eq_false_iff.mpr h5) hpr.2.2.1
      let Q₁_min := ((basePool has3 has5).take s).prod
      have hQ₁_ge_min : Q₁_min ≤ Q₁ := prod_take_basePool_le ps₁ has3 has5 hps₁_strict hps₁_bp (by omega)
      have hphi_ge_min : ∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ)) ≤ phiProd :=
        prod_one_sub_basePool_le ps₁ has3 has5 hps₁_strict hps₁_bp (by omega)
      have hsq_le : sq ≤ (4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0) := by
        have htot_sq := sum_odd_primes_inv_sq_le (P_small ∪ (if has3 then {3} else ∅) ∪ (if has5 then {5} else ∅)) (by
          intro p hp
          simp only [Finset.mem_union] at hp
          rcases hp with (hp | hp) | hp
          · simp only [P_small, Finset.mem_filter, Finset.mem_Icc] at hp
            exact ⟨hp.2.1, by omega⟩
          · split_ifs at hp <;> simp at hp
            subst hp; exact ⟨Nat.prime_three, by norm_num⟩
          · split_ifs at hp <;> simp at hp
            subst hp; exact ⟨Nat.prime_five, by norm_num⟩)
        have h3_notin : has3 = true → 3 ∉ P_small := by
          intro h3 hmem
          have h3in : 3 ∈ ps₁ := by simpa [has3] using h3
          have h3dvd := (hps_prop 3 (happ ▸ List.mem_append_left _ h3in)).2.2.1
          exact (Finset.mem_filter.mp hmem).2.2 h3dvd
        have h5_notin : has5 = true → 5 ∉ P_small := by
          intro h5 hmem
          have h5in : 5 ∈ ps₁ := by simpa [has5] using h5
          have h5dvd := (hps_prop 5 (happ ▸ List.mem_append_left _ h5in)).2.2.1
          exact (Finset.mem_filter.mp hmem).2.2 h5dvd
        have hsum_add : sq + (if has3 then (2 : ℝ) / 3 ^ 2 else 0) + (if has5 then (2 : ℝ) / 5 ^ 2 else 0) =
            ∑ p ∈ P_small ∪ (if has3 then {3} else ∅) ∪ (if has5 then {5} else ∅), (2 : ℝ) / (p : ℝ) ^ 2 := by
          have hd1 : Disjoint P_small (if has3 then {3} else ∅) := by
            rw [Finset.disjoint_right]
            intro x hx
            split_ifs at hx with h3
            · simp only [Finset.mem_singleton] at hx; subst hx; exact h3_notin h3
            · simp at hx
          have hd2 : Disjoint (P_small ∪ (if has3 then {3} else ∅)) (if has5 then {5} else ∅) := by
            rw [Finset.disjoint_right]
            intro x hx
            split_ifs at hx with h5
            · simp only [Finset.mem_singleton] at hx; subst hx
              intro hmem
              rw [Finset.mem_union] at hmem
              rcases hmem with hP | h3
              · exact h5_notin h5 hP
              · split_ifs at h3 <;> simp at h3
            · simp at hx
          rw [Finset.sum_union hd2, Finset.sum_union hd1]
          have hs3 : ∑ p ∈ (if has3 then ({3} : Finset ℕ) else ∅), (2 : ℝ) / (p : ℝ) ^ 2 =
              if has3 then (2 : ℝ) / 3 ^ 2 else 0 := by split_ifs <;> simp
          have hs5 : ∑ p ∈ (if has5 then ({5} : Finset ℕ) else ∅), (2 : ℝ) / (p : ℝ) ^ 2 =
              if has5 then (2 : ℝ) / 5 ^ 2 else 0 := by split_ifs <;> simp
          rw [hs3, hs5]
        rw [show (2 : ℝ) / 3 ^ 2 = 2 / 9 by norm_num, show (2 : ℝ) / 5 ^ 2 = 2 / 25 by norm_num] at hsum_add
        linarith only [htot_sq, hsum_add]
      let p_next_min := max ((basePool has3 has5).getD s 0) (if s = 1 then 89 else if s = 2 then 20 else 0)
      have htail_le : tail ≤ ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) := by
        rcases hps2_eq : ps₂ with _ | ⟨q₀, qs⟩
        · simp [tail, hps2_eq]
          exact Finset.sum_nonneg fun _ _ => by positivity
        · have hq0_bp : (basePool has3 has5).getD s 0 ≤ q₀ := by
            let extL := ps₁ ++ [q₀]
            have hext_pair : extL.Pairwise (· < ·) := by
              rw [List.pairwise_append]
              refine ⟨hps₁_strict, by simp, fun a ha b hb => ?_⟩
              simp only [List.mem_singleton] at hb; rw [hb]
              have hpair_app : (ps₁ ++ (q₀ :: qs)).Pairwise (· < ·) := by rw [← hps2_eq, happ]; exact hps_strict
              exact List.pairwise_append.mp hpair_app |>.2.2 a ha q₀ (by simp)
            have hext_prop : ∀ p ∈ extL, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5) := by
              intro p hp
              rw [List.mem_append, List.mem_singleton] at hp
              rcases hp with hp1 | hp_eq
              · exact hps₁_bp p hp1
              · rw [hp_eq]
                have hpr := hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))
                refine ⟨hpr.1, hpr.2.2.2.2.1, ?_, ?_⟩
                · by_cases h3 : has3 = true
                  · exact Or.inl h3
                  · right; rintro rfl; exact hnot3 (Bool.eq_false_iff.mpr h3) hpr.2.2.1
                · by_cases h5 : has5 = true
                  · exact Or.inl h5
                  · right; rintro rfl; exact hnot5 (Bool.eq_false_iff.mpr h5) hpr.2.2.1
            have hget := list_ge_basePool_at extL has3 has5 hext_pair hext_prop s
              (by simp [extL, s]) (by omega)
            have heq_ext : extL.getD s 0 = q₀ := by
              rw [List.getD_eq_getElem?_getD]
              have hs_len : s = ps₁.length := rfl
              have hgetm : extL[s]? = some q₀ := by
                dsimp [extL]
                rw [hs_len, List.getElem?_append_right (le_refl _)]
                simp
              rw [hgetm]
              rfl
            rwa [heq_ext] at hget
          have hq0_pow_lb : (if s = 1 then 89 else if s = 2 then 20 else 0) ≤ q₀ := by
            have hhead := hsplit.2.2 q₀ qs hps2_eq
            change N.sqrt < 1 * Q₁ * q₀ at hhead
            rw [one_mul] at hhead
            have hN_lt_q : N < (Q₁ * q₀) ^ 2 := Nat.sqrt_lt'.mp hhead
            have hlt_q0 : ∀ p ∈ ps₁, p < q₀ := by
              intro p hp
              have hpair_app : (ps₁ ++ (q₀ :: qs)).Pairwise (· < ·) := by rw [← hps2_eq, happ]; exact hps_strict
              exact List.pairwise_append.mp hpair_app |>.2.2 p hp q₀ (by simp)
            have hQ₁_le : Q₁ ≤ q₀ ^ s := by
              have : ∀ (A : List ℕ), (∀ p ∈ A, p < q₀) → A.prod ≤ q₀ ^ A.length := by
                intro A hA
                induction A with
                | nil => simp
                | cons x xs ih =>
                  rw [List.prod_cons, List.length_cons, pow_succ']
                  exact Nat.mul_le_mul (hA x (by simp)).le (ih fun y hy => hA y (by simp [hy]))
              exact this ps₁ hlt_q0
            have hN_lt_pow : N < q₀ ^ (2 * s + 2) := by
              have h1 : Q₁ * q₀ ≤ q₀ ^ (s + 1) := by
                rw [pow_succ]
                exact Nat.mul_le_mul_right q₀ hQ₁_le
              have h2 : (Q₁ * q₀) ^ 2 ≤ q₀ ^ (2 * s + 2) := by
                have := Nat.pow_le_pow_left h1 2
                rwa [← pow_mul, show (s + 1) * 2 = 2 * s + 2 by ring] at this
              omega
            split_ifs with hs1eq hs2eq
            · rw [hs1eq] at hN_lt_pow
              rw [show 2 * 1 + 2 = 4 by norm_num] at hN_lt_pow
              by_contra! hlt89
              have : q₀ ^ 4 ≤ 88 ^ 4 := Nat.pow_le_pow_left (by omega) 4
              omega
            · rw [hs2eq] at hN_lt_pow
              rw [show 2 * 2 + 2 = 6 by norm_num] at hN_lt_pow
              by_contra! hlt20
              have : q₀ ^ 6 ≤ 19 ^ 6 := Nat.pow_le_pow_left (by omega) 6
              omega
            · omega
          have hq0_ge : p_next_min ≤ q₀ := max_le hq0_bp hq0_pow_lb
          have hps2_get : ∀ i (hi : i < r), p_next_min + 2 * i ≤ ps₂[i] := by
            intro i hi
            have hge := odd_sorted_getElem_ge ps₂ q₀ hps₂_strict (fun q hq => by
              have hpr := hps_prop q (happ ▸ List.mem_append_right _ hq)
              have hq0_le : q₀ ≤ q := by
                rw [hps2_eq] at hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact le_rfl
                · have hpair := hps₂_strict; rw [hps2_eq, List.pairwise_cons] at hpair
                  exact (hpair.1 q hq').le
              exact ⟨hq0_le, hpr.2.2.2.2.1⟩)
              (hps_prop q₀ (happ ▸ List.mem_append_right _ (by simp [hps2_eq]))).2.2.2.2.1 i hi
            omega
          have hr_le_s1 : r ≤ s + 1 := hr_bound.2 hs1
          have hsum_ps2 : tail = ∑ i ∈ Finset.range r, (1 : ℝ) / ((ps₂.getD i 0 : ℕ) : ℝ) := by
            dsimp [tail]
            have hnodup := hps₂_nodup
            have : ∀ (A : List ℕ), A.Nodup →
                ∑ p ∈ A.toFinset, (1 : ℝ) / (p : ℝ) =
                  ∑ i ∈ Finset.range A.length, (1 : ℝ) / ((A.getD i 0 : ℕ) : ℝ) := by
              intro A hA
              induction A with
              | nil => simp
              | cons x xs ih =>
                rw [List.nodup_cons] at hA
                rw [List.toFinset_cons, Finset.sum_insert (by simp [hA.1]), ih hA.2,
                  List.length_cons, Finset.sum_range_succ']
                simp [add_comm]
            exact this ps₂ hnodup
          rw [hsum_ps2]
          calc
            ∑ i ∈ Finset.range r, (1 : ℝ) / ((ps₂.getD i 0 : ℕ) : ℝ)
                ≤ ∑ i ∈ Finset.range r, (1 : ℝ) / ((p_next_min + 2 * i : ℕ) : ℝ) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi_r : i < r := Finset.mem_range.mp hi
                  have hge := hps2_get i hi_r
                  have hp_pos : (0 : ℝ) < ((p_next_min + 2 * i : ℕ) : ℝ) := by
                    have : 0 < p_next_min := by
                      have : 0 < (basePool has3 has5).getD s 0 := by
                        have hlen_bp := basePool_len_decide has3 has5
                        have hmem_s : (basePool has3 has5).getD s 0 ∈ basePool has3 has5 := by
                          simp [List.getD_eq_getElem?_getD, show s < (basePool has3 has5).length by omega, List.getElem_mem]
                        exact basePool_all_pos _ (basePool_subset_all has3 has5 hmem_s)
                      omega
                    exact_mod_cast (by omega : 0 < p_next_min + 2 * i)
                  have hget_eq : ps₂.getD i 0 = ps₂[i] := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_r]
                    rfl
                  rw [hget_eq]
                  exact one_div_le_one_div_of_le hp_pos (by exact_mod_cast hge)
            _ ≤ ∑ i ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * i : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_le_s1) (fun _ _ _ => by positivity)
      let N14 := max 88 Q₁_min.sqrt
      have hN14_pos : 1 ≤ N14 := by omega
      have hN14_4 : N14 ^ 4 ≤ N := by
        have h88 : 88 ^ 4 ≤ N := by omega
        have hq_sq : Q₁_min.sqrt ^ 2 ≤ Q₁ := (Nat.sqrt_le' Q₁_min).trans hQ₁_ge_min
        have hq_4 : Q₁_min.sqrt ^ 4 ≤ N := by
          calc
            Q₁_min.sqrt ^ 4 = (Q₁_min.sqrt ^ 2) ^ 2 := by ring
            _ ≤ Q₁ ^ 2 := Nat.pow_le_pow_left hq_sq 2
            _ ≤ N := hQ₁_sq
        rcases le_total 88 Q₁_min.sqrt with hle | hle
        · simpa [N14, max_eq_right hle] using hq_4
        · simpa [N14, max_eq_left hle] using h88
      have hdec := hdec_surv_small_s s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩) has3 has5
      dsimp only at hdec
      have hphi_eq_cast : ((∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℚ) / (p : ℚ)) : ℚ) : ℝ) =
          ∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
        simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast]
      have htail_eq_cast : ((∑ j ∈ Finset.range (s + 1), (1 : ℚ) / ((p_next_min + 2 * j : ℕ) : ℚ) : ℚ) : ℝ) =
          ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) := by
        simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have hsq_eq_cast : ((4065 / 10000 - (if has3 then (2 : ℚ) / 9 else 0) -
            (if has5 then (2 : ℚ) / 25 else 0) : ℚ) : ℝ) =
          (4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0) := by
        by_cases h3 : has3 = true <;> by_cases h5 : has5 = true <;> simp [h3, h5]
      have hdec1_r : (0 : ℝ) ≤
          1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
            ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0)) := by
        have h1 : (0 : ℝ) ≤ ((1 - ∑ j ∈ Finset.range (s + 1), (1 : ℚ) / ((p_next_min + 2 * j : ℕ) : ℚ) -
            (4065 / 10000 - (if has3 then (2 : ℚ) / 9 else 0) - (if has5 then (2 : ℚ) / 25 else 0)) : ℚ) : ℝ) :=
          by exact_mod_cast hdec.1
        rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_one, htail_eq_cast, hsq_eq_cast] at h1
        exact h1
      have h1_nn_Q : 0 ≤ 1 - tail - sq := by linarith only [hdec1_r, htail_le, hsq_le]
      have hmain_Q : (884 / 10000 : ℝ) + (215 / 100 : ℝ) / (N14 : ℝ) <
          (1 / 2 : ℝ) * phiProd * (1 - tail - sq) := by
        have hdec2_r : (((884 / 10000 : ℚ) + (215 / 100 : ℚ) / (N14 : ℚ) : ℚ) : ℝ) <
            (((1 / 2 : ℚ) * (∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℚ) / (p : ℚ))) *
              (1 - ∑ j ∈ Finset.range (s + 1), (1 : ℚ) / ((p_next_min + 2 * j : ℕ) : ℚ) -
                (4065 / 10000 - (if has3 then (2 : ℚ) / 9 else 0) - (if has5 then (2 : ℚ) / 25 else 0))) : ℚ) : ℝ) :=
          by exact_mod_cast hdec.2
        have hlt_R : (884 / 10000 : ℝ) + (215 / 100 : ℝ) / (N14 : ℝ) <
            (1 / 2 : ℝ) * (∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ))) *
              (1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
                ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0))) := by
          simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
            Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat,
            hphi_eq_cast, htail_eq_cast, hsq_eq_cast] at hdec2_r
          norm_num at hdec2_r ⊢
          exact hdec2_r
        have hphi_nn : 0 ≤ ∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_nonneg fun p hp => ?_
          have hp_mem : p ∈ basePool has3 has5 := List.mem_of_mem_take (List.mem_toFinset.mp hp)
          have h1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast basePool_all_pos p (basePool_subset_all has3 has5 hp_mem)
          rw [sub_nonneg]
          exact div_le_one_of_le₀ h1 (by positivity)
        have hsurv_Q : 1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
              ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0)) ≤
            1 - tail - sq := by
          linarith only [htail_le, hsq_le]
        have hmul_phi : (1 / 2 : ℝ) * (∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ))) ≤
            (1 / 2 : ℝ) * phiProd := mul_le_mul_of_nonneg_left hphi_ge_min (by norm_num)
        have hmul_le1 : (1 / 2 : ℝ) * (∏ p ∈ ((basePool has3 has5).take s).toFinset, (1 - (1 : ℝ) / (p : ℝ))) *
              (1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
                ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0))) ≤
            (1 / 2 : ℝ) * phiProd *
              (1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
                ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0))) :=
          mul_le_mul_of_nonneg_right hmul_phi hdec1_r
        have hphi_nn2 : 0 ≤ (1 / 2 : ℝ) * phiProd :=
          mul_nonneg (by norm_num) (hphi_nn.trans hphi_ge_min)
        have hmul_le2 : (1 / 2 : ℝ) * phiProd *
              (1 - ∑ j ∈ Finset.range (s + 1), (1 : ℝ) / ((p_next_min + 2 * j : ℕ) : ℝ) -
                ((4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) - (if has5 then 2 / 25 else 0))) ≤
            (1 / 2 : ℝ) * phiProd * (1 - tail - sq) :=
          mul_le_mul_of_nonneg_left hsurv_Q hphi_nn2
        exact hlt_R.trans_le (hmul_le1.trans hmul_le2)
      have hsqrt_le : (r + 3 : ℝ) * (N.sqrt : ℝ) ≤ 15 / 10000 * (N : ℝ) := by
        have hr_r : (r : ℝ) ≤ 7 := by exact_mod_cast (hr_bound.2 hs1 |>.trans (by omega))
        have hnsq_r : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
        have h7745 : (7745 : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hNsqrt_lb
        nlinarith only [hr_r, hnsq_r, h7745]
      apply hcombine N14 4472 391 493 hN14_pos hN14_4 (by norm_num) ha2sq
        (by norm_num) (by norm_num) hT1c hT2c h1_nn_Q
      push_cast
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hmul_N : (884 / 10000 : ℝ) * (N : ℝ) + (215 / 100 : ℝ) * (N : ℝ) / (N14 : ℝ) <
          (N : ℝ) / 2 * phiProd * (1 - tail - sq) := by
        have hmul_lt := mul_lt_mul_of_pos_left hmain_Q hN_pos_r
        have hmul_eq1 : (N : ℝ) * ((884 / 10000 : ℝ) + (215 / 100 : ℝ) / (N14 : ℝ)) =
            (884 / 10000 : ℝ) * (N : ℝ) + (215 / 100 : ℝ) * (N : ℝ) / (N14 : ℝ) := by ring
        have hmul_eq2 : (N : ℝ) * ((1 / 2 : ℝ) * phiProd * (1 - tail - sq)) =
            (N : ℝ) / 2 * phiProd * (1 - tail - sq) := by ring
        rw [hmul_eq1, hmul_eq2] at hmul_lt
        exact hmul_lt
      linarith only [hmul_N, hk_r, hsqrt_le, hpi_N, hjar_391]
  · -- Case 7 ≤ s
    let has3 := decide (3 ∈ ps₁)
    have hnot3 : has3 = false → ¬ 3 ^ 2 ∣ n := by
      intro hf hd3
      have h3notin : 3 ∉ ps₁ := by simpa [has3] using hf
      have h3all : 3 ∈ ps_all := by
        rw [Finset.mem_sort]
        simp only [PsqFin, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨Nat.prime_three, dvd_trans (dvd_pow_self 3 (by norm_num)) hd3, hn_pos.ne'⟩,
          by norm_num, hd3⟩
      rw [← happ, List.mem_append] at h3all
      rcases h3all with h1 | h2
      · exact h3notin h1
      · obtain ⟨p₀, hp₀_mem⟩ : ∃ p₀, p₀ ∈ ps₁ := by
          rcases hps1_eq : ps₁ with _ | ⟨p₀, _⟩
          · dsimp [s] at hs7; rw [hps1_eq] at hs7; simp at hs7
          · exact ⟨p₀, by simp⟩
        have hp₀_ge : 3 ≤ p₀ := (hps_prop p₀ (happ ▸ List.mem_append_left _ hp₀_mem)).2.2.2.1
        have hpair_app : (ps₁ ++ ps₂).Pairwise (· < ·) := by rw [happ]; exact hps_strict
        have hp₀_lt3 := List.pairwise_append.mp hpair_app |>.2.2 p₀ hp₀_mem 3 h2
        omega
    have hsq_le : sq ≤ (4065 : ℝ) / 10000 - (if has3 then 2 / 9 else 0) := by
      have htot_sq := sum_odd_primes_inv_sq_le (P_small ∪ (if has3 then {3} else ∅)) (by
        intro p hp
        simp only [Finset.mem_union] at hp
        rcases hp with hp | hp
        · simp only [P_small, Finset.mem_filter, Finset.mem_Icc] at hp
          exact ⟨hp.2.1, by omega⟩
        · split_ifs at hp <;> simp at hp
          subst hp; exact ⟨Nat.prime_three, by norm_num⟩)
      have h3_notin : has3 = true → 3 ∉ P_small := by
        intro h3 hmem
        have h3in : 3 ∈ ps₁ := by simpa [has3] using h3
        have h3dvd := (hps_prop 3 (happ ▸ List.mem_append_left _ h3in)).2.2.1
        exact (Finset.mem_filter.mp hmem).2.2 h3dvd
      have hd1 : Disjoint P_small (if has3 then {3} else ∅) := by
        rw [Finset.disjoint_right]
        intro x hx
        split_ifs at hx with h3
        · simp only [Finset.mem_singleton] at hx; subst hx; exact h3_notin h3
        · simp at hx
      have hsum_add : sq + (if has3 then (2 : ℝ) / 3 ^ 2 else 0) =
          ∑ p ∈ P_small ∪ (if has3 then {3} else ∅), (2 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.sum_union hd1]
        have hs3 : ∑ p ∈ (if has3 then ({3} : Finset ℕ) else ∅), (2 : ℝ) / (p : ℝ) ^ 2 =
            if has3 then (2 : ℝ) / 3 ^ 2 else 0 := by split_ifs <;> simp
        rw [hs3]
      rw [show (2 : ℝ) / 3 ^ 2 = 2 / 9 by norm_num] at hsum_add
      linarith only [htot_sq, hsum_add]
    exact sieve_large_s_core k n N hk_sq ps₁ ps₂ ps_all happ hps_strict hps₁_strict
      hps₂_strict hps₁_nodup hps₂_nodup hps_prop hQ₁_sq hs7 (hr_bound.2 (by omega))
      tail sq phiProd rfl rfl has3 hnot3 hsq_le hcombine

end A085264H1

theorem OMA.solution : OMA.R_oeis_a085264_R1.H1 := by
  intro k n hn_pos hrep
  by_contra! hgt
  exact A085264H1.sieve_contradiction k n hn_pos hrep hgt
