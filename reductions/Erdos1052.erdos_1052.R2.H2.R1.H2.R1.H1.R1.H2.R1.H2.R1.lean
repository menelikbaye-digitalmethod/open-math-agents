import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
Reduce the two odd-exponent cases to a repeated prime of three or five.
The finite product over injective prime-divisor edges telescopes using
Graham's potential. The small path bounds of ZenithRains (PR #84834)
sharpen the bound for repeated primes of at least seven.

For the repeated-five case, check explicit modular-power certificates.
The table includes the earlier desk cases and additional residue classes,
including five new valuations at two. The binary modular checker is
adapted from the repeated-nineteen reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / p

private def potential (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem ratio_pos {p : ℕ} (hp : 1 < p) : 0 < ratio p := by
  have h : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold ratio
  positivity

private theorem potential_pos {p : ℕ} (hp : 1 < p) : 0 < potential p := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  unfold potential
  exact div_pos (by positivity) (by linarith)

private theorem ratio_le_potential {p : ℕ} (hp : 1 < p) : ratio p ≤ potential p := by
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  unfold ratio potential
  apply div_le_div_of_nonneg_left (by positivity) (by linarith)
  linarith

private theorem transfer {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (size : 2 * q ≤ p + 1) :
    ratio q ≤ potential q / potential p := by
  have ph : (1 : ℚ) < p := by exact_mod_cast hp
  have qh : (1 : ℚ) < q := by exact_mod_cast hq
  have step : (2 : ℚ) * q ≤ p + 1 := by exact_mod_cast size
  apply (le_div_iff₀ (potential_pos hp)).mpr
  unfold ratio potential
  have pd : 0 < (p : ℚ) - 1 := by linarith
  have qd : 0 < (q : ℚ) - 1 := by linarith
  have q0 : 0 < (q : ℚ) := by linarith
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos q0 pd) qd).mpr
  have fact : ((q : ℚ) + 1) * (((p : ℚ) + 1) * ((q : ℚ) - 1)) ≤
      ((q : ℚ) + 1) * ((q : ℚ) * ((p : ℚ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [step]
  nlinarith only [fact]

/-- Nodes that have no descent edge alone bound the product of all prime ratios. -/
private theorem bounded_product (S D : Finset ℕ) (sub : D ⊆ S) (large : ∀ p ∈ S, 1 < p)
    (weight : ℕ → ℚ) (covers : ∀ p ∈ S, ratio p ≤ weight p)
    (child : ℕ → ℕ) (edge : ∀ p ∈ D, child p ∈ S ∧ ratio (child p) * weight p ≤ weight (child p))
    (unique : Set.InjOn child D) :
    (∏ p ∈ S, ratio p) ≤ ∏ q ∈ S \ D, weight q := by
  classical
  let image := D.image child
  have imageSub : image ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (edge p hp).1
  have positive (p : ℕ) (hp : p ∈ S) : 0 < weight p :=
    (ratio_pos (large p hp)).trans_le (covers p hp)
  have dpositive : 0 < ∏ p ∈ D, weight p :=
    prod_pos (fun p hp => positive p (sub hp))
  have left : (∏ q ∈ image, ratio q) ≤ (∏ q ∈ image, weight q) / (∏ p ∈ D, weight p) := by
    calc
      _ = ∏ p ∈ D, ratio (child p) := prod_image unique
      _ ≤ ∏ p ∈ D, weight (child p) / weight p := by
        exact prod_le_prod (fun p hp => (ratio_pos (large _ (edge p hp).1)).le)
          (fun p hp => (le_div_iff₀ (positive p (sub hp))).mpr (edge p hp).2)
      _ = _ := by rw [prod_div_distrib, prod_image unique]
  have right : (∏ q ∈ S \ image, ratio q) ≤ ∏ q ∈ S \ image, weight q :=
    prod_le_prod (fun p hp => (ratio_pos (large p (mem_sdiff.mp hp).1)).le)
      (fun p hp => covers p (mem_sdiff.mp hp).1)
  have aux : (∏ q ∈ image, ratio q) * (∏ q ∈ S \ image, ratio q) ≤
      ((∏ q ∈ image, weight q) / (∏ p ∈ D, weight p)) * (∏ q ∈ S \ image, weight q) := by
    apply mul_le_mul left right
    · exact prod_nonneg (fun p hp => (ratio_pos (large p (mem_sdiff.mp hp).1)).le)
    · exact div_nonneg (prod_nonneg (fun q hq => (positive q (imageSub hq)).le)) dpositive.le
  have split (f : ℕ → ℚ) :
      (∏ p ∈ image, f p) * (∏ p ∈ S \ image, f p) = ∏ p ∈ S, f p := by
    rw [mul_comm, prod_sdiff imageSub]
  rw [div_mul_eq_mul_div, split ratio, split weight] at aux
  calc
    _ ≤ (∏ q ∈ S, weight q) / ∏ p ∈ D, weight p := aux
    _ = _ := by rw [← prod_sdiff sub (f := weight), mul_div_cancel_right₀ _ dpositive.ne']

private theorem potential_eq (p : ℕ) (hp : 1 < p) : potential p = 1 + 2 / ((p : ℚ) - 1) := by
  have pd : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  unfold potential
  field_simp
  ring

private theorem factor_product_budget {α : Type*} {S : Finset α} {f : α → ℚ}
    (nonnegative : ∀ p ∈ S, 0 ≤ f p) (sum_lt : (∑ p ∈ S, f p) < 1) :
    (∏ p ∈ S, (1 + f p)) * (1 - ∑ p ∈ S, f p) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S absent ih =>
    rw [sum_insert absent] at sum_lt ⊢
    rw [prod_insert absent]
    have fp := nonnegative p (mem_insert_self _ _)
    have sNonneg : 0 ≤ ∑ q ∈ S, f q := sum_nonneg (fun q hq => nonnegative q (mem_insert_of_mem hq))
    have productNonneg : 0 ≤ ∏ q ∈ S, (1 + f q) :=
      prod_nonneg (fun q hq => by linarith [nonnegative q (mem_insert_of_mem hq)])
    have prev := ih (fun q hq => nonnegative q (mem_insert_of_mem hq)) (by linarith)
    have h : (1 + f p) * (1 - (f p + ∑ q ∈ S, f q)) ≤ 1 - ∑ q ∈ S, f q := by
      nlinarith only [mul_nonneg fp sNonneg, mul_nonneg fp fp]
    calc
      _ = (∏ q ∈ S, (1 + f q)) * ((1 + f p) * (1 - (f p + ∑ q ∈ S, f q))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h productNonneg).trans prev

private theorem product_bound_by_sum {α : Type*} {S : Finset α} {f : α → ℚ} {cap : ℚ}
    (nonnegative : ∀ p ∈ S, 0 ≤ f p) (sum_bound : (∑ p ∈ S, f p) ≤ cap) (low : cap < 1) :
    (∏ p ∈ S, (1 + f p)) ≤ 1 / (1 - cap) := by
  have allowed := factor_product_budget nonnegative (sum_bound.trans_lt low)
  have positive : 0 ≤ ∏ p ∈ S, (1 + f p) :=
    prod_nonneg (fun p hp => by linarith [nonnegative p hp])
  apply (le_div_iff₀ (by linarith)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 - cap ≤ 1 - ∑ p ∈ S, f p) positive).trans allowed

private theorem geometric_prefix (x : ℚ) (hx : 1 < x) (n : ℕ) :
    (∑ i ∈ range n, (1 : ℚ) / x ^ (i + 1)) * (x - 1) = 1 - 1 / x ^ n := by
  have pos : 0 < x := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    have xp : x ^ n ≠ 0 := (pow_pos pos n).ne'
    field_simp [pos.ne', xp]
    ring

private theorem geometric_finset (x : ℚ) (hx : 1 < x) (S : Finset ℕ) :
    (∑ i ∈ S, (1 : ℚ) / x ^ (i + 1)) ≤ 1 / (x - 1) := by
  have sub : S ⊆ range (S.sup id + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  calc
    _ ≤ ∑ i ∈ range (S.sup id + 1), (1 : ℚ) / x ^ (i + 1) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by linarith)).mpr
      rw [geometric_prefix x hx]
      exact sub_le_self _ (by positivity)


private theorem reciprocal_comparison {p : ℕ} (hp : 3 ≤ p) :
    (2 : ℚ) / ((p : ℚ) - 1) ≤ 4 / ((p : ℚ) + 1) := by
  have h : (3 : ℚ) ≤ p := by exact_mod_cast hp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

private theorem mersenne_sizes {p k : ℕ} (pr : p.Prime) (not3 : p ≠ 3)
    (form : p + 1 = 2 ^ k) :
    p ∈ ({7, 31, 127} : Finset ℕ) ∨ ∃ j, p + 1 = 2 ^ (j + 11) := by
  by_cases large : 11 ≤ k
  · exact Or.inr ⟨k - 11, by rw [Nat.sub_add_cancel large]; exact form⟩
  have small : k ≤ 10 := by omega
  interval_cases k <;> norm_num at form
  · have hp := pr.two_le
    omega
  · have hp := pr.two_le
    omega
  · omega
  · left
    have eq : p = 7 := by omega
    simp [eq]
  · have eq : p = 15 := by omega
    have d : 3 ∣ p := by rw [eq]; decide
    have h := (Nat.dvd_prime pr).mp d
    omega
  · left
    have eq : p = 31 := by omega
    simp [eq]
  · have eq : p = 63 := by omega
    have d : 3 ∣ p := by rw [eq]; decide
    have h := (Nat.dvd_prime pr).mp d
    omega
  · left
    have eq : p = 127 := by omega
    simp [eq]
  · have eq : p = 255 := by omega
    have d : 3 ∣ p := by rw [eq]; decide
    have h := (Nat.dvd_prime pr).mp d
    omega
  · have eq : p = 511 := by omega
    have d : 7 ∣ p := by rw [eq]; decide
    have h := (Nat.dvd_prime pr).mp d
    omega
  · have eq : p = 1023 := by omega
    have d : 3 ∣ p := by rw [eq]; decide
    have h := (Nat.dvd_prime pr).mp d
    omega


private theorem potential_antitone {m n : ℕ} (hm : 1 < m) (h : m ≤ n) :
    potential n ≤ potential m := by
  rw [potential_eq m hm, potential_eq n (hm.trans_le h)]
  have m1 : (1 : ℚ) < m := by exact_mod_cast hm
  have le : (m : ℚ) ≤ n := by exact_mod_cast h
  apply add_le_add_right
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

private def cap823 : ℚ := ratio 823 * potential 6583
private def cap103 : ℚ := ratio 103 * max (potential 1441) cap823
private def cap13 : ℚ := ratio 13 * max (potential 181) cap103
private def cap487 : ℚ := ratio 487 * potential 6817
private def cap61 : ℚ := ratio 61 * max (potential 853) cap487
private def cap31 : ℚ := ratio 31 * max (potential 433) cap61
private def cap127 : ℚ := ratio 127 * potential 1777
private def cap7 (q : ℕ) : ℚ :=
  ratio 7 * if q = 13 then potential 97 else max (potential 97) cap13

private def refined (q p : ℕ) : ℚ :=
  if p = 7 then cap7 q
  else if p = 13 then cap13
  else if p = 31 then cap31
  else if p = 61 then cap61
  else if p = 103 then cap103
  else if p = 127 then cap127
  else if p = 487 then cap487
  else if p = 823 then cap823
  else potential p

private theorem cap_bounds (q p : ℕ) (hp : 1 < p) :
    ratio p ≤ refined q p ∧ refined q p ≤ potential p := by
  unfold refined
  split_ifs with s7 s13 s31 s61 s103 s127 s487 s823
  · subst p
    unfold cap7
    split_ifs <;> norm_num [ratio, potential, cap13, cap103, cap823, max_def]
  · subst p
    norm_num [ratio, potential, cap13, cap103, cap823, max_def]
  · subst p
    norm_num [ratio, potential, cap31, cap61, cap487, max_def]
  · subst p
    norm_num [ratio, potential, cap61, cap487, max_def]
  · subst p
    norm_num [ratio, potential, cap103, cap823, max_def]
  · subst p
    norm_num [ratio, potential, cap127]
  · subst p
    norm_num [ratio, potential, cap487]
  · subst p
    norm_num [ratio, potential, cap823]
  · exact ⟨ratio_le_potential hp, le_rfl⟩

private theorem edge_shape {x p : ℕ} (xp : x.Prime) (pp : p.Prime) (x2 : x ≠ 2) (p2 : p ≠ 2)
    (x1 : x % 3 = 1) (p1 : p % 3 = 1) (dvd : x ∣ p + 1) :
    p + 1 = 2 * x ∨ p + 1 = 8 * x ∨ 14 * x ≤ p + 1 := by
  obtain ⟨m, eq⟩ := dvd
  have hm : m % 3 = 2 := by
    have hx := congrArg (fun t : ℕ => t % 3) eq
    rw [Nat.add_mod, p1, Nat.mul_mod, x1, one_mul, Nat.mod_mod] at hx
    norm_num at hx
    exact hx.symm
  have even : m % 2 = 0 := by
    have hx := congrArg (fun t : ℕ => t % 2) eq
    rw [Nat.add_mod, Nat.odd_iff.mp (pp.odd_of_ne_two p2), Nat.mul_mod,
      Nat.odd_iff.mp (xp.odd_of_ne_two x2), one_mul, Nat.mod_mod] at hx
    norm_num at hx
    exact hx.symm
  by_cases large : 14 ≤ m
  · right
    right
    rw [eq, Nat.mul_comm 14]
    exact Nat.mul_le_mul_left _ large
  have t : m = 2 ∨ m = 8 := by omega
  rcases t with rfl | rfl <;> simp [eq, Nat.mul_comm]

private theorem refined_transfer {q x p : ℕ} (xp : x.Prime) (pp : p.Prime)
    (x2 : x ≠ 2) (p2 : p ≠ 2) (pQ : p ≠ q) (x1 : x % 3 = 1) (p1 : p % 3 = 1)
    (dvd : x ∣ p + 1) :
    ratio x * refined q p ≤ refined q x := by
  have shape := edge_shape xp pp x2 p2 x1 p1 dvd
  have size (m : ℕ) (m1 : 1 < m) (mp : m ≤ p) : refined q p ≤ potential m :=
    (cap_bounds q p pp.one_lt).2.trans (potential_antitone m1 mp)
  have rp := (ratio_pos xp.one_lt).le
  conv_rhs => unfold refined
  split_ifs with s7 s13 s31 s61 s103 s127 s487 s823
  · subst x
    unfold cap7
    apply mul_le_mul_of_nonneg_left _ rp
    have large : p = 13 ∨ 97 ≤ p := by
      rcases shape with a | b | c
      · exact Or.inl (by omega)
      · have pe : p = 55 := by omega
        exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 55) pp)
      · exact Or.inr (by omega)
    by_cases core : q = 13
    · subst q
      exact size 97 (by decide) (large.resolve_left pQ)
    · simp only [if_neg core]
      rcases large with rfl | h
      · exact (by simp [refined] : refined q 13 = cap13).le.trans (le_max_right _ _)
      · exact (size 97 (by decide) h).trans (le_max_left _ _)
  · subst x
    unfold cap13
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 25 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 25) pp)
    · have pe : p = 103 := by omega
      subst p
      simp [refined]
    · exact (size 181 (by decide) (by omega)).trans (le_max_left _ _)
  · subst x
    unfold cap31
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 61 := by omega
      subst p
      simp [refined]
    · have pe : p = 247 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 247) pp)
    · exact (size 433 (by decide) (by omega)).trans (le_max_left _ _)
  · subst x
    unfold cap61
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 121 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 121) pp)
    · have pe : p = 487 := by omega
      subst p
      simp [refined]
    · exact (size 853 (by decide) (by omega)).trans (le_max_left _ _)
  · subst x
    unfold cap103
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 205 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 205) pp)
    · have pe : p = 823 := by omega
      subst p
      simp [refined]
    · exact (size 1441 (by decide) (by omega)).trans (le_max_left _ _)
  · subst x
    unfold cap127
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 253 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 253) pp)
    · have pe : p = 1015 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 1015) pp)
    · exact size 1777 (by decide) (by omega)
  · subst x
    unfold cap487
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 973 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 973) pp)
    · have pe : p = 3895 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 3895) pp)
    · exact size 6817 (by decide) (by omega)
  · subst x
    unfold cap823
    apply mul_le_mul_of_nonneg_left _ rp
    rcases shape with a | b | c
    · have pe : p = 1645 := by omega
      exact False.elim (by rw [pe] at pp; exact (by norm_num : ¬ Nat.Prime 1645) pp)
    · exact size 6583 (by decide) (by omega)
    · exact size 6583 (by decide) (by omega)
  · have large : 2 * x ≤ p + 1 := by omega
    have exactTransfer := (le_div_iff₀ (potential_pos pp.one_lt)).mp (transfer pp.one_lt xp.one_lt large)
    exact (mul_le_mul_of_nonneg_left (cap_bounds q p pp.one_lt).2 rp).trans exactTransfer

private theorem inverse_two_parity (S : Finset ℕ) (b : ℕ) (b2 : b < 2)
    (parity : ∀ i ∈ S, i % 2 = b) :
    (∑ i ∈ S, (1 : ℚ) / 2 ^ (i + 1)) ≤ (if b = 0 then 2 / 3 else 1 / 3) := by
  let half (i : ℕ) := i / 2
  have hinj : Set.InjOn half S := by
    intro i hi j hj e
    have hi' := parity i hi
    have hj' := parity j hj
    dsimp [half] at e
    omega
  let factor : ℚ := 4 / 2 ^ (b + 1)
  have h : (∑ i ∈ S, (1 : ℚ) / 2 ^ (i + 1)) =
      factor * ∑ j ∈ S.image half, (1 : ℚ) / 4 ^ (j + 1) := by
    rw [mul_sum, sum_image hinj]
    apply sum_congr rfl
    intro i hi
    have hb := parity i hi
    rw [show i + 1 = 2 * half i + (b + 1) by dsimp [half]; omega, pow_add, pow_mul]
    norm_num [factor, pow_succ (4 : ℚ) (half i)]
    field_simp
  rw [h]
  have sumBound : (∑ j ∈ S.image half, (1 : ℚ) / 4 ^ (j + 1)) ≤ 1 / 3 := by
    convert geometric_finset 4 (by norm_num) (S.image half) using 1
    norm_num
  refine (mul_le_mul_of_nonneg_left sumBound (by unfold factor; positivity)).trans_eq ?_
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> norm_num [factor]

private theorem sum_weighted_rectangle (T : Finset (ℕ × ℕ)) (f g : ℕ → ℚ)
    (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ j, 0 ≤ g j) :
    (∑ xy ∈ T, f xy.1 * g xy.2) ≤ (∑ i ∈ T.image Prod.fst, f i) * ∑ j ∈ T.image Prod.snd, g j := by
  have sub : T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd :=
    fun xy hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  calc
    _ ≤ ∑ xy ∈ T.image Prod.fst ×ˢ T.image Prod.snd, f xy.1 * g xy.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun xy _ _ => mul_nonneg (f0 xy.1) (g0 xy.2))
    _ = _ := by rw [sum_product, sum_mul_sum]

private theorem first_column_parity {q p i : ℕ} (q3 : q % 3 ≠ 0)
    (p1 : p % 3 = 1) (form : p + 1 = 2 ^ (i + 1) * q) :
    i % 2 = if q % 3 = 1 then 0 else 1 := by
  have pow4 (k : ℕ) : 4 ^ k % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have eq := congrArg (fun t : ℕ => t % 3) form
  have pow2 : 2 ^ (i + 1) % 3 = if i % 2 = 0 then 2 else 1 := by
    rw [show i + 1 = 2 * (i / 2) + (i % 2 + 1) by omega, pow_add, pow_mul]
    change (4 ^ (i / 2) * 2 ^ (i % 2 + 1)) % 3 = _
    rw [Nat.mul_mod, pow4, one_mul, Nat.mod_mod]
    have b : i % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases i % 2 <;> decide
  rw [Nat.add_mod, p1, Nat.mul_mod, pow2] at eq
  norm_num at eq
  have qr : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases qr with qr | qr
  · rw [qr] at eq ⊢
    by_cases hi : i % 2 = 0 <;> simp [hi] at eq ⊢
  · rw [qr] at eq ⊢
    by_cases hi : i % 2 = 0 <;> simp [hi] at eq ⊢
    omega

private def term (q : ℕ) (xy : ℕ × ℕ) : ℚ :=
  1 / 2 ^ (xy.1 + 1) * (1 / (q : ℚ) ^ (xy.2 + 1))

private def firstCap (q : ℕ) : ℚ := if q % 3 = 1 then 2 / 3 else 1 / 3

private theorem term_sum (q : ℕ) (q1 : 1 < q) (T : Finset (ℕ × ℕ))
    (parity : ∀ xy ∈ T, xy.2 = 0 → xy.1 % 2 = if q % 3 = 1 then 0 else 1) :
    (∑ xy ∈ T, term q xy) ≤ firstCap q / q + 1 / ((q : ℚ) * (q - 1)) := by
  let A := T.filter (fun xy => xy.2 = 0)
  let B := T \ A
  let f (i : ℕ) : ℚ := 1 / 2 ^ (i + 1)
  let g (j : ℕ) : ℚ := 1 / (q : ℚ) ^ (j + 1)
  have qr : (1 : ℚ) < q := by exact_mod_cast q1
  have q0 : (0 : ℚ) < q := by linarith
  have bSub : A ⊆ T := filter_subset _ _
  have aSum : (∑ xy ∈ A, term q xy) ≤ firstCap q / q := by
    have h : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑A := by
      intro xy hx zw hz eq
      exact Prod.ext eq ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
    have splitA : (∑ xy ∈ A, term q xy) =
        (∑ i ∈ A.image Prod.fst, f i) * (1 / (q : ℚ)) := by
      rw [sum_mul, sum_image h]
      apply sum_congr rfl
      intro xy hx
      simp [term, f, (mem_filter.mp hx).2]
    have head : (∑ i ∈ A.image Prod.fst, f i) ≤ firstCap q := by
      let b : ℕ := if q % 3 = 1 then 0 else 1
      have b2 : b < 2 := by dsimp [b]; split_ifs <;> decide
      have h' := inverse_two_parity (A.image Prod.fst) b b2 (by
        intro i hi
        obtain ⟨xy, hx, rfl⟩ := mem_image.mp hi
        exact parity xy (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      simpa [f, b, firstCap, apply_ite] using h'
    rw [splitA]
    calc
      _ ≤ firstCap q * (1 / (q : ℚ)) :=
        mul_le_mul_of_nonneg_right head (by positivity)
      _ = _ := mul_one_div _ _
  have bSum : (∑ xy ∈ B, term q xy) ≤ 1 / ((q : ℚ) * (q - 1)) := by
    have fHead : (∑ i ∈ B.image Prod.fst, f i) ≤ 1 := by
      convert geometric_finset 2 (by norm_num) (B.image Prod.fst) using 1
      norm_num
    let V := B.image Prod.snd
    have vPos (j) (hj : j ∈ V) : 0 < j := by
      obtain ⟨xy, hxy, rfl⟩ := mem_image.mp hj
      obtain ⟨hT, hA⟩ := mem_sdiff.mp hxy
      by_contra! h
      exact hA (mem_filter.mpr ⟨hT, by omega⟩)
    have vInj : Set.InjOn (fun j : ℕ => j - 1) V := by
      intro i hi j hj eq
      have := vPos i hi
      have := vPos j hj
      change i - 1 = j - 1 at eq
      omega
    have gSum : (∑ j ∈ V, g j) = (1 / (q : ℚ)) *
        ∑ j ∈ V.image (fun j => j - 1), (1 : ℚ) / (q : ℚ) ^ (j + 1) := by
      rw [mul_sum, sum_image vInj]
      apply sum_congr rfl
      intro j hj
      have e := Nat.sub_add_cancel (vPos j hj)
      rw [e]
      dsimp [g]
      rw [pow_succ]
      ring
    have gTail : (∑ j ∈ V, g j) ≤ 1 / ((q : ℚ) * (q - 1)) := by
      rw [gSum, ← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_left (geometric_finset q qr _) (by positivity)
    calc
      _ ≤ (∑ i ∈ B.image Prod.fst, f i) * ∑ j ∈ V, g j :=
        sum_weighted_rectangle B f g (fun i => by unfold f; positivity) (fun j => by unfold g; positivity)
      _ ≤ 1 * (1 / ((q : ℚ) * (q - 1))) :=
        mul_le_mul fHead gTail (sum_nonneg (fun j _ => by unfold g; positivity)) zero_le_one
      _ = _ := one_mul _
  rw [← sum_sdiff bSub (f := term q)]
  exact (add_le_add bSum aSum).trans_eq (add_comm _ _)

private def sevenCap (q : ℕ) : ℚ :=
  if q = 7 then 1 else if q = 13 then ratio 7 * potential 97 else 249 / 200

private theorem refined_ge_one {q p : ℕ} (hp : 1 < p) : 1 ≤ refined q p := by
  apply le_trans _ (cap_bounds q p hp).1
  have pos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  apply (le_div_iff₀ pos).mpr
  linarith

private theorem mersenne_tail {q : ℕ} (T : Finset ℕ) (prime : ∀ p ∈ T, p.Prime)
    (shape : ∀ p ∈ T, ∃ j, p + 1 = 2 ^ (j + 13)) :
    (∏ p ∈ T, refined q p) ≤ (1001 / 1000 : ℚ) := by
  classical
  choose! level eqLevel using shape
  have inj : Set.InjOn level T := by
    intro p hp r hr eq
    have h := eqLevel p hp
    rw [eq, ← eqLevel r hr] at h
    omega
  have tailSum : (∑ p ∈ T, (2 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / 1024 := by
    calc
      _ ≤ ∑ p ∈ T, (1 / 1024 : ℚ) * (1 / 2 ^ (level p + 1)) := by
        apply sum_le_sum
        intro p hp
        have hs : 3 ≤ p := by
          have h := eqLevel p hp
          have low : 2 ^ 13 ≤ (2 : ℕ) ^ (level p + 13) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have equ : (p : ℚ) + 1 = (2 : ℚ) ^ (level p + 13) := by exact_mod_cast eqLevel p hp
        apply (reciprocal_comparison hs).trans
        rw [equ, show level p + 13 = (level p + 1) + 12 by omega, pow_add]
        norm_num
        field_simp
        norm_num
      _ = (1 / 1024) * ∑ j ∈ T.image level, (1 : ℚ) / 2 ^ (j + 1) := by
        rw [mul_sum, sum_image inj]
      _ ≤ _ := by
        have h : (∑ j ∈ T.image level, (1 : ℚ) / 2 ^ (j + 1)) ≤ 1 := by
          convert geometric_finset 2 (by norm_num) (T.image level) using 1
          norm_num
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 1 / 1024)).trans_eq (mul_one _)
  calc
    _ ≤ ∏ p ∈ T, potential p := by
      exact prod_le_prod (fun p hp => ((ratio_pos (prime p hp).one_lt).trans_le
        (cap_bounds q p (prime p hp).one_lt).1).le) (fun p hp => (cap_bounds q p (prime p hp).one_lt).2)
    _ = ∏ p ∈ T, (1 + 2 / ((p : ℚ) - 1)) :=
      prod_congr rfl (fun p hp => potential_eq p (prime p hp).one_lt)
    _ ≤ 1 / (1 - 1 / 1024) := by
      exact product_bound_by_sum (fun p hp => div_nonneg (by norm_num)
        (sub_nonneg.mpr (by exact_mod_cast (prime p hp).one_lt.le))) tailSum (by norm_num)
    _ ≤ _ := by norm_num

private theorem mersenne_refined_budget (q : ℕ) (T : Finset ℕ)
    (prime : ∀ p ∈ T, p.Prime) (not3 : ∀ p ∈ T, p ≠ 3) (notq : ∀ p ∈ T, p ≠ q)
    (form : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k) :
    (∏ p ∈ T, refined q p) ≤ sevenCap q * (263 / 250) * (101 / 100) * (1001 / 1000) := by
  classical
  let small : Finset ℕ := {7, 31, 127}
  let low := T ∩ small
  let tail := T \ small
  have tailB : (∏ p ∈ tail, refined q p) ≤ (1001 / 1000 : ℚ) := by
    apply mersenne_tail tail (fun p hp => prime p (mem_sdiff.mp hp).1)
    intro p hp
    obtain ⟨inT, out⟩ := mem_sdiff.mp hp
    obtain ⟨k, hk⟩ := form p inT
    obtain ⟨j, hj⟩ := (mersenne_sizes (prime p inT) (not3 p inT) hk).resolve_left out
    have above : 2 ≤ j := by
      by_contra! smallJ
      interval_cases j <;> norm_num at hj
      · have pe : p = 2047 := by omega
        exact (by rw [pe]; norm_num : ¬ p.Prime) (prime p inT)
      · have pe : p = 4095 := by omega
        exact (by rw [pe]; norm_num : ¬ p.Prime) (prime p inT)
    exact ⟨j - 2, by rw [show j - 2 + 13 = j + 11 by omega]; exact hj⟩
  have pairB : (∏ p ∈ low.erase 7, refined q p) ≤ (263 / 250 : ℚ) * (101 / 100) := by
    have sub : low.erase 7 ⊆ ({31, 127} : Finset ℕ) := by
      intro p hp
      obtain ⟨ne, h⟩ := mem_erase.mp hp
      have v := (mem_inter.mp h).2
      simpa [small, ne] using v
    calc
      _ ≤ ∏ p ∈ ({31, 127} : Finset ℕ), refined q p := by
        apply prod_le_prod_of_subset_of_one_le sub
        · exact fun p hp => (zero_le_one.trans (refined_ge_one (prime p
            (mem_inter.mp (mem_of_mem_erase hp)).1).one_lt))
        · intro p hp _
          have h : p = 31 ∨ p = 127 := by simpa using hp
          exact refined_ge_one (by rcases h with rfl | rfl <;> decide)
      _ ≤ _ := by
        norm_num [refined, cap31, cap61, cap487, cap127, ratio, potential, max_def, prod_insert]
  have capSeven : 1 ≤ sevenCap q := by
    unfold sevenCap
    split_ifs <;> norm_num [ratio, potential]
  have smallB : (∏ p ∈ low, refined q p) ≤ sevenCap q * (263 / 250) * (101 / 100) := by
    rw [mul_assoc]
    by_cases seven : 7 ∈ low
    · have ne : q ≠ 7 := Ne.symm (notq 7 (mem_inter.mp seven).1)
      have point : refined q 7 ≤ sevenCap q := by
        unfold sevenCap
        rw [if_neg ne]
        simp only [refined, cap7]
        split_ifs <;> norm_num [cap13, cap103, cap823, ratio, potential, max_def]
      rw [← mul_prod_erase low _ seven]
      exact mul_le_mul point pairB
        (prod_nonneg (fun p hp => zero_le_one.trans (refined_ge_one
          (prime p (mem_inter.mp (mem_of_mem_erase hp)).1).one_lt))) (zero_le_one.trans capSeven)
    · rw [erase_eq_of_notMem seven] at pairB
      exact pairB.trans (le_mul_of_one_le_left (by norm_num) capSeven)
  rw [← prod_inter_mul_prod_sdiff T small (refined q)]
  exact mul_le_mul smallB tailB
    (prod_nonneg (fun p hp => zero_le_one.trans (refined_ge_one (prime p (mem_sdiff.mp hp).1).one_lt)))
    (mul_nonneg (mul_nonneg (zero_le_one.trans capSeven) (by norm_num)) (by norm_num))

private def scale (q : ℕ) : ℚ := 2 * (q : ℚ) / (q - 1)

private def resource (q : ℕ) : ℚ :=
  2 * firstCap q / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) ^ 2 -
    if q = 7 then 1 / ((q : ℚ) - 1) else 0

private def shiftCap (q : ℕ) : ℚ :=
  if q = 7 then 1 / 9 else if q = 13 then 1 / 8 else 1 / 10

private theorem resource_le (q : ℕ) (qp : q.Prime) (q7 : 7 ≤ q) : resource q ≤ shiftCap q := by
  by_cases big : 19 ≤ q
  · have nq7 : q ≠ 7 := by omega
    have nq13 : q ≠ 13 := by omega
    have qR : (19 : ℚ) ≤ q := by exact_mod_cast big
    have cap : firstCap q ≤ 2 / 3 := by unfold firstCap; split_ifs <;> norm_num
    have left : 2 * firstCap q / ((q : ℚ) - 1) ≤ (4 / 3 : ℚ) / 18 := by
      calc
        _ ≤ (4 / 3 : ℚ) / ((q : ℚ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have right : (2 : ℚ) / ((q : ℚ) - 1) ^ 2 ≤ 2 / 324 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith only [mul_nonneg (show (0 : ℚ) ≤ q - 19 by linarith)
        (show (0 : ℚ) ≤ q + 17 by linarith)]
    simp [resource, shiftCap, nq7, nq13]
    linarith
  · interval_cases q <;> (try norm_num at qp) <;> norm_num [resource, shiftCap, firstCap]

private theorem reciprocal_shift {q p i j : ℕ} (q7 : 7 ≤ q)
    (form : p + 1 = 2 ^ (i + 1) * q ^ (j + 1)) :
    1 < p ∧ (2 : ℚ) / ((p : ℚ) - 1) ≤ scale q * term q (i, j) := by
  have two : 2 ≤ (2 : ℕ) ^ (i + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i + 1 by omega)
  have qPower : q ≤ q ^ (j + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ j + 1 by omega)
  have low := Nat.mul_le_mul two qPower
  rw [← form] at low
  have hp : 1 < p := by omega
  refine ⟨hp, ?_⟩
  have pR : (1 : ℚ) < p := by exact_mod_cast hp
  have qR : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have lowR : 2 * (q : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast low
  have formR : (p : ℚ) + 1 = (2 : ℚ) ^ (i + 1) * (q : ℚ) ^ (j + 1) := by exact_mod_cast form
  unfold scale term
  dsimp only
  rw [one_div_mul_one_div, ← formR, mul_one_div]
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < p + 1)).mpr
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < q - 1)).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : (0 : ℚ) < p - 1)).mpr
  nlinarith only [lowR]

private theorem spent_term_sum (q : ℕ) (qp : q.Prime) (q7 : 7 ≤ q) (X : Finset (ℕ × ℕ))
    (parity : ∀ xy ∈ X, xy.2 = 0 → xy.1 % 2 = if q % 3 = 1 then 0 else 1)
    (absent : q = 7 → (0, 0) ∉ X) :
    (∑ xy ∈ X, term q xy) ≤
      firstCap q / q + 1 / ((q : ℚ) * (q - 1)) - if q = 7 then 1 / (2 * (q : ℚ)) else 0 := by
  have q1 : 1 < q := qp.one_lt
  by_cases eq : q = 7
  · subst q
    have h := term_sum 7 q1 (insert (0, 0) X) (by
      intro xy hxy hz
      rcases mem_insert.mp hxy with rfl | h
      · decide
      · exact parity xy h hz)
    rw [sum_insert (absent rfl)] at h
    norm_num [term, firstCap] at h ⊢
    linarith
  · simp only [if_neg eq, sub_zero]
    exact term_sum q q1 X parity

private theorem shift_refined_budget (q : ℕ) (qp : q.Prime) (q7 : 7 ≤ q) (T : Finset ℕ)
    (modOne : ∀ p ∈ T, p % 3 = 1)
    (form : ∀ p ∈ T, ∃ i j, p + 1 = 2 ^ (i + 1) * q ^ (j + 1)) :
    (∏ p ∈ T, refined q p) ≤
      (if q = 7 then (109 / 100 : ℚ) * (9 / 8) else if q = 13 then 8 / 7 else 10 / 9) := by
  classical
  let U := if q = 7 then T.erase 13 else T
  have sub : U ⊆ T := by dsimp [U]; split_ifs; exact erase_subset _ _; exact Subset.rfl
  have shapes (p) (hp : p ∈ U) : ∃ xy : ℕ × ℕ, p + 1 = 2 ^ (xy.1 + 1) * q ^ (xy.2 + 1) := by
    obtain ⟨i, j, eq⟩ := form p (sub hp)
    exact ⟨(i, j), eq⟩
  choose! pair eqPair using shapes
  have inj : Set.InjOn pair U := by
    intro p hp r hr e
    have h := eqPair p hp
    rw [e, ← eqPair r hr] at h
    omega
  let X := U.image pair
  have q3 : q % 3 ≠ 0 := by
    intro d
    have h := (Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero d)
    omega
  have parity (xy) (hxy : xy ∈ X) (v0 : xy.2 = 0) :
      xy.1 % 2 = if q % 3 = 1 then 0 else 1 := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hxy
    apply first_column_parity q3 (modOne p (sub hp))
    simpa [v0] using eqPair p hp
  have missing (eq : q = 7) : (0, 0) ∉ X := by
    intro mem
    obtain ⟨p, hp, e⟩ := mem_image.mp mem
    have h := eqPair p hp
    rw [e, eq] at h
    norm_num at h
    have pe : p = 13 := by omega
    simp [U, eq, pe] at hp
  have qR : (1 : ℚ) < q := by exact_mod_cast qp.one_lt
  have q0 : (0 : ℚ) < q := by linarith
  have qsub : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have sumBound : (∑ p ∈ U, (2 : ℚ) / ((p : ℚ) - 1)) ≤ shiftCap q := by
    calc
      _ ≤ ∑ p ∈ U, scale q * term q (pair p) := by
        apply sum_le_sum
        intro p hp
        exact (reciprocal_shift q7 (eqPair p hp)).2
      _ = scale q * ∑ xy ∈ X, term q xy := by rw [mul_sum, sum_image inj]
      _ ≤ scale q * (firstCap q / q + 1 / ((q : ℚ) * (q - 1)) -
          if q = 7 then 1 / (2 * (q : ℚ)) else 0) :=
        mul_le_mul_of_nonneg_left (spent_term_sum q qp q7 X parity missing) (by unfold scale; positivity)
      _ = resource q := by
        unfold scale resource
        split_ifs <;> field_simp <;> ring
      _ ≤ _ := resource_le q qp q7
  have large (p) (hp : p ∈ U) : 1 < p := (reciprocal_shift q7 (eqPair p hp)).1
  have capLt : shiftCap q < 1 := by unfold shiftCap; split_ifs <;> norm_num
  have rest : (∏ p ∈ U, refined q p) ≤ 1 / (1 - shiftCap q) := by
    calc
      _ ≤ ∏ p ∈ U, potential p :=
        prod_le_prod (fun p hp => zero_le_one.trans (refined_ge_one (large p hp)))
          (fun p hp => (cap_bounds q p (large p hp)).2)
      _ = ∏ p ∈ U, (1 + 2 / ((p : ℚ) - 1)) :=
        prod_congr rfl (fun p hp => potential_eq p (large p hp))
      _ ≤ _ := product_bound_by_sum
        (fun p hp => div_nonneg (by norm_num)
          (sub_nonneg.mpr (by exact_mod_cast (large p hp).le))) sumBound capLt
  by_cases eq : q = 7
  · subst q
    have rest' : (∏ p ∈ T.erase 13, refined 7 p) ≤ (9 / 8 : ℚ) := by
      norm_num [U, shiftCap] at rest
      exact rest
    by_cases h : 13 ∈ T
    · rw [← mul_prod_erase T (refined 7) h]
      exact mul_le_mul
        (by norm_num [refined, cap13, cap103, cap823, ratio, potential, max_def]) rest'
        (prod_nonneg (fun p hp => zero_le_one.trans (refined_ge_one
          (large p (by simpa [U] using hp))))) (by norm_num)
    · rw [erase_eq_of_notMem h] at rest'
      exact rest'.trans (by norm_num)
  · by_cases eq13 : q = 13
    · subst q
      norm_num [U, shiftCap] at rest
      exact rest
    · norm_num [U, shiftCap, eq, eq13] at rest ⊢
      exact rest

private theorem simple_prime_not_square {q a e : ℕ} {S : Finset ℕ}
    (qp : q.Prime) (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    {r : ℕ} (hr : r ∈ S) :
    ¬ r ^ 2 ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
  obtain ⟨rp, r2, rq⟩ := prime r hr
  rw [pow_two, ← mul_prod_erase S (fun p : ℕ => p) hr]
  rw [show 2 ^ (a + 1) * q ^ e * (r * ∏ p ∈ S.erase r, p) =
      r * (2 ^ (a + 1) * q ^ e * ∏ p ∈ S.erase r, p) by ring]
  rw [Nat.mul_dvd_mul_iff_left rp.pos]
  intro dvd
  rcases rp.dvd_mul.mp dvd with core | simple
  · rcases rp.dvd_mul.mp core with two | core
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))
    · exact rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp (rp.dvd_of_dvd_pow core))
  · obtain ⟨p, hp, dvd⟩ := (rp.prime.dvd_finsetProd_iff (S := S.erase r) id).mp simple
    have eq := (Nat.prime_dvd_prime_iff_eq rp (prime p (mem_of_mem_erase hp)).1).mp dvd
    exact (mem_erase.mp hp).1 eq.symm

private theorem shifted_prime_support {q a e : ℕ} {S : Finset ℕ}
    (qp : q.Prime) (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (balance : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p r : ℕ} (hp : p ∈ S) (rp : r.Prime) (dvd : r ∣ p + 1) :
    r = 2 ∨ r = q ∨ r ∈ S := by
  have left : r ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) := by
    apply dvd_mul_of_dvd_right
    apply dvd_trans (show r ∣ 1 + p by simpa [Nat.add_comm] using dvd)
    exact dvd_prod_of_mem (fun x : ℕ => 1 + x) hp
  rw [balance] at left
  rcases rp.dvd_mul.mp left with core | simple
  · rcases rp.dvd_mul.mp core with two | core
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp qp).mp (rp.dvd_of_dvd_pow core)))
  · obtain ⟨w, hw, d⟩ := (rp.prime.dvd_finsetProd_iff (S := S) id).mp simple
    exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq rp (prime w hw).1).mp d ▸ hw))

private theorem two_shift_suppliers {q a e : ℕ} {S : Finset ℕ}
    (qp : q.Prime) (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (balance : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p s r : ℕ} (hp : p ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (rp : r ∣ 1 + p) (rs : r ∣ 1 + s) : p = s := by
  by_contra ne
  have d : r ^ 2 ∣ (1 + p) * (1 + s) := by rw [pow_two]; exact Nat.mul_dvd_mul rp rs
  have hProd : (∏ x ∈ ({p, s} : Finset ℕ), (1 + x)) ∣ (∏ x ∈ S, (1 + x)) :=
    prod_dvd_prod_of_subset {p, s} S (fun x => 1 + x) (insert_subset hp (singleton_subset_iff.mpr hs))
  rw [prod_pair ne] at hProd
  apply (simple_prime_not_square qp prime hr (a := a) (e := e))
  rw [← balance]
  exact dvd_mul_of_dvd_right (d.trans hProd) _

private theorem leaf_form {q p : ℕ} (q2 : q ≠ 2)
    (pp : p.Prime) (p2 : p ≠ 2)
    (support : (p + 1).primeFactors ⊆ ({2, q} : Finset ℕ)) :
    (∃ k, p + 1 = 2 ^ k) ∨ ∃ u v, p + 1 = 2 ^ (u + 1) * q ^ (v + 1) := by
  have f0 : p + 1 ≠ 0 := by omega
  have eqProd : p + 1 = ∏ x ∈ (p + 1).primeFactors, x ^ (p + 1).factorization x := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (n := p + 1) (fun x j => x ^ j)]
    exact (Nat.prod_factorization_pow_eq_self f0).symm
  have expand : (∏ x ∈ (p + 1).primeFactors, x ^ (p + 1).factorization x) =
      ∏ x ∈ ({2, q} : Finset ℕ), x ^ (p + 1).factorization x := by
    apply prod_subset support
    intro x _ absent
    have zero : (p + 1).factorization x = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using absent
    simp [zero]
  rw [expand, prod_pair (Ne.symm q2)] at eqProd
  have even : 2 ∣ p + 1 := by
    obtain ⟨r, rEq⟩ := pp.odd_of_ne_two p2
    refine ⟨r + 1, ?_⟩
    omega
  have exp : 0 < (p + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd f0 even
  by_cases q0 : (p + 1).factorization q = 0
  · left
    exact ⟨_, by simpa [q0] using eqProd⟩
  · right
    let u := (p + 1).factorization 2 - 1
    let v := (p + 1).factorization q - 1
    have lhs : u + 1 = (p + 1).factorization 2 := by dsimp [u]; omega
    have rhs : v + 1 = (p + 1).factorization q := by dsimp [v]; omega
    exact ⟨u, v, by rw [lhs, rhs]; exact eqProd⟩

private theorem ratio_product_denominator {T : Finset ℕ} (positive : ∀ p ∈ T, 0 < p) :
    (∏ p ∈ T, ratio p) * (∏ p ∈ T, (p : ℚ)) = ∏ p ∈ T, ((p : ℚ) + 1) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have notzero : (p : ℚ) ≠ 0 := by exact_mod_cast (positive p hp).ne'
  exact div_mul_cancel₀ _ notzero

/-- Exclusion for repeated primes at least seven when the binary exponent is at least seven. -/
private theorem no_core_balance {q e a : ℕ} {S : Finset ℕ}
    (qLarge : 7 ≤ q) (aLarge : 7 ≤ a) (eLarge : 2 ≤ e) (qp : q.Prime)
    (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (three : 3 ∈ S) (modThree : ∀ r ∈ S, r % 3 ≠ 2)
    (balance : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) : False := by
  classical
  let T := S.erase 3
  let D := T.filter (fun p => ∃ r ∈ T, r ∣ p + 1)
  let L := T \ D
  let M := L.filter (fun p => ∃ k : ℕ, p + 1 = 2 ^ k)
  let other := L \ M
  have tPrime (p) (hp : p ∈ T) : p.Prime := (prime p (mem_of_mem_erase hp)).1
  have tSize (p) (hp : p ∈ T) : 3 ≤ p := by
    have two := (tPrime p hp).two_le
    have ne := (prime p (mem_of_mem_erase hp)).2.1
    omega
  have dSub : D ⊆ T := filter_subset _ _
  have choices (p) (hp : p ∈ D) : ∃ r ∈ T, r ∣ p + 1 := (mem_filter.mp hp).2
  choose! child edges using choices
  have tOne (p) (hp : p ∈ T) : p % 3 = 1 := by
    have notThree := (mem_erase.mp hp).1
    have notTwo := modThree p (mem_of_mem_erase hp)
    by_contra! h
    have d : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime (tPrime p hp)).mp d with bad | eq
    · omega
    · exact notThree eq.symm
  have unique : Set.InjOn child D := by
    intro p hp s hs eq
    obtain ⟨rT, d1⟩ := edges p hp
    obtain ⟨_, d2⟩ := edges s hs
    rw [← eq] at d2
    exact two_shift_suppliers qp prime balance (mem_of_mem_erase (dSub hp))
      (mem_of_mem_erase (dSub hs)) (mem_of_mem_erase rT)
      (by simpa [Nat.add_comm] using d1) (by simpa [Nat.add_comm] using d2)
  have graph : (∏ p ∈ T, ratio p) ≤ ∏ p ∈ L, refined q p := by
    apply bounded_product T D dSub (fun p hp => by have := tSize p hp; omega)
      (refined q) (fun p hp => (cap_bounds q p (tPrime p hp).one_lt).1) child _ unique
    intro p hp
    obtain ⟨childT, dvd⟩ := edges p hp
    have pT := dSub hp
    have pProps := prime p (mem_of_mem_erase pT)
    refine ⟨childT, ?_⟩
    exact refined_transfer (tPrime _ childT) pProps.1
      (prime _ (mem_of_mem_erase childT)).2.1 pProps.2.1 pProps.2.2 (tOne _ childT) (tOne p pT) dvd
  have leaves (p) (hp : p ∈ L) :
      (∃ k, p + 1 = 2 ^ k) ∨ ∃ u v, p + 1 = 2 ^ (u + 1) * q ^ (v + 1) := by
    obtain ⟨inT, notD⟩ := mem_sdiff.mp hp
    have pS := mem_of_mem_erase inT
    have supp : (p + 1).primeFactors ⊆ ({2, q} : Finset ℕ) := by
      intro r hr
      obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr
      rcases shifted_prime_support qp prime balance pS rp rd with eq | eq | inS
      · simp [eq]
      · simp [eq]
      · have nr : r ≠ 3 := by
          intro eq
          have d : 3 ∣ p + 1 := eq ▸ rd
          have h := Nat.mod_eq_zero_of_dvd d
          have hm := modThree p pS
          omega
        exact (notD (mem_filter.mpr ⟨inT, r, mem_erase.mpr ⟨nr, inS⟩, rd⟩)).elim
    exact leaf_form (by omega) (tPrime p inT) (by have := tSize p inT; omega) supp
  have mSub : M ⊆ L := filter_subset _ _
  have mT (p) (hp : p ∈ M) : p ∈ T := (mem_sdiff.mp (mSub hp)).1
  have otherT (p) (hp : p ∈ other) : p ∈ T := (mem_sdiff.mp (mem_sdiff.mp hp).1).1
  let Mbound : ℚ := sevenCap q * (263 / 250) * (101 / 100) * (1001 / 1000)
  let Obound : ℚ := if q = 7 then (109 / 100) * (9 / 8) else if q = 13 then 8 / 7 else 10 / 9
  have bm : (∏ p ∈ M, refined q p) ≤ Mbound :=
    mersenne_refined_budget q M (fun p hp => tPrime p (mT p hp))
      (fun p hp => (mem_erase.mp (mT p hp)).1)
      (fun p hp => (prime p (mem_of_mem_erase (mT p hp))).2.2)
      (fun _ hp => (mem_filter.mp hp).2)
  have bo : (∏ p ∈ other, refined q p) ≤ Obound := by
    apply shift_refined_budget q qp qLarge other (fun p hp => tOne p (otherT p hp))
    intro p hp
    obtain ⟨pL, noM⟩ := mem_sdiff.mp hp
    exact (leaves p pL).resolve_left (fun ex => noM (mem_filter.mpr ⟨pL, ex⟩))
  have m_nonneg : 0 ≤ Mbound := by
    unfold Mbound sevenCap
    split_ifs <;> norm_num [ratio, potential]
  have upper : (∏ p ∈ T, ratio p) ≤ Mbound * Obound := by
    apply graph.trans
    rw [← prod_sdiff mSub (f := refined q), mul_comm]
    exact mul_le_mul bm bo (prod_nonneg (fun p hp => zero_le_one.trans
      (refined_ge_one (tPrime p (otherT p hp)).one_lt))) m_nonneg
  let A := (2 : ℚ) ^ a
  let Q := (q : ℚ) ^ e
  have time : (128 : ℚ) ≤ A := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) aLarge
    change (2 : ℚ) ^ 7 ≤ (2 : ℚ) ^ a
    exact_mod_cast h
  let coreBase : ℚ := if q = 7 then 49 else 121
  have core : coreBase ≤ Q := by
    have powOrder : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) eLarge
    by_cases seven : q = 7
    · subst q
      change (49 : ℚ) ≤ (7 : ℚ) ^ e
      exact_mod_cast powOrder
    · have q11 : 11 ≤ q := by
        by_contra! low
        have h : q = 8 ∨ q = 9 ∨ q = 10 := by omega
        rcases h with rfl | rfl | rfl <;> norm_num at qp
      have h1 : 11 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left q11 2
      unfold coreBase
      rw [if_neg seven]
      change (11 : ℚ) ^ 2 ≤ (q : ℚ) ^ e
      exact_mod_cast h1.trans powOrder
  have alpha : (128 / 129 : ℚ) ≤ A / (1 + A) := by
    apply (div_le_div_iff₀ (by norm_num) (by linarith)).mpr
    linarith
  have corePos : 0 < coreBase := by unfold coreBase; split_ifs <;> norm_num
  have beta : coreBase / (1 + coreBase) ≤ Q / (1 + Q) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [core]
  have largeRatio : Mbound * Obound < (3 / 2 : ℚ) * (A / (1 + A)) * (Q / (1 + Q)) := by
    calc
      _ < (3 / 2 : ℚ) * (128 / 129) * (coreBase / (1 + coreBase)) := by
        unfold Mbound Obound coreBase sevenCap
        split_ifs <;> norm_num [ratio, potential]
      _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left alpha (by norm_num)) beta (by positivity) ?_
        have aNonneg : 0 ≤ A := by linarith
        positivity
  have rearranged := balance
  rw [← mul_prod_erase S (fun p => 1 + p) three, ← mul_prod_erase S (fun p : ℕ => p) three, pow_succ] at rearranged
  change (1 + 2 ^ a) * (1 + q ^ e) * (4 * ∏ p ∈ T, (1 + p)) =
      (2 ^ a * 2) * q ^ e * (3 * ∏ p ∈ T, p) at rearranged
  have cast := congrArg (fun x : ℕ => (x : ℚ)) rearranged
  push_cast at cast
  have cast' : (1 + A) * (1 + Q) * (4 * ∏ p ∈ T, (1 + (p : ℚ))) =
      (A * 2) * Q * (3 * ∏ p ∈ T, (p : ℚ)) := cast
  simp only [add_comm (1 : ℚ)] at cast'
  rw [← ratio_product_denominator (fun p hp => (tPrime p hp).pos)] at cast'
  let denom : ℚ := ∏ p ∈ T, (p : ℚ)
  have den_pos : 0 < denom := prod_pos (fun p hp => by exact_mod_cast (tPrime p hp).pos)
  have mulEqu : ((∏ p ∈ T, ratio p) * (4 * (1 + A) * (1 + Q))) * denom =
      (6 * A * Q) * denom := by
    change ((∏ p ∈ T, ratio p) * (4 * (1 + A) * (1 + Q))) * (∏ p ∈ T, (p : ℚ)) = _
    dsimp [denom]
    linear_combination cast'
  have factored := mul_right_cancel₀ den_pos.ne' mulEqu
  have exactRatio : (∏ p ∈ T, ratio p) = (3 / 2 : ℚ) * (A / (1 + A)) * (Q / (1 + Q)) := by
    have pa : 0 < (1 + A) := by linarith
    have pq : 0 < (1 + Q) := by linarith
    field_simp [pa.ne', pq.ne']
    linear_combination (1 / 2 : ℚ) * factored
  rw [← exactRatio] at largeRatio
  exact largeRatio.not_ge upper

private theorem zmod_pow_foldl {m b : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (b : ZMod m) ^ e = (acc : ZMod m) →
    (b : ZMod m) ^ (bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x bit => if bit then (x * x % m) * (b % m) % m else x * x % m) acc : ℕ) :
        ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * (b % m) % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

private theorem zmod_pow_chunk {p a e1 r1 e2 r2 : ℕ} (bits : List Bool)
    (h : (a : ZMod p) ^ e1 = (r1 : ZMod p))
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) e1 = e2)
    (hr : bits.foldl (fun x bit => if bit then (x * x % p) * (a % p) % p else x * x % p) r1 = r2) :
    (a : ZMod p) ^ e2 = (r2 : ZMod p) := by
  have h' := zmod_pow_foldl (m := p) (b := a) bits r1 e1 h
  rwa [he, hr] at h'

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem five_divides_from_residue {p d e : ℕ} (residue : e % (2 * d) = d)
    (base : (5 : ZMod p) ^ d = -1) : p ∣ 1 + 5 ^ e := by
  have divEq := Nat.mod_add_div e (2 * d)
  rw [residue] at divEq
  have exponent : e = d * (2 * (e / (2 * d)) + 1) := by
    calc
      _ = d + (2 * d) * (e / (2 * d)) := divEq.symm
      _ = _ := by ring
  apply (ZMod.natCast_eq_zero_iff (1 + 5 ^ e) p).mp
  push_cast
  have odd : Odd (2 * (e / (2 * d)) + 1) := ⟨_, rfl⟩
  rw [exponent, pow_mul, base, Odd.neg_pow odd]
  simp

private theorem five_mod_check {p d : ℕ} (width : ℕ) (p1 : 1 ≤ p)
    (he : (bitsOf d width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = d)
    (hr : modCheck p 5 d width = p - 1) : (5 : ZMod p) ^ d = -1 := by
  have h := zmod_pow_chunk (p := p) (a := 5) (e1 := 0) (r1 := 1) (e2 := d) (r2 := p - 1)
    (bitsOf d width) (by simp) he hr
  have pzero : (p : ZMod p) = 0 := ZMod.natCast_self p
  simpa [Nat.cast_sub p1, pzero] using h

private def ShiftChain (p : ℕ) : List ℕ → Prop
  | [] => p % 3 = 2
  | r :: rest => r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1 ∧ ShiftChain r rest

private theorem follow_chain {S : Finset ℕ} {p : ℕ} {path : List ℕ}
    (steps : ShiftChain p path) (start : p ∈ S)
    (advance : ∀ x ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ x + 1 → r ∈ S)
    (allowed : ∀ x ∈ S, x % 3 ≠ 2) : False := by
  induction path generalizing p with
  | nil => exact allowed p start steps
  | cons r rest ih =>
    obtain ⟨rp, r2, r5, dvd, more⟩ := steps
    exact ih more (advance p start r rp r2 r5 dvd)

private theorem no_shift_square {a e : ℕ} {S : Finset ℕ}
    (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (balance : (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ S, p)
    {p r : ℕ} (pS : p ∈ S) (rp : r.Prime) (r2 : r ≠ 2) (r5 : r ≠ 5)
    (rsq : r ^ 2 ∣ p + 1) : False := by
  have qp : Nat.Prime 5 := by norm_num
  have rd : r ∣ p + 1 := dvd_trans (dvd_pow_self r (by decide)) rsq
  have rS := ((shifted_prime_support qp prime balance pS rp rd).resolve_left r2).resolve_left r5
  apply simple_prime_not_square qp prime rS (a := a) (e := e)
  rw [← balance]
  refine dvd_mul_of_dvd_right ?_ _
  exact (by simpa [Nat.add_comm] using rsq : r ^ 2 ∣ 1 + p).trans
    (dvd_prod_of_mem (fun p : ℕ => 1 + p) pS)

private theorem prime_1053557 : Nat.Prime 1053557 := by
  refine lucas_primality 1053557 (2 : ZMod 1053557) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1053557) (a := 2)
      (e1 := 0) (e2 := 1053556) (r1 := 1) (r2 := 1)
      [true, false, false, false, false, false, false, false, true, false, false, true, true, false, true, true, true, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1053557 - 1 = 2^2 * 7 * 191 * 197 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1053557 - 1) / 197 = 5348 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1053557) (a := 2)
        (e1 := 0) (e2 := 5348) (r1 := 1) (r2 := 444718)
        [true, false, true, false, false, true, true, true, false, false, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 1053557) ^ 5348 = ((444718 : ℕ) : ZMod 1053557) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1053557 - 1) / 191 = 5516 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1053557) (a := 2)
        (e1 := 0) (e2 := 5516) (r1 := 1) (r2 := 806198)
        [true, false, true, false, true, true, false, false, false, true, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 1053557) ^ 5516 = ((806198 : ℕ) : ZMod 1053557) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1053557 - 1) / 7 = 150508 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1053557) (a := 2)
        (e1 := 0) (e2 := 150508) (r1 := 1) (r2 := 639560)
        [true, false, false, true, false, false, true, false, true, true, true, true, true, false, true, true, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (2 : ZMod 1053557) ^ 150508 = ((639560 : ℕ) : ZMod 1053557) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1053557 - 1) / 2 = 526778 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1053557) (a := 2)
      (e1 := 0) (e2 := 526778) (r1 := 1) (r2 := 1053556)
      [true, false, false, false, false, false, false, false, true, false, false, true, true, false, true, true, true, false, true, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (2 : ZMod 1053557) ^ 526778 = ((1053556 : ℕ) : ZMod 1053557) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_1138369 : Nat.Prime 1138369 := by
  refine lucas_primality 1138369 (19 : ZMod 1138369) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1138369) (a := 19)
      (e1 := 0) (e2 := 1138368) (r1 := 1) (r2 := 1)
      [true, false, false, false, true, false, true, false, true, true, true, true, false, true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1138369 - 1 = 2^6 * 3 * 7^2 * 11^2 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1138369 - 1) / 11 = 103488 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1138369) (a := 19)
        (e1 := 0) (e2 := 103488) (r1 := 1) (r2 := 349083)
        [true, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (19 : ZMod 1138369) ^ 103488 = ((349083 : ℕ) : ZMod 1138369) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1138369 - 1) / 7 = 162624 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1138369) (a := 19)
        (e1 := 0) (e2 := 162624) (r1 := 1) (r2 := 31228)
        [true, false, false, true, true, true, true, false, true, true, false, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (19 : ZMod 1138369) ^ 162624 = ((31228 : ℕ) : ZMod 1138369) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1138369 - 1) / 3 = 379456 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1138369) (a := 19)
        (e1 := 0) (e2 := 379456) (r1 := 1) (r2 := 568260)
        [true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (19 : ZMod 1138369) ^ 379456 = ((568260 : ℕ) : ZMod 1138369) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1138369 - 1) / 2 = 569184 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1138369) (a := 19)
      (e1 := 0) (e2 := 569184) (r1 := 1) (r2 := 1138368)
      [true, false, false, false, true, false, true, false, true, true, true, true, false, true, true, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (19 : ZMod 1138369) ^ 569184 = ((1138368 : ℕ) : ZMod 1138369) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_1503233 : Nat.Prime 1503233 := by
  refine lucas_primality 1503233 (3 : ZMod 1503233) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1503233) (a := 3)
      (e1 := 0) (e2 := 1503232) (r1 := 1) (r2 := 1)
      [true, false, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1503233 - 1 = 2^12 * 367 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1503233 - 1) / 367 = 4096 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1503233) (a := 3)
        (e1 := 0) (e2 := 4096) (r1 := 1) (r2 := 433427)
        [true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 1503233) ^ 4096 = ((433427 : ℕ) : ZMod 1503233) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1503233 - 1) / 2 = 751616 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1503233) (a := 3)
      (e1 := 0) (e2 := 751616) (r1 := 1) (r2 := 1503232)
      [true, false, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 1503233) ^ 751616 = ((1503232 : ℕ) : ZMod 1503233) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_1655809 : Nat.Prime 1655809 := by
  refine lucas_primality 1655809 (31 : ZMod 1655809) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1655809) (a := 31)
      (e1 := 0) (e2 := 1655808) (r1 := 1) (r2 := 1)
      [true, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1655809 - 1 = 2^10 * 3 * 7^2 * 11 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1655809 - 1) / 11 = 150528 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1655809) (a := 31)
        (e1 := 0) (e2 := 150528) (r1 := 1) (r2 := 662515)
        [true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (31 : ZMod 1655809) ^ 150528 = ((662515 : ℕ) : ZMod 1655809) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1655809 - 1) / 7 = 236544 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1655809) (a := 31)
        (e1 := 0) (e2 := 236544) (r1 := 1) (r2 := 216888)
        [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (31 : ZMod 1655809) ^ 236544 = ((216888 : ℕ) : ZMod 1655809) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1655809 - 1) / 3 = 551936 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1655809) (a := 31)
        (e1 := 0) (e2 := 551936) (r1 := 1) (r2 := 663756)
        [true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (31 : ZMod 1655809) ^ 551936 = ((663756 : ℕ) : ZMod 1655809) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1655809 - 1) / 2 = 827904 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1655809) (a := 31)
      (e1 := 0) (e2 := 827904) (r1 := 1) (r2 := 1655808)
      [true, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (31 : ZMod 1655809) ^ 827904 = ((1655808 : ℕ) : ZMod 1655809) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_7340033 : Nat.Prime 7340033 := by
  refine lucas_primality 7340033 (3 : ZMod 7340033) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 7340033) (a := 3)
      (e1 := 0) (e2 := 3670016) (r1 := 1) (r2 := 7340032)
      [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 7340033) (a := 3)
      (e1 := 3670016) (e2 := 7340032) (r1 := 7340032) (r2 := 1)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 7340033 - 1 = 2^20 * 7 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (7340033 - 1) / 7 = 1048576 by norm_num]
      have proof0 := zmod_pow_chunk (p := 7340033) (a := 3)
        (e1 := 0) (e2 := 1048576) (r1 := 1) (r2 := 2405770)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 7340033) ^ 1048576 = ((2405770 : ℕ) : ZMod 7340033) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (7340033 - 1) / 2 = 3670016 by norm_num]
    have proof0 := zmod_pow_chunk (p := 7340033) (a := 3)
      (e1 := 0) (e2 := 3670016) (r1 := 1) (r2 := 7340032)
      [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 7340033) ^ 3670016 = ((7340032 : ℕ) : ZMod 7340033) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_14155777 : Nat.Prime 14155777 := by
  refine lucas_primality 14155777 (7 : ZMod 14155777) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 14155777) (a := 7)
      (e1 := 0) (e2 := 3538944) (r1 := 1) (r2 := 10897809)
      [true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 14155777) (a := 7)
      (e1 := 3538944) (e2 := 14155776) (r1 := 10897809) (r2 := 1)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 14155777 - 1 = 2^19 * 3^3 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (14155777 - 1) / 3 = 4718592 by norm_num]
      have proof0 := zmod_pow_chunk (p := 14155777) (a := 7)
        (e1 := 0) (e2 := 2359296) (r1 := 1) (r2 := 7335326)
        [true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 14155777) (a := 7)
        (e1 := 2359296) (e2 := 4718592) (r1 := 7335326) (r2 := 7335325)
        [false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 14155777) ^ 4718592 = ((7335325 : ℕ) : ZMod 14155777) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (14155777 - 1) / 2 = 7077888 by norm_num]
    have proof0 := zmod_pow_chunk (p := 14155777) (a := 7)
      (e1 := 0) (e2 := 3538944) (r1 := 1) (r2 := 10897809)
      [true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 14155777) (a := 7)
      (e1 := 3538944) (e2 := 7077888) (r1 := 10897809) (r2 := 14155776)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (7 : ZMod 14155777) ^ 7077888 = ((14155776 : ℕ) : ZMod 14155777) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_39714817 : Nat.Prime 39714817 := by
  refine lucas_primality 39714817 (11 : ZMod 39714817) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 39714817) (a := 11)
      (e1 := 0) (e2 := 2482176) (r1 := 1) (r2 := 11583644)
      [true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 39714817) (a := 11)
      (e1 := 2482176) (e2 := 39714816) (r1 := 11583644) (r2 := 1)
      [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 39714817 - 1 = 2^17 * 3 * 101 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (39714817 - 1) / 101 = 393216 by norm_num]
      have proof0 := zmod_pow_chunk (p := 39714817) (a := 11)
        (e1 := 0) (e2 := 393216) (r1 := 1) (r2 := 27344726)
        [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (11 : ZMod 39714817) ^ 393216 = ((27344726 : ℕ) : ZMod 39714817) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (39714817 - 1) / 3 = 13238272 by norm_num]
      have proof0 := zmod_pow_chunk (p := 39714817) (a := 11)
        (e1 := 0) (e2 := 3309568) (r1 := 1) (r2 := 30581056)
        [true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 39714817) (a := 11)
        (e1 := 3309568) (e2 := 13238272) (r1 := 30581056) (r2 := 9977848)
        [false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (11 : ZMod 39714817) ^ 13238272 = ((9977848 : ℕ) : ZMod 39714817) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (39714817 - 1) / 2 = 19857408 by norm_num]
    have proof0 := zmod_pow_chunk (p := 39714817) (a := 11)
      (e1 := 0) (e2 := 2482176) (r1 := 1) (r2 := 11583644)
      [true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 39714817) (a := 11)
      (e1 := 2482176) (e2 := 19857408) (r1 := 11583644) (r2 := 39714816)
      [false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (11 : ZMod 39714817) ^ 19857408 = ((39714816 : ℕ) : ZMod 39714817) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 167772161) (a := 3)
      (e1 := 0) (e2 := 2621440) (r1 := 1) (r2 := 54112143)
      [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 167772161) (a := 3)
      (e1 := 2621440) (e2 := 167772160) (r1 := 54112143) (r2 := 1)
      [false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 167772161 - 1 = 2^25 * 5 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (167772161 - 1) / 5 = 33554432 by norm_num]
      have proof0 := zmod_pow_chunk (p := 167772161) (a := 3)
        (e1 := 0) (e2 := 2097152) (r1 := 1) (r2 := 95407373)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 167772161) (a := 3)
        (e1 := 2097152) (e2 := 33554432) (r1 := 95407373) (r2 := 124765)
        [false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 167772161) ^ 33554432 = ((124765 : ℕ) : ZMod 167772161) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (167772161 - 1) / 2 = 83886080 by norm_num]
    have proof0 := zmod_pow_chunk (p := 167772161) (a := 3)
      (e1 := 0) (e2 := 2621440) (r1 := 1) (r2 := 54112143)
      [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 167772161) (a := 3)
      (e1 := 2621440) (e2 := 83886080) (r1 := 54112143) (r2 := 167772160)
      [false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 167772161) ^ 83886080 = ((167772160 : ℕ) : ZMod 167772161) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_2483027969 : Nat.Prime 2483027969 := by
  refine lucas_primality 2483027969 (3 : ZMod 2483027969) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2483027969) (a := 3)
      (e1 := 0) (e2 := 2424832) (r1 := 1) (r2 := 282645616)
      [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 2483027969) (a := 3)
      (e1 := 2424832) (e2 := 2483027968) (r1 := 282645616) (r2 := 1)
      [false, false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 2483027969 - 1 = 2^26 * 37 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2483027969 - 1) / 37 = 67108864 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2483027969) (a := 3)
        (e1 := 0) (e2 := 2097152) (r1 := 1) (r2 := 962282705)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 2483027969) (a := 3)
        (e1 := 2097152) (e2 := 67108864) (r1 := 962282705) (r2 := 1569219586)
        [false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 2483027969) ^ 67108864 = ((1569219586 : ℕ) : ZMod 2483027969) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (2483027969 - 1) / 2 = 1241513984 by norm_num]
    have proof0 := zmod_pow_chunk (p := 2483027969) (a := 3)
      (e1 := 0) (e2 := 2424832) (r1 := 1) (r2 := 282645616)
      [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 2483027969) (a := 3)
      (e1 := 2424832) (e2 := 1241513984) (r1 := 282645616) (r2 := 2483027968)
      [false, false, false, false, false, false, false, false, false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 2483027969) ^ 1241513984 = ((2483027968 : ℕ) : ZMod 2483027969) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private def blockedFiveExponents : List ℕ :=
  [6, 8, 10, 12, 16, 20, 22, 26, 32, 34, 52, 64,
    68, 74, 76, 82, 86, 94, 98, 116, 122, 128, 134, 146,
    148, 158, 164, 166, 172, 188, 194, 196, 202, 214, 236, 244,
    254, 256, 262, 266, 278, 292, 302, 308, 322, 326, 356, 362,
    382, 386, 394, 398, 412, 428, 434, 436, 454, 482, 484, 512,
    2048, 8192, 32768, 65536, 131072, 262144, 524288, 8388608, 16777216]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem blocked_five_balance {a e : ℕ} {S : Finset ℕ}
    (hit : ∃ d ∈ blockedFiveExponents, e % (2 * d) = d)
    (prime : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (allowed : ∀ r ∈ S, r % 3 ≠ 2)
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 1 + 5 ^ e → p ∈ S)
    (balance : (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ S, p) : False := by
  obtain ⟨d, hd, residue⟩ := hit
  have advance : ∀ x ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ x + 1 → r ∈ S := by
    intro x hx r rp r2 r5 dvd
    exact ((shifted_prime_support (by norm_num) prime balance hx rp dvd).resolve_left r2).resolve_left r5
  simp only [blockedFiveExponents, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have thirteen := root 13 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 3 (by decide) (by decide +kernel) (by decide +kernel)))
    have sixHundredOne := root 601 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 3 (by decide) (by decide +kernel) (by decide +kernel)))
    have seven := advance 13 thirteen 7 (by norm_num) (by decide) (by decide) (by norm_num)
    have eq := two_shift_suppliers (by norm_num : Nat.Prime 5) prime balance thirteen
      sixHundredOne seven (by norm_num) (by norm_num)
    omega
  · exact follow_chain (p := 17) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 17 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 4 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 41) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 41 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 4 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 390001) (path := [109, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 390001 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 4 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 2593) (path := [1297, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 2593 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 5 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 241) (path := [11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 241 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 5 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 89) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 89 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 5 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 53) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 53 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 5 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 641) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 641 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 6 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1973) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1973 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 6 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 51169) (path := [17]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 51169 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 6 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 769) (path := [11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 769 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 137) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 137 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 9769) (path := [977]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 9769 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 457) (path := [229, 23]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 457 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 193357) (path := [11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 193357 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 173) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 173 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 12409) (path := [17]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 12409 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 197) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 197 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 233) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 233 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 61001) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 61001 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 7 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 257) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 257 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 20369) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 20369 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 293) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 293 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 3257) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 3257 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 317) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 317 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 2953) (path := [211, 53]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 2953 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 4649) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 4649 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 18233) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 18233 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 90617) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 90617 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 25997) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 25997 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 19993) (path := [769, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 19993 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 809) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 809 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 25253) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 25253 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1889) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1889 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 57097) (path := [28549, 571, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 57097 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 18797) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 18797 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 8 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1655809) (path := [47]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1655809 prime_1655809 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1049) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1049 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1597) (path := [17]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1597 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 557) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 557 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1753) (path := [877, 439, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1753 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 7853) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 7853 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 617) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 617 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1289) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1289 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 653) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 653 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 2137) (path := [1069, 107]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 2137 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 154213) (path := [83]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 154213 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1053557) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1053557 prime_1053557 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 773) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 773 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 52009) (path := [743]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 52009 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 797) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 797 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 875089) (path := [87509]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 875089 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 857) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 857 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 32117) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 32117 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 464777) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 464777 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 27241) (path := [53]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 27241 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 28921) (path := [14461, 1033, 11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 28921 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1138369) (path := [113837]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1138369 prime_1138369 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 9 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 19457) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 19457 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 10 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 1503233) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 1503233 prime_1503233 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 12 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 163841) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 163841 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 14 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 65537) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 65537 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 16 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 39714817) (path := [11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 39714817 prime_39714817 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 17 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 786433) (path := [11]) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 786433 (by norm_num) (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 18 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact no_shift_square (r := 13) prime balance
      (root 14155777 prime_14155777 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 19 (by decide) (by decide +kernel) (by decide +kernel)))) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact follow_chain (p := 7340033) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 7340033 prime_7340033 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 20 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 167772161) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 167772161 prime_167772161 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 24 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed
  · exact follow_chain (p := 2483027969) (path := []) (by norm_num [ShiftChain, Nat.dvd_iff_mod_eq_zero])
      (root 2483027969 prime_2483027969 (by decide) (by decide) (five_divides_from_residue residue (five_mod_check 25 (by decide) (by decide +kernel) (by decide +kernel)))) advance allowed

/-- The repeated prime is three. -/
def H1 : Prop :=
    ∀ q e : ℕ, q = 3 → q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) →
      (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

/-- The repeated prime is five and the exponent misses the certified exclusions. -/
def H2 : Prop :=
    ∀ q e : ℕ, q = 5 → (∀ d ∈ blockedFiveExponents, e % (2 * d) ≠ d) → q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) →
      (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro three five q e qp q2 e2 ee not9 mod4 sq
  by_cases q3 : q = 3
  · exact three q e q3 qp q2 e2 ee not9 mod4 sq
  by_cases q5 : q = 5
  · subst q
    by_cases hit : ∃ d ∈ blockedFiveExponents, e % (2 * d) = d
    · refine ⟨0, ?_⟩
      intro a S a5 odd inv seedSq overlap s4 inside prime count modThree seed core balance
      exact (blocked_five_balance hit prime (modThree q3).2 core balance).elim
    · exact five 5 e rfl (fun d hd residue => hit ⟨d, hd, residue⟩) qp q2 e2 ee not9 mod4 sq
  have qLarge : 7 ≤ q := by
    by_contra! small
    have cases : q = 4 ∨ q = 6 := by have := qp.two_le; omega
    rcases cases with rfl | rfl <;> norm_num at qp
  let limit := Finset.Icc 3 ((1 + 2 ^ 6) * (1 + q ^ e))
  refine ⟨limit.card, ?_⟩
  intro a S a5 odd inv seedSq overlap s4 inside prime count modThree seed core balance
  by_cases q11 : q = 11
  · have low : a ≤ 6 := by
      by_contra! high
      exact no_core_balance qLarge high e2 qp prime (modThree q3).1 (modThree q3).2 balance
    apply card_le_card
    intro p hp
    obtain ⟨lower, upper⟩ := mem_Icc.mp (inside (mem_filter.mp hp).1)
    have height : (2 : ℕ) ^ a ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) low
    exact mem_Icc.mpr ⟨lower, upper.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left height 1))⟩
  · have aLarge : 7 ≤ a := by
      by_contra! small
      have aEq : a = 5 := by obtain ⟨k, hk⟩ := odd; omega
      have d : 11 ∣ 1 + 2 ^ a := by norm_num [aEq]
      have member := seed 11 (by norm_num) (by decide) (Ne.symm q11) d
      exact (modThree q3).2 11 member (by decide)
    exact (no_core_balance qLarge aLarge e2 qp prime (modThree q3).1 (modThree q3).2 balance).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
