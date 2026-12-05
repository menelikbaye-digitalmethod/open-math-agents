import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2
import Mathlib

/-!
The special digits and the tail estimate are from drdedge's reduction in PR 92814.
Weight a good base digit by exp(-1) and every other digit by one.
The total weight factors across complete digits. This proves the first step
of the reduction, with the incomplete leading block accounted for exactly.
-/

namespace BinaryBlockEstimate

open Finset Real

private def hits (D : ℕ) (G : Finset ℕ) (h x : ℕ) : ℕ :=
  ((range h).filter fun i => x / D ^ i % D ∈ G).card

private theorem hits_succ (D : ℕ) (G : Finset ℕ) (h x : ℕ) :
    hits D G (h + 1) x = hits D G h (x / D) + if x % D ∈ G then 1 else 0 := by
  simp only [hits, card_filter, sum_range_succ', pow_zero, Nat.div_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem block_sum (D : ℕ) (hd : 0 < D) (N : ℕ) (f g : ℕ → ℝ) :
    ∑ x ∈ range (N * D), f (x / D) * g (x % D) =
      (∑ q ∈ range N, f q) * ∑ r ∈ range D, g r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr']
    rw [Nat.add_comm (N * D) r, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr']
    simp

private theorem digit_sum (D : ℕ) (G : Finset ℕ) (hs : G ⊆ range D) :
    ∑ r ∈ range D, (if r ∈ G then exp (-1) else 1) =
      (D : ℝ) - (1 - exp (-1)) * G.card := by
  have split (r : ℕ) : (if r ∈ G then exp (-1) else 1) =
      1 - (1 - exp (-1)) * (if r ∈ G then (1 : ℝ) else 0) := by
    split_ifs <;> ring
  simp_rw [split]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter,
    inter_eq_right.mpr hs]
  simp

private theorem moment (D : ℕ) (hd : 0 < D) (G : Finset ℕ)
    (hs : G ⊆ range D) (R h : ℕ) :
    ∑ x ∈ range (R * D ^ h), exp (-(hits D G h x : ℝ)) =
      (R : ℝ) * ((D : ℝ) - (1 - exp (-1)) * G.card) ^ h := by
  induction h with
  | zero => simp [hits]
  | succ h ih =>
    have term (x : ℕ) : exp (-(hits D G (h+1) x : ℝ)) =
        exp (-(hits D G h (x / D) : ℝ)) * (if x % D ∈ G then exp (-1) else 1) := by
      rw [hits_succ]
      split_ifs <;> simp [Real.exp_add, neg_add_rev, mul_comm]
    simp_rw [term]
    rw [pow_succ, ← Nat.mul_assoc, block_sum D hd (R * D ^ h) (fun x => exp (-(hits D G h x : ℝ)))
      (fun r => if r ∈ G then exp (-1) else 1), ih, digit_sum D G hs, pow_succ, mul_assoc]

private theorem estimate (k : ℕ) (hk : 4 ≤ k) :
    let b := 2 ^ k
    let good := (range b).image (fun u => (b-1)*(u+1))
    ∀ m : ℕ,
      (((Icc 1 (2^m)).filter (fun x => 4*b*hits (b^2) good (m/(2*k)) (x-1) ≤ m/(2*k))).card : ℝ) ≤
        exp (1/(4*(b:ℝ))) * (2:ℝ)^m * exp (-(1/(8*(b:ℝ)*k))*(m:ℝ)) := by
  let b : ℕ := 2 ^ k
  let D := b ^ 2
  let good := (range b).image (fun u => (b-1)*(u+1))
  have hb : 1 < b := one_lt_pow₀ (by decide) (by omega : k ≠ 0)
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 < D := by dsimp [D]; positivity
  have card_good : good.card = b := by
    apply (card_image_of_injective _ ?_).trans (card_range b)
    intro i j hij
    have := Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega) hij
    omega
  have good_sub : good ⊆ range D := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    have hle : u+1 ≤ b := mem_range.mp hu
    apply mem_range.mpr
    calc
      (b-1)*(u+1) ≤ (b-1)*b := Nat.mul_le_mul_left _ hle
      _ < b*b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = D := (pow_two b).symm
  intro b₀ good₀ m
  let h := m/(2*k)
  let R := 2^(m%(2*k))
  let bad := (Icc 1 (2^m)).filter (fun x => 4*b*hits D good h (x-1) ≤ h)
  change (bad.card : ℝ) ≤ _
  have digits : R * D^h = 2^m := by
    dsimp [R,D,b,h]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_assoc k 2, Nat.mul_comm k 2, Nat.mod_add_div]
  let v : ℝ := 1 - (1-exp (-1)) / b
  have factor : (D:ℝ) - (1-exp (-1)) * good.card = (D:ℝ)*v := by
    rw [card_good]
    dsimp [D,v]
    push_cast
    field_simp
  have moment_real : ∑ x ∈ Icc 1 (2^m), exp (-(hits D good h (x-1) : ℝ)) =
      (2:ℝ)^m * v^h := by
    have interval : Icc 1 (2^m) = Ico 1 (2^m+1) := by ext x; simp
    have summed := moment D hd good good_sub R h
    rw [digits, factor, mul_pow, ← mul_assoc] at summed
    have digitsR : (R:ℝ)*(D:ℝ)^h = (2:ℝ)^m := by exact_mod_cast digits
    rw [digitsR] at summed
    rw [interval, sum_Ico_eq_sum_range]
    simpa [Nat.add_comm 1] using summed
  have bound : (bad.card:ℝ) * exp (-(h:ℝ)/(4*b)) ≤ (2:ℝ)^m * v^h := by
    rw [← moment_real]
    calc
      _ = ∑ _ ∈ bad, exp (-(h:ℝ)/(4*b)) := by simp
      _ ≤ ∑ x ∈ bad, exp (-(hits D good h (x-1) : ℝ)) := by
        apply sum_le_sum
        intro x hx
        have hh := (mem_filter.mp hx).2
        have hhR : 4*(b:ℝ)*(hits D good h (x-1):ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ (show 0 < 4*(b:ℝ) by positivity)).mpr
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have ehalf : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have vpos : 0 ≤ v := by
    dsimp [v]
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have u : (1-exp (-1))/b ≤ 1 := (div_le_iff₀ hbR).mpr (by linarith [exp_pos (-1)])
    linarith
  have vexp : v ≤ exp (-1/(2*(b:ℝ))) := by
    dsimp [v]
    calc
      _ ≤ -1/(2*(b:ℝ)) + 1 := by
        have u : (1/2:ℝ)/b ≤ (1-exp (-1))/b := by gcongr; linarith
        rw [neg_div, ← div_div]
        linarith only [u]
      _ ≤ _ := add_one_le_exp _
  have power : v^h ≤ exp (-(h:ℝ)/(2*b)) := by
    calc
      _ ≤ (exp (-1/(2*(b:ℝ))))^h := pow_le_pow_left₀ vpos vexp h
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have tail : (bad.card:ℝ) ≤ (2:ℝ)^m * exp (-(h:ℝ)/(4*b)) := by
    apply (mul_le_mul_iff_left₀ (exp_pos (-(h:ℝ)/(4*b)))).mp
    calc
      _ ≤ _ := bound
      _ ≤ (2:ℝ)^m * exp (-(h:ℝ)/(2*b)) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring
  have hm : m < (h+1)*(2*k) := by
    have e := Nat.mod_add_div m (2*k)
    have u := Nat.mod_lt m (show 0 < 2*k by omega)
    change m < (m/(2*k)+1)*(2*k)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m/(2*k))]
    omega
  have hmR : (m:ℝ) ≤ ((h:ℝ)+1)*(2*(k:ℝ)) := by exact_mod_cast hm.le
  have ex : -(h:ℝ)/(4*b) ≤ 1/(4*(b:ℝ)) + -(1/(8*(b:ℝ)*k))*(m:ℝ) := by
    field_simp
    nlinarith
  calc
    _ ≤ _ := tail
    _ ≤ (2:ℝ)^m * exp (1/(4*(b:ℝ)) + -(1/(8*(b:ℝ)*k))*(m:ℝ)) := by gcongr
    _ = _ := by rw [exp_add]; ring

end BinaryBlockEstimate

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro k hk
  let b : ℕ := 2^k
  have hb : 0 < (b:ℝ) := by dsimp [b]; positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨Real.exp (1/(4*(b:ℝ))), 1/(8*(b:ℝ)*k), Real.exp_pos _, by positivity, ?_⟩
  intro m _
  exact BinaryBlockEstimate.estimate k hk m
