import OMAStatements.S_arxiv_2611_24563
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient newtonCoefficient)

namespace OMA.R_arxiv_2611_24563_R1

def H1 : Prop :=
  ∀ k j : ℕ, 1 ≤ j → 2 * j ≤ k →
    ∃ F : Polynomial ℚ, F.natDegree ≤ k ∧
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) ∧
      (∀ r : ℕ, r ≤ k → 0 < F.coeff r)

def H2 : Prop :=
  ∀ k j : ℕ, 1 ≤ j → 2 * j ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      ∀ r : ℕ, r + 2 ≤ k →
        ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
          ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2


/-! ### Part 1: Complete unconditional solution of the `j = 0` regime (Bérczi-Fehér Theorem 3.7) -/

lemma poly_prod_coeff_zero {α : Type*} (s : Finset α) (a b : α → ℤ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 0 =
      ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Polynomial.mul_coeff_zero, ih]
    simp

lemma schurCoefficient_zero (k d : ℕ) :
    schurCoefficient k 0 d =
      ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∏ i ∈ I, (i.val : ℤ) := by
  unfold schurCoefficient chernAtOne
  simp only [↓reduceIte, sub_zero, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact poly_prod_coeff_zero I (fun i => (i.val : ℤ)) (fun i => ((d - i.val : ℕ) : ℤ))

lemma univ_fin_map_val (n : ℕ) :
    (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n := by
  ext m
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩

lemma schurCoefficient_zero_eq_range (k d : ℕ) :
    schurCoefficient k 0 d =
      ∑ S ∈ (Finset.range (d + 1)).powersetCard k, ∏ x ∈ S, (x : ℤ) := by
  rw [schurCoefficient_zero, ← univ_fin_map_val (d + 1), Finset.powersetCard_map]
  simp [Finset.prod_map]

lemma schurCoefficient_zero_zero (d : ℕ) :
    schurCoefficient 0 0 d = 1 := by
  simp [schurCoefficient_zero_eq_range]

lemma schurCoefficient_succ_zero_zero (k : ℕ) :
    schurCoefficient (k + 1) 0 0 = 0 := by
  rw [schurCoefficient_zero_eq_range]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hx0 : x = 0 := by
    have := hS.1 hx
    simp at this
    exact this
  exact Finset.prod_eq_zero hx (by simp [hx0])

lemma sum_powersetCard_insert {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) (k : ℕ) (f : ℕ → ℤ) :
    (∑ S ∈ (insert a T).powersetCard (k + 1), ∏ x ∈ S, f x) =
      (∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, f x) +
        f a * ∑ U ∈ T.powersetCard k, ∏ x ∈ U, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not ((insert a T).powersetCard (k + 1)) (fun S => a ∉ S)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, haS⟩
      refine ⟨fun x hx => ?_, hcard⟩
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxT
      · exact False.elim (haS hx)
      · exact hxT
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨Finset.Subset.trans hsub (Finset.subset_insert _ _), hcard⟩,
        fun haS => ha (hsub haS)⟩
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun U _ => insert a U) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have haU : a ∉ U := fun h => ha (hU.1 h)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset_insert a hU.1, by rw [Finset.card_insert_of_notMem haU, hU.2]⟩,
        by simp⟩
    · intro U1 hU1 U2 hU2 heq
      rw [Finset.mem_powersetCard] at hU1 hU2
      have h1 : a ∉ U1 := fun h => ha (hU1.1 h)
      have h2 : a ∉ U2 := fun h => ha (hU2.1 h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hS
      refine ⟨S.erase a, ?_, Finset.insert_erase hS.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp (hS.1.1 (Finset.mem_of_mem_erase hx)) with rfl | hxT
        · exact False.elim ((Finset.ne_of_mem_erase hx) rfl)
        · exact hxT
      · have hcard := Finset.card_erase_of_mem hS.2
        omega
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have haU : a ∉ U := fun h => ha (hU.1 h)
      rw [Finset.prod_insert haU]

lemma schurCoefficient_succ_zero_succ (k d : ℕ) :
    schurCoefficient (k + 1) 0 (d + 1) =
      schurCoefficient (k + 1) 0 d + ((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
  rw [schurCoefficient_zero_eq_range (k + 1) (d + 1),
    schurCoefficient_zero_eq_range (k + 1) d,
    schurCoefficient_zero_eq_range k d,
    Finset.range_add_one]
  exact sum_powersetCard_insert (by simp) k (fun x => (x : ℤ))

lemma alt_choose_diff (f : ℕ → ℤ) (N : ℕ) :
    (∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ (N + 1 - d) * ((N + 1).choose d : ℤ) * f d) =
      ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (f (d + 1) - f d) := by
  have hsub :
      (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (f (d + 1) - f d)) =
        (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * f (d + 1)) +
          ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N + 1 - d) * (N.choose d : ℤ) * f d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hle : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hpow : (-1 : ℤ) ^ (N + 1 - d) = -((-1 : ℤ) ^ (N - d)) := by
      have : N + 1 - d = (N - d) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    ring
  rw [hsub, Finset.sum_range_succ' _ (N + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Finset.sum_range_succ _ N]
  have h1 : (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * ((N + 1).choose (k + 1) : ℤ) * f (k + 1)) =
      (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * f (k + 1)) +
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * (N.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [h1]
  have h2 : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N + 1 - d) * (N.choose d : ℤ) * f d) =
      (-1 : ℤ) ^ (N + 1) * f 0 +
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * (N.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [Finset.sum_range_succ' _ N]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [h2, Finset.sum_range_succ _ N]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
  have hp : (-1 : ℤ) ^ (N + 1) = -((-1 : ℤ) ^ N) := by rw [pow_succ]; ring
  rw [hp]
  ring

lemma choose_mul_sub (n d : ℕ) :
    (n + 1).choose d * (n + 1 - d) = (n + 1) * n.choose d := by
  induction n generalizing d with
  | zero =>
    rcases d with _ | _ | d <;> simp
  | succ n ih =>
    rcases d with _ | d
    · simp
    · rcases lt_or_ge n d with hlt | hge
      · have h1 : (n + 2 - (d + 1)) = 0 := by omega
        have h2 : (n + 1).choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
      · rw [Nat.choose_succ_succ]
        have hsub : n + 2 - (d + 1) = (n + 1 - (d + 1)) + 1 := by omega
        have hsub2 : n + 2 - (d + 1) = n + 1 - d := by omega
        calc ((n + 1).choose d + (n + 1).choose (d + 1)) * (n + 2 - (d + 1))
            = (n + 1).choose d * (n + 1 - d) +
                ((n + 1).choose (d + 1) * (n + 1 - (d + 1)) + (n + 1).choose (d + 1)) := by
              rw [add_mul, hsub2]
              congr 1
              rw [← hsub2, hsub, mul_add, mul_one]
          _ = (n + 1) * n.choose d + ((n + 1) * n.choose (d + 1) + (n + 1).choose (d + 1)) := by
              rw [ih d, ih (d + 1)]
          _ = (n + 1) * (n.choose d + n.choose (d + 1)) + (n + 1).choose (d + 1) := by ring
          _ = (n + 2) * (n + 1).choose (d + 1) := by
              rw [← Nat.choose_succ_succ]
              ring

lemma newton_zero_zero_zero : newtonCoefficient 0 0 0 = 1 := by
  simp [newtonCoefficient, schurCoefficient_zero_zero]

lemma newton_zero_zero_succ (N : ℕ) : newtonCoefficient 0 0 (N + 1) = 0 := by
  unfold newtonCoefficient
  have := alt_choose_diff (fun _ => (1 : ℤ)) N
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
  simpa [schurCoefficient_zero_zero] using this

lemma newton_succ_zero_zero (k : ℕ) : newtonCoefficient (k + 1) 0 0 = 0 := by
  simp [newtonCoefficient, schurCoefficient_succ_zero_zero]

lemma newton_succ_zero_one (k : ℕ) :
    newtonCoefficient (k + 1) 0 1 = newtonCoefficient k 0 0 := by
  unfold newtonCoefficient
  rw [alt_choose_diff (schurCoefficient (k + 1) 0) 0]
  simp [schurCoefficient_succ_zero_succ]

lemma newton_succ_zero_succ_succ (k M : ℕ) :
    newtonCoefficient (k + 1) 0 (M + 2) =
      ((M + 2 : ℕ) : ℤ) * newtonCoefficient k 0 (M + 1) +
        ((M + 1 : ℕ) : ℤ) * newtonCoefficient k 0 M := by
  unfold newtonCoefficient
  rw [alt_choose_diff (schurCoefficient (k + 1) 0) (M + 1)]
  have hstep : ∀ d ∈ Finset.range (M + 2),
      (-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) *
          (schurCoefficient (k + 1) 0 (d + 1) - schurCoefficient (k + 1) 0 d) =
        ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
          ((M + 1 : ℕ) : ℤ) * (if d ≤ M then (-1 : ℤ) ^ (M - d) * (M.choose d : ℤ) * schurCoefficient k 0 d else 0) := by
    intro d hd
    have hd_le : d ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hdiff : schurCoefficient (k + 1) 0 (d + 1) - schurCoefficient (k + 1) 0 d =
        ((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
      rw [schurCoefficient_succ_zero_succ]; ring
    rw [hdiff]
    have hchooseZ : ((M + 1).choose d : ℤ) * ((M + 1 - d : ℕ) : ℤ) =
        ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ) := by
      exact_mod_cast choose_mul_sub M d
    have hcast_sub : ((M + 1 - d : ℕ) : ℤ) = ((M + 1 : ℕ) : ℤ) - (d : ℤ) := by
      exact Int.ofNat_sub hd_le
    have hrel : ((M + 1).choose d : ℤ) * ((d + 1 : ℕ) : ℤ) =
        ((M + 2 : ℕ) : ℤ) * ((M + 1).choose d : ℤ) - ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ) := by
      have hsum : ((M + 1 - d : ℕ) : ℤ) + (d : ℤ) = ((M + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hd_le
      push_cast at hchooseZ hsum ⊢
      nlinarith
    by_cases hdM : d ≤ M
    · simp only [hdM, ↓reduceIte]
      have hpow : (-1 : ℤ) ^ (M + 1 - d) = -((-1 : ℤ) ^ (M - d)) := by
        have : M + 1 - d = (M - d) + 1 := by omega
        rw [this, pow_succ]; ring
      calc (-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * (((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d)
          = (-1 : ℤ) ^ (M + 1 - d) * (((M + 1).choose d : ℤ) * ((d + 1 : ℕ) : ℤ)) * schurCoefficient k 0 d := by ring
        _ = (-1 : ℤ) ^ (M + 1 - d) * (((M + 2 : ℕ) : ℤ) * ((M + 1).choose d : ℤ) -
              ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ)) * schurCoefficient k 0 d := by rw [hrel]
        _ = ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
              ((M + 1 : ℕ) : ℤ) * ((-((-1 : ℤ) ^ (M + 1 - d))) * (M.choose d : ℤ) * schurCoefficient k 0 d) := by ring
        _ = ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
              ((M + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M - d) * (M.choose d : ℤ) * schurCoefficient k 0 d) := by
              rw [hpow]; ring
    · have hd_eq : d = M + 1 := by omega
      subst hd_eq
      simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, mul_zero, add_zero,
        Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_range_succ _ (M + 1)]
  simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdM : d ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp [hdM]

lemma lc_four_point {c : ℕ → ℤ}
    (hnonneg : ∀ n, 0 ≤ c n)
    (hlc : ∀ n, c n * c (n + 2) ≤ (c (n + 1)) ^ 2)
    (hnoiz : ∀ a b d, a < b → b < d → c a ≠ 0 → c d ≠ 0 → c b ≠ 0)
    (n : ℕ) :
    c n * c (n + 3) ≤ c (n + 1) * c (n + 2) := by
  by_cases h1 : c (n + 1) = 0
  · by_cases h0 : c n = 0
    · simp [h1, h0]
    · have h3 : c (n + 3) = 0 := by
        by_contra h3
        exact hnoiz n (n + 1) (n + 3) (by omega) (by omega) h0 h3 h1
      simp [h1, h3]
  · by_cases h2 : c (n + 2) = 0
    · by_cases h0 : c n = 0
      · simp [h2, h0]
      · have h3 : c (n + 3) = 0 := by
          by_contra h3
          exact hnoiz n (n + 2) (n + 3) (by omega) (by omega) h0 h3 h2
        simp [h2, h3]
    · have hp1 : 0 < c (n + 1) := lt_of_le_of_ne (hnonneg (n + 1)) (Ne.symm h1)
      have hp2 : 0 < c (n + 2) := lt_of_le_of_ne (hnonneg (n + 2)) (Ne.symm h2)
      have hpos : 0 < c (n + 1) * c (n + 2) := mul_pos hp1 hp2
      have hprod : (c (n + 1) * c (n + 2)) * (c n * c (n + 3)) ≤
          (c (n + 1) * c (n + 2)) * (c (n + 1) * c (n + 2)) := by
        calc (c (n + 1) * c (n + 2)) * (c n * c (n + 3))
            = (c n * c (n + 2)) * (c (n + 1) * c (n + 3)) := by ring
          _ ≤ (c (n + 1)) ^ 2 * (c (n + 2)) ^ 2 :=
              mul_le_mul (hlc n) (hlc (n + 1))
                (mul_nonneg (hnonneg (n + 1)) (hnonneg (n + 3))) (sq_nonneg _)
          _ = (c (n + 1) * c (n + 2)) * (c (n + 1) * c (n + 2)) := by ring
      exact le_of_mul_le_mul_left hprod hpos

lemma newton_j_zero_props (k : ℕ) :
    let B := newtonCoefficient k 0
    (∀ N : ℕ, 0 ≤ B N) ∧
    (∀ N : ℕ, 0 < B N ↔ (if k = 0 then N = 0 else k ≤ N ∧ N ≤ 2 * k)) ∧
    (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero]
      · simp [newton_zero_zero_succ]
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero]
      · simp [newton_zero_zero_succ]
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero, newton_zero_zero_succ]
      · simp [newton_zero_zero_succ]
  | succ k ih =>
    rcases ih with ⟨hnonneg, hsupp, hlc⟩
    have hnoiz : ∀ a b d, a < b → b < d →
        newtonCoefficient k 0 a ≠ 0 → newtonCoefficient k 0 d ≠ 0 →
          newtonCoefficient k 0 b ≠ 0 := by
      intro a b d hab hbd ha hd hb
      have hpa : 0 < newtonCoefficient k 0 a := lt_of_le_of_ne (hnonneg a) (Ne.symm ha)
      have hpd : 0 < newtonCoefficient k 0 d := lt_of_le_of_ne (hnonneg d) (Ne.symm hd)
      have hpb : ¬ (0 < newtonCoefficient k 0 b) := by simp [hb]
      rw [hsupp] at hpa hpd hpb
      by_cases hk : k = 0
      · simp [hk] at hpa hpd; omega
      · simp [hk] at hpa hpd hpb; omega
    have hnonneg' : ∀ N : ℕ, 0 ≤ newtonCoefficient (k + 1) 0 N := by
      intro N
      rcases N with _ | _ | M
      · simp [newton_succ_zero_zero]
      · rw [newton_succ_zero_one]; exact hnonneg 0
      · rw [newton_succ_zero_succ_succ]
        exact add_nonneg (mul_nonneg (by positivity) (hnonneg (M + 1)))
          (mul_nonneg (by positivity) (hnonneg M))
    have hsupp' : ∀ N : ℕ, 0 < newtonCoefficient (k + 1) 0 N ↔
        (if k + 1 = 0 then N = 0 else k + 1 ≤ N ∧ N ≤ 2 * (k + 1)) := by
      intro N
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rcases N with _ | _ | M
      · simp [newton_succ_zero_zero]
      · rw [newton_succ_zero_one, hsupp 0]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      · rw [newton_succ_zero_succ_succ]
        have hc1 : (0 : ℤ) < ((M + 2 : ℕ) : ℤ) := by positivity
        have hc2 : (0 : ℤ) < ((M + 1 : ℕ) : ℤ) := by positivity
        have hpos_iff : 0 < ((M + 2 : ℕ) : ℤ) * newtonCoefficient k 0 (M + 1) +
            ((M + 1 : ℕ) : ℤ) * newtonCoefficient k 0 M ↔
            0 < newtonCoefficient k 0 (M + 1) ∨ 0 < newtonCoefficient k 0 M := by
          constructor
          · intro h
            by_contra hnot
            rcases not_or.mp hnot with ⟨hn1, hn2⟩
            have hz1 : newtonCoefficient k 0 (M + 1) = 0 := le_antisymm (le_of_not_gt hn1) (hnonneg _)
            have hz2 : newtonCoefficient k 0 M = 0 := le_antisymm (le_of_not_gt hn2) (hnonneg _)
            simp [hz1, hz2] at h
          · rintro (h1 | h2)
            · exact add_pos_of_pos_of_nonneg (mul_pos hc1 h1) (mul_nonneg (le_of_lt hc2) (hnonneg M))
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hc1) (hnonneg (M + 1))) (mul_pos hc2 h2)
        rw [hpos_iff, hsupp (M + 1), hsupp M]
        by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte]; omega
        · simp only [hk, ↓reduceIte]; omega
    refine ⟨hnonneg', hsupp', ?_⟩
    intro N
    rcases N with _ | _ | n
    · simp [newton_succ_zero_zero, sq_nonneg]
    · -- N = 1: B_1 * B_3 <= B_2^2
      rw [newton_succ_zero_one, newton_succ_zero_succ_succ k 0, newton_succ_zero_succ_succ k 1]
      push_cast
      have hc0 := hnonneg 0
      have hc1 := hnonneg 1
      have hc2 := hnonneg 2
      have hlc0 := hlc 0
      nlinarith [mul_nonneg hc0 hc1, sq_nonneg (newtonCoefficient k 0 0),
        sq_nonneg (newtonCoefficient k 0 1)]
    · -- N = n + 2: B_{n+2} * B_{n+4} <= B_{n+3}^2
      rw [newton_succ_zero_succ_succ k n, newton_succ_zero_succ_succ k (n + 1),
        newton_succ_zero_succ_succ k (n + 2)]
      set c0 := newtonCoefficient k 0 n
      set c1 := newtonCoefficient k 0 (n + 1)
      set c2 := newtonCoefficient k 0 (n + 2)
      set c3 := newtonCoefficient k 0 (n + 3)
      have h1 : 0 ≤ c1 ^ 2 - c0 * c2 := sub_nonneg.mpr (hlc n)
      have h2 : 0 ≤ c2 ^ 2 - c1 * c3 := sub_nonneg.mpr (hlc (n + 1))
      have h3 : 0 ≤ c1 * c2 - c0 * c3 :=
        sub_nonneg.mpr (lc_four_point hnonneg hlc hnoiz n)
      have hc1 : 0 ≤ c1 := hnonneg (n + 1)
      have hc2 : 0 ≤ c2 := hnonneg (n + 2)
      have hid : (((n + 3 : ℕ) : ℤ) * c2 + ((n + 2 : ℕ) : ℤ) * c1) ^ 2 -
          (((n + 2 : ℕ) : ℤ) * c1 + ((n + 1 : ℕ) : ℤ) * c0) *
            (((n + 4 : ℕ) : ℤ) * c3 + ((n + 3 : ℕ) : ℤ) * c2) =
          ((n + 2 : ℕ) : ℤ) * ((n + 4 : ℕ) : ℤ) * (c2 ^ 2 - c1 * c3) + c2 ^ 2 +
            ((n + 1 : ℕ) : ℤ) * ((n + 4 : ℕ) : ℤ) * (c1 * c2 - c0 * c3) + 2 * (c1 * c2) +
            ((n + 1 : ℕ) : ℤ) * ((n + 3 : ℕ) : ℤ) * (c1 ^ 2 - c0 * c2) + c1 ^ 2 := by
        push_cast; ring
      have hdiff : 0 ≤ (((n + 3 : ℕ) : ℤ) * c2 + ((n + 2 : ℕ) : ℤ) * c1) ^ 2 -
          (((n + 2 : ℕ) : ℤ) * c1 + ((n + 1 : ℕ) : ℤ) * c0) *
            (((n + 4 : ℕ) : ℤ) * c3 + ((n + 3 : ℕ) : ℤ) * c2) := by
        rw [hid]
        positivity
      linarith

lemma main_j_zero (k : ℕ) :
    let B := newtonCoefficient k 0
    (∀ N : ℕ, 0 ≤ B N) ∧
    (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) ∧
    (∀ a b c : ℕ, a < b → b < c → B a ≠ 0 → B c ≠ 0 → B b ≠ 0) := by
  obtain ⟨hnonneg, hsupp, hlc⟩ := newton_j_zero_props k
  refine ⟨hnonneg, hlc, ?_⟩
  intro a b c hab hbc ha hc hb
  have hpa : 0 < newtonCoefficient k 0 a := lt_of_le_of_ne (hnonneg a) (Ne.symm ha)
  have hpc : 0 < newtonCoefficient k 0 c := lt_of_le_of_ne (hnonneg c) (Ne.symm hc)
  have hpb : ¬ (0 < newtonCoefficient k 0 b) := by simp [hb]
  rw [hsupp] at hpa hpc hpb
  by_cases hk : k = 0
  · simp [hk] at hpa hpc; omega
  · simp [hk] at hpa hpc hpb; omega



lemma int_supp_zero {f : ℤ → ℚ} {L R : ℤ}
    (hnonneg : ∀ i, 0 ≤ f i)
    (hsupp : ∀ i, 0 < f i ↔ L ≤ i ∧ i ≤ R)
    (i : ℤ) (hi : ¬ (L ≤ i ∧ i ≤ R)) : f i = 0 :=
  le_antisymm (le_of_not_gt (mt (hsupp i).mp hi)) (hnonneg i)

lemma int_lc_minor {f : ℤ → ℚ} {L R : ℤ}
    (hnonneg : ∀ i, 0 ≤ f i)
    (hsupp : ∀ i, 0 < f i ↔ L ≤ i ∧ i ≤ R)
    (hlc : ∀ i, f (i - 1) * f (i + 1) ≤ (f i) ^ 2)
    (u v : ℤ) (huv : u ≤ v) :
    f (u - 1) * f (v + 1) ≤ f u * f v := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = u + (d : ℤ) := ⟨(v - u).toNat, by omega⟩
  induction d with
  | zero =>
    simpa [sq] using hlc u
  | succ d ih =>
    have ih' : f (u - 1) * f (u + (d : ℤ) + 1) ≤ f u * f (u + (d : ℤ)) := by
      simpa [add_assoc] using ih (by omega)
    have hstep : f (u + (d : ℤ)) * f (u + (d : ℤ) + 2) ≤ (f (u + (d : ℤ) + 1)) ^ 2 := by
      have := hlc (u + (d : ℤ) + 1)
      ring_nf at this ⊢
      exact this
    have hv_eq : u + ((d + 1 : ℕ) : ℤ) + 1 = u + (d : ℤ) + 2 := by push_cast; ring
    have hv_eq0 : u + ((d + 1 : ℕ) : ℤ) = u + (d : ℤ) + 1 := by push_cast; ring
    rw [hv_eq, hv_eq0]
    by_cases h1 : 0 < f (u + (d : ℤ))
    · by_cases h2 : 0 < f (u + (d : ℤ) + 1)
      · have hpos : 0 < f (u + (d : ℤ)) * f (u + (d : ℤ) + 1) := mul_pos h1 h2
        have hmul : (f (u + (d : ℤ)) * f (u + (d : ℤ) + 1)) * (f (u - 1) * f (u + (d : ℤ) + 2)) ≤
            (f (u + (d : ℤ)) * f (u + (d : ℤ) + 1)) * (f u * f (u + (d : ℤ) + 1)) := by
          calc (f (u + (d : ℤ)) * f (u + (d : ℤ) + 1)) * (f (u - 1) * f (u + (d : ℤ) + 2))
              = (f (u - 1) * f (u + (d : ℤ) + 1)) * (f (u + (d : ℤ)) * f (u + (d : ℤ) + 2)) := by ring
            _ ≤ (f u * f (u + (d : ℤ))) * (f (u + (d : ℤ) + 1)) ^ 2 :=
                mul_le_mul ih' hstep (mul_nonneg (hnonneg _) (hnonneg _))
                  (mul_nonneg (hnonneg _) (hnonneg _))
            _ = (f (u + (d : ℤ)) * f (u + (d : ℤ) + 1)) * (f u * f (u + (d : ℤ) + 1)) := by ring
        exact le_of_mul_le_mul_left hmul hpos
      · have hz2 : f (u + (d : ℤ) + 1) = 0 := le_antisymm (le_of_not_gt h2) (hnonneg _)
        have hns2 : ¬ (L ≤ u + (d : ℤ) + 1 ∧ u + (d : ℤ) + 1 ≤ R) := mt (hsupp _).mpr h2
        have hs1 : L ≤ u + (d : ℤ) ∧ u + (d : ℤ) ≤ R := (hsupp _).mp h1
        have hns3 : ¬ (L ≤ u + (d : ℤ) + 2 ∧ u + (d : ℤ) + 2 ≤ R) := by omega
        rw [int_supp_zero hnonneg hsupp _ hns3, hz2]
        simp
    · have hns1 : ¬ (L ≤ u + (d : ℤ) ∧ u + (d : ℤ) ≤ R) := mt (hsupp _).mpr h1
      by_cases h0 : 0 < f (u - 1)
      · have hs0 : L ≤ u - 1 ∧ u - 1 ≤ R := (hsupp _).mp h0
        have hns3 : ¬ (L ≤ u + (d : ℤ) + 2 ∧ u + (d : ℤ) + 2 ≤ R) := by omega
        rw [int_supp_zero hnonneg hsupp _ hns3]
        simp [mul_nonneg (hnonneg _) (hnonneg _)]
      · rw [le_antisymm (le_of_not_gt h0) (hnonneg _)]
        simp [mul_nonneg (hnonneg _) (hnonneg _)]

lemma int_lc_add_minor {f : ℤ → ℚ} {L R : ℤ}
    (hnonneg : ∀ i, 0 ≤ f i)
    (hsupp : ∀ i, 0 < f i ↔ L ≤ i ∧ i ≤ R)
    (hlc : ∀ i, f (i - 1) * f (i + 1) ≤ (f i) ^ 2)
    (u v : ℤ) (huv : u ≤ v) (d : ℕ) :
    f u * f (v + (d : ℤ)) ≤ f (u + (d : ℤ)) * f v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · push_cast; ring_nf; exact le_rfl
    · have hmin := int_lc_minor hnonneg hsupp hlc (u + (d : ℤ) + 1) (v + (d : ℤ)) (by omega)
      have heq1 : u + (d : ℤ) + 1 - 1 = u + (d : ℤ) := by ring
      have heq2 : u + ((d + 1 : ℕ) : ℤ) = u + (d : ℤ) + 1 := by push_cast; ring
      have heq3 : v + ((d + 1 : ℕ) : ℤ) = v + (d : ℤ) + 1 := by push_cast; ring
      rw [heq1] at hmin
      rw [heq2, heq3]
      by_cases h1 : 0 < f (u + (d : ℤ))
      · by_cases h2 : 0 < f (v + (d : ℤ))
        · have hpos : 0 < f (u + (d : ℤ)) * f (v + (d : ℤ)) := mul_pos h1 h2
          have hmul : (f (u + (d : ℤ)) * f (v + (d : ℤ))) * (f u * f (v + (d : ℤ) + 1)) ≤
              (f (u + (d : ℤ)) * f (v + (d : ℤ))) * (f (u + (d : ℤ) + 1) * f v) := by
            calc (f (u + (d : ℤ)) * f (v + (d : ℤ))) * (f u * f (v + (d : ℤ) + 1))
                = (f u * f (v + (d : ℤ))) * (f (u + (d : ℤ)) * f (v + (d : ℤ) + 1)) := by ring
              _ ≤ (f (u + (d : ℤ)) * f v) * (f (u + (d : ℤ) + 1) * f (v + (d : ℤ))) :=
                  mul_le_mul ih hmin (mul_nonneg (hnonneg _) (hnonneg _))
                    (mul_nonneg (hnonneg _) (hnonneg _))
              _ = (f (u + (d : ℤ)) * f (v + (d : ℤ))) * (f (u + (d : ℤ) + 1) * f v) := by ring
          exact le_of_mul_le_mul_left hmul hpos
        · have hns2 : ¬ (L ≤ v + (d : ℤ) ∧ v + (d : ℤ) ≤ R) := mt (hsupp _).mpr h2
          have hs1 : L ≤ u + (d : ℤ) ∧ u + (d : ℤ) ≤ R := (hsupp _).mp h1
          have hns3 : ¬ (L ≤ v + (d : ℤ) + 1 ∧ v + (d : ℤ) + 1 ≤ R) := by omega
          rw [int_supp_zero hnonneg hsupp _ hns3]
          simp [mul_nonneg (hnonneg _) (hnonneg _)]
      · have hns1 : ¬ (L ≤ u + (d : ℤ) ∧ u + (d : ℤ) ≤ R) := mt (hsupp _).mpr h1
        by_cases h0 : 0 < f u
        · have hs0 : L ≤ u ∧ u ≤ R := (hsupp _).mp h0
          have hns3 : ¬ (L ≤ v + (d : ℤ) + 1 ∧ v + (d : ℤ) + 1 ≤ R) := by omega
          rw [int_supp_zero hnonneg hsupp _ hns3]
          simp [mul_nonneg (hnonneg _) (hnonneg _)]
        · rw [le_antisymm (le_of_not_gt h0) (hnonneg _)]
          simp [mul_nonneg (hnonneg _) (hnonneg _)]

lemma int_lc_conv {x y : ℤ → ℚ} {L₁ R₁ L₂ R₂ : ℤ}
    (hL₁ : L₁ ≤ R₁) (hL₂ : L₂ ≤ R₂)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_supp : ∀ i, 0 < x i ↔ L₁ ≤ i ∧ i ≤ R₁)
    (hx_lc : ∀ i, x (i - 1) * x (i + 1) ≤ (x i) ^ 2)
    (hy_nn : ∀ i, 0 ≤ y i) (hy_supp : ∀ i, 0 < y i ↔ L₂ ≤ i ∧ i ≤ R₂)
    (hy_lc : ∀ i, y (i - 1) * y (i + 1) ≤ (y i) ^ 2) :
    let z : ℤ → ℚ := fun n => ∑ i ∈ Finset.Icc L₁ R₁, x i * y (n - i)
    (∀ n, 0 ≤ z n) ∧
    (∀ n, 0 < z n ↔ L₁ + L₂ ≤ n ∧ n ≤ R₁ + R₂) ∧
    (∀ n, z (n - 1) * z (n + 1) ≤ (z n) ^ 2) := by
  intro z
  have hz_nn : ∀ n, 0 ≤ z n := fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (hy_nn (n - i))
  have hz_supp : ∀ n, 0 < z n ↔ L₁ + L₂ ≤ n ∧ n ≤ R₁ + R₂ := by
    intro n
    constructor
    · intro hpos
      have hne : ∃ i ∈ Finset.Icc L₁ R₁, x i * y (n - i) ≠ 0 := by
        by_contra hall
        push Not at hall
        have := Finset.sum_eq_zero hall
        linarith
      obtain ⟨i, hi, hterm⟩ := hne
      rw [Finset.mem_Icc] at hi
      have hxi : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm (left_ne_zero_of_mul hterm))
      have hyi : 0 < y (n - i) := lt_of_le_of_ne (hy_nn _) (Ne.symm (right_ne_zero_of_mul hterm))
      have hys := (hy_supp (n - i)).mp hyi
      omega
    · rintro ⟨hlo, hhi⟩
      set i₀ := max L₁ (n - R₂)
      have hi₀ : i₀ ∈ Finset.Icc L₁ R₁ := by rw [Finset.mem_Icc]; omega
      have hxi₀ : 0 < x i₀ := (hx_supp i₀).mpr (by omega)
      have hyi₀ : 0 < y (n - i₀) := (hy_supp (n - i₀)).mpr (by omega)
      exact lt_of_lt_of_le (mul_pos hxi₀ hyi₀)
        (Finset.single_le_sum (fun i _ => mul_nonneg (hx_nn i) (hy_nn (n - i))) hi₀)
  refine ⟨hz_nn, hz_supp, ?_⟩
  intro n
  set I := Finset.Icc L₁ (R₁ + 1)
  have hsum1 : ∀ m : ℤ, (∑ i ∈ I, x i * y (m - i)) = z m := by
    intro m
    have hI : I = insert (R₁ + 1) (Finset.Icc L₁ R₁) := by
      ext u; simp only [I, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hxR : x (R₁ + 1) = 0 := int_supp_zero hx_nn hx_supp (R₁ + 1) (by omega)
    simp [hxR, z]
  have hsum2 : ∀ m : ℤ, (∑ i ∈ I, x (i - 1) * y (m - i)) = z (m - 1) := by
    intro m
    have hbij : (∑ i ∈ I, x (i - 1) * y (m - i)) =
        ∑ k ∈ Finset.Icc (L₁ - 1) R₁, x k * y (m - 1 - k) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [I, Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro k hk
        refine ⟨k + 1, ?_, by ring⟩
        simp only [I, Finset.mem_Icc] at hk ⊢; omega
      · intro i _; congr 2; ring
    rw [hbij]
    have hI2 : Finset.Icc (L₁ - 1) R₁ = insert (L₁ - 1) (Finset.Icc L₁ R₁) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI2, Finset.sum_insert (by simp)]
    have hxL : x (L₁ - 1) = 0 := int_supp_zero hx_nn hx_supp (L₁ - 1) (by omega)
    simp [hxL, z]
  have hterm_nn : ∀ i ∈ I, ∀ j ∈ I,
      0 ≤ (x i * x (j - 1) - x (i - 1) * x j) *
        (y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j)) := by
    intro i _ j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : 0 ≤ x i * x (j - 1) - x (i - 1) * x j := by
        have hm := int_lc_minor hx_nn hx_supp hx_lc i (j - 1) (by omega)
        have hb : j - 1 + 1 = j := by ring
        rw [hb] at hm; linarith
      have h2 : 0 ≤ y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j) := by
        have hm := int_lc_minor hy_nn hy_supp hy_lc (n + 1 - j) (n - i) (by omega)
        have ha : n + 1 - j - 1 = n - j := by ring
        have hb : n - i + 1 = n + 1 - i := by ring
        rw [ha, hb] at hm; linarith
      exact mul_nonneg h1 h2
    · ring_nf; exact le_rfl
    · have h1 : x i * x (j - 1) - x (i - 1) * x j ≤ 0 := by
        have hm := int_lc_minor hx_nn hx_supp hx_lc j (i - 1) (by omega)
        have hb : i - 1 + 1 = i := by ring
        rw [hb] at hm; linarith
      have h2 : y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j) ≤ 0 := by
        have hm := int_lc_minor hy_nn hy_supp hy_lc (n + 1 - i) (n - j) (by omega)
        have ha : n + 1 - i - 1 = n - i := by ring
        have hb : n - j + 1 = n + 1 - j := by ring
        rw [ha, hb] at hm; linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hdouble_nn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I,
      (x i * x (j - 1) - x (i - 1) * x j) *
        (y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j)) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hterm_nn i hi j hj
  have hexpand : (∑ i ∈ I, ∑ j ∈ I,
      (x i * x (j - 1) - x (i - 1) * x j) *
        (y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j))) =
      2 * ((z n) ^ 2 - z (n - 1) * z (n + 1)) := by
    have hsplit : ∀ i j : ℤ,
        (x i * x (j - 1) - x (i - 1) * x j) *
          (y (n - i) * y (n + 1 - j) - y (n + 1 - i) * y (n - j)) =
        ((x i * y (n - i)) * (x (j - 1) * y ((n + 1) - j)) -
          (x i * y ((n + 1) - i)) * (x (j - 1) * y (n - j))) +
        ((x (i - 1) * y ((n + 1) - i)) * (x j * y (n - j)) -
          (x (i - 1) * y (n - i)) * (x j * y ((n + 1) - j))) := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
    rw [hsum1 n, hsum2 (n + 1), hsum1 (n + 1), hsum2 n]
    have hn1 : n + 1 - 1 = n := by ring
    rw [hn1]
    ring
  linarith

lemma int_lc_rev {x : ℤ → ℚ} {L R : ℤ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_supp : ∀ i, 0 < x i ↔ L ≤ i ∧ i ≤ R)
    (hx_lc : ∀ i, x (i - 1) * x (i + 1) ≤ (x i) ^ 2) :
    let xr : ℤ → ℚ := fun i => x (-i)
    (∀ i, 0 ≤ xr i) ∧
    (∀ i, 0 < xr i ↔ -R ≤ i ∧ i ≤ -L) ∧
    (∀ i, xr (i - 1) * xr (i + 1) ≤ (xr i) ^ 2) := by
  refine ⟨fun i => hx_nn (-i), fun i => ?_, fun i => ?_⟩
  · rw [hx_supp (-i)]; omega
  · have h := hx_lc (-i)
    have h1 : -(i - 1) = -i + 1 := by ring
    have h2 : -(i + 1) = -i - 1 := by ring
    dsimp only
    rw [h1, h2]
    linarith

lemma coeff_mul_range (P R : Polynomial ℚ) (N : ℕ) :
    (P * R).coeff N = ∑ a ∈ Finset.range (N + 1), P.coeff a * R.coeff (N - a) := by
  rw [Polynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun a _ => (a, N - a)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    simp
    omega
  · intro a₁ _ a₂ _ h
    exact congrArg Prod.fst h
  · intro ab hab
    simp at hab
    refine ⟨ab.1, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · ext <;> omega
  · intro _ _; rfl

lemma poly_mul_seq_eq (P R : Polynomial ℚ) (L₁ R₁ : ℕ)
    (hp_nn : ∀ n, 0 ≤ P.coeff n)
    (hp_supp : ∀ n, 0 < P.coeff n ↔ L₁ ≤ n ∧ n ≤ R₁)
    (i : ℤ) :
    (if 0 ≤ i then (P * R).coeff i.toNat else 0) =
      ∑ u ∈ Finset.Icc (L₁ : ℤ) (R₁ : ℤ),
        (if 0 ≤ u then P.coeff u.toNat else 0) *
          (if 0 ≤ i - u then R.coeff (i - u).toNat else 0) := by
  by_cases hi : 0 ≤ i
  · simp only [hi, ↓reduceIte]
    set N := i.toNat
    have hiN : i = (N : ℤ) := (Int.toNat_of_nonneg hi).symm
    rw [coeff_mul_range]
    have h1 : (∑ a ∈ Finset.range (N + 1), P.coeff a * R.coeff (N - a)) =
        ∑ a ∈ Finset.Icc L₁ (min R₁ N), P.coeff a * R.coeff (N - a) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro a ha hnot
        rw [Finset.mem_range] at ha
        rw [Finset.mem_Icc] at hnot
        have hnp : ¬ (0 < P.coeff a) := by rw [hp_supp]; omega
        rw [le_antisymm (le_of_not_gt hnp) (hp_nn a), zero_mul]
    have h2 : (∑ u ∈ Finset.Icc (L₁ : ℤ) (R₁ : ℤ),
          (if 0 ≤ u then P.coeff u.toNat else 0) *
            (if 0 ≤ i - u then R.coeff (i - u).toNat else 0)) =
        ∑ a ∈ Finset.Icc L₁ R₁,
          P.coeff a * (if a ≤ N then R.coeff (N - a) else 0) := by
      symm
      refine Finset.sum_bij (fun (a : ℕ) _ => (a : ℤ)) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; exact Int.ofNat.inj h
      · intro u hu
        rw [Finset.mem_Icc] at hu
        have hu0 : 0 ≤ u := by omega
        refine ⟨u.toNat, ?_, Int.toNat_of_nonneg hu0⟩
        rw [Finset.mem_Icc]; omega
      · intro a _
        have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
        simp only [ha0, ↓reduceIte, Int.toNat_natCast, hiN]
        by_cases haN : a ≤ N
        · have hsub0 : 0 ≤ (N : ℤ) - (a : ℤ) := by omega
          have hto : ((N : ℤ) - (a : ℤ)).toNat = N - a := by omega
          simp only [haN, hsub0, ↓reduceIte, hto]
        · have hsubneg : ¬ (0 ≤ (N : ℤ) - (a : ℤ)) := by omega
          simp only [haN, hsubneg, ↓reduceIte]
    have h3 : (∑ a ∈ Finset.Icc L₁ R₁, P.coeff a * (if a ≤ N then R.coeff (N - a) else 0)) =
        ∑ a ∈ Finset.Icc L₁ (min R₁ N), P.coeff a * R.coeff (N - a) := by
      have h3a : (∑ a ∈ Finset.Icc L₁ (min R₁ N), P.coeff a * R.coeff (N - a)) =
          ∑ a ∈ Finset.Icc L₁ (min R₁ N), P.coeff a * (if a ≤ N then R.coeff (N - a) else 0) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Icc] at ha
        have haN : a ≤ N := by omega
        simp [haN]
      rw [h3a]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a ha hnot
        rw [Finset.mem_Icc] at ha hnot
        have haN : ¬ (a ≤ N) := by omega
        simp [haN]
    rw [h1, h2, h3]
  · simp only [hi, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_Icc] at hu
    have hneg : ¬ (0 ≤ i - u) := by omega
    simp only [hneg, ↓reduceIte, mul_zero]

lemma qpoly_coeff (k r : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n).coeff r =
      if 1 ≤ r ∧ r ≤ k then 1 / (r.factorial : ℚ) else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr; simp [Ne.symm hbr]
    · intro hr; exfalso; exact hr (Finset.mem_Icc.mpr h)
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have hbr : r ≠ b := by rintro rfl; exact h hb
    simp [hbr]

lemma qpoly_pow_props (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    let Q : Polynomial ℚ :=
      ∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n
    (∀ r : ℕ, 0 ≤ (Q ^ m).coeff r) ∧
    (∀ r : ℕ, 0 < (Q ^ m).coeff r ↔ m ≤ r ∧ r ≤ m * k) ∧
    (∀ i : ℤ,
      (if 0 ≤ i - 1 then (Q ^ m).coeff (i - 1).toNat else 0) *
        (if 0 ≤ i + 1 then (Q ^ m).coeff (i + 1).toNat else 0) ≤
      (if 0 ≤ i then (Q ^ m).coeff i.toNat else 0) ^ 2) := by
  intro Q
  have hQ_nn : ∀ r : ℕ, 0 ≤ Q.coeff r := by
    intro r; rw [qpoly_coeff]; split_ifs <;> positivity
  have hQ_supp : ∀ r : ℕ, 0 < Q.coeff r ↔ 1 ≤ r ∧ r ≤ k := by
    intro r; rw [qpoly_coeff]
    split_ifs with h
    · simp [h, Nat.factorial_pos]
    · simp [h]
  have hQ_lc : ∀ i : ℤ,
      (if 0 ≤ i - 1 then Q.coeff (i - 1).toNat else 0) *
        (if 0 ≤ i + 1 then Q.coeff (i + 1).toNat else 0) ≤
      (if 0 ≤ i then Q.coeff i.toNat else 0) ^ 2 := by
    intro i
    by_cases hlo : 2 ≤ i
    · by_cases hhi : i + 1 ≤ (k : ℤ)
      · set n := (i - 1).toNat
        have hn1 : 1 ≤ n := by omega
        have hn_k : n + 2 ≤ k := by omega
        have hi0 : 0 ≤ i - 1 := by omega
        have hi1 : 0 ≤ i := by omega
        have hi2 : 0 ≤ i + 1 := by omega
        have hto1 : i.toNat = n + 1 := by omega
        have hto2 : (i + 1).toNat = n + 2 := by omega
        simp only [hi0, hi1, hi2, ↓reduceIte, hto1, hto2]
        have hc0 : Q.coeff n = 1 / (n.factorial : ℚ) := by
          rw [qpoly_coeff]; simp [show 1 ≤ n ∧ n ≤ k by omega]
        have hc1 : Q.coeff (n + 1) = 1 / ((n + 1).factorial : ℚ) := by
          rw [qpoly_coeff]; simp [show 1 ≤ n + 1 ∧ n + 1 ≤ k by omega]
        have hc2 : Q.coeff (n + 2) = 1 / ((n + 2).factorial : ℚ) := by
          rw [qpoly_coeff]; simp [show 1 ≤ n + 2 ∧ n + 2 ≤ k by omega]
        rw [hc0, hc1, hc2, div_mul_div_comm, one_mul, sq, div_mul_div_comm, one_mul]
        have hf0 : (0 : ℚ) < (n.factorial : ℚ) := by positivity
        have hf1 : (0 : ℚ) < ((n + 1).factorial : ℚ) := by positivity
        have hf2 : (0 : ℚ) < ((n + 2).factorial : ℚ) := by positivity
        rw [div_le_div_iff₀ (mul_pos hf0 hf2) (mul_pos hf1 hf1)]
        simp only [one_mul, Nat.factorial_succ]
        push_cast
        have hprod : (0 : ℚ) ≤ (n.factorial : ℚ) * (((n + 1 : ℚ)) * (n.factorial : ℚ)) := by positivity
        nlinarith
      · have hi2_zero : (if 0 ≤ i + 1 then Q.coeff (i + 1).toNat else 0) = 0 := by
          have hi2 : 0 ≤ i + 1 := by omega
          simp only [hi2, ↓reduceIte]
          rw [qpoly_coeff]
          have hnot : ¬ (1 ≤ (i + 1).toNat ∧ (i + 1).toNat ≤ k) := by omega
          simp only [hnot, ↓reduceIte]
        rw [hi2_zero, mul_zero]; exact sq_nonneg _
    · have hi0_zero : (if 0 ≤ i - 1 then Q.coeff (i - 1).toNat else 0) = 0 := by
        by_cases h0 : 0 ≤ i - 1
        · simp only [h0, ↓reduceIte]
          rw [qpoly_coeff]
          have hnot : ¬ (1 ≤ (i - 1).toNat ∧ (i - 1).toNat ≤ k) := by omega
          simp only [hnot, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
      rw [hi0_zero, zero_mul]; exact sq_nonneg _
  induction m with
  | zero =>
    simp only [pow_zero, zero_mul, Polynomial.coeff_one]
    refine ⟨fun r => by split_ifs <;> norm_num,
      fun r => by split_ifs with h <;> [simp [h]; simp [h]], ?_⟩
    intro i
    have hzero : (if 0 ≤ i - 1 then (if (i - 1).toNat = 0 then (1 : ℚ) else 0) else 0) *
        (if 0 ≤ i + 1 then (if (i + 1).toNat = 0 then (1 : ℚ) else 0) else 0) = 0 := by
      by_cases h0 : 0 ≤ i - 1
      · have h2 : 0 ≤ i + 1 := by omega
        have hne : (i + 1).toNat ≠ 0 := by omega
        simp only [h0, h2, hne, ↓reduceIte, mul_zero]
      · simp only [h0, ↓reduceIte, zero_mul]
    rw [hzero]; exact sq_nonneg _
  | succ m ih =>
    rcases ih with ⟨hm_nn, hm_supp, hm_lc⟩
    have hpow : Q ^ (m + 1) = Q * Q ^ m := pow_succ' Q m
    rw [hpow]
    set x : ℤ → ℚ := fun i => if 0 ≤ i then Q.coeff i.toNat else 0
    set y : ℤ → ℚ := fun i => if 0 ≤ i then (Q ^ m).coeff i.toNat else 0
    have hx_suppZ : ∀ i : ℤ, 0 < x i ↔ (1 : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by
      intro i; dsimp [x]
      by_cases hi : 0 ≤ i
      · simp only [hi, ↓reduceIte, hQ_supp]; omega
      · simp only [hi, ↓reduceIte, lt_irrefl, false_iff]; omega
    have hy_suppZ : ∀ i : ℤ, 0 < y i ↔ (m : ℤ) ≤ i ∧ i ≤ ((m * k : ℕ) : ℤ) := by
      intro i; dsimp [y]
      by_cases hi : 0 ≤ i
      · simp only [hi, ↓reduceIte, hm_supp]; omega
      · simp only [hi, ↓reduceIte, lt_irrefl, false_iff]; omega
    have hx_nnZ : ∀ i : ℤ, 0 ≤ x i := fun i => by dsimp [x]; split_ifs <;> [exact hQ_nn _; norm_num]
    have hy_nnZ : ∀ i : ℤ, 0 ≤ y i := fun i => by dsimp [y]; split_ifs <;> [exact hm_nn _; norm_num]
    obtain ⟨hz_nn, hz_supp, hz_lc⟩ := int_lc_conv
      (show (1 : ℤ) ≤ (k : ℤ) by omega)
      (show (m : ℤ) ≤ ((m * k : ℕ) : ℤ) by have : m ≤ m * k := Nat.le_mul_of_pos_right m hk; omega)
      hx_nnZ hx_suppZ hQ_lc hy_nnZ hy_suppZ hm_lc
    have hseq : ∀ i : ℤ,
        (if 0 ≤ i then (Q * Q ^ m).coeff i.toNat else 0) =
          ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ), x u * y (i - u) :=
      poly_mul_seq_eq Q (Q ^ m) 1 k hQ_nn hQ_supp
    dsimp only at hz_nn hz_supp hz_lc
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have := hz_nn (r : ℤ)
      rw [← hseq (r : ℤ)] at this
      simpa using this
    · intro r
      have := hz_supp (r : ℤ)
      rw [← hseq (r : ℤ)] at this
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at this
      rw [this]
      have hmk : (k : ℤ) + ((m * k : ℕ) : ℤ) = (((m + 1) * k : ℕ) : ℤ) := by
        push_cast; ring
      omega
    · intro i
      have := hz_lc i
      rw [← hseq (i - 1), ← hseq (i + 1), ← hseq i] at this
      exact this

lemma sum_Icc_mul_conv (k : ℕ) (f : ℕ → ℚ) (hf : ∀ n, k < n → f n = 0) (R : Polynomial ℚ) :
    let Q : Polynomial ℚ :=
      ∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n
    (∑ n ∈ Finset.range (k + 1), f n * (Q * R).coeff n) =
      ∑ r ∈ Finset.Icc 1 k, Q.coeff r * (∑ m ∈ Finset.range (k + 1), f (r + m) * R.coeff m) := by
  intro Q
  have hQ0 : Q.coeff 0 = 0 := by rw [qpoly_coeff]; simp
  have hlhs : (∑ n ∈ Finset.range (k + 1), f n * (Q * R).coeff n) =
      ∑ n ∈ Finset.range (k + 1), ∑ r ∈ Finset.Icc 1 k,
        (if r ≤ n then Q.coeff r * f n * R.coeff (n - r) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [coeff_mul_range, Finset.mul_sum]
    have h1 : (∑ r ∈ Finset.range (n + 1), f n * (Q.coeff r * R.coeff (n - r))) =
        ∑ r ∈ Finset.Icc 1 n, Q.coeff r * f n * R.coeff (n - r) := by
      rcases n with _ | n'
      · simp [hQ0]
      · rw [Finset.sum_range_succ' _ (n' + 1)]
        simp only [hQ0, zero_mul, mul_zero, add_zero]
        refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
        · intro a₁ _ a₂ _ h; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          refine ⟨r - 1, ?_, by omega⟩
          rw [Finset.mem_range]; omega
        · intro a _; ring
    have h2 : (∑ r ∈ Finset.Icc 1 k, (if r ≤ n then Q.coeff r * f n * R.coeff (n - r) else 0)) =
        ∑ r ∈ Finset.Icc 1 n, Q.coeff r * f n * R.coeff (n - r) := by
      have h2a : (∑ r ∈ Finset.Icc 1 n, Q.coeff r * f n * R.coeff (n - r)) =
          ∑ r ∈ Finset.Icc 1 n, (if r ≤ n then Q.coeff r * f n * R.coeff (n - r) else 0) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr; simp [hr.2]
      rw [h2a]; symm
      refine Finset.sum_subset ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r hr hnot; rw [Finset.mem_Icc] at hr hnot
        have : ¬ (r ≤ n) := by omega
        simp [this]
    rw [h1, h2]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  rw [Finset.mul_sum]
  have ha : (∑ n ∈ Finset.range (k + 1), (if r ≤ n then Q.coeff r * f n * R.coeff (n - r) else 0)) =
      ∑ n ∈ Finset.Icc r k, Q.coeff r * f n * R.coeff (n - r) := by
    have ha1 : (∑ n ∈ Finset.Icc r k, Q.coeff r * f n * R.coeff (n - r)) =
        ∑ n ∈ Finset.Icc r k, (if r ≤ n then Q.coeff r * f n * R.coeff (n - r) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn; simp [hn.1]
    rw [ha1]; symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n hn hnot; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc] at hnot
      have : ¬ (r ≤ n) := by omega
      simp [this]
  have hb : (∑ m ∈ Finset.range (k + 1), Q.coeff r * (f (r + m) * R.coeff m)) =
      ∑ m ∈ Finset.range (k - r + 1), Q.coeff r * f (r + m) * R.coeff m := by
    symm
    refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m hm hnot; rw [Finset.mem_range] at hm hnot
      rw [hf (r + m) (by omega)]; ring
  rw [ha, hb]
  symm
  refine Finset.sum_bij (fun m _ => r + m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; omega
  · intro n hn; rw [Finset.mem_Icc] at hn
    refine ⟨n - r, ?_, by omega⟩
    rw [Finset.mem_range]; omega
  · intro m _; simp

lemma foldes_major_b (k : ℕ) (hk : 2 ≤ k) (F : Polynomial ℚ)
    (hpos : ∀ r : ℕ, r ≤ k → 0 < F.coeff r)
    (hlc : ∀ r : ℕ, r + 2 ≤ k →
      ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
        ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2) :
    let Q : Polynomial ℚ :=
      ∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n
    let b : ℕ → ℚ := fun m =>
      ∑ n ∈ Finset.range (k + 1), ((n.factorial : ℚ) * F.coeff n) * (Q ^ m).coeff n
    (∀ m : ℕ, 0 ≤ b m) ∧
    (∀ m : ℕ, 0 < b m ↔ m ≤ k) ∧
    (∀ m : ℕ, 1 ≤ m → b (m - 1) * b (m + 1) ≤ (b m) ^ 2) := by
  intro Q b
  have hk1 : 1 ≤ k := by omega
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := by
    intro m
    obtain ⟨hq_nn, _, _⟩ := qpoly_pow_props k hk1 m
    refine Finset.sum_nonneg fun n hn => ?_
    rw [Finset.mem_range] at hn
    exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt (hpos n (by omega)))) (hq_nn n)
  have hb_supp : ∀ m : ℕ, 0 < b m ↔ m ≤ k := by
    intro m
    obtain ⟨hq_nn, hq_supp, _⟩ := qpoly_pow_props k hk1 m
    constructor
    · intro hm_pos
      by_contra hmk
      have hzero : b m = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        have hnp : ¬ (0 < (Q ^ m).coeff n) := by rw [hq_supp]; omega
        rw [le_antisymm (le_of_not_gt hnp) (hq_nn n), mul_zero]
      linarith
    · intro hmk
      have hm_mem : m ∈ Finset.range (k + 1) := by rw [Finset.mem_range]; omega
      have hterm : 0 < ((m.factorial : ℚ) * F.coeff m) * (Q ^ m).coeff m := by
        refine mul_pos (mul_pos (by positivity) (hpos m hmk)) ?_
        rw [hq_supp]
        exact ⟨le_rfl, Nat.le_mul_of_pos_right m hk1⟩
      have hle_sum : ((m.factorial : ℚ) * F.coeff m) * (Q ^ m).coeff m ≤
          ∑ n ∈ Finset.range (k + 1), ((n.factorial : ℚ) * F.coeff n) * (Q ^ m).coeff n := by
        refine Finset.single_le_sum (f := fun n => ((n.factorial : ℚ) * F.coeff n) * (Q ^ m).coeff n) ?_ hm_mem
        intro n hn
        rw [Finset.mem_range] at hn
        have hn_pos : (0 : ℚ) ≤ (n.factorial : ℚ) := by positivity
        exact mul_nonneg (mul_nonneg hn_pos (le_of_lt (hpos n (by omega)))) (hq_nn n)
      exact lt_of_lt_of_le hterm hle_sum
  refine ⟨hb_nn, hb_supp, ?_⟩
  intro m hm1
  by_cases hmk : m ≤ k
  · set p := m - 1
    have hmp : m = p + 1 := by omega
    rw [hmp, show p + 1 + 1 = p + 2 by omega]
    set a : ℤ → ℚ := fun i =>
      if 0 ≤ i ∧ i ≤ (k : ℤ) then (i.toNat.factorial : ℚ) * F.coeff i.toNat else 0
    have ha_nn : ∀ i : ℤ, 0 ≤ a i := by
      intro i; dsimp [a]
      split_ifs with h
      · have hfp : (0 : ℚ) ≤ (i.toNat.factorial : ℚ) := by positivity
        exact mul_nonneg hfp (le_of_lt (hpos i.toNat (by omega)))
      · norm_num
    have ha_supp : ∀ i : ℤ, 0 < a i ↔ (0 : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by
      intro i; dsimp [a]
      split_ifs with h
      · have hfp : (0 : ℚ) < (i.toNat.factorial : ℚ) * F.coeff i.toNat :=
          mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hpos i.toNat (by omega))
        simp [h, hfp]
      · simp [h]
    have ha_lc : ∀ i : ℤ, a (i - 1) * a (i + 1) ≤ (a i) ^ 2 := by
      intro i
      by_cases hlo : 1 ≤ i
      · by_cases hhi : i + 1 ≤ (k : ℤ)
        · set r := (i - 1).toNat
          have hrk : r + 2 ≤ k := by omega
          have h0 : 0 ≤ i - 1 ∧ i - 1 ≤ (k : ℤ) := by omega
          have h1 : 0 ≤ i ∧ i ≤ (k : ℤ) := by omega
          have h2 : 0 ≤ i + 1 ∧ i + 1 ≤ (k : ℤ) := by omega
          have ht0 : (i - 1).toNat = r := rfl
          have ht1 : i.toNat = r + 1 := by omega
          have ht2 : (i + 1).toNat = r + 2 := by omega
          dsimp [a]
          simp only [h0, h1, h2, and_self, ↓reduceIte, ht0, ht1, ht2]
          have hstep := hlc r hrk
          simp only [Nat.factorial_succ]
          push_cast at hstep ⊢
          have hfpos : (0 : ℚ) ≤ (r.factorial : ℚ) * (((r : ℚ) + 1) * (r.factorial : ℚ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hstep hfpos
          nlinarith
        · have hz : a (i + 1) = 0 := by
            have hnot : ¬(0 ≤ i + 1 ∧ i + 1 ≤ (k : ℤ)) := by omega
            dsimp [a]; simp only [hnot, ↓reduceIte]
          rw [hz, mul_zero]; exact sq_nonneg _
      · have hz : a (i - 1) = 0 := by
          have hnot : ¬(0 ≤ i - 1 ∧ i - 1 ≤ (k : ℤ)) := by omega
          dsimp [a]; simp only [hnot, ↓reduceIte]
        rw [hz, zero_mul]; exact sq_nonneg _
    obtain ⟨hqp_nn, hqp_supp, hqp_lc⟩ := qpoly_pow_props k hk1 p
    set yp : ℤ → ℚ := fun i => if 0 ≤ i then (Q ^ p).coeff i.toNat else 0
    have hyp_nn : ∀ i : ℤ, 0 ≤ yp i := fun i => by dsimp [yp]; split_ifs <;> [exact hqp_nn _; norm_num]
    have hyp_supp : ∀ i : ℤ, 0 < yp i ↔ (p : ℤ) ≤ i ∧ i ≤ ((p * k : ℕ) : ℤ) := by
      intro i; dsimp [yp]
      set pk := p * k
      by_cases hi : 0 ≤ i
      · simp only [hi, ↓reduceIte]
        rw [hqp_supp i.toNat]
        change (p ≤ i.toNat ∧ i.toNat ≤ pk) ↔ (p : ℤ) ≤ i ∧ i ≤ (pk : ℤ)
        omega
      · simp only [hi, ↓reduceIte, lt_irrefl, false_iff]; omega
    obtain ⟨hyr_nn, hyr_supp, hyr_lc⟩ := int_lc_rev hyp_nn hyp_supp hqp_lc
    have hpk_le : -(((p * k : ℕ) : ℤ)) ≤ -(p : ℤ) := by
      have : p ≤ p * k := Nat.le_mul_of_pos_right p hk1; omega
    obtain ⟨hA_nn, hA_supp, hA_lc⟩ := int_lc_conv hpk_le (show (0 : ℤ) ≤ (k : ℤ) by omega)
      hyr_nn hyr_supp hyr_lc ha_nn ha_supp ha_lc
    set A : ℤ → ℚ := fun i =>
      ∑ u ∈ Finset.Icc (-(((p * k : ℕ) : ℤ))) (-(p : ℤ)), yp (-u) * a (i - u)
    set af : ℕ → ℚ := fun n => if n ≤ k then (n.factorial : ℚ) * F.coeff n else 0
    have haf_zero : ∀ n, k < n → af n = 0 := fun n hn => by dsimp [af]; simp [show ¬(n ≤ k) by omega]
    have hA_nat : ∀ i : ℕ, A (i : ℤ) = ∑ n ∈ Finset.range (k + 1), af (i + n) * (Q ^ p).coeff n := by
      intro i
      have h1 : A (i : ℤ) = ∑ n ∈ Finset.Icc p (p * k), (Q ^ p).coeff n * af (i + n) := by
        dsimp [A]
        symm
        refine Finset.sum_bij (fun (n : ℕ) _ => -(n : ℤ)) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro n₁ _ n₂ _ h; omega
        · intro u hu; rw [Finset.mem_Icc] at hu
          have hu0 : 0 ≤ -u := by omega
          refine ⟨(-u).toNat, ?_, by omega⟩
          rw [Finset.mem_Icc]; omega
        · intro n _
          have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
          have hin : (i : ℤ) - -(n : ℤ) = ((i + n : ℕ) : ℤ) := by push_cast; ring
          have hin0 : (0 : ℤ) ≤ ((i + n : ℕ) : ℤ) := Nat.cast_nonneg _
          dsimp [yp, a, af]
          rw [neg_neg, hin]
          simp only [hn0, hin0, true_and, ↓reduceIte, Int.toNat_natCast]
          have : (((i + n : ℕ) : ℤ) ≤ (k : ℤ)) ↔ i + n ≤ k := by omega
          simp only [this]
      have h2 : (∑ n ∈ Finset.Icc p (p * k), (Q ^ p).coeff n * af (i + n)) =
          ∑ n ∈ Finset.Icc p (min (p * k) k), af (i + n) * (Q ^ p).coeff n := by
        symm
        refine (Finset.sum_congr rfl fun n _ => mul_comm _ _).trans (Finset.sum_subset ?_ ?_)
        · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro n hn hnot; rw [Finset.mem_Icc] at hn hnot
          rw [haf_zero (i + n) (by omega), mul_zero]
      have h3 : (∑ n ∈ Finset.range (k + 1), af (i + n) * (Q ^ p).coeff n) =
          ∑ n ∈ Finset.Icc p (min (p * k) k), af (i + n) * (Q ^ p).coeff n := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · intro n hn hnot; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc] at hnot
          have hnp : ¬ (0 < (Q ^ p).coeff n) := by rw [hqp_supp]; omega
          rw [le_antisymm (le_of_not_gt hnp) (hqp_nn n), mul_zero]
      rw [h1, h2, h3]
    have hb_eq_af : ∀ r : ℕ, b r = ∑ n ∈ Finset.range (k + 1), af n * (Q ^ r).coeff n := by
      intro r
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      dsimp [af]; simp [show n ≤ k by omega]
    have hbp : b p = A 0 := by
      rw [hb_eq_af p, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hA_nat 0]
      simp
    have hbp1 : b (p + 1) = ∑ r ∈ Finset.Icc 1 k, Q.coeff r * A (r : ℤ) := by
      rw [hb_eq_af (p + 1), pow_succ' Q p, sum_Icc_mul_conv k af haf_zero (Q ^ p)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hA_nat r]
    have hbp2 : b (p + 2) =
        ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 k,
          Q.coeff r * Q.coeff s * A ((r + s : ℕ) : ℤ) := by
      rw [hb_eq_af (p + 2), show p + 2 = 1 + (p + 1) by omega, pow_add Q 1 (p + 1), pow_one,
        sum_Icc_mul_conv k af haf_zero (Q ^ (p + 1))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have haf_r : ∀ n, k < n → af (r + n) = 0 := fun n hn => haf_zero (r + n) (by omega)
      rw [pow_succ' Q p, sum_Icc_mul_conv k (fun n => af (r + n)) haf_r (Q ^ p), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hArs : A ((r + s : ℕ) : ℤ) = ∑ m ∈ Finset.range (k + 1), af (r + (s + m)) * (Q ^ p).coeff m := by
        rw [hA_nat (r + s)]
        refine Finset.sum_congr rfl fun m _ => by rw [Nat.add_assoc]
      rw [← hArs]; ring
    rw [hbp, hbp1, hbp2, Finset.mul_sum]
    have hsq : (∑ r ∈ Finset.Icc 1 k, Q.coeff r * A (r : ℤ)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 k, ∑ s ∈ Finset.Icc 1 k,
          Q.coeff r * Q.coeff s * (A (r : ℤ) * A (s : ℤ)) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hsq]
    obtain ⟨hQ1_nn, _, _⟩ := qpoly_pow_props k hk1 1
    simp only [pow_one] at hQ1_nn
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hmin := int_lc_add_minor hA_nn hA_supp hA_lc
      0 (r : ℤ) (Nat.cast_nonneg r) s
    simp only [zero_add] at hmin
    have hrs : (r : ℤ) + (s : ℤ) = ((r + s : ℕ) : ℤ) := by push_cast; ring
    rw [hrs] at hmin
    have hq_nn : 0 ≤ Q.coeff r * Q.coeff s := mul_nonneg (hQ1_nn r) (hQ1_nn s)
    calc A 0 * (Q.coeff r * Q.coeff s * A ((r + s : ℕ) : ℤ))
        = Q.coeff r * Q.coeff s * (A 0 * A ((r + s : ℕ) : ℤ)) := by ring
      _ ≤ Q.coeff r * Q.coeff s * (A (s : ℤ) * A (r : ℤ)) :=
          mul_le_mul_of_nonneg_left hmin hq_nn
      _ = Q.coeff r * Q.coeff s * (A (r : ℤ) * A (s : ℤ)) := by ring
  · have hnp : ¬ (0 < b (m + 1)) := by rw [hb_supp]; omega
    rw [le_antisymm (le_of_not_gt hnp) (hb_nn (m + 1)), mul_zero]
    exact sq_nonneg _

lemma poly_mul_natCast_coeff (P : Polynomial ℚ) (c n : ℕ) :
    (P * (c : Polynomial ℚ)).coeff n = P.coeff n * (c : ℚ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    push_cast
    rw [mul_add, mul_one, Polynomial.coeff_add, ih]
    ring

lemma trunc_exp_eval (k : ℕ) (hk : 1 ≤ k) (F : Polynomial ℚ) (hdeg : F.natDegree ≤ k) (s : ℕ) :
    let Q : Polynomial ℚ :=
      ∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n
    let b : ℕ → ℚ := fun m =>
      ∑ n ∈ Finset.range (k + 1), ((n.factorial : ℚ) * F.coeff n) * (Q ^ m).coeff n
    F.eval (s : ℚ) = ∑ m ∈ Finset.range (k + 1), b m * (s.choose m : ℚ) := by
  intro Q b
  set E : Polynomial ℚ := Q + 1
  have hE_coeff : ∀ n : ℕ, n ≤ k → E.coeff n = 1 / (n.factorial : ℚ) := by
    intro n hn
    dsimp [E]
    rw [Polynomial.coeff_add, qpoly_coeff, Polynomial.coeff_one]
    rcases n with _ | n'
    · simp
    · simp [show 1 ≤ n' + 1 ∧ n' + 1 ≤ k by omega]
  have hE_pow : ∀ u : ℕ, ∀ n : ℕ, n ≤ k → (E ^ u).coeff n = ((u : ℚ) ^ n) / (n.factorial : ℚ) := by
    intro u
    induction u with
    | zero =>
      intro n _
      rw [pow_zero, Polynomial.coeff_one]
      rcases n with _ | n' <;> simp
    | succ u ih =>
      intro n hn
      rw [pow_succ, coeff_mul_range]
      have hterms : ∀ a ∈ Finset.range (n + 1),
          (E ^ u).coeff a * E.coeff (n - a) =
            ((u : ℚ) ^ a * (1 : ℚ) ^ (n - a) * (n.choose a : ℚ)) / (n.factorial : ℚ) := by
        intro a ha
        rw [Finset.mem_range] at ha
        rw [ih a (by omega), hE_coeff (n - a) (by omega), one_pow, mul_one]
        have hch : (n.choose a : ℚ) * (a.factorial : ℚ) * ((n - a).factorial : ℚ) = (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
        have ha_ne : (a.factorial : ℚ) ≠ 0 := by positivity
        have hna_ne : ((n - a).factorial : ℚ) ≠ 0 := by positivity
        have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
        rw [div_mul_div_comm, mul_one, div_eq_div_iff (mul_ne_zero ha_ne hna_ne) hn_ne]
        linear_combination (u : ℚ) ^ a * hch.symm
      rw [Finset.sum_congr rfl hterms, ← Finset.sum_div, ← add_pow (u : ℚ) 1 n]
      push_cast; rfl
  have hbinom_coeff : ∀ n : ℕ, n ≤ k →
      ((s : ℚ) ^ n) / (n.factorial : ℚ) =
        ∑ m ∈ Finset.range (k + 1), (Q ^ m).coeff n * (s.choose m : ℚ) := by
    intro n hn
    rw [← hE_pow s n hn]
    dsimp [E]
    rw [add_pow Q 1 s, Polynomial.finsetSum_coeff]
    have h1 : (∑ m ∈ Finset.range (s + 1), (Q ^ m * 1 ^ (s - m) * (s.choose m : Polynomial ℚ)).coeff n) =
        ∑ m ∈ Finset.range (s + 1), (Q ^ m).coeff n * (s.choose m : ℚ) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, poly_mul_natCast_coeff]
    rw [h1]
    have hsub1 : (∑ m ∈ Finset.range (s + 1), (Q ^ m).coeff n * (s.choose m : ℚ)) =
        ∑ m ∈ Finset.range (min s k + 1), (Q ^ m).coeff n * (s.choose m : ℚ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro m hm hnot; rw [Finset.mem_range] at hm hnot
        obtain ⟨hq_nn, hq_supp, _⟩ := qpoly_pow_props k hk m
        have hnp : ¬ (0 < (Q ^ m).coeff n) := by rw [hq_supp]; omega
        rw [le_antisymm (le_of_not_gt hnp) (hq_nn n), zero_mul]
    have hsub2 : (∑ m ∈ Finset.range (k + 1), (Q ^ m).coeff n * (s.choose m : ℚ)) =
        ∑ m ∈ Finset.range (min s k + 1), (Q ^ m).coeff n * (s.choose m : ℚ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro m hm hnot; rw [Finset.mem_range] at hm hnot
        have hch0 : s.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
    rw [hsub1, hsub2]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hrew : (∑ n ∈ Finset.range (k + 1), F.coeff n * (s : ℚ) ^ n) =
      ∑ n ∈ Finset.range (k + 1),
        ((n.factorial : ℚ) * F.coeff n) *
          (∑ m ∈ Finset.range (k + 1), (Q ^ m).coeff n * (s.choose m : ℚ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [← hbinom_coeff n (by omega)]
    have hn_ne : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hn_ne]
  rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [b]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

lemma succ_choose_succ_mul (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
    rw [Nat.choose_succ_succ (n + 1) k, add_mul, ih k]
    rcases k with _ | k
    · simp; ring
    · have hsplit : (n + 1).choose (k + 1) * (k + 2) =
          (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) := by ring
      rw [hsplit, ih k]
      calc (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [Nat.choose_succ_succ]
        _ = (n + 2) * (n + 1).choose (k + 1) := by ring

lemma falling_general_eq (k n : ℕ) :
    (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) =
      (k.factorial : ℚ) * (n.choose k : ℚ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    rcases n with _ | m
    · simp
    · have hcongr : (∏ i ∈ Finset.range k, (((m + 1 : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ))) =
          ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) := by
        refine Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hcongr, ih m]
      have hch : (((m + 1).choose (k + 1) : ℚ)) * ((k + 1 : ℕ) : ℚ) =
          ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by
        exact_mod_cast succ_choose_succ_mul m k
      have hk1_ne : (((k + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      apply mul_right_cancel₀ hk1_ne
      rw [Nat.factorial_succ, Nat.cast_mul]
      calc ((k.factorial : ℚ) * (m.choose k : ℚ) * ((m + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ)
          = (k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) *
              (((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ)) := by ring
        _ = (k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) *
              ((((m + 1).choose (k + 1) : ℚ)) * ((k + 1 : ℕ) : ℚ)) := by rw [← hch]
        _ = (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (((m + 1).choose (k + 1) : ℚ))) *
              ((k + 1 : ℕ) : ℚ) := by ring

lemma falling_eq_fact_mul_choose (k s : ℕ) :
    (∏ i ∈ Finset.range k, (((k + s : ℕ) : ℚ) - (i : ℚ))) =
      (k.factorial : ℚ) * ((k + s).choose k : ℚ) :=
  falling_general_eq k (k + s)

lemma binom_absorb (k s m : ℕ) :
    (k.factorial : ℚ) * ((k + s).choose k : ℚ) * (s.choose m : ℚ) =
      (((k + m).factorial : ℚ) / (m.factorial : ℚ)) * ((k + s).choose (k + m) : ℚ) := by
  by_cases hms : m ≤ s
  · have h1 : ((k + s).choose k : ℚ) * (k.factorial : ℚ) * (s.factorial : ℚ) =
        ((k + s).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k s)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have h2 : (s.choose m : ℚ) * (m.factorial : ℚ) * ((s - m).factorial : ℚ) =
        (s.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hms
    have h3 : ((k + s).choose (k + m) : ℚ) * ((k + m).factorial : ℚ) * ((s - m).factorial : ℚ) =
        ((k + s).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_left hms k)
      have hsub : k + s - (k + m) = s - m := by omega
      rw [hsub] at this
      exact_mod_cast this
    have hm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
    have hsm_ne : ((s - m).factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ (mul_ne_zero hm_ne hsm_ne)
    have hlhs : (k.factorial : ℚ) * ((k + s).choose k : ℚ) * (s.choose m : ℚ) *
        ((m.factorial : ℚ) * ((s - m).factorial : ℚ)) = ((k + s).factorial : ℚ) := by
      calc (k.factorial : ℚ) * ((k + s).choose k : ℚ) * (s.choose m : ℚ) *
              ((m.factorial : ℚ) * ((s - m).factorial : ℚ))
          = ((k + s).choose k : ℚ) * (k.factorial : ℚ) *
              ((s.choose m : ℚ) * (m.factorial : ℚ) * ((s - m).factorial : ℚ)) := by ring
        _ = ((k + s).choose k : ℚ) * (k.factorial : ℚ) * (s.factorial : ℚ) := by rw [h2]
        _ = ((k + s).factorial : ℚ) := h1
    have hrhs : (((k + m).factorial : ℚ) / (m.factorial : ℚ)) * ((k + s).choose (k + m) : ℚ) *
        ((m.factorial : ℚ) * ((s - m).factorial : ℚ)) = ((k + s).factorial : ℚ) := by
      have hdiv : (((k + m).factorial : ℚ) / (m.factorial : ℚ)) * (m.factorial : ℚ) =
          ((k + m).factorial : ℚ) := div_mul_cancel₀ _ hm_ne
      calc (((k + m).factorial : ℚ) / (m.factorial : ℚ)) * ((k + s).choose (k + m) : ℚ) *
              ((m.factorial : ℚ) * ((s - m).factorial : ℚ))
          = (((k + m).factorial : ℚ) / (m.factorial : ℚ) * (m.factorial : ℚ)) *
              ((k + s).choose (k + m) : ℚ) * ((s - m).factorial : ℚ) := by ring
        _ = ((k + s).choose (k + m) : ℚ) * ((k + m).factorial : ℚ) * ((s - m).factorial : ℚ) := by
            rw [hdiv]; ring
        _ = ((k + s).factorial : ℚ) := h3
    rw [hlhs, hrhs]
  · have h1 : s.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (k + s).choose (k + m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma choose_mul_choose_eq {N d M : ℕ} (hMd : M ≤ d) (hdN : d ≤ N) :
    (N.choose d : ℚ) * (d.choose M : ℚ) = (N.choose M : ℚ) * ((N - M).choose (d - M) : ℚ) := by
  have h1 : (N.choose d : ℚ) * (d.factorial : ℚ) * ((N - d).factorial : ℚ) = (N.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdN
  have h2 : (d.choose M : ℚ) * (M.factorial : ℚ) * ((d - M).factorial : ℚ) = (d.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hMd
  have h3 : (N.choose M : ℚ) * (M.factorial : ℚ) * ((N - M).factorial : ℚ) = (N.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_trans hMd hdN)
  have h4 : ((N - M).choose (d - M) : ℚ) * ((d - M).factorial : ℚ) * ((N - d).factorial : ℚ) =
      ((N - M).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hdN M)
    have hsub : N - M - (d - M) = N - d := by omega
    rw [hsub] at this
    exact_mod_cast this
  have hM_ne : (M.factorial : ℚ) ≠ 0 := by positivity
  have hdM_ne : ((d - M).factorial : ℚ) ≠ 0 := by positivity
  have hNd_ne : ((N - d).factorial : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hM_ne hdM_ne) hNd_ne)
  calc (N.choose d : ℚ) * (d.choose M : ℚ) *
          ((M.factorial : ℚ) * ((d - M).factorial : ℚ) * ((N - d).factorial : ℚ))
      = (N.choose d : ℚ) * ((d.choose M : ℚ) * (M.factorial : ℚ) * ((d - M).factorial : ℚ)) *
          ((N - d).factorial : ℚ) := by ring
    _ = (N.choose d : ℚ) * (d.factorial : ℚ) * ((N - d).factorial : ℚ) := by rw [h2]
    _ = (N.factorial : ℚ) := h1
    _ = (N.choose M : ℚ) * (M.factorial : ℚ) * ((N - M).factorial : ℚ) := h3.symm
    _ = (N.choose M : ℚ) * (M.factorial : ℚ) *
          (((N - M).choose (d - M) : ℚ) * ((d - M).factorial : ℚ) * ((N - d).factorial : ℚ)) := by
          rw [← h4]
    _ = (N.choose M : ℚ) * ((N - M).choose (d - M) : ℚ) *
          ((M.factorial : ℚ) * ((d - M).factorial : ℚ) * ((N - d).factorial : ℚ)) := by ring

lemma alt_choose_orthog (N M : ℕ) :
    (∑ d ∈ Finset.range (N + 1), (-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ)) =
      if M = N then 1 else 0 := by
  by_cases hMN : M ≤ N
  · have hsub : (∑ d ∈ Finset.range (N + 1), (-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ)) =
        ∑ d ∈ Finset.Icc M N, (-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
      · intro d hd hnot; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc] at hnot
        have : d.choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
    rw [hsub]
    have hrew : (∑ d ∈ Finset.Icc M N, (-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ)) =
        (N.choose M : ℚ) * ∑ u ∈ Finset.range (N - M + 1), (-1 : ℚ) ^ (N - M - u) * ((N - M).choose u : ℚ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun u _ => M + u) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
      · intro u₁ _ u₂ _ h; omega
      · intro d hd; rw [Finset.mem_Icc] at hd
        refine ⟨d - M, ?_, by omega⟩
        rw [Finset.mem_range]; omega
      · intro u hu
        rw [Finset.mem_range] at hu
        have h1 : N - (M + u) = N - M - u := by omega
        have h2 : M + u - M = u := by omega
        have hch := choose_mul_choose_eq (show M ≤ M + u by omega) (show M + u ≤ N by omega)
        rw [h2] at hch
        rw [h1]
        linear_combination (-1 : ℚ) ^ (N - M - u) * hch.symm
    rw [hrew]
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp
    · simp only [ne_of_lt hlt, ↓reduceIte]
      set L := N - M - 1
      have hNM : N - M = L + 1 := by omega
      rw [hNM]
      have hzero : (∑ u ∈ Finset.range (L + 2), (-1 : ℚ) ^ (L + 1 - u) * ((L + 1).choose u : ℚ)) = 0 := by
        have hpow := (add_pow (1 : ℚ) (-1 : ℚ) (L + 1)).symm
        simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero L), one_pow, one_mul] at hpow
        exact hpow
      rw [hzero, mul_zero]
  · simp only [show M ≠ N by omega, ↓reduceIte]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    have : d.choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]

lemma weighted_adj_lc (k : ℕ) (hk : 2 ≤ k) (b : ℕ → ℚ)
    (hb_nn : ∀ m : ℕ, 0 ≤ b m)
    (hb_supp : ∀ m : ℕ, 0 < b m ↔ m ≤ k)
    (hb_lc : ∀ m : ℕ, 1 ≤ m → b (m - 1) * b (m + 1) ≤ (b m) ^ 2) :
    let g : ℕ → ℚ := fun N =>
      if k ≤ N ∧ N ≤ 2 * k then (((N.factorial : ℚ) / ((N - k).factorial : ℚ)) * b (N - k)) else 0
    let BQ : ℕ → ℚ := fun N => g N + g (N + 1)
    (∀ N : ℕ, 0 ≤ BQ N) ∧
    (∀ N : ℕ, 0 < BQ N ↔ k - 1 ≤ N ∧ N ≤ 2 * k) ∧
    (∀ N : ℕ, BQ N * BQ (N + 2) ≤ (BQ (N + 1)) ^ 2) := by
  intro g BQ
  have hg_nn : ∀ N : ℕ, 0 ≤ g N := by
    intro N; dsimp [g]
    split_ifs with h
    · exact mul_nonneg (by positivity) (hb_nn _)
    · norm_num
  have hg_supp : ∀ N : ℕ, 0 < g N ↔ k ≤ N ∧ N ≤ 2 * k := by
    intro N; dsimp [g]
    split_ifs with h
    · have hw : (0 : ℚ) < (N.factorial : ℚ) / ((N - k).factorial : ℚ) := by positivity
      simp [h, mul_pos_iff_of_pos_left hw, hb_supp, show N - k ≤ k by omega]
    · simp [h]
  have hBQ_nn : ∀ N : ℕ, 0 ≤ BQ N := fun N => add_nonneg (hg_nn N) (hg_nn (N + 1))
  have hBQ_supp : ∀ N : ℕ, 0 < BQ N ↔ k - 1 ≤ N ∧ N ≤ 2 * k := by
    intro N; dsimp [BQ]
    have hp : 0 < g N + g (N + 1) ↔ 0 < g N ∨ 0 < g (N + 1) := by
      constructor
      · intro h; by_contra hn; rcases not_or.mp hn with ⟨h1, h2⟩
        have z1 := le_antisymm (le_of_not_gt h1) (hg_nn N)
        have z2 := le_antisymm (le_of_not_gt h2) (hg_nn (N + 1))
        linarith
      · rintro (h1 | h2)
        · exact add_pos_of_pos_of_nonneg h1 (hg_nn (N + 1))
        · exact add_pos_of_nonneg_of_pos (hg_nn N) h2
    rw [hp, hg_supp N, hg_supp (N + 1)]
    omega
  refine ⟨hBQ_nn, hBQ_supp, ?_⟩
  intro N
  by_cases hlo : k - 1 ≤ N
  · by_cases hhi : N + 1 ≤ 2 * k - 1
    · set m := N + 2 - k
      have hm1 : 1 ≤ m := by omega
      have hmk : m ≤ k := by omega
      have hN0 : N = k - 1 + (m - 1) := by omega
      have hN1 : N + 1 = k - 1 + m := by omega
      have hN2 : N + 2 = k - 1 + (m + 1) := by omega
      set bext : ℤ → ℚ := fun i => if 0 ≤ i ∧ i ≤ (k : ℤ) then b i.toNat else 0
      have hbext_nn : ∀ i : ℤ, 0 ≤ bext i := by
        intro i; dsimp [bext]; split_ifs <;> [exact hb_nn _; norm_num]
      have hbext_supp : ∀ i : ℤ, 0 < bext i ↔ (0 : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by
        intro i; dsimp [bext]
        split_ifs with h
        · simp [h, hb_supp, show i.toNat ≤ k by omega]
        · simp [h]
      have hbext_lc : ∀ i : ℤ, bext (i - 1) * bext (i + 1) ≤ (bext i) ^ 2 := by
        intro i
        by_cases hi1 : 1 ≤ i
        · by_cases hik : i + 1 ≤ (k : ℤ)
          · set u := i.toNat
            have hu1 : 1 ≤ u := by omega
            have h0 : 0 ≤ i - 1 ∧ i - 1 ≤ (k : ℤ) := by omega
            have h1 : 0 ≤ i ∧ i ≤ (k : ℤ) := by omega
            have h2 : 0 ≤ i + 1 ∧ i + 1 ≤ (k : ℤ) := by omega
            have ht0 : (i - 1).toNat = u - 1 := by omega
            have ht2 : (i + 1).toNat = u + 1 := by omega
            dsimp [bext]
            simp only [h0, h1, h2, and_self, ↓reduceIte, ht0, ht2]
            exact hb_lc u hu1
          · have hz : bext (i + 1) = 0 := by
              have hnot : ¬(0 ≤ i + 1 ∧ i + 1 ≤ (k : ℤ)) := by omega
              dsimp [bext]; simp only [hnot, ↓reduceIte]
            rw [hz, mul_zero]; exact sq_nonneg _
        · have hz : bext (i - 1) = 0 := by
            have hnot : ¬(0 ≤ i - 1 ∧ i - 1 ≤ (k : ℤ)) := by omega
            dsimp [bext]; simp only [hnot, ↓reduceIte]
          rw [hz, zero_mul]; exact sq_nonneg _
      set w : ℕ → ℚ := fun u => (((k + u).factorial : ℚ) / (u.factorial : ℚ))
      set α : ℕ → ℚ := fun u => (u : ℚ) / ((k + u : ℕ) : ℚ)
      set D : ℕ → ℚ := fun u => bext (u : ℤ) + α u * bext ((u : ℤ) - 1)
      have hBQ_form : ∀ u : ℕ, u ≤ k + 1 → BQ (k - 1 + u) = w u * D u := by
        intro u huk
        dsimp [BQ, g, w, α, D, bext]
        have hk1_u : k - 1 + u + 1 = k + u := by omega
        rw [hk1_u]
        rcases u with _ | u'
        · have hk_cond1 : ¬(k ≤ k - 1 + 0 ∧ k - 1 + 0 ≤ 2 * k) := by omega
          have hk_cond2 : k ≤ k + 0 ∧ k + 0 ≤ 2 * k := by omega
          have hk_z : (0 : ℤ) ≤ ((0 : ℕ) : ℤ) ∧ ((0 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
          simp only [hk_cond1, hk_cond2, hk_z, and_self, ↓reduceIte]
          simp
        · have hku_eq : k - 1 + (u' + 1) = k + u' := by omega
          have hku_sub : k + u' - k = u' := by omega
          have hg1 : k ≤ k + u' ∧ k + u' ≤ 2 * k := by omega
          rw [hku_eq]
          simp only [hg1, and_self, ↓reduceIte, hku_sub]
          have h0_u' : (0 : ℤ) ≤ (((u' + 1 : ℕ) : ℤ) - 1) ∧ (((u' + 1 : ℕ) : ℤ) - 1) ≤ (k : ℤ) := by omega
          have hto_u' : (((u' + 1 : ℕ) : ℤ) - 1).toNat = u' := by omega
          simp only [h0_u', and_self, ↓reduceIte, hto_u']
          have hw_rel : (((k + u').factorial : ℚ) / (u'.factorial : ℚ)) =
              (((k + (u' + 1)).factorial : ℚ) / ((u' + 1).factorial : ℚ)) *
                (((u' + 1 : ℕ) : ℚ) / ((k + (u' + 1) : ℕ) : ℚ)) := by
            have hku_succ : k + (u' + 1) = (k + u') + 1 := by omega
            rw [hku_succ, Nat.factorial_succ (k + u'), Nat.factorial_succ u']
            have hf1 : (u'.factorial : ℚ) ≠ 0 := by positivity
            have hf2 : (((u' + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
            have hf3 : (((k + u' + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
            push_cast at hf2 hf3 ⊢
            field_simp [hf1, hf2, hf3]
          by_cases hu'k : u' + 1 ≤ k
          · have hg2 : k ≤ k + (u' + 1) ∧ k + (u' + 1) ≤ 2 * k := by omega
            have hsub2 : k + (u' + 1) - k = u' + 1 := by omega
            have hb2 : (0 : ℤ) ≤ ((u' + 1 : ℕ) : ℤ) ∧ ((u' + 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
            simp only [hg2, hb2, and_self, ↓reduceIte, hsub2]
            change ((k + u').factorial : ℚ) / (u'.factorial : ℚ) * b u' +
                ((k + (u' + 1)).factorial : ℚ) / ((u' + 1).factorial : ℚ) * b (u' + 1) =
              ((k + (u' + 1)).factorial : ℚ) / ((u' + 1).factorial : ℚ) *
                (b (u' + 1) + ((u' + 1 : ℕ) : ℚ) / ((k + (u' + 1) : ℕ) : ℚ) * b u')
            rw [hw_rel]; ring
          · have hg2 : ¬ (k ≤ k + (u' + 1) ∧ k + (u' + 1) ≤ 2 * k) := by omega
            have hb2 : ¬ ((0 : ℤ) ≤ ((u' + 1 : ℕ) : ℤ) ∧ ((u' + 1 : ℕ) : ℤ) ≤ (k : ℤ)) := by omega
            simp only [hg2, hb2, ↓reduceIte, add_zero, zero_add]
            rw [hw_rel]; ring
      rw [hN2, hN1, hN0, hBQ_form (m - 1) (by omega), hBQ_form m (by omega), hBQ_form (m + 1) (by omega)]
      have hw_lc : w (m - 1) * w (m + 1) ≤ (w m) ^ 2 := by
        dsimp [w]
        set q := m - 1
        have hmq : m = q + 1 := by omega
        have hm1q : m + 1 = q + 2 := by omega
        rw [hm1q, hmq]
        have hkq1 : k + (q + 1) = (k + q) + 1 := by omega
        have hkq2 : k + (q + 2) = (k + q) + 2 := by omega
        rw [hkq1, hkq2, Nat.factorial_succ (k + q), Nat.factorial_succ ((k + q) + 1),
          Nat.factorial_succ (k + q), Nat.factorial_succ q, Nat.factorial_succ (q + 1),
          Nat.factorial_succ q]
        have hf1 : (q.factorial : ℚ) ≠ 0 := by positivity
        have hf2 : (((q + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
        have hf3 : (((q + 2 : ℕ) : ℚ)) ≠ 0 := by positivity
        rw [div_mul_div_comm, sq, div_mul_div_comm]
        push_cast
        have hden1 : (0 : ℚ) < (q.factorial : ℚ) * (((q : ℚ) + 1 + 1) * (((q : ℚ) + 1) * (q.factorial : ℚ))) := by positivity
        have hden2 : (0 : ℚ) < (((q : ℚ) + 1) * (q.factorial : ℚ)) * (((q : ℚ) + 1) * (q.factorial : ℚ)) := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have hfac_nn : (0 : ℚ) ≤ ((k + q).factorial : ℚ) ^ 2 * (q.factorial : ℚ) ^ 2 * ((q : ℚ) + 1) := by positivity
        have hk_nn : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) + (q : ℚ) + 1) := by positivity
        nlinarith [mul_nonneg hfac_nn hk_nn]
      have hD_lc : D (m - 1) * D (m + 1) ≤ (D m) ^ 2 := by
        dsimp [D]
        set b0 := bext ((m : ℤ) - 2)
        set b1 := bext ((m : ℤ) - 1)
        set b2 := bext (m : ℤ)
        set b3 := bext ((m : ℤ) + 1)
        have hd0 : bext (((m - 1 : ℕ) : ℤ)) + α (m - 1) * bext (((m - 1 : ℕ) : ℤ) - 1) =
            b1 + α (m - 1) * b0 := by
          have he0 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          have he0' : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
          rw [he0', he0]
        rw [hd0, add_sub_cancel_right]
        have hlc1 : 0 ≤ b2 ^ 2 - b1 * b3 := sub_nonneg.mpr (by
          have := hbext_lc (m : ℤ); dsimp [b1, b2, b3]; linarith)
        have hlc2 : 0 ≤ b1 ^ 2 - b0 * b2 := sub_nonneg.mpr (by
          have := hbext_lc ((m : ℤ) - 1)
          have ha : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
          have hb : (m : ℤ) - 1 + 1 = (m : ℤ) := by ring
          rw [ha, hb] at this; dsimp [b0, b1, b2]; linarith)
        have hmin : 0 ≤ b1 * b2 - b0 * b3 := sub_nonneg.mpr (by
          have := int_lc_minor hbext_nn hbext_supp hbext_lc ((m : ℤ) - 1) (m : ℤ) (by omega)
          have ha : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
          rw [ha] at this; dsimp [b0, b1, b2, b3]; linarith)
        have hα_nn1 : 0 ≤ α (m - 1) := by dsimp [α]; positivity
        have hα_nn3 : 0 ≤ α (m + 1) := by dsimp [α]; positivity
        have hα_sq : 0 ≤ (α m) ^ 2 - α (m - 1) * α (m + 1) := by
          dsimp [α]
          have hm_sub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
            have : (m : ℚ) = ((m - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm1).symm
            linarith
          have hkm_sub : ((k + (m - 1) : ℕ) : ℚ) = (k : ℚ) + (m : ℚ) - 1 := by
            have : k + (m - 1) + 1 = k + m := by omega
            have hq : ((k + (m - 1) : ℕ) : ℚ) + 1 = (k : ℚ) + (m : ℚ) := by exact_mod_cast this
            linarith
          rw [hm_sub, hkm_sub]
          push_cast
          have hd1 : (0 : ℚ) < (k : ℚ) + (m : ℚ) := by positivity
          have hd0 : (0 : ℚ) < (k : ℚ) + (m : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
            have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
            linarith
          have hd2 : (0 : ℚ) < (k : ℚ) + ((m : ℚ) + 1) := by positivity
          rw [sub_nonneg, div_mul_div_comm, sq, div_mul_div_comm,
            div_le_div_iff₀ (mul_pos hd0 hd2) (mul_pos hd1 hd1)]
          have hnum : (m : ℚ) * (m : ℚ) * (((k : ℚ) + (m : ℚ) - 1) * ((k : ℚ) + ((m : ℚ) + 1))) -
              ((m : ℚ) - 1) * ((m : ℚ) + 1) * (((k : ℚ) + (m : ℚ)) * ((k : ℚ) + (m : ℚ))) =
              (k : ℚ) * ((k : ℚ) + 2 * (m : ℚ)) := by ring
          have hpos_num : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 2 * (m : ℚ)) := by positivity
          linarith
        have hα_lin : 0 ≤ 2 * α m - α (m - 1) - α (m + 1) := by
          dsimp [α]
          have hm_sub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
            have : (m : ℚ) = ((m - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm1).symm
            linarith
          have hkm_sub : ((k + (m - 1) : ℕ) : ℚ) = (k : ℚ) + (m : ℚ) - 1 := by
            have : k + (m - 1) + 1 = k + m := by omega
            have hq : ((k + (m - 1) : ℕ) : ℚ) + 1 = (k : ℚ) + (m : ℚ) := by exact_mod_cast this
            linarith
          rw [hm_sub, hkm_sub]
          push_cast
          have hd1 : (0 : ℚ) < (k : ℚ) + (m : ℚ) := by positivity
          have hd0 : (0 : ℚ) < (k : ℚ) + (m : ℚ) - 1 := by
            have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
            have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
            linarith
          have hd2 : (0 : ℚ) < (k : ℚ) + ((m : ℚ) + 1) := by positivity
          have hden_pos : (0 : ℚ) < ((k : ℚ) + (m : ℚ) - 1) * ((k : ℚ) + (m : ℚ)) * ((k : ℚ) + ((m : ℚ) + 1)) := by positivity
          have hid : (2 * ((m : ℚ) / ((k : ℚ) + (m : ℚ))) - ((m : ℚ) - 1) / ((k : ℚ) + (m : ℚ) - 1) -
              ((m : ℚ) + 1) / ((k : ℚ) + ((m : ℚ) + 1))) *
              (((k : ℚ) + (m : ℚ) - 1) * ((k : ℚ) + (m : ℚ)) * ((k : ℚ) + ((m : ℚ) + 1))) =
              2 * (k : ℚ) := by
            field_simp [ne_of_gt hd0, ne_of_gt hd1, ne_of_gt hd2]
            ring
          have hmul_nn : 0 ≤ (2 * ((m : ℚ) / ((k : ℚ) + (m : ℚ))) - ((m : ℚ) - 1) / ((k : ℚ) + (m : ℚ) - 1) -
              ((m : ℚ) + 1) / ((k : ℚ) + ((m : ℚ) + 1))) *
              (((k : ℚ) + (m : ℚ) - 1) * ((k : ℚ) + (m : ℚ)) * ((k : ℚ) + ((m : ℚ) + 1))) := by
            rw [hid]; positivity
          exact nonneg_of_mul_nonneg_left hmul_nn hden_pos
        have hb1_nn : 0 ≤ b1 := hbext_nn _
        have hb2_nn : 0 ≤ b2 := hbext_nn _
        have hid_D : (b2 + α m * b1) ^ 2 - (b1 + α (m - 1) * b0) * (b3 + α (m + 1) * b2) =
            (b2 ^ 2 - b1 * b3) +
              α (m - 1) * α (m + 1) * (b1 ^ 2 - b0 * b2) +
              ((α m) ^ 2 - α (m - 1) * α (m + 1)) * b1 ^ 2 +
              α (m - 1) * (b1 * b2 - b0 * b3) +
              (2 * α m - α (m - 1) - α (m + 1)) * (b1 * b2) := by ring
        have hdiff_nn : 0 ≤ (b2 + α m * b1) ^ 2 - (b1 + α (m - 1) * b0) * (b3 + α (m + 1) * b2) := by
          rw [hid_D]; positivity
        linarith
      have hw_nn : 0 ≤ w (m - 1) * w (m + 1) := by dsimp [w]; positivity
      have hD_nn : 0 ≤ D (m - 1) * D (m + 1) :=
        mul_nonneg (add_nonneg (hbext_nn _) (mul_nonneg (by dsimp [α]; positivity) (hbext_nn _)))
          (add_nonneg (hbext_nn _) (mul_nonneg (by dsimp [α]; positivity) (hbext_nn _)))
      calc (w (m - 1) * D (m - 1)) * (w (m + 1) * D (m + 1))
          = (w (m - 1) * w (m + 1)) * (D (m - 1) * D (m + 1)) := by ring
        _ ≤ (w m) ^ 2 * (D m) ^ 2 := mul_le_mul hw_lc hD_lc hD_nn (sq_nonneg _)
        _ = (w m * D m) ^ 2 := by ring
    · have hz : BQ (N + 2) = 0 := by
        have hnp : ¬ (0 < BQ (N + 2)) := by rw [hBQ_supp]; omega
        exact le_antisymm (le_of_not_gt hnp) (hBQ_nn _)
      rw [hz, mul_zero]; exact sq_nonneg _
  · have hz : BQ N = 0 := by
      have hnp : ¬ (0 < BQ N) := by rw [hBQ_supp]; omega
      exact le_antisymm (le_of_not_gt hnp) (hBQ_nn _)
    rw [hz, zero_mul]; exact sq_nonneg _

lemma newton_transfer_pos_j (k j : ℕ) (hj : 1 ≤ j) (h2jk : 2 * j ≤ k)
    (F : Polynomial ℚ) (hdeg : F.natDegree ≤ k)
    (heval : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ)))
    (hpos : ∀ r : ℕ, r ≤ k → 0 < F.coeff r)
    (hlc : ∀ r : ℕ, r + 2 ≤ k →
      ((r + 2 : ℕ) : ℚ) * F.coeff r * F.coeff (r + 2) ≤
        ((r + 1 : ℕ) : ℚ) * (F.coeff (r + 1)) ^ 2) :
    let B := newtonCoefficient k j
    (∀ N : ℕ, 0 ≤ B N) ∧
    (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) ∧
    (∀ a b c : ℕ, a < b → b < c → B a ≠ 0 → B c ≠ 0 → B b ≠ 0) := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  set Q : Polynomial ℚ :=
    ∑ n ∈ Finset.Icc 1 k, Polynomial.C (1 / (n.factorial : ℚ)) * Polynomial.X ^ n
  set b : ℕ → ℚ := fun m =>
    ∑ n ∈ Finset.range (k + 1), ((n.factorial : ℚ) * F.coeff n) * (Q ^ m).coeff n
  set g : ℕ → ℚ := fun N =>
    if k ≤ N ∧ N ≤ 2 * k then (((N.factorial : ℚ) / ((N - k).factorial : ℚ)) * b (N - k)) else 0
  set BQ : ℕ → ℚ := fun N => g N + g (N + 1)
  obtain ⟨hb_nn, hb_supp, hb_lc⟩ := foldes_major_b k hk2 F hpos hlc
  obtain ⟨hBQ_nn, hBQ_supp, hBQ_lc⟩ := weighted_adj_lc k hk2 b hb_nn hb_supp hb_lc
  have hschur_eq : ∀ d : ℕ,
      (schurCoefficient k j d : ℚ) = ∑ M ∈ Finset.range (2 * k + 1), BQ M * (d.choose M : ℚ) := by
    intro d
    by_cases hdk : d + 1 < k
    · have hlhs0 : (schurCoefficient k j d : ℚ) = 0 := by
        rw [heval d]
        have hprod0 : (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hdk) ?_
          push_cast; ring
        rw [hprod0, zero_mul]
      have hrhs0 : (∑ M ∈ Finset.range (2 * k + 1), BQ M * (d.choose M : ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun M _ => ?_
        by_cases hM : M < k - 1
        · have hnp : ¬ (0 < BQ M) := by rw [hBQ_supp]; omega
          rw [le_antisymm (le_of_not_gt hnp) (hBQ_nn M), zero_mul]
        · have hch0 : d.choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hch0]
      rw [hlhs0, hrhs0]
    · set s := d + 1 - k
      have hd1_eq : d + 1 = k + s := by omega
      have harg_eq : (d : ℚ) + 1 - (k : ℚ) = (s : ℚ) := by
        have hq : ((d + 1 : ℕ) : ℚ) = ((k + s : ℕ) : ℚ) := by exact_mod_cast hd1_eq
        push_cast at hq; linarith
      have hprod_eq : (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) =
          (k.factorial : ℚ) * ((k + s).choose k : ℚ) := by
        have hcongr : (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) =
            ∏ i ∈ Finset.range k, (((k + s : ℕ) : ℚ) - (i : ℚ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hq : ((d + 1 : ℕ) : ℚ) = ((k + s : ℕ) : ℚ) := by exact_mod_cast hd1_eq
          push_cast at hq ⊢; linarith
        rw [hcongr, falling_eq_fact_mul_choose]
      rw [heval d, harg_eq, hprod_eq, trunc_exp_eval k hk1 F hdeg s, Finset.mul_sum]
      have hg_sum : (∑ m ∈ Finset.range (k + 1),
            (k.factorial : ℚ) * ((k + s).choose k : ℚ) * (b m * (s.choose m : ℚ))) =
          ∑ m ∈ Finset.range (k + 1), g (k + m) * ((d + 1).choose (k + m) : ℚ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have habs := binom_absorb k s m
        have hkm_cond : k ≤ k + m ∧ k + m ≤ 2 * k := by omega
        have hkm_sub : k + m - k = m := by omega
        dsimp [g]
        simp only [hkm_cond, and_self, ↓reduceIte, hkm_sub, hd1_eq]
        linear_combination b m * habs
      rw [hg_sum]
      have hIcc : (∑ m ∈ Finset.range (k + 1), g (k + m) * ((d + 1).choose (k + m) : ℚ)) =
          ∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * ((d + 1).choose N : ℚ) := by
        have h1 : (∑ m ∈ Finset.range (k + 1), g (k + m) * ((d + 1).choose (k + m) : ℚ)) =
            ∑ N ∈ Finset.Icc k (2 * k), g N * ((d + 1).choose N : ℚ) := by
          refine Finset.sum_bij (fun m _ => k + m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
          · intro m₁ _ m₂ _ h; omega
          · intro N hN; rw [Finset.mem_Icc] at hN
            refine ⟨N - k, ?_, by omega⟩
            rw [Finset.mem_range]; omega
          · intro _ _; rfl
        rw [h1]
        refine Finset.sum_subset ?_ ?_
        · intro N hN; rw [Finset.mem_Icc] at hN ⊢; omega
        · intro N hN hnot; rw [Finset.mem_Icc] at hN hnot
          have hg0 : g N = 0 := by dsimp [g]; simp [show ¬(k ≤ N ∧ N ≤ 2 * k) by omega]
          rw [hg0, zero_mul]
      rw [hIcc]
      have hpascal : (∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * ((d + 1).choose N : ℚ)) =
          (∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * (d.choose N : ℚ)) +
            ∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * (d.choose (N - 1) : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun N hN => ?_
        rw [Finset.mem_Icc] at hN
        rcases N with _ | M
        · omega
        · simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
          ring
      rw [hpascal]
      have hs1 : (∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * (d.choose N : ℚ)) =
          ∑ M ∈ Finset.range (2 * k + 1), g M * (d.choose M : ℚ) := by
        have ha : (∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * (d.choose N : ℚ)) =
            ∑ N ∈ Finset.Icc 1 (2 * k), g N * (d.choose N : ℚ) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro N hN; rw [Finset.mem_Icc] at hN ⊢; omega
          · intro N hN hnot; rw [Finset.mem_Icc] at hN hnot
            have hg0 : g N = 0 := by dsimp [g]; simp [show ¬(k ≤ N ∧ N ≤ 2 * k) by omega]
            rw [hg0, zero_mul]
        have hb : (∑ M ∈ Finset.range (2 * k + 1), g M * (d.choose M : ℚ)) =
            ∑ N ∈ Finset.Icc 1 (2 * k), g N * (d.choose N : ℚ) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro N hN; rw [Finset.mem_Icc] at hN; rw [Finset.mem_range]; omega
          · intro N hN hnot; rw [Finset.mem_range] at hN; rw [Finset.mem_Icc] at hnot
            have hg0 : g N = 0 := by dsimp [g]; simp [show ¬(k ≤ N ∧ N ≤ 2 * k) by omega]
            rw [hg0, zero_mul]
        rw [ha, hb]
      have hs2 : (∑ N ∈ Finset.Icc 1 (2 * k + 1), g N * (d.choose (N - 1) : ℚ)) =
          ∑ M ∈ Finset.range (2 * k + 1), g (M + 1) * (d.choose M : ℚ) := by
        refine Finset.sum_bij (fun N _ => N - 1) ?_ ?_ ?_ ?_
        · intro N hN; rw [Finset.mem_Icc] at hN; rw [Finset.mem_range]; omega
        · intro N₁ hN₁ N₂ hN₂ h; rw [Finset.mem_Icc] at hN₁ hN₂; omega
        · intro M hM; rw [Finset.mem_range] at hM
          refine ⟨M + 1, ?_, by omega⟩
          rw [Finset.mem_Icc]; omega
        · intro N hN; rw [Finset.mem_Icc] at hN
          have : N - 1 + 1 = N := by omega
          rw [this]
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun M _ => by dsimp [BQ]; ring
  have hB_eq : ∀ N : ℕ, (newtonCoefficient k j N : ℚ) = BQ N := by
    intro N
    unfold newtonCoefficient
    push_cast
    simp_rw [hschur_eq]
    have hmul : ∀ d ∈ Finset.range (N + 1),
        (-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (∑ M ∈ Finset.range (2 * k + 1), BQ M * (d.choose M : ℚ)) =
          ∑ M ∈ Finset.range (2 * k + 1), BQ M * ((-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ)) := by
      intro d _; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
    have horth : ∀ M ∈ Finset.range (2 * k + 1),
        (∑ d ∈ Finset.range (N + 1), BQ M * ((-1 : ℚ) ^ (N - d) * (N.choose d : ℚ) * (d.choose M : ℚ))) =
          if M = N then BQ M else 0 := by
      intro M _
      rw [← Finset.mul_sum, alt_choose_orthog]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl horth]
    by_cases hN2k : N ≤ 2 * k
    · rw [Finset.sum_eq_single N]
      · simp
      · intro M _ hMN; simp [hMN]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have h0 : (∑ M ∈ Finset.range (2 * k + 1), if M = N then BQ M else 0) = 0 := by
        refine Finset.sum_eq_zero fun M hM => ?_
        rw [Finset.mem_range] at hM
        simp [show M ≠ N by omega]
      have hBQ0 : BQ N = 0 := by
        have hnp : ¬ (0 < BQ N) := by rw [hBQ_supp]; omega
        exact le_antisymm (le_of_not_gt hnp) (hBQ_nn N)
      rw [h0, hBQ0]
  refine ⟨?_, ?_, ?_⟩
  · intro N
    have : (0 : ℚ) ≤ (newtonCoefficient k j N : ℚ) := by rw [hB_eq]; exact hBQ_nn N
    exact_mod_cast this
  · intro N
    have : (newtonCoefficient k j N : ℚ) * (newtonCoefficient k j (N + 2) : ℚ) ≤
        (newtonCoefficient k j (N + 1) : ℚ) ^ 2 := by
      rw [hB_eq N, hB_eq (N + 2), hB_eq (N + 1)]
      exact hBQ_lc N
    exact_mod_cast this
  · intro a b' c hab hbc ha hc hb
    have hpa : 0 < BQ a := by
      have hnn := hBQ_nn a
      have hne : BQ a ≠ 0 := by rw [← hB_eq a]; exact_mod_cast ha
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    have hpc : 0 < BQ c := by
      have hnn := hBQ_nn c
      have hne : BQ c ≠ 0 := by rw [← hB_eq c]; exact_mod_cast hc
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    rw [hBQ_supp] at hpa hpc
    have hpb : 0 < BQ b' := by rw [hBQ_supp]; omega
    have hpbZ : (0 : ℚ) < (newtonCoefficient k j b' : ℚ) := by rw [hB_eq]; exact hpb
    have hpb_int : 0 < newtonCoefficient k j b' := by exact_mod_cast hpbZ
    omega



theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_24563.main := by
  intro h1 h2 k j h2jk
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact main_j_zero k
  · obtain ⟨F, hdeg, heval, hpos⟩ := h1 k j hj_pos h2jk
    have hlc := h2 k j hj_pos h2jk F heval
    exact newton_transfer_pos_j k j hj_pos h2jk F hdeg heval hpos hlc

end OMA.R_arxiv_2611_24563_R1
