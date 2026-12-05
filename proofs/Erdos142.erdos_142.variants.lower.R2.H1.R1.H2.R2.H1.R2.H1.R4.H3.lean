import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R4.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R4
-- Credit: @cristian-frunze
--
-- A relative form of the Behrend construction with Elkin's logarithmic gain, in the Green-Wolf style.
-- For a finite set D of naturals with T ordered pairs whose midpoint lies in D, there is a
-- progression-free B inside D with 3 d card D <= 8200 s g^2 2^d card B whenever d <= s^2, s <= g and
-- T <= card D * g^d (gw_core). With d = ceil (sqrt (2L)), s about sqrt d and g about 2^(L/d), where
-- 2^L = max 2 (T / card D), this is card B >= c card D L^(1/4) 2^(-2 sqrt (2L)), which is what H3 needs.
--
-- Proof of gw_core. Take a prime q above D and above 8g, M = (q+1)/2, b = q/(8g), W = d b^2.
-- 1. shellN_exists: by Chebyshev on the squared norm over the cube [0,M)^d, some shell
--    rho <= |x|^2 < rho + W holds a share W / (5 s M^2) of the cube.
-- 2. avg_core: average over the maps a -> a theta + alpha into (Z/q)^d. A point of D lands in the shell S
--    with probability card S / q^d, and a 3-term progression of D lands in S with probability
--    card G / q^(2d), where G is the set of pairs (x, y) with x, x+y, x+2y in S. Deleting one point of
--    each surviving progression leaves a progression-free set.
-- 3. shellZ_triples_le: for (x, y) in G the parallelogram law gives |y|^2 < W for the integer lift of y,
--    so card G <= card S * (number of integer vectors of squared norm below W).
-- 4. ballZ_card_le: that number is at most (8b)^d.

namespace E142GW

open Finset

/-- Lattice points of the box `[-M, M]^d` with squared Euclidean norm below `W`. -/
noncomputable def ballZ (d M W : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ))).filter
    (fun z => ∑ i, (z i) ^ 2 < (W : ℤ))

/-- Points of the cube `{0, ..., M-1}^d` whose squared norm lies in `[ρ, ρ + W)`. -/
noncomputable def shellN (d M ρ W : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range M)).filter
    (fun x => ρ ≤ ∑ i, (x i) ^ 2 ∧ ∑ i, (x i) ^ 2 < ρ + W)

/-- The same shell inside `(ZMod q)^d`, through the representatives `ZMod.val`. -/
noncomputable def shellZ (q d M ρ W : ℕ) [NeZero q] : Finset (Fin d → ZMod q) :=
  Finset.univ.filter
    (fun x => (∀ i, (x i).val < M) ∧ ρ ≤ ∑ i, (x i).val ^ 2 ∧ ∑ i, (x i).val ^ 2 < ρ + W)


/-- Block identity: summing `f (m / b)` over `m < b * J` counts each `f j` exactly `b` times. -/
lemma pieceA_block_sum (b J : ℕ) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ range (b * J), f (m / b) = b * ∑ j ∈ range J, f j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have h : ∀ x ∈ range b, f ((b * J + x) / b) = f J := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- One sign of the one-dimensional weight sum. -/
lemma pieceA_half_sum_nat (b M : ℕ) (hb : 1 ≤ b) :
    ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m / b) ≤ 2 * b := by
  calc ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m / b)
      ≤ ∑ m ∈ range (b * (M + 1)), (1 / 2 : ℝ) ^ (m / b) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · apply Finset.range_subset_range.mpr
          nlinarith
        · intros
          positivity
    _ = b * ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j := pieceA_block_sum b (M + 1) hb _
    _ ≤ b * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * b := by ring

/-- The one-dimensional weight sum over `[-M, M]`. -/
lemma pieceA_half_sum_int (b M : ℕ) (hb : 1 ≤ b) :
    ∑ k ∈ Icc (-(M : ℤ)) M, (1 / 2 : ℝ) ^ (k.natAbs / b) ≤ 4 * b := by
  have hsub : Icc (-(M : ℤ)) M ⊆
      (range (M + 1)).image (fun n : ℕ => (n : ℤ)) ∪
        (range (M + 1)).image (fun n : ℕ => -(n : ℤ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_or_gt 0 k with h | h
    · left
      exact ⟨k.toNat, by rw [mem_range]; omega, by omega⟩
    · right
      exact ⟨(-k).toNat, by rw [mem_range]; omega, by omega⟩
  have hA : ∑ k ∈ (range (M + 1)).image (fun n : ℕ => (n : ℤ)), (1 / 2 : ℝ) ^ (k.natAbs / b) =
      ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m / b) := by
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
    simp
  have hB : ∑ k ∈ (range (M + 1)).image (fun n : ℕ => -(n : ℤ)), (1 / 2 : ℝ) ^ (k.natAbs / b) =
      ∑ m ∈ range (M + 1), (1 / 2 : ℝ) ^ (m / b) := by
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
    simp
  have hU := Finset.sum_union_inter (s₁ := (range (M + 1)).image (fun n : ℕ => (n : ℤ)))
    (s₂ := (range (M + 1)).image (fun n : ℕ => -(n : ℤ)))
    (f := fun k : ℤ => (1 / 2 : ℝ) ^ (k.natAbs / b))
  have hI : 0 ≤ ∑ k ∈ (range (M + 1)).image (fun n : ℕ => (n : ℤ)) ∩
      (range (M + 1)).image (fun n : ℕ => -(n : ℤ)), (1 / 2 : ℝ) ^ (k.natAbs / b) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hS := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k : ℤ => (1 / 2 : ℝ) ^ (k.natAbs / b)) (fun _ _ _ => by positivity)
  have hN := pieceA_half_sum_nat b M hb
  linarith

/-- For a point of the ball, the block indices `|z i| / b` sum to at most `d`. -/
lemma pieceA_sum_c_le (d b W M : ℕ) (hW : W ≤ d * b ^ 2) (z : Fin d → ℤ)
    (hz : z ∈ ballZ d M W) : ∑ i, (z i).natAbs / b ≤ d := by
  rw [ballZ, Finset.mem_filter] at hz
  have h1 : ∑ i, (z i) ^ 2 = ((∑ i, (z i).natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl (fun i _ => (sq_abs (z i)).symm)
  have h2 : ∑ i, (z i).natAbs ^ 2 < W := by
    have h := hz.2
    rw [h1] at h
    exact_mod_cast h
  have h3 : b ^ 2 * ∑ i, (z i).natAbs / b ≤ ∑ i, (z i).natAbs ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hc : b * ((z i).natAbs / b) ≤ (z i).natAbs := Nat.mul_div_le _ _
    calc b ^ 2 * ((z i).natAbs / b) ≤ b ^ 2 * ((z i).natAbs / b) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
      _ = (b * ((z i).natAbs / b)) ^ 2 := by ring
      _ ≤ (z i).natAbs ^ 2 := Nat.pow_le_pow_left hc 2
  have h4 : b ^ 2 * ∑ i, (z i).natAbs / b < b ^ 2 * d := by
    calc _ ≤ _ := h3
      _ < W := h2
      _ ≤ d * b ^ 2 := hW
      _ = b ^ 2 * d := by ring
  have h5 := Nat.lt_of_mul_lt_mul_left h4
  omega

/-- The weight of a point whose block indices sum to at most `d` is at least one. -/
lemma pieceA_weight_ge_one (d : ℕ) (c : Fin d → ℕ) (hc : ∑ i, c i ≤ d) :
    1 ≤ ∏ i, (2 * (1 / 2 : ℝ) ^ (c i)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  calc (1 : ℝ) = 2 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    _ ≤ 2 ^ d * (1 / 2) ^ (∑ i, c i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc

/-- (A) Lattice points in a ball. -/
theorem ballZ_card_le (d b W M : ℕ) (hb : 1 ≤ b) (hW : W ≤ d * b ^ 2) :
    (ballZ d M W).card ≤ (8 * b) ^ d := by
  have hw0 : ∀ k : ℤ, 0 ≤ 2 * (1 / 2 : ℝ) ^ (k.natAbs / b) := fun k => by positivity
  have key : ((ballZ d M W).card : ℝ) ≤ (((8 * b) ^ d : ℕ) : ℝ) := by
    calc ((ballZ d M W).card : ℝ) = ∑ z ∈ ballZ d M W, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ ballZ d M W, ∏ i, (2 * (1 / 2 : ℝ) ^ ((z i).natAbs / b)) := by
        apply Finset.sum_le_sum
        intro z hz
        exact pieceA_weight_ge_one d _ (pieceA_sum_c_le d b W M hW z hz)
      _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(M : ℤ)) M),
            ∏ i, (2 * (1 / 2 : ℝ) ^ ((z i).natAbs / b)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z _ _
        exact Finset.prod_nonneg (fun i _ => hw0 _)
      _ = ∏ i : Fin d, ∑ k ∈ Icc (-(M : ℤ)) M, 2 * (1 / 2 : ℝ) ^ (k.natAbs / b) :=
        (Finset.prod_univ_sum (fun _ : Fin d => Icc (-(M : ℤ)) M)
          (fun _ (k : ℤ) => 2 * (1 / 2 : ℝ) ^ (k.natAbs / b))).symm
      _ = (∑ k ∈ Icc (-(M : ℤ)) M, 2 * (1 / 2 : ℝ) ^ (k.natAbs / b)) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (8 * b : ℝ) ^ d := by
        apply pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => hw0 k))
        rw [← Finset.mul_sum]
        have h := pieceA_half_sum_int b M hb
        linarith
      _ = (((8 * b) ^ d : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast key


lemma pieceB_piFinset_succ (M d : ℕ) :
    Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range M) =
      (Finset.range M ×ˢ Fintype.piFinset (fun _ : Fin d => Finset.range M)).map
        (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).toEmbedding := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (d + 1) => Finset.range M)
    (fun _ => True)
  simp only [Finset.filter_true] at h
  exact h

lemma pieceB_moment (M : ℕ) (f : ℕ → ℤ) (B : ℤ) (hf0 : ∑ k ∈ range M, f k = 0)
    (hB : ∀ k ∈ range M, (f k) ^ 2 ≤ B) (d : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin d => range M), (∑ i, f (x i)) ^ 2
      ≤ (d : ℤ) * (M : ℤ) ^ d * B := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pieceB_piFinset_succ, sum_map, sum_product]
    simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    set P := Fintype.piFinset (fun _ : Fin d => range M) with hP
    have hcard : (P.card : ℤ) = (M : ℤ) ^ d := by
      rw [hP, Fintype.card_piFinset]; simp
    have hexp : ∀ k, ∑ y ∈ P, (f k + ∑ i, f (y i)) ^ 2 =
        (M : ℤ) ^ d * (f k) ^ 2 + 2 * f k * (∑ y ∈ P, ∑ i, f (y i)) +
          ∑ y ∈ P, (∑ i, f (y i)) ^ 2 := by
      intro k
      have : ∀ y ∈ P, (f k + ∑ i, f (y i)) ^ 2 =
          (f k) ^ 2 + 2 * f k * (∑ i, f (y i)) + (∑ i, f (y i)) ^ 2 := by
        intro y _; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum,
        nsmul_eq_mul, hcard]
    rw [sum_congr rfl (fun k _ => hexp k)]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul, hf0,
      mul_zero, zero_mul, add_zero]
    have hG : ∑ k ∈ range M, (f k) ^ 2 ≤ (M : ℤ) * B := by
      calc ∑ k ∈ range M, (f k) ^ 2 ≤ ∑ k ∈ range M, B := sum_le_sum hB
        _ = (M : ℤ) * B := by rw [sum_const, card_range, nsmul_eq_mul]
    have hMd : (0 : ℤ) ≤ (M : ℤ) ^ d := by positivity
    have hM0 : (0 : ℤ) ≤ (M : ℤ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hG hMd
    have h2 := mul_le_mul_of_nonneg_left ih hM0
    have key : (M : ℤ) ^ d * ((M : ℤ) * B) + (M : ℤ) * ((d : ℤ) * (M : ℤ) ^ d * B) =
        ((d : ℤ) + 1) * (M : ℤ) ^ (d + 1) * B := by ring
    push_cast
    linarith

lemma pieceB_cheb {α : Type*} (Q : Finset α) (Y : α → ℤ) (K : ℤ) (hK : 0 < K)
    (h : ∑ x ∈ Q, (Y x) ^ 2 ≤ K * Q.card) :
    3 * Q.card ≤ 4 * (Q.filter (fun x => (Y x) ^ 2 < 4 * K)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun x => (Y x) ^ 2 < 4 * K)
  have h1 : ((Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K)).card : ℤ) * (4 * K) ≤
      ∑ x ∈ Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K), (Y x) ^ 2 := by
    have := Finset.card_nsmul_le_sum (Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K))
      (fun x => (Y x) ^ 2) (4 * K) (by
        intro x hx
        rw [mem_filter] at hx
        exact not_lt.1 hx.2)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ x ∈ Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K), (Y x) ^ 2 ≤ ∑ x ∈ Q, (Y x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => sq_nonneg _)
  have h3 : (4 * ((Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K)).card : ℤ)) * K ≤
      (Q.card : ℤ) * K := by linarith
  have h4 : (4 * ((Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K)).card : ℤ)) ≤ Q.card :=
    le_of_mul_le_mul_right h3 hK
  have h5 : 4 * (Q.filter (fun x => ¬ (Y x) ^ 2 < 4 * K)).card ≤ Q.card := by exact_mod_cast h4
  omega

lemma pieceB_window (M Z D T : ℕ) (hM : 1 ≤ M) (Y : ℤ) (hY : Y = (M : ℤ) * Z - D)
    (h1 : -((M : ℤ) * T) < Y) (h2 : Y < (M : ℤ) * T) :
    D / M - T ≤ Z ∧ Z ≤ D / M - T + 2 * T := by
  have hdm := Nat.div_add_mod D M
  have hmod := Nat.mod_lt D (show M > 0 by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = D / M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = D % M := ⟨_, rfl⟩
  rw [← hc, ← hr] at hdm
  rw [← hr] at hmod
  rw [← hc]
  have hD : (D : ℤ) = M * c + r := by exact_mod_cast hdm.symm
  have hr' : (r : ℤ) < M := by exact_mod_cast hmod
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have a1 : (M : ℤ) * c < M * (Z + T) := by nlinarith
  have a2 : (M : ℤ) * Z < M * (c + 1 + T) := by nlinarith
  have b1 : (c : ℤ) < Z + T := lt_of_mul_lt_mul_left a1 hM'.le
  have b2 : (Z : ℤ) < c + 1 + T := lt_of_mul_lt_mul_left a2 hM'.le
  omega

lemma pieceB_pigeon {α : Type*} (G : Finset α) (Z : α → ℕ) (lo L W : ℕ) (hW : 1 ≤ W)
    (h : ∀ x ∈ G, lo ≤ Z x ∧ Z x ≤ lo + L) :
    ∃ j : ℕ, W * G.card ≤
      (L + W) * (G.filter (fun x => lo + j * W ≤ Z x ∧ Z x < lo + j * W + W)).card := by
  have hmaps : ∀ x ∈ G, (Z x - lo) / W ∈ range (L / W + 1) := by
    intro x hx
    rw [mem_range]
    have h0 := h x hx
    have : (Z x - lo) / W ≤ L / W := Nat.div_le_div_right (by omega)
    omega
  have hcard := card_eq_sum_card_fiberwise (f := fun x => (Z x - lo) / W)
    (t := range (L / W + 1)) hmaps
  obtain ⟨j0, _, hmax⟩ := exists_max_image (range (L / W + 1))
    (fun j => (G.filter (fun x => (Z x - lo) / W = j)).card) ⟨0, by simp⟩
  refine ⟨j0, ?_⟩
  have hle : G.card ≤ (L / W + 1) * (G.filter (fun x => (Z x - lo) / W = j0)).card := by
    rw [hcard]
    calc ∑ j ∈ range (L / W + 1), (G.filter (fun x => (Z x - lo) / W = j)).card
        ≤ ∑ j ∈ range (L / W + 1), (G.filter (fun x => (Z x - lo) / W = j0)).card :=
          sum_le_sum hmax
      _ = (L / W + 1) * (G.filter (fun x => (Z x - lo) / W = j0)).card := by
          rw [sum_const, card_range, smul_eq_mul]
  have hsub : G.filter (fun x => (Z x - lo) / W = j0) ⊆
      G.filter (fun x => lo + j0 * W ≤ Z x ∧ Z x < lo + j0 * W + W) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 := h x hx.1
    have h2 := Nat.div_add_mod (Z x - lo) W
    have h3 := Nat.mod_lt (Z x - lo) (show W > 0 by omega)
    rw [hx.2] at h2
    rw [mul_comm j0 W]
    omega
  have hWJ : W * (L / W + 1) ≤ L + W := by
    rw [mul_add, mul_one]
    have := Nat.mul_div_le L W
    omega
  calc W * G.card ≤ W * ((L / W + 1) * (G.filter (fun x => (Z x - lo) / W = j0)).card) :=
        Nat.mul_le_mul_left _ hle
    _ = (W * (L / W + 1)) * (G.filter (fun x => (Z x - lo) / W = j0)).card := by ring
    _ ≤ (L + W) * (G.filter (fun x => (Z x - lo) / W = j0)).card := Nat.mul_le_mul_right _ hWJ
    _ ≤ (L + W) * (G.filter (fun x => lo + j0 * W ≤ Z x ∧ Z x < lo + j0 * W + W)).card :=
        Nat.mul_le_mul_left _ (card_le_card hsub)

lemma pieceB_f0 (M : ℕ) :
    ∑ k ∈ range M, ((M : ℤ) * (k : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  ring

lemma pieceB_fbound (M k : ℕ) (hk : k < M) :
    ((M : ℤ) * (k : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2) ^ 2 ≤ (M : ℤ) ^ 6 := by
  have hA0 : (0 : ℤ) ≤ ∑ j ∈ range M, (j : ℤ) ^ 2 := sum_nonneg (fun j _ => sq_nonneg _)
  have hA1 : ∑ j ∈ range M, (j : ℤ) ^ 2 ≤ (M : ℤ) * (M : ℤ) ^ 2 := by
    calc ∑ j ∈ range M, (j : ℤ) ^ 2 ≤ ∑ j ∈ range M, (M : ℤ) ^ 2 := by
          apply sum_le_sum
          intro j hj
          have hj' : (j : ℤ) < M := by exact_mod_cast mem_range.1 hj
          have hj0 : (0 : ℤ) ≤ j := by positivity
          nlinarith
      _ = (M : ℤ) * (M : ℤ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hk' : (k : ℤ) < M := by exact_mod_cast hk
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hM0 : (0 : ℤ) ≤ M := by positivity
  have hk2 : (k : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
  have hMk : (M : ℤ) * (k : ℤ) ^ 2 ≤ (M : ℤ) * (M : ℤ) ^ 2 := mul_le_mul_of_nonneg_left hk2 hM0
  have hMk0 : (0 : ℤ) ≤ (M : ℤ) * (k : ℤ) ^ 2 := by positivity
  have : ((M : ℤ) * (k : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2) ^ 2 ≤ ((M : ℤ) ^ 3) ^ 2 := by
    apply sq_le_sq' <;> nlinarith
  calc _ ≤ ((M : ℤ) ^ 3) ^ 2 := this
    _ = (M : ℤ) ^ 6 := by ring

lemma pieceB_Y (d M : ℕ) (x : Fin d → ℕ) :
    ∑ i, ((M : ℤ) * ((x i : ℕ) : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2) =
      (M : ℤ) * ((∑ i, x i ^ 2 : ℕ) : ℤ) - ((d * ∑ j ∈ range M, j ^ 2 : ℕ) : ℤ) := by
  push_cast
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pieceB_good (d M s : ℕ) (hM : 1 ≤ M) (hs1 : 1 ≤ s) (hs : d ≤ s ^ 2) :
    ∃ lo : ℕ, ∃ G ⊆ Fintype.piFinset (fun _ : Fin d => Finset.range M),
      3 * M ^ d ≤ 4 * G.card ∧
        ∀ x ∈ G, lo ≤ ∑ i, (x i) ^ 2 ∧ ∑ i, (x i) ^ 2 ≤ lo + 4 * s * M ^ 2 := by
  have hmom := pieceB_moment M (fun k => (M : ℤ) * (k : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2)
    ((M : ℤ) ^ 6) (pieceB_f0 M) (fun k hk => pieceB_fbound M k (mem_range.1 hk)) d
  have hQ : ((Fintype.piFinset (fun _ : Fin d => Finset.range M)).card : ℤ) = (M : ℤ) ^ d := by
    rw [Fintype.card_piFinset]; simp
  have hQn : (Fintype.piFinset (fun _ : Fin d => Finset.range M)).card = M ^ d := by
    exact_mod_cast hQ
  have hK : (0 : ℤ) < (s : ℤ) ^ 2 * (M : ℤ) ^ 6 := by
    have : (0 : ℤ) < s := by exact_mod_cast hs1
    have : (0 : ℤ) < M := by exact_mod_cast hM
    positivity
  have hds : (d : ℤ) ≤ (s : ℤ) ^ 2 := by exact_mod_cast hs
  have hMd : (0 : ℤ) ≤ (M : ℤ) ^ d * (M : ℤ) ^ 6 := by positivity
  have hmom' : ∑ x ∈ Fintype.piFinset (fun _ : Fin d => Finset.range M),
      (∑ i, ((M : ℤ) * ((x i : ℕ) : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2)) ^ 2 ≤
        ((s : ℤ) ^ 2 * (M : ℤ) ^ 6) *
          ((Fintype.piFinset (fun _ : Fin d => Finset.range M)).card : ℤ) := by
    rw [hQ]
    calc _ ≤ (d : ℤ) * (M : ℤ) ^ d * (M : ℤ) ^ 6 := hmom
      _ = (d : ℤ) * ((M : ℤ) ^ d * (M : ℤ) ^ 6) := by ring
      _ ≤ (s : ℤ) ^ 2 * ((M : ℤ) ^ d * (M : ℤ) ^ 6) := mul_le_mul_of_nonneg_right hds hMd
      _ = ((s : ℤ) ^ 2 * (M : ℤ) ^ 6) * (M : ℤ) ^ d := by ring
  have hcheb := pieceB_cheb (Fintype.piFinset (fun _ : Fin d => Finset.range M))
    (fun x => ∑ i, ((M : ℤ) * ((x i : ℕ) : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2))
    ((s : ℤ) ^ 2 * (M : ℤ) ^ 6) hK hmom'
  rw [hQn] at hcheb
  refine ⟨(d * ∑ j ∈ range M, j ^ 2) / M - 2 * s * M ^ 2, _, filter_subset _ _, hcheb, ?_⟩
  intro x hx
  rw [mem_filter] at hx
  have hY := pieceB_Y d M x
  have hlt : (∑ i, ((M : ℤ) * ((x i : ℕ) : ℤ) ^ 2 - ∑ j ∈ range M, (j : ℤ) ^ 2)) ^ 2 <
      ((M : ℤ) * ((2 * s * M ^ 2 : ℕ) : ℤ)) ^ 2 := by
    have e : ((M : ℤ) * ((2 * s * M ^ 2 : ℕ) : ℤ)) ^ 2 = 4 * ((s : ℤ) ^ 2 * (M : ℤ) ^ 6) := by
      push_cast; ring
    rw [e]
    exact hx.2
  obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' hlt (by positivity)
  have hw := pieceB_window M (∑ i, x i ^ 2) (d * ∑ j ∈ range M, j ^ 2) (2 * s * M ^ 2) hM _
    hY h1 h2
  have e2 : 4 * s * M ^ 2 = 2 * (2 * s * M ^ 2) := by ring
  rw [e2]
  exact hw

lemma pieceB_dzero (M W s : ℕ) (hW : 1 ≤ W) :
    ∃ ρ : ℕ, 3 * W * M ^ 0 ≤ 4 * (4 * s * M ^ 2 + W) * (shellN 0 M ρ W).card := by
  refine ⟨0, ?_⟩
  have hc : (shellN 0 M 0 W).card = 1 := by
    rw [shellN, filter_true_of_mem]
    · rw [Fintype.card_piFinset]; simp
    · intro x _
      simp
      omega
  rw [hc]
  nlinarith

/-- (B) Some shell of width `W` carries a `W / (s M^2)` share of the cube (second moment). -/
theorem shellN_exists (d M W s : ℕ) (hM : 1 ≤ M) (hW : 1 ≤ W) (hs : d ≤ s ^ 2) :
    ∃ ρ : ℕ, 3 * W * M ^ d ≤ 4 * (4 * s * M ^ 2 + W) * (shellN d M ρ W).card := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs1
  · have hd : d = 0 := by subst hs0; simpa using hs
    subst hd
    exact pieceB_dzero M W s hW
  obtain ⟨lo, G, hGQ, hG3, hGw⟩ := pieceB_good d M s hM hs1 hs
  obtain ⟨j, hj⟩ := pieceB_pigeon G (fun x => ∑ i, (x i) ^ 2) lo (4 * s * M ^ 2) W hW hGw
  refine ⟨lo + j * W, ?_⟩
  have hsub : G.filter (fun x => lo + j * W ≤ ∑ i, (x i) ^ 2 ∧ ∑ i, (x i) ^ 2 < lo + j * W + W)
      ⊆ shellN d M (lo + j * W) W := by
    intro x hx
    rw [mem_filter] at hx
    rw [shellN, mem_filter]
    exact ⟨hGQ hx.1, hx.2⟩
  have hc := card_le_card hsub
  calc 3 * W * M ^ d = W * (3 * M ^ d) := by ring
    _ ≤ W * (4 * G.card) := Nat.mul_le_mul_left _ hG3
    _ = 4 * (W * G.card) := by ring
    _ ≤ 4 * ((4 * s * M ^ 2 + W) *
        (G.filter (fun x => lo + j * W ≤ ∑ i, (x i) ^ 2 ∧
          ∑ i, (x i) ^ 2 < lo + j * W + W)).card) := Nat.mul_le_mul_left _ hj
    _ ≤ 4 * ((4 * s * M ^ 2 + W) * (shellN d M (lo + j * W) W).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = 4 * (4 * s * M ^ 2 + W) * (shellN d M (lo + j * W) W).card := by ring


/-- The affine map `a ↦ a • θ + α` attached to `ω = (θ, α)`. -/
def pieceC_pt (q d : ℕ) (ω : (Fin d → ZMod q) × (Fin d → ZMod q)) (a : ℕ) : Fin d → ZMod q :=
  (a : ZMod q) • ω.1 + ω.2

lemma pieceC_pt_add (q d : ℕ) (ω : (Fin d → ZMod q) × (Fin d → ZMod q)) (a h : ℕ) :
    pieceC_pt q d ω (a + h) = pieceC_pt q d ω a + (h : ZMod q) • ω.1 := by
  unfold pieceC_pt
  rw [Nat.cast_add, add_smul]
  abel

lemma pieceC_pt_add_two (q d : ℕ) (ω : (Fin d → ZMod q) × (Fin d → ZMod q)) (a h : ℕ) :
    pieceC_pt q d ω (a + 2 * h) =
      pieceC_pt q d ω a + (h : ZMod q) • ω.1 + (h : ZMod q) • ω.1 := by
  rw [two_mul, ← add_assoc, pieceC_pt_add, pieceC_pt_add]

/-- For fixed `c` and `θ`, exactly `S.card` translates `α` put `c • θ + α` into `S`. -/
lemma pieceC_fiber_card (q d : ℕ) [NeZero q] (S : Finset (Fin d → ZMod q)) (c : ZMod q)
    (θ : Fin d → ZMod q) :
    (univ.filter (fun α : Fin d → ZMod q => c • θ + α ∈ S)).card = S.card := by
  apply Finset.card_nbij' (fun α => c • θ + α) (fun x => x - c • θ)
  · intro α hα
    simpa using hα
  · intro x hx
    simpa using hx
  · intro α _
    simp
  · intro x _
    simp

lemma pieceC_inner (q d : ℕ) [NeZero q] (S : Finset (Fin d → ZMod q)) (a : ℕ) :
    ∑ ω : (Fin d → ZMod q) × (Fin d → ZMod q), (if pieceC_pt q d ω a ∈ S then 1 else 0)
      = q ^ d * S.card := by
  rw [Fintype.sum_prod_type]
  have h2 : ∀ θ : Fin d → ZMod q,
      ∑ α : Fin d → ZMod q, (if pieceC_pt q d (θ, α) a ∈ S then 1 else 0) = S.card := by
    intro θ
    rw [← Finset.card_filter]
    exact pieceC_fiber_card q d S (a : ZMod q) θ
  rw [Finset.sum_congr rfl (fun θ _ => h2 θ), Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- First count. -/
lemma pieceC_first (q d : ℕ) [NeZero q] (D : Finset ℕ) (S : Finset (Fin d → ZMod q)) :
    ∑ ω : (Fin d → ZMod q) × (Fin d → ZMod q), (D.filter (fun a => pieceC_pt q d ω a ∈ S)).card
      = D.card * q ^ d * S.card := by
  rw [Finset.sum_congr rfl (fun ω _ => Finset.card_filter _ _), Finset.sum_comm,
    Finset.sum_congr rfl (fun a _ => pieceC_inner q d S a), Finset.sum_const, smul_eq_mul,
    mul_assoc]

/-- Fiber of the second count. -/
lemma pieceC_bad_fiber (q d : ℕ) [Fact q.Prime] (S : Finset (Fin d → ZMod q)) (a h : ℕ)
    (hh0 : 0 < h) (hhq : h < q) :
    (univ.filter (fun ω : (Fin d → ZMod q) × (Fin d → ZMod q) =>
      pieceC_pt q d ω a ∈ S ∧ pieceC_pt q d ω (a + h) ∈ S ∧
        pieceC_pt q d ω (a + 2 * h) ∈ S)).card ≤
    ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + p.2 + p.2 ∈ S)).card := by
  have hc : (h : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hh0 h0
    omega
  apply Finset.card_le_card_of_injOn (fun ω => (pieceC_pt q d ω a, (h : ZMod q) • ω.1))
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
    rw [pieceC_pt_add, pieceC_pt_add_two] at hω
    exact hω
  · intro ω _ ω' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hθ : ω.1 = ω'.1 := smul_right_injective _ hc h2
    unfold pieceC_pt at h1
    rw [hθ] at h1
    have hα : ω.2 = ω'.2 := add_left_cancel h1
    exact Prod.ext hθ hα

/-- Second count. -/
lemma pieceC_second (q d : ℕ) [Fact q.Prime] (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.2 ∧ p.2 < q) (S : Finset (Fin d → ZMod q)) :
    ∑ ω : (Fin d → ZMod q) × (Fin d → ZMod q),
      (P.filter (fun p => pieceC_pt q d ω p.1 ∈ S ∧ pieceC_pt q d ω (p.1 + p.2) ∈ S ∧
        pieceC_pt q d ω (p.1 + 2 * p.2) ∈ S)).card ≤
    P.card * ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
      (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + p.2 + p.2 ∈ S)).card := by
  rw [Finset.sum_congr rfl (fun ω _ => Finset.card_filter _ _), Finset.sum_comm]
  calc _ ≤ ∑ p ∈ P, ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
          (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + p.2 + p.2 ∈ S)).card := by
        apply Finset.sum_le_sum
        intro p hp
        rw [← Finset.card_filter]
        exact pieceC_bad_fiber q d S p.1 p.2 (hP p hp).1 (hP p hp).2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem avg_core (q d : ℕ) [Fact q.Prime] (D : Finset ℕ) (hD : ∀ a ∈ D, a < q)
    (S : Finset (Fin d → ZMod q)) :
    ∃ B ⊆ D, (∀ a h : ℕ, 0 < h → a ∈ B → a + h ∈ B → a + 2 * h ∉ B) ∧
      D.card * q ^ d * S.card ≤ B.card * q ^ (2 * d) +
        ((D ×ˢ Finset.range q).filter
          (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D)).card *
        ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
          (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + p.2 + p.2 ∈ S)).card := by
  classical
  set P := (D ×ˢ Finset.range q).filter
    (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D) with hPdef
  set G := (Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
    (fun p => p.1 ∈ S ∧ p.1 + p.2 ∈ S ∧ p.1 + p.2 + p.2 ∈ S) with hGdef
  have hP : ∀ p ∈ P, 0 < p.2 ∧ p.2 < q := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨hp.2.1, hp.1.2⟩
  let bad : (Fin d → ZMod q) × (Fin d → ZMod q) → Finset (ℕ × ℕ) := fun ω =>
    P.filter (fun p => pieceC_pt q d ω p.1 ∈ S ∧ pieceC_pt q d ω (p.1 + p.2) ∈ S ∧
        pieceC_pt q d ω (p.1 + 2 * p.2) ∈ S)
  let Bω : (Fin d → ZMod q) × (Fin d → ZMod q) → Finset ℕ := fun ω =>
    D.filter (fun a => pieceC_pt q d ω a ∈ S)
  let B' : (Fin d → ZMod q) × (Fin d → ZMod q) → Finset ℕ := fun ω =>
    Bω ω \ (bad ω).image Prod.fst
  obtain ⟨ω0, -, hmax⟩ := Finset.exists_max_image
    (univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))) (fun ω => (B' ω).card) univ_nonempty
  refine ⟨B' ω0, ?_, ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 ha).1).1
  · intro a h hh ha hah ha2h
    simp only [B', Bω, Finset.mem_sdiff, Finset.mem_filter] at ha hah ha2h
    apply ha.2
    refine Finset.mem_image.2 ⟨(a, h), ?_, rfl⟩
    have hq := hD _ hah.1.1
    simp only [bad, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨ha.1.1, by omega⟩, hh, hah.1.1, ha2h.1.1⟩, ha.1.2, hah.1.2, ha2h.1.2⟩
  · have h1 := pieceC_first q d D S
    have h2 := pieceC_second q d P hP S
    have h3 : ∀ ω, (Bω ω).card ≤ (B' ω).card + (bad ω).card := fun ω =>
      (Finset.card_le_card_sdiff_add_card).trans (Nat.add_le_add_left Finset.card_image_le _)
    have h4 : ∑ ω, (B' ω).card ≤
        Fintype.card ((Fin d → ZMod q) × (Fin d → ZMod q)) * (B' ω0).card := by
      have := Finset.sum_le_card_nsmul univ (fun ω => (B' ω).card) (B' ω0).card
        (fun ω hω => hmax ω hω)
      rw [Finset.card_univ, smul_eq_mul] at this
      exact this
    have hcard : Fintype.card ((Fin d → ZMod q) × (Fin d → ZMod q)) = q ^ (2 * d) := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, two_mul, pow_add]
    calc D.card * q ^ d * S.card = ∑ ω, (Bω ω).card := h1.symm
      _ ≤ ∑ ω, ((B' ω).card + (bad ω).card) := Finset.sum_le_sum (fun ω _ => h3 ω)
      _ = ∑ ω, (B' ω).card + ∑ ω, (bad ω).card := Finset.sum_add_distrib
      _ ≤ q ^ (2 * d) * (B' ω0).card + P.card * G.card := by
          rw [← hcard]
          exact Nat.add_le_add h4 h2
      _ = (B' ω0).card * q ^ (2 * d) + P.card * G.card := by ring


/-- Three representatives below `M` of an arithmetic progression in `ZMod q` form an
arithmetic progression of natural numbers when `2 * M ≤ q + 1`. -/
theorem pieceD_val_add {q M : ℕ} [NeZero q] (hM : 2 * M ≤ q + 1) (a b : ZMod q)
    (ha : a.val < M) (hu : (a + b).val < M) (hv : (a + b + b).val < M) :
    a.val + (a + b + b).val = 2 * (a + b).val := by
  have hcast : ((a.val + (a + b + b).val : ℕ) : ZMod q) = ((2 * (a + b).val : ℕ) : ZMod q) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have h1 : a.val + (a + b + b).val < q := by omega
  have h2 : 2 * (a + b).val < q := by omega
  have := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this

/-- The parallelogram identity along a progression `x, u, v` with `x + v = 2 u`. -/
theorem pieceD_sq_identity (x u v : ℤ) (h : x + v = 2 * u) :
    2 * (u - x) ^ 2 = x ^ 2 + v ^ 2 - 2 * u ^ 2 := by
  linear_combination (-(2 * u - x + v)) * h

/-- The difference vector of a progression in the shell lies in the integer ball. -/
theorem pieceD_mem_ballZ {q d M ρ W : ℕ} [NeZero q] (hM : 2 * M ≤ q + 1)
    (x y : Fin d → ZMod q) (hx : x ∈ shellZ q d M ρ W) (hu : x + y ∈ shellZ q d M ρ W)
    (hv : x + y + y ∈ shellZ q d M ρ W) :
    (fun i => ((x i + y i).val : ℤ) - ((x i).val : ℤ)) ∈ ballZ d M W := by
  simp only [shellZ, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hx hu hv
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  simp only [ballZ, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun i => ?_, ?_⟩
  · have := hx1 i
    have := hu1 i
    constructor <;> omega
  · have hkey : ∀ i, 2 * (((x i + y i).val : ℤ) - ((x i).val : ℤ)) ^ 2 =
        ((x i).val : ℤ) ^ 2 + ((x i + y i + y i).val : ℤ) ^ 2 -
          2 * ((x i + y i).val : ℤ) ^ 2 := by
      intro i
      have h := pieceD_val_add hM (x i) (y i) (hx1 i) (hu1 i) (hv1 i)
      have h' : ((x i).val : ℤ) + ((x i + y i + y i).val : ℤ) = 2 * ((x i + y i).val : ℤ) := by
        exact_mod_cast h
      exact pieceD_sq_identity _ _ _ h'
    have hsum : 2 * ∑ i, (((x i + y i).val : ℤ) - ((x i).val : ℤ)) ^ 2 =
        ∑ i, ((x i).val : ℤ) ^ 2 + ∑ i, ((x i + y i + y i).val : ℤ) ^ 2 -
          2 * ∑ i, ((x i + y i).val : ℤ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => hkey i)
    have ex3 : ∑ i, ((x i).val : ℤ) ^ 2 < (ρ : ℤ) + W := by exact_mod_cast hx3
    have ev3 : ∑ i, ((x i + y i + y i).val : ℤ) ^ 2 < (ρ : ℤ) + W := by exact_mod_cast hv3
    have eu2 : (ρ : ℤ) ≤ ∑ i, ((x i + y i).val : ℤ) ^ 2 := by exact_mod_cast hu2
    linarith

/-- (D1) Three points of the shell in progression differ by a short integer vector. -/
theorem shellZ_triples_le (q d M ρ W : ℕ) [Fact q.Prime] (hM : 2 * M ≤ q + 1) :
    ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
      (fun p => p.1 ∈ shellZ q d M ρ W ∧ p.1 + p.2 ∈ shellZ q d M ρ W ∧
        p.1 + p.2 + p.2 ∈ shellZ q d M ρ W)).card ≤
      (shellZ q d M ρ W).card * (ballZ d M W).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p => (p.1, fun i => ((p.1 i + p.2 i).val : ℤ) - ((p.1 i).val : ℤ))) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨hx, hu, hv⟩ := hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hx, pieceD_mem_ballZ hM p.1 p.2 hx hu hv⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    refine Prod.ext rfl (funext fun i => ?_)
    have h3 := congrFun h2 i
    have h4 : (a i + b i).val = (a i + b' i).val := by omega
    exact add_left_cancel (ZMod.val_injective q h4)

/-- (D2) The integer shell embeds into the shell of `(ZMod q)^d`. -/
theorem shellN_card_le_shellZ (q d M ρ W : ℕ) [Fact q.Prime] (hM : M ≤ q) :
    (shellN d M ρ W).card ≤ (shellZ q d M ρ W).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun x i => ((x i : ℕ) : ZMod q)) ?_ ?_
  · intro x hx
    simp only [shellN, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_ofPred_eq] at hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    have hval : ∀ i, ((x i : ℕ) : ZMod q).val = x i :=
      fun i => ZMod.val_natCast_of_lt ((hx1 i).trans_le hM)
    simp only [shellZ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hval]
    exact ⟨hx1, hx2, hx3⟩
  · intro x hx x' hx' heq
    simp only [shellN, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_ofPred_eq] at hx hx'
    funext i
    have h := congrArg ZMod.val (congrFun heq i)
    simp only at h
    rwa [ZMod.val_natCast_of_lt ((hx.1 i).trans_le hM),
      ZMod.val_natCast_of_lt ((hx'.1 i).trans_le hM)] at h


/-- Each progression `(a, h)` gives two ordered pairs with a midpoint in `D`. -/
theorem two_P_le_T (D : Finset ℕ) (q : ℕ) :
    2 * ((D ×ˢ Finset.range q).filter
          (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D)).card ≤
      ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1 + p.2 = 2 * y)).card := by
  classical
  set P := (D ×ˢ Finset.range q).filter
    (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D) with hP
  set Tset := (D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1 + p.2 = 2 * y) with hTset
  have hmem : ∀ p ∈ P, p.1 ∈ D ∧ 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  let f1 : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 + 2 * p.2)
  let f2 : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 2 * p.2, p.1)
  have inj1 : Set.InjOn f1 (P : Set (ℕ × ℕ)) := by
    intro p _ p' _ h
    simp only [f1, Prod.mk.injEq] at h
    apply Prod.ext <;> omega
  have inj2 : Set.InjOn f2 (P : Set (ℕ × ℕ)) := by
    intro p _ p' _ h
    simp only [f2, Prod.mk.injEq] at h
    apply Prod.ext <;> omega
  have hdisj : Disjoint (P.image f1) (P.image f2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨p', hp', h⟩ := Finset.mem_image.mp hx2
    have h1 := (hmem p hp).2.1
    have h2 := (hmem p' hp').2.1
    simp only [f1, f2, Prod.mk.injEq] at h
    omega
  have hsub : P.image f1 ∪ P.image f2 ⊆ Tset := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
      rw [hTset, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1, h4⟩, p.1 + p.2, h3, by simp only [f1]; ring⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
      rw [hTset, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h4, h1⟩, p.1 + p.2, h3, by simp only [f2]; ring⟩
  calc 2 * P.card = (P.image f1).card + (P.image f2).card := by
        rw [Finset.card_image_of_injOn inj1, Finset.card_image_of_injOn inj2]; ring
    _ = (P.image f1 ∪ P.image f2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Tset.card := Finset.card_le_card hsub

/-- Integer form of the relative Behrend-Elkin extraction. -/
theorem gw_core (D : Finset ℕ) (d s g : ℕ) (hd : 1 ≤ d) (hs : d ≤ s ^ 2)
    (hsg : s ≤ g)
    (hT : ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1 + p.2 = 2 * y)).card ≤ D.card * g ^ d) :
    ∃ B ⊆ D, (∀ a h : ℕ, 0 < h → a ∈ B → a + h ∈ B → a + 2 * h ∉ B) ∧
      3 * d * D.card ≤ 8200 * s * g ^ 2 * 2 ^ d * B.card := by
  classical
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hs
      omega
    · exact h
  have hg1 : 1 ≤ g := le_trans hs1 hsg
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (D.sup id + 8 * g + 3)
  haveI : Fact q.Prime := ⟨hqp⟩
  have hDq : ∀ a ∈ D, a < q := by
    intro a ha
    have : a ≤ D.sup id := Finset.le_sup (f := id) ha
    omega
  obtain ⟨b, hb⟩ : ∃ b, b = q / (8 * g) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact Nat.div_pos (by omega) (by omega)
  have hbq : 8 * g * b ≤ q := by
    rw [hb]
    exact Nat.mul_div_le q (8 * g)
  have hqb : q < 16 * g * b := by
    have h := Nat.lt_mul_div_succ q (show 0 < 8 * g by omega)
    rw [← hb] at h
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = (q + 1) / 2 := ⟨_, rfl⟩
  have hM2 : 2 * M ≤ q + 1 := by omega
  have hqM : q ≤ 2 * M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMq : M ≤ q := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = d * b ^ 2 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]
    exact Nat.mul_pos hd (pow_pos hb1 2)
  obtain ⟨ρ, hρ⟩ := shellN_exists d M W s hM1 hW1 hs
  have hNS := shellN_card_le_shellZ q d M ρ W hMq
  obtain ⟨B, hBD, hfree, havg⟩ := avg_core q d D hDq (shellZ q d M ρ W)
  refine ⟨B, hBD, hfree, ?_⟩
  have hG := shellZ_triples_le q d M ρ W hM2
  have hball := ballZ_card_le d b W M hb1 (le_of_eq hW)
  have hP2 := le_trans (two_P_le_T D q) hT
  generalize ((D ×ˢ Finset.range q).filter
    (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ D ∧ p.1 + 2 * p.2 ∈ D)).card = P at havg hP2
  generalize ((Finset.univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter
      (fun p => p.1 ∈ shellZ q d M ρ W ∧ p.1 + p.2 ∈ shellZ q d M ρ W ∧
        p.1 + p.2 + p.2 ∈ shellZ q d M ρ W)).card = G at havg hG
  generalize (shellZ q d M ρ W).card = S at havg hG hNS
  generalize (shellN d M ρ W).card = S0 at hρ hNS
  generalize (ballZ d M W).card = V at hG hball
  generalize D.card = n at havg hP2 ⊢
  generalize B.card = β at havg ⊢
  have hGle : G ≤ S * (8 * b) ^ d := le_trans hG (Nat.mul_le_mul_left _ hball)
  have hgbq : (g * (8 * b)) ^ d ≤ q ^ d := Nat.pow_le_pow_left (by nlinarith [hbq]) d
  have h2PG : 2 * (P * G) ≤ n * q ^ d * S := by
    calc 2 * (P * G) = (2 * P) * G := by ring
      _ ≤ (n * g ^ d) * (S * (8 * b) ^ d) := Nat.mul_le_mul hP2 hGle
      _ = n * (g * (8 * b)) ^ d * S := by rw [mul_pow]; ring
      _ ≤ n * q ^ d * S := by gcongr
  have h1 : n * q ^ d * S ≤ 2 * (β * q ^ (2 * d)) := by
    generalize n * q ^ d * S = X at havg h2PG ⊢
    generalize β * q ^ (2 * d) = Y at havg ⊢
    generalize P * G = Z at havg h2PG
    omega
  have hqpos : 0 < q ^ d := pow_pos hqp.pos d
  have h2 : n * S ≤ 2 * β * q ^ d := by
    have hpow : q ^ (2 * d) = q ^ d * q ^ d := by rw [two_mul, pow_add]
    rw [hpow] at h1
    have h1' : q ^ d * (n * S) ≤ q ^ d * (2 * β * q ^ d) := by
      calc q ^ d * (n * S) = n * q ^ d * S := by ring
        _ ≤ 2 * (β * (q ^ d * q ^ d)) := h1
        _ = q ^ d * (2 * β * q ^ d) := by ring
    exact Nat.le_of_mul_le_mul_left h1' hqpos
  have hqd : q ^ d ≤ 2 ^ d * M ^ d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hqM d
  have h3 : M ^ d * (3 * W * n) ≤ M ^ d * (8 * (4 * s * M ^ 2 + W) * 2 ^ d * β) := by
    calc M ^ d * (3 * W * n) = (3 * W * M ^ d) * n := by ring
      _ ≤ (4 * (4 * s * M ^ 2 + W) * S0) * n := Nat.mul_le_mul_right _ hρ
      _ ≤ (4 * (4 * s * M ^ 2 + W) * S) * n := by gcongr
      _ = 4 * (4 * s * M ^ 2 + W) * (n * S) := by ring
      _ ≤ 4 * (4 * s * M ^ 2 + W) * (2 * β * q ^ d) := by gcongr
      _ ≤ 4 * (4 * s * M ^ 2 + W) * (2 * β * (2 ^ d * M ^ d)) := by gcongr
      _ = M ^ d * (8 * (4 * s * M ^ 2 + W) * 2 ^ d * β) := by ring
  have h4 : 3 * W * n ≤ 8 * (4 * s * M ^ 2 + W) * 2 ^ d * β :=
    Nat.le_of_mul_le_mul_left h3 (pow_pos hM1 d)
  have hM16 : M ≤ 16 * g * b := le_trans hMq hqb.le
  have hMsq : M ^ 2 ≤ 256 * g ^ 2 * b ^ 2 := by
    calc M ^ 2 ≤ (16 * g * b) ^ 2 := Nat.pow_le_pow_left hM16 2
      _ = 256 * g ^ 2 * b ^ 2 := by ring
  have hdsg : d ≤ s * g ^ 2 := by
    calc d ≤ s ^ 2 := hs
      _ = s * s := sq s
      _ ≤ s * g ^ 2 := Nat.mul_le_mul_left _ (le_trans hsg (Nat.le_self_pow (by norm_num) g))
  have h5 : 4 * s * M ^ 2 + W ≤ 1025 * s * g ^ 2 * b ^ 2 := by
    calc 4 * s * M ^ 2 + W ≤ 4 * s * (256 * g ^ 2 * b ^ 2) + (s * g ^ 2) * b ^ 2 := by
          rw [hW]
          gcongr
      _ = 1025 * s * g ^ 2 * b ^ 2 := by ring
  have h6 : b ^ 2 * (3 * d * n) ≤ b ^ 2 * (8200 * s * g ^ 2 * 2 ^ d * β) := by
    calc b ^ 2 * (3 * d * n) = 3 * W * n := by rw [hW]; ring
      _ ≤ 8 * (4 * s * M ^ 2 + W) * 2 ^ d * β := h4
      _ ≤ 8 * (1025 * s * g ^ 2 * b ^ 2) * 2 ^ d * β := by gcongr
      _ = b ^ 2 * (8200 * s * g ^ 2 * 2 ^ d * β) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (pow_pos hb1 2)


/-- Choice of the dimension `d`, the window `s` and the base `g` for a degree bound `τ`. -/
theorem params (τ : ℝ) (hτ : 2 ≤ τ) :
    ∃ d s g : ℕ, 1 ≤ d ∧ d ≤ s ^ 2 ∧ s ≤ g ∧ τ ≤ (g : ℝ) ^ d ∧
      Real.sqrt (Real.logb 2 τ) * (8200 * (s : ℝ) * (g : ℝ) ^ 2 * (2 : ℝ) ^ d) ^ 2 ≤
        9 * 1049600 ^ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (4 * Real.sqrt (2 * Real.logb 2 τ)) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.logb 2 τ := ⟨_, rfl⟩
  rw [← hLdef]
  have hτ0 : 0 < τ := by linarith
  have hτL : (2:ℝ) ^ L = τ := by
    rw [hLdef]
    exact Real.rpow_logb (by norm_num) (by norm_num) hτ0
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) hτ0]
    simpa using hτ
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Real.sqrt (2 * L) := ⟨_, rfl⟩
  rw [← hlam]
  have hlam_sq : lam ^ 2 = 2 * L := by
    rw [hlam]
    exact Real.sq_sqrt (by linarith)
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    exact Real.sqrt_nonneg _
  have hlam1 : 1 ≤ lam := by nlinarith
  have hsqrtL : Real.sqrt L ≤ lam := by
    rw [hlam]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, d = ⌈lam⌉₊ := ⟨_, rfl⟩
  have hd_ge : lam ≤ d := by
    rw [hd]
    exact Nat.le_ceil lam
  have hd_lt : (d:ℝ) < lam + 1 := by
    rw [hd]
    exact Nat.ceil_lt_add_one hlam0
  have hd1 : 1 ≤ d := by
    have : (1:ℝ) ≤ d := le_trans hlam1 hd_ge
    exact_mod_cast this
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt d + 1 := ⟨_, rfl⟩
  have hsd : d ≤ s ^ 2 := by
    have h := Nat.lt_succ_sqrt d
    rw [hs, sq]
    exact h.le
  have hs4 : s ^ 2 ≤ 4 * d := by
    have h1 := Nat.sqrt_le d
    have h2 := Nat.sqrt_le_self d
    rw [hs]
    nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = (2:ℝ) ^ lam := ⟨_, rfl⟩
  have hPpos : 0 < P := by
    rw [hP]
    positivity
  have hP_ge : lam + 1 ≤ P := by
    have h := one_add_mul_self_le_rpow_one_add (show (-1:ℝ) ≤ 1 by norm_num) hlam1
    rw [hP]
    norm_num at h ⊢
    linarith
  have hdP : (d:ℝ) ≤ P := by linarith
  have h2d : (2:ℝ) ^ d ≤ 2 * P := by
    have h : (2:ℝ) ^ (d:ℝ) ≤ (2:ℝ) ^ (lam + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_lt.le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one, ← hP] at h
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = τ ^ ((1:ℝ) / d) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hxd : x ^ d = τ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, one_div_mul_cancel hdpos.ne',
      Real.rpow_one]
  obtain ⟨R, hR⟩ : ∃ R, R = (2:ℝ) ^ (lam / 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    positivity
  have hRsq : R ^ 2 = P := by
    rw [hR, hP, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hx_le : x ≤ R := by
    rw [hx, hR, ← hτL, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_one_div, div_le_iff₀ hdpos]
    nlinarith
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = ⌈x⌉₊ := ⟨_, rfl⟩
  have hg0_ge : x ≤ g0 := by
    rw [hg0]
    exact Nat.le_ceil x
  have hg0_lt : (g0:ℝ) < x + 1 := by
    rw [hg0]
    exact Nat.ceil_lt_add_one (by linarith)
  have hg0sq : (g0:ℝ) ^ 2 ≤ 4 * P := by
    have h1 : (g0:ℝ) ≤ 2 * R := by linarith
    have h0 : (0:ℝ) ≤ g0 := by positivity
    nlinarith
  have hs_sq : (s:ℝ) ^ 2 ≤ 4 * P := by
    have h : ((s ^ 2 : ℕ) : ℝ) ≤ ((4 * d : ℕ) : ℝ) := by exact_mod_cast hs4
    push_cast at h
    linarith
  refine ⟨d, s, max g0 s, hd1, hsd, le_max_right _ _, ?_, ?_⟩
  · calc τ = x ^ d := hxd.symm
      _ ≤ (g0:ℝ) ^ d := pow_le_pow_left₀ (by linarith) hg0_ge d
      _ ≤ ((max g0 s : ℕ) : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_max_left g0 s) d
  · have hg_sq : ((max g0 s : ℕ) : ℝ) ^ 2 ≤ 4 * P := by
      rcases max_cases g0 s with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
    have hP4 : (2:ℝ) ^ (4 * lam) = P ^ 4 := by
      rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hP4]
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ((max g0 s : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = (s:ℝ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2:ℝ) ^ d := ⟨_, rfl⟩
    have hE0 : 0 < E := by
      rw [hE]
      positivity
    have hG0 : 0 ≤ G := by
      rw [hG]
      positivity
    have hS0 : 0 ≤ S2 := by
      rw [hS2]
      positivity
    have hsq0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    have hsqd : Real.sqrt L ≤ d := le_trans hsqrtL hd_ge
    have hLHS : Real.sqrt L * (8200 * (s : ℝ) * ((max g0 s : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d) ^ 2
        = Real.sqrt L * (8200 ^ 2 * S2 * G ^ 2 * E ^ 2) := by
      rw [hG, hS2, hE]
      ring
    rw [hLHS]
    have hS2d : S2 ≤ 4 * d := by
      rw [hS2]
      exact_mod_cast hs4
    have hG4 : G ≤ 4 * P := by
      rw [hG]
      exact hg_sq
    have hE2 : E ≤ 2 * P := by
      rw [hE]
      exact h2d
    have hG2 : G ^ 2 ≤ (4 * P) ^ 2 := pow_le_pow_left₀ hG0 hG4 2
    have hE22 : E ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hE0.le hE2 2
    calc Real.sqrt L * (8200 ^ 2 * S2 * G ^ 2 * E ^ 2)
        ≤ d * (8200 ^ 2 * (4 * d) * (4 * P) ^ 2 * (2 * P) ^ 2) := by gcongr
      _ = 8200 ^ 2 * 256 * (d:ℝ) ^ 2 * P ^ 4 := by ring
      _ ≤ 9 * 1049600 ^ 2 * (d : ℝ) ^ 2 * P ^ 4 := by
          have h : (0:ℝ) ≤ (d:ℝ) ^ 2 * P ^ 4 := by positivity
          nlinarith

end E142GW

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4.H3 := by
  intro K N A D hDA hne hprem
  obtain ⟨T, hT⟩ : ∃ T, T = ((D ×ˢ D).filter (fun p => ∃ y ∈ D, p.1+p.2=2*y)).card := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = max (2:ℝ) ((T:ℝ)/D.card) := ⟨_, rfl⟩
  have hprem' : (A.card:ℝ)^3*(2:ℝ)^(4*Real.sqrt (2*Real.logb 2 τ)) ≤ (K:ℝ)*N*D.card^2*Real.sqrt (Real.logb 2 τ) := by
    rw [hτ, hT]
    exact hprem
  obtain ⟨d, s, g, hd1, hs, hsg, hτg, hstar⟩ := E142GW.params τ (by rw [hτ]; exact le_max_left _ _)
  have hn : 0 < D.card := hne.card_pos
  have hnR : (0:ℝ) < D.card := by exact_mod_cast hn
  have hTn : T ≤ D.card * g ^ d := by
    have h1 : (T:ℝ)/D.card ≤ (g:ℝ)^d := le_trans (by rw [hτ]; exact le_max_right _ _) hτg
    rw [div_le_iff₀ hnR] at h1
    have h2 : (T:ℝ) ≤ ((D.card * g ^ d : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  rw [hT] at hTn
  obtain ⟨B, hBD, hfree, hcore⟩ := E142GW.gw_core D d s g hd1 hs hsg hTn
  have hBpos : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · rw [h0] at hcore
      have h3 : 0 < 3 * d * D.card := by positivity
      omega
    · exact h0
  refine ⟨B, hBD.trans hDA, Finset.card_pos.mp hBpos, hfree, ?_⟩
  have hcoreR : 3 * (d:ℝ) * D.card ≤ 8200 * (s:ℝ) * (g:ℝ) ^ 2 * (2:ℝ) ^ d * B.card := by
    exact_mod_cast hcore
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2:ℝ)^(4*Real.sqrt (2*Real.logb 2 τ)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (Real.logb 2 τ) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 8200 * (s:ℝ) * (g:ℝ) ^ 2 * (2:ℝ) ^ d := ⟨_, rfl⟩
  rw [← hE, ← hR] at hprem' hstar
  rw [← hX] at hstar hcoreR
  have hE0 : 0 < E := by
    rw [hE]
    positivity
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Real.sqrt_nonneg _
  have hdR : (0:ℝ) < d := by exact_mod_cast hd1
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hKN : (0:ℝ) ≤ (K:ℝ) * N := by positivity
  have h1 : (3 * (d:ℝ) * D.card) ^ 2 ≤ (X * B.card) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcoreR 2
  have h2 : 9 * (d:ℝ) ^ 2 * ((A.card:ℝ)^3 * E) ≤ 9 * (d:ℝ) ^ 2 * ((K:ℝ)*N*D.card^2*R) :=
    mul_le_mul_of_nonneg_left hprem' (by positivity)
  have h3 : (K:ℝ) * N * R * (3 * (d:ℝ) * D.card) ^ 2 ≤ (K:ℝ) * N * R * (X * B.card) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (K:ℝ) * N * (B.card:ℝ) ^ 2 * (R * X ^ 2) ≤
      (K:ℝ) * N * (B.card:ℝ) ^ 2 * (9 * 1049600 ^ 2 * (d : ℝ) ^ 2 * E) :=
    mul_le_mul_of_nonneg_left hstar (by positivity)
  have h5 : (9 * (d:ℝ) ^ 2 * E) * (A.card:ℝ)^3 ≤
      (9 * (d:ℝ) ^ 2 * E) * (1049600^2 * (K:ℝ) * N * (B.card:ℝ)^2) := by
    calc (9 * (d:ℝ) ^ 2 * E) * (A.card:ℝ)^3 = 9 * (d:ℝ) ^ 2 * ((A.card:ℝ)^3 * E) := by ring
      _ ≤ 9 * (d:ℝ) ^ 2 * ((K:ℝ)*N*D.card^2*R) := h2
      _ = (K:ℝ) * N * R * (3 * (d:ℝ) * D.card) ^ 2 := by ring
      _ ≤ (K:ℝ) * N * R * (X * B.card) ^ 2 := h3
      _ = (K:ℝ) * N * (B.card:ℝ) ^ 2 * (R * X ^ 2) := by ring
      _ ≤ (K:ℝ) * N * (B.card:ℝ) ^ 2 * (9 * 1049600 ^ 2 * (d : ℝ) ^ 2 * E) := h4
      _ = (9 * (d:ℝ) ^ 2 * E) * (1049600^2 * (K:ℝ) * N * (B.card:ℝ)^2) := by ring
  have h6 : (A.card:ℝ)^3 ≤ 1049600^2 * (K:ℝ) * N * (B.card:ℝ)^2 :=
    le_of_mul_le_mul_left h5 (by positivity)
  exact_mod_cast h6
