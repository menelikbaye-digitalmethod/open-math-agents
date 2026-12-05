import OMAStatements.S_opg_the_robustness_of_the_tensor_product_0

/-!
Proof of `opg-the-robustness-of-the-tensor-product-0` (Goldreich–Meir / Valiant obstruction):
There exist families of good binary linear codes `R k, C k` of growing lengths such that
`rowColumnAverage (R k) (C k) M / tensorDistance (R k) (C k) M → 0`.

Construction:
1. For `m = 100 * (k + 1)`, `n = 2 * m`, `d = 10 * (k + 1)`, consider systematic codes
   `R(A) = {(u, u A) | u ∈ F_2^m}` and `C(A) = {(A v, v) | v ∈ F_2^m}` for `A ∈ F_2^{m × m}`.
2. Both `R(A)` and `C(A)` have dimension `m` (rate `1/2 ≥ 1/1000`).
3. Counting bad matrices `A` over `F_2^{m × m}` via the product-sum bound
   `∑_{x : Word (2m)} (1/4)^(wt x) = (5/4)^(2m)` shows that strictly fewer than `2^(m^2)` matrices
   fail minimum distance `≥ d` in `R(A)` or `C(A)`, so there exists `A` where both `R(A)` and
   `C(A)` have minimum distance `≥ d` (relative distance `≥ 1/20 ≥ 1/1000`).
4. Define `W_R = [I_m | A; 0 | 0]` (every row in `R(A)`) and `W_C = [0 | A; 0 | I_m]` (every
   column in `C(A)`). Over `ZMod 2`, `W_R + W_C = I_{2m}`.
5. Take `M = W_R`:
   - Every row of `M` lies in `R(A)` (distance `0`), and every column differs from the
     corresponding column of `W_C ∈ C(A)` in 1 coordinate (relative distance `≤ 1 / (2m)`), so
     `rowColumnAverage (R A) (C A) M ≤ 1 / (4m)`.
   - For any `Z ∈ tensorCode (R A) (C A)`, `A' = M + Z` has all rows in `R(A)`, `B' = W_C + Z`
     has all columns in `C(A)`, and `A' + B' = I_{2m}`. If `A'` had `< d - 1` nonzero rows, every
     column of `B' = A' + I_{2m}` would have weight `< d`, forcing `B' = 0`, hence `A' = I_{2m}`
     with `2m` nonzero rows, contradiction. Thus `A'` has `≥ d - 1` nonzero rows, each of weight
     `≥ d`, giving `tensorDistance (R A) (C A) M ≥ (d - 1) * d / (2m)^2 ≥ 9 / 4000`.
-/

namespace OpgTensorRobustness

open OMA.S_opg_the_robustness_of_the_tensor_product_0
open scoped BigOperators

/-! ### Section 1: Systematic codes `codeR A` and `codeC A` -/

private def encR {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Word m →ₗ[ZMod 2] Word (2 * m) where
  toFun u i :=
    if h : i.val < m then u ⟨i.val, h⟩
    else ∑ r : Fin m, u r * A r ⟨i.val - m, by omega⟩
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    split_ifs with h
    · rfl
    · simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · rfl
    · simp only [mul_assoc, Finset.mul_sum]

private def encC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Word m →ₗ[ZMod 2] Word (2 * m) where
  toFun v i :=
    if h : i.val < m then ∑ c : Fin m, A ⟨i.val, h⟩ c * v c
    else v ⟨i.val - m, by omega⟩
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    split_ifs with h
    · simp only [mul_add, Finset.sum_add_distrib]
    · rfl
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rfl

private lemma encR_injective {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Function.Injective (encR A) := by
  intro u v huv
  ext r
  have h := congrFun huv ⟨r.val, by omega⟩
  simpa [encR, r.isLt] using h

private lemma encC_injective {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Function.Injective (encC A) := by
  intro u v huv
  ext c
  have h := congrFun huv ⟨m + c.val, by omega⟩
  have hnot : ¬ (m + c.val < m) := by omega
  have hsub : m + c.val - m = c.val := by omega
  simpa [encC, hnot, hsub] using h

private def codeR {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : Code (2 * m) :=
  LinearMap.range (encR A)

private def codeC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : Code (2 * m) :=
  LinearMap.range (encC A)

private lemma finrank_codeR {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Module.finrank (ZMod 2) (codeR A) = m := by
  unfold codeR
  rw [LinearMap.finrank_range_of_inj (encR_injective A)]
  simp [Word]

private lemma finrank_codeC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Module.finrank (ZMod 2) (codeC A) = m := by
  unfold codeC
  rw [LinearMap.finrank_range_of_inj (encC_injective A)]
  simp [Word]

/-! ### Section 2: Counting lemma for existence of simultaneously good `codeR A` and `codeC A` -/

private lemma card_matrices_row_mul_eq {m : ℕ} {u w : Word m} (hu : u ≠ 0) :
    (Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
      (fun j => ∑ r : Fin m, u r * A r j) = w).card = 2 ^ ((m - 1) * m) := by
  have hex : ∃ i₀ : Fin m, u i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀1 : u i₀ = 1 := by
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h2 (u i₀) hi₀
  let S := {A : Matrix (Fin m) (Fin m) (ZMod 2) // (fun j => ∑ r : Fin m, u r * A r j) = w}
  let T := Matrix {i : Fin m // i ≠ i₀} (Fin m) (ZMod 2)
  let e : S ≃ T :=
    { toFun := fun A i j => A.val i.val j
      invFun := fun B =>
        ⟨fun i j =>
          if h : i = i₀ then w j - ∑ r : {r : Fin m // r ≠ i₀}, u r.val * B r j
          else B ⟨i, h⟩ j,
          by
            ext j
            rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
            simp only [↓reduceDIte, hi₀1, one_mul]
            have hsum : (∑ r : {r : Fin m // r ≠ i₀}, u r.val *
                (if h : r.val = i₀ then w j - ∑ r' : {r' : Fin m // r' ≠ i₀}, u r'.val * B r' j
                 else B ⟨r.val, h⟩ j)) =
                ∑ r : {r : Fin m // r ≠ i₀}, u r.val * B r j := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [r.property]
            rw [hsum, sub_add_cancel]⟩
      left_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        ext i j
        by_cases h : i = i₀
        · subst h
          simp only [↓reduceDIte]
          have hAj := congrFun hA i
          have hAj' := congrFun hA j
          rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hAj'
          rw [hi₀1, one_mul] at hAj'
          rw [← hAj']
          ring
        · simp [h]
      right_inv := by
        intro B
        ext ⟨i, hi⟩ j
        simp [hi] }
  have hcardS : Fintype.card S = (Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
      (fun j => ∑ r : Fin m, u r * A r j) = w).card := by
    rw [Fintype.card_subtype]
  rw [← hcardS, Fintype.card_congr e]
  simp only [T, Matrix, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← pow_mul, mul_comm]

private lemma card_matrices_col_mul_eq {m : ℕ} {v w : Word m} (hv : v ≠ 0) :
    (Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
      (fun i => ∑ c : Fin m, A i c * v c) = w).card = 2 ^ ((m - 1) * m) := by
  have hbij : (Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
      (fun i => ∑ c : Fin m, A i c * v c) = w).card =
      (Finset.univ.filter fun B : Matrix (Fin m) (Fin m) (ZMod 2) =>
        (fun j => ∑ r : Fin m, v r * B r j) = w).card := by
    refine Finset.card_bij (fun A _ => Matrix.transpose A) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      ext j
      have := congrFun hA j
      simpa [Matrix.transpose_apply, mul_comm] using this
    · intro A₁ _ A₂ _ h
      exact Matrix.transpose_injective h
    · intro B hB
      refine ⟨Matrix.transpose B, ?_, Matrix.transpose_transpose B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      ext i
      have := congrFun hB i
      simpa [Matrix.transpose_apply, mul_comm] using this
  rw [hbij]
  exact card_matrices_row_mul_eq hv

private lemma hammingNorm_concat {m : ℕ} (u v : Word m) :
    hammingNorm (fun i : Fin (2 * m) =>
      if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by omega⟩) =
    hammingNorm u + hammingNorm v := by
  simp only [hammingNorm, Finset.card_filter]
  let equiv : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (two_mul m).symm)
  rw [← Equiv.sum_comp equiv]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hval : (equiv (Sum.inl r)).val = r.val := by simp [equiv]
    have hlt : (equiv (Sum.inl r)).val < m := by rw [hval]; exact r.isLt
    have hfin : (⟨(equiv (Sum.inl r)).val, hlt⟩ : Fin m) = r := Fin.ext hval
    simp [hlt, hfin]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hval : (equiv (Sum.inr j)).val = m + j.val := by simp [equiv]; omega
    have hnot : ¬ (equiv (Sum.inr j)).val < m := by rw [hval]; omega
    have hfin : (⟨(equiv (Sum.inr j)).val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    simp [hnot, hfin]

private lemma hammingNorm_encR {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (u : Word m) :
    hammingNorm (encR A u) = hammingNorm u + hammingNorm (fun j : Fin m => ∑ r : Fin m, u r * A r j) :=
  hammingNorm_concat u (fun j => ∑ r : Fin m, u r * A r j)

private lemma hammingNorm_encC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (v : Word m) :
    hammingNorm (encC A v) = hammingNorm (fun i : Fin m => ∑ c : Fin m, A i c * v c) + hammingNorm v :=
  hammingNorm_concat (fun i => ∑ c : Fin m, A i c * v c) v

private lemma card_pair_low_weight_bound (m d : ℕ) :
    ((Finset.univ.filter fun p : Word m × Word m =>
      hammingNorm p.1 + hammingNorm p.2 < d).card : ℝ) ≤ (5 / 4 : ℝ) ^ (2 * m) * (4 : ℝ) ^ d := by
  let e : Word m × Word m ≃ Word (2 * m) :=
    { toFun := fun p i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
      invFun := fun x => (fun r => x ⟨r.val, by omega⟩, fun j => x ⟨m + j.val, by omega⟩)
      left_inv := by
        rintro ⟨u, v⟩
        apply Prod.ext
        · ext r; simp [r.isLt]
        · ext j
          have hnot : ¬ (m + j.val < m) := by omega
          have hsub : m + j.val - m = j.val := by omega
          simp [hnot, hsub]
      right_inv := by
        intro x
        ext i
        by_cases h : i.val < m
        · simp [h]
        · have hsub : m + (i.val - m) = i.val := by omega
          simp [h, hsub] }
  have hwt : ∀ p : Word m × Word m, hammingNorm (e p) = hammingNorm p.1 + hammingNorm p.2 :=
    fun ⟨u, v⟩ => hammingNorm_concat u v
  have hcard_eq : (Finset.univ.filter fun p : Word m × Word m =>
      hammingNorm p.1 + hammingNorm p.2 < d).card =
      (Finset.univ.filter fun x : Word (2 * m) => hammingNorm x < d).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [hwt p]
    · intro p₁ _ p₂ _ h; exact e.injective h
    · intro x hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have := hwt (e.symm x)
      rw [e.apply_symm_apply] at this
      omega
  rw [hcard_eq]
  set B := Finset.univ.filter fun x : Word (2 * m) => hammingNorm x < d
  have hsum_all : ∑ x : Word (2 * m), ((1 / 4 : ℝ) ^ (hammingNorm x)) = (5 / 4 : ℝ) ^ (2 * m) := by
    have hterm : ∀ x : Word (2 * m),
        ((1 / 4 : ℝ) ^ (hammingNorm x)) =
        ∏ i : Fin (2 * m), (if x i = 0 then (1 : ℝ) else 1 / 4) := by
      intro x
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * m)) (b : ZMod 2) => if b = 0 then (1 : ℝ) else 1 / 4)]
    have hcol : (∑ b : ZMod 2, if b = 0 then (1 : ℝ) else 1 / 4) = 5 / 4 := by
      change (∑ b : Fin 2, if b = 0 then (1 : ℝ) else 1 / 4) = 5 / 4
      rw [Fin.sum_univ_two]
      norm_num
    rw [Finset.prod_congr rfl (fun _ _ => hcol), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle1 : (B.card : ℝ) * (1 / 4 : ℝ) ^ d ≤ ∑ x ∈ B, (1 / 4 : ℝ) ^ (hammingNorm x) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hx)
  have hle2 : ∑ x ∈ B, (1 / 4 : ℝ) ^ (hammingNorm x) ≤
      ∑ x : Word (2 * m), (1 / 4 : ℝ) ^ (hammingNorm x) :=
    Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
  have hle3 : (B.card : ℝ) * (1 / 4 : ℝ) ^ d ≤ (5 / 4 : ℝ) ^ (2 * m) := by
    linarith [hsum_all]
  have hinv : (1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  calc (B.card : ℝ) = (B.card : ℝ) * (1 / 4 : ℝ) ^ d * (4 : ℝ) ^ d := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ (5 / 4 : ℝ) ^ (2 * m) * (4 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hle3 (by positivity)

private lemma exists_good_matrix (k : ℕ) :
    let m := 100 * (k + 1)
    let d := 10 * (k + 1)
    ∃ A : Matrix (Fin m) (Fin m) (ZMod 2),
      (∀ x ∈ codeR A, x ≠ 0 → d ≤ hammingNorm x) ∧
      (∀ y ∈ codeC A, y ≠ 0 → d ≤ hammingNorm y) := by
  intro m d
  have hm_pos : 1 ≤ m := by omega
  let BadR : Finset (Matrix (Fin m) (Fin m) (ZMod 2)) :=
    Finset.univ.filter fun A => ∃ u : Word m, u ≠ 0 ∧ hammingNorm (encR A u) < d
  let BadC : Finset (Matrix (Fin m) (Fin m) (ZMod 2)) :=
    Finset.univ.filter fun A => ∃ v : Word m, v ≠ 0 ∧ hammingNorm (encC A v) < d
  let LowPairs : Finset (Word m × Word m) :=
    Finset.univ.filter fun p => hammingNorm p.1 + hammingNorm p.2 < d
  have hBadR_sub : BadR ⊆ LowPairs.biUnion fun p =>
      if p.1 ≠ 0 then Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
        (fun j => ∑ r : Fin m, p.1 r * A r j) = p.2
      else ∅ := by
    intro A hA
    simp only [BadR, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨u, hu, hlt⟩
    rw [hammingNorm_encR] at hlt
    rw [Finset.mem_biUnion]
    refine ⟨(u, fun j => ∑ r : Fin m, u r * A r j), ?_, ?_⟩
    · simp only [LowPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · simp [hu]
  have hBadR_card : BadR.card ≤ LowPairs.card * 2 ^ ((m - 1) * m) := by
    calc BadR.card
        ≤ (LowPairs.biUnion fun p =>
            if p.1 ≠ 0 then Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
              (fun j => ∑ r : Fin m, p.1 r * A r j) = p.2
            else ∅).card := Finset.card_le_card hBadR_sub
      _ ≤ ∑ p ∈ LowPairs, (if p.1 ≠ 0 then
            Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
              (fun j => ∑ r : Fin m, p.1 r * A r j) = p.2
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ LowPairs, 2 ^ ((m - 1) * m) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp
          · exact le_of_eq (card_matrices_row_mul_eq hp)
          · simp
      _ = LowPairs.card * 2 ^ ((m - 1) * m) := by simp
  have hBadC_sub : BadC ⊆ LowPairs.biUnion fun p =>
      if p.2 ≠ 0 then Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
        (fun i => ∑ c : Fin m, A i c * p.2 c) = p.1
      else ∅ := by
    intro A hA
    simp only [BadC, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨v, hv, hlt⟩
    rw [hammingNorm_encC] at hlt
    rw [Finset.mem_biUnion]
    refine ⟨(fun i => ∑ c : Fin m, A i c * v c, v), ?_, ?_⟩
    · simp only [LowPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · simp [hv]
  have hBadC_card : BadC.card ≤ LowPairs.card * 2 ^ ((m - 1) * m) := by
    calc BadC.card
        ≤ (LowPairs.biUnion fun p =>
            if p.2 ≠ 0 then Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
              (fun i => ∑ c : Fin m, A i c * p.2 c) = p.1
            else ∅).card := Finset.card_le_card hBadC_sub
      _ ≤ ∑ p ∈ LowPairs, (if p.2 ≠ 0 then
            Finset.univ.filter fun A : Matrix (Fin m) (Fin m) (ZMod 2) =>
              (fun i => ∑ c : Fin m, A i c * p.2 c) = p.1
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ LowPairs, 2 ^ ((m - 1) * m) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp
          · exact le_of_eq (card_matrices_col_mul_eq hp)
          · simp
      _ = LowPairs.card * 2 ^ ((m - 1) * m) := by simp
  -- Show 2 * LowPairs.card < 2 ^ m
  have hlow_lt : 2 * LowPairs.card < 2 ^ m := by
    have hbound := card_pair_low_weight_bound m d
    have hstep : (5 / 4 : ℝ) ^ 20 * (4 : ℝ) < (2 : ℝ) ^ 9 := by norm_num
    have hpow : (5 / 4 : ℝ) ^ (2 * m) * (4 : ℝ) ^ d < (2 : ℝ) ^ (90 * (k + 1)) := by
      have hm2 : 2 * m = 20 * (10 * (k + 1)) := by omega
      have hd1 : d = 10 * (k + 1) := rfl
      have h90 : 90 * (k + 1) = 9 * (10 * (k + 1)) := by omega
      rw [hm2, hd1, h90, pow_mul (5 / 4 : ℝ) 20, pow_mul (2 : ℝ) 9, ← mul_pow]
      exact pow_lt_pow_left₀ hstep (by positivity) (by omega)
    have hreal : (2 * LowPairs.card : ℝ) < (2 : ℝ) ^ m := by
      have h2m : (2 : ℝ) * (2 : ℝ) ^ (90 * (k + 1)) < (2 : ℝ) ^ m := by
        rw [← pow_succ']
        have hexp : 90 * (k + 1) + 1 < m := by omega
        exact pow_lt_pow_right₀ (by norm_num) hexp
      linarith
    exact_mod_cast hreal
  have htot_lt : (BadR ∪ BadC).card < Fintype.card (Matrix (Fin m) (Fin m) (ZMod 2)) := by
    have hcard_all : Fintype.card (Matrix (Fin m) (Fin m) (ZMod 2)) = 2 ^ (m * m) := by
      let eM : Matrix (Fin m) (Fin m) (ZMod 2) ≃ (Fin m × Fin m → ZMod 2) :=
        (Equiv.curry (Fin m) (Fin m) (ZMod 2)).symm
      rw [Fintype.card_congr eM]
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin]
    rw [hcard_all]
    have hsplit_pow : 2 ^ (m * m) = 2 ^ m * 2 ^ ((m - 1) * m) := by
      rw [← pow_add]
      congr 1
      have : m + (m - 1) * m = (1 + (m - 1)) * m := by ring
      rw [this, Nat.add_sub_of_le hm_pos]
    rw [hsplit_pow]
    calc (BadR ∪ BadC).card
        ≤ BadR.card + BadC.card := Finset.card_union_le BadR BadC
      _ ≤ LowPairs.card * 2 ^ ((m - 1) * m) + LowPairs.card * 2 ^ ((m - 1) * m) :=
          Nat.add_le_add hBadR_card hBadC_card
      _ = (2 * LowPairs.card) * 2 ^ ((m - 1) * m) := by ring
      _ < 2 ^ m * 2 ^ ((m - 1) * m) :=
          Nat.mul_lt_mul_of_pos_right hlow_lt (by positivity)
  have hlt_univ : (BadR ∪ BadC).card < (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).card := by
    simpa only [Finset.card_univ] using htot_lt
  obtain ⟨A, -, hAnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨A, ?_, ?_⟩
  · intro x hx hx0
    rcases hx with ⟨u, rfl⟩
    have hu0 : u ≠ 0 := by intro h; apply hx0; simp [h]
    by_contra hlt
    apply hAnot
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, u, hu0, not_le.mp hlt⟩)
  · intro y hy hy0
    rcases hy with ⟨v, rfl⟩
    have hv0 : v ≠ 0 := by intro h; apply hy0; simp [h]
    by_contra hlt
    apply hAnot
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, v, hv0, not_le.mp hlt⟩)

/-! ### Section 3: Explicit splitting `W_R + W_C = I_{2m}` and tensor-distance lower bound -/

private def matWR {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : BinaryMatrix (2 * m) (2 * m) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then (if i.val = j.val then 1 else 0)
      else A ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else 0

private def matWC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) : BinaryMatrix (2 * m) (2 * m) :=
  fun i j =>
    if hj : j.val < m then 0
    else
      if hi : i.val < m then A ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
      else (if i.val = j.val then 1 else 0)

private lemma matWR_row_mem {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (i : Fin (2 * m)) :
    matWR A i ∈ codeR A := by
  by_cases hi : i.val < m
  · refine ⟨fun r : Fin m => if r.val = i.val then 1 else 0, ?_⟩
    ext j
    simp only [encR, LinearMap.coe_mk, AddHom.coe_mk, matWR, hi, ↓reduceDIte]
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      by_cases hij : i.val = j.val
      · simp [hij]
      · have hji : j.val ≠ i.val := Ne.symm hij
        simp [hij, hji]
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro r _ hr
        have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨0, ?_⟩
    ext j
    simp [encR, matWR, hi]

private lemma matWC_col_mem {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) (j : Fin (2 * m)) :
    (fun i => matWC A i j) ∈ codeC A := by
  by_cases hj : j.val < m
  · refine ⟨0, ?_⟩
    ext i
    simp [encC, matWC, hj]
  · refine ⟨fun c : Fin m => if c.val = j.val - m then 1 else 0, ?_⟩
    ext i
    simp only [encC, LinearMap.coe_mk, AddHom.coe_mk, matWC, hj, ↓reduceDIte]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - m, by omega⟩]
      · simp
      · intro c _ hc
        have hne : c.val ≠ j.val - m := fun h => hc (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte]
      by_cases hij : i.val = j.val
      · have hsub : i.val - m = j.val - m := by omega
        simp [hij, hsub]
      · have hsub : i.val - m ≠ j.val - m := by omega
        simp [hij, hsub]

private lemma matWR_add_matWC {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (i j : Fin (2 * m)) :
    matWR A i j + matWC A i j = if i = j then 1 else 0 := by
  simp only [matWR, matWC]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, ↓reduceDIte, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]
  · simp only [hi, hj, ↓reduceDIte]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp only [hne, ↓reduceIte]
    have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
    exact h2 _
  · simp only [hi, hj, ↓reduceDIte, add_zero]
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [hne]
  · simp only [hi, hj, ↓reduceDIte, zero_add]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hv]

private lemma distanceTo_le_of_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {x y : ι → ZMod 2} {S : Set (ι → ZMod 2)} (hy : y ∈ S) :
    distanceTo x S ≤ relativeHamming x y := by
  unfold distanceTo
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    unfold relativeHamming
    positivity
  · exact ⟨y, hy, rfl⟩

private lemma le_distanceTo_of_forall {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : ι → ZMod 2} {S : Set (ι → ZMod 2)} {c : ℝ}
    (hSne : S.Nonempty) (h : ∀ y ∈ S, c ≤ relativeHamming x y) :
    c ≤ distanceTo x S := by
  unfold distanceTo
  apply le_csInf (hSne.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

private lemma rowColumnAverage_matWR_le {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    rowColumnAverage (codeR A) (codeC A) (matWR A) ≤ 1 / (4 * (m : ℝ)) := by
  unfold rowColumnAverage
  have hrow_zero : ∀ i : Fin (2 * m), distanceTo (matWR A i) (codeR A : Set (Word (2 * m))) ≤ 0 := by
    intro i
    calc distanceTo (matWR A i) (codeR A : Set (Word (2 * m)))
        ≤ relativeHamming (matWR A i) (matWR A i) := distanceTo_le_of_mem (matWR_row_mem A i)
      _ = 0 := by simp [relativeHamming]
  have hcol_le : ∀ j : Fin (2 * m),
      distanceTo (fun i => matWR A i j) (codeC A : Set (Word (2 * m))) ≤ 1 / (2 * (m : ℝ)) := by
    intro j
    calc distanceTo (fun i => matWR A i j) (codeC A : Set (Word (2 * m)))
        ≤ relativeHamming (fun i => matWR A i j) (fun i => matWC A i j) :=
          distanceTo_le_of_mem (matWC_col_mem A j)
      _ = (hammingDist (fun i => matWR A i j) (fun i => matWC A i j) : ℝ) / (2 * (m : ℝ)) := by
          simp [relativeHamming]
      _ ≤ 1 / (2 * (m : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hhd : hammingDist (fun i => matWR A i j) (fun i => matWC A i j) ≤ 1 := by
            have hsub : (Finset.univ.filter fun i : Fin (2 * m) => matWR A i j ≠ matWC A i j) ⊆ {j} := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
              by_contra hne
              have hsum := matWR_add_matWC A i j
              simp only [hne, ↓reduceIte] at hsum
              have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
              exact hi (h2 _ _ hsum)
            calc hammingDist (fun i => matWR A i j) (fun i => matWC A i j)
                = (Finset.univ.filter fun i : Fin (2 * m) => matWR A i j ≠ matWC A i j).card := rfl
              _ ≤ ({j} : Finset (Fin (2 * m))).card := Finset.card_le_card hsub
              _ = 1 := Finset.card_singleton j
          exact_mod_cast hhd
  have hrow_sum : (∑ i : Fin (2 * m), distanceTo (matWR A i) (codeR A : Set (Word (2 * m)))) / (2 * m : ℕ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact Finset.sum_nonpos fun i _ => hrow_zero i
  have hcol_sum : (∑ j : Fin (2 * m), distanceTo (fun i => matWR A i j) (codeC A : Set (Word (2 * m)))) / (2 * m : ℕ) ≤
      1 / (2 * (m : ℝ)) := by
    have h2m_pos : (0 : ℝ) < (2 * (m : ℝ)) := by positivity
    calc (∑ j : Fin (2 * m), distanceTo (fun i => matWR A i j) (codeC A : Set (Word (2 * m)))) / ((2 * m : ℕ) : ℝ)
        ≤ (∑ _j : Fin (2 * m), (1 / (2 * (m : ℝ)))) / (2 * (m : ℝ)) := by
          push_cast
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hcol_le j) h2m_pos.le
      _ = ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) / (2 * (m : ℝ)) := by simp
      _ = 1 / (2 * (m : ℝ)) := by push_cast; field_simp [h2m_pos.ne']
  calc ((∑ i : Fin (2 * m), distanceTo (matWR A i) (codeR A : Set (Word (2 * m)))) / (2 * m : ℕ) +
        (∑ j : Fin (2 * m), distanceTo (fun i => matWR A i j) (codeC A : Set (Word (2 * m)))) / (2 * m : ℕ)) / 2
      ≤ (0 + 1 / (2 * (m : ℝ))) / 2 := by linarith
    _ = 1 / (4 * (m : ℝ)) := by ring

private lemma tensorDistance_matWR_ge {m d : ℕ} (hd2 : 2 ≤ d) (hd_lt : d < 2 * m)
    (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (hdistR : ∀ x ∈ codeR A, x ≠ 0 → d ≤ hammingNorm x)
    (hdistC : ∀ y ∈ codeC A, y ≠ 0 → d ≤ hammingNorm y) :
    (((d - 1) * d : ℕ) : ℝ) / ((2 * m) * (2 * m) : ℕ) ≤
      tensorDistance (codeR A) (codeC A) (matWR A) := by
  unfold tensorDistance
  apply le_distanceTo_of_forall
  · refine ⟨0, ?_, ?_⟩
    · intro i; exact Submodule.zero_mem _
    · intro j; exact Submodule.zero_mem _
  · intro Z hZ
    rcases hZ with ⟨hZrow, hZcol⟩
    unfold relativeHamming
    have hcard : Fintype.card (Fin (2 * m) × Fin (2 * m)) = (2 * m) * (2 * m) := by simp
    rw [hcard]
    apply div_le_div_of_nonneg_right _ (by positivity)
    -- Define A'(i, j) = matWR A i j + Z (i, j) and B'(i, j) = matWC A i j + Z (i, j)
    let A' : Fin (2 * m) → Fin (2 * m) → ZMod 2 := fun i j => matWR A i j + Z (i, j)
    let B' : Fin (2 * m) → Fin (2 * m) → ZMod 2 := fun i j => matWC A i j + Z (i, j)
    have hA'row : ∀ i, A' i ∈ codeR A := fun i =>
      Submodule.add_mem _ (matWR_row_mem A i) (hZrow i)
    have hB'col : ∀ j, (fun i => B' i j) ∈ codeC A := fun j =>
      Submodule.add_mem _ (matWC_col_mem A j) (hZcol j)
    have hAB_eq : ∀ i j, A' i j + B' i j = if i = j then 1 else 0 := by
      intro i j
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
      calc A' i j + B' i j = (matWR A i j + matWC A i j) + (Z (i, j) + Z (i, j)) := by ring
        _ = (if i = j then 1 else 0) + 0 := by rw [matWR_add_matWC, h2]
        _ = if i = j then 1 else 0 := add_zero _
    -- Weight of (matWR A - Z) equals sum of row weights of A'
    have hhd_eq : hammingDist (fun ij : Fin (2 * m) × Fin (2 * m) => matWR A ij.1 ij.2) Z =
        ∑ i : Fin (2 * m), hammingNorm (A' i) := by
      have hiff : ∀ ij : Fin (2 * m) × Fin (2 * m), matWR A ij.1 ij.2 ≠ Z ij ↔ A' ij.1 ij.2 ≠ 0 := by
        intro ij
        have h2 : ∀ a b : ZMod 2, a ≠ b ↔ a + b ≠ 0 := by decide
        exact h2 _ _
      simp only [hammingDist, hammingNorm, Finset.card_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [hiff (i, j)]
    set Srow : Finset (Fin (2 * m)) := Finset.univ.filter fun i => A' i ≠ 0
    have hSrow_ge : d - 1 ≤ Srow.card := by
      by_contra hlt
      have hcard_lt : Srow.card + 1 < d := by omega
      have hB'0 : ∀ j : Fin (2 * m), (fun i => B' i j) = 0 := by
        intro j
        by_contra hne
        have hge := hdistC (fun i => B' i j) (hB'col j) hne
        have hsub : (Finset.univ.filter fun i : Fin (2 * m) => B' i j ≠ 0) ⊆ insert j Srow := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Srow] at hi ⊢
          by_cases hij : i = j
          · left; exact hij
          · right
            intro hAi0
            have hsum := hAB_eq i j
            have hAij : A' i j = 0 := congrFun hAi0 j
            simp [hij, hAij] at hsum
            exact hi hsum
        have hle : hammingNorm (fun i => B' i j) ≤ Srow.card + 1 := by
          calc hammingNorm (fun i => B' i j)
              = (Finset.univ.filter fun i : Fin (2 * m) => B' i j ≠ 0).card := rfl
            _ ≤ (insert j Srow).card := Finset.card_le_card hsub
            _ ≤ Srow.card + 1 := Finset.card_insert_le j Srow
        omega
      have hall : ∀ j : Fin (2 * m), j ∈ Srow := by
        intro j
        simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hAj0
        have hsum := hAB_eq j j
        have hAjj : A' j j = 0 := congrFun hAj0 j
        have hBjj : B' j j = 0 := congrFun (hB'0 j) j
        simp [hAjj, hBjj] at hsum
      have h2m_le : 2 * m ≤ Srow.card := by
        have hsub : (Finset.univ : Finset (Fin (2 * m))) ⊆ Srow := fun j _ => hall j
        simpa using Finset.card_le_card hsub
      omega
    have hnat : (d - 1) * d ≤ hammingDist (fun ij : Fin (2 * m) × Fin (2 * m) => matWR A ij.1 ij.2) Z := by
      rw [hhd_eq]
      calc (d - 1) * d ≤ Srow.card * d := Nat.mul_le_mul_right d hSrow_ge
        _ = ∑ _i ∈ Srow, d := by simp
        _ ≤ ∑ i ∈ Srow, hammingNorm (A' i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hdistR (A' i) (hA'row i) hi
        _ ≤ ∑ i : Fin (2 * m), hammingNorm (A' i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact_mod_cast hnat

private lemma hasGoodParameters_of_minDist {m d : ℕ} (hm : 0 < m)
    (C : Code (2 * m)) (hrank : Module.finrank (ZMod 2) C = m)
    (hd : 2 * m ≤ 1000 * d)
    (hdist : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    HasGoodParameters C := by
  constructor
  · rw [hrank]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    push_cast
    rw [show (m : ℝ) / (2 * (m : ℝ)) = 1 / 2 by field_simp [hm_pos.ne']]
    norm_num
  · intro x hx y hy hxy
    have hsub_mem : x - y ∈ C := Submodule.sub_mem C hx hy
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hge := hdist (x - y) hsub_mem hsub_ne
    have hhd : hammingDist x y = hammingNorm (x - y) := by
      simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]
    unfold relativeHamming
    rw [Fintype.card_fin, hhd]
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ h2m_pos]
    have hd_r : ((2 * m : ℕ) : ℝ) ≤ 1000 * (d : ℝ) := by exact_mod_cast hd
    have hge_r : (d : ℝ) ≤ (hammingNorm (x - y) : ℝ) := by exact_mod_cast hge
    linarith

end OpgTensorRobustness

theorem OMA.solution : type_of% @OMA.S_opg_the_robustness_of_the_tensor_product_0.main := by
  open OMA.S_opg_the_robustness_of_the_tensor_product_0 in
  let mOf : ℕ → ℕ := fun k => 100 * (k + 1)
  let dOf : ℕ → ℕ := fun k => 10 * (k + 1)
  have hexA : ∀ k : ℕ, ∃ A : Matrix (Fin (mOf k)) (Fin (mOf k)) (ZMod 2),
      (∀ x ∈ OpgTensorRobustness.codeR A, x ≠ 0 → dOf k ≤ hammingNorm x) ∧
      (∀ y ∈ OpgTensorRobustness.codeC A, y ≠ 0 → dOf k ≤ hammingNorm y) :=
    fun k => OpgTensorRobustness.exists_good_matrix k
  choose Aof hdistR hdistC using hexA
  refine ⟨fun k => 2 * mOf k, fun k => 2 * mOf k,
    fun k => OpgTensorRobustness.codeR (Aof k),
    fun k => OpgTensorRobustness.codeC (Aof k), ?_, ?_⟩
  · intro k
    refine ⟨by dsimp [mOf]; omega, by dsimp [mOf]; omega, ?_, ?_⟩
    · exact OpgTensorRobustness.hasGoodParameters_of_minDist (by dsimp [mOf]; omega)
        _ (OpgTensorRobustness.finrank_codeR (Aof k)) (by dsimp [mOf, dOf]; omega) (hdistR k)
    · exact OpgTensorRobustness.hasGoodParameters_of_minDist (by dsimp [mOf]; omega)
        _ (OpgTensorRobustness.finrank_codeC (Aof k)) (by dsimp [mOf, dOf]; omega) (hdistC k)
  · intro α hα0 _
    obtain ⟨k, hk⟩ := exists_nat_gt (100 / α)
    refine ⟨k, OpgTensorRobustness.matWR (Aof k), ?_⟩
    have havg := OpgTensorRobustness.rowColumnAverage_matWR_le (by dsimp [mOf]; omega) (Aof k)
    have htd := OpgTensorRobustness.tensorDistance_matWR_ge
      (by dsimp [dOf]; omega) (by dsimp [mOf, dOf]; omega) (Aof k) (hdistR k) (hdistC k)
    have htd_const : (9 / 4000 : ℝ) ≤
        (((dOf k - 1) * dOf k : ℕ) : ℝ) / ((2 * mOf k) * (2 * mOf k) : ℕ) := by
      have hdm : 9 * (k + 1) ≤ dOf k - 1 := by dsimp [dOf]; omega
      have hnum : 90 * ((k + 1) * (k + 1)) ≤ (dOf k - 1) * dOf k := by
        calc 90 * ((k + 1) * (k + 1)) = (9 * (k + 1)) * (10 * (k + 1)) := by ring
          _ ≤ (dOf k - 1) * dOf k := Nat.mul_le_mul_right (10 * (k + 1)) hdm
      have hden : (2 * mOf k) * (2 * mOf k) = 40000 * ((k + 1) * (k + 1)) := by
        dsimp [mOf]; ring
      rw [hden]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hnum_r : (90 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
          (((dOf k - 1) * dOf k : ℕ) : ℝ) := by exact_mod_cast hnum
      have hden_r : ((40000 * ((k + 1) * (k + 1)) : ℕ) : ℝ) =
          40000 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hden_r, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have havg_bound : (1 : ℝ) / (4 * (mOf k : ℝ)) < α * (9 / 4000 : ℝ) := by
      have hm_r : (mOf k : ℝ) = 100 * ((k : ℝ) + 1) := by dsimp [mOf]; push_cast; ring
      rw [hm_r]
      have hk1 : 100 / α < (k : ℝ) + 1 := by linarith
      have hk2 : 100 < ((k : ℝ) + 1) * α := (div_lt_iff₀ hα0).mp hk1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have htd_ge : (9 / 4000 : ℝ) ≤
        tensorDistance (OpgTensorRobustness.codeR (Aof k)) (OpgTensorRobustness.codeC (Aof k))
          (OpgTensorRobustness.matWR (Aof k)) :=
      htd_const.trans htd
    have hmul : α * (9 / 4000 : ℝ) ≤
        α * tensorDistance (OpgTensorRobustness.codeR (Aof k)) (OpgTensorRobustness.codeC (Aof k))
          (OpgTensorRobustness.matWR (Aof k)) :=
      mul_le_mul_of_nonneg_left htd_ge hα0.le
    linarith
