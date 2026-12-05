import OMAStatements.S_arxiv_2501_14657
import Mathlib

open scoped MatrixGroups
open OMA.S_arxiv_2501_14657
open Matrix.SpecialLinearGroup

namespace OMA.Heptagon

/-!
Counterexample to Conjecture 3.6 of arXiv:2501.14657.
For lambda = 2 cos(pi/7), the coprime pair
  x = 5 + 2*lambda + 3*lambda^2, y = -2 - 6*lambda + 4*lambda^2
reduces to [1 : 0] modulo 2, hence lies in the reduced Hecke orbit.
However, an explicit 18-step hyperbolic word W in the Hecke group fixes [x : y]
projectively and has trace < -2, whereas any Hecke matrix fixing a cusp is
conjugate in the Hecke group to an upper-triangular Hecke matrix and therefore
has diagonal entries of absolute value 1 and trace in [-2, 2].
-/

private abbrev G := SL(2, O)
private noncomputable abbrev t : O := lamInt
private noncomputable def R : G := T * S

private lemma cubic : t ^ 3 = t ^ 2 + 2 * t - 1 := by
  apply Subtype.ext
  change lam ^ 3 = lam ^ 2 + 2 * lam - 1
  let a := Real.pi / 7
  have h : Real.cos (2 * (2 * a)) = -Real.cos (3 * a) := by
    rw [show 2 * (2 * a) = Real.pi - 3 * a by dsimp [a]; ring, Real.cos_pi_sub]
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h
  have e : (lam + 2) * (lam ^ 3 - lam ^ 2 - 2 * lam + 1) = 0 := by
    change (2 * Real.cos a + 2) *
      ((2 * Real.cos a) ^ 3 - (2 * Real.cos a) ^ 2 - 2 * (2 * Real.cos a) + 1) = 0
    linear_combination 2 * h
  have hp : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by dsimp [a]; linarith [Real.pi_pos],
    by dsimp [a]; linarith [Real.pi_pos]⟩
  rcases mul_eq_zero.mp e with e | e
  · unfold lam at e
    change 0 < Real.cos (Real.pi / 7) at hp
    linarith
  · linarith

private lemma t_lower : 1 ≤ (t : ℝ) ∧ 1 ≤ ((t ^ 2 - 1 : O) : ℝ) := by
  have hp := Real.pi_pos
  have h := Real.strictAntiOn_cos
    (show Real.pi / 7 ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
    (show Real.pi / 4 ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
    (show Real.pi / 7 < Real.pi / 4 by linarith)
  rw [Real.cos_pi_div_four] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  change 1 ≤ 2 * Real.cos (Real.pi / 7) ∧ 1 ≤ (2 * Real.cos (Real.pi / 7)) ^ 2 - 1
  constructor <;> nlinarith

private lemma ss : S * S = -(1 : G) := by
  apply Subtype.ext
  rw [coe_mul, coe_neg, coe_one]
  simp [S, Matrix.one_fin_two]

private noncomputable def block (k : Nat) : G := -(R ^ k * S)

private lemma r_val : R.val = !![t, -1; 1, 0] := by
  rw [R, coe_mul]
  simp [S, T]

private noncomputable def pval (k : ℕ) : O :=
  [0, 1, t, t ^ 2 - 1, t ^ 2 - 1, t, 1, 0, -1][k]?.getD 0

private noncomputable def rmat (k : ℕ) : Matrix (Fin 2) (Fin 2) O :=
  !![pval (k + 1), -pval k; pval k, if k = 0 then 1 else -pval (k - 1)]

private lemma rp (k : ℕ) (hk : k ≤ 7) : (R ^ k).val = rmat k := by
  have hc : (t : ℝ) ^ 3 = (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1 := congrArg Subtype.val cubic
  induction k with
  | zero => simp [rmat, pval, coe_one, Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ', coe_mul, r_val, ih (by omega)]
    have h : k ≤ 6 := by omega
    interval_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [rmat, pval, Matrix.mul_fin_two] <;>
      first | (ring_nf; done) | linear_combination hc | linear_combination -hc

private lemma rr : R ^ 7 = -(1 : G) := by
  apply Subtype.ext
  rw [rp 7 (by omega), coe_neg, coe_one]
  simp [rmat, pval, Matrix.one_fin_two]

private lemma block_bound (k : ℕ) (hk : k ∈ List.range' 1 6) (i j : Fin 2) :
    (block k).val i j = 0 ∨ 1 ≤ ((block k).val i j : ℝ) := by
  have h := t_lower
  simp only [List.mem_range'] at hk
  obtain ⟨a, ha⟩ := hk
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 6 := by omega
  rw [block, coe_neg, coe_mul, rp k (by omega)]
  interval_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [rmat, pval, S, Matrix.mul_fin_two] <;> right <;> first | exact h.1 | exact h.2

private noncomputable def product (ks : List Nat) : G := (ks.map block).prod

private def PosEntries (M : G) : Prop :=
  ∀ i j, M.val i j = 0 ∨ 1 ≤ (M.val i j : ℝ)

private lemma product_bound (ks : List Nat) (hks : ∀ k ∈ ks, k ∈ List.range' 1 6) :
    PosEntries (product ks) := by
  induction ks with
  | nil =>
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [product, coe_one, Matrix.one_fin_two]
  | cons k ks ih =>
    have b := block_bound k (hks k (by simp))
    have c := ih (fun n hn => hks n (by simp [hn]))
    intro i j
    change ((block k * product ks).val i j = 0 ∨
      1 ≤ ((block k * product ks).val i j : ℝ))
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rcases b i 0 with h₁ | h₁ <;> rcases b i 1 with h₂ | h₂ <;>
      rcases c 0 j with h₃ | h₃ <;> rcases c 1 j with h₄ | h₄ <;>
      simp_all <;> right <;> nlinarith

private def Signed (p : G → Prop) (M : G) : Prop := p M ∨ p (-M)

private def Base (M : G) : Prop :=
  ∃ ks : List Nat, (∀ k ∈ ks, k ∈ List.range' 1 6) ∧
    (M = product ks ∨ M = product ks * S)

private def Normal (M : G) : Prop := Signed (fun A => Base A ∨ Base (S * A)) M

private lemma normal_neg (M : G) : Normal (-M) ↔ Normal M := by
  simp [Normal, Signed, or_comm]

private lemma normal_s {M : G} (h : Normal M) : Normal (S * M) := by
  unfold Normal Signed at *
  have q : S * (S * M) = -M := by rw [← mul_assoc, ss, neg_mul, one_mul]
  simp only [q, mul_neg, neg_neg] at *
  aesop

private lemma base_block {M : G} {k : Nat} (hk : k ∈ List.range' 1 6) (h : Base M) :
    Base (block k * M) := by
  obtain ⟨ks, hs, rfl | rfl⟩ := h <;>
    refine ⟨k :: ks, ?_, ?_⟩
  · simpa using And.intro hk hs
  · exact Or.inl rfl
  · simpa using And.intro hk hs
  · exact Or.inr (mul_assoc _ _ _).symm

private lemma one_base : Base 1 := ⟨[], by simp, Or.inl rfl⟩

private lemma normal_r {M : G} (h : Normal M) : Normal (R * M) := by
  have step (M : G) (h : Base M ∨ Base (S * M)) : Normal (R * M) := by
    rcases h with ⟨ks, hs, hm⟩ | h
    · cases ks with
      | nil =>
        have hbr : block 1 * S = R := by
          simp [block, mul_assoc, ss]
        rcases hm with rfl | rfl
        · exact Or.inl (Or.inl ⟨[1], by decide +kernel, Or.inr (by simpa [product] using hbr.symm)⟩)
        · exact Or.inr (Or.inl ⟨[1], by decide +kernel, Or.inl (by simp [product, block])⟩)
      | cons k ks =>
        have ht : Base (product ks) := ⟨ks, fun n hn => hs n (by simp [hn]), Or.inl rfl⟩
        have hu : Base (product ks * S) := ⟨ks, fun n hn => hs n (by simp [hn]), Or.inr rfl⟩
        have hk := hs k (by simp)
        simp only [List.mem_range'] at hk
        obtain ⟨a, ha₀, ha₁⟩ := hk
        have hlo : 1 ≤ k := by omega
        have hhi : k ≤ 6 := by omega
        have hh (A : G) (ha : Base A) : Normal (R * (block k * A)) := by
          rw [← mul_assoc]
          have e : R * block k = block (k + 1) := by simp [block, pow_succ', mul_assoc]
          rw [e]
          by_cases hk6 : k = 6
          · have e' : block 7 = S := by simp [block, rr]
            rw [show k + 1 = 7 by omega, e']
            exact normal_s (Or.inl (Or.inl ha))
          · exact Or.inl (Or.inl (base_block (by rw [List.mem_range']; exact ⟨k, by omega, by omega⟩) ha))
        rcases hm with rfl | rfl
        · exact hh _ ht
        · simpa [product, ← mul_assoc] using hh _ hu
    · have h' := base_block (k := 1) (by decide +kernel) h
      have hss : S * (S * M) = -M := by rw [← mul_assoc, ss, neg_mul, one_mul]
      exact Or.inl (Or.inl (by simpa [block, mul_assoc, hss] using h'))
  rcases h with h | h
  · exact step M h
  · simpa [mul_neg, normal_neg] using step (-M) h

private lemma normal_mem {M : G} (hm : M ∈ hecke) : Normal M := by
  have eq : hecke = Subgroup.closure ({S, R} : Set G) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      have hs : S ∈ Subgroup.closure ({S, R} : Set G) := Subgroup.subset_closure (by simp)
      rcases hg with rfl | rfl
      · exact hs
      · convert Subgroup.mul_mem _ (Subgroup.subset_closure (show R ∈ ({S, R} : Set G) by simp))
          (Subgroup.inv_mem _ hs) using 1
        simp [R, mul_assoc]
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact hecke.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have si : S⁻¹ = -S := inv_eq_of_mul_eq_one_left (by simp [ss])
  have ri : R⁻¹ = -(R ^ 6) := inv_eq_of_mul_eq_one_left (by rw [neg_mul, ← pow_succ, rr, neg_neg])
  rw [eq] at hm
  refine Subgroup.closure_induction_left (p := fun g _ => Normal g)
    (Or.inl (Or.inl one_base)) ?_ ?_ hm
  · intro g hg A _ ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact normal_s ha
    · exact normal_r ha
  · intro g hg A _ ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · simpa [si, neg_mul, normal_neg] using normal_s ha
    · have iter (n : ℕ) : Normal (R ^ n * A) := by
        induction n with
        | zero => simpa
        | succ n ih => simpa [pow_succ', mul_assoc] using normal_r ih
      simpa [ri, neg_mul, normal_neg] using iter 6

private def Bound (M : G) : Prop :=
  ∀ i j, |(M.val i j : ℝ)| = 0 ∨ 1 ≤ |(M.val i j : ℝ)|

private lemma bound_neg (M : G) : Bound (-M) ↔ Bound M := by
  simp [Bound, coe_neg]

private lemma bound_s {M : G} (h : Bound M) : Bound (S * M) := by
  intro i j
  rw [coe_mul]
  fin_cases i
  · simpa [S, Matrix.mul_apply, Fin.sum_univ_two] using h 1 j
  · simpa [S, Matrix.mul_apply, Fin.sum_univ_two] using h 0 j

private lemma bound_mem {M : G} (hm : M ∈ hecke) : Bound M := by
  have b (A : G) (h : Base A) : Bound A := by
    obtain ⟨ks, hks, rfl | rfl⟩ := h <;> intro i j
    · rcases product_bound ks hks i j with e | e
      · simp [e]
      · exact Or.inr (le_trans e (le_abs_self _))
    · rw [coe_mul]
      fin_cases j
      · simpa [S, Matrix.mul_apply, Fin.sum_univ_two] using
          show |((product ks).val i 1 : ℝ)| = 0 ∨ 1 ≤ |((product ks).val i 1 : ℝ)| by
            rcases product_bound ks hks i 1 with e | e
            · simp [e]
            · exact Or.inr (le_trans e (le_abs_self _))
      · simpa [S, Matrix.mul_apply, Fin.sum_univ_two] using
          show |((product ks).val i 0 : ℝ)| = 0 ∨ 1 ≤ |((product ks).val i 0 : ℝ)| by
            rcases product_bound ks hks i 0 with e | e
            · simp [e]
            · exact Or.inr (le_trans e (le_abs_self _))
  have c (A : G) (h : Base A ∨ Base (S * A)) : Bound A := by
    rcases h with h | h
    · exact b _ h
    · simpa [← mul_assoc, ss, bound_neg] using bound_s (b _ h)
  rcases normal_mem hm with h | h
  · exact c _ h
  · exact (bound_neg M).mp (c _ h)

-- Exact arithmetic in Z[t] / (t^3 - t^2 - 2t + 1)

private abbrev Z3 := ℤ × ℤ × ℤ

private def z3Add (a b : Z3) : Z3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def z3Neg (a : Z3) : Z3 :=
  (-a.1, -a.2.1, -a.2.2)

private def z3Mul (a b : Z3) : Z3 :=
  (a.1 * b.1 - (a.2.1 * b.2.2 + a.2.2 * b.2.1) - a.2.2 * b.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + 2 * (a.2.1 * b.2.2 + a.2.2 * b.2.1) + a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + (a.2.1 * b.2.2 + a.2.2 * b.2.1) + 3 * a.2.2 * b.2.2)

private noncomputable def evalZ3 (a : Z3) : O :=
  (a.1 : O) + (a.2.1 : O) * t + (a.2.2 : O) * t ^ 2

private lemma evalZ3_add (a b : Z3) : evalZ3 (z3Add a b) = evalZ3 a + evalZ3 b := by
  simp only [evalZ3, z3Add, Int.cast_add]
  ring

private lemma evalZ3_neg (a : Z3) : evalZ3 (z3Neg a) = -evalZ3 a := by
  simp only [evalZ3, z3Neg, Int.cast_neg]
  ring

private lemma evalZ3_mul (a b : Z3) : evalZ3 (z3Mul a b) = evalZ3 a * evalZ3 b := by
  simp only [evalZ3, z3Mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -((a.2.1 : O) * (b.2.2 : O) + (a.2.2 : O) * (b.2.1 : O) +
      (a.2.2 : O) * (b.2.2 : O) * (t + 1)) * cubic

private abbrev M2Z3 := (Z3 × Z3) × (Z3 × Z3)

private def m2Step (k : ℤ) (A : M2Z3) : M2Z3 :=
  ((z3Neg A.2.1, z3Neg A.2.2),
   (z3Add A.1.1 (z3Mul (0, -k, 0) A.2.1), z3Add A.1.2 (z3Mul (0, -k, 0) A.2.2)))

private noncomputable def evalM2 (A : M2Z3) : Matrix (Fin 2) (Fin 2) O :=
  !![evalZ3 A.1.1, evalZ3 A.1.2; evalZ3 A.2.1, evalZ3 A.2.2]

private lemma T_zpow_val (m : ℤ) : (T ^ m).val = !![1, (m : O) * t; 0, 1] := by
  induction m using Int.induction_on with
  | zero =>
    simp [coe_one, Matrix.one_fin_two]
  | succ n ih =>
    rw [zpow_add_one, coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [T]; try ring)
  | pred n ih =>
    rw [zpow_sub_one, coe_mul, ih, coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [T]; try ring)

private noncomputable def stepG (k : ℤ) : G := S * T ^ (-k)

private lemma stepG_mem (k : ℤ) : stepG k ∈ hecke :=
  hecke.mul_mem (Subgroup.subset_closure (by simp))
    (hecke.zpow_mem (Subgroup.subset_closure (by simp)) (-k))

private lemma stepG_val (k : ℤ) : (stepG k).val = !![0, -1; 1, (-k : O) * t] := by
  rw [stepG, coe_mul, T_zpow_val (-k)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S]

private lemma stepG_mul_evalM2 (k : ℤ) (A : M2Z3) :
    (stepG k).val * evalM2 A = evalM2 (m2Step k A) := by
  rw [stepG_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [evalM2, m2Step, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      evalZ3_add, evalZ3_neg, evalZ3_mul]
  · simp
  · simp
  · have h0 : evalZ3 (0, -k, 0) = (-k : O) * t := by simp [evalZ3]
    simp [h0]
  · have h0 : evalZ3 (0, -k, 0) = (-k : O) * t := by simp [evalZ3]
    simp [h0]

private noncomputable def foldG (ds : List ℤ) (A : G) : G :=
  ds.foldl (fun acc k => stepG k * acc) A

private def foldZ3 (ds : List ℤ) (A : M2Z3) : M2Z3 :=
  ds.foldl (fun acc k => m2Step k acc) A

private lemma foldG_mem (ds : List ℤ) (A : G) (hA : A ∈ hecke) : foldG ds A ∈ hecke := by
  induction ds generalizing A with
  | nil => exact hA
  | cons k ds ih => exact ih (stepG k * A) (hecke.mul_mem (stepG_mem k) hA)

private lemma foldG_val (ds : List ℤ) (A : G) (B : M2Z3) (hAB : A.val = evalM2 B) :
    (foldG ds A).val = evalM2 (foldZ3 ds B) := by
  induction ds generalizing A B with
  | nil => exact hAB
  | cons k ds ih =>
    apply ih (stepG k * A) (m2Step k B)
    rw [coe_mul, hAB, stepG_mul_evalM2]

private def digits : List ℤ :=
  [58, 1, -1, 1, 2, 2, 1, -1, 1, -58, -1, 1, -1, -2, -2, -1, 1, -1]

private def idM2 : M2Z3 := (((1, 0, 0), (0, 0, 0)), ((0, 0, 0), (1, 0, 0)))

private def WZ3 : M2Z3 := foldZ3 digits idM2
private noncomputable def W : G := foldG digits 1

private lemma W_mem : W ∈ hecke := foldG_mem digits 1 hecke.one_mem

private lemma W_val : W.val = evalM2 WZ3 := by
  apply foldG_val digits 1 idM2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [idM2, evalM2, evalZ3, coe_one]

private def xZ : Z3 := (5, 2, 3)
private def yZ : Z3 := (-2, -6, 4)
private noncomputable def xO : O := evalZ3 xZ
private noncomputable def yO : O := evalZ3 yZ

private lemma xy_coprime : IsCoprime xO yO := by
  refine ⟨evalZ3 (-7, -5, 5), evalZ3 (-12, -5, 1), ?_⟩
  rw [xO, yO, ← evalZ3_mul, ← evalZ3_mul, ← evalZ3_add]
  have h : z3Add (z3Mul (-7, -5, 5) xZ) (z3Mul (-12, -5, 1) yZ) = (1, 0, 0) := by decide
  rw [h]
  simp [evalZ3]

private lemma reduce_two : reduce (2 : O) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private lemma xy_in_reduced : InReducedOrbit xO yO := by
  have hy2 : yO = (2 : O) * evalZ3 (-1, -3, 2) := by
    simp only [yO, yZ, evalZ3]
    push_cast
    ring
  have hy0 : reduce yO = 0 := by
    rw [hy2, map_mul, reduce_two, zero_mul]
  have hxinv : xO * evalZ3 (1, 1, 1) = 1 + (2 : O) * evalZ3 (-2, 10, 12) := by
    have hmul : xO * evalZ3 (1, 1, 1) = evalZ3 (-3, 20, 24) := by
      rw [xO, ← evalZ3_mul]
      have h : z3Mul xZ (1, 1, 1) = (-3, 20, 24) := by decide
      rw [h]
    rw [hmul]
    simp only [evalZ3]
    push_cast
    ring
  have hrmul : reduce xO * reduce (evalZ3 (1, 1, 1)) = 1 := by
    rw [← map_mul, hxinv, map_add, map_one, map_mul, reduce_two, zero_mul, add_zero]
  let u : Residueˣ := ⟨reduce xO, reduce (evalZ3 (1, 1, 1)), hrmul, by rw [mul_comm]; exact hrmul⟩
  refine ⟨1, hecke.one_mem, u, ?_, ?_⟩
  · simp [u, coe_one]
  · simp [hy0, coe_one]

private lemma W_fixes_xy :
    (W.val 1 0 * xO + W.val 1 1 * yO) * xO - (W.val 0 0 * xO + W.val 0 1 * yO) * yO = 0 := by
  rw [W_val, xO, yO]
  simp only [evalM2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ← evalZ3_mul, ← evalZ3_add]
  rw [sub_eq_add_neg, ← evalZ3_neg, ← evalZ3_add]
  have h :
      z3Add (z3Mul (z3Add (z3Mul WZ3.2.1 xZ) (z3Mul WZ3.2.2 yZ)) xZ)
        (z3Neg (z3Mul (z3Add (z3Mul WZ3.1.1 xZ) (z3Mul WZ3.1.2 yZ)) yZ)) = (0, 0, 0) := by
    decide
  rw [h]
  simp [evalZ3]

private lemma W_trace : W.val 0 0 + W.val 1 1 = evalZ3 (936053182, -1349582976, -1693572160) := by
  rw [W_val]
  simp only [evalM2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ← evalZ3_add]
  have h : z3Add WZ3.1.1 WZ3.2.2 = (936053182, -1349582976, -1693572160) := by decide
  rw [h]

private lemma W_trace_lt : ((W.val 0 0 + W.val 1 1 : O) : ℝ) < -2 := by
  rw [W_trace]
  have ht := t_lower
  have h2 : (2 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have h' : (1 : ℝ) ≤ (t : ℝ) ^ 2 - 1 := ht.2
    linarith
  have hval : ((evalZ3 (936053182, -1349582976, -1693572160) : O) : ℝ) =
      (936053182 : ℝ) + (-1349582976 : ℝ) * (t : ℝ) + (-1693572160 : ℝ) * (t : ℝ) ^ 2 := by
    simp only [evalZ3, Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_intCast]
    norm_num
  rw [hval]
  linarith [ht.1, h2]

private lemma xy_not_in_orbit : ¬ InOrbit xO yO := by
  rintro ⟨M, hM, u, hx, hy⟩
  let C : G := M⁻¹ * W * M
  have hC : C ∈ hecke := hecke.mul_mem (hecke.mul_mem (hecke.inv_mem hM) W_mem) hM
  have hMdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.prop
  have hC10 : C.val 1 0 = 0 := by
    have hu2 : (u : O) ^ 2 * C.val 1 0 = 0 := by
      have hexp : C.val 1 0 =
          (-M.val 1 0) * (W.val 0 0 * M.val 0 0 + W.val 0 1 * M.val 1 0) +
          M.val 0 0 * (W.val 1 0 * M.val 0 0 + W.val 1 1 * M.val 1 0) := by
        simp only [C, coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [hexp]
      calc
        (u : O) ^ 2 * ((-M.val 1 0) * (W.val 0 0 * M.val 0 0 + W.val 0 1 * M.val 1 0) +
            M.val 0 0 * (W.val 1 0 * M.val 0 0 + W.val 1 1 * M.val 1 0))
            = (W.val 1 0 * ((u : O) * M.val 0 0) + W.val 1 1 * ((u : O) * M.val 1 0)) *
                ((u : O) * M.val 0 0) -
              (W.val 0 0 * ((u : O) * M.val 0 0) + W.val 0 1 * ((u : O) * M.val 1 0)) *
                ((u : O) * M.val 1 0) := by ring
        _ = (W.val 1 0 * xO + W.val 1 1 * yO) * xO -
              (W.val 0 0 * xO + W.val 0 1 * yO) * yO := by rw [← hx, ← hy]
        _ = 0 := W_fixes_xy
    have hmul := congrArg (fun z : O => ((u⁻¹ : Oˣ) : O) ^ 2 * z) hu2
    simpa [← mul_assoc, ← mul_pow] using hmul
  have hCdiag : C.val 0 0 * C.val 1 1 = 1 := by
    have hdet : C.val 0 0 * C.val 1 1 - C.val 0 1 * C.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact C.prop
    rw [hC10, mul_zero, sub_zero] at hdet
    exact hdet
  have htr_eq : C.val 0 0 + C.val 1 1 = W.val 0 0 + W.val 1 1 := by
    have hexp : C.val 0 0 + C.val 1 1 =
        (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) * (W.val 0 0 + W.val 1 1) := by
      simp only [C, coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, hMdet, one_mul]
  have hab : ((C.val 0 0 : O) : ℝ) * ((C.val 1 1 : O) : ℝ) = 1 := by
    simpa using congrArg Subtype.val hCdiag
  have habs : |((C.val 0 0 : O) : ℝ)| * |((C.val 1 1 : O) : ℝ)| = 1 := by
    rw [← abs_mul, hab, abs_one]
  have hb0 : 1 ≤ |((C.val 0 0 : O) : ℝ)| := by
    rcases bound_mem hC 0 0 with h0 | h1
    · exfalso; rw [h0, zero_mul] at habs; norm_num at habs
    · exact h1
  have hb1 : 1 ≤ |((C.val 1 1 : O) : ℝ)| := by
    rcases bound_mem hC 1 1 with h0 | h1
    · exfalso; rw [h0, mul_zero] at habs; norm_num at habs
    · exact h1
  have heq0 : |((C.val 0 0 : O) : ℝ)| = 1 := by nlinarith
  have heq1 : |((C.val 1 1 : O) : ℝ)| = 1 := by nlinarith
  have hge : (-2 : ℝ) ≤ ((C.val 0 0 + C.val 1 1 : O) : ℝ) := by
    have h0 := neg_abs_le ((C.val 0 0 : O) : ℝ)
    have h1 := neg_abs_le ((C.val 1 1 : O) : ℝ)
    change (-2 : ℝ) ≤ ((C.val 0 0 : O) : ℝ) + ((C.val 1 1 : O) : ℝ)
    linarith
  rw [htr_eq] at hge
  linarith [W_trace_lt]

end OMA.Heptagon

open OMA.Heptagon in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_14657.main) := by
  intro h
  exact xy_not_in_orbit ((h xO yO xy_coprime).mpr xy_in_reduced)
