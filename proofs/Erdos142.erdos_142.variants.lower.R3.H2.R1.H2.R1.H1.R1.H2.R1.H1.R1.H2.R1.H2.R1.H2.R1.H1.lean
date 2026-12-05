import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! OpenAI, Progressions (3344da59991e), finite partition scores and progression
partitions. Thomas Fredrickson with Codex supplied the periodic lift, prime-block
assembly and specialization to the R1 registry parent. -/
namespace R1PeriodCells
open scoped BigOperators
section
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

noncomputable def partitionCell (cell : Ω → ι) (i : ι) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => cell x = i)

omit [Fintype ι] in
theorem mem_partitionCell (cell : Ω → ι) (i : ι) (x : Ω) :
    x ∈ partitionCell cell i ↔ cell x = i := by
  classical
  simp [partitionCell]

theorem sum_partitionCell (cell : Ω → ι) (f : Ω → ℝ) :
    (∑ i, ∑ x ∈ partitionCell cell i, f x) = ∑ x, f x := by
  classical
  simp only [partitionCell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem card_partitionCell_sum (cell : Ω → ι) :
    (∑ i, ((partitionCell cell i).card : ℝ)) = (Fintype.card Ω : ℝ) := by
  simpa using sum_partitionCell cell (fun _ => 1)

end
section
theorem exists_large_cell_score {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (cell : Ω → ι) (g : Ω → ℝ) {σ τ L : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hg : ∀ x, g x ≤ 1) (hscore : σ ≤ 𝔼 x, g x)
    (hbudget : (Fintype.card ι : ℝ) * L / Fintype.card Ω + τ < σ) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧ τ < 𝔼 x ∈ partitionCell cell i, g x := by
  classical
  by_contra! hnone
  have hcell (i : ι) : (∑ x ∈ partitionCell cell i, g x) ≤ L + τ * (partitionCell cell i).card := by
    by_cases hlarge : L ≤ ((partitionCell cell i).card : ℝ)
    · have h := mul_le_mul_of_nonneg_left (hnone i hlarge) (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      rw [Finset.card_mul_expect] at h
      nlinarith
    · have hsum : (∑ x ∈ partitionCell cell i, g x) ≤ ((partitionCell cell i).card : ℝ) := by
        calc
          _ ≤ ∑ x ∈ partitionCell cell i, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg x
          _ = _ := by simp
      have hnonneg := mul_nonneg hτ (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      linarith
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hcell i)
  rw [sum_partitionCell, Finset.sum_add_distrib, ← Finset.mul_sum, card_partitionCell_sum] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hscore' := (le_div_iff₀ hN).mp (show σ ≤ (∑ x, g x) / Fintype.card Ω by
    simpa only [Fintype.expect_eq_sum_div_card] using hscore)
  have hbudget' := mul_lt_mul_of_pos_right hbudget hN
  rw [add_mul, div_mul_cancel₀ _ hN.ne'] at hbudget'
  nlinarith

theorem weighted_score_le_of_close {f b B C ε : ℝ}
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hclose : dist B C ≤ ε) : (f - b) * B ≤ (f - b) * C + ε := by
  have hf' : |f - b| ≤ 1 := abs_le.mpr ⟨by linarith [hf.1, hb.2], by linarith [hf.2, hb.1]⟩
  have hdiff : (f - b) * (B - C) ≤ ε := by
    calc
      _ ≤ |(f - b) * (B - C)| := le_abs_self _
      _ = |f - b| * |B - C| := abs_mul _ _
      _ ≤ 1 * ε := mul_le_mul hf' (by simpa only [Real.dist_eq] using hclose) (abs_nonneg _) (by norm_num)
      _ = ε := one_mul _
  nlinarith


end
section
def truncatedProgressionLength (N a q H : ℕ) : ℕ :=
  if a < N then min H ((N - 1 - a) / q + 1) else 0

theorem lt_truncatedProgressionLength_iff {N a q H j : ℕ} (hq : 0 < q) :
    j < truncatedProgressionLength N a q H ↔ j < H ∧ a + q * j < N := by
  by_cases ha : a < N
  · simp only [truncatedProgressionLength, if_pos ha, lt_min_iff]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm j q]
    omega
  · simp only [truncatedProgressionLength, if_neg ha, Nat.not_lt_zero, false_iff,
      not_and]
    omega

def progressionBlockLabel {N : ℕ} (q H : ℕ) (hq : 0 < q) (n : Fin N) :
    Fin q × Fin (N / q / H + 1) :=
  (⟨n.val % q, Nat.mod_lt _ hq⟩,
    ⟨n.val / q / H, Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt n.isLt)))⟩)

def progressionBlockStart {N q H : ℕ} (i : Fin q × Fin (N / q / H + 1)) : ℕ :=
  i.1.val + q * (H * i.2.val)

theorem progressionBlock_reconstruct {N q H : ℕ} (hq : 0 < q) (n : Fin N) :
    progressionBlockStart (progressionBlockLabel q H hq n) + q * (n.val / q % H) =
      n.val := by
  dsimp [progressionBlockStart, progressionBlockLabel]
  calc
    _ = n.val % q + q * (n.val / q % H + H * (n.val / q / H)) := by ring
    _ = n.val := by rw [Nat.mod_add_div, Nat.mod_add_div]

theorem progressionBlockLabel_of_point {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) {j : ℕ} (hj : j < H)
    (hpoint : progressionBlockStart i + q * j < N) :
    progressionBlockLabel q H hq ⟨progressionBlockStart i + q * j, hpoint⟩ = i := by
  apply Prod.ext <;> apply Fin.ext
  · simp [progressionBlockLabel, progressionBlockStart, Nat.add_mod,
      Nat.mod_eq_of_lt i.1.isLt]
  · change (i.1.val + q * (H * i.2.val) + q * j) / q / H = i.2.val
    rw [show i.1.val + q * (H * i.2.val) + q * j =
      i.1.val + q * (H * i.2.val + j) by ring]
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.1.isLt, zero_add]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hj, zero_add]

theorem progressionBlockLabel_eq_iff {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) (n : Fin N) :
    progressionBlockLabel q H hq n = i ↔
      ∃ j < truncatedProgressionLength N (progressionBlockStart i) q H,
        n.val = progressionBlockStart i + q * j := by
  constructor
  · intro hi
    have heq := progressionBlock_reconstruct (H := H) hq n
    rw [hi] at heq
    exact ⟨n.val / q % H,
      (lt_truncatedProgressionLength_iff hq).mpr
        ⟨Nat.mod_lt _ hH, lt_of_eq_of_lt heq n.isLt⟩,
      heq.symm⟩
  · rintro ⟨j, hj, hn⟩
    have hj' := (lt_truncatedProgressionLength_iff hq).mp hj
    have heq := progressionBlockLabel_of_point hq hH i hj'.1 hj'.2
    have hfin : n = ⟨progressionBlockStart i + q * j, hj'.2⟩ := Fin.ext hn
    rwa [← hfin] at heq

noncomputable def progressionBlockEquiv {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) :
    Fin (truncatedProgressionLength N (progressionBlockStart i) q H) ≃
      ↥(partitionCell (progressionBlockLabel q H hq) i) := by
  let point (j : Fin (truncatedProgressionLength N (progressionBlockStart i) q H)) :
      ↥(partitionCell (progressionBlockLabel q H hq) i) :=
    ⟨⟨progressionBlockStart i + q * j.val,
        ((lt_truncatedProgressionLength_iff hq).mp j.isLt).2⟩,
      (mem_partitionCell _ _ _).mpr
        (progressionBlockLabel_of_point hq hH i
          ((lt_truncatedProgressionLength_iff hq).mp j.isLt).1 _)⟩
  apply Equiv.ofBijective point
  constructor
  · intro j k hjk
    apply Fin.ext
    have heq : progressionBlockStart i + q * j.val =
        progressionBlockStart i + q * k.val := congrArg (fun n => n.val.val) hjk
    exact mul_left_cancel₀ hq.ne' (Nat.add_left_cancel heq)
  · intro n
    obtain ⟨j, hj, hn⟩ := (progressionBlockLabel_eq_iff hq hH i n.val).mp
      ((mem_partitionCell _ _ _).mp n.property)
    exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hn.symm)⟩



theorem progressionBlock_label_count (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) ≤ N / H + q := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_right
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q H, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

theorem progressionBlock_label_count_mul (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ N + q * H := by
  calc
    _ ≤ (N / H + q) * H := Nat.mul_le_mul_right H (progressionBlock_label_count N q H)
    _ = N / H * H + q * H := Nat.add_mul _ _ _
    _ ≤ N + q * H := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem progressionBlock_label_count_mul_le_twice {N q H : ℕ} (hfit : q * H ≤ N) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ 2 * N := by
  have h := progressionBlock_label_count_mul N q H
  omega

end

section

open scoped BigOperators

structure FiniteProgressionPartition (N : ℕ) where
  Label : Type
  labelFintype : Fintype Label
  start : Label → ℕ
  step : Label → ℕ
  length : Label → ℕ
  step_pos : ∀ i, 0 < step i
  equiv : (Σ i : Label, Fin (length i)) ≃ Fin N
  equiv_val : ∀ i (j : Fin (length i)), (equiv ⟨i, j⟩).val = start i + step i * j.val

instance {N : ℕ} (P : FiniteProgressionPartition N) : Fintype P.Label := P.labelFintype

namespace FiniteProgressionPartition

variable {N : ℕ} (P : FiniteProgressionPartition N)

def point (i : P.Label) (j : Fin (P.length i)) : Fin N := P.equiv ⟨i, j⟩

@[simp] theorem point_val (i : P.Label) (j : Fin (P.length i)) :
    (P.point i j).val = P.start i + P.step i * j.val := P.equiv_val i j

theorem point_lt (i : P.Label) {j : ℕ} (hj : j < P.length i) :
    P.start i + P.step i * j < N := by
  simpa only [P.point_val] using (P.point i ⟨j, hj⟩).isLt

def cell (n : Fin N) : P.Label := (P.equiv.symm n).1

def offset (n : Fin N) : Fin (P.length (P.cell n)) := (P.equiv.symm n).2

@[simp] theorem cell_point (i : P.Label) (j : Fin (P.length i)) :
    P.cell (P.point i j) = i := by simp [cell, point]

@[simp] theorem point_cell_offset (n : Fin N) : P.point (P.cell n) (P.offset n) = n := by
  exact P.equiv.apply_symm_apply n

noncomputable def pointEquiv (i : P.Label) :
    Fin (P.length i) ≃ ↥(partitionCell P.cell i) := by
  let f (j : Fin (P.length i)) : ↥(partitionCell P.cell i) :=
    ⟨P.point i j, (mem_partitionCell P.cell i _).mpr (P.cell_point i j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    have he : P.equiv ⟨i, j⟩ = P.equiv ⟨i, k⟩ := congrArg Subtype.val h
    exact sigma_mk_injective (β := fun i : P.Label => Fin (P.length i)) (P.equiv.injective he)
  · intro n
    have hi : P.cell n.val = i := (mem_partitionCell P.cell i n.val).mp n.property
    rcases hx : P.equiv.symm n.val with ⟨k, j⟩
    have hki : k = i := by simpa only [cell, hx] using hi
    subst k
    refine ⟨j, Subtype.ext ?_⟩
    have he := congrArg P.equiv hx
    simpa only [f, point, Equiv.apply_symm_apply] using he.symm

theorem card_cell (i : P.Label) : (partitionCell P.cell i).card = P.length i := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (P.pointEquiv i)).symm

theorem expect_cell (i : P.Label) (f : ℕ → ℝ) :
    (𝔼 n ∈ partitionCell P.cell i, f n.val) =
      𝔼 j : Fin (P.length i), f (P.start i + P.step i * j.val) := by
  classical
  have he := Fintype.expect_equiv (P.pointEquiv i)
    (fun j => f (P.start i + P.step i * j.val)) (fun n => f n.val.val)
    (fun j => by simp [pointEquiv, point, P.equiv_val])
  have hcoe : (𝔼 n : ↥(partitionCell P.cell i), f n.val.val) =
      𝔼 n ∈ partitionCell P.cell i, f n.val := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
    rw [Finset.sum_coe_sort (partitionCell P.cell i) (fun n : Fin N => f n.val)]
  exact hcoe.symm.trans he.symm


noncomputable def blocks (N q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    FiniteProgressionPartition N where
  Label := Fin q × Fin (N / q / H + 1)
  labelFintype := inferInstance
  start := progressionBlockStart
  step := fun _ => q
  length := fun i => truncatedProgressionLength N (progressionBlockStart i) q H
  step_pos := fun _ => hq
  equiv := (Equiv.sigmaCongrRight (fun i => (progressionBlockEquiv hq hH i).trans
    (Equiv.subtypeEquivRight (fun n => mem_partitionCell (progressionBlockLabel q H hq) i n)))).trans
    (Equiv.sigmaFiberEquiv (progressionBlockLabel q H hq))
  equiv_val := fun _ _ => rfl

end FiniteProgressionPartition
end
end R1PeriodCells

namespace DensePairLifting

open scoped BigOperators

lemma sum_blocks (f : ℕ → ℝ) (P t : ℕ) :
    (∑ x ∈ Finset.range (t * P), f x) =
      ∑ b ∈ Finset.range t, ∑ j ∈ Finset.range P, f (b * P + j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem exists_dense_block {N P : ℕ} {a δ : ℝ}
    (ha : 0 ≤ a) (f : ℕ → ℝ) (hf : ∀ i < N, f i ≤ 1)
    (hmean : (a + δ) * N ≤ ∑ i ∈ Finset.range N, f i)
    (hrem : (N % P : ℕ) < δ * (N : ℝ)) :
    ∃ b : ℕ, (b + 1) * P ≤ N ∧ a * P ≤ ∑ j ∈ Finset.range P, f (b * P + j) := by
  let t := N / P
  have hN : t * P + N % P = N := by simpa [t, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N P
  by_contra! h
  have hb : ∀ b ∈ Finset.range t, (∑ j ∈ Finset.range P, f (b * P + j)) ≤ a * P := by
    intro b hb
    apply le_of_lt (h b ?_)
    exact (Nat.mul_le_mul_right P (Finset.mem_range.mp hb)).trans (by omega)
  have hblocks := Finset.sum_le_sum hb
  rw [← sum_blocks, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hblocks
  have htail : (∑ j ∈ Finset.range (N % P), f (t * P + j)) ≤ ((N % P : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (N % P), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply hf
        have := Finset.mem_range.mp hj
        omega
      _ = _ := by simp
  have hsum := Finset.sum_range_add f (t * P) (N % P)
  rw [hN] at hsum
  have hle : (t : ℝ) * P ≤ N := by exact_mod_cast (show t * P ≤ N by omega)
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

lemma sixteen_le_exp_four : (16 : ℝ) ≤ Real.exp 4 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
       _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h _
       _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- The prime has sufficient side length for the absolute rule, leaves less than
the available surplus in an incomplete final block, and keeps enough relative length
to compose with an absolute slice of cost p. -/
theorem exists_prime_block_size {p : ℝ} (hp : 2 ≤ p) {N : ℕ}
    (hN : Real.exp ((p + 2) ^ 2) ≤ (N : ℝ)) :
    ∃ P : ℕ, Nat.Prime P ∧ Real.exp p ≤ P ∧
      (N % P : ℕ) < Real.exp (-p) * (N : ℝ) ∧
      Real.exp (-((p + 2) ^ 2)) * (N : ℝ) ≤ Real.exp (-p) * (P : ℝ) := by
  let x := Real.exp (-p) * (N : ℝ) / 4
  have h4 : 2*p + 4 ≤ (p+2)^2 := by nlinarith [sq_nonneg p]
  have hsize : 16 * Real.exp p * Real.exp p ≤ (N : ℝ) := by
    calc
      _ ≤ Real.exp 4 * Real.exp p * Real.exp p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sixteen_le_exp_four (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2*p + 4) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := (Real.exp_le_exp.mpr h4).trans hN
  have hex : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
  have he : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
  have hxp : 4 * Real.exp p ≤ x := by
    have hl := mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-p)).le
    dsimp [x]
    nlinarith only [hl, congrArg (fun z : ℝ => 16 * Real.exp p * z) hex]
  let m := ⌊x⌋₊
  have hmf : (m : ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
  have hfm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨P,hprime,hmP,hPm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm1.ne'
  have hpl : (m : ℝ) < P := by exact_mod_cast hmP
  have hpu : (P : ℝ) ≤ 2*m := by exact_mod_cast hPm
  have hδ : 0 < Real.exp (-p) * (N : ℝ) := by dsimp [x] at hxp; linarith
  refine ⟨P, hprime, by linarith, ?_, ?_⟩
  · have hr : ((N % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt N hprime.pos
    dsimp [x] at hmf
    linarith
  · have hfrac : (N : ℝ) ≤ 8 * (P:ℝ) * Real.exp p := by
      have hx2 : x ≤ 2 * (P:ℝ) := by linarith
      dsimp [x] at hx2
      have hl := mul_le_mul_of_nonneg_right hx2 (Real.exp_pos p).le
      nlinarith only [hl, congrArg (fun z : ℝ => (N:ℝ)*z) hex]
    have hcoeff : 8 ≤ Real.exp ((p+2)^2 - 2*p) :=
      (by linarith [sixteen_le_exp_four] : (8:ℝ) ≤ Real.exp 4).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hprod := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos p).le
    have hfac : 8 * Real.exp p ≤ Real.exp ((p+2)^2 - p) := by
      rw [← Real.exp_add] at hprod
      exact (show (p + 2)^2 - 2*p+p = (p+2)^2-p by ring) ▸ hprod
    have hfinal : (N:ℝ) ≤ (P:ℝ)*Real.exp ((p+2)^2-p) := by nlinarith [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg P)]
    have hn := mul_le_mul_of_nonneg_left hfinal (Real.exp_pos (-((p+2)^2))).le
    have heq : Real.exp (-((p+2)^2)) * Real.exp ((p+2)^2-p) = Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_left_comm, heq, mul_comm] at hn
    simpa only [mul_comm] using hn
end DensePairLifting

open DensePairLifting Real MvPolynomial Set
open scoped NNReal BigOperators
theorem DensePairLifting.prime_block : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x a N f hx ha hN hf hmean
  obtain ⟨P,hP,hsize,hrem,hlen⟩ := exists_prime_block_size hx (by simpa only [add_comm x 2] using hN)
  have hNpos : (0:ℝ) < N := (exp_pos _).trans_le hN
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range] at hmean
  obtain ⟨m,hm,hdense⟩ := exists_dense_block ha f hf ((le_div_iff₀ hNpos).mp hmean) hrem
  refine ⟨P,m,hP,hsize,hm,by simpa only [add_comm x 2] using hlen,?_⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j : ℕ => f (m*P+j)),le_div_iff₀ (Nat.cast_pos.mpr hP.pos)]
  exact hdense


open R1PeriodCells Real Set
open scoped BigOperators
namespace R1Period

theorem cell {N : ℕ} {p a r : ℝ} (hp : 2 ≤ p) (ha : a ∈ Icc (0:ℝ) 1)
    (P : FiniteProgressionPartition N) (hcount : (Fintype.card P.Label : ℝ) ≤ exp r)
    (hN : exp ((p+3)^2+(r+p+2)) ≤ (N:ℝ)) (F G : ℕ → ℝ)
    (hF : ∀ j : Fin N, F j.val ∈ Icc (0:ℝ) 1)
    (hscore₁ : exp (-p) ≤ 𝔼 j : Fin N, (F j.val-a)*G j.val)
    (w : P.Label → ℝ) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (herr : (𝔼 j : Fin N, dist (G j.val) (w (P.cell j))) ≤ exp (-p)/8) :
    ∃ i : P.Label, exp (-(r+p+2)) * N ≤ (P.length i : ℝ) ∧
      exp ((p+3)^2) ≤ (P.length i : ℝ) ∧
      a+exp (-(p+1)) ≤ 𝔼 j : Fin (P.length i), F (P.start i + P.step i * j.val) := by
  classical
  let u := r+p+2
  let W := (p+3)^2
  have hn : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
  let : NeZero N := ⟨by exact_mod_cast hn.ne'⟩
  let B (j : Fin N) := G j.val
  let g (j : Fin N) := (F j.val-a)*w (P.cell j)
  have hscore₂ : 7 * Real.exp (-p) / 8 ≤ 𝔼 j : Fin N, g j := by
    have he : (𝔼 j : Fin N, (F j.val-a)*B j) ≤
        𝔼 j : Fin N, (g j + dist (B j) (w (P.cell j))) :=
      Finset.expect_le_expect fun j _ => weighted_score_le_of_close (hF j) ha le_rfl
    rw [Finset.expect_add_distrib] at he
    change (𝔼 j : Fin N, dist (B j) (w (P.cell j))) ≤ _ at herr
    linarith
  have hgle (j : Fin N) : g j ≤ 1 := by
    have h₁ : F j.val-a ≤ 1 := by linarith [(hF j).2, ha.1]
    exact (mul_le_mul_of_nonneg_right h₁ (hw _).1).trans (by simpa using (hw (P.cell j)).2)
  have h₁ : Real.exp (-(p+1)) ≤ Real.exp (-p)/2 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(p+1))).le
    rw [← Real.exp_add, show -(p+1)+1 = -p by ring] at hh
    linarith
  have h₂ : Real.exp (-(p+2)) ≤ Real.exp (-p)/4 := by
    have h := Real.add_one_le_exp (1:ℝ)
    have htwo : (4:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp 1-2)]
    have hh := mul_le_mul_of_nonneg_left htwo (Real.exp_pos (-(p+2))).le
    rw [← Real.exp_add, show -(p+2)+2 = -p by ring] at hh
    linarith
  have hbudget : (Fintype.card P.Label : ℝ) * (Real.exp (-u)*N) / Fintype.card (Fin N) +
      Real.exp (-(p+1)) < 7 * Real.exp (-p) / 8 := by
    rw [Fintype.card_fin, ← mul_assoc, mul_div_cancel_right₀ _ hn.ne']
    have h := mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-u)).le
    rw [← Real.exp_add, show r + -u = -(p+2) by dsimp [u]; ring] at h
    linarith [Real.exp_pos (-p)]
  obtain ⟨i, hlen, hcell⟩ := exists_large_cell_score P.cell g
    (L := Real.exp (-u)*N) (by positivity) (Real.exp_pos _).le hgle hscore₂ hbudget
  rw [P.card_cell] at hlen
  have hlength : Real.exp W ≤ (P.length i : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hN (Real.exp_pos (-u)).le
    rw [← Real.exp_add, show -u+((p+3)^2+(r+p+2)) = W by dsimp [u,W]; ring] at hh
    exact hh.trans hlen
  let : NeZero (P.length i) := ⟨by exact_mod_cast ((Real.exp_pos _).trans_le hlength).ne'⟩
  have hconst : (𝔼 j ∈ partitionCell P.cell i, g j) =
      𝔼 j ∈ partitionCell P.cell i, (F j.val-a)*w i := by
    apply Finset.expect_congr rfl
    intro j hj
    simp only [g, (mem_partitionCell _ _ _).mp hj]
  rw [hconst, P.expect_cell i (fun n => (F n-a)*w i),
    ← Finset.expect_mul, Finset.expect_sub_distrib] at hcell
  simp only [Finset.expect_const Finset.univ_nonempty] at hcell
  have hpos : 0 ≤ (𝔼 j : Fin (P.length i), F (P.start i + P.step i * j.val)) - a := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (hw i).1, Real.exp_pos (-(p+1))]
  have bound := mul_le_mul_of_nonneg_left (hw i).2 hpos
  simp only [mul_one] at bound
  exact ⟨i,hlen,hlength,by linarith⟩

theorem periodic : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk patch ok result τ hτ hτle E hE x a b D hx ha hab hb absolute N f hN hf r g hr hg score period
  obtain ⟨q,hq,hqsize,v,hv,herr⟩ := period
  let U := (2+x)^E
  have cube : (x+2)^3 ≤ U := by dsimp [U]; rw [add_comm x 2]; exact pow_le_pow_right₀ (by linarith) hE
  let P := FiniteProgressionPartition.blocks N q (N+1) hq (by omega)
  have hlabels : Fintype.card P.Label ≤ q := by
    change Fintype.card (Fin q × Fin (N / q / (N+1) + 1)) ≤ q
    simpa only [Nat.div_eq_of_lt (Nat.lt_succ_self N), zero_add] using
      progressionBlock_label_count N q (N+1)
  have hcost : (x+3)^2 + ((x+2)^2+x+2) ≤ (x+2)^3 := by
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ x by linarith)]
  have hid (j : Fin N) : ((P.cell j).1 : ℕ) = j.val % q := by
    obtain ⟨⟨i,k⟩,rfl⟩ := P.equiv.surjective j
    change ((P.cell (P.point i k)).1 : ℕ) = (P.point i k).val % q
    rw [P.cell_point, P.point_val]
    change i.1.val = (i.1.val + q * ((N+1)*i.2.val) + q * k.val) % q
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.1.isLt]
  obtain ⟨i,hlen,hM,hmean⟩ := cell hx ⟨(exp_pos _).le.trans ha,hab.trans hb⟩ P
    ((show (Fintype.card P.Label : ℝ) ≤ q by exact_mod_cast hlabels).trans hqsize)
    ((exp_le_exp.mpr (hcost.trans cube)).trans hN) f g (fun j => hf.1 _ j.isLt) score
    (fun i => v i.1.val) (fun i => hv _ i.1.isLt) (by simpa only [hid,Real.dist_eq] using herr)
  let F (n : ℕ) := f (P.start i + P.step i * n)
  obtain ⟨Q,m,hQ,hbig,hblock,hplen,hm⟩ := DensePairLifting.prime_block (x+1) a (P.length i) F
    (by linarith) ((exp_pos _).le.trans ha) (by simpa only [show 2+(x+1)=x+3 by ring] using hM)
    (fun n hn => (hf.1 _ (P.point_lt i hn)).2) hmean
  let B (n : ℕ) := F (m*Q+n)
  have inside (n : ℕ) (hn : n<Q) : m*Q+n < P.length i := by
    rw [Nat.add_mul,Nat.one_mul] at hblock
    omega
  have line (u v j : ℕ) : P.start i + P.step i*(m*Q+u+v*j) =
      (P.start i+P.step i*(m*Q+u))+P.step i*v*j := by ring
  have hB : ok Q B := by
    refine ⟨fun n hn => hf.1 _ (P.point_lt i (inside n hn)),?_⟩
    rintro ⟨u,v,hv,gap⟩
    apply hf.2
    refine ⟨P.start i+P.step i*(m*Q+u),P.step i*v,Nat.mul_pos (P.step_pos i) hv,fun j hj => ?_⟩
    dsimp [B,F] at gap
    rw [show P.start i+P.step i*(m*Q+u)+j*(P.step i*v) = P.start i+P.step i*(m*Q+(u+j*v)) by ring]
    exact
      And.intro (P.point_lt i (inside _ (gap j hj).1)) (gap j hj).2
  obtain ⟨d,J,y,z,H,hpatch,hd,hz,hinside,hJ,hval⟩ := absolute Q B hQ
    ((exp_le_exp.mpr (by linarith : x≤x+1)).trans hbig) hB hm
  obtain ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL,hH⟩ := hpatch
  have xU : x ≤ U := by
    have := pow_le_pow_right₀ (show 1 ≤ 2+x by linarith) (show 1 ≤ E by omega)
    exact (by linarith : x≤2+x).trans (by simpa [U] using this)
  refine ⟨d,J,P.start i+P.step i*(m*Q+y),P.step i*z,H,
    ⟨w,T,φ,L,hmono,hwi,hT,hφ,hsup,hLip,hL.trans (exp_le_exp.mpr (sub_le_sub_right xU _)),hH⟩,
    by omega,Nat.mul_pos (P.step_pos i) hz,?_,?_,?_⟩
  · intro j hj; rw [← line,Nat.add_assoc]; exact P.point_lt i (inside _ (hinside j hj))
  · have e : exp (-U) ≤ exp (-((x+3)^2))*exp (-((x+2)^2+x+2)) := by
      rw [← exp_add]; apply exp_le_exp.mpr; linarith [hcost.trans cube]
    have hlen' := mul_le_mul_of_nonneg_left hlen (exp_pos (-((x+3)^2))).le
    have hstep := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : -(x+1) ≤ -x)) (Nat.cast_nonneg Q)
    rw [show 2+(x+1)=x+3 by ring] at hplen
    exact (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg N)).trans (by
      rw [mul_assoc]; exact hlen'.trans (hplen.trans (hstep.trans hJ)))
  · apply ((exp_le_exp.mpr (neg_le_neg xU)).trans hval).trans
    apply Finset.expect_le_expect
    intro j _
    have hgn : 0 ≤ H j.val := by rw [hH]; exact tsum_nonneg (fun z => (hφ _).1)
    have htarget : (1-τ)^(k-1)*b ≤ b := mul_le_of_le_one_left
      (((exp_pos _).le.trans ha).trans hab) (pow_le_one₀ (by linarith) (by linarith))
    dsimp only [B,F]; rw [← line,Nat.add_assoc]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left htarget _) hgn
end R1Period

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := R1Period.periodic
