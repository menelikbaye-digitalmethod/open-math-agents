import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sarrazola for the strict-interior target and the parent square sieve.

/-!
An interior witness has p > 1024² and p ≤ sqrt(AT/1024).
The repeated-prime witnesses have an explicit budget using the odd-prime
square tail. The remaining density question only counts simple witnesses.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical BigOperators

private def scaleConstant : ℕ := 2431 * Nat.factorial 18

private def scale (B : ℕ) : ℕ := scaleConstant * B.factorial

private def endpoint (B u : ℕ) : ℕ := scaleConstant * (B.factorial * (u + 1)) - 1

private def coefficient (B i : ℕ) : ℕ := scaleConstant / (i + 1) * B.factorial

private def quotient (B u i : ℕ) : ℕ :=
  scaleConstant / (i + 1) * (B.factorial * (u + 1)) - 1

private def depth (B : ℕ) : ℕ := 2 * Nat.log 2 B + 15

private noncomputable def smooth (B T : ℕ) : Finset ℕ :=
  (range T).filter fun u => ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p →
    p ∣ quotient B u i → p ^ 2 ≤ endpoint B u + endpoint B u

private noncomputable def bands (B T : ℕ) : Finset ℕ :=
  (range (2 * depth B)).biUnion fun j => (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p ^ (j + 2) ≤ 1024 * endpoint B u ∧ endpoint B u ≤ 1024 * p ^ (j + 2)

private def interiorWitness (B T u i p : ℕ) : Prop :=
  p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧ T < p ^ depth B ∧
    ∃ m : ℕ, 2 ≤ m ∧ m < 2 * depth B ∧
      1024 * p ^ m < endpoint B u ∧ 1024 * endpoint B u < p ^ (m + 1) ∧
      (2 ≤ quotient B u i / p ∧ ¬ (quotient B u i / p).Prime) ∧
      ∀ j < m - 1, 2 * ((((i + 1) * (quotient B u i / p)) / p ^ j) % p) < p

private noncomputable def interior (B T : ℕ) : Finset ℕ :=
  (smooth B T).filter fun u => ∃ i < 18, ∃ p, interiorWitness B T u i p

private noncomputable def simpleInterior (B T : ℕ) : Finset ℕ :=
  (smooth B T).filter fun u =>
    ∃ i < 18, ∃ p, interiorWitness B T u i p ∧ ¬ p ^ 2 ∣ quotient B u i

private def cutoff (B T : ℕ) : ℕ :=
  max (max B 1048576) (2 ^ (Nat.log 2 T / depth B))

private def cap (B T : ℕ) : ℕ := Nat.sqrt (scale B * T / 1024)

private def oddPrimeBudget (B T : ℕ) : ℕ :=
  18 * (T / cutoff B T + 2 * (cap B T / 2 + 1))

private theorem power_cutoff {B T : ℕ} (hT : 0 < T) :
    (2 ^ (Nat.log 2 T / depth B)) ^ depth B ≤ T := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hT.ne')

private theorem witness_bounds {B T u i p : ℕ} (ht : u < T)
    (hw : interiorWitness B T u i p) : cutoff B T < p ∧ p ≤ cap B T := by
  obtain ⟨hp, hpB, _, hpth, m, hm, _, hleft, hright, _, _⟩ := hw
  have big : 1048576 < p := by
    have h : (1024 * 1024) * p ^ m < p * p ^ m := by
      rw [pow_succ'] at hright
      calc
        (1024 * 1024) * p ^ m = 1024 * (1024 * p ^ m) := Nat.mul_assoc ..
        _ < 1024 * endpoint B u := Nat.mul_lt_mul_of_pos_left hleft (by decide)
        _ < p * p ^ m := hright
    exact Nat.lt_of_mul_lt_mul_right h
  have hlog : 2 ^ (Nat.log 2 T / depth B) < p := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h _).trans (power_cutoff (by omega : 0 < T)))) hpth
  refine ⟨max_lt (max_lt hpB big) hlog, Nat.le_sqrt'.mpr ?_⟩
  have hpow := Nat.pow_le_pow_right hp.pos hm
  have hend : endpoint B u ≤ scale B * T := by
    unfold endpoint scale
    rw [← Nat.mul_assoc]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
    (by rw [Nat.mul_comm]; exact ((Nat.mul_le_mul_left 1024 hpow).trans hleft.le).trans hend)

private theorem coefficient_coprime {B i p : ℕ} (hB : 69 ≤ B) (hi : i < 18)
    (hp : p.Prime) (hpB : B < p) : p.Coprime (coefficient B i) := by
  have hd : i + 1 ∣ scaleConstant :=
    (Nat.dvd_factorial (by omega) (show i + 1 ≤ 18 by omega)).trans (dvd_mul_left _ _)
  have hM : scaleConstant ∣ (Nat.factorial 18) ^ 2 := by decide +kernel
  rw [hp.coprime_iff_not_dvd, coefficient]
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · have he := Nat.mul_div_cancel' hd
    have hs : scaleConstant / (i + 1) ∣ scaleConstant := ⟨i + 1, he.symm.trans (Nat.mul_comm _ _)⟩
    have hl := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (h.trans (hs.trans hM)))
    omega
  · have hl := hp.dvd_factorial.mp h
    omega

private theorem square_hits {B i p T : ℕ} (hB : 69 ≤ B) (hi : i < 18)
    (hp : p.Prime) (hpB : B < p) :
    ((range T).filter fun u => p ^ 2 ∣ quotient B u i).card ≤ T / p ^ 2 + 1 := by
  have hc := (coefficient_coprime hB hi hp hpB).pow_left 2
  have hcong {u : ℕ} (h : p ^ 2 ∣ quotient B u i) :
      coefficient B i * (u + 1) ≡ 1 [MOD p ^ 2] := by
    have hconst : 18 ≤ scaleConstant := by decide
    have hpos : 1 ≤ coefficient B i * (u + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (Nat.factorial_pos _))
        (Nat.succ_pos _)
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hpos]
    simpa [quotient, coefficient, Nat.mul_assoc] using h
  rw [← card_range (T / p ^ 2 + 1)]
  apply card_le_card_of_injOn (fun u => u / p ^ 2)
  · intro u hu
    have huT := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right huT.le))
  · intro u hu v hv heq
    have hmod : u % p ^ 2 = v % p ^ 2 :=
      Nat.ModEq.add_right_cancel' 1
        (((hcong (mem_filter.mp hu).2).trans (hcong (mem_filter.mp hv).2).symm).cancel_left_of_coprime hc)
    have hu' := Nat.mod_add_div u (p ^ 2)
    have hv' := Nat.mod_add_div v (p ^ 2)
    change u / p ^ 2 = v / p ^ 2 at heq
    rw [heq, hmod] at hu'
    omega

private theorem square_floor_step (T b : ℕ) (hb : 0 < b) :
    2 * (T / (b + 1) ^ 2) + T / (b + 2) ≤ T / b := by
  let a := T / (b + 1) ^ 2
  let c := T / (b + 2)
  have ha : a * (b + 1) ^ 2 ≤ T := Nat.div_mul_le_self _ _
  have hb' : a * b ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (calc
    a * b * (b + 2) = a * (b * (b + 2)) := Nat.mul_assoc ..
    _ ≤ a * (b + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ T := ha)
  change 2 * a + c ≤ T / b
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    (2 * a + c) * b = 2 * (a * b) + c * b := by ring
    _ ≤ 2 * c + c * b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _
    _ = c * (b + 2) := by ring
    _ ≤ T := Nat.div_mul_le_self _ _

private theorem square_floor_tail (T b N : ℕ) (hb : 0 < b) :
    2 * (∑ j ∈ range N, T / (b + 2 * j + 1) ^ 2) + T / (b + 2 * N) ≤ T / b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.mul_add, Nat.add_assoc]
    have h := square_floor_step T (b + 2 * N) (by omega)
    rw [show b + 2 * (N + 1) = b + 2 * N + 2 by omega]
    exact (Nat.add_le_add_left h _).trans ih

private noncomputable def squareRows (B T : ℕ) : Finset ℕ := by
  let b := 2 * ((cutoff B T + 1) / 2)
  let row (i j : ℕ) :=
    let p := b + 2 * j + 1
    if p.Prime ∧ B < p then (range T).filter fun u => p ^ 2 ∣ quotient B u i else ∅
  exact (range 18).biUnion (fun i => (range (cap B T / 2 + 1)).biUnion (row i))

private theorem squareRows_bound {B T : ℕ} (hB : 69 ≤ B) :
    2 * (squareRows B T).card ≤ oddPrimeBudget B T := by
  let b := 2 * ((cutoff B T + 1) / 2)
  let N := cap B T / 2 + 1
  let row (i j : ℕ) :=
    let p := b + 2 * j + 1
    if p.Prime ∧ B < p then (range T).filter fun u => p ^ 2 ∣ quotient B u i else ∅
  let s := ∑ j ∈ range N, T / (b + 2 * j + 1) ^ 2
  have hL : 0 < cutoff B T := lt_of_lt_of_le (by omega : 0 < B)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hb : cutoff B T ≤ b := by dsimp [b]; omega
  have ht : 2 * s ≤ T / cutoff B T := by
    have h := square_floor_tail T b N (hL.trans_le hb)
    exact (Nat.le_add_right ..).trans (h.trans (Nat.div_le_div_left hb hL))
  have hrow (i : ℕ) (hi : i < 18) (j : ℕ) :
      (row i j).card ≤ T / (b + 2 * j + 1) ^ 2 + 1 := by
    dsimp only [row]
    split_ifs with hp
    · exact square_hits hB hi hp.1 hp.2
    · simp
  have hsum (i : ℕ) (hi : i ∈ range 18) :
      ((range N).biUnion (row i)).card ≤ s + N := by
    calc
      _ ≤ ∑ j ∈ range N, (row i j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range N, (T / (b + 2 * j + 1) ^ 2 + 1) :=
        sum_le_sum fun j _ => hrow i (mem_range.mp hi) j
      _ = _ := by simp [s, sum_add_distrib]
  have hall : (squareRows B T).card ≤ 18 * (s + N) := by
    change ((range 18).biUnion (fun i => (range N).biUnion (row i))).card ≤ _
    exact (card_biUnion_le_card_mul _ _ _ hsum).trans_eq (by simp)
  change 2 * (squareRows B T).card ≤ 18 * (T / cutoff B T + 2 * N)
  omega

private theorem mem_squareRows {B T u i p : ℕ} (ht : u < T) (hi : i < 18)
    (hw : interiorWitness B T u i p) (hd : p ^ 2 ∣ quotient B u i) :
    u ∈ squareRows B T := by
  let b := 2 * ((cutoff B T + 1) / 2)
  let j := p / 2 - (cutoff B T + 1) / 2
  have hp := hw.1
  have hpB := hw.2.1
  obtain ⟨hl, hu⟩ := witness_bounds ht hw
  have hL : 1048576 ≤ cutoff B T := (le_max_right _ _).trans (le_max_left _ _)
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have he : b + 2 * j + 1 = p := by dsimp [b, j]; omega
  have hj : j < cap B T / 2 + 1 := by dsimp [j]; omega
  unfold squareRows
  apply mem_biUnion.mpr
  refine ⟨i, mem_range.mpr hi, mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩⟩
  change u ∈ (if (b + 2 * j + 1).Prime ∧ B < b + 2 * j + 1 then
    (range T).filter fun v => (b + 2 * j + 1) ^ 2 ∣ quotient B v i else ∅)
  rw [he, if_pos ⟨hp, hpB⟩]
  exact mem_filter.mpr ⟨mem_range.mpr ht, hd⟩

/-- The odd-prime square budget for the interior interval. -/
def H1 : Prop := ∀ B T : ℕ, 69 ≤ B → 2 * (squareRows B T).card ≤ oddPrimeBudget B T

/-- The same interior density estimate with only witnesses of valuation one.
The explicit budget bounds twice the exceptional set removed in this step. -/
def H2 : Prop := ∀ B T : ℕ,
  (69 ≤ B ∧ (216 < B ∨ (Real.log ((scale B * T : ℕ) : ℝ)) ^ 2 < 40000 * (scale B : ℝ))) →
  36 * (T / B + Nat.sqrt (scale B * T) + 1) < (smooth B T).card →
  (2 * B) * (bands B T).card ≤ T →
  2 * (simpleInterior B T).card + 2 * (T / B) + oddPrimeBudget B T ≤ (smooth B T).card

theorem squareBudget_proved : H1 :=
  fun _ _ hB => squareRows_bound hB

private theorem mem_filter_with_instance {s : Finset ℕ} {p : ℕ → Prop}
    {d : DecidablePred p} {u : ℕ} :
    u ∈ @Finset.filter ℕ p d s ↔ u ∈ s ∧ p u :=
  @Finset.mem_filter ℕ p d s u

private theorem finish : H1 → H2 → ∀ B T : ℕ, (69 ≤ B ∧ (216 < B ∨ (Real.log ((scale B * T : ℕ) : ℝ)) ^ 2 < 40000 * (scale B : ℝ))) →
    36 * (T / B + Nat.sqrt (scale B * T) + 1) < (smooth B T).card →
    (2 * B) * (bands B T).card ≤ T →
    (interior B T).card + T / B ≤ (smooth B T).card / 2 := by
  intro hbudget h B T hB hs hb
  have hsub : interior B T ⊆ simpleInterior B T ∪ squareRows B T := by
    intro u hu
    obtain ⟨hu, i, hi, p, hp⟩ := mem_filter_with_instance.mp hu
    by_cases hd : p ^ 2 ∣ quotient B u i
    · exact mem_union_right _
        (mem_squareRows (mem_range.mp (mem_filter_with_instance.mp hu).1) hi hp hd)
    · exact mem_union_left _ (mem_filter_with_instance.mpr ⟨hu, i, hi, p, hp, hd⟩)
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  have hsq := hbudget B T hB.1
  have hsimple := h B T hB hs hb
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro hbudget h
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3
  intro B T M A n q S depth' bandSet I hB hs hb
  have hS : S = smooth B T := by
    ext u
    constructor <;> intro hu
    · exact mem_filter_with_instance.mpr (mem_filter_with_instance.mp hu)
    · exact mem_filter_with_instance.mpr (mem_filter_with_instance.mp hu)
  have hbands : bandSet = bands B T := by
    ext u
    constructor <;> intro hu
    · obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨j, hj, mem_filter_with_instance.mpr (mem_filter_with_instance.mp hju)⟩
    · obtain ⟨j, hj, hju⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨j, hj, mem_filter_with_instance.mpr (mem_filter_with_instance.mp hju)⟩
  have hI : I = interior B T := by
    ext u
    constructor <;> intro hu
    · obtain ⟨hSu, hw⟩ := mem_filter_with_instance.mp hu
      exact mem_filter_with_instance.mpr ⟨hS ▸ hSu, hw⟩
    · obtain ⟨hSu, hw⟩ := mem_filter_with_instance.mp hu
      exact mem_filter_with_instance.mpr ⟨hS.symm ▸ hSu, hw⟩
  rw [hS] at hs
  rw [hbands] at hb
  rw [hS, hI]
  exact finish hbudget h B T hB hs hb

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
