import OMAReductions.R_Erdos1164_erdos_1164_R1

/-!
Assembled proof of erdos-1164 from upstream reductions R1, R1.H2.R1 and
verified step proofs R1.H1, R1.H2.R1.H1, and R1.H2.R1.H2.
-/

section H1Sec
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Erdos1165

namespace OMA.H1Proof

/-- Partial sums of a step sequence. -/
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

/-- Number of visits to the origin at times `0, …, n`. -/
def visits (y : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦ pos y t = 0).card

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` coordinates. -/
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

lemma visits_congr {y y' : ℕ → ℤ × ℤ} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    visits y n = visits y' n := by
  unfold visits
  congr 1
  refine Finset.filter_congr fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [pos_congr h (by omega)]

/-- extension by zero of a finite window -/
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

/-- fixed-time Markov property: shifting does not change probabilities -/
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

end OMA.H1Proof

namespace OMA.H1Proof

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

/-- independence of disjoint blocks, combined with the Markov property -/
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

end OMA.H1Proof

namespace OMA.H1Proof

/-- number of `±1` paths of length `t` ending at `u` -/
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

lemma c_odd0 (j : ℕ) : c (2 * j + 1) 0 = 0 := c_odd _ _ (by push_cast; omega)

/-- the 2D count factorizes after the 45 degree rotation -/
lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

end OMA.H1Proof

namespace OMA.H1Proof

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

/-- the return probability bound, in counting form -/
lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_setOf_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring

end OMA.H1Proof

namespace OMA.H1Proof

lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

/-- return probability, as a real number -/
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = 0}).toReal

lemma prob_zero_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) :
    u X t * 4 ^ t ≤ (c t 0 : ℝ) ^ 2 := by
  have h := prob_pos_le hX t 0 0
  simp only [add_zero, sub_zero] at h
  change ℙ {ω | pos (path X ω) t = 0} * 4 ^ t ≤ _ at h
  have h' : (ℙ {ω | pos (path X ω) t = 0} * 4 ^ t).toReal ≤ ((c t 0 * c t 0 : ℕ) : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  unfold u
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4] at h'
  calc (ℙ {ω | pos (path X ω) t = 0}).toReal * 4 ^ t ≤ ((c t 0 * c t 0 : ℕ) : ℝ) := h'
    _ = (c t 0 : ℝ) ^ 2 := by push_cast; ring

lemma u_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

lemma u_odd {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) : u X (2 * j + 1) = 0 := by
  have h := prob_zero_le hX (2 * j + 1)
  rw [c_odd0] at h
  have h0 := u_nonneg X (2 * j + 1)
  have hp : (0 : ℝ) < 4 ^ (2 * j + 1) := by positivity
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  nlinarith

lemma u_even {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) (hj : 1 ≤ j) :
    u X (2 * j) ≤ 1 / (Real.pi * j) := by
  have h := prob_zero_le hX (2 * j)
  rw [c_even, pow_mul] at h
  norm_num at h
  refine le_trans ?_ (cb_sq_le j hj)
  rw [le_div_iff₀ (by positivity)]
  exact h

lemma u_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (ht : 1 ≤ t) :
    u X t ≤ 2 / (Real.pi * t) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hj : 1 ≤ j := by omega
    refine (u_even hX j hj).trans (le_of_eq ?_)
    have : (j : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [u_odd hX]
    positivity

end OMA.H1Proof

namespace OMA.H1Proof

def NoRet (m : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ s, 1 ≤ s → s ≤ m → pos y s ≠ 0}

def FR (t : ℕ) : Set (ℕ → ℤ × ℤ) := {y | pos y t = 0 ∧ ∀ s, 1 ≤ s → s < t → pos y s ≠ 0}

def Vis (n k : ℕ) : Set (ℕ → ℤ × ℤ) := {y | k ≤ visits y n}

lemma det_FR (t : ℕ) : Det t (FR t) := fun y y' h hy ↦
  ⟨by rw [← pos_congr h le_rfl]; exact hy.1,
   fun s h1 h2 ↦ by rw [← pos_congr h h2.le]; exact hy.2 s h1 h2⟩

lemma det_vis (n k : ℕ) : Det n (Vis n k) := fun y y' h hy ↦ by
  simp only [Vis, Set.mem_setOf_eq] at hy ⊢
  rw [← visits_congr h]; exact hy

lemma visits_mono (y : ℕ → ℤ × ℤ) {m n : ℕ} (h : m ≤ n) : visits y m ≤ visits y n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]

lemma pos_sh (y : ℕ → ℤ × ℤ) {t : ℕ} (ht : pos y t = 0) (s : ℕ) :
    pos (sh t y) s = pos y (t + s) := by
  rw [pos_shift, ht, zero_add]

lemma renewal_subset (n k : ℕ) (hk : 1 ≤ k) :
    Vis n (k + 1) ⊆ {y | ∃ t ∈ Finset.Icc 1 n, y ∈ FR t ∧ sh t y ∈ Vis (n - t) k} := by
  intro y hy
  simp only [Vis, Set.mem_setOf_eq, visits] at hy
  set V := (Finset.range (n + 1)).filter fun t ↦ pos y t = 0 with hV
  have h0 : 0 ∈ V := Finset.mem_filter.mpr ⟨by simp, pos_zero y⟩
  have hcard : k ≤ (V.erase 0).card := by rw [Finset.card_erase_of_mem h0]; omega
  have hne : (V.erase 0).Nonempty := Finset.card_pos.mp (by omega)
  set t := (V.erase 0).min' hne with ht
  have htm : t ∈ V.erase 0 := Finset.min'_mem _ hne
  have htm' := Finset.mem_erase.mp htm
  have htV := Finset.mem_filter.mp htm'.2
  have htn : t < n + 1 := Finset.mem_range.mp htV.1
  refine ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨htV.2, fun s h1 h2 hs ↦ ?_⟩, ?_⟩
  · have hsV : s ∈ V.erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩⟩
    have := Finset.min'_le (V.erase 0) s hsV
    omega
  · simp only [Vis, Set.mem_setOf_eq, visits]
    refine hcard.trans (Finset.card_le_card_of_injOn (fun a ↦ a - t) ?_ ?_)
    · intro a ha
      have ha' := Finset.mem_erase.mp ha
      have haV := Finset.mem_filter.mp ha'.2
      have hta : t ≤ a := Finset.min'_le (V.erase 0) a ha
      have han : a < n + 1 := Finset.mem_range.mp haV.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show a - t < n - t + 1 by omega), ?_⟩
      rw [pos_sh y htV.2, show t + (a - t) = a by omega]
      exact haV.2
    · intro a ha b hb hab
      have hta : t ≤ a := Finset.min'_le (V.erase 0) a ha
      have htb : t ≤ b := Finset.min'_le (V.erase 0) b hb
      have hab' : a - t = b - t := hab
      omega

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma renewal_step (hX : IsSimpleRandomWalkSteps X) (n k : ℕ) (hk : 1 ≤ k) :
    ℙ {ω | path X ω ∈ Vis n (k + 1)} ≤
      ℙ {ω | path X ω ∈ NoRet n}ᶜ * ℙ {ω | path X ω ∈ Vis n k} := by
  have hU : {ω | path X ω ∈ NoRet n}ᶜ = ⋃ t ∈ Finset.Icc 1 n, {ω | path X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, NoRet, Set.mem_iUnion, FR,
      Finset.mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ pos (path X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n)) fun t ↦ {ω | path X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
  have hmeasFR : ∀ t, MeasurableSet {ω | path X ω ∈ FR t} := fun t ↦ by
    rw [path_eq]; exact det_meas hX (det_FR t) 0
  have hsum : ℙ {ω | path X ω ∈ NoRet n}ᶜ = ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} := by
    rw [hU, measure_biUnion_finset hdisj fun t _ ↦ hmeasFR t]
  calc ℙ {ω | path X ω ∈ Vis n (k + 1)}
      ≤ ℙ (⋃ t ∈ Finset.Icc 1 n, {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (n - t) k}) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨t, ht, h⟩ := renewal_subset n k hk hω
        exact Set.mem_iUnion₂.mpr ⟨t, ht, h⟩
    _ ≤ ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (n - t) k} :=
        measure_biUnion_finset_le _ _
    _ = ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} * ℙ {ω | path X ω ∈ Vis (n - t) k} :=
        Finset.sum_congr rfl fun t _ ↦ prob_block hX (det_FR t) (det_vis (n - t) k)
    _ ≤ ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} * ℙ {ω | path X ω ∈ Vis n k} := by
        gcongr with t ht
        intro ω hω
        simp only [Set.mem_setOf_eq, Vis] at hω ⊢
        exact hω.trans (visits_mono _ (Nat.sub_le n t))
    _ = ℙ {ω | path X ω ∈ NoRet n}ᶜ * ℙ {ω | path X ω ∈ Vis n k} := by
        rw [hsum, Finset.sum_mul]

lemma renewal (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∀ k : ℕ, ℙ {ω | path X ω ∈ Vis n (k + 1)} ≤ ℙ {ω | path X ω ∈ NoRet n}ᶜ ^ k
  | 0 => by rw [pow_zero]; exact prob_le_one
  | k + 1 => by
    rw [pow_succ']
    refine (renewal_step hX n (k + 1) (by omega)).trans ?_
    gcongr
    exact renewal hX n k

end OMA.H1Proof

namespace OMA.H1Proof

open Real

end OMA.H1Proof

namespace OMA.H1Proof

open Real

noncomputable def q {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ NoRet m}).toReal

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.H1Proof

namespace OMA.H3Proof
open OMA.H1Proof

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma meas_block (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

/-- the return probability lower bound, in counting form -/
lemma prob_pos_ge (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_setOf_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma cb_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma u_even_ge (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := prob_pos_ge hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, c_even, pow_mul] at h'
  norm_num at h'
  refine (cb_sq_ge j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.H3Proof

namespace OMA.H3Proof
open Real

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real Filter

end OMA.H3Proof


namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

/-- the probability of being at `x` at a given time, as a real number -/
noncomputable def v (X : ℕ → Ω → ℤ × ℤ) (x : ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = x}).toReal

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real

def Hit (x : ℤ × ℤ) (n : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∃ t ≤ n, pos y t = x}

/-- hit `x` within `n` steps before returning to the origin -/
def A (x : ℤ × ℤ) (n : ℕ) : Set (ℕ → ℤ × ℤ) :=
  {y | ∃ τ ≤ n, pos y τ = x ∧ ∀ s, 1 ≤ s → s ≤ τ → pos y s ≠ 0}

lemma det_hit (x : ℤ × ℤ) (n : ℕ) : Det n (Hit x n) := fun y y' h ⟨t, ht, hy⟩ ↦
  ⟨t, ht, by rw [← pos_congr h ht]; exact hy⟩

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real Erdos1164

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real Erdos1164 Filter

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

namespace OMA.C64
open OMA.H1Proof OMA.H3Proof Real Erdos1164 Filter

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

end OMA.C64

end H1Sec

section H2R1Sec
open MeasureTheory Filter
open scoped ProbabilityTheory Real ENNReal

namespace OMA.R_Erdos1164_erdos_1164_R1_H2_R1

open Erdos1165 Erdos1164 OMA.R_Erdos1164_erdos_1164_R1

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
      {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X →
      ∀ (n d : ℕ), 4 ≤ d → d ≤ n → ∀ a : ℤ, 2 ∣ a → (d : ℤ) ≤ |a| →
        c * Real.log d / Real.log n ≤
          1 - ∑' k : ℕ, (1 - (1 : ℝ) / n) ^ (k + 1) *
            (ℙ {ω | position X (k + 1) ω = (a, 0) ∧
              ∀ j < k + 1, position X j ω ≠ (a, 0)}).toReal

def H2 : Prop :=
  ∀ {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}, IsSimpleRandomWalkSteps X →
    ∀ (n : ℕ), 2 ≤ n → ∀ (S : Finset (ℤ × ℤ)),
      S.Nonempty → (0 : ℤ × ℤ) ∉ S → ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
      (∀ z ∈ S, ∀ w ∈ insert (0 : ℤ × ℤ) S, w ≠ z →
        q ≤ 1 - ∑' k : ℕ, (1 - (1 : ℝ) / n) ^ (k + 1) *
          (ℙ {ω | position X (k + 1) ω = z - w ∧
            ∀ j < k + 1, position X j ω ≠ z - w}).toReal) →
      (ℙ {ω | ∀ x ∈ S, ∃ k ≤ n, position X k ω = x}).toReal ≤
        4 * Real.exp (-(q / 2) * Real.log S.card)

lemma closedDisc_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : closedDisc r₁ ⊆ closedDisc r₂ := by
  intro x hx
  have h1 : (r₁ : ℤ) ^ 2 ≤ (r₂ : ℤ) ^ 2 := by
    have : (r₁ : ℤ) ≤ (r₂ : ℤ) := Int.ofNat_le.mpr h
    nlinarith [Int.natCast_nonneg r₁]
  exact le_trans hx h1

lemma coveringRadius_le_of_not_covers {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    {r : ℕ} (h : ¬ Covers X n ω (closedDisc r)) :
    coveringRadius X n ω ≤ r := by
  refine csSup_le ⟨0, covers_closedDisc_zero X n ω⟩ ?_
  intro r' hr'
  by_contra hlt
  have hle : r ≤ r' := by omega
  exact h fun x hx ↦ hr' x (closedDisc_mono hle hx)

lemma log_coveringRadius_le_of_le {Ω : Type*} (X : ℕ → Ω → ℤ × ℤ) (n : ℕ) (ω : Ω)
    {C : ℝ} (hC : 0 ≤ C) {r : ℕ} (hr : (r : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)))
    (hcov : coveringRadius X n ω ≤ r) :
    Real.log (coveringRadius X n ω) ≤ C * Real.sqrt (Real.log n) := by
  rcases Nat.eq_zero_or_pos (coveringRadius X n ω) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  · have hpos' : (0 : ℝ) < (coveringRadius X n ω : ℝ) := Nat.cast_pos.mpr hpos
    have hle : (coveringRadius X n ω : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hcov
    calc Real.log (coveringRadius X n ω) ≤ Real.log (r : ℝ) := Real.log_le_log hpos' hle
      _ ≤ Real.log (Real.exp (C * Real.sqrt (Real.log n))) :=
          Real.log_le_log (lt_of_lt_of_le hpos' hle) hr
      _ = C * Real.sqrt (Real.log n) := Real.log_exp _

lemma large_n_params {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ r d M : ℕ,
        4 ≤ d ∧ 2 ∣ d ∧ d ≤ n ∧ 1 ≤ M ∧ M * d ≤ r ∧
        (r : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) ∧
        0 < Real.log n ∧
        (1 / 4 : ℝ) * C * Real.sqrt (Real.log n) ≤ Real.log d ∧
        (1 / 4 : ℝ) * C * Real.sqrt (Real.log n) ≤ Real.log M := by
  let B : ℝ := max (max (Real.log 64 / C) (4 * Real.log 4 / C)) C
  refine ⟨⌈Real.exp (B ^ 2 + 1)⌉₊ + 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hlogn_ge : B ^ 2 + 1 ≤ Real.log n := by
    have h1 : Real.exp (B ^ 2 + 1) ≤ (⌈Real.exp (B ^ 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (B ^ 2 + 1)⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (B ^ 2 + 1)⌉₊ ≤ n)
    have h3 : Real.exp (B ^ 2 + 1) ≤ (n : ℝ) := h1.trans h2
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rwa [Real.log_exp] at h4
  have hlogn_pos : 0 < Real.log n := by
    have : 0 ≤ B ^ 2 := sq_nonneg B
    linarith
  have hsqrt_ge_B : B ≤ Real.sqrt (Real.log n) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hC_sqrt_le : C * Real.sqrt (Real.log n) ≤ Real.log n := by
    have h1 : C ≤ Real.sqrt (Real.log n) := (le_max_right _ _).trans hsqrt_ge_B
    calc C * Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.log n := Real.mul_self_sqrt hlogn_pos.le
  have hlog64_le : Real.log 64 ≤ C * Real.sqrt (Real.log n) := by
    have h1 : Real.log 64 / C ≤ Real.sqrt (Real.log n) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hsqrt_ge_B
    exact ((div_le_iff₀ hC).mp h1).trans_eq (mul_comm _ _)
  have hlog4_le : 4 * Real.log 4 ≤ C * Real.sqrt (Real.log n) := by
    have h1 : 4 * Real.log 4 / C ≤ Real.sqrt (Real.log n) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hsqrt_ge_B
    exact ((div_le_iff₀ hC).mp h1).trans_eq (mul_comm _ _)
  let r : ℕ := ⌊Real.exp (C * Real.sqrt (Real.log n))⌋₊
  have hr_le_exp : (r : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) :=
    Nat.floor_le (Real.exp_pos _).le
  have hr_le_n : r ≤ n := by
    have h1 : (r : ℝ) ≤ (n : ℝ) := by
      calc (r : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) := hr_le_exp
        _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hC_sqrt_le
        _ = (n : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < n))
    exact Nat.cast_le.mp h1
  have hexp64 : (64 : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) := by
    calc (64 : ℝ) = Real.exp (Real.log 64) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (C * Real.sqrt (Real.log n)) := Real.exp_le_exp.mpr hlog64_le
  have hr_ge_64 : 64 ≤ r := Nat.le_floor hexp64
  have hr_half_exp : Real.exp (C * Real.sqrt (Real.log n)) / 2 ≤ (r : ℝ) := by
    have h1 : Real.exp (C * Real.sqrt (Real.log n)) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let sr : ℕ := Nat.sqrt r
  have hsr_ge_8 : 8 ≤ sr := Nat.le_sqrt.mpr (by omega)
  have hsr_sq : sr * sr ≤ r := Nat.sqrt_le r
  have hr_lt_sq : r < (sr + 1) * (sr + 1) := Nat.lt_succ_sqrt r
  let d : ℕ := 2 * (sr / 2)
  have hd_even : 2 ∣ d := ⟨sr / 2, rfl⟩
  have hd_le_sr : d ≤ sr := by omega
  have hd_ge_4 : 4 ≤ d := by omega
  have hd_le_r : d ≤ r := by
    have : sr ≤ r := by nlinarith
    omega
  have hd_le_n : d ≤ n := hd_le_r.trans hr_le_n
  have hd_ge_half : (sr + 1 : ℝ) / 2 ≤ (d : ℝ) := by
    have : sr + 1 ≤ 2 * d := by omega
    have : (sr + 1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
    linarith
  let M : ℕ := r / d
  have hM_ge_sr : sr ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hM_ge_half : (sr + 1 : ℝ) / 2 ≤ (M : ℝ) := by
    have : (sr : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM_ge_sr
    have : sr + 1 ≤ 2 * sr := by omega
    have : (sr + 1 : ℝ) ≤ 2 * (sr : ℝ) := by exact_mod_cast this
    linarith
  have hM_pos : 1 ≤ M := by omega
  have hMd_le_r : M * d ≤ r := Nat.div_mul_le_self r d
  have hsqrt_r_lt : Real.sqrt (r : ℝ) < (sr : ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have h1 : r < (sr + 1) ^ 2 := by rw [sq]; exact hr_lt_sq
    have h2 : (r : ℝ) < ((sr + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hE_half : Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n))) / 4 ≤ (sr + 1 : ℝ) / 2 := by
    have h1 : Real.exp (C * Real.sqrt (Real.log n)) / 4 ≤ (r : ℝ) / 2 := by linarith
    have h2 : Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n))) / 2 ≤ Real.sqrt (r : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n)))) ^ 2 =
          Real.exp (C * Real.sqrt (Real.log n)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc (Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n))) / 2) ^ 2
          = Real.exp (C * Real.sqrt (Real.log n)) / 4 := by rw [div_pow, hsq]; norm_num
        _ ≤ (r : ℝ) / 2 := h1
        _ ≤ (r : ℝ) := by linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
    linarith
  have hexp_pos : 0 < Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n))) / 4 := by positivity
  have hlow : (1 / 4 : ℝ) * C * Real.sqrt (Real.log n) ≤
      Real.log (Real.exp ((1 / 2 : ℝ) * (C * Real.sqrt (Real.log n))) / 4) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  exact ⟨r, d, M, hd_ge_4, hd_even, hd_le_n, hM_pos, hMd_le_r, hr_le_exp, hlogn_pos,
    hlow.trans (Real.log_le_log hexp_pos (hE_half.trans hd_ge_half)),
    hlow.trans (Real.log_le_log hexp_pos (hE_half.trans hM_ge_half))⟩

theorem main : H1 → H2 → OMA.R_Erdos1164_erdos_1164_R1.H2 := by
  intro h1 h2 Ω _ _ X hX ε hε
  obtain ⟨c₀, hc₀, hc₀_bound⟩ := h1
  let c : ℝ := min c₀ 1
  have hc_pos : 0 < c := lt_min hc₀ zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_le0 : c ≤ c₀ := min_le_left _ _
  let C : ℝ := Real.sqrt (32 * (4 / ε) / c) + 1
  have hC_pos : 0 < C := by positivity
  have hC_sq : 4 / ε ≤ (c / 32) * C ^ 2 := by
    have h1' : 32 * (4 / ε) / c ≤ C ^ 2 := by
      have hnon : 0 ≤ 32 * (4 / ε) / c := by positivity
      have hsq : Real.sqrt (32 * (4 / ε) / c) ≤ C := by dsimp [C]; linarith
      calc 32 * (4 / ε) / c = (Real.sqrt (32 * (4 / ε) / c)) ^ 2 := (Real.sq_sqrt hnon).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have h2' : (c / 32) * (32 * (4 / ε) / c) ≤ (c / 32) * C ^ 2 :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have h3' : (c / 32) * (32 * (4 / ε) / c) = 4 / ε := by field_simp
    linarith
  have hC_exp : 4 * Real.exp (-((c / 32) * C ^ 2)) ≤ ε := by
    have h1' : 4 / ε ≤ Real.exp ((c / 32) * C ^ 2) := by
      have := Real.add_one_le_exp ((c / 32) * C ^ 2)
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ hε).mp h1'
    linarith
  obtain ⟨N₀, hN₀⟩ := large_n_params hC_pos
  refine ⟨C, eventually_atTop.mpr ⟨N₀ + 4, fun n hn ↦ ?_⟩⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨r, d, M, hd_ge_4, hd_even, hd_le_n, hM_pos, hMd_le_r, hr_le_exp, hlogn_pos,
    hlogd_low, hlogM_low⟩ := hN₀ n (by omega)
  let S : Finset (ℤ × ℤ) := (Finset.Icc 1 M).image (fun j ↦ (((j * d : ℕ) : ℤ), (0 : ℤ)))
  have hS_ne : S.Nonempty :=
    ⟨(((1 * d : ℕ) : ℤ), (0 : ℤ)),
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM_pos⟩, rfl⟩⟩
  have hS_zero : (0 : ℤ × ℤ) ∉ S := by
    intro h0
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp h0
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : (j * d : ℕ) = 0 := by
      have := congrArg Prod.fst hj0
      simpa using this
    nlinarith
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1' : (a * d : ℕ) = b * d := by
        have := congrArg Prod.fst hab
        simpa using this
      exact Nat.eq_of_mul_eq_mul_right (by omega) h1'
  have hS_sub : (S : Set (ℤ × ℤ)) ⊆ closedDisc r := by
    intro x hx
    rw [Finset.mem_coe] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    have hjd : j * d ≤ r := (Nat.mul_le_mul_right d hjM).trans hMd_le_r
    show ((j * d : ℕ) : ℤ) ^ 2 + (0 : ℤ) ^ 2 ≤ (r : ℤ) ^ 2
    have hjd' : ((j * d : ℕ) : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr hjd
    nlinarith [Int.natCast_nonneg (j * d)]
  let q : ℝ := c * Real.log d / Real.log n
  have hlogd_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlogd_le : Real.log d ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hd_le_n)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hlogn_pos]
    calc c * Real.log d ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hc_le1 hlogd_pos.le
      _ = Real.log d := one_mul _
      _ ≤ Real.log n := hlogd_le
  have hq_pair : ∀ z ∈ S, ∀ w ∈ insert (0 : ℤ × ℤ) S, w ≠ z →
      q ≤ 1 - ∑' k : ℕ, (1 - (1 : ℝ) / n) ^ (k + 1) *
        (ℙ {ω | position X (k + 1) ω = z - w ∧
          ∀ j < k + 1, position X j ω ≠ z - w}).toReal := by
    intro z hz w hw hwz
    obtain ⟨jz, hjz, rfl⟩ := Finset.mem_image.mp hz
    have hw_ex : ∃ iw : ℕ, iw ≤ M ∧ w = (((iw * d : ℕ) : ℤ), (0 : ℤ)) := by
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · refine ⟨0, by omega, ?_⟩
        ext <;> simp
      · obtain ⟨iw, hiw, rfl⟩ := Finset.mem_image.mp hwS
        exact ⟨iw, (Finset.mem_Icc.mp hiw).2, rfl⟩
    obtain ⟨iw, -, rfl⟩ := hw_ex
    have hne : iw ≠ jz := by
      intro heq
      subst heq
      exact hwz rfl
    have hzw_eq : (((jz * d : ℕ) : ℤ), (0 : ℤ)) - (((iw * d : ℕ) : ℤ), (0 : ℤ)) =
        (((jz : ℤ) - iw) * (d : ℤ), (0 : ℤ)) := by
      ext <;> simp <;> ring
    rw [hzw_eq]
    have hdiv : (2 : ℤ) ∣ (((jz : ℤ) - iw) * (d : ℤ)) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_even) _
    have habs : (d : ℤ) ≤ |((jz : ℤ) - iw) * (d : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      have h1' : (1 : ℤ) ≤ |(jz : ℤ) - iw| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      calc (d : ℤ) = 1 * (d : ℤ) := (one_mul _).symm
        _ ≤ |(jz : ℤ) - iw| * (d : ℤ) := mul_le_mul_of_nonneg_right h1' (Int.natCast_nonneg d)
    have hbound := hc₀_bound hX n d hd_ge_4 hd_le_n (((jz : ℤ) - iw) * (d : ℤ)) hdiv habs
    have hc_mul : q ≤ c₀ * Real.log d / Real.log n := by
      dsimp [q]
      gcongr
    exact hc_mul.trans hbound
  have hprob_cov : (ℙ {ω | ∀ x ∈ S, ∃ k ≤ n, position X k ω = x}).toReal ≤
      4 * Real.exp (-(q / 2) * Real.log S.card) :=
    h2 hX n hn2 S hS_ne hS_zero q hq_nonneg hq_le1 hq_pair
  have hexp_bound : (c / 32) * C ^ 2 ≤ (q / 2) * Real.log S.card := by
    rw [hS_card]
    dsimp [q]
    have h0 : 0 ≤ (1 / 4 : ℝ) * C * Real.sqrt (Real.log n) := by positivity
    have hmul : ((1 / 4 : ℝ) * C * Real.sqrt (Real.log n)) ^ 2 ≤ Real.log d * Real.log M := by
      calc ((1 / 4 : ℝ) * C * Real.sqrt (Real.log n)) ^ 2
          = ((1 / 4 : ℝ) * C * Real.sqrt (Real.log n)) * ((1 / 4 : ℝ) * C * Real.sqrt (Real.log n)) := sq _
        _ ≤ Real.log d * Real.log M := mul_le_mul hlogd_low hlogM_low h0 hlogd_pos.le
    have hsq : ((1 / 4 : ℝ) * C * Real.sqrt (Real.log n)) ^ 2 = (1 / 16 : ℝ) * C ^ 2 * Real.log n := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlogn_pos.le]
      ring
    rw [hsq] at hmul
    have hln_ne : Real.log n ≠ 0 := hlogn_pos.ne'
    have hc2_nonneg : (0 : ℝ) ≤ c / 2 := by positivity
    calc (c / 32) * C ^ 2 = (c / 2) * ((1 / 16 : ℝ) * C ^ 2 * Real.log n) / Real.log n := by
          field_simp [hln_ne]; norm_num
      _ ≤ (c / 2) * (Real.log d * Real.log M) / Real.log n := by gcongr
      _ = (c * Real.log d / Real.log n / 2) * Real.log M := by ring
  have hprob_small : (ℙ {ω | ∀ x ∈ S, ∃ k ≤ n, position X k ω = x}).toReal ≤ ε := by
    refine hprob_cov.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans hC_exp
  let E_good : Set Ω := {ω | Real.log (coveringRadius X n ω) ≤ C * Real.sqrt (Real.log n)}
  have hmeas_good : MeasurableSet E_good :=
    meas_event hX.measurable n (fun k ↦ Real.log (k : ℝ) ≤ C * Real.sqrt (Real.log n))
  have hcompl_sub : E_goodᶜ ⊆ {ω | ∀ x ∈ S, ∃ k ≤ n, position X k ω = x} := by
    intro ω hω
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    have hcov_r : Covers X n ω (closedDisc r) := by
      by_contra hncov
      have hle := coveringRadius_le_of_not_covers X n ω hncov
      have hlog := log_coveringRadius_le_of_le X n ω hC_pos.le hr_le_exp hle
      linarith
    intro x hx
    exact hcov_r x (hS_sub hx)
  have hcompl_le : (ℙ E_goodᶜ).toReal ≤ ε := by
    calc (ℙ E_goodᶜ).toReal ≤ (ℙ {ω | ∀ x ∈ S, ∃ k ≤ n, position X k ω = x}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcompl_sub)
      _ ≤ ε := hprob_small
  rw [prob_compl_eq_one_sub hmeas_good, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one] at hcompl_le
  linarith

end OMA.R_Erdos1164_erdos_1164_R1_H2_R1
end H2R1Sec

section H2H1Sec
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Erdos1165

namespace OMA.AxisGreen

/-- Partial sums of a step sequence. -/
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` coordinates. -/
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

/-- extension by zero of a finite window -/
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

/-- fixed-time Markov property: shifting does not change probabilities -/
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]


lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

/-- independence of disjoint blocks, combined with the Markov property -/
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet


/-- number of `±1` paths of length `t` ending at `u` -/
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

lemma c_odd0 (j : ℕ) : c (2 * j + 1) 0 = 0 := c_odd _ _ (by push_cast; omega)

/-- the 2D count factorizes after the 45 degree rotation -/
lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring


def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

/-- the return probability bound, in counting form -/
lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring


lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

/-- return probability, as a real number -/
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = 0}).toReal

lemma prob_zero_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) :
    u X t * 4 ^ t ≤ (c t 0 : ℝ) ^ 2 := by
  have h := prob_pos_le hX t 0 0
  simp only [add_zero, sub_zero] at h
  change ℙ {ω | pos (path X ω) t = 0} * 4 ^ t ≤ _ at h
  have h' : (ℙ {ω | pos (path X ω) t = 0} * 4 ^ t).toReal ≤ ((c t 0 * c t 0 : ℕ) : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  unfold u
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4] at h'
  calc (ℙ {ω | pos (path X ω) t = 0}).toReal * 4 ^ t ≤ ((c t 0 * c t 0 : ℕ) : ℝ) := h'
    _ = (c t 0 : ℝ) ^ 2 := by push_cast; ring

lemma u_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

lemma u_odd {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) : u X (2 * j + 1) = 0 := by
  have h := prob_zero_le hX (2 * j + 1)
  rw [c_odd0] at h
  have h0 := u_nonneg X (2 * j + 1)
  have hp : (0 : ℝ) < 4 ^ (2 * j + 1) := by positivity
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  nlinarith

lemma u_even {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) (hj : 1 ≤ j) :
    u X (2 * j) ≤ 1 / (Real.pi * j) := by
  have h := prob_zero_le hX (2 * j)
  rw [c_even, pow_mul] at h
  norm_num at h
  refine le_trans ?_ (cb_sq_le j hj)
  rw [le_div_iff₀ (by positivity)]
  exact h

lemma u_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (ht : 1 ≤ t) :
    u X t ≤ 2 / (Real.pi * t) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hj : 1 ≤ j := by omega
    refine (u_even hX j hj).trans (le_of_eq ?_)
    have : (j : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [u_odd hX]
    positivity

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]
variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma meas_block (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

/-- the return probability lower bound, in counting form -/
lemma prob_pos_ge (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

open Real

lemma cb_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma u_even_ge (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := prob_pos_ge hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, c_even, pow_mul] at h'
  norm_num at h'
  refine (cb_sq_ge j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

noncomputable def p (X : ℕ → Ω → ℤ × ℤ) (z : ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = z}).toReal

lemma axis_count (hX : IsSimpleRandomWalkSteps X) (a : ℤ) (t : ℕ) :
    p X (a, 0) t * 4 ^ t = (c t a : ℝ) ^ 2 := by
  have h := le_antisymm (prob_pos_le hX t a 0) (prob_pos_ge hX t a 0)
  have he := congrArg ENNReal.toReal h
  simp only [add_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, Nat.cast_mul] at he
  change _ * _ ^ t = _ at he
  simpa only [p, show (4 : ℝ≥0∞).toReal = 4 by norm_num, pow_two] using he

lemma axis_max (hX : IsSimpleRandomWalkSteps X) {a : ℤ} (ha : 2 ∣ a) (t : ℕ) :
    p X (a, 0) t ≤ u X t := by
  have hc : c t a ≤ c t 0 := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
    · by_cases h : a < -((2 * j : ℕ) : ℤ)
      · simp [c_neg _ _ h]
      · let i := ((a + (2 * j : ℕ)) / 2).toNat
        have hi : 2 * (i : ℤ) - (2 * j : ℕ) = a := by dsimp [i]; omega
        rw [← hi, c_choose, c_even]
        exact Nat.choose_le_centralBinom _ _
    · rw [c_odd (2 * j + 1) a (by push_cast; omega)]
      exact Nat.zero_le _
  have h0 : u X t * 4 ^ t = (c t 0 : ℝ) ^ 2 := axis_count hX 0 t
  apply le_of_mul_le_mul_right (a := (4 : ℝ) ^ t) ?_ (by positivity)
  rw [axis_count hX, h0]
  gcongr

lemma c_far : ∀ (t : ℕ) (a : ℤ), (t : ℤ) < |a| → c t a = 0
  | 0, a, h => by simp [c, abs_pos.mp (show 0 < |a| from h)]
  | t + 1, a, h => by
    simp only [c]
    rw [c_far t (a - 1) (by
      push_cast at h
      rcases lt_abs.mp h with hp | hn <;> apply lt_abs.mpr <;> omega),
      c_far t (a + 1) (by
      push_cast at h
      rcases lt_abs.mp h with hp | hn <;> apply lt_abs.mpr <;> omega), add_zero]

lemma axis_far (hX : IsSimpleRandomWalkSteps X) {t : ℕ} {a : ℤ} (ht : (t : ℤ) < |a|) :
    p X (a, 0) t = 0 := by
  have h := axis_count hX a t
  rw [c_far t a ht] at h
  simpa using h

def firstAt (z : ℤ × ℤ) (h : ℕ) : Set (ℕ → ℤ × ℤ) :=
  {y | pos y h = z ∧ ∀ j < h, pos y j ≠ z}

lemma det_first (z : ℤ × ℤ) (t : ℕ) : Det t (firstAt z t) :=
  fun _ _ h hy ↦ ⟨(pos_congr h le_rfl).symm.trans hy.1,
    fun j hj he ↦ hy.2 j hj ((pos_congr h hj.le).trans he)⟩

noncomputable def f (X : ℕ → Ω → ℤ × ℤ) (z : ℤ × ℤ) (h : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ firstAt z h}).toReal

lemma renewal (hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) (t : ℕ) :
    p X z t = ∑ h ∈ Finset.range (t + 1), f X z h * u X (t - h) := by
  classical
  let E (h : ℕ) : Set Ω := {ω | path X ω ∈ firstAt z h ∧
    sh h (path X ω) ∈ {y | pos y (t - h) = 0}}
  have hd : Set.PairwiseDisjoint (↑(Finset.range (t + 1))) E := by
    intro h _ k _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hh, -⟩ ⟨hk, -⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hk.2 h hlt hh.1
    · exact hh.2 k hlt hk.1
  have hU : {ω | pos (path X ω) t = z} = ⋃ h ∈ Finset.range (t + 1), E h := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro ht
      have hex : ∃ j, pos (path X ω) j = z := ⟨t, ht⟩
      let h := Nat.find hex
      have hh : pos (path X ω) h = z := Nat.find_spec hex
      have hle : h ≤ t := Nat.find_min' hex ht
      refine ⟨h, by omega, ⟨hh, fun j hj ↦ Nat.find_min hex hj⟩, ?_⟩
      have eq := pos_shift (path X ω) h (t - h)
      rw [Nat.add_sub_of_le hle, ht, hh] at eq
      exact add_left_cancel (show z + pos (sh h (path X ω)) (t - h) = z + 0 by simpa using eq.symm)
    · rintro ⟨h, hle, hh, hz⟩
      have eq := pos_shift (path X ω) h (t - h)
      rw [Nat.add_sub_of_le (by omega), hh.1, show pos (sh h (path X ω)) (t-h) = 0 from hz,
        add_zero] at eq
      exact eq
  unfold p
  rw [hU, measure_biUnion_finset hd (fun h _ ↦ meas_block hX (det_first z h) (det_pos (t-h) 0)),
    ENNReal.toReal_sum (fun h _ ↦ measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro h _
  change (ℙ {ω | path X ω ∈ firstAt z h ∧ sh h (path X ω) ∈ {y | pos y (t-h) = 0}}).toReal = _
  rw [prob_block hX (det_first z h) (det_pos (t-h) 0), ENNReal.toReal_mul]
  rfl

lemma weighted_summable {v : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1)
    (hv : ∀ t, 0 ≤ v t) (hv1 : ∀ t, v t ≤ 1) : Summable (fun t ↦ s ^ t * v t) :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hs t) (hv t))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hs t) (hv1 t))
    (summable_geometric_of_lt_one hs hs1)

lemma prob_real_le_one (E : Set Ω) : (ℙ E).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (prob_le_one (s := E))

noncomputable def green (X : ℕ → Ω → ℤ × ℤ) (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  ∑' t, s ^ t * p X z t

lemma sum_p {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (z : ℤ × ℤ) :
    Summable (fun t ↦ s ^ t * p X z t) :=
  weighted_summable hs hs1 (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ prob_real_le_one _)

lemma green_renewal (hX : IsSimpleRandomWalkSteps X) (z : ℤ × ℤ) (hz : z ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    green X s z = (∑' k : ℕ, s ^ (k + 1) * f X z (k + 1)) * green X s 0 := by
  have hf : Summable (fun t ↦ s ^ t * f X z t) :=
    weighted_summable hs hs1 (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ prob_real_le_one _)
  have hzero : f X z 0 = 0 := by
    have he : {ω | path X ω ∈ firstAt z 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω h
      exact hz (h.1.symm.trans (pos_zero _))
    simp [f, he]
  have hshift := hf.tsum_eq_zero_add
  simp only [pow_zero, one_mul, hzero, zero_add] at hshift
  rw [← hshift]
  unfold green
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf.norm (sum_p (X := X) hs hs1 0).norm]
  apply tsum_congr
  intro t
  rw [renewal hX z t, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : k + (t - k) = t := Nat.add_sub_of_le (by simpa using hk : k ≤ t)
  change s ^ t * (f X z k * u X (t-k)) = s ^ k * f X z k * (s ^ (t-k) * u X (t-k))
  calc _ = (s ^ k * s ^ (t-k)) * (f X z k * u X (t-k)) := by rw [← pow_add, he]
       _ = _ := by ring

lemma green_upper (hX : IsSimpleRandomWalkSteps X) {n : ℕ} (hn : 4 ≤ n) :
    green X (1 - 1 / (n : ℝ)) 0 ≤ 2 * log n := by
  let s : ℝ := 1 - 1 / n
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_iff₀ hn0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hn0]
  have hseries := hasSum_pow_div_log_of_abs_lt_one (show |s| < 1 by rwa [abs_of_nonneg hs])
  have hu := sum_p (X := X) hs hs1 0
  have hu' := (summable_nat_add_iff 1).mpr hu
  have htail : ∑' k : ℕ, s ^ (k + 1) * p X 0 (k+1) ≤ -log (1-s) := by
    rw [← hseries.tsum_eq]
    apply hu'.tsum_le_tsum _ hseries.summable
    intro k
    change s ^ (k+1) * u X (k+1) ≤ _
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs _)
    refine (u_le hX (k+1) (by omega)).trans ?_
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ π - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (k : ℝ) by positivity)]
  have hlog : 1 ≤ log (n : ℝ) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 4) hn4
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have he : 1-s = (n : ℝ)⁻¹ := by simp [s, one_div]
  rw [he, log_inv, neg_neg] at htail
  change (∑' t, s ^ t * p X 0 t) ≤ _
  rw [hu.tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  linarith [show p X 0 0 ≤ 1 from prob_real_le_one _]

lemma green_gap (hX : IsSimpleRandomWalkSteps X) {n d : ℕ} (hd : 4 ≤ d) (hdn : d ≤ n)
    {a : ℤ} (ha : 2 ∣ a) (had : (d : ℤ) ≤ |a|) :
    log d ≤ 4 * π * (green X (1 - 1 / (n : ℝ)) 0 - green X (1 - 1 / (n : ℝ)) (a,0)) := by
  let s : ℝ := 1 - 1 / n
  let m := d / 4
  let D (t : ℕ) := s ^ t * p X 0 t - s ^ t * p X (a,0) t
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hd.trans hdn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_iff₀ hn0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hn0]
  have hD : Summable D := (sum_p (X := X) hs hs1 0).sub (sum_p hs hs1 (a,0))
  have hDpos (t : ℕ) : 0 ≤ D t :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (axis_max hX ha t) (pow_nonneg hs _))
  have hearly {j : ℕ} (hj : j ≤ m) : ((j : ℝ) + 1)⁻¹ ≤ 2 * π * D (2 * j) := by
    have ht : 2 * j < d := by dsimp [m] at hj; omega
    have hreach := axis_far hX ((show ((2*j : ℕ) : ℤ) < d by exact_mod_cast ht).trans_le had)
    have ht' : 4 * (j : ℝ) ≤ n := by exact_mod_cast (show 4*j ≤ n by dsimp [m] at hj; omega)
    have hpow : (1 / 2 : ℝ) ≤ s ^ (2*j) := by
      have hb := one_add_mul_le_pow (a := -(1 / (n : ℝ))) (by linarith : -2 ≤ -(1 / (n : ℝ))) (2*j)
      change _ ≤ (1 + -(1 / (n : ℝ))) ^ (2*j)
      apply le_trans _ hb
      push_cast
      field_simp
      linarith
    dsimp only [D]
    rw [hreach, mul_zero, sub_zero]
    have hlo := mul_le_mul hpow (u_even_ge hX j) (by positivity) (pow_nonneg hs _)
    change _ ≤ 2 * π * (s ^ (2*j) * u X (2*j))
    calc ((j : ℝ) + 1)⁻¹ = 2 * π * ((1/2) * (1 / (π * ((j:ℝ)+1)))) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have hsub : ∑ j ∈ Finset.range (m+1), D (2*j) ≤ ∑' t, D t := by
    have he := hD.sum_le_tsum ((Finset.range (m+1)).image (fun j ↦ 2*j)) (fun t _ ↦ hDpos t)
    rwa [Finset.sum_image (by intro i _ j _ hij; dsimp at hij; omega)] at he
  have hH : (harmonic (m+1) : ℝ) ≤ 2 * π * ∑' t, D t := by
    calc (harmonic (m+1) : ℝ) = ∑ j ∈ Finset.range (m+1), ((j : ℝ)+1)⁻¹ := by
          simp [harmonic, Rat.cast_sum]
      _ ≤ ∑ j ∈ Finset.range (m+1), 2 * π * D (2*j) :=
          Finset.sum_le_sum fun j hj ↦ hearly (by simpa using hj)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmsq : (d : ℝ) ≤ ((m:ℝ) + 2)^2 := by
    have hm : (d : ℝ) ≤ 4 * (m:ℝ) + 3 := by exact_mod_cast (show d ≤ 4*m+3 by dsimp [m]; omega)
    nlinarith [sq_nonneg (m:ℝ)]
  have hlog := log_le_log hdpos hmsq
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hh := log_add_one_le_harmonic (m+1)
  push_cast at hh
  rw [show (m:ℝ) + 1 + 1 = (m:ℝ) + 2 by ring] at hh
  have hsum : (∑' t, D t) = green X s 0 - green X s (a,0) :=
    (sum_p hs hs1 0).tsum_sub (sum_p hs hs1 (a,0))
  rw [hsum] at hH
  change log d ≤ 4 * π * (green X s 0 - green X s (a,0))
  linarith only [hlog, hh, hH]

end OMA.AxisGreen

open OMA.AxisGreen Real

-- Credit: @MrSeizy
lemma h2_h1_solution : OMA.R_Erdos1164_erdos_1164_R1_H2_R1.H1 := by
  refine ⟨1 / (8 * π), by positivity, ?_⟩
  intro Ω _ _ X hX n d hd hdn a ha had
  let s : ℝ := 1 - 1 / n
  let z : ℤ × ℤ := (a,0)
  let F := ∑' k : ℕ, s ^ (k+1) * f X z (k+1)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hd.trans hdn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 ≤ s := by dsimp [s]; rw [sub_nonneg, div_le_iff₀ hn0]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith [one_div_pos.mpr hn0]
  have hz : z ≠ 0 := by
    intro he
    have h : a = 0 := congrArg Prod.fst he
    rw [h, abs_zero] at had
    omega
  have hr : green X s z = F * green X s 0 := green_renewal hX z hz hs hs1
  have hg : log d ≤ 4 * π * (green X s 0 - green X s z) := green_gap hX hd hdn ha had
  have hupper : green X s 0 ≤ 2 * log n := green_upper hX (hd.trans hdn)
  have hdlog : 0 < log (d:ℝ) := log_pos (by exact_mod_cast (show 1 < d by omega))
  have hnlog : 0 < log (n:ℝ) := log_pos (by linarith)
  rw [hr, ← one_sub_mul] at hg
  have hG : 0 ≤ green X s 0 := tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hs t) ENNReal.toReal_nonneg
  have hF : 0 ≤ 1-F := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * π by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hneg.le hG)
    linarith
  have hbound := hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper hF)
    (show 0 ≤ 4 * π by positivity))
  change 1 / (8 * π) * log d / log n ≤ 1-F
  rw [div_le_iff₀ hnlog, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith
end H2H1Sec

section H2H2Sec
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Erdos1165

namespace OMA.DiscountedCover

/-- Partial sums of a step sequence. -/
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` coordinates. -/
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

/-- extension by zero of a finite window -/
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

/-- fixed-time Markov property: shifting does not change probabilities -/
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

/-- independence of disjoint blocks, combined with the Markov property -/
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

abbrev Site := ℤ × ℤ
abbrev Walk := ℕ → Site

def doneBy (A : Finset Site) (t : ℕ) (y : Walk) : Prop :=
  ∀ z ∈ A, ∃ i ≤ t, pos y i = z

def first (A : Finset Site) (t : ℕ) : Set Walk :=
  {y | doneBy A t y ∧ ∀ i < t, ¬doneBy A i y}

def hit (z : Site) (t : ℕ) : Set Walk :=
  {y | pos y t = z ∧ ∀ i < t, pos y i ≠ z}

def lastAt (A : Finset Site) (z : Site) (t : ℕ) := first A t ∩ hit z t

def missing (B : Finset Site) (z : Site) (t : ℕ) : Set Walk :=
  {y | y ∈ first B t ∧ ∀ i ≤ t, pos y i ≠ z}

def endpoint (E : Set Walk) (w : Site) (t : ℕ) : Set Walk :=
  {y | y ∈ E ∧ pos y t = w}

lemma done_congr {A : Finset Site} {i t : ℕ} {y y' : Walk}
    (h : ∀ j < t, y j = y' j) (hi : i ≤ t) : doneBy A i y ↔ doneBy A i y' := by
  unfold doneBy
  constructor <;> intro hd z hz <;> obtain ⟨j, hj, he⟩ := hd z hz
  · exact ⟨j, hj, (pos_congr h (hj.trans hi)).symm.trans he⟩
  · exact ⟨j, hj, (pos_congr h (hj.trans hi)).trans he⟩

lemma det_first (A : Finset Site) (t : ℕ) : Det t (first A t) := by
  intro y y' h ⟨hd, he⟩
  exact ⟨(done_congr h le_rfl).mp hd, fun i hi hd' ↦
    he i hi ((done_congr h hi.le).mpr hd')⟩

lemma det_hit (z : Site) (t : ℕ) : Det t (hit z t) := by
  intro y y' h ⟨he, hn⟩
  exact ⟨(pos_congr h le_rfl).symm.trans he, fun i hi h' ↦
    hn i hi ((pos_congr h hi.le).trans h')⟩

lemma det_missing (B : Finset Site) (z : Site) (t : ℕ) : Det t (missing B z t) := by
  intro y y' h ⟨hf, hm⟩
  exact ⟨det_first B t y y' h hf, fun i hi he ↦ hm i hi ((pos_congr h hi).trans he)⟩

lemma det_endpoint {E : Set Walk} {t : ℕ} (hE : Det t E) (w : Site) :
    Det t (endpoint E w t) := by
  intro y y' h ⟨he, hp⟩
  exact ⟨hE _ _ h he, (pos_congr h le_rfl).symm.trans hp⟩

lemma exists_first {A : Finset Site} {t : ℕ} {y : Walk} (h : doneBy A t y) :
    ∃ i ≤ t, y ∈ first A i := by
  classical
  have hex : ∃ i, doneBy A i y := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun _ ↦ Nat.find_min hex⟩

lemma first_endpoint {A : Finset Site} {t : ℕ} {y : Walk} (hf : y ∈ first A t) :
    pos y t ∈ insert 0 A := by
  classical
  cases t with
  | zero => simp [pos]
  | succ k =>
    have hn := hf.2 k (Nat.lt_succ_self k)
    unfold doneBy at hn
    push Not at hn
    obtain ⟨z, hz, hn⟩ := hn
    obtain ⟨i, hi, he⟩ := hf.1 z hz
    have : i = k + 1 := by by_contra hh; exact hn i (by omega) he
    subst i
    exact Finset.mem_insert_of_mem (he ▸ hz)

lemma exists_last {A : Finset Site} (ha : A.Nonempty) (h0 : 0 ∉ A) {t : ℕ} {y : Walk}
    (hf : y ∈ first A t) : ∃ z ∈ A, y ∈ lastAt A z t := by
  classical
  cases t with
  | zero =>
    obtain ⟨z, hz⟩ := ha
    obtain ⟨i, hi, he⟩ := hf.1 z hz
    have : z = 0 := by simpa [Nat.le_zero.mp hi, pos] using he.symm
    exact (h0 (this ▸ hz)).elim
  | succ k =>
    have hn := hf.2 k (Nat.lt_succ_self k)
    unfold doneBy at hn
    push Not at hn
    obtain ⟨z, hz, hn⟩ := hn
    obtain ⟨i, hi, he⟩ := hf.1 z hz
    have : i = k + 1 := by by_contra hh; exact hn i (by omega) he
    subst i
    exact ⟨z, hz, hf, he, fun i hi ↦ hn i (by omega)⟩

lemma first_split {A : Finset Site} {z : Site} (hz : z ∈ A) {t : ℕ} :
    first A t ⊆ (first (A.erase z) t \ missing (A.erase z) z t) ∪ lastAt A z t := by
  classical
  intro y hf
  have hb : doneBy (A.erase z) t y := fun x hx ↦ hf.1 x (Finset.mem_of_mem_erase hx)
  obtain ⟨j, hj, he⟩ := hf.1 z hz
  by_cases hl : y ∈ hit z t
  · exact Or.inr ⟨hf, hl⟩
  left
  have hprev : ∃ k < t, pos y k = z := by
    by_contra! hn
    exact hl ⟨by rwa [show t = j by by_contra h; exact hn j (by omega) he], hn⟩
  obtain ⟨k, hk, he'⟩ := hprev
  refine ⟨⟨hb, ?_⟩, fun hm ↦ hm.2 j hj he⟩
  intro i hi hd
  apply hf.2 (max i k) (max_lt hi hk)
  intro x hx
  by_cases h : x = z
  · exact ⟨k, le_max_right .., he'.trans h.symm⟩
  · obtain ⟨a, ha, he⟩ := hd x (Finset.mem_erase.mpr ⟨h, hx⟩)
    exact ⟨a, ha.trans (le_max_left ..), he⟩

/-- Split a cover ending at z at the first time it covered all sites other than z. -/
lemma last_blocks {A : Finset Site} {z : Site} (h0 : z ≠ 0) {r : ℕ} {y : Walk}
    (hl : y ∈ lastAt A z r) :
    ∃ t < r, ∃ w ∈ insert 0 (A.erase z), ∃ k < r, t + (k+1) = r ∧
      y ∈ endpoint (missing (A.erase z) z t) w t ∧ sh t y ∈ hit (z-w) (k+1) := by
  classical
  obtain ⟨hf, hp, hn⟩ := hl
  cases r with
  | zero => exact (h0 (by simpa [pos] using hp.symm)).elim
  | succ r =>
    have hb : doneBy (A.erase z) r y := by
      intro x hx
      obtain ⟨j, hj, he⟩ := hf.1 x (Finset.mem_of_mem_erase hx)
      exact ⟨j, by by_contra hh; have : j = r+1 := by omega
                   exact (Finset.ne_of_mem_erase hx) (he.symm.trans (this ▸ hp)), he⟩
    obtain ⟨t, ht, hft⟩ := exists_first hb
    have heq : t + (r-t+1) = r+1 := by omega
    refine ⟨t, by omega, pos y t, first_endpoint hft, r-t, by omega, heq,
      ⟨⟨hft, fun i hi ↦ hn i (by omega)⟩, rfl⟩, ?_, ?_⟩
    · rw [← heq, pos_shift] at hp
      exact eq_sub_of_add_eq' hp
    · intro i hi he
      apply hn (t+i) (by omega)
      rw [pos_shift, he, add_sub_cancel]

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
variable {X : ℕ → Ω → Site}

noncomputable def pr (X : ℕ → Ω → Site) (E : Set Walk) : ℝ := (ℙ : Measure Ω).real (path X ⁻¹' E)

noncomputable def weight (X : ℕ → Ω → Site) (s : ℝ) (n : ℕ) (E : ℕ → Set Walk) : ℝ :=
  ∑ t ∈ Finset.range (n+1), s^t * pr X (E t)

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma pr_nonneg (E : Set Walk) : 0 ≤ pr X E := measureReal_nonneg
lemma pr_le_one (E : Set Walk) : pr X E ≤ 1 := by
  unfold pr Measure.real
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (show (ℙ : Measure Ω) (path X ⁻¹' E) ≤ 1 from prob_le_one)

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma meas_pre (hX : IsSimpleRandomWalkSteps X) {t : ℕ} {E : Set Walk} (h : Det t E) :
    MeasurableSet (path X ⁻¹' E) := by
  simpa only [sh_zero, Set.preimage] using det_meas hX h 0

lemma pr_cover {ι : Type*} {I : Finset ι} {D : ι → Set Walk} {E : Set Walk}
    (h : ∀ y ∈ E, ∃ i ∈ I, y ∈ D i) : pr X E ≤ ∑ i ∈ I, pr X (D i) := by
  apply le_trans (b := (ℙ : Measure Ω).real (⋃ i ∈ I, path X ⁻¹' D i))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    simpa only [Set.mem_iUnion, exists_prop, Set.mem_preimage] using h _ hω
  · exact measureReal_biUnion_finset_le _ _

lemma weight_cover {ι : Type*} {I : Finset ι} {D : ι → Set Walk} {time : ι → ℕ}
    {E : ℕ → Set Walk} {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r ≤ n, ∀ y ∈ E r, ∃ i ∈ I, time i = r ∧ y ∈ D i) :
    weight X s n E ≤ ∑ i ∈ I, s^(time i) * pr X (D i) := by
  classical
  calc
    _ ≤ ∑ r ∈ Finset.range (n+1), ∑ i ∈ I,
          if time i = r then s^(time i) * pr X (D i) else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      have hb : pr X (E r) ≤ ∑ i ∈ I.filter (fun i ↦ time i = r), pr X (D i) := by
        apply pr_cover
        intro y hy
        obtain ⟨i, hi, he, hd⟩ := h r (by simpa using hr) y hy
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, hd⟩
      apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hs r)).trans_eq
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs with he <;> simp_all
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.sum_ite_eq]
      split_ifs <;> first | rfl | exact mul_nonneg (pow_nonneg hs _) (pr_nonneg _)

lemma endpoint_sum (hX : IsSimpleRandomWalkSteps X) {t : ℕ} {E : Set Walk} (hE : Det t E)
    (W : Finset Site) (hc : ∀ y ∈ E, pos y t ∈ W) :
    ∑ w ∈ W, pr X (endpoint E w t) = pr X E := by
  classical
  unfold pr
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage]
    exact ⟨fun ⟨_, _, he⟩ ↦ he.1, fun he ↦ ⟨_, hc _ he, he, rfl⟩⟩
  · intro a ha b hb hab
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hab (h₁.2.symm.trans h₂.2)
  · exact fun w _ ↦ meas_pre hX (det_endpoint hE w)

lemma hit_sum (z : Site) {n : ℕ} {s q : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hq : q ≤ 1 - ∑' k : ℕ, s^(k+1) * pr X (hit z (k+1))) :
    ∑ k ∈ Finset.range n, s^(k+1) * pr X (hit z (k+1)) ≤ 1-q := by
  have hg := summable_geometric_of_lt_one hs hs'
  have hsm : Summable (fun k : ℕ ↦ s^(k+1) * pr X (hit z (k+1))) := by
    apply Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hs _) (pr_nonneg _))
      (f := fun k : ℕ ↦ s^k * s)
    · intro k
      rw [← pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hs _) (pr_le_one _)
    · exact hg.mul_right _
  exact (hsm.sum_le_tsum _ (fun _ _ ↦ mul_nonneg (pow_nonneg hs _) (pr_nonneg _))).trans
    (by linarith)

/-- The discounted weight of a final visit to the missing site is bounded by the
weight of eligible prefixes times the discounted hitting bound. -/
lemma last_bound (hX : IsSimpleRandomWalkSteps X) {A : Finset Site} {z : Site} (hz : z ≠ 0)
    {s q : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hh : ∀ w ∈ insert 0 (A.erase z),
      ∑ k ∈ Finset.range n, s^(k+1) * pr X (hit (z-w) (k+1)) ≤ 1-q) :
    weight X s n (lastAt A z) ≤ (1-q) * weight X s n (missing (A.erase z) z) := by
  classical
  let B := A.erase z
  let W := insert 0 B
  let R := Finset.range (n+1)
  let I := R ×ˢ (W ×ˢ Finset.range n)
  let D (i : ℕ × Site × ℕ) : Set Walk :=
    {y | y ∈ endpoint (missing B z i.1) i.2.1 i.1 ∧
      sh i.1 y ∈ hit (z-i.2.1) (i.2.2+1)}
  let time (i : ℕ × Site × ℕ) := i.1 + (i.2.2+1)
  have hcov : weight X s n (lastAt A z) ≤ ∑ i ∈ I, s^(time i) * pr X (D i) := by
    apply weight_cover hs
    intro r hr y hy
    obtain ⟨t, ht, w, hw, k, hk, he, hp⟩ := last_blocks hz hy
    refine ⟨(t,w,k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨hw, Finset.mem_range.mpr (hk.trans_le hr)⟩⟩, he, hp⟩
  refine hcov.trans ?_
  have hblock (t : ℕ) (w : Site) (k : ℕ) :
      pr X (D (t,w,k)) = pr X (endpoint (missing B z t) w t) * pr X (hit (z-w) (k+1)) := by
    unfold pr Measure.real
    rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (prob_block hX
      (det_endpoint (det_missing B z t) w) (det_hit (z-w) (k+1)))
  simp only [I, Finset.sum_product, time, hblock, pow_add]
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  calc
    _ = ∑ w ∈ W, (s^t * pr X (endpoint (missing B z t) w t)) *
          ∑ k ∈ Finset.range n, s^(k+1) * pr X (hit (z-w) (k+1)) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ w ∈ W, (s^t * pr X (endpoint (missing B z t) w t)) * (1-q) :=
      Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hh w hw)
        (mul_nonneg (pow_nonneg hs _) (pr_nonneg _))
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, endpoint_sum hX (det_missing B z t) W
        (fun _ h ↦ first_endpoint h.1)]
      ring

/-- Covers ending at any other site also finish the erased set at the same time. -/
lemma split_bound (hX : IsSimpleRandomWalkSteps X) {A : Finset Site} {z : Site} (hz : z ∈ A)
    {s : ℝ} {n : ℕ} (hs : 0 ≤ s) :
    weight X s n (first A) + weight X s n (missing (A.erase z) z) ≤
      weight X s n (first (A.erase z)) + weight X s n (lastAt A z) := by
  unfold weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs _)
  let B := A.erase z
  have hsub : path X ⁻¹' first A t ⊆
      (path X ⁻¹' first B t \ path X ⁻¹' missing B z t) ∪ path X ⁻¹' lastAt A z t :=
    fun _ h ↦ first_split hz h
  have hm := (measureReal_mono (μ := (ℙ : Measure Ω)) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff (μ := (ℙ : Measure Ω)) (s₁ := path X ⁻¹' first B t) (fun _ h ↦ h.1) (meas_pre hX (det_missing B z t))] at hm
  change pr X (first A t) ≤ pr X (first B t) - pr X (missing B z t) + pr X (lastAt A z t) at hm
  dsimp [B] at hm
  linarith

lemma sum_last (A : Finset Site) (ha : A.Nonempty) (h0 : 0 ∉ A) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    weight X s n (first A) ≤ ∑ z ∈ A, weight X s n (lastAt A z) := by
  unfold weight
  rw [Finset.sum_comm (s := A)]
  apply Finset.sum_le_sum
  intro t ht
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pr_cover (fun _ h ↦ exists_last ha h0 h)) (pow_nonneg hs _)

/-- Sum the deletion inequalities over all possible last sites. -/
lemma recurrence (hX : IsSimpleRandomWalkSteps X) {A : Finset Site} (ha : A.Nonempty) (h0 : 0 ∉ A)
    {s q : ℝ} {n : ℕ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hh : ∀ z ∈ A, ∀ w ∈ insert 0 (A.erase z),
      ∑ k ∈ Finset.range n, s^(k+1) * pr X (hit (z-w) (k+1)) ≤ 1-q) :
    ((A.card : ℝ) * (1-q) + q) * weight X s n (first A) ≤
      (1-q) * ∑ z ∈ A, weight X s n (first (A.erase z)) := by
  let F := weight X s n (first A)
  let L := fun z ↦ weight X s n (lastAt A z)
  have hi (z : Site) (hz : z ∈ A) :
      (1-q)*F + q*L z ≤ (1-q)*weight X s n (first (A.erase z)) := by
    have hl := last_bound hX (fun he ↦ h0 (he ▸ hz)) hs (hh z hz)
    have hd := mul_le_mul_of_nonneg_left (split_bound (n := n) hX hz hs) (sub_nonneg.mpr hq')
    dsimp [F,L]
    linarith only [hl, hd]
  have hsum := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hL := mul_le_mul_of_nonneg_left (sum_last (X := X) A ha h0 hs n) hq
  change q * F ≤ q * ∑ z ∈ A, L z at hL
  change (_ * _ + _) * F ≤ _
  linarith only [hsum, hL]

lemma weight_empty (s : ℝ) (n : ℕ) : weight X s n (first ∅) = 1 := by
  classical
  have h (t : ℕ) : first ∅ t = if t = 0 then Set.univ else ∅ := by
    ext y
    by_cases ht : t = 0
    · simp [ht, first, doneBy]
    · simp [ht, first, doneBy]
      exact ⟨0, Nat.pos_of_ne_zero ht⟩
  simp [weight, h, pr, apply_ite, Finset.sum_ite_eq', Measure.real]

lemma scalar_step {k q f : ℝ} (hk : 1 ≤ k) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : (k*(1-q)+q)*f ≤ (1-q)*k*Real.exp (-q*Real.log k)) :
    f ≤ Real.exp (-q*Real.log (k+1)) := by
  let e := Real.exp (-q*Real.log k)
  have hk0 : 0 < k := by linarith
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hc : 0 < k*(1-q)+q := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hq')]
  have hfac : (1-q)*k ≤ (k*(1-q)+q)*(1-q/k) := by
    field_simp [hk0.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg q)]
  have hf : f ≤ (1-q/k)*e := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ ≤ (1-q)*k*e := h
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfac he
  have hstep : Real.log (k+1) - Real.log k ≤ 1/k := by
    rw [← Real.log_div (by linarith) hk0.ne']
    have hl := Real.log_le_sub_one_of_pos (show 0 < (k+1)/k by positivity)
    convert hl using 1
    field_simp
    ring
  calc
    f ≤ (1-q/k)*e := hf
    _ ≤ Real.exp (-(q/k))*e := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) he
    _ = Real.exp (-(q/k) + -q*Real.log k) := (Real.exp_add ..).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hstep hq
      simp only [div_eq_mul_inv, one_mul] at hh ⊢
      linarith only [hh]

lemma weight_bound (hX : IsSimpleRandomWalkSteps X) {S : Finset Site} (h0 : 0 ∉ S)
    {s q : ℝ} {n : ℕ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hh : ∀ z ∈ S, ∀ w ∈ insert 0 S, w ≠ z →
      ∑ k ∈ Finset.range n, s^(k+1) * pr X (hit (z-w) (k+1)) ≤ 1-q) :
    weight X s n (first S) ≤ Real.exp (-q * Real.log ((S.card : ℝ)+1)) := by
  classical
  suffices H : ∀ A : Finset Site, A ⊆ S →
      weight X s n (first A) ≤ Real.exp (-q * Real.log ((A.card : ℝ)+1)) from H S (by rfl)
  intro A
  induction A using Finset.eraseInduction with
  | H A ih =>
    intro hA
    rcases A.eq_empty_or_nonempty with rfl | ha
    · simp [weight_empty]
    have h0A : 0 ∉ A := fun h ↦ h0 (hA h)
    have hrec := recurrence (n := n) hX ha h0A hs hq hq' (fun z hz w hw ↦ by
      apply hh z (hA hz) w
      · exact Finset.insert_subset_insert 0 (Finset.erase_subset _ _ |>.trans hA) hw
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact fun he ↦ h0A (he ▸ hz)
        · exact Finset.ne_of_mem_erase hw')
    have he (z : Site) (hz : z ∈ A) :
        weight X s n (first (A.erase z)) ≤ Real.exp (-q*Real.log A.card) := by
      have h := ih z hz ((Finset.erase_subset _ _).trans hA)
      have hc : ((A.erase z).card : ℝ) + 1 = A.card := by
        exact_mod_cast Finset.card_erase_add_one hz
      rwa [hc] at h
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (sub_nonneg.mpr hq')
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    apply scalar_step (by exact_mod_cast ha.card_pos) hq hq'
    simpa only [mul_assoc] using hrec.trans hsum

lemma remove_discount (A : Finset Site) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s^n * pr X {y | doneBy A n y} ≤ weight X s n (first A) := by
  have hcov : pr X {y | doneBy A n y} ≤ ∑ t ∈ Finset.range (n+1), pr X (first A t) := by
    apply pr_cover
    intro y hy
    obtain ⟨t, ht, he⟩ := exists_first hy
    exact ⟨t, Finset.mem_range.mpr (by omega), he⟩
  apply (mul_le_mul_of_nonneg_left hcov (pow_nonneg hs _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs' (by simpa using ht)) (pr_nonneg _)

lemma discount_quarter (n : ℕ) (hn : 2 ≤ n) : 1/4 ≤ (1 - (1 : ℝ)/n)^n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : 0 < 1 - (1 : ℝ)/n := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1/2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2/(n : ℝ) by positivity) (sub_nonneg.mpr ((div_le_one hp).mpr hn')) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hj
  rw [show 2/(n : ℝ)*(1/2) + (1-2/n) = 1-1/n by ring] at hj
  apply (Real.log_le_log_iff (by norm_num) (pow_pos hs _)).mp
  rw [show (1/4 : ℝ) = (1/2 : ℝ)^2 by norm_num, Real.log_pow, Real.log_pow]
  have hm := mul_le_mul_of_nonneg_left hj hp.le
  rw [← mul_assoc, show (n : ℝ) * (2/n) = 2 by field_simp] at hm
  exact_mod_cast hm

end OMA.DiscountedCover

open OMA.DiscountedCover

lemma h2_h2_solution : OMA.R_Erdos1164_erdos_1164_R1_H2_R1.H2 := by
  intro Ω _ _ X hX n hn S hS h0 q hq hq' hh
  let s := 1 - (1 : ℝ)/n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hs' : s < 1 := sub_lt_self _ (by positivity)
  have hW := weight_bound (n := n) hX h0 hs hq hq' (fun z hz w hw hne ↦
    hit_sum (X := X) (z-w) hs hs' (hh z hz w hw hne))
  let p := pr X {y | doneBy S n y}
  have hP : 1/4*p ≤ Real.exp (-q*Real.log ((S.card : ℝ)+1)) :=
    (mul_le_mul_of_nonneg_right (discount_quarter n hn) (pr_nonneg _)).trans
      ((remove_discount S n hs hs'.le).trans hW)
  have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hlog := Real.log_nonneg hc
  have hlog' := Real.log_le_log (by linarith : 0 < (S.card : ℝ))
    (show (S.card : ℝ) ≤ S.card+1 by linarith)
  have hex : Real.exp (-q*Real.log ((S.card : ℝ)+1)) ≤
      Real.exp (-(q/2)*Real.log (S.card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog' hq, mul_nonneg hq hlog]
  change p ≤ _
  linarith only [hP, hex]
end H2H2Sec

theorem OMA.solution : OMA.R_Erdos1164_erdos_1164_R1.H2 :=
  OMA.R_Erdos1164_erdos_1164_R1_H2_R1.main h2_h1_solution h2_h2_solution
