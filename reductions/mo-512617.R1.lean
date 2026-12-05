import OMAStatements.S_mo_512617
import Mathlib

/-!
Credit: @ECqwq. Note 919861 gives the paper estimates. H1 lower-bounds
oriented disjoint pairs in a small window. H2 bounds the subset of
these with a third sum strictly in between. Their difference counts
only genuine neighbors, even on configurations with tied sums.
-/

open MeasureTheory OMA.S_mo_512617

namespace OMA.R_mo_512617_R1

def H1 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x

def H2 : Prop := by
  classical
  exact ∀ k j : ℕ, 1 ≤ j → 2*j ≤ k →
    let sets := (Finset.univ : Finset (Fin k)).powersetCard j
    let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
        subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
    let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
      ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
    let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
      ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
    (∫ x in Set.Icc (0 : Sample k) 1, count (fun p y => near p y ∧ between p y) x)
      ≤ ((k-j).choose j : ℝ) / 128

lemma sum_meas {k : ℕ} (s : Finset (Fin k)) : Measurable (fun x : Sample k => subsetSum x s) := by
  unfold subsetSum
  fun_prop

lemma event_integrable {k : ℕ} {ι : Type} (pairs : Finset ι) (event : ι → Sample k → Prop)
    [∀ p x, Decidable (event p x)] (hm : ∀ p, MeasurableSet {x | event p x}) :
    IntegrableOn (fun x => ∑ p ∈ pairs, if event p x then (1:ℝ) else 0) (Set.Icc (0 : Sample k) 1) := by
  apply integrable_finsetSum
  intro p _
  have hc : IntegrableOn (fun _ : Sample k => (1 : ℝ)) (Set.Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  apply (hc.indicator (hm p)).congr
  filter_upwards with x
  by_cases h : event p x <;> simp [Set.indicator, h]

lemma uniform_bound (h1 : H1) (h2 : H2) (k j : ℕ) (hj : 1 ≤ j) (hjk : 2*j ≤ k) :
    (1/192:ℝ) * (k-j).choose j ≤ expectedCount k j := by
  classical
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧
      subsetSum x p.2 - subsetSum x p.1 ≤ Real.sqrt j / (32 * k.choose j)
  let between := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
  let adj := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ ¬ between p x
  let bad := fun p x => near p x ∧ between p x
  let count := fun (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) (x : Sample k) =>
    ∑ p ∈ sets.product sets, if e p x then (1:ℝ) else 0
  have mb : ∀ p, MeasurableSet {x | between p x} := by
    intro p
    simp only [between, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro u
    by_cases hu : u ∈ sets
    · simp only [hu, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas u)).inter
        (measurableSet_lt (sum_meas u) (sum_meas p.2))
    · simp [hu]
  have mn : ∀ p, MeasurableSet {x | near p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [near, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter
        (measurableSet_le ((sum_meas p.2).sub (sum_meas p.1)) (measurable_const (a := Real.sqrt j / (32 * k.choose j))))
    · simp [near, h]
  have ma : ∀ p, MeasurableSet {x | adj p x} := by
    intro p
    by_cases h : Disjoint p.1 p.2
    · simp only [adj, h, true_and]
      exact (measurableSet_lt (sum_meas p.1) (sum_meas p.2)).inter (mb p).compl
    · simp [adj, h]
  have integ (e : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop)
      (hm : ∀ p, MeasurableSet {x | e p x}) : IntegrableOn (count e) (Set.Icc (0 : Sample k) 1) :=
    @event_integrable k _ (sets.product sets) e (fun p x => Classical.propDecidable (e p x)) hm
  have ha := integ adj ma
  have hb := integ bad (fun p => (mn p).inter (mb p))
  have hc := integ near mn
  have he (x : Sample k) : count adj x = (adjacentDisjointCount k j x : ℝ) := by
    simp only [count, Finset.sum_boole, adjacentDisjointCount, adj, between, sets]
  have hmono : (∫ x in Set.Icc (0 : Sample k) 1, count near x) ≤
      (∫ x in Set.Icc (0 : Sample k) 1, count adj x) + ∫ x in Set.Icc (0 : Sample k) 1, count bad x := by
    rw [← integral_add ha hb]
    apply integral_mono hc (ha.add hb)
    intro x
    change count near x ≤ count adj x + count bad x
    simp only [count, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : near p x
    · by_cases hi : between p x <;> simp [adj, bad, h, hi, h.1, h.2.1]
    · by_cases hadj : adj p x <;> simp [bad, h, hadj]
  have first : 5 * ((k-j).choose j : ℝ) / 384 ≤ ∫ x in Set.Icc (0 : Sample k) 1, count near x := by
    exact h1 k j hj hjk
  have second : (∫ x in Set.Icc (0 : Sample k) 1, count bad x) ≤ ((k-j).choose j : ℝ) / 128 := by
    exact h2 k j hj hjk
  simp only [he] at hmono
  unfold expectedCount
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_512617.main := by
  intro h1 h2
  refine ⟨1/192, 1/100, by norm_num, by norm_num, 8, ?_⟩
  intro k hk beta hbeta
  dsimp only
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  rw [abs_lt] at hbeta
  unfold betaStar at hbeta
  have hlo : 1/8 ≤ beta := by nlinarith [hbeta.1]
  have hhi : beta ≤ 1/2 := by nlinarith [hbeta.2]
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ beta * k := mul_nonneg (by linarith) (by positivity)
  have hfloor := Nat.floor_le hpos
  have hj : 1 ≤ ⌊beta * (k:ℝ)⌋₊ := (Nat.one_le_floor_iff _).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg k)])
  have h2j : 2 * ⌊beta * (k:ℝ)⌋₊ ≤ k := by
    exact_mod_cast (show (2:ℝ) * ⌊beta * (k:ℝ)⌋₊ ≤ k by
      linarith [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg k)])
  exact uniform_bound h1 h2 k _ hj h2j

end OMA.R_mo_512617_R1
