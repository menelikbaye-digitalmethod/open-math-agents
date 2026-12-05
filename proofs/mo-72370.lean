import OMAStatements.S_mo_72370
import Mathlib
open MeasureTheory Set ProbabilityTheory OMA.S_mo_72370
open scoped ENNReal
 theorem OMA.solution : type_of% @OMA.S_mo_72370.main := by
  intro n Ω inst P prob X K A dec hA hX h0 rc mark x
  let F (m k : ℕ) : Set Ω := {w | ∃ i : ℕ, i ≤ k ∧ X ((i:ℝ)*step m) w ∈ A}
  have val (m k : ℕ) (y : E n) : P y (F m k) = bell (K (step m)) A k y := by
    induction k generalizing y with
    | zero =>
      by_cases hy : y ∈ A
      · rw [bell, if_pos hy, ← measure_univ (μ := P y)]
        apply measure_congr
        filter_upwards [h0 y] with w hw
        apply propext
        change (∃ i : ℕ, i ≤ 0 ∧ X ((i:ℝ)*step m) w ∈ A) ↔ True
        simp [hw,hy]
      · rw [bell, if_neg hy, ← measure_empty (μ := P y)]
        apply measure_congr
        filter_upwards [h0 y] with w hw
        apply propext
        change (∃ i : ℕ, i ≤ 0 ∧ X ((i:ℝ)*step m) w ∈ A) ↔ False
        simp [hw,hy]
    | succ k ih =>
      rw [bell]
      by_cases hy : y ∈ A
      · rw [if_pos hy, ← measure_univ (μ := P y)]
        apply measure_congr
        filter_upwards [h0 y] with w hw
        apply propext
        change (∃ i : ℕ, i ≤ k+1 ∧ X ((i:ℝ)*step m) w ∈ A) ↔ True
        exact iff_true_intro ⟨0, Nat.zero_le _, by simpa [hw] using hy⟩
      · rw [if_neg hy]
        let B : Set (ℕ → E n) := {z | ∃ i : ℕ, i ≤ k ∧ z i ∈ A}
        have hb : MeasurableSet B := by
          have he : B = ⋃ i : ℕ, ⋃ (_ : i ≤ k), {z | z i ∈ A} := by ext z; simp [B]
          rw [he]
          exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (measurable_pi_apply i) hA.measurableSet
        rw [← lintegral_congr (fun z => ih z)]
        apply Eq.trans _ (mark (step m) (by unfold step; positivity) y B hb)
        apply measure_congr
        filter_upwards [h0 y] with w hw
        apply propext
        change (∃ i : ℕ, i ≤ k+1 ∧ X ((i:ℝ)*step m) w ∈ A) ↔ ∃ i : ℕ, i ≤ k ∧ X (((i:ℝ)+1)*step m) w ∈ A
        constructor
        · rintro ⟨i, hi, ha⟩
          cases i with
          | zero => simp [hw, hy] at ha
          | succ i => exact ⟨i, by omega, by simpa using ha⟩
        · rintro ⟨i, hi, ha⟩
          exact ⟨i+1, by omega, by simpa using ha⟩
  simp_rw [← val]
  let G (m : ℕ) := ⋃ k, F m k
  have mono : Monotone G := monotone_nat_of_le_succ fun m w hw => by
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    obtain ⟨i,hi,ha⟩ := hk
    apply mem_iUnion.mpr
    refine ⟨2*i,2*i,le_rfl, ?_⟩
    have hgrid : ((2*i:ℕ):ℝ)*step (m+1) = (i:ℝ)*step m := by push_cast; unfold step; rw [pow_succ]; ring
    rwa [hgrid]
  have eqn : {w | ∃ t : ℝ, 0 ≤ t ∧ X t w ∈ A} = ⋃ m, G m := by
    ext w
    constructor
    · rintro ⟨t,ht,ha⟩
      obtain ⟨u,hu,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp ((rc w t ht) (hA.mem_nhds ha))
      change t < u at hu
      obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) (show (1/2:ℝ)<1 by norm_num)
      let d := step m
      have hd : 0 < d := by dsimp [d,step]; positivity
      let i := ⌈t/d⌉₊
      apply mem_iUnion.mpr
      refine ⟨m,mem_iUnion.mpr ⟨i,i,le_rfl,hs ⟨?_,?_⟩⟩⟩
      · exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
      · have hh := (lt_div_iff₀ hd).mp (show (i:ℝ) < (t+d)/d by rw [add_div, div_self hd.ne']; exact Nat.ceil_lt_add_one (div_nonneg ht hd.le))
        change (i:ℝ)*d < u
        change d < u-t at hm
        linarith
    · intro hw
      obtain ⟨m,hm⟩ := mem_iUnion.mp hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp hm
      obtain ⟨i,hi,ha⟩ := hk
      exact ⟨_,mul_nonneg (Nat.cast_nonneg _) (by unfold step; positivity),ha⟩
  rw [eqn, mono.measure_iUnion]
  congr 1
  funext m
  have hh : Monotone (F m) := fun a b hab w ⟨i,hi,ha⟩ => ⟨i,hi.trans hab,ha⟩
  exact hh.measure_iUnion
