import OMAStatements.S_mo_303146
import Mathlib
open OMA.S_mo_303146 Set
private lemma rootAt {n m} (r : Fin m → E n → ℝ) (i : Fin m) (x : E n) : symbol r (r i x) x = 0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem OMA.solution : type_of% @OMA.S_mo_303146.main := by
  classical
  intro n m hn hm r hpoly hc hh hd v w hw hb b y hy
  obtain ⟨p,ple,pc,pe⟩ := hpoly b y v w
  have sn : symbol r v w ≠ 0 := fun h => (lt_irrefl _) (hb v w hw h)
  refine ⟨p,pe,le_antisymm ple (Polynomial.le_natDegree_of_ne_zero (pc ▸ sn)),?_⟩
  have bound (i : Fin m) (x : E n) (hx : ‖x‖ = ‖w‖) : |r i x| < |v| := by
    have hp := norm_pos_iff.mpr hw
    have h := hb (r i x) x (fun h => by simp [h] at hx; linarith) (rootAt r i x)
    rw [hx] at h
    exact (div_lt_div_iff_of_pos_right hp).mp h
  have existsRoot (i : Fin m) : ∃ s : ℝ, b+s*v = r i (y+s • w) := by
    let F := fun u : ℝ => (1-|u|)*b+u*v-r i ((1-|u|) • y+u • w)
    have cf : Continuous F := by dsimp [F]; fun_prop
    have hm1 : F (-1) = -v-r i (-w) := by simp [F]
    have hp1 : F 1 = v-r i w := by simp [F]
    have A := abs_lt.mp (bound i w rfl)
    have B := abs_lt.mp (bound i (-w) (norm_neg w))
    have hit : ∃ u ∈ Icc (-1 : ℝ) 1, F u = 0 := by
      by_cases hv : 0 ≤ v
      · rw [abs_of_nonneg hv] at A B
        apply intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn
        constructor <;> first | (rw [hp1]; linarith) | (rw [hm1]; linarith)
      · rw [abs_of_neg (lt_of_not_ge hv)] at A B
        apply intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn
        constructor <;> first | (rw [hp1]; linarith) | (rw [hm1]; linarith)
    obtain ⟨u,hu,he⟩ := hit
    have hneg : u ≠ -1 := by
      rintro rfl
      rw [hm1] at he
      have q : r i (-w) = -v := by linarith
      have H := bound i (-w) (norm_neg w)
      simp [q] at H
    have hpos : u ≠ 1 := by
      rintro rfl
      rw [hp1] at he
      have q : r i w = v := by linarith
      have H := bound i w rfl
      simp [q] at H
    have hk : 0 < 1-|u| := by have := abs_lt.mpr (And.intro (lt_of_le_of_ne hu.1 (Ne.symm hneg)) (lt_of_le_of_ne hu.2 hpos)); linarith
    let k := 1-|u|
    have kn : k ≠ 0 := ne_of_gt hk
    refine ⟨u/k, ?_⟩
    have eq : k • (y+(u/k) • w) = k • y+u • w := by rw [smul_add,smul_smul]; field_simp
    have h := hh i k (y+(u/k) • w) hk.le
    rw [eq] at h
    change k*b+u*v-r i (k • y+u • w) = 0 at he
    apply mul_left_cancel₀ kn
    rw [← h]
    field_simp
    nlinarith
  choose s hs using existsRoot
  refine ⟨s, ?_, fun i => by rw [pe,hs]; apply rootAt⟩
  intro i j hij
  have nz : y+s j • w ≠ 0 := by
    intro h
    have hz := hh j 0 w (le_refl _)
    simp at hz
    have hj := hs j
    rw [h,hz] at hj
    apply hy
    refine ⟨-s j, by linarith, ?_⟩
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  apply hd _ nz
  have hi := hs i
  rw [hij] at hi
  exact hi.symm.trans (hs j)
