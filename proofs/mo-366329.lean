import OMAStatements.S_mo_366329
import Mathlib
open Set MeasureTheory OMA.S_mo_366329
private theorem hmB (n k : ℕ) : MeasurableSet (bound n k) := by unfold bound I; split <;> exact measurableSet_Icc
private theorem hmC (m : ℕ) (A : ℕ → Set ℝ) (h : ∀ k, MeasurableSet (A k)) : MeasurableSet (cyl m A) := by
  change MeasurableSet {x : Seq | ∀ k, x k ∈ (if k < m then A k else I)}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro k
  apply (measurable_pi_apply k) _
  split <;> first | exact h k | exact measurableSet_Icc
private theorem stages (J : ℕ → Set ℝ) (n : ℕ) : (⋂ m, stage J n m) = box J ∩ box (bound n) := by
  ext x
  constructor
  · intro h
    have H (k : ℕ) := (mem_iInter.mp h (k+1) : x ∈ stage J n (k+1)) k
    have H' (k : ℕ) : x k ∈ J k ∩ bound n k := by simpa [show k < n+(k+1) by omega] using H k
    exact ⟨fun k => (H' k).1, fun k => (H' k).2⟩
  · rintro ⟨h,b⟩
    apply mem_iInter.mpr
    intro m k
    change x k ∈ (if k < n+m then _ else I)
    split_ifs with H
    · exact ⟨h k,b k⟩
    · simpa [bound,show ¬k<n by omega] using b k
private theorem bmono : Monotone (fun n => box (bound n)) := by
  intro n m h x hx k
  have H := hx k
  have h' : (n:ℝ) ≤ m := by exact_mod_cast h
  by_cases a : k < n
  · simp [bound,a,lt_of_lt_of_le a h] at H ⊢; constructor <;> linarith [H.1,H.2]
  · by_cases b : k < m
    · have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      simp [bound,a,b,I] at H ⊢; constructor <;> linarith [H.1,H.2]
    · simpa [bound,b] using (show x k ∈ I by simpa [bound,a] using H)
private theorem cover : (⋃ n, cyl n (fun _ => univ)) ⊆ ⋃ n, box (bound n) := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    let N := n + (∑ k ∈ Finset.range n, ⌈|x k|⌉₊) + 1
    apply mem_iUnion.mpr ⟨N,?_⟩
    intro k
    by_cases hk : k < n
    · have hle := Finset.single_le_sum (f := fun k => ⌈|x k|⌉₊) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
      have h1 : ⌈|x k|⌉₊ ≤ N := by dsimp [N]; omega
      have h2 := (Nat.le_ceil |x k|).trans (Nat.cast_le.mpr h1 : (⌈|x k|⌉₊ : ℝ) ≤ N)
      simpa [bound,show k < N by dsimp [N]; omega,abs_le] using h2
    · have h0 : x k ∈ I := by simpa [hk] using hn k
      simp only [bound]; split_ifs
      · change -(N:ℝ) ≤ x k ∧ x k ≤ N
        change -(1/2:ℝ) ≤ x k ∧ x k ≤ 1/2 at h0
        have H : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by dsimp [N]; omega)
        constructor <;> linarith [h0.1,h0.2]
      · exact h0
theorem OMA.solution : type_of% @OMA.S_mo_366329.main := by
  intro μ J hJ hnull law
  have he : (⋃ n, box J ∩ box (bound n)) =ᵐ[μ] box J := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ ⋃ n, cyl n (fun _ => univ) from ae_iff.mpr hnull] with x hx
    change (x ∈ ⋃ n, box J ∩ box (bound n)) = (x ∈ box J)
    apply propext
    simp only [mem_iUnion,mem_inter_iff]; exact ⟨fun ⟨_,h,_⟩ => h,fun h => (mem_iUnion.mp (cover hx)).imp (fun n hn => ⟨h,hn⟩)⟩
  have mono : Monotone (fun n => box J ∩ box (bound n)) := fun _ _ hij _ hx => ⟨hx.1,bmono hij hx.2⟩
  rw [← measure_congr he, mono.measure_iUnion]
  congr 1; funext n
  rw [← stages]
  have H (m : ℕ) := law (n+m) (fun k => J k ∩ bound n k) (fun k => (hJ k).inter (hmB n k))
  simp_rw [← H]
  apply Antitone.measure_iInter
  · intro a b hab x hx k
    have hh := hx k
    change x k ∈ (if k < n+b then J k ∩ bound n k else I) at hh
    change x k ∈ (if k < n+a then J k ∩ bound n k else I)
    by_cases ha : k < n+a
    · simpa [ha,show k < n+b by omega] using hh
    · simp only [ha,if_false]; split_ifs at hh with hb
      · simpa [bound,show ¬k<n by omega] using hh.2
      · exact hh
  · intro m; exact (hmC _ _ (fun k => (hJ k).inter (hmB n k))).nullMeasurableSet
  · refine ⟨0,?_⟩
    rw [stage,H]
    apply ENNReal.prod_ne_top
    intro k hk
    apply ne_top_of_le_ne_top _ (measure_mono inter_subset_right)
    unfold bound I
    split <;> simp [Real.volume_Icc]
