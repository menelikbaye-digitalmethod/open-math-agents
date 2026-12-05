import OMAStatements.S_mo_308954
import Mathlib
open Filter Topology
private abbrev H := lp (fun _ : ℕ => ℝ) 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  let e : ℕ → H × ℝ := fun i => (lp.single 2 i 1, 0)
  let f : ℕ → (H × ℝ) →L[ℝ] ℝ := fun i => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).comp (.fst ℝ H ℝ) + (i : ℝ) • .snd ℝ H ℝ
  have hf (i : ℕ) (x : H × ℝ) : f i x = (x.1 : ℕ → ℝ) i + i * x.2 := rfl
  have bio (i j : ℕ) : f i (e j) = if i = j then 1 else 0 := by
    rw [hf]; simp [e, lp.single_apply, Pi.single_apply]
  have he : (Submodule.span ℝ (Set.range e)).topologicalClosure ≤ (ContinuousLinearMap.snd ℝ H ℝ).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.snd ℝ H ℝ).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; rfl
  have basic (x : H × ℝ) (hx : x ∈ (Submodule.span ℝ (Set.range e)).topologicalClosure) : Tendsto (fun N => ∑ i ∈ Finset.range N, f i x • e i) atTop (𝓝 x) := by
    obtain ⟨y,t⟩ := x
    have ht : t = 0 := he hx
    subst t
    have hs := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top y).prodMk (hasSum_zero (β := ℕ) (α := ℝ))
    apply HasSum.tendsto_sum_nat
    convert hs using 1
    funext i
    ext1
    · simp [hf,e,← lp.single_smul]
    · simp [e]
  obtain ⟨C,hC⟩ := (h (H × ℝ) e f bio).mp basic
  let a (i : ℕ) := f i (0,1) • e i
  have bound (N : ℕ) : ‖∑ i ∈ Finset.range N, a i‖ ≤ C := by simpa [a,Prod.norm_def] using hC N (0,1)
  obtain ⟨n,hn⟩ := exists_nat_gt (C+C)
  have hd : a n = (∑ i ∈ Finset.range (n+1), a i) - ∑ i ∈ Finset.range n, a i := by rw [Finset.sum_range_succ]; abel
  have hn' := calc
    ‖a n‖ = ‖(∑ i ∈ Finset.range (n+1), a i) - ∑ i ∈ Finset.range n, a i‖ := congrArg norm hd
    _ ≤ _ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (bound _) (bound _)
  have ha : ‖a n‖ = n := by simp [a,hf,e,norm_smul,Prod.norm_def,lp.norm_single (by norm_num : (0:ENNReal)<2)]
  linarith
