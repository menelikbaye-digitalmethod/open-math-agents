import OMAStatements.S_mo_380574
import Mathlib
open OMA.S_mo_380574 Filter Topology
noncomputable section
private abbrev D := Multiplicative ℤ
private def pt (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : J D where
  w := Finsupp.single 0 (1-t) + Finsupp.single (n+1) t
  pos := by intro i; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> linarith [ht.1, ht.2]
  total := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; ring
  label := fun _ _ => 1
private def a (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private lemma ha (n : ℕ) : a n ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold a; positivity
  · apply (div_le_one (by positivity : 0 < (n:ℝ)+1)).2; linarith [Nat.cast_nonneg (α := ℝ) n]
private def seqn (n : ℕ) := pt n (a n) (ha n)
private def base := pt 0 0 (by constructor <;> norm_num)
private lemma wt (i : ℕ) : Tendsto (fun n => (seqn n).w i) atTop (𝓝 (base.w i)) := by
  have h : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hi : i = 0
  · subst i; simpa [seqn,pt,base,Finsupp.single_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  · apply Tendsto.congr' _ (tendsto_const_nhds (x := base.w i)); filter_upwards [eventually_ge_atTop i] with n hn
    simp [base,pt,seqn, Ne.symm hi, show n+1 ≠ i by omega]
private lemma lims : Tendsto seqn atTop (𝓝 base) := by
  change Tendsto seqn atTop (@nhds _ (TopologicalSpace.generateFrom _) base)
  rw [TopologicalSpace.nhds_generateFrom]; apply tendsto_iInf.mpr; intro s; apply tendsto_iInf.mpr; rintro ⟨hb,hs⟩
  apply tendsto_principal.mpr
  rcases hs with ⟨i,u,hu,rfl⟩ | ⟨i,u,hu,rfl⟩
  · exact (wt i).eventually (hu.mem_nhds hb)
  · obtain ⟨hp,hu'⟩ := hb
    filter_upwards [(wt i).eventually (Ioi_mem_nhds hp)] with n hn
    exact ⟨hn,hu'⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380574.main) := by
  intro H
  let s : Set (J D) := {x | ∀ i, x.w (i+1) < a i}
  have hopen : IsOpen s := (H D s).2 (by
    intro n
    have he : (Subtype.val : Stage D n → J D) ⁻¹' s = ⋂ (i : ℕ), ⋂ (_ : i ∈ Finset.range n), {x : Stage D n | x.val.w (i+1) < a i} := by
      apply Set.ext; intro x
      constructor
      · intro h; exact Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun _ => h i))
      · intro h i
        by_cases hi : i < n
        · exact Set.mem_iInter.mp (Set.mem_iInter.mp h i) (Finset.mem_range.mpr hi)
        · rw [x.property _ (by omega)]; unfold a; positivity
    rw [he]; apply isOpen_biInter_finset; intro i _
    exact ⟨{x : J D | x.w (i+1) ∈ Set.Iio (a i)}, TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨i+1,_,isOpen_Iio,rfl⟩), rfl⟩)
  have hb : base ∈ s := by intro i; simp [base,pt,a]; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.mp (lims.eventually (hopen.mem_nhds hb))
  have bad := hn n le_rfl n
  simp [seqn,pt,Finsupp.single_apply] at bad
