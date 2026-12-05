import OMAStatements.S_oeis_a116473
-- Credit: @minimumnz
/-!
Three-parameter partitions (a,b,1^(t-1)) turn the fiber problem into
divisor pairs of the linear forms 2tn-t+1. The proof below also proves
finiteness of every fiber of the subdiagram count.
-/
namespace OMA.R_oeis_a116473_R1
open OMA.S_oeis_a116473 YoungDiagram Filter

/-- The count and recognizable dimensions of the diagram (w,b,1^(t-1)). -/
def H1 : Prop := ∀ w b t : ℕ, 0 < b → b ≤ w → 0 < t →
  ∃ μ : YoungDiagram, μ.rowLen 1 = b ∧ μ.colLen 0 = t+1 ∧
    2*numSub μ+t*b*(b+1)=2*(w+1)*(1+t*b)

/-- Abundance of factor pairs of 2tn-t+1 with the required congruences.
Different (b,t) give different diagrams. -/
def H2 : Prop := ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
  ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
    let b := (f i).1
    let t := (f i).2
    0 < b ∧ 0 < t ∧ ∃ c : ℕ, b < c ∧ Odd (b+c) ∧
      (t*b+1)*(t*c+1)+t=2*t*n+1

theorem down_finite (μ : YoungDiagram) : {ν : YoungDiagram | ν ≤ μ}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells) (t := (μ.cells.powerset : Set _))
  · intro ν hν
    exact Finset.mem_powerset.mpr (YoungDiagram.cells_subset_iff.mpr hν)
  · intro ν _ ξ _ h
    exact YoungDiagram.ext h
  · exact Finset.finite_toSet _

theorem row_bound (μ : YoungDiagram) : μ.rowLen 0 ≤ numSub μ := by
  classical
  let row (k : ℕ) := YoungDiagram.ofRowLens [k] (by simp [List.sortedGE_iff_pairwise])
  have hr (k : ℕ) (i j : ℕ) : (i,j) ∈ row k ↔ i=0 ∧ j<k := by
    simp only [row,YoungDiagram.mem_ofRowLens,List.length_singleton]
    constructor
    · rintro ⟨h,hj⟩
      have : i=0 := by omega
      subst i
      exact ⟨rfl,by simpa using hj⟩
    · rintro ⟨rfl,hj⟩
      exact ⟨by decide,hj⟩
  have inj : Function.Injective row := by
    intro i j hh
    have h (m : ℕ) : m < i ↔ m < j := by
      have := SetLike.ext_iff.mp hh (0,m)
      simpa only [hr,true_and] using this
    exact le_antisymm (Nat.le_of_not_gt fun h' => (Nat.lt_irrefl _) ((h j).mp h'))
      (Nat.le_of_not_gt fun h' => (Nat.lt_irrefl _) ((h i).mpr h'))
  have h := Set.ncard_le_ncard_of_injOn (s := (Finset.range (μ.rowLen 0) : Set ℕ))
    (t := {ν : YoungDiagram | ν ≤ μ}) row (by
      intro k hk p hp
      obtain ⟨i,j⟩ := p
      obtain ⟨rfl,hj⟩ := (hr k i j).mp hp
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (hj.trans (Finset.mem_range.mp hk)))
    inj.injOn (down_finite μ)
  simpa [numSub] using h

theorem sub_transpose (μ : YoungDiagram) : numSub μ.transpose = numSub μ := by
  unfold numSub
  apply Set.ncard_congr (fun ν _ => ν.transpose)
  · intro ν h
    change ν.transpose ≤ μ
    simpa only [YoungDiagram.transpose_transpose] using YoungDiagram.transpose_mono h
  · intro ν ξ _ _ he
    exact YoungDiagram.transpose_eq_iff.mp he
  · intro ξ h
    exact ⟨ξ.transpose,YoungDiagram.transpose_mono h,YoungDiagram.transpose_transpose ξ⟩

theorem fiber_finite (n : ℕ) : {μ : YoungDiagram | numSub μ = n}.Finite := by
  apply Set.Finite.of_injOn (f := YoungDiagram.cells)
    (t := (((Finset.range n ×ˢ Finset.range n).powerset) : Set _))
  · intro μ hμ
    change numSub μ=n at hμ
    apply Finset.mem_powerset.mpr
    rintro ⟨i,j⟩ hcell
    have h := row_bound μ
    have h' := row_bound μ.transpose
    rw [sub_transpose,YoungDiagram.rowLen_transpose,hμ] at h'
    have hx := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (le_refl i) (Nat.zero_le j) hcell)
    have hy := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) (le_refl j) hcell)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hx.trans_le h'),
      Finset.mem_range.mpr (hy.trans_le (h.trans_eq hμ))⟩
  · intro _ _ _ _ h
    exact YoungDiagram.ext h
  · exact Finset.finite_toSet _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116473.main := by
  intro hshape hfactor
  classical
  apply Filter.tendsto_atTop.mpr
  intro K
  filter_upwards [hfactor K] with n hn
  obtain ⟨f,hinj,hf⟩ := hn
  have witnesses (i : Fin K) : ∃ μ : YoungDiagram, μ.rowLen 1=(f i).1 ∧
      μ.colLen 0=(f i).2+1 ∧ numSub μ=n := by
    obtain ⟨hb,ht,c,hc,⟨w,hw⟩,hm⟩ := hf i
    have hw' : (f i).1 ≤ w := by omega
    obtain ⟨μ,hb',ht',hN⟩ := hshape w (f i).1 (f i).2 hb hw' ht
    refine ⟨μ,hb',ht',?_⟩
    have eq : 2*(f i).2*numSub μ = 2*(f i).2*n := by
      nlinarith only [hm,congrArg (fun z : ℕ => (f i).2*z) hN,
        congrArg (fun z : ℕ => ((f i).2+(f i).2^2*(f i).1)*z) hw]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
  choose g hrow hcol hnum using witnesses
  have gi : Function.Injective g := by
    intro i j e
    apply hinj
    apply Prod.ext
    · simpa only [hrow] using congrArg (fun μ : YoungDiagram => μ.rowLen 1) e
    · have e' := congrArg (fun μ : YoungDiagram => μ.colLen 0) e
      simpa only [hcol,Nat.add_left_inj] using e'
  have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := {μ : YoungDiagram | numSub μ=n})
    g (fun i _ => hnum i) gi.injOn (fiber_finite n)
  simpa [Set.ncard_univ,a] using h
end OMA.R_oeis_a116473_R1
