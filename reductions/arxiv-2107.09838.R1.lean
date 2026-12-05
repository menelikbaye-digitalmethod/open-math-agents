import OMAStatements.S_arxiv_2107_09838
import Mathlib

namespace TerraFKG
open OMA.S_arxiv_2107_09838

set_option maxHeartbeats 2000000 in
theorem score_multilinear_exists (d n : ℕ) :
    ∃ M : MultilinearMap ℝ (fun _ : Fin n ↦ (Fin d → Bool) → ℝ) ℝ, ∀ f,
      M f = ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
        ∏ c ∈ cycles σ, (∑ b : Fin d → Bool, ∏ i ∈ c, f i b) / (2 : ℝ) ^ d := by
  classical
  let avg (d : ℕ) (g : (Fin d → Bool) → ℝ) : ℝ :=
    (∑ b, g b) / (2 : ℝ) ^ d

  let score (d n : ℕ) (f : Fin n → (Fin d → Bool) → ℝ) : ℝ :=
    ∑ σ : Equiv.Perm (Fin n),
      (-1 : ℝ) ^ ((OMA.S_arxiv_2107_09838.cycles σ).card - 1) *
        ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ, avg d (fun x ↦ ∏ i ∈ c, f i x)

  let cycleOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun j ↦ σ.SameCycle i j)

  have cycleOf_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      cycleOf σ i ∈ OMA.S_arxiv_2107_09838.cycles σ := by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

  have mem_cycleOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
      j ∈ cycleOf σ i ↔ σ.SameCycle i j := by
      simp [cycleOf]

  have cycle_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
      (c : Finset (Fin n)) (hc : c ∈ OMA.S_arxiv_2107_09838.cycles σ) (hi : i ∈ c) :
      c = cycleOf σ i := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      change i ∈ cycleOf σ j at hi
      have hji := (mem_cycleOf σ j i).mp hi
      apply Finset.ext
      intro k
      change k ∈ cycleOf σ j ↔ k ∈ cycleOf σ i
      simp only [mem_cycleOf]
      constructor
      · intro hjk
        exact hji.symm.trans hjk
      · intro hik
        exact hji.trans hik


  have cycle_product_update {d n : ℕ} [DecidableEq (Fin n)] (σ : Equiv.Perm (Fin n))
      (f : Fin n → (Fin d → Bool) → ℝ) (i : Fin n) (g : (Fin d → Bool) → ℝ) :
      (∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
        avg d (fun x ↦ ∏ j ∈ c, Function.update f i g j x)) =
        avg d (fun x ↦ g x * ∏ j ∈ cycleOf σ i \ {i}, f j x) *
        ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ \ {cycleOf σ i},
          avg d (fun x ↦ ∏ j ∈ c, f j x) := by
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (cycleOf_mem σ i)]
      congr 1
      · congr 1
        funext x
        have hi : i ∈ cycleOf σ i := (mem_cycleOf σ i i).mpr (Equiv.Perm.SameCycle.refl σ i)
        have heq : (fun j ↦ Function.update f i g j x) =
            Function.update (fun j ↦ f j x) i (g x) := by
          funext j
          by_cases h : j = i <;> simp [h]
        rw [heq, Finset.prod_update_of_mem hi]
      · apply Finset.prod_congr rfl
        intro c hc
        have hc' := Finset.mem_sdiff.mp hc
        have hni : i ∉ c := by
          intro hi
          have := cycle_unique σ i c hc'.1 hi
          exact hc'.2 (Finset.mem_singleton.mpr this)
        congr 1
        funext x
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun h ↦ hni (h ▸ hj)
        simp [hji]

  have score_update_add {d n : ℕ} [DecidableEq (Fin n)] (f : Fin n → (Fin d → Bool) → ℝ)
      (i : Fin n) (g h : (Fin d → Bool) → ℝ) :
      score d n (Function.update f i (g + h)) =
        score d n (Function.update f i g) + score d n (Function.update f i h) := by
      simp only [score, cycle_product_update, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ hσ
      simp only [avg, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
      ring

  have score_update_smul {d n : ℕ} [DecidableEq (Fin n)] (f : Fin n → (Fin d → Bool) → ℝ)
      (i : Fin n) (c : ℝ) (g : (Fin d → Bool) → ℝ) :
      score d n (Function.update f i (c • g)) = c • score d n (Function.update f i g) := by
      simp only [score, cycle_product_update, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      simp only [avg, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
      ring

  let M : MultilinearMap ℝ (fun _ : Fin n ↦ (Fin d → Bool) → ℝ) ℝ :=
    { toFun := score d n
      map_update_add' := by
        intro inst m i x y
        exact @score_update_add d n inst m i x y
      map_update_smul' := by
        intro inst m i c x
        exact @score_update_smul d n inst m i c x }
  exact ⟨M, fun _ ↦ rfl⟩

theorem finite_lower_indicator_decomposition {α : Type*} [Fintype α] [PartialOrder α]
    (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (hanti : Antitone f) :
    ∃ L : List (ℝ × Set α),
      (∀ a ∈ L, 0 ≤ a.1 ∧ IsLowerSet a.2) ∧
      ∀ x, f x = (L.map fun a ↦ a.1 * (a.2.indicator (fun _ ↦ (1 : ℝ)) x)).sum := by
  classical
  let support (g : α → ℝ) : Finset α := Finset.univ.filter (fun x ↦ 0 < g x)
  have main (N : ℕ) : ∀ g : α → ℝ, (support g).card = N →
      (∀ x, 0 ≤ g x) → Antitone g →
      ∃ L : List (ℝ × Set α),
        (∀ a ∈ L, 0 ≤ a.1 ∧ IsLowerSet a.2) ∧
        ∀ x, g x = (L.map fun a ↦ a.1 * (a.2.indicator (fun _ ↦ (1 : ℝ)) x)).sum := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro g hcard hg hga
      by_cases hs : (support g).Nonempty
      · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (support g) g hs
        have hxpos : 0 < g x := (Finset.mem_filter.mp hx).2
        let A : Set α := {y | 0 < g y}
        let c := g x
        have hmin' (y : α) (hy : 0 < g y) : c ≤ g y := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
        have hA : IsLowerSet A := by
          intro y z hyz hy
          change 0 < g y at hy
          change 0 < g z
          exact lt_of_lt_of_le hy (hga hyz)
        let g' : α → ℝ := fun y ↦ if 0 < g y then g y-c else 0
        have hg' (y : α) : 0 ≤ g' y := by
          dsimp [g']
          split_ifs with h
          · linarith [hmin' y h]
          · rfl
        have hga' : Antitone g' := by
          intro y z hyz
          by_cases hz : 0 < g z
          · have hy : 0 < g y := lt_of_lt_of_le hz (hga hyz)
            simpa [g', hy, hz] using hga hyz
          · have hz' : g' z = 0 := by simp [g', hz]
            rw [hz']
            exact hg' y
        have hx' : x ∉ support g' := by
          simp [support, g', c, hxpos]
        have hsub : support g' ⊆ support g := by
          intro y hy
          have hy' : 0 < g' y := (Finset.mem_filter.mp hy).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hn
          simp [g', hn] at hy'
        have hstrict : support g' ⊂ support g := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hsub, ?_⟩
          intro he
          exact hx' (he.symm ▸ hx)
        have hlt : (support g').card < N := by rw [← hcard]; exact Finset.card_lt_card hstrict
        obtain ⟨L,hL,hrep⟩ := ih (support g').card hlt g' rfl hg' hga'
        refine ⟨(c,A)::L, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨hxpos.le, hA⟩
          · exact hL a ha
        · intro y
          simp only [List.map_cons, List.sum_cons]
          rw [← hrep y]
          by_cases hy : 0 < g y
          · simp [A, Set.indicator_of_mem, hy, g']
          · have hy0 : g y = 0 := le_antisymm (le_of_not_gt hy) (hg y)
            simp [A, Set.indicator_of_notMem, hy0, g']
      · refine ⟨[], by simp, ?_⟩
        intro y
        have hy : ¬ 0 < g y := by
          intro hy
          exact hs ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
        simpa using le_antisymm (le_of_not_gt hy) (hg y)
  exact main (support f).card f rfl hpos hanti

theorem multilinear_nonneg_of_indicators {α : Type*} [Fintype α] [PartialOrder α]
    (n : ℕ) (M : MultilinearMap ℝ (fun _ : Fin n ↦ α → ℝ) ℝ)
    (f : Fin n → α → ℝ) (hpos : ∀ i x, 0 ≤ f i x)
    (hanti : ∀ i, Antitone (f i))
    (H : ∀ A : Fin n → Set α, (∀ i, IsLowerSet (A i)) →
      0 ≤ M (fun i ↦ (A i).indicator (fun _ ↦ 1))) : 0 ≤ M f := by
  classical
  choose L hL hrep using fun i ↦ finite_lower_indicator_decomposition (f i) (hpos i) (hanti i)
  have heq : f = fun i ↦ ∑ j : Fin (L i).length,
      (L i)[j].1 • ((L i)[j].2.indicator (fun _ ↦ (1 : ℝ))) := by
    funext i x
    rw [hrep i x]
    rw [← Fin.sum_univ_fun_getElem]
    simp
  rw [heq, M.map_sum]
  apply Finset.sum_nonneg
  intro r hr
  rw [M.map_smul_univ]
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i hi
    exact (hL i (L i)[r i] (List.getElem_mem _)).1
  · apply H
    intro i
    exact (hL i (L i)[r i] (List.getElem_mem _)).2

end TerraFKG

namespace OMA.R_arxiv_2107_09838_R1

open OMA.S_arxiv_2107_09838 Filter
open scoped BigOperators

/-- Positivity for lower sets on a finite fair-bit cube. -/
def H1 : Prop := by
  classical
  exact ∀ (d n : ℕ) (A : Fin n → Set (Fin d → Bool)), 1 ≤ n →
    (∀ i, IsLowerSet (A i)) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n),
      (-1 : ℝ) ^ ((cycles σ).card - 1) *
        ∏ c ∈ cycles σ,
          (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ ↦ (1 : ℝ)) b) /
            (2 : ℝ) ^ d

/-- Approximate cube expectations by monotone samples from finite fair-bit cubes. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ → ℕ, ∃ g : ∀ m, (Fin (d m) → Bool) → (Fin k → ℝ),
    (∀ m, Monotone (g m)) ∧ (∀ m b, g m b ∈ Set.Icc 0 1) ∧
      ∀ h : (Fin k → ℝ) → ℝ, Measurable h →
        (∀ x ∈ Set.Icc 0 1, 0 ≤ h x) → AntitoneOn h (Set.Icc 0 1) →
        Tendsto (fun m ↦ (∑ b, h (g m b)) / (2 : ℝ) ^ d m) atTop (nhds (expect h))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_09838.main := by
  classical
  intro h₁ h₂ k n f hn hmeas hpos hanti
  let avg (d : ℕ) (h : (Fin d → Bool) → ℝ) : ℝ :=
    (∑ b, h b) / (2 : ℝ) ^ d
  let score (d : ℕ) (h : Fin n → (Fin d → Bool) → ℝ) : ℝ :=
    ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, avg d (fun b ↦ ∏ i ∈ c, h i b)
  obtain ⟨d, g, hg, hg_cube, happrox⟩ := h₂ k
  have hnonneg (m : ℕ) : 0 ≤ score (d m) (fun i b ↦ f i (g m b)) := by
    obtain ⟨M, hM⟩ := TerraFKG.score_multilinear_exists (d m) n
    have hMeq (q) : M q = score (d m) q := hM q
    rw [← hMeq]
    refine TerraFKG.multilinear_nonneg_of_indicators n M _ (fun i b ↦ hpos i _ (hg_cube m b)) ?_ ?_
    · exact fun i x y h ↦ hanti i (hg_cube m x) (hg_cube m y) (hg m h)
    · intro A hA
      rw [hMeq]
      exact h₁ (d m) n A hn hA
  have hmoment (c : Finset (Fin n)) :
      Tendsto (fun m ↦ avg (d m) (fun b ↦ ∏ i ∈ c, f i (g m b))) atTop
        (nhds (expect fun x ↦ ∏ i ∈ c, f i x)) := by
    refine happrox (fun x ↦ ∏ i ∈ c, f i x)
      (c.measurable_fun_prod (fun i _ ↦ hmeas i)) ?_ ?_
    · exact fun x hx ↦ Finset.prod_nonneg (fun i _ ↦ hpos i x hx)
    · exact fun x hx y hy hxy ↦ Finset.prod_le_prod
        (fun i _ ↦ hpos i y hy) (fun i _ ↦ hanti i hx hy hxy)
  have hlimit : Tendsto (fun m ↦ score (d m) (fun i b ↦ f i (g m b))) atTop
      (nhds (En f)) := by
    unfold score En
    apply tendsto_finsetSum
    intro σ _
    exact (tendsto_finsetProd (cycles σ) (fun c _ ↦ hmoment c)).const_mul _
  exact ge_of_tendsto' hlimit hnonneg

end OMA.R_arxiv_2107_09838_R1
