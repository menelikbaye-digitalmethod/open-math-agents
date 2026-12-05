import OMAStatements.S_mo_422860

namespace OMA.P_mo_422860

open OMA.S_mo_422860
open scoped InnerProductSpace ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nuclear representation of `T`. -/
def Rep (T : H →L[ℂ] H) (x y : ℕ → H) : Prop :=
  Summable (fun n => ‖x n‖ * ‖y n‖) ∧ ∀ v : H, HasSum (fun n => ⟪y n, v⟫_ℂ • x n) (T v)

lemma isTraceClass_iff {T : H →L[ℂ] H} : IsTraceClass T ↔ ∃ x y, Rep T x y := by
  constructor
  · rintro ⟨c, x, y, hs, -, h⟩
    exact ⟨x, y, hs, h⟩
  · rintro ⟨x, y, hs, h⟩
    exact ⟨_, x, y, hs, le_rfl, h⟩

lemma bessel_mul (x y : H) :
    Summable (fun i => ‖⟪y, basis H i⟫_ℂ‖ * ‖⟪basis H i, x⟫_ℂ‖) ∧
    ∑' i, ‖⟪y, basis H i⟫_ℂ‖ * ‖⟪basis H i, x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have key : ∀ s : Finset (basisIndex H),
      ∑ i ∈ s, ‖⟪y, basis H i⟫_ℂ‖ * ‖⟪basis H i, x⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
    intro s
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖⟪y, basis H i⟫_ℂ‖)
      (fun i => ‖⟪basis H i, x⟫_ℂ‖)
    have h2 := (basis H).orthonormal.sum_inner_products_le x (s := s)
    have h3 := (basis H).orthonormal.sum_inner_products_le y (s := s)
    simp only [norm_inner_symm _ y] at h3
    have h4 : √(∑ i ∈ s, ‖⟪y, basis H i⟫_ℂ‖ ^ 2) ≤ ‖y‖ :=
      (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have h5 : √(∑ i ∈ s, ‖⟪basis H i, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ :=
      (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc _ ≤ _ := h1
      _ ≤ ‖y‖ * ‖x‖ := mul_le_mul h4 h5 (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  exact ⟨summable_of_sum_le (fun i => by positivity) key,
    Real.tsum_le_of_sum_le (fun i => by positivity) key⟩

lemma trace_rep {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    Summable (fun n => ⟪y n, x n⟫_ℂ) ∧
    HasSum (fun i => ⟪basis H i, T (basis H i)⟫_ℂ) (∑' n, ⟪y n, x n⟫_ℂ) := by
  obtain ⟨hs, hT⟩ := h
  let f : ℕ × basisIndex H → ℂ := fun p => ⟪y p.1, basis H p.2⟫_ℂ * ⟪basis H p.2, x p.1⟫_ℂ
  have hf : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · simpa [f] using (bessel_mul (x n) (y n)).1
    · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) hs
      simpa [f] using (bessel_mul (x n) (y n)).2
  have hfib : ∀ n, HasSum (fun i => f (n, i)) ⟪y n, x n⟫_ℂ := fun n =>
    (basis H).hasSum_inner_mul_inner (y n) (x n)
  have h1 : HasSum (fun n => ⟪y n, x n⟫_ℂ) (∑' p, f p) := hf.hasSum.prod_fiberwise hfib
  have hfib2 : ∀ i, HasSum (fun n => f (n, i)) ⟪basis H i, T (basis H i)⟫_ℂ := by
    intro i
    have := (hT (basis H i)).mapL (innerSL ℂ (basis H i))
    simpa [f, inner_smul_right] using this
  have hf' : Summable (fun p : basisIndex H × ℕ => f p.swap) :=
    (Equiv.prodComm _ _).summable_iff.mpr hf
  have h2 := hf'.hasSum.prod_fiberwise (fun i => hfib2 i)
  rw [show ∑' p : basisIndex H × ℕ, f p.swap = ∑' p, f p from
    (Equiv.prodComm _ _).tsum_eq f] at h2
  exact ⟨h1.summable, h1.tsum_eq ▸ h2⟩

lemma trace_eq_of_rep {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    trace T = ∑' n, ⟪y n, x n⟫_ℂ := (trace_rep h).2.tsum_eq

lemma rep_comp_left (A : H →L[ℂ] H) {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    Rep (A * T) (fun n => A (x n)) y := by
  refine ⟨?_, fun v => ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.1.mul_left ‖A‖)
    calc ‖A (x n)‖ * ‖y n‖ ≤ (‖A‖ * ‖x n‖) * ‖y n‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  · simpa using (h.2 v).mapL A

lemma rep_sandwich {B : H →L[ℂ] H} (hB : ∀ u v : H, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ)
    {T : H →L[ℂ] H} {x y : ℕ → H} (h : Rep T x y) :
    Rep (B * T * B) (fun n => B (x n)) (fun n => B (y n)) := by
  refine ⟨?_, fun v => ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (h.1.mul_left (‖B‖ * ‖B‖))
    calc ‖B (x n)‖ * ‖B (y n)‖ ≤ (‖B‖ * ‖x n‖) * (‖B‖ * ‖y n‖) :=
          mul_le_mul (B.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simpa [hB] using (h.2 (B v)).mapL B

lemma exists_sqrt {G : H →L[ℂ] H} (hG : G.IsPositive) :
    ∃ B : H →L[ℂ] H, (∀ u v : H, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ) ∧ B * B = G := by
  have h0 : (0 : H →L[ℂ] H) ≤ G := (ContinuousLinearMap.nonneg_iff_isPositive G).mpr hG
  refine ⟨CFC.sqrt G, ?_, CFC.sqrt_mul_sqrt_self G h0⟩
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (CFC.sqrt_nonneg G)).inner_left_eq_inner_right

/-- `tr (G ρ) = ∑ i, ⟪w i, ρ (w i)⟫` with vectors `w i` depending on `G` only. -/
lemma trace_mul_form {G : H →L[ℂ] H} (hG : G.IsPositive) :
    ∃ w : basisIndex H → H, ∀ ρ : H →L[ℂ] H, IsTraceClass ρ →
      HasSum (fun i => ⟪w i, ρ (w i)⟫_ℂ) (trace (G * ρ)) := by
  obtain ⟨B, hB, rfl⟩ := exists_sqrt hG
  refine ⟨fun i => B (basis H i), fun ρ hρ => ?_⟩
  obtain ⟨x, y, h⟩ := isTraceClass_iff.mp hρ
  have h1 := trace_eq_of_rep (rep_comp_left (B * B) h)
  have h2 := (trace_rep (rep_sandwich hB h)).2
  have h3 : (fun n => ⟪B (y n), B (x n)⟫_ℂ) = fun n => ⟪y n, (B * B) (x n)⟫_ℂ := by
    funext n
    simp [hB]
  rw [h3, ← h1] at h2
  simpa [hB] using h2

lemma nonneg_of_hasSum {ι : Type*} {f : ι → ℂ} {S : ℂ} (h : HasSum f S)
    (hf : ∀ k, 0 ≤ f k) : ∃ r : ℝ, 0 ≤ r ∧ S = (r : ℂ) := by
  have hre := Complex.reCLM.hasSum h
  have him := Complex.imCLM.hasSum h
  have hf' : ∀ k, 0 ≤ (f k).re ∧ (f k).im = 0 := fun k => by
    have := Complex.nonneg_iff.mp (hf k)
    exact ⟨this.1, this.2.symm⟩
  have h0 : S.im = 0 := by
    have : (fun k => Complex.imCLM (f k)) = fun _ => (0 : ℝ) := by
      funext k
      simpa using (hf' k).2
    rw [this] at him
    exact him.unique hasSum_zero
  refine ⟨S.re, hre.nonneg (fun k => (hf' k).1), ?_⟩
  apply Complex.ext <;> simp [h0]

lemma summable_diag {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    Summable (fun i => ⟪basis H i, T (basis H i)⟫_ℂ) := by
  obtain ⟨x, y, h⟩ := isTraceClass_iff.mp hT
  exact (trace_rep h).2.summable

lemma trace_add {T S : H →L[ℂ] H} (hT : IsTraceClass T) (hS : IsTraceClass S) :
    trace (T + S) = trace T + trace S := by
  unfold trace
  rw [← (summable_diag hT).tsum_add (summable_diag hS)]
  simp

lemma trace_smul (c : ℂ) (T : H →L[ℂ] H) : trace (c • T) = c * trace T := by
  unfold trace
  rw [← tsum_mul_left]
  simp

lemma isTraceClass_mul (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    IsTraceClass (A * T) := by
  obtain ⟨x, y, h⟩ := isTraceClass_iff.mp hT
  exact isTraceClass_iff.mpr ⟨_, _, rep_comp_left A h⟩

lemma trace_mul_nonneg {G ρ : H →L[ℂ] H} (hG : G.IsPositive) (hρ : IsTraceClass ρ)
    (hpos : ρ.IsPositive) : 0 ≤ (trace (G * ρ)).re := by
  obtain ⟨w, hw⟩ := trace_mul_form hG
  obtain ⟨r, hr, e⟩ := nonneg_of_hasSum (hw ρ hρ) (fun i => hpos.inner_nonneg_right _)
  rw [e]
  simpa using hr

lemma cp_form {G : H →L[ℂ] H} (hG : G.IsPositive) (ψ : H) {n : ℕ}
    (ρ : Fin n → Fin n → H →L[ℂ] H) (hρ : ∀ i j, IsTraceClass (ρ i j)) (hpos : MatrixPos ρ) :
    MatrixPos (fun i j => trace (G * ρ i j) • (innerSL ℂ ψ).smulRight ψ) := by
  obtain ⟨w, hw⟩ := trace_mul_form hG
  intro v
  have hsum : HasSum
      (fun k => ∑ i, ∑ j, ⟪w k, ρ i j (w k)⟫_ℂ * (⟪v i, ψ⟫_ℂ * ⟪ψ, v j⟫_ℂ))
      (∑ i, ∑ j, trace (G * ρ i j) * (⟪v i, ψ⟫_ℂ * ⟪ψ, v j⟫_ℂ)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hw _ (hρ i j)).mul_right _
  obtain ⟨r, hr, e⟩ := nonneg_of_hasSum hsum (fun k => by
    obtain ⟨r, hr, e⟩ := hpos (fun i => ⟪ψ, v i⟫_ℂ • w k)
    have : ∑ i, ∑ j, ⟪w k, ρ i j (w k)⟫_ℂ * (⟪v i, ψ⟫_ℂ * ⟪ψ, v j⟫_ℂ) = (r : ℂ) := by
      rw [← e]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    rw [this]
    exact Complex.zero_le_real.mpr hr)
  refine ⟨r, hr, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_right]
  ring

lemma pos_cs {G : H →L[ℂ] H} (hG : G.IsPositive) (x y : H) :
    ‖⟪y, G x⟫_ℂ‖ ≤ √((⟪y, G y⟫_ℂ).re) * √((⟪x, G x⟫_ℂ).re) := by
  obtain ⟨B, hB, rfl⟩ := exists_sqrt hG
  have e : ∀ u v : H, ⟪u, (B * B) v⟫_ℂ = ⟪B u, B v⟫_ℂ := fun u v => by simp [hB]
  have n : ∀ u : H, √((⟪u, (B * B) u⟫_ℂ).re) = ‖B u‖ := fun u => by
    rw [e, show (⟪B u, B u⟫_ℂ).re = ‖B u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (B u)]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [e, n, n]
  exact norm_inner_le_norm _ _

section povm

variable {Ω : Type*} [MeasurableSpace Ω] {E : Set Ω → H →L[ℂ] H}

lemma povm_fiber (hpos : ∀ F, MeasurableSet F → (E F).IsPositive)
    (hadd : ∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) →
      Pairwise (fun m n => Disjoint (F m) (F n)) →
      ∀ x y : H, HasSum (fun n => ⟪x, E (F n) y⟫_ℂ) ⟪x, E (⋃ n, F n) y⟫_ℂ)
    (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (fun m n => Disjoint (F m) (F n))) (x y : H) :
    Summable (fun k => ‖⟪y, E (F k) x⟫_ℂ‖) ∧
    ∑' k, ‖⟪y, E (F k) x⟫_ℂ‖ ≤ ‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖) := by
  have hnn : ∀ u : H, ∀ k, 0 ≤ (⟪u, E (F k) u⟫_ℂ).re := fun u k =>
    (Complex.nonneg_iff.mp ((hpos _ (hF k)).inner_nonneg_right u)).1
  have hsumre : ∀ u : H, ∀ s : Finset ℕ,
      ∑ k ∈ s, (⟪u, E (F k) u⟫_ℂ).re ≤ ‖E (⋃ n, F n)‖ * ‖u‖ ^ 2 := by
    intro u s
    have h := Complex.reCLM.hasSum (hadd F hF hd u u)
    have h1 : ∑ k ∈ s, (⟪u, E (F k) u⟫_ℂ).re ≤ (⟪u, E (⋃ n, F n) u⟫_ℂ).re :=
      sum_le_hasSum s (fun k _ => hnn u k) h
    refine h1.trans ?_
    calc (⟪u, E (⋃ n, F n) u⟫_ℂ).re ≤ ‖⟪u, E (⋃ n, F n) u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖E (⋃ n, F n) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖E (⋃ n, F n)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  have key : ∀ s : Finset ℕ,
      ∑ k ∈ s, ‖⟪y, E (F k) x⟫_ℂ‖ ≤ ‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖) := by
    intro s
    calc ∑ k ∈ s, ‖⟪y, E (F k) x⟫_ℂ‖
        ≤ ∑ k ∈ s, √((⟪y, E (F k) y⟫_ℂ).re) * √((⟪x, E (F k) x⟫_ℂ).re) :=
          Finset.sum_le_sum fun k _ => pos_cs (hpos _ (hF k)) x y
      _ ≤ √(∑ k ∈ s, (⟪y, E (F k) y⟫_ℂ).re) * √(∑ k ∈ s, (⟪x, E (F k) x⟫_ℂ).re) :=
          Real.sum_sqrt_mul_sqrt_le s (hnn y) (hnn x)
      _ ≤ √(‖E (⋃ n, F n)‖ * ‖y‖ ^ 2) * √(‖E (⋃ n, F n)‖ * ‖x‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hsumre y s)) (Real.sqrt_le_sqrt (hsumre x s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖) := by
          rw [← Real.sqrt_mul (by positivity),
            show ‖E (⋃ n, F n)‖ * ‖y‖ ^ 2 * (‖E (⋃ n, F n)‖ * ‖x‖ ^ 2) =
              (‖E (⋃ n, F n)‖ * (‖x‖ * ‖y‖)) ^ 2 by ring]
          exact Real.sqrt_sq (by positivity)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) key,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) key⟩

lemma povm_trace_hasSum (hpos : ∀ F, MeasurableSet F → (E F).IsPositive)
    (hadd : ∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) →
      Pairwise (fun m n => Disjoint (F m) (F n)) →
      ∀ x y : H, HasSum (fun n => ⟪x, E (F n) y⟫_ℂ) ⟪x, E (⋃ n, F n) y⟫_ℂ)
    (F : ℕ → Set Ω) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (fun m n => Disjoint (F m) (F n))) {ρ : H →L[ℂ] H} (hρ : IsTraceClass ρ) :
    HasSum (fun k => trace (E (F k) * ρ)) (trace (E (⋃ n, F n) * ρ)) := by
  obtain ⟨x, y, h⟩ := isTraceClass_iff.mp hρ
  let g : ℕ × ℕ → ℂ := fun p => ⟪y p.1, E (F p.2) (x p.1)⟫_ℂ
  have hg : Summable g := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (povm_fiber hpos hadd F hF hd (x n) (y n)).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
      (fun n => (povm_fiber hpos hadd F hF hd (x n) (y n)).2) (h.1.mul_left _)
  have h1 : HasSum (fun n => ⟪y n, E (⋃ n, F n) (x n)⟫_ℂ) (∑' p, g p) :=
    hg.hasSum.prod_fiberwise fun n => hadd F hF hd (y n) (x n)
  have e1 : trace (E (⋃ n, F n) * ρ) = ∑' p, g p := by
    rw [trace_eq_of_rep (rep_comp_left _ h)]
    exact h1.tsum_eq
  have hg' : Summable (fun p : ℕ × ℕ => g p.swap) :=
    (Equiv.prodComm _ _).summable_iff.mpr hg
  have h2 := hg'.hasSum.prod_fiberwise (fun k => by
    have hr := rep_comp_left (E (F k)) h
    have := (trace_rep hr).1.hasSum
    rw [← trace_eq_of_rep hr] at this
    exact this)
  rw [show ∑' p : ℕ × ℕ, g p.swap = ∑' p, g p from (Equiv.prodComm _ _).tsum_eq g,
    ← e1] at h2
  exact h2

lemma povm_compl (huniv : E Set.univ = 1)
    (hadd : ∀ F : ℕ → Set Ω, (∀ n, MeasurableSet (F n)) →
      Pairwise (fun m n => Disjoint (F m) (F n)) →
      ∀ x y : H, HasSum (fun n => ⟪x, E (F n) y⟫_ℂ) ⟪x, E (⋃ n, F n) y⟫_ℂ)
    {F : Set Ω} (hF : MeasurableSet F) : E F + E Fᶜ = 1 := by
  have hempty : E ∅ = 0 := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
    have h := hadd (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun m n _ => by simp) u v
    simp only [Set.iUnion_empty] at h
    have := h.summable
    rw [summable_const_iff] at this
    simpa using this
  let G : ℕ → Set Ω := fun n => if n = 0 then F else if n = 1 then Fᶜ else ∅
  have hGm : ∀ n, MeasurableSet (G n) := by
    intro n
    simp only [G]
    split_ifs
    exacts [hF, hF.compl, MeasurableSet.empty]
  have hGd : Pairwise (fun m n => Disjoint (G m) (G n)) := by
    intro m n hmn
    simp only [G]
    split_ifs <;> first
      | exact disjoint_compl_right
      | exact disjoint_compl_left
      | exact Set.disjoint_empty _
      | exact Set.empty_disjoint _
      | omega
  have hU : ⋃ n, G n = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    by_cases hω : ω ∈ F
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [G] using hω⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa [G] using hω⟩
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  have h := hadd G hGm hGd u v
  rw [hU, huniv] at h
  have h' : HasSum (fun n => ⟪u, E (G n) v⟫_ℂ)
      (∑ n ∈ ({0, 1} : Finset ℕ), ⟪u, E (G n) v⟫_ℂ) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      have h0 : n ≠ 0 := fun h => hn (by simp [h])
      have h1 : n ≠ 1 := fun h => hn (by simp [h])
      simp [G, h0, h1, hempty])
  have := h'.unique h
  simpa [G, inner_add_right] using this

end povm

lemma exists_psi (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ ψ : H, ‖ψ‖ ≤ 1 ∧ ∀ T : H →L[ℂ] H, trace T * ⟪ψ, ψ⟫_ℂ = trace T := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, by simp, fun T => ?_⟩
    have : ∀ i, ⟪basis H i, T (basis H i)⟫_ℂ = 0 := fun i => by
      rw [Subsingleton.elim (basis H i) 0, inner_zero_left]
    simp [trace, this]
  · obtain ⟨z, hz⟩ := exists_ne (0 : H)
    have h1 : ‖(‖z‖⁻¹ : ℂ) • z‖ = 1 := norm_smul_inv_norm hz
    refine ⟨(‖z‖⁻¹ : ℂ) • z, h1.le, fun T => ?_⟩
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp

lemma smul_sigma_bound (ψ : H) (hψ : ‖ψ‖ ≤ 1) (c : ℂ) {ε : ℝ} (hc : ‖c‖ ≤ ε) :
    HasTraceNormLE (c • (innerSL ℂ ψ).smulRight ψ) ε := by
  refine ⟨fun n => if n = 0 then c • ψ else 0, fun n => if n = 0 then ψ else 0, ?_, ?_,
    fun v => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      have : n ≠ 0 := by simpa using hn
      simp [this]
  · rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp only [if_true, norm_smul]
    calc ‖c‖ * ‖ψ‖ * ‖ψ‖ ≤ ‖c‖ * 1 * 1 := by gcongr
      _ ≤ ε := by simpa using hc
  · have := hasSum_single (f := fun n => ⟪(if n = 0 then ψ else 0 : H), v⟫_ℂ •
      (if n = 0 then c • ψ else 0 : H)) 0 (fun n hn => by simp [hn])
    simpa [smul_smul, mul_comm] using this

lemma trace_sigma (ψ : H) : trace ((innerSL ℂ ψ).smulRight ψ) = ⟪ψ, ψ⟫_ℂ := by
  have := ((basis H).hasSum_inner_mul_inner ψ ψ).tsum_eq
  rw [← this]
  unfold trace
  refine tsum_congr fun i => ?_
  simp

end OMA.P_mo_422860

open OMA.S_mo_422860 OMA.P_mo_422860 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_422860.main := by
  intro H _ _ _ Ω _ E hE
  obtain ⟨hpos, huniv, hadd⟩ := hE
  obtain ⟨ψ, hψ, hψT⟩ := exists_psi H
  have key : ∀ (G ρ : H →L[ℂ] H),
      trace (trace (G * ρ) • (innerSL ℂ ψ).smulRight ψ) = trace (G * ρ) := fun G ρ => by
    rw [trace_smul, trace_sigma, hψT]
  refine ⟨fun F ρ => trace (E F * ρ) • (innerSL ℂ ψ).smulRight ψ, ⟨?_, ?_, ?_, ?_⟩,
    fun F _ ρ _ => key _ _⟩
  · intro F hF
    refine ⟨fun ρ _ => ⟨_, smul_sigma_bound ψ hψ _ le_rfl⟩, fun ρ σ hρ hσ => ?_,
      fun c ρ _ => ?_, fun n ρ hρ hp => cp_form (hpos F hF) ψ ρ hρ hp⟩
    · show trace (E F * (ρ + σ)) • _ = _
      rw [mul_add, trace_add (isTraceClass_mul _ hρ) (isTraceClass_mul _ hσ), add_smul]
    · show trace (E F * (c • ρ)) • _ = _
      rw [mul_smul_comm, trace_smul, mul_smul]
  · intro F hF hd ρ hρ ε hε
    have h := (povm_trace_hasSum hpos hadd F hF hd hρ).tendsto_sum_nat
    obtain ⟨N₀, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨N₀, fun N hNN => ?_⟩
    have := hN N hNN
    rw [dist_comm, dist_eq_norm] at this
    show HasTraceNormLE (trace _ • _ - ∑ n ∈ Finset.range N, trace _ • _) ε
    rw [← Finset.sum_smul, ← sub_smul]
    exact smul_sigma_bound ψ hψ _ this.le
  · intro F hF ρ hρ hp
    show (trace (trace (E F * ρ) • _)).re ≤ _
    rw [key]
    have h1 : trace ρ = trace (E F * ρ) + trace (E Fᶜ * ρ) := by
      rw [← trace_add (isTraceClass_mul _ hρ) (isTraceClass_mul _ hρ), ← add_mul,
        povm_compl huniv hadd hF, one_mul]
    rw [h1, Complex.add_re]
    linarith [trace_mul_nonneg (hpos _ hF.compl) hρ hp]
  · intro ρ hρ
    show trace (trace (E Set.univ * ρ) • _) = _
    rw [key, huniv, one_mul]
