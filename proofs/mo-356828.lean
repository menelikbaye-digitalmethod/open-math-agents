import OMAStatements.S_mo_356828

-- Problem: Exact positivity criteria for a covariance quadratic on the simplex
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_356828.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO356828
open Matrix Finset OMA.S_mo_356828
variable {n : ℕ} {A : Mat n}

lemma energy_nonneg (hA : A.PosSemidef) (x : Vec n) : 0 ≤ energy A x := by
  simpa [energy] using hA.dotProduct_mulVec_nonneg x

lemma cross (hA : A.PosSemidef) (x y : Vec n) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have h : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.1).eq
  simpa only [h] using Matrix.dotProduct_transpose_mulVec A x y

lemma gradientSum (A : Mat n) (i : Fin n) (x y : Vec n) :
    (∑ j, x j * (2 * (A *ᵥ y) j - A i j)) =
      2 * (x ⬝ᵥ (A *ᵥ y)) - (A *ᵥ x) i := by
  change _ = 2 * (∑ j, x j * (A *ᵥ y) j) - ∑ j, A i j * x j
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma gradientAvg (A : Mat n) (i : Fin n) (y : Vec n) :
    (∑ j, y j * (2 * (A *ᵥ y) j - A i j)) = 2 * energy A y - (A *ᵥ y) i :=
  gradientSum A i y y

lemma energyDiff (hA : A.PosSemidef) (x y : Vec n) :
    energy A (x-y) = energy A x - 2*(x ⬝ᵥ (A *ᵥ y)) + energy A y := by
  simp only [energy, mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [cross hA y x]
  ring

lemma energyMix (hA : A.PosSemidef) (x y : Vec n) (a b : ℝ) :
    energy A (a • x + b • y) =
      a^2 * energy A x + 2*a*b*(x ⬝ᵥ (A *ᵥ y)) + b^2 * energy A y := by
  simp only [energy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [cross hA y x]
  ring

lemma stepIdentity (hA : A.PosSemidef) (i : Fin n) (y z : Vec n) (r : ℝ) :
    value A i ((1-r) • y + r • z) - value A i y =
      r * ((∑ j, z j * (2 * (A *ᵥ y) j - A i j)) -
        (2 * energy A y - (A *ᵥ y) i) + r * energy A (z-y)) := by
  rw [gradientSum, energyDiff hA, cross hA z y]
  simp only [value, energyMix hA, mulVec_add, mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma supporting (hA : A.PosSemidef) (i : Fin n) (x y : Vec n) :
    value A i x = 1 + (∑ j, x j * (2 * (A *ᵥ y) j - A i j)) -
      energy A y + energy A (x-y) := by
  rw [gradientSum, energyDiff hA, value]
  ring

lemma blockForm (hA : A.PosSemidef) (y : Vec n) (t c : ℝ) (v : Vec n) :
    let w : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ => c) v
    w ⬝ᵥ (bordered A y t *ᵥ w) =
      (t - energy A y) * c^2 + energy A ((1:ℝ) • v + c • y) := by
  dsimp only
  rw [energyMix hA]
  simp only [bordered, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, mul_add, Finset.sum_add_distrib, energy]
  simp_rw [show ∀ j, v j * ((∑ k, A j k * y k) * c) =
    (v j * (∑ k, A j k * y k)) * c by intro j; ring]
  rw [← Finset.sum_mul]
  simp_rw [show ∀ j, (∑ k, A j k * y k) * v j = v j * (∑ k, A j k * y k)
    by intro j; ring]
  ring

lemma blockPSD (hA : A.PosSemidef) (y : Vec n) (t : ℝ) :
    (bordered A y t).PosSemidef ↔ energy A y ≤ t := by
  classical
  constructor
  · intro hb
    let w : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ => (1:ℝ)) (-y)
    have hw : 0 ≤ w ⬝ᵥ (bordered A y t *ᵥ w) := by
      simpa using hb.dotProduct_mulVec_nonneg w
    change 0 ≤ (Sum.elim (fun _ : Unit => (1:ℝ)) (-y)) ⬝ᵥ _ at hw
    rw [blockForm hA y t 1 (-y)] at hw
    simpa [energy] using hw
  · intro ht
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext a b
      cases a with
      | inl u => cases b <;> rfl
      | inr j =>
        cases b with
        | inl u => rfl
        | inr k => exact (Matrix.isHermitian_iff_isSymm.mp hA.1).apply j k
    · have he := blockForm hA y t (w (.inl ())) (w ∘ Sum.inr)
      have hw : Sum.elim (fun _ : Unit => w (.inl ())) (w ∘ Sum.inr) = w := by
        funext j
        cases j <;> rfl
      dsimp only at he
      rw [hw] at he
      simpa only [star_trivial] using he.ge.trans'
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)) (energy_nonneg hA _))

lemma globalBound (hA : A.PosSemidef) (i : Fin n) (x : Vec n) :
    4 - A i i ≤ 4 * value A i x := by
  let e : Vec n := Pi.single i 1
  have h := energy_nonneg hA ((-1 : ℝ) • e + (2:ℝ) • x)
  rw [energyMix hA] at h
  have h1 : e ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := by simp [e]
  have h2 : energy A e = A i i := by simp [energy, e]
  rw [h1, h2] at h
  unfold value
  linarith

lemma sharpExample (d : ℝ) (hd : 4 ≤ d) :
    ∃ (A : Mat 2), A.PosSemidef ∧ (∀ j, A j j ≤ d) ∧
      ∃ (i : Fin 2) (x : Vec 2), interiorWeights x ∧ value A i x = 0 := by
  let a : Vec 2 := ![4,0]
  let A : Mat 2 := Matrix.diagonal a
  let x : Vec 2 := fun _ => 1/2
  refine ⟨A, Matrix.PosSemidef.diagonal ?_, ?_, 0, x, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [a]
  · intro j
    fin_cases j <;> simp [A, a] <;> linarith
  · constructor
    · intro j
      norm_num [x]
    · norm_num [x, Fin.sum_univ_two]
  · norm_num [value, energy, A, x, a, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal]

end MO356828

namespace MO356828

open OMA.S_mo_356828 Matrix Finset

private theorem value_continuous {n : ℕ} (A : Mat n) (i : Fin n) :
    Continuous (value A i) := by
  unfold value energy Matrix.mulVec dotProduct
  fun_prop

private theorem nonneg_endpoint (f : ℝ → ℝ) (hc : Continuous f)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t) : 0 ≤ f 0 := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t | 0 ≤ f t} := h
  apply closure_minimal hsub (isClosed_le continuous_const hc)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact ⟨le_rfl, zero_le_one⟩

theorem hasMin {n : ℕ} (A : Mat n) (i : Fin n) :
    ∃ y ∈ stdSimplex ℝ (Fin n), ∀ z ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i z := by
  obtain ⟨y, hy, hm⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
    ⟨_, single_mem_stdSimplex ℝ i⟩ (value_continuous A i).continuousOn
  exact ⟨y, hy, fun z hz => hm hz⟩

theorem closedNonneg {n : ℕ} (A : Mat n) (i : Fin n)
    (h : ∀ x, interiorWeights x → 0 < value A i x) :
    ∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x := by
  intro x hx
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let u : Vec n := fun _ => (n : ℝ)⁻¹
  have hup : ∀ j, 0 < u j := fun _ => inv_pos.mpr hn
  have hu : u ∈ stdSimplex ℝ (Fin n) := by
    exact ⟨fun j => (hup j).le, by simp [u, ne_of_gt hn]⟩
  let p (t : ℝ) : Vec n := (1 - t) • x + t • u
  have hc : Continuous (fun t => value A i (p t)) := by
    apply (value_continuous A i).comp
    dsimp [p]
    fun_prop
  have ht := nonneg_endpoint (fun t => value A i (p t)) hc (by
    intro t ht
    have hp := (convex_stdSimplex ℝ (Fin n)) hx hu
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    apply (h (p t) ⟨?_, hp.2⟩).le
    intro j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hx.1 j))
      (mul_pos ht.1 (hup j)))
  simpa [p] using ht

theorem kkt {n : ℕ} (A : Mat n) (i : Fin n)
    (step : ∀ (y z : Vec n) (r : ℝ),
      value A i ((1-r) • y + r • z) - value A i y =
        r * ((∑ j, z j * (2*(A *ᵥ y) j - A i j)) -
          (2*energy A y - (A *ᵥ y) i) + r * energy A (z-y)))
    (avg : ∀ y : Vec n, (∑ j, y j * (2*(A *ᵥ y) j - A i j)) =
      2*energy A y - (A *ᵥ y) i) {y : Vec n} (hy : y ∈ stdSimplex ℝ (Fin n))
    (hmin : ∀ z ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i z) :
    (∀ j, 2*(A *ᵥ y) j - A i j ≥ 2*energy A y - (A *ᵥ y) i) ∧
      ∀ j, 0 < y j → 2*(A *ᵥ y) j - A i j = 2*energy A y - (A *ᵥ y) i := by
  classical
  let g (j : Fin n) := 2*(A *ᵥ y) j - A i j
  let s := 2*energy A y - (A *ᵥ y) i
  have hg (j : Fin n) : s ≤ g j := by
    let z : Vec n := fun k => if j = k then 1 else 0
    have hz : z ∈ stdSimplex ℝ (Fin n) := ite_eq_mem_stdSimplex ℝ j
    have hsum : (∑ k, z k * (2*(A *ᵥ y) k - A i k)) = g j := by
      simp [z, g, ite_mul]
    have h := nonneg_endpoint (fun r => g j - s + r * energy A (z-y)) (by fun_prop) (by
      intro r hr
      have hseg := (convex_stdSimplex ℝ (Fin n)) hy hz (sub_nonneg.mpr hr.2.le)
        hr.1.le (sub_add_cancel 1 r)
      have hval := sub_nonneg.mpr (hmin _ hseg)
      rw [step, hsum] at hval
      exact nonneg_of_mul_nonneg_right hval hr.1)
    simpa using h
  refine ⟨hg, ?_⟩
  intro j hj
  have hsum : (∑ k, y k * (g k - s)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, one_mul, avg]
    exact sub_self s
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hy.1 k) (sub_nonneg.mpr (hg k)))).mp hsum j (mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hj.ne')

end MO356828

namespace MO356828
open Matrix Finset OMA.S_mo_356828
variable {n : ℕ} {A : Mat n}

lemma simplex_of_interior {x : Vec n} (hx : interiorWeights x) :
    x ∈ stdSimplex ℝ (Fin n) :=
  ⟨fun j => (hx.1 j).le, hx.2⟩

lemma weightedStationary (A : Mat n) (i : Fin n) (x : Vec n) (s : ℝ)
    (hx : ∑ j, x j = 1)
    (hg : ∀ j, x j ≠ 0 → 2 * (A *ᵥ x) j - A i j = s) :
    2 * value A i x = 2 + s - (A *ᵥ x) i := by
  have h : (∑ j, x j * (2*(A *ᵥ x) j - A i j)) = ∑ j, x j * s := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj]
    · rw [hg j hj]
  rw [gradientAvg, ← Finset.sum_mul, hx, one_mul] at h
  unfold value
  linarith

lemma kktAt (hA : A.PosSemidef) (i : Fin n) {y : Vec n}
    (hy : y ∈ stdSimplex ℝ (Fin n))
    (hm : ∀ z ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i z) :
    (∀ j, 2*(A *ᵥ y) j - A i j ≥ 2*energy A y - (A *ᵥ y) i) ∧
      ∀ j, 0 < y j → 2*(A *ᵥ y) j - A i j = 2*energy A y - (A *ᵥ y) i :=
  kkt A i (stepIdentity hA i) (gradientAvg A i) hy hm

lemma closedTest (hA : A.PosSemidef) (i : Fin n) :
    (∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x) ↔ lmiTest A i := by
  constructor
  · intro h
    obtain ⟨y, hy, hm⟩ := hasMin A i
    refine ⟨y, energy A y, (blockPSD hA y _).2 le_rfl, ?_⟩
    intro j
    have hj := (kktAt hA i hy hm).1 j
    have hv := h y hy
    unfold value at hv
    linarith
  · rintro ⟨y, t, ht, hs⟩ x hx
    have hw : (∑ j, x j * (t-1)) ≤ ∑ j, x j * (2*(A *ᵥ y) j - A i j) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (by linarith [hs j]) (hx.1 j)
    rw [← Finset.sum_mul, hx.2, one_mul] at hw
    have he := (blockPSD hA y t).1 ht
    rw [supporting hA i x y]
    linarith [energy_nonneg hA (x-y)]

lemma contactTest (hA : A.PosSemidef) (i : Fin n) :
    (∀ x, interiorWeights x → 0 < value A i x) ↔ lmiTest A i ∧ ¬ interiorContact A i := by
  constructor
  · intro h
    refine ⟨(closedTest hA i).1 (closedNonneg A i h), ?_⟩
    rintro ⟨x, s, hx, hg, hzero⟩
    have he := weightedStationary A i x s hx.2 (fun j _ => hg j)
    linarith [h x hx]
  · rintro ⟨ht, hc⟩ x hx
    have h := (closedTest hA i).2 ht
    have hx' := simplex_of_interior hx
    by_contra! hv
    have hz := le_antisymm hv (h x hx')
    have hm : ∀ z ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i z :=
      fun z hmem => hz ▸ h z hmem
    apply hc
    refine ⟨x, 2 * energy A x - (A *ᵥ x) i, hx,
      fun j => (kktAt hA i hx' hm).2 j (hx.1 j), ?_⟩
    unfold value at hz
    linarith

lemma faceTest (hA : A.PosSemidef) (i : Fin n) :
    (∀ x, interiorWeights x → 0 < value A i x) ↔ ∀ T, ¬ badFace A i T := by
  classical
  constructor
  · rintro h T ⟨x, s, hsum, hpos, hoff, hg, hbad⟩
    have hx : x ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun j => ?_, hsum⟩
      by_cases hj : j ∈ T
      · exact (hpos j hj).le
      · simp [hoff j hj]
    have he := weightedStationary A i x s hsum (fun j hj =>
      hg j (by by_contra hn; exact hj (hoff j hn)))
    rcases hbad with hn | ⟨rfl, hz⟩
    · linarith [closedNonneg A i h x hx]
    · have hi : interiorWeights x := ⟨fun j => hpos j (mem_univ j), hsum⟩
      linarith [h x hi]
  · intro hf
    have closed : ∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x := by
      obtain ⟨y, hy, hm⟩ := hasMin A i
      suffices here : 0 ≤ value A i y from fun x hx => here.trans (hm x hx)
      by_contra! hn
      let T := univ.filter fun j => 0 < y j
      have ht (j) : j ∈ T ↔ 0 < y j := by simp [T]
      apply hf T
      refine ⟨y, 2*energy A y - (A *ᵥ y) i, hy.2, fun j hj => (ht j).1 hj,
        ?_, fun j hj => (kktAt hA i hy hm).2 j ((ht j).1 hj), Or.inl ?_⟩
      · intro j hj
        exact le_antisymm (le_of_not_gt (fun hp => hj ((ht j).2 hp))) (hy.1 j)
      · unfold value at hn
        linarith
    intro x hx
    have hx' := simplex_of_interior hx
    by_contra! hv
    have hz := le_antisymm hv (closed x hx')
    have hm : ∀ z ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i z :=
      fun z hmem => hz ▸ closed z hmem
    apply hf univ
    refine ⟨x, 2*energy A x - (A *ᵥ x) i, hx.2, fun j _ => hx.1 j,
      fun j hj => (hj (mem_univ j)).elim,
      fun j _ => (kktAt hA i hx' hm).2 j (hx.1 j), Or.inr ⟨rfl, ?_⟩⟩
    unfold value at hz
    linarith

end MO356828

open MO356828 OMA.S_mo_356828 in
theorem OMA.solution : type_of% @OMA.S_mo_356828.main := by
  constructor
  · intro n A hA i
    exact ⟨closedTest hA i, contactTest hA i, faceTest hA i, globalBound hA i⟩
  · intro d
    constructor
    · intro h
      by_contra! hd
      obtain ⟨A, hA, hdiag, i, x, hx, hz⟩ := sharpExample d hd
      linarith [h 2 A hA hdiag i x hx]
    · intro hd n A hA hdiag i x _
      linarith [globalBound hA i x, hdiag i]
