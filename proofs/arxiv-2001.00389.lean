import OMAStatements.S_arxiv_2001_00389

open scoped BigOperators
open Finset

namespace OMA.S_arxiv_2001_00389

private def cells (j : Fin 6) : Edge 3 :=
  ⟨((![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) j, (![1, 2, 0, 2, 0, 1] : Fin 6 → Fin 3) j),
    by fin_cases j <;> decide⟩

/-- Base-three digits give the source map at the three cells. -/
private def decode (m : ℕ) (i : Fin 3) : Fin 3 := Fin.ofNat _ (m / 3 ^ i.val)

private def perms : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private def oneCodes : Fin 6 → ℕ := ![0, 1, 3, 4, 5, 7]

private theorem perm_complete :
    ∀ f : Fin 3 → Fin 3, (∀ i j, f i = f j → i = j) →
      ∃ p : Fin 6, ∀ i, f i = perms p i := by
  decide +kernel

private theorem one_complete :
    ∀ f : Fin 3 → Fin 3, (∃ i, f i ≠ i) →
      ∃ r p : Fin 6, ∀ i, f (perms p i) = perms p (decode (oneCodes r) i) := by
  decide +kernel

private theorem one_nonzero :
    ∀ r : Fin 6, ∃ j : Fin 6,
      (inputVector (decode (oneCodes r)) (cells j) : ℤ) ≠ 0 := by
  decide +kernel

private theorem input_cast (f : Fin 3 → Fin 3) (e : Edge 3) :
    ((inputVector f e : ℤ) : ℝ) = inputVector f e := by
  unfold inputVector
  split_ifs <;> simp

private def oneNetwork (r : Fin 6) : MinimalNetwork 3 1 := by
  refine ⟨fun _ => decode (oneCodes r), linearIndependent_unique_iff.mpr ?_⟩
  obtain ⟨j, hj⟩ := one_nonzero r
  intro hv
  have hz : ((inputVector (decode (oneCodes r)) (cells j) : ℤ) : ℝ) = 0 :=
    (input_cast (decode (oneCodes r)) (cells j)).trans (congrFun hv (cells j))
  exact hj (by exact_mod_cast hz)

private theorem single_span (f : MinimalNetwork 3 1) :
    networkSpan f = Submodule.span ℝ {inputVector (f.1 0)} := by
  unfold networkSpan
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  · rintro (rfl : v = _)
    exact ⟨0, rfl⟩

private theorem relabel_injective (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (relabel σ : (Edge 3 → ℝ) → Edge 3 → ℝ) := by
  intro u v h
  funext e
  simpa [relabel, edgeMap] using congrFun h (edgeMap σ.symm e)

private theorem one_upper : Nat.card (ODEClass 3 1) ≤ 6 := by
  let toClass : Fin 6 → ODEClass 3 1 := fun i => Quotient.mk _ (oneNetwork i)
  suffices hs : Function.Surjective toClass by
    simpa using Nat.card_le_card_of_surjective toClass hs
  intro q
  induction q using Quotient.inductionOn with
  | h f =>
    have hn : ∃ i, f.1 0 i ≠ i := by
      by_contra h
      push Not at h
      apply f.2.ne_zero 0
      funext e
      simp [inputVector, h, e.2]
    obtain ⟨r, p, hp⟩ := one_complete (f.1 0) hn
    refine ⟨r, Eq.symm (Quotient.sound ?_)⟩
    refine ⟨perms p, fun v => ?_⟩
    rw [single_span, single_span, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    have hp' : relabel (perms p) (inputVector (f.1 0) : Edge 3 → ℝ) =
        inputVector ((oneNetwork r).1 0) := by
      funext e
      simp [relabel, edgeMap, inputVector, hp, oneNetwork]
      rfl
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      rw [← hp']
      rfl
    · rintro ⟨a, ha⟩
      refine ⟨a, relabel_injective (perms p) ?_⟩
      rw [← ha, ← hp']
      rfl

private def fiveCodes : Fin 7 → Fin 5 → ℕ :=
  ![![23, 18, 24, 3, 12], ![23, 24, 3, 12, 19], ![23, 18, 24, 3, 13],
    ![23, 18, 3, 12, 25], ![23, 18, 12, 4, 6], ![23, 24, 19, 13, 0],
    ![12, 19, 25, 20, 0]]

private def fiveInputs (j : Fin 7) (k : Fin 5) : Fin 3 → Fin 3 := decode (fiveCodes j k)

/-- Normal vectors for the seven real hyperplanes. -/
private def normals : Fin 7 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 0, -1, 0, 0, 0], ![1, 0, 0, 0, 0, -1],
    ![1, 0, 0, -1, 0, 0], ![1, 0, 0, 1, -1, 0], ![1, 0, -1, 0, 1, -1],
    ![1, 1, -1, -1, 1, 0]]

/-- Integer functionals extracting the five input coefficients. -/
private def dualRows : Fin 7 → Fin 5 → Fin 6 → ℤ :=
  ![![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, -1, 0], ![1, 0, -1, 0, 1, 0], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 0, 1], ![1, 0, 0, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![-1, -1, 1, 1, 0, 0]]]

private def evalZ (z : Fin 6 → ℤ) (v : Edge 3 → ℤ) : ℤ :=
  ∑ i, z i * v (cells i)

private def functional (z : Fin 6 → ℤ) : (Edge 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (z i : ℝ) * v (cells i)
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Finset.mul_sum, mul_left_comm]

private theorem functional_cast (z : Fin 6 → ℤ) (v : Edge 3 → ℤ) :
    functional z (fun e => (v e : ℝ)) = (evalZ z v : ℝ) := by
  simp [functional, evalZ]

private theorem functional_input (z : Fin 6 → ℤ) (f : Fin 3 → Fin 3) :
    functional z (inputVector f) = (evalZ z (inputVector f) : ℝ) := by
  rw [← functional_cast]
  congr 1
  funext e
  exact (input_cast f e).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem dual_cert :
    ∀ (j : Fin 7) (i k : Fin 5),
      evalZ (dualRows j i) (inputVector (fiveInputs j k)) = (if i = k then 1 else 0) := by
  decide +kernel

private theorem five_independent (j : Fin 7) :
    LinearIndependent ℝ (fun k => (inputVector (fiveInputs j k) : Edge 3 → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (functional (dualRows j i)) hg
  rw [map_sum, map_zero] at h
  have he (k : Fin 5) : functional (dualRows j i) (inputVector (fiveInputs j k)) =
      (if i = k then 1 else 0) := by
    rw [functional_input, dual_cert]
    split_ifs <;> simp
  simpa [map_smul, he, mul_ite] using h

private def fiveNetwork (j : Fin 7) : MinimalNetwork 3 5 :=
  ⟨fiveInputs j, five_independent j⟩

private theorem normal_cert : ∀ (j : Fin 7) (k : Fin 5),
    evalZ (normals j) (inputVector (fiveInputs j k)) = 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem separates_cert :
    ∀ i j : Fin 7, i ≠ j → ∀ p : Fin 6, ∃ k : Fin 5,
      evalZ (normals j) (relabel (perms p) (inputVector (fiveInputs i k))) ≠ 0 := by
  decide +kernel

private theorem normal_kills_span (j : Fin 7) :
    networkSpan (fiveNetwork j) ≤ (functional (normals j)).ker := by
  rw [networkSpan, Submodule.span_le]
  rintro u ⟨k, rfl⟩
  apply LinearMap.mem_ker.mpr
  change functional (normals j) (inputVector (fiveInputs j k)) = 0
  simp [functional_input, normal_cert]

private theorem five_lower : 7 ≤ Nat.card (ODEClass 3 5) := by
  let : Finite (MinimalNetwork 3 5) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (ODEClass 3 5) :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  let toClass : Fin 7 → ODEClass 3 5 := fun i => Quotient.mk _ (fiveNetwork i)
  suffices hi : Function.Injective toClass by
    simpa using Nat.card_le_card_of_injective toClass hi
  intro i j h
  by_contra hne
  obtain ⟨σ, hσ⟩ := Quotient.exact h
  obtain ⟨p, hp⟩ := perm_complete σ (fun _ _ h => σ.injective h)
  have hperm : σ = perms p := Equiv.ext hp
  subst σ
  obtain ⟨k, hk⟩ := separates_cert i j hne p
  have hg : inputVector (fiveInputs i k) ∈ networkSpan (fiveNetwork i) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hz := LinearMap.mem_ker.mp (normal_kills_span j ((hσ _).mp hg))
  change functional (normals j) (relabel (perms p) (inputVector (fiveInputs i k))) = 0 at hz
  have he : relabel (perms p) (inputVector (fiveInputs i k) : Edge 3 → ℝ) =
      fun e => ((relabel (perms p) (inputVector (fiveInputs i k)) e : ℤ) : ℝ) := by
    funext e
    exact (input_cast _ _).symm
  rw [he, functional_cast] at hz
  exact hk (by exact_mod_cast hz)

end OMA.S_arxiv_2001_00389

open OMA.S_arxiv_2001_00389 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2001_00389.main) := by
  intro h
  have hsym : Nat.card (ODEClass 3 1) = Nat.card (ODEClass 3 5) :=
    (h 3 1 (by decide) (by decide)).2
  have hl := five_lower
  have hu := one_upper
  omega
