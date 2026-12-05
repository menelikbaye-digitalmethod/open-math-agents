import OMAStatements.S_mo_235984
import Mathlib

namespace OMA.P235984
open OMA.S_mo_235984

noncomputable def gam (n N : ℕ) : Circle →* (Fin n → Circle) :=
  MonoidHom.pi (fun j : Fin n => powMonoidHom (N ^ j.val))

lemma gam_apply (n N : ℕ) (t : Circle) (j : Fin n) : gam n N t j = t ^ (N ^ j.val) := rfl

lemma gam_cont (n N : ℕ) : Continuous (gam n N) := by
  apply continuous_pi
  intro j
  exact continuous_pow (N ^ j.val)

lemma gam_inj (n N : ℕ) (hn : 0 < n) : Function.Injective (gam n N) := by
  intro s t h
  have h0 := congrFun h ⟨0, hn⟩
  simpa [gam_apply] using h0

lemma exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

lemma gen (n : ℕ) (v : Fin n → ℕ) (hv : Function.Injective v) (H : Subgroup (Fin n → Circle))
    (hH : ∀ i t, gam n (v i) t ∈ H) : ∀ s, s ∈ H := by
  intro s
  let θ : Fin n → ℝ := fun j => Complex.arg (s j : ℂ)
  have hθ : ∀ j, Circle.exp (θ j) = s j := fun j => Circle.exp_arg (s j)
  let V : Matrix (Fin n) (Fin n) ℝ := (Matrix.vandermonde (fun i => (v i : ℝ))).transpose
  have hVapp : ∀ j i, V j i = (v i : ℝ) ^ j.val := fun j i => rfl
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j h => hv (by exact_mod_cast h))
  let a : Fin n → ℝ := V⁻¹.mulVec θ
  have hVa : V.mulVec a = θ := by
    simp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hs : s = ∏ i, gam n (v i) (Circle.exp (a i)) := by
    funext j
    rw [Finset.prod_apply]
    simp only [gam_apply]
    rw [← hθ j, ← hVa]
    simp only [Matrix.mulVec, dotProduct]
    have h1 : ∀ i, Circle.exp (a i) ^ (v i ^ j.val) = Circle.exp (V j i * a i) := by
      intro i
      rw [← Circle.exp_natCast_mul, hVapp]
      congr 1
      push_cast
      ring
    simp only [h1]
    exact exp_sum _ _
  rw [hs]
  exact Subgroup.prod_mem H (fun i _ => hH i _)

end OMA.P235984

open OMA.S_mo_235984 OMA.P235984 in
theorem OMA.solution : type_of% @OMA.S_mo_235984.main := by
  intro n hn X _ _ _ hfin
  classical
  set K : X → Set (Fin n → Circle) := fun x =>
    connectedComponentIn (MulAction.stabilizer (Fin n → Circle) x : Set (Fin n → Circle)) 1
    with hK
  have hbad : ∀ x : X, x ∉ MulAction.fixedPoints (Fin n → Circle) X →
      {N : ℕ | Set.range (gam n N) ⊆ K x}.Finite := by
    intro x hx
    by_contra hinf
    have hinf' : {N : ℕ | Set.range (gam n N) ⊆ K x}.Infinite := hinf
    let e := hinf'.natEmbedding
    apply hx
    have hv : Function.Injective (fun i : Fin n => ((e i.val : ℕ))) := by
      intro i j h
      exact Fin.ext (e.injective (Subtype.ext h))
    have hgen := gen n (fun i : Fin n => ((e i.val : ℕ))) hv
      (MulAction.stabilizer (Fin n → Circle) x) (by
        intro i t
        have h1 : Set.range (gam n (e i.val : ℕ)) ⊆ K x := (e i.val).2
        exact connectedComponentIn_subset _ _ (h1 ⟨t, rfl⟩))
    intro g
    exact MulAction.mem_stabilizer_iff.mp (hgen g)
  let Bad : Set ℕ := ⋃ k ∈ {k ∈ Set.range K | ∃ x, K x = k ∧
      x ∉ MulAction.fixedPoints (Fin n → Circle) X}, {N : ℕ | Set.range (gam n N) ⊆ k}
  have hBadfin : Bad.Finite := by
    apply Set.Finite.biUnion (hfin.subset (fun k hk => hk.1))
    rintro k ⟨_, x, rfl, hx⟩
    exact hbad x hx
  obtain ⟨N, hN⟩ := hBadfin.infinite_compl.nonempty
  refine ⟨(gam n N).range, ⟨gam n N, gam_cont n N, gam_inj n N hn, rfl⟩, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hnf
    apply hN
    simp only [Bad, Set.mem_iUnion]
    refine ⟨K x, ⟨⟨x, rfl⟩, x, rfl, hnf⟩, ?_⟩
    apply IsPreconnected.subset_connectedComponentIn (isPreconnected_range (gam_cont n N))
      ⟨1, map_one _⟩
    rintro _ ⟨t, rfl⟩
    exact MulAction.mem_stabilizer_iff.mpr (hx _ ⟨t, rfl⟩)
  · intro hx g _
    exact hx g
