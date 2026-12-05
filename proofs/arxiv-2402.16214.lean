import OMAStatements.S_arxiv_2402_16214
import Mathlib

open MvPolynomial BigOperators OMA.S_arxiv_2402_16214

namespace SymmetricIdealTest

variable {K : Type} [Field K] {n m d : ℕ}
abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev G (n : ℕ) := Equiv.Perm (Fin n)

lemma proj_product (A f : P K n) (hf : f.IsHomogeneous d) :
    homogeneousComponent d (A*f) = (coeff 0 A) • f := by
  classical
  calc
    _ = homogeneousComponent d ((∑ i ∈ Finset.range (A.totalDegree+1),
          homogeneousComponent i A)*f) := by rw [sum_homogeneousComponent]
    _ = ∑ i ∈ Finset.range (A.totalDegree+1),
          homogeneousComponent d (homogeneousComponent i A * f) := by rw [Finset.sum_mul,map_sum]
    _ = _ := by
      simp only [homogeneousComponent_of_mem ((homogeneousComponent_mem _ A).mul hf)]
      simp [homogeneousComponent_zero,smul_eq_C_mul]

lemma orbit_hom (f : P K n) (hf : f.IsHomogeneous d) (s : G n) :
    (rename s f).IsHomogeneous d := by
  rw [← homogeneousComponent_eq_self hf, rename_homogeneousComponent]
  exact homogeneousComponent_mem _ _

lemma repr_ideal {ι : Type} [Fintype ι] (g : ι → P K n) (f : P K n)
    (h : f ∈ Ideal.span (Set.range g)) : ∃ a : ι → P K n, ∑ i, a i*g i = f :=
  (Submodule.mem_span_range_iff_exists_fun _).mp h

lemma proj_twice (f : P K n) (hf : f.IsHomogeneous d) (q a : P K n) (hq : q ∈ orbitIdeal f) :
    homogeneousComponent d (a*q) = coeff 0 a • homogeneousComponent d q := by
  classical
  obtain ⟨b,rfl⟩ := repr_ideal (fun s : G n => rename s f) q hq
  simp only [Finset.mul_sum,map_sum,Finset.smul_sum,← mul_assoc]
  apply Finset.sum_congr rfl
  intro s _
  rw [proj_product _ _ (orbit_hom _ hf _),proj_product _ _ (orbit_hom _ hf _),smul_smul]
  rw [← constantCoeff_eq, map_mul]

lemma hom_span (f : P K n) (hf : f.IsHomogeneous d) (q : P K n) (hq : q ∈ orbitIdeal f)
    (s : G n) : ∃ b : G n → K, ∑ j, b j • rename j f = rename s (homogeneousComponent d q) := by
  classical
  obtain ⟨b,rfl⟩ := repr_ideal (fun j : G n => rename j f) q hq
  simp only [map_sum,proj_product _ _ (orbit_hom _ hf _),map_smul,rename_rename]
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨s*j, rfl⟩

lemma grid {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (S : Finset K)
    (hS : (∀ a, a∈S) ∨ Fintype.card J < S.card) (a : ι → K) (B : ι → Matrix J J K) :
    ∃ t : ι → K, (∀ i, t i∈S) ∧
      (1 + ∑ i, (t i-a i) • B i : Matrix J J K).det ≠ 0 := by
  classical
  obtain hS|hS := hS
  · exact ⟨a,fun _ => hS _,by simp⟩
  let M : Matrix J J (MvPolynomial ι K) := 1 + ∑ i, (X i - C (a i)) • (B i).map C
  have hev (t : ι → K) :
      eval t M.det = (1 + ∑ i, (t i-a i) • B i : Matrix J J K).det := by
    rw [RingHom.map_det]
    congr 1
    ext j l
    simp [M,Matrix.map_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.one_apply,apply_ite]
  have hne : M.det ≠ 0 := by intro h; have := hev a; simp [h] at this
  have he : ∀ i j, (M i j).totalDegree ≤ 1 := by
    intro i j
    change ((1:Matrix J J (MvPolynomial ι K)) i j + _).totalDegree ≤ 1
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp [Matrix.one_apply,apply_ite]
    · rw [Matrix.sum_apply]
      apply totalDegree_finsetSum_le
      intro x _
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
      apply (totalDegree_mul _ _).trans
      simp only [totalDegree_C,add_zero]
      apply (totalDegree_sub _ _).trans
      simp
  have hdeg : M.det.totalDegree ≤ Fintype.card J := by
    rw [Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro s _
    have hx : (∏ i, M (s i) i).totalDegree ≤ Fintype.card J :=
      (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => he _ _).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> simpa [hs] using hx
  by_contra! h
  apply hne
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
  · intro i; exact ((degreeOf_le_totalDegree _ _).trans hdeg).trans_lt hS
  · intro t ht; simpa only [hev] using h t ht


noncomputable def row {ι : Type} [Fintype ι] (M : Matrix ι ι K) (v : ι → P K n) (i : ι) :=
  ∑ j, M i j • v j

lemma row_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P K n) (i : ι) :
    row 1 v i = v i := by simp [row, Matrix.one_apply, ite_smul]

lemma row_mul {ι : Type} [Fintype ι] (M N : Matrix ι ι K) (v : ι → P K n) (i : ι) :
    row M (row N v) i = row (M*N) v i := by
  simp only [row,Matrix.mul_apply,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

lemma row_ideal {ι : Type} [Fintype ι] (M : Matrix ι ι K) (v : ι → P K n) :
    Ideal.span (Set.range (row M v)) ≤ Ideal.span (Set.range v) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Ideal.span (Set.range v)).sum_mem
  intro j _
  exact ((Ideal.span (Set.range v)).restrictScalars K).smul_mem _ (Ideal.subset_span ⟨j,rfl⟩)

lemma row_ideal_eq {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (v : ι → P K n) (h : M.det ≠ 0) : Ideal.span (Set.range (row M v)) = Ideal.span (Set.range v) := by
  apply le_antisymm (row_ideal M v)
  have hi := row_ideal M⁻¹ (row M v)
  have he : row M⁻¹ (row M v) = v := by
    funext i; rw [row_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),row_one]
  rwa [he] at hi

lemma sampled (S : Finset K) (hS : (∀ a, a ∈ S) ∨ n.factorial < S.card)
    (f : P K n) (g : Fin m → P K n) (a : Fin m → K) (ha : ∑ i, a i • g i = f)
    (B : Fin m → Matrix (G n) (G n) K)
    (hB : ∀ i s, ∑ j, B i s j • rename j f = rename s (g i)) :
    ∃ t : Fin m → K, (∀ i,t i∈S) ∧ orbitIdeal (∑ i, t i • g i) = orbitIdeal f := by
  classical
  obtain ⟨t,ht,hdet⟩ := grid S (by simpa [G,Fintype.card_perm] using hS) a B
  let M : Matrix (G n) (G n) K := 1 + ∑ i, (t i-a i) • B i
  let v := fun s : G n => rename s f
  have hrow : row M v = fun s : G n => rename s (∑ i, t i • g i) := by
    funext s
    have hs := congrArg (rename (R := K) s) ha
    simp only [map_sum,map_smul] at hs ⊢
    calc
      row M v s = row 1 v s + ∑ j, (∑ i, (t i-a i)*B i s j) • v j := by
        simp [row,M,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,add_smul,Finset.sum_add_distrib]
      _ = v s + ∑ i, (t i-a i) • rename s (g i) := by
        rw [row_one]; congr 1
        simp only [Finset.sum_smul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hB i s,Finset.smul_sum]; simp [v,smul_smul]
      _ = _ := by dsimp [v]; rw [←hs]; simp [sub_smul,Finset.sum_sub_distrib]
  refine ⟨t,ht,?_⟩
  have hh := row_ideal_eq M v hdet
  rw [hrow] at hh
  exact hh

end SymmetricIdealTest

open SymmetricIdealTest

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_16214.main := by
  classical
  intro K inst n m g S hS
  constructor
  · rintro ⟨d,f,hf,hI⟩
    have hq (i) : g i ∈ orbitIdeal f := hI ▸ Ideal.subset_span ⟨i,rfl⟩
    have hfg : f ∈ Ideal.span (Set.range g) := by
      rw [hI]; apply Ideal.subset_span; exact ⟨1,by simp⟩
    obtain ⟨b,hb⟩ := repr_ideal g f hfg
    let a := fun i => coeff 0 (b i)
    let c := fun i => homogeneousComponent d (g i)
    have ha := congrArg (homogeneousComponent d) hb
    simp only [map_sum,proj_twice f hf _ _ (hq _),homogeneousComponent_eq_self hf] at ha
    choose B hB using fun i s => hom_span f hf (g i) (hq i) s
    obtain ⟨t,ht,hI'⟩ := sampled S hS f c a ha B hB
    by_cases hdeg : d ≤ Finset.univ.sup (fun i => (g i).totalDegree)
    · exact ⟨d,hdeg,t,ht,hI.trans hI'.symm⟩
    · have hc (i) : c i = 0 := homogeneousComponent_eq_zero d (g i) <|
        lt_of_le_of_lt (Finset.le_sup (f := fun i => (g i).totalDegree) (Finset.mem_univ i))
          (lt_of_not_ge hdeg)
      change ∑ i, a i • c i = f at ha
      simp [hc] at ha
      have hg (i) : g i = 0 := by simpa [← ha,orbitIdeal] using hq i
      refine ⟨0,Nat.zero_le _,t,ht,?_⟩
      simp [hg,orbitIdeal]
  · rintro ⟨d,_,t,_,he⟩
    refine ⟨d,_,?_,he⟩
    exact (homogeneousSubmodule (Fin n) K d).sum_mem fun i _ =>
      (homogeneousSubmodule (Fin n) K d).smul_mem _ (homogeneousComponent_mem _ _)
