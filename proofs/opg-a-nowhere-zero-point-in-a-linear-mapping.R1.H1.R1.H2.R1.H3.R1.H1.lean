import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1
import Mathlib
import Mathlib.Combinatorics.Nullstellensatz

/- The Combinatorial Nullstellensatz expresses the row product as a sum of
univariate grid polynomials with affine multipliers. Its second directional
derivatives then span at most twice the dimension. The products obtained by
deleting distinct pairs of independent rows give a larger independent family. -/

namespace AJTsmall
open MvPolynomial Finset
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
private abbrev P (I K : Type*) [Field K] := MvPolynomial I K

private noncomputable def dir (u : I → K) : Derivation K (P I K) (P I K) :=
  ∑ i, u i • pderiv i

private lemma dir_apply (u : I → K) (q : P I K) :
    dir u q = ∑ i, u i • pderiv i q := by
  classical
  unfold dir
  suffices h : ∀ s : Finset I,
      ((∑ i ∈ s, u i • pderiv i : Derivation K (P I K) (P I K)) q) =
        ∑ i ∈ s, u i • pderiv i q by exact h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Derivation.zero_apply]
  | @insert i s hi ih => simp only [sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih]

private lemma direction_X (u : I → K) (j : I) :
    dir u (X j) = C (u j) := by
  classical
  rw [dir_apply, Finset.sum_eq_single j]
  · simp [Algebra.smul_def]
  · intro b _ h
    rw [pderiv_X_of_ne h.symm, smul_zero]
  · simp

private noncomputable def form (a : I → K) : P I K := ∑ j, C (a j) * X j

private lemma dir_form (u a : I → K) : dir u (form a) = C (∑ j, a j*u j) := by
  classical
  simp [form, direction_X, map_sum, Derivation.leibniz, smul_eq_mul]

private lemma dir_affine (u : I → K) (h : P I K) (hd : h.totalDegree ≤ 1) :
    ∃ c : K, dir u h = C c := by
  classical
  have one (i : I) : pderiv i h = C (constantCoeff (pderiv i h)) := by
    ext m
    by_cases hm : m = 0
    · subst m
      simp [constantCoeff_eq]
    · rw [coeff_C, if_neg (Ne.symm hm), coeff_pderiv]
      have hz : coeff (m + Finsupp.single i 1) h = 0 := by
        by_contra hne
        have deg := le_totalDegree (mem_support_iff.mpr hne)
        change Finsupp.degree (m + Finsupp.single i 1) ≤ h.totalDegree at deg
        have hpos : Finsupp.degree m ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
        rw [map_add, Finsupp.degree_single] at deg
        omega
      simp [hz]
  refine ⟨∑ i, u i * constantCoeff (pderiv i h), ?_⟩
  rw [dir_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (congrArg (fun t => C (u i)*t) (one i)).trans (map_mul C _ _).symm

private noncomputable def grid (i : I) (S : Finset K) : P I K :=
  ∏ a ∈ S, (X i - C a)

private lemma grid_degree (i : I) (S : Finset K) :
    (grid i S : P I K) ≠ 0 ∧ (grid i S : P I K).totalDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [grid]
  | @insert a S ha ih =>
    have hd : (X i - C a : P I K).totalDegree = 1 := by
      rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
      simp
    have hn : (X i - C a : P I K) ≠ 0 := fun h => by simp [h] at hd
    simp only [grid, prod_insert ha, card_insert_of_notMem ha]
    change _ ≠ 0 ∧ (_ * grid i S : P I K).totalDegree = _
    exact ⟨mul_ne_zero hn ih.1, by rw [totalDegree_mul_of_isDomain hn ih.1, hd, ih.2]; omega⟩

private lemma grid_jet (i : I) (S : Finset K) : ∃ f g : P I K,
    (∀ u, dir u (grid i S) = C (u i) * f) ∧ (∀ u, dir u f = C (u i) * g) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp [grid], by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f,g,hf,hg⟩ := ih
    let t : P I K := X i - C a
    have ht (u : I → K) : dir u t = C (u i) := by simp [t, direction_X]
    have he : grid i (insert a S) = t * grid i S := by simp [grid, ha, t]
    refine ⟨grid i S + t*f, f+f+t*g, ?_, ?_⟩
    · intro u
      rw [he, Derivation.leibniz, ht, hf]
      simp only [smul_eq_mul]
      ring
    · intro u
      rw [map_add, hf, Derivation.leibniz, ht, hg]
      simp only [smul_eq_mul]
      ring

private lemma dir_prod_zero (D : Derivation K (P I K) (P I K))
    (L : I → P I K) (S : Finset I) (h : ∀ i ∈ S, D (L i) = 0) :
    D (∏ i ∈ S, L i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Derivation.leibniz, h j (by simp), ih (fun i hi => h i (by simp [hi]))]
    simp

private lemma dir_prod_pick (D : Derivation K (P I K) (P I K))
    (L : I → P I K) (r : I) (S : Finset I) (hr : r ∈ S)
    (h : ∀ i, D (L i) = if i=r then 1 else 0) :
    D (∏ i ∈ S, L i) = ∏ i ∈ S.erase r, L i := by
  classical
  rw [← Finset.mul_prod_erase S L hr, Derivation.leibniz, h, if_pos rfl,
    dir_prod_zero D L (S.erase r) (fun i hi => (h i).trans (if_neg (Finset.mem_erase.mp hi).1))]
  simp

private abbrev pairs (I : Type*) [Fintype I] [DecidableEq I] :=
  ↥((Finset.univ : Finset I).powersetCard 2)

private noncomputable def remainder (A : Matrix I I K) (t : pairs I) : P I K :=
  ∏ j ∈ t.valᶜ, form (A j)

private lemma eval_form (a u : I → K) : eval u (form a) = ∑ j, a j*u j := by
  simp [form]

private lemma independent_remainders (A : Matrix I I K) (ha : IsUnit A.det) :
    LinearIndependent K (remainder A) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  let z : I → K := fun j => if j ∈ t.val then 0 else 1
  let u := A⁻¹.mulVec z
  have hu : A.mulVec u = z := by simp [u, Matrix.mulVec_mulVec, A.mul_nonsing_inv ha]
  have ev (j : I) : eval u (form (A j)) = z j :=
    (eval_form (A j) u).trans (congrFun hu j)
  have delta (s : pairs I) : eval u (remainder A s) = if s=t then 1 else 0 := by
    simp only [remainder, map_prod, ev]
    split_ifs with h
    · subst s
      apply Finset.prod_eq_one
      intro j hj
      simp [z, Finset.mem_compl.mp hj]
    · have hnot : ¬t.val ⊆ s.val := by
        intro hsub
        have ht := (Finset.mem_powersetCard.mp t.2).2
        have hs := (Finset.mem_powersetCard.mp s.2).2
        exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
      obtain ⟨j,hjt,hjs⟩ := Finset.not_subset.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hjs) (by simp [z,hjt])
  have h0 := congrArg (eval u) hc
  simpa [map_sum, Algebra.smul_def, delta] using h0

private lemma gen_degree (a : I → K) : (form a).totalDegree ≤ 1 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

private lemma main_bound (A : Matrix I I K) (ha : IsUnit A.det) (S : Finset K)
    (hs : S.Nonempty) (hd : Fintype.card I ≤ S.card + 1)
    (hz : ∀ x : I → K, (∀ i, x i ∈ S) → eval x (∏ i, form (A i)) = 0) :
    (Fintype.card I).choose 2 ≤ 2 * Fintype.card I := by
  classical
  let Q := ∏ i, form (A i)
  have hdeg : Q.totalDegree ≤ Fintype.card I := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_sum (s := (univ : Finset I)) (fun j _ => gen_degree (A j))
  obtain ⟨h,hdegH,hEq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ : I => S) (fun _ => hs) Q hz
  have hQ : Q = ∑ i, grid i S * h i := by
    rw [hEq, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · simp only [smul_eq_mul, grid, mul_comm]
    · simp
  have aff (i : I) : (h i).totalDegree ≤ 1 := by
    by_cases hhi : h i = 0
    · simp [hhi]
    have hi := hdegH i
    change (grid i S * h i).totalDegree ≤ Q.totalDegree at hi
    rw [totalDegree_mul_of_isDomain (grid_degree i S).1 hhi, (grid_degree i S).2] at hi
    omega
  choose f g hf hg using fun i : I => grid_jet (K:=K) i S
  let gen : I ⊕ I → P I K := Sum.elim (fun i => g i * h i) f
  let W := Submodule.span K (Set.range gen)
  have allD (u v : I → K) : dir v (dir u Q) ∈ W := by
    rw [hQ, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨cu,hu⟩ := dir_affine u (h i) (aff i)
    obtain ⟨cv,hv⟩ := dir_affine v (h i) (aff i)
    have ar : dir v (dir u (grid i S * h i)) =
        (u i * v i) • (g i * h i) + (v i * cu + u i * cv) • f i := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hf, hg, hu, hv,
        MvPolynomial.derivation_C, Algebra.smul_def, map_mul, map_add,
        MvPolynomial.algebraMap_eq, zero_mul, mul_zero, add_zero, zero_add]
      ring
    rw [ar]
    apply W.add_mem
    · exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · exact W.smul_mem _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  have mem (t : pairs I) : remainder A t ∈ W := by
    obtain ⟨r,s,hrs,ht⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp t.2).2
    let u (i j : I) : K := A⁻¹ j i
    have hdι (r i : I) : dir (u r) (form (A i)) = if i=r then 1 else 0 := by
      rw [dir_form]
      have hh := congrArg (fun m : Matrix I I K => m i r) (A.mul_nonsing_inv ha)
      change (∑ j, A i j * u r j) = _ at hh
      rw [hh, Matrix.one_apply]
      split <;> simp_all
    have hmem := allD (u r) (u s)
    change dir (u s) (dir (u r) (∏ j, form (A j))) ∈ W at hmem
    rw [dir_prod_pick _ _ r univ (mem_univ _) (hdι r),
      dir_prod_pick _ _ s (univ.erase r) (by simp [hrs.symm]) (hdι s)] at hmem
    have hset : t.valᶜ = (univ.erase r).erase s := by ext j; simp [ht]; tauto
    simpa [remainder,hset] using hmem
  letI : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range gen)
  have hle : (Submodule.span K (Set.range (remainder A))) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (independent_remainders A ha)] at hdim
  have hi : Fintype.card (pairs I) = (Fintype.card I).choose 2 := by
    simp [pairs, Finset.card_powersetCard]
  rw [hi] at hdim
  have hgen : Module.finrank K W ≤ Fintype.card (I ⊕ I) := finrank_range_le_card gen
  simp only [Fintype.card_sum] at hgen
  omega

end AJTsmall


theorem OMA.solution :
    OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p hp hp4 _ hp5 n hn A hA
  classical
  have hp7 : 7 ≤ p := by
    by_contra! hh
    have hpr := hp.out
    interval_cases p <;> norm_num at *
  have hn6 : 6 ≤ n := by rcases hn with h|h <;> omega
  by_contra hfail
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hc : S.card = p-1 := by simp [S]
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  have hd : Fintype.card (Fin n) ≤ S.card+1 := by
    rw [Fintype.card_fin, hc]
    rcases hn with h|h <;> omega
  have hzero (x : Fin n → ZMod p) (hx : ∀ i, x i ∈ S) :
      MvPolynomial.eval x (∏ i, AJTsmall.form (A i)) = 0 := by
    rw [map_prod]
    by_contra hnz
    apply hfail
    refine ⟨x,A.mulVec x, ?_, ?_, rfl⟩
    · intro i
      exact (Finset.mem_erase.mp (hx i)).1
    · intro i
      have hi := (Finset.prod_ne_zero_iff.mp hnz) i (Finset.mem_univ i)
      simpa [AJTsmall.eval_form,Matrix.mulVec,dotProduct] using hi
  have h := AJTsmall.main_bound A hA S hS hd hzero
  simp only [Fintype.card_fin, Nat.choose_two_right] at h
  have five : 5 ≤ n-1 := by omega
  have ge := Nat.mul_le_mul_left n five
  omega
