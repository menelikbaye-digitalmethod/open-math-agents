import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Eliminate one variable with the Sylvester determinant, then repeat with the coordinates exchanged.
Credit: @mijuny for merged PR #46838 and @DPS0340 for the earlier resultant approach in #43775.
Shortening: compose the existing MvPolynomial evaluation identities for the tower equivalence. -/
open EuclideanGeometry MvPolynomial
open scoped Classical

private noncomputable def towerEquiv :=
  (finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℝ (Fin 1)))

private lemma tower_eval (Q : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((towerEquiv Q).map (Polynomial.evalRingHom x)).eval y = eval (![y,x] : Fin 2 → ℝ) Q := by
  have h : (Polynomial.evalRingHom x).comp (uniqueAlgEquiv ℝ (Fin 1)).toRingHom =
      eval (fun _ : Fin 1 => x) := by
    apply RingHom.ext
    intro f
    exact eval₂_const_uniqueAlgEquiv
  change Polynomial.eval y (Polynomial.map (Polynomial.evalRingHom x)
    (Polynomial.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom (finSuccEquiv ℝ 1 Q))) = _
  rw [Polynomial.map_map, h, ← eval_eq_eval_mv_eval']
  have hv : (Fin.cons y (fun _ : Fin 1 => x) : Fin 2 → ℝ) = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]

private lemma tower_bounds (Q : MvPolynomial (Fin 2) ℝ) :
    (towerEquiv Q).natDegree ≤ Q.totalDegree ∧
      ∀ j, ((towerEquiv Q).coeff j).natDegree ≤ Q.totalDegree := by
  let V := finSuccEquiv ℝ 1 Q
  change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).natDegree ≤ _) ∧ _
  refine ⟨Polynomial.natDegree_map_le.trans (by
    dsimp [V]; rw [natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree ..),?_⟩
  intro j
  change ((V.map (uniqueAlgEquiv ℝ (Fin 1)).toRingHom).coeff j).natDegree ≤ _
  rw [Polynomial.coeff_map]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  change ((uniqueAlgEquiv ℝ (Fin 1)) (V.coeff j)).coeff k = 0
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have hm := le_degreeOf_of_mem_support (0 : Fin 1) (mem_support_iff.mpr h)
  have ht := totalDegree_coeff_finSuccEquiv_add_le Q j (show V.coeff j ≠ 0 by
    intro hz; rw [hz,coeff_zero] at h; exact h rfl)
  have hd := degreeOf_le_totalDegree (V.coeff j) (0 : Fin 1)
  simp only [Subsingleton.elim (default : Fin 1) 0, Finsupp.single_eq_same] at hm
  change (V.coeff j).totalDegree + j ≤ _ at ht
  omega

private lemma resultant_bound (F G : Polynomial (Polynomial ℝ)) (d : ℕ)
    (hF : ∀ i, (F.coeff i).natDegree ≤ d) (hG : ∀ i, (G.coeff i).natDegree ≤ d) :
    (F.resultant G).natDegree ≤ (F.natDegree + G.natDegree)*d := by
  let M := F.sylvester G F.natDegree G.natDegree
  have entry (i j) : (M i j).natDegree ≤ d := by
    induction j using Fin.addCases <;>
      simp only [M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
      split <;> first | apply hF | apply hG | simp
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro g
  calc
    _ ≤ (∏ i, M (g i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;> simp [h,Units.neg_smul]
    _ ≤ _ := Polynomial.natDegree_prod_le _ _
    _ ≤ _ := (Finset.sum_le_card_nsmul _ _ d (fun i _ => entry (g i) i)).trans_eq (by simp)

private lemma projection {F G : MvPolynomial (Fin 2) ℝ} (hf : Irreducible F) (hn : ¬ F ∣ G)
    {d : ℕ} (hfd : F.totalDegree ≤ d) (hgd : G.totalDegree ≤ d) :
    ∃ H : Polynomial ℝ, H ≠ 0 ∧ H.natDegree ≤ d + (d+d)*d ∧
      ∀ x y : ℝ, eval ![y,x] F = 0 → eval ![y,x] G = 0 → H.eval x = 0 := by
  let f := towerEquiv F
  let g := towerEquiv G
  have hi : Irreducible f := (MulEquiv.irreducible_iff towerEquiv.toMulEquiv).mpr hf
  by_cases hz : f.natDegree = 0
  · have he := Polynomial.eq_C_of_natDegree_eq_zero hz
    have h0 : f.coeff 0 ≠ 0 := by intro h; exact hi.ne_zero (by simpa [h] using he)
    refine ⟨f.coeff 0,h0,((tower_bounds F).2 0).trans (by omega),?_⟩
    intro x y h _
    rw [← tower_eval] at h
    change (f.map (Polynomial.evalRingHom x)).eval y = 0 at h
    rw [he] at h
    simpa using h
  have hprim := hi.isPrimitive hz
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) := algebraMap _ _
  have hirr : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hi
  have hn' : ¬ f.map ι ∣ g.map ι := by
    intro h
    obtain ⟨b,hb⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map h
    exact hn ⟨towerEquiv.symm b,towerEquiv.injective (by simpa [map_mul] using hb)⟩
  have hc := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).coprime_iff_not_dvd.mpr hn'
  have hR : f.resultant g ≠ 0 := by
    intro h
    apply Polynomial.resultant_ne_zero _ _ hc
    have inj := FaithfulSMul.algebraMap_injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
    change (f.map ι).resultant (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
    rw [Polynomial.natDegree_map_eq_of_injective inj, Polynomial.natDegree_map_eq_of_injective inj,
      Polynomial.resultant_map_map]
    exact (congrArg ι h).trans (map_zero ι)
  have hdeg := resultant_bound f g d (fun i => ((tower_bounds F).2 i).trans hfd)
    (fun i => ((tower_bounds G).2 i).trans hgd)
  have hf' : f.natDegree ≤ d := (tower_bounds F).1.trans hfd
  have hg' : g.natDegree ≤ d := (tower_bounds G).1.trans hgd
  refine ⟨_,hR,hdeg.trans ((Nat.mul_le_mul_right d (Nat.add_le_add hf' hg')).trans (Nat.le_add_left ..)),?_⟩
  obtain ⟨u,v,_,_,huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hz)
  intro x y hx hy
  rw [← tower_eval] at hx hy
  change (f.map (Polynomial.evalRingHom x)).eval y = 0 at hx
  change (g.map (Polynomial.evalRingHom x)).eval y = 0 at hy
  have h := congrArg (fun W : Polynomial (Polynomial ℝ) => (W.map (Polynomial.evalRingHom x)).eval y) huv
  simpa [hx,hy] using h.symm

private lemma root_rectangle {F G : MvPolynomial (Fin 2) ℝ} (hf : Irreducible F) (hn : ¬ F ∣ G)
    {d : ℕ} (hfd : F.totalDegree ≤ d) (hgd : G.totalDegree ≤ d) :
    ∃ X Y : Finset ℝ, X.card ≤ d+(d+d)*d ∧ Y.card ≤ d+(d+d)*d ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → eval (fun i => p i) G = 0 →
        (p 0,p 1) ∈ X ×ˢ Y := by
  let e := renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  have hir : Irreducible (e F) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
  have hn' : ¬ e F ∣ e G := by
    rintro ⟨Q,hQ⟩
    exact hn ⟨e.symm Q,e.injective (by simpa using hQ)⟩
  have hd (P : MvPolynomial (Fin 2) ℝ) : (e P).totalDegree ≤ P.totalDegree := totalDegree_rename_le _ _
  obtain ⟨A,hA,na,ha⟩ := projection hir hn' ((hd F).trans hfd) ((hd G).trans hgd)
  obtain ⟨B,hB,nb,hb⟩ := projection hf hn hfd hgd
  refine ⟨A.roots.toFinset,B.roots.toFinset,
    A.roots.toFinset_card_le.trans (A.card_roots'.trans na),
    B.roots.toFinset_card_le.trans (B.card_roots'.trans nb),?_⟩
  intro p hp hq
  have dir : (![p 0,p 1] : Fin 2 → ℝ) = fun i => p i := by funext i; fin_cases i <;> rfl
  have sw : (![p 1,p 0] : Fin 2 → ℝ) ∘ Equiv.swap (0:Fin 2) 1 = fun i => p i := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have eval_swap (P : MvPolynomial (Fin 2) ℝ) :
      eval ![p 1,p 0] (e P) = eval (fun i => p i) P := by
    simp only [e,renameEquiv_apply,eval_rename,sw]
  apply Finset.mem_product.mpr
  constructor
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA).mpr (ha _ _ ((eval_swap F).trans hp) ((eval_swap G).trans hq)))
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB).mpr (hb _ _ (dir ▸ hp) (dir ▸ hq)))

private lemma coordinates_inj : Function.Injective (fun p : ℝ² => (p 0,p 1)) := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H1 := by
  intro d
  let b := d+(d+d)*d
  refine ⟨b*b,?_⟩
  intro S F G hf hg hn hfd hgd
  obtain ⟨X,Y,hX,hY,hxy⟩ := root_rectangle hf (fun h => hn (hf.associated_of_dvd hg h)) hfd hgd
  let T := S.filter (fun p => eval (fun i => p i) F = 0 ∧ eval (fun i => p i) G = 0)
  have maps : ∀ p ∈ T, (p 0,p 1) ∈ X ×ˢ Y := fun p hp =>
    hxy p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  exact (Finset.card_le_card_of_injOn _ maps coordinates_inj.injOn).trans
    ((Finset.card_product X Y).le.trans (Nat.mul_le_mul hX hY))
