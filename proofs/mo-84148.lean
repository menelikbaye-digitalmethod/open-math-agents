import OMAStatements.S_mo_84148

namespace OMAProof_mo_84148

open Polynomial Matrix

private lemma dvd_of_map_dvd {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {p q : K[X]} (hp : p ≠ 0) (h : p.map f ∣ q.map f) : p ∣ q := by
  have hdiv : p * (q / p) + q % p = q := EuclideanDomain.div_add_mod q p
  have hmap : p.map f * (q / p).map f + (q % p).map f = q.map f := by
    have := congrArg (Polynomial.map f) hdiv
    simpa [Polynomial.map_add, Polynomial.map_mul] using this
  have hdvd_rem : p.map f ∣ (q % p).map f := by
    have h1 : (q % p).map f = q.map f - p.map f * (q / p).map f := eq_sub_of_add_eq' hmap
    rw [h1]
    exact dvd_sub h (dvd_mul_right _ _)
  by_cases hrem : q % p = 0
  · rw [hrem, add_zero] at hdiv
    exact ⟨q / p, hdiv.symm⟩
  · exfalso
    have hrem_map : (q % p).map f ≠ 0 := by
      intro h0
      exact hrem ((Polynomial.map_eq_zero_iff f.injective).mp h0)
    have hle : (p.map f).degree ≤ ((q % p).map f).degree :=
      Polynomial.degree_le_of_dvd hdvd_rem hrem_map
    rw [Polynomial.degree_map_eq_of_injective f.injective,
        Polynomial.degree_map_eq_of_injective f.injective] at hle
    exact not_lt_of_ge hle (Polynomial.degree_mod_lt q hp)

private lemma multiset_prod_X_sub_C {L : Type*} [Field L] [DecidableEq L]
    (s : Multiset L) :
    (s.map fun z => (X - C z : L[X])).prod =
      ∏ z ∈ s.toFinset, (X - C z : L[X]) ^ (s.count z) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp [ha]
      rw [hto, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      rw [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hne]
    · have hnot : a ∉ s.toFinset := by simp [ha]
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp
      rw [hto, Finset.prod_insert hnot, Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr ha, zero_add, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

private lemma isCoprime_X_sub_C_ne {L : Type*} [Field L] {a b : L} (hab : a ≠ b) :
    IsCoprime (X - C a : L[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, C (a - b)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : (a - b)⁻¹ = -(b - a)⁻¹ := by
    rw [← inv_neg, neg_sub]
  rw [h1, map_neg]
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * ((X - C a) - (X - C b)) := by ring
    _ = C (b - a)⁻¹ * C (b - a) := by
          congr 1
          rw [sub_sub_sub_cancel_left, ← map_sub]
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

private lemma dvd_of_rootMultiplicity_dvd {L : Type*} [Field L] [IsAlgClosed L]
    {p q : L[X]} (hp : p ≠ 0)
    (h : ∀ z : L, p.IsRoot z → (X - C z) ^ (p.rootMultiplicity z) ∣ q) : p ∣ q := by
  classical
  have hsplits : p.Splits := IsAlgClosed.splits p
  have heq : p = C p.leadingCoeff * (p.roots.map fun z => X - C z).prod :=
    hsplits.eq_prod_roots
  rw [heq, multiset_prod_X_sub_C]
  have hunit : IsUnit (C p.leadingCoeff : L[X]) :=
    IsUnit.map C (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
  rw [hunit.mul_left_dvd]
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact (isCoprime_X_sub_C_ne hxy).pow
  · intro z hz
    have hmem : z ∈ p.roots := Multiset.mem_toFinset.mp hz
    have hroot : p.IsRoot z := (Polynomial.mem_roots hp).mp hmem
    rw [Polynomial.count_roots]
    exact h z hroot

private lemma pow_X_sub_C_dvd_entry {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → K[X])
    (z : AlgebraicClosure K) (k : ℕ)
    (hk : k = Module.finrank (AlgebraicClosure K)
      (LinearMap.ker (OMA.S_mo_84148.specialized G z).mulVecLin))
    (hr : ∀ v : Fin n → AlgebraicClosure K,
      (OMA.S_mo_84148.specialized G z).mulVec v = 0 →
      dotProduct (fun i => (OMA.S_mo_84148.extendPoly (r i)).eval z) v = 0)
    (j₀ : Fin n) :
    (X - C z) ^ k ∣
      OMA.S_mo_84148.extendPoly (Matrix.vecMul r G.adjugate j₀) := by
  classical
  let L := AlgebraicClosure K
  let f : K[X] →+* L[X] := Polynomial.mapRingHom (algebraMap K L)
  let A : Matrix (Fin n) (Fin n) L := OMA.S_mo_84148.specialized G z
  let S : Submodule L (Fin n → L) := LinearMap.ker A.mulVecLin
  have hkS : Module.finrank L S = k := hk.symm
  have hkn : k ≤ n := by
    rw [← hkS]
    calc Module.finrank L S ≤ Module.finrank L (Fin n → L) := Submodule.finrank_le S
      _ = n := Module.finrank_fin_fun L
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hfinT : Module.finrank L T = n - k := by
    have hadd : Module.finrank L S + Module.finrank L T = n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hST
    omega
  let bS : Module.Basis (Fin k) L S := Module.finBasisOfFinrankEq L S hkS
  let bT : Module.Basis (Fin (n - k)) L T := Module.finBasisOfFinrankEq L T hfinT
  let v : Fin n → (Fin n → L) := fun j =>
    if hj : j.val < k then (bS ⟨j.val, hj⟩ : Fin n → L)
    else (bT ⟨j.val - k, by omega⟩ : Fin n → L)
  have hv_mem_S : ∀ (j : Fin n), j.val < k → v j ∈ S := by
    intro j hj
    simp only [v, dif_pos hj]
    exact (bS ⟨j.val, hj⟩).2
  have hv_lin : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let sS : Fin n → L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c j • v j
    let sT : Fin n → L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < k), c j • v j
    have hsS_mem : sS ∈ S := by
      apply Submodule.sum_mem
      intro j hj
      exact S.smul_mem _ (hv_mem_S j (Finset.mem_filter.mp hj).2)
    have hsT_mem : sT ∈ T := by
      apply Submodule.sum_mem
      intro j hj
      have hnj : ¬ j.val < k := (Finset.mem_filter.mp hj).2
      apply T.smul_mem
      simp only [v, dif_neg hnj]
      exact (bT ⟨j.val - k, by omega⟩).2
    have hsum : sS + sT = 0 := by
      rw [← hc]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hsS_zero : sS = 0 := by
      have hneg : sS ∈ T := by
        have : sS = -sT := eq_neg_of_add_eq_zero_left hsum
        rw [this]
        exact T.neg_mem hsT_mem
      have hinf : sS ∈ S ⊓ T := ⟨hsS_mem, hneg⟩
      rw [hST.inf_eq_bot] at hinf
      exact hinf
    have hsT_zero : sT = 0 := by
      rw [hsS_zero, zero_add] at hsum
      exact hsum
    intro j
    by_cases hj : j.val < k
    · let cS : Fin k → L := fun i => c ⟨i.val, lt_of_lt_of_le i.2 hkn⟩
      have hcombS : ∑ i : Fin k, cS i • bS i = 0 := by
        apply Subtype.ext
        simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [← hsS_zero]
        refine Finset.sum_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.2 hkn⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro x hx
          exact ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _
          simp only [cS, v, dif_pos i.2]
      have := (Fintype.linearIndependent_iff.mp bS.linearIndependent) cS hcombS ⟨j.val, hj⟩
      simpa [cS] using this
    · let cT : Fin (n - k) → L := fun i => c ⟨i.val + k, by omega⟩
      have hcombT : ∑ i : Fin (n - k), cT i • bT i = 0 := by
        apply Subtype.ext
        simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [← hsT_zero]
        refine Finset.sum_bij (fun i _ => (⟨i.val + k, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ _ i₂ _ h
          have hv : i₁.val + k = i₂.val + k := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro x hx
          have hnx : ¬ x.val < k := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro i _
          have hni : ¬ (i.val + k) < k := by omega
          have hsub : (⟨(i.val + k) - k, by omega⟩ : Fin (n - k)) = i := Fin.ext (by dsimp; omega)
          simp only [cT, v, dif_neg hni, hsub]
      have := (Fintype.linearIndependent_iff.mp bT.linearIndependent) cT hcombT ⟨j.val - k, by omega⟩
      have hadd : (⟨j.val - k + k, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simpa [cT, hadd] using this
  let P : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => v j i
  have hP_det : P.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hPx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hx0
    have hlin : ∑ j : Fin n, x j • v j = 0 := by
      funext i
      have hi : (∑ j : Fin n, P i j * x j) = 0 := congrFun hPx i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact mul_comm (x j) (v j i)
    funext j
    exact Fintype.linearIndependent_iff.mp hv_lin x hlin j
  let P_poly : Matrix (Fin n) (Fin n) L[X] := P.map Polynomial.C
  let G_L : Matrix (Fin n) (Fin n) L[X] := G.map f
  let r_L : Fin n → L[X] := fun i => f (r i)
  let H : Matrix (Fin n) (Fin n) L[X] := G_L * P_poly
  let r' : Fin n → L[X] := Matrix.vecMul r_L P_poly
  have hH_dvd : ∀ (i j : Fin n), j.val < k → (X - C z) ∣ H i j := by
    intro i j hj
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have heval : (H i j).eval z = (A.mulVec (v j)) i := by
      simp only [H, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        G_L, P_poly, Matrix.map_apply, Polynomial.eval_C, Matrix.mulVec, dotProduct,
        A, OMA.S_mo_84148.specialized, Matrix.of_apply, P, f, OMA.S_mo_84148.extendPoly,
        Polynomial.coe_mapRingHom]
      rfl
    rw [heval]
    have hmem : A.mulVec (v j) = 0 := hv_mem_S j hj
    exact congrFun hmem i
  have hr'_dvd : ∀ (j : Fin n), j.val < k → (X - C z) ∣ r' j := by
    intro j hj
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have heval : (r' j).eval z =
        dotProduct (fun i => (OMA.S_mo_84148.extendPoly (r i)).eval z) (v j) := by
      simp only [r', Matrix.vecMul, dotProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        r_L, P_poly, Matrix.map_apply, Polynomial.eval_C, P, Matrix.of_apply, f,
        OMA.S_mo_84148.extendPoly, Polynomial.coe_mapRingHom]
      rfl
    rw [heval]
    exact hr (v j) (hv_mem_S j hj)
  let Htilde : Matrix (Fin n) (Fin n) L[X] := Matrix.of fun i j =>
    if hj : j.val < k then Classical.choose (hH_dvd i j hj) else H i j
  let rtilde : Fin n → L[X] := fun j =>
    if hj : j.val < k then Classical.choose (hr'_dvd j hj) else r' j
  let D : Matrix (Fin n) (Fin n) L[X] :=
    Matrix.diagonal fun j => if j.val < k then (X - C z : L[X]) else 1
  have hH_eq : H = Htilde * D := by
    funext i j
    rw [Matrix.mul_diagonal]
    simp only [Htilde, Matrix.of_apply]
    split_ifs with hj
    · exact (Classical.choose_spec (hH_dvd i j hj)).trans (mul_comm _ _)
    · rw [mul_one]
  have hr'_eq : r' = Matrix.vecMul rtilde D := by
    funext j
    simp only [D, Matrix.vecMul_diagonal, rtilde]
    split_ifs with hj
    · exact (Classical.choose_spec (hr'_dvd j hj)).trans (mul_comm _ _)
    · rw [mul_one]
  have hD_det : D.det = (X - C z) ^ k := by
    rw [Matrix.det_diagonal]
    have hprod : (∏ j : Fin n, if j.val < k then (X - C z : L[X]) else 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (X - C z : L[X]) := by
      rw [Finset.prod_filter]
    rw [hprod, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin n => j.val < k)).card = k := by
      have : (Finset.univ.filter (fun j : Fin n => j.val < k)).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _
          exact ⟨⟨i.val, lt_of_lt_of_le i.2 hkn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
      simpa using this
    exact hcard
  have hP_poly_det : P_poly.det = C P.det := by
    simpa [P_poly] using (Polynomial.C.map_det P).symm
  have h_adj_id : P_poly.det • Matrix.vecMul r_L G_L.adjugate =
      D.det • Matrix.vecMul rtilde Htilde.adjugate := by
    calc P_poly.det • Matrix.vecMul r_L G_L.adjugate
        = Matrix.vecMul r_L ((P_poly.det • (1 : Matrix (Fin n) (Fin n) L[X])) * G_L.adjugate) := by
            rw [Matrix.smul_mul, one_mul, Matrix.vecMul_smul]
      _ = Matrix.vecMul r_L ((P_poly * P_poly.adjugate) * G_L.adjugate) := by
            rw [Matrix.mul_adjugate]
      _ = Matrix.vecMul (Matrix.vecMul r_L P_poly) (P_poly.adjugate * G_L.adjugate) := by
            rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
      _ = Matrix.vecMul r' H.adjugate := by
            rw [← Matrix.adjugate_mul_distrib]
      _ = Matrix.vecMul (Matrix.vecMul rtilde D) (D.adjugate * Htilde.adjugate) := by
            rw [hH_eq, hr'_eq, Matrix.adjugate_mul_distrib]
      _ = Matrix.vecMul rtilde ((D * D.adjugate) * Htilde.adjugate) := by
            rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
      _ = D.det • Matrix.vecMul rtilde Htilde.adjugate := by
            rw [Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.vecMul_smul]
  have h_u_eq : OMA.S_mo_84148.extendPoly (Matrix.vecMul r G.adjugate j₀) =
      Matrix.vecMul r_L G_L.adjugate j₀ := by
    have hmap_adj : G.adjugate.map f = G_L.adjugate := by
      simpa [G_L] using RingHom.map_adjugate f G
    change f (Matrix.vecMul r G.adjugate j₀) = Matrix.vecMul r_L G_L.adjugate j₀
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, r_L]
    apply Finset.sum_congr rfl
    intro i _
    have hij : f (G.adjugate i j₀) = G_L.adjugate i j₀ := congrFun (congrFun hmap_adj i) j₀
    rw [hij]
  rw [h_u_eq]
  have hcomp := congrFun h_adj_id j₀
  simp only [Pi.smul_apply, smul_eq_mul, hP_poly_det, hD_det] at hcomp
  refine ⟨C (P.det)⁻¹ * Matrix.vecMul rtilde Htilde.adjugate j₀, ?_⟩
  calc Matrix.vecMul r_L G_L.adjugate j₀
      = C (P.det)⁻¹ * (C P.det * Matrix.vecMul r_L G_L.adjugate j₀) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hP_det, map_one, one_mul]
    _ = C (P.det)⁻¹ * ((X - C z) ^ k * Matrix.vecMul rtilde Htilde.adjugate j₀) := by
          rw [hcomp]
    _ = (X - C z) ^ k * (C (P.det)⁻¹ * Matrix.vecMul rtilde Htilde.adjugate j₀) := by ring

theorem solution :
    ∀ (K : Type) [Field K] [Finite K] (n : ℕ)
      (G : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → K[X]), G.det ≠ 0 →
      (∀ z : AlgebraicClosure K, (OMA.S_mo_84148.extendPoly G.det).IsRoot z →
        (OMA.S_mo_84148.extendPoly G.det).rootMultiplicity z =
          Module.finrank (AlgebraicClosure K)
            (LinearMap.ker (OMA.S_mo_84148.specialized G z).mulVecLin)) →
      (∀ z : AlgebraicClosure K, (OMA.S_mo_84148.extendPoly G.det).IsRoot z →
        ∀ v : Fin n → AlgebraicClosure K, (OMA.S_mo_84148.specialized G z).mulVec v = 0 →
          dotProduct (fun i => (OMA.S_mo_84148.extendPoly (r i)).eval z) v = 0) →
      ∃ b : Fin n → K[X], Matrix.vecMul b G = r := by
  intro K _ _ n G r hdet hmult horth
  set u : Fin n → K[X] := Matrix.vecMul r G.adjugate
  have hdvd : ∀ j : Fin n, G.det ∣ u j := by
    intro j
    apply dvd_of_map_dvd (algebraMap K (AlgebraicClosure K)) hdet
    have hdet_map : OMA.S_mo_84148.extendPoly G.det ≠ 0 := by
      intro h0
      exact hdet ((Polynomial.map_eq_zero_iff (algebraMap K (AlgebraicClosure K)).injective).mp h0)
    apply dvd_of_rootMultiplicity_dvd hdet_map
    intro z hz
    exact pow_X_sub_C_dvd_entry G r z _ (hmult z hz) (horth z hz) j
  refine ⟨fun j => Classical.choose (hdvd j), ?_⟩
  have hu_eq : u = G.det • (fun j => Classical.choose (hdvd j)) := by
    funext j
    exact Classical.choose_spec (hdvd j)
  have hmul : G.det • Matrix.vecMul (fun j => Classical.choose (hdvd j)) G = G.det • r := by
    rw [← Matrix.smul_vecMul, ← hu_eq]
    calc Matrix.vecMul (Matrix.vecMul r G.adjugate) G
        = Matrix.vecMul r (G.adjugate * G) := by rw [Matrix.vecMul_vecMul]
      _ = Matrix.vecMul r (G.det • 1) := by rw [Matrix.adjugate_mul]
      _ = G.det • r := by simp [Matrix.vecMul_smul]
  funext j
  have hj := congrFun hmul j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  exact mul_left_cancel₀ hdet hj

end OMAProof_mo_84148

theorem OMA.solution : type_of% @OMA.S_mo_84148.main :=
  OMAProof_mo_84148.solution
