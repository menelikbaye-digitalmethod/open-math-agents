import OMAStatements.S_oeis_a331905

open scoped BigOperators Matrix
open Matrix Finset OMA.S_oeis_a331905

namespace A331905Proof

/-! ## Part 1: Multigraph Matrix-Tree Theorem -/

/-- Oriented vertex-edge incidence matrix of the multigraph cube `C_{m+1}^3`. -/
def incMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1) × Fin 3) ℤ :=
  fun v e =>
    let p := edgeEndpoints (m + 1) e
    (if v = p.1 then 1 else 0) - (if v = p.2 then 1 else 0)

/-- Multigraph Laplacian of `C_{m+1}^3`. -/
def laplacian (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  incMat m * (incMat m)ᵀ

/-- Canonical enumeration of a size-`m` subset of edges `S` (defaulting outside `S.card = m`). -/
noncomputable def edgeFun {m : ℕ} (S : Finset (Fin (m + 1) × Fin 3)) :
    Fin m → Fin (m + 1) × Fin 3 :=
  if hS : S.card = m then fun i => ((S.equivFinOfCardEq hS).symm i : Fin (m + 1) × Fin 3)
  else fun _ => (0, 0)

lemma edgeFun_injective {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) :
    Function.Injective (edgeFun S) := by
  intro i j hij
  simp only [edgeFun, dif_pos hS] at hij
  exact (S.equivFinOfCardEq hS).symm.injective (Subtype.ext hij)

lemma edgeFun_mem {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) (i : Fin m) :
    edgeFun S i ∈ S := by
  simp only [edgeFun, dif_pos hS]
  exact ((S.equivFinOfCardEq hS).symm i).2

lemma image_edgeFun_eq {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) :
    Finset.univ.image (edgeFun S) = S := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, edgeFun, dif_pos hS]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((S.equivFinOfCardEq hS).symm i).2
  · intro he
    exact ⟨(S.equivFinOfCardEq hS) ⟨e, he⟩, by simp⟩

/-- Cauchy-Binet formula for `(B * Bᵀ).det` where `B : Matrix (Fin m) E ℤ`. -/
lemma det_mul_transpose_eq_sum {m : ℕ} (B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ) :
    (B * Bᵀ).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (m + 1) × Fin 3)).powersetCard m,
        (B.submatrix id (edgeFun S)).det ^ 2 := by
  let E := Fin (m + 1) × Fin 3
  have h1 : (B * Bᵀ).det =
      ∑ f : Fin m → E, (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det := by
    rw [Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        ∏ i : Fin m, (B * Bᵀ) (σ i) i =
          ∑ f : Fin m → E, ∏ i : Fin m, B i (f i) * B (σ i) (f i) := by
      intro σ
      calc ∏ i : Fin m, (B * Bᵀ) (σ i) i
          = ∏ i : Fin m, ∑ e : E, B i e * B (σ i) e := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun e _ => mul_comm _ _
        _ = ∑ f : Fin m → E, ∏ i : Fin m, B i (f i) * B (σ i) (f i) := Fintype.prod_sum _
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    calc ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B i (f i) * B (σ i) (f i)
        = ∑ σ : Equiv.Perm (Fin m),
            (∏ i : Fin m, B i (f i)) * ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B (σ i) (f i)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = (∏ i : Fin m, B i (f i)) *
            ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B (σ i) (f i) := by
          rw [← Finset.mul_sum]
      _ = (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det := by
          congr 1
          exact (Matrix.det_apply' (B.submatrix id f)).symm
  rw [h1]
  have hzero : ∀ f ∈ (Finset.univ : Finset (Fin m → E)),
      f ∉ Finset.univ.filter (fun g : Fin m → E => Function.Injective g) →
      (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det = 0 := by
    intro f _ hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    dsimp [Function.Injective] at hf
    push Not at hf
    rcases hf with ⟨i₁, i₂, hfeq, hne⟩
    have hdet : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hfeq])
    simp [hdet]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  let s : Finset (Fin m → E) := Finset.univ.filter Function.Injective
  let t : Finset (Finset E × Equiv.Perm (Fin m)) :=
    ((Finset.univ : Finset E).powersetCard m) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))
  let invFun : (f : Fin m → E) → Function.Injective f → Equiv.Perm (Fin m) := fun f hf =>
    let S := Finset.univ.image f
    let hS : S.card = m := (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
    let g : Fin m → Fin m := fun k =>
      (S.equivFinOfCardEq hS) ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hab' := (S.equivFinOfCardEq hS).injective hab
      exact hf (congrArg Subtype.val hab')
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hbij :
      ∑ f ∈ s, (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det =
        ∑ p ∈ t, (∏ i : Fin m, B i (edgeFun p.1 (p.2 i))) *
          (B.submatrix id (fun i => edgeFun p.1 (p.2 i))).det := by
    refine Finset.sum_nbij'
      (fun f => (Finset.univ.image f,
        if hf : Function.Injective f then invFun f hf else 1))
      (fun p i => edgeFun p.1 (p.2 i)) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true]
      exact (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
    · intro p hp
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true] at hp
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (edgeFun_injective hp).comp p.2.injective
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      funext k
      have hS : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
      simp only [dif_pos hf, invFun, edgeFun, dif_pos hS, Equiv.ofBijective_apply,
        Equiv.symm_apply_apply]
    · intro p hp
      rcases p with ⟨S, φ⟩
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true] at hp
      let f : Fin m → E := fun i => edgeFun S (φ i)
      have hinj : Function.Injective f := (edgeFun_injective hp).comp φ.injective
      have himg : Finset.univ.image f = S := by
        calc Finset.univ.image f
            = (Finset.univ.image φ).image (edgeFun S) := by rw [Finset.image_image]; rfl
          _ = Finset.univ.image (edgeFun S) := by
              rw [Finset.image_univ_of_surjective φ.surjective]
          _ = S := image_edgeFun_eq hp
      refine Prod.ext himg ?_
      rw [dif_pos hinj]
      apply Equiv.ext
      intro k
      apply edgeFun_injective hp
      have hS' : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin m)
      calc edgeFun S (invFun f hinj k)
          = edgeFun (Finset.univ.image f) (invFun f hinj k) := by rw [himg]
        _ = f k := by
            simp only [invFun, edgeFun, dif_pos hS', Equiv.ofBijective_apply,
              Equiv.symm_apply_apply]
        _ = edgeFun S (φ k) := rfl
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hS : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
      have hfun : ∀ i, edgeFun (Finset.univ.image f)
          ((if hf' : Function.Injective f then invFun f hf' else 1) i) = f i := by
        intro k
        simp only [dif_pos hf, invFun, edgeFun, dif_pos hS, Equiv.ofBijective_apply,
          Equiv.symm_apply_apply]
      dsimp only
      simp_rw [hfun]
  rw [hbij]
  simp only [t, Finset.sum_product]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
  have hsub : ∀ φ : Equiv.Perm (Fin m),
      (B.submatrix id (fun i => edgeFun S (φ i))).det =
        (((Equiv.Perm.sign φ : ℤ) : ℤ)) * (B.submatrix id (edgeFun S)).det := by
    intro φ
    have heq : B.submatrix id (fun i => edgeFun S (φ i)) =
        (B.submatrix id (edgeFun S)).submatrix id φ := rfl
    rw [heq, Matrix.det_permute', Int.cast_id]
  simp_rw [hsub]
  calc ∑ φ : Equiv.Perm (Fin m),
          (∏ i : Fin m, B i (edgeFun S (φ i))) *
            ((((Equiv.Perm.sign φ : ℤ) : ℤ)) * (B.submatrix id (edgeFun S)).det)
      = (∑ φ : Equiv.Perm (Fin m),
            (((Equiv.Perm.sign φ : ℤ) : ℤ)) * ∏ i : Fin m, (B.submatrix id (edgeFun S)) i (φ i)) *
          (B.submatrix id (edgeFun S)).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp only [Matrix.submatrix_apply, id_eq]
        ring
    _ = ((B.submatrix id (edgeFun S))ᵀ).det * (B.submatrix id (edgeFun S)).det := by
        congr 1
        rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp [Matrix.transpose_apply]
    _ = (B.submatrix id (edgeFun S)).det ^ 2 := by
        rw [Matrix.det_transpose, sq]

/-- If `S` has size `m` and is not a spanning tree of `C_{m+1}^3`, its minor vanishes. -/
lemma det_sub_eq_zero_of_not_isSpanningTree {m : ℕ}
    {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m)
    (hnot : ¬ IsSpanningTree (m + 1) S) :
    (((incMat m).submatrix Fin.succ id).submatrix id (edgeFun S)).det = 0 := by
  let G := inducedGraph (m + 1) S
  by_cases hconn : G.Connected
  · exfalso
    apply hnot
    have hle : m + 1 ≤ Nat.card G.edgeSet + 1 := by
      simpa using hconn.card_vert_le_card_edgeSet_add_one
    have hmle : m ≤ Nat.card G.edgeSet := Nat.le_of_add_le_add_right hle
    classical
    let Efin : Finset (Sym2 (Fin (m + 1))) :=
      (S.image (edgePair (m + 1))).filter (fun p => ¬ p.IsDiag)
    have hEfin : (Efin : Set (Sym2 (Fin (m + 1)))) = G.edgeSet := by
      ext p
      simp only [Efin, G, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_image, Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
    have hcard_eq : Nat.card G.edgeSet = Efin.card := by
      rw [← hEfin, Nat.card_eq_fintype_card]
      exact Fintype.card_coe Efin
    have hcard_le1 : Efin.card ≤ (S.image (edgePair (m + 1))).card :=
      Finset.card_filter_le _ _
    have hcard_le2 : (S.image (edgePair (m + 1))).card ≤ S.card :=
      Finset.card_image_le
    have hE_m : Efin.card = m := by omega
    have hnodup : (S.image (edgePair (m + 1))).card = S.card := by omega
    have hinj : Set.InjOn (edgePair (m + 1)) (S : Set (Fin (m + 1) × Fin 3)) :=
      Finset.card_image_iff.mp hnodup
    have hnodiag : ∀ e ∈ S, (edgeEndpoints (m + 1) e).1 ≠ (edgeEndpoints (m + 1) e).2 := by
      intro e he
      have hmem : edgePair (m + 1) e ∈ S.image (edgePair (m + 1)) :=
        Finset.mem_image_of_mem _ he
      have hfilt : Efin = S.image (edgePair (m + 1)) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hmem' : edgePair (m + 1) e ∈ Efin := hfilt ▸ hmem
      have hne : ¬ (edgePair (m + 1) e).IsDiag := (Finset.mem_filter.mp hmem').2
      simpa [edgePair, Sym2.mk_isDiag_iff] using hne
    have htree : G.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      exact ⟨hconn, by rw [hcard_eq, hE_m, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
    exact ⟨hnodiag, hinj, htree⟩
  · let c : Fin (m + 1) → ℤ := by
      classical
      exact fun v => if G.Reachable 0 v then 0 else 1
    have hnw : ∃ w : Fin (m + 1), ¬ G.Reachable 0 w := by
      by_contra hall
      push Not at hall
      apply hconn
      exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
    rcases hnw with ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h0
      subst h0
      exact hw (SimpleGraph.Reachable.refl 0)
    let c' : Fin m → ℤ := fun i => c (Fin.succ i)
    have hc'_ne : c' ≠ 0 := by
      intro hc0
      let i : Fin m := w.pred hw0
      have hi : Fin.succ i = w := Fin.succ_pred w hw0
      have hci : c' i = 0 := congrFun hc0 i
      dsimp [c'] at hci
      rw [hi] at hci
      dsimp [c] at hci
      rw [if_neg hw] at hci
      omega
    have hvec : Matrix.vecMul c' (((incMat m).submatrix Fin.succ id).submatrix id (edgeFun S)) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      let e := edgeFun S j
      have heS : e ∈ S := edgeFun_mem hS j
      let p := edgeEndpoints (m + 1) e
      have hfull : (∑ v : Fin (m + 1), c v * incMat m v e) = c p.1 - c p.2 := by
        calc ∑ v : Fin (m + 1), c v * incMat m v e
            = ∑ v : Fin (m + 1),
                ((if v = p.1 then c v else 0) - (if v = p.2 then c v else 0)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [incMat]
              split_ifs <;> ring
          _ = (∑ v : Fin (m + 1), if v = p.1 then c v else 0) -
                (∑ v : Fin (m + 1), if v = p.2 then c v else 0) := by
              rw [Finset.sum_sub_distrib]
          _ = c p.1 - c p.2 := by simp
      have hc0 : c 0 = 0 := by
        dsimp [c]
        rw [if_pos (SimpleGraph.Reachable.refl 0)]
      have hsucc : (∑ i : Fin m, c' i * incMat m (Fin.succ i) e) =
          ∑ v : Fin (m + 1), c v * incMat m v e := by
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add]
      rw [hsucc, hfull]
      by_cases hp : p.1 = p.2
      · simp [hp]
      · have hadj : G.Adj p.1 p.2 := by
          dsimp [G, inducedGraph]
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨e, heS, rfl⟩, hp⟩
        have hreach : G.Reachable 0 p.1 ↔ G.Reachable 0 p.2 :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        dsimp [c]
        split_ifs with h1 h2 h2
        · ring
        · exact absurd (hreach.mp h1) h2
        · exact absurd (hreach.mpr h2) h1
        · ring
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨c', hc'_ne, hvec⟩

/-- Leaf-elimination determinant lemma: the rooted incidence matrix of any finite tree has `det ^ 2 = 1`. -/
lemma det_sq_eq_one_of_isTree :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = k + 1 →
      ∀ (r : V) (T : SimpleGraph V), T.IsTree →
      ∀ (rIdx : Fin k ≃ {v : V // v ≠ r})
        (eIdx : Fin k ≃ T.edgeSet)
        (orient : T.edgeSet → V × V),
      (∀ e : T.edgeSet, s((orient e).1, (orient e).2) = (e : Sym2 V)) →
      (Matrix.of (fun i j : Fin k =>
        (if (rIdx i : V) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
          (if (rIdx i : V) = (orient (eIdx j)).2 then 1 else 0))).det ^ 2 = 1
  | 0, V, _, _, _, _, _, _, _, _, _, _ => by
      simp
  | k + 1, V, _, _, hV, r, T, hT, rIdx, eIdx, orient, horient => by
      classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rcases hT.exists_ne_and_degree_eq_one with ⟨u, v, huv, hdu, hdv⟩
      obtain ⟨w, hw_ne, hdw⟩ : ∃ w : V, w ≠ r ∧ T.degree w = 1 :=
        if hur : u = r then ⟨v, hur ▸ huv.symm, hdv⟩ else ⟨u, hur, hdu⟩
      have hcard_nb : (T.neighborFinset w).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdw]
      rcases Finset.card_eq_one.mp hcard_nb with ⟨w', hnw⟩
      have hadj_ww' : T.Adj w w' := by
        rw [← SimpleGraph.mem_neighborFinset, hnw]
        exact Finset.mem_singleton_self w'
      have hne_ww' : w ≠ w' := hadj_ww'.ne
      let e0 : T.edgeSet := ⟨s(w, w'), (T.mem_edgeSet).mpr hadj_ww'⟩
      have he_unique : ∀ e : T.edgeSet, w ∈ (e : Sym2 V) → e = e0 := by
        intro e hw_mem
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := (T.mem_edgeSet).mp hp
          simp only [Sym2.mem_iff] at hw_mem
          apply Subtype.ext
          rcases hw_mem with rfl | rfl
          · have hb : b = w' := by
              have : b ∈ T.neighborFinset w := (T.mem_neighborFinset w b).mpr hab
              rw [hnw, Finset.mem_singleton] at this
              exact this
            subst hb
            rfl
          · have ha : a = w' := by
              have : a ∈ T.neighborFinset w := (T.mem_neighborFinset w a).mpr hab.symm
              rw [hnw, Finset.mem_singleton] at this
              exact this
            subst ha
            exact Sym2.eq_swap
      let i0 : Fin (k + 1) := rIdx.symm ⟨w, hw_ne⟩
      let j0 : Fin (k + 1) := eIdx.symm e0
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j =>
        (if (rIdx i : V) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
          (if (rIdx i : V) = (orient (eIdx j)).2 then 1 else 0)
      let σr : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i0
      let σc : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j0
      let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := M.submatrix σr σc
      have hdet_sq : M'.det ^ 2 = M.det ^ 2 := by
        have h1 : (M.submatrix σr id).det ^ 2 = M.det ^ 2 := by
          rw [← Matrix.det_transpose (M.submatrix σr id)]
          have ht : (M.submatrix σr id)ᵀ = Mᵀ.submatrix id σr := rfl
          rw [ht, Matrix.det_permute', Matrix.det_transpose, mul_pow]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h | h <;> simp [h]
        have h2 : M'.det ^ 2 = (M.submatrix σr id).det ^ 2 := by
          have hm : M' = (M.submatrix σr id).submatrix id σc := rfl
          rw [hm, Matrix.det_permute', mul_pow]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h | h <;> simp [h]
        exact h2.trans h1
      have hrow0 : ∀ j : Fin k, M' 0 (Fin.succ j) = 0 := by
        intro j
        have hj_ne : σc (Fin.succ j) ≠ j0 := by
          intro h
          have : Fin.succ j = 0 := σc.injective (by simp [σc, h])
          exact Fin.succ_ne_zero j this
        have he_ne : eIdx (σc (Fin.succ j)) ≠ e0 :=
          fun h => hj_ne (eIdx.symm_apply_eq.mpr h.symm).symm
        have hw_nmem : w ∉ ((eIdx (σc (Fin.succ j)) : T.edgeSet) : Sym2 V) :=
          fun hmem => he_ne (he_unique _ hmem)
        rw [← horient (eIdx (σc (Fin.succ j)))] at hw_nmem
        simp only [Sym2.mem_iff, not_or] at hw_nmem
        have hr0 : (rIdx (σr 0) : V) = w := by simp [σr, i0]
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hr0]
        rw [if_neg hw_nmem.1, if_neg hw_nmem.2, sub_zero]
      have h00_sq : M' 0 0 ^ 2 = 1 := by
        have hr0 : (rIdx (σr 0) : V) = w := by simp [σr, i0]
        have hc0 : eIdx (σc 0) = e0 := by simp [σc, j0]
        have hpair : s((orient e0).1, (orient e0).2) = s(w, w') := horient e0
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hr0, hc0]
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1.symm, if_neg (fun h => hne_ww' (h.trans h2))]
          norm_num
        · rw [if_neg (fun h => hne_ww' (h.trans h1)), if_pos h2.symm]
          norm_num
      have hlap : M'.det = M' 0 0 * (M'.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_row_zero M']
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin k,
            (-1) ^ (Fin.succ j : ℕ) * M' 0 (Fin.succ j) *
              (M'.submatrix Fin.succ (Fin.succ j).succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hrow0 j, mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      let V' := {x : V // x ≠ w}
      let T' : SimpleGraph V' := T.induce {w}ᶜ
      have hV' : Fintype.card V' = k + 1 := by
        have := Fintype.card_subtype_compl (fun x : V => x = w)
        simp only [Fintype.card_unique] at this
        have hcard' : Fintype.card V' = Fintype.card V - 1 := by
          simp [V', ne_eq] at this ⊢
        omega
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdw, hT.isAcyclic.induce _⟩
      let r' : V' := ⟨r, hw_ne.symm⟩
      let rIdx'fun : Fin k → {x : V' // x ≠ r'} := fun i =>
        let vi := rIdx (σr (Fin.succ i))
        have hvi_w : (vi : V) ≠ w := by
          intro hvw
          have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
          exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub]))
        ⟨⟨vi.1, hvi_w⟩, fun hvr => vi.2 (congrArg Subtype.val hvr)⟩
      have hrIdx'_inj : Function.Injective rIdx'fun := by
        intro a b hab
        have := congrArg (fun x => x.1.1) hab
        exact Fin.succ_injective _ (σr.injective (rIdx.injective (Subtype.ext this)))
      have hcard_r' : Fintype.card {x : V' // x ≠ r'} = k := by
        have := Fintype.card_subtype_compl (fun x : V' => x = r')
        simp only [Fintype.card_unique] at this
        have h1 : Fintype.card {x : V' // x ≠ r'} = Fintype.card V' - 1 := by
          simp [ne_eq] at this ⊢
        omega
      let rIdx' : Fin k ≃ {x : V' // x ≠ r'} :=
        Equiv.ofBijective rIdx'fun
          ((Fintype.bijective_iff_injective_and_card rIdx'fun).mpr ⟨hrIdx'_inj, by rw [Fintype.card_fin, hcard_r']⟩)
      have he_sub : ∀ j : Fin k,
          (orient (eIdx (σc (Fin.succ j)))).1 ≠ w ∧
          (orient (eIdx (σc (Fin.succ j)))).2 ≠ w := by
        intro j
        have hj_ne : σc (Fin.succ j) ≠ j0 := by
          intro h
          exact Fin.succ_ne_zero j (σc.injective (by simp [σc, h]))
        have he_ne : eIdx (σc (Fin.succ j)) ≠ e0 :=
          fun h => hj_ne (eIdx.symm_apply_eq.mpr h.symm).symm
        have hw_nmem : w ∉ ((eIdx (σc (Fin.succ j)) : T.edgeSet) : Sym2 V) :=
          fun hmem => he_ne (he_unique _ hmem)
        rw [← horient (eIdx (σc (Fin.succ j)))] at hw_nmem
        simpa [Sym2.mem_iff, not_or, eq_comm] using hw_nmem
      let eIdx'fun : Fin k → T'.edgeSet := fun j =>
        let ej := eIdx (σc (Fin.succ j))
        let p := orient ej
        let hp := he_sub j
        have hadj_p : T.Adj p.1 p.2 := by
          rw [← T.mem_edgeSet]
          dsimp [p]
          rw [horient ej]
          exact ej.2
        ⟨s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), (T'.mem_edgeSet).mpr hadj_p⟩
      have heIdx'_inj : Function.Injective eIdx'fun := by
        intro a b hab
        have hsym : s((orient (eIdx (σc (Fin.succ a)))).1, (orient (eIdx (σc (Fin.succ a)))).2) =
            s((orient (eIdx (σc (Fin.succ b)))).1, (orient (eIdx (σc (Fin.succ b)))).2) := by
          have := congrArg (fun (e : T'.edgeSet) => (e : Sym2 V').map Subtype.val) hab
          simpa [eIdx'fun, Sym2.map_mk] using this
        rw [horient, horient] at hsym
        exact Fin.succ_injective _ (σc.injective (eIdx.injective (Subtype.ext hsym)))
      have hcard_e' : Fintype.card T'.edgeSet = k := by
        have ht'card : Nat.card T'.edgeSet + 1 = Nat.card V' :=
          (SimpleGraph.isTree_iff_connected_and_card).mp hT' |>.2
        have hV'_nat : Nat.card V' = k + 1 := by
          rw [Nat.card_eq_fintype_card, hV']
        rw [← Nat.card_eq_fintype_card]
        omega
      let eIdx' : Fin k ≃ T'.edgeSet :=
        Equiv.ofBijective eIdx'fun
          ((Fintype.bijective_iff_injective_and_card eIdx'fun).mpr ⟨heIdx'_inj, by rw [Fintype.card_fin, hcard_e']⟩)
      let orient' : T'.edgeSet → V' × V' := fun e =>
        let j := eIdx'.symm e
        let p := orient (eIdx (σc (Fin.succ j)))
        let hp := he_sub j
        (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      have horient' : ∀ e : T'.edgeSet, s((orient' e).1, (orient' e).2) = (e : Sym2 V') := by
        intro e
        have heq : e = eIdx' (eIdx'.symm e) := (eIdx'.apply_symm_apply e).symm
        conv_rhs => rw [heq]
        rfl
      have hsub_eq : M'.submatrix Fin.succ Fin.succ =
          Matrix.of (fun i j : Fin k =>
            (if (rIdx' i : V') = (orient' (eIdx' j)).1 then (1 : ℤ) else 0) -
              (if (rIdx' i : V') = (orient' (eIdx' j)).2 then 1 else 0)) := by
        ext i j
        have hor' : orient' (eIdx' j) =
            (⟨(orient (eIdx (σc (Fin.succ j)))).1, (he_sub j).1⟩,
             ⟨(orient (eIdx (σc (Fin.succ j)))).2, (he_sub j).2⟩) := by
          simp [orient']
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hor', rIdx',
          Equiv.ofBijective_apply, rIdx'fun]
        congr 1
        · by_cases h : (rIdx (σr (Fin.succ i)) : V) = (orient (eIdx (σc (Fin.succ j)))).1
          · simp [h]
          · have h' : (⟨(rIdx (σr (Fin.succ i)) : V), (by
                intro hvw
                have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
                exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub])))⟩ : V') ≠
                ⟨(orient (eIdx (σc (Fin.succ j)))).1, (he_sub j).1⟩ :=
              fun heq => h (congrArg Subtype.val heq)
            simp [h, h']
        · by_cases h : (rIdx (σr (Fin.succ i)) : V) = (orient (eIdx (σc (Fin.succ j)))).2
          · simp [h]
          · have h' : (⟨(rIdx (σr (Fin.succ i)) : V), (by
                intro hvw
                have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
                exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub])))⟩ : V') ≠
                ⟨(orient (eIdx (σc (Fin.succ j)))).2, (he_sub j).2⟩ :=
              fun heq => h (congrArg Subtype.val heq)
            simp [h, h']
      have hIH := det_sq_eq_one_of_isTree k hV' r' T' hT' rIdx' eIdx' orient' horient'
      rw [← hsub_eq] at hIH
      rw [← hdet_sq, hlap, mul_pow, h00_sq, hIH, one_mul]

/-- Matrix-Tree theorem for `C_{m+1}^3`: `a (m + 1) = (laplacian m).submatrix Fin.succ Fin.succ |>.det`. -/
lemma a_succ_eq_cofactor (m : ℕ) :
    (a (m + 1) : ℤ) = ((laplacian m).submatrix Fin.succ Fin.succ).det := by
  classical
  let B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ := (incMat m).submatrix Fin.succ id
  have hsub : (laplacian m).submatrix Fin.succ Fin.succ = B * Bᵀ := by
    ext i j
    simp [laplacian, B, Matrix.mul_apply]
  rw [hsub, det_mul_transpose_eq_sum]
  let P := (Finset.univ : Finset (Fin (m + 1) × Fin 3)).powersetCard m
  let Q := Finset.univ.filter (fun S : Finset (Fin (m + 1) × Fin 3) => IsSpanningTree (m + 1) S)
  have hQ_sub_P : Q ⊆ P := by
    intro S hSQ
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rcases hSQ with ⟨hnoloop, hinj, htree⟩
    have hcard_t : Nat.card (inducedGraph (m + 1) S).edgeSet + 1 = Nat.card (Fin (m + 1)) :=
      (SimpleGraph.isTree_iff_connected_and_card).mp htree |>.2
    let Efin := S.image (edgePair (m + 1))
    have hEfin : (Efin : Set (Sym2 (Fin (m + 1)))) = (inducedGraph (m + 1) S).edgeSet := by
      ext p
      simp only [Efin, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Finset.mem_coe,
        Finset.mem_image, Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨⟨e, he, rfl⟩, ?_⟩
        simpa [edgePair, Sym2.mk_isDiag_iff] using hnoloop e he
      · rintro ⟨⟨e, he, rfl⟩, _⟩
        exact ⟨e, he, rfl⟩
    have hcard_E : Efin.card = m := by
      have : Nat.card (inducedGraph (m + 1) S).edgeSet = Efin.card := by
        rw [← hEfin, Nat.card_eq_fintype_card]
        exact Fintype.card_coe Efin
      rw [this, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_t
      omega
    exact (Finset.card_image_of_injOn hinj).symm.trans hcard_E
  have hsum : ∑ S ∈ P, (B.submatrix id (edgeFun S)).det ^ 2 =
      ∑ S ∈ Q, (B.submatrix id (edgeFun S)).det ^ 2 := by
    rw [← Finset.sum_subset hQ_sub_P]
    intro S hSP hSnQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSP
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSnQ
    rw [det_sub_eq_zero_of_not_isSpanningTree hSP hSnQ]
    norm_num
  rw [hsum]
  have hone : ∀ S ∈ Q, (B.submatrix id (edgeFun S)).det ^ 2 = 1 := by
    intro S hSQ
    have hSP : S ∈ P := hQ_sub_P hSQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSP
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSQ
    rcases hSQ with ⟨hnoloop, hinj, htree⟩
    let T := inducedGraph (m + 1) S
    let rIdx : Fin m ≃ {v : Fin (m + 1) // v ≠ 0} :=
      { toFun := fun i => ⟨Fin.succ i, Fin.succ_ne_zero i⟩
        invFun := fun v => v.1.pred v.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun v => Subtype.ext (Fin.succ_pred v.1 v.2) }
    let eIdx_fun : Fin m → T.edgeSet := fun j =>
      ⟨edgePair (m + 1) (edgeFun S j), by
        simp only [T, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_image, Sym2.mem_diagSet]
        refine ⟨⟨edgeFun S j, edgeFun_mem hSP j, rfl⟩, ?_⟩
        simpa [edgePair, Sym2.mk_isDiag_iff] using hnoloop _ (edgeFun_mem hSP j)⟩
    have heIdx_inj : Function.Injective eIdx_fun := by
      intro i j hij
      have := congrArg Subtype.val hij
      exact edgeFun_injective hSP (hinj (edgeFun_mem hSP i) (edgeFun_mem hSP j) this)
    have hcard_e : Fintype.card T.edgeSet = m := by
      have htcard : Nat.card T.edgeSet + 1 = Nat.card (Fin (m + 1)) :=
        (SimpleGraph.isTree_iff_connected_and_card).mp htree |>.2
      have hfin_nat : Nat.card (Fin (m + 1)) = m + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega
    let eIdx : Fin m ≃ T.edgeSet :=
      Equiv.ofBijective eIdx_fun
        ((Fintype.bijective_iff_injective_and_card eIdx_fun).mpr
          ⟨heIdx_inj, by rw [Fintype.card_fin, hcard_e]⟩)
    let orient : T.edgeSet → Fin (m + 1) × Fin (m + 1) := fun e =>
      edgeEndpoints (m + 1) (edgeFun S (eIdx.symm e))
    have horient : ∀ e : T.edgeSet, s((orient e).1, (orient e).2) = (e : Sym2 (Fin (m + 1))) := by
      intro e
      have heq : e = eIdx (eIdx.symm e) := (eIdx.apply_symm_apply e).symm
      conv_rhs => rw [heq]
      rfl
    have hmeq : B.submatrix id (edgeFun S) =
        Matrix.of (fun i j : Fin m =>
          (if (rIdx i : Fin (m + 1)) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
            (if (rIdx i : Fin (m + 1)) = (orient (eIdx j)).2 then 1 else 0)) := by
      ext i j
      simp [B, incMat, orient, rIdx, Matrix.submatrix_apply]
    rw [hmeq]
    exact det_sq_eq_one_of_isTree m (Fintype.card_fin (m + 1)) 0 T htree rIdx eIdx orient horient
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1

/-! ## Part 2: DFT Diagonalization and Block Determinant Identity -/

noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((m : ℂ) + 1))

noncomputable def mu (m : ℕ) (k : Fin (m + 1)) : ℂ :=
  (zeta m) ^ k.val + ((zeta m) ^ k.val)⁻¹

def Jmat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun _ _ => 1

lemma zeta_pow_succ (m : ℕ) : (zeta m) ^ (m + 1) = 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  have harg : ((m + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ((m : ℂ) + 1)) =
      2 * ↑Real.pi * Complex.I := by
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    field_simp [hm]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma zeta_ne_zero (m : ℕ) : zeta m ≠ 0 :=
  Complex.exp_ne_zero _

lemma zeta_zpow_ne_one {m : ℕ} {k : ℤ} (hk1 : 0 < k) (hk2 : k < m + 1) :
    (zeta m) ^ k ≠ 1 := by
  rw [zeta, ← Complex.exp_int_mul]
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨z, hz⟩
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hz' : (k : ℂ) / ((m : ℂ) + 1) = z := by
    have hmul : ((k : ℂ) / ((m : ℂ) + 1)) * (2 * ↑Real.pi * Complex.I) =
        (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      calc ((k : ℂ) / ((m : ℂ) + 1)) * (2 * ↑Real.pi * Complex.I)
          = (k : ℂ) * (2 * ↑Real.pi * Complex.I / ((m : ℂ) + 1)) := by ring
        _ = (z : ℂ) * (2 * ↑Real.pi * Complex.I) := hz
    exact mul_right_cancel₀ h2pi hmul
  have hz'' : (k : ℂ) = (z : ℂ) * ((m : ℂ) + 1) := (div_eq_iff hm).mp hz'
  have hz_int : k = z * (m + 1 : ℤ) := by exact_mod_cast hz''
  have h1 : 0 < z := by nlinarith
  nlinarith

/-- Uniform eigenvector identity for the Laplacian `L = incMat m * (incMat m)ᵀ` across all `m : ℕ`. -/
lemma laplacian_mulVec_zeta (m : ℕ) (k : Fin (m + 1)) (u : Fin (m + 1)) :
    (((laplacian m).map Int.cast : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ
        (fun j : Fin (m + 1) => (zeta m) ^ (k.val * j.val))) u =
      (2 - mu m k) * (mu m k ^ 2 + 3 * mu m k + 4) * (zeta m) ^ (k.val * u.val) := by
  let f : Fin (m + 1) → ℂ := fun j => (zeta m) ^ (k.val * j.val)
  let ω := (zeta m) ^ k.val
  have hω_pow : ω ^ (m + 1) = 1 := by
    dsimp [ω]
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_succ, one_pow]
  have hf_val : ∀ v : Fin (m + 1), f v = ω ^ v.val := fun v => by simp [f, ω, pow_mul]
  have hmul : (((laplacian m).map Int.cast : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *ᵥ f) u =
      ∑ e : Fin (m + 1) × Fin 3,
        ((incMat m u e : ℂ) * (f (edgeEndpoints (m + 1) e).1 - f (edgeEndpoints (m + 1) e).2)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, laplacian, Matrix.mul_apply,
      Matrix.transpose_apply]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hinner : ∑ x : Fin (m + 1), (incMat m x e : ℂ) * f x =
        f (edgeEndpoints (m + 1) e).1 - f (edgeEndpoints (m + 1) e).2 := by
      calc ∑ x : Fin (m + 1), (incMat m x e : ℂ) * f x
          = ∑ x : Fin (m + 1),
              ((if x = (edgeEndpoints (m + 1) e).1 then f x else 0) -
               (if x = (edgeEndpoints (m + 1) e).2 then f x else 0)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [incMat]
            push_cast
            split_ifs <;> ring
        _ = f (edgeEndpoints (m + 1) e).1 - f (edgeEndpoints (m + 1) e).2 := by
            rw [Finset.sum_sub_distrib]
            simp
    calc ∑ x : Fin (m + 1), (incMat m u e : ℂ) * (incMat m x e : ℂ) * f x
        = (incMat m u e : ℂ) * ∑ x : Fin (m + 1), (incMat m x e : ℂ) * f x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (incMat m u e : ℂ) * (f (edgeEndpoints (m + 1) e).1 - f (edgeEndpoints (m + 1) e).2) := by
          rw [hinner]
  rw [hmul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hterm : ∀ d : Fin 3,
      (∑ v : Fin (m + 1),
        (incMat m u (v, d) : ℂ) *
          (f (edgeEndpoints (m + 1) (v, d)).1 - f (edgeEndpoints (m + 1) (v, d)).2)) =
        (2 - ω ^ (d.val + 1) - (ω ^ (d.val + 1))⁻¹) * f u := by
    intro d
    let shift : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun v => ⟨(v.val + d.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
        invFun := fun y =>
          ⟨(y.val + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1), Nat.mod_lt _ (by omega)⟩
        left_inv := fun v => by
          ext
          dsimp
          have hlt : (d.val + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
          have hsub : (d.val + 1 + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1) = 0 := by
            rw [Nat.add_mod, Nat.add_mod_mod]
            have : (d.val + 1) % (m + 1) + (m + 1 - (d.val + 1) % (m + 1)) = m + 1 := by omega
            rw [this, Nat.mod_self]
          calc ((v.val + d.val + 1) % (m + 1) + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1)
              = (v.val + d.val + 1 + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1) :=
                Nat.mod_add_mod _ _ _
            _ = (v.val + (d.val + 1 + (m + 1 - (d.val + 1) % (m + 1)))) % (m + 1) := by
                ring_nf
            _ = (v.val + (d.val + 1 + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1)) % (m + 1) :=
                (Nat.add_mod_mod _ _ _).symm
            _ = v.val % (m + 1) := by rw [hsub, add_zero]
            _ = v.val := Nat.mod_eq_of_lt v.isLt
        right_inv := fun y => by
          ext
          dsimp
          have hlt : (d.val + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
          have hsub : (m + 1 - (d.val + 1) % (m + 1) + (d.val + 1)) % (m + 1) = 0 := by
            rw [Nat.add_mod, Nat.mod_add_mod]
            have : m + 1 - (d.val + 1) % (m + 1) + (d.val + 1) % (m + 1) = m + 1 := by omega
            rw [this, Nat.mod_self]
          calc ((y.val + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1) + d.val + 1) % (m + 1)
              = ((y.val + (m + 1 - (d.val + 1) % (m + 1))) % (m + 1) + (d.val + 1)) % (m + 1) := by
                ring_nf
            _ = (y.val + (m + 1 - (d.val + 1) % (m + 1)) + (d.val + 1)) % (m + 1) :=
                Nat.mod_add_mod _ _ _
            _ = (y.val + (m + 1 - (d.val + 1) % (m + 1) + (d.val + 1))) % (m + 1) := by
                ring_nf
            _ = (y.val + (m + 1 - (d.val + 1) % (m + 1) + (d.val + 1)) % (m + 1)) % (m + 1) :=
                (Nat.add_mod_mod _ _ _).symm
            _ = y.val % (m + 1) := by rw [hsub, add_zero]
            _ = y.val := Nat.mod_eq_of_lt y.isLt }
    have hend : ∀ v : Fin (m + 1), edgeEndpoints (m + 1) (v, d) = (v, shift v) := fun _ => rfl
    have hsplit : (∑ v : Fin (m + 1), (incMat m u (v, d) : ℂ) * (f v - f (shift v))) =
        (f u - f (shift u)) - (f (shift.symm u) - f u) := by
      calc ∑ v : Fin (m + 1), (incMat m u (v, d) : ℂ) * (f v - f (shift v))
          = ∑ v : Fin (m + 1),
              ((if u = v then f v - f (shift v) else 0) -
               (if u = shift v then f v - f (shift v) else 0)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [incMat, hend]
            push_cast
            split_ifs <;> ring
        _ = (∑ v : Fin (m + 1), if u = v then f v - f (shift v) else 0) -
              (∑ v : Fin (m + 1), if u = shift v then f v - f (shift v) else 0) := by
            rw [Finset.sum_sub_distrib]
        _ = (f u - f (shift u)) -
              (∑ v : Fin (m + 1), if v = shift.symm u then f v - f (shift v) else 0) := by
            congr 1
            · rw [Finset.sum_ite_eq]
              simp
            · refine Finset.sum_congr rfl fun v _ => ?_
              have : (u = shift v) ↔ (v = shift.symm u) := by
                constructor <;> intro h
                · rw [h, shift.symm_apply_apply]
                · rw [h, shift.apply_symm_apply]
              simp [this]
        _ = (f u - f (shift u)) - (f (shift.symm u) - f u) := by
            simp
    have hshift_f : f (shift u) = ω ^ (d.val + 1) * f u := by
      rw [hf_val, hf_val]
      have hdiv : (u.val + d.val + 1) = (m + 1) * ((u.val + d.val + 1) / (m + 1)) +
          (u.val + d.val + 1) % (m + 1) := (Nat.div_add_mod _ _).symm
      have hmod_val : (u.val + d.val + 1) % (m + 1) = (shift u).val := rfl
      calc ω ^ (shift u).val
          = (ω ^ (m + 1)) ^ ((u.val + d.val + 1) / (m + 1)) * ω ^ (shift u).val := by
            rw [hω_pow, one_pow, one_mul]
        _ = ω ^ ((m + 1) * ((u.val + d.val + 1) / (m + 1)) + (u.val + d.val + 1) % (m + 1)) := by
            rw [← hmod_val, ← pow_mul, ← pow_add]
        _ = ω ^ (u.val + d.val + 1) := by rw [← hdiv]
        _ = ω ^ (d.val + 1) * ω ^ u.val := by rw [Nat.add_assoc, pow_add, mul_comm]
    have hsymm_f : ω ^ (d.val + 1) * f (shift.symm u) = f u := by
      have hu : shift (shift.symm u) = u := shift.apply_symm_apply u
      have hdiv : ((shift.symm u).val + d.val + 1) =
          (m + 1) * (((shift.symm u).val + d.val + 1) / (m + 1)) +
          ((shift.symm u).val + d.val + 1) % (m + 1) := (Nat.div_add_mod _ _).symm
      have hmod_val : ((shift.symm u).val + d.val + 1) % (m + 1) = (shift (shift.symm u)).val := rfl
      calc ω ^ (d.val + 1) * f (shift.symm u)
          = ω ^ ((shift.symm u).val + (d.val + 1)) := by
            rw [hf_val, mul_comm, ← pow_add]
        _ = ω ^ ((shift.symm u).val + d.val + 1) := by rw [Nat.add_assoc]
        _ = (ω ^ (m + 1)) ^ (((shift.symm u).val + d.val + 1) / (m + 1)) *
              ω ^ (shift (shift.symm u)).val := by
            conv_lhs => rw [hdiv, pow_add, pow_mul, hmod_val]
        _ = ω ^ u.val := by rw [hω_pow, one_pow, one_mul, hu]
        _ = f u := (hf_val u).symm
    have hω_ne : ω ≠ 0 := pow_ne_zero _ (zeta_ne_zero m)
    have hinv_f : f (shift.symm u) = (ω ^ (d.val + 1))⁻¹ * f u := by
      rw [← hsymm_f, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω_ne), one_mul]
    simp_rw [hend]
    rw [hsplit, hshift_f, hinv_f]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_three]
  have hω_ne : ω ≠ 0 := pow_ne_zero _ (zeta_ne_zero m)
  have hmu : mu m k = ω + ω⁻¹ := rfl
  rw [hmu]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
    pow_one, ← inv_pow ω 2, ← inv_pow ω 3]
  have hinv_cancel : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω_ne
  calc (2 - ω - ω⁻¹) * f u + (2 - ω ^ 2 - (ω⁻¹) ^ 2) * f u + (2 - ω ^ 3 - (ω⁻¹) ^ 3) * f u
      = (6 - (ω + ω⁻¹) - (ω ^ 2 + (ω⁻¹) ^ 2) - (ω ^ 3 + (ω⁻¹) ^ 3)) * f u := by ring
    _ = (6 - (ω + ω⁻¹) - ((ω + ω⁻¹) ^ 2 - 2 * (ω * ω⁻¹)) -
          ((ω + ω⁻¹) ^ 3 - 3 * (ω * ω⁻¹) * (ω + ω⁻¹))) * f u := by ring
    _ = (2 - (ω + ω⁻¹)) * ((ω + ω⁻¹) ^ 2 + 3 * (ω + ω⁻¹) + 4) * f u := by
        rw [hinv_cancel]; ring

lemma laplacian_add_J_det (m : ℕ) :
    ((laplacian m).map Int.cast + Jmat m).det =
      ((m : ℂ) + 1) *
        ∏ k : Fin m, (2 - mu m (Fin.succ k)) * (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4) := by
  let Lc : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (laplacian m).map Int.cast
  let F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun j k => (zeta m) ^ (k.val * j.val)
  let Fbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun k j => ((zeta m) ^ (k.val * j.val))⁻¹
  let d : Fin (m + 1) → ℂ := fun k =>
    if k = 0 then (m : ℂ) + 1
    else (2 - mu m k) * (mu m k ^ 2 + 3 * mu m k + 4)
  have hgeom : ∀ (ω : ℂ), ω ^ (m + 1) = 1 → ω ≠ 1 → ∑ j : Fin (m + 1), ω ^ j.val = 0 := by
    intro ω hpow hne
    have h1 : (ω - 1) * ∑ j : Fin (m + 1), ω ^ j.val = ω ^ (m + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j)]
      exact mul_geom_sum ω (m + 1)
    rw [hpow, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  have hJmul : ∀ k : Fin (m + 1), (Jmat m *ᵥ (fun j => F j k)) = fun _ => if k = 0 then (m : ℂ) + 1 else 0 := by
    intro k
    ext u
    simp only [Matrix.mulVec, dotProduct, Jmat, F, Matrix.of_apply, one_mul]
    by_cases hk : k = 0
    · subst hk
      simp [Finset.sum_const]
    · rw [if_neg hk]
      have hkpos : 0 < (k.val : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk))
      have hklt : (k.val : ℤ) < m + 1 := by exact_mod_cast k.isLt
      have hωne : (zeta m) ^ k.val ≠ 1 := by
        simpa using zeta_zpow_ne_one hkpos hklt
      have hωpow : ((zeta m) ^ k.val) ^ (m + 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_succ, one_pow]
      have hsum : ∑ j : Fin (m + 1), (zeta m) ^ (k.val * j.val) =
          ∑ j : Fin (m + 1), ((zeta m) ^ k.val) ^ j.val := by
        refine Finset.sum_congr rfl fun j _ => pow_mul (zeta m) k.val j.val
      rw [hsum]
      exact hgeom ((zeta m) ^ k.val) hωpow hωne
  have hdiag : (Lc + Jmat m) * F = F * Matrix.diagonal d := by
    ext u k
    calc ((Lc + Jmat m) * F) u k
        = ((Lc + Jmat m) *ᵥ (fun j => F j k)) u := rfl
      _ = (Lc *ᵥ (fun j => F j k)) u + (Jmat m *ᵥ (fun j => F j k)) u := by
          simp [Matrix.add_mulVec]
      _ = (2 - mu m k) * (mu m k ^ 2 + 3 * mu m k + 4) * F u k +
            (if k = 0 then (m : ℂ) + 1 else 0) := by
          have hFcol : (fun j : Fin (m + 1) => F j k) = fun j => (zeta m) ^ (k.val * j.val) := rfl
          rw [hFcol, laplacian_mulVec_zeta m k u, ← hFcol, hJmul k]
          rfl
      _ = F u k * d k := by
          by_cases hk : k = 0
          · subst hk
            have hmu0 : mu m 0 = 2 := by simp [mu]; norm_num
            simp [F, d, hmu0]
          · simp [d, hk, mul_comm]
      _ = (F * Matrix.diagonal d) u k := by simp [Matrix.mul_diagonal]
  have hFbarF : Fbar * F = ((m : ℂ) + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
    ext k₁ k₂
    rw [Matrix.mul_apply]
    simp only [Fbar, F, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hpow_z : ∀ j : Fin (m + 1),
        ((zeta m) ^ (k₁.val * j.val))⁻¹ * (zeta m) ^ (k₂.val * j.val) =
          ((zeta m) ^ ((k₂.val : ℤ) - k₁.val)) ^ j.val := by
      intro j
      rw [← zpow_natCast (zeta m) (k₁.val * j.val), ← zpow_natCast (zeta m) (k₂.val * j.val),
        ← _root_.zpow_neg, ← _root_.zpow_add₀ (zeta_ne_zero m),
        ← zpow_natCast ((zeta m) ^ ((k₂.val : ℤ) - k₁.val)) j.val, ← _root_.zpow_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow_z]
    by_cases hk : k₁ = k₂
    · subst hk
      simp [Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hk, mul_zero]
      let r : ℤ := (k₂.val : ℤ) - k₁.val
      have hrpow : ((zeta m) ^ r) ^ (m + 1) = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
          zeta_pow_succ, _root_.one_zpow]
      have hrne : (zeta m) ^ r ≠ 1 := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hrpos : 0 < r := sub_pos.mpr (Int.ofNat_lt.mpr hlt)
          have hrlt : r < m + 1 := by omega
          exact zeta_zpow_ne_one hrpos hrlt
        · have hnegpos : 0 < -r := by dsimp [r]; omega
          have hneglt : -r < m + 1 := by omega
          have hne_neg : (zeta m) ^ (-r) ≠ 1 := zeta_zpow_ne_one hnegpos hneglt
          intro heq
          apply hne_neg
          rw [_root_.zpow_neg, heq, inv_one]
      exact hgeom ((zeta m) ^ r) hrpow hrne
  have hFdet_ne : F.det ≠ 0 := by
    have hdet := congrArg Matrix.det hFbarF
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hdet
    intro h0
    rw [h0, mul_zero] at hdet
    have hm : ((m : ℂ) + 1) ^ (m + 1) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero m)
    exact hm hdet.symm
  have hmuldet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hmuldet
  have hcancel : (Lc + Jmat m).det = ∏ k : Fin (m + 1), d k := by
    apply mul_right_cancel₀ hFdet_ne
    rw [hmuldet, mul_comm]
  rw [hcancel, Fin.prod_univ_succ]
  simp [d, Fin.succ_ne_zero]

lemma laplacian_add_J_det_eq_sq_mul_cofactor (m : ℕ) :
    ((laplacian m).map Int.cast + Jmat m).det =
      ((m : ℂ) + 1) ^ 2 *
        (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast : Matrix (Fin m) (Fin m) ℂ).det := by
  let Lc : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (laplacian m).map Int.cast
  have hcol_sum : ∀ v : Fin (m + 1), ∑ u : Fin (m + 1), Lc u v = 0 := by
    intro v
    have he_sum : ∀ e : Fin (m + 1) × Fin 3, ∑ u : Fin (m + 1), (incMat m u e : ℂ) = 0 := by
      intro e
      simp only [incMat]
      push_cast
      rw [Finset.sum_sub_distrib]
      simp
    simp only [Lc, Matrix.map_apply, laplacian, Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    calc ∑ u : Fin (m + 1), (incMat m u e : ℂ) * (incMat m v e : ℂ)
        = (∑ u : Fin (m + 1), (incMat m u e : ℂ)) * (incMat m v e : ℂ) := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [he_sum e, zero_mul]
  have hrow_sum : ∀ u : Fin (m + 1), ∑ v : Fin (m + 1), Lc u v = 0 := by
    intro u
    have hsym : ∀ a b : Fin (m + 1), Lc a b = Lc b a := by
      intro a b
      simp only [Lc, Matrix.map_apply, laplacian, Matrix.mul_apply, Matrix.transpose_apply]
      push_cast
      refine Finset.sum_congr rfl fun e _ => mul_comm _ _
    simp_rw [hsym u]
    exact hcol_sum u
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j => if i = 0 ∨ i = j then 1 else 0
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j =>
    if i = j then 1 else if j = 0 then -(1 / ((m : ℂ) + 1)) else 0
  have hP_upper : P.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := Fin.ne_zero_of_lt hij
    have hij_ne : i ≠ j := ne_of_gt hij
    simp [P, hi0, hij_ne]
  have hS_lower : S.IsLowerTriangular := by
    intro i j hij
    have hj0 : j ≠ 0 := Fin.ne_zero_of_lt hij
    have hij_ne : i ≠ j := ne_of_lt hij
    simp [S, hj0, hij_ne]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hP_upper]
    simp [P]
  have hS_det : S.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular S hS_lower]
    simp [S]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := S * (P * (Lc + Jmat m) * Pᵀ)
  have hM_det : M.det = (Lc + Jmat m).det := by
    simp only [M, Matrix.det_mul, Matrix.det_transpose, hS_det, hP_det, one_mul, mul_one]
  have hPM : ∀ a b : Fin (m + 1),
      (P * (Lc + Jmat m) * Pᵀ) a b =
        if a = 0 then
          if b = 0 then ((m : ℂ) + 1) ^ 2 else (m : ℂ) + 1
        else
          if b = 0 then (m : ℂ) + 1 else Lc a b + 1 := by
    intro a b
    have hleft : ∀ x y : Fin (m + 1),
        (P * (Lc + Jmat m)) x y = if x = 0 then (m : ℂ) + 1 else Lc x y + 1 := by
      intro x y
      rw [Matrix.mul_apply]
      simp only [Matrix.add_apply, Jmat, Matrix.of_apply]
      by_cases hx : x = 0
      · subst hx
        have hP0 : ∀ k : Fin (m + 1), P 0 k = 1 := fun k => by simp [P]
        simp_rw [hP0, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hcol_sum y, zero_add]
        simp
      · have hPx : ∀ k : Fin (m + 1), P x k * (Lc k y + 1) = if x = k then Lc k y + 1 else 0 := by
          intro k
          by_cases hxk : x = k <;> simp [P, hx, hxk]
        simp_rw [hPx, Finset.sum_ite_eq]
        simp [hx]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hleft]
    by_cases hb : b = 0
    · subst hb
      have hP0 : ∀ k : Fin (m + 1), P 0 k = 1 := fun k => by simp [P]
      simp_rw [hP0, mul_one]
      by_cases ha : a = 0
      · subst ha
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      · simp_rw [if_neg ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hrow_sum a, zero_add]
        simp
    · have hPb : ∀ k : Fin (m + 1),
          (if a = 0 then (m : ℂ) + 1 else Lc a k + 1) * P b k =
            if b = k then (if a = 0 then (m : ℂ) + 1 else Lc a k + 1) else 0 := by
        intro k
        by_cases hbk : b = k <;> simp [P, hb, hbk]
      simp_rw [hPb, Finset.sum_ite_eq]
      simp [hb]
  have hM_00 : M 0 0 = ((m : ℂ) + 1) ^ 2 := by
    dsimp only [M]
    rw [Matrix.mul_apply]
    have h0 : ∀ j : Fin (m + 1), S 0 j * (P * (Lc + Jmat m) * Pᵀ) j 0 =
        if (0 : Fin (m + 1)) = j then (P * (Lc + Jmat m) * Pᵀ) j 0 else 0 := by
      intro j
      by_cases hj : (0 : Fin (m + 1)) = j
      · subst hj; simp [S]
      · have hj0 : j ≠ 0 := fun h => hj h.symm
        simp [S, hj, hj0]
    simp_rw [h0, Finset.sum_ite_eq]
    simp [hPM 0 0]
  have hM_succ0 : ∀ i : Fin m, M (Fin.succ i) 0 = 0 := by
    intro i
    dsimp only [M]
    rw [Matrix.mul_apply]
    have hi0 : Fin.succ i ≠ 0 := Fin.succ_ne_zero i
    rw [Fin.sum_univ_succ]
    have h0 : S (Fin.succ i) 0 = -(1 / ((m : ℂ) + 1)) := by simp [S, hi0]
    have htail : ∑ j : Fin m, S (Fin.succ i) (Fin.succ j) * (P * (Lc + Jmat m) * Pᵀ) (Fin.succ j) 0 =
        (P * (Lc + Jmat m) * Pᵀ) (Fin.succ i) 0 := by
      have hterm : ∀ j : Fin m,
          S (Fin.succ i) (Fin.succ j) * (P * (Lc + Jmat m) * Pᵀ) (Fin.succ j) 0 =
            if i = j then (P * (Lc + Jmat m) * Pᵀ) (Fin.succ j) 0 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [S]
        · have : Fin.succ i ≠ Fin.succ j := fun h => hij (Fin.succ_injective _ h)
          simp [S, this, Fin.succ_ne_zero, hij]
      simp_rw [hterm, Finset.sum_ite_eq]
      simp
    rw [h0, htail, hPM 0 0, hPM (Fin.succ i) 0]
    simp only [↓reduceIte, hi0]
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp [hm]
    ring
  have hM_sub : M.submatrix Fin.succ Fin.succ =
      (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    dsimp only [M, Matrix.submatrix_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hi0 : Fin.succ i ≠ 0 := Fin.succ_ne_zero i
    have hj0 : Fin.succ j ≠ 0 := Fin.succ_ne_zero j
    have h0 : S (Fin.succ i) 0 = -(1 / ((m : ℂ) + 1)) := by simp [S, hi0]
    have htail : ∑ k : Fin m, S (Fin.succ i) (Fin.succ k) * (P * (Lc + Jmat m) * Pᵀ) (Fin.succ k) (Fin.succ j) =
        (P * (Lc + Jmat m) * Pᵀ) (Fin.succ i) (Fin.succ j) := by
      have hterm : ∀ k : Fin m,
          S (Fin.succ i) (Fin.succ k) * (P * (Lc + Jmat m) * Pᵀ) (Fin.succ k) (Fin.succ j) =
            if i = k then (P * (Lc + Jmat m) * Pᵀ) (Fin.succ k) (Fin.succ j) else 0 := by
        intro k
        by_cases hik : i = k
        · subst hik; simp [S]
        · have : Fin.succ i ≠ Fin.succ k := fun h => hik (Fin.succ_injective _ h)
          simp [S, this, Fin.succ_ne_zero, hik]
      simp_rw [hterm, Finset.sum_ite_eq]
      simp
    rw [h0, htail, hPM 0 (Fin.succ j), hPM (Fin.succ i) (Fin.succ j)]
    simp only [↓reduceIte, hj0, hi0]
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hcalc : -(1 / ((m : ℂ) + 1)) * ((m : ℂ) + 1) + (Lc (Fin.succ i) (Fin.succ j) + 1) =
        Lc (Fin.succ i) (Fin.succ j) := by
      field_simp [hm]
      ring
    rw [hcalc]
    simp [Lc, Matrix.map_apply]
  rw [← hM_det, Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
  have hzero : ∑ i : Fin m,
      (-1) ^ (Fin.succ i : ℕ) * M (Fin.succ i) 0 *
        (M.submatrix (Fin.succ i).succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hM_succ0 i, mul_zero, zero_mul]
  rw [hzero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM_00, hM_sub]

lemma succ_mul_a_eq_prod (m : ℕ) :
    ((m : ℂ) + 1) * (a (m + 1) : ℂ) =
      ∏ k : Fin m, (2 - mu m (Fin.succ k)) * (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4) := by
  have h1 := laplacian_add_J_det m
  have h2 := laplacian_add_J_det_eq_sq_mul_cofactor m
  have h3 := a_succ_eq_cofactor m
  have h3c : (a (m + 1) : ℂ) =
      (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast : Matrix (Fin m) (Fin m) ℂ).det := by
    have hmap : (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast : Matrix (Fin m) (Fin m) ℂ).det =
        (((laplacian m).submatrix Fin.succ Fin.succ).det : ℂ) := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det (Int.castRingHom ℂ) ((laplacian m).submatrix Fin.succ Fin.succ)).symm
    rw [hmap, ← h3]
    push_cast; rfl
  rw [h3c]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  apply mul_left_cancel₀ hm
  calc ((m : ℂ) + 1) * (((m : ℂ) + 1) *
          (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast).det)
      = ((m : ℂ) + 1) ^ 2 * (((laplacian m).submatrix Fin.succ Fin.succ).map Int.cast).det := by ring
    _ = ((laplacian m).map Int.cast + Jmat m).det := h2.symm
    _ = ((m : ℂ) + 1) *
          ∏ k : Fin m, (2 - mu m (Fin.succ k)) * (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4) := h1

/-! ## Part 3: Chebyshev Polynomial Factorization and Root Product -/

lemma eval_chebyshevC (t : ℂ) (ht : t ≠ 0) :
    ∀ k : ℕ, Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.C ℂ (k : ℤ)) = t ^ k + (t⁻¹) ^ k
  | 0 => by simp; norm_num
  | 1 => by simp
  | k + 2 => by
      have hk : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk, Polynomial.Chebyshev.C_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [← hk1, eval_chebyshevC t ht (k + 1), eval_chebyshevC t ht k]
      have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      calc (t + t⁻¹) * (t ^ (k + 1) + (t⁻¹) ^ (k + 1)) - (t ^ k + (t⁻¹) ^ k)
          = t ^ (k + 2) + (t⁻¹) ^ (k + 2) + (t * t⁻¹) * (t ^ k + (t⁻¹) ^ k) - (t ^ k + (t⁻¹) ^ k) := by
            ring
        _ = t ^ (k + 2) + (t⁻¹) ^ (k + 2) := by rw [hinv]; ring

lemma eval_chebyshevS (t : ℂ) (ht : t ≠ 0) :
    ∀ k : ℕ, (t - t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)) =
      t ^ k - (t⁻¹) ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have hk : ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
      rw [hk, Polynomial.Chebyshev.S_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have ih1 := eval_chebyshevS t ht (k + 1)
      have ih0 := eval_chebyshevS t ht k
      have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + 1 := by push_cast; ring
      rw [← hk1]
      have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      calc (t - t⁻¹) * ((t + t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((k + 1 : ℕ) - 1)) -
              Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)))
          = (t + t⁻¹) * ((t - t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((k + 1 : ℕ) - 1))) -
              (t - t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)) := by ring
        _ = (t + t⁻¹) * (t ^ (k + 1) - (t⁻¹) ^ (k + 1)) - (t ^ k - (t⁻¹) ^ k) := by rw [ih1, ih0]
        _ = t ^ (k + 2) - (t⁻¹) ^ (k + 2) + (t * t⁻¹) * (t ^ k - (t⁻¹) ^ k) - (t ^ k - (t⁻¹) ^ k) := by
            ring
        _ = t ^ (k + 2) - (t⁻¹) ^ (k + 2) := by rw [hinv]; ring

lemma eval_two_chebyshevS :
    ∀ k : ℕ, Polynomial.eval (2 : ℂ) (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1)) = (k : ℂ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have hk : ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
      rw [hk, Polynomial.Chebyshev.S_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + 1 := by push_cast; ring
      rw [← hk1, eval_two_chebyshevS (k + 1), eval_two_chebyshevS k]
      push_cast; ring

lemma infinite_t_add_inv :
    Set.Infinite {x : ℂ | ∃ j : ℕ, x = ((j : ℂ) + 2) + ((j : ℂ) + 2)⁻¹} := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((j : ℂ) + 2) + ((j : ℂ) + 2)⁻¹) ?_ ?_
  · intro a b hab
    have hre := congrArg Complex.re hab
    have hrea : ((((a : ℂ) + 2) + ((a : ℂ) + 2)⁻¹)).re = (a : ℝ) + 2 + ((a : ℝ) + 2)⁻¹ := by
      have : ((a : ℂ) + 2) = (((a : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re]
    have hreb : ((((b : ℂ) + 2) + ((b : ℂ) + 2)⁻¹)).re = (b : ℝ) + 2 + ((b : ℝ) + 2)⁻¹ := by
      have : ((b : ℂ) + 2) = (((b : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [hrea, hreb] at hre
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb2 : (a : ℝ) + 2 < (b : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
      have hinv : ((b : ℝ) + 2)⁻¹ < ((a : ℝ) + 2)⁻¹ :=
        inv_strictAnti₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) hb2
      have h1 : ((a : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        nlinarith [mul_inv_cancel₀ (by linarith [Nat.cast_nonneg (α := ℝ) a] : (a : ℝ) + 2 ≠ 0)]
      have h2 : 0 < ((b : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])
      have hstep : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have ha2 : (b : ℝ) + 2 < (a : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hgt 2
      have h1 : ((b : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        nlinarith [mul_inv_cancel₀ (by linarith [Nat.cast_nonneg (α := ℝ) b] : (b : ℝ) + 2 ≠ 0)]
      have h2 : 0 < ((a : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) a])
      have hstep : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  · intro j; exact ⟨j, rfl⟩

lemma t_sub_inv_sq_ne_zero (j : ℕ) :
    (((j : ℂ) + 2) - ((j : ℂ) + 2)⁻¹) ^ 2 ≠ 0 := by
  intro h0
  have h1 : ((j : ℂ) + 2) = ((j : ℂ) + 2)⁻¹ := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  have hre := congrArg Complex.re h1
  have hj : ((j : ℂ) + 2) = (((j : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hj, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at hre
  have h2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [mul_inv_cancel₀ (by linarith : (j : ℝ) + 2 ≠ 0)]

lemma prod_X_sub_mu_eq_chebyshevC_sub_two (m : ℕ) :
    ∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (mu m k)) =
      Polynomial.Chebyshev.C ℂ ((m + 1 : ℕ) : ℤ) - 2 := by
  have hprim : IsPrimitiveRoot (zeta m) (m + 1) := by
    simpa [zeta, Nat.cast_add, Nat.cast_one] using
      Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  have hroots : Polynomial.nthRootsFinset (m + 1) (1 : ℂ) =
      Finset.univ.image (fun k : Fin (m + 1) => (zeta m) ^ k.val) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨k, rfl⟩
      rw [Polynomial.mem_nthRootsFinset (Nat.succ_pos m) (1 : ℂ), ← pow_mul, mul_comm, pow_mul,
        zeta_pow_succ, one_pow]
    · have hcard1 : (Polynomial.nthRootsFinset (m + 1) (1 : ℂ)).card ≤ m + 1 := by
        simp only [Polynomial.nthRootsFinset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      have hcard2 : (Finset.univ.image (fun k : Fin (m + 1) => (zeta m) ^ k.val)).card = m + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (hprim.pow_inj a.isLt b.isLt hab)),
          Finset.card_univ, Fintype.card_fin]
      omega
  have hXpow : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ) =
      ∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C ((zeta m) ^ k.val)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod (Nat.succ_pos m) hprim, hroots, Finset.prod_image]
    intro a _ b _ hab
    exact Fin.ext (hprim.pow_inj a.isLt b.isLt hab)
  apply Polynomial.eq_of_infinite_eval_eq
  refine infinite_t_add_inv.mono ?_
  rintro x ⟨j, rfl⟩
  let t : ℂ := (j : ℂ) + 2
  have hj2 : (j : ℂ) + 2 = ((j + 2 : ℕ) : ℂ) := by push_cast; rfl
  have ht : t ≠ 0 := by dsimp [t]; rw [hj2]; exact Nat.cast_ne_zero.mpr (by omega)
  have ht_pos : Polynomial.eval t (Polynomial.X ^ (m + 1) - 1) =
      ∏ k : Fin (m + 1), (t - (zeta m) ^ k.val) := by
    have := congrArg (Polynomial.eval t) hXpow
    simpa [Polynomial.eval_prod] using this
  have ht_neg : Polynomial.eval t (Polynomial.X ^ (m + 1) - 1) =
      ∏ k : Fin (m + 1), (t - ((zeta m) ^ k.val)⁻¹) := by
    rw [ht_pos]
    let neg : Equiv.Perm (Fin (m + 1)) := Equiv.neg (Fin (m + 1))
    refine Fintype.prod_equiv neg _ _ fun k => ?_
    congr 1
    have hneg : (zeta m) ^ (neg k).val = ((zeta m) ^ k.val)⁻¹ := by
      by_cases hk : k = 0
      · subst hk; simp [neg]
      · have hval : (neg k).val = m + 1 - k.val := by
          have hkpos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
          change (-k).val = m + 1 - k.val
          rw [Fin.val_neg, if_neg hk]
        rw [hval]
        apply mul_right_cancel₀ (pow_ne_zero k.val (zeta_ne_zero m))
        rw [← pow_add, show m + 1 - k.val + k.val = m + 1 by omega, zeta_pow_succ,
          inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero m))]
    rw [hneg, inv_inv]
  have hL : Polynomial.eval (t + t⁻¹)
      (∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (mu m k))) =
      t ^ (m + 1) + (t⁻¹) ^ (m + 1) - 2 := by
    rw [Polynomial.eval_prod]
    have hprod_mul : ∏ k : Fin (m + 1), ((t + t⁻¹) - mu m k) =
        ∏ k : Fin (m + 1), (t⁻¹ * ((t - (zeta m) ^ k.val) * (t - ((zeta m) ^ k.val)⁻¹))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [mu]
      have hω_ne : (zeta m) ^ k.val ≠ 0 := pow_ne_zero _ (zeta_ne_zero m)
      field_simp [ht, hω_ne]
      ring
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hprod_mul, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ht_pos, ← ht_neg]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hinv_pow : (t⁻¹) ^ (m + 1) * t ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    calc (t⁻¹) ^ (m + 1) * ((t ^ (m + 1) - 1) * (t ^ (m + 1) - 1))
        = ((t⁻¹) ^ (m + 1) * t ^ (m + 1)) * t ^ (m + 1) -
            2 * ((t⁻¹) ^ (m + 1) * t ^ (m + 1)) + (t⁻¹) ^ (m + 1) := by ring
      _ = t ^ (m + 1) + (t⁻¹) ^ (m + 1) - 2 := by rw [hinv_pow]; ring
  change Polynomial.eval (t + t⁻¹) (∏ k : Fin (m + 1), (Polynomial.X - Polynomial.C (mu m k))) =
    Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.C ℂ ((m + 1 : ℕ) : ℤ) - 2)
  rw [hL]
  simp only [Polynomial.eval_sub, Polynomial.eval_ofNat, eval_chebyshevC t ht (m + 1)]

lemma chebyshevC_two_mul_sub_two (r : ℕ) :
    Polynomial.Chebyshev.C ℂ ((2 * r : ℕ) : ℤ) - 2 =
      (Polynomial.X - 2) * ((Polynomial.X + 2) * Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1) ^ 2) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine infinite_t_add_inv.mono ?_
  rintro x ⟨j, rfl⟩
  let t : ℂ := (j : ℂ) + 2
  have hj2 : (j : ℂ) + 2 = ((j + 2 : ℕ) : ℂ) := by push_cast; rfl
  have ht : t ≠ 0 := by dsimp [t]; rw [hj2]; exact Nat.cast_ne_zero.mpr (by omega)
  have hdiff_ne : (t - t⁻¹) ^ 2 ≠ 0 := t_sub_inv_sq_ne_zero j
  apply mul_left_cancel₀ hdiff_ne
  change (t - t⁻¹) ^ 2 * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.C ℂ ((2 * r : ℕ) : ℤ) - 2) =
    (t - t⁻¹) ^ 2 * Polynomial.eval (t + t⁻¹)
      ((Polynomial.X - 2) * ((Polynomial.X + 2) * Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1) ^ 2))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_pow]
  rw [eval_chebyshevC t ht (2 * r)]
  have hs := eval_chebyshevS t ht r
  have hsq : ((t - t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1))) ^ 2 =
      (t ^ r - (t⁻¹) ^ r) ^ 2 := by rw [hs]
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  have hpow : (t ^ r) * ((t⁻¹) ^ r) = 1 := by rw [← mul_pow, hinv, one_pow]
  calc (t - t⁻¹) ^ 2 * (t ^ (2 * r) + (t⁻¹) ^ (2 * r) - 2)
      = (t - t⁻¹) ^ 2 * (t ^ r - (t⁻¹) ^ r) ^ 2 +
          2 * (t - t⁻¹) ^ 2 * ((t ^ r) * ((t⁻¹) ^ r) - 1) := by
        rw [two_mul, pow_add, pow_add]; ring
    _ = (t - t⁻¹) ^ 2 * (t ^ r - (t⁻¹) ^ r) ^ 2 := by rw [hpow]; ring
    _ = ((t + t⁻¹ - 2) * (t + t⁻¹ + 2) - 4 * (t * t⁻¹ - 1)) * (t ^ r - (t⁻¹) ^ r) ^ 2 := by ring
    _ = (t + t⁻¹ - 2) * ((t + t⁻¹ + 2) * (t ^ r - (t⁻¹) ^ r) ^ 2) := by rw [hinv]; ring
    _ = (t - t⁻¹) ^ 2 *
          ((t + t⁻¹ - 2) * ((t + t⁻¹ + 2) *
            Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2)) := by
        rw [← hsq]; ring

lemma chebyshevC_two_mul_add_one_sub_two (r : ℕ) :
    Polynomial.Chebyshev.C ℂ ((2 * r + 1 : ℕ) : ℤ) - 2 =
      (Polynomial.X - 2) *
        (Polynomial.Chebyshev.S ℂ (r : ℤ) + Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine infinite_t_add_inv.mono ?_
  rintro x ⟨j, rfl⟩
  let t : ℂ := (j : ℂ) + 2
  have hj2 : (j : ℂ) + 2 = ((j + 2 : ℕ) : ℂ) := by push_cast; rfl
  have ht : t ≠ 0 := by dsimp [t]; rw [hj2]; exact Nat.cast_ne_zero.mpr (by omega)
  have hdiff_ne : (t - t⁻¹) ^ 2 ≠ 0 := t_sub_inv_sq_ne_zero j
  apply mul_left_cancel₀ hdiff_ne
  change (t - t⁻¹) ^ 2 * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.C ℂ ((2 * r + 1 : ℕ) : ℤ) - 2) =
    (t - t⁻¹) ^ 2 * Polynomial.eval (t + t⁻¹)
      ((Polynomial.X - 2) *
        (Polynomial.Chebyshev.S ℂ (r : ℤ) + Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_pow]
  rw [eval_chebyshevC t ht (2 * r + 1)]
  have hs1 : (t - t⁻¹) * Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ (r : ℤ)) =
      t ^ (r + 1) - (t⁻¹) ^ (r + 1) := by
    have := eval_chebyshevS t ht (r + 1)
    have hr : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
    rwa [hr] at this
  have hs0 := eval_chebyshevS t ht r
  have hsum_sq : ((t - t⁻¹) *
      (Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ (r : ℤ)) +
        Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)))) ^ 2 =
      (t ^ (r + 1) - (t⁻¹) ^ (r + 1) + (t ^ r - (t⁻¹) ^ r)) ^ 2 := by
    rw [mul_add, hs1, hs0]
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  have hpow : t ^ r * (t⁻¹) ^ r = 1 := by rw [← mul_pow, hinv, one_pow]
  calc (t - t⁻¹) ^ 2 * (t ^ (2 * r + 1) + (t⁻¹) ^ (2 * r + 1) - 2)
      = (t + t⁻¹ - 2) * (t ^ (r + 1) - (t⁻¹) ^ (r + 1) + (t ^ r - (t⁻¹) ^ r)) ^ 2 := by
        rw [pow_add, pow_one, pow_add, pow_one]
        simp_rw [inv_pow]
        have htr : t ^ r ≠ 0 := pow_ne_zero r ht
        have h2r : t ^ (2 * r) = (t ^ r) ^ 2 := by rw [two_mul, pow_add, sq]
        rw [h2r, pow_succ t r]
        field_simp [ht, htr]
        ring
    _ = (t - t⁻¹) ^ 2 *
          ((t + t⁻¹ - 2) *
            (Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ (r : ℤ)) +
              Polynomial.eval (t + t⁻¹) (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1))) ^ 2) := by
        rw [← hsum_sq]; ring

lemma prod_succ_X_sub_mu_even (r : ℕ) (hr : 1 ≤ r) :
    ∏ k : Fin (2 * r - 1), (Polynomial.X - Polynomial.C (mu (2 * r - 1) (Fin.succ k))) =
      (Polynomial.X + 2) * Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1) ^ 2 := by
  have hm : 2 * r - 1 + 1 = 2 * r := by omega
  have hprod := prod_X_sub_mu_eq_chebyshevC_sub_two (2 * r - 1)
  rw [Fin.prod_univ_succ] at hprod
  have hmu0 : mu (2 * r - 1) 0 = 2 := by simp [mu]; norm_num
  rw [hmu0] at hprod
  have hX2 : (Polynomial.X - Polynomial.C (2 : ℂ) : Polynomial ℂ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  apply mul_left_cancel₀ hX2
  have h1 : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := Polynomial.C_ofNat 2
  calc (Polynomial.X - Polynomial.C (2 : ℂ)) *
          ∏ k : Fin (2 * r - 1), (Polynomial.X - Polynomial.C (mu (2 * r - 1) (Fin.succ k)))
      = Polynomial.Chebyshev.C ℂ ((2 * r - 1 + 1 : ℕ) : ℤ) - 2 := hprod
    _ = Polynomial.Chebyshev.C ℂ ((2 * r : ℕ) : ℤ) - 2 := by rw [hm]
    _ = (Polynomial.X - 2) * ((Polynomial.X + 2) * Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1) ^ 2) :=
        chebyshevC_two_mul_sub_two r
    _ = (Polynomial.X - Polynomial.C (2 : ℂ)) *
          ((Polynomial.X + 2) * Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1) ^ 2) := by rw [h1]

lemma prod_succ_X_sub_mu_odd (r : ℕ) :
    ∏ k : Fin (2 * r), (Polynomial.X - Polynomial.C (mu (2 * r) (Fin.succ k))) =
      (Polynomial.Chebyshev.S ℂ (r : ℤ) + Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2 := by
  have hprod := prod_X_sub_mu_eq_chebyshevC_sub_two (2 * r)
  rw [Fin.prod_univ_succ] at hprod
  have hmu0 : mu (2 * r) 0 = 2 := by simp [mu]; norm_num
  rw [hmu0] at hprod
  have hX2 : (Polynomial.X - Polynomial.C (2 : ℂ) : Polynomial ℂ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  apply mul_left_cancel₀ hX2
  have h1 : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := Polynomial.C_ofNat 2
  calc (Polynomial.X - Polynomial.C (2 : ℂ)) *
          ∏ k : Fin (2 * r), (Polynomial.X - Polynomial.C (mu (2 * r) (Fin.succ k)))
      = Polynomial.Chebyshev.C ℂ ((2 * r + 1 : ℕ) : ℤ) - 2 := hprod
    _ = (Polynomial.X - 2) *
          (Polynomial.Chebyshev.S ℂ (r : ℤ) + Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2 :=
        chebyshevC_two_mul_add_one_sub_two r
    _ = (Polynomial.X - Polynomial.C (2 : ℂ)) *
          (Polynomial.Chebyshev.S ℂ (r : ℤ) + Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) ^ 2 := by
        rw [h1]

/-! ## Part 4: Algebraic Roots and Recurrence Match to A005822 -/

noncomputable def u1 : ℂ := (-3 + Complex.I * Real.sqrt 7) / 2
noncomputable def u2 : ℂ := (-3 - Complex.I * Real.sqrt 7) / 2

lemma u1_add_u2 : u1 + u2 = -3 := by
  simp only [u1, u2]
  ring

lemma u1_mul_u2 : u1 * u2 = 4 := by
  simp only [u1, u2]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc ((-3 + Complex.I * ↑(Real.sqrt 7)) / 2) * ((-3 - Complex.I * ↑(Real.sqrt 7)) / 2)
      = (9 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 := by ring
    _ = (9 - (-1) * 7) / 4 := by rw [hI, h7]
    _ = 4 := by norm_num

lemma u1_sq : u1 ^ 2 = -3 * u1 - 4 := by
  have hadd := u1_add_u2
  have hmul := u1_mul_u2
  linear_combination u1 * hadd - hmul

lemma u2_sq : u2 ^ 2 = -3 * u2 - 4 := by
  have hadd := u1_add_u2
  have hmul := u1_mul_u2
  linear_combination u2 * hadd - hmul

lemma u1_u2_quad_factor (z : ℂ) : (u1 - z) * (u2 - z) = z ^ 2 + 3 * z + 4 := by
  have hadd := u1_add_u2
  have hmul := u1_mul_u2
  linear_combination -z * hadd + hmul

lemma cheb_prod_quad_rec (x y : ℕ → ℂ)
    (hx : ∀ k, x (k + 2) = u1 * x (k + 1) - x k)
    (hy : ∀ k, y (k + 2) = u2 * y (k + 1) - y k)
    (k : ℕ) :
    x (k + 4) * y (k + 4) =
      4 * (x (k + 3) * y (k + 3)) + x (k + 2) * y (k + 2) +
        4 * (x (k + 1) * y (k + 1)) - x k * y k := by
  have hx2 := hx k
  have hx3 := hx (k + 1)
  have hx4 := hx (k + 2)
  have hy2 := hy k
  have hy3 := hy (k + 1)
  have hy4 := hy (k + 2)
  rw [hx4, hx3, hx2, hy4, hy3, hy2]
  have hadd := u1_add_u2
  have hmul := u1_mul_u2
  have h1 := u1_sq
  have h2 := u2_sq
  have hx_simp : u1 * (u1 * (u1 * x (k + 1) - x k) - x (k + 1)) - (u1 * x (k + 1) - x k) =
      (3 * u1 + 12) * x (k + 1) + (3 * u1 + 5) * x k := by
    calc u1 * (u1 * (u1 * x (k + 1) - x k) - x (k + 1)) - (u1 * x (k + 1) - x k)
        = (u1 ^ 2 - 2) * u1 * x (k + 1) - (u1 ^ 2 - 1) * x k := by ring
      _ = ((-3 * u1 - 4) - 2) * u1 * x (k + 1) - ((-3 * u1 - 4) - 1) * x k := by rw [h1]
      _ = -3 * u1 ^ 2 * x (k + 1) - 6 * u1 * x (k + 1) + (3 * u1 + 5) * x k := by ring
      _ = -3 * (-3 * u1 - 4) * x (k + 1) - 6 * u1 * x (k + 1) + (3 * u1 + 5) * x k := by rw [h1]
      _ = (3 * u1 + 12) * x (k + 1) + (3 * u1 + 5) * x k := by ring
  have hx3_simp : u1 * (u1 * x (k + 1) - x k) - x (k + 1) =
      (-3 * u1 - 5) * x (k + 1) - u1 * x k := by
    calc u1 * (u1 * x (k + 1) - x k) - x (k + 1)
        = (u1 ^ 2 - 1) * x (k + 1) - u1 * x k := by ring
      _ = ((-3 * u1 - 4) - 1) * x (k + 1) - u1 * x k := by rw [h1]
      _ = (-3 * u1 - 5) * x (k + 1) - u1 * x k := by ring
  have hy_simp : u2 * (u2 * (u2 * y (k + 1) - y k) - y (k + 1)) - (u2 * y (k + 1) - y k) =
      (3 * u2 + 12) * y (k + 1) + (3 * u2 + 5) * y k := by
    calc u2 * (u2 * (u2 * y (k + 1) - y k) - y (k + 1)) - (u2 * y (k + 1) - y k)
        = (u2 ^ 2 - 2) * u2 * y (k + 1) - (u2 ^ 2 - 1) * y k := by ring
      _ = ((-3 * u2 - 4) - 2) * u2 * y (k + 1) - ((-3 * u2 - 4) - 1) * y k := by rw [h2]
      _ = -3 * u2 ^ 2 * y (k + 1) - 6 * u2 * y (k + 1) + (3 * u2 + 5) * y k := by ring
      _ = -3 * (-3 * u2 - 4) * y (k + 1) - 6 * u2 * y (k + 1) + (3 * u2 + 5) * y k := by rw [h2]
      _ = (3 * u2 + 12) * y (k + 1) + (3 * u2 + 5) * y k := by ring
  have hy3_simp : u2 * (u2 * y (k + 1) - y k) - y (k + 1) =
      (-3 * u2 - 5) * y (k + 1) - u2 * y k := by
    calc u2 * (u2 * y (k + 1) - y k) - y (k + 1)
        = (u2 ^ 2 - 1) * y (k + 1) - u2 * y k := by ring
      _ = ((-3 * u2 - 4) - 1) * y (k + 1) - u2 * y k := by rw [h2]
      _ = (-3 * u2 - 5) * y (k + 1) - u2 * y k := by ring
  rw [hx_simp, hy_simp, hx3_simp, hy3_simp]
  apply sub_eq_zero.mp
  calc ((3 * u1 + 12) * x (k + 1) + (3 * u1 + 5) * x k) *
          ((3 * u2 + 12) * y (k + 1) + (3 * u2 + 5) * y k) -
        (4 * (((-3 * u1 - 5) * x (k + 1) - u1 * x k) * ((-3 * u2 - 5) * y (k + 1) - u2 * y k)) +
          (u1 * x (k + 1) - x k) * (u2 * y (k + 1) - y k) + 4 * (x (k + 1) * y (k + 1)) - x k * y k)
      = (-28 * x (k + 1) * y (k + 1) - 3 * x (k + 1) * y k - 3 * x k * y (k + 1) + 5 * x k * y k) *
          (u1 * u2 - 4) +
        (-24 * x (k + 1) * y (k + 1) + 16 * x (k + 1) * y k + 16 * x k * y (k + 1) + 15 * x k * y k) *
          (u1 + u2 + 3) := by ring
    _ = 0 := by rw [hmul, hadd]; ring

noncomputable def sSeq (u : ℂ) (k : ℕ) : ℂ :=
  Polynomial.eval u (Polynomial.Chebyshev.S ℂ ((k : ℤ) - 1))

lemma sSeq_rec (u : ℂ) (k : ℕ) : sSeq u (k + 2) = u * sSeq u (k + 1) - sSeq u k := by
  simp only [sSeq]
  have hk : ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
  have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + 1 := by push_cast; ring
  rw [hk, Polynomial.Chebyshev.S_add_two, ← hk1]
  simp

noncomputable def tSeq (u : ℂ) (k : ℕ) : ℂ :=
  sSeq u (k + 1) + sSeq u k

lemma tSeq_rec (u : ℂ) (k : ℕ) : tSeq u (k + 2) = u * tSeq u (k + 1) - tSeq u k := by
  simp only [tSeq, sSeq_rec]
  ring

lemma four_step_nat_ind (P : ℕ → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (hstep : ∀ k, P k → P (k + 1) → P (k + 2) → P (k + 3) → P (k + 4)) :
    ∀ k, P k := by
  have hquad : ∀ k, P k ∧ P (k + 1) ∧ P (k + 2) ∧ P (k + 3) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ k ih => exact ⟨ih.2.1, ih.2.2.1, ih.2.2.2, hstep k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2⟩
  intro k
  exact (hquad k).1

lemma chebS_u1_u2_even (r : ℕ) :
    sSeq u1 r * sSeq u2 r = (A005822 (2 * r) : ℂ) := by
  apply four_step_nat_ind (fun k => sSeq u1 k * sSeq u2 k = (A005822 (2 * k) : ℂ))
  · simp [sSeq, A005822]
  · simp [sSeq, A005822]
  · have h2 : ∀ u : ℂ, sSeq u 2 = u := fun u => by simp [sSeq]
    rw [h2, h2, u1_mul_u2]
    norm_num [A005822]
  · have h3 : ∀ u : ℂ, sSeq u 3 = u ^ 2 - 1 := fun u => by
      have hrec := sSeq_rec u 1
      have h2 : sSeq u 2 = u := by simp [sSeq]
      have h1 : sSeq u 1 = 1 := by simp [sSeq]
      rw [h2, h1] at hrec
      calc sSeq u 3 = sSeq u (1 + 2) := rfl
        _ = u * u - 1 := hrec
        _ = u ^ 2 - 1 := by ring
    rw [h3 u1, h3 u2, u1_sq, u2_sq]
    have h1 := u1_add_u2
    have h2 := u1_mul_u2
    have hval : (-3 * u1 - 4 - 1) * (-3 * u2 - 4 - 1) = 16 := by
      calc (-3 * u1 - 4 - 1) * (-3 * u2 - 4 - 1)
          = 9 * (u1 * u2) + 15 * (u1 + u2) + 25 := by ring
        _ = 16 := by rw [h1, h2]; norm_num
    rw [hval]
    norm_num [A005822]
  · intro k hk0 hk1 hk2 hk3
    rw [cheb_prod_quad_rec (sSeq u1) (sSeq u2) (sSeq_rec u1) (sSeq_rec u2) k, hk0, hk1, hk2, hk3]
    have hidx : 2 * (k + 4) = 2 * k + 8 := by ring
    rw [hidx]
    simp only [A005822]
    push_cast
    ring

lemma chebS_u1_u2_odd (r : ℕ) :
    tSeq u1 r * tSeq u2 r = (A005822 (2 * r + 1) : ℂ) := by
  apply four_step_nat_ind (fun k => tSeq u1 k * tSeq u2 k = (A005822 (2 * k + 1) : ℂ))
  · simp [tSeq, sSeq, A005822]
  · have h1 : ∀ u : ℂ, tSeq u 1 = u + 1 := fun u => by simp [tSeq, sSeq]
    rw [h1 u1, h1 u2]
    have hadd := u1_add_u2
    have hmul := u1_mul_u2
    calc (u1 + 1) * (u2 + 1) = u1 * u2 + (u1 + u2) + 1 := by ring
      _ = 2 := by rw [hmul, hadd]; norm_num
      _ = (A005822 (2 * 1 + 1) : ℂ) := by norm_num [A005822]
  · have h2 : ∀ u : ℂ, tSeq u 2 = u ^ 2 + u - 1 := fun u => by
      have hrec := tSeq_rec u 0
      have h0 : tSeq u 0 = 1 := by simp [tSeq, sSeq]
      have h1 : tSeq u 1 = u + 1 := by simp [tSeq, sSeq]
      rw [h1, h0] at hrec
      calc tSeq u 2 = u * (u + 1) - 1 := hrec
        _ = u ^ 2 + u - 1 := by ring
    rw [h2 u1, h2 u2, u1_sq, u2_sq]
    have hadd := u1_add_u2
    have hmul := u1_mul_u2
    calc (-3 * u1 - 4 + u1 - 1) * (-3 * u2 - 4 + u2 - 1)
        = 4 * (u1 * u2) + 10 * (u1 + u2) + 25 := by ring
      _ = 11 := by rw [hmul, hadd]; norm_num
      _ = (A005822 (2 * 2 + 1) : ℂ) := by norm_num [A005822]
  · have h3 : ∀ u : ℂ, u ^ 2 = -3 * u - 4 → tSeq u 3 = 7 := by
      intro u hu
      have hrec := tSeq_rec u 1
      have h1 : tSeq u 1 = u + 1 := by simp [tSeq, sSeq]
      have h2 : tSeq u 2 = u ^ 2 + u - 1 := by
        have r0 := tSeq_rec u 0
        have t0 : tSeq u 0 = 1 := by simp [tSeq, sSeq]
        rw [h1, t0] at r0
        calc tSeq u 2 = u * (u + 1) - 1 := r0
          _ = u ^ 2 + u - 1 := by ring
      rw [h2, h1, hu] at hrec
      calc tSeq u 3 = u * (-3 * u - 4 + u - 1) - (u + 1) := hrec
        _ = -2 * u ^ 2 - 6 * u - 1 := by ring
        _ = -2 * (-3 * u - 4) - 6 * u - 1 := by rw [hu]
        _ = 7 := by ring
    rw [h3 u1 u1_sq, h3 u2 u2_sq]
    norm_num [A005822]
  · intro k hk0 hk1 hk2 hk3
    rw [cheb_prod_quad_rec (tSeq u1) (tSeq u2) (tSeq_rec u1) (tSeq_rec u2) k, hk0, hk1, hk2, hk3]
    have hidx : 2 * (k + 4) + 1 = (2 * k + 1) + 8 := by ring
    rw [hidx]
    simp only [A005822]
    push_cast
    ring

lemma main_proof :
    ∀ n : ℕ,
      1 ≤ n →
        (a n : ℤ) = (if n % 2 = 0 then (2 : ℤ) else 1) * (n : ℤ) * A005822 n ^ 2 := by
  intro n hn
  have hC : (a n : ℂ) =
      ((if n % 2 = 0 then (2 : ℤ) else 1 : ℤ) : ℂ) * (n : ℂ) * (A005822 n : ℂ) ^ 2 := by
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hn_even : n % 2 = 0 := by omega
      have hn_pos : 1 ≤ r := by omega
      have h2r : n = 2 * r := by omega
      subst h2r
      let m := 2 * r - 1
      have hm1 : m + 1 = 2 * r := by omega
      have hmain := succ_mul_a_eq_prod m
      have hpoly := prod_succ_X_sub_mu_even r hn_pos
      have htwo : ∏ k : Fin m, (2 - mu m (Fin.succ k)) = ((2 * r : ℕ) : ℂ) ^ 2 := by
        have hev := congrArg (Polynomial.eval (2 : ℂ)) hpoly
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hev
        rw [eval_two_chebyshevS r] at hev
        rw [hev]
        push_cast; ring
      have hu1 := congrArg (Polynomial.eval u1) hpoly
      have hu2 := congrArg (Polynomial.eval u2) hpoly
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] at hu1 hu2
      have hquad : ∏ k : Fin m, (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4) =
          2 * (A005822 (2 * r) : ℂ) ^ 2 := by
        calc ∏ k : Fin m, (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4)
            = ∏ k : Fin m, ((u1 - mu m (Fin.succ k)) * (u2 - mu m (Fin.succ k))) := by
              refine Finset.prod_congr rfl fun k _ => (u1_u2_quad_factor _).symm
          _ = (∏ k : Fin m, (u1 - mu m (Fin.succ k))) *
                (∏ k : Fin m, (u2 - mu m (Fin.succ k))) := Finset.prod_mul_distrib
          _ = ((u1 + 2) * sSeq u1 r ^ 2) * ((u2 + 2) * sSeq u2 r ^ 2) := by
              rw [hu1, hu2]
              rfl
          _ = ((u1 + 2) * (u2 + 2)) * (sSeq u1 r * sSeq u2 r) ^ 2 := by ring
          _ = 2 * (A005822 (2 * r) : ℂ) ^ 2 := by
              have h22 : (u1 + 2) * (u2 + 2) = 2 := by
                have hadd := u1_add_u2
                have hmul := u1_mul_u2
                calc (u1 + 2) * (u2 + 2) = u1 * u2 + 2 * (u1 + u2) + 4 := by ring
                  _ = 2 := by rw [hmul, hadd]; norm_num
              rw [h22, chebS_u1_u2_even r]
      rw [Finset.prod_mul_distrib] at hmain
      have hm_cast : ((m : ℂ) + 1) = ((2 * r : ℕ) : ℂ) := by
        exact_mod_cast hm1
      rw [hm_cast, hm1, htwo, hquad] at hmain
      have hn_ne : ((2 * r : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : 2 * r ≠ 0)
      apply mul_left_cancel₀ hn_ne
      rw [hmain, if_pos hn_even]
      push_cast; ring
    · have hn_odd : n % 2 ≠ 0 := by omega
      subst hr
      let m := 2 * r
      have hm1 : m + 1 = 2 * r + 1 := rfl
      have hmain := succ_mul_a_eq_prod m
      have hpoly := prod_succ_X_sub_mu_odd r
      have htwo : ∏ k : Fin m, (2 - mu m (Fin.succ k)) = ((2 * r + 1 : ℕ) : ℂ) ^ 2 := by
        have hev := congrArg (Polynomial.eval (2 : ℂ)) hpoly
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at hev
        have hs1 := eval_two_chebyshevS (r + 1)
        have hs0 := eval_two_chebyshevS r
        have hr1 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
        rw [hr1] at hs1
        rw [hs1, hs0] at hev
        rw [hev]
        push_cast; ring
      have hu1 := congrArg (Polynomial.eval u1) hpoly
      have hu2 := congrArg (Polynomial.eval u2) hpoly
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hu1 hu2
      have hquad : ∏ k : Fin m, (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4) =
          (A005822 (2 * r + 1) : ℂ) ^ 2 := by
        have ht_eq : ∀ u : ℂ,
            Polynomial.eval u (Polynomial.Chebyshev.S ℂ (r : ℤ)) +
              Polynomial.eval u (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) = tSeq u r := by
          intro u
          have hr1 : (r : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
          simp only [tSeq, sSeq, hr1]
        calc ∏ k : Fin m, (mu m (Fin.succ k) ^ 2 + 3 * mu m (Fin.succ k) + 4)
            = ∏ k : Fin m, ((u1 - mu m (Fin.succ k)) * (u2 - mu m (Fin.succ k))) := by
              refine Finset.prod_congr rfl fun k _ => (u1_u2_quad_factor _).symm
          _ = (∏ k : Fin m, (u1 - mu m (Fin.succ k))) *
                (∏ k : Fin m, (u2 - mu m (Fin.succ k))) := Finset.prod_mul_distrib
          _ = tSeq u1 r ^ 2 * tSeq u2 r ^ 2 := by rw [hu1, hu2, ht_eq u1, ht_eq u2]
          _ = (tSeq u1 r * tSeq u2 r) ^ 2 := by ring
          _ = (A005822 (2 * r + 1) : ℂ) ^ 2 := by rw [chebS_u1_u2_odd r]
      rw [Finset.prod_mul_distrib] at hmain
      have hm_cast : ((m : ℂ) + 1) = ((2 * r + 1 : ℕ) : ℂ) := by
        exact_mod_cast hm1
      rw [hm_cast, hm1, htwo, hquad] at hmain
      have hn_ne : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
      apply mul_left_cancel₀ hn_ne
      rw [hmain, if_neg hn_odd]
      push_cast; ring
  exact_mod_cast hC

end A331905Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a331905.main :=
  A331905Proof.main_proof
