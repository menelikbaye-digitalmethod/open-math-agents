import OMAStatements.S_mo_334899

namespace OMA

open Function Finset Equiv
open scoped Matrix BigOperators

/-!
For m = n − 1, the truncated permutation matrices give m-planes in a space of
dimension 2m. Their exterior products span the m-th exterior power when
2 is invertible. The determinant pairing between two such products is a
maximal cofactor of the difference of the original permutation matrices.
-/

/-- The two ways of matching two unused rows with two unused columns contribute
opposite quadratic terms to an alternating map. -/
private theorem update_both_add {K ι V W : Type*} [CommRing K] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : V [⋀^ι]→ₗ[K] W) (v : ι → V) {a b : ι} (hab : a ≠ b) (x y : V) :
    F (update (update v a (v a + x)) b (v b + y)) +
      F (update (update v a (v a + y)) b (v b + x)) + (F v + F v) =
    F (update v a (v a + x)) + F (update v b (v b + y)) +
      F (update v a (v a + y)) + F (update v b (v b + x)) := by
  have hswap : update (update v a x) b y ∘ swap a b = update (update v a y) b x := by
    funext i
    by_cases ha : i = a
    · subst i
      simp [hab]
    by_cases hb : i = b
    · subst i
      simp [hab]
    simp [swap_apply_of_ne_of_ne ha hb, ha, hb]
  have h := F.map_swap_add (update (update v a x) b y) hab
  rw [hswap] at h
  simp only [AlternatingMap.map_update_add, update_eq_self]
  rw [update_comm hab (v a + x) (v b) v, update_comm hab (v a + x) y v,
    update_comm hab (v a + y) (v b) v, update_comm hab (v a + y) x v]
  simp only [update_eq_self, AlternatingMap.map_update_add]
  rw [← update_comm hab x y v, ← update_comm hab y x v, add_eq_zero_iff_eq_neg.mp h,
    ← update_comm hab (v a) y v, ← update_comm hab (v a) x v]
  simp only [update_eq_self]
  abel

private abbrev V (K : Type*) (m : ℕ) := Fin m ⊕ Fin m → K

private noncomputable def L (K : Type*) [Field K] {m : ℕ} (i : Fin m) : V K m :=
  Pi.basisFun K _ (Sum.inl i)

private noncomputable def R (K : Type*) [Field K] {m : ℕ} (i : Fin m) : V K m :=
  Pi.basisFun K _ (Sum.inr i)

private noncomputable def graph (K : Type*) [Field K] {m : ℕ}
    (σ : Perm (Fin m)) (s : Finset (Fin m)) (i : Fin m) : V K m :=
  L K i + if i ∈ s then R K (σ i) else 0

private noncomputable def trunc (K : Type*) [Field K] {m : ℕ}
    (σ : Perm (Fin (m + 1))) (i : Fin m) : V K m :=
  L K i + Fin.cases 0 (R K) (σ i.succ)

/-- A partial matching missing at most one row is the truncation of a
permutation. The two-row identity then allows further rows to be removed. -/
private theorem trunc_span_graph {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ} :
    ∀ (σ : Perm (Fin m)) (s : Finset (Fin m)),
      exteriorPower.ιMulti K m (graph K σ s) ∈
        Submodule.span K (Set.range fun τ => exteriorPower.ιMulti K m (trunc K τ)) := by
  classical
  let F := exteriorPower.ιMulti K m (M := V K m)
  let S := Submodule.span K (Set.range fun τ => F (trunc K τ))
  have base (σ : Perm (Fin m)) (s : Finset (Fin m)) (hs : sᶜ.card ≤ 1) :
      F (graph K σ s) ∈ S := by
    let ρ := σ.viaFintypeEmbedding (Fin.succEmb m)
    have hρ (i : Fin m) : ρ i.succ = (σ i).succ :=
      σ.viaFintypeEmbedding_apply_image (Fin.succEmb m) i
    have hρ0 : ρ 0 = 0 := σ.viaFintypeEmbedding_apply_notMem_range (Fin.succEmb m) (by
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi)
    by_cases h : s = univ
    · apply Submodule.subset_span
      refine ⟨ρ, congrArg F (funext fun i => ?_)⟩
      simp [trunc, graph, h, hρ]
    have hex : sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using h)
    obtain ⟨a, ha⟩ := hex
    have has : sᶜ = {a} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => Finset.card_le_one.mp hs b hb a ha⟩
    have hmem (i : Fin m) : i ∈ s ↔ i ≠ a := by
      have hh : i ∈ sᶜ ↔ i = a := by rw [has, Finset.mem_singleton]
      simpa using not_congr hh
    apply Submodule.subset_span
    refine ⟨ρ * swap a.succ 0, congrArg F (funext fun i => ?_)⟩
    by_cases hi : i = a
    · subst i
      simp [trunc, graph, hρ0, hmem]
    · have hia : i.succ ≠ a.succ := fun hia => hi (Fin.succ_injective _ hia)
      simp [trunc, graph, hmem, hi, swap_apply_of_ne_of_ne hia (Fin.succ_ne_zero i), hρ]
  suffices h : ∀ k (σ : Perm (Fin m)) (s : Finset (Fin m)), sᶜ.card = k →
      F (graph K σ s) ∈ S by
    exact fun σ s => h _ σ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ s hk
    by_cases hk' : k ≤ 1
    · exact base σ s (hk ▸ hk')
    have : 1 < sᶜ.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
    have han : a ∉ s := by simpa using ha
    have hbn : b ∉ s := by simpa using hb
    let τ := σ * swap a b
    have grow (q : Perm (Fin m)) (i : Fin m) (hi : i ∉ s) :
        F (graph K q (insert i s)) ∈ S := by
      apply ih (k - 1) (by omega) q
      rw [Finset.card_compl, Finset.card_insert_of_notMem hi]
      rw [Finset.card_compl] at hk
      omega
    have grow₂ (q : Perm (Fin m)) :
        F (graph K q (insert b (insert a s))) ∈ S := by
      apply ih (k - 2) (by omega) q
      rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp [hab.symm, hbn]),
        Finset.card_insert_of_notMem han]
      rw [Finset.card_compl] at hk
      omega
    have hg (q : Perm (Fin m)) (i : Fin m) (hi : i ∉ s) :
        update (graph K q s) i (L K i + R K (q i)) = graph K q (insert i s) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [graph]
      · simp [graph, hj]
    have hτ : graph K τ s = graph K σ s := by
      funext i
      by_cases hi : i ∈ s
      · have hai : i ≠ a := by rintro rfl; contradiction
        have hbi : i ≠ b := by rintro rfl; contradiction
        simp [τ, graph, hi, swap_apply_of_ne_of_ne hai hbi]
      · simp [graph, hi]
    have hτa : τ a = σ b := by simp [τ]
    have hτb : τ b = σ a := by simp [τ]
    have h₁ := update_both_add F (graph K σ s) hab (R K (σ a)) (R K (σ b))
    have hg₂ (q : Perm (Fin m)) :
        update (update (graph K q s) a (L K a + R K (q a))) b (L K b + R K (q b)) =
          graph K q (insert b (insert a s)) := by
      rw [hg q a han]
      funext i
      by_cases hi : i = b
      · subst i
        simp [graph]
      · simp [graph, hi]
    rw [show graph K σ s a = L K a by simp [graph, han],
      show graph K σ s b = L K b by simp [graph, hbn],
      hg₂ σ, ← hτ, ← hτa, ← hτb, hg₂ τ, hg τ a han, hg τ b hbn,
      hτ, hτa, hτb, hg σ a han, hg σ b hbn] at h₁
    have hmem : F (graph K σ s) + F (graph K σ s) ∈ S := by
      have hsub := S.sub_mem (S.add_mem (S.add_mem (S.add_mem (grow σ a han) (grow σ b hbn))
        (grow τ a han)) (grow τ b hbn)) (S.add_mem (grow₂ σ) (grow₂ τ))
      rwa [← h₁, add_sub_cancel_left] at hsub
    rw [← two_smul K] at hmem
    simpa [smul_smul, h2] using S.smul_mem (2 : K)⁻¹ hmem

private noncomputable def mix (K : Type*) [Field K] {m : ℕ}
    (σ : Perm (Fin m)) (t s : Finset (Fin m)) (i : Fin m) : V K m :=
  if i ∈ t then R K (σ i) else graph K σ s i

/-- Subtracting the left coordinate vector from the sum of a left and a
right coordinate vector produces the right coordinate vector. -/
private theorem trunc_span_mix {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ}
    (σ : Perm (Fin m)) (t s : Finset (Fin m)) :
    exteriorPower.ιMulti K m (mix K σ t s) ∈
      Submodule.span K (Set.range fun τ => exteriorPower.ιMulti K m (trunc K τ)) := by
  classical
  let F := exteriorPower.ιMulti K m (M := V K m)
  let S := Submodule.span K (Set.range fun τ => F (trunc K τ))
  change F (mix K σ t s) ∈ S
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have he : mix K σ ∅ s = graph K σ s := by funext i; simp [mix]
    rw [he]
    exact trunc_span_graph h2 σ s
  | @insert i t hi ih =>
    have h₀ : update (mix K σ t s) i (L K i + R K (σ i)) = mix K σ t (insert i s) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mix, graph, hi]
      · simp [mix, graph, hj]
    have h₁ : update (mix K σ t s) i (L K i) = mix K σ t (s.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mix, graph, hi]
      · simp [mix, graph, hj]
    have h₂ : update (mix K σ t s) i (R K (σ i)) = mix K σ (insert i t) s := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mix]
      · simp [mix, hj]
    have hh := F.map_update_sub (mix K σ t s) i (L K i + R K (σ i)) (L K i)
    rw [add_sub_cancel_left, h₀, h₁, h₂] at hh
    exact hh ▸ S.sub_mem (ih _) (ih _)


/-- Every exterior product of distinct coordinate vectors can be reordered
as a tuple selected by a partial matching. -/
private theorem trunc_span {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    Submodule.span K (Set.range fun τ => exteriorPower.ιMulti K m (trunc K τ)) = ⊤ := by
  classical
  let b := Pi.basisFun K (Fin m ⊕ Fin m)
  let F := exteriorPower.ιMulti K m (M := V K m)
  let S := Submodule.span K (Set.range fun τ => F (trunc K τ))
  change S = ⊤
  refine le_antisymm le_top ?_
  rw [← exteriorPower.ιMulti_span_of_span K m (V K m) b.span_eq, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  have hex (i : Fin m) : ∃ j, b j = v i := hv (Set.mem_range_self i)
  choose f hf using hex
  have hvb : v = b ∘ f := funext fun i => (hf i).symm
  rw [hvb]
  by_cases hfi : Injective f
  · let u : Finset (Fin m ⊕ Fin m) := univ.image f
    let A := u.toLeft
    let B := u.toRight
    have hu : u.card = m := by simp [u, Finset.card_image_of_injective _ hfi]
    have hc : Aᶜ.card = B.card := by
      have hh : A.card + B.card = u.card := Finset.card_toLeft_add_card_toRight
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    let e : (Aᶜ : Finset (Fin m)) ≃ B :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
    let σ : Perm (Fin m) := e.extendSubtype
    let g : Fin m → Fin m ⊕ Fin m := fun i =>
      if i ∈ A then Sum.inl i else Sum.inr (σ i)
    have hsurj (j : Fin m) : ∃ i, g i = f j := by
      have hj : f j ∈ u := Finset.mem_image_of_mem f (mem_univ j)
      cases hfj : f j with
      | inl a =>
        have ha : a ∈ A := Finset.mem_toLeft.mpr (hfj ▸ hj)
        exact ⟨a, by simp [g, ha]⟩
      | inr c =>
        have hcb : c ∈ B := Finset.mem_toRight.mpr (hfj ▸ hj)
        obtain ⟨a, ha⟩ := e.surjective ⟨c, hcb⟩
        have han : (a : Fin m) ∉ A := Finset.mem_compl.mp a.property
        have hsa : σ a = c := (Equiv.extendSubtype_apply_of_mem e a a.property).trans
          (congrArg Subtype.val ha)
        exact ⟨a, by simp [g, han, hsa]⟩
    choose d hd using hsurj
    have hdi : Injective d := fun i j hij => hfi ((hd i).symm.trans ((congrArg g hij).trans (hd j)))
    let δ : Perm (Fin m) := Equiv.ofBijective d (Finite.injective_iff_bijective.mp hdi)
    have hm : mix K σ Aᶜ ∅ = b ∘ g := by
      funext i
      by_cases hi : i ∈ A <;> simp [mix, graph, g, hi, L, R, b]
    have H : b ∘ f = (mix K σ Aᶜ ∅) ∘ δ := by
      rw [hm]
      exact funext fun i => congrArg b (hd i).symm
    rw [H, F.map_perm]
    change Perm.sign δ • F (mix K σ Aᶜ ∅) ∈ S
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact S.smul_mem _ (trunc_span_mix h2 σ Aᶜ ∅)
  · unfold Injective at hfi
    push Not at hfi
    obtain ⟨i, j, hij, hn⟩ := hfi
    have hz : F (b ∘ f) = 0 := F.map_eq_zero_of_eq _ (congrArg b hij) hn
    rw [hz]
    exact S.zero_mem


private noncomputable def dualSwap (K : Type*) [Field K] (m : ℕ) :
    V K m ≃ₗ[K] Module.Dual K (V K m) := by
  classical
  let b := Pi.basisFun K (Fin m ⊕ Fin m)
  exact b.equiv (b.dualBasis.unitsSMul (Sum.elim (fun _ => -1) (fun _ => 1)))
    (Equiv.sumComm _ _)

private theorem dualSwap_L (K : Type*) [Field K] {m : ℕ} (i : Fin m) (v : V K m) :
    dualSwap K m (L K i) v = v (Sum.inr i) := by
  classical
  unfold dualSwap L
  rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp [Module.Basis.coe_dualBasis, Module.Basis.coord_apply]

private theorem dualSwap_R (K : Type*) [Field K] {m : ℕ} (i : Fin m) (v : V K m) :
    dualSwap K m (R K i) v = -v (Sum.inl i) := by
  classical
  unfold dualSwap R
  rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Units.smul_def]

private theorem pairing_injective {K : Type*} [Field K] (m : ℕ) :
    Injective (exteriorPower.pairingDual K (V K m) m).flip := by
  classical
  let : LinearOrder (Fin m ⊕ Fin m) := linearOrderOfSTO WellOrderingRel
  let b := Pi.basisFun K (Fin m ⊕ Fin m)
  intro x y h
  apply (b.exteriorPower m).repr.injective
  ext s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  exact congrArg (fun h => h (exteriorPower.ιMulti_family K m b.coord s)) h

private theorem dual_span {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    Submodule.span K (Set.range fun τ : Perm (Fin (m + 1)) =>
      exteriorPower.ιMulti K m (dualSwap K m ∘ trunc K τ⁻¹)) = ⊤ := by
  let f := exteriorPower.map m (dualSwap K m).toLinearMap
  have hf : Surjective f := exteriorPower.map_surjective (dualSwap K m).surjective
  have he (τ : Perm (Fin (m + 1))) :
      f (exteriorPower.ιMulti K m (trunc K τ)) =
        exteriorPower.ιMulti K m (dualSwap K m ∘ trunc K τ) :=
    DFunLike.congr_fun (exteriorPower.map_comp_ιMulti (dualSwap K m).toLinearMap) (trunc K τ)
  have he' : Set.range (fun τ : Perm (Fin (m + 1)) =>
      exteriorPower.ιMulti K m (dualSwap K m ∘ trunc K τ⁻¹)) =
      f '' Set.range (fun τ => exteriorPower.ιMulti K m (trunc K τ)) := by
    ext x
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨_, ⟨τ⁻¹, rfl⟩, he τ⁻¹⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ⁻¹, by simpa using (he τ).symm⟩
  rw [he', ← Submodule.map_span, trunc_span h2, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

private noncomputable def kernelMatrix (K : Type*) [Field K] (m : ℕ) :
    Matrix (Perm (Fin (m + 1))) (Perm (Fin (m + 1))) K :=
  Matrix.of fun σ τ => exteriorPower.pairingDual K (V K m) m
    (exteriorPower.ιMulti K m (dualSwap K m ∘ trunc K τ⁻¹))
    (exteriorPower.ιMulti K m (trunc K σ))

private theorem kernel_rank {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    (kernelMatrix K m).rank = (m + m).choose m := by
  let F := exteriorPower.ιMulti K m (M := V K m)
  let d := fun τ : Perm (Fin (m + 1)) =>
    exteriorPower.ιMulti K m (dualSwap K m ∘ trunc K τ⁻¹)
  let p := (exteriorPower.pairingDual K (V K m) m).flip
  let E := LinearMap.pi fun τ => (exteriorPower.pairingDual K (V K m) m) (d τ)
  have hE : Injective E := by
    intro x y hxy
    apply pairing_injective m
    have hh : Set.range d ⊆ (p x - p y).ker := by
      rintro _ ⟨τ, rfl⟩
      have h := congrFun hxy τ
      change p x (d τ) = p y (d τ) at h
      change (p x - p y) (d τ) = 0
      rw [LinearMap.sub_apply, h, sub_self]
    have hk := Submodule.span_le.mpr hh
    change Submodule.span K (Set.range d) ≤ _ at hk
    rw [dual_span h2 m, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hk
    exact hk
  have hrow : Set.range (kernelMatrix K m).row =
      E '' Set.range (fun τ => F (trunc K τ)) := by
    rw [← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_row, hrow, ← Submodule.map_span, trunc_span h2 m,
    Submodule.map_top, LinearMap.finrank_range_of_inj hE, exteriorPower.finrank_eq,
    Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]


private def pmat (K : Type*) [Zero K] [One K] {n : ℕ} (σ : Perm (Fin n)) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private abbrev minor {K : Type*} {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :=
  A.submatrix Fin.succ Fin.succ

private theorem pmat_mulVec {K : Type*} [Field K] {n : ℕ}
    (σ : Perm (Fin n)) (v : Fin n → K) (i : Fin n) :
    (pmat K σ *ᵥ v) i = v (σ i) := by
  simp [pmat, Matrix.mulVec, dotProduct, ite_mul]

private theorem det_update_root {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hA : ∀ i, ∑ j, A i j = 0) (k : Fin (m + 1)) :
    (A.updateRow 0 (fun j => if j = k then 1 else 0)).det = (minor A).det := by
  classical
  rw [Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det _ 0 0
    (fun i hi => by simpa [Matrix.updateRow_apply, hi] using hA i)]
  have he : minor (A.updateRow 0 (fun j => if j = k then 1 else 0)) = minor A := by
    ext i j
    simp [Matrix.updateRow_apply, Fin.succ_ne_zero]
  simpa [Fin.zero_succAbove, Matrix.updateRow_apply] using congrArg Matrix.det he

private theorem pmat_difference_sum {K : Type*} [Field K] {n : ℕ}
    (σ τ : Perm (Fin n)) (i : Fin n) :
    ∑ j, (pmat K σ - pmat K τ) i j = 0 := by
  simp [pmat, Finset.sum_sub_distrib]

private theorem full_cycle_iff {m : ℕ} (hm : 2 ≤ m + 1) (σ : Perm (Fin (m + 1))) :
    σ.IsCycle ∧ σ.support.card = m + 1 ↔ ∀ i, σ.SameCycle 0 i := by
  classical
  constructor
  · rintro ⟨hc, hs⟩ i
    have hu : σ.support = univ := Finset.eq_univ_of_card _ (by simpa using hs)
    have hmov (j : Fin (m + 1)) : σ j ≠ j := Perm.mem_support.mp (hu ▸ mem_univ j)
    exact hc.sameCycle (hmov 0) (hmov i)
  · intro ht
    have hzero : σ 0 ≠ 0 := by
      intro hz
      have hm' : 1 < m + 1 := hm
      let i : Fin (m + 1) := ⟨1, hm'⟩
      have he := (ht i).eq_of_left hz
      have hv := congrArg Fin.val he
      simp [i] at hv
    have hmov (j : Fin (m + 1)) : σ j ≠ j :=
      fun hj => hzero ((ht j).apply_eq_self_iff.mpr hj)
    exact ⟨⟨0, hzero, fun j _ => ht j⟩, by
      have hu : σ.support = univ := Finset.eq_univ_of_forall fun j => Perm.mem_support.mpr (hmov j)
      simp [hu]⟩

open Classical in
/-- The principal cofactor of the identity minus a permutation matrix is
one for a single cycle and zero when another orbit supplies a kernel vector. -/
private theorem det_cycle {K : Type*} [Field K] {m : ℕ}
    (hm : 2 ≤ m + 1) (σ : Perm (Fin (m + 1))) :
    (minor (pmat K (1 : Perm (Fin (m + 1))) - pmat K σ)).det =
      if σ.IsCycle ∧ σ.support.card = m + 1 then 1 else 0 := by
  classical
  rw [if_congr (full_cycle_iff hm σ) rfl rfl]
  let A := pmat K (1 : Perm (Fin (m + 1))) - pmat K σ
  let N := A.updateRow 0 (fun j => if j = 0 then 1 else 0)
  rw [← det_update_root A (pmat_difference_sum 1 σ) 0]
  change N.det = _
  split_ifs with h
  · have hc : σ.IsCycleOn (univ : Finset (Fin (m + 1))) := by
      exact ⟨by simp [σ.bijective.bijOn_univ], fun x _ y _ => (h x).symm.trans (h y)⟩
    let f : Fin (m + 1) → Fin (m + 1) := fun i => (σ ^ (i : ℕ)) 0
    have hf : Surjective f := by
      intro i
      obtain ⟨a, ha, he⟩ := hc.exists_pow_eq (mem_univ (0 : Fin (m + 1))) (mem_univ i)
      exact ⟨⟨a, by simpa using ha⟩, he⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf)
    have he0 : e 0 = 0 := by change f 0 = 0; simp [f]
    have hσe (i : Fin (m + 1)) : σ (e i) = e (finRotate (m + 1) i) := by
      change σ (f i) = f (finRotate (m + 1) i)
      by_cases hi : i = Fin.last m
      · subst i
        rw [finRotate_last]
        change σ ((σ ^ m) 0) = (σ ^ (0 : ℕ)) 0
        rw [← Perm.mul_apply, ← pow_succ']
        simpa using hc.pow_card_apply (mem_univ (0 : Fin (m + 1)))
      · simp only [f, coe_finRotate_of_ne_last hi, pow_succ', Perm.mul_apply]
    have hlt (i j : Fin (m + 1)) (hj0 : j ≠ 0) (hj : j ≤ i) :
        finRotate (m + 1) i ≠ j := by
      intro he
      by_cases hlast : i = Fin.last m
      · subst i
        exact hj0 (by simpa using he.symm)
      · have hv := congrArg Fin.val he
        rw [coe_finRotate_of_ne_last hlast] at hv
        change j.val ≤ i.val at hj
        omega
    let B := N.submatrix e e
    have hB (i j : Fin m) : B i.succ j.succ =
        (if i = j then 1 else 0) - (if finRotate (m + 1) i.succ = j.succ then 1 else 0) := by
      have hei : e i.succ ≠ 0 := by
        rw [← he0]
        exact e.injective.ne (Fin.succ_ne_zero i)
      simp [B, N, A, pmat, Matrix.updateRow_apply, hei, hσe]
    have hBdet : (minor B).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular]
      · apply Finset.prod_eq_one
        intro i _
        change B i.succ i.succ = 1
        rw [hB, if_pos rfl, if_neg (hlt _ _ (Fin.succ_ne_zero i) le_rfl), sub_zero]
      · intro i j hij
        have hji : j ≤ i := le_of_lt hij
        have hij' : i ≠ j := (ne_of_lt hij).symm
        change B i.succ j.succ = 0
        rw [hB, if_neg hij', if_neg (hlt _ _ (Fin.succ_ne_zero j)
          (Fin.succ_le_succ_iff.mpr hji)), sub_zero]
    have hB0 (j : Fin (m + 1)) : B 0 j = if j = 0 then 1 else 0 := by
      have he (k : Fin (m + 1)) : e k = 0 ↔ k = 0 := by
        exact ⟨fun h => e.injective (h.trans he0.symm), fun h => h ▸ he0⟩
      simp [B, N, Matrix.updateRow_apply, he]
    rw [← Matrix.det_submatrix_equiv_self e N]
    change B.det = 1
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simpa [hB0, Fin.zero_succAbove] using hBdet
    · intro j _ hj
      simp [hB0, hj]
    · simp
  · push Not at h
    obtain ⟨a, ha⟩ := h
    let v : Fin (m + 1) → K := fun i => if σ.SameCycle 0 i then 0 else 1
    have hv0 : v 0 = 0 := by simp [v, Perm.SameCycle.rfl]
    have hvne : v ≠ 0 := by
      intro he
      have hv := congrFun he a
      simp [v, ha] at hv
    have heq (i : Fin (m + 1)) : v (σ i) = v i := by
      have hi : σ.SameCycle i (σ i) := ⟨1, by simp⟩
      exact if_congr ⟨fun h => h.trans hi.symm, fun h => h.trans hi⟩ rfl rfl
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hvne, ?_⟩
    ext i
    by_cases hi : i = 0
    · subst i
      simp [N, Matrix.mulVec, dotProduct, Matrix.updateRow_apply, ite_mul, hv0]
    · have hrow : N i = A i := Matrix.updateRow_ne hi
      change dotProduct (N i) v = 0
      rw [hrow]
      change (A *ᵥ v) i = _
      simp [A, Matrix.sub_mulVec, pmat_mulVec, heq]


private theorem trunc_left {K : Type*} [Field K] {m : ℕ} (σ : Perm (Fin (m + 1)))
    (i j : Fin m) : trunc K σ i (Sum.inl j) = if i = j then 1 else 0 := by
  classical
  rcases Fin.eq_zero_or_eq_succ (σ i.succ) with h | ⟨k, h⟩ <;>
    simp [trunc, h, L, R, Pi.single_apply, eq_comm]

private theorem trunc_right {K : Type*} [Field K] {m : ℕ} (σ : Perm (Fin (m + 1)))
    (i j : Fin m) : trunc K σ i (Sum.inr j) = pmat K σ i.succ j.succ := by
  classical
  rcases Fin.eq_zero_or_eq_succ (σ i.succ) with h | ⟨k, h⟩
  · simp [trunc, h, L, pmat, (Fin.succ_ne_zero j).symm]
  · simp [trunc, h, L, R, pmat, Pi.single_apply, eq_comm]

private theorem kernel_det {K : Type*} [Field K] {m : ℕ}
    (σ τ : Perm (Fin (m + 1))) :
    kernelMatrix K m σ τ = (minor (pmat K σ - pmat K τ)).det := by
  classical
  unfold kernelMatrix
  rw [Matrix.of_apply, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  ext i j
  change dualSwap K m (trunc K τ⁻¹ j) (trunc K σ i) =
    pmat K σ i.succ j.succ - pmat K τ i.succ j.succ
  have he (k : Fin (m + 1)) : τ⁻¹ j.succ = k ↔ τ k = j.succ := by
    change τ.symm j.succ = k ↔ τ k = j.succ
    rw [τ.symm_apply_eq, eq_comm]
  rcases Fin.eq_zero_or_eq_succ (τ⁻¹ j.succ) with h | ⟨k, h⟩
  · have hne : τ i.succ ≠ j.succ := by
      intro hi
      have hh := (he i.succ).mpr hi
      rw [h] at hh
      exact Fin.succ_ne_zero i hh.symm
    rw [trunc, h]
    simp only [Fin.cases_zero, add_zero, dualSwap_L, trunc_right]
    simp [pmat, hne]
  · have hiff : τ i.succ = j.succ ↔ i = k := by
      rw [← he, h, Fin.succ_inj, eq_comm]
    rw [trunc, h]
    simp only [Fin.cases_succ, map_add, LinearMap.add_apply, dualSwap_L, dualSwap_R,
      trunc_left, trunc_right, ← sub_eq_add_neg]
    simp [pmat, hiff]

private theorem det_difference {K : Type*} [Field K] {m : ℕ}
    (σ τ : Perm (Fin (m + 1))) :
    (minor (pmat K σ - pmat K τ)).det =
      ((Perm.sign σ : ℤ) : K) *
        (minor (pmat K (1 : Perm (Fin (m + 1))) - pmat K (σ⁻¹ * τ))).det := by
  classical
  let D := pmat K σ - pmat K τ
  let A := pmat K (1 : Perm (Fin (m + 1))) - pmat K (σ⁻¹ * τ)
  let N := D.updateRow 0 (fun j => if j = 0 then 1 else 0)
  have he (i j : Fin (m + 1)) : τ i = σ j ↔ (σ⁻¹ * τ) i = j := by
    change τ i = σ j ↔ σ.symm (τ i) = j
    rw [σ.symm_apply_eq]
  have hN : N.submatrix id σ = A.updateRow 0 (fun j => if j = σ.symm 0 then 1 else 0) := by
    ext i j
    by_cases hi : i = 0
    · simp [N, Matrix.updateRow_apply, hi, σ.eq_symm_apply]
    · simp [N, D, A, pmat, Matrix.updateRow_apply, hi, he]; rfl
  have hdet : (N.submatrix id σ).det = (minor A).det :=
    hN ▸ det_update_root A (pmat_difference_sum 1 (σ⁻¹ * τ)) _
  change (minor D).det = _ * (minor A).det
  rw [← det_update_root D (pmat_difference_sum σ τ) 0, ← hdet]
  have hh : (N.submatrix id σ).submatrix id (⇑(σ⁻¹ : Perm (Fin (m + 1)))) = N := by
    ext i j
    simp
  change N.det = _
  calc
    N.det = ((N.submatrix id σ).submatrix id (⇑(σ⁻¹ : Perm (Fin (m + 1))))).det :=
      congrArg Matrix.det hh.symm
    _ = _ := by rw [Matrix.det_permute', Perm.sign_inv]

private theorem adj_rank {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 2 ≤ m + 1) :
    (S_mo_334899.adj (m + 1) K).rank = (m + m).choose m := by
  classical
  let d : Perm (Fin (m + 1)) → K := fun σ => ((Perm.sign σ : ℤ) : K)
  have he : kernelMatrix K m = Matrix.diagonal d * S_mo_334899.adj (m + 1) K := by
    ext σ τ
    rw [kernel_det, Matrix.diagonal_mul, det_difference, det_cycle hm]
    rfl
  have hd : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun σ _ =>
      ((Units.isUnit (Perm.sign σ)).map (Int.castRingHom K)).ne_zero)
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ (S_mo_334899.adj (m + 1) K) hd, ← he]
  exact kernel_rank h2 m


end OMA

theorem OMA.solution : type_of% @OMA.S_mo_334899.main := by
  intro n p hn hp hp2
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).not
    simpa using hh.mpr (fun h => (Nat.dvd_prime Nat.prime_two).mp h |>.elim hp.ne_one hp2)
  cases n with
  | zero => omega
  | succ m => rw [OMA.adj_rank h2 hn, OMA.adj_rank (K := ℚ) (by norm_num) hn]
