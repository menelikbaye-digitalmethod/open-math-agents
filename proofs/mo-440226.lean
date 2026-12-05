import OMAStatements.S_mo_440226
import Mathlib

namespace OMA.P_mo_440226

/-!
## Part 1: Existence of a Darboux `ℤ`-basis for any skew bilinear form on `ℤ^{2n}`
-/

private lemma darboux_basis_exists :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = 2 * n →
      ∀ (ω : LinearMap.BilinForm ℤ M),
        (∀ x y, ω x y = -ω y x) →
        ∃ (b : Module.Basis (Fin n ⊕ Fin n) ℤ M) (δ : Fin n → ℤ),
          (∀ i, 0 ≤ δ i) ∧
          (∀ i j : Fin n, i ≤ j → δ i ∣ δ j) ∧
          (∀ i j : Fin n, ω (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
          (∀ i j : Fin n, ω (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
          (∀ i j : Fin n, ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then δ i else 0) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ hdim ω _
    let b0 := Module.Free.chooseBasis ℤ M
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 0 := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hdim, mul_zero]
    let e : Module.Free.ChooseBasisIndex ℤ M ≃ Fin 0 ⊕ Fin 0 :=
      Fintype.equivOfCardEq (by simp [hcard])
    refine ⟨b0.reindex e, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro i; exact Fin.elim0 i
  | succ n ih =>
    intro M _ _ _ hdim ω hskew
    classical
    have hdiag : ∀ x : M, ω x x = 0 := fun x => by linarith [hskew x x]
    let Spos : Set ℕ := {k : ℕ | 0 < k ∧ ∃ x y : M, ω x y = (k : ℤ)}
    by_cases hS : Spos.Nonempty
    · let d : ℕ := Nat.find hS
      have hd_spec : 0 < d ∧ ∃ x y : M, ω x y = (d : ℤ) := Nat.find_spec hS
      have hd_pos : 0 < d := hd_spec.1
      have hd_posZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_pos
      have hd_neZ : (d : ℤ) ≠ 0 := ne_of_gt hd_posZ
      obtain ⟨u, v, huv⟩ := hd_spec.2
      have hvu : ω v u = -(d : ℤ) := by rw [hskew v u, huv]
      have hmin : ∀ x y : M, 0 < ω x y → (d : ℤ) ≤ ω x y := by
        intro x y hxy
        by_contra hlt
        push Not at hlt
        have hk_pos : 0 < (ω x y).toNat := by omega
        have hk_lt : (ω x y).toNat < d := by omega
        have hk_eq : ((ω x y).toNat : ℤ) = ω x y := Int.toNat_of_nonneg (le_of_lt hxy)
        exact Nat.find_min hS hk_lt ⟨hk_pos, x, y, hk_eq.symm⟩
      have hdvd_u : ∀ w : M, (d : ℤ) ∣ ω u w := by
        intro w
        set q := ω u w / (d : ℤ)
        set r := ω u w % (d : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_neZ
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_posZ
        have hdiv : (d : ℤ) * q + r = ω u w := Int.mul_ediv_add_emod (ω u w) (d : ℤ)
        have hr_eq : ω u (w - q • v) = r := by
          rw [map_sub, map_smul, smul_eq_mul, huv]
          linarith
        have hr0 : r = 0 := by
          by_contra hne
          have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
          have := hmin u (w - q • v) (by rw [hr_eq]; exact hr_pos)
          linarith
        exact Int.dvd_iff_emod_eq_zero.mpr hr0
      have hdvd_v : ∀ w : M, (d : ℤ) ∣ ω v w := by
        intro w
        set q := ω v w / (d : ℤ)
        set r := ω v w % (d : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_neZ
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_posZ
        have hdiv : (d : ℤ) * q + r = ω v w := Int.mul_ediv_add_emod (ω v w) (d : ℤ)
        have hr_eq : ω v (w + q • u) = r := by
          rw [map_add, map_smul, smul_eq_mul, hvu]
          linarith
        have hr0 : r = 0 := by
          by_contra hne
          have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
          have := hmin v (w + q • u) (by rw [hr_eq]; exact hr_pos)
          linarith
        exact Int.dvd_iff_emod_eq_zero.mpr hr0
      have hdvd_wv : ∀ w : M, (d : ℤ) ∣ ω w v := by
        intro w
        rw [hskew w v]
        exact dvd_neg.mpr (hdvd_v w)
      let L' : Submodule ℤ M := LinearMap.ker (ω u) ⊓ LinearMap.ker (ω v)
      have hL'_mem : ∀ {w : M}, w ∈ L' ↔ ω u w = 0 ∧ ω v w = 0 := fun {_} => by
        simp [L']
      let ψ : ((ℤ × ℤ) × L') →ₗ[ℤ] M :=
        { toFun := fun p => p.1.1 • u + p.1.2 • v + (p.2 : M)
          map_add' := fun p q => by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
            abel
          map_smul' := fun c p => by
            simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
              smul_add, smul_eq_mul, mul_smul] }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨⟨a, b⟩, ⟨w, hw⟩⟩ h0
        have hw' := hL'_mem.mp hw
        have h1 : ω (a • u + b • v + w) v = 0 := by
          change ω (ψ ((a, b), ⟨w, hw⟩)) v = 0
          rw [h0, map_zero, LinearMap.zero_apply]
        have h1' : a * (d : ℤ) = 0 := by
          have hwv : ω w v = 0 := by rw [hskew w v, hw'.2, neg_zero]
          simpa [map_add, map_smul, huv, hdiag v, hwv] using h1
        have ha : a = 0 := (mul_eq_zero.mp h1').resolve_right hd_neZ
        have h2 : ω u (a • u + b • v + w) = 0 := by
          change ω u (ψ ((a, b), ⟨w, hw⟩)) = 0
          rw [h0, map_zero]
        have h2' : b * (d : ℤ) = 0 := by
          simpa [map_add, map_smul, huv, hdiag u, hw'.1] using h2
        have hb : b = 0 := (mul_eq_zero.mp h2').resolve_right hd_neZ
        have hw0 : w = 0 := by
          have : a • u + b • v + w = 0 := h0
          simpa [ha, hb] using this
        ext
        · exact ha
        · exact hb
        · exact hw0
      have hψ_surj : Function.Surjective ψ := by
        intro w
        obtain ⟨a, ha⟩ := hdvd_wv w
        obtain ⟨b, hb⟩ := hdvd_u w
        let w' : M := w - a • u - b • v
        have hw' : w' ∈ L' := by
          rw [hL'_mem]
          constructor
          · simp only [w', map_sub, map_smul, smul_eq_mul, hdiag u, huv, hb]
            ring
          · have hvw : ω v w = -((d : ℤ) * a) := by rw [hskew v w, ha]
            simp only [w', map_sub, map_smul, smul_eq_mul, hvu, hdiag v, hvw]
            ring
        refine ⟨((a, b), ⟨w', hw'⟩), ?_⟩
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, w']
        abel
      let e : ((ℤ × ℤ) × L') ≃ₗ[ℤ] M := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
      have hL'_fin : Module.Finite ℤ L' := inferInstance
      have hL'_free : Module.Free ℤ L' := inferInstance
      have hL'_dim : Module.finrank ℤ L' = 2 * n := by
        have hr : Module.finrank ℤ ((ℤ × ℤ) × L') = 2 * (n + 1) := by
          rw [e.finrank_eq, hdim]
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hr
        omega
      let ω' : LinearMap.BilinForm ℤ L' := ω.comp L'.subtype L'.subtype
      have hskew' : ∀ x y : L', ω' x y = -ω' y x := fun x y => hskew x y
      obtain ⟨b', δ', hδ'_nonneg, hδ'_dvd, hll', hrr', hlr'⟩ := ih L' hL'_dim ω' hskew'
      let bZ : Module.Basis Unit ℤ ℤ := Module.Basis.singleton Unit ℤ
      let b0 : Module.Basis ((Unit ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) ℤ ((ℤ × ℤ) × L') :=
        (bZ.prod bZ).prod b'
      let idxEquiv : ((Unit ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
        { toFun := fun
            | Sum.inl (Sum.inl ()) => Sum.inl 0
            | Sum.inl (Sum.inr ()) => Sum.inr 0
            | Sum.inr (Sum.inl i) => Sum.inl i.succ
            | Sum.inr (Sum.inr i) => Sum.inr i.succ
          invFun := fun
            | Sum.inl i => Fin.cases (Sum.inl (Sum.inl ())) (fun j => Sum.inr (Sum.inl j)) i
            | Sum.inr i => Fin.cases (Sum.inl (Sum.inr ())) (fun j => Sum.inr (Sum.inr j)) i
          left_inv := by
            rintro ((⟨⟩ | ⟨⟩) | (i | i)) <;> rfl
          right_inv := by
            rintro (i | i) <;> refine Fin.cases rfl (fun j => rfl) i }
      let b : Module.Basis (Fin (n + 1) ⊕ Fin (n + 1)) ℤ M := (b0.map e).reindex idxEquiv
      have he_apply : ∀ p, e p = ψ p := fun _ => rfl
      have hb_inl0 : b (Sum.inl 0) = u := by
        simp [b, b0, bZ, idxEquiv, he_apply, ψ]
      have hb_inr0 : b (Sum.inr 0) = v := by
        simp [b, b0, bZ, idxEquiv, he_apply, ψ]
      have hb_inlS : ∀ i : Fin n, b (Sum.inl i.succ) = (b' (Sum.inl i) : M) := by
        intro i
        simp [b, b0, idxEquiv, he_apply, ψ]
      have hb_inrS : ∀ i : Fin n, b (Sum.inr i.succ) = (b' (Sum.inr i) : M) := by
        intro i
        simp [b, b0, idxEquiv, he_apply, ψ]
      let δ : Fin (n + 1) → ℤ := Fin.cons (d : ℤ) δ'
      have hd_dvd_δ' : ∀ j : Fin n, (d : ℤ) ∣ δ' j := by
        intro j
        set x : L' := b' (Sum.inl j)
        set y : L' := b' (Sum.inr j)
        have hx := hL'_mem.mp x.2
        have hy := hL'_mem.mp y.2
        have hxy : ω (x : M) (y : M) = δ' j := by
          have := hlr' j j
          simpa [ω', x, y] using this
        have hxv : ω (x : M) v = 0 := by rw [hskew (x : M) v, hx.2, neg_zero]
        set q := δ' j / (d : ℤ)
        set r := δ' j % (d : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_neZ
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_posZ
        have hdiv : (d : ℤ) * q + r = δ' j := Int.mul_ediv_add_emod (δ' j) (d : ℤ)
        have hr_eq : ω (u + (x : M)) ((-q) • v + (y : M)) = r := by
          simp only [map_add, LinearMap.add_apply, map_smul, smul_eq_mul, huv, hy.1, hxv, hxy]
          linarith
        have hr0 : r = 0 := by
          by_contra hne
          have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
          have := hmin (u + (x : M)) ((-q) • v + (y : M)) (by rw [hr_eq]; exact hr_pos)
          linarith
        exact Int.dvd_iff_emod_eq_zero.mpr hr0
      refine ⟨b, δ, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Nat.cast_nonneg d
        · exact hδ'_nonneg j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; exact dvd_refl _
        · intro _; exact hd_dvd_δ' j'
        · intro hij; exact absurd hij (by simp)
        · intro hij; exact hδ'_dvd i' j' (Fin.succ_le_succ_iff.mp hij)
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hb_inl0, hdiag u]
        · rw [hb_inl0, hb_inlS]; exact (hL'_mem.mp (b' (Sum.inl j')).2).1
        · rw [hb_inlS, hb_inl0, hskew]; rw [(hL'_mem.mp (b' (Sum.inl i')).2).1, neg_zero]
        · rw [hb_inlS, hb_inlS]; exact hll' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hb_inr0, hdiag v]
        · rw [hb_inr0, hb_inrS]; exact (hL'_mem.mp (b' (Sum.inr j')).2).2
        · rw [hb_inrS, hb_inr0, hskew]; rw [(hL'_mem.mp (b' (Sum.inr i')).2).2, neg_zero]
        · rw [hb_inrS, hb_inrS]; exact hrr' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [hb_inl0, hb_inr0, huv, δ]
        · simp [hb_inl0, hb_inrS, (hL'_mem.mp (b' (Sum.inr j')).2).1, (Fin.succ_ne_zero j').symm]
        · rw [hb_inlS, hb_inr0, hskew, (hL'_mem.mp (b' (Sum.inl i')).2).2, neg_zero]
          simp
        · rw [hb_inlS, hb_inrS]
          have := hlr' i' j'
          simpa [ω', δ] using this
    · have hzero : ∀ x y : M, ω x y = 0 := by
        intro x y
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos : 0 < ω y x := by rw [hskew y x]; linarith
          exact hS ⟨(ω y x).toNat, by omega, y, x, (Int.toNat_of_nonneg (le_of_lt hpos)).symm⟩
        · exact hS ⟨(ω x y).toNat, by omega, x, y, (Int.toNat_of_nonneg (le_of_lt hgt)).symm⟩
      let b0 := Module.Free.chooseBasis ℤ M
      have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) =
          Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hdim]
        simp [two_mul]
      let b : Module.Basis (Fin (n + 1) ⊕ Fin (n + 1)) ℤ M :=
        b0.reindex (Fintype.equivOfCardEq hcard)
      refine ⟨b, fun _ => 0, fun _ => le_refl 0, fun _ _ _ => dvd_refl 0, ?_, ?_, ?_⟩
      · intro i j; exact hzero _ _
      · intro i j; exact hzero _ _
      · intro i j; simp [hzero]

/-!
## Part 2: Rado's Transversal Theorem on Pairs & Symplectic Swap
-/

private lemma finrank_map_mkQ_add_of_le {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {U W : Submodule ℂ V} (hUW : U ≤ W) :
    Module.finrank ℂ (W.map U.mkQ) + Module.finrank ℂ U = Module.finrank ℂ W := by
  let f : W →ₗ[ℂ] V ⧸ U := U.mkQ.comp W.subtype
  have hrange : LinearMap.range f = W.map U.mkQ := by
    ext x
    simp [f, Submodule.mem_map]
  let eKer : U ≃ₗ[ℂ] LinearMap.ker f :=
    { toFun := fun x => ⟨⟨x.1, hUW x.2⟩, by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero U).mpr x.2⟩
      invFun := fun y => ⟨y.1.1, (Submodule.Quotient.mk_eq_zero U).mp y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, ← eKer.finrank_eq] at hrn
  exact hrn

private lemma finrank_le_finrank_map_mkQ_add {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (U W : Submodule ℂ V) :
    Module.finrank ℂ W ≤ Module.finrank ℂ (W.map U.mkQ) + Module.finrank ℂ U := by
  let f : W →ₗ[ℂ] V ⧸ U := U.mkQ.comp W.subtype
  have hrange : LinearMap.range f = W.map U.mkQ := by
    ext x
    simp [f, Submodule.mem_map]
  let g : LinearMap.ker f →ₗ[ℂ] U :=
    { toFun := fun y => ⟨y.1.1, (Submodule.Quotient.mk_eq_zero U).mp y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hval : x.1.1 = y.1.1 := congrArg (Subtype.val : U → V) hxy
    exact Subtype.ext (Subtype.ext hval)
  have hker_le : Module.finrank ℂ (LinearMap.ker f) ≤ Module.finrank ℂ U :=
    LinearMap.finrank_le_finrank_of_injective hg_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at hrn
  omega

private lemma rado_pairs :
    ∀ (k : ℕ) (ι : Type) [Fintype ι],
      Fintype.card ι = k →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
        (a b : ι → V),
        (∀ S : Finset ι,
          S.card ≤ Module.finrank ℂ (Submodule.span ℂ ((a '' (S : Set ι)) ∪ (b '' (S : Set ι))))) →
        ∃ c : ι → Bool, LinearIndependent ℂ (fun i => if c i then a i else b i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro ι _ hcard V _ _ _ a b hRado
    classical
    by_cases hk0 : k = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hk0)
      exact ⟨fun _ => true, linearIndependent_empty_type⟩
    · let pSpan : Finset ι → Submodule ℂ V := fun S =>
        Submodule.span ℂ ((a '' (S : Set ι)) ∪ (b '' (S : Set ι)))
      have hpSpan_union : ∀ S T : Finset ι, pSpan (S ∪ T) = pSpan S ⊔ pSpan T := by
        intro S T
        simp only [pSpan, Finset.coe_union, Set.image_union]
        rw [Set.union_union_union_comm, Submodule.span_union]
      by_cases hTight : ∃ S : Finset ι, S.Nonempty ∧ S.card < k ∧ Module.finrank ℂ (pSpan S) = S.card
      · obtain ⟨S, hS_ne, hS_lt, hS_eq⟩ := hTight
        let U : Submodule ℂ V := pSpan S
        -- Apply IH to ι₁ = {i // i ∈ S}
        let ι₁ := {i : ι // i ∈ S}
        have hcard₁ : Fintype.card ι₁ = S.card := Fintype.card_coe S
        have hRado₁ : ∀ T : Finset ι₁,
            T.card ≤ Module.finrank ℂ
              (Submodule.span ℂ (((a ∘ Subtype.val) '' (T : Set ι₁)) ∪
                ((b ∘ Subtype.val) '' (T : Set ι₁)))) := by
          intro T
          let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT' : T'.card = T.card := Finset.card_map _
          have hset : ((a ∘ Subtype.val) '' (T : Set ι₁)) ∪ ((b ∘ Subtype.val) '' (T : Set ι₁)) =
              (a '' (T' : Set ι)) ∪ (b '' (T' : Set ι)) := by
            simp only [T', Finset.coe_map, Function.Embedding.coeFn_mk]
            rw [Set.image_comp, Set.image_comp]
          rw [hset, ← hT']
          exact hRado T'
        obtain ⟨c₁, hc₁⟩ := ih S.card hS_lt ι₁ hcard₁ V (a ∘ Subtype.val) (b ∘ Subtype.val) hRado₁
        -- Apply IH to ι₂ = {i // i ∉ S} in V ⧸ U
        let ι₂ := {i : ι // i ∉ S}
        have hcard₂ : Fintype.card ι₂ = k - S.card := by
          rw [Fintype.card_subtype_compl, hcard, Fintype.card_coe]
        have hcard₂_lt : k - S.card < k := by
          have : 0 < S.card := hS_ne.card_pos
          omega
        have hRado₂ : ∀ T : Finset ι₂,
            T.card ≤ Module.finrank ℂ
              (Submodule.span ℂ (((U.mkQ ∘ a ∘ Subtype.val) '' (T : Set ι₂)) ∪
                ((U.mkQ ∘ b ∘ Subtype.val) '' (T : Set ι₂)))) := by
          intro T
          let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT' : T'.card = T.card := Finset.card_map _
          have hdisj : Disjoint S T' := by
            rw [Finset.disjoint_right]
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, hEq⟩
            exact hEq ▸ hy
          have hmap : Submodule.span ℂ (((U.mkQ ∘ a ∘ Subtype.val) '' (T : Set ι₂)) ∪
                ((U.mkQ ∘ b ∘ Subtype.val) '' (T : Set ι₂))) = (pSpan (S ∪ T')).map U.mkQ := by
            rw [hpSpan_union, Submodule.map_sup]
            have hU0 : U.map U.mkQ = ⊥ := by
              rw [Submodule.eq_bot_iff]
              rintro _ ⟨x, hx, rfl⟩
              exact (Submodule.Quotient.mk_eq_zero U).mpr hx
            change _ = U.map U.mkQ ⊔ (pSpan T').map U.mkQ
            rw [hU0, bot_sup_eq]
            simp only [pSpan, Submodule.map_span, Set.image_union, Set.image_comp, T',
              Finset.coe_map, Function.Embedding.coeFn_mk]
          rw [hmap]
          have hUW : U ≤ pSpan (S ∪ T') := by
            rw [hpSpan_union]
            exact le_sup_left
          have hrn := finrank_map_mkQ_add_of_le hUW
          have hST := hRado (S ∪ T')
          rw [Finset.card_union_of_disjoint hdisj, hT'] at hST
          change S.card + T.card ≤ Module.finrank ℂ (pSpan (S ∪ T')) at hST
          change Module.finrank ℂ ((pSpan (S ∪ T')).map U.mkQ) + Module.finrank ℂ (pSpan S) =
            Module.finrank ℂ (pSpan (S ∪ T')) at hrn
          omega
        obtain ⟨c₂, hc₂⟩ := ih (k - S.card) hcard₂_lt ι₂ hcard₂ (V ⧸ U)
          (U.mkQ ∘ a ∘ Subtype.val) (U.mkQ ∘ b ∘ Subtype.val) hRado₂
        -- Combine c₁ and c₂
        let c : ι → Bool := fun i => if h : i ∈ S then c₁ ⟨i, h⟩ else c₂ ⟨i, h⟩
        refine ⟨c, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmemU : ∀ i : ι₁, (if c₁ i then a i.1 else b i.1) ∈ U := by
          intro i
          cases c₁ i
          · exact Submodule.subset_span (Or.inr ⟨i.1, i.2, rfl⟩)
          · exact Submodule.subset_span (Or.inl ⟨i.1, i.2, rfl⟩)
        have hsum1 : ∑ i ∈ S, g i • (if c i then a i else b i) =
            ∑ i : ι₁, g i.1 • (if c₁ i then a i.1 else b i.1) := by
          rw [← Finset.sum_coe_sort S (fun i => g i • (if c i then a i else b i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [c, i.2]
        have hsum2 : ∑ i ∈ Sᶜ, g i • (if c i then a i else b i) =
            ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1) := by
          rw [Finset.sum_subtype Sᶜ (fun _ => Finset.mem_compl)
            (fun i => g i • (if c i then a i else b i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [c, i.2]
        have hsplit : ∑ i : ι, g i • (if c i then a i else b i) =
            (∑ i : ι₁, g i.1 • (if c₁ i then a i.1 else b i.1)) +
            (∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1)) := by
          rw [← hsum1, ← hsum2, Finset.sum_add_sum_compl S]
        rw [hsplit] at hg
        have hg₂ : ∀ i : ι₂, g i.1 = 0 := by
          have hπ : U.mkQ ((∑ i : ι₁, g i.1 • (if c₁ i then a i.1 else b i.1)) +
              (∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1))) = 0 := by
            rw [hg, map_zero]
          have hπ1 : U.mkQ (∑ i : ι₁, g i.1 • (if c₁ i then a i.1 else b i.1)) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (hmemU i)
          rw [map_add, hπ1, zero_add, map_sum] at hπ
          have hπ' : ∑ i : ι₂, g i.1 •
              (if c₂ i then (U.mkQ ∘ a ∘ Subtype.val) i else (U.mkQ ∘ b ∘ Subtype.val) i) = 0 := by
            refine Eq.trans ?_ hπ
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
            cases c₂ i <;> rfl
          exact (Fintype.linearIndependent_iff.mp hc₂) (fun i => g i.1) hπ'
        have hg₁ : ∀ i : ι₁, g i.1 = 0 := by
          have hs2 : ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hg₂ i, zero_smul]
          rw [hs2, add_zero] at hg
          exact (Fintype.linearIndependent_iff.mp hc₁) (fun i => g i.1) hg
        intro i
        by_cases hi : i ∈ S
        · exact hg₁ ⟨i, hi⟩
        · exact hg₂ ⟨i, hi⟩
      · -- Case B: No proper nonempty tight subset
        have hNoTight : ∀ S : Finset ι, S.Nonempty → S.card < k →
            S.card + 1 ≤ Module.finrank ℂ (pSpan S) := by
          intro S hSne hSlt
          have hge : S.card ≤ Module.finrank ℂ (pSpan S) := hRado S
          have hne : Module.finrank ℂ (pSpan S) ≠ S.card := fun heq => hTight ⟨S, hSne, hSlt, heq⟩
          omega
        have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨i₀⟩ := hne_ι
        have h1 : 1 ≤ Module.finrank ℂ (pSpan {i₀}) := by
          have := hRado {i₀}
          simpa only [Finset.card_singleton] using this
        have hnz : a i₀ ≠ 0 ∨ b i₀ ≠ 0 := by
          by_contra hboth
          push Not at hboth
          have hbot : pSpan {i₀} = ⊥ := by
            simp [pSpan, hboth.1, hboth.2]
          rw [hbot, finrank_bot] at h1
          omega
        let c₀ : Bool := if a i₀ ≠ 0 then true else false
        let v₀ : V := if c₀ then a i₀ else b i₀
        have hv₀ : v₀ ≠ 0 := by
          by_cases ha : a i₀ ≠ 0
          · simp [v₀, c₀, ha]
          · simp only [v₀, c₀, ha, ↓reduceIte, Bool.false_eq_true]
            exact hnz.resolve_left ha
        let U : Submodule ℂ V := Submodule.span ℂ {v₀}
        have hU_dim : Module.finrank ℂ U = 1 := finrank_span_singleton hv₀
        let ι₂ := {i : ι // i ≠ i₀}
        have hcard₂ : Fintype.card ι₂ = k - 1 := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun i : ι => i ≠ i₀) = Finset.univ.erase i₀ by
              ext x; simp,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
        have hcard₂_lt : k - 1 < k := by omega
        have hRado₂ : ∀ T : Finset ι₂,
            T.card ≤ Module.finrank ℂ
              (Submodule.span ℂ (((U.mkQ ∘ a ∘ Subtype.val) '' (T : Set ι₂)) ∪
                ((U.mkQ ∘ b ∘ Subtype.val) '' (T : Set ι₂)))) := by
          intro T
          by_cases hT : T.Nonempty
          · let T' : Finset ι := T.map ⟨Subtype.val, Subtype.val_injective⟩
            have hT' : T'.card = T.card := Finset.card_map _
            have hT'_ne : T'.Nonempty := hT.map
            have hi₀_not : i₀ ∉ T' := by
              intro hmem
              rcases Finset.mem_map.mp hmem with ⟨⟨y, hy⟩, _, hEq⟩
              exact hy hEq
            have hT'_lt : T'.card < k := by
              have hsub : T' ⊆ Finset.univ.erase i₀ := by
                intro x hx
                exact Finset.mem_erase.mpr ⟨fun heq => hi₀_not (heq ▸ hx), Finset.mem_univ x⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard] at hle
              omega
            have hbig := hNoTight T' hT'_ne hT'_lt
            have hmap : Submodule.span ℂ (((U.mkQ ∘ a ∘ Subtype.val) '' (T : Set ι₂)) ∪
                  ((U.mkQ ∘ b ∘ Subtype.val) '' (T : Set ι₂))) = (pSpan T').map U.mkQ := by
              simp only [pSpan, Submodule.map_span, Set.image_union, Set.image_comp, T',
                Finset.coe_map, Function.Embedding.coeFn_mk]
            rw [hmap]
            have hrn := finrank_le_finrank_map_mkQ_add U (pSpan T')
            rw [hU_dim] at hrn
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
            simp
        obtain ⟨c₂, hc₂⟩ := ih (k - 1) hcard₂_lt ι₂ hcard₂ (V ⧸ U)
          (U.mkQ ∘ a ∘ Subtype.val) (U.mkQ ∘ b ∘ Subtype.val) hRado₂
        let c : ι → Bool := fun i => if h : i = i₀ then c₀ else c₂ ⟨i, h⟩
        refine ⟨c, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, g i • (if c i then a i else b i) =
            ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1) := by
          rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀) (fun x => by simp)
            (fun i => g i • (if c i then a i else b i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [c, i.2]
        have hsplit : ∑ i : ι, g i • (if c i then a i else b i) =
            g i₀ • v₀ + ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum_erase]
          simp [c, v₀]
        rw [hsplit] at hg
        have hg₂ : ∀ i : ι₂, g i.1 = 0 := by
          have hπ : U.mkQ (g i₀ • v₀ + ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1)) = 0 := by
            rw [hg, map_zero]
          have hπ0 : U.mkQ (g i₀ • v₀) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.smul_mem U _ (Submodule.subset_span (Set.mem_singleton v₀))
          rw [map_add, hπ0, zero_add, map_sum] at hπ
          have hπ' : ∑ i : ι₂, g i.1 •
              (if c₂ i then (U.mkQ ∘ a ∘ Subtype.val) i else (U.mkQ ∘ b ∘ Subtype.val) i) = 0 := by
            refine Eq.trans ?_ hπ
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
            cases c₂ i <;> rfl
          exact (Fintype.linearIndependent_iff.mp hc₂) (fun i => g i.1) hπ'
        have hg₀ : g i₀ = 0 := by
          have hsum2 : ∑ i : ι₂, g i.1 • (if c₂ i then a i.1 else b i.1) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hg₂ i, zero_smul]
          rw [hsum2, add_zero] at hg
          exact (smul_eq_zero.mp hg).resolve_right hv₀
        intro i
        by_cases hi : i = i₀
        · exact hi ▸ hg₀
        · exact hg₂ ⟨i, hi⟩

end OMA.P_mo_440226

theorem OMA.solution : type_of% @OMA.S_mo_440226.main := by
  intro n Λ _ _ ω hskew
  classical
  have hfin : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have hfree : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have hdim : Module.finrank ℤ Λ = 2 * n := by
    rw [ZLattice.rank ℝ Λ]
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  obtain ⟨b, δ, hδ_nonneg, hδ_dvd, hll, hrr, hlr⟩ :=
    OMA.P_mo_440226.darboux_basis_exists n Λ hdim ω hskew
  -- Every `ℤ`-basis of `Λ` is an `ℝ`-basis of `Fin n → ℂ`
  let bR : Module.Basis (Fin n ⊕ Fin n) ℝ (Fin n → ℂ) := b.ofZLatticeBasis ℝ Λ
  let a : Fin n → (Fin n → ℂ) := fun i => (b (Sum.inl i) : Fin n → ℂ)
  let bvec : Fin n → (Fin n → ℂ) := fun i => (b (Sum.inr i) : Fin n → ℂ)
  -- Verify Rado's condition for `(a, bvec)` in `Fin n → ℂ`
  have hRado : ∀ S : Finset (Fin n),
      S.card ≤ Module.finrank ℂ (Submodule.span ℂ ((a '' (S : Set (Fin n))) ∪ (bvec '' (S : Set (Fin n))))) := by
    intro S
    let W : Submodule ℂ (Fin n → ℂ) :=
      Submodule.span ℂ ((a '' (S : Set (Fin n))) ∪ (bvec '' (S : Set (Fin n))))
    let f : {i : Fin n // i ∈ S} ⊕ {i : Fin n // i ∈ S} → (W.restrictScalars ℝ) := fun
      | Sum.inl i => ⟨a i.1, Submodule.subset_span (Or.inl ⟨i.1, i.2, rfl⟩)⟩
      | Sum.inr i => ⟨bvec i.1, Submodule.subset_span (Or.inr ⟨i.1, i.2, rfl⟩)⟩
    have hf_lin : LinearIndependent ℝ f := by
      let emb : {i : Fin n // i ∈ S} ⊕ {i : Fin n // i ∈ S} → Fin n ⊕ Fin n := fun
        | Sum.inl i => Sum.inl i.1
        | Sum.inr i => Sum.inr i.1
      have hemb : Function.Injective emb := by
        rintro (⟨i, _⟩ | ⟨i, _⟩) (⟨j, _⟩ | ⟨j, _⟩) h <;> simp [emb] at h <;> simp [h]
      have hcomp : ((W.restrictScalars ℝ).subtype ∘ f) = bR ∘ emb := by
        funext x
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [f, emb, bR, a]
        · simp [f, emb, bR, bvec]
      have hlin_val : LinearIndependent ℝ ((W.restrictScalars ℝ).subtype ∘ f) := by
        rw [hcomp]
        exact bR.linearIndependent.comp emb hemb
      exact LinearIndependent.of_comp (W.restrictScalars ℝ).subtype hlin_val
    have hcard_le : Fintype.card ({i : Fin n // i ∈ S} ⊕ {i : Fin n // i ∈ S}) ≤
        Module.finrank ℝ (W.restrictScalars ℝ) := hf_lin.fintype_card_le_finrank
    have hmul : Module.finrank ℝ (W.restrictScalars ℝ) = 2 * Module.finrank ℂ W := by
      have := Module.finrank_mul_finrank ℝ ℂ W
      rw [Complex.finrank_real_complex] at this
      exact this.symm
    rw [Fintype.card_sum, Fintype.card_coe, hmul] at hcard_le
    change S.card ≤ Module.finrank ℂ W
    omega
  obtain ⟨choice, hchoice_lin⟩ :=
    OMA.P_mo_440226.rado_pairs n (Fin n) (Fintype.card_fin n) (Fin n → ℂ) a bvec hRado
  -- Construct the symplectic swap automorphism of `Λ`
  let T_map : Λ →ₗ[ℤ] Λ := b.constr ℤ fun
    | Sum.inl i => if choice i then b (Sum.inl i) else b (Sum.inr i)
    | Sum.inr i => if choice i then b (Sum.inr i) else -b (Sum.inl i)
  let T_inv : Λ →ₗ[ℤ] Λ := b.constr ℤ fun
    | Sum.inl i => if choice i then b (Sum.inl i) else -b (Sum.inr i)
    | Sum.inr i => if choice i then b (Sum.inr i) else b (Sum.inl i)
  have hT1 : T_map.comp T_inv = LinearMap.id := by
    apply b.ext
    rintro (i | i) <;> cases hci : choice i
    · change T_map (T_inv (b (Sum.inl i))) = b (Sum.inl i)
      simp only [T_inv, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte, map_neg]
      simp only [T_map, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte, neg_neg]
    · change T_map (T_inv (b (Sum.inl i))) = b (Sum.inl i)
      simp only [T_inv, Module.Basis.constr_basis, hci, ↓reduceIte]
      simp only [T_map, Module.Basis.constr_basis, hci, ↓reduceIte]
    · change T_map (T_inv (b (Sum.inr i))) = b (Sum.inr i)
      simp only [T_inv, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte]
      simp only [T_map, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte]
    · change T_map (T_inv (b (Sum.inr i))) = b (Sum.inr i)
      simp only [T_inv, Module.Basis.constr_basis, hci, ↓reduceIte]
      simp only [T_map, Module.Basis.constr_basis, hci, ↓reduceIte]
  have hT2 : T_inv.comp T_map = LinearMap.id := by
    apply b.ext
    rintro (i | i) <;> cases hci : choice i
    · change T_inv (T_map (b (Sum.inl i))) = b (Sum.inl i)
      simp only [T_map, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte]
      simp only [T_inv, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte]
    · change T_inv (T_map (b (Sum.inl i))) = b (Sum.inl i)
      simp only [T_map, Module.Basis.constr_basis, hci, ↓reduceIte]
      simp only [T_inv, Module.Basis.constr_basis, hci, ↓reduceIte]
    · change T_inv (T_map (b (Sum.inr i))) = b (Sum.inr i)
      simp only [T_map, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte, map_neg]
      simp only [T_inv, Module.Basis.constr_basis, hci, Bool.false_eq_true, ↓reduceIte, neg_neg]
    · change T_inv (T_map (b (Sum.inr i))) = b (Sum.inr i)
      simp only [T_map, Module.Basis.constr_basis, hci, ↓reduceIte]
      simp only [T_inv, Module.Basis.constr_basis, hci, ↓reduceIte]
  let eT : Λ ≃ₗ[ℤ] Λ := LinearEquiv.ofLinearMap T_map T_inv hT1 hT2
  let b' : Module.Basis (Fin n ⊕ Fin n) ℤ Λ := b.map eT
  have hb'_inl : ∀ i : Fin n, b' (Sum.inl i) = if choice i then b (Sum.inl i) else b (Sum.inr i) := by
    intro i
    simp [b', eT, T_map]
  have hb'_inr : ∀ i : Fin n, b' (Sum.inr i) = if choice i then b (Sum.inr i) else -b (Sum.inl i) := by
    intro i
    simp [b', eT, T_map]
  refine ⟨b', δ, hδ_nonneg, hδ_dvd, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hb'_inl i, hb'_inl j]
    cases hci : choice i <;> cases hcj : choice j
    · exact hrr i j
    · have hij : j ≠ i := fun h => by rw [h, hci] at hcj; exact Bool.noConfusion hcj
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hskew, hlr j i, if_neg hij, neg_zero]
    · have hij : i ≠ j := fun h => by rw [h, hcj] at hci; exact Bool.noConfusion hci
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hlr i j, if_neg hij]
    · exact hll i j
  · intro i j
    rw [hb'_inr i, hb'_inr j]
    cases hci : choice i <;> cases hcj : choice j
    · simp [hll i j]
    · have hij : i ≠ j := fun h => by rw [h, hcj] at hci; exact Bool.noConfusion hci
      simp [hlr i j, hij]
    · have hij : j ≠ i := fun h => by rw [h, hci] at hcj; exact Bool.noConfusion hcj
      simp [hskew (b (Sum.inr i)) (b (Sum.inl j)), hlr j i, hij]
    · exact hrr i j
  · intro i j
    rw [hb'_inl i, hb'_inr j]
    cases hci : choice i <;> cases hcj : choice j
    · simp only [Bool.false_eq_true, ↓reduceIte, map_neg]
      rw [hskew (b (Sum.inr i)) (b (Sum.inl j)), neg_neg, hlr j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · have hij : i ≠ j := fun h => by rw [h, hcj] at hci; exact Bool.noConfusion hci
      simp [hrr i j, hij]
    · have hij : i ≠ j := fun h => by rw [h, hcj] at hci; exact Bool.noConfusion hci
      simp [hll i j, hij]
    · exact hlr i j
  · have heq : (fun i : Fin n => (b' (Sum.inl i) : Fin n → ℂ)) =
        (fun i => if choice i then a i else bvec i) := by
      funext i
      rw [hb'_inl i]
      cases choice i <;> rfl
    rw [heq]
    exact hchoice_lin
