import OMAStatements.S_arxiv_2111_10976
import Mathlib

open scoped BigOperators

namespace OMA.R_arxiv_2111_10976_R1

open OMA.S_arxiv_2111_10976

/-- Open core (`C_1` to `C_1'` for mixed-degree systems over non-algebraically-closed fields):
over any non-algebraically-closed quasi-algebraically closed field `F`, any system of `k`
homogeneous forms of positive degrees `e i` in `m > ∑ i, e i` variables has a nontrivial
common zero. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], QuasiAlgebraicallyClosed F → ¬ IsAlgClosed F →
    ∀ (m k : ℕ) (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ),
      (∀ i, 0 < e i) → (∀ i, (f i).IsHomogeneous (e i)) →
      (∑ i : Fin k, e i) < m →
      ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0

/-- Algebraically closed case: over any algebraically closed field `F`, any system of `k`
homogeneous forms of positive degrees `e i` in `m > k` variables has a nontrivial
common zero. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F], IsAlgClosed F →
    ∀ (m k : ℕ) (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ),
      (∀ i, 0 < e i) → (∀ i, (f i).IsHomogeneous (e i)) →
      k < m →
      ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0

section CountableSubfield

universe u

private lemma countable_subfield_closure {F : Type u} [Field F] {S : Set F} (hS : S.Countable) :
    (Subfield.closure S : Set F).Countable := by
  let step : Set F → Set F := fun A =>
    A ∪ ((fun p : F × F => p.1 + p.2) '' (A ×ˢ A)) ∪
        ((fun a : F => -a) '' A) ∪
        ((fun p : F × F => p.1 * p.2) '' (A ×ˢ A)) ∪
        ((fun a : F => a⁻¹) '' A)
  let T : ℕ → Set F := Nat.rec (S ∪ {0, 1}) (fun _ A => step A)
  have hT_mono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    intro x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hT_count : ∀ n, (T n).Countable := by
    intro n
    induction n with
    | zero =>
      exact hS.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      have hprod : (T n ×ˢ T n).Countable := ih.prod ih
      exact (((ih.union (hprod.image _)).union (ih.image _)).union (hprod.image _)).union
        (ih.image _)
  let U : Subfield F :=
    { carrier := ⋃ n, T n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        rintro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max na nb + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left _ _) hna, hT_mono (le_max_right _ _) hnb⟩, rfl⟩)))
      neg_mem' := by
        rintro a ha
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨na + 1, Or.inl (Or.inl (Or.inr ⟨a, hna, rfl⟩))⟩
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max na nb + 1, ?_⟩
        exact Or.inl (Or.inr ⟨(a, b),
          ⟨hT_mono (le_max_left _ _) hna, hT_mono (le_max_right _ _) hnb⟩, rfl⟩)
      inv_mem' := by
        rintro a ha
        obtain ⟨na, hna⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨na + 1, Or.inr ⟨a, hna, rfl⟩⟩ }
  have hsub : Subfield.closure S ≤ U := by
    rw [Subfield.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hT_count).mono hsub

private lemma countable_mvPolynomial_subfield {F : Type u} [Field F] (L : Subfield F)
    (hL : (L : Set F).Countable) (m : ℕ) : Countable (MvPolynomial (Fin m) L) := by
  classical
  have : Countable L := Set.Countable.to_subtype hL
  let enc : MvPolynomial (Fin m) L → Finset ((Fin m → ℕ) × L) := fun p =>
    p.support.image fun c => (fun i => c i, p.coeff c)
  have henc : Function.Injective enc := by
    intro p q hpq
    apply MvPolynomial.ext
    intro c
    by_cases hp : c ∈ p.support
    · have hmem : (fun i => c i, p.coeff c) ∈ enc p := Finset.mem_image_of_mem _ hp
      rw [hpq] at hmem
      obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp hmem
      have hcc : c' = c := by
        ext i
        exact congrFun (Prod.mk.inj hc').1 i
      have h2 := (Prod.mk.inj hc').2.symm
      rwa [hcc] at h2
    · rw [MvPolynomial.notMem_support_iff.mp hp]
      by_contra hq0
      have hq : c ∈ q.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hq0)
      have hmem : (fun i => c i, q.coeff c) ∈ enc q := Finset.mem_image_of_mem _ hq
      rw [← hpq] at hmem
      obtain ⟨c', hc'p, hc'⟩ := Finset.mem_image.mp hmem
      have hcc : c' = c := by
        ext i
        exact congrFun (Prod.mk.inj hc').1 i
      exact hp (hcc ▸ hc'p)
  exact henc.countable

private lemma exists_countable_qac_subfield {F : Type u} [Field F]
    (hC1 : QuasiAlgebraicallyClosed F) {S : Set F} (hS : S.Countable) :
    ∃ (K : Subfield F), S ⊆ (K : Set F) ∧ (K : Set F).Countable ∧
      QuasiAlgebraicallyClosed K := by
  classical
  let witnessSet : ∀ (L : Subfield F), Set F := fun L =>
    (L : Set F) ∪
      ⋃ (m : ℕ) (e : ℕ) (P : MvPolynomial (Fin m) L),
        if h : 0 < e ∧ e < m ∧ (MvPolynomial.map L.subtype P).IsHomogeneous e then
          Set.range (hC1 m e h.1 h.2.1 (MvPolynomial.map L.subtype P) h.2.2).choose
        else ∅
  have hwitness_count : ∀ (L : Subfield F), (L : Set F).Countable → (witnessSet L).Countable := by
    intro L hL
    refine hL.union ?_
    refine Set.countable_iUnion fun m => Set.countable_iUnion fun e => ?_
    have : Countable (MvPolynomial (Fin m) L) := countable_mvPolynomial_subfield L hL m
    refine Set.countable_iUnion fun P => ?_
    split_ifs
    · exact Set.countable_range _
    · exact Set.countable_empty
  obtain ⟨K, hK0, hKs⟩ : ∃ K : ℕ → Subfield F,
      K 0 = Subfield.closure S ∧ ∀ n, K (n + 1) = Subfield.closure (witnessSet (K n)) :=
    ⟨Nat.rec (Subfield.closure S) (fun _ L => Subfield.closure (witnessSet L)), rfl, fun _ => rfl⟩
  have hK_mono : Monotone K := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hKs]
    intro x hx
    exact Subfield.subset_closure (Or.inl hx)
  have hK_count : ∀ t, Set.Countable (SetLike.coe (K t)) := by
    intro t
    induction t with
    | zero =>
      rw [hK0]
      exact countable_subfield_closure hS
    | succ t ih =>
      rw [hKs]
      exact countable_subfield_closure (hwitness_count (K t) ih)
  let Kinf : Subfield F := ⨆ t : ℕ, K t
  have hKinf_coe : (Kinf : Set F) = ⋃ t : ℕ, SetLike.coe (K t) := by
    ext x
    simp only [Kinf, SetLike.mem_coe, Subfield.mem_iSup_of_directed hK_mono.directed_le,
      Set.mem_iUnion]
  have hSK : S ⊆ (Kinf : Set F) := by
    intro x hx
    rw [hKinf_coe]
    exact Set.mem_iUnion.mpr ⟨0, by rw [hK0]; exact Subfield.subset_closure hx⟩
  have hKinf_count : (Kinf : Set F).Countable := by
    rw [hKinf_coe]
    exact Set.countable_iUnion hK_count
  have hKinf_qac : QuasiAlgebraicallyClosed Kinf := by
    intro m e he hem P hP
    have hmem : ∀ c ∈ P.support, ∃ t : ℕ, ((P.coeff c : Kinf) : F) ∈ K t := by
      intro c _
      have hc : ((P.coeff c : Kinf) : F) ∈ (Kinf : Set F) := (P.coeff c).2
      rw [hKinf_coe] at hc
      exact Set.mem_iUnion.mp hc
    choose tf htf using hmem
    let t : ℕ := P.support.attach.sup (fun c => tf c.1 c.2)
    have hcoeff_mem : ∀ c : Fin m →₀ ℕ, ((P.coeff c : Kinf) : F) ∈ K t := by
      intro c
      by_cases hc : c ∈ P.support
      · have hle : tf c hc ≤ t := Finset.le_sup (f := fun x : {x // x ∈ P.support} => tf x.1 x.2)
          (Finset.mem_attach _ ⟨c, hc⟩)
        exact hK_mono hle (htf c hc)
      · rw [MvPolynomial.notMem_support_iff.mp hc]
        exact (K t).zero_mem
    let Pt : MvPolynomial (Fin m) ↥(K t) :=
      ∑ c ∈ P.support, MvPolynomial.monomial c (⟨((P.coeff c : Kinf) : F), hcoeff_mem c⟩ : ↥(K t))
    have hmap : MvPolynomial.map (K t).subtype Pt = MvPolynomial.map Kinf.subtype P := by
      ext c
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      simp only [Pt, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hc : c ∈ P.support
      · rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [hbc]
        · intro h; exact absurd hc h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hc]; simp
        · intro b hb; have hbc : b ≠ c := fun h => hc (h ▸ hb); simp [hbc]
    have hhom : (MvPolynomial.map (K t).subtype Pt).IsHomogeneous e := by
      rw [hmap]
      exact hP.map Kinf.subtype
    have hcond : 0 < e ∧ e < m ∧ (MvPolynomial.map (K t).subtype Pt).IsHomogeneous e :=
      ⟨he, hem, hhom⟩
    let x : Fin m → F := (hC1 m e he hem (MvPolynomial.map (K t).subtype Pt) hhom).choose
    have hxspec := (hC1 m e he hem (MvPolynomial.map (K t).subtype Pt) hhom).choose_spec
    have hx_mem : ∀ i : Fin m, x i ∈ Kinf := by
      intro i
      have hi1 : x i ∈ K (t + 1) := by
        rw [hKs]
        apply Subfield.subset_closure
        right
        refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨Pt, ?_⟩⟩⟩
        rw [dif_pos hcond]
        exact ⟨i, rfl⟩
      rw [← SetLike.mem_coe, hKinf_coe]
      exact Set.mem_iUnion.mpr ⟨t + 1, hi1⟩
    let xK : Fin m → Kinf := fun i => ⟨x i, hx_mem i⟩
    refine ⟨xK, ?_, ?_⟩
    · intro hxK0
      apply hxspec.1
      ext i
      exact congrArg Subtype.val (congrFun hxK0 i)
    · apply Subtype.ext
      have hev : (MvPolynomial.eval xK P : F) =
          MvPolynomial.eval x (MvPolynomial.map Kinf.subtype P) := by
        rw [MvPolynomial.eval_map]
        have hhe := MvPolynomial.hom_eval₂ P (RingHom.id ↥Kinf) Kinf.subtype xK
        rw [RingHom.comp_id] at hhe
        exact hhe
      rw [hev, ← hmap]
      exact hxspec.2
  exact ⟨Kinf, hSK, hKinf_count, hKinf_qac⟩

private lemma c1_system_zero_u {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {m k : ℕ} (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, (f i).IsHomogeneous (e i))
    (hsum : (∑ i : Fin k, e i) < m) :
    ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0 := by
  classical
  let S : Set F := ⋃ i : Fin k, (((f i).support.image (f i).coeff : Finset F) : Set F)
  have hS : S.Countable := Set.countable_iUnion fun i => Finset.countable_toSet _
  obtain ⟨Kinf, hSK, hKinf_count, hKinf_qac⟩ := exists_countable_qac_subfield hC1 hS
  have : Countable Kinf := hKinf_count.to_subtype
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Kinf
  let K0 : Type := Set.range enc
  let eqv : K0 ≃ Kinf := (Equiv.ofInjective enc henc).symm
  let _ : Field K0 := eqv.field
  let φ : K0 ≃+* Kinf := eqv.ringEquiv
  let ι : K0 →+* F := Kinf.subtype.comp φ.toRingHom
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp φ.injective
  have hK0_qac : QuasiAlgebraicallyClosed K0 := by
    intro m' e' he' hem' P hP
    obtain ⟨x, hx0, hxe⟩ := hKinf_qac m' e' he' hem' (MvPolynomial.map φ.toRingHom P)
      (hP.map φ.toRingHom)
    refine ⟨fun i => φ.symm (x i), ?_, ?_⟩
    · intro h0
      apply hx0
      funext i
      have hi := congrFun h0 i
      simpa using congrArg φ hi
    · apply φ.injective
      rw [map_zero, ← hxe, MvPolynomial.eval_map]
      have hhe := MvPolynomial.hom_eval₂ P (RingHom.id K0) φ.toRingHom (fun i => φ.symm (x i))
      change φ.toRingHom (MvPolynomial.eval₂ (RingHom.id K0) (fun i => φ.symm (x i)) P) = _
      rw [hhe]
      have hfun : (fun i => φ.toRingHom (φ.symm (x i))) = x :=
        funext fun i => φ.apply_symm_apply (x i)
      rw [RingHom.comp_id, hfun]
  have hcoeff_range : ∀ (i : Fin k) (c : Fin m →₀ ℕ), (f i).coeff c ∈ Set.range ι := by
    intro i c
    by_cases hc : c ∈ (f i).support
    · have hmem : (f i).coeff c ∈ Kinf :=
        hSK (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc)⟩)
      exact ⟨φ.symm ⟨(f i).coeff c, hmem⟩, by simp [ι]⟩
    · rw [MvPolynomial.notMem_support_iff.mp hc]
      exact ⟨0, map_zero ι⟩
  let f0 : Fin k → MvPolynomial (Fin m) K0 := fun i =>
    ∑ c ∈ (f i).support, MvPolynomial.monomial c (hcoeff_range i c).choose
  have hf0_map : ∀ i, MvPolynomial.map ι (f0 i) = f i := by
    intro i
    ext c
    rw [MvPolynomial.coeff_map]
    simp only [f0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hc : c ∈ (f i).support
    · rw [Finset.sum_eq_single c]
      · simp [(hcoeff_range i c).choose_spec]
      · intro b _ hbc; simp [hbc]
      · intro h; exact absurd hc h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hc, map_zero]
      · intro b hb; have hbc : b ≠ c := fun h => hc (h ▸ hb); simp [hbc]
  have hf0_hom : ∀ i, (f0 i).IsHomogeneous (e i) := by
    intro i c hc
    have hci : (f i).coeff c ≠ 0 := by
      rw [← hf0_map i, MvPolynomial.coeff_map]
      intro h0
      exact hc (hι_inj (h0.trans (map_zero ι).symm))
    exact hf i hci
  have hk_lt_m : k < m := by
    have hle : k ≤ ∑ i : Fin k, e i := by
      calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin k, e i := Finset.sum_le_sum fun i _ => he i
    exact lt_of_le_of_lt hle hsum
  have hex : ∃ x0 : Fin m → K0, x0 ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x0 (f0 i) = 0 := by
    by_cases hAC : IsAlgClosed K0
    · exact h2 K0 hAC m k f0 e he hf0_hom hk_lt_m
    · exact h1 K0 hK0_qac hAC m k f0 e he hf0_hom hsum
  obtain ⟨x0, hx0, hfe0⟩ := hex
  refine ⟨fun j => ι (x0 j), ?_, ?_⟩
  · intro h0
    apply hx0
    funext j
    exact hι_inj ((congrFun h0 j).trans (map_zero ι).symm)
  · intro i
    rw [← hf0_map i, MvPolynomial.eval_map]
    have hhe := MvPolynomial.hom_eval₂ (f0 i) (RingHom.id K0) ι x0
    have hhe' : MvPolynomial.eval₂ ι (fun j => ι (x0 j)) (f0 i) =
        ι (MvPolynomial.eval x0 (f0 i)) := by
      change _ = ι (MvPolynomial.eval₂ (RingHom.id K0) x0 (f0 i))
      rw [hhe]
      rfl
    rw [hhe', hfe0 i, map_zero]

end CountableSubfield

section Combinatorics

private lemma sum_range_add_choose_eq (d s : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (j + s).choose s = (d + s + 1).choose (s + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h : d + 1 + s = d + s + 1 := by omega
    rw [h, add_comm ((d + s + 1).choose (s + 1)), ← Nat.choose_succ_succ (d + s + 1) s]

private lemma hockey_stick_weighted (d s : ℕ) :
    ∑ e ∈ Finset.Icc 1 d, e * (d - e + s).choose s = (d + s + 1).choose (s + 2) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert 1 ((Finset.Icc 1 d).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
    have hnotmem : (1 : ℕ) ∉ (Finset.Icc 1 d).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨y, ⟨hy1, _⟩, hy2⟩
      omega
    rw [hsplit, Finset.sum_insert hnotmem,
      Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    have hstep : ∑ y ∈ Finset.Icc 1 d, (y + 1) * (d + 1 - (y + 1) + s).choose s =
        (∑ y ∈ Finset.Icc 1 d, y * (d - y + s).choose s) +
        (∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsub : d + 1 - (y + 1) = d - y := by omega
      rw [hsub, add_mul, one_mul]
    rw [hstep, ih]
    have htail : 1 * (d + 1 - 1 + s).choose s + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s =
        ∑ j ∈ Finset.range (d + 1), (j + s).choose s := by
      rw [one_mul]
      have hsub0 : d + 1 - 1 = d := by omega
      rw [hsub0, Finset.sum_range_succ, add_comm]
      congr 1
      refine Finset.sum_bij (fun y _ => d - y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_Icc] at hy
        rw [Finset.mem_range]
        omega
      · intro y1 hy1 y2 hy2 h
        rw [Finset.mem_Icc] at hy1 hy2
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y _
        rfl
    have hcomb : 1 * (d + 1 - 1 + s).choose s +
        ((d + s + 1).choose (s + 2) + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) =
        (1 * (d + 1 - 1 + s).choose s + ∑ y ∈ Finset.Icc 1 d, (d - y + s).choose s) +
        (d + s + 1).choose (s + 2) := by omega
    rw [hcomb, htail, sum_range_add_choose_eq]
    have h1 : d + 1 + s + 1 = d + s + 1 + 1 := by omega
    rw [h1, Nat.choose_succ_succ (d + s + 1) (s + 1)]

private lemma choose_step_le_of_lt {d s r : ℕ} (hsr : s < r) :
    (d + s + 1).choose (s + 2) ≤ (d + r).choose (r + 1) := by
  have hmono : ∀ m : ℕ, (d + m).choose (m + 1) ≤ (d + (m + 1)).choose (m + 2) := by
    intro m
    have h : d + (m + 1) = (d + m) + 1 := by omega
    rw [h, Nat.choose_succ_succ (d + m) (m + 1)]
    exact Nat.le_add_right _ _
  have hle : ∀ a b : ℕ, a ≤ b → (d + a).choose (a + 1) ≤ (d + b).choose (b + 1) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have h1 : d + s + 1 = d + (s + 1) := by omega
  rw [h1]
  exact hle (s + 1) r hsr

private lemma card_weak_compositions (s d : ℕ) :
    Fintype.card {β : Fin (s + 1) → Fin (d + 1) // ∑ j : Fin (s + 1), (β j).val = d} =
      (d + s).choose s := by
  induction s generalizing d with
  | zero =>
    rw [Nat.choose_zero_right]
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩, ?_⟩
    rintro ⟨β, hβ⟩
    apply Subtype.ext
    ext j
    fin_cases j
    simpa using hβ
  | succ s ih =>
    let S := {β : Fin (s + 2) → Fin (d + 1) // ∑ j : Fin (s + 2), (β j).val = d}
    let fiber (a : Fin (d + 1)) :=
      {γ : Fin (s + 1) → Fin (d - a.val + 1) // ∑ j : Fin (s + 1), (γ j).val = d - a.val}
    let e : S ≃ Σ a : Fin (d + 1), fiber a :=
      { toFun := fun x =>
          let a := x.1 (Fin.last (s + 1))
          have hsum_cast : ∑ j : Fin (s + 1), (x.1 j.castSucc).val = d - a.val := by
            have h := x.2
            rw [Fin.sum_univ_castSucc] at h
            omega
          ⟨a, ⟨fun j => ⟨(x.1 j.castSucc).val, by
            have hle : (x.1 j.castSucc).val ≤ ∑ i : Fin (s + 1), (x.1 i.castSucc).val :=
              Finset.single_le_sum (f := fun i : Fin (s + 1) => (x.1 i.castSucc).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩, hsum_cast⟩⟩
        invFun := fun y =>
          ⟨Fin.snoc (fun j : Fin (s + 1) => ⟨(y.2.1 j).val, by omega⟩) y.1, by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have h1 := y.2.2
            have h2 := y.1.isLt
            omega⟩
        left_inv := fun x => by
          apply Subtype.ext
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp
        right_inv := fun y => by
          rcases y with ⟨a, ⟨γ, hγ⟩⟩
          have hpair : ∀ (a1 a2 : Fin (d + 1)) (g1 : fiber a1) (g2 : fiber a2),
              a1 = a2 → (∀ j, (g1.1 j).val = (g2.1 j).val) →
              (⟨a1, g1⟩ : Σ b : Fin (d + 1), fiber b) = ⟨a2, g2⟩ := by
            intro a1 a2 g1 g2 ha hg
            subst ha
            congr 1
            apply Subtype.ext
            ext j
            exact hg j
          dsimp only
          refine hpair _ a _ ⟨γ, hγ⟩ (by simp) ?_
          intro j
          simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfib : ∀ a : Fin (d + 1), Fintype.card (fiber a) = (d - a.val + s).choose s :=
      fun a => ih (d - a.val)
    simp_rw [hfib]
    rw [Fin.sum_univ_eq_sum_range (fun a => (d - a + s).choose s) (d + 1)]
    have hrev : ∑ a ∈ Finset.range (d + 1), (d - a + s).choose s =
        ∑ j ∈ Finset.range (d + 1), (j + s).choose s := by
      refine Finset.sum_bij (fun a _ => d - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a1 ha1 a2 ha2 h; rw [Finset.mem_range] at ha1 ha2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a _; rfl
    rw [hrev, sum_range_add_choose_eq, Nat.add_assoc]

end Combinatorics

section PlaneExtension

universe u

private lemma mvpoly_bidegree_inv {F : Type u} [Field F] {s m : ℕ}
    (f : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F))
    (g : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F))
    (hf : ∀ α : Fin (s + 2) →₀ ℕ, (f.coeff α).IsHomogeneous (α (Fin.last (s + 1))))
    (hg : ∀ α : Fin (s + 2) →₀ ℕ, (g.coeff α).IsHomogeneous (α (Fin.last (s + 1)))) :
    ∀ α : Fin (s + 2) →₀ ℕ, ((f * g).coeff α).IsHomogeneous (α (Fin.last (s + 1))) := by
  intro α
  rw [MvPolynomial.coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp => ?_
  have hp' : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1 (Fin.last (s + 1)) + p.2 (Fin.last (s + 1)) = α (Fin.last (s + 1)) := by
    rw [← hp']; rfl
  rw [← hdeg]
  exact (hf p.1).mul (hg p.2)

private lemma eval2_bidegree_hom {F : Type u} [Field F] {n s m : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    ∀ α : Fin (s + 2) →₀ ℕ,
      ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P).coeff α).IsHomogeneous
        (α (Fin.last (s + 1))) := by
  intro L
  have hL : ∀ k (α : Fin (s + 2) →₀ ℕ), ((L k).coeff α).IsHomogeneous (α (Fin.last (s + 1))) := by
    intro k α
    simp only [L, MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
    apply MvPolynomial.IsHomogeneous.add
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h
      · rw [← h]
        have hne : j.castSucc ≠ Fin.last (s + 1) := Fin.castSucc_ne_last j
        rw [Finsupp.single_eq_of_ne' hne, mul_one]
        exact MvPolynomial.isHomogeneous_C (Fin m) (B k j)
      · rw [mul_zero]
        exact MvPolynomial.isHomogeneous_zero (Fin m) F _
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h
      · rw [← h, Finsupp.single_eq_same, mul_one]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
        have h1 : (MvPolynomial.C (y i k) : MvPolynomial (Fin m) F).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C (Fin m) (y i k)
        have h2 : (MvPolynomial.X i : MvPolynomial (Fin m) F).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X F i
        have hmul := h1.mul h2
        rw [zero_add] at hmul
        exact hmul
      · rw [mul_zero]
        exact MvPolynomial.isHomogeneous_zero (Fin m) F _
  refine MvPolynomial.induction_on
    (motive := fun Q => ∀ α : Fin (s + 2) →₀ ℕ,
      ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L Q).coeff α).IsHomogeneous
        (α (Fin.last (s + 1)))) P ?_ ?_ ?_
  · intro c α
    rw [MvPolynomial.eval₂_C]
    simp only [RingHom.comp_apply, MvPolynomial.coeff_C]
    split_ifs with h
    · rw [← h, Finsupp.coe_zero, Pi.zero_apply]
      exact MvPolynomial.isHomogeneous_C (Fin m) c
    · exact MvPolynomial.isHomogeneous_zero (Fin m) F _
  · intro p q hp hq α
    rw [MvPolynomial.eval₂_add, MvPolynomial.coeff_add]
    exact (hp α).add (hq α)
  · intro p k hp α
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact mvpoly_bidegree_inv _ _ hp (hL k) α

private lemma eval2_outer_hom {F : Type u} [Field F] {n s m d : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P).IsHomogeneous d := by
  intro L
  let R := MvPolynomial (Fin m) F
  have hL : ∀ k, (L k).IsHomogeneous 1 := by
    intro k
    apply MvPolynomial.IsHomogeneous.add
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h1 : (MvPolynomial.C (MvPolynomial.C (B k j) : R) : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
      have h2 : (MvPolynomial.X j.castSucc : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X R j.castSucc
      have hmul := h1.mul h2
      rw [zero_add] at hmul
      exact hmul
    · have h1 : (MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i : R) :
          MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
      have h2 : (MvPolynomial.X (Fin.last (s + 1)) : MvPolynomial (Fin (s + 2)) R).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X R (Fin.last (s + 1))
      have hmul := h1.mul h2
      rw [zero_add] at hmul
      exact hmul
  rw [P.as_sum, MvPolynomial.eval₂_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
  rw [MvPolynomial.mem_support_iff] at hc
  have hdeg : c.sum (fun _ e => e) = d := by
    have hw := hP hc
    simpa [Finsupp.weight_apply] using hw
  rw [MvPolynomial.eval₂_monomial]
  have hprod : (c.prod fun k e => L k ^ e).IsHomogeneous (c.sum fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum]
    refine Finset.induction_on c.support ?_ ?_
    · rw [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin (s + 2)) R
    · intro a t hat iht
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      have hpow : (L a ^ c a).IsHomogeneous (c a) := by
        have hp := (hL a).pow (c a)
        rw [one_mul] at hp
        exact hp
      exact hpow.mul iht
  rw [hdeg] at hprod
  have hC : ((MvPolynomial.C.comp MvPolynomial.C) (P.coeff c) :
      MvPolynomial (Fin (s + 2)) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin (s + 2)) _
  have hmul := hC.mul hprod
  rw [zero_add] at hmul
  exact hmul

private lemma eval2_map_eval_eq_bind1 {F : Type u} [Field F] {n s m : ℕ}
    (B : PlaneMatrix F n s) (y : Fin m → Fin (n + 1) → F)
    (P : MvPolynomial (Fin (n + 1)) F) (u : Fin m → F) :
    let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin m) F) := fun k =>
      (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
      MvPolynomial.C (∑ i : Fin m, MvPolynomial.C (y i k) * MvPolynomial.X i) *
        MvPolynomial.X (Fin.last (s + 1))
    let B' : PlaneMatrix F n (s + 1) := fun k =>
      Fin.snoc (fun j : Fin (s + 1) => B k j) (∑ i : Fin m, u i * y i k)
    MvPolynomial.map (MvPolynomial.eval u)
      (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P) =
      MvPolynomial.bind₁
        (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (B' k j) * MvPolynomial.X j) P := by
  intro L B'
  rw [MvPolynomial.hom_eval₂]
  change MvPolynomial.eval₂ _ _ P = MvPolynomial.eval₂ MvPolynomial.C _ P
  congr 1
  · ext a
    simp
  · funext k
    simp only [L, B', map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    congr 2
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma extend_one_step {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {n d r s : ℕ} (hsr : s < r)
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d)
    (B : PlaneMatrix F n s) (hB : IsPlaneIn P B) :
    ∃ A : PlaneMatrix F n (s + 1), IsPlaneIn P A ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  classical
  let W : Submodule F (Fin (n + 1) → F) := LinearMap.range B.mulVecLin
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hfinW : Module.finrank F W = s + 1 := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofInjective B.mulVecLin hB.1)
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  have hfinU : Module.finrank F U = n - s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hWU
    rw [Module.finrank_fin_fun, hfinW] at hadd
    omega
  let bU : Module.Basis (Fin (n - s)) F U :=
    (Module.finBasis F U).reindex (finCongr hfinU)
  let y : Fin (n - s) → Fin (n + 1) → F := fun i => (bU i : Fin (n + 1) → F)
  let L : Fin (n + 1) → MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin (n - s)) F) := fun k =>
    (∑ j : Fin (s + 1), MvPolynomial.C (MvPolynomial.C (B k j)) * MvPolynomial.X j.castSucc) +
    MvPolynomial.C (∑ i : Fin (n - s), MvPolynomial.C (y i k) * MvPolynomial.X i) *
      MvPolynomial.X (Fin.last (s + 1))
  let Q : MvPolynomial (Fin (s + 2)) (MvPolynomial (Fin (n - s)) F) :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) L P
  have hQ_outer : Q.IsHomogeneous d := eval2_outer_hom B y P hP
  have hQ_inner : ∀ α : Fin (s + 2) →₀ ℕ,
      (Q.coeff α).IsHomogeneous (α (Fin.last (s + 1))) :=
    eval2_bidegree_hom B y P
  have hQ_zero_last : ∀ α : Fin (s + 2) →₀ ℕ, α (Fin.last (s + 1)) = 0 → Q.coeff α = 0 := by
    intro α hα0
    have h0 : (Q.coeff α).IsHomogeneous 0 := hα0 ▸ hQ_inner α
    have hev0 : MvPolynomial.eval (0 : Fin (n - s) → F) (Q.coeff α) = 0 := by
      rw [← MvPolynomial.coeff_map (MvPolynomial.eval (0 : Fin (n - s) → F)) Q α]
      have hmap0 := eval2_map_eval_eq_bind1 B y P (0 : Fin (n - s) → F)
      change (MvPolynomial.map (MvPolynomial.eval (0 : Fin (n - s) → F)) Q).coeff α = 0
      rw [hmap0]
      let B0 : PlaneMatrix F n (s + 1) := fun k =>
        Fin.snoc (fun j : Fin (s + 1) => B k j)
          (∑ i : Fin (n - s), (0 : Fin (n - s) → F) i * y i k)
      have hren :
          MvPolynomial.bind₁
            (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (B0 k j) * MvPolynomial.X j) P =
          MvPolynomial.rename Fin.castSucc
            (MvPolynomial.bind₁
              (fun k => ∑ j : Fin (s + 1), MvPolynomial.C (B k j) * MvPolynomial.X j) P) := by
        rw [MvPolynomial.rename_bind₁]
        congr 2
        funext k
        rw [Fin.sum_univ_castSucc]
        simp only [B0, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, map_zero, add_zero, map_sum, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_X]
      rw [hren, hB.2, map_zero, MvPolynomial.coeff_zero]
    have hcc : (Q.coeff α).coeff 0 = 0 := by
      have h1 : MvPolynomial.constantCoeff (Q.coeff α) = 0 := by
        rw [← MvPolynomial.eval_zero]
        exact hev0
      simpa [MvPolynomial.constantCoeff_eq] using h1
    ext β
    rw [MvPolynomial.coeff_zero]
    by_cases hβ : β = 0
    · rw [hβ]; exact hcc
    · by_contra hne
      have hsum0 : β.sum (fun _ e => e) = 0 := by
        have hw := h0 hne
        simpa [Finsupp.weight_apply] using hw
      apply hβ
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hi : i ∈ β.support
      · have hle : β i ≤ β.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _) hi
        omega
      · exact Finsupp.notMem_support_iff.mp hi
  -- Index the equations with sum = d and last > 0 by a Fintype
  let Idx := {α : Fin (s + 2) → Fin (d + 1) //
    (∑ j : Fin (s + 2), (α j).val = d) ∧ 0 < (α (Fin.last (s + 1))).val}
  let toFinsupp (α : Idx) : Fin (s + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (α.1 j).val)
  let eqvIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let eqs : Fin (Fintype.card Idx) → MvPolynomial (Fin (n - s)) F :=
    fun idx => Q.coeff (toFinsupp (eqvIdx.symm idx))
  let degs : Fin (Fintype.card Idx) → ℕ :=
    fun idx => ((eqvIdx.symm idx).1 (Fin.last (s + 1))).val
  have hdegs_pos : ∀ idx, 0 < degs idx := fun idx => (eqvIdx.symm idx).2.2
  have heqs_hom : ∀ idx, (eqs idx).IsHomogeneous (degs idx) := by
    intro idx
    have h := hQ_inner (toFinsupp (eqvIdx.symm idx))
    simpa [eqs, degs, toFinsupp] using h
  have hsum_degs : ∑ idx : Fin (Fintype.card Idx), degs idx = (d + s + 1).choose (s + 2) := by
    rw [Equiv.sum_comp eqvIdx.symm (fun α : Idx => (α.1 (Fin.last (s + 1))).val)]
    let fiber (e : Finset.Icc 1 d) :=
      {β : Fin (s + 1) → Fin (d - e.1 + 1) // ∑ j : Fin (s + 1), (β j).val = d - e.1}
    let eFib : Idx ≃ Σ e : Finset.Icc 1 d, fiber e :=
      { toFun := fun α =>
          have he_mem : (α.1 (Fin.last (s + 1))).val ∈ Finset.Icc 1 d := by
            rw [Finset.mem_Icc]
            have hle : (α.1 (Fin.last (s + 1))).val ≤ d := Nat.lt_succ_iff.mp (α.1 _).isLt
            exact ⟨α.2.2, hle⟩
          have hsum_cast : ∑ j : Fin (s + 1), (α.1 j.castSucc).val =
              d - (α.1 (Fin.last (s + 1))).val := by
            have h := α.2.1
            rw [Fin.sum_univ_castSucc] at h
            omega
          ⟨⟨(α.1 (Fin.last (s + 1))).val, he_mem⟩,
            ⟨fun j => ⟨(α.1 j.castSucc).val, by
              have hle : (α.1 j.castSucc).val ≤ ∑ i : Fin (s + 1), (α.1 i.castSucc).val :=
                Finset.single_le_sum (f := fun i : Fin (s + 1) => (α.1 i.castSucc).val)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              dsimp only
              omega⟩, hsum_cast⟩⟩
        invFun := fun y =>
          have he_le : y.1.1 ≤ d := (Finset.mem_Icc.mp y.1.2).2
          have he_pos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
          ⟨Fin.snoc (fun j : Fin (s + 1) => ⟨(y.2.1 j).val, by omega⟩)
            ⟨y.1.1, Nat.lt_succ_of_le he_le⟩,
            ⟨by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have h1 := y.2.2
              omega,
             by simp [he_pos]⟩⟩
        left_inv := fun α => by
          apply Subtype.ext
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp
        right_inv := fun y => by
          rcases y with ⟨⟨e, he⟩, ⟨β, hβ⟩⟩
          have hpair : ∀ (e1 e2 : Finset.Icc 1 d) (g1 : fiber e1) (g2 : fiber e2),
              e1 = e2 → (∀ j, (g1.1 j).val = (g2.1 j).val) →
              (⟨e1, g1⟩ : Σ a : Finset.Icc 1 d, fiber a) = ⟨e2, g2⟩ := by
            intro e1 e2 g1 g2 heq hg
            subst heq
            congr 1
            apply Subtype.ext
            ext j
            exact hg j
          refine hpair _ ⟨e, he⟩ _ ⟨β, hβ⟩ (Subtype.ext (by simp)) ?_
          intro j
          simp }
    rw [← Equiv.sum_comp eFib.symm]
    rw [Fintype.sum_sigma]
    have hterm : ∀ e : Finset.Icc 1 d,
        ∑ x : fiber e, ((eFib.symm ⟨e, x⟩).1 (Fin.last (s + 1))).val =
          e.1 * (d - e.1 + s).choose s := by
      intro e
      have hconst : ∀ x : fiber e, ((eFib.symm ⟨e, x⟩).1 (Fin.last (s + 1))).val = e.1 := by
        intro x; simp [eFib]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ e.1]
      congr 1
      exact card_weak_compositions s (d - e.1)
    simp_rw [hterm]
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach (Finset.Icc 1 d) (fun e => e * (d - e + s).choose s)]
    exact hockey_stick_weighted d s
  have hsum_lt : ∑ idx : Fin (Fintype.card Idx), degs idx < n - s := by
    rw [hsum_degs]
    have h1 := choose_step_le_of_lt (d := d) hsr
    omega
  obtain ⟨u, hu0, hueq⟩ := c1_system_zero_u h1 h2 hC1 eqs degs hdegs_pos heqs_hom hsum_lt
  let v : Fin (n + 1) → F := fun k => ∑ i : Fin (n - s), u i * y i k
  have hv_mem_U : v ∈ U := by
    have hv_eq : v = ∑ i : Fin (n - s), u i • (bU i : Fin (n + 1) → F) := by
      ext k
      simp [v, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hv_eq]
    exact U.sum_mem fun i _ => U.smul_mem (u i) (bU i).2
  have hv_ne_zero : v ≠ 0 := by
    intro hv0
    apply hu0
    have hv_eq : (∑ i : Fin (n - s), u i • bU i : U) = 0 := by
      apply Subtype.ext
      ext k
      have hk := congrFun hv0 k
      simpa [v, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    have hlin := bU.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    ext i
    exact hlin u hv_eq i
  let A : PlaneMatrix F n (s + 1) := fun k => Fin.snoc (fun j : Fin (s + 1) => B k j) (v k)
  have hA_mulVec : ∀ x : Fin (s + 2) → F,
      A.mulVecLin x = B.mulVecLin (fun j => x j.castSucc) + x (Fin.last (s + 1)) • v := by
    intro x
    funext k
    rw [Matrix.mulVecLin_apply, Pi.add_apply, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, A, Fin.snoc_castSucc,
      Fin.snoc_last]
    ring
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hA_mulVec] at hx
    have h1 : B.mulVecLin (fun j => x j.castSucc) ∈ W := ⟨_, rfl⟩
    have h2 : -(x (Fin.last (s + 1)) • v) ∈ U := U.neg_mem (U.smul_mem _ hv_mem_U)
    have heq : B.mulVecLin (fun j => x j.castSucc) = -(x (Fin.last (s + 1)) • v) :=
      eq_neg_of_add_eq_zero_left hx
    have hmem_inf : B.mulVecLin (fun j => x j.castSucc) ∈ W ⊓ U := ⟨h1, heq ▸ h2⟩
    rw [hWU.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hx_cast : (fun j : Fin (s + 1) => x j.castSucc) = 0 :=
      (injective_iff_map_eq_zero _).mp hB.1 _ hmem_inf
    have hx_last_v : x (Fin.last (s + 1)) • v = 0 := by
      rw [hmem_inf, zero_add] at hx
      exact hx
    have hx_last : x (Fin.last (s + 1)) = 0 :=
      (smul_eq_zero.mp hx_last_v).resolve_right hv_ne_zero
    funext j
    refine Fin.lastCases hx_last (fun i => congrFun hx_cast i) j
  have hA_vanish : MvPolynomial.bind₁
      (fun k => ∑ j : Fin (s + 2), MvPolynomial.C (A k j) * MvPolynomial.X j) P = 0 := by
    rw [← eval2_map_eval_eq_bind1 B y P u]
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases hsum_d : α.sum (fun _ e => e) = d
    · by_cases hlast : α (Fin.last (s + 1)) = 0
      · rw [hQ_zero_last α hlast, map_zero]
      · have hα_lt : ∀ j : Fin (s + 2), α j < d + 1 := by
          intro j
          have hle : α j ≤ α.sum (fun _ e => e) := by
            rw [Finsupp.sum]
            by_cases hj : j ∈ α.support
            · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) hj
            · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
          omega
        let αIdx : Idx :=
          ⟨fun j => ⟨α j, hα_lt j⟩,
            ⟨by
              have hfin : ∑ j : Fin (s + 2), α j = α.sum (fun _ e => e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact hfin.trans hsum_d,
             Nat.pos_of_ne_zero hlast⟩⟩
        have hto : toFinsupp αIdx = α := by
          ext j
          exact rfl
        have h := hueq (eqvIdx αIdx)
        change MvPolynomial.eval u (Q.coeff (toFinsupp (eqvIdx.symm (eqvIdx αIdx)))) = 0 at h
        rw [Equiv.symm_apply_apply, hto] at h
        exact h
    · have hcoeff0 : Q.coeff α = 0 := by
        by_contra hne
        have hw := hQ_outer hne
        have hs : α.sum (fun _ e => e) = d := by simpa [Finsupp.weight_apply] using hw
        exact hsum_d hs
      rw [hcoeff0, map_zero]
  have hA_range : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro w ⟨x, rfl⟩
    refine ⟨Fin.snoc x 0, ?_⟩
    rw [hA_mulVec]
    simp
  exact ⟨A, ⟨hA_inj, hA_vanish⟩, hA_range⟩

private lemma extend_to_r {F : Type u} [Field F]
    (h1 : H1) (h2 : H2) (hC1 : QuasiAlgebraicallyClosed F)
    {n d r : ℕ}
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    ∀ (k s : ℕ), s + k = r → ∀ B : PlaneMatrix F n s, IsPlaneIn P B →
      ∃ A : PlaneMatrix F n r, IsPlaneIn P A ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  intro k
  induction k with
  | zero =>
    intro s hs B hB
    subst hs
    exact ⟨B, hB, le_rfl⟩
  | succ k ih =>
    intro s hs B hB
    have hsr : s < r := by omega
    obtain ⟨B1, hB1, hle1⟩ := extend_one_step h1 h2 hC1 hsr hbound P hP B hB
    obtain ⟨A, hA, hle2⟩ := ih (s + 1) (by omega) B1 hB1
    exact ⟨A, hA, hle1.trans hle2⟩

private lemma exists_zero_plane {F : Type u} [Field F]
    (hC1 : QuasiAlgebraicallyClosed F)
    {n d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hbound : r + (d + r).choose (r + 1) ≤ n)
    (P : MvPolynomial (Fin (n + 1)) F) (hP : P.IsHomogeneous d) :
    ∃ B : PlaneMatrix F n 0, IsPlaneIn P B := by
  have hdn : d < n + 1 := by
    have h1 : d ≤ (d + 1).choose 2 := by
      have h2 : (d + 1).choose 2 = d * (d + 1) / 2 := by
        rw [Nat.choose_two_right]
        simp [mul_comm]
      rw [h2]
      have h3 : 2 * d ≤ d * (d + 1) := by nlinarith
      omega
    have h2 : (d + 1).choose 2 ≤ (d + r).choose (r + 1) := by
      have h := choose_step_le_of_lt (d := d) (s := 0) (r := r) hr
      simpa using h
    omega
  obtain ⟨x, hx0, hPx⟩ := hC1 (n + 1) d hd hdn P hP
  let B : PlaneMatrix F n 0 := fun i _ => x i
  refine ⟨B, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    funext j
    fin_cases j
    have hv0 : v 0 • x = 0 := by
      funext i
      have hi := congrFun hv i
      rw [Matrix.mulVecLin_apply] at hi
      simp only [Matrix.mulVec, dotProduct, B] at hi
      rw [Fin.sum_univ_one] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [mul_comm]
      exact hi
    exact (smul_eq_zero.mp hv0).resolve_right hx0
  · have hbind : MvPolynomial.bind₁
        (fun i => ∑ j : Fin 1, MvPolynomial.C (B i j) * MvPolynomial.X j) P =
        MvPolynomial.C (MvPolynomial.eval x P) * MvPolynomial.X (0 : Fin 1) ^ d := by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      rw [map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [MvPolynomial.mem_support_iff] at hc
      have hdeg : c.sum (fun _ e => e) = d := by
        have hw := hP hc
        simpa [Finsupp.weight_apply] using hw
      simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval_monomial, Fin.sum_univ_one, B]
      rw [map_mul, ← hdeg]
      have hprod : (∏ i ∈ c.support, (MvPolynomial.C (x i) * MvPolynomial.X (0 : Fin 1)) ^ c i) =
          MvPolynomial.C (c.prod fun i e => x i ^ e) *
            MvPolynomial.X (0 : Fin 1) ^ (c.sum fun _ e => e) := by
        rw [Finsupp.prod, Finsupp.sum]
        refine Finset.induction_on c.support (by simp) ?_
        intro a t hat iht
        rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.sum_insert hat, iht,
          mul_pow, ← map_pow, map_mul, pow_add]
        ring
      rw [hprod]
      ring
    rw [hbind, hPx, map_zero, zero_mul]

end PlaneExtension

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_10976.main := by
  intro h1 h2 F _ hC1 n d r hd hr hbound P _ hP
  refine ⟨?_, ?_⟩
  · obtain ⟨B0, hB0⟩ := exists_zero_plane hC1 hd hr hbound P hP
    obtain ⟨A, hA, _⟩ := extend_to_r h1 h2 hC1 hbound P hP r 0 (by omega) B0 hB0
    exact ⟨A, hA⟩
  · intro s hsr B hB
    exact extend_to_r h1 h2 hC1 hbound P hP (r - s) s (by omega) B hB

end OMA.R_arxiv_2111_10976_R1
