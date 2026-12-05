import OMAStatements.S_mo_316838
import Mathlib

namespace OMA.P316838

abbrev V := EuclideanSpace ℝ (Fin 3)

def circ (u : V) : Set V := {x | ‖x‖ = 1 ∧ inner ℝ u x = 0}

theorem inter_finite (u1 u2 z : V) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (hz2 : z ∈ circ u2)
    (hz1 : z ∉ circ u1) : (circ u1 ∩ circ u2).Finite := by
  have hli : LinearIndependent ℝ ![u1, u2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hz1' : inner ℝ u1 z ≠ 0 := fun h => hz1 ⟨hz2.1, h⟩
    have key : s * inner ℝ u1 z + t * inner ℝ u2 z = 0 := by
      have := congrArg (fun w => inner ℝ w z) hst
      simpa [inner_add_left, real_inner_smul_left] using this
    rw [hz2.2, mul_zero, add_zero] at key
    have hs : s = 0 := by
      rcases mul_eq_zero.1 key with h | h
      · exact h
      · exact absurd h hz1'
    subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    rcases hst with h | h
    · exact ⟨rfl, h⟩
    · exact absurd h h2
  set W : Submodule ℝ V := Submodule.span ℝ (Set.range ![u1, u2]) with hWdef
  have hW : Module.finrank ℝ W = 2 := by
    rw [hWdef, finrank_span_eq_card hli]; simp
  have hWo : Module.finrank ℝ Wᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [hW, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 hWo
  have hwV : (w : V) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwn : ‖(w : V)‖ ≠ 0 := norm_ne_zero_iff.2 hwV
  have hsub : circ u1 ∩ circ u2 ⊆ {(‖(w : V)‖⁻¹) • (w : V), -((‖(w : V)‖⁻¹) • (w : V))} := by
    intro y hy
    have hyW : y ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · simpa using hy.1.2
        · simpa using hy.2.2
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]
    obtain ⟨c, hc⟩ := hw ⟨y, hyW⟩
    have hy' : y = c • (w : V) := by
      have := congrArg Subtype.val hc
      simpa using this.symm
    have hn : |c| * ‖(w : V)‖ = 1 := by
      have := hy.1.1
      rw [hy', norm_smul, Real.norm_eq_abs] at this
      exact this
    have hc' : |c| = ‖(w : V)‖⁻¹ := by
      field_simp; linarith
    rcases abs_cases c with ⟨hc1, _⟩ | ⟨hc1, _⟩
    · left; rw [hy', ← hc', hc1]
    · right; rw [hy', ← hc', hc1, neg_smul, neg_neg]; exact Set.mem_singleton _
  exact (Set.toFinite _).subset hsub

theorem good_dir (x : V) (hx : x ≠ 0) (D : Set V) (hD : Cardinal.mk D < Cardinal.continuum)
    (hDx : ∀ y ∈ D, ∀ s : ℝ, y ≠ s • x) :
    ∃ u : V, u ≠ 0 ∧ inner ℝ u x = 0 ∧ ∀ y ∈ D, inner ℝ u y ≠ 0 := by
  set K : Submodule ℝ V := (ℝ ∙ x)ᗮ with hKdef
  have hK : Module.finrank ℝ K = 2 := by
    have : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx
  let bK := Module.finBasisOfFinrankEq ℝ K hK
  have hmemK : ∀ k : K, inner ℝ (k : V) x = 0 := by
    intro k
    have h2 : (k : V) ∈ (ℝ ∙ x)ᗮ := k.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h2
    rw [real_inner_comm]; exact h2
  set a : V := (bK 0 : V) with hadef
  set b : V := (bK 1 : V) with hbdef
  have hab : ∀ y, inner ℝ a y = 0 → inner ℝ b y = 0 → ∃ s : ℝ, y = s • x := by
    intro y hay hby
    have hyK : y ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro k hk
      have hs := bK.sum_repr ⟨k, hk⟩
      have hk' : k = (bK.repr ⟨k, hk⟩ 0) • a + (bK.repr ⟨k, hk⟩ 1) • b := by
        have := congrArg Subtype.val hs
        simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at this
        rw [hadef, hbdef, this]
      rw [hk', inner_add_left, real_inner_smul_left, real_inner_smul_left, hay, hby]
      simp
    rw [hKdef, Submodule.orthogonal_orthogonal] at hyK
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hyK
    exact ⟨s, hs.symm⟩
  have hne : ∀ t : ℝ, a + t • b ≠ 0 := by
    intro t h
    have hli : LinearIndependent ℝ ![bK 0, bK 1] := by
      have e : (![bK 0, bK 1] : Fin 2 → K) = ⇑bK := by
        ext i; fin_cases i <;> rfl
      rw [e]; exact bK.linearIndependent
    have h' : (1 : ℝ) • bK 0 + t • bK 1 = 0 := by
      apply Subtype.ext
      simpa [hadef, hbdef] using h
    have := (LinearIndependent.pair_iff.1 hli) 1 t h'
    exact one_ne_zero this.1
  set T : Set ℝ := (fun y => -(inner ℝ a y) / inner ℝ b y) '' D with hTdef
  have hT : T ≠ Set.univ := by
    intro hT
    have h1 : Cardinal.mk T ≤ Cardinal.mk D := Cardinal.mk_image_le
    rw [hT, Cardinal.mk_univ, Cardinal.mk_real] at h1
    exact absurd hD (not_lt.2 h1)
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  refine ⟨a + t • b, hne t, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, hmemK, hmemK]; ring
  · intro y hy h0
    rw [inner_add_left, real_inner_smul_left] at h0
    by_cases hby : inner ℝ b y = 0
    · rw [hby, mul_zero, add_zero] at h0
      obtain ⟨s, hs⟩ := hab y h0 hby
      exact hDx y hy s hs
    · apply ht
      refine ⟨y, hy, ?_⟩
      field_simp
      linarith


open Cardinal Set

theorem mk_V : Cardinal.mk V = Cardinal.continuum := by
  rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin 3 → ℝ))]
  simp only [Cardinal.mk_pi, Cardinal.mk_real, Cardinal.prod_const, Cardinal.mk_fin, Cardinal.lift_id]
  exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by norm_num)

noncomputable abbrev ι : Type := (Cardinal.continuum.{0}).ord.ToType

theorem mk_ι : Cardinal.mk ι = Cardinal.continuum := Cardinal.mk_ord_toType _

noncomputable def enum : ι ≃ V := Classical.choice (Cardinal.eq.1 (mk_ι.trans mk_V.symm))

noncomputable def stepF (α : ι) (rec : ∀ β : ι, β < α → Option V) : Option V := by
  classical
  exact if h : ‖enum α‖ = 1 ∧ (¬ ∃ β, ∃ hβ : β < α, ∃ u, rec β hβ = some u ∧ enum α ∈ circ u) ∧
      ∃ u : V, u ≠ 0 ∧ inner ℝ u (enum α) = 0 ∧
        ∀ y, (∃ β γ, ∃ hβ : β < α, ∃ hγ : γ < α, β ≠ γ ∧ ∃ u1 u2, rec β hβ = some u1 ∧
          rec γ hγ = some u2 ∧ y ∈ circ u1 ∧ y ∈ circ u2) → inner ℝ u y ≠ 0
    then some (Classical.choose h.2.2) else none

noncomputable def U : ι → Option V := (wellFounded_lt (α := ι)).fix stepF

theorem U_eq (α : ι) : U α = stepF α (fun β _ => U β) :=
  WellFounded.fix_eq _ _ _

def Dbl (α : ι) : Set V := {y | ∃ β γ, ∃ hβ : β < α, ∃ hγ : γ < α, β ≠ γ ∧ ∃ u1 u2, U β = some u1 ∧
          U γ = some u2 ∧ y ∈ circ u1 ∧ y ∈ circ u2}

theorem spec {α : ι} {u : V} (h : U α = some u) :
    u ≠ 0 ∧ inner ℝ u (enum α) = 0 ∧ ‖enum α‖ = 1 ∧
      (¬ ∃ β, ∃ hβ : β < α, ∃ v, U β = some v ∧ enum α ∈ circ v) ∧
      ∀ y ∈ Dbl α, inner ℝ u y ≠ 0 := by
  rw [U_eq, stepF] at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hc.2.2
  exact ⟨h1, h2, hc.1, hc.2.1, fun y hy => h3 y hy⟩

theorem none_case {α : ι} (h : U α = none) (h1 : ‖enum α‖ = 1)
    (h2 : ¬ ∃ β, ∃ hβ : β < α, ∃ v, U β = some v ∧ enum α ∈ circ v) :
    ¬ ∃ u : V, u ≠ 0 ∧ inner ℝ u (enum α) = 0 ∧ ∀ y ∈ Dbl α, inner ℝ u y ≠ 0 := by
  rintro ⟨u, hu0, hu1, hu2⟩
  rw [U_eq, stepF] at h
  split_ifs at h with hc
  exact hc ⟨h1, h2, u, hu0, hu1, fun y hy => hu2 y hy⟩

theorem Dbl_small (α : ι) : Cardinal.mk (Dbl α) < Cardinal.continuum := by
  let Q : (Iio α × Iio α) → Set V := fun p => {y | p.1.1 < p.2.1 ∧ ∃ u1 u2, U p.1 = some u1 ∧
    U p.2 = some u2 ∧ y ∈ circ u1 ∧ y ∈ circ u2}
  have hsub : Dbl α ⊆ ⋃ p, Q p := by
    rintro y ⟨β, γ, hβ, hγ, hne, u1, u2, e1, e2, hy1, hy2⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.mem_iUnion.2 ⟨(⟨β, hβ⟩, ⟨γ, hγ⟩), hlt, u1, u2, e1, e2, hy1, hy2⟩
    · exact Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩, ⟨β, hβ⟩), hlt, u2, u1, e2, e1, hy2, hy1⟩
  have hQ : ∀ p, (Q p).Finite := by
    intro p
    by_cases hlt : p.1.1 < p.2.1
    · cases h1 : U p.1 with
      | none =>
        refine Set.finite_empty.subset ?_
        rintro y ⟨_, v1, v2, e1, _⟩
        rw [h1] at e1; cases e1
      | some u1 =>
        cases h2 : U p.2 with
        | none =>
          refine Set.finite_empty.subset ?_
          rintro y ⟨_, v1, v2, _, e2, _⟩
          rw [h2] at e2; cases e2
        | some u2 =>
          have s1 := spec h1
          have s2 := spec h2
          have hz2 : enum p.2 ∈ circ u2 := ⟨s2.2.2.1, s2.2.1⟩
          have hz1 : enum p.2 ∉ circ u1 := fun hm => s2.2.2.2.1 ⟨p.1, hlt, u1, h1, hm⟩
          refine (inter_finite u1 u2 (enum p.2) s1.1 s2.1 hz2 hz1).subset ?_
          rintro y ⟨_, v1, v2, e1, e2, hy1, hy2⟩
          rw [h1] at e1; rw [h2] at e2
          cases e1; cases e2
          exact ⟨hy1, hy2⟩
    · refine Set.finite_empty.subset ?_
      rintro y ⟨hl, _⟩
      exact absurd hl hlt
  have hIio : Cardinal.mk (Iio α) < Cardinal.continuum := Cardinal.mk_Iio_toType_ord_lt α
  calc Cardinal.mk (Dbl α) ≤ Cardinal.mk (⋃ p, Q p) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.mk (Iio α × Iio α) * ⨆ p, Cardinal.mk (Q p) := Cardinal.mk_iUnion_le _
    _ ≤ Cardinal.mk (Iio α × Iio α) * Cardinal.aleph0 := by
        gcongr
        exact ciSup_le' fun p => (hQ p).lt_aleph0.le
    _ < Cardinal.continuum := by
        refine Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum ?_ Cardinal.aleph0_lt_continuum
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hIio hIio


theorem covered (x : V) (hx : ‖x‖ = 1) : ∃ α u, U α = some u ∧ x ∈ circ u := by
  by_contra hcov
  push_neg at hcov
  set α := enum.symm x with hα
  have hxα : enum α = x := by simp [hα]
  cases h : U α with
  | some u =>
    have s := spec h
    exact hcov α u h ⟨hx, by rw [← hxα]; exact s.2.1⟩
  | none =>
    have h2 : ¬ ∃ β, ∃ hβ : β < α, ∃ v, U β = some v ∧ enum α ∈ circ v := by
      rintro ⟨β, _, v, hv, hm⟩
      rw [hxα] at hm
      exact hcov β v hv hm
    apply none_case h (by rw [hxα]; exact hx) h2
    rw [hxα]
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
    refine good_dir x hx0 (Dbl α) (Dbl_small α) ?_
    rintro y ⟨β, γ, hβ, hγ, hne, u1, u2, e1, e2, hy1, hy2⟩ s rfl
    have hs : s ≠ 0 := by
      intro hs0
      have := hy1.1
      rw [hs0, zero_smul, norm_zero] at this
      exact zero_ne_one this
    have hin : inner ℝ u1 x = 0 := by
      have := hy1.2
      rw [real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hs
    exact hcov β u1 e1 ⟨hx, hin⟩

theorem no_three (y : V) {β1 β2 γ : ι} {u1 u2 u3 : V} (h1 : β1 < γ) (h2 : β2 < γ) (hne : β1 ≠ β2)
    (e1 : U β1 = some u1) (e2 : U β2 = some u2) (e3 : U γ = some u3)
    (hy1 : y ∈ circ u1) (hy2 : y ∈ circ u2) (hy3 : y ∈ circ u3) : False :=
  (spec e3).2.2.2.2 y ⟨β1, β2, h1, h2, hne, u1, u2, e1, e2, hy1, hy2⟩ hy3.2

end OMA.P316838

theorem OMA.solution : type_of% @OMA.S_mo_316838.main := by
  refine ⟨{C | ∃ α u, OMA.P316838.U α = some u ∧ C = OMA.P316838.circ u}, ?_, ?_⟩
  · rintro C ⟨α, u, h, rfl⟩
    exact ⟨u, (OMA.P316838.spec h).1, rfl⟩
  · intro x hx
    set S := {C ∈ {C | ∃ α u, OMA.P316838.U α = some u ∧ C = OMA.P316838.circ u} | x ∈ C} with hS
    have hne : S.Nonempty := by
      obtain ⟨α, u, h, hm⟩ := OMA.P316838.covered x hx
      exact ⟨_, ⟨α, u, h, rfl⟩, hm⟩
    have hle : ¬ (3 ≤ S.encard) := by
      intro h3
      obtain ⟨t, hts, ht3⟩ := Set.exists_subset_encard_eq h3
      obtain ⟨C1, C2, C3, h12, h13, h23, rfl⟩ := Set.encard_eq_three.1 ht3
      have m1 := hts (by simp : C1 ∈ ({C1, C2, C3} : Set _))
      have m2 := hts (by simp : C2 ∈ ({C1, C2, C3} : Set _))
      have m3 := hts (by simp : C3 ∈ ({C1, C2, C3} : Set _))
      obtain ⟨⟨a1, v1, e1, rfl⟩, x1⟩ := m1
      obtain ⟨⟨a2, v2, e2, rfl⟩, x2⟩ := m2
      obtain ⟨⟨a3, v3, e3, rfl⟩, x3⟩ := m3
      have d12 : a1 ≠ a2 := by rintro rfl; rw [e1] at e2; cases e2; exact h12 rfl
      have d13 : a1 ≠ a3 := by rintro rfl; rw [e1] at e3; cases e3; exact h13 rfl
      have d23 : a2 ≠ a3 := by rintro rfl; rw [e2] at e3; cases e3; exact h23 rfl
      rcases lt_trichotomy a1 a2 with l12 | l12 | l12
      · rcases lt_trichotomy a2 a3 with l23 | l23 | l23
        · exact OMA.P316838.no_three x (l12.trans l23) l23 d12 e1 e2 e3 x1 x2 x3
        · exact d23 l23
        · exact OMA.P316838.no_three x l12 l23 d13 e1 e3 e2 x1 x3 x2
      · exact d12 l12
      · rcases lt_trichotomy a1 a3 with l13 | l13 | l13
        · exact OMA.P316838.no_three x l13 (l12.trans l13) d12 e1 e2 e3 x1 x2 x3
        · exact d13 l13
        · exact OMA.P316838.no_three x l12 l13 d23 e2 e3 e1 x2 x3 x1
    have h1 : 1 ≤ S.encard := Set.one_le_encard_iff_nonempty.2 hne
    have hlt : S.encard < 3 := lt_of_not_ge hle
    have htop : S.encard ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hk] at h1 hlt ⊢
    norm_cast at h1 hlt ⊢
    omega
