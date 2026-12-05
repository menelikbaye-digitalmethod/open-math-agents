import OMAStatements.S_mo_156721

open Set Topology TopologicalSpace Function
namespace OMA.S_mo_156721

private abbrev Ambient := (ℝ × ℝ) × (ℕ → ℝ)

private def region (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1^2 < p.2 + 1 ∨ (p.1^2 = p.2 + 1 ∧ p.1 ∈ S)}

private def tails : Set (ℕ → ℝ) := {x | ∃ k, ∀ j ≥ k, x j = 0}

private def piece (S : Set ℝ) : Set Ambient := region S ×ˢ tails

private theorem region_convex (S : Set ℝ) : Convex ℝ (region S) := by
  apply convex_iff_forall_pos.mpr
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz a b ha hb hab
  change x^2 < y+1 ∨ (x^2 = y+1 ∧ x ∈ S) at hx
  change z^2 < w+1 ∨ (z^2 = w+1 ∧ z ∈ S) at hz
  change (a*x+b*z)^2 < a*y+b*w+1 ∨
    ((a*x+b*z)^2 = a*y+b*w+1 ∧ a*x+b*z ∈ S)
  have heq : a*y + b*w + 1 - (a*x+b*z)^2 =
      a*(y+1-x^2) + b*(w+1-z^2) + a*b*(x-z)^2 := by
    rw [show b = 1-a by linarith]
    ring
  have hx' : 0 ≤ y+1-x^2 := by rcases hx with h|⟨h,_⟩ <;> linarith
  have hz' : 0 ≤ w+1-z^2 := by rcases hz with h|⟨h,_⟩ <;> linarith
  by_cases h : x = z
  · subst z
    rw [← add_mul, hab, one_mul]
    rcases hx with hx|⟨hx,hm⟩
    · left
      nlinarith [mul_pos ha (show 0 < y+1-x^2 by linarith), mul_nonneg hb.le hz',
        show a*x + b*x = x by rw [← add_mul,hab,one_mul]]
    · rcases hz with hz|⟨hz,_⟩
      · left
        nlinarith [mul_pos hb (show 0 < w+1-x^2 by linarith), mul_nonneg ha.le hx',
          show a*x + b*x = x by rw [← add_mul,hab,one_mul]]
      · right
        refine ⟨?_,hm⟩
        linear_combination a * hx + b * hz + (1-x^2) * hab
  · left
    have hp := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    linarith [mul_nonneg ha.le hx',mul_nonneg hb.le hz']

private theorem piece_convex (S : Set ℝ) : Convex ℝ (piece S) := by
  apply (region_convex S).prod
  rintro x ⟨k,hk⟩ y ⟨l,hl⟩ a b _ _ _
  refine ⟨max k l, fun j hj => ?_⟩
  simp [Pi.add_apply,Pi.smul_apply,hk j ((le_max_left k l).trans hj),
    hl j ((le_max_right k l).trans hj)]

private theorem origin_plane (S : Set ℝ) : (0,0) ∈ region S := by
  exact Or.inl (by norm_num)

private theorem tails_zero : (0 : ℕ → ℝ) ∈ tails := ⟨0, fun _ _ => rfl⟩

private instance (S : Set ℝ) : Nonempty (piece S) :=
  ⟨⟨((0,0),0), origin_plane S, tails_zero⟩⟩

private theorem infinite_dim (S : Set ℝ) : ¬FiniteDimensional ℝ (Submodule.span ℝ (piece S)) := by
  intro h
  let span := Submodule.span ℝ (piece S)
  have he (j : ℕ) : ((0,0),Pi.single j (1:ℝ)) ∈ piece S := by
    refine ⟨origin_plane S,j+1,fun i hi => ?_⟩
    exact Pi.single_eq_of_ne (by omega : i ≠ j) _
  let v (j : ℕ) : span := ⟨_,Submodule.subset_span (he j)⟩
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) v
  let proj := (LinearMap.snd ℝ (ℝ × ℝ) (ℕ → ℝ)).comp span.subtype
  exact LinearIndependent.of_comp proj (Pi.linearIndependent_single_one ℕ ℝ)

end OMA.S_mo_156721

namespace OMA.S_mo_156721

private theorem piece_not_baire (S : Set ℝ) : ¬BaireSpace (piece S) := by
  intro h
  let U (j : ℕ) := {x : piece S | x.val.2 j ≠ 0}
  have hop (j : ℕ) : IsOpen (U j) :=
    isOpen_ne_fun ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
      continuous_const
  have hdense (j : ℕ) : Dense (U j) := by
    intro x
    let line (t : ℝ) : piece S :=
      ⟨(x.val.1, update x.val.2 j t), x.property.1, by
        obtain ⟨k,hk⟩ := x.property.2
        refine ⟨max k (j+1),fun i hi => ?_⟩
        change update x.val.2 j t i = 0
        rw [Function.update_of_ne (by omega : i ≠ j)]
        exact hk i ((le_max_left ..).trans hi)⟩
    have hc : Continuous line := by
      apply Continuous.subtype_mk
      exact continuous_const.prodMk (Continuous.update (f := fun _ : ℝ => x.val.2)
        continuous_const j continuous_id)
    have he : line (x.val.2 j) = x := by
      apply Subtype.ext
      simp [line]
    rw [← he]
    apply closure_mono (t := U j) _ (mem_closure_image hc.continuousAt
      (dense_compl_singleton (0:ℝ) (x.val.2 j)))
    rintro _ ⟨t,ht,rfl⟩
    simpa [U,line] using ht
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen_nat hop hdense).nonempty
  obtain ⟨j,hj⟩ := x.property.2
  exact (mem_iInter.mp hx j) (hj j le_rfl)

private theorem piece_not_polish (S : Set ℝ) : ¬PolishSpace (piece S) := by
  intro h
  let := upgradeIsCompletelyMetrizable (piece S)
  exact piece_not_baire S inferInstance

private theorem piece_not_lc (S : Set ℝ) : ¬LocallyCompactSpace (piece S) := by
  intro h
  exact piece_not_baire S inferInstance

end OMA.S_mo_156721

open Cardinal
open scoped Cardinal
namespace OMA.S_mo_156721

private def probe (x : ℝ) : Ambient := ((x,x^2-1),0)

private theorem recover (S : Set ℝ) : probe ⁻¹' piece S = S := by
  ext x
  change ((x^2 < x^2-1+1 ∨ (x^2 = x^2-1+1 ∧ x ∈ S)) ∧ (0 : ℕ → ℝ) ∈ tails) ↔ x ∈ S
  simp [tails_zero]

private theorem new_type (t : Set (Set ℝ)) (ht : t.Finite) :
    ∃ S : Set ℝ, ∀ A ∈ t, ¬Nonempty (piece A ≃ₜ piece S) := by
  classical
  by_contra! hall
  let Code := (i : t) × C(piece i.val, Ambient)
  let decode (i : Code) : Set ℝ := probe ⁻¹' range i.2
  have hsur : Surjective decode := by
    intro S
    obtain ⟨A,hA,⟨e⟩⟩ := hall S
    let f : C(piece A,Ambient) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
    have hr : range f = piece S := by
      ext z
      constructor
      · rintro ⟨x,rfl⟩
        exact (e x).property
      · intro hz
        obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
        exact ⟨x,congrArg Subtype.val hx⟩
    exact ⟨⟨⟨A,hA⟩,f⟩, (congrArg (fun r => probe ⁻¹' r) hr).trans (recover S)⟩
  let enc (i : Code) : t × (ℕ → Ambient) := (i.1, i.2 ∘ denseSeq (piece i.1.val))
  have hinj : Injective enc := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    obtain ⟨hij,hfg⟩ := Prod.mk.inj he
    change i = j at hij
    subst j
    have h : (f : piece i.val → Ambient) = g :=
      (denseRange_denseSeq _).equalizer f.continuous g.continuous hfg
    have : f = g := DFunLike.coe_injective h
    subst g
    rfl
  let := ht.fintype
  have hsize : Cardinal.mk Ambient = 𝔠 := by
    simp only [Ambient, mk_prod,lift_id,← power_def,mk_nat,mk_real,continuum_power_aleph0,
      continuum_mul_self]
  have hend : Cardinal.mk (t × (ℕ → Ambient)) ≤ 𝔠 := by
    simp only [mk_prod,lift_id,← power_def,hsize,mk_nat,continuum_power_aleph0]
    calc
      _ ≤ ℵ₀ * 𝔠 := by gcongr; exact (lt_aleph0_of_finite t).le
      _ = 𝔠 := aleph0_mul_continuum
  have h : Cardinal.mk (Set ℝ) ≤ 𝔠 :=
    (mk_le_of_surjective hsur).trans ((mk_le_of_injective hinj).trans hend)
  rw [mk_set,mk_real] at h
  exact (cantor 𝔠).not_ge h

end OMA.S_mo_156721

theorem OMA.solution : type_of% @OMA.S_mo_156721.main := by
  classical
  obtain ⟨s,hs⟩ := Set.seq_of_forall_finite_exists
    (P := fun S t => ∀ A ∈ t, ¬Nonempty (OMA.S_mo_156721.piece A ≃ₜ OMA.S_mo_156721.piece S))
    OMA.S_mo_156721.new_type
  refine ⟨fun n => TopCat.of (OMA.S_mo_156721.piece (s n)),fun n => ?_,?_⟩
  · exact ⟨OMA.S_mo_156721.Ambient,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,
      OMA.S_mo_156721.piece_convex _,OMA.S_mo_156721.infinite_dim _,OMA.S_mo_156721.piece_not_lc _,
      OMA.S_mo_156721.piece_not_polish _,⟨Homeomorph.refl _⟩⟩
  · intro i j hij he
    rcases lt_or_gt_of_ne hij with hl|hl
    · exact hs j _ ⟨i,hl,rfl⟩ he
    · exact hs i _ ⟨j,hl,rfl⟩ ⟨he.some.symm⟩
