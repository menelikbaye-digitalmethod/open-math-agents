import OMAStatements.S_mo_314770

open CategoryTheory CategoryTheory.Limits Topology OMA.S_mo_314770

namespace OMA_mo_314770_Proof

/-- The base space `B = ℝ`, which is locally connected and locally compact. -/
private abbrev B : TopCat.{0} := TopCat.of ℝ

/-- The pre-quotient space `E = ℕ × ℝ` (disjoint union of countably many real lines). -/
private abbrev E : Type 0 := ℕ × ℝ

/-- Equivalence relation collapsing `(n, 0) ~ (0, 0)` for all `n : ℕ` to form the countable fan. -/
private def fanRel (p₁ p₂ : E) : Prop :=
  p₁ = p₂ ∨ (p₁.2 = 0 ∧ p₂.2 = 0)

private def fanSetoid : Setoid E where
  r := fanRel
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun heq => Or.inl heq.symm) fun h0 => Or.inr ⟨h0.2, h0.1⟩
      trans := fun h₁₂ h₂₃ => by
        rcases h₁₂ with rfl | ⟨h1, _⟩
        · exact h₂₃
        · rcases h₂₃ with rfl | ⟨_, h3⟩
          · exact Or.inr ⟨h1, by assumption⟩
          · exact Or.inr ⟨h1, h3⟩ }

/-- The countable fan `Q = (ℕ × ℝ) / {(n, 0) ~ (0, 0)}` with the quotient topology. -/
private abbrev Q : Type 0 := Quotient fanSetoid

private def q : E → Q := Quotient.mk fanSetoid

private def starPt : Q := q (0, 0)

private lemma isQuotientMap_q : IsQuotientMap q := isQuotientMap_quotient_mk'

private lemma q_eq_iff (p₁ p₂ : E) : q p₁ = q p₂ ↔ p₁ = p₂ ∨ (p₁.2 = 0 ∧ p₂.2 = 0) :=
  Quotient.eq (r := fanSetoid)

private lemma q_zero_eq (n : ℕ) : q (n, 0) = starPt :=
  (q_eq_iff (n, 0) (0, 0)).mpr (Or.inr ⟨rfl, rfl⟩)

/-- The Sierpinski space on two points (`tt` open, `ff` closed). -/
private structure Sierp : Type 0 where
  val : Bool

private def Sierp.tt : Sierp := ⟨true⟩
private def Sierp.ff : Sierp := ⟨false⟩

private instance : TopologicalSpace Sierp := TopologicalSpace.generateFrom {{Sierp.tt}}

private lemma isClosed_ff_sierp : IsClosed ({Sierp.ff} : Set Sierp) := by
  rw [← isOpen_compl_iff]
  have hcompl : ({Sierp.ff} : Set Sierp)ᶜ = {Sierp.tt} := by
    ext ⟨b⟩
    cases b <;> simp [Sierp.tt, Sierp.ff]
  rw [hcompl]
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)

private lemma continuous_to_sierp_iff {X : Type*} [TopologicalSpace X] (f : X → Sierp) :
    Continuous f ↔ IsOpen (f ⁻¹' {Sierp.tt}) := by
  rw [continuous_generateFrom_iff]
  constructor
  · intro h
    exact h {Sierp.tt} (Set.mem_singleton _)
  · intro h s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact h

/-- Trivial bundle `ℝ × Y → ℝ` as an object of `Over B`. -/
private def overProd (Y : Type 0) [TopologicalSpace Y] : Over B :=
  Over.mk (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (ℝ × Y) ⟶ B)

/-- Bundle morphism `ℝ × Y → ℝ × Y'` over `B` induced by a continuous map `h : Y → Y'`. -/
private def overProdMap {Y Y' : Type 0} [TopologicalSpace Y] [TopologicalSpace Y']
    (h : Y → Y') (hh : Continuous h) : overProd Y ⟶ overProd Y' :=
  Over.homMk (TopCat.ofHom ⟨Prod.map id h, continuous_id.prodMap hh⟩) rfl

private def fMap : overProd ℕ ⟶ overProd E :=
  overProdMap (fun n : ℕ => (n, (0 : ℝ))) (by fun_prop)

private def gMap : overProd ℕ ⟶ overProd E :=
  overProdMap (fun _ : ℕ => ((0 : ℕ), (0 : ℝ))) (by fun_prop)

private def πMap : overProd E ⟶ overProd Q :=
  overProdMap q isQuotientMap_q.continuous

private lemma fg_π_eq : fMap ≫ πMap = gMap ≫ πMap := by
  ext ⟨b, n⟩
  exact Prod.ext rfl (q_zero_eq n)

/-- Because `ℝ` is locally compact, `ℝ × E ↠ ℝ × Q` is a coequalizer of `(fMap, gMap)` in
`Over B`. -/
private noncomputable def isColimit_fanCofork : IsColimit (Cofork.ofπ πMap fg_π_eq) :=
  Cofork.IsColimit.mk _
    (fun s =>
      let descFun : ℝ × Q → s.pt.left := fun p =>
        Quotient.liftOn p.2 (fun x => s.π.left (p.1, x)) fun x₁ x₂ h => by
          rcases h with rfl | ⟨hx₁, hx₂⟩
          · rfl
          · have hcond : ∀ n : ℕ, s.π.left (p.1, (n, 0)) = s.π.left (p.1, (0, 0)) := fun n => by
              have hc := congrArg (fun (k : overProd ℕ ⟶ s.pt) => k.left (p.1, n)) s.condition
              exact hc
            have h1 : x₁ = (x₁.1, 0) := Prod.ext rfl hx₁
            have h2 : x₂ = (x₂.1, 0) := Prod.ext rfl hx₂
            rw [h1, h2, hcond x₁.1, hcond x₂.1]
      have hcont : Continuous descFun :=
        isQuotientMap_q.continuous_lift_prod_right (by exact s.π.left.hom.continuous)
      Over.homMk (TopCat.ofHom ⟨descFun, hcont⟩) (by
        ext ⟨b, y⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep y
        have hw := congrArg (fun (k : TopCat.of (ℝ × E) ⟶ B) => k (b, x)) (Over.w s.π)
        exact hw))
    (fun s => by
      ext ⟨b, x⟩
      rfl)
    (fun s m hm => by
      ext ⟨b, y⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep y
      have := congrArg (fun (k : overProd E ⟶ s.pt) => k.left (b, x)) hm
      exact this)

/-- Homeomorphism identifying the pullback of `ℝ × Y → ℝ` along `ev_0 : C(I, ℝ) → ℝ` with
`C(I, ℝ) × Y`. -/
private noncomputable def pullbackHomeo (Y : Type 0) [TopologicalSpace Y] :
    { p : (ℝ × Y) × C(unitInterval, ℝ) // p.1.1 = p.2 0 } ≃ₜ C(unitInterval, ℝ) × Y where
  toFun p := (p.1.2, p.1.1.2)
  invFun z := ⟨((z.1 0, z.2), z.1), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Prod.ext p.2.symm rfl
    · rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := Continuous.subtype_mk
    (((continuous_eval_const (0 : unitInterval)).comp continuous_fst).prodMk continuous_snd |>.prodMk
      continuous_fst) _

/-- Natural isomorphism `(Over.pullback (ev0 B) ⋙ Over.forget (pathSpace B)).obj (overProd Y)
≅ TopCat.of (C(unitInterval, ℝ) × Y)`. -/
private noncomputable def pullbackOverProdIso (Y : Type 0) [TopologicalSpace Y] :
    (Over.pullback (ev0 B) ⋙ Over.forget (pathSpace B)).obj (overProd Y) ≅
      TopCat.of (C(unitInterval, ℝ) × Y) :=
  TopCat.pullbackIsoProdSubtype (overProd Y).hom (ev0 B) ≪≫ TopCat.isoOfHomeo (pullbackHomeo Y)

private lemma pullbackOverProdIso_natural {Y Y' : Type 0} [TopologicalSpace Y] [TopologicalSpace Y']
    (h : Y → Y') (hh : Continuous h) (γ : C(unitInterval, ℝ)) (y : Y) :
    ((pullbackOverProdIso Y).inv ≫
        (Over.pullback (ev0 B) ⋙ Over.forget (pathSpace B)).map (overProdMap h hh) ≫
        (pullbackOverProdIso Y').hom) (γ, y) =
      (γ, h y) := by
  let F := Over.pullback (ev0 B) ⋙ Over.forget (pathSpace B)
  let x : F.obj (overProd Y) := (pullbackOverProdIso Y).inv (γ, y)
  have hfst : pullback.fst (overProd Y).hom (ev0 B) x = (γ 0, y) := by
    exact TopCat.pullbackIsoProdSubtype_inv_fst_apply (overProd Y).hom (ev0 B)
      ⟨((γ 0, y), γ), rfl⟩
  have hsnd : pullback.snd (overProd Y).hom (ev0 B) x = γ := by
    exact TopCat.pullbackIsoProdSubtype_inv_snd_apply (overProd Y).hom (ev0 B)
      ⟨((γ 0, y), γ), rfl⟩
  have hmap_fst :
      pullback.fst (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x) = (γ 0, h y) := by
    have hcomp : F.map (overProdMap h hh) ≫ pullback.fst (overProd Y').hom (ev0 B) =
        pullback.fst (overProd Y).hom (ev0 B) ≫ (overProdMap h hh).left :=
      pullback.lift_fst _ _ _
    have hl := ConcreteCategory.congr_hom hcomp x
    change pullback.fst (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x) =
      (overProdMap h hh).left (pullback.fst (overProd Y).hom (ev0 B) x) at hl
    rw [hl, hfst]
    rfl
  have hmap_snd :
      pullback.snd (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x) = γ := by
    have hcomp : F.map (overProdMap h hh) ≫ pullback.snd (overProd Y').hom (ev0 B) =
        pullback.snd (overProd Y).hom (ev0 B) :=
      pullback.lift_snd _ _ _
    have hr := ConcreteCategory.congr_hom hcomp x
    change pullback.snd (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x) =
      pullback.snd (overProd Y).hom (ev0 B) x at hr
    rw [hr, hsnd]
  change (pullback.snd (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x),
    (pullback.fst (overProd Y').hom (ev0 B) (F.map (overProdMap h hh) x)).2) = (γ, h y)
  rw [hmap_fst, hmap_snd]
  rfl

/-- If `Over.pullback (ev0 B)` is a left adjoint, then every set `D ⊆ C(I, ℝ) × Q` whose preimage
under `Prod.map id q` is closed must itself be closed. -/
private lemma isClosed_of_preimage_closed_of_isLeftAdjoint
    (hL : Functor.IsLeftAdjoint (Over.pullback (ev0 B)))
    (D : Set (C(unitInterval, ℝ) × Q))
    (hD : IsClosed ((Prod.map id q) ⁻¹' D)) :
    IsClosed D := by
  classical
  let F := Over.pullback (ev0 B) ⋙ Over.forget (pathSpace B)
  have : PreservesColimits F := Limits.comp_preservesColimits _ _
  have hFcolim : IsColimit (F.mapCocone (Cofork.ofπ πMap fg_π_eq)) :=
    isColimitOfPreserves F isColimit_fanCofork
  let χ : C(unitInterval, ℝ) × Q → Sierp := fun z => ⟨decide (z ∉ D)⟩
  have hχ_pre : χ ⁻¹' {Sierp.tt} = Dᶜ := by
    ext z
    simp [χ, Sierp.tt]
  have hχ_false : χ ⁻¹' {Sierp.ff} = D := by
    ext z
    simp [χ, Sierp.ff]
  have hχq_cont : Continuous (χ ∘ Prod.map id q) := by
    rw [continuous_to_sierp_iff]
    change IsOpen ((Prod.map id q) ⁻¹' (χ ⁻¹' {Sierp.tt}))
    rw [hχ_pre, Set.preimage_compl]
    exact hD.isOpen_compl
  let h₁ : F.obj (overProd E) ⟶ TopCat.of Sierp :=
    (pullbackOverProdIso E).hom ≫ TopCat.ofHom ⟨χ ∘ Prod.map id q, hχq_cont⟩
  have hfg : F.map fMap ≫ h₁ = F.map gMap ≫ h₁ := by
    ext x
    rcases hzeq : (pullbackOverProdIso ℕ).hom x with ⟨γ, n⟩
    have hx : x = (pullbackOverProdIso ℕ).inv (γ, n) := by
      rw [← hzeq]
      exact (ConcreteCategory.congr_hom (pullbackOverProdIso ℕ).hom_inv_id x).symm
    rw [hx]
    have hf := pullbackOverProdIso_natural (fun n : ℕ => (n, (0 : ℝ))) (by fun_prop) γ n
    have hg := pullbackOverProdIso_natural (fun _ : ℕ => ((0 : ℕ), (0 : ℝ))) (by fun_prop) γ n
    change χ (Prod.map id q (((pullbackOverProdIso ℕ).inv ≫ F.map fMap ≫
        (pullbackOverProdIso E).hom) (γ, n))) =
      χ (Prod.map id q (((pullbackOverProdIso ℕ).inv ≫ F.map gMap ≫
        (pullbackOverProdIso E).hom) (γ, n)))
    dsimp only [F, fMap, gMap, E]
    rw [hf, hg]
    simp only [Prod.map_apply, id_eq, q_zero_eq]
  let c' : Cocone (parallelPair fMap gMap ⋙ F) :=
    { pt := TopCat.of Sierp
      ι :=
        { app := fun j => match j with
            | WalkingParallelPair.zero => F.map fMap ≫ h₁
            | WalkingParallelPair.one => h₁
          naturality := by
            rintro _ _ (_ | _ | _)
            · simp
            · simp [hfg]
            · simp } }
  let k : F.obj (overProd Q) ⟶ TopCat.of Sierp := hFcolim.desc c'
  have hk_fac : F.map πMap ≫ k = h₁ := hFcolim.fac c' WalkingParallelPair.one
  let k' : C(unitInterval, ℝ) × Q → Sierp := (pullbackOverProdIso Q).inv ≫ k
  have hk'_eq : k' = χ := by
    ext ⟨γ, y⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have hπ := pullbackOverProdIso_natural q isQuotientMap_q.continuous γ x
    have h1 := ConcreteCategory.congr_hom hk_fac ((pullbackOverProdIso E).inv (γ, x))
    have h2 : k' (γ, q x) = (F.map πMap ≫ k) ((pullbackOverProdIso E).inv (γ, x)) := by
      change k ((pullbackOverProdIso Q).inv (γ, q x)) =
        k (F.map πMap ((pullbackOverProdIso E).inv (γ, x)))
      congr 1
      apply (TopCat.mono_iff_injective (pullbackOverProdIso Q).hom).mp inferInstance
      have hinv := ConcreteCategory.congr_hom (pullbackOverProdIso Q).inv_hom_id (γ, q x)
      exact hinv.trans hπ.symm
    change k' (γ, q x) = χ (γ, q x)
    rw [h2, h1]
    change χ (Prod.map id q (((pullbackOverProdIso E).inv ≫ (pullbackOverProdIso E).hom) (γ, x))) =
      χ (γ, q x)
    rw [Iso.inv_hom_id]
    rfl
  have hχ_cont : Continuous χ := hk'_eq ▸ ((pullbackOverProdIso Q).inv ≫ k).hom.continuous
  rw [← hχ_false]
  exact isClosed_ff_sierp.preimage hχ_cont

/-- Midpoint `m k = 3 / 2^(k + 2)` and half-width `r k = 1 / 2^(k + 2)` of the `k`-th tent
function on `[0, 1]`. -/
private noncomputable def m (k : ℕ) : ℝ := 3 / (2 : ℝ) ^ (k + 2)

private noncomputable def r (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k + 2)

private lemma r_pos (k : ℕ) : 0 < r k := by
  unfold r
  positivity

private lemma m_mem_I (k : ℕ) : m k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold m
  constructor
  · positivity
  · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
    rw [div_le_one (by positivity)]
    linarith

private noncomputable def mPt (k : ℕ) : unitInterval := ⟨m k, m_mem_I k⟩

/-- Disjointly supported tent functions `e k ∈ C([0, 1], ℝ)` peaking at `m k` with height `1`. -/
private noncomputable def tent (k : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => max 0 (1 - |t.1 - m k| / r k), by fun_prop⟩

private lemma tent_self (k : ℕ) : tent k (mPt k) = 1 := by
  simp [tent, mPt]

private lemma tent_nonneg (k : ℕ) (t : unitInterval) : 0 ≤ tent k t :=
  le_max_left _ _

private lemma tent_le_one (k : ℕ) (t : unitInterval) : tent k t ≤ 1 := by
  refine max_le (by norm_num) ?_
  have : 0 ≤ |t.1 - m k| / r k := div_nonneg (abs_nonneg _) (r_pos k).le
  linarith

private lemma norm_tent_le_one (k : ℕ) : ‖tent k‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg k t)]
  exact tent_le_one k t

private lemma tent_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k) : tent j (mPt k) = 0 := by
  change max 0 (1 - |m k - m j| / r j) = 0
  rw [max_eq_left_iff]
  have hgt : r j < |m k - m j| := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hposj : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
      have hposk : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
      have hmk_lt : m k < m j - r j := by
        unfold m r
        have h1 : 3 / (2 : ℝ) ^ (k + 2) < 4 / (2 : ℝ) ^ (k + 2) :=
          div_lt_div_of_pos_right (by norm_num) hposk
        have h2 : 4 / (2 : ℝ) ^ (k + 2) ≤ 2 / (2 : ℝ) ^ (j + 2) := by
          rw [div_le_div_iff₀ hposk hposj]
          have hpow' : 2 * (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (k + 2) := by
            simpa [pow_succ, mul_comm] using hpow
          linarith
        have h3 : 3 / (2 : ℝ) ^ (j + 2) - 1 / (2 : ℝ) ^ (j + 2) = 2 / (2 : ℝ) ^ (j + 2) := by ring
        linarith
      have hrj := r_pos j
      rw [abs_of_neg (by linarith)]
      linarith
    · have hpow : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (j + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hposj : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
      have hposk : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
      have hmj_lt : m j + r j < m k := by
        unfold m r
        have h1 : 2 / (2 : ℝ) ^ (k + 2) < 3 / (2 : ℝ) ^ (k + 2) :=
          div_lt_div_of_pos_right (by norm_num) hposk
        have h2 : 4 / (2 : ℝ) ^ (j + 2) ≤ 2 / (2 : ℝ) ^ (k + 2) := by
          rw [div_le_div_iff₀ hposj hposk]
          have hpow' : 2 * (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (j + 2) := by
            simpa [pow_succ, mul_comm] using hpow
          linarith
        have h3 : 3 / (2 : ℝ) ^ (j + 2) + 1 / (2 : ℝ) ^ (j + 2) = 4 / (2 : ℝ) ^ (j + 2) := by ring
        linarith
      have hrj := r_pos j
      rw [abs_of_pos (by linarith)]
      linarith
  have hdiv : 1 < |m k - m j| / r j := (one_lt_div (r_pos j)).mpr hgt
  linarith

private lemma dist_smul_tent_ge {c : ℝ} (hc : 0 ≤ c) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    c ≤ dist (c • tent k₁) (c • tent k₂) := by
  have hpt : ‖(c • tent k₁ - c • tent k₂) (mPt k₁)‖ ≤ ‖c • tent k₁ - c • tent k₂‖ :=
    ContinuousMap.norm_coe_le_norm (c • tent k₁ - c • tent k₂) (mPt k₁)
  rw [dist_eq_norm]
  have heval : (c • tent k₁ - c • tent k₂) (mPt k₁) = c := by
    change c * tent k₁ (mPt k₁) - c * tent k₂ (mPt k₁) = c
    rw [tent_self, tent_eq_zero_of_ne hne.symm, mul_one, mul_zero, sub_zero]
  rw [heval, Real.norm_eq_abs, abs_of_nonneg hc] at hpt
  exact hpt

/-- The counterexample subset `D ⊆ C([0, 1], ℝ) × Q`. -/
private def D : Set (C(unitInterval, ℝ) × Q) :=
  { z | ∃ n k : ℕ, z = ((1 / ((n : ℝ) + 1)) • tent k, q (n, 1 / ((k : ℝ) + 1))) }

private lemma zero_star_not_mem_D : ((0 : C(unitInterval, ℝ)), starPt) ∉ D := by
  rintro ⟨n, k, h⟩
  have hq : starPt = q (n, 1 / ((k : ℝ) + 1)) := congrArg Prod.snd h
  rw [starPt, q_eq_iff] at hq
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  rcases hq with heq | ⟨_, h0⟩
  · have : (0 : ℝ) = 1 / ((k : ℝ) + 1) := congrArg Prod.snd heq
    linarith
  · linarith

private lemma isClosed_preimage_D : IsClosed ((Prod.map id q) ⁻¹' D) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨γ, n, t⟩ hnot
  have hmem_iff : ∀ (γ' : C(unitInterval, ℝ)) (n' : ℕ) (t' : ℝ),
      (γ', (n', t')) ∈ (Prod.map id q) ⁻¹' D ↔
        ∃ k : ℕ, γ' = (1 / ((n' : ℝ) + 1)) • tent k ∧ t' = 1 / ((k : ℝ) + 1) := by
    intro γ' n' t'
    constructor
    · rintro ⟨m', k, h⟩
      have hγ : γ' = (1 / ((m' : ℝ) + 1)) • tent k := congrArg Prod.fst h
      have hq : q (n', t') = q (m', 1 / ((k : ℝ) + 1)) := congrArg Prod.snd h
      rw [q_eq_iff] at hq
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rcases hq with heq | ⟨_, h0⟩
      · have hn : n' = m' := congrArg Prod.fst heq
        have ht : t' = 1 / ((k : ℝ) + 1) := congrArg Prod.snd heq
        exact ⟨k, hn ▸ hγ, ht⟩
      · linarith
    · rintro ⟨k, rfl, rfl⟩
      exact ⟨n', k, rfl⟩
  let c : ℝ := 1 / ((n : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  have huniq_ball : ∀ k₁ k₂ : ℕ,
      c • tent k₁ ∈ Metric.ball γ (c / 2) →
      c • tent k₂ ∈ Metric.ball γ (c / 2) → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂
    by_contra hne
    have hge := dist_smul_tent_ge hc.le hne
    have htri := dist_triangle (c • tent k₁) γ (c • tent k₂)
    rw [Metric.mem_ball] at h₁ h₂
    rw [dist_comm γ (c • tent k₂)] at htri
    linarith
  by_cases hex : ∃ k₀ : ℕ, c • tent k₀ ∈ Metric.ball γ (c / 2)
  · rcases hex with ⟨k₀, hk₀⟩
    have hne_pair : γ ≠ c • tent k₀ ∨ t ≠ 1 / ((k₀ : ℝ) + 1) := by
      by_contra h
      push Not at h
      exact hnot ((hmem_iff γ n t).mpr ⟨k₀, h.1, h.2⟩)
    rcases hne_pair with hγ_ne | ht_ne
    · let δ : ℝ := min (c / 2) (dist γ (c • tent k₀))
      have hδ : 0 < δ := lt_min (by linarith) (dist_pos.mpr hγ_ne)
      refine Filter.mem_of_superset
        (IsOpen.mem_nhds
          ((Metric.isOpen_ball (x := γ) (ε := δ)).prod ((isOpen_discrete {n}).prod isOpen_univ))
          ⟨Metric.mem_ball_self hδ, Set.mem_singleton n, Set.mem_univ t⟩) ?_
      rintro ⟨γ', n', t'⟩ ⟨hγ', hn', _⟩ hmem
      have hn_eq : n' = n := hn'
      rw [hn_eq] at hmem
      rcases (hmem_iff γ' n t').mp hmem with ⟨k, rfl, _⟩
      have hdist : dist (c • tent k) γ < δ := Metric.mem_ball.mp hγ'
      have hlt_half : c • tent k ∈ Metric.ball γ (c / 2) :=
        Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
      have hk_eq : k = k₀ := huniq_ball k k₀ hlt_half hk₀
      subst hk_eq
      have hlt_d : dist (c • tent k) γ < dist γ (c • tent k) :=
        lt_of_lt_of_le hdist (min_le_right _ _)
      rw [dist_comm] at hlt_d
      exact lt_irrefl _ hlt_d
    · refine Filter.mem_of_superset
        (IsOpen.mem_nhds
          ((Metric.isOpen_ball (x := γ) (ε := c / 2)).prod
            ((isOpen_discrete {n}).prod isClosed_singleton.isOpen_compl))
          ⟨Metric.mem_ball_self (half_pos hc), Set.mem_singleton n, ht_ne⟩) ?_
      rintro ⟨γ', n', t'⟩ ⟨hγ', hn', ht'⟩ hmem
      have hn_eq : n' = n := hn'
      rw [hn_eq] at hmem
      rcases (hmem_iff γ' n t').mp hmem with ⟨k, rfl, rfl⟩
      have hk_eq : k = k₀ := huniq_ball k k₀ hγ' hk₀
      subst hk_eq
      exact ht' rfl
  · refine Filter.mem_of_superset
      (IsOpen.mem_nhds
        ((Metric.isOpen_ball (x := γ) (ε := c / 2)).prod ((isOpen_discrete {n}).prod isOpen_univ))
        ⟨Metric.mem_ball_self (half_pos hc), Set.mem_singleton n, Set.mem_univ t⟩) ?_
    rintro ⟨γ', n', t'⟩ ⟨hγ', hn', _⟩ hmem
    have hn_eq : n' = n := hn'
    rw [hn_eq] at hmem
    rcases (hmem_iff γ' n t').mp hmem with ⟨k, rfl, _⟩
    exact hex ⟨k, hγ'⟩

private lemma zero_star_mem_closure_D : ((0 : C(unitInterval, ℝ)), starPt) ∈ closure D := by
  rw [mem_closure_iff]
  intro W hW h0W
  rcases isOpen_prod_iff.mp hW 0 starPt h0W with ⟨U, V, hU, hV, h0U, hsV, hUV⟩
  rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨ε, hε, hballU⟩
  rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
  have hqV : IsOpen (q ⁻¹' V) := hV.preimage isQuotientMap_q.continuous
  have hsec : IsOpen { t : ℝ | q (n, t) ∈ V } :=
    hqV.preimage (continuous_const.prodMk continuous_id)
  have h0sec : (0 : ℝ) ∈ { t : ℝ | q (n, t) ∈ V } := by
    change q (n, 0) ∈ V
    rw [q_zero_eq]
    exact hsV
  rcases Metric.isOpen_iff.mp hsec 0 h0sec with ⟨δ, hδ, hballV⟩
  rcases exists_nat_one_div_lt hδ with ⟨k, hk⟩
  refine ⟨((1 / ((n : ℝ) + 1)) • tent k, q (n, 1 / ((k : ℝ) + 1))), ?_, ⟨n, k, rfl⟩⟩
  refine hUV ⟨hballU ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(1 / ((n : ℝ) + 1)) • tent k‖ ≤ 1 / ((n : ℝ) + 1) := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      change ‖(1 / ((n : ℝ) + 1)) * tent k t‖ ≤ 1 / ((n : ℝ) + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (tent_nonneg k t)]
      exact mul_le_of_le_one_right (by positivity) (tent_le_one k t)
    exact lt_of_le_of_lt hnorm hn
  · have htV : 1 / ((k : ℝ) + 1) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hk
    exact hballV htV

end OMA_mo_314770_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314770.main) := by
  intro hmain
  have hL : Functor.IsLeftAdjoint (Over.pullback (ev0 OMA_mo_314770_Proof.B)) :=
    hmain OMA_mo_314770_Proof.B inferInstance
  have hD_closed : IsClosed OMA_mo_314770_Proof.D :=
    OMA_mo_314770_Proof.isClosed_of_preimage_closed_of_isLeftAdjoint hL
      OMA_mo_314770_Proof.D OMA_mo_314770_Proof.isClosed_preimage_D
  have hmem : ((0 : C(unitInterval, ℝ)), OMA_mo_314770_Proof.starPt) ∈ OMA_mo_314770_Proof.D :=
    hD_closed.closure_eq ▸ OMA_mo_314770_Proof.zero_star_mem_closure_D
  exact OMA_mo_314770_Proof.zero_star_not_mem_D hmem
