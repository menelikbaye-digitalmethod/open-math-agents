import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1

-- Credit: @UlteriorAI

/-!
# Sparse systems of affine height equations for four-point lines

Fix the four marked points of each line. A scalar height on the vertices is compatible
when its values at the last two marks interpolate its values at the first two with the
prescribed coefficients. Both planar coordinate functions are compatible.

The lemma `sparse_constraints` extracts an irredundant generating family J with at most
one line per lost dimension. Deleting J leaves a quadratic family D of implied quadruples.
The scalar separation tests characterize actual planar realizability with no five collinear,
as shown in `planar_realization_iff` by choosing two common heights.

The two inverse questions distinguish what happens on deleting one generator. In H1 a
single height compatible with all other generators violates every tested quadruple.
In H2 deleting any generator leaves all but fewer than half the guaranteed number of
tested quadruples implied. Finite subspace avoidance produces one height witnessing all
implications lost on a deletion. The surviving triangles keep their affine parameters.

The incidence-matrix obstruction in desk note 284020 is due to
@dongbei-vb. For the use of linear systems in point-line liftability, see O. Clarke,
G. Masiero and F. Mohammadi, https://arxiv.org/abs/2402.07737. The line identification
and affine parameter lemmas come from the published Erdos101.R2.H1.R2 reduction.
The nondegenerate triangle statement is due to @mfmiami.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R2
  (line_eq_of_mem_linesWithPointsFor exists_affine_param affine_param_unique
   existsUnique_of_filter_card_eq_one)

/-- One height satisfies all generators except possibly one and violates every tested
quadruple. Find a dense bounded-gain subfamily of these simultaneously violated edges. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → 48 * δ ≤ 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ (P E : Type) [Fintype P] [Fintype E], N ≤ Fintype.card P →
  ∀ (p : Fin 4 → E → P) (t s : E → ℝ) (J D : Finset E),
  Disjoint J D → δ * (Fintype.card P : ℝ)^2 ≤ D.card →
  (∀ i j, i ≠ j → ∀ e d, p i e ≠ p j d) →
  Function.Injective (fun e => (p 0 e, p 1 e)) →
  let fits := fun (h : P → ℝ) e =>
    h (p 2 e) = (1 - t e) * h (p 0 e) + t e * h (p 1 e) ∧
    h (p 3 e) = (1 - s e) * h (p 0 e) + s e * h (p 1 e)
  ∀ W : Submodule ℝ (P → ℝ),
  (∀ h, h ∈ W ↔ ∀ e ∈ J, fits h e) →
  J.card + Module.finrank ℝ W ≤ Fintype.card P →
  (∀ e ∈ J, ∃ h, ¬ fits h e ∧ ∀ d ∈ J, d ≠ e → fits h d) →
  (∀ e ∈ D, ∀ h ∈ W, fits h e) →
  (∀ a b : P, a ≠ b → ∃ h ∈ W, h a ≠ h b) →
  (∀ f : Fin 5 ↪ P, ∃ i, ∀ r : ℝ, ∃ h ∈ W,
    h (f i) ≠ (1 - r) * h (f 0) + r * h (f 1)) →
  (∃ g ∈ J, ∃ u : P → ℝ, (∀ j ∈ J, j ≠ g → fits u j) ∧ (∀ e ∈ D, ¬ fits u e)) →
  ∃ B ⊆ D, η * (Fintype.card P : ℝ)^2 ≤ B.card ∧
    ∃ K : Finset ℝ, K.card ≤ k ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
      p 0 a = p 0 b → p 1 a = p 1 c → p 2 b = p 2 c →
      (1 - t b) * (t a / (1 - t a)) / t c ∈ K

/-- On removal of any generator, fewer than half the guaranteed number of tested edges
cease to follow from the remaining equations. Find a dense bounded-gain subfamily. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 48 * δ ≤ 1 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ (P E : Type) [Fintype P] [Fintype E], N ≤ Fintype.card P →
  ∀ (p : Fin 4 → E → P) (t s : E → ℝ) (J D : Finset E),
  Disjoint J D → 2 * δ * (Fintype.card P : ℝ)^2 ≤ D.card →
  (∀ i j, i ≠ j → ∀ e d, p i e ≠ p j d) →
  Function.Injective (fun e => (p 0 e, p 1 e)) →
  let fits := fun (h : P → ℝ) e =>
    h (p 2 e) = (1 - t e) * h (p 0 e) + t e * h (p 1 e) ∧
    h (p 3 e) = (1 - s e) * h (p 0 e) + s e * h (p 1 e)
  ∀ W : Submodule ℝ (P → ℝ),
  (∀ h, h ∈ W ↔ ∀ e ∈ J, fits h e) →
  J.card + Module.finrank ℝ W ≤ Fintype.card P →
  (∀ e ∈ J, ∃ h, ¬ fits h e ∧ ∀ d ∈ J, d ≠ e → fits h d) →
  (∀ e ∈ D, ∀ h ∈ W, fits h e) →
  (∀ a b : P, a ≠ b → ∃ h ∈ W, h a ≠ h b) →
  (∀ f : Fin 5 ↪ P, ∃ i, ∀ r : ℝ, ∃ h ∈ W,
    h (f i) ≠ (1 - r) * h (f 0) + r * h (f 1)) →
  (∀ g ∈ J, ((D.filter (fun e => ∃ u : P → ℝ,
    (∀ j ∈ J, j ≠ g → fits u j) ∧ ¬ fits u e)).card : ℝ) < δ * (Fintype.card P : ℝ)^2) →
  ∃ B ⊆ D, η * (Fintype.card P : ℝ)^2 ≤ B.card ∧
    ∃ K : Finset ℝ, K.card ≤ k ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
      p 0 a = p 0 b → p 1 a = p 1 c → p 2 b = p 2 c →
      (1 - t b) * (t a / (1 - t a)) / t c ∈ K

/-- Minimize the number of defining subspaces. Every member of a minimal family strictly
lowers dimension even when it is inserted after any subset of the other members. -/
lemma sparse_constraints (P E : Type) [Fintype P] [Fintype E] (U : E → Submodule ℝ (P → ℝ)) :
    ∃ J : Finset E, ∃ W : Submodule ℝ (P → ℝ),
      (∀ h, h ∈ W ↔ ∀ e ∈ J, h ∈ U e) ∧ (∀ e, W ≤ U e) ∧
      J.card + Module.finrank ℝ W ≤ Fintype.card P ∧
      ∀ e ∈ J, ∃ h : P → ℝ, h ∉ U e ∧ ∀ d ∈ J, d ≠ e → h ∈ U d := by
  let meet (T : Finset E) : Submodule ℝ (P → ℝ) := ⨅ e ∈ T, U e
  have mem (T : Finset E) (v : P → ℝ) : v ∈ meet T ↔ ∀ e ∈ T, v ∈ U e := by
    simp only [meet, Submodule.mem_iInf]
  let C := univ.filter (fun T : Finset E => meet T = meet univ)
  have hC : C.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨J, hJ, minimal⟩ := Finset.exists_min_image C Finset.card hC
  have full : meet J = meet univ := (mem_filter.mp hJ).2
  have privateHeight (e : E) (he : e ∈ J) : ∃ v : P → ℝ, v ∉ U e ∧
      ∀ d ∈ J, d ≠ e → v ∈ U d := by
    by_contra! hn
    have same : meet (J.erase e) = meet J := by
      ext v
      rw [mem, mem]
      constructor
      · intro rest d hd
        by_cases hde : d = e
        · subst d
          by_contra bad
          obtain ⟨b, hb, hbe, hbad⟩ := hn v bad
          exact hbad (rest b (mem_erase.mpr ⟨hbe, hb⟩))
        · exact rest d (mem_erase.mpr ⟨hde, hd⟩)
      · exact fun all d hd => all d (mem_of_mem_erase hd)
    have hsmall := minimal (J.erase e) (mem_filter.mpr ⟨mem_univ _, same.trans full⟩)
    exact (Finset.card_erase_lt_of_mem he).not_ge hsmall
  have bound (T : Finset E) (hT : T ⊆ J) :
      T.card + Module.finrank ℝ (meet T) ≤ Fintype.card P := by
    induction T using Finset.induction_on with
    | empty =>
      simpa only [Finset.card_empty, Nat.zero_add, Module.finrank_pi] using
        (Submodule.finrank_le (meet ∅))
    | insert e T he ih =>
      have hTJ := (Finset.insert_subset_iff.mp hT).2
      obtain ⟨v, hv, hrest⟩ := privateHeight e (hT (mem_insert_self _ _))
      have strict : meet (insert e T) < meet T := by
        apply SetLike.lt_iff_le_and_exists.mpr
        refine ⟨fun x hx => (mem T x).mpr (fun d hd => (mem _ x).mp hx d (mem_insert_of_mem hd)),
          v, (mem T v).mpr (fun d hd => hrest d (hTJ hd) (fun h => he (h ▸ hd))), ?_⟩
        exact fun hh => hv ((mem _ v).mp hh e (mem_insert_self _ _))
      have hdrop := Submodule.finrank_lt_finrank_of_lt strict
      have hprev := ih hTJ
      rw [Finset.card_insert_of_notMem he]
      omega
  refine ⟨J, meet J, fun v => mem J v, ?_, bound J (fun _ h => h), privateHeight⟩
  intro e v hv
  exact (mem univ v).mp (full ▸ hv) e (mem_univ _)

/-- One vector in a real subspace can witness every failure of subspace containment
in a finite list. -/
lemma simultaneous_violations {P E : Type} (T : Finset E)
    (V : Submodule ℝ (P → ℝ)) (U : E → Submodule ℝ (P → ℝ))
    (fails : ∀ e ∈ T, ¬ V ≤ U e) : ∃ u ∈ V, ∀ e ∈ T, u ∉ U e := by
  let bad (e : T) := (U e.val).comap V.subtype
  have proper (e : T) : bad e ≠ ⊤ := by
    intro eqn
    apply fails e e.property
    intro x hx
    have h : (⟨x, hx⟩ : V) ∈ bad e := eqn ▸ Submodule.mem_top
    exact h
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  exact ⟨u.val, u.property, fun e he => hu ⟨e, he⟩⟩

/-- Read a prescribed interpolation identity in a single coordinate. -/
lemma coord_interpolate {a b z : ℝ²} {t : ℝ} (hz : z = (1-t) • a + t • b) (j : Fin 2) :
    z j = (1-t) * a j + t * b j := by
  rw [hz]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Two coordinates in the height space give a realization in the plane with no five
collinear if and only if the evaluation maps separate each pair and the evaluations on
each five vertices have affine dimension at least two. -/
lemma planar_realization_iff {P : Type} [Fintype P] (W : Submodule ℝ (P → ℝ)) :
    (∃ q : P → ℝ², Function.Injective q ∧
      (∀ j : Fin 2, (fun a => q a j) ∈ W) ∧
      ∀ f : Fin 5 ↪ P, ¬ Collinear ℝ (Set.range (q ∘ f))) ↔
    (∀ a b : P, a ≠ b → ∃ h ∈ W, h a ≠ h b) ∧
    (∀ f : Fin 5 ↪ P, ∃ i, ∀ r : ℝ, ∃ h ∈ W,
      h (f i) ≠ (1 - r) * h (f 0) + r * h (f 1)) := by
  constructor
  · rintro ⟨q, hq, coord, hnc⟩
    constructor
    · intro a b hab
      by_contra! hn
      apply hab
      apply hq
      ext j
      exact hn _ (coord j)
    · intro f
      by_contra! hn
      apply hnc f
      apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      refine ⟨q (f 0), q (f 1) - q (f 0), ?_⟩
      rintro _ ⟨i, rfl⟩
      obtain ⟨r, hr⟩ := hn i
      refine ⟨r, ?_⟩
      rw [vadd_eq_add]
      ext j
      have he := hr _ (coord j)
      change q (f i) j = (1-r) * q (f 0) j + r * q (f 1) j at he
      simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
  · rintro ⟨pairs, five⟩
    let ev (a : P) : Module.Dual ℝ (P → ℝ) := LinearMap.proj a
    let Δ (ab : {ab : P × P // ab.1 ≠ ab.2}) := ev ab.val.1 - ev ab.val.2
    have separates (ab : {ab : P × P // ab.1 ≠ ab.2}) : ∃ h ∈ W, Δ ab h ≠ 0 := by
      obtain ⟨h, hh, hne⟩ := pairs _ _ ab.property
      exact ⟨h, hh, sub_ne_zero.mpr hne⟩
    obtain ⟨u, hu, sep⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W Δ separates
    have huinj : Function.Injective u := by
      intro a b eqn
      by_contra hne
      exact sep ⟨(a,b),hne⟩ (sub_eq_zero.mpr eqn)
    choose idx hidx using five
    let r (f : Fin 5 ↪ P) := (u (f (idx f)) - u (f 0)) / (u (f 1) - u (f 0))
    let test (f : Fin 5 ↪ P) :=
      ev (f (idx f)) - ((1-r f) • ev (f 0) + r f • ev (f 1))
    have avoids (f : Fin 5 ↪ P) : ∃ h ∈ W, test f h ≠ 0 := by
      obtain ⟨h, hh, hne⟩ := hidx f (r f)
      exact ⟨h, hh, sub_ne_zero.mpr hne⟩
    obtain ⟨v, hv, good⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W test avoids
    let q (a : P) : ℝ² := WithLp.toLp 2 ![u a, v a]
    have hq : Function.Injective q := fun _ _ eqn => huinj (congrArg (fun z : ℝ² => z 0) eqn)
    refine ⟨q, hq, ?_, ?_⟩
    · intro j
      fin_cases j <;> assumption
    · intro f hcol
      have h01 : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 5) ≠ 1) (f.injective h)
      have hm := hcol.mem_affineSpan_of_mem_of_ne
        (Set.mem_range_self (0 : Fin 5)) (Set.mem_range_self (1 : Fin 5))
        (Set.mem_range_self (idx f)) (hq.ne h01)
      obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
      have he : q (f (idx f)) = (1-a) • q (f 0) + a • q (f 1) := by
        change AffineMap.lineMap (q (f 0)) (q (f 1)) a = q (f (idx f)) at ha
        rw [← ha, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        module
      have hfirst := coord_interpolate he 0
      change u (f (idx f)) = (1-a) * u (f 0) + a * u (f 1) at hfirst
      have har : a = r f := by
        apply (eq_div_iff (sub_ne_zero.mpr (huinj.ne h01.symm))).mpr
        linarith
      have hsecond := coord_interpolate he 1
      change v (f (idx f)) = (1-a) * v (f 0) + a * v (f 1) at hsecond
      exact good f (sub_eq_zero.mpr (har ▸ hsecond))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1.H2 := by
  intro sensitive stable _ _ ρ hρ hcap
  let δ := ρ / 4
  have hd : 0 < δ := by dsimp [δ]; positivity
  have h48 : 48 * δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨k₁, η₁, hη₁, N₁, focus⟩ := sensitive δ hd h48
  obtain ⟨k₂, η₂, hη₂, N₂, robust⟩ := stable δ hd h48
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / ρ)
  refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max (max N₁ N₂) M, ?_⟩
  intro S hN hnc V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
    _ _ _ _ A hA hL _ _ _ _
  let V : Fin 4 → Finset ℝ² := ![V0, V1, V2, V3]
  have hVS (i : Fin 4) : V i ⊆ S := by
    fin_cases i <;> assumption
  have dis (i j : Fin 4) (hne : i ≠ j) : Disjoint (V i) (V j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | exact Disjoint.symm (by assumption)
  have one (i : Fin 4) (e : A) : ((V i).filter (fun x => x ∈ e.val)).card = 1 := by
    obtain ⟨_, h0, h1, h2, h3⟩ := hL e e.property
    fin_cases i <;> assumption
  have pick (i : Fin 4) (e : A) : ∃ a : S, (a : ℝ²) ∈ V i ∧ (a : ℝ²) ∈ e.val := by
    obtain ⟨a, ha, hl⟩ := (existsUnique_of_filter_card_eq_one (one i e)).exists
    exact ⟨⟨a, hVS i ha⟩, ha, hl⟩
  choose p hpV hpL using pick
  have sep (i j : Fin 4) (h : i ≠ j) (e d : A) : p i e ≠ p j d := by
    intro eqn
    exact Finset.disjoint_left.mp (dis i j h) (hpV i e) (eqn ▸ hpV j d)
  have line (e : A) : line[ℝ, (p 0 e : ℝ²), (p 1 e : ℝ²)] = e.val :=
    line_eq_of_mem_linesWithPointsFor (hL e e.property).1 (hpL 0 e) (hpL 1 e)
      (fun eqn => sep 0 1 (by decide) e e (Subtype.ext eqn))
  have pinj : Function.Injective (fun e : A => (p 0 e, p 1 e)) := by
    intro e d eqn
    apply Subtype.ext
    rw [← line e, ← line d, Prod.mk.inj eqn |>.1, Prod.mk.inj eqn |>.2]
  have interpolate (i : Fin 4) (hi0 : 0 ≠ i) (hi1 : 1 ≠ i) (e : A) :
      ∃ z : ℝ, (p i e : ℝ²) = (1-z) • (p 0 e : ℝ²) + z • (p 1 e : ℝ²) := by
    have hm : (p i e : ℝ²) ∈ line[ℝ, (p 0 e : ℝ²), (p 1 e : ℝ²)] := by
      rw [line e]
      exact hpL i e
    obtain ⟨z, _, _, hz⟩ := exists_affine_param
      (fun eqn => sep 0 i hi0 e e (Subtype.ext eqn))
      (fun eqn => sep 1 i hi1 e e (Subtype.ext eqn)) hm
    exact ⟨z, hz⟩
  choose t ht using interpolate 2 (by decide) (by decide)
  choose s hs using interpolate 3 (by decide) (by decide)
  let U (e : A) : Submodule ℝ (S → ℝ) :=
    { carrier := {h | h (p 2 e) = (1 - t e) * h (p 0 e) + t e * h (p 1 e) ∧
                      h (p 3 e) = (1 - s e) * h (p 0 e) + s e * h (p 1 e)}
      zero_mem' := by simp
      add_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        constructor <;> simp only [Pi.add_apply] <;> linarith
      smul_mem' := by
        rintro r f ⟨hf, hf'⟩
        constructor <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
          first | rw [hf]; ring | rw [hf']; ring }
  obtain ⟨J, W, hW, hall, hsize, hprivate⟩ := sparse_constraints S A U
  have coords (j : Fin 2) : (fun a : S => (a : ℝ²) j) ∈ W := by
    apply (hW _).mpr
    intro e _
    exact ⟨coord_interpolate (ht e) j, coord_interpolate (hs e) j⟩
  have noFive (f : Fin 5 ↪ S) : ¬ Collinear ℝ (Set.range (Subtype.val ∘ f)) := by
    apply hnc _ (by rintro _ ⟨i, rfl⟩; exact (f i).property) (Set.finite_range _)
    rw [Set.ncard_range_of_injective (Subtype.val_injective.comp f.injective)]
    simp
  obtain ⟨points, five⟩ := (planar_realization_iff W).mp
    ⟨Subtype.val, Subtype.val_injective, coords, noFive⟩
  let D := (univ : Finset A) \ J
  have hDJ : Disjoint J D := Finset.disjoint_sdiff
  have hj : (J.card : ℝ) ≤ S.card := by
    exact_mod_cast (show J.card ≤ S.card by simpa using (Nat.le_add_right _ _).trans hsize)
  have hmass : ρ / 2 * (S.card : ℝ)^2 ≤ D.card := by
    have hn : (2 / ρ : ℝ) ≤ S.card := hM.trans (by exact_mod_cast (le_max_right (max N₁ N₂) M).trans hN)
    have htwo := (div_le_iff₀ hρ).mp hn
    have hsqueeze := mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)
    have hcount : D.card + J.card = A.card := by
      simpa [D] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    have hcount' : (D.card : ℝ) + J.card = A.card := by exact_mod_cast hcount
    nlinarith only [hsqueeze, hj, hcount', hA]
  have hcommonN := (le_max_left (max N₁ N₂) M).trans hN
  have extract : ∃ B : Finset A, min η₁ η₂ * (S.card : ℝ)^2 ≤ B.card ∧
      ∃ K : Finset ℝ, K.card ≤ max k₁ k₂ ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
        p 0 a = p 0 b → p 1 a = p 1 c → p 2 b = p 2 c →
        (1 - t b) * (t a / (1 - t a)) / t c ∈ K := by
    let freed (g : A) : Submodule ℝ (S → ℝ) := ⨅ j ∈ J.erase g, U j
    have memFreed (g : A) (u : S → ℝ) :
        u ∈ freed g ↔ ∀ j ∈ J, j ≠ g → u ∈ U j := by
      simp only [freed, Submodule.mem_iInf, Finset.mem_erase, and_imp]
      constructor
      · exact fun h j hj hjg => h j hjg hj
      · exact fun h j hjg hj => h j hj hjg
    let lost (g : A) := D.filter (fun e => ¬ freed g ≤ U e)
    by_cases heavy : ∃ g ∈ J, δ * (S.card : ℝ)^2 ≤ (lost g).card
    · obtain ⟨g, hg, many⟩ := heavy
      obtain ⟨u, hu, hbad⟩ := simultaneous_violations (lost g) (freed g) U
        (fun _ he => (Finset.mem_filter.mp he).2)
      obtain ⟨B, _, hB, K, hK, tri⟩ := focus S A
        (by simpa using (le_max_left N₁ N₂).trans hcommonN) p t s J (lost g)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hDJ) (by simpa using many)
        sep pinj W hW hsize hprivate (fun e _ h hh => hall e hh) points five
        ⟨g, hg, u, (memFreed g u).mp hu, hbad⟩
      exact ⟨B, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (by simpa using hB), K, hK.trans (le_max_left _ _), tri⟩
    · push Not at heavy
      have many : 2 * δ * (Fintype.card S : ℝ)^2 ≤ D.card := by
        simpa [δ, show (2:ℝ) * (ρ / 4) = ρ / 2 by ring] using hmass
      obtain ⟨B, _, hB, K, hK, tri⟩ := robust S A
        (by simpa using (le_max_right N₁ N₂).trans hcommonN) p t s J D hDJ many
        sep pinj W hW hsize hprivate (fun e _ h hh => hall e hh) points five
        (by
          intro g hg
          rw [Fintype.card_coe]
          apply lt_of_le_of_lt _ (heavy g hg)
          apply Nat.cast_le.mpr
          apply Finset.card_le_card
          intro e he
          obtain ⟨heD, u, hu, hbad⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨heD, fun h => hbad (h ((memFreed g u).mpr hu))⟩)
      exact ⟨B, (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (by simpa using hB), K, hK.trans (le_max_right _ _), tri⟩
  obtain ⟨B, hB, K, hK, tri⟩ := extract
  let incl : A ↪ AffineSubspace ℝ ℝ² := Function.Embedding.subtype _
  refine ⟨B.map incl, ?_, ?_, K, hK, ?_⟩
  · intro L h
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h
    exact e.property
  · simpa [incl] using hB
  intro L1 h1 L2 h2 L3 h3 h12' h13' h23'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h2
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp h3
  intro x hx y hy z hz w1 hw1 w2 hw2 w3 hw3 hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3
    t1 t2 t3 eq1 eq2 eq3
  have unique (i : Fin 4) (e : A) {v : ℝ²} (hv : v ∈ V i) (he : v ∈ e.val) :
      (p i e : ℝ²) = v :=
    Finset.card_le_one.mp (one i e).le _ (Finset.mem_filter.mpr ⟨hpV i e, hpL i e⟩)
      _ (Finset.mem_filter.mpr ⟨hv, he⟩)
  have ax := unique 0 a hx hx1
  have ay := unique 1 a hy hy1
  have aw := unique 2 a hw1 hw11
  have bx := unique 0 b hx hx2
  have bw := unique 1 b hw2 hw22
  have bz := unique 2 b hz hz2
  have cw := unique 0 c hw3 hw33
  have cy := unique 1 c hy hy3
  have cz := unique 2 c hz hz3
  have coeff (e : A) {u : ℝ}
      (he : (p 2 e : ℝ²) = (1-u) • (p 0 e : ℝ²) + u • (p 1 e : ℝ²)) : u = t e :=
    affine_param_unique (fun eqn => sep 0 1 (by decide) e e (Subtype.ext eqn)) he (ht e)
  rw [coeff a (u := t1) (by simpa only [aw, ax, ay] using eq1),
      coeff b (u := t2) (by simpa only [bz, bx, bw] using eq2),
      coeff c (u := t3) (by simpa only [cz, cw, cy] using eq3)]
  exact tri a ha b hb c hc (fun h => h12' (congrArg incl h))
    (fun h => h13' (congrArg incl h)) (fun h => h23' (congrArg incl h))
    (Subtype.ext (ax.trans bx.symm)) (Subtype.ext (ay.trans cy.symm)) (Subtype.ext (bz.trans cz.symm))

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R2_H3_R1_H2_R1
