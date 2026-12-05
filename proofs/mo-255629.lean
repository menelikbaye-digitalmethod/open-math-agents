import OMAStatements.S_mo_255629
import Mathlib

namespace Port255629
open Filter Topology
open scoped Manifold ContDiff

inductive X : Type
  | pt (i j : ℕ) (c : ZMod 2) : X
  | lim (d : ZMod 2) : X

open X

lemma z1 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
lemma z2 : ∀ a : ZMod 2, a + 1 ≠ a := by decide
lemma z3 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide

def openX (U : Set X) : Prop :=
  ∀ d : ZMod 2, lim d ∈ U →
    (∀ i, ∃ M, ∀ j, M ≤ j → pt i j d ∈ U) ∧ (∃ N, ∀ i, N ≤ i → ∀ j, pt i j (d + 1) ∈ U)

instance topX : TopologicalSpace X where
  IsOpen := openX
  isOpen_univ := fun d _ => ⟨fun i => ⟨0, fun j _ => trivial⟩, ⟨0, fun i _ j => trivial⟩⟩
  isOpen_inter := by
    intro U V hU hV d hd
    obtain ⟨h1, N1, h1'⟩ := hU d hd.1
    obtain ⟨h2, N2, h2'⟩ := hV d hd.2
    refine ⟨fun i => ?_, ⟨max N1 N2, fun i hi j =>
      ⟨h1' i (le_of_max_le_left hi) j, h2' i (le_of_max_le_right hi) j⟩⟩⟩
    obtain ⟨M1, hM1⟩ := h1 i
    obtain ⟨M2, hM2⟩ := h2 i
    exact ⟨max M1 M2, fun j hj =>
      ⟨hM1 j (le_of_max_le_left hj), hM2 j (le_of_max_le_right hj)⟩⟩
  isOpen_sUnion := by
    intro S hS d hd
    obtain ⟨U, hU, hdU⟩ := hd
    obtain ⟨h1, N, h2⟩ := hS U hU d hdU
    exact ⟨fun i => (h1 i).imp fun M hM j hj => ⟨U, hU, hM j hj⟩,
      ⟨N, fun i hi j => ⟨U, hU, h2 i hi j⟩⟩⟩

lemma isOpen_pt (i j : ℕ) (c : ZMod 2) : IsOpen ({pt i j c} : Set X) := by
  intro d hd
  exact absurd (Set.mem_singleton_iff.1 hd) (by simp)

lemma not_t2 : ¬ T2Space X := by
  intro h
  have hne : (lim 0 : X) ≠ lim 1 := fun h => absurd (X.lim.inj h) (by decide)
  obtain ⟨U, V, hU, hV, h0, h1, hUV⟩ := t2_separation hne
  obtain ⟨hU1, -⟩ := hU 0 h0
  obtain ⟨-, N, hN⟩ := hV 1 h1
  obtain ⟨M, hM⟩ := hU1 N
  have hx : pt N M 0 ∈ V := by
    have := hN N le_rfl M
    rwa [show (1:ZMod 2) + 1 = 0 from by decide] at this
  exact Set.disjoint_left.1 hUV (hM M le_rfl) hx

instance cptX : CompactSpace X := by
  classical
  refine ⟨isCompact_iff_finite_subcover.2 fun {ι} U hU hcov => ?_⟩
  choose ix hix using fun x : X => Set.mem_iUnion.1 (hcov (Set.mem_univ x))
  have hk := fun d => hU (ix (lim d)) d (hix (lim d))
  choose M hM using fun d => (hk d).1
  choose N hN using fun d => (hk d).2
  let T : Finset X := Finset.univ.biUnion fun c : ZMod 2 =>
    (Finset.range (N (c + 1))).biUnion fun i => (Finset.range (M c i)).image fun j => pt i j c
  refine ⟨(Finset.univ.image fun d : ZMod 2 => ix (lim d)) ∪ T.image ix, ?_⟩
  intro x _
  cases x with
  | lim d =>
    exact Set.mem_iUnion₂.2 ⟨ix (lim d), Finset.mem_union.2 (Or.inl
      (Finset.mem_image.2 ⟨d, Finset.mem_univ d, rfl⟩)), hix (lim d)⟩
  | pt i j c =>
    by_cases hi : N (c + 1) ≤ i
    · refine Set.mem_iUnion₂.2 ⟨ix (lim (c + 1)), Finset.mem_union.2 (Or.inl
        (Finset.mem_image.2 ⟨c + 1, Finset.mem_univ _, rfl⟩)), ?_⟩
      have := hN (c + 1) i hi j
      rwa [z3] at this
    · by_cases hj : M c i ≤ j
      · exact Set.mem_iUnion₂.2 ⟨ix (lim c), Finset.mem_union.2 (Or.inl
          (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩)), hM c i j hj⟩
      · exact Set.mem_iUnion₂.2 ⟨ix (pt i j c), Finset.mem_union.2 (Or.inr
          (Finset.mem_image_of_mem ix (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c,
            Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (not_le.1 hi),
              Finset.mem_image_of_mem _ (Finset.mem_range.2 (not_le.1 hj))⟩⟩))), hix _⟩

instance : SequentialSpace X := by
  refine ⟨fun S hS => ?_⟩
  rw [← isOpen_compl_iff]
  intro d hd
  constructor
  · intro i
    by_contra hcon
    push Not at hcon
    choose js hjs using hcon
    apply hd
    refine hS (x := fun n => pt i (js n) d) (fun n => by simpa using (hjs n).2)
      (tendsto_nhds.2 fun U hU hdU => ?_)
    obtain ⟨M, hM⟩ := (hU d hdU).1 i
    exact mem_atTop_sets.2 ⟨M, fun n hn => hM _ (hn.trans (hjs n).1)⟩
  · by_contra hcon
    push Not at hcon
    choose is his js hjs using hcon
    apply hd
    refine hS (x := fun n => pt (is n) (js n) (d + 1)) (fun n => by simpa using hjs n)
      (tendsto_nhds.2 fun U hU hdU => ?_)
    obtain ⟨N, hN⟩ := (hU d hdU).2
    exact mem_atTop_sets.2 ⟨N, fun n hn => hN _ (hn.trans (his n)) _⟩

lemma images_closed : OMA.S_mo_255629.compactImagesClosed X := by
  intro K _ _ _ f hf
  rw [← isOpen_compl_iff]
  intro d hd
  have key : ∀ s : ℕ → X, (∀ n, s n ∈ Set.range f) →
      (∀ y : X, y ≠ lim d → ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ ∀ᶠ n in atTop, s n ∉ W) →
      False := by
    intro s hs hW
    choose k hk using hs
    obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map k atTop)
    have hfx : f x ≠ lim d := fun h => hd ⟨x, h⟩
    obtain ⟨W, hWo, hWx, hWe⟩ := hW (f x) hfx
    have h1 : ∃ᶠ y in map k atTop, f y ∈ W :=
      hx.frequently ((hWo.preimage hf).mem_nhds hWx)
    rw [frequently_map] at h1
    obtain ⟨n, hn1, hn2⟩ := (h1.and_eventually hWe).exists
    exact hn2 (by rw [← hk n]; exact hn1)
  constructor
  · intro i
    by_contra hcon
    push Not at hcon
    choose js hjs using hcon
    apply key (fun n => pt i (js n) d) (fun n => by simpa using (hjs n).2)
    intro y hy
    cases y with
    | pt i' j' c' =>
      refine ⟨{pt i' j' c'}, isOpen_pt _ _ _, rfl, ?_⟩
      filter_upwards [eventually_gt_atTop j'] with n hn h
      have h3 := (X.pt.inj (Set.mem_singleton_iff.1 h)).2.1
      have h4 := (hjs n).1
      omega
    | lim d' =>
      have hd' : d' = d + 1 := z1 d' d (fun h => hy (by rw [h]))
      subst hd'
      refine ⟨{y | y ≠ lim d ∧ ∀ j, y ≠ pt i j d}, ?_, ⟨hy, fun j => by simp⟩,
        Eventually.of_forall fun n h => h.2 (js n) rfl⟩
      intro e he
      have he' : e = d + 1 := z1 e d (fun h => he.1 (by rw [h]))
      subst he'
      refine ⟨fun i' => ⟨0, fun j _ => ⟨by simp, fun j'' h => ?_⟩⟩,
        ⟨i + 1, fun i' hi' j => ⟨by simp, fun j'' h => ?_⟩⟩⟩
      · exact z2 d (X.pt.inj h).2.2
      · have := (X.pt.inj h).1
        omega
  · by_contra hcon
    push Not at hcon
    choose is his js hjs using hcon
    apply key (fun n => pt (is n) (js n) (d + 1)) (fun n => by simpa using hjs n)
    intro y hy
    cases y with
    | pt i' j' c' =>
      refine ⟨{pt i' j' c'}, isOpen_pt _ _ _, rfl, ?_⟩
      filter_upwards [eventually_gt_atTop i'] with n hn h
      have h3 := (X.pt.inj (Set.mem_singleton_iff.1 h)).1
      have h4 := his n
      omega
    | lim d' =>
      have hd' : d' = d + 1 := z1 d' d (fun h => hy (by rw [h]))
      subst hd'
      refine ⟨{y | y ≠ lim d ∧ ∀ n, y ≠ pt (is n) (js n) (d + 1)}, ?_, ⟨hy, fun n => by simp⟩,
        Eventually.of_forall fun n h => h.2 n rfl⟩
      intro e he
      have he' : e = d + 1 := z1 e d (fun h => he.1 (by rw [h]))
      subst he'
      refine ⟨fun i' => ⟨(Finset.range (i' + 1)).sup js + 1,
        fun j hj => ⟨by simp, fun n h => ?_⟩⟩,
        ⟨0, fun i' _ j => ⟨by simp, fun n h => ?_⟩⟩⟩
      · obtain ⟨h5, h6, -⟩ := X.pt.inj h
        have h7 := his n
        have h8 : js n ≤ (Finset.range (i' + 1)).sup js :=
          Finset.le_sup (f := js) (Finset.mem_range.2 (by omega))
        omega
      · exact z2 (d + 1) (X.pt.inj h).2.2

def G : Type := Multiplicative (ZMod 2)

instance grpG : Group G := inferInstanceAs (Group (Multiplicative (ZMod 2)))
instance : Finite G := inferInstanceAs (Finite (Multiplicative (ZMod 2)))
instance topG : TopologicalSpace G := ⊥
instance : DiscreteTopology G := ⟨rfl⟩

def act (z : ZMod 2) : X → X
  | .pt i j c => X.pt i j (c + z)
  | .lim d => X.lim (d + z)

def toZ (g : G) : ZMod 2 := g

def ofZ (z : ZMod 2) : G := z

instance t2G : T2Space G := DiscreteTopology.toT2Space

instance cptG : CompactSpace G := Finite.compactSpace

lemma toZ_one : toZ 1 = 0 := rfl
lemma toZ_mul (g h : G) : toZ (g * h) = toZ g + toZ h := rfl

instance actX : MulAction G X where
  smul g x := act (toZ g) x
  one_smul x := by
    show act (toZ 1) x = x
    rw [toZ_one]
    cases x <;> simp [act]
  mul_smul g h x := by
    show act (toZ (g * h)) x = act (toZ g) (act (toZ h) x)
    rw [toZ_mul]
    cases x with
    | pt i j c =>
      show X.pt i j (c + (toZ g + toZ h)) = X.pt i j (c + toZ h + toZ g)
      congr 1
      ring
    | lim d =>
      show X.lim (d + (toZ g + toZ h)) = X.lim (d + toZ h + toZ g)
      congr 1
      ring

lemma ofZ_smul (z : ZMod 2) (x : X) : ofZ z • x = act z x := rfl

lemma act_cont (z : ZMod 2) : Continuous (act z) := by
  refine ⟨fun U hU d hd => ?_⟩
  obtain ⟨h1, N, h2⟩ := hU (d + z) hd
  refine ⟨fun i => (h1 i).imp fun M hM j hj => hM j hj, ⟨N, fun i hi j => ?_⟩⟩
  show pt i j (d + 1 + z) ∈ U
  rw [add_right_comm]
  exact h2 i hi j

instance csmulX : ContinuousSMul G X :=
  ⟨continuous_prod_of_discrete_left.2 fun g => act_cont (toZ g)⟩

noncomputable def phi : X → ℝ
  | .pt i j _ => 1 / ((Nat.pair i j : ℝ) + 1)
  | .lim _ => 0

lemma phi_cont : Continuous phi := by
  refine ⟨fun U hU d hd => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 hd
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have key : ∀ i j c, K ≤ Nat.pair i j → pt i j c ∈ phi ⁻¹' U := by
    intro i j c h
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    show |1 / ((Nat.pair i j : ℝ) + 1)| < ε
    rw [abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (Nat.one_div_le_one_div h) hK
  exact ⟨fun i => ⟨K, fun j hj => key i j d (hj.trans (Nat.right_le_pair i j))⟩,
    ⟨K, fun i hi j => key i j _ (hi.trans (Nat.left_le_pair i j))⟩⟩

lemma quot_t2 : T2Space (Quotient (MulAction.orbitRel G X)) := by
  have hinv : ∀ a b : X, (MulAction.orbitRel G X) a b → phi a = phi b := by
    intro a b h
    obtain ⟨g, rfl⟩ := h
    cases b <;> rfl
  have hψ : Continuous (Quotient.lift phi hinv) := phi_cont.quotient_lift hinv
  have hinj : Function.Injective (Quotient.lift phi hinv) := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
    intro h
    change phi a = phi b at h
    apply Quotient.sound
    apply MulAction.orbitRel_apply.2
    apply MulAction.mem_orbit_iff.2
    cases a with
    | pt i j c =>
      cases b with
      | pt i' j' c' =>
        change 1 / ((Nat.pair i j : ℝ) + 1) = 1 / ((Nat.pair i' j' : ℝ) + 1) at h
        rw [one_div, one_div, inv_inj] at h
        have h2 : Nat.pair i j = Nat.pair i' j' := by exact_mod_cast add_right_cancel h
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h2
        refine ⟨ofZ (c - c'), ?_⟩
        rw [ofZ_smul]
        show pt i j (c' + (c - c')) = pt i j c
        rw [add_sub_cancel]
      | lim d' =>
        change 1 / ((Nat.pair i j : ℝ) + 1) = 0 at h
        exact absurd h (by positivity)
    | lim d =>
      cases b with
      | pt i' j' c' =>
        change (0:ℝ) = 1 / ((Nat.pair i' j' : ℝ) + 1) at h
        exact absurd h.symm (by positivity)
      | lim d' =>
        refine ⟨ofZ (d - d'), ?_⟩
        rw [ofZ_smul]
        show X.lim (d' + (d - d')) = X.lim d
        rw [add_sub_cancel]
  exact T2Space.of_injective_continuous hinj hψ

noncomputable instance uniqE : Unique (EuclideanSpace ℝ (Fin 0)) := Unique.mk' _

noncomputable instance chG : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G :=
  ChartedSpace.ofDiscreteTopology

instance manG : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ G :=
  IsManifold.of_discreteTopology _

instance lieG : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ G where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

set_option synthInstance.maxHeartbeats 400000 in
lemma cgX : CompactlyGeneratedSpace X := inferInstance

end Port255629

open Port255629

theorem OMA.solution : type_of% @OMA.S_mo_255629.main := by
  intro h
  apply not_t2
  exact @h 0 G grpG topG t2G cptG chG manG lieG X topX cptX actX csmulX cgX images_closed quot_t2
