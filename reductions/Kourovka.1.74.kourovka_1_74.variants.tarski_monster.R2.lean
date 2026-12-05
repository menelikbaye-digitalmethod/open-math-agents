import FormalConjectures.Kourovka.«1_74»
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
Reduction `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2` of Conjecture 1.74
(Minimal topological groups — topologizable Tarski monster), following Klyachko,
Olshanskii, and Osin (2013), *On topologizable and non-topologizable groups*,
Topology Appl. 160 (2013), 2104–2120 (arXiv:1210.7895), Sections 3–4, Theorem 1.4.
Credit: @AllInStride

- `H1`: Markov's 1946 topologizability criterion for countable groups (KOO Lemma 2.1).
- `H2`: Existence of the uniform Cantor-indexed family of marked 2-generated infinite
  groups of prime exponent `p` from Olshanskii's graded small cancellation construction
  (KOO Section 4, Lemmas 4.1–4.4 and Theorem 26.5 of Olshanskii 1991).
- `main`: Formalizes all of KOO Sections 3–4 (Corollary 4.5 via descending chains of
  infinite normal subgroups, necessity of Markov's criterion, openness of Markov and
  two-generator Tarski-monster clauses in Cantor space, density of finite and cofinite
  parameters, and Baire category assembly on `ℕ → Bool`).
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2

open Set Filter
open scoped Pointwise

/-- Markov's 1946 topologizability criterion (KOO Lemma 2.1): a countable group `G`
admits a non-discrete Hausdorff group topology if no finite set of one-variable group
equations over `G` covers `G \ {1}` while avoiding `1`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Countable G →
    (∀ S : Finset (FreeGroup (Option G)),
      (∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) →
      ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1) →
    ∃ (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G

/-- Uniform Cantor-indexed family of marked 2-generated infinite groups of prime
exponent `p` (KOO Section 4, Lemmas 4.1–4.4 and Olshanskii 1991 Theorem 26.5):
word triviality depends on finitely many coordinates; cofinite parameters yield groups
whose proper subgroups are cyclic; finite parameters have separating nontrivial normal
subgroups and finite centralizers of nontrivial elements. -/
def H2 : Prop :=
  ∃ (p : ℕ), p.Prime ∧
    ∃ (G : (ℕ → Bool) → Type) (_ : ∀ J, Group (G J))
      (π : ∀ J, FreeGroup (Fin 2) →* G J),
      (∀ J, Function.Surjective (π J)) ∧
      (∀ J (g : G J), g ^ p = 1) ∧
      (∀ J, Infinite (G J)) ∧
      (∀ w : FreeGroup (Fin 2), ∃ r : ℕ, ∀ I J : ℕ → Bool,
        (∀ i < r, I i = J i) → (π I w = 1 ↔ π J w = 1)) ∧
      (∀ J : ℕ → Bool, (∃ N : ℕ, ∀ i ≥ N, J i = true) →
        ∀ H : Subgroup (G J), H ≠ ⊤ → ∃ z : G J, H ≤ Subgroup.zpowers z) ∧
      (∀ J : ℕ → Bool, (∃ N : ℕ, ∀ i ≥ N, J i = false) →
        (∀ g : G J, g ≠ 1 → ∃ N : Subgroup (G J), N.Normal ∧ N ≠ ⊥ ∧ g ∉ N) ∧
        (∀ g : G J, g ≠ 1 → Finite {x : G J | x * g = g * x}))

lemma finite_centralizer_normal_infinite {G : Type} [Group G] [Infinite G]
    (hC : ∀ g : G, g ≠ 1 → Finite {x : G | x * g = g * x})
    (M : Subgroup G) (hMn : M.Normal) (hMbot : M ≠ ⊥) : ¬ Finite M := by
  classical
  intro hMfin
  have hne : ∃ g ∈ M, g ≠ (1 : G) := by
    by_contra hall
    push Not at hall
    apply hMbot
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ M.one_mem⟩
  rcases hne with ⟨g, hgM, hg1⟩
  have : Finite {x : G | x * g = g * x} := hC g hg1
  let φ : G → M := fun x => ⟨x * g * x⁻¹, hMn.conj_mem g hgM x⟩
  let r : M → G := fun m => if h : ∃ y : G, φ y = m then Classical.choose h else 1
  have hr : ∀ x : G, φ (r (φ x)) = φ x := fun x => by
    have hex : ∃ y : G, φ y = φ x := ⟨x, rfl⟩
    simp only [r, dif_pos hex]
    exact Classical.choose_spec hex
  let ψ : G → M × {x : G | x * g = g * x} := fun x =>
    (φ x, ⟨(r (φ x))⁻¹ * x, by
      have heq : r (φ x) * g * (r (φ x))⁻¹ = x * g * x⁻¹ := congrArg Subtype.val (hr x)
      calc ((r (φ x))⁻¹ * x) * g = (r (φ x))⁻¹ * (x * g * x⁻¹) * x := by group
      _ = (r (φ x))⁻¹ * (r (φ x) * g * (r (φ x))⁻¹) * x := by rw [← heq]
      _ = g * ((r (φ x))⁻¹ * x) := by group⟩)
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg Prod.fst hxy
    have hc : (r (φ x))⁻¹ * x = (r (φ y))⁻¹ * y := congrArg (fun p => p.2.1) hxy
    rw [hφ] at hc
    exact mul_left_cancel hc
  have : Finite G := Finite.of_injective ψ hψ_inj
  exact not_finite G

lemma normal_inter_ne_bot {G : Type} [Group G] [Infinite G]
    (hC : ∀ g : G, g ≠ 1 → Finite {x : G | x * g = g * x})
    (N M : Subgroup G) (hNn : N.Normal) (hMn : M.Normal)
    (hNbot : N ≠ ⊥) (hMbot : M ≠ ⊥) : N ⊓ M ≠ ⊥ := by
  intro hinter
  have hne : ∃ b ∈ M, b ≠ (1 : G) := by
    by_contra hall
    push Not at hall
    apply hMbot
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ M.one_mem⟩
  rcases hne with ⟨b, hbM, hb1⟩
  have : Finite {x : G | x * b = b * x} := hC b hb1
  let ι : N → {x : G | x * b = b * x} := fun a =>
    ⟨a.1, by
      have h1 : a.1 * b * a.1⁻¹ * b⁻¹ ∈ N := by
        have hba : b * a.1⁻¹ * b⁻¹ ∈ N := hNn.conj_mem a.1⁻¹ (N.inv_mem a.2) b
        simpa [mul_assoc] using N.mul_mem a.2 hba
      have h2 : a.1 * b * a.1⁻¹ * b⁻¹ ∈ M := by
        have hab : a.1 * b * a.1⁻¹ ∈ M := hMn.conj_mem b hbM a.1
        exact M.mul_mem hab (M.inv_mem hbM)
      have hcomm : a.1 * b * a.1⁻¹ * b⁻¹ = 1 := by
        have hm : a.1 * b * a.1⁻¹ * b⁻¹ ∈ N ⊓ M := ⟨h1, h2⟩
        rw [hinter] at hm
        exact Subgroup.mem_bot.mp hm
      calc a.1 * b = (a.1 * b * a.1⁻¹ * b⁻¹) * (b * a.1) := by group
      _ = 1 * (b * a.1) := by rw [hcomm]
      _ = b * a.1 := one_mul _⟩
  have hι_inj : Function.Injective ι := fun a₁ a₂ h =>
    Subtype.ext (congrArg (Subtype.val : {x : G | x * b = b * x} → G) h)
  have hNfin : Finite N := Finite.of_injective ι hι_inj
  exact finite_centralizer_normal_infinite hC N hNn hNbot hNfin

lemma topologizable_of_separating_normal {G : Type} [Group G] [Infinite G] [Countable G]
    (hsep : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ g ∉ N)
    (hC : ∀ g : G, g ≠ 1 → Finite {x : G | x * g = g * x}) :
    ∃ (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have htop_ne_bot : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    haveI : Subsingleton G := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]⟩
    exact not_finite G
  let step : ℕ → {N : Subgroup G // N.Normal ∧ N ≠ ⊥} := Nat.rec
    ⟨⊤, Subgroup.normal_top, htop_ne_bot⟩
    (fun k cur =>
      if h : e k = 1 then cur
      else
        let M := Classical.choose (hsep (e k) h)
        let hM := Classical.choose_spec (hsep (e k) h)
        haveI : cur.1.Normal := cur.2.1
        haveI : M.Normal := hM.1
        ⟨cur.1 ⊓ M, inferInstance, normal_inter_ne_bot hC cur.1 M cur.2.1 hM.1 cur.2.2 hM.2.1⟩)
  have hstep_le : ∀ k : ℕ, (step (k + 1)).1 ≤ (step k).1 := by
    intro k
    dsimp only [step]
    split_ifs
    · exact le_rfl
    · exact inf_le_left
  have hstep_anti : Antitone (fun k => (step k).1) := antitone_nat_of_succ_le hstep_le
  have hstep_not_mem : ∀ k : ℕ, e k ≠ 1 → e k ∉ (step (k + 1)).1 := by
    intro k hk
    dsimp only [step]
    rw [dif_neg hk]
    intro hmem
    exact (Classical.choose_spec (hsep (e k) hk)).2.2 hmem.2
  let B : GroupFilterBasis G :=
    { sets := Set.range (fun k : ℕ => ((step k).1 : Set G))
      nonempty := ⟨((step 0).1 : Set G), 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        refine ⟨((step (max i j)).1 : Set G), ⟨max i j, rfl⟩, ?_⟩
        intro x hx
        exact ⟨hstep_anti (le_max_left i j) hx, hstep_anti (le_max_right i j) hx⟩
      one' := by
        rintro _ ⟨k, rfl⟩
        exact (step k).1.one_mem
      mul' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨((step k).1 : Set G), ⟨k, rfl⟩, ?_⟩
        intro z hz
        rcases Set.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
        exact (step k).1.mul_mem hx hy
      inv' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨((step k).1 : Set G), ⟨k, rfl⟩, ?_⟩
        intro x hx
        exact (step k).1.inv_mem hx
      conj' := by
        rintro g _ ⟨k, rfl⟩
        refine ⟨((step k).1 : Set G), ⟨k, rfl⟩, ?_⟩
        intro x hx
        exact (step k).2.1.conj_mem x hx g }
  letI : TopologicalSpace G := B.topology
  haveI : IsTopologicalGroup G := B.isTopologicalGroup
  have hT2 : T2Space G := by
    rw [IsTopologicalGroup.t2Space_iff_one_closed]
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx1 : x ≠ 1 := by simpa using hx
    obtain ⟨k, rfl⟩ := he x
    have hNk : ((step (k + 1)).1 : Set G) ∈ nhds (1 : G) := by
      rw [B.nhds_one_eq, FilterBasis.mem_filter_iff]
      exact ⟨((step (k + 1)).1 : Set G), ⟨k + 1, rfl⟩, Subset.rfl⟩
    have hcont : ContinuousAt (fun y : G => (e k)⁻¹ * y) (e k) :=
      (continuous_const_mul (e k)⁻¹).continuousAt
    have hpre : (fun y : G => (e k)⁻¹ * y) ⁻¹' ((step (k + 1)).1 : Set G) ∈ nhds (e k) := by
      have h1 : (e k)⁻¹ * e k = 1 := inv_mul_cancel (e k)
      exact hcont.preimage_mem_nhds (h1.symm ▸ hNk)
    refine Filter.mem_of_superset hpre ?_
    intro y hy hy1
    have hy1' : y = 1 := Set.mem_singleton_iff.mp hy1
    rw [Set.mem_preimage, hy1', mul_one] at hy
    have hek : e k ∈ (step (k + 1)).1 := by simpa using (step (k + 1)).1.inv_mem hy
    exact hstep_not_mem k hx1 hek
  have hnd : ¬ DiscreteTopology G := by
    intro hdisc
    have h1 : ({1} : Set G) ∈ nhds (1 : G) := by
      rw [nhds_discrete G]
      exact Filter.mem_pure.mpr rfl
    rw [B.nhds_one_eq, FilterBasis.mem_filter_iff] at h1
    rcases h1 with ⟨_, ⟨k, rfl⟩, hsub⟩
    apply (step k).2.2
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => Set.mem_singleton_iff.mp (hsub hx), fun hx => hx ▸ (step k).1.one_mem⟩
  exact ⟨B.topology, B.isTopologicalGroup, hT2, hnd⟩

lemma continuous_eval_freeGroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (w : FreeGroup (Option G)) :
    Continuous (fun g : G => FreeGroup.lift (fun o : Option G => o.getD g) w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp only [map_one]; exact continuous_const
  · intro o
    cases o with
    | none =>
      have h : (fun g : G => FreeGroup.lift (fun o : Option G => o.getD g) (FreeGroup.of none)) = id := by
        ext g; simp
      rw [h]; exact continuous_id
    | some a =>
      have h : (fun g : G => FreeGroup.lift (fun o : Option G => o.getD g) (FreeGroup.of (some a))) = fun _ => a := by
        ext g; simp
      rw [h]; exact continuous_const
  · intro o _
    cases o with
    | none =>
      have h : (fun g : G => FreeGroup.lift (fun o : Option G => o.getD g) (FreeGroup.of none)⁻¹) = Inv.inv := by
        ext g; simp
      rw [h]; exact continuous_inv
    | some a =>
      have h : (fun g : G => FreeGroup.lift (fun o : Option G => o.getD g) (FreeGroup.of (some a))⁻¹) = fun _ => a⁻¹ := by
        ext g; simp
      rw [h]; exact continuous_const
  · intro x y hx hy
    simp only [map_mul]
    exact hx.mul hy

lemma markov_of_topologizable {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (S : Finset (FreeGroup (Option G)))
    (h1 : ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD 1) w ≠ 1) :
    ∃ g : G, g ≠ 1 ∧ ∀ w ∈ S, FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1 := by
  let V : Set G := ⋂ w ∈ S, {g : G | FreeGroup.lift (fun o : Option G => o.getD g) w ≠ 1}
  have hVopen : IsOpen V := by
    refine isOpen_biInter_finset ?_
    intro w _
    have hcl : IsClosed ({1} : Set G) := isClosed_singleton
    exact hcl.isOpen_compl.preimage (continuous_eval_freeGroup w)
  have h1V : (1 : G) ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_ofPred_eq]
    exact h1
  by_contra hall
  push Not at hall
  have hVsub : V ⊆ {1} := by
    intro g hg
    by_contra hg1
    have hg1' : g ≠ 1 := by simpa using hg1
    obtain ⟨w, hwS, hw1⟩ := hall g hg1'
    simp only [V, Set.mem_iInter, Set.mem_ofPred_eq] at hg
    exact hg w hwS hw1
  have h1nhds : ({1} : Set G) ∈ nhds (1 : G) :=
    Filter.mem_of_superset (hVopen.mem_nhds h1V) hVsub
  apply hnd
  rw [discreteTopology_iff_singleton_mem_nhds]
  intro x
  have hcont : ContinuousAt (fun y : G => x⁻¹ * y) x := (continuous_const_mul x⁻¹).continuousAt
  have hpre : (fun y : G => x⁻¹ * y) ⁻¹' ({1} : Set G) ∈ nhds x := by
    have hmul : x⁻¹ * x = 1 := inv_mul_cancel x
    exact hcont.preimage_mem_nhds (hmul.symm ▸ h1nhds)
  refine Filter.mem_of_superset hpre ?_
  intro y hy
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
  exact Set.mem_singleton_iff.mpr (eq_of_inv_mul_eq_one hy).symm

lemma isOpen_word_eq_one {G : (ℕ → Bool) → Type} [∀ J, Group (G J)]
    (π : ∀ J, FreeGroup (Fin 2) →* G J)
    (hstab : ∀ w : FreeGroup (Fin 2), ∃ r : ℕ, ∀ I J : ℕ → Bool,
      (∀ i < r, I i = J i) → (π I w = 1 ↔ π J w = 1))
    (w : FreeGroup (Fin 2)) :
    IsOpen {J : ℕ → Bool | π J w = 1} ∧ IsOpen {J : ℕ → Bool | π J w ≠ 1} := by
  obtain ⟨r, hr⟩ := hstab w
  have hcyl : ∀ J : ℕ → Bool, IsOpen {I : ℕ → Bool | ∀ i < r, I i = J i} := by
    intro J
    have heq : {I : ℕ → Bool | ∀ i < r, I i = J i} =
        ⋂ i ∈ Finset.range r, (fun I : ℕ → Bool => I i) ⁻¹' {J i} := by
      ext I
      simp [Finset.mem_range]
    rw [heq]
    refine isOpen_biInter_finset ?_
    intro i _
    exact (isOpen_discrete {J i}).preimage (continuous_apply i)
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_iff_mem_nhds.mpr ?_⟩
  · intro J hJ
    refine Filter.mem_of_superset ((hcyl J).mem_nhds (fun _ _ => rfl)) ?_
    intro I hI
    exact (hr I J hI).mpr hJ
  · intro J hJ
    refine Filter.mem_of_superset ((hcyl J).mem_nhds (fun _ _ => rfl)) ?_
    intro I hI hI1
    exact hJ ((hr I J hI).mp hI1)

lemma dense_eventually_const (b : Bool) :
    Dense {J : ℕ → Bool | ∃ N : ℕ, ∀ i ≥ N, J i = b} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨J₀, hJ₀⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hIsub⟩ := hU J₀ hJ₀
  let N : ℕ := I.sup id + 1
  let J : ℕ → Bool := fun i => if i ∈ I then J₀ i else b
  refine ⟨J, hIsub ?_, N, ?_⟩
  · intro i hi
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    dsimp only [J]
    rw [if_pos hi']
    exact (hu i hi').2
  · intro i hi
    have hni : i ∉ I := by
      intro hmem
      have hle : i ≤ I.sup id := Finset.le_sup (f := id) hmem
      omega
    dsimp only [J]
    rw [if_neg hni]

lemma freeGroup_lift_map_getD {α β : Type} [Group β] (π : FreeGroup α →* β)
    (u : FreeGroup α) (w : FreeGroup (Option (FreeGroup α))) :
    π (FreeGroup.lift (fun o : Option (FreeGroup α) => o.getD u) w) =
      FreeGroup.lift (fun o : Option β => o.getD (π u)) (FreeGroup.map (Option.map π) w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro o
    cases o with
    | none => simp
    | some a => simp
  · intro o _
    cases o with
    | none => simp
    | some a => simp
  · intro x y hx hy
    simp [map_mul, hx, hy]

lemma isTarskiMonster_of_two_gen {G : Type} [Group G] [Infinite G]
    (p : ℕ) (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    (htwo : ∀ x y : G, (∃ z : G, x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z) ∨
      Subgroup.closure ({x, y} : Set G) = ⊤) :
    Kourovka.«1.74».IsTarskiMonster G := by
  refine ⟨inferInstance, p, hp, ?_⟩
  intro H hHbot hHtop
  have hne : ∃ x ∈ H, x ≠ (1 : G) := by
    by_contra hall
    push Not at hall
    apply hHbot
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ H.one_mem⟩
  rcases hne with ⟨x, hxH, hx1⟩
  have hord : ∀ g : G, g ≠ 1 → orderOf g = p := by
    intro g hg1
    have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hexp g)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hg1
    · exact hp'
  have hcard_zpowers : ∀ g : G, g ≠ 1 → Nat.card (Subgroup.zpowers g) = p := by
    intro g hg1
    rw [Nat.card_zpowers, hord g hg1]
  have hHsub : H ≤ Subgroup.zpowers x := by
    intro y hyH
    rcases htwo x y with ⟨z, hxz, hyz⟩ | htop
    · have hz1 : z ≠ 1 := by
        intro hz
        rw [hz] at hxz
        exact hx1 (Subgroup.mem_bot.mp (by simpa using hxz))
      have hle : Subgroup.zpowers x ≤ Subgroup.zpowers z := Subgroup.zpowers_le.mpr hxz
      have hcx : Nat.card (Subgroup.zpowers x) = p := hcard_zpowers x hx1
      have hcz : Nat.card (Subgroup.zpowers z) = p := hcard_zpowers z hz1
      have : Finite (Subgroup.zpowers z) := Nat.finite_of_card_ne_zero (by rw [hcz]; exact hp.ne_zero)
      have : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (by rw [hcx]; exact hp.ne_zero)
      letI : Fintype (Subgroup.zpowers z) := Fintype.ofFinite _
      letI : Fintype (Subgroup.zpowers x) := Fintype.ofFinite _
      let ι : Subgroup.zpowers x → Subgroup.zpowers z := fun a => ⟨a.1, hle a.2⟩
      have hinj : Function.Injective ι := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : Subgroup.zpowers z → G) h)
      have hcard_eq : Fintype.card (Subgroup.zpowers x) = Fintype.card (Subgroup.zpowers z) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcx, hcz]
      have hsurj : Function.Surjective ι :=
        ((Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, hcard_eq⟩).2
      obtain ⟨a, ha⟩ := hsurj ⟨y, hyz⟩
      have hay : a.1 = y := congrArg Subtype.val ha
      exact hay ▸ a.2
    · exfalso
      apply hHtop
      rw [eq_top_iff, ← htop, Subgroup.closure_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact hxH
      · exact hyH
  have hHeq : H = Subgroup.zpowers x := le_antisymm hHsub (Subgroup.zpowers_le.mpr hxH)
  rw [hHeq]
  exact hcard_zpowers x hx1

theorem main : H1 → H2 → type_of% @Kourovka.«1.74».kourovka_1_74.variants.tarski_monster := by
  intro hMarkov hFamily
  classical
  rcases hFamily with ⟨p, hp, G, hGrp, π, hsurj, hexp, hinf, hstab, hcofin, hfin⟩
  letI : ∀ J, Group (G J) := hGrp
  have : Countable (FreeGroup (Fin 2)) :=
    Function.Surjective.countable (f := FreeGroup.mk) (fun w => Quot.inductionOn w fun L => ⟨L, rfl⟩)
  have : Countable (FreeGroup (Option (FreeGroup (Fin 2)))) :=
    Function.Surjective.countable (f := FreeGroup.mk) (fun w => Quot.inductionOn w fun L => ⟨L, rfl⟩)
  have hcnt : ∀ J, Countable (G J) := fun J => (hsurj J).countable
  -- Family of open dense sets for Markov's criterion
  let U_markov : Finset (FreeGroup (Option (FreeGroup (Fin 2)))) → Set (ℕ → Bool) := fun S =>
    (⋃ w ∈ S, {J : ℕ → Bool | π J (FreeGroup.lift (fun o => o.getD 1) w) = 1}) ∪
    (⋃ u : FreeGroup (Fin 2), {J : ℕ → Bool | π J u ≠ 1} ∩
      ⋂ w ∈ S, {J : ℕ → Bool | π J (FreeGroup.lift (fun o => o.getD u) w) ≠ 1})
  have hU_markov_open : ∀ S, IsOpen (U_markov S) := by
    intro S
    refine IsOpen.union (isOpen_biUnion fun w _ => (isOpen_word_eq_one π hstab _).1) ?_
    refine isOpen_iUnion fun u => IsOpen.inter (isOpen_word_eq_one π hstab u).2 ?_
    exact isOpen_biInter_finset fun w _ => (isOpen_word_eq_one π hstab _).2
  have hU_markov_dense : ∀ S, Dense (U_markov S) := by
    intro S
    refine (dense_eventually_const false).mono ?_
    intro J hJ
    haveI : Infinite (G J) := hinf J
    haveI : Countable (G J) := hcnt J
    obtain ⟨hTop, hTG, hT2, hnd⟩ := topologizable_of_separating_normal (hfin J hJ).1 (hfin J hJ).2
    letI : TopologicalSpace (G J) := hTop
    let S' : Finset (FreeGroup (Option (G J))) := S.image (FreeGroup.map (Option.map (π J)))
    by_cases h1 : ∀ w ∈ S, π J (FreeGroup.lift (fun o => o.getD 1) w) ≠ 1
    · have h1' : ∀ w' ∈ S', FreeGroup.lift (fun o : Option (G J) => o.getD 1) w' ≠ 1 := by
        intro w' hw'
        rcases Finset.mem_image.mp hw' with ⟨w, hwS, rfl⟩
        have heq := freeGroup_lift_map_getD (π J) 1 w
        rw [map_one] at heq
        rw [← heq]
        exact h1 w hwS
      obtain ⟨g, hg1, hgS'⟩ := markov_of_topologizable hnd S' h1'
      obtain ⟨u, rfl⟩ := hsurj J g
      right
      refine Set.mem_iUnion.mpr ⟨u, hg1, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w hwS
      rw [freeGroup_lift_map_getD (π J) u w]
      exact hgS' _ (Finset.mem_image_of_mem _ hwS)
    · push Not at h1
      rcases h1 with ⟨w, hwS, hw1⟩
      left
      exact Set.mem_biUnion hwS hw1
  -- Family of open dense sets for the two-generator Tarski monster property
  let U_tarski : FreeGroup (Fin 2) × FreeGroup (Fin 2) → Set (ℕ → Bool) := fun ⟨u, v⟩ =>
    (⋃ z : FreeGroup (Fin 2), ⋃ i : Fin p, ⋃ j : Fin p,
      {J : ℕ → Bool | π J (u * (z ^ (i : ℕ))⁻¹) = 1} ∩
      {J : ℕ → Bool | π J (v * (z ^ (j : ℕ))⁻¹) = 1}) ∪
    (⋃ w₁ : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))),
      ⋃ w₂ : Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2))),
      {J : ℕ → Bool | π J (FreeGroup.of (0 : Fin 2) * (w₁ : FreeGroup (Fin 2))⁻¹) = 1} ∩
      {J : ℕ → Bool | π J (FreeGroup.of (1 : Fin 2) * (w₂ : FreeGroup (Fin 2))⁻¹) = 1})
  have hU_tarski_open : ∀ uv, IsOpen (U_tarski uv) := by
    rintro ⟨u, v⟩
    refine IsOpen.union ?_ ?_
    · refine isOpen_iUnion fun z => isOpen_iUnion fun i => isOpen_iUnion fun j => ?_
      exact (isOpen_word_eq_one π hstab _).1.inter (isOpen_word_eq_one π hstab _).1
    · refine isOpen_iUnion fun w₁ => isOpen_iUnion fun w₂ => ?_
      exact (isOpen_word_eq_one π hstab _).1.inter (isOpen_word_eq_one π hstab _).1
  have hU_tarski_dense : ∀ uv, Dense (U_tarski uv) := by
    rintro ⟨u, v⟩
    refine (dense_eventually_const true).mono ?_
    intro J hJ
    let H : Subgroup (G J) := Subgroup.closure ({π J u, π J v} : Set (G J))
    by_cases hHtop : H = ⊤
    · right
      have hmap : Subgroup.map (π J) (Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2)))) = H := by
        rw [MonoidHom.map_closure, Set.image_pair]
      have h0 : π J (FreeGroup.of (0 : Fin 2)) ∈ Subgroup.map (π J) (Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2)))) := by
        rw [hmap, hHtop]; exact Subgroup.mem_top _
      have h1 : π J (FreeGroup.of (1 : Fin 2)) ∈ Subgroup.map (π J) (Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2)))) := by
        rw [hmap, hHtop]; exact Subgroup.mem_top _
      rcases Subgroup.mem_map.mp h0 with ⟨w₁, hw₁, hw₁eq⟩
      rcases Subgroup.mem_map.mp h1 with ⟨w₂, hw₂, hw₂eq⟩
      refine Set.mem_iUnion.mpr ⟨⟨w₁, hw₁⟩, Set.mem_iUnion.mpr ⟨⟨w₂, hw₂⟩, ?_, ?_⟩⟩
      · change π J (FreeGroup.of (0 : Fin 2) * w₁⁻¹) = 1
        rw [map_mul, map_inv, hw₁eq, mul_inv_cancel]
      · change π J (FreeGroup.of (1 : Fin 2) * w₂⁻¹) = 1
        rw [map_mul, map_inv, hw₂eq, mul_inv_cancel]
    · left
      obtain ⟨z₀, hz₀⟩ := hcofin J hJ H hHtop
      obtain ⟨z, rfl⟩ := hsurj J z₀
      have hu_mem : π J u ∈ Subgroup.zpowers (π J z) :=
        hz₀ (Subgroup.subset_closure (Set.mem_insert _ _))
      have hv_mem : π J v ∈ Subgroup.zpowers (π J z) :=
        hz₀ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hzpow_fin : ∀ g : G J, g ∈ Subgroup.zpowers (π J z) →
          ∃ i : Fin p, π J z ^ (i : ℕ) = g := by
        intro g hg
        rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
        have hp_pos : 0 < p := hp.pos
        have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by exact_mod_cast hp.ne_zero)
        have hlt : (k % (p : ℤ)).toNat < p := by
          have h2 : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hp_pos)
          omega
        refine ⟨⟨(k % (p : ℤ)).toNat, hlt⟩, ?_⟩
        have hdiv := (Int.mul_ediv_add_emod k (p : ℤ)).symm
        have hpow : π J z ^ k = π J z ^ (k % (p : ℤ)) := by
          conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hexp J (π J z), one_zpow, one_mul]
        have heq_int : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
        dsimp only
        rw [hpow, ← heq_int, zpow_natCast]
        simp only [Int.toNat_natCast]
      obtain ⟨i, hi⟩ := hzpow_fin (π J u) hu_mem
      obtain ⟨j, hj⟩ := hzpow_fin (π J v) hv_mem
      refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩⟩⟩
      · change π J (u * (z ^ (i : ℕ))⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hi, mul_inv_cancel]
      · change π J (v * (z ^ (j : ℕ))⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hj, mul_inv_cancel]
  -- Combine both countable families via Baire Category Theorem on `ℕ → Bool`
  let ι := Sum (Finset (FreeGroup (Option (FreeGroup (Fin 2))))) (FreeGroup (Fin 2) × FreeGroup (Fin 2))
  let F : ι → Set (ℕ → Bool) := fun x => match x with
    | Sum.inl S => U_markov S
    | Sum.inr uv => U_tarski uv
  have hF_open : ∀ x : ι, IsOpen (F x) := fun x => by
    cases x with
    | inl S => exact hU_markov_open S
    | inr uv => exact hU_tarski_open uv
  have hF_dense : ∀ x : ι, Dense (F x) := fun x => by
    cases x with
    | inl S => exact hU_markov_dense S
    | inr uv => exact hU_tarski_dense uv
  have hdense_inter : Dense (⋂ x : ι, F x) := dense_iInter_of_isOpen hF_open hF_dense
  obtain ⟨J, hJ⟩ := hdense_inter.nonempty
  haveI : Infinite (G J) := hinf J
  haveI : Countable (G J) := hcnt J
  -- Verify `IsTarskiMonster (G J)`
  have hTM : Kourovka.«1.74».IsTarskiMonster (G J) := by
    refine isTarskiMonster_of_two_gen p hp (hexp J) ?_
    intro x y
    obtain ⟨u, rfl⟩ := hsurj J x
    obtain ⟨v, rfl⟩ := hsurj J y
    have hJuv : J ∈ U_tarski (u, v) := Set.mem_iInter.mp hJ (Sum.inr (u, v))
    rcases hJuv with hcyc | hgen
    · left
      rcases Set.mem_iUnion.mp hcyc with ⟨z, hz⟩
      rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨j, hju, hjv⟩
      change π J (u * (z ^ (i : ℕ))⁻¹) = 1 at hju
      change π J (v * (z ^ (j : ℕ))⁻¹) = 1 at hjv
      rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hju hjv
      exact ⟨π J z, hju ▸ Subgroup.npow_mem_zpowers (π J z) i, hjv ▸ Subgroup.npow_mem_zpowers (π J z) j⟩
    · right
      rcases Set.mem_iUnion.mp hgen with ⟨w₁, hw₁⟩
      rcases Set.mem_iUnion.mp hw₁ with ⟨w₂, h0, h1⟩
      change π J (FreeGroup.of (0 : Fin 2) * (w₁ : FreeGroup (Fin 2))⁻¹) = 1 at h0
      change π J (FreeGroup.of (1 : Fin 2) * (w₂ : FreeGroup (Fin 2))⁻¹) = 1 at h1
      rw [map_mul, map_inv, mul_inv_eq_one] at h0 h1
      have hmap : Subgroup.map (π J) (Subgroup.closure ({u, v} : Set (FreeGroup (Fin 2)))) =
          Subgroup.closure ({π J u, π J v} : Set (G J)) := by
        rw [MonoidHom.map_closure, Set.image_pair]
      have h0mem : π J (FreeGroup.of (0 : Fin 2)) ∈ Subgroup.closure ({π J u, π J v} : Set (G J)) := by
        rw [← hmap, h0]; exact Subgroup.mem_map_of_mem _ w₁.2
      have h1mem : π J (FreeGroup.of (1 : Fin 2)) ∈ Subgroup.closure ({π J u, π J v} : Set (G J)) := by
        rw [← hmap, h1]; exact Subgroup.mem_map_of_mem _ w₂.2
      rw [eq_top_iff]
      intro g _
      obtain ⟨w, rfl⟩ := hsurj J g
      refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
      · rw [map_one]; exact Subgroup.one_mem _
      · intro i
        fin_cases i
        · exact h0mem
        · exact h1mem
      · intro i _
        rw [map_inv]
        apply Subgroup.inv_mem
        fin_cases i
        · exact h0mem
        · exact h1mem
      · intro a b ha hb
        rw [map_mul]
        exact Subgroup.mul_mem _ ha hb
  -- Verify Markov's criterion for `G J` and apply `H1`
  have hMcond : ∀ S' : Finset (FreeGroup (Option (G J))),
      (∀ w ∈ S', FreeGroup.lift (fun o : Option (G J) => o.getD 1) w ≠ 1) →
      ∃ g : G J, g ≠ 1 ∧ ∀ w ∈ S', FreeGroup.lift (fun o : Option (G J) => o.getD g) w ≠ 1 := by
    intro S' h1'
    let lift_opt : Option (G J) → Option (FreeGroup (Fin 2)) :=
      Option.map (Function.surjInv (hsurj J))
    let lift_word : FreeGroup (Option (G J)) → FreeGroup (Option (FreeGroup (Fin 2))) :=
      FreeGroup.map lift_opt
    have hmap_lift : ∀ w' : FreeGroup (Option (G J)),
        FreeGroup.map (Option.map (π J)) (lift_word w') = w' := by
      intro w'
      refine FreeGroup.induction_on w' ?_ ?_ ?_ ?_
      · simp [lift_word]
      · intro o
        cases o with
        | none => simp [lift_word, lift_opt]
        | some a => simp [lift_word, lift_opt, Function.surjInv_eq (hsurj J) a]
      · intro o _
        cases o with
        | none => simp [lift_word, lift_opt]
        | some a => simp [lift_word, lift_opt, Function.surjInv_eq (hsurj J) a]
      · intro a b ha hb
        simp [lift_word, map_mul, ha, hb]
    let S : Finset (FreeGroup (Option (FreeGroup (Fin 2)))) := S'.image lift_word
    have hJS : J ∈ U_markov S := Set.mem_iInter.mp hJ (Sum.inl S)
    rcases hJS with hbad | hgood
    · exfalso
      rcases Set.mem_iUnion₂.mp hbad with ⟨w, hwS, hw1⟩
      rcases Finset.mem_image.mp hwS with ⟨w', hw'S', rfl⟩
      have heq := freeGroup_lift_map_getD (π J) 1 (lift_word w')
      rw [map_one, hmap_lift w'] at heq
      exact h1' w' hw'S' (heq.symm.trans hw1)
    · rcases Set.mem_iUnion.mp hgood with ⟨u, hu1, huS⟩
      refine ⟨π J u, hu1, ?_⟩
      intro w' hw'S'
      have hwu : π J (FreeGroup.lift (fun o => o.getD u) (lift_word w')) ≠ 1 := by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at huS
        exact huS (lift_word w') (Finset.mem_image_of_mem _ hw'S')
      have heq := freeGroup_lift_map_getD (π J) u (lift_word w')
      rw [hmap_lift w'] at heq
      exact heq ▸ hwu
  obtain ⟨hTop, hTG, hT2, hnd⟩ := hMarkov (G J) (hcnt J) hMcond
  exact ⟨G J, hGrp J, hTop, hTM, hTG, hT2, hnd⟩

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2
