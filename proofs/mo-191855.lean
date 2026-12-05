import OMAStatements.S_mo_191855
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fintype

namespace OMA.S_mo_191855

open Equiv Function
open scoped Pointwise

noncomputable section

variable {G V W : Type*} [Group G] [IsFreeGroup G]

private theorem generatorInduction {P : G → Prop} (g : G) (hone : P 1)
    (hgen : ∀ i : IsFreeGroup.Generators G, P (IsFreeGroup.of i)) (hinv : ∀ i : IsFreeGroup.Generators G, P (IsFreeGroup.of i)⁻¹)
    (hmul : ∀ a b, P a → P b → P (a * b)) : P g := by
  let e := IsFreeGroup.mulEquiv G
  have h : P (e (e.symm g)) := by
    apply FreeGroup.induction_on (C := fun t => P (e t))
    · simpa only [map_one] using hone
    · exact hgen
    · intro i _
      have he : e (FreeGroup.of i) = IsFreeGroup.of i := rfl
      rw [map_inv, he]
      exact hinv i
    · intro a b ha hb
      simpa only [map_mul] using hmul (e a) (e b) ha hb
  simpa only [MulEquiv.apply_symm_apply] using h

/-- The generator transitions with both endpoints in a finite set. -/
private def AgreesOn (ρ : G →* Perm V) (σ : G →* Perm W) (e : V → W)
    (s : Finset V) : Prop :=
  ∀ (i : IsFreeGroup.Generators G) (v : V), v ∈ s → ρ (IsFreeGroup.of i) v ∈ s → σ (IsFreeGroup.of i) (e v) = e (ρ (IsFreeGroup.of i) v)

private theorem AgreesOn.mono_left {ρ : G →* Perm V} {σ : G →* Perm W} {e : V → W}
    {s t : Finset V} (h : AgreesOn ρ σ e t) (hst : s ⊆ t) : AgreesOn ρ σ e s :=
  fun i v hv hv' => h i v (hst hv) (hst hv')

/-- Evaluating a word uses only finitely many generator transitions. -/
private theorem wordFootprint (ρ : G →* Perm V) (g : G) (v : V) :
    ∃ s : Finset V, v ∈ s ∧ ρ g v ∈ s ∧
      ∀ (σ : G →* Perm W) (e : V → W), AgreesOn ρ σ e s → σ g (e v) = e (ρ g v) := by
  classical
  revert v
  refine generatorInduction (P := fun a => ∀ v : V, ∃ s : Finset V,
    v ∈ s ∧ ρ a v ∈ s ∧ ∀ (σ : G →* Perm W) (e : V → W),
      AgreesOn ρ σ e s → σ a (e v) = e (ρ a v)) g ?_ ?_ ?_ ?_
  · intro v
    refine ⟨{v}, by simp, by simp, ?_⟩
    intro σ e _
    simp
  · intro i v
    refine ⟨{v, ρ (IsFreeGroup.of i) v}, by simp, by simp, ?_⟩
    intro σ e h
    exact h i v (by simp) (by simp)
  · intro i v
    let w := ρ (IsFreeGroup.of i)⁻¹ v
    have hw : ρ (IsFreeGroup.of i) w = v := by simp [w]
    refine ⟨{v, w}, by simp, by simp [w], ?_⟩
    intro σ e h
    have h' := h i w (by simp) (by simp [hw])
    apply (σ (IsFreeGroup.of i)).injective
    rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]
    change e v = σ (IsFreeGroup.of i) (e w)
    exact (h'.trans (congrArg e hw)).symm
  · intro a b ha hb v
    obtain ⟨s, _, hsa, hs⟩ := ha (ρ b v)
    obtain ⟨t, htv, _, ht⟩ := hb v
    refine ⟨s ∪ t, Finset.mem_union_right _ htv, ?_, ?_⟩
    · rw [map_mul, Perm.mul_apply]
      exact Finset.mem_union_left _ hsa
    · intro σ e h
      simp only [map_mul, Perm.mul_apply]
      rw [ht σ e (h.mono_left Finset.subset_union_right),
        hs σ e (h.mono_left Finset.subset_union_left)]

/-- Complete the internal transitions of a permutation to a permutation supported on the set. -/
private theorem completePermutation (s : Finset V) (f : Perm V) :
    ∃ e : Perm V, (∀ v ∈ s, f v ∈ s → e v = f v) ∧ (∀ v ∉ s, e v = v) := by
  classical
  let D := {v : s // f v ∈ s}
  let toTarget (v : D) : s := ⟨f v, v.property⟩
  have ht : Injective toTarget := by
    intro v w h
    exact Subtype.ext (Subtype.ext (f.injective (congrArg Subtype.val h)))
  obtain ⟨e, he⟩ := Perm.exists_extending_pair
    (Subtype.val : D → s) toTarget Subtype.val_injective ht
  let emb : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨e.viaFintypeEmbedding emb, ?_, ?_⟩
  · intro v hv hv'
    let d : D := ⟨⟨v, hv⟩, hv'⟩
    change e.viaFintypeEmbedding emb (emb d.val) = f v
    rw [Perm.viaFintypeEmbedding_apply_image, he d]
    rfl
  · intro v hv
    exact Perm.viaFintypeEmbedding_apply_notMem_range e emb
      (by rintro ⟨⟨w, hw⟩, rfl⟩; exact hv hw)


/-- A finite part of an infinite transitive action has an outgoing generator edge
whose source can be reached using internal transitions. -/
private theorem reachableExit [Infinite V] (ρ : G →* Perm V)
    (s : Finset V) (p : V) (hp : p ∈ s) (htrans : ∀ v, ∃ g : G, ρ g p = v) :
    ∃ (c : IsFreeGroup.Generators G) (v : V), v ∈ s ∧ ρ (IsFreeGroup.of c) v ∉ s ∧
      ∃ g : G, ∀ σ : G →* Perm (V ⊕ ℤ), AgreesOn ρ σ Sum.inl s →
        σ g (Sum.inl p) = Sum.inl v := by
  classical
  let T : Set V := {v | v ∈ s ∧ ∃ g : G, ∀ σ : G →* Perm (V ⊕ ℤ),
    AgreesOn ρ σ Sum.inl s → σ g (Sum.inl p) = Sum.inl v}
  have hTp : p ∈ T := ⟨hp, 1, fun σ _ => by simp⟩
  have hTf : T.Finite := s.finite_toSet.subset fun _ h => h.1
  by_contra! hn
  have hstay (i : IsFreeGroup.Generators G) :
      Set.MapsTo (ρ (IsFreeGroup.of i)) T T := by
    intro v hv
    obtain ⟨hvs, g, hg⟩ := hv
    have hv' : ρ (IsFreeGroup.of i) v ∈ s := by
      by_contra hm
      obtain ⟨σ, hσ, hneq⟩ := hn i v hvs hm g
      exact hneq (hg σ hσ)
    refine ⟨hv', IsFreeGroup.of i * g, fun σ h => ?_⟩
    rw [map_mul, Perm.mul_apply, hg σ h, h i v hvs hv']
  have hstayInv (i : IsFreeGroup.Generators G) :
      Set.MapsTo (ρ (IsFreeGroup.of i)⁻¹) T T := by
    let f : T → T := fun v => ⟨ρ (IsFreeGroup.of i) v, hstay i v.property⟩
    let _ := hTf.to_subtype
    have hinj : Injective f := fun _ _ h =>
      Subtype.ext ((ρ (IsFreeGroup.of i)).injective (congrArg Subtype.val h))
    intro w hw
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinj ⟨w, hw⟩
    have hw' : ρ (IsFreeGroup.of i) v = w := congrArg Subtype.val hv
    rw [← hw', ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]
    exact v.property
  have hmaps (g : G) : Set.MapsTo (ρ g) T T := by
    refine generatorInduction (P := fun a => Set.MapsTo (ρ a) T T) g ?_ hstay hstayInv ?_
    · intro w hw
      rwa [map_one, Perm.one_apply]
    · intro a b ha hb v hv
      rw [map_mul, Perm.mul_apply]
      exact ha (hb hv)
  obtain ⟨v, hv⟩ := hTf.exists_notMem
  obtain ⟨g, rfl⟩ := htrans v
  exact hv (hmaps g hTp)

/-- Splice an integer shift into the edge ending at `w`. -/
private def insertShift (e : Perm V) (w : V) : Perm (V ⊕ ℤ) := by
  classical
  exact Equiv.swap (Sum.inl w) (Sum.inr 0) * e.sumCongr (Equiv.addRight 1)

private theorem insertShift_old (e : Perm V) (w v : V) (h : e v ≠ w) :
    insertShift e w (Sum.inl v) = Sum.inl (e v) := by
  classical
  simp [insertShift, Equiv.swap_apply_of_ne_of_ne, h]

private theorem insertShift_enter (e : Perm V) (v : V) :
    insertShift e (e v) (Sum.inl v) = Sum.inr 0 := by
  classical
  simp [insertShift]

private theorem insertShift_step (e : Perm V) (w : V) (z : ℤ) (hz : z ≠ -1) :
    insertShift e w (Sum.inr z) = Sum.inr (z + 1) := by
  classical
  have h : z + 1 ≠ 0 := by omega
  simp [insertShift, Equiv.swap_apply_of_ne_of_ne, h]

private theorem insertShift_forward (e : Perm V) (w : V) (z : ℤ) (hz : 0 ≤ z) (n : ℕ) :
    (insertShift e w ^ n) (Sum.inr z) = Sum.inr (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, insertShift_step]
    · simp only [Nat.cast_succ]
      congr 1
      omega
    · omega

private theorem insertShift_backward (e : Perm V) (w : V) (z : ℤ) (hz : z < 0) (n : ℕ) :
    ((insertShift e w)⁻¹ ^ n) (Sum.inr z) = Sum.inr (z - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    apply (insertShift e w).injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, insertShift_step]
    · simp only [Nat.cast_succ]
      congr 1
      omega
    · omega

private theorem injective_forward_of_backward {e : Perm V} {v : V}
    (hinj : Injective fun n : ℕ => (e⁻¹ ^ n) v) :
    Injective fun n : ℕ => (e ^ n) v := by
  intro m n h
  have hcancel (a b : ℕ) : (e⁻¹ ^ (b + a)) ((e ^ a) v) = (e⁻¹ ^ b) v := by
    rw [pow_add, Perm.mul_apply, ← Perm.mul_apply (e⁻¹ ^ a),
      inv_pow e a, inv_mul_cancel, Perm.one_apply]
  have h' := congrArg (⇑(e⁻¹ ^ (m + n))) h
  rw [hcancel n m] at h'
  have hm : (e⁻¹ ^ (m + n)) ((e ^ m) v) = (e⁻¹ ^ n) v := by
    rw [Nat.add_comm, hcancel]
  rw [hm] at h'
  exact (hinj h').symm

private theorem insertShift_injective (e : Perm V) (w : V) (z : ℤ) :
    Injective fun n : ℕ => (insertShift e w ^ n) (Sum.inr z) := by
  by_cases hz : 0 ≤ z
  · intro m n h
    simp only [insertShift_forward e w z hz, Sum.inr.injEq] at h
    omega
  · apply injective_forward_of_backward
    intro m n h
    simp only [insertShift_backward e w z (lt_of_not_ge hz), Sum.inr.injEq] at h
    omega


omit [IsFreeGroup G] in
/-- Move a finite set of points in one infinite orbit away from a finite set. -/
private theorem moveAway [MulAction G V] (p : V) (hInfinite : Infinite (MulAction.orbit G p))
    (t s : Finset V) (ht : ∀ v ∈ t, v ∈ MulAction.orbit G p) :
    ∃ g : G, ∀ v ∈ t, g • v ∉ s := by
  classical
  let H (i : t × s) := MulAction.stabilizer G (i.1 : V)
  let r (i : t × s) : G :=
    if h : ∃ g : G, g • (i.1 : V) = (i.2 : V) then h.choose else 1
  by_contra! hn
  have hc : ⋃ i ∈ (Finset.univ : Finset (t × s)), r i • (H i : Set G) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro g
    obtain ⟨v, hv, hg⟩ := hn g
    let i : t × s := (⟨v, hv⟩, ⟨g • v, hg⟩)
    have he : ∃ k : G, k • (i.1 : V) = (i.2 : V) := ⟨g, rfl⟩
    have hr : r i • v = g • v := by
      dsimp only [r]
      rw [dif_pos he]
      exact he.choose_spec
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, (mem_leftCoset_iff _).2 ?_⟩
    change ((r i)⁻¹ * g) • v = v
    rw [mul_smul, ← hr, inv_smul_smul]
  obtain ⟨i, _, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hc
  have hi_orbit : MulAction.orbit G (i.1 : V) = MulAction.orbit G p :=
    MulAction.orbit_eq_iff.mpr (ht _ i.1.property)
  have : Infinite (MulAction.orbit G (i.1 : V)) := hi_orbit ▸ hInfinite
  have : Infinite (G ⧸ H i) :=
    Infinite.of_injective _ (MulAction.orbitEquivQuotientStabilizer G (i.1 : V)).injective
  exact (Subgroup.finiteIndex_iff_finite_quotient.mp hi).false

private theorem avoidFiniteSequences {ι : Type*} (t : Finset ι) (s : Finset V)
    (f : ι → ℕ → V) (hf : ∀ i ∈ t, Injective (f i)) :
    ∃ n, ∀ i ∈ t, f i n ∉ s := by
  have hfinite : (⋃ i ∈ (t : Set ι), f i ⁻¹' (s : Set V)).Finite :=
    t.finite_toSet.biUnion fun i hi => s.finite_toSet.preimage (hf i hi).injOn
  obtain ⟨n, hn⟩ := hfinite.exists_notMem
  exact ⟨n, fun i hi hmem => hn (Set.mem_iUnion₂.mpr ⟨i, hi, hmem⟩)⟩

private theorem fixedByGenerators (σ : G →* Perm V) (v : V)
    (h : ∀ i : IsFreeGroup.Generators G, σ (IsFreeGroup.of i) v = v) (g : G) :
    σ g v = v := by
  refine generatorInduction (P := fun a => σ a v = v) g (by simp) h ?_ ?_
  · intro i
    rw [map_inv]
    exact (Equiv.symm_apply_eq _).mpr (h i).symm
  · intro a b ha hb
    rw [map_mul, Perm.mul_apply, hb, ha]

private theorem exists_other_generator
    (hc : ∃ u v : G, u * v ≠ v * u) (c : IsFreeGroup.Generators G) :
    ∃ b : IsFreeGroup.Generators G, b ≠ c := by
  by_contra! h
  let K := Subgroup.zpowers (IsFreeGroup.of c)
  have hz (g : G) : g ∈ K := by
    refine generatorInduction (P := fun a => a ∈ K) g K.one_mem ?_ ?_
      (fun _ _ ha hb => K.mul_mem ha hb)
    · intro i
      rw [h i]
      exact Subgroup.mem_zpowers _
    · intro i
      rw [h i]
      exact K.inv_mem (Subgroup.mem_zpowers _)
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨m, rfl⟩ := hz u
  obtain ⟨n, rfl⟩ := hz v
  exact huv (((Commute.refl (IsFreeGroup.of c)).zpow_zpow m n).eq)


private theorem solutionAux : type_of% @OMA.S_mo_191855.main := by
  classical
  intro F _ _ _ hnoncomm H hfg hInfinite x y hx hy
  let V := F ⧸ H
  let _ : Infinite V := hInfinite
  let X := V ⊕ ℤ
  let p : V := ((1 : F) : F ⧸ H)
  let ρ := MulAction.toPermHom F V
  have htrans (v : V) : ∃ g : F, ρ g p = v := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨g, by change g • ((1 : F) : F ⧸ H) = _; simp⟩
  have hstab (g : F) : ρ g p = p ↔ g ∈ H := by
    change g ∈ MulAction.stabilizer F p ↔ g ∈ H
    rw [MulAction.stabilizer_quotient]
  -- Keep the transitions that read the subgroup generators, y, and the inverse of x.
  obtain ⟨d, hd⟩ := hfg
  let words := insert y (insert x⁻¹ d)
  choose footprint hstart hend hword using
    fun g : F => wordFootprint (W := X) ρ g p
  let s := insert p (words.biUnion footprint)
  have hp : p ∈ s := Finset.mem_insert_self _ _
  have heval (τ : F →* Perm X) (hτ : AgreesOn ρ τ Sum.inl s) (g : F) (hg : g ∈ words) :
      τ g (Sum.inl p) = Sum.inl (ρ g p) :=
    hword g τ Sum.inl (hτ.mono_left fun _ h =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, h⟩))

  -- Complete the finite part of the action and attach a shift at a reachable exit.
  obtain ⟨c, v, hv, hvout, g₀, hg₀⟩ := reachableExit ρ s p hp htrans
  obtain ⟨b, hbc⟩ := exists_other_generator hnoncomm c
  choose e he hfixed using fun i : IsFreeGroup.Generators F =>
    completePermutation s (ρ (IsFreeGroup.of i))
  let C := insertShift (e c) (e c v)
  let f (i : IsFreeGroup.Generators F) : Perm X :=
    if i = c then C else (e i).sumCongr (Equiv.refl ℤ)
  let σ : F →* Perm X := IsFreeGroup.lift f
  have hσgen (i : IsFreeGroup.Generators F) : σ (IsFreeGroup.of i) = f i :=
    IsFreeGroup.lift_of f i
  have hσc : σ (IsFreeGroup.of c) = C := by rw [hσgen]; simp [f]
  have hσb : σ (IsFreeGroup.of b) = (e b).sumCongr (Equiv.refl ℤ) := by
    rw [hσgen]
    simp [f, hbc]
  have hσ : AgreesOn ρ σ Sum.inl s := by
    intro i w hw hw'
    by_cases hi : i = c
    · subst i
      have hne : e c w ≠ e c v := by
        intro h
        obtain rfl := (e c).injective h
        exact hvout hw'
      rw [hσc, insertShift_old _ _ _ hne, he c w hw hw']
    · rw [hσgen, show f i = _ from if_neg hi]
      change Sum.inl (e i w) = _
      rw [he i w hw hw']
  have hinfinite (τ : F →* Perm X) (hτ : AgreesOn ρ τ Sum.inl s)
      (hτc : τ (IsFreeGroup.of c) = C) :
      Infinite {w : X // ∃ g : F, τ g (Sum.inl p) = w} := by
    have hentry : τ (IsFreeGroup.of c * g₀) (Sum.inl p) = Sum.inr 0 := by
      rw [map_mul, Perm.mul_apply, hg₀ τ hτ, hτc, insertShift_enter]
    let seq (n : ℕ) : {w : X // ∃ g : F, τ g (Sum.inl p) = w} :=
      ⟨Sum.inr (n : ℤ), (IsFreeGroup.of c) ^ n * (IsFreeGroup.of c * g₀), by
        rw [map_mul, Perm.mul_apply, hentry, map_pow, hτc,
          insertShift_forward _ _ 0 (by omega), zero_add]⟩
    exact Infinite.of_injective seq (fun m n h => by
      have h' : Sum.inr (m : ℤ) = (Sum.inr (n : ℤ) : X) := congrArg Subtype.val h
      simpa using h')
  have houtside (w : V) (hw : w ∉ s) (g : F) : σ g (Sum.inl w) = Sum.inl w := by
    apply fixedByGenerators
    intro i
    rw [hσgen]
    by_cases hi : i = c
    · subst i
      have hne : e c w ≠ e c v := fun h => hw ((e c).injective h ▸ hv)
      rw [show f c = C by simp [f], insertShift_old _ _ _ hne, hfixed c w hw]
    · rw [show f i = _ from if_neg hi]
      change Sum.inl (e i w) = _
      rw [hfixed i w hw]
  let p₀ : X := Sum.inl p
  let q₀ : X := Sum.inl (ρ y p)
  let r₀ : X := Sum.inl (ρ x⁻¹ p)
  have hq : q₀ ≠ p₀ := fun h => hy ((hstab y).mp (Sum.inl.inj h))
  have hr : r₀ ≠ p₀ := fun h => hx (H.inv_mem_iff.mp ((hstab x⁻¹).mp (Sum.inl.inj h)))
  let starts : Finset X := {p₀, q₀, r₀}
  have hstarts (w : X) : w ∈ starts ↔ w = p₀ ∨ w = q₀ ∨ w = r₀ := by simp [starts]
  let old : Finset X := s.map ⟨Sum.inl, Sum.inl_injective⟩
  have isNew (g : F) (w : X) (h : σ g p₀ = w) (hw : w ∉ old) :
      ∃ z : ℤ, w = Sum.inr z := by
    cases w with
    | inr z => exact ⟨z, rfl⟩
    | inl w =>
      have hws : w ∉ s := by simpa [old] using hw
      have hEq : p₀ = Sum.inl w := (σ g).injective (h.trans (houtside w hws g).symm)
      exact (hws (Sum.inl.inj hEq ▸ hp)).elim
  have hStartOrbit (w : X) (hw : w ∈ starts) : ∃ g : F, σ g p₀ = w := by
    rcases (hstarts w).mp hw with rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨y, heval σ hσ y (by simp [words])⟩
    · exact ⟨x⁻¹, heval σ hσ x⁻¹ (by simp [words])⟩

  -- Move the three starting points onto the integer part of the action.
  have hu_exists : ∃ u : F, ∀ w ∈ starts, σ u w ∉ old := by
    let _ : MulAction F X := MulAction.compHom X σ
    have hInfiniteInitial : Infinite (MulAction.orbit F p₀) := hinfinite σ hσ hσc
    exact moveAway p₀ hInfiniteInitial starts old hStartOrbit
  obtain ⟨u, hu⟩ := hu_exists
  have hnew (w : X) (hw : w ∈ starts) : ∃ z : ℤ, σ u w = Sum.inr z := by
    obtain ⟨g, hg⟩ := hStartOrbit w hw
    refine isNew (u * g) _ ?_ (hu w hw)
    rw [map_mul, Perm.mul_apply, hg]

  -- Further shifts let the endpoints avoid the finite set of transitions used by u.
  choose used _ _ hused using fun w : X => wordFootprint (W := X) σ u w
  let forbidden := old ∪ starts.biUnion used
  obtain ⟨n, hn⟩ := avoidFiniteSequences starts forbidden
    (fun w n => (C ^ n) (σ u w)) (by
      intro w hw
      obtain ⟨z, hz⟩ := hnew w hw
      simpa only [hz, C] using insertShift_injective (e c) (e c v) z)
  let U := IsFreeGroup.of c ^ n * u
  have hUout (w : X) (hw : w ∈ starts) : σ U w ∉ forbidden := by
    simpa only [U, map_mul, Perm.mul_apply, map_pow, hσc] using hn w hw
  have hp₀ : p₀ ∈ starts := (hstarts _).mpr (Or.inl rfl)
  have hq₀ : q₀ ∈ starts := (hstarts _).mpr (Or.inr (Or.inl rfl))
  have hr₀ : r₀ ∈ starts := (hstarts _).mpr (Or.inr (Or.inr rfl))
  let P := σ U p₀
  let Q := σ U q₀
  let R := σ U r₀
  have hright (w : X) (hw : w ∈ starts) : ∃ z : ℤ, σ U w = Sum.inr z := by
    obtain ⟨g, hg⟩ := hStartOrbit w hw
    refine isNew (U * g) _ ?_ (fun hm => hUout w hw (Finset.mem_union_left _ hm))
    rw [map_mul, Perm.mul_apply, hg]
  have hPright : ∃ z : ℤ, P = Sum.inr z := hright p₀ hp₀
  have hQright : ∃ z : ℤ, Q = Sum.inr z := hright q₀ hq₀
  have hRright : ∃ z : ℤ, R = Sum.inr z := hright r₀ hr₀

  -- Compose the second generator with a swap supported at the two chosen endpoints.
  let f' (i : IsFreeGroup.Generators F) : Perm X :=
    if i = b then Equiv.swap Q R * f i else f i
  let τ : F →* Perm X := IsFreeGroup.lift f'
  have hτgen (i : IsFreeGroup.Generators F) : τ (IsFreeGroup.of i) = f' i :=
    IsFreeGroup.lift_of f' i
  have hτc : τ (IsFreeGroup.of c) = C := by rw [hτgen]; simp [f', f, hbc.symm]
  have hτb : τ (IsFreeGroup.of b) = Equiv.swap Q R * σ (IsFreeGroup.of b) := by
    rw [hτgen, hσgen]
    simp [f']
  have hτsame (i : IsFreeGroup.Generators F) (w : X)
      (hQ : σ (IsFreeGroup.of i) w ≠ Q) (hR : σ (IsFreeGroup.of i) w ≠ R) :
      τ (IsFreeGroup.of i) w = σ (IsFreeGroup.of i) w := by
    by_cases hi : i = b
    · subst i
      rw [hτb, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hQ hR]
    · rw [hτgen, hσgen]
      simp [f', hi]
  have hτ : AgreesOn ρ τ Sum.inl s := by
    intro i w hw hw'
    rw [hτsame i (Sum.inl w) _ _, hσ i w hw hw']
    · rw [hσ i w hw hw']
      obtain ⟨z, hz⟩ := hQright
      rw [hz]
      exact Sum.inl_ne_inr
    · rw [hσ i w hw hw']
      obtain ⟨z, hz⟩ := hRright
      rw [hz]
      exact Sum.inl_ne_inr
  have hτU (w : X) (hw : w ∈ starts) : τ U w = σ U w := by
    have hpath : AgreesOn σ τ id (used w) := by
      intro i v _ hv'
      have hforbidden : σ (IsFreeGroup.of i) v ∈ forbidden :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hv'⟩)
      exact hτsame i v
        (fun h => hUout q₀ hq₀ (show Q ∈ forbidden by rwa [← h]))
        (fun h => hUout r₀ hr₀ (show R ∈ forbidden by rwa [← h]))
    have hagree : τ u w = σ u w := hused w τ id hpath
    simp only [U, map_mul, Perm.mul_apply, map_pow, hτc, hσc, hagree]
  have hbP : τ (IsFreeGroup.of b) P = P := by
    obtain ⟨z, hz⟩ := hPright
    have hfix : σ (IsFreeGroup.of b) P = P := by
      rw [hz, hσb]
      rfl
    rw [hτb, Perm.mul_apply, hfix, Equiv.swap_apply_of_ne_of_ne]
    · exact Ne.symm (fun h => hq ((σ U).injective h))
    · exact Ne.symm (fun h => hr ((σ U).injective h))
  have hbQ : τ (IsFreeGroup.of b) Q = R := by
    obtain ⟨z, hz⟩ := hQright
    have hfix : σ (IsFreeGroup.of b) Q = Q := by
      rw [hz, hσb]
      rfl
    rw [hτb, Perm.mul_apply, hfix, Equiv.swap_apply_left]

  -- Conjugating the modified generator moves q₀ to r₀ and fixes the base point.
  let a : F := U⁻¹ * IsFreeGroup.of b * U
  have ha (w w' : X)
      (h : τ (IsFreeGroup.of b) (τ U w) = τ U w') : τ a w = w' := by
    simp only [a, map_mul, Perm.mul_apply]
    rw [h, ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]
  have hap : τ a p₀ = p₀ := by
    apply ha
    rw [hτU p₀ hp₀]
    exact hbP
  have haq : τ a q₀ = r₀ := by
    apply ha
    rw [hτU q₀ hq₀, hτU r₀ hr₀]
    exact hbQ
  have hxay : τ (x * a * y) p₀ = p₀ := by
    rw [mul_assoc, map_mul, Perm.mul_apply, map_mul, Perm.mul_apply,
      heval τ hτ y (by simp [words]), haq]
    have hr' : r₀ = τ x⁻¹ p₀ := (heval τ hτ x⁻¹ (by simp [words])).symm
    rw [hr', ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]

  -- The infinite orbit gives an infinite quotient by the stabilizer.
  let _ : MulAction F X := MulAction.compHom X τ
  have hInfiniteFinal : Infinite (MulAction.orbit F p₀) := hinfinite τ hτ hτc
  have hH : H ≤ MulAction.stabilizer F p₀ := by
    rw [← hd, Subgroup.closure_le]
    intro g hg
    change τ g p₀ = p₀
    have hg' : g ∈ words := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg)
    rw [heval τ hτ g hg', (hstab g).mpr _]
    exact hd ▸ Subgroup.subset_closure hg
  let K := Subgroup.closure ((H : Set F) ∪ {a, x * a * y})
  have hK : K ≤ MulAction.stabilizer F p₀ := by
    rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · exact hH hg
    · change g = a ∨ g = x * a * y at hg
      rcases hg with rfl | rfl
      · exact hap
      · exact hxay
  refine ⟨a, ?_⟩
  have : Infinite (F ⧸ MulAction.stabilizer F p₀) :=
    Infinite.of_injective _ (MulAction.orbitEquivQuotientStabilizer F p₀).injective
  apply Subgroup.index_eq_zero_iff_infinite.mp
  apply Subgroup.not_finiteIndex_iff.mp
  intro h
  let _ : K.FiniteIndex := h
  have hstabidx := Subgroup.finiteIndex_of_le hK
  exact (Subgroup.finiteIndex_iff_finite_quotient.mp hstabidx).false

end

end OMA.S_mo_191855

theorem OMA.solution : type_of% @OMA.S_mo_191855.main :=
  OMA.S_mo_191855.solutionAux
