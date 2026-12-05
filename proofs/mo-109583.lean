import OMAStatements.S_mo_109583

open Set Filter Cardinal MeasurableSpace
open scoped Cardinal Filter MeasureTheory

universe u

private abbrev MS {X : Type u} (m : MeasurableSpace X) := {s : Set X // MeasurableSet[m] s}

private lemma pullback_top {X Y : Type u} (m : MeasurableSpace X)
    (hs : ∀ x : X, MeasurableSet[m] {x}) (t : TopologicalSpace Y)
    (e : MS m ≃o MS (@borel Y t)) : ∃ t' : TopologicalSpace X, @borel X t' = m := by
  classical
  let : MeasurableSpace X := m; let : MeasurableSpace Y := @borel Y t
  let z : MS m := ⟨∅, .empty⟩; let z' : MS (@borel Y t) := ⟨∅, .empty⟩
  have ez : e z = z' := e.map_bot' (fun _ => empty_subset _) (fun _ => empty_subset _)
  have hn (x : X) : (e ⟨{x}, hs x⟩).1.Nonempty := by
    by_contra h
    have := congrArg Subtype.val (e.injective (Subtype.ext
      ((not_nonempty_iff_eq_empty.mp h).trans (congrArg Subtype.val ez).symm)))
    simp [z] at this
  choose f hf using hn
  have trace (s : MS m) : f ⁻¹' (e s).1 = s.1 := by
    ext x
    refine ⟨fun hx => ?_, fun hx => e.monotone (show (⟨{x}, hs x⟩ : MS m) ≤ s from singleton_subset_iff.mpr hx) (hf x)⟩
    by_contra h
    let v : MS (@borel Y t) := ⟨(e ⟨{x}, hs x⟩).1 ∩ (e s).1, (e _).2.inter (e s).2⟩
    have ha : e.symm v ≤ ⟨{x}, hs x⟩ := e.symm_apply_le.mpr inter_subset_left
    have hb : e.symm v ≤ s := e.symm_apply_le.mpr inter_subset_right
    have hz : e.symm v ≤ z := fun b hm => (h ((show b = x from ha hm) ▸ hb hm)).elim
    exact (ez ▸ e.symm_apply_le.mp hz) (show f x ∈ v.1 from ⟨hf x, hx⟩)
  refine ⟨t.induced f, ?_⟩
  rw [borel_comap]
  refine le_antisymm (fun s ⟨b, hb, h⟩ => ?_) fun s h => ⟨(e ⟨s, h⟩).1, (e ⟨s, h⟩).2, trace ⟨s, h⟩⟩
  have tb : f ⁻¹' b = (e.symm ⟨b, hb⟩).1 := by simpa using trace (e.symm ⟨b, hb⟩)
  exact h ▸ tb.symm ▸ (e.symm ⟨b, hb⟩).2

private lemma failure : ¬ ∀ (X : Type u) (m : MeasurableSpace X),
    ∃ (Y : Type u) (t : TopologicalSpace Y), Nonempty (MS m ≃o MS (@borel Y t)) := by
  classical
  intro hall
  let I := (𝔠 : Cardinal.{u}).out
  let cyl (i : I) : Set (Set I) := {x | i ∈ x}
  let lang := generateFrom (range cyl)
  let c := Order.succ (max ℵ₀ #(Set (Set I)))
  have hc : c.IsRegular := isRegular_succ (le_max_left _ _)
  let J := c.out
  let F := cocardinal J hc
  have hlt : #(Set (Set I)) < c := (le_max_right _ _).trans_lt (Order.lt_succ _)
  let : CountableInterFilter F :=
    CardinalInterFilter.toCountableInterFilter F ((le_max_left _ _).trans_lt (Order.lt_succ _) : ℵ₀ < c)
  have hne : F.NeBot := by
    simpa [F] using (cocardinal_inf_principal_neBot_iff (α := J) (hreg := hc) (s := univ)).2
      (show c ≤ #(univ : Set J) by simp [J])
  let thick (m : MeasurableSpace (Set I)) : MeasurableSpace (J × Set I) :=
    { MeasurableSet' := fun s => ∃ a, MeasurableSet[m] a ∧ ∀ᶠ j in F, Prod.mk j ⁻¹' s = a
      measurableSet_empty := ⟨∅, .empty, .of_forall fun _ => rfl⟩
      measurableSet_compl := fun s ⟨a, ha, h⟩ => ⟨aᶜ, ha.compl, h.mono fun _ hj => congrArg (·ᶜ) hj⟩
      measurableSet_iUnion := fun s h => by
        choose a ha he using h
        refine ⟨⋃ n, a n, .iUnion ha, (eventually_countable_forall.2 he).mono fun j hj => ?_⟩
        simpa only [preimage_iUnion] using congrArg (fun f : ℕ → Set (Set I) => ⋃ n, f n) (funext hj) }
  have hsing (p : J × Set I) : MeasurableSet[thick lang] {p} :=
    ⟨∅, .empty, (eventually_cocardinal_ne (hreg := hc) p.1).mono fun j hj => by ext x; simp [Prod.ext_iff, hj]⟩
  obtain ⟨Y, t, ⟨e⟩⟩ := hall (J × Set I) (thick lang)
  obtain ⟨t', ht'⟩ := pullback_top _ hsing t e
  let T : TopologicalSpace (Set I) :=
    { IsOpen := fun a => ∃ s : Set (J × Set I), IsOpen s ∧ ∀ᶠ j in F, Prod.mk j ⁻¹' s = a
      isOpen_univ := ⟨univ, isOpen_univ, .of_forall fun _ => rfl⟩
      isOpen_inter := fun _ _ ⟨s, hs, he⟩ ⟨v, hv, hf⟩ =>
        ⟨s ∩ v, hs.inter hv, (he.and hf).mono fun _ h => congrArg₂ (· ∩ ·) h.1 h.2⟩
      isOpen_sUnion := fun S h => by
        choose v hv he using fun a : S => h a.1 a.2
        refine ⟨⋃ a, v a, isOpen_iUnion hv,
          (eventually_cardinal_forall ((mk_set_le S).trans_lt hlt)).2 he |>.mono fun j hj => ?_⟩
        ext x; simp only [mem_preimage, mem_iUnion, mem_sUnion]
        exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, hj a ▸ ha⟩,
          fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, by change x ∈ Prod.mk j ⁻¹' v ⟨a, ha⟩; rw [hj]; exact hx⟩⟩ }
  have hopen (s : Set (J × Set I)) (hs : IsOpen s) : MeasurableSet[thick lang] s :=
    ht' ▸ measurableSet_generateFrom hs
  have heq : @borel _ T = lang := le_antisymm
    (generateFrom_le fun a ⟨s, hs, ha⟩ => by
      obtain ⟨b, hb, he⟩ := hopen s hs
      obtain ⟨j, hj₁, hj₂⟩ := (he.and ha).exists
      exact (hj₁.symm.trans hj₂) ▸ hb)
    (fun a ha => by
      have hle : @borel _ t' ≤ thick (@borel _ T) := generateFrom_le fun s hs => by
        obtain ⟨b, _, he⟩ := hopen s hs
        exact ⟨b, measurableSet_generateFrom (show @IsOpen _ T b from ⟨s, hs, he⟩), he⟩
      obtain ⟨b, hb, he⟩ := hle (Prod.snd ⁻¹' a) (ht' ▸ ⟨a, ha, .of_forall fun _ => rfl⟩)
      obtain ⟨_, h⟩ := he.exists
      exact (show a = b from h) ▸ hb)
  let : MeasurableSpace (Set I) := @borel _ T
  have : BorelSpace (Set I) := ⟨rfl⟩
  have hinj : Function.Injective (fun x : Set I => (⟨closure {x}, heq ▸ isClosed_closure.measurableSet⟩ : MS lang)) :=
    fun x y h => by
      ext i
      exact (inseparable_iff_closure_eq.mpr (congrArg Subtype.val h)).mem_measurableSet_iff
        (by change MeasurableSet[@borel _ T] _; rw [heq]; exact measurableSet_generateFrom (mem_range_self i))
  have hbig := (mk_le_of_injective hinj).trans (cardinal_measurableSet_le_continuum (mk_range_le.trans (by simp [I])))
  simp [I, mk_set, not_le_of_gt (cantor (𝔠 : Cardinal.{u}))] at hbig

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109583.main) := failure
