import OMAStatements.S_mo_414748

open OMA.S_mo_414748

/-- Some map to a two-point set separates `x` from `y` and only separates points at distance at
least `1`. -/
def OMA.sep414748 {X : Type} (d : X → X → ℝ) (x y : X) : Prop :=
  ∃ g : X → Bool, g x ≠ g y ∧ ∀ u v, g u ≠ g v → 1 ≤ d u v

open Classical in
/-- The lifted metric: half the distance, raised to `1` on the separated pairs. -/
noncomputable def OMA.lift414748 (X : Type) (d : X → X → ℝ) (x y : X) : ℝ :=
  max (d x y / 2) (if OMA.sep414748 d x y then 1 else 0)

theorem OMA.liftGe414748 {X : Type} (d : X → X → ℝ) (x y : X) (h : OMA.sep414748 d x y) :
    1 ≤ OMA.lift414748 X d x y := by
  unfold OMA.lift414748
  rw [if_pos h]
  exact le_max_right _ _

theorem OMA.liftHalf414748 {X : Type} (d : X → X → ℝ) (x y : X) :
    d x y / 2 ≤ OMA.lift414748 X d x y := le_max_left _ _

theorem OMA.liftMetric414748 (X : Type) (d : X → X → ℝ) (hd : IsOneMetric d) :
    IsOneMetric (OMA.lift414748 X d) := by
  obtain ⟨hr, hz, hs, ht⟩ := hd
  have hnn : ∀ x y, 0 ≤ OMA.lift414748 X d x y := fun x y =>
    le_trans (by linarith [(hr x y).1]) (OMA.liftHalf414748 d x y)
  refine ⟨fun x y => ⟨hnn x y, ?_⟩, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y => ?_,
    fun x y z => ?_⟩
  · unfold OMA.lift414748
    refine max_le (by linarith [(hr x y).2]) ?_
    split_ifs <;> norm_num
  · have h1 := OMA.liftHalf414748 d x y
    rw [h] at h1
    exact (hz x y).mp (le_antisymm (by linarith) (hr x y).1)
  · subst h
    have hns : ¬ OMA.sep414748 d x x := fun ⟨g, hg, _⟩ => hg rfl
    unfold OMA.lift414748
    rw [if_neg hns, (hz x x).mpr rfl]
    simp
  · have hsep : OMA.sep414748 d x y ↔ OMA.sep414748 d y x :=
      ⟨fun ⟨g, hg, h⟩ => ⟨g, fun e => hg e.symm, h⟩, fun ⟨g, hg, h⟩ => ⟨g, fun e => hg e.symm, h⟩⟩
    unfold OMA.lift414748
    rw [hs x y]
    by_cases h : OMA.sep414748 d x y
    · rw [if_pos h, if_pos (hsep.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hsep.mpr h'))]
  · have h1 := OMA.liftHalf414748 d x y
    have h2 := OMA.liftHalf414748 d y z
    have h3 := ht x y z
    have hle : OMA.lift414748 X d x z ≤ 1 := by
      unfold OMA.lift414748
      refine max_le (by linarith [(hr x z).2]) ?_
      split_ifs <;> norm_num
    by_cases h : OMA.sep414748 d x z
    · obtain ⟨g, hg, hall⟩ := h
      by_cases hxy : g x = g y
      · have hyz : g y ≠ g z := fun e => hg (hxy.trans e)
        linarith [OMA.liftGe414748 d y z ⟨g, hyz, hall⟩, hnn x y]
      · linarith [OMA.liftGe414748 d x y ⟨g, hxy, hall⟩, hnn y z]
    · have e : OMA.lift414748 X d x z = max (d x z / 2) 0 := by
        unfold OMA.lift414748
        rw [if_neg h]
      rw [e]
      exact max_le (by linarith) (by linarith [hnn x y, hnn y z])

theorem OMA.liftNonexp414748 (X Y : Type) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y)
    (hX : IsOneMetric dX) (hf : Nonexp dX dY f) (x y : X) :
    OMA.lift414748 Y dY (f x) (f y) ≤ OMA.lift414748 X dX x y := by
  have h1 := OMA.liftHalf414748 dX x y
  have h2 := hf x y
  by_cases h : OMA.sep414748 dY (f x) (f y)
  · obtain ⟨g, hg, hall⟩ := h
    have hs : OMA.sep414748 dX x y :=
      ⟨fun u => g (f u), hg, fun u v huv => (hall _ _ huv).trans (hf u v)⟩
    have h3 := OMA.liftGe414748 dX x y hs
    have h4 : OMA.lift414748 Y dY (f x) (f y) ≤ 1 := by
      unfold OMA.lift414748
      refine max_le (by linarith [(hX.1 x y).2]) ?_
      split_ifs <;> norm_num
    linarith
  · have e : OMA.lift414748 Y dY (f x) (f y) = max (dY (f x) (f y) / 2) 0 := by
      unfold OMA.lift414748
      rw [if_neg h]
    rw [e]
    exact max_le (by linarith) (by linarith [(hX.1 x y).1])

/-- The discrete metric on a two-point set. -/
noncomputable def OMA.dB414748 (a b : Bool) : ℝ := if a = b then 0 else 1

/-- Three points on a line, at mutual distances `1/2`, `1/2` and `1`. -/
noncomputable def OMA.dT414748 (a b : Fin 3) : ℝ := |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| / 2

theorem OMA.dBMetric414748 : IsOneMetric OMA.dB414748 := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · cases x <;> cases y <;> simp [OMA.dB414748]
  · cases x <;> cases y <;> simp [OMA.dB414748]
  · cases x <;> cases y <;> simp [OMA.dB414748]
  · cases x <;> cases y <;> cases z <;> simp [OMA.dB414748]

theorem OMA.dTMetric414748 : IsOneMetric OMA.dT414748 := by
  refine ⟨fun x y => ⟨by unfold OMA.dT414748; positivity, ?_⟩, fun x y => ?_, fun x y => ?_,
    fun x y z => ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [OMA.dT414748]
  · fin_cases x <;> fin_cases y <;> norm_num [OMA.dT414748]
  · unfold OMA.dT414748
    rw [abs_sub_comm]
  · unfold OMA.dT414748
    have := abs_sub_le ((x : ℕ) : ℝ) ((y : ℕ) : ℝ) ((z : ℕ) : ℝ)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_414748.main := by
  intro hall
  have h := hall Id (fun X Y f hf => hf) (fun X d => OMA.lift414748 X d)
    (fun X d hd => OMA.liftMetric414748 X d hd)
    (fun X Y dX dY f hX _ hf x y => OMA.liftNonexp414748 X Y dX dY f hX hf x y)
    Bool (Fin 3) OMA.dB414748 OMA.dT414748 (fun b => if b then 2 else 0)
    OMA.dBMetric414748 OMA.dTMetric414748
    (by intro x y; cases x <;> cases y <;> norm_num [OMA.dB414748, OMA.dT414748])
    false true
  have h' : OMA.lift414748 (Fin 3) OMA.dT414748 0 2 = OMA.lift414748 Bool OMA.dB414748 false true := h
  have hR : 1 ≤ OMA.lift414748 Bool OMA.dB414748 false true :=
    OMA.liftGe414748 _ _ _ ⟨id, by simp, fun u v huv => by
      have : u ≠ v := huv
      simp [OMA.dB414748, this]⟩
  have hns : ¬ OMA.sep414748 OMA.dT414748 (0 : Fin 3) 2 := by
    rintro ⟨g, hg, hall'⟩
    by_cases h01 : g 0 = g 1
    · have h12 : g 1 ≠ g 2 := fun e => hg (h01.trans e)
      have := hall' 1 2 h12
      norm_num [OMA.dT414748] at this
    · have := hall' 0 1 h01
      norm_num [OMA.dT414748] at this
  have hL : OMA.lift414748 (Fin 3) OMA.dT414748 0 2 = 1 / 2 := by
    unfold OMA.lift414748
    rw [if_neg hns]
    norm_num [OMA.dT414748]
  rw [hL] at h'
  linarith
