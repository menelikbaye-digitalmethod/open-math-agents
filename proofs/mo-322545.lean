import OMAStatements.S_mo_322545

namespace OMA.X_mo_322545

open OMA.S_mo_322545
open Encodable Denumerable Nat.Partrec Nat.Partrec.Code

abbrev Cantor := ℕ → Bool

local instance : UniformSpace Bool := ⊥

noncomputable local instance : MetricSpace Cantor :=
  PiNat.metricSpaceOfDiscreteUniformity (fun _ => rfl)

theorem twoPow_prim : Primrec (fun n : ℕ => 2 ^ n : ℕ → ℕ) := by
  have step : Primrec₂ (fun (_ : ℕ) (value : ℕ) => 2 * value) :=
    Primrec.nat_double.comp Primrec.snd
  apply (Primrec.nat_rec₁ 1 step).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pow_succ'] using congrArg (2 * ·) ih

theorem bit_prim : Primrec₂ Nat.testBit := by
  have quotient : Primrec₂ (fun n i : ℕ => n / 2 ^ i) :=
    Primrec.nat_div.comp Primrec.fst (twoPow_prim.comp Primrec.snd)
  apply (Primrec.nat_bodd.comp₂ quotient).of_eq
  intro n i
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  cases h : (n / 2 ^ i).bodd <;> simp [Nat.mod_two_of_bodd, h]

theorem close_bit {x y : Cantor} {n s : ℕ} (h : dist x y ≤ 1 / (n + 1 : ℝ))
    (hs : 2 ^ s ≤ n) {i : ℕ} (hi : i ≤ s) : x i = y i := by
  apply PiNat.apply_eq_of_dist_lt _ hi
  change dist x y < (1 / 2 : ℝ) ^ s
  rw [one_div_pow]
  apply h.trans_lt
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast (show 2 ^ s < n + 1 by omega)

theorem name_computes_bits {x : Cantor} {f : ℕ → ℕ} (hf : Computable f)
    (hx : IsName Nat.testBit f x) : Computable x := by
  refine (bit_prim.to_comp.comp (hf.comp twoPow_prim.to_comp) Computable.id).of_eq ?_
  intro i
  exact close_bit (hx (2 ^ i)) le_rfl le_rfl

/-- The stage tests whether one bounded computation predicts its own diagonal bit. -/
def prediction (s : ℕ) : Option ℕ :=
  let (i, t) := Nat.unpair s
  evaln t (ofNat Code i) i

def Bad (s : ℕ) (x : Cantor) : Prop :=
  prediction s = some (bif x (Nat.unpair s).1 then 1 else 0)

instance (s : ℕ) (x : Cantor) : Decidable (Bad s x) := inferInstanceAs (Decidable (_ = _))

def FirstBad (s : ℕ) (x : Cantor) : Prop :=
  Bad s x ∧ ∀ t < s, ¬ Bad t x

theorem first_unique {s t : ℕ} {x : Cantor} (h : FirstBad s x) (h' : FirstBad t x) : s = t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · exact False.elim (h'.2 s hst h.1)
  · exact hst
  · exact False.elim (h.2 t hst h'.1)

theorem first_congr {s : ℕ} {x y : Cantor} (h : ∀ i ≤ s, x i = y i) :
    FirstBad s x ↔ FirstBad s y := by
  have eqBad (t : ℕ) (ht : t ≤ s) : Bad t x ↔ Bad t y := by
    unfold Bad
    rw [h _ ((Nat.unpair_left_le t).trans ht)]
  exact and_congr (eqBad s le_rfl) (forall_congr' fun t =>
    forall_congr' fun ht => not_congr (eqBad t ht.le))

theorem bad_exists {x : Cantor} (hx : Computable x) : ∃ s, Bad s x := by
  let bitNat : Bool → ℕ := fun b => bif b then 1 else 0
  have hb : Computable bitNat := Computable.cond Computable.id (Computable.const 1)
    (Computable.const 0)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp ((hb.comp hx).partrec))
  let i := encode c
  have hm : bitNat (x i) ∈ eval c i := by rw [hc]; exact Part.mem_some _
  obtain ⟨t, ht⟩ := evaln_complete.mp hm
  refine ⟨Nat.pair i t, ?_⟩
  simpa [Bad, prediction, i, bitNat, Option.mem_def] using ht

/-- A binary stream disagreeing with every halting diagonal prediction. -/
noncomputable def avoiding : Cantor := by
  classical
  exact fun i => if 1 ∈ eval (ofNat Code i) i then false else true

theorem avoiding_not_bad (s : ℕ) : ¬ Bad s avoiding := by
  classical
  intro h
  cases hst : Nat.unpair s with
  | mk i t =>
    have h' : (bif avoiding i then 1 else 0) ∈ eval (ofNat Code i) i :=
      evaln_sound (by simpa [Bad, prediction, hst, Option.mem_def] using h)
    by_cases he : 1 ∈ eval (ofNat Code i) i
    · have h₀ : 0 ∈ eval (ofNat Code i) i := by simpa [avoiding, he] using h'
      exact (by decide : (1 : ℕ) ≠ 0) (Part.mem_unique he h₀)
    · simp [avoiding, he] at h'

theorem rational_bad (k : ℕ) : ∃ s, Bad s (Nat.testBit k) :=
  bad_exists (bit_prim.to_comp.comp (Computable.const k) Computable.id)

noncomputable def tag (k : ℕ) : ℕ := Nat.find (rational_bad k)

theorem tag_spec (k : ℕ) : FirstBad (tag k) (Nat.testBit k) :=
  ⟨Nat.find_spec (rational_bad k), fun _ ht => Nat.find_min (rational_bad k) ht⟩

theorem prediction_prim : Primrec prediction := by
  apply (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair Primrec.fst)
    |>.comp Primrec.unpair).of_eq
  intro s
  rfl

theorem tag_computable : Computable tag := by
  apply Computable.find _ rational_bad
  have bit : Primrec (fun a : ℕ × ℕ => a.1.testBit (Nat.unpair a.2).1) :=
    bit_prim.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have digit : Primrec (fun a : ℕ × ℕ => bif a.1.testBit (Nat.unpair a.2).1 then 1 else 0) :=
    Primrec.cond bit (Primrec.const (1 : ℕ)) (Primrec.const (0 : ℕ))
  change ComputablePred (fun p : ℕ × ℕ =>
    prediction p.2 = some (bif p.1.testBit (Nat.unpair p.2).1 then 1 else 0))
  exact ⟨inferInstance, (Primrec.eq.comp
    (prediction_prim.comp Primrec.snd) (Primrec.option_some.comp digit)).decide.to_comp⟩

def witnesses : Set (ℕ × Cantor) := {p | FirstBad p.1 p.2}

abbrev WitnessSpace := ↥witnesses

noncomputable def lifted (k : ℕ) : WitnessSpace := ⟨(tag k, Nat.testBit k), tag_spec k⟩

theorem witnesses_closed : IsClosed witnesses := by
  apply isOpen_compl_iff.mp
  rw [isOpen_prod_iff]
  intro s x hx
  refine ⟨{s}, PiNat.cylinder x (s + 1), isOpen_discrete _, ?_, by simp,
    PiNat.self_mem_cylinder _ _, ?_⟩
  · exact PiNat.isOpen_cylinder _ _ _
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain rfl : t = s := ht
    intro h
    exact hx ((first_congr (fun i hi => hy i (by omega))).mp h)

theorem cantor_complete : CompleteSpace Cantor := by infer_instance

theorem witnesses_complete : CompleteSpace WitnessSpace := by
  let _ : IsClosed witnesses := witnesses_closed
  exact IsClosed.completeSpace_coe

theorem bits_extend (x : Cantor) (n : ℕ) : ∃ k : ℕ, ∀ i < n, k.testBit i = x i := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (fun i => x (i + 1))
    refine ⟨Nat.bit (x 0) k, ?_⟩
    intro i hi
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => simpa [Nat.testBit_bit_succ] using hk i (by omega)

theorem nearby (x : Cantor) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Cantor, y ≠ x ∧ dist y x < ε ∧ ∀ i < N, y i = x i := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let m := max n N
  let y : Cantor := Function.update x m (!(x m))
  have hm (i : ℕ) (hi : i < m) : y i = x i := Function.update_of_ne hi.ne _ _
  refine ⟨y, ?_, ?_, fun i hi => hm i (hi.trans_le (le_max_right _ _))⟩
  · intro h
    have he := congrFun h m
    simp [y] at he
  · exact (PiNat.mem_cylinder_iff_dist_le.mp
      (fun i hi => hm i (hi.trans_le (le_max_left _ _)))).trans_lt hn

theorem cantor_dense : DenseRange (Nat.testBit : ℕ → Cantor) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk⟩ := bits_extend x n
  refine ⟨k, ?_⟩
  rw [dist_comm]
  exact (PiNat.mem_cylinder_iff_dist_le.mp hk).trans_lt hn

theorem witness_dist {s : ℕ} {x : Cantor} {k : ℕ}
    (hx : FirstBad s x) (he : tag k = s) : dist (lifted k) (⟨(s,x), hx⟩ : WitnessSpace) =
      dist (Nat.testBit k) x := by
  change dist (tag k, Nat.testBit k) (s, x) = _
  rw [he, dist_prod_same_left]

theorem witnesses_dense : DenseRange lifted := by
  rw [Metric.denseRange_iff]
  rintro ⟨⟨s,x⟩, hx⟩ ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk⟩ := bits_extend x (max n (s + 1))
  have hs : FirstBad s (Nat.testBit k) :=
    (first_congr (fun i hi => hk i (lt_of_lt_of_le (Nat.lt_succ_of_le hi)
      (le_max_right _ _)))).mpr hx
  have he := first_unique (tag_spec k) hs
  refine ⟨k, ?_⟩
  rw [dist_comm, witness_dist hx he]
  exact (PiNat.mem_cylinder_iff_dist_le.mp
    (fun i hi => hk i (hi.trans_le (le_max_left _ _)))).trans_lt hn

theorem witnesses_perfect (y : WitnessSpace) (ε : ℝ) (hε : 0 < ε) :
    ∃ y' : WitnessSpace, y' ≠ y ∧ dist y' y < ε := by
  obtain ⟨⟨s,x⟩, hx⟩ := y
  obtain ⟨x', hne, hd, hp⟩ := nearby x (s + 1) ε hε
  have hs : FirstBad s x' := (first_congr (fun i hi => hp i (by omega))).mpr hx
  refine ⟨⟨(s,x'), hs⟩, ?_, ?_⟩
  · intro h
    exact hne (congrArg (fun y : WitnessSpace => y.val.2) h)
  · change dist (s,x') (s,x) < ε
    rwa [dist_prod_same_left]

theorem no_homeomorph : IsEmpty (Cantor ≃ₜ WitnessSpace) := by
  refine ⟨fun e => ?_⟩
  have : CompactSpace WitnessSpace := e.compactSpace
  let project : WitnessSpace → Cantor := fun y => y.val.2
  have hproj : Continuous project := continuous_snd.comp continuous_subtype_val
  have hclosed : IsClosed (Set.range project) := (isCompact_range hproj).isClosed
  have hdense : closure (Set.range project) = Set.univ :=
    (cantor_dense.mono (by rintro _ ⟨k, rfl⟩; exact ⟨lifted k, rfl⟩)).closure_eq
  rw [hclosed.closure_eq] at hdense
  have hm : avoiding ∈ Set.range project := by rw [hdense]; trivial
  obtain ⟨⟨⟨s,x⟩, hx⟩, he⟩ := hm
  exact avoiding_not_bad s (he ▸ hx.1)

theorem exists_diff (p : ℕ × ℕ) :
    ∃ n, p.1 = p.2 ∨ p.1.testBit n ≠ p.2.testBit n := by
  by_cases h : p.1 = p.2
  · exact ⟨0, Or.inl h⟩
  · by_contra! hall
    exact h (Nat.eq_of_testBit_eq fun n => (hall n).2)

noncomputable def diffIndex (p : ℕ × ℕ) : ℕ := Nat.find (exists_diff p)

theorem diffIndex_computable : Computable diffIndex := by
  apply Computable.find _ exists_diff
  have equal : PrimrecPred (fun a : (ℕ × ℕ) × ℕ => a.1.1 = a.1.2) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have bit₁ : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.1.testBit a.2) :=
    bit_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have bit₂ : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2.testBit a.2) :=
    bit_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact ⟨inferInstance, (equal.or (Primrec.eq.comp bit₁ bit₂).not).decide.to_comp⟩

theorem diffIndex_eq {i j : ℕ} (h : i ≠ j) :
    diffIndex (i, j) = PiNat.firstDiff (Nat.testBit i) (Nat.testBit j) := by
  have hne : Nat.testBit i ≠ Nat.testBit j := fun e =>
    h (Nat.eq_of_testBit_eq (congrFun e))
  unfold diffIndex
  apply (Nat.find_eq_iff _).2
  refine ⟨Or.inr (PiNat.apply_firstDiff_ne hne), fun n hn => ?_⟩
  simp [h, PiNat.apply_eq_of_lt_firstDiff hn]

noncomputable def cantorDistCode (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = p.2 then (0, 0) else (1, 2 ^ diffIndex p - 1)

theorem computable_if {α β : Type} [Primcodable α] [Primcodable β]
    {P : α → Prop} [DecidablePred P] {a b : α → β}
    (hp : Computable fun x => decide (P x)) (ha : Computable a) (hb : Computable b) :
    Computable fun x => if P x then a x else b x := by
  simpa only [Bool.cond_decide] using Computable.cond hp ha hb

theorem cantorDistCode_comp : Computable cantorDistCode :=
  computable_if Primrec.eq.decide.to_comp (Computable.const (0, 0))
    ((Computable.const 1).pair (Primrec.nat_sub.to_comp.comp
      (twoPow_prim.to_comp.comp diffIndex_computable) (Computable.const 1)))

noncomputable def value (p : ℕ × ℕ) : ℝ := p.1 / (p.2 + 1 : ℝ)

theorem cantorDistCode_eq (i j : ℕ) :
    value (cantorDistCode (i,j)) = dist (Nat.testBit i) (Nat.testBit j) := by
  by_cases h : i = j
  · subst j
    simp [cantorDistCode, value]
  · have hne : Nat.testBit i ≠ Nat.testBit j := fun e =>
      h (Nat.eq_of_testBit_eq (congrFun e))
    have hd : dist (Nat.testBit i) (Nat.testBit j) =
        (1 / 2 : ℝ) ^ PiNat.firstDiff (Nat.testBit i) (Nat.testBit j) :=
      PiNat.dist_eq_of_ne hne
    rw [hd, one_div_pow]
    simp only [cantorDistCode, h, if_false, value, diffIndex_eq h, Nat.cast_one]
    have hz : (2 : ℕ) ^ PiNat.firstDiff (Nat.testBit i) (Nat.testBit j) - 1 + 1 =
        2 ^ PiNat.firstDiff (Nat.testBit i) (Nat.testBit j) :=
      Nat.sub_add_cancel Nat.one_le_two_pow
    exact congrArg (fun d : ℝ => (1 : ℝ) / d) (by exact_mod_cast hz)

theorem cantor_dist_le_one (x y : Cantor) : dist x y ≤ 1 := by
  have h : x ∈ PiNat.cylinder y 0 := by simp
  simpa using PiNat.mem_cylinder_iff_dist_le.mp h

def natGap (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem natGap_comp : Computable₂ natGap :=
  Primrec.nat_add.to_comp.comp Primrec.nat_sub.to_comp Primrec.nat_sub.swap.to_comp

theorem natGap_eq (a b : ℕ) : (natGap a b : ℝ) = dist a b := by
  rw [Nat.dist_eq]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    simp only [natGap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    simp [natGap, Nat.sub_eq_zero_of_le h, Nat.cast_sub h]

theorem one_le_natGap {a b : ℕ} (h : a ≠ b) : 1 ≤ natGap a b := by
  unfold natGap
  omega

noncomputable def witnessDistCode (p : ℕ × ℕ) : ℕ × ℕ :=
  if tag p.1 = tag p.2 then cantorDistCode p else (natGap (tag p.1) (tag p.2), 0)

theorem witnessDistCode_comp : Computable witnessDistCode := by
  have a := tag_computable.comp (Computable.fst : Computable (@Prod.fst ℕ ℕ))
  have b := tag_computable.comp (Computable.snd : Computable (@Prod.snd ℕ ℕ))
  exact computable_if (Primrec.eq.decide.to_comp.comp a b) cantorDistCode_comp
    ((natGap_comp.comp a b).pair (Computable.const 0))

theorem witnessDistCode_eq (i j : ℕ) :
    value (witnessDistCode (i,j)) = dist (lifted i) (lifted j) := by
  change value (witnessDistCode (i,j)) =
    max (dist (tag i) (tag j)) (dist (Nat.testBit i) (Nat.testBit j))
  by_cases h : tag i = tag j
  · simp [witnessDistCode, h, cantorDistCode_eq, dist_nonneg]
  · have hd : dist (Nat.testBit i) (Nat.testBit j) ≤ dist (tag i) (tag j) := by
      rw [← natGap_eq]
      exact (cantor_dist_le_one _ _).trans (by exact_mod_cast one_le_natGap h)
    simp [witnessDistCode, h, max_eq_left hd, value, natGap_eq]

theorem computable_distances_of_exact {X : Type} [MetricSpace X] (q : ℕ → X)
    (d : ℕ × ℕ → ℕ × ℕ) (hd : Computable d)
    (he : ∀ i j, value (d (i,j)) = dist (q i) (q j)) : HasComputableDistances q := by
  refine ⟨fun p => d (p.1, p.2.1), hd.comp
    (Computable.fst.pair (Computable.fst.comp Computable.snd)), ?_⟩
  intro i j k
  change |value (d (i,j)) - dist (q i) (q j)| ≤ _
  rw [he, sub_self, abs_zero]
  positivity

theorem first_bad_of_point {x : Cantor} (hx : ComputablePoint Nat.testBit x) :
    ∃ s, FirstBad s x := by
  obtain ⟨f, hf, hname⟩ := hx
  have h := bad_exists (name_computes_bits hf hname)
  exact ⟨Nat.find h, Nat.find_spec h, fun _ ht => Nat.find_min h ht⟩

theorem precision_mono {n k : ℕ} (h : n ≤ k) :
    1 / (k + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ h

theorem tag_at_precision {x : Cantor} {f : ℕ → ℕ} (h : IsName Nat.testBit f x)
    {s k : ℕ} (hs : FirstBad s x) (hk : 2 ^ s ≤ k) : tag (f k) = s := by
  apply first_unique (tag_spec (f k))
  exact (first_congr (fun _ hi => close_bit (h k) hk hi)).mpr hs

theorem lift_computable_point {s : ℕ} {x : Cantor} (hs : FirstBad s x)
    (hx : ComputablePoint Nat.testBit x) :
    ComputablePoint lifted (⟨(s,x), hs⟩ : WitnessSpace) := by
  obtain ⟨f, hf, hname⟩ := hx
  refine ⟨fun n => f (n + 2 ^ s), hf.comp
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const _)), ?_⟩
  intro n
  have he := tag_at_precision hname hs (show 2 ^ s ≤ n + 2 ^ s by omega)
  rw [witness_dist hs he]
  exact (hname _).trans (precision_mono (Nat.le_add_right n (2 ^ s)))

theorem project_name {y : WitnessSpace} {f : ℕ → ℕ} (h : IsName lifted f y) :
    IsName Nat.testBit f y.val.2 := by
  intro n
  apply le_trans _ (h n)
  change _ ≤ max (dist (tag (f n)) y.val.1) _
  exact le_max_right _ _

noncomputable def onComputable :
    {x // ComputablePoint Nat.testBit x} ≃ {y // ComputablePoint lifted y} where
  toFun x :=
    let s := (first_bad_of_point x.2).choose
    have hs := (first_bad_of_point x.2).choose_spec
    ⟨⟨(s, x.1), hs⟩, lift_computable_point hs x.2⟩
  invFun y := ⟨y.val.val.2, by
    obtain ⟨f, hf, hname⟩ := y.2
    exact ⟨f, hf, project_name hname⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact first_unique (first_bad_of_point (by
        obtain ⟨f, hf, hname⟩ := y.2
        exact ⟨f, hf, project_name hname⟩)).choose_spec y.val.2
    · rfl

/-- Read the final entry of the prefix once its precision certifies its tag. -/
noncomputable def liftStep (p : ℕ × List ℕ) : Option ℕ :=
  let k := p.2.length - 1
  let j := p.2[k]?.getD 0
  if p.1 < p.2.length ∧ 2 ^ tag j ≤ k then some j else none

theorem liftStep_comp : Computable liftStep := by
  have len := (Computable.list_length (α := ℕ)).comp (Computable.snd :
    Computable (@Prod.snd ℕ (List ℕ)))
  have k := Primrec.nat_sub.to_comp.comp len (Computable.const 1)
  have j := Computable.option_getD (Computable.list_getElem?.comp Computable.snd k)
    (Computable.const 0)
  have h₁ := Primrec.nat_lt.decide.to_comp.comp Computable.fst len
  have h₂ := Primrec.nat_le.decide.to_comp.comp (twoPow_prim.to_comp.comp
    (tag_computable.comp j)) k
  apply computable_if _ (Computable.option_some.comp j) (Computable.const none)
  refine (Primrec.and.to_comp.comp h₁ h₂).of_eq ?_
  intro p
  by_cases h : p.1 < p.2.length <;> simp [h]

theorem liftStep_prefix (f : ℕ → ℕ) (n k : ℕ) :
    liftStep (n, (List.range (k + 1)).map f) =
      if n ≤ k ∧ 2 ^ tag (f k) ≤ k then some (f k) else none := by
  simp [liftStep]

theorem lifts_names : Realizes Nat.testBit lifted onComputable := by
  refine ⟨liftStep, liftStep_comp, ?_⟩
  intro x f hf
  let s := (first_bad_of_point x.2).choose
  have hy : FirstBad s x.val := (first_bad_of_point x.2).choose_spec
  change ∃ g, IsName lifted g (⟨(s,x.val), hy⟩ : WitnessSpace) ∧
    ∀ n, g n ∈ Nat.rfindOpt (fun l => liftStep (n, (List.range l).map f))
  have hdom (n : ℕ) : (Nat.rfindOpt (fun l => liftStep (n,(List.range l).map f))).Dom := by
    let k := max n (2 ^ s)
    have he := tag_at_precision hf hy (le_max_right n (2 ^ s))
    refine Nat.rfindOpt_dom.2 ⟨k + 1, f k, ?_⟩
    have htag : 2 ^ tag (f k) ≤ k := by rw [he]; exact le_max_right _ _
    rw [liftStep_prefix, if_pos ⟨le_max_left _ _, htag⟩]
    simp
  let g (n : ℕ) := (Nat.rfindOpt (fun l => liftStep (n,(List.range l).map f))).get (hdom n)
  refine ⟨g, ?_, fun n => Part.get_mem (hdom n)⟩
  intro n
  obtain ⟨l, hl⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom n))
  cases l with
  | zero => simp [liftStep] at hl
  | succ k =>
    rw [liftStep_prefix] at hl
    split at hl
    next h =>
      have hg : f k = g n := by simpa [g] using hl
      have hs := (first_congr (fun _ hi => close_bit (hf k) h.2 hi)).mp (tag_spec (f k))
      rw [← hg, witness_dist hy (first_unique hs hy)]
      exact (hf k).trans (precision_mono h.1)
    next => simp at hl

theorem projects_names : Realizes lifted Nat.testBit onComputable.symm := by
  let read : ℕ × List ℕ → Option ℕ := fun p => p.2[p.1]?
  refine ⟨read, Computable.list_getElem?.comp Computable.snd Computable.fst, ?_⟩
  intro y f hf
  refine ⟨f, project_name hf, fun n => ?_⟩
  have eq (l : ℕ) : read (n,(List.range l).map f) =
      if n < l then some (f n) else none := by
    by_cases h : n < l
    · simp [read, h]
    · simp [read, h]
  refine (Nat.rfindOpt_mono (fun {a m l} h hl => ?_)).2 ⟨n + 1, ?_⟩
  · rw [eq] at hl ⊢
    split at hl
    next hm => rwa [if_pos (hm.trans_le h)]
    next => simp at hl
  · simp [eq]

theorem result : type_of% @OMA.S_mo_322545.main := by
  refine ⟨Cantor, WitnessSpace, inferInstance, inferInstance, Nat.testBit, lifted,
    cantor_complete, witnesses_complete, ?_, witnesses_perfect, cantor_dense, witnesses_dense,
    computable_distances_of_exact _ _ cantorDistCode_comp cantorDistCode_eq,
    computable_distances_of_exact _ _ witnessDistCode_comp witnessDistCode_eq,
    no_homeomorph, onComputable, lifts_names, projects_names⟩
  intro x ε hε
  obtain ⟨x', hne, hd, _⟩ := nearby x 0 ε hε
  exact ⟨x', hne, hd⟩

end OMA.X_mo_322545

theorem OMA.solution : type_of% @OMA.S_mo_322545.main := by
  exact OMA.X_mo_322545.result
