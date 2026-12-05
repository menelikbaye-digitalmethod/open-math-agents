import OMAStatements.S_mo_356675

/- References:
Taras Banakh, Is each zero-dimensional cometrizable space zero-cometrizable? (2020), https://mathoverflow.net/questions/356675
-/

open Set Filter TopologicalSpace
open OMA.S_mo_356675

namespace OMA.Mo356675

universe u

abbrev Path := ℕ → Bool
abbrev Core := List Bool × ℚ
inductive Space : Type u
  | inl (d : Core)
  | inr (pr : Path × ℝ)

def point (p : Path) (x : ℝ) : Space := Space.inr (p, x)

def bit (b : Bool) : ℕ := if b then 1 else 0

def digit : Option Bool → ℕ
  | none => 2
  | some b => bit b

lemma digit_injective : Function.Injective digit := by
  intro a b h
  cases a <;> cases b <;> simp_all [digit, bit] <;> split at h <;> simp_all

lemma bit_injective : Function.Injective bit := by
  intro a b h
  exact Option.some.inj (digit_injective h)

@[simp] lemma bit_ne_two (b : Bool) : bit b ≠ 2 := by cases b <;> decide

def stream : Space → ℕ → ℕ
  | Space.inl (s, _), k => digit s[k]?
  | Space.inr (p, _), k => bit (p k)

def height : Space → ℝ
  | Space.inl (_, r) => r
  | Space.inr (_, x) => x

def position (x : Space) : (ℕ → ℕ) × ℝ := (stream x, height x)

lemma position_injective : Function.Injective position := by
  rintro (⟨s, r⟩ | ⟨p, x⟩) (⟨t, q⟩ | ⟨w, y⟩) h
  · have hs : s = t := List.ext_getElem? fun k =>
      digit_injective (congrFun (congrArg Prod.fst h) k)
    have hr : r = q := Rat.cast_injective (congrArg Prod.snd h)
    cases hs
    cases hr
    rfl
  · have hn := congrFun (congrArg Prod.fst h) s.length
    change digit s[s.length]? = bit (w s.length) at hn
    simp at hn
    exact (bit_ne_two _ hn.symm).elim
  · have hn := congrFun (congrArg Prod.fst h) t.length
    change bit (p t.length) = digit t[t.length]? at hn
    simp at hn
    exact (bit_ne_two _ hn).elim
  · have hp : p = w := funext fun k => bit_injective (congrFun (congrArg Prod.fst h) k)
    have hx : x = y := congrArg Prod.snd h
    cases hp
    cases hx
    rfl

abbrev weak : TopologicalSpace Space := .induced position inferInstance

lemma weak_metrizable : @MetrizableSpace Space weak := by
  let : TopologicalSpace Space := weak
  exact Topology.IsEmbedding.metrizableSpace ⟨⟨rfl⟩, position_injective⟩

-- The core points compatible with a path share its first n bits.
def branch (p : Path) (n : ℕ) : Set Space :=
  {x | (∀ k, stream x k = 2 ∨ stream x k = bit (p k)) ∧
    (∀ k < n, stream x k = bit (p k))}

lemma branch_mono (p : Path) {n m : ℕ} (h : n ≤ m) : branch p m ⊆ branch p n :=
  fun _ hx => ⟨hx.1, fun k hk => hx.2 k (hk.trans_le h)⟩

@[simp] lemma point_mem_branch (p w : Path) (n : ℕ) (x : ℝ) :
    point w x ∈ branch p n ↔ w = p := by
  constructor
  · intro h
    funext k
    exact bit_injective ((h.1 k).resolve_left (bit_ne_two _))
  · rintro rfl
    exact ⟨fun _ => Or.inr rfl, fun _ _ => rfl⟩

lemma branch_disjoint (p w : Path) (n m k : ℕ) (h : p k ≠ w k) (hkm : k < m) :
    Disjoint (branch p n) (branch w m) := by
  refine Set.disjoint_left.mpr (fun x hx hw => h ?_)
  have he := hw.2 k hkm
  apply bit_injective
  exact ((hx.1 k).resolve_left (fun he' => bit_ne_two _ (he.symm.trans he'))).symm.trans he

def strip (p : Path) (n : ℕ) (I : Set ℝ) : Set Space :=
  branch p n ∩ height ⁻¹' I

@[simp] lemma point_mem_strip (p w : Path) (n : ℕ) (I : Set ℝ) (x : ℝ) :
    point w x ∈ strip p n I ↔ w = p ∧ x ∈ I := by
  simp [strip, point_mem_branch, show height (point w x) = x from rfl]

lemma strip_mono (p : Path) {n m : ℕ} (hn : n ≤ m) {I J : Set ℝ} (hIJ : I ⊆ J) :
    strip p m I ⊆ strip p n J :=
  fun _ h => ⟨branch_mono p hn h.1, hIJ h.2⟩

-- Core points are isolated. A strip meets just one real fiber and its compatible core points.
def basis (A : Path → Set ℝ) : Set (Set Space) :=
  {U | (∃ d : Core, U = {Space.inl d}) ∨
    ∃ (p : Path) (n : ℕ) (a b : ℝ), a ∈ A p ∧ b ∈ A p ∧ U = strip p n (Ico a b)}

abbrev fine (A : Path → Set ℝ) : TopologicalSpace Space := generateFrom (basis A)

lemma singleton_mem_basis (A : Path → Set ℝ) (d : Core) :
    {Space.inl d} ∈ basis A := Or.inl ⟨d, rfl⟩

lemma strip_mem_basis {A : Path → Set ℝ} (p : Path) (n : ℕ) {a b : ℝ}
    (ha : a ∈ A p) (hb : b ∈ A p) : strip p n (Ico a b) ∈ basis A :=
  Or.inr ⟨p, n, a, b, ha, hb, rfl⟩

variable {A : Path → Set ℝ}

lemma basic_cover (hA : ∀ p, Dense (A p)) (x : Space) :
    ∃ U ∈ basis A, x ∈ U := by
  cases x with
  | inl d => exact ⟨_, singleton_mem_basis A d, rfl⟩
  | inr x =>
    obtain ⟨p, r⟩ := x
    obtain ⟨a, ha, -, har⟩ := dense_iff_exists_between.mp (hA p) (r - 1) r (by linarith)
    obtain ⟨b, hb, hrb, -⟩ := dense_iff_exists_between.mp (hA p) r (r + 1) (by linarith)
    exact ⟨_, strip_mem_basis p 0 ha hb, (point_mem_strip ..).mpr ⟨rfl, har.le, hrb⟩⟩

lemma fine_basis (hA : ∀ p, Dense (A p)) :
    @IsTopologicalBasis Space (fine A) (basis A) := by
  let : TopologicalSpace Space := fine A
  refine ⟨?_, ?_, rfl⟩
  · intro U hU V hV x hx
    cases x with
    | inl d => exact ⟨_, singleton_mem_basis A d, rfl, singleton_subset_iff.mpr hx⟩
    | inr x =>
      obtain ⟨p, r⟩ := x
      rcases hU with ⟨d, rfl⟩ | ⟨p₁, n, a, b, ha, hb, rfl⟩
      · exact nomatch (mem_singleton_iff.mp hx.1)
      rcases hV with ⟨d, rfl⟩ | ⟨p₂, m, c, e, hc, he, rfl⟩
      · exact nomatch (mem_singleton_iff.mp hx.2)
      obtain ⟨rfl, har, hrb⟩ := (point_mem_strip ..).mp hx.1
      obtain ⟨rfl, hcr, hre⟩ := (point_mem_strip ..).mp hx.2
      have h₁ : max a c ∈ A p := (max_choice a c).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc)
      have h₂ : min b e ∈ A p := (min_choice b e).elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ he)
      refine ⟨_, strip_mem_basis p (max n m) h₁ h₂, ?_, ?_⟩
      · exact (point_mem_strip ..).mpr ⟨rfl, max_le har hcr, lt_min hrb hre⟩
      · intro y hy
        exact ⟨strip_mono p (le_max_left n m) (I := Ico (max a c) (min b e)) (J := Ico a b)
          (fun _ hz => ⟨(le_max_left a c).trans hz.1, hz.2.trans_le (min_le_left b e)⟩) hy,
          strip_mono p (le_max_right n m) (I := Ico (max a c) (min b e)) (J := Ico c e)
          (fun _ hz => ⟨(le_max_right a c).trans hz.1, hz.2.trans_le (min_le_right b e)⟩) hy⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨U, hU, hx⟩ := basic_cover hA x
    exact mem_sUnion.mpr ⟨U, hU, hx⟩

lemma fine_nhds_contains_strip (hA : ∀ p, Dense (A p)) {p : Path} {x : ℝ}
    {V : Set Space} (hV : V ∈ @nhds Space (fine A) (point p x)) :
    ∃ n a b, a ∈ A p ∧ b ∈ A p ∧ a ≤ x ∧ x < b ∧ strip p n (Ico a b) ⊆ V := by
  let : TopologicalSpace Space := fine A
  obtain ⟨W, hW, hx, hs⟩ := (fine_basis hA).mem_nhds_iff.mp hV
  rcases hW with ⟨d, rfl⟩ | ⟨w, n, a, b, ha, hb, rfl⟩
  · exact nomatch (mem_singleton_iff.mp hx)
  obtain ⟨rfl, hax, hxb⟩ := (point_mem_strip ..).mp hx
  exact ⟨n, a, b, ha, hb, hax, hxb, hs⟩

variable {A : Path → Set ℝ}

lemma endpoints (hA : ∀ p, Dense (A p)) (p : Path) (x ε : ℝ) (hε : 0 < ε) :
    ∃ a b, a ∈ A p ∧ b ∈ A p ∧ x - ε < a ∧ a < x ∧ x < b ∧ b < x + ε := by
  obtain ⟨a, ha, hla, har⟩ := dense_iff_exists_between.mp (hA p) (x - ε) x (by linarith)
  obtain ⟨b, hb, hrb, hbu⟩ := dense_iff_exists_between.mp (hA p) x (x + ε) (by linarith)
  exact ⟨a, b, ha, hb, hla, har, hrb, hbu⟩

lemma fine_le_weak (hA : ∀ p, Dense (A p)) : fine A ≤ weak := by
  let : TopologicalSpace Space := fine A
  apply (continuous_iff_le_induced (f := position)).mp
  refine continuous_prodMk.mpr ⟨continuous_pi (fun k => ?_), ?_⟩
  · apply continuous_discrete_rng.mpr
    intro j
    apply (fine_basis hA).isOpen_iff.mpr
    intro z hz
    cases z with
    | inl d => exact ⟨_, singleton_mem_basis A d, rfl, singleton_subset_iff.mpr hz⟩
    | inr pr =>
      obtain ⟨p, x⟩ := pr
      obtain ⟨a, b, ha, hb, -, hax, hxb, -⟩ := endpoints hA p x 1 zero_lt_one
      refine ⟨_, strip_mem_basis p (k + 1) ha hb,
        (point_mem_strip ..).mpr ⟨rfl, hax.le, hxb⟩, ?_⟩
      intro y hy
      exact (hy.1.2 k (Nat.lt_succ_self k)).trans hz
  · rw [continuous_def]
    intro U hU
    apply (fine_basis hA).isOpen_iff.mpr
    intro z hz
    cases z with
    | inl d => exact ⟨_, singleton_mem_basis A d, rfl, singleton_subset_iff.mpr hz⟩
    | inr pr =>
      obtain ⟨p, x⟩ := pr
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hz
      obtain ⟨a, b, ha, hb, hla, hax, hxb, hbu⟩ := endpoints hA p x ε hε
      refine ⟨_, strip_mem_basis p 0 ha hb, (point_mem_strip ..).mpr ⟨rfl, hax.le, hxb⟩, ?_⟩
      intro y hy
      apply hball
      have ⟨hl, hu⟩ := hy.2
      change dist (height y) x < ε
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

lemma weak_singleton_closed (x : Space) : @IsClosed Space weak {x} := by
  let : TopologicalSpace Space := weak
  let : MetrizableSpace Space := weak_metrizable
  exact isClosed_singleton

lemma fine_strip_closed (hA : ∀ p, Dense (A p)) (p : Path) (n : ℕ)
    {a b : ℝ} (ha : a ∈ A p) (hb : b ∈ A p) :
    @IsClosed Space (fine A) (strip p n (Ico a b)) := by
  let : TopologicalSpace Space := fine A
  apply isOpen_compl_iff.mp
  apply (fine_basis hA).isOpen_iff.mpr
  intro z hz
  cases z with
  | inl d => exact ⟨_, singleton_mem_basis A d, rfl, singleton_subset_iff.mpr hz⟩
  | inr pr =>
    obtain ⟨w, x⟩ := pr
    by_cases hw : w = p
    · subst w
      have hx : ¬ (a ≤ x ∧ x < b) :=
        fun hx => hz ((point_mem_strip ..).mpr ⟨rfl, hx⟩)
      by_cases hxa : x < a
      · obtain ⟨c, hc, -, hcx⟩ := dense_iff_exists_between.mp (hA p) (x - 1) x (by linarith)
        refine ⟨_, strip_mem_basis p n hc ha, (point_mem_strip ..).mpr ⟨rfl, hcx.le, hxa⟩, ?_⟩
        exact fun y hy h => not_lt_of_ge h.2.1 hy.2.2
      · have hbx : b ≤ x := le_of_not_gt (fun h => hx ⟨le_of_not_gt hxa, h⟩)
        obtain ⟨c, hc, hxc, -⟩ := dense_iff_exists_between.mp (hA p) x (x + 1) (by linarith)
        refine ⟨_, strip_mem_basis p n hb hc, (point_mem_strip ..).mpr ⟨rfl, hbx, hxc⟩, ?_⟩
        exact fun y hy h => not_lt_of_ge hy.2.1 h.2.2
    · have hex : ∃ k, p k ≠ w k := by
        by_contra! h
        exact hw (funext h).symm
      obtain ⟨k, hk⟩ := hex
      obtain ⟨c, e, hc, he, -, hcx, hxe, -⟩ := endpoints hA w x 1 zero_lt_one
      refine ⟨_, strip_mem_basis w (k + 1) hc he,
        (point_mem_strip ..).mpr ⟨rfl, hcx.le, hxe⟩, ?_⟩
      exact fun y hy h =>
        Set.disjoint_left.mp (branch_disjoint p w n (k+1) k hk (Nat.lt_succ_self k)) h.1 hy.1

lemma fine_zeroDimensional (hA : ∀ p, Dense (A p)) : @ZeroDimensional Space (fine A) := by
  let : TopologicalSpace Space := fine A
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2)
  intro x U hx hU
  obtain ⟨W, hW, hxW, hWU⟩ := (fine_basis hA).isOpen_iff.mp hU x hx
  refine ⟨W, ?_, hxW, hWU⟩
  refine ⟨?_, (fine_basis hA).isOpen hW⟩
  rcases hW with ⟨d, rfl⟩ | ⟨p, n, a, b, ha, hb, rfl⟩
  · apply isOpen_compl_iff.mp
    exact fine_le_weak hA _ (@IsClosed.isOpen_compl _ weak _ (weak_singleton_closed _))
  · exact fine_strip_closed hA p n ha hb

lemma fine_cometrizable (hA : ∀ p, Dense (A p)) : @Cometrizable Space (fine A) := by
  refine ⟨weak, fine_le_weak hA, weak_metrizable, ?_⟩
  let : TopologicalSpace Space := weak
  let : MetrizableSpace Space := weak_metrizable
  intro x U hU
  obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  exact ⟨V, hV, hVU, by simpa only [hVc.closure_eq] using hVU⟩

lemma point_tendsto_right (hA : ∀ p, Dense (A p)) (p : Path) (x : ℝ) :
    Tendsto (point p) (nhdsWithin x (Ici x)) (@nhds Space (fine A) (point p x)) := by
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨n, a, b, -, -, hax, hxb, hsub⟩ := fine_nhds_contains_strip hA hU
  have hl : Ici x ∈ nhdsWithin x (Ici x) := self_mem_nhdsWithin
  have hu : Iio b ∈ nhdsWithin x (Ici x) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)
  filter_upwards [hl, hu] with y hly huy using
    hsub ((point_mem_strip ..).mpr ⟨rfl, hax.trans hly, huy⟩)

lemma point_tendsto_of_not_mem (hA : ∀ p, Dense (A p)) (p : Path) {x : ℝ}
    (hx : x ∉ A p) : Tendsto (point p) (nhds x) (@nhds Space (fine A) (point p x)) := by
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨n, a, b, ha, -, hax, hxb, hsub⟩ := fine_nhds_contains_strip hA hU
  have hax' : a < x := lt_of_le_of_ne hax (fun h => hx (h ▸ ha))
  filter_upwards [Ioo_mem_nhds hax' hxb] with y hy using
    hsub ((point_mem_strip ..).mpr ⟨rfl, hy.1.le, hy.2⟩)

lemma countable_right_separated {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ b > x, Disjoint (Ioo x b) S) : S.Countable := by
  classical
  have witnesses (x : S) : ∃ q : ℚ, (x : ℝ) < q ∧
      ∀ y ∈ S, (x : ℝ) < y → (q : ℝ) ≤ y := by
    obtain ⟨b, hb, hd⟩ := h x x.property
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
    refine ⟨q, hq, fun y hy hxy => ?_⟩
    by_contra! hyq
    exact Set.disjoint_left.mp hd ⟨hxy, hyq.trans hqb⟩ hy
  let select (x : S) : ℚ := (witnesses x).choose
  have hinj : Function.Injective select := by
    intro x y he
    apply Subtype.ext
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with hxy | hxy | hyx
    · have h₁ := (witnesses x).choose_spec.2 y y.property hxy
      have h₂ := (witnesses y).choose_spec.1
      change (select x : ℝ) ≤ (y : ℝ) at h₁
      change (y : ℝ) < (select y : ℝ) at h₂
      rw [he] at h₁
      exact (not_lt_of_ge h₁ h₂).elim
    · exact hxy
    · have h₁ := (witnesses y).choose_spec.2 x x.property hyx
      have h₂ := (witnesses x).choose_spec.1
      change (select y : ℝ) ≤ (x : ℝ) at h₁
      change (x : ℝ) < (select x : ℝ) at h₂
      rw [← he] at h₁
      exact (not_lt_of_ge h₁ h₂).elim
  exact hinj.countable

lemma countable_not_continuousAt {f : ℝ → ℝ}
    (h : ∀ x, ContinuousWithinAt f (Ici x) x) :
    {x | ¬ ContinuousAt f x}.Countable := by
  let bad (n : ℕ) : Set ℝ := {x | ∀ δ > (0 : ℝ), ∃ y, dist y x < δ ∧
    1 / ((n : ℝ) + 1) ≤ dist (f y) (f x)}
  have hb (n : ℕ) : (bad n).Countable := by
    apply countable_right_separated
    intro x hx
    have hn : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hf⟩ := Metric.continuousWithinAt_iff.mp (h x) _ (half_pos hn)
    refine ⟨x + δ, by linarith, Set.disjoint_left.mpr ?_⟩
    intro y hy hybad
    have hxy : x < y := hy.1
    have hyδ : y < x + δ := hy.2
    let r := min (y - x) (x + δ - y)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    obtain ⟨z, hz, hbad⟩ := hybad r hr
    have hz' : |z - y| < r := by simpa [Real.dist_eq] using hz
    have hzx : x ≤ z := by
      have := (abs_lt.mp hz').1
      have : r ≤ y - x := min_le_left _ _
      linarith
    have hzδ : z < x + δ := by
      have := (abs_lt.mp hz').2
      have : r ≤ x + δ - y := min_le_right _ _
      linarith
    have hfz := hf (show z ∈ Ici x from hzx)
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzx)]; linarith)
    have hfy := hf (show y ∈ Ici x from hxy.le)
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]; linarith)
    have := dist_triangle (f z) (f x) (f y)
    rw [dist_comm (f x) (f y)] at this
    linarith
  apply (Set.countable_iUnion hb).mono
  intro x hx
  have hn := hx
  rw [mem_ofPred_eq, Metric.continuousAt_iff] at hn
  push Not at hn
  obtain ⟨ε, hε, he⟩ := hn
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  intro δ hδ
  obtain ⟨y, hy, hfy⟩ := he δ hδ
  exact ⟨y, hy, hn.le.trans hfy⟩

noncomputable def above (x : ℝ) (n : ℕ) : ℚ :=
  (exists_rat_btwn (show x < x + 1 / ((n : ℝ) + 1) by
    exact lt_add_of_pos_right _ (by positivity))).choose

lemma above_spec (x : ℝ) (n : ℕ) :
    x < (above x n : ℝ) ∧ (above x n : ℝ) < x + 1 / ((n : ℝ) + 1) := by
  exact (exists_rat_btwn (show x < x + 1 / ((n : ℝ) + 1) by
    exact lt_add_of_pos_right _ (by positivity))).choose_spec

noncomputable def approach (p : Path) (x : ℝ) (n : ℕ) : Core :=
  (List.ofFn (fun i : Fin n => p i), above x n)

lemma approach_mem_branch (p : Path) (x : ℝ) {n m : ℕ} (h : n ≤ m) :
    Space.inl (approach p x m) ∈ branch p n := by
  constructor
  · intro k
    change digit (List.ofFn (fun i : Fin m => p i))[k]? = 2 ∨
      digit (List.ofFn (fun i : Fin m => p i))[k]? = bit (p k)
    rw [List.getElem?_ofFn]
    split <;> simp [digit]
  · intro k hk
    change digit (List.ofFn (fun i : Fin m => p i))[k]? = bit (p k)
    simp [hk.trans_le h, digit]

lemma approach_tendsto {A : Path → Set ℝ} (hA : ∀ p, Dense (A p)) (p : Path) (x : ℝ) :
    Tendsto (fun n => Space.inl (approach p x n)) atTop (@nhds Space (fine A) (point p x)) := by
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨n, a, b, -, -, hax, hxb, hsub⟩ := fine_nhds_contains_strip hA hU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hxb)
  apply eventually_atTop.mpr
  refine ⟨max n N, fun m hm => hsub ⟨approach_mem_branch p x ((le_max_left _ _).trans hm), ?_⟩⟩
  have hmN : N ≤ m := (le_max_right _ _).trans hm
  have hr : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.succ_le_succ hmN)
  have hl := (above_spec x m).1
  have hu := (above_spec x m).2
  change a ≤ (above x m : ℝ) ∧ (above x m : ℝ) < b
  exact ⟨hax.trans hl.le, by linarith⟩

abbrev Profile := Core → Core → ℝ

-- Rational comparisons encode all distances on the countable core as one binary path.
noncomputable def encodeProfile (h : Profile) (n : ℕ) : Bool := by
  classical
  exact match @Encodable.decode (Core × Core × ℚ) _ n with
  | some (d, e, q) => decide (h d e < (q : ℝ))
  | none => false

lemma encodeProfile_injective : Function.Injective encodeProfile := by
  intro f g h
  funext d e
  have compare (q : ℚ) : f d e < (q : ℝ) ↔ g d e < (q : ℝ) := by
    classical
    have hk := congrFun h (Encodable.encode (d, e, q))
    simpa [encodeProfile, Encodable.encodek, decide_eq_decide] using hk
  rcases lt_trichotomy (f d e) (g d e) with hfg | he | hgf
  · obtain ⟨q, hq, hqg⟩ := exists_rat_btwn hfg
    exact (not_lt_of_ge hqg.le ((compare q).mp hq)).elim
  · exact he
  · obtain ⟨q, hq, hqf⟩ := exists_rat_btwn hgf
    exact (not_lt_of_ge hqf.le ((compare q).mpr hq)).elim

noncomputable def readProfile (p : Path) : Profile := Function.invFun encodeProfile p

lemma read_encode (h : Profile) : readProfile (encodeProfile h) = h :=
  Function.leftInverse_invFun encodeProfile_injective h

-- A distance to a core point is recovered as a limit along a fixed right-approaching sequence.
noncomputable def limitingProfile (p : Path) (d : Core) (x : ℝ) : ℝ :=
  atTop.limUnder (fun n => readProfile p (approach p x n) d)

def badHeights (p : Path) : Set ℝ :=
  {x | ∃ d : Core, ¬ ContinuousAt (limitingProfile p d) x}

-- On each fiber, interval endpoints avoid all discontinuities of its decoded distance functions if that set is countable.
noncomputable def allowed (p : Path) : Set ℝ := by
  classical
  exact if (badHeights p).Countable then (badHeights p)ᶜ else univ

lemma allowed_dense (p : Path) : Dense (allowed p) := by
  classical
  unfold allowed
  split
  · rename_i hc
    exact hc.dense_compl ℝ
  · exact dense_univ

lemma exists_continuous_fiber [m : MetricSpace Space] (hle : fine allowed ≤ m.toUniformSpace.toTopologicalSpace) :
    ∃ p : Path, Continuous (point p) := by
  let profile : Profile := fun d e => dist (Space.inl d) (Space.inl e)
  let p : Path := encodeProfile profile
  have hid : @Continuous Space Space (fine allowed) m.toUniformSpace.toTopologicalSpace id :=
    continuous_iff_le_induced.mpr (by rwa [induced_id])
  have hcomp (z : Space) :
      Tendsto id (@nhds Space (fine allowed) z) (nhds z) :=
    (@continuous_iff_continuousAt Space Space (fine allowed) _ id).mp hid z
  have htail (w : Path) (x : ℝ) :
      Tendsto (fun n => Space.inl (approach w x n)) atTop (nhds (point w x)) :=
    (hcomp _).comp (approach_tendsto allowed_dense w x)
  have hcoords (d : Core) (x : ℝ) :
      limitingProfile p d x = dist (point p x) (Space.inl d) := by
    unfold limitingProfile
    rw [show readProfile p = profile from read_encode profile]
    have hd : Continuous fun z : Space => dist z (Space.inl d) :=
      continuous_id.dist continuous_const
    exact (hd.continuousAt.tendsto.comp (htail p x)).limUnder_eq
  have hcoords_right (d : Core) (x : ℝ) :
      ContinuousWithinAt (limitingProfile p d) (Ici x) x := by
    have hd : Continuous fun z : Space => dist z (Space.inl d) :=
      continuous_id.dist continuous_const
    rw [show limitingProfile p d = _ from funext (hcoords d)]
    exact hd.continuousAt.tendsto.comp ((hcomp _).comp (point_tendsto_right allowed_dense p x))
  have hcnt : (badHeights p).Countable := by
    have he : badHeights p = ⋃ d : Core, {x | ¬ ContinuousAt (limitingProfile p d) x} := by
      ext x
      simp [badHeights]
    exact he ▸ Set.countable_iUnion (fun d => countable_not_continuousAt (hcoords_right d))
  have hnotbad : badHeights p = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hbad
    have hx : x ∉ allowed p := by
      classical
      simpa [allowed, hcnt] using hbad
    obtain ⟨d, hnd⟩ := hbad
    have hd : Continuous fun z : Space => dist z (Space.inl d) :=
      continuous_id.dist continuous_const
    apply hnd
    rw [show limitingProfile p d = _ from funext (hcoords d)]
    exact hd.continuousAt.tendsto.comp ((hcomp _).comp (point_tendsto_of_not_mem allowed_dense p hx))
  have hcoords_all (d : Core) (x : ℝ) :
      ContinuousAt (fun r : ℝ => dist (point p r) (Space.inl d)) x := by
    rw [← show limitingProfile p d = _ from funext (hcoords d)]
    by_contra h
    have : x ∈ badHeights p := ⟨d, h⟩
    simp [hnotbad] at this
  have hdense : DenseRange Space.inl := by
    intro z
    cases z with
    | inl d => exact subset_closure ⟨d, rfl⟩
    | inr pr =>
      obtain ⟨w, x⟩ := pr
      exact mem_closure_of_tendsto (htail w x)
        (Eventually.of_forall (fun n => ⟨approach w x n, rfl⟩))
  refine ⟨p, continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨d, hd⟩ := hdense.exists_dist_lt (point p x) (show 0 < ε / 3 by positivity)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcoords_all d x) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h := hclose hy
  change dist (dist (point p y) (Space.inl d)) (dist (point p x) (Space.inl d)) < ε / 3 at h
  rw [Real.dist_eq] at h
  have hdist := dist_triangle (point p y) (Space.inl d) (point p x)
  rw [dist_comm (Space.inl d) (point p x)] at hdist
  linarith [le_abs_self (dist (point p y) (Space.inl d) - dist (point p x) (Space.inl d))]

end OMA.Mo356675

open OMA.Mo356675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356675.main) := by
  intro h
  obtain ⟨τ, hle, hmet, B, hb, hB⟩ :=
    @h Space (fine allowed) (fine_zeroDimensional allowed_dense) (fine_cometrizable allowed_dense)
  let : TopologicalSpace Space := τ
  let : MetrizableSpace Space := hmet
  let : MetricSpace Space := metrizableSpaceMetric Space
  obtain ⟨p, hp⟩ := exists_continuous_fiber hle
  have hne : point p 0 ≠ point p 1 := fun h => zero_ne_one (congrArg height h)
  have ho : IsOpen ({point p 1}ᶜ : Set Space) := isClosed_singleton.isOpen_compl
  obtain ⟨W, hW, h0, hsub⟩ := hb.isOpen_iff.mp ho (point p 0) hne
  have hwclopen : IsClopen W := ⟨(hB W hW).2, (hB W hW).1⟩
  have he := (hwclopen.preimage hp).eq_univ ⟨0, h0⟩
  have h1 : (1 : ℝ) ∈ point p ⁻¹' W := he.symm ▸ mem_univ 1
  exact hsub h1 rfl

