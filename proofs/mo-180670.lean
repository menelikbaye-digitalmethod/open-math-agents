import OMAStatements.S_mo_180670

namespace OMA.P_mo_180670

open Set Filter Topology TopologicalSpace Cardinal

private abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

private lemma unitI_mk_continuum : #UnitI = 𝔠 :=
  Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)

private noncomputable def ratSeq (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) (Nat.unpair n).1 with
  | some q => if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 then (q : ℝ) else 0
  | none => 0

private lemma ratSeq_mem_Icc (n : ℕ) : ratSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [ratSeq]
  cases Encodable.decode (α := ℚ) (Nat.unpair n).1 with
  | none => norm_num
  | some q =>
    dsimp only
    split_ifs with h
    · exact h
    · norm_num

private lemma ratSeq_hits_open {W : Set UnitI} (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ k : ℕ, ∀ j : ℕ, ∃ h : ratSeq (Nat.pair k j) ∈ Set.Icc (0 : ℝ) 1,
      (⟨ratSeq (Nat.pair k j), h⟩ : UnitI) ∈ W := by
  rcases hWne with ⟨w0, hw0⟩
  rw [Metric.isOpen_iff] at hW
  rcases hW w0 hw0 with ⟨ε, hε, hball⟩
  have ha_lt_b : max 0 (w0.1 - ε / 2) < min 1 (w0.1 + ε / 2) := by
    have h0 : (0 : ℝ) ≤ w0.1 := w0.2.1
    have h1 : w0.1 ≤ 1 := w0.2.2
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases exists_rat_btwn ha_lt_b with ⟨q, hq1, hq2⟩
  have hq0 : 0 ≤ (q : ℝ) := le_trans (le_max_left _ _) hq1.le
  have hq1' : (q : ℝ) ≤ 1 := le_trans hq2.le (min_le_left _ _)
  have hqw : (⟨(q : ℝ), ⟨hq0, hq1'⟩⟩ : UnitI) ∈ W := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hlo : w0.1 - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    have hhi : (q : ℝ) < w0.1 + ε / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
    constructor <;> linarith
  refine ⟨Encodable.encode q, fun j => ?_⟩
  have hval : ratSeq (Nat.pair (Encodable.encode q) j) = (q : ℝ) := by
    simp [ratSeq, Nat.unpair_pair, Encodable.encodek, hq0, hq1']
  refine ⟨ratSeq_mem_Icc _, ?_⟩
  simpa [hval] using hqw

private lemma cond_nonempty_and_closed {P : Set UnitI} (hPc : IsClosed P) (hPu : ¬ P.Countable) :
    let Cond : Set UnitI := {x ∈ P | ∀ U : Set UnitI, IsOpen U → x ∈ U → ¬ (P ∩ U).Countable}
    IsClosed Cond ∧ Cond.Nonempty ∧ ∀ x ∈ Cond, ∀ U : Set UnitI, IsOpen U → x ∈ U →
      ∃ y ∈ Cond ∩ U, y ≠ x := by
  intro Cond
  have h_diff_cnt : (P \ Cond).Countable := by
    let B := countableBasis UnitI
    have hBc : B.Countable := countable_countableBasis UnitI
    have hB_is : IsTopologicalBasis B := isBasis_countableBasis UnitI
    let B' := {b ∈ B | (P ∩ b).Countable}
    have hB'c : B'.Countable := hBc.mono (fun _ h => h.1)
    have hsub : P \ Cond ⊆ ⋃ b ∈ B', P ∩ b := by
      intro x ⟨hxP, hxC⟩
      simp only [Cond, mem_ofPred_eq, not_and, not_forall, not_not] at hxC
      rcases hxC hxP with ⟨U, hUo, hxU, hcnt⟩
      rcases hB_is.exists_subset_of_mem_open hxU hUo with ⟨b, hbB, hxb, hbU⟩
      refine mem_biUnion ⟨hbB, hcnt.mono (inter_subset_inter_right P hbU)⟩ ⟨hxP, hxb⟩
    exact (hB'c.biUnion fun _ hb => hb.2).mono hsub
  have hCond_ne : Cond.Nonempty := by
    by_contra h_emp
    rw [not_nonempty_iff_eq_empty] at h_emp
    have hPsub : P ⊆ P \ Cond := fun x hx => ⟨hx, by simp [h_emp]⟩
    exact hPu (h_diff_cnt.mono hPsub)
  have hCond_cl : IsClosed Cond := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxP : x ∈ P
    · simp only [mem_compl_iff, Cond, mem_ofPred_eq, not_and, not_forall, not_not] at hx
      rcases hx hxP with ⟨U, hUo, hxU, hcnt⟩
      refine ⟨U, fun y hyU hyC => ?_, hUo, hxU⟩
      exact hyC.2 U hUo hyU hcnt
    · exact ⟨Pᶜ, fun y hyP hyC => hyP hyC.1, hPc.isOpen_compl, hxP⟩
  have hCond_no_iso : ∀ x ∈ Cond, ∀ U : Set UnitI, IsOpen U → x ∈ U →
      ∃ y ∈ Cond ∩ U, y ≠ x := by
    intro x hxC U hUo hxU
    by_contra h_none
    push Not at h_none
    have hPU_sub : P ∩ U ⊆ insert x (P \ Cond) := by
      intro y ⟨hyP, hyU⟩
      by_cases hyC : y ∈ Cond
      · exact Or.inl (h_none y ⟨hyC, hyU⟩)
      · exact Or.inr ⟨hyP, hyC⟩
    exact hxC.2 U hUo hxU ((h_diff_cnt.insert x).mono hPU_sub)
  exact ⟨hCond_cl, hCond_ne, hCond_no_iso⟩

private lemma continuum_le_cond {P : Set UnitI} (hPc : IsClosed P) (hPu : ¬ P.Countable) :
    let Cond : Set UnitI := {x ∈ P | ∀ U : Set UnitI, IsOpen U → x ∈ U → ¬ (P ∩ U).Countable}
    𝔠 ≤ #Cond := by
  intro Cond
  rcases cond_nonempty_and_closed hPc hPu with ⟨hCond_cl, hCond_ne, hCond_no_iso⟩
  have split_pair : ∀ (a b : ℝ), a < b → (∃ x : UnitI, x ∈ Cond ∧ x.1 ∈ Set.Ioo a b) →
      ∃ (a₀ b₀ a₁ b₁ : ℝ),
        a < a₀ ∧ a₀ < b₀ ∧ b₀ < a₁ ∧ a₁ < b₁ ∧ b₁ < b ∧
        b₀ - a₀ ≤ (b - a) / 3 ∧ b₁ - a₁ ≤ (b - a) / 3 ∧
        (∃ x : UnitI, x ∈ Cond ∧ x.1 ∈ Set.Ioo a₀ b₀) ∧
        (∃ x : UnitI, x ∈ Cond ∧ x.1 ∈ Set.Ioo a₁ b₁) := by
    intro a b hab ⟨x, hxC, hxab⟩
    have hU : IsOpen {z : UnitI | z.1 ∈ Set.Ioo a b} :=
      (isOpen_Ioo.preimage continuous_subtype_val)
    rcases hCond_no_iso x hxC _ hU hxab with ⟨y, ⟨hyC, hyab⟩, hyx⟩
    have hyx' : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
    rcases lt_or_gt_of_ne hyx' with hlt | hlt
    · let u := y.1
      let v := x.1
      have huv : u < v := hlt
      have hua : a < u := hyab.1
      have hvb : v < b := hxab.2
      let r : ℝ := min ((v - u) / 4) (min ((u - a) / 2) (min ((b - v) / 2) ((b - a) / 6)))
      have hr : 0 < r := by
        dsimp only [r]; positivity
      refine ⟨u - r, u + r, v - r, v + r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hr1 : r ≤ (u - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      · linarith
      · have hr1 : r ≤ (v - u) / 4 := min_le_left _ _
        linarith
      · linarith
      · have hr1 : r ≤ (b - v) / 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      · have hr1 : r ≤ (b - a) / 6 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · have hr1 : r ≤ (b - a) / 6 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · exact ⟨y, hyC, by linarith, by linarith⟩
      · exact ⟨x, hxC, by linarith, by linarith⟩
    · let u := x.1
      let v := y.1
      have huv : u < v := hlt
      have hua : a < u := hxab.1
      have hvb : v < b := hyab.2
      let r : ℝ := min ((v - u) / 4) (min ((u - a) / 2) (min ((b - v) / 2) ((b - a) / 6)))
      have hr : 0 < r := by
        dsimp only [r]; positivity
      refine ⟨u - r, u + r, v - r, v + r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hr1 : r ≤ (u - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      · linarith
      · have hr1 : r ≤ (v - u) / 4 := min_le_left _ _
        linarith
      · linarith
      · have hr1 : r ≤ (b - v) / 2 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      · have hr1 : r ≤ (b - a) / 6 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · have hr1 : r ≤ (b - a) / 6 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      · exact ⟨x, hxC, by linarith, by linarith⟩
      · exact ⟨y, hyC, by linarith, by linarith⟩
  let Node := { p : ℝ × ℝ // p.1 < p.2 ∧ ∃ x : UnitI, x ∈ Cond ∧ x.1 ∈ Set.Ioo p.1 p.2 }
  have split_node : ∀ p : Node, ∃ q₀ q₁ : Node,
      q₀.1.2 < q₁.1.1 ∧ p.1.1 < q₀.1.1 ∧ q₀.1.2 < p.1.2 ∧ p.1.1 < q₁.1.1 ∧ q₁.1.2 < p.1.2 := by
    intro p
    rcases split_pair p.1.1 p.1.2 p.2.1 p.2.2 with
      ⟨a₀, b₀, a₁, b₁, h1, h2, h3, h4, h5, _, _, h6, h7⟩
    exact ⟨⟨(a₀, b₀), h2, h6⟩, ⟨(a₁, b₁), h4, h7⟩, h3, h1, by linarith, by linarith, h5⟩
  have hroot : ∃ p : Node, True := by
    rcases hCond_ne with ⟨x0, hx0⟩
    refine ⟨⟨(-1, 2), by norm_num, x0, hx0, ?_⟩, trivial⟩
    have := x0.2
    constructor <;> linarith [this.1, this.2]
  let root : Node := Classical.choose hroot
  let chooseChild : Node → Bool → Node := fun p b =>
    let q₀ := Classical.choose (split_node p)
    let q₁ := Classical.choose (Classical.choose_spec (split_node p))
    if b then q₁ else q₀
  let tree : (n : ℕ) → (Fin n → Bool) → Node :=
    Nat.rec (fun _ => root) fun _ prev s =>
      chooseChild (prev (fun i => s i.castSucc)) (s (Fin.last _))
  let snocBool : ∀ {n : ℕ}, (Fin n → Bool) → Bool → (Fin (n + 1) → Bool) := fun s b =>
    Fin.snoc (α := fun _ => Bool) s b
  have tree_disj : ∀ n (s : Fin n → Bool),
      (tree (n + 1) (snocBool s false)).1.2 < (tree (n + 1) (snocBool s true)).1.1 ∧
      (tree (n + 1) (snocBool s false)).1.1 > (tree n s).1.1 ∧
      (tree (n + 1) (snocBool s false)).1.2 < (tree n s).1.2 ∧
      (tree (n + 1) (snocBool s true)).1.1 > (tree n s).1.1 ∧
      (tree (n + 1) (snocBool s true)).1.2 < (tree n s).1.2 := by
    intro n s
    have hcast_f : (fun i : Fin n => snocBool s false i.castSucc) = s := by
      ext i; simp [snocBool, Fin.snoc_castSucc]
    have hcast_t : (fun i : Fin n => snocBool s true i.castSucc) = s := by
      ext i; simp [snocBool, Fin.snoc_castSucc]
    have hlast_f : snocBool s false (Fin.last n) = false := Fin.snoc_last _ _
    have hlast_t : snocBool s true (Fin.last n) = true := Fin.snoc_last _ _
    dsimp only [tree]
    rw [hcast_f, hcast_t, hlast_f, hlast_t]
    dsimp only [chooseChild]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Classical.choose_spec (Classical.choose_spec (split_node (tree n s)))
  have tree_anti : ∀ (σ : ℕ → Bool) (n : ℕ),
      Set.Icc (tree (n + 1) (fun i => σ i.1)).1.1 (tree (n + 1) (fun i => σ i.1)).1.2 ⊆
      Set.Icc (tree n (fun i => σ i.1)).1.1 (tree n (fun i => σ i.1)).1.2 := by
    intro σ n
    have hsnoc : (fun i : Fin (n + 1) => σ i.1) = snocBool (fun i : Fin n => σ i.1) (σ n) := by
      ext i
      refine Fin.lastCases (by simp [snocBool]) (fun j => by simp [snocBool, Fin.snoc_castSucc]) i
    rw [hsnoc]
    have hd := tree_disj n (fun i : Fin n => σ i.1)
    cases hσ : σ n with
    | false =>
      intro t ht
      exact ⟨le_trans hd.2.1.le ht.1, le_trans ht.2 hd.2.2.1.le⟩
    | true =>
      intro t ht
      exact ⟨le_trans hd.2.2.2.1.le ht.1, le_trans ht.2 hd.2.2.2.2.le⟩
  let Kset : (ℕ → Bool) → ℕ → Set UnitI := fun σ n =>
    Cond ∩ {x : UnitI | x.1 ∈ Set.Icc (tree n (fun i => σ i.1)).1.1 (tree n (fun i => σ i.1)).1.2}
  have hK_mem : ∀ σ : ℕ → Bool, ∃ x : UnitI, x ∈ ⋂ n : ℕ, Kset σ n := by
    intro σ
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n x hx
      exact ⟨hx.1, tree_anti σ n hx.2⟩
    · intro n
      rcases (tree n (fun i => σ i.1)).2.2 with ⟨x, hxC, hxab⟩
      exact ⟨x, hxC, hxab.1.le, hxab.2.le⟩
    · exact (hCond_cl.inter (isClosed_Icc.preimage continuous_subtype_val)).isCompact
    · intro n
      exact hCond_cl.inter (isClosed_Icc.preimage continuous_subtype_val)
  let φ : (ℕ → Bool) → Cond := fun σ =>
    ⟨Classical.choose (hK_mem σ), (mem_iInter.mp (Classical.choose_spec (hK_mem σ)) 0).1⟩
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ heq
    by_contra hne
    have hex : ∃ n : ℕ, σ₁ n ≠ σ₂ n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let k := Nat.find hex
    have hk_ne : σ₁ k ≠ σ₂ k := Nat.find_spec hex
    have hk_eq : ∀ j < k, σ₁ j = σ₂ j := fun j hj => not_not.mp (Nat.find_min hex hj)
    have hpre : (fun i : Fin k => σ₁ i.1) = (fun i : Fin k => σ₂ i.1) := by
      ext i; exact hk_eq i.1 i.2
    have h1 := (mem_iInter.mp (Classical.choose_spec (hK_mem σ₁)) (k + 1)).2
    have h2 := (mem_iInter.mp (Classical.choose_spec (hK_mem σ₂)) (k + 1)).2
    dsimp only [Kset, mem_inter_iff, mem_ofPred_eq] at h1 h2
    have hx_eq : (Classical.choose (hK_mem σ₁)).1 = (Classical.choose (hK_mem σ₂)).1 :=
      congrArg (fun p : Cond => p.1.1) heq
    have hsnoc₁ : (fun i : Fin (k + 1) => σ₁ i.1) =
        snocBool (fun i : Fin k => σ₁ i.1) (σ₁ k) := by
      ext i; refine Fin.lastCases (by simp [snocBool]) (fun j => by simp [snocBool, Fin.snoc_castSucc]) i
    have hsnoc₂ : (fun i : Fin (k + 1) => σ₂ i.1) =
        snocBool (fun i : Fin k => σ₂ i.1) (σ₂ k) := by
      ext i; refine Fin.lastCases (by simp [snocBool]) (fun j => by simp [snocBool, Fin.snoc_castSucc]) i
    rw [hsnoc₁] at h1
    rw [hsnoc₂, ← hpre] at h2
    have hd := tree_disj k (fun i : Fin k => σ₁ i.1)
    rcases Bool.dichotomy (σ₁ k) with hσ1 | hσ1 <;> rcases Bool.dichotomy (σ₂ k) with hσ2 | hσ2
    · exact hk_ne (hσ1.trans hσ2.symm)
    · rw [hσ1] at h1; rw [hσ2] at h2; rw [hx_eq] at h1
      linarith [h1.2, h2.1, hd.1]
    · rw [hσ1] at h1; rw [hσ2] at h2; rw [hx_eq] at h1
      linarith [h1.1, h2.2, hd.1]
    · exact hk_ne (hσ1.trans hσ2.symm)
  calc
    𝔠 = (2 : Cardinal) ^ ℵ₀ := by rw [Cardinal.two_power_aleph0]
    _ = #(ℕ → Bool) := by simp
    _ ≤ #Cond := Cardinal.mk_le_of_injective hφ_inj

private lemma exists_oscillating_at_pt {P : Set UnitI} (_hP_cl : IsClosed P)
    (x : UnitI) (hxC : ∀ U : Set UnitI, IsOpen U → x ∈ U → ¬ (P ∩ U).Countable) :
    ∃ g : UnitI → UnitI,
      Continuous (fun y : {y : UnitI // y ≠ x} => g y.1) ∧
      ∀ (U W : Set UnitI), IsOpen U → x ∈ U → IsOpen W → W.Nonempty →
        ∃ x' ∈ P ∩ U, x' ≠ x ∧ g x' ∈ W := by
  have hside : (∀ n : ℕ, ∃ y ∈ P, x.1 < y.1 ∧ y.1 < x.1 + 1 / (n + 1 : ℝ)) ∨
      (∀ n : ℕ, ∃ y ∈ P, x.1 - 1 / (n + 1 : ℝ) < y.1 ∧ y.1 < x.1) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    let U : Set UnitI := {y : UnitI | y.1 ∈ Set.Ioo (x.1 - 1 / (n₂ + 1 : ℝ)) (x.1 + 1 / (n₁ + 1 : ℝ))}
    have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hxU : x ∈ U := by
      simp only [U, mem_ofPred_eq, mem_Ioo]
      constructor <;> linarith [show (0 : ℝ) < 1 / (n₂ + 1 : ℝ) by positivity,
        show (0 : ℝ) < 1 / (n₁ + 1 : ℝ) by positivity]
    have hsub : P ∩ U ⊆ {x} := by
      intro y ⟨hyP, hyU⟩
      rcases lt_trichotomy y.1 x.1 with hlt | heq | hgt
      · exfalso; linarith [hn₂ y hyP hyU.1, hlt]
      · exact Subtype.ext heq
      · exfalso; linarith [hn₁ y hyP hgt, hyU.2]
    exact hxC U hUo hxU ((Set.countable_singleton x).mono hsub)
  have hdir : ∃ dir : ℝ, (dir = 1 ∨ dir = -1) ∧
      ∀ n : ℕ, ∃ y ∈ P, 0 < dir * (y.1 - x.1) ∧ dir * (y.1 - x.1) < 1 / (n + 1 : ℝ) := by
    rcases hside with hR | hL
    · refine ⟨1, Or.inl rfl, fun n => ?_⟩
      rcases hR n with ⟨y, hyP, hy1, hy2⟩
      exact ⟨y, hyP, by linarith, by linarith⟩
    · refine ⟨-1, Or.inr rfl, fun n => ?_⟩
      rcases hL n with ⟨y, hyP, hy1, hy2⟩
      exact ⟨y, hyP, by linarith, by linarith⟩
  rcases hdir with ⟨dir, hdir_sign, hacc⟩
  have hstep : ∀ (n : ℕ) (b : ℝ), 0 < b →
      ∃ y ∈ P, 0 < dir * (y.1 - x.1) ∧ dir * (y.1 - x.1) < min b (1 / (n + 1 : ℝ)) := by
    intro n b hb
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hb
    rcases hacc (max n M) with ⟨y, hyP, hy1, hy2⟩
    refine ⟨y, hyP, hy1, lt_min ?_ ?_⟩
    · have hle : (1 : ℝ) / ((max n M : ℕ) + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by
        gcongr; exact_mod_cast le_max_right n M
      linarith
    · have hle : (1 : ℝ) / ((max n M : ℕ) + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
        gcongr; exact_mod_cast le_max_left n M
      linarith
  let y : ℕ → { y : UnitI // y ∈ P ∧ 0 < dir * (y.1 - x.1) } :=
    Nat.rec
      (let h0 := hacc 0
       ⟨Classical.choose h0, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2.1⟩)
      (fun n prev =>
       let hnext := hstep (n + 1) (dir * (prev.1.1 - x.1)) prev.2.2
       ⟨Classical.choose hnext, (Classical.choose_spec hnext).1, (Classical.choose_spec hnext).2.1⟩)
  let z : ℕ → ℝ := fun n => dir * ((y n).1.1 - x.1)
  have hz_pos : ∀ n, 0 < z n := fun n => (y n).2.2
  have hz_dec : ∀ n, z (n + 1) < z n := by
    intro n
    dsimp only [z, y]
    have hsp := Classical.choose_spec (hstep (n + 1) (dir * ((y n).1.1 - x.1)) (y n).2.2)
    exact lt_of_lt_of_le hsp.2.2 (min_le_left _ _)
  have hz_bd : ∀ n, z n < 1 / (n + 1 : ℝ) := by
    intro n
    cases n with
    | zero =>
      dsimp only [z, y]
      simpa using (Classical.choose_spec (hacc 0)).2.2
    | succ k =>
      dsimp only [z, y]
      have hsp := Classical.choose_spec (hstep (k + 1) (dir * ((y k).1.1 - x.1)) (y k).2.2)
      exact lt_of_lt_of_le hsp.2.2 (min_le_right _ _)
  have hz_antitone : Antitone z := antitone_nat_of_succ_le (fun n => (hz_dec n).le)
  let δ : ℕ → ℝ := fun n =>
    min (z n - z (n + 1)) (if hn : n = 0 then 1 else z (n - 1) - z n) / 3
  have hδ_pos : ∀ n, 0 < δ n := by
    intro n
    dsimp only [δ]
    have h1 : 0 < z n - z (n + 1) := sub_pos.mpr (hz_dec n)
    have h2 : 0 < if hn : n = 0 then (1 : ℝ) else z (n - 1) - z n := by
      split_ifs with hn
      · norm_num
      · have hm : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
        have hlt := hz_dec (n - 1)
        rw [hm] at hlt
        exact sub_pos.mpr hlt
    positivity
  have hδ_le_right : ∀ n, δ n ≤ (z n - z (n + 1)) / 3 := fun n => by
    dsimp only [δ]; gcongr; exact min_le_left _ _
  have hδ_le_left : ∀ n, δ (n + 1) ≤ (z n - z (n + 1)) / 3 := fun n => by
    dsimp only [δ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    gcongr; exact min_le_right _ _
  have h_gap : ∀ n, z (n + 1) + δ (n + 1) < z n - δ n := by
    intro n
    have h1 := hδ_le_right n
    have h2 := hδ_le_left n
    have h3 : z (n + 1) < z n := hz_dec n
    linarith
  have h_upper_antitone : Antitone (fun n => z n + δ n) :=
    antitone_nat_of_succ_le fun n => by linarith [h_gap n, hδ_pos n]
  have h_disj : ∀ m n, m < n → z n + δ n < z m - δ m := by
    intro m n hmn
    have hle : m + 1 ≤ n := hmn
    calc
      z n + δ n ≤ z (m + 1) + δ (m + 1) := h_upper_antitone hle
      _ < z m - δ m := h_gap m
  let tent : ℕ → ℝ → ℝ := fun n t => max 0 (1 - |t - z n| / δ n)
  have htent_cont : ∀ n, Continuous (tent n) := fun n => by
    dsimp only [tent]; fun_prop
  have htent_nonneg : ∀ n t, 0 ≤ tent n t := fun n t => le_max_left _ _
  have htent_le_one : ∀ n t, tent n t ≤ 1 := by
    intro n t
    dsimp only [tent]
    refine max_le (by norm_num) ?_
    have : 0 ≤ |t - z n| / δ n := div_nonneg (abs_nonneg _) (hδ_pos n).le
    linarith
  have htent_self : ∀ n, tent n (z n) = 1 := by
    intro n; simp [tent]
  have htent_supp : ∀ n t, tent n t ≠ 0 → |t - z n| < δ n := by
    intro n t ht
    by_contra hle
    push Not at hle
    apply ht
    dsimp only [tent]
    refine max_eq_left ?_
    have h1 : 1 ≤ |t - z n| / δ n := (one_le_div (hδ_pos n)).mpr hle
    linarith
  have h_at_most_one : ∀ t m n, m ≠ n → tent m t = 0 ∨ tent n t = 0 := by
    intro t m n hne
    by_contra hboth
    push Not at hboth
    have hm := htent_supp m t hboth.1
    have hn := htent_supp n t hboth.2
    rw [abs_lt] at hm hn
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h_disj m n hlt]
    · linarith [h_disj n m hlt]
  let h : ℝ → ℝ := fun t => ∑' n : ℕ, ratSeq n * tent n t
  have h_finite_at : ∀ t : ℝ, t ≠ 0 →
      ∃ N : ℕ, ∀ s ∈ Metric.ball t (|t| / 2), ∀ n ≥ N, tent n s = 0 := by
    intro t ht
    have hhalf : 0 < |t| / 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < (|t| / 2) / 2)
    have hzn_lt : z N + δ N < |t| / 2 := by
      have h1 : z N < 1 / (N + 1 : ℝ) := hz_bd N
      have h2 : δ N ≤ z N / 3 := by
        have := hδ_le_right N
        have := hz_pos (N + 1)
        linarith
      linarith
    refine ⟨N, fun s hs n hn => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hzn_le : z n + δ n ≤ z N + δ N := h_upper_antitone hn
    by_contra hne
    have hsupp := htent_supp n s hne
    rw [abs_lt] at hsupp
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have habs : |t| = -t := abs_of_neg ht_neg
      have hs_neg : s < 0 := by linarith
      have hzn0 : 0 < z n - δ n := by
        have := hδ_le_right n
        have := hz_pos (n + 1)
        linarith
      linarith
    · have habs : |t| = t := abs_of_pos ht_pos
      linarith
  have hh_mem_Icc : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    by_cases hex : ∃ n : ℕ, tent n t ≠ 0
    · rcases hex with ⟨n, hn⟩
      have heq : h t = ratSeq n * tent n t := by
        refine tsum_eq_single n fun m hm => ?_
        rcases h_at_most_one t m n hm with hm0 | hn0
        · simp [hm0]
        · exact absurd hn0 hn
      rw [heq]
      have hq := ratSeq_mem_Icc n
      constructor
      · exact mul_nonneg hq.1 (htent_nonneg n t)
      · exact mul_le_one₀ hq.2 (htent_nonneg n t) (htent_le_one n t)
    · push Not at hex
      have heq : h t = 0 := by simp [h, hex]
      rw [heq]; norm_num
  have hh_cont : ∀ t : ℝ, t ≠ 0 → ContinuousAt h t := by
    intro t ht
    rcases h_finite_at t ht with ⟨N, hN⟩
    have h_ev : h =ᶠ[𝓝 t] (fun s => ∑ n ∈ Finset.range N, ratSeq n * tent n s) := by
      filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < |t| / 2)] with s hs
      dsimp only [h]
      exact tsum_eq_sum fun n hn => by
        have hn' : n ≥ N := by simpa [Finset.mem_range] using hn
        simp [hN s hs n hn']
    rw [continuousAt_congr h_ev]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (htent_cont n)).continuousAt
  let g : UnitI → UnitI := fun u => ⟨h (dir * (u.1 - x.1)), hh_mem_Icc _⟩
  refine ⟨g, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro u
    have hu_ne : dir * (u.1.1 - x.1) ≠ 0 := by
      have hux : u.1.1 ≠ x.1 := fun heq => u.2 (Subtype.ext heq)
      have hdir0 : dir ≠ 0 := by rcases hdir_sign with rfl | rfl <;> norm_num
      exact mul_ne_zero hdir0 (sub_ne_zero.mpr hux)
    have hcont : Continuous (fun v : {y : UnitI // y ≠ x} => dir * (v.1.1 - x.1)) := by
      fun_prop
    exact ContinuousAt.comp (g := h) (f := fun v : {y : UnitI // y ≠ x} => dir * (v.1.1 - x.1))
      (hh_cont _ hu_ne) hcont.continuousAt
  · intro U W hUo hxU hWo hWne
    rw [Metric.isOpen_iff] at hUo
    rcases hUo x hxU with ⟨ε, hε, hball⟩
    rcases ratSeq_hits_open hWo hWne with ⟨k, hk⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    let n := Nat.pair k M
    have hn_ge : M ≤ n := Nat.right_le_pair k M
    have hzn_lt : z n < ε := by
      have h1 : z n < 1 / (n + 1 : ℝ) := hz_bd n
      have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) := by
        gcongr
      linarith
    have hyn_mem : (y n).1 ∈ P ∩ U := by
      refine ⟨(y n).2.1, hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hdir_abs : |dir| = 1 := by rcases hdir_sign with rfl | rfl <;> norm_num
      have hz_abs : |(y n).1.1 - x.1| = z n := by
        calc
          |(y n).1.1 - x.1| = |dir| * |(y n).1.1 - x.1| := by rw [hdir_abs, one_mul]
          _ = |dir * ((y n).1.1 - x.1)| := (abs_mul _ _).symm
          _ = z n := abs_of_pos (hz_pos n)
      rwa [hz_abs]
    have hyn_ne : (y n).1 ≠ x := by
      intro heq
      have hz0 := hz_pos n
      simp only [z, heq, sub_self, mul_zero] at hz0
      linarith
    rcases hk M with ⟨_, hW⟩
    have hg_eq : g (y n).1 = ⟨ratSeq n, ratSeq_mem_Icc n⟩ := by
      apply Subtype.ext
      change h (z n) = ratSeq n
      have heq : h (z n) = ratSeq n * tent n (z n) := by
        refine tsum_eq_single n fun m hm => ?_
        rcases h_at_most_one (z n) m n hm with hm0 | hn0
        · simp [hm0]
        · exfalso; rw [htent_self] at hn0; norm_num at hn0
      rw [heq, htent_self, mul_one]
    refine ⟨(y n).1, hyn_mem, hyn_ne, ?_⟩
    simpa [hg_eq, n] using hW

private lemma exists_oscillating_family :
    ∃ f : UnitI → UnitI → UnitI,
      (∀ x, Continuous fun y : {y : UnitI // y ≠ x} => f x y.1) ∧
      (∀ P : Set UnitI, IsClosed P → ¬ P.Countable →
        ∃ x ∈ P, ∀ (U W : Set UnitI),
          IsOpen U → x ∈ U → IsOpen W → W.Nonempty →
          ∃ x' ∈ P ∩ U, x' ≠ x ∧ f x x' ∈ W) := by
  let PClass := { P : Set UnitI // IsClosed P ∧ ¬ P.Countable }
  have hPClass_le : #PClass ≤ 𝔠 := by
    let B := countableBasis UnitI
    have hBc : B.Countable := countable_countableBasis UnitI
    have hB_is : IsTopologicalBasis B := isBasis_countableBasis UnitI
    let Φ : PClass → Set B := fun P => { b : B | (b.1 : Set UnitI) ⊆ (P.1 : Set UnitI)ᶜ }
    have hΦ_inj : Function.Injective Φ := by
      intro P₁ P₂ heq
      apply Subtype.ext
      rw [← compl_inj_iff]
      have h_eq_sUnion : ∀ P : PClass, (P.1 : Set UnitI)ᶜ = ⋃ b ∈ Φ P, (b.1 : Set UnitI) := by
        intro P
        apply Subset.antisymm
        · intro x hx
          rcases hB_is.exists_subset_of_mem_open hx P.2.1.isOpen_compl with ⟨b, hbB, hxb, hbsub⟩
          exact mem_iUnion₂.mpr ⟨(⟨b, hbB⟩ : B), hbsub, hxb⟩
        · intro x hx
          rcases mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩
          exact hb hxb
      rw [h_eq_sUnion P₁, h_eq_sUnion P₂, heq]
    calc
      #PClass ≤ #(Set B) := Cardinal.mk_le_of_injective hΦ_inj
      _ = (2 : Cardinal) ^ #B := Cardinal.mk_set
      _ ≤ (2 : Cardinal) ^ ℵ₀ :=
          Cardinal.power_le_power_left (by norm_num) (Cardinal.le_aleph0_iff_set_countable.mpr hBc)
      _ = 𝔠 := Cardinal.two_power_aleph0
  let αType := (𝔠 : Cardinal.{0}).ord.ToType
  have hα_mk : #αType = 𝔠 := Cardinal.mk_ord_toType 𝔠
  have hP_ne : Nonempty PClass :=
    ⟨⟨Set.univ, isClosed_univ, fun hc =>
      absurd (Cardinal.le_aleph0_iff_set_countable.mpr hc)
        (by rw [Cardinal.mk_univ, unitI_mk_continuum]; exact not_le_of_gt Cardinal.aleph0_lt_continuum)⟩⟩
  have hsurj : ∃ enumP : αType → PClass, Function.Surjective enumP := by
    have hle : Cardinal.lift.{0, 0} #PClass ≤ Cardinal.lift.{0, 0} #αType := by
      simpa using hPClass_le.trans_eq hα_mk.symm
    obtain ⟨g⟩ := Cardinal.lift_mk_le.mp hle
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  rcases hsurj with ⟨enumP, henumP⟩
  let CondOf : PClass → Set UnitI := fun P =>
    { x ∈ P.1 | ∀ U : Set UnitI, IsOpen U → x ∈ U → ¬ (P.1 ∩ U).Countable }
  have hCond_mk : ∀ P : PClass, 𝔠 ≤ #(CondOf P) := fun P => continuum_le_cond P.2.1 P.2.2
  let chooseStep : ∀ (α : αType) (frec : ∀ β < α, UnitI),
      { x : UnitI // x ∈ CondOf (enumP α) ∧
        x ∉ Set.range (fun β : { β : αType // β < α } => frec β.1 β.2) } := fun α frec =>
    let used : Set UnitI := Set.range (fun β : { β : αType // β < α } => frec β.1 β.2)
    have hused_lt : #used < 𝔠 := by
      have h1 : #used ≤ #{ β : αType // β < α } := Cardinal.mk_range_le
      have h2 : #{ β : αType // β < α } < #αType := Cardinal.mk_Iio_lt α (by simp [αType])
      exact (h1.trans_lt h2).trans_eq hα_mk
    have hne : (CondOf (enumP α) \ used).Nonempty := by
      by_contra h_emp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_emp
      have hle : #(CondOf (enumP α)) ≤ #used := Cardinal.mk_le_mk_of_subset h_emp
      exact absurd ((hCond_mk (enumP α)).trans hle) hused_lt.not_ge
    ⟨Classical.choose hne, Classical.choose_spec hne⟩
  let chooseX : αType → UnitI := WellFoundedLT.fix fun α frec => (chooseStep α frec).1
  have hchooseX_mem : ∀ α : αType, chooseX α ∈ CondOf (enumP α) := by
    intro α
    rw [show chooseX α = (chooseStep α (fun β _ => chooseX β)).1 from
      WellFoundedLT.fix_eq (fun α frec => (chooseStep α frec).1) α]
    exact (chooseStep α (fun β _ => chooseX β)).2.1
  have hchooseX_not_prev : ∀ α β : αType, β < α → chooseX α ≠ chooseX β := by
    intro α β hβα
    rw [show chooseX α = (chooseStep α (fun γ _ => chooseX γ)).1 from
      WellFoundedLT.fix_eq (fun α frec => (chooseStep α frec).1) α]
    have hnot := (chooseStep α (fun γ _ => chooseX γ)).2.2
    exact fun h => hnot ⟨⟨β, hβα⟩, h.symm⟩
  have hchooseX_inj : Function.Injective chooseX := by
    intro α₁ α₂ heq
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact absurd heq.symm (hchooseX_not_prev α₂ α₁ hlt)
    · rfl
    · exact absurd heq (hchooseX_not_prev α₁ α₂ hgt)
  have h_each_α : ∀ α : αType, ∃ g : UnitI → UnitI,
      Continuous (fun y : {y : UnitI // y ≠ chooseX α} => g y.1) ∧
      ∀ (U W : Set UnitI), IsOpen U → chooseX α ∈ U → IsOpen W → W.Nonempty →
        ∃ x' ∈ (enumP α).1 ∩ U, x' ≠ chooseX α ∧ g x' ∈ W := fun α =>
    exists_oscillating_at_pt (enumP α).2.1 (chooseX α) (hchooseX_mem α).2
  classical
  let f : UnitI → UnitI → UnitI := fun x =>
    if h : ∃ α : αType, chooseX α = x then
      Classical.choose (h_each_α (Classical.choose h))
    else
      fun _ => ⟨0, by norm_num, by norm_num⟩
  refine ⟨f, fun x => ?_, fun P hPc hPu => ?_⟩
  · dsimp only [f]
    split_ifs with h
    · have hα_eq : chooseX (Classical.choose h) = x := Classical.choose_spec h
      have hcont := (Classical.choose_spec (h_each_α (Classical.choose h))).1
      exact hcont.comp (Continuous.subtype_mk continuous_subtype_val fun y => by
        rw [hα_eq]; exact y.2)
    · exact continuous_const
  · rcases henumP ⟨P, hPc, hPu⟩ with ⟨α, hα⟩
    have hex : ∃ β : αType, chooseX β = chooseX α := ⟨α, rfl⟩
    have hβ_eq : Classical.choose hex = α := hchooseX_inj (Classical.choose_spec hex)
    have hxP : chooseX α ∈ P := by
      have hmem := (hchooseX_mem α).1
      rwa [hα] at hmem
    refine ⟨chooseX α, hxP, fun U W hUo hxU hWo hWne => ?_⟩
    have hf_eq : f (chooseX α) = Classical.choose (h_each_α (Classical.choose hex)) := by
      simp [f, hex]
    rw [hf_eq, hβ_eq]
    have hsp := (Classical.choose_spec (h_each_α α)).2 U W hUo hxU hWo hWne
    simpa [hα] using hsp

private structure ResPt where
  x : UnitI
  y : UnitI

private def resOpen (f : UnitI → UnitI → UnitI) (x₀ : UnitI) (U W : Set UnitI) : Set ResPt :=
  { p | (p.x = x₀ ∧ x₀ ∈ U ∧ p.y ∈ W) ∨ (p.x ∈ U ∧ p.x ≠ x₀ ∧ f x₀ p.x ∈ W) }

private def resBasis (f : UnitI → UnitI → UnitI) : Set (Set ResPt) :=
  { B | ∃ x₀ U W, IsOpen U ∧ IsOpen W ∧ B = resOpen f x₀ U W }

private lemma isOpen_away (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1)
    (x₀ : UnitI) {U W : Set UnitI} (hU : IsOpen U) (hW : IsOpen W) :
    IsOpen { z : UnitI | z ∈ U ∧ z ≠ x₀ ∧ f x₀ z ∈ W } := by
  have hne : IsOpen ({x₀}ᶜ : Set UnitI) := isOpen_compl_singleton
  let S : Set {y : UnitI // y ≠ x₀} := (Subtype.val ⁻¹' U) ∩ ((fun y => f x₀ y.1) ⁻¹' W)
  have hS : IsOpen S := (hU.preimage continuous_subtype_val).inter (hW.preimage (hf x₀))
  have himg : Subtype.val '' S = { z : UnitI | z ∈ U ∧ z ≠ x₀ ∧ f x₀ z ∈ W } := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq, S]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨haU, haW⟩, rfl⟩
      exact ⟨haU, ha, haW⟩
    · rintro ⟨hzU, hzne, hzW⟩
      exact ⟨⟨z, hzne⟩, ⟨hzU, hzW⟩, rfl⟩
  rw [← himg]
  exact hne.isOpenMap_subtype_val S hS

private lemma res_isBasis (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1) :
    @IsTopologicalBasis ResPt (TopologicalSpace.generateFrom (resBasis f)) (resBasis f) := by
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨x₁, U₁, W₁, hU₁, hW₁, rfl⟩ _ ⟨x₂, U₂, W₂, hU₂, hW₂, rfl⟩ p ⟨hp₁, hp₂⟩
    by_cases h1 : p.x = x₁ <;> by_cases h2 : p.x = x₂
    · have hxU₁ : p.x ∈ U₁ := by rcases hp₁ with h | h; exact h1 ▸ h.2.1; exact absurd h1 h.2.1
      have hpW₁ : p.y ∈ W₁ := by rcases hp₁ with h | h; exact h.2.2; exact absurd h1 h.2.1
      have hxU₂ : p.x ∈ U₂ := by rcases hp₂ with h | h; exact h2 ▸ h.2.1; exact absurd h2 h.2.1
      have hpW₂ : p.y ∈ W₂ := by rcases hp₂ with h | h; exact h.2.2; exact absurd h2 h.2.1
      refine ⟨resOpen f p.x (U₁ ∩ U₂) (W₁ ∩ W₂),
        ⟨p.x, U₁ ∩ U₂, W₁ ∩ W₂, hU₁.inter hU₂, hW₁.inter hW₂, rfl⟩, ?_, ?_⟩
      · left; exact ⟨rfl, ⟨hxU₁, hxU₂⟩, ⟨hpW₁, hpW₂⟩⟩
      · intro q hq
        rcases hq with ⟨hqx, ⟨hqU₁, hqU₂⟩, ⟨hqW₁, hqW₂⟩⟩ | ⟨⟨hqU₁, hqU₂⟩, hqne, hqf₁, hqf₂⟩
        · exact ⟨Or.inl ⟨hqx.trans h1, h1 ▸ hqU₁, hqW₁⟩, Or.inl ⟨hqx.trans h2, h2 ▸ hqU₂, hqW₂⟩⟩
        · exact ⟨Or.inr ⟨hqU₁, fun h => hqne (h.trans h1.symm), h1 ▸ hqf₁⟩,
            Or.inr ⟨hqU₂, fun h => hqne (h.trans h2.symm), h2 ▸ hqf₂⟩⟩
    · have hp_away : p.x ∈ U₂ ∧ p.x ≠ x₂ ∧ f x₂ p.x ∈ W₂ := by
        rcases hp₂ with h | h
        · exact absurd h.1 h2
        · exact h
      have hxU₁ : p.x ∈ U₁ := by rcases hp₁ with h | h; exact h1 ▸ h.2.1; exact absurd h1 h.2.1
      have hpW₁ : p.y ∈ W₁ := by rcases hp₁ with h | h; exact h.2.2; exact absurd h1 h.2.1
      let V₂ := { z : UnitI | z ∈ U₂ ∧ z ≠ x₂ ∧ f x₂ z ∈ W₂ }
      have hV₂ : IsOpen V₂ := isOpen_away f hf x₂ hU₂ hW₂
      refine ⟨resOpen f p.x (U₁ ∩ V₂) W₁,
        ⟨p.x, U₁ ∩ V₂, W₁, hU₁.inter hV₂, hW₁, rfl⟩, ?_, ?_⟩
      · left; exact ⟨rfl, ⟨hxU₁, hp_away⟩, hpW₁⟩
      · intro q hq
        rcases hq with ⟨hqx, ⟨hqU₁, hqV₂⟩, hqW₁⟩ | ⟨⟨hqU₁, hqV₂⟩, hqne, hqf⟩
        · exact ⟨Or.inl ⟨hqx.trans h1, h1 ▸ hqU₁, hqW₁⟩, Or.inr (hqx ▸ hqV₂)⟩
        · exact ⟨Or.inr ⟨hqU₁, fun h => hqne (h.trans h1.symm), h1 ▸ hqf⟩, Or.inr hqV₂⟩
    · have hp_away : p.x ∈ U₁ ∧ p.x ≠ x₁ ∧ f x₁ p.x ∈ W₁ := by
        rcases hp₁ with h | h
        · exact absurd h.1 h1
        · exact h
      have hxU₂ : p.x ∈ U₂ := by rcases hp₂ with h | h; exact h2 ▸ h.2.1; exact absurd h2 h.2.1
      have hpW₂ : p.y ∈ W₂ := by rcases hp₂ with h | h; exact h.2.2; exact absurd h2 h.2.1
      let V₁ := { z : UnitI | z ∈ U₁ ∧ z ≠ x₁ ∧ f x₁ z ∈ W₁ }
      have hV₁ : IsOpen V₁ := isOpen_away f hf x₁ hU₁ hW₁
      refine ⟨resOpen f p.x (U₂ ∩ V₁) W₂,
        ⟨p.x, U₂ ∩ V₁, W₂, hU₂.inter hV₁, hW₂, rfl⟩, ?_, ?_⟩
      · left; exact ⟨rfl, ⟨hxU₂, hp_away⟩, hpW₂⟩
      · intro q hq
        rcases hq with ⟨hqx, ⟨hqU₂, hqV₁⟩, hqW₂⟩ | ⟨⟨hqU₂, hqV₁⟩, hqne, hqf⟩
        · exact ⟨Or.inr (hqx ▸ hqV₁), Or.inl ⟨hqx.trans h2, h2 ▸ hqU₂, hqW₂⟩⟩
        · exact ⟨Or.inr hqV₁, Or.inr ⟨hqU₂, fun h => hqne (h.trans h2.symm), h2 ▸ hqf⟩⟩
    · have hp_away₁ : p.x ∈ U₁ ∧ p.x ≠ x₁ ∧ f x₁ p.x ∈ W₁ := by
        rcases hp₁ with h | h
        · exact absurd h.1 h1
        · exact h
      have hp_away₂ : p.x ∈ U₂ ∧ p.x ≠ x₂ ∧ f x₂ p.x ∈ W₂ := by
        rcases hp₂ with h | h
        · exact absurd h.1 h2
        · exact h
      let V := { z : UnitI | z ∈ U₁ ∧ z ≠ x₁ ∧ f x₁ z ∈ W₁ } ∩
        { z : UnitI | z ∈ U₂ ∧ z ≠ x₂ ∧ f x₂ z ∈ W₂ }
      have hV : IsOpen V :=
        (isOpen_away f hf x₁ hU₁ hW₁).inter (isOpen_away f hf x₂ hU₂ hW₂)
      refine ⟨resOpen f p.x V Set.univ, ⟨p.x, V, Set.univ, hV, isOpen_univ, rfl⟩, ?_, ?_⟩
      · left; exact ⟨rfl, ⟨hp_away₁, hp_away₂⟩, trivial⟩
      · intro q hq
        rcases hq with ⟨hqx, hqV, _⟩ | ⟨hqV, _, _⟩
        · exact ⟨Or.inr (hqx ▸ hqV).1, Or.inr (hqx ▸ hqV).2⟩
        · exact ⟨Or.inr hqV.1, Or.inr hqV.2⟩
  · rw [sUnion_eq_univ_iff]
    intro p
    refine ⟨resOpen f p.x Set.univ Set.univ, ⟨p.x, Set.univ, Set.univ, isOpen_univ, isOpen_univ, rfl⟩, ?_⟩
    left; exact ⟨rfl, trivial, trivial⟩

private lemma res_stripe_open (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1)
    {V : Set UnitI} (hV : IsOpen V) :
    letI : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
    IsOpen { p : ResPt | p.x ∈ V } := by
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  have hb := res_isBasis f hf
  rw [hb.isOpen_iff]
  intro p hp
  refine ⟨resOpen f p.x V Set.univ, ⟨p.x, V, Set.univ, hV, isOpen_univ, rfl⟩,
    Or.inl ⟨rfl, hp, trivial⟩, fun q hq => ?_⟩
  rcases hq with ⟨hqx, hqV, _⟩ | ⟨hqV, _, _⟩
  · dsimp only [mem_ofPred_eq]; rwa [hqx]
  · exact hqV

private lemma res_t2 (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1) :
    @T2Space ResPt (TopologicalSpace.generateFrom (resBasis f)) := by
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  rw [t2Space_iff]
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h => hne (by congr)
    rcases t2_separation hy with ⟨W₁, W₂, hW₁, hW₂, hy₁, hy₂, hdisj⟩
    refine ⟨resOpen f x₁ Set.univ W₁, resOpen f x₁ Set.univ W₂,
      TopologicalSpace.GenerateOpen.basic _ ⟨x₁, Set.univ, W₁, isOpen_univ, hW₁, rfl⟩,
      TopologicalSpace.GenerateOpen.basic _ ⟨x₁, Set.univ, W₂, isOpen_univ, hW₂, rfl⟩,
      Or.inl ⟨rfl, trivial, hy₁⟩, Or.inl ⟨rfl, trivial, hy₂⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro p hp₁ hp₂
    rcases hp₁ with ⟨hpx, _, hpy₁⟩ | ⟨_, hne₁, hpf₁⟩ <;>
      rcases hp₂ with ⟨hpx', _, hpy₂⟩ | ⟨_, hne₂, hpf₂⟩
    · exact hdisj.le_bot ⟨hpy₁, hpy₂⟩
    · exact hne₂ hpx
    · exact hne₁ hpx'
    · exact hdisj.le_bot ⟨hpf₁, hpf₂⟩
  · rcases t2_separation hx with ⟨V₁, V₂, hV₁, hV₂, hx₁, hx₂, hdisj⟩
    refine ⟨{p | p.x ∈ V₁}, {p | p.x ∈ V₂},
      res_stripe_open f hf hV₁, res_stripe_open f hf hV₂, hx₁, hx₂, ?_⟩
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact hdisj.le_bot ⟨hp₁, hp₂⟩

private lemma res_compact (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1) :
    @CompactSpace ResPt (TopologicalSpace.generateFrom (resBasis f)) := by
  classical
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  have hb := res_isBasis f hf
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  have h_fiber : ∀ x₀ : UnitI, ∃ (t : Finset ι) (V : Set UnitI),
      IsOpen V ∧ x₀ ∈ V ∧ {p : ResPt | p.x ∈ V} ⊆ ⋃ i ∈ t, U i := by
    intro x₀
    have h_pt : ∀ y : UnitI, ∃ (i : ι) (x₁ : UnitI) (U₁ W₁ : Set UnitI),
        IsOpen U₁ ∧ IsOpen W₁ ∧ ⟨x₀, y⟩ ∈ resOpen f x₁ U₁ W₁ ∧ resOpen f x₁ U₁ W₁ ⊆ U i := by
      intro y
      have hy_cov : (⟨x₀, y⟩ : ResPt) ∈ ⋃ i, U i := hUcov (mem_univ _)
      rcases mem_iUnion.mp hy_cov with ⟨i, hi⟩
      rcases hb.mem_nhds_iff.mp ((hUo i).mem_nhds hi) with ⟨B, ⟨x₁, U₁, W₁, hU₁, hW₁, rfl⟩, hmem, hsub⟩
      exact ⟨i, x₁, U₁, W₁, hU₁, hW₁, hmem, hsub⟩
    by_cases h_off : ∃ y : UnitI, ∃ i x₁ U₁ W₁,
        IsOpen U₁ ∧ IsOpen W₁ ∧ x₁ ≠ x₀ ∧ ⟨x₀, y⟩ ∈ resOpen f x₁ U₁ W₁ ∧ resOpen f x₁ U₁ W₁ ⊆ U i
    · rcases h_off with ⟨y, i, x₁, U₁, W₁, hU₁, hW₁, hne, hmem, hsub⟩
      have hx₀_away : x₀ ∈ U₁ ∧ x₀ ≠ x₁ ∧ f x₁ x₀ ∈ W₁ := by
        rcases hmem with h | h
        · exact absurd h.1.symm hne
        · exact h
      let V := { z : UnitI | z ∈ U₁ ∧ z ≠ x₁ ∧ f x₁ z ∈ W₁ }
      have hV : IsOpen V := isOpen_away f hf x₁ hU₁ hW₁
      refine ⟨{i}, V, hV, hx₀_away, fun p hp => ?_⟩
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact hsub (Or.inr hp)
    · push Not at h_off
      have h_on : ∀ y : UnitI, ∃ (i : ι) (U₁ W₁ : Set UnitI),
          IsOpen U₁ ∧ IsOpen W₁ ∧ x₀ ∈ U₁ ∧ y ∈ W₁ ∧ resOpen f x₀ U₁ W₁ ⊆ U i := by
        intro y
        rcases h_pt y with ⟨i, x₁, U₁, W₁, hU₁, hW₁, hmem, hsub⟩
        have hx1 : x₁ = x₀ := by
          by_contra hne
          exact h_off y i x₁ U₁ W₁ hU₁ hW₁ hne hmem hsub
        subst hx1
        rcases hmem with ⟨_, hxU, hyW⟩ | ⟨_, hne, _⟩
        · exact ⟨i, U₁, W₁, hU₁, hW₁, hxU, hyW, hsub⟩
        · exact absurd rfl hne
      choose ι_y U_y W_y hUo_y hWo_y hxU_y hyW_y hsub_y using h_on
      have h_cov_y : (Set.univ : Set UnitI) ⊆ ⋃ y : UnitI, W_y y := fun y _ =>
        mem_iUnion.mpr ⟨y, hyW_y y⟩
      rcases isCompact_univ.elim_finite_subcover W_y hWo_y h_cov_y with ⟨s, hs⟩
      let t : Finset ι := s.image ι_y
      let V : Set UnitI := ⋂ y ∈ s, U_y y
      have hV : IsOpen V := s.finite_toSet.isOpen_biInter fun y _ => hUo_y y
      have hxV : x₀ ∈ V := mem_biInter fun y _ => hxU_y y
      refine ⟨t, V, hV, hxV, fun p hp => ?_⟩
      by_cases hpx : p.x = x₀
      · have hy_s : p.y ∈ ⋃ y ∈ s, W_y y := hs (mem_univ p.y)
        rcases mem_iUnion₂.mp hy_s with ⟨y, hys, hyW⟩
        refine mem_iUnion₂.mpr ⟨ι_y y, Finset.mem_image_of_mem _ hys, ?_⟩
        exact hsub_y y (Or.inl ⟨hpx, hxU_y y, hyW⟩)
      · have hf_s : f x₀ p.x ∈ ⋃ y ∈ s, W_y y := hs (mem_univ (f x₀ p.x))
        rcases mem_iUnion₂.mp hf_s with ⟨y, hys, hfW⟩
        refine mem_iUnion₂.mpr ⟨ι_y y, Finset.mem_image_of_mem _ hys, ?_⟩
        exact hsub_y y (Or.inr ⟨Set.mem_iInter₂.mp hp y hys, hpx, hfW⟩)
  choose t_x V_x hVo_x hxV_x hsub_x using h_fiber
  have h_cov_x : (Set.univ : Set UnitI) ⊆ ⋃ x : UnitI, V_x x := fun x _ =>
    mem_iUnion.mpr ⟨x, hxV_x x⟩
  rcases isCompact_univ.elim_finite_subcover V_x hVo_x h_cov_x with ⟨sx, hsx⟩
  refine ⟨sx.biUnion t_x, fun p _ => ?_⟩
  have hpx : p.x ∈ ⋃ x ∈ sx, V_x x := hsx (mem_univ p.x)
  rcases mem_iUnion₂.mp hpx with ⟨x₀, hx₀, hpV⟩
  have hpU := hsub_x x₀ hpV
  rcases mem_iUnion₂.mp hpU with ⟨i, hi, hpUi⟩
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x₀, hx₀, hi⟩, hpUi⟩

private lemma res_fiber_continuous (f : UnitI → UnitI → UnitI)
    (_hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1) (x₀ : UnitI) :
    letI : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
    Continuous (fun y : UnitI => (⟨x₀, y⟩ : ResPt)) := by
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  rw [continuous_generateFrom_iff]
  rintro B ⟨x₁, U, W, hU, hW, rfl⟩
  by_cases hx : x₀ = x₁
  · subst hx
    by_cases hxU : x₀ ∈ U
    · convert hW using 1
      ext y; simp [resOpen, hxU]
    · convert (isOpen_empty : IsOpen (∅ : Set UnitI)) using 1
      ext y; simp [resOpen, hxU]
  · by_cases hcond : x₀ ∈ U ∧ f x₁ x₀ ∈ W
    · convert (isOpen_univ : IsOpen (Set.univ : Set UnitI)) using 1
      ext y; simp [resOpen, hx, hcond]
    · convert (isOpen_empty : IsOpen (∅ : Set UnitI)) using 1
      ext y; simp [resOpen, hx, hcond]

private lemma res_not_metrizable (f : UnitI → UnitI → UnitI)
    (hf : ∀ x₀, Continuous fun y : {y : UnitI // y ≠ x₀} => f x₀ y.1)
    (hosc : ∀ P : Set UnitI, IsClosed P → ¬ P.Countable →
      ∃ x ∈ P, ∀ (U W : Set UnitI), IsOpen U → x ∈ U → IsOpen W → W.Nonempty →
        ∃ x' ∈ P ∩ U, x' ≠ x ∧ f x x' ∈ W) :
    letI : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
    ¬ MetrizableSpace ResPt := by
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  have : CompactSpace ResPt := res_compact f hf
  have : T2Space ResPt := res_t2 f hf
  have hb := res_isBasis f hf
  intro hmet
  have : SecondCountableTopology ResPt := inferInstance
  let B := countableBasis ResPt
  have hBc : B.Countable := countable_countableBasis ResPt
  have hB_is : IsTopologicalBasis B := isBasis_countableBasis ResPt
  let y0 : UnitI := ⟨0, by norm_num, by norm_num⟩
  let y1 : UnitI := ⟨1, by norm_num, by norm_num⟩
  have hy01 : y0 ≠ y1 := by intro h; have := congrArg Subtype.val h; norm_num at this
  have h_choose : ∀ x : UnitI, ∃ b ∈ B, ∃ c ∈ B,
      (⟨x, y1⟩ : ResPt) ∈ c ∧ closure c ⊆ b ∧ (⟨x, y0⟩ : ResPt) ∉ b := by
    intro x
    have hne : (⟨x, y1⟩ : ResPt) ≠ ⟨x, y0⟩ := fun h => hy01 (congrArg ResPt.y h).symm
    rcases t2_separation hne with ⟨O₁, O₂, hO₁, hO₂, h1, h0, hdisj⟩
    rcases hB_is.exists_subset_of_mem_open h1 hO₁ with ⟨b, hbB, h1b, hbO₁⟩
    have h0nb : (⟨x, y0⟩ : ResPt) ∉ b := fun h0b => hdisj.le_bot ⟨hbO₁ h0b, h0⟩
    have hbo : IsOpen b := isOpen_of_mem_countableBasis hbB
    rcases exists_mem_nhds_isClosed_subset (hbo.mem_nhds h1b) with ⟨C, hCnhds, hCc, hCb⟩
    rcases hB_is.mem_nhds_iff.mp hCnhds with ⟨c, hcB, h1c, hcC⟩
    exact ⟨b, hbB, c, hcB, h1c, (hCc.closure_subset_iff.mpr hcC).trans hCb, h0nb⟩
  choose b_x hb_x c_x hc_x hy1_x hcl_x hy0_x using h_choose
  have h_uncount : ¬ (Set.univ : Set UnitI).Countable := fun hc =>
    absurd (Cardinal.le_aleph0_iff_set_countable.mpr hc)
      (by rw [Cardinal.mk_univ, unitI_mk_continuum]; exact not_le_of_gt Cardinal.aleph0_lt_continuum)
  let pairs : UnitI → B × B := fun x => (⟨b_x x, hb_x x⟩, ⟨c_x x, hc_x x⟩)
  have h_pair_ne : ∃ p0 : B × B, ¬ (pairs ⁻¹' {p0}).Countable := by
    by_contra hall
    push Not at hall
    have h_univ_eq : (Set.univ : Set UnitI) = ⋃ p0 : B × B, pairs ⁻¹' {p0} := by
      ext x; simp
    have : Countable B := hBc.to_subtype
    exact h_uncount (h_univ_eq ▸ countable_iUnion hall)
  rcases h_pair_ne with ⟨⟨⟨b, hbB⟩, ⟨c, hcB⟩⟩, hS_uncount⟩
  have hbo : IsOpen b := isOpen_of_mem_countableBasis hbB
  let F : Set ResPt := closure c
  have hFc : IsClosed F := isClosed_closure
  have hFb : F ⊆ b := by
    by_cases hne : (pairs ⁻¹' {(⟨b, hbB⟩, ⟨c, hcB⟩)}).Nonempty
    · rcases hne with ⟨x, hx⟩
      simp only [mem_preimage, mem_singleton_iff, pairs, Prod.mk.injEq, Subtype.mk.injEq] at hx
      rcases hx with ⟨hbx, hcx⟩
      simpa [F, hbx, hcx] using hcl_x x
    · exfalso
      rw [not_nonempty_iff_eq_empty] at hne
      exact hS_uncount (hne ▸ countable_empty)
  let π : ResPt → UnitI := ResPt.x
  have hπ_cont : Continuous π := by
    rw [continuous_iff_isClosed]
    intro C hCc
    rw [← isOpen_compl_iff] at hCc ⊢
    exact res_stripe_open f hf hCc
  have hπF_cl : IsClosed (π '' F) := (hFc.isCompact.image hπ_cont).isClosed
  have hπBc_cl : IsClosed (π '' bᶜ) := (hbo.isClosed_compl.isCompact.image hπ_cont).isClosed
  let E : Set UnitI := (π '' F) ∩ (π '' bᶜ)
  have hEc : IsClosed E := hπF_cl.inter hπBc_cl
  have hS_sub_E : pairs ⁻¹' {(⟨b, hbB⟩, ⟨c, hcB⟩)} ⊆ E := by
    intro x hx
    simp only [mem_preimage, mem_singleton_iff, pairs, Prod.mk.injEq, Subtype.mk.injEq] at hx
    rcases hx with ⟨hbx, hcx⟩
    refine ⟨⟨⟨x, y1⟩, ?_, rfl⟩, ⟨⟨x, y0⟩, ?_, rfl⟩⟩
    · exact subset_closure (by simpa [hcx] using hy1_x x)
    · simpa [hbx] using hy0_x x
  have hEu : ¬ E.Countable := fun hEc' => hS_uncount (hEc'.mono hS_sub_E)
  rcases hosc E hEc hEu with ⟨x, hxE, hx_osc⟩
  rcases hxE with ⟨⟨p, hpF, rfl⟩, ⟨q, hqbc, hqx⟩⟩
  have hpb : p ∈ b := hFb hpF
  rcases hb.mem_nhds_iff.mp (hbo.mem_nhds hpb) with ⟨B₀, ⟨x₀, U, W, hUo, hWo, rfl⟩, hpB, hBsub⟩
  have hx₀_eq : x₀ = p.x := by
    by_contra hne
    have h_away : p.x ∈ U ∧ p.x ≠ x₀ ∧ f x₀ p.x ∈ W := by
      rcases hpB with h | h
      · exact absurd h.1.symm hne
      · exact h
    have hqB : q ∈ resOpen f x₀ U W := Or.inr (by dsimp only [π] at hqx; rwa [hqx])
    exact hqbc (hBsub hqB)
  subst hx₀_eq
  have hxU : p.x ∈ U := by rcases hpB with h | h; exact h.2.1; exact absurd rfl h.2.1
  have hWne : W.Nonempty := ⟨p.y, by rcases hpB with h | h; exact h.2.2; exact absurd rfl h.2.1⟩
  rcases hx_osc U W hUo hxU hWo hWne with ⟨x', hx'EU, hx'ne, hfW⟩
  rcases hx'EU with ⟨⟨hx'F, ⟨q', hq'bc, hq'x⟩⟩, hx'U⟩
  dsimp only [π] at hq'x hx'ne hfW
  have hq'B : q' ∈ resOpen f p.x U W := Or.inr ⟨by rwa [hq'x], by rwa [hq'x], by rwa [hq'x]⟩
  exact hq'bc (hBsub hq'B)

end OMA.P_mo_180670

open OMA.P_mo_180670 Set Filter Topology TopologicalSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180670.main) := by
  intro hmain
  rcases exists_oscillating_family with ⟨f, hf_cont, hf_osc⟩
  let : TopologicalSpace ResPt := TopologicalSpace.generateFrom (resBasis f)
  have hcomp : CompactSpace ResPt := res_compact f hf_cont
  have ht2 : T2Space ResPt := res_t2 f hf_cont
  have h_not_met : ¬ MetrizableSpace ResPt := res_not_metrizable f hf_cont hf_osc
  rcases hmain ResPt hcomp ht2 h_not_met with ⟨L, hLc, hLnmet, hLtd⟩
  let π : ResPt → UnitI := ResPt.x
  have hπ_cont : Continuous π := by
    rw [continuous_iff_isClosed]
    intro C hCc
    rw [← isOpen_compl_iff] at hCc ⊢
    exact res_stripe_open f hf_cont hCc
  have hπL_cl : IsClosed (π '' L) := (hLc.isCompact.image hπ_cont).isClosed
  have hπL_cnt : (π '' L).Countable := by
    by_contra h_uncount
    rcases hf_osc (π '' L) hπL_cl h_uncount with ⟨x, hxπL, hx_osc⟩
    have h_fib_sub : ∀ y : UnitI, (⟨x, y⟩ : ResPt) ∈ L := by
      intro y
      rw [← hLc.closure_eq, (res_isBasis f hf_cont).mem_closure_iff]
      rintro B ⟨x₀, U, W, hUo, hWo, rfl⟩ hxyB
      by_cases hx₀ : x₀ = x
      · subst hx₀
        have hxU : x₀ ∈ U := by rcases hxyB with h | h; exact h.2.1; exact absurd rfl h.2.1
        have hyW : y ∈ W := by rcases hxyB with h | h; exact h.2.2; exact absurd rfl h.2.1
        rcases hx_osc U W hUo hxU hWo ⟨y, hyW⟩ with ⟨x', ⟨⟨p, hpL, hpx⟩, hx'U⟩, hx'ne, hfW⟩
        dsimp only [π] at hpx hx'ne hfW
        refine ⟨p, Or.inr ⟨?_, ?_, ?_⟩, hpL⟩
        · rwa [hpx]
        · rwa [hpx]
        · rwa [hpx]
      · have h_away : x ∈ U ∧ x ≠ x₀ ∧ f x₀ x ∈ W := by
          rcases hxyB with h | h
          · exact absurd h.1 (Ne.symm hx₀)
          · exact h
        rcases h_away with ⟨hxU', hne', hfW'⟩
        rcases hxπL with ⟨p, hpL, hpx⟩
        dsimp only [π] at hpx
        refine ⟨p, Or.inr ⟨?_, ?_, ?_⟩, hpL⟩
        · rwa [hpx]
        · rwa [hpx]
        · rwa [hpx]
    let fib : Set ResPt := Set.range (fun y : UnitI => (⟨x, y⟩ : ResPt))
    have h_fib_conn : IsPreconnected fib := by
      simpa [fib] using isPreconnected_univ.image _ (res_fiber_continuous f hf_cont x).continuousOn
    have h_fib_sub_L : fib ⊆ L := by
      rintro p ⟨y, rfl⟩
      exact h_fib_sub y
    have h_sub := hLtd fib h_fib_sub_L h_fib_conn
    have hp0 : (⟨x, ⟨0, by norm_num, by norm_num⟩⟩ : ResPt) ∈ fib := ⟨_, rfl⟩
    have hp1 : (⟨x, ⟨1, by norm_num, by norm_num⟩⟩ : ResPt) ∈ fib := ⟨_, rfl⟩
    have heq := h_sub hp0 hp1
    have h01 := congrArg (fun p : ResPt => p.y.1) heq
    norm_num at h01
  let B := countableBasis UnitI
  have hBc : B.Countable := countable_countableBasis UnitI
  have hB_is : IsTopologicalBasis B := isBasis_countableBasis UnitI
  let F_stripes : Set (Set ↥L) := { S : Set ↥L | ∃ V ∈ B, S = { p : ↥L | p.1.x ∈ V } }
  let F_fibs : Set (Set ↥L) :=
    { S : Set ↥L | ∃ x₀ ∈ π '' L, ∃ U ∈ B, ∃ W ∈ B,
      S = { p : ↥L | p.1 ∈ resOpen f x₀ U W } }
  have hFs_cnt : F_stripes.Countable := by
    refine (hBc.image fun V => ({ p : ↥L | p.1.x ∈ V } : Set ↥L)).mono ?_
    rintro S ⟨V, hVB, rfl⟩
    exact ⟨V, hVB, rfl⟩
  have hFf_cnt : F_fibs.Countable := by
    let g : ((π '' L) × B × B) → Set ↥L := fun ⟨x₀, U, W⟩ =>
      { p : ↥L | p.1 ∈ resOpen f x₀.1 U.1 W.1 }
    have : Countable (π '' L) := hπL_cnt.to_subtype
    have : Countable B := hBc.to_subtype
    have hsub : F_fibs ⊆ Set.range g := by
      rintro S ⟨x₀, hx₀, U, hUB, W, hWB, rfl⟩
      exact ⟨⟨⟨x₀, hx₀⟩, ⟨U, hUB⟩, ⟨W, hWB⟩⟩, rfl⟩
    exact (countable_range g).mono hsub
  have h_is_basis : IsTopologicalBasis (F_stripes ∪ F_fibs) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun S hS => ?_) (fun p O hpO hOo => ?_)
    · rcases hS with ⟨V, hVB, rfl⟩ | ⟨x₀, _, U, hUB, W, hWB, rfl⟩
      · exact (res_stripe_open f hf_cont (isOpen_of_mem_countableBasis hVB)).preimage
          continuous_subtype_val
      · exact (show IsOpen (resOpen f x₀ U W) from TopologicalSpace.GenerateOpen.basic _
          ⟨x₀, U, W, isOpen_of_mem_countableBasis hUB, isOpen_of_mem_countableBasis hWB, rfl⟩).preimage
          continuous_subtype_val
    · rw [isOpen_induced_iff] at hOo
      rcases hOo with ⟨O', hO'o, rfl⟩
      rcases (res_isBasis f hf_cont).mem_nhds_iff.mp (hO'o.mem_nhds hpO) with
        ⟨B₀, ⟨x₀, U, W, hUo, hWo, rfl⟩, hpB, hBsub⟩
      by_cases hx₀ : x₀ = p.1.x
      · subst hx₀
        have hxU : p.1.x ∈ U := by rcases hpB with h | h; exact h.2.1; exact absurd rfl h.2.1
        have hyW : p.1.y ∈ W := by rcases hpB with h | h; exact h.2.2; exact absurd rfl h.2.1
        rcases hB_is.exists_subset_of_mem_open hxU hUo with ⟨U', hU'B, hxU', hU'sub⟩
        rcases hB_is.exists_subset_of_mem_open hyW hWo with ⟨W', hW'B, hyW', hW'sub⟩
        refine ⟨{ q : ↥L | q.1 ∈ resOpen f p.1.x U' W' },
          Or.inr ⟨p.1.x, ⟨p.1, p.2, rfl⟩, U', hU'B, W', hW'B, rfl⟩,
          Or.inl ⟨rfl, hxU', hyW'⟩, fun q hq => hBsub ?_⟩
        rcases hq with ⟨hqx, hqU', hqW'⟩ | ⟨hqU', hqne, hqfW'⟩
        · exact Or.inl ⟨hqx, hU'sub hqU', hW'sub hqW'⟩
        · exact Or.inr ⟨hU'sub hqU', hqne, hW'sub hqfW'⟩
      · have hp_away : p.1.x ∈ U ∧ p.1.x ≠ x₀ ∧ f x₀ p.1.x ∈ W := by
          rcases hpB with h | h
          · exact absurd h.1 (Ne.symm hx₀)
          · exact h
        let V := { z : UnitI | z ∈ U ∧ z ≠ x₀ ∧ f x₀ z ∈ W }
        have hVo : IsOpen V := isOpen_away f hf_cont x₀ hUo hWo
        rcases hB_is.exists_subset_of_mem_open hp_away hVo with ⟨V', hV'B, hpV', hV'sub⟩
        refine ⟨{ q : ↥L | q.1.x ∈ V' }, Or.inl ⟨V', hV'B, rfl⟩, hpV',
          fun q hq => hBsub (Or.inr (hV'sub hq))⟩
  have : SecondCountableTopology ↥L := h_is_basis.secondCountableTopology (hFs_cnt.union hFf_cnt)
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hLc.isCompact
  have : T2Space ↥L := inferInstance
  have : MetrizableSpace ↥L := TopologicalSpace.metrizableSpace_of_t3_secondCountable ↥L
  exact hLnmet ‹_›

