import OMAStatements.S_mo_359668
import Mathlib

namespace OMA.P_mo_359668

open Set Cardinal

/-- bounded piece of a subbasic set: an interval with rational ends, of length at most one -/
def I (i : ℚ × ℚ) : Set ℝ := {t | (i.1 : ℝ) < t ∧ t < (i.2 : ℝ) ∧ t < (i.1 : ℝ) + 1}

/-- tail of a subbasic set: half-unit intervals at far natural numbers reserved for the index -/
def W (i : ℚ × ℚ) : Set ℝ :=
  {y | ∃ n : ℕ, (Nat.unpair n).1 = Encodable.encode i ∧ (i.1 : ℝ) + 2 < n ∧
    (n : ℝ) < y ∧ y < (n : ℝ) + 1 / 2}

/-- the subbasic sets -/
def s (i : ℚ × ℚ) : Set ℝ := I i ∪ W i

lemma W_disj {i j : ℚ × ℚ} {y : ℝ} (hi : y ∈ W i) (hj : y ∈ W j) : i = j := by
  obtain ⟨n, hn, -, h1, h2⟩ := hi
  obtain ⟨m, hm, -, h3, h4⟩ := hj
  have a1 : (n : ℝ) < (m : ℝ) + 1 := by linarith
  have a2 : (m : ℝ) < (n : ℝ) + 1 := by linarith
  have b1 : n < m + 1 := by exact_mod_cast a1
  have b2 : m < n + 1 := by exact_mod_cast a2
  have e : n = m := by omega
  subst e
  exact Encodable.encode_injective (hn.symm.trans hm)

lemma isOpen_s (i : ℚ × ℚ) : IsOpen (s i) := by
  refine IsOpen.union ?_ ?_
  · have e : I i = Ioo (i.1 : ℝ) (i.2 : ℝ) ∩ Iio ((i.1 : ℝ) + 1) := by
      ext t
      simp only [I, mem_setOf_eq, mem_inter_iff, mem_Ioo, mem_Iio]
      tauto
    rw [e]
    exact isOpen_Ioo.inter isOpen_Iio
  · rw [isOpen_iff_forall_mem_open]
    rintro y ⟨n, hn, hn2, h1, h2⟩
    refine ⟨Ioo (n : ℝ) ((n : ℝ) + 1 / 2), ?_, isOpen_Ioo, ⟨h1, h2⟩⟩
    rintro t ⟨t1, t2⟩
    exact ⟨n, hn, hn2, t1, t2⟩

/-- far out in the tail of `s i` there is a point outside a small set `Z` that shares no
subbasic set with any point of a finite set lying outside `s i` -/
lemma key (i : ℚ × ℚ) (F : Set ℝ) (hF : F.Finite) (Z : Set ℝ) (hZ : #Z < 𝔠) :
    ∃ y ∈ s i, y ∉ Z ∧ ∀ z ∈ F, z ∉ s i → ∀ j, z ∈ s j → y ∉ s j := by
  obtain ⟨M, hM⟩ := hF.bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt (max (M + 1) ((i.1 : ℝ) + 2))
  have hk1 : M + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : (i.1 : ℝ) + 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hkn : (k : ℝ) ≤ ((Nat.pair (Encodable.encode i) k : ℕ) : ℝ) := by
    exact_mod_cast Nat.right_le_pair (Encodable.encode i) k
  set n : ℕ := Nat.pair (Encodable.encode i) k with hn
  have hex : ∃ y ∈ Ioo (n : ℝ) ((n : ℝ) + 1 / 2), y ∉ Z := by
    by_contra hcon
    push_neg at hcon
    have hsub : Ioo (n : ℝ) ((n : ℝ) + 1 / 2) ⊆ Z := hcon
    have h1 := mk_le_mk_of_subset hsub
    rw [mk_Ioo_real (by linarith)] at h1
    exact absurd h1 (not_le.mpr hZ)
  obtain ⟨y, ⟨y1, y2⟩, yZ⟩ := hex
  have hyW : y ∈ W i := ⟨n, by rw [hn, Nat.unpair_pair], by linarith, y1, y2⟩
  refine ⟨y, Or.inr hyW, yZ, ?_⟩
  intro z hzF hzi j hzj hyj
  have hzM : z ≤ M := hM hzF
  rcases hyj with hyI | hyWj
  · rcases hzj with hzI | hzW
    · have := hyI.2.2
      have := hzI.1
      linarith
    · obtain ⟨m, -, hm2, hm3, -⟩ := hzW
      have := hyI.2.2
      linarith
  · have e : i = j := W_disj hyW hyWj
    subst e
    exact hzi hzj

/-- a block: a countable set meeting every subbasic set in exactly one point -/
def Good (p : Set ℝ) : Prop := p.Countable ∧ ∀ i, ∃! x : ℝ, x ∈ s i ∧ x ∈ p

/-- through every point outside a small set there is a block avoiding that set -/
lemma exists_block (x : ℝ) (Z : Set ℝ) (hZ : #Z < 𝔠) (hx : x ∉ Z) :
    ∃ p, Good p ∧ x ∈ p ∧ Disjoint p Z := by
  let Q : Set ℝ → Prop := fun p => p.Finite ∧ x ∈ p ∧ Disjoint p Z ∧
    ∀ i, ∀ a ∈ p, ∀ b ∈ p, a ∈ s i → b ∈ s i → a = b
  have step : ∀ (i : ℚ × ℚ) (p : {p : Set ℝ // Q p}),
      ∃ p' : {p : Set ℝ // Q p}, p.1 ⊆ p'.1 ∧ ∃ a ∈ p'.1, a ∈ s i := by
    rintro i ⟨p, hfin, hxp, hdis, hinv⟩
    by_cases h : ∃ a ∈ p, a ∈ s i
    · exact ⟨⟨p, hfin, hxp, hdis, hinv⟩, Subset.rfl, h⟩
    · push_neg at h
      obtain ⟨y, hyi, hyZ, hy⟩ := key i p hfin Z hZ
      refine ⟨⟨insert y p, hfin.insert y, mem_insert_of_mem y hxp, ?_, ?_⟩,
        subset_insert y p, y, mem_insert y p, hyi⟩
      · exact disjoint_insert_left.mpr ⟨hyZ, hdis⟩
      · intro j a ha b hb haj hbj
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · rfl
          · exact absurd haj (hy b hb (h b hb) j hbj)
        · rcases hb with rfl | hb
          · exact absurd hbj (hy a ha (h a ha) j haj)
          · exact hinv j a ha b hb haj hbj
  choose g hg1 hg2 using step
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  have q0 : Q {x} := by
    refine ⟨finite_singleton x, mem_singleton x, disjoint_singleton_left.mpr hx, ?_⟩
    intro i a ha b hb _ _
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
  let f : ℕ → {p : Set ℝ // Q p} := fun n => Nat.rec ⟨{x}, q0⟩ (fun n p => g (e n) p) n
  have fs : ∀ n, f (n + 1) = g (e n) (f n) := fun n => rfl
  have fmono : Monotone (fun n => (f n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    show (f n).1 ⊆ (f (n + 1)).1
    rw [fs]
    exact hg1 (e n) (f n)
  refine ⟨⋃ n, (f n).1, ⟨countable_iUnion fun n => (f n).2.1.countable, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨n, rfl⟩ := he i
    obtain ⟨a, ha, hai⟩ := hg2 (e n) (f n)
    rw [← fs] at ha
    refine ⟨a, ⟨hai, mem_iUnion.mpr ⟨n + 1, ha⟩⟩, ?_⟩
    rintro b ⟨hbi, hb⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hb
    have h1 : a ∈ (f (max m (n + 1))).1 := fmono (le_max_right m (n + 1)) ha
    have h2 : b ∈ (f (max m (n + 1))).1 := fmono (le_max_left m (n + 1)) hm
    exact (f (max m (n + 1))).2.2.2.2 (e n) b h2 a h1 hbi hai
  · exact mem_iUnion.mpr ⟨0, mem_singleton x⟩
  · exact disjoint_iUnion_left.mpr fun n => (f n).2.2.2.1

/-- the real line splits into blocks, by recursion along a well-order of least order type -/
lemma exists_split : ∃ P : Set (Set ℝ), (∀ p ∈ P, Good p) ∧ ⋃₀ P = Set.univ ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq ℝ
  have wf : WellFounded r := wo.wf
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Set ℝ, ∀ x, G x =
      if h : ∃ p, Good p ∧ x ∈ p ∧ Disjoint p (⋃ y : {y // r y x}, G y.1)
      then Classical.choose h else ∅ :=
    ⟨wf.fix (fun x IH =>
      if h : ∃ p, Good p ∧ x ∈ p ∧ Disjoint p (⋃ y : {y // r y x}, IH y.1 y.2)
      then Classical.choose h else ∅), fun x => wf.fix_eq _ x⟩
  have hGc : ∀ x, (G x).Countable := by
    intro x
    rw [hG x]
    split_ifs with h
    · exact (Classical.choose_spec h).1.1
    · exact countable_empty
  have hsmall : ∀ x, #(⋃ y : {y // r y x}, G y.1 : Set ℝ) < 𝔠 := by
    intro x
    have hlt : #{y // r y x} < 𝔠 := by
      have h1 := Cardinal.card_typein_lt (r := r) x hr
      rw [Ordinal.card_typein, mk_real] at h1
      exact h1
    calc #(⋃ y : {y // r y x}, G y.1 : Set ℝ)
        ≤ #{y // r y x} * ⨆ y : {y // r y x}, #(G y.1) := mk_iUnion_le _
      _ ≤ #{y // r y x} * ℵ₀ :=
          mul_le_mul' le_rfl (ciSup_le' fun y => le_aleph0_iff_set_countable.mpr (hGc y.1))
      _ < 𝔠 := mul_lt_of_lt aleph0_le_continuum hlt aleph0_lt_continuum
  have hmem : ∀ x, ∃ y, x ∈ G y := by
    intro x
    by_cases hx : x ∈ (⋃ y : {y // r y x}, G y.1 : Set ℝ)
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hx
      exact ⟨y.1, hy⟩
    · have h := exists_block x _ (hsmall x) hx
      refine ⟨x, ?_⟩
      rw [hG x, dif_pos h]
      exact (Classical.choose_spec h).2.1
  have hgood : ∀ x, (G x).Nonempty → Good (G x) := by
    intro x
    rw [hG x]
    split_ifs with h
    · exact fun _ => (Classical.choose_spec h).1
    · exact fun hne => absurd hne not_nonempty_empty
  have hdisj : ∀ x y, r y x → Disjoint (G x) (G y) := by
    intro x y hyx
    have hsub : G y ⊆ (⋃ y : {y // r y x}, G y.1 : Set ℝ) :=
      subset_iUnion (fun y : {y // r y x} => G y.1) ⟨y, hyx⟩
    rw [hG x]
    split_ifs with h
    · exact (Classical.choose_spec h).2.2.mono_right hsub
    · exact empty_disjoint _
  refine ⟨{p | p.Nonempty ∧ ∃ x, G x = p}, ?_, ?_, ?_⟩
  · rintro p ⟨hne, x, rfl⟩
    exact hgood x hne
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨y, hy⟩ := hmem x
    exact ⟨G y, ⟨⟨x, hy⟩, y, rfl⟩, hy⟩
  · rintro p ⟨-, a, rfl⟩ q ⟨-, b, rfl⟩ hne
    rcases trichotomous_of r a b with h | h | h
    · exact (hdisj b a h).symm
    · exact absurd (by rw [h]) hne
    · exact hdisj a b h

/-- small basic neighbourhoods are intersections of two subbasic sets -/
lemma small_nhd (a b x : ℝ) (hax : a < x) (hxb : x < b) :
    ∃ i j, x ∈ s i ∩ s j ∧ s i ∩ s j ⊆ Ioo a b := by
  obtain ⟨u1, h1, h2⟩ := exists_rat_btwn (max_lt hax (sub_one_lt x))
  obtain ⟨u2, h3, h4⟩ := exists_rat_btwn h2
  obtain ⟨w, h5, h6⟩ := exists_rat_btwn hxb
  have hau : a < (u1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1
  have hxu : x - 1 < (u1 : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
  refine ⟨(u1, w), (u2, w), ⟨Or.inl ⟨h2, h5, by linarith⟩, Or.inl ⟨h4, h5, by linarith⟩⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  rcases hy1 with hI | hW
  · exact ⟨lt_trans hau hI.1, lt_trans hI.2.1 h6⟩
  · rcases hy2 with hI | hW2
    · exact ⟨lt_trans hau (lt_trans h3 hI.1), lt_trans hI.2.1 h6⟩
    · have e := W_disj hW hW2
      have e1 : u1 = u2 := congrArg Prod.fst e
      rw [e1] at h3
      exact absurd h3 (lt_irrefl _)

lemma gen_eq : TopologicalSpace.generateFrom (range s) = (inferInstance : TopologicalSpace ℝ) := by
  apply le_antisymm
  · refine le_of_le_of_eq ?_ (OrderTopology.topology_eq_generate_intervals (α := ℝ)).symm
    apply le_generateFrom
    rintro t ⟨a, rfl | rfl⟩
    · rw [@isOpen_iff_forall_mem_open _ (TopologicalSpace.generateFrom (range s)) _]
      intro x hx
      obtain ⟨i, j, hmem, hsub⟩ := small_nhd a (x + 1) x hx (lt_add_one x)
      refine ⟨s i ∩ s j, fun y hy => (hsub hy).1, ?_, hmem⟩
      exact @IsOpen.inter _ (TopologicalSpace.generateFrom (range s)) _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨i, rfl⟩)
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, rfl⟩)
    · rw [@isOpen_iff_forall_mem_open _ (TopologicalSpace.generateFrom (range s)) _]
      intro x hx
      obtain ⟨i, j, hmem, hsub⟩ := small_nhd (x - 1) a x (sub_one_lt x) hx
      refine ⟨s i ∩ s j, fun y hy => (hsub hy).2, ?_, hmem⟩
      exact @IsOpen.inter _ (TopologicalSpace.generateFrom (range s)) _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨i, rfl⟩)
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, rfl⟩)
  · apply le_generateFrom
    rintro t ⟨i, rfl⟩
    exact isOpen_s i

end OMA.P_mo_359668

open OMA.P_mo_359668 in
theorem OMA.solution : type_of% @OMA.S_mo_359668.main := by
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_split
  refine ⟨Set.range s, P, ?_, gen_eq, ?_, hP2, hP3, ?_⟩
  · rintro t ⟨i, rfl⟩
    refine ⟨isOpen_s i, ?_⟩
    obtain ⟨y, hy, -⟩ := key i ∅ Set.finite_empty ∅ (by simpa using Cardinal.continuum_pos)
    exact ⟨y, hy⟩
  · rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨i, j, hmem, -⟩ := small_nhd (x - 1) (x + 1) x (sub_one_lt x) (lt_add_one x)
    exact ⟨s i, ⟨i, rfl⟩, hmem.1⟩
  · rintro t ⟨i, rfl⟩ p hp
    exact (hP1 p hp).2 i
