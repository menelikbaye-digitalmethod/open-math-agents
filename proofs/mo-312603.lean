import OMAStatements.S_mo_312603
import Mathlib

open Set MeasureTheory Filter OMA.S_mo_312603
open scoped ENNReal

private abbrev M := Bool × Bool × Bool

private def win : M → M → M
  | (p1, p2, p3), (q1, q2, q3) =>
    if !p2 && p3 then if !q1 && q2 then (false, true, true) else (true, false, true)
    else if !p1 && p2 then if (q3 && !(q1 && q2)) || (p3 && !q1 && q2) then (false, true, true) else (true, true, false)
    else if !q2 && q3 then (true, false, true) else (true, true, false)

private def cnt (p : M) := p.1.toNat + p.2.1.toNat + p.2.2.toNat
private def scr (p q : M) := cnt (p.1 && q.1, p.2.1 && q.2.1, p.2.2 && q.2.2)

private lemma fr : ∀ a b x : M, cnt (win a b) = 2 ∧ cnt a ≤ scr a (win a b) + scr a (win a b) ∧
    cnt b ≤ scr b (win a b) + scr b (win a b) ∧ scr a (win x b) ≤ scr a (win a b) ∧ scr b (win a x) ≤ scr b (win a b) := by
  decide

private inductive Stp {α : Type} : (ℝ → α) → Prop
  | c (v : α) : Stp fun _ => v
  | k (t : ℝ) {f g : ℝ → α} : Stp f → Stp g → Stp fun x => if x ≤ t then f x else g x

private lemma sm {α β : Type} (u : α → β) {f : ℝ → α} (hf : Stp f) : Stp fun x => u (f x) := by
  induction hf with
  | c _ => exact .c _
  | k t _ _ l r => convert Stp.k t l r using 1; ext x; by_cases hx : x ≤ t <;> simp [hx]

private lemma sm2 {α β γ : Type} (u : α → β → γ) {f : ℝ → α} {g : ℝ → β} (hf : Stp f) (hg : Stp g) : Stp fun x => u (f x) (g x) := by
  induction hf with
  | c v => exact sm (u v) hg
  | k t _ _ l r => convert Stp.k t l r using 1; ext x; by_cases hx : x ≤ t <;> simp [hx]

private lemma ssh {α : Type} {f : ℝ → α} (hf : Stp f) (d : ℝ) : Stp fun x => f (x + d) := by
  induction hf with
  | c _ => exact .c _
  | k t _ _ l r => convert Stp.k (t - d) l r using 1; ext x; simp only [le_sub_iff_add_le]

private lemma smea {α : Type} [MeasurableSpace α] {f : ℝ → α} (hf : Stp f) : Measurable f := by
  induction hf with
  | c _ => exact measurable_const
  | k _ _ _ l r => exact Measurable.ite measurableSet_Iic l r

private def sp (f : ℝ → Bool) : Set ℝ := {x | f x = true}
private noncomputable abbrev h3 : ℝ := 1 / 3
private noncomputable def msk (f : ℝ → Bool) (x : ℝ) : M := (f x, f (x + h3), f (x + 2 * h3))
private noncomputable def tl (v : ℝ → M) (y : ℝ) : Bool :=
  if y ≤ h3 then (v y).1 else if y ≤ 2 * h3 then (v (y - h3)).2.1 else (v (y - 2 * h3)).2.2
private noncomputable def out (f g : ℝ → Bool) := tl fun x => win (msk f x) (msk g x)
private noncomputable def ms (f : ℝ → Bool) := volume (Ioc (0 : ℝ) 1 ∩ sp f)

private lemma mskS {f : ℝ → Bool} (hf : Stp f) : Stp (msk f) := sm2 Prod.mk hf (sm2 Prod.mk (ssh hf h3) (ssh hf (2 * h3)))

private lemma outS {f g : ℝ → Bool} (hf : Stp f) (hg : Stp g) : Stp (out f g) :=
  let hv := sm2 win (mskS hf) (mskS hg)
  .k h3 (sm Prod.fst hv) (.k (2 * h3) (by simpa [sub_eq_add_neg] using sm (fun p : M => p.2.1) (ssh hv (-h3)))
    (by simpa [sub_eq_add_neg] using sm (fun p : M => p.2.2) (ssh hv (-(2 * h3)))))

private lemma tm (v : ℝ → M) {x : ℝ} (hx : x ∈ Ioc 0 h3) : msk (tl v) x = v x := by
  obtain ⟨h0, h1⟩ := hx
  simp only [msk, tl, if_pos h1, if_neg (show ¬x + h3 ≤ h3 by linarith), if_pos (show x + h3 ≤ 2 * h3 by linarith),
    if_neg (show ¬x + 2 * h3 ≤ h3 by dsimp [h3] at *; linarith), if_neg (show ¬x + 2 * h3 ≤ 2 * h3 by linarith),
    add_sub_cancel_right, Prod.mk.eta]

private lemma fib {f : ℝ → Bool} (hf : Stp f) : ms f = ∫⁻ x in Ioc 0 h3, (cnt (msk f x) : ℝ≥0∞) := by
  let u (y : ℝ) : ℝ≥0∞ := (f y).toNat
  have hu : Measurable u := smea (sm (fun b : Bool => (b.toNat : ℝ≥0∞)) hf)
  have hu1 : Measurable fun x => u (x + h3) := smea (sm (fun b : Bool => (b.toNat : ℝ≥0∞)) (ssh hf h3))
  have sh (d : ℝ) : (∫⁻ x in Ioc 0 h3, u (x + d)) = ∫⁻ y in Ioc d (h3 + d), u y := by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) d).restrict_preimage_emb (measurableEmbedding_addRight d) (Ioc d (h3 + d))
    rw [show (fun x : ℝ => x + d) ⁻¹' Ioc d (h3 + d) = Ioc 0 h3 by ext x; simp] at hp
    exact hp.lintegral_comp_emb (measurableEmbedding_addRight d) u
  have aspl {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : (∫⁻ y in Ioc a c, u y) = (∫⁻ y in Ioc a b, u y) + ∫⁻ y in Ioc b c, u y := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have mi : ms f = ∫⁻ y in Ioc (0 : ℝ) 1, u y := by
    have smf : MeasurableSet (sp f) := smea hf (measurableSet_singleton true)
    rw [show u = (sp f).indicator (1 : ℝ → ℝ≥0∞) by ext y; cases h : f y <;> simp [u, indicator, sp, h],
      lintegral_indicator_one smf, Measure.restrict_apply smf]; simp [ms, inter_comm]
  simp_rw [show ∀ x, (cnt (msk f x) : ℝ≥0∞) = u x + u (x + h3) + u (x + 2 * h3) from fun x => by simp [u, cnt, msk]]
  have hu12 : Measurable fun x => u x + u (x + h3) := hu.add hu1
  rw [lintegral_add_left hu12, lintegral_add_left hu, sh h3, sh (2 * h3), mi,
    show h3 + h3 = 2 * h3 by ring, show h3 + 2 * h3 = 1 by norm_num [h3],
    aspl (a := 0) (b := 2 * h3) (c := 1) (by norm_num [h3]) (by norm_num [h3]),
    aspl (a := 0) (b := h3) (c := 2 * h3) (by norm_num [h3]) (by norm_num [h3])]

private lemma fms {f g : ℝ → Bool} (hf : Stp f) (hg : Stp g) : ms (out f g) = ENNReal.ofReal (2 / 3) := by
  rw [fib (outS hf hg), show (∫⁻ x in Ioc 0 h3, (cnt (msk (out f g) x) : ℝ≥0∞)) = ∫⁻ _ in Ioc 0 h3, (2 : ℝ≥0∞) from
    lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h3))] with x hx
      rw [out, tm _ hx, (fr (msk f x) (msk g x) (msk f x)).1]; norm_num),
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma rlz {f : ℝ → Bool} (hf : Stp f) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t : Set ℝ, (t = ∅ ∨ Piece t) ∧ (Ioc a b ∩ sp f : Set ℝ) =ᵐ[volume] t := by
  induction hf generalizing a b with
  | c v =>
    cases v
    · exact ⟨∅, Or.inl rfl, by simp [sp]⟩
    · exact ⟨Icc a b, Or.inr (.interval ha hab hb), by simpa [sp] using (Ioc_ae_eq_Icc (a := a) (b := b) (μ := volume))⟩
  | @k t f g _ _ il ir =>
    by_cases hta : t ≤ a
    · rw [show Ioc a b ∩ sp (fun x => if x ≤ t then f x else g x) = Ioc a b ∩ sp g by
        ext x; simp only [mem_inter_iff, mem_Ioc, sp, mem_ofPred_eq]
        by_cases hx : a < x ∧ x ≤ b <;> simp [hx, show a < x → ¬x ≤ t from fun h => not_le.2 (hta.trans_lt h)]]
      exact ir ha hab hb
    by_cases hbt : b ≤ t
    · rw [show Ioc a b ∩ sp (fun x => if x ≤ t then f x else g x) = Ioc a b ∩ sp f by
        ext x; simp only [mem_inter_iff, mem_Ioc, sp, mem_ofPred_eq]
        by_cases hx : a < x ∧ x ≤ b <;> simp [hx, show x ≤ b → x ≤ t from fun h => h.trans hbt]]
      exact il ha hab hb
    have ⟨u, hu, eu⟩ := il ha (lt_of_not_ge hta) ((lt_of_not_ge hbt).le.trans hb)
    have ⟨v, hv, ev⟩ := ir (ha.trans (lt_of_not_ge hta).le) (lt_of_not_ge hbt) hb
    refine ⟨u ∪ v, ?_, ?_⟩
    · rcases hu with rfl | hu; · simpa using hv
      rcases hv with rfl | hv; · simpa using Or.inr hu
      exact Or.inr (.union hu hv)
    · rw [show Ioc a b ∩ sp (fun x => if x ≤ t then f x else g x) = Ioc a t ∩ sp f ∪ Ioc t b ∩ sp g by
        ext x; simp only [mem_union, mem_inter_iff, mem_Ioc, sp, mem_ofPred_eq]; split <;> grind]
      exact eu.union ev

theorem OMA.solution : type_of% @OMA.S_mo_312603.main := by
  have inp {s : Set ℝ} (hs : Piece s) : ∃ f : ℝ → Bool, Stp f ∧ sp f =ᵐ[volume] s := by
    induction hs with
    | @interval a b _ _ _ =>
      refine ⟨fun x => if x ≤ a then false else if x ≤ b then true else false, .k a (.c _) (.k b (.c _) (.c _)), ?_⟩
      rw [show sp (fun x => if x ≤ a then false else if x ≤ b then true else false) = Ioc a b by ext x; simp [sp, mem_Ioc, not_le]]
      exact Ioc_ae_eq_Icc
    | union _ _ l r =>
      have ⟨f, hf, ef⟩ := l; have ⟨g, hg, eg⟩ := r
      exact ⟨_, sm2 (· || ·) hf hg, by simpa [sp, Set.union_def] using ef.union eg⟩
  have bnd {s : Set ℝ} (hs : Piece s) : s ⊆ Icc 0 1 := by
    induction hs with | interval ha _ hb => exact Icc_subset_Icc ha hb | union _ _ l r => exact union_subset l r
  have pos {s : Set ℝ} (hs : Piece s) : 0 < volume s := by
    induction hs with
    | interval _ hab _ => simpa [Real.volume_Icc] using ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    | union _ _ l _ => exact l.trans_le (measure_mono subset_union_left)
  let mod (A : Report) := (inp A.2).choose
  have modS (A : Report) : Stp (mod A) := (inp A.2).choose_spec.1
  have modE (A : Report) : sp (mod A) =ᵐ[volume] A.1 := (inp A.2).choose_spec.2
  have wex (A B : Report) : ∃ S : Report, (Ioc (0 : ℝ) 1 ∩ sp (out (mod A) (mod B)) : Set ℝ) =ᵐ[volume] S.1 := by
    have ⟨s, hs, he⟩ := rlz (outS (modS A) (modS B)) (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    rcases hs with rfl | hs
    · have hh := measure_congr he; change ms (out (mod A) (mod B)) = volume (∅ : Set ℝ) at hh
      rw [fms (modS A) (modS B), measure_empty] at hh; norm_num at hh
    exact ⟨⟨s, hs⟩, he⟩
  let F (A B : Report) : Report := (wex A B).choose
  have wE (A B : Report) : (Ioc (0 : ℝ) 1 ∩ sp (out (mod A) (mod B)) : Set ℝ) =ᵐ[volume] (F A B).1 := (wex A B).choose_spec
  have ut (A B C : Report) : volume (A.1 ∩ (F B C).1) = ms fun x => mod A x && out (mod B) (mod C) x := by
    rw [← measure_congr ((modE A).inter (wE B C))]; unfold ms; congr 1; ext x; simp [sp, and_left_comm]
  have ims (A : Report) : ms (mod A) = volume A.1 := by
    have he : (Ioc (0 : ℝ) 1 ∩ sp (mod A) : Set ℝ) =ᵐ[volume] (Icc 0 1 ∩ A.1 : Set ℝ) := Ioc_ae_eq_Icc.inter (modE A)
    rw [inter_eq_right.2 (bnd A.2)] at he; exact measure_congr he
  have mle {f g : ℝ → Bool} (hf : Stp f) (hg : Stp g) (H : ∀ x ∈ Ioc 0 h3, cnt (msk f x) ≤ cnt (msk g x)) : ms f ≤ ms g := by
    rw [fib hf, fib hg]; apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h3))] with x hx
    exact_mod_cast H x hx
  have ml2 {f g : ℝ → Bool} (hf : Stp f) (hg : Stp g) (H : ∀ x ∈ Ioc 0 h3, cnt (msk f x) ≤ cnt (msk g x) + cnt (msk g x)) :
      ms f ≤ ms g + ms g := by
    rw [fib hf, fib hg, ← lintegral_add_left (smea (sm (fun p => (cnt p : ℝ≥0∞)) (mskS hg)))]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h3))] with x hx
    exact_mod_cast H x hx
  have um (f g k : ℝ → Bool) {x : ℝ} (hx : x ∈ Ioc 0 h3) : cnt (msk (fun y => f y && out g k y) x) = scr (msk f x) (win (msk g x) (msk k x)) := by
    change scr (msk f x) (msk (out g k) x) = _; rw [out, tm _ hx]
  refine ⟨F, fun A B => ⟨fun hw => ?_, ?_, ?_, fun X => ⟨?_, ?_⟩⟩⟩
  · have he := measure_congr (wE A B); change ms (out (mod A) (mod B)) = _ at he
    rw [fms (modS A) (modS B), hw, Real.volume_Icc] at he; norm_num at he
  · rw [ut]; refine lt_of_not_ge fun hn => (pos A.2).not_ge ?_
    have H := ml2 (modS A) (sm2 (· && ·) (modS A) (outS (modS A) (modS B))) fun x hx => by
      rw [um _ _ _ hx]; exact (fr _ _ (msk (mod A) x)).2.1
    rwa [ims, le_zero_iff.1 hn, add_zero] at H
  · rw [ut]; refine lt_of_not_ge fun hn => (pos B.2).not_ge ?_
    have H := ml2 (modS B) (sm2 (· && ·) (modS B) (outS (modS A) (modS B))) fun x hx => by
      rw [um _ _ _ hx]; exact (fr _ _ (msk (mod A) x)).2.2.1
    rwa [ims, le_zero_iff.1 hn, add_zero] at H
  · rw [ut A X B, ut A A B]; exact mle (sm2 (· && ·) (modS A) (outS (modS X) (modS B))) (sm2 (· && ·) (modS A) (outS (modS A) (modS B)))
      fun x hx => by rw [um _ _ _ hx, um _ _ _ hx]; exact (fr _ _ _).2.2.2.1
  · rw [ut B A X, ut B A B]; exact mle (sm2 (· && ·) (modS B) (outS (modS A) (modS X))) (sm2 (· && ·) (modS B) (outS (modS A) (modS B)))
      fun x hx => by rw [um _ _ _ hx, um _ _ _ hx]; exact (fr _ _ _).2.2.2.2
