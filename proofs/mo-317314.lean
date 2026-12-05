import OMAStatements.S_mo_317314
import Mathlib
open OMA.S_mo_317314 Set Filter Topology
private theorem peak {m n} (c : Co m n) : ∃ z, disk z ∧ ∀ w, disk w → ‖val c w‖ ≤ ‖val c z‖ := by
  let D := Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0:ℂ) 1)
  have hD : ∀ z, z ∈ D ↔ disk z := by simp [D, Set.mem_pi, disk, Metric.mem_closedBall]
  have hc : IsCompact D := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hn : D.Nonempty := ⟨0, (hD _).2 (by simp [disk])⟩
  have hcont : Continuous (fun z => ‖val c z‖) := by unfold val; fun_prop
  obtain ⟨z,hz,H⟩ := hc.exists_isMaxOn hn hcont.continuousOn
  exact ⟨z,(hD _).1 hz,fun w hw => H ((hD _).2 hw)⟩
private theorem monoMaj {m n} (c : Co m n) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : maj c x ≤ maj c y := by
  apply Finset.sum_le_sum; intro a _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) (norm_nonneg _)
private theorem atZero {m n} (c : Co m n) : maj c 0 = ‖val c 0‖ := by
  classical
  let b : Ind m n := ⟨0,by simp⟩
  have h (a : Ind m n) (ha : a ≠ b) : ∃ j, (a.val j : ℕ) ≠ 0 := by
    by_contra! H; apply ha; apply Subtype.ext; funext j; apply Fin.ext; exact H j
  unfold maj val
  rw [Finset.sum_eq_single b, Finset.sum_eq_single b] <;> try simp [b]
  · intro a ha hab; right; obtain ⟨j,hj⟩ := h ⟨a,ha⟩ (fun e => hab (congrArg Subtype.val e)); apply Finset.prod_eq_zero (Finset.mem_univ j); exact zero_pow hj |>.symm.symm; 
  · intro a ha hab; right; by_contra! hh; exact hab (funext hh)
private theorem gz (m n : ℕ) : good m n 0 := fun c => ⟨0,by simp [disk], (atZero c).le⟩
private theorem down {m n} {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : good m n y) : good m n x := by
  intro c; obtain ⟨z,hz,H⟩ := hy c; exact ⟨z,hz,(monoMaj c hx h).trans H⟩
private theorem sample {m n k} (hm : 0 < m) (hn : 0 < n) : ∃ c t, query m n k c t := by
  classical
  let S := {r : ℝ | r ∈ Icc 0 1 ∧ good m n r}
  have hz : (0:ℝ) ∈ S := ⟨⟨le_rfl,zero_le_one⟩,gz _ _⟩
  have hb : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  let R := sSup S
  have h0 : 0 ≤ R := le_csSup hb hz
  have h1 : R ≤ 1 := csSup_le ⟨_,hz⟩ fun _ h => h.1.2
  have below {x : ℝ} (hx : 0 ≤ x) (h : x < R) : good m n x := by
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup ⟨_,hz⟩ h
    exact down hx hxy.le hy.2
  let e := 1 / ((k:ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have finish {c : Co m n} {t : ℝ} (hc : ∃ a, c a ≠ 0 ∧ 0 < ∑ j, (a.val j : ℕ)) (ht : t ∈ Icc 0 1) (hRt : R ≤ t) (hte : t < R + e) (H : ∃ z, disk z ∧ maj c t = ‖val c z‖ ∧ ∀ w, disk w → ‖val c w‖ ≤ ‖val c z‖) : query m n k c t := by
    refine ⟨hc,ht,H,fun r hr hg => (le_csSup hb (show r ∈ S from ⟨hr,hg⟩)).trans hRt,?_⟩
    change good m n (max 0 (t-e)); rcases le_total (t-e) 0 with h|h
    · simpa [max_eq_left h] using gz m n
    · rw [max_eq_right h]; apply below h; linarith
  by_cases hR : R = 1
  · let j : Fin n := ⟨0,hn⟩
    let v : Fin n → Fin (m+1) := fun i => if i = j then ⟨1,by omega⟩ else 0
    have hv : ∑ i, (v i : ℕ) = 1 := by simp [v, apply_ite Fin.val]
    let a : Ind m n := ⟨v, hv.trans_le hm⟩
    let c : Co m n := Pi.single a 1
    have ha : ∑ i, (a.val i : ℕ) = 1 := hv
    refine ⟨c,1,finish ⟨a,by simp [c],by omega⟩ ⟨zero_le_one,le_rfl⟩ h1 (by linarith) ⟨1,by simp [disk],?_,?_⟩⟩
    · simp [maj,val,c,Pi.single_apply, apply_ite norm]
    · intro w hw; simp [val,c,Pi.single_apply, norm_prod]; apply Finset.prod_le_one <;> intros <;> first | positivity | exact pow_le_one₀ (norm_nonneg _) (hw _)
  · let u := min 1 (R + e/2)
    have hu : R < u := lt_min (lt_of_le_of_ne h1 hR) (by linarith)
    have hu1 : u ≤ 1 := min_le_left _ _
    have hue : u < R + e := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hbad : ¬ good m n u := fun h => hu.not_ge (le_csSup hb (show u ∈ S from ⟨⟨h0.trans hu.le,hu1⟩,h⟩))
    unfold good at hbad; push_neg at hbad
    obtain ⟨c,hc⟩ := hbad
    obtain ⟨z,hz',H⟩ := peak c
    have htop := hc z hz'
    have hbot : maj c 0 ≤ ‖val c z‖ := (atZero c).le.trans (H 0 (by simp [disk]))
    have cont : Continuous (maj c) := by unfold maj; fun_prop
    obtain ⟨t,ht,htv⟩ := intermediate_value_Icc (h0.trans hu.le) cont.continuousOn ⟨hbot,htop.le⟩
    have nonc : ∃ a, c a ≠ 0 ∧ 0 < ∑ j, (a.val j : ℕ) := by
      by_contra! HH
      have heq : maj c u = maj c 0 := by
        apply Finset.sum_congr rfl; intro a _; by_cases ha : c a = 0
        · simp [ha]
        · simp [Nat.eq_zero_of_le_zero (HH a ha)]
      linarith
    have strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : maj c x < maj c y := by
      obtain ⟨a,ha,hp⟩ := nonc
      apply Finset.sum_lt_sum
      · intro i _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (norm_nonneg _)
      · exact ⟨a,Finset.mem_univ _,mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hp.ne') (norm_pos_iff.mpr ha)⟩
    have hRt : R ≤ t := by
      by_contra! h
      obtain ⟨w,hw,hw'⟩ := below (x := (t+R)/2) (by linarith [ht.1]) (by linarith) c
      have := strict ht.1 (show t < (t+R)/2 by linarith); linarith [H w hw]
    exact ⟨c,t,finish nonc ⟨ht.1,ht.2.trans hu1⟩ hRt (ht.2.trans_lt hue) ⟨z,hz',htv,H⟩⟩
theorem OMA.solution : type_of% @OMA.S_mo_317314.main := by
  intro m n hm hn; refine ⟨fun _ => sample hm hn,?_⟩; intro c t H
  have hb : BddAbove {r : ℝ | r ∈ Icc 0 1 ∧ good m n r} := ⟨1,fun _ h => h.1.2⟩
  have lo (k) : radius m n ≤ t k := csSup_le ⟨0,⟨le_rfl,zero_le_one⟩,gz _ _⟩ (fun r h => (H k).2.2.2.1 r h.1 h.2)
  have hi (k) : t k ≤ radius m n + 1/((k:ℝ)+1) := by
    have hg := (H k).2.2.2.2
    have hh := le_csSup hb (show max 0 (t k - 1/((k:ℝ)+1)) ∈ {r : ℝ | r ∈ Icc 0 1 ∧ good m n r} from ⟨⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (by positivity)).trans (H k).2.1.2)⟩,hg⟩)
    change _ ≤ radius m n at hh; linarith [le_max_right 0 (t k - 1/((k:ℝ)+1))]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ lo hi
  simpa using (tendsto_const_nhds (x := radius m n)).add (tendsto_one_div_add_atTop_nhds_zero_nat)
