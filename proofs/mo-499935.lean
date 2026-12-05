import OMAStatements.S_mo_499935
import Mathlib
open OMA.S_mo_499935 Set Filter
open scoped Topology
private abbrev D := E 1
private noncomputable def j (b : Bool) (t : D) := jump (b,false) (t 0)
private noncomputable def p (b : Bool) (t : D) := (j b t).1
private lemma qp (b : Bool) : QPlot univ (p b) := by
 intro a _
 refine ⟨univ,isOpen_univ,mem_univ _,Subset.rfl,j b,?_,fun _ _ => rfl⟩
 intro c _
 exact ⟨univ,isOpen_univ,mem_univ _,Subset.rfl,Or.inr ⟨(b,false),fun t => t 0, (contDiff_apply ℝ ℝ 0).contDiffOn,fun _ _ => rfl⟩⟩
private lemma near (V : Set D) (h : IsOpen V) (hz : (0:D) ∈ V) : ∃ t ∈ V, t 0 ≠ 0 := by
 have hc : Continuous (fun r : ℝ => (fun _ : Fin 1 => r)) := continuous_pi fun _ => continuous_id
 have hn := (h.preimage hc).mem_nhds (show (0:ℝ) ∈ (fun r : ℝ => (fun _ : Fin 1 => r)) ⁻¹' V from hz)
 obtain ⟨e,he,hs⟩ := Metric.mem_nhds_iff.mp hn
 refine ⟨fun _ => e/2, hs ?_, by dsimp; linarith⟩
 simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos he)]
 linarith
private lemma smooth : SmoothAction := by
 intro g n U p hp a ha
 obtain ⟨V,hV,haV,hVU,hpV⟩ := hp a ha
 refine ⟨V,hV,haV,hVU,?_⟩
 rcases hpV with ⟨x,hx⟩ | ⟨x,f,hf,hx⟩
 · left; exact ⟨act g x, fun t ht => by simp [hx t ht]⟩
 · right; refine ⟨act g x,f,hf,?_⟩
   intro t ht
   change act g (p t) = _
   rw [hx t ht]
   obtain ⟨b,k⟩ := x
   by_cases he : f t = 0 <;> cases b <;> cases k <;> cases g <;> simp [jump,he,next,act]
private lemma free : FreeAction := by unfold FreeAction; decide
private lemma orbit : OrbitQuotient := by unfold OrbitQuotient; decide
private lemma nosec : ¬ LocalSection := by
 rintro ⟨W,hw,ho,s,hsec,hs⟩
 have ht : true ∈ W := by
  have h := ho 1 univ isOpen_univ _ (qp false)
  obtain ⟨t,ht,hn⟩ := near _ h ⟨mem_univ _,by simpa [p,j,jump] using hw⟩
  simpa [p,j,jump,hn,next] using ht.2
 have allW (b : Bool) : b ∈ W := by cases b <;> assumption
 have edge (b : Bool) : s (!b) = next (s b) := by
  have hp := hs 1 univ isOpen_univ _ (qp b) (fun t _ => allW _)
  obtain ⟨V,hV,h0,_,h⟩ := hp 0 (mem_univ _)
  have diff : s b ≠ s (!b) := by
   intro e
   have k := congrArg q e
   rw [hsec _ (allW _),hsec _ (allW _)] at k
   cases b <;> contradiction
  obtain ⟨t,ht,hn⟩ := near _ hV h0
  rcases h with ⟨x,h⟩ | ⟨x,f,hf,h⟩
  · exact (diff (by simpa [Function.comp_def,p,j,jump,hn,next] using (h 0 h0).trans (h t ht).symm)).elim
  · have z : f 0 = 0 := by
     by_contra hz
     have ev : ∀ᶠ u in 𝓝 (0:D), f u ≠ 0 := (hf.continuousOn.continuousAt (hV.mem_nhds h0)).eventually_ne hz
     obtain ⟨A,hA,ha,hzA⟩ := mem_nhds_iff.mp (Filter.inter_mem (hV.mem_nhds h0) ev)
     obtain ⟨u,hu,hu0⟩ := near A ha hzA
     have hh := hA hu
     have hne : f u ≠ 0 := hh.2
     have l : s b = next x := by simpa [Function.comp_def,p,j,jump,hz] using h 0 h0
     have r : s (!b) = next x := by simpa [Function.comp_def,p,j,jump,hu0,next,hne] using h u hh.1
     exact diff (l.trans r.symm)
    have hx : s b = x := by simpa [Function.comp_def,p,j,jump,z] using h 0 h0
    have hh := h t ht
    by_cases he : f t = 0
    · exact (diff (hx.trans (by simpa [Function.comp_def,p,j,jump,hn,next,he] using hh.symm))).elim
    · simpa [Function.comp_def,p,j,jump,hn,next,he,hx] using hh
 have a := edge false
 have c := edge true
 simp only [Bool.not_false,Bool.not_true] at a c
 rw [a] at c
 generalize s false = x at c
 obtain ⟨b,k⟩ := x
 cases b <;> cases k <;> contradiction
theorem OMA.solution : type_of% @OMA.S_mo_499935.main := by
 exact ⟨smooth,free,orbit,fun _ _ _ hp => hp,nosec⟩
