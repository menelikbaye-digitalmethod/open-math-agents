import OMAStatements.S_mo_515131
import Mathlib
open OMA.S_mo_515131
private lemma nofull (x : ℝ) : ¬ Holds (fun _ _ => true) x := by
  obtain ⟨a,ha,_⟩ := exists_rat_btwn (show x-1 < x by linarith)
  obtain ⟨b,hb,_⟩ := exists_rat_btwn (show x < x+1 by linarith)
  exact fun h => h a b rfl ⟨by linarith,hb⟩
private lemma sound {n} {X : Fin (n+1) → FC} {i m ws x} (h : Holds (cut X i m ws) x) :
    owner n m = i ∧ Holds (piece X m) x ∧ ∀ j < m, ¬ Holds (piece X j) x := by
  unfold cut at h
  split at h
  next ok =>
    refine ⟨ok.1, fun a b hab => h a b (by simp [hab]), ?_⟩
    intro j hj old
    let w := ws[j]!
    have hg : good (piece X j) w = true := List.all_eq_true.mp ok.2.2 j (List.mem_range.mpr hj)
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    apply old w.1 w.2.2.2 hg.1
    have hw : w ∈ ws := by
      dsimp [w]; rw [getElem!_pos ws j (by omega : j < ws.length)]; exact List.getElem_mem ..
    constructor
    · by_contra! hn
      obtain ⟨a,_,ha⟩ := exists_rat_btwn (show x-1 < x by linarith)
      apply h a w.2.1 _ ⟨ha,by exact lt_of_le_of_lt hn (by exact_mod_cast hg.2.1)⟩
      simp only [Bool.or_eq_true, List.any_eq_true]; right; exact ⟨w,hw,by simp⟩
    · by_contra! hn
      obtain ⟨b,hb,_⟩ := exists_rat_btwn (show x < x+1 by linarith)
      apply h w.2.2.1 b _ ⟨lt_of_lt_of_le (by exact_mod_cast hg.2.2) hn,hb⟩
      simp only [Bool.or_eq_true, List.any_eq_true]; right; exact ⟨w,hw,by simp⟩
  next => exact (nofull x h).elim
private lemma complete {n} {X : Fin (n+1) → FC} {m x} (hm : Holds (piece X m) x)
    (hp : ∀ j < m, ¬ Holds (piece X j) x) : Mem (refineCode X (owner n m)) x := by
  classical
  have cert (j : Fin m) : ∃ w : Box, good (piece X j.val) w = true ∧ (w.2.1 : ℝ) < x ∧ x < (w.2.2.1 : ℝ) := by
    have hh := hp j j.isLt
    simp only [Holds, not_forall, not_not] at hh
    obtain ⟨a,b,hab,ha,hb⟩ := hh
    obtain ⟨u,hu,hux⟩ := exists_rat_btwn ha
    obtain ⟨v,hxv,hv⟩ := exists_rat_btwn hb
    exact ⟨(a,u,v,b),by simp [good,hab,show a < u by exact_mod_cast hu,show v < b by exact_mod_cast hv],hux,hxv⟩
  choose f hf using cert
  let ws := List.ofFn f
  refine ⟨Encodable.encode (m,ws), ?_⟩
  simp only [refineCode, Encodable.encodek, Option.getD_some, ws]
  have hall : (List.range m).all (fun j => good (piece X j) (List.ofFn f)[j]!) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj' := List.mem_range.mp hj
    simpa [getElem!_pos, hj'] using (hf ⟨j,hj'⟩).1
  intro a b hab hx
  simp only [cut, List.length_ofFn, hall, and_self, if_true, Bool.or_eq_true, List.any_eq_true] at hab
  rcases hab with ha|⟨w,hw,hh⟩
  · exact hm a b ha hx
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    simp only [decide_eq_true_eq] at hh
    rcases hh with h|h
    · have hh' := (hf j).2.1; have : (b : ℝ) ≤ ((f j).2.1 : ℝ) := by exact_mod_cast h
      linarith [hx.2]
    · have hh' := (hf j).2.2; have : ((f j).2.2.1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
      linarith [hx.1]
theorem OMA.solution : type_of% @OMA.S_mo_515131.main := by
  classical
  intro n X cover
  have extract {i x} (h : Mem (refineCode X i) x) : ∃ m, owner n m = i ∧ Holds (piece X m) x ∧ ∀ j < m, ¬ Holds (piece X j) x := by
    obtain ⟨s,hs⟩ := h
    exact ⟨_, sound hs⟩
  constructor
  · intro i x h
    obtain ⟨m,rfl,hm,_⟩ := extract h
    exact ⟨_,hm⟩
  · intro x
    obtain ⟨i,k,hk⟩ := cover x
    have he : ∃ m, Holds (piece X m) x := by
      refine ⟨i.val + (n+1)*k, ?_⟩
      simpa [piece,owner,Nat.mod_eq_of_lt i.isLt,Nat.add_mul_div_left _ _ (Nat.zero_lt_succ n),Nat.div_eq_of_lt i.isLt] using hk
    let m := Nat.find he
    have hm : Holds (piece X m) x := Nat.find_spec he
    have hp : ∀ j < m, ¬ Holds (piece X j) x := fun j hj => Nat.find_min he hj
    refine ⟨owner n m,complete hm hp,?_⟩
    intro l hl
    obtain ⟨t,rfl,ht,htp⟩ := extract hl
    have : t = m := by rcases lt_trichotomy t m with h|h|h; exacts [(hp _ h ht).elim,h,(htp _ h hm).elim]
    rw [this]
