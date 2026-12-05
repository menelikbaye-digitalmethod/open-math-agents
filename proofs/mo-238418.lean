import OMAStatements.S_mo_238418
import Mathlib
open OMA.S_mo_238418 Real Set
private theorem reflReg {p} (hp : Regular p) : Regular (fun x => π - p x) := by
  refine ⟨fun x hx => analyticAt_const.sub (hp.1 x hx), fun n => ?_⟩
  have eqn (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : iteratedDeriv n (fun y => π - p y) x = (if n = 0 then π else 0) - iteratedDeriv n p x := by
    rw [iteratedDeriv_fun_sub contDiffAt_const ((hp.1 x hx).contDiffAt), iteratedDeriv_const]
  rcases hp.2 n with h|h
  · right; intro x hx y hy hxy; rw [eqn x hx, eqn y hy]; exact sub_le_sub_left (h hx hy hxy) _
  · left; intro x hx y hy hxy; rw [eqn x hx, eqn y hy]; exact sub_le_sub_left (h hx hy hxy) _
private theorem noUnique (f : ℝ → ℝ) : ¬ UniqueFactor f := by
  rintro ⟨A,p,⟨ha,hp,hf⟩,hu⟩
  have hr : Factors f A (fun x => π - p x) := ⟨ha,reflReg hp,by simpa only [sin_pi_sub] using hf⟩
  obtain ⟨m,hm⟩ := (hu _ _ hr).2
  have hc (x : ℝ) (hx : 0 < x) : p x = p 1 := by
    have h := hm x hx; have h' := hm 1 (by norm_num); linarith
  let c := arcsin (sin (p 1) / 2)
  have hs : sin c = sin (p 1)/2 := sin_arcsin (by linarith [neg_one_le_sin (p 1)]) (by linarith [sin_le_one (p 1)])
  have hb : Regular (fun x => A x + A x) := by
    refine ⟨fun x hx => (ha.1 x hx).add (ha.1 x hx), fun n => ?_⟩
    have e (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) := iteratedDeriv_fun_add (n := n) ((ha.1 x hx).contDiffAt) ((ha.1 x hx).contDiffAt)
    rcases ha.2 n with h|h
    · left; intro x hx y hy hxy; rw [e x hx,e y hy]; exact add_le_add (h hx hy hxy) (h hx hy hxy)
    · right; intro x hx y hy hxy; rw [e x hx,e y hy]; exact add_le_add (h hx hy hxy) (h hx hy hxy)
  have hq : Regular (fun _ : ℝ => c) := by
    refine ⟨fun _ _ => analyticAt_const, fun n => Or.inl ?_⟩
    intro x hx y hy hxy; simp only [iteratedDeriv_const]; exact le_rfl
  have hnew : Factors f (fun x => A x + A x) (fun _ => c) := by
    refine ⟨hb,hq,fun x hx => ⟨add_pos (hf x hx).1 (hf x hx).1, ?_⟩⟩
    rw [(hf x hx).2,hc x hx,hs]; ring
  have he := (hu _ _ hnew).1 (show (1:ℝ) ∈ Ioi 0 by norm_num)
  dsimp at he; linarith [(hf 1 (by norm_num)).1]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238418.main) := by
  intro h
  exact noUnique _ (h.1 1 (by norm_num))
