import OMAStatements.S_mo_377440
import Mathlib
open OMA.S_mo_377440
 theorem OMA.solution : type_of% @OMA.S_mo_377440.main := by
  classical
  intro k hk hu A inst S ⟨Y, liftY, images⟩ c hc
  have larger (i : Idx k) : ∃ j : Idx k, i < j := by
    have hl := Cardinal.isSuccLimit_ord (le_of_lt hu)
    exact ⟨⟨Order.succ i.val, hl.succ_lt i.property⟩, Order.lt_succ i.val⟩
  let s := fun i => (larger i).choose
  have hs (i) : i < s i := (larger i).choose_spec
  let b := fun i => c i (s i) (hs i)
  have mem (i j) (h : i < j) : b i - c i j h ∈ Y i := by
    obtain ⟨l, hl⟩ := larger (max (s i) j)
    have p : s i < l := (le_max_left (s i) j).trans_lt hl
    have q : j < l := (le_max_right (s i) j).trans_lt hl
    have e : b i - c i j h = S.f i j h.le (c j l q) - S.f i (s i) (hs i).le (c (s i) l p) := by
      dsimp [b]; have e₁ := hc i (s i) l (hs i) p; have e₂ := hc i j l h q; abel_nf at *; grind
    rw [e]; exact (Y i).sub_mem (images i j h (c j l q)) (images i (s i) (hs i) (c (s i) l p))
  let P (j : Idx k) (a : ∀ i, i < j → A i) (x : A j) := x - b j ∈ Y j ∧ ∀ i (h : i < j), S.f i j h.le x = a i h - c i j h
  let step (j : Idx k) (a : ∀ i, i < j → A i) : A j := if H : ∃ x, P j a x then H.choose else 0
  let wf : WellFounded ((· < ·) : Idx k → Idx k → Prop) := wellFounded_lt
  let x := wf.fix step
  have good (j) : P j (fun i _ => x i) (x j) := by
    induction j using wf.induction with
    | h j ih =>
      let d := fun i (h : i < j) => x i - c i j h - S.f i j h.le (b j)
      have dm i h : d i h ∈ Y i := by
        have m := (Y i).add_mem (ih i h).1 (mem i j h)
        exact (Y i).sub_mem (by simpa only [sub_add_sub_cancel] using m) (images i j h (b j))
      have dc i l (h : i < l) (g : l < j) : S.f i l h.le (d l g) = d i (h.trans g) := by
        dsimp [d]; rw [map_sub, map_sub, S.comp, (ih l g).2 i h, hc i l j h g]; abel
      obtain ⟨y, hy, ey⟩ := liftY j d dm dc
      have H : ∃ z, P j (fun i _ => x i) z := by
        refine ⟨y + b j, by simpa using hy, ?_⟩
        intro i h; rw [map_add, ey i h]; dsimp [d]; abel
      change P j _ (wf.fix step j); rw [wf.fix_eq]; change P j _ (step j (fun i _ => x i)); simp only [step, dif_pos H]; exact H.choose_spec
  refine ⟨x, ?_⟩; intro i j h; rw [(good j).2 i h]; abel
