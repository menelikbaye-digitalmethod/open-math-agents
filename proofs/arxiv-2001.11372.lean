import OMAStatements.S_arxiv_2001_11372
import Mathlib
open OMA.S_arxiv_2001_11372
private theorem sw (i x : ℕ) : Equiv.swap i (i+1) x = if x = i then i+1 else if x = i+1 then i else x := by simp [Equiv.swap_apply_def]
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11372.main := by
  classical
  intro l m _ t u ht hu
  let n := (skewCells l m).card
  have bounds {v : skewCells l m → ℕ} (h : IsStandard l m v) (c) : 1 ≤ v c ∧ v c ≤ n := h.1.1 (Set.mem_univ c)
  have build (k : ℕ) (hk : k ≤ n) : ∃ v, Relation.ReflTransGen (Step l m) t v ∧ IsStandard l m v ∧ ∀ c, u c ≤ k → v c = u c := by
    induction k with
    | zero => exact ⟨t, .refl, ht, fun c h => by have := bounds hu c; omega⟩
    | succ k ih =>
      obtain ⟨v,p,hv,f⟩ := ih (by omega)
      obtain ⟨a,_,ha⟩ := hu.1.2.2 (show k+1 ∈ Set.Icc 1 (skewCells l m).card from ⟨by omega,hk⟩)
      have loop (d : ℕ) (v : skewCells l m → ℕ) (p : Relation.ReflTransGen (Step l m) t v) (hv : IsStandard l m v) (f : ∀ c, u c ≤ k → v c = u c) (hd : v a = k+1+d) : ∃ w, Relation.ReflTransGen (Step l m) t w ∧ IsStandard l m w ∧ ∀ c, u c ≤ k+1 → w c = u c := by
        induction d generalizing v with
        | zero =>
          refine ⟨v,p,hv,fun c hc => ?_⟩
          by_cases h : u c ≤ k
          · exact f c h
          · have e : c = a := hu.1.2.1 (Set.mem_univ _) (Set.mem_univ _) (by omega)
            subst c; omega
        | succ d ih =>
          let i := k+1+d
          have A : v a = i+1 := by dsimp [i]; omega
          have I : k < i := by dsimp [i]; omega
          have N := bounds hv a
          let w := fun c => Equiv.swap i (i+1) (v c)
          have ord (c e : skewCells l m) (h : v c < v e) (g : u c < u e) : w c < w e := by
            have bad : ¬ (v c = i ∧ v e = i+1) := by
              rintro ⟨hc,he⟩
              have eq : e = a := hv.1.2.1 (Set.mem_univ _) (Set.mem_univ _) (he.trans A.symm)
              subst e
              have := f c (by omega); omega
            simp only [w, sw]; split_ifs <;> omega
          have maps (x : ℕ) (hx : x ∈ Set.Icc 1 (skewCells l m).card) : Equiv.swap i (i+1) x ∈ Set.Icc 1 (skewCells l m).card := by
            change 1 ≤ _ ∧ _ ≤ n
            change 1 ≤ x ∧ x ≤ n at hx
            rw [sw]; split_ifs <;> omega
          have hw : IsStandard l m w := by
            refine ⟨⟨fun c hc => maps _ (hv.1.1 hc), fun c hc e he h => hv.1.2.1 hc he ((Equiv.swap i (i+1)).injective h), ?_⟩, fun c e h g => ord c e (hv.2.1 c e h g) (hu.2.1 c e h g), fun c e h g => ord c e (hv.2.2 c e h g) (hu.2.2 c e h g)⟩
            intro x hx
            obtain ⟨c,hc,he⟩ := hv.1.2.2 (maps x hx)
            exact ⟨c,hc,by simp [w,he]⟩
          apply ih w (p.tail ⟨hw,i,by omega,by change i+1 ≤ n; omega,fun _ => rfl⟩) hw
          · intro c hc; simp only [w,sw,f c hc]; split_ifs <;> omega
          · simp [w,A,i]
      have low : k < v a := by
        by_contra! h
        obtain ⟨b,_,hb⟩ := hu.1.2.2 (show v a ∈ Set.Icc 1 (skewCells l m).card from hv.1.1 (Set.mem_univ _))
        have e : b = a := hv.1.2.1 (Set.mem_univ _) (Set.mem_univ _) ((f b (by omega)).trans hb)
        subst b; omega
      exact loop (v a - (k+1)) v p hv f (by omega)
  obtain ⟨v,p,_,f⟩ := build n le_rfl
  have : v = u := funext fun c => f c (bounds hu c).2
  simpa [this] using p