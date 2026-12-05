import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `MeynielConjecture.meyniel_conjecture.R3.H2.R1.H1`

We prove that Meyniel's integer square bound (`1 ≤ C`) on corner-free connected graphs on `Fin n`
(`4 ≤ n`) implies the bound for all finite connected graphs `G` on any finite type `V`:
1. `CopsCatchWithin` is monotone in the round bound `m` and invariant under graph isomorphisms.
2. **Nowakowski–Winkler corner retraction**: if `u ≠ v`, `G.Adj u v`, and
   `∀ w, G.Adj v w → w = u ∨ G.Adj u w`, then mapping `v ↦ u` defines a retraction `r : V → W`
   onto `H := G.induce {x | x ≠ v}` preserving `Step` and connectedness, and lifting any winning
   strategy on `H` to `G` (taking at most one extra round) gives `copNumber G ≤ copNumber H`.
3. Every connected graph on `Fin n` with `n = 2` or `n = 3` has a corner, while `n = 1` has
   `copNumber G ≤ 1`; strong induction on `n` and transport via `Fintype.equivFin V` complete the
   proof.
-/

open MeynielConjecture

private lemma copsCatchWithin_mono {V : Type} {G : SimpleGraph V} {k : ℕ} :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ {c : Fin k → V} {r : V},
      CopsCatchWithin G k m₁ c r → CopsCatchWithin G k m₂ c r := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ _ c r h
    cases m₂ with
    | zero => exact h
    | succ m₂ => exact Or.inl h
  | succ m₁ ih =>
    intro m₂ hm c r h
    cases m₂ with
    | zero => omega
    | succ m₂ =>
      rcases h with hcaught | ⟨c', hc', hnext⟩
      · exact Or.inl hcaught
      · refine Or.inr ⟨c', hc', ?_⟩
        rcases hnext with hcaught' | hmove
        · exact Or.inl hcaught'
        · exact Or.inr fun r' hr' => ih (by omega) (hmove r' hr')

private lemma copsWin_card_aux {V : Type} [Fintype V] (G : SimpleGraph V) :
    CopsWin G (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun i => e.symm i, fun r => ⟨0, ⟨e r, ?_⟩⟩⟩
  exact e.symm_apply_apply r

private lemma copsWin_copNumber {V : Type} [Fintype V] (G : SimpleGraph V) :
    CopsWin G (copNumber G) :=
  Nat.sInf_mem (s := {k : ℕ | CopsWin G k}) ⟨Fintype.card V, copsWin_card_aux G⟩

private lemma copsCatchWithin_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k m : ℕ} {c : Fin k → W} {x : V}
    (h : CopsCatchWithin H k m c (e x)) :
    CopsCatchWithin G k m (fun i => e.symm (c i)) x := by
  induction m generalizing c x with
  | zero =>
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, e.symm_apply_apply]
  | succ m ih =>
    rcases h with ⟨i, hi⟩ | ⟨c', hc', hnext⟩
    · refine Or.inl ⟨i, ?_⟩
      dsimp only
      rw [hi, e.symm_apply_apply]
    · refine Or.inr ⟨fun i => e.symm (c' i), ?_, ?_⟩
      · intro i
        rcases hc' i with heq | hadj
        · exact Or.inl (congrArg e.symm heq)
        · exact Or.inr (e.symm.map_rel_iff.mpr hadj)
      · rcases hnext with ⟨i, hi⟩ | hmove
        · refine Or.inl ⟨i, ?_⟩
          dsimp only
          rw [hi, e.symm_apply_apply]
        · refine Or.inr fun x' hx' => ?_
          have hex' : Step H (e x) (e x') := by
            rcases hx' with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr (e.map_rel_iff.mpr hadj)
          exact ih (hmove (e x') hex')

private lemma copNumber_le_of_iso {V W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : copNumber G ≤ copNumber H := by
  obtain ⟨c, hc⟩ := copsWin_copNumber H
  refine Nat.sInf_le ⟨fun i => e.symm (c i), fun x => ?_⟩
  obtain ⟨m, hm⟩ := hc (e x)
  exact ⟨m, copsCatchWithin_of_iso e hm⟩

private lemma copsCatchWithin_of_corner {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) (hadj_uv : G.Adj u v)
    (hdom : ∀ w : V, G.Adj v w → w = u ∨ G.Adj u w) {k : ℕ} :
    let W := {x : V // x ≠ v}
    let H : SimpleGraph W := G.induce {x : V | x ≠ v}
    let r : V → W := fun x => if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
    ∀ (m : ℕ) (c : Fin k → W) (x : V),
      CopsCatchWithin H k m c (r x) →
      CopsCatchWithin G k (m + 1) (fun i => (c i).val) x := by
  intro W H r m
  have hr_step : ∀ a b : V, Step G a b → Step H (r a) (r b) := by
    intro a b hab
    rcases hab with rfl | hadj
    · exact Or.inl rfl
    · by_cases ha : a = v
      · rw [ha] at hadj
        have hb : b ≠ v := (G.ne_of_adj hadj).symm
        dsimp only [r]
        rw [dif_pos ha, dif_neg hb]
        rcases hdom b hadj with rfl | hu
        · exact Or.inl rfl
        · exact Or.inr hu
      · by_cases hb : b = v
        · rw [hb] at hadj
          dsimp only [r]
          rw [dif_neg ha, dif_pos hb]
          rcases hdom a hadj.symm with rfl | hu
          · exact Or.inl rfl
          · exact Or.inr hu.symm
        · dsimp only [r]
          rw [dif_neg ha, dif_neg hb]
          exact Or.inr hadj
  have hs_step : ∀ a b : W, Step H a b → Step G a.val b.val := by
    intro a b hab
    rcases hab with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj
  have hcatch_one : ∀ (c : Fin k → W) (x : V) (i : Fin k), c i = r x →
      CopsCatchWithin G k 1 (fun j => (c j).val) x := by
    intro c x i hi
    refine Or.inr ⟨fun j => if j = i then x else (c j).val, ?_, Or.inl ⟨i, by simp⟩⟩
    intro j
    dsimp only
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, hi]
      dsimp only [r]
      by_cases hx : x = v
      · rw [dif_pos hx, hx]
        exact Or.inr hadj_uv
      · rw [dif_neg hx]
        exact Or.inl rfl
    · rw [if_neg hji]
      exact Or.inl rfl
  induction m with
  | zero =>
    intro c x h
    obtain ⟨i, hi⟩ := h
    exact hcatch_one c x i hi
  | succ m ih =>
    intro c x h
    rcases h with ⟨i, hi⟩ | ⟨c', hc', hnext⟩
    · exact copsCatchWithin_mono (by omega : 1 ≤ m + 2) (hcatch_one c x i hi)
    · refine Or.inr ⟨fun j => (c' j).val, fun j => hs_step (c j) (c' j) (hc' j), ?_⟩
      rcases hnext with ⟨i, hi⟩ | hmove
      · by_cases hx : x = v
        · refine Or.inr fun x' hx' => ?_
          have hstep_u : Step G (c' i).val x' := by
            rw [hi]
            dsimp only [r]
            rw [dif_pos hx]
            rw [hx] at hx'
            rcases hx' with rfl | hadj
            · exact Or.inr hadj_uv
            · rcases hdom x' hadj with rfl | hu
              · exact Or.inl rfl
              · exact Or.inr hu
          have h1 : CopsCatchWithin G k 1 (fun j => (c' j).val) x' := by
            refine Or.inr ⟨fun j => if j = i then x' else (c' j).val, ?_, Or.inl ⟨i, by simp⟩⟩
            intro j
            dsimp only
            by_cases hji : j = i
            · subst hji
              rw [if_pos rfl]
              exact hstep_u
            · rw [if_neg hji]
              exact Or.inl rfl
          exact copsCatchWithin_mono (by omega : 1 ≤ m + 1) h1
        · refine Or.inl ⟨i, ?_⟩
          dsimp only
          rw [hi]
          dsimp only [r]
          rw [dif_neg hx]
      · exact Or.inr fun x' hx' => ih c' x' (hmove (r x') (hr_step x x' hx'))

private lemma connected_induce_of_corner {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v)
    (hdom : ∀ w : V, G.Adj v w → w = u ∨ G.Adj u w) :
    (G.induce {x : V | x ≠ v}).Connected := by
  let W := {x : V // x ≠ v}
  let H : SimpleGraph W := G.induce {x : V | x ≠ v}
  let r : V → W := fun x => if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  have hr_walk : ∀ {a b : V}, G.Walk a b → H.Reachable (r a) (r b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      have hstep : H.Reachable (r a) (r b) := by
        by_cases ha : a = v
        · rw [ha] at hadj
          have hb : b ≠ v := (G.ne_of_adj hadj).symm
          dsimp only [r]
          rw [dif_pos ha, dif_neg hb]
          rcases hdom b hadj with rfl | hu
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable hu
        · by_cases hb : b = v
          · rw [hb] at hadj
            dsimp only [r]
            rw [dif_neg ha, dif_pos hb]
            rcases hdom a hadj.symm with rfl | hu
            · exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable hu.symm
          · dsimp only [r]
            rw [dif_neg ha, dif_neg hb]
            exact SimpleGraph.Adj.reachable hadj
      exact hstep.trans ih
  refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, huv⟩⟩ }
  obtain ⟨p⟩ := hconn.preconnected a.val b.val
  have hr := hr_walk p
  have ha : r a.val = a := by
    dsimp only [r]
    rw [dif_neg a.prop]
    exact Subtype.ext rfl
  have hb : r b.val = b := by
    dsimp only [r]
    rw [dif_neg b.prop]
    exact Subtype.ext rfl
  rwa [ha, hb] at hr

private lemma exists_corner_of_card_two_or_three {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ ∀ w : Fin n, G.Adj v w → w = u ∨ G.Adj u w := by
  interval_cases n
  · have hreach := hconn.preconnected (0 : Fin 2) (1 : Fin 2)
    have hadj01 : G.Adj (0 : Fin 2) (1 : Fin 2) := by
      by_contra hna
      obtain ⟨p⟩ := hreach
      cases p with
      | @cons _ b _ hab _ =>
        have hb0 : b ≠ 0 := (G.ne_of_adj hab).symm
        have hb1 : b = 1 := by
          fin_cases b
          · exact False.elim (hb0 rfl)
          · rfl
        exact hna (hb1 ▸ hab)
    refine ⟨0, 1, by decide, hadj01, fun w hw => ?_⟩
    have hw1 : w ≠ 1 := (G.ne_of_adj hw).symm
    left
    fin_cases w
    · rfl
    · exact False.elim (hw1 rfl)
  · have hdeg : ∀ a : Fin 3, ∃ b : Fin 3, G.Adj a b := by
      intro a
      let b₀ : Fin 3 := if a = 0 then 1 else 0
      have hab₀ : a ≠ b₀ := by
        dsimp only [b₀]
        fin_cases a
        · decide
        · decide
        · decide
      obtain ⟨p⟩ := hconn.preconnected a b₀
      generalize b₀ = b₁ at hab₀ p
      cases p with
      | nil => exact False.elim (hab₀ rfl)
      | @cons _ b _ hab _ => exact ⟨b, hab⟩
    by_cases h01 : G.Adj (0 : Fin 3) (1 : Fin 3)
    · by_cases h02 : G.Adj (0 : Fin 3) (2 : Fin 3)
      · refine ⟨0, 1, by decide, h01, fun w hw => ?_⟩
        have hw1 : w ≠ 1 := (G.ne_of_adj hw).symm
        fin_cases w
        · exact Or.inl rfl
        · exact False.elim (hw1 rfl)
        · exact Or.inr h02
      · obtain ⟨b, hb⟩ := hdeg (2 : Fin 3)
        have hb2 : b ≠ 2 := (G.ne_of_adj hb).symm
        have h12 : G.Adj (1 : Fin 3) (2 : Fin 3) := by
          fin_cases b
          · exact False.elim (h02 hb.symm)
          · exact hb.symm
          · exact False.elim (hb2 rfl)
        refine ⟨1, 0, by decide, h01.symm, fun w hw => ?_⟩
        have hw0 : w ≠ 0 := (G.ne_of_adj hw).symm
        fin_cases w
        · exact False.elim (hw0 rfl)
        · exact Or.inl rfl
        · exact Or.inr h12
    · obtain ⟨b, hb⟩ := hdeg (0 : Fin 3)
      have hb0 : b ≠ 0 := (G.ne_of_adj hb).symm
      have h02 : G.Adj (0 : Fin 3) (2 : Fin 3) := by
        fin_cases b
        · exact False.elim (hb0 rfl)
        · exact False.elim (h01 hb)
        · exact hb
      obtain ⟨c, hc⟩ := hdeg (1 : Fin 3)
      have hc1 : c ≠ 1 := (G.ne_of_adj hc).symm
      have h12 : G.Adj (1 : Fin 3) (2 : Fin 3) := by
        fin_cases c
        · exact False.elim (h01 hc.symm)
        · exact False.elim (hc1 rfl)
        · exact hc
      refine ⟨2, 0, by decide, h02.symm, fun w hw => ?_⟩
      have hw0 : w ≠ 0 := (G.ne_of_adj hw).symm
      fin_cases w
      · exact False.elim (hw0 rfl)
      · exact Or.inr h12.symm
      · exact Or.inl rfl

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1.H1 := by
  intro C hC1 hcf
  have hfin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      copNumber G ^ 2 ≤ C * n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro G hconn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact False.elim (IsEmpty.false (Classical.choice hconn.nonempty))
      · rcases eq_or_ne n 1 with rfl | hn1
        · have hwin1 : CopsWin G 1 := by
            refine ⟨fun _ => (0 : Fin 1), fun r => ⟨0, ⟨0, ?_⟩⟩⟩
            exact Subsingleton.elim _ _
          have hcop1 : copNumber G ≤ 1 := Nat.sInf_le hwin1
          have hsq : copNumber G ^ 2 ≤ 1 := by nlinarith
          nlinarith
        · by_cases hcorner : ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧
              ∀ w : Fin n, G.Adj v w → w = u ∨ G.Adj u w
          · obtain ⟨u, v, huv, hadj_uv, hdom⟩ := hcorner
            let W := {x : Fin n // x ≠ v}
            let H : SimpleGraph W := G.induce {x : Fin n | x ≠ v}
            have hHconn : H.Connected := connected_induce_of_corner hconn huv hdom
            have hcop_le : copNumber G ≤ copNumber H := by
              obtain ⟨c, hc⟩ := copsWin_copNumber H
              refine Nat.sInf_le ⟨fun i => (c i).val, fun x => ?_⟩
              let r : Fin n → W := fun y => if hy : y = v then ⟨u, huv⟩ else ⟨y, hy⟩
              obtain ⟨m, hm⟩ := hc (r x)
              exact ⟨m + 1, copsCatchWithin_of_corner huv hadj_uv hdom m c x hm⟩
            have hWcard : Fintype.card W = n - 1 := by
              have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x => x ≠ v) =
                  (Finset.univ : Finset (Fin n)).erase v := by
                ext x
                simp [Finset.mem_erase]
              dsimp only [W]
              rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ v),
                Finset.card_fin]
            let e : W ≃ Fin (n - 1) := (Fintype.equivFin W).trans (finCongr hWcard)
            let H' : SimpleGraph (Fin (n - 1)) := SimpleGraph.comap e.symm H
            let isoH : H ≃g H' :=
              { toEquiv := e
                map_rel_iff' := by
                  intro a b
                  change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b
                  rw [e.symm_apply_apply, e.symm_apply_apply] }
            have hH'conn : H'.Connected := isoH.connected_iff.mp hHconn
            have hcopH : copNumber H ≤ copNumber H' := copNumber_le_of_iso isoH
            have hIH : copNumber H' ^ 2 ≤ C * (n - 1) := ih (n - 1) (by omega) H' hH'conn
            have hcopG : copNumber G ≤ copNumber H' := hcop_le.trans hcopH
            calc copNumber G ^ 2 ≤ copNumber H' ^ 2 := Nat.pow_le_pow_left hcopG 2
              _ ≤ C * (n - 1) := hIH
              _ ≤ C * n := Nat.mul_le_mul_left C (by omega)
          · have hnocorner : ∀ u v : Fin n, u ≠ v → G.Adj u v →
                ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w := by
              intro u v huv hadj
              by_contra hnone
              apply hcorner
              refine ⟨u, v, huv, hadj, fun w hw => ?_⟩
              by_contra hnot
              exact hnone ⟨w, hw, fun hwu => hnot (Or.inl hwu), fun huw => hnot (Or.inr huw)⟩
            have hn4 : 4 ≤ n := by
              by_contra hlt4
              have hn2 : 2 ≤ n := by omega
              have hn3 : n ≤ 3 := by omega
              exact hcorner (exists_corner_of_card_two_or_three hn2 hn3 G hconn)
            exact hcf n G hconn hn4 hnocorner
  intro V _ G hconn
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
  let isoG : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hG'conn : G'.Connected := isoG.connected_iff.mp hconn
  have hle : copNumber G ≤ copNumber G' := copNumber_le_of_iso isoG
  calc copNumber G ^ 2 ≤ copNumber G' ^ 2 := Nat.pow_le_pow_left hle 2
    _ ≤ C * Fintype.card V := hfin (Fintype.card V) G' hG'conn
