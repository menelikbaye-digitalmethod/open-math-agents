import OMAReductions.R_opg_double_critical_graph_conjecture_R1

-- Step opg-double-critical-graph-conjecture.R1.H1: hypothesis H1 of reduction opg-double-critical-graph-conjecture.R1
-- Credit: @ehsanmok

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1.H1 := by
  intro V _ G hd h3
  classical
  have key : ∀ u v x y, G.Adj u v → G.Adj x y → x = u ∨ x = v ∨ y = u ∨ y = v := by
    intro u v x y huv hxy
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3', h4⟩ := hne
    have hadj : (G.induce ({u, v} : Set V)ᶜ).Adj ⟨x, by simp [h1, h2]⟩ ⟨y, by simp [h3', h4]⟩ := by
      simpa using hxy
    have h2le := two_le_chromaticNumber_of_adj hadj
    have hk := hd.2 u v huv
    rw [h3] at hk
    have : (2 : ℕ∞) + 2 ≤ 3 := by rw [← hk]; gcongr
    norm_num at this
  have star : ∀ u, ∃ a b, G.Adj a b ∧ a ≠ u ∧ b ≠ u := by
    intro u
    by_contra hne
    push Not at hne
    let c : G.Coloring (Fin 2) := Coloring.mk (fun x => if x = u then 0 else 1) (by
      intro a b hab
      by_cases ha : a = u
      · have hb : b ≠ u := fun hb => G.ne_of_adj hab (ha.trans hb.symm)
        simp [ha, hb]
      · have hb : b = u := hne a b hab ha
        simp [ha, hb])
    have := c.colorable.chromaticNumber_le
    rw [h3] at this
    norm_num at this
  by_cases he : ∃ u v, G.Adj u v
  swap
  · push Not at he
    ext a b
    simp only [top_adj]
    constructor
    · exact fun hab => G.ne_of_adj hab
    · intro hab
      exfalso
      obtain ⟨p⟩ := hd.1.preconnected a b
      cases p with
      | nil => exact hab rfl
      | cons hadj _ => exact he _ _ hadj
  obtain ⟨u, v, huv⟩ := he
  have hne_uv : u ≠ v := G.ne_of_adj huv
  obtain ⟨w, hvw, hwu⟩ : ∃ w, G.Adj v w ∧ w ≠ u := by
    obtain ⟨a, b, hab, hau, hbu⟩ := star u
    rcases key u v a b huv hab with h | h | h | h
    · exact absurd h hau
    · subst h; exact ⟨b, hab, hbu⟩
    · exact absurd h hbu
    · subst h; exact ⟨a, hab.symm, hau⟩
  obtain ⟨x, hux, hxv⟩ : ∃ x, G.Adj u x ∧ x ≠ v := by
    obtain ⟨a, b, hab, hav, hbv⟩ := star v
    rcases key u v a b huv hab with h | h | h | h
    · subst h; exact ⟨b, hab, hbv⟩
    · exact absurd h hav
    · subst h; exact ⟨a, hab.symm, hav⟩
    · exact absurd h hbv
  have hne_vw : v ≠ w := G.ne_of_adj hvw
  have hxw : x = w := by
    rcases key v w u x hvw hux with h | h | h | h
    · exact absurd h hne_uv
    · exact absurd h hwu.symm
    · exact absurd h hxv
    · exact h
  subst hxw
  have hall : ∀ y, y = u ∨ y = v ∨ y = x := by
    intro y
    by_contra hy
    push Not at hy
    obtain ⟨hyu, hyv, hyx⟩ := hy
    obtain ⟨p⟩ := hd.1.preconnected y u
    obtain ⟨z, hyz⟩ : ∃ z, G.Adj y z := by
      cases p with
      | nil => exact absurd rfl hyu
      | cons h _ => exact ⟨_, h⟩
    · have k1 := key u v y z huv hyz
      have k2 := key v x y z hvw hyz
      have k3 := key u x y z hux hyz
      have hux' : u ≠ x := G.ne_of_adj hux
      grind
  ext a b
  simp only [top_adj]
  constructor
  · exact fun hab => G.ne_of_adj hab
  · intro hab
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | assumption | exact huv.symm | exact hvw.symm | exact hux.symm
