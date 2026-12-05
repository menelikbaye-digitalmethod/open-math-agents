import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1

/-! Endpoint and terminal-pair chain encoding for the mixed central packet.
The two residual problems use separate endpoint flags for length-three positive,
length-four positive and negative, and length-five negative chains. Terminal-pair
flags express the two long monochromatic chain exclusions by local implications.
In particular the mixed witnesses are replaced by two pairwise incompatibilities,
not by a search over two independent lists of interior vertices.
The central packet is then fixed separately in its two possible states.
Parent reduction: DevinWatson, PR 18586. Related approach to Boolean certificates:
fastnormal1, PR 111456 (a different central case).
-/

-- Credit: @AmfixXx
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (h : Fin 16 → Fin 16 → Fin 16 → Bool)
    (p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 : Fin 16 → Fin 16 → Prop),
    (∀ a b c d, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) →
    h 6 7 8 = true → h 6 7 9 = true → h 7 8 9 = false → h 6 8 9 = false →
    (∀ a b c, a < b → b < c → h a b c = true → p3 a c) →
    (∀ a b c d, a < b → b < c → c < d → h a b c = true → h b c d = true → p4 a d) →
    (∀ a b c d, a < b → b < c → c < d → h a b c = false → h b c d = false → n4 a d) →
    (∀ a b c d e, a < b → b < c → c < d → d < e → h a b c = false → h b c d = false → h c d e = false → n5 a e) →
    (∀ a b, ¬ (p4 a b ∧ n4 a b)) →
    (∀ a b, ¬ (p3 a b ∧ n5 a b)) →
    (∀ a b c, a < b → b < c → h a b c = true → pc3 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → nc3 b c) →
    (∀ a b c, a < b → b < c → h a b c = true → pc3 a b → pc4 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → nc3 a b → nc4 b c) →
    (∀ a b c, a < b → b < c → h a b c = true → ¬ pc4 a b) →
    (∀ a b c, a < b → b < c → h a b c = false → nc4 a b → nc5 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → ¬ nc5 a b) →
    (∀ a b c d e, a < b → b < c → c < d → d < e → ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true)) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f → ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false)) →
    False

def H2 : Prop :=
  ∀ (h : Fin 16 → Fin 16 → Fin 16 → Bool)
    (p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 : Fin 16 → Fin 16 → Prop),
    (∀ a b c d, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) →
    h 6 7 8 = true → h 6 7 9 = true → h 7 8 9 = false → h 6 8 9 = true →
    (∀ a b c, a < b → b < c → h a b c = true → p3 a c) →
    (∀ a b c d, a < b → b < c → c < d → h a b c = true → h b c d = true → p4 a d) →
    (∀ a b c d, a < b → b < c → c < d → h a b c = false → h b c d = false → n4 a d) →
    (∀ a b c d e, a < b → b < c → c < d → d < e → h a b c = false → h b c d = false → h c d e = false → n5 a e) →
    (∀ a b, ¬ (p4 a b ∧ n4 a b)) →
    (∀ a b, ¬ (p3 a b ∧ n5 a b)) →
    (∀ a b c, a < b → b < c → h a b c = true → pc3 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → nc3 b c) →
    (∀ a b c, a < b → b < c → h a b c = true → pc3 a b → pc4 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → nc3 a b → nc4 b c) →
    (∀ a b c, a < b → b < c → h a b c = true → ¬ pc4 a b) →
    (∀ a b c, a < b → b < c → h a b c = false → nc4 a b → nc5 b c) →
    (∀ a b c, a < b → b < c → h a b c = false → ¬ nc5 a b) →
    (∀ a b c d e, a < b → b < c → c < d → d < e → ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true)) →
    (∀ a b c d e f, a < b → b < c → c < d → d < e → e < f → ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1.H3]
  intro h hp h678 h679 h789
  apply Classical.byContradiction
  intro hn
  let p3 : Fin 16 → Fin 16 → Prop := fun a c =>
    ∃ b, a < b ∧ b < c ∧ h a b c = true
  let p4 : Fin 16 → Fin 16 → Prop := fun a d =>
    ∃ b c, a < b ∧ b < c ∧ c < d ∧ h a b c = true ∧ h b c d = true
  let n4 : Fin 16 → Fin 16 → Prop := fun a d =>
    ∃ b c, a < b ∧ b < c ∧ c < d ∧ h a b c = false ∧ h b c d = false
  let n5 : Fin 16 → Fin 16 → Prop := fun a e =>
    ∃ b c d, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false
  let pc3 : Fin 16 → Fin 16 → Prop := fun b c =>
    ∃ a, a < b ∧ b < c ∧ h a b c = true
  let pc4 : Fin 16 → Fin 16 → Prop := fun c d =>
    ∃ a b, a < b ∧ b < c ∧ c < d ∧ h a b c = true ∧ h b c d = true
  let nc3 : Fin 16 → Fin 16 → Prop := fun b c =>
    ∃ a, a < b ∧ b < c ∧ h a b c = false
  let nc4 : Fin 16 → Fin 16 → Prop := fun c d =>
    ∃ a b, a < b ∧ b < c ∧ c < d ∧ h a b c = false ∧ h b c d = false
  let nc5 : Fin 16 → Fin 16 → Prop := fun d e =>
    ∃ a b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false
  have ep3 : ∀ a b c, a < b → b < c → h a b c = true → p3 a c := by
    intro a b c hab hbc ht
    exact ⟨b, hab, hbc, ht⟩
  have ep4 : ∀ a b c d, a < b → b < c → c < d → h a b c = true → h b c d = true → p4 a d := by
    intro a b c d hab hbc hcd ht hu
    exact ⟨b, c, hab, hbc, hcd, ht, hu⟩
  have en4 : ∀ a b c d, a < b → b < c → c < d → h a b c = false → h b c d = false → n4 a d := by
    intro a b c d hab hbc hcd ht hu
    exact ⟨b, c, hab, hbc, hcd, ht, hu⟩
  have en5 : ∀ a b c d e, a < b → b < c → c < d → d < e → h a b c = false → h b c d = false → h c d e = false → n5 a e := by
    intro a b c d e hab hbc hcd hde ht hu hv
    exact ⟨b, c, d, hab, hbc, hcd, hde, ht, hu, hv⟩
  have ex44 : ∀ a b, ¬ (p4 a b ∧ n4 a b) := by
    intro a b hab
    obtain ⟨x, y, hax, hxy, hyb, e1, e2⟩ := hab.1
    obtain ⟨u, v, hau, huv, hvb, e3, e4⟩ := hab.2
    exact hn (Or.inr (Or.inr (Or.inl ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, e1, e2, e3, e4⟩)))
  have ex35 : ∀ a b, ¬ (p3 a b ∧ n5 a b) := by
    intro a b hab
    obtain ⟨x, hax, hxb, e1⟩ := hab.1
    obtain ⟨u, v, w, hau, huv, hvw, hwb, e2, e3, e4⟩ := hab.2
    exact hn (Or.inr (Or.inr (Or.inr ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, e1, e2, e3, e4⟩)))
  have ecp3 : ∀ a b c, a < b → b < c → h a b c = true → pc3 b c := by
    intro a b c hab hbc ht
    exact ⟨a, hab, hbc, ht⟩
  have ecn3 : ∀ a b c, a < b → b < c → h a b c = false → nc3 b c := by
    intro a b c hab hbc ht
    exact ⟨a, hab, hbc, ht⟩
  have ecp4 : ∀ a b c, a < b → b < c → h a b c = true → pc3 a b → pc4 b c := by
    intro a b c hab hbc ht hpre
    obtain ⟨x, hxa, hab', e1⟩ := hpre
    exact ⟨x, a, hxa, hab, hbc, e1, ht⟩
  have ecn4 : ∀ a b c, a < b → b < c → h a b c = false → nc3 a b → nc4 b c := by
    intro a b c hab hbc ht hpre
    obtain ⟨x, hxa, hab', e1⟩ := hpre
    exact ⟨x, a, hxa, hab, hbc, e1, ht⟩
  have expc5 : ∀ a b c, a < b → b < c → h a b c = true → ¬ pc4 a b := by
    intro a b c hab hbc ht hpre
    obtain ⟨x, y, hxy, hya, hab', e1, e2⟩ := hpre
    exact hn (Or.inl ⟨x, y, a, b, c, hxy, hya, hab, hbc, e1, e2, ht⟩)
  have ecn5 : ∀ a b c, a < b → b < c → h a b c = false → nc4 a b → nc5 b c := by
    intro a b c hab hbc ht hpre
    obtain ⟨x, y, hxy, hya, hab', e1, e2⟩ := hpre
    exact ⟨x, y, a, hxy, hya, hab, hbc, e1, e2, ht⟩
  have exnc6 : ∀ a b c, a < b → b < c → h a b c = false → ¬ nc5 a b := by
    intro a b c hab hbc ht hpre
    obtain ⟨x, y, z, hxy, hyz, hza, hab', e1, e2, e3⟩ := hpre
    exact hn (Or.inr (Or.inl ⟨x, y, z, a, b, c, hxy, hyz, hza, hab, hbc, e1, e2, e3, ht⟩))
  have ex5 : ∀ a b c d e, a < b → b < c → c < d → d < e → ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
    intro a b c d e hab hbc hcd hde ht
    exact hn (Or.inl ⟨a, b, c, d, e, hab, hbc, hcd, hde, ht.1, ht.2.1, ht.2.2⟩)
  have ex6 : ∀ a b c d e f, a < b → b < c → c < d → d < e → e < f → ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
    intro a b c d e f hab hbc hcd hde hef ht
    exact hn (Or.inr (Or.inl ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩))
  cases hm : h 6 8 9
  · exact h1 h p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 hp h678 h679 h789 hm ep3 ep4 en4 en5 ex44 ex35 ecp3 ecn3 ecp4 ecn4 expc5 ecn5 exnc6 ex5 ex6
  · exact h2 h p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 hp h678 h679 h789 hm ep3 ep4 en4 en5 ex44 ex35 ecp3 ecn3 ecp4 ecn4 expc5 ecn5 exnc6 ex5 ex6

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1
