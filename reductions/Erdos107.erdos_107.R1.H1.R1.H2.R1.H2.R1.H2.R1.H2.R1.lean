import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Split the case by a decision list of fixed values. Each case is closed under the
reflection `a ↦ 15 - a`, which keeps the case assumptions and swaps the two outer chains,
so the mirror image of each listed value goes to the same part. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  ¬ (h 4 5 6 = false) →
  ¬ (h 9 10 11 = false) →
  h 5 7 8 = true →
  cupCap6 h

/-- Part 4 of the decision list. -/
def H4 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  ¬ (h 4 5 6 = false) →
  ¬ (h 9 10 11 = false) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 7 8 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr
  let r (a : Fin 16) := Fin.rev a
  have rl {a b : Fin 16} (h : a < b) : r b < r a := Fin.rev_lt_rev.mpr h
  let q (a b c : Fin 16) := g (r c) (r b) (r a)
  have hq : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (q a b c = q a b d ∧ q a b d = q a c d) ∨
      (q a b c = q a b d ∧ q a c d = q b c d) ∨
      (q a b d = q a c d ∧ q a c d = q b c d) := by
    intro a b c d ab bc cd
    rcases hp (r d) (r c) (r b) (r a) (rl cd) (rl bc) (rl ab) with h | h | h
    · exact Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inl ⟨h.2.symm, h.1.symm⟩
  have hl' : ¬ (q 0 1 2 = false ∧ q 1 2 3 = false ∧ q 2 3 4 = false) :=
    fun t => hr ⟨t.2.2, t.2.1, t.1⟩
  have hr' : ¬ (q 11 12 13 = false ∧ q 12 13 14 = false ∧ q 13 14 15 = false) :=
    fun t => hl ⟨t.2.2, t.2.1, t.1⟩
  by_cases c0 : g 4 5 6 = false ∧ g 9 10 11 = false
  · exact p1 g hp h67 h78 hl hr c0
  by_cases c1 : g 4 5 6 = false
  · exact p2 g hp h67 h78 hl hr c0 c1
  by_cases m1 : q 4 5 6 = false
  · rcases p2 q hq h78 h67 hl' hr' (fun t => c0 ⟨t.2, t.1⟩) m1 with
      ⟨a,b,c,d,e,ab,bc,cd,de,t1,t2,t3⟩ |
      ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,t1,t2,t3,t4⟩ |
      ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,t1,t2,t3,t4⟩ |
      ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,t1,t2,t3,t4⟩
    · exact Or.inl ⟨r e,r d,r c,r b,r a,rl de,rl cd,rl bc,rl ab,t3,t2,t1⟩
    · exact Or.inr (Or.inl ⟨r f,r e,r d,r c,r b,r a,rl ef,rl de,rl cd,rl bc,rl ab,t4,t3,t2,t1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨r b,r a,r y,r x,r v,r u,rl yb,rl xy,rl ax,rl vb,rl uv,rl au,t2,t1,t4,t3⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨r b,r a,r x,r w,r v,r u,rl xb,rl ax,rl wb,rl vw,rl uv,rl au,t1,t4,t3,t2⟩))
  by_cases c2 : g 5 7 8 = true
  · exact p3 g hp h67 h78 hl hr c0 c1 m1 c2
  by_cases m2 : q 5 7 8 = true
  · rcases p3 q hq h78 h67 hl' hr' (fun t => c0 ⟨t.2, t.1⟩) m1 c1 m2 with
      ⟨a,b,c,d,e,ab,bc,cd,de,t1,t2,t3⟩ |
      ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,t1,t2,t3,t4⟩ |
      ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,t1,t2,t3,t4⟩ |
      ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,t1,t2,t3,t4⟩
    · exact Or.inl ⟨r e,r d,r c,r b,r a,rl de,rl cd,rl bc,rl ab,t3,t2,t1⟩
    · exact Or.inr (Or.inl ⟨r f,r e,r d,r c,r b,r a,rl ef,rl de,rl cd,rl bc,rl ab,t4,t3,t2,t1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨r b,r a,r y,r x,r v,r u,rl yb,rl xy,rl ax,rl vb,rl uv,rl au,t2,t1,t4,t3⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨r b,r a,r x,r w,r v,r u,rl xb,rl ax,rl wb,rl vw,rl uv,rl au,t1,t4,t3,t2⟩))
  exact p4 g hp h67 h78 hl hr c0 c1 m1 c2 m2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
