import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2

/-! After excluding monochromatic five-sets and opposite four-chains,
the central four turns have three representatives under reflection
and sign complementation. The middle case retains one span bit. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1

private theorem middle {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (x : g a b c = t) (w : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> grind

private theorem five_of_run {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d e : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (x : g a b c = t) (y : g b c d = t) (z : g c d e = t) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t := by
  obtain ⟨i,j⟩ := middle hp ab bc cd x y
  obtain ⟨k,l⟩ := middle hp bc cd de y z
  obtain ⟨m,n⟩ := middle hp ab (bc.trans cd) de i l
  have o := (middle hp (ab.trans bc) cd de j z).1
  refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  · have := (ab.trans bc).ne; have := (ab.trans (bc.trans cd)).ne
    have := (ab.trans (bc.trans (cd.trans de))).ne; have := (bc.trans cd).ne
    have := (bc.trans (cd.trans de)).ne; have := (cd.trans de).ne
    simp [ab.ne,bc.ne,cd.ne,de.ne, *]
  · intro u hu v hv w hw uv vw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
    grind (splits := 16)

private theorem chain_four {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (x : g a b c = t) (w : g b c d = t) :
    ∀ u ∈ ({a,b,c,d} : Finset (Fin 16)), ∀ v ∈ ({a,b,c,d} : Finset (Fin 16)),
    ∀ k ∈ ({a,b,c,d} : Finset (Fin 16)), u < v → v < k → g u v k = t := by
  obtain ⟨i,j⟩ := middle hp ab bc cd x w
  intro u hu v hv k hk uv vk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hk
  grind

private theorem cover (a b c d span : Bool)
    (packet : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d))
    (c0 : a = true → b = false → c = false → d = false → False)
    (c1 : d = true → c = false → b = false → a = false → False)
    (c2 : (!a) = true → (!b) = false → (!c) = false → (!d) = false → False)
    (c3 : (!d) = true → (!c) = false → (!b) = false → (!a) = false → False)
    (c4 : a = true → b = true → c = false → d = false → span = true → False)
    (c5 : d = true → c = true → b = false → a = false → span = true → False)
    (c6 : (!a) = true → (!b) = true → (!c) = false → (!d) = false → (!span) = true → False)
    (c7 : (!d) = true → (!c) = true → (!b) = false → (!a) = false → (!span) = true → False)
    (c8 : a = true → b = true → c = true → d = true → False)
    (c9 : (!a) = true → (!b) = true → (!c) = true → (!d) = true → False) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases span <;> simp_all


/-- Exactly one change, after the first turn. -/
def H1 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = false → g 6 8 9 = false → g 7 8 9 = false → False

/-- Exactly one change, after the second turn, with the central span positive. -/
def H2 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false → s 5 10 = true → False

/-- All four central turns are positive. -/
def H3 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = true → g 7 8 9 = true → False

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro h1 h2 h3 g
  dsimp only
  intro hp noTrue noFalse
  by_contra bad
  let Four (a d : Fin 16) (t : Bool) :=
    ∃ b c, a < b ∧ b < c ∧ c < d ∧ g a b c = t ∧ g b c d = t
  have noOpp (a d : Fin 16) : ¬ (Four a d false ∧ Four a d true) := by
    rintro ⟨⟨b,c,ab,bc,cd,x,w⟩,⟨i,j,ai,ij,jd,y,z⟩⟩
    apply bad
    refine ⟨a,d,{a,b,c,d},{a,i,j,d},ab.trans (bc.trans cd),by simp,by simp,by simp,by simp,?_,?_,?_,?_⟩
    · intro u hu
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hu
      grind
    · intro u hu v hv k hk uv vk _
      exact chain_four hp ab bc cd x w u hu v hv k hk uv vk
    · intro u hu v hv k hk uv vk _
      exact chain_four hp ai ij jd y z u hu v hv k hk uv vk
    · have := (ab.trans bc).ne
      have := (ab.trans (bc.trans cd)).ne
      have := (bc.trans cd).ne
      have := (ai.trans ij).ne
      have := (ij.trans jd).ne
      simp [ab.ne,bc.ne,cd.ne,ai.ne,ij.ne,jd.ne, *]
  let s (a d : Fin 16) := decide (Four a d true)
  let valid (f : Fin 16 → Fin 16 → Fin 16 → Bool) (q : Fin 16 → Fin 16 → Bool) :=
    (∀ a b c d, a < b → b < c → c < d →
      (f a b c = f a b d ∧ f a b d = f a c d) ∨
      (f a b c = f a b d ∧ f a c d = f b c d) ∨
      (f a b d = f a c d ∧ f a c d = f b c d)) ∧
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      ∀ t, f a b c = t → f b c d = t → f c d e = t → False) ∧
    (∀ a b c d, a < b → b < c → c < d →
      ∀ t, f a b c = t → f b c d = t → q a d = t)
  have original : valid g s := by
    refine ⟨hp, ?_, ?_⟩
    · intro a b c d e ab bc cd de t x y z
      have h := five_of_run hp ab bc cd de x y z
      cases t
      · exact noFalse h
      · exact noTrue h
    · intro a b c d ab bc cd t x w
      have h : Four a d t := ⟨b,c,ab,bc,cd,x,w⟩
      cases t
      · exact decide_eq_false (fun hc => noOpp a d ⟨h,hc⟩)
      · exact decide_eq_true h
  let revTurn (f : Fin 16 → Fin 16 → Fin 16 → Bool) a b c := f (Fin.rev c) (Fin.rev b) (Fin.rev a)
  let revSpan (q : Fin 16 → Fin 16 → Bool) a d := q (Fin.rev d) (Fin.rev a)
  let negTurn (f : Fin 16 → Fin 16 → Fin 16 → Bool) a b c := !(f a b c)
  let negSpan (q : Fin 16 → Fin 16 → Bool) a d := !(q a d)
  have reflect {f q} (h : valid f q) : valid (revTurn f) (revSpan q) := by
    obtain ⟨hpack, hrun, hspan⟩ := h
    have rl {a b : Fin 16} (h : a < b) : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr h
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ab bc cd
      rcases hpack _ _ _ _ (rl cd) (rl bc) (rl ab) with h | h | h
      · exact Or.inr (Or.inr ⟨h.2.symm,h.1.symm⟩)
      · exact Or.inr (Or.inl ⟨h.2.symm,h.1.symm⟩)
      · exact Or.inl ⟨h.2.symm,h.1.symm⟩
    · intro a b c d e ab bc cd de t x y z
      exact hrun _ _ _ _ _ (rl de) (rl cd) (rl bc) (rl ab) t z y x
    · intro a b c d ab bc cd t x w
      exact hspan _ _ _ _ (rl cd) (rl bc) (rl ab) t w x
  have negate {f q} (h : valid f q) : valid (negTurn f) (negSpan q) := by
    obtain ⟨hpack, hrun, hspan⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ab bc cd
      rcases hpack _ _ _ _ ab bc cd with h | h | h
      · exact Or.inl ⟨congrArg Bool.not h.1, congrArg Bool.not h.2⟩
      · exact Or.inr (Or.inl ⟨congrArg Bool.not h.1, congrArg Bool.not h.2⟩)
      · exact Or.inr (Or.inr ⟨congrArg Bool.not h.1, congrArg Bool.not h.2⟩)
    · intro a b c d e ab bc cd de t x y z
      exact hrun _ _ _ _ _ ab bc cd de (!t)
        (by simpa only [negTurn, Bool.not_not] using congrArg Bool.not x)
        (by simpa only [negTurn, Bool.not_not] using congrArg Bool.not y)
        (by simpa only [negTurn, Bool.not_not] using congrArg Bool.not z)
    · intro a b c d ab bc cd t x w
      have h := hspan _ _ _ _ ab bc cd (!t)
        (by simpa only [negTurn, Bool.not_not] using congrArg Bool.not x)
        (by simpa only [negTurn, Bool.not_not] using congrArg Bool.not w)
      simpa only [negSpan, Bool.not_not] using congrArg Bool.not h
  have eval1 {f q} (h : valid f q) := h1 f q h.1 h.2.1 h.2.2
  have eval2 {f q} (h : valid f q) := h2 f q h.1 h.2.1 h.2.2
  have eval3 {f q} (h : valid f q) := h3 f q h.1 h.2.1 h.2.2
  have reflected := reflect original
  have negated := negate original
  have both := negate reflected
  have c0 := eval1 original
  have c1 := eval1 reflected
  have c2 := eval1 negated
  have c3 := eval1 both
  have c4 := eval2 original
  have c5 := eval2 reflected
  have c6 := eval2 negated
  have c7 := eval2 both
  have c8 := eval3 original
  have c9 := eval3 negated
  have r5 : Fin.rev (5 : Fin 16) = 10 := rfl
  have r6 : Fin.rev (6 : Fin 16) = 9 := rfl
  have r7 : Fin.rev (7 : Fin 16) = 8 := rfl
  have r8 : Fin.rev (8 : Fin 16) = 7 := rfl
  have r9 : Fin.rev (9 : Fin 16) = 6 := rfl
  have r10 : Fin.rev (10 : Fin 16) = 5 := rfl
  simp only [revTurn, r6, r7, r8, r9] at c1
  simp only [negTurn] at c2 c9
  simp only [negTurn, revTurn, r6, r7, r8, r9] at c3
  simp only [revTurn, revSpan, r5, r6, r7, r8, r9, r10] at c5
  simp only [negTurn, negSpan] at c6
  simp only [negTurn, negSpan, revTurn, revSpan, r5, r6, r7, r8, r9, r10] at c7
  exact cover _ _ _ _ _ (hp 6 7 8 9 (by decide) (by decide) (by decide)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H1_R1
