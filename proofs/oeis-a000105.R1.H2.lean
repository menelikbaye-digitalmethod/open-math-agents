import OMAReductions.R_oeis_a000105_R1

namespace OMA.PolyH2

open OMA.S_oeis_a000105

def sg (b : Bool) : ℤ := if b then -1 else 1

def lin (g : Bool × Bool × Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if g.1 then (sg g.2.1 * p.2, sg g.2.2 * p.1) else (sg g.2.1 * p.1, sg g.2.2 * p.2)

theorem lin_one (p : ℤ × ℤ) : lin (false, false, false) p = p := by simp [lin, sg]

def comp (g2 g1 : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor g1.1 g2.1, xor g2.2.1 (if g2.1 then g1.2.2 else g1.2.1),
    xor g2.2.2 (if g2.1 then g1.2.1 else g1.2.2))

def inv (g : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g.1, if g.1 then g.2.2 else g.2.1, if g.1 then g.2.1 else g.2.2)

theorem lin_add (g : Bool × Bool × Bool) (p q : ℤ × ℤ) :
    lin g (p + q) = lin g p + lin g q := by
  obtain ⟨w, a, b⟩ := g
  cases w <;> simp [lin, mul_add]

theorem lin_comp (g2 g1 : Bool × Bool × Bool) (p : ℤ × ℤ) :
    lin g2 (lin g1 p) = lin (comp g2 g1) p := by
  obtain ⟨w1, a1, b1⟩ := g1
  obtain ⟨w2, a2, b2⟩ := g2
  cases w1 <;> cases w2 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [lin, comp, sg]

theorem lin_inv (g : Bool × Bool × Bool) (p : ℤ × ℤ) : lin (inv g) (lin g p) = p := by
  obtain ⟨w, a, b⟩ := g
  cases w <;> cases a <;> cases b <;> simp [lin, inv, sg]

def Iso (S T : Finset (ℤ × ℤ)) : Prop :=
  ∃ g : Bool × Bool × Bool, ∃ d : ℤ × ℤ, T = S.image (fun p => lin g p + d)

theorem gs_iff (S T : Finset (ℤ × ℤ)) : GridSymEq S T ↔ Iso S T := by
  constructor
  · rintro ⟨dx, dy, sx, sy, sw, hsx, hsy, hT⟩
    have sign (s : ℤ) (hs : s = 1 ∨ s = -1) : ∃ b, sg b = s := by
      rcases hs with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨a, rfl⟩ := sign _ hsx
    obtain ⟨b, rfl⟩ := sign _ hsy
    refine ⟨(sw, a, b), (dx, dy), ?_⟩
    rw [hT]; congr 1; funext p; cases sw <;> simp [lin, add_comm]
  · rintro ⟨⟨w, a, b⟩, ⟨dx, dy⟩, hT⟩
    refine ⟨dx, dy, sg a, sg b, w, ?_, ?_, ?_⟩
    · cases a <;> simp [sg]
    · cases b <;> simp [sg]
    · rw [hT]; congr 1; funext p; cases w <;> simp [lin, add_comm]

theorem iso_equiv : Equivalence Iso := by
  refine ⟨fun S => ?_, fun {S T} h => ?_, fun {S T U} h1 h2 => ?_⟩
  · exact ⟨(false, false, false), 0, by simp [lin_one]⟩
  · obtain ⟨g, d, hT⟩ := h
    refine ⟨inv g, -(lin (inv g) d), ?_⟩
    rw [hT, Finset.image_image]
    have : ((fun p => lin (inv g) p + -lin (inv g) d) ∘ fun p => lin g p + d) = id := by
      funext p; simp [lin_add, lin_inv]
    rw [this, Finset.image_id]
  · obtain ⟨g1, d1, hT⟩ := h1
    obtain ⟨g2, d2, hU⟩ := h2
    refine ⟨comp g2 g1, lin g2 d1 + d2, ?_⟩
    rw [hU, hT, Finset.image_image]
    congr 1; funext p; simp [lin_add, lin_comp, add_assoc]

theorem gs_equiv : Equivalence GridSymEq := by
  have h : GridSymEq = Iso := by funext S T; exact propext (gs_iff S T)
  rw [h]; exact iso_equiv

def Tr (S T : Finset (ℤ × ℤ)) : Prop := ∃ d : ℤ × ℤ, T = S.image (fun p => p + d)

theorem img_add (S : Finset (ℤ × ℤ)) (d e : ℤ × ℤ) :
    (S.image (fun p => p + d)).image (fun p => p + e) = S.image (fun p => p + (d + e)) := by
  rw [Finset.image_image]; congr 1; funext p; simp [add_assoc]

theorem tr_equiv : Equivalence Tr := by
  refine ⟨fun S => ⟨0, by simp⟩, fun {S T} h => ?_, fun {S T U} h1 h2 => ?_⟩
  · obtain ⟨d, hT⟩ := h
    refine ⟨-d, ?_⟩
    rw [hT, img_add]; simp
  · obtain ⟨d1, hT⟩ := h1
    obtain ⟨d2, hU⟩ := h2
    exact ⟨d1 + d2, by rw [hU, hT, img_add]⟩

theorem quot_exact {α : Type} {r : α → α → Prop} (h : Equivalence r) {a b : α}
    (hab : Quot.mk r a = Quot.mk r b) : r a b :=
  (Equivalence.eqvGen_iff h).1 (Quot.eqvGen_exact hab)

theorem adj_fst (p q : ℤ × ℤ) (h : gridAdj p q) : q.1 - p.1 ≤ 1 ∧ p.1 - q.1 ≤ 1 := by
  unfold gridAdj at h
  omega

theorem adj_snd (p q : ℤ × ℤ) (h : gridAdj p q) : q.2 - p.2 ≤ 1 ∧ p.2 - q.2 ≤ 1 := by
  unfold gridAdj at h
  omega

theorem ivt (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ)
    (hf : ∀ p q, gridAdj p q → f q - f p ≤ 1 ∧ f p - f q ≤ 1) (a b : ℤ × ℤ) (ha : a ∈ S)
    (h : Relation.ReflTransGen (fun p q => p ∈ S ∧ q ∈ S ∧ gridAdj p q) a b) :
    ∀ k, (f a ≤ k ∧ k ≤ f b) ∨ (f b ≤ k ∧ k ≤ f a) → ∃ c ∈ S, f c = k := by
  induction h with
  | refl => intro k hk; exact ⟨a, ha, by omega⟩
  | @tail b c _ hbc ih =>
    intro k hk
    obtain ⟨_, hc, hadj⟩ := hbc
    have := hf _ _ hadj
    by_cases hkc : k = f c
    · exact ⟨c, hc, hkc.symm⟩
    · exact ih k (by omega)

theorem span (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : IsPolyomino n S) (f : ℤ × ℤ → ℤ)
    (hf : ∀ p q, gridAdj p q → f q - f p ≤ 1 ∧ f p - f q ≤ 1) (a b : ℤ × ℤ)
    (ha : a ∈ S) (hb : b ∈ S) : f b - f a < n := by
  by_cases hab : f b ≤ f a
  · have : 0 < S.card := Finset.card_pos.2 ⟨a, ha⟩
    rw [hS.1] at this
    omega
  · have hsub : Finset.Icc (f a) (f b) ⊆ S.image f := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨c, hc, rfl⟩ := ivt S f hf a b ha (hS.2 a ha b hb) k (Or.inl hk)
      exact Finset.mem_image_of_mem f hc
    have h1 := Finset.card_le_card hsub
    have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
    rw [Int.card_Icc] at h1
    rw [hS.1] at h2
    omega

noncomputable def B (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)

theorem norm_box (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : IsPolyomino n S) :
    ∃ d : ℤ × ℤ, S.image (fun p => p + d) ⊆ B n := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  · refine ⟨-a, ?_⟩
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    have h1 := span n S hS Prod.fst adj_fst a b ha hb
    have h2 := span n S hS Prod.fst adj_fst b a hb ha
    have h3 := span n S hS Prod.snd adj_snd a b ha hb
    have h4 := span n S hS Prod.snd adj_snd b a hb ha
    simp only [B, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg]
    omega

abbrev Pol (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) := {S : Finset (ℤ × ℤ) // IsPolyomino n S ∧ P S}

abbrev FixQ (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) :=
  Quot (fun S T : Pol n P => ∃ d : ℤ × ℤ, T.1 = S.1.image (fun p => p + d))

abbrev FreeQ (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) :=
  Quot (fun S T : Pol n P => GridSymEq S.1 T.1)

theorem sub_equiv {α β : Type} (f : α → β) {r : β → β → Prop} (h : Equivalence r) :
    Equivalence (fun a b => r (f a) (f b)) :=
  ⟨fun a => h.refl (f a), fun hab => h.symm hab, fun h1 h2 => h.trans h1 h2⟩

theorem finite_fix (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) : Finite (FixQ n P) := by
  let dd : FixQ n P → ℤ × ℤ := fun x => Classical.choose (norm_box n _ x.out.2.1)
  have hdd : ∀ x : FixQ n P, x.out.1.image (fun p => p + dd x) ⊆ B n :=
    fun x => Classical.choose_spec (norm_box n _ x.out.2.1)
  let φ : FixQ n P → (B n).powerset := fun x =>
    ⟨x.out.1.image (fun p => p + dd x), Finset.mem_powerset.2 (hdd x)⟩
  refine Finite.of_injective φ ?_
  intro x y hxy
  have h : x.out.1.image (fun p => p + dd x) = y.out.1.image (fun p => p + dd y) :=
    congrArg Subtype.val hxy
  rw [← Quot.out_eq x, ← Quot.out_eq y]
  apply Quot.sound
  refine ⟨dd x - dd y, ?_⟩
  rw [sub_eq_add_neg, ← img_add, h, img_add]
  simp

theorem proj_surj (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) :
    ∃ f : FixQ n P → FreeQ n P, Function.Surjective f := by
  refine ⟨Quot.map id (fun a b h => ?_), ?_⟩
  · obtain ⟨d, h⟩ := h
    exact (gs_iff _ _).2 ⟨(false, false, false), d, by simpa [lin_one] using h⟩
  · intro y
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    exact ⟨Quot.mk _ a, rfl⟩

theorem main_le (n : ℕ) (P Q : Finset (ℤ × ℤ) → Prop) (hPQ : ∀ S, P S → Q S) :
    Nat.card (FreeQ n P) ≤ Nat.card (FixQ n Q) ∧
      Nat.card (FixQ n P) ≤ 8 * Nat.card (FreeQ n Q) := by
  have := finite_fix n P
  have := finite_fix n Q
  let incl : FixQ n P → FixQ n Q :=
    Quot.map (fun S => ⟨S.1, S.2.1, hPQ _ S.2.2⟩) (fun a b h => h)
  have incl_inj : Function.Injective incl := by
    intro x y hxy
    rw [← Quot.out_eq x, ← Quot.out_eq y] at hxy ⊢
    apply Quot.sound
    exact quot_exact (sub_equiv (fun S : Pol n Q => S.1) tr_equiv) hxy
  have hFix : Nat.card (FixQ n P) ≤ Nat.card (FixQ n Q) :=
    Nat.card_le_card_of_injective incl incl_inj
  obtain ⟨pr, hpr⟩ := proj_surj n P
  obtain ⟨prQ, hprQ⟩ := proj_surj n Q
  have : Finite (FreeQ n Q) := Finite.of_surjective prQ hprQ
  have hFree : Nat.card (FreeQ n P) ≤ Nat.card (FixQ n P) :=
    Nat.card_le_card_of_surjective pr hpr
  have key : ∀ x : FixQ n Q, ∃ g : Bool × Bool × Bool, ∃ d : ℤ × ℤ,
      x.out.1 = (Quot.mk _ x.out : FreeQ n Q).out.1.image (fun p => lin g p + d) := by
    intro x
    have h1 : Quot.mk _ (Quot.mk _ x.out : FreeQ n Q).out = (Quot.mk _ x.out : FreeQ n Q) :=
      Quot.out_eq _
    have h2 := quot_exact (sub_equiv (fun S : Pol n Q => S.1) gs_equiv) h1
    exact (gs_iff _ _).1 h2
  let F : FixQ n Q → FreeQ n Q × (Bool × Bool × Bool) := fun x =>
    ((Quot.mk _ x.out : FreeQ n Q), Classical.choose (key x))
  have F_inj : Function.Injective F := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨dx, hx⟩ := Classical.choose_spec (key x)
    obtain ⟨dy, hy⟩ := Classical.choose_spec (key y)
    change Classical.choose (key x) = Classical.choose (key y) at h2
    change (Quot.mk _ x.out : FreeQ n Q) = Quot.mk _ y.out at h1
    rw [h2, h1] at hx
    rw [← Quot.out_eq x, ← Quot.out_eq y]
    apply Quot.sound
    refine ⟨dy - dx, ?_⟩
    rw [hy, hx, Finset.image_image]
    congr 1
    funext p
    simp only [Function.comp]
    abel
  have hF : Nat.card (FixQ n Q) ≤ Nat.card (FreeQ n Q × (Bool × Bool × Bool)) :=
    Nat.card_le_card_of_injective F F_inj
  have h8 : Nat.card (Bool × Bool × Bool) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [Nat.card_prod, h8] at hF
  constructor
  · omega
  · omega

end OMA.PolyH2

theorem OMA.solution : OMA.R_oeis_a000105_R1.H2 := by
  unfold OMA.R_oeis_a000105_R1.H2
  intro fixed free n P Q h
  exact OMA.PolyH2.main_le n P Q h
