import OMAStatements.S_oeis_a318778

-- Problem: A318778: Number of different positions that an elementary sphinx can occupy in a sphinx of order n.
-- Upstream: formal-conjectures statements/oeis-a318778.lean:0 (declaration OMA.S_oeis_a318778.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P318778
open OMA.S_oeis_a318778 Finset

/-- The 12 orientations of the sphinx, translated so that the least `x` and the least `y` are 0.
Orientation `2 k + f` is `k` rotations followed by `f` reflections. -/
def O0 : Finset Cell := {(0,0,false),(0,0,true),(0,1,false),(1,0,false),(1,0,true),(2,0,false)}
def O1 : Finset Cell := {(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(1,0,false)}
def O2 : Finset Cell := {(0,1,true),(1,0,true),(1,1,false),(1,1,true),(1,2,false),(1,2,true)}
def O3 : Finset Cell := {(0,1,true),(1,0,true),(1,1,false),(1,1,true),(2,1,false),(2,1,true)}
def O4 : Finset Cell := {(0,1,true),(0,2,false),(1,0,false),(1,0,true),(1,1,false),(2,0,false)}
def O5 : Finset Cell := {(0,1,false),(0,1,true),(0,2,false),(1,0,true),(1,1,false),(2,0,false)}
def O6 : Finset Cell := {(0,1,true),(1,1,false),(1,1,true),(2,0,true),(2,1,false),(2,1,true)}
def O7 : Finset Cell := {(0,2,true),(1,0,true),(1,1,false),(1,1,true),(1,2,false),(1,2,true)}
def O8 : Finset Cell := {(0,0,false),(0,0,true),(0,1,false),(0,1,true),(0,2,false),(1,1,false)}
def O9 : Finset Cell := {(0,0,false),(0,0,true),(1,0,false),(1,0,true),(1,1,false),(2,0,false)}
def O10 : Finset Cell := {(0,2,true),(1,1,true),(1,2,false),(1,2,true),(2,0,true),(2,1,false)}
def O11 : Finset Cell := {(0,2,true),(1,1,true),(1,2,false),(2,0,true),(2,1,false),(2,1,true)}

def O : Fin 12 → Finset Cell :=
  ![O0, O1, O2, O3, O4, O5, O6, O7, O8, O9, O10, O11]

def kf : Fin 12 → Fin 6 × Bool :=
  ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),
    (3,false),(3,true),(4,false),(4,true),(5,false),(5,true)]

def off : Fin 12 → ℤ × ℤ :=
  ![(0,0),(0,0),(-2,0),(0,-2),(-3,0),(0,-3),(-3,-2),(-2,-3),(0,-3),(-3,0),(0,-3),(-3,0)]

lemma orient : ∀ i : Fin 12,
    (unitSphinx.image rot^[(kf i).1.val]).image (if (kf i).2 then refl else id)
      = (O i).image (shift (off i)) := by
  decide

lemma kf_surj : ∀ (k : Fin 6) (f : Bool), ∃ i, kf i = (k, f) := by decide

lemma O_norm : ∀ i : Fin 12, (∃ c ∈ O i, c.1 = 0) ∧ (∀ c ∈ O i, 0 ≤ c.1) ∧
    (∃ c ∈ O i, c.2.1 = 0) ∧ (∀ c ∈ O i, 0 ≤ c.2.1) := by
  decide

lemma O_inj : ∀ i j : Fin 12, O i = O j → i = j := by decide

lemma shift_shift (s t : ℤ × ℤ) (c : Cell) : shift t (shift s c) = shift (s + t) c := by
  simp [shift, add_assoc]

lemma shift_inj (t : ℤ × ℤ) : Function.Injective (shift t) := by
  rintro ⟨x, y, b⟩ ⟨x', y', b'⟩ h
  simpa [shift] using h

lemma key_le {i j : Fin 12} {t t' : ℤ × ℤ}
    (h : (O i).image (shift t) = (O j).image (shift t')) : t'.1 ≤ t.1 ∧ t'.2 ≤ t.2 := by
  obtain ⟨⟨c, hc, hc0⟩, -, ⟨d, hd, hd0⟩, -⟩ := O_norm i
  have h1 : shift t c ∈ (O j).image (shift t') := h ▸ mem_image_of_mem _ hc
  have h2 : shift t d ∈ (O j).image (shift t') := h ▸ mem_image_of_mem _ hd
  obtain ⟨c', hc', e1⟩ := mem_image.mp h1
  obtain ⟨d', hd', e2⟩ := mem_image.mp h2
  have n1 := (O_norm j).2.1 c' hc'
  have n2 := (O_norm j).2.2.2 d' hd'
  have e1' := congrArg (fun c : Cell => c.1) e1
  have e2' := congrArg (fun c : Cell => c.2.1) e2
  simp only [shift] at e1' e2'
  constructor <;> omega

lemma key_inj {i j : Fin 12} {t t' : ℤ × ℤ}
    (h : (O i).image (shift t) = (O j).image (shift t')) : i = j ∧ t = t' := by
  have h1 := key_le h
  have h2 := key_le h.symm
  have ht : t = t' := Prod.ext (by omega) (by omega)
  subst ht
  exact ⟨O_inj i j (image_injective (shift_inj t) h), rfl⟩

lemma count_eq (n : ℕ) (Tn : Fin 12 → Finset (ℤ × ℤ))
    (h : ∀ i t, t ∈ Tn i ↔ ∀ c ∈ O i, inSphinx n (shift t c)) :
    a n = ∑ i, (Tn i).card := by
  have hset : {P : Finset Cell | IsPlacement n P}
      = ↑(univ.biUnion fun i => (Tn i).image fun t => (O i).image (shift t)) := by
    ext P
    rw [Set.mem_ofPred_eq, mem_coe]
    constructor
    · rintro ⟨⟨k, f, t, rfl⟩, hin⟩
      obtain ⟨i, hi⟩ := kf_surj k f
      have ho := orient i
      rw [hi] at ho
      simp only at ho
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨off i + t, ?_, ?_⟩⟩
      · rw [h]
        intro c hc
        apply hin
        rw [ho, image_image]
        exact mem_image.mpr ⟨c, hc, shift_shift _ _ _⟩
      · rw [ho, image_image]
        apply image_congr
        intro c _
        exact (shift_shift _ _ _).symm
    · intro hP
      obtain ⟨i, -, hP⟩ := mem_biUnion.mp hP
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hP
      refine ⟨⟨(kf i).1, (kf i).2, t - off i, ?_⟩, ?_⟩
      · rw [orient i, image_image]
        apply image_congr
        intro c _
        simp [shift_shift]
      · intro c hc
        obtain ⟨c0, hc0, rfl⟩ := mem_image.mp hc
        exact (h i t).mp ht c0 hc0
  rw [a, hset, Set.ncard_coe_finset, card_biUnion]
  · apply sum_congr rfl
    intro i _
    apply card_image_of_injective
    intro t t' e
    exact (key_inj e).2
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro P h1 h2
    obtain ⟨t, -, rfl⟩ := mem_image.mp h1
    obtain ⟨t', -, e⟩ := mem_image.mp h2
    exact hij (key_inj e.symm).1

/-- Rows `y = l, …, l + k - 1`, row `y` holding the points `0 ≤ x ≤ C - y`. -/
noncomputable def G (l : ℤ) (k : ℕ) (C : ℤ) : Finset (ℤ × ℤ) :=
  (range k).biUnion fun j => (Icc 0 (C - l - j)).image fun x => (x, l + j)

lemma mem_G {l : ℤ} {k : ℕ} {C x y : ℤ} :
    (x, y) ∈ G l k C ↔ l ≤ y ∧ y < l + k ∧ 0 ≤ x ∧ x + y ≤ C := by
  simp only [G, mem_biUnion, mem_range, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, x', ⟨h1, h2⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(y - l).toNat, by omega, x, by omega, rfl, by omega⟩

lemma G_zero (l C : ℤ) : G l 0 C = ∅ := by simp [G]

lemma card_G (l : ℤ) (k : ℕ) (C : ℤ) :
    (G l k C).card = ∑ j ∈ range k, (C - l - j + 1).toNat := by
  rw [G, card_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Int.card_Icc, sub_zero]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p h1 h2
    obtain ⟨_, -, e1⟩ := mem_image.mp h1
    obtain ⟨_, -, e2⟩ := mem_image.mp h2
    have := congrArg Prod.snd (e1.trans e2.symm)
    simp only at this
    omega

lemma two_card_G (l C : ℤ) : ∀ k : ℕ, (k = 0 ∨ l + k ≤ C + 2) →
    2 * ((G l k C).card : ℤ) = k * (2 * (C - l) - k + 3) := by
  intro k
  rw [card_G]
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have h' : l + (k + 1 : ℕ) ≤ C + 2 := by omega
    rw [sum_range_succ, Nat.cast_add, mul_add, ih (Or.inr (by omega)),
      Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

/-- The translations admitted by an orientation with parameters `a, s, c, e`. -/
noncomputable def Tf (a s c : ℤ) (e : Bool) (n : ℕ) : Finset (ℤ × ℤ) :=
  G 0 (n - 2) (3 * n - a) ∪ G (n - 2) 1 (s * n + c + n - 2)
    ∪ G (n - 1) (n - a + 2 : ℤ).toNat (2 * n - a)
    ∪ (if e then {((n : ℤ) - 1, (n : ℤ) - 1)} else ∅)

noncomputable def T (n : ℕ) : Fin 12 → Finset (ℤ × ℤ) :=
  ![Tf 3 2 (-1) true n, Tf 3 1 (-1) false n, Tf 5 1 (-3) false n, Tf 5 2 (-3) false n,
    Tf 3 1 (-1) false n, Tf 3 1 (-1) false n, Tf 5 2 (-3) false n, Tf 5 1 (-3) false n,
    Tf 3 1 (-1) false n, Tf 3 2 (-1) false n, Tf 5 1 (-3) false n, Tf 5 1 (-2) false n]

lemma mem_T_0 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 2 (-1) true n ↔ ∀ c ∈ O0, inSphinx n (shift (x, y) c) := by
  simp [O0, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_1 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 1 (-1) false n ↔ ∀ c ∈ O1, inSphinx n (shift (x, y) c) := by
  simp [O1, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_2 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 1 (-3) false n ↔ ∀ c ∈ O2, inSphinx n (shift (x, y) c) := by
  simp [O2, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_3 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 2 (-3) false n ↔ ∀ c ∈ O3, inSphinx n (shift (x, y) c) := by
  simp [O3, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_4 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 1 (-1) false n ↔ ∀ c ∈ O4, inSphinx n (shift (x, y) c) := by
  simp [O4, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_5 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 1 (-1) false n ↔ ∀ c ∈ O5, inSphinx n (shift (x, y) c) := by
  simp [O5, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_6 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 2 (-3) false n ↔ ∀ c ∈ O6, inSphinx n (shift (x, y) c) := by
  simp [O6, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_7 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 1 (-3) false n ↔ ∀ c ∈ O7, inSphinx n (shift (x, y) c) := by
  simp [O7, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_8 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 1 (-1) false n ↔ ∀ c ∈ O8, inSphinx n (shift (x, y) c) := by
  simp [O8, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_9 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 3 2 (-1) false n ↔ ∀ c ∈ O9, inSphinx n (shift (x, y) c) := by
  simp [O9, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_10 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 1 (-3) false n ↔ ∀ c ∈ O10, inSphinx n (shift (x, y) c) := by
  simp [O10, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T_11 (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) :
    (x, y) ∈ Tf 5 1 (-2) false n ↔ ∀ c ∈ O11, inSphinx n (shift (x, y) c) := by
  simp [O11, Tf, mem_G, inSphinx, shift]
  omega

lemma mem_T (n : ℕ) (hn : 2 ≤ n) :
    ∀ i t, t ∈ T n i ↔ ∀ c ∈ O i, inSphinx n (shift t c) := by
  rintro i ⟨x, y⟩
  fin_cases i
  · exact mem_T_0 n hn x y
  · exact mem_T_1 n hn x y
  · exact mem_T_2 n hn x y
  · exact mem_T_3 n hn x y
  · exact mem_T_4 n hn x y
  · exact mem_T_5 n hn x y
  · exact mem_T_6 n hn x y
  · exact mem_T_7 n hn x y
  · exact mem_T_8 n hn x y
  · exact mem_T_9 n hn x y
  · exact mem_T_10 n hn x y
  · exact mem_T_11 n hn x y

lemma two_card_Tf (a s c : ℤ) (e : Bool) (m : ℕ) (ha : a = 3 ∨ a = 5)
    (hs : 0 ≤ s * (m + 2 : ℕ) + c + 1) :
    2 * ((Tf a s c e (m + 2)).card : ℤ) =
      m * (5 * m + 15 - 2 * a) + 2 * (s * (m + 2) + c + 1) + (m + 4 - a) * (m + 5 - a)
        + (if e then 2 else 0) := by
  rw [Tf, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · have h1 := two_card_G 0 (3 * (m + 2 : ℕ) - a) (m + 2 - 2) (Or.inr (by omega))
    have h2 := two_card_G ((m + 2 : ℕ) - 2) (s * (m + 2 : ℕ) + c + (m + 2 : ℕ) - 2) 1
      (Or.inr (by push_cast at hs ⊢; omega))
    have h3 := two_card_G ((m + 2 : ℕ) - 1) (2 * (m + 2 : ℕ) - a)
      ((m + 2 : ℕ) - a + 2 : ℤ).toNat (by omega)
    have h4 : (((if e then {(((m + 2 : ℕ) : ℤ) - 1, ((m + 2 : ℕ) : ℤ) - 1)} else ∅ :
        Finset (ℤ × ℤ)).card : ℕ) : ℤ) = if e then 1 else 0 := by
      cases e <;> simp
    have hk : ((((m + 2 : ℕ) - a + 2 : ℤ).toNat : ℕ) : ℤ) = m + 4 - a ∨ (m = 0 ∧ a = 5) := by
      omega
    have hm : ((m + 2 - 2 : ℕ) : ℤ) = m := by omega
    push_cast at h1 h2 h3 h4 hk hm ⊢
    rw [hm] at h1
    rcases hk with hk | ⟨rfl, rfl⟩
    · rw [hk] at h3
      cases e <;> simp only [if_true, if_false, Bool.false_eq_true] at h4 ⊢ <;>
        linear_combination h1 + h2 + h3 + 2 * h4
    · simp [G_zero] at h2 ⊢
      cases e <;> simp at h4 ⊢ <;> omega
  all_goals
    rw [disjoint_left]
    rintro ⟨x, y⟩
    cases e <;> simp [mem_G] <;> omega

lemma sum_T (m : ℕ) :
    2 * ((∑ i, (T (m + 2) i).card : ℕ) : ℤ) = 72 * (m + 2) ^ 2 - 160 * (m + 2) + 88 := by
  have h1 := two_card_Tf 3 2 (-1) true m (Or.inl rfl) (by push_cast; omega)
  have h2 := two_card_Tf 3 1 (-1) false m (Or.inl rfl) (by push_cast; omega)
  have h3 := two_card_Tf 5 1 (-3) false m (Or.inr rfl) (by push_cast; omega)
  have h4 := two_card_Tf 5 2 (-3) false m (Or.inr rfl) (by push_cast; omega)
  have h5 := two_card_Tf 3 2 (-1) false m (Or.inl rfl) (by push_cast; omega)
  have h6 := two_card_Tf 5 1 (-2) false m (Or.inr rfl) (by push_cast; omega)
  simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 h3 h4 h5 h6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, T]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  linear_combination h1 + 4 * h2 + 3 * h3 + 2 * h4 + h5 + h6

def T1 : Fin 12 → Finset (ℤ × ℤ) := fun i => if i = 0 then {(0, 0)} else ∅

lemma mem_T1 : ∀ i t, t ∈ T1 i ↔ ∀ c ∈ O i, inSphinx 1 (shift t c) := by
  rintro i ⟨x, y⟩
  fin_cases i
  · show (x, y) ∈ ({(0, 0)} : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O0, inSphinx 1 (shift (x, y) c)
    simp [O0, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O1, inSphinx 1 (shift (x, y) c)
    simp [O1, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O2, inSphinx 1 (shift (x, y) c)
    simp [O2, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O3, inSphinx 1 (shift (x, y) c)
    simp [O3, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O4, inSphinx 1 (shift (x, y) c)
    simp [O4, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O5, inSphinx 1 (shift (x, y) c)
    simp [O5, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O6, inSphinx 1 (shift (x, y) c)
    simp [O6, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O7, inSphinx 1 (shift (x, y) c)
    simp [O7, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O8, inSphinx 1 (shift (x, y) c)
    simp [O8, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O9, inSphinx 1 (shift (x, y) c)
    simp [O9, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O10, inSphinx 1 (shift (x, y) c)
    simp [O10, inSphinx, shift]
    omega
  · show (x, y) ∈ (∅ : Finset (ℤ × ℤ)) ↔ ∀ c ∈ O11, inSphinx 1 (shift (x, y) c)
    simp [O11, inSphinx, shift]
    omega

end OMA.P318778

open OMA.P318778 OMA.S_oeis_a318778 in
theorem OMA.solution : type_of% @OMA.S_oeis_a318778.main := by
  refine ⟨?_, ?_⟩
  · rw [count_eq 1 T1 mem_T1]
    decide
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [count_eq (m + 2) (T (m + 2)) (mem_T (m + 2) (by omega))]
    have := sum_T m
    push_cast at this ⊢
    linarith
