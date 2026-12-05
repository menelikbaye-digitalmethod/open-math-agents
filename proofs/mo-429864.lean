import OMAStatements.S_mo_429864

open CategoryTheory

namespace OMA.P_mo_429864

/-- Kinds of morphisms: a zero morphism, the arrow `k + 1 ⟶ k`, an identity. -/
inductive K
  | zero
  | arr
  | one

/-- Composition of kinds: identities are neutral, everything else composes to zero. -/
def mul : K → K → K
  | K.one, k => k
  | K.zero, _ => K.zero
  | K.arr, K.one => K.arr
  | K.arr, _ => K.zero

/-- Which kinds exist from `x` to `y`. -/
def valid (x y : ℕ) : K → Prop
  | K.zero => True
  | K.arr => x = y + 1
  | K.one => x = y

/-- Objects: natural numbers. -/
structure V where
  n : ℕ

theorem valid_mul {x y z : ℕ} {k k' : K} (h : valid x y k) (h' : valid y z k') :
    valid x z (mul k k') := by
  cases k <;> cases k' <;> simp_all [valid, mul]

instance : Category V where
  Hom x y := {k : K // valid x.n y.n k}
  id x := ⟨K.one, rfl⟩
  comp f g := ⟨mul f.1 g.1, valid_mul f.2 g.2⟩
  id_comp := by
    rintro _ _ ⟨k, _⟩
    exact Subtype.ext (by cases k <;> rfl)
  comp_id := by
    rintro _ _ ⟨k, _⟩
    exact Subtype.ext (by cases k <;> rfl)
  assoc := by
    rintro _ _ _ _ ⟨k, _⟩ ⟨k', _⟩ ⟨k'', _⟩
    exact Subtype.ext (by cases k <;> cases k' <;> cases k'' <;> rfl)

/-- The lifting property in raw terms. -/
def lifts (a b : ℕ) (kf : K) (c d : ℕ) (kg : K) : Prop :=
  ∀ ku kv, valid a c ku → valid b d kv → mul ku kg = mul kf kv →
    ∃ kl, valid b c kl ∧ mul kf kl = ku ∧ mul kl kg = kv

theorem lp_iff {A B X Y : V} (f : A ⟶ B) (g : X ⟶ Y) :
    HasLiftingProperty f g ↔ lifts A.n B.n f.1 X.n Y.n g.1 := by
  constructor
  · intro h ku kv hu hv e
    have sq : CommSq (⟨ku, hu⟩ : A ⟶ X) f g (⟨kv, hv⟩ : B ⟶ Y) := ⟨Subtype.ext e⟩
    obtain ⟨⟨l, h1, h2⟩⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨l.1, l.2, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · intro h
    refine ⟨fun {u v} sq => ?_⟩
    obtain ⟨kl, hl, h1, h2⟩ := h u.1 v.1 u.2 v.2 (congrArg Subtype.val sq.w)
    exact ⟨⟨⟨⟨kl, hl⟩, Subtype.ext h1, Subtype.ext h2⟩⟩⟩

theorem N1 {a b : ℕ} {kf : K} (h : kf ≠ K.one) : ¬ lifts a b kf a b kf := by
  intro hl
  obtain ⟨kl, h1, h2, h3⟩ := hl K.one K.one rfl rfl (by cases kf <;> rfl)
  cases kf <;> cases kl <;> simp_all [mul, valid]

theorem N2 {a b d : ℕ} {kf : K} (h : kf ≠ K.one) : ¬ lifts a b kf a d K.zero := by
  intro hl
  obtain ⟨kl, h1, h2, h3⟩ := hl K.one K.zero rfl trivial (by cases kf <;> rfl)
  cases kf <;> cases kl <;> simp_all [mul, valid]

theorem N3 {a b c : ℕ} {kg : K} (h : kg ≠ K.one) : ¬ lifts a b K.zero c b kg := by
  intro hl
  obtain ⟨kl, h1, h2, h3⟩ := hl K.zero K.one trivial rfl (by cases kg <;> rfl)
  cases kg <;> cases kl <;> simp_all [mul, valid]

theorem N4 {a b c d : ℕ} {kf kg : K} (hac : a = c + 1) (hf : kf ≠ K.one) (hg : kg ≠ K.one)
    (hx : ¬ (kf = K.arr ∧ kg = K.zero)) : ¬ lifts a b kf c d kg := by
  intro hl
  obtain ⟨kl, h1, h2, h3⟩ := hl K.arr K.zero hac trivial
    (by cases kf <;> cases kg <;> simp_all [mul])
  cases kf <;> cases kg <;> cases kl <;> simp_all [mul, valid]

theorem N5 {a b c d : ℕ} {kf kg : K} (hbd : b = d + 1) (hf : kf ≠ K.one) (hg : kg ≠ K.one)
    (hx : ¬ (kf = K.zero ∧ kg = K.arr)) : ¬ lifts a b kf c d kg := by
  intro hl
  obtain ⟨kl, h1, h2, h3⟩ := hl K.zero K.arr trivial hbd
    (by cases kf <;> cases kg <;> simp_all [mul])
  cases kf <;> cases kg <;> cases kl <;> simp_all [mul, valid]

theorem P {a b c d : ℕ} {kf kg : K} (hf : valid a b kf) (hg : valid c d kg)
    (f1 : kf ≠ K.one) (g1 : kg ≠ K.one)
    (n1 : ¬ (kf = kg ∧ a = c ∧ b = d)) (n2 : ¬ (a = c ∧ kg = K.zero))
    (n3 : ¬ (b = d ∧ kf = K.zero)) (n4 : a = c + 1 → kf = K.arr ∧ kg = K.zero)
    (n5 : b = d + 1 → kf = K.zero ∧ kg = K.arr) : lifts a b kf c d kg := by
  intro ku kv hu hv e
  cases kf <;> cases kg <;> cases ku <;> cases kv <;>
    first
      | (refine ⟨K.zero, ?_⟩; simp_all [mul, valid]; done)
      | (refine ⟨K.one, ?_⟩; simp_all [mul, valid]; done)

theorem lifts_one_left {a b c d : ℕ} {kg : K} (h : valid a b K.one) :
    lifts a b K.one c d kg := by
  intro ku kv hu hv e
  have hab : a = b := h
  subst hab
  exact ⟨ku, hu, rfl, e⟩

theorem lifts_one_right {a b c d : ℕ} {kf : K} (h : valid c d K.one) :
    lifts a b kf c d K.one := by
  intro ku kv hu hv e
  have hcd : c = d := h
  subst hcd
  refine ⟨kv, hv, ?_, by cases kv <;> rfl⟩
  rw [← e]
  cases ku <;> rfl

/-- The raw computation: the double left orthogonal of (identities and the arrow `j + 1 ⟶ j`)
is (identities and the arrow `j + 2 ⟶ j + 1`). -/
theorem R {a b : ℕ} {kf : K} (j : ℕ) (hf : valid a b kf) :
    (∀ c d kg, valid c d kg → lifts c d kg (j + 1) j K.arr → lifts a b kf c d kg) ↔
      (kf = K.one ∨ (kf = K.arr ∧ b = j + 1)) := by
  constructor
  · intro h
    by_contra hn
    cases kf with
    | one => exact hn (Or.inl rfl)
    | zero =>
      by_cases ha : a = j + 2
      · by_cases hb : b = j
        · subst ha hb
          have hg : lifts (b + 1) (b + 1) K.zero (b + 1) b K.arr :=
            P trivial rfl (by simp) (by simp) (by simp) (by simp) (by simp)
              (by intro h; omega) (by simp)
          exact N4 (a := b + 2) (c := b + 1) (kf := K.zero) (kg := K.zero) rfl (by simp)
            (by simp) (by simp) (h (b + 1) (b + 1) K.zero trivial hg)
        · have hg : lifts 0 b K.zero (j + 1) j K.arr :=
            P trivial rfl (by simp) (by simp) (by simp) (by simp) (fun h => hb h.1)
              (by intro h; omega) (by simp)
          exact N3 (a := a) (b := b) (c := 0) (kg := K.zero) (by simp) (h 0 b K.zero trivial hg)
      · have hg : lifts a (j + 1) K.zero (j + 1) j K.arr :=
          P trivial rfl (by simp) (by simp) (by simp) (by simp) (by simp)
            (fun h => absurd h ha) (by simp)
        exact N2 (a := a) (b := b) (d := j + 1) (kf := K.zero) (by simp)
          (h a (j + 1) K.zero trivial hg)
    | arr =>
      have hab : a = b + 1 := hf
      by_cases hb : b = j
      · subst hab hb
        have hg : lifts (b + 1) (b + 1) K.zero (b + 1) b K.arr :=
          P trivial rfl (by simp) (by simp) (by simp) (by simp) (by simp)
            (by intro h; omega) (by simp)
        exact N2 (a := b + 1) (b := b) (d := b + 1) (kf := K.arr) (by simp)
          (h (b + 1) (b + 1) K.zero trivial hg)
      · have hb' : b ≠ j + 1 := fun e => hn (Or.inr ⟨rfl, e⟩)
        have hg : lifts a b K.arr (j + 1) j K.arr :=
          P hf rfl (by simp) (by simp) (fun h => hb h.2.2) (by simp) (by simp)
            (by intro h; omega) (by intro h; omega)
        exact N1 (a := a) (b := b) (kf := K.arr) (by simp) (h a b K.arr hf hg)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · intro c d kg _ _
      exact lifts_one_left hf
    · intro c d kg hg hl
      have ha : a = j + 2 := hf
      subst ha
      by_cases hk : kg = K.one
      · subst hk
        exact lifts_one_right hg
      · refine P hf hg (by simp) hk ?_ ?_ (by simp) ?_ ?_
        · rintro ⟨rfl, rfl, rfl⟩
          exact N4 rfl (by simp) (by simp) (by simp) hl
        · rintro ⟨rfl, rfl⟩
          exact N4 rfl (by simp) (by simp) (by simp) hl
        · intro hc
          refine ⟨rfl, ?_⟩
          have hc' : c = j + 1 := by omega
          subst hc'
          cases kg with
          | zero => rfl
          | one => exact absurd rfl hk
          | arr =>
            have hd : j + 1 = d + 1 := hg
            have hd' : d = j := by omega
            subst hd'
            exact absurd hl (N1 (by simp))
        · intro hd
          have hd' : d = j := by omega
          subst hd'
          exfalso
          cases kg with
          | zero => exact N3 (by simp) hl
          | one => exact hk rfl
          | arr =>
            have hc : c = d + 1 := hg
            subst hc
            exact N1 (by simp) hl

/-- The class consisting of the identities and the arrow `j + 1 ⟶ j`. -/
def A (j : ℕ) : MorphismProperty V := fun _ y f => f.1 = K.one ∨ (f.1 = K.arr ∧ y.n = j)

theorem memT_iff (j : ℕ) {X Y : V} (g : X ⟶ Y) :
    (A j).llp g ↔ lifts X.n Y.n g.1 (j + 1) j K.arr := by
  constructor
  · intro h
    have := h (⟨K.arr, rfl⟩ : (⟨j + 1⟩ : V) ⟶ ⟨j⟩) (Or.inr ⟨rfl, rfl⟩)
    exact (lp_iff _ _).1 this
  · intro h Z W p hp
    rw [lp_iff]
    obtain ⟨Z⟩ := Z
    obtain ⟨W⟩ := W
    obtain ⟨kp, hv⟩ := p
    rcases hp with h1 | ⟨h1, h2⟩
    · have h1' : kp = K.one := h1
      subst h1'
      exact lifts_one_right hv
    · have h1' : kp = K.arr := h1
      have h2' : W = j := h2
      subst h1' h2'
      have hZ : Z = W + 1 := hv
      subst hZ
      exact h

theorem llp_llp_A (j : ℕ) : (A j).llp.llp = A (j + 1) := by
  ext X Y f
  have key := R (a := X.n) (b := Y.n) (kf := f.1) j f.2
  constructor
  · intro h
    refine key.1 ?_
    intro c d kg hg hl
    have := h (⟨kg, hg⟩ : (⟨c⟩ : V) ⟶ ⟨d⟩) ((memT_iff j _).2 hl)
    exact (lp_iff _ _).1 this
  · intro h Z W g hg
    rw [lp_iff]
    exact key.2 h Z.n W.n g.1 g.2 ((memT_iff j g).1 hg)

theorem iter_even (k : ℕ) :
    (fun T : MorphismProperty V => T.llp)^[2 * k] (A 0) = A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    exact llp_llp_A k

theorem iter_odd (k : ℕ) :
    (fun T : MorphismProperty V => T.llp)^[2 * k + 1] (A 0) = (A k).llp := by
  rw [Function.iterate_succ_apply', iter_even]

theorem A_ne {p k : ℕ} (h : p ≠ k) : A p ≠ A k := by
  intro e
  have hmem : A p (⟨K.arr, rfl⟩ : (⟨p + 1⟩ : V) ⟶ ⟨p⟩) := Or.inr ⟨rfl, rfl⟩
  rw [e] at hmem
  rcases hmem with h1 | ⟨_, h2⟩
  · cases h1
  · exact h h2

theorem A_ne_llp (p k : ℕ) : A p ≠ (A k).llp := by
  intro e
  have hmem : (A k).llp (⟨K.zero, trivial⟩ : (⟨0⟩ : V) ⟶ ⟨k + 1⟩) := by
    rw [memT_iff]
    show lifts 0 (k + 1) K.zero (k + 1) k K.arr
    exact P trivial rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by intro h; omega)
      (by simp)
  rw [← e] at hmem
  rcases hmem with h1 | ⟨h1, _⟩
  · cases h1
  · cases h1

theorem distinct {m n : ℕ} (hmn : m < n) :
    (fun T : MorphismProperty V => T.llp)^[m + 1] (A 0) ≠
      (fun T : MorphismProperty V => T.llp)^[n + 1] (A 0) := by
  intro e
  have e2 := congrArg ((fun T : MorphismProperty V => T.llp)^[m + 1]) e
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show m + 1 + (m + 1) = 2 * (m + 1) by ring, iter_even] at e2
  rcases Nat.even_or_odd' (m + 1 + (n + 1)) with ⟨k, hk | hk⟩
  · rw [hk, iter_even] at e2
    exact A_ne (by omega) e2
  · rw [hk, iter_odd] at e2
    exact A_ne_llp _ _ e2

end OMA.P_mo_429864

theorem OMA.solution : type_of% @OMA.S_mo_429864.main := by
  refine ⟨OMA.P_mo_429864.V, inferInstance, OMA.P_mo_429864.A 0, ?_⟩
  intro m n e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact OMA.P_mo_429864.distinct h e
  · exact OMA.P_mo_429864.distinct h e.symm
