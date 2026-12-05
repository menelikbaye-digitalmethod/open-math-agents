import OMAStatements.S_oeis_a400778


namespace OMA.P400778
open Relation

section Generic
variable {V : Type*}

theorem eg_mono {r s : V → V → Prop} (h : ∀ a b, r a b → EqvGen s a b) {x y : V}
    (hxy : EqvGen r x y) : EqvGen s x y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl a => exact EqvGen.refl a
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem eg_congr {r s : V → V → Prop} (h1 : ∀ a b, r a b → EqvGen s a b)
    (h2 : ∀ a b, s a b → EqvGen r a b) (x y : V) : EqvGen r x y ↔ EqvGen s x y :=
  ⟨eg_mono h1, eg_mono h2⟩

theorem eg_empty (x y : V) : EqvGen (fun _ _ : V => False) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact hab.elim
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact EqvGen.refl x

/-- Adding one edge to an equivalence closure. -/
theorem eg_add (r : V → V → Prop) (a b x y : V) :
    EqvGen (fun u v => r u v ∨ (u = a ∧ v = b)) x y ↔
      EqvGen r x y ∨ (EqvGen r x a ∧ EqvGen r b y) ∨ (EqvGen r x b ∧ EqvGen r a y) := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with h | ⟨rfl, rfl⟩
      · exact Or.inl (EqvGen.rel _ _ h)
      · exact Or.inr (Or.inl ⟨EqvGen.refl _, EqvGen.refl _⟩)
    | refl u => exact Or.inl (EqvGen.refl u)
    | symm u v _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨EqvGen.symm _ _ h2, EqvGen.symm _ _ h1⟩)
      · exact Or.inr (Or.inl ⟨EqvGen.symm _ _ h2, EqvGen.symm _ _ h1⟩)
    | trans u v w _ _ ih1 ih2 =>
      have T := @EqvGen.trans V r
      have S := @EqvGen.symm V r
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (T _ _ _ h k)
      · exact Or.inr (Or.inl ⟨T _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨T _ _ _ h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, T _ _ _ h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (T _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, T _ _ _ h2 k⟩)
      · exact Or.inl (T _ _ _ h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · intro h
    have E : ∀ u v, r u v → EqvGen (fun u v => r u v ∨ (u = a ∧ v = b)) u v :=
      fun u v huv => EqvGen.rel _ _ (Or.inl huv)
    have hab : EqvGen (fun u v => r u v ∨ (u = a ∧ v = b)) a b := EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact eg_mono E h
    · exact EqvGen.trans _ _ _ (eg_mono E h1) (EqvGen.trans _ _ _ hab (eg_mono E h2))
    · exact EqvGen.trans _ _ _ (eg_mono E h1)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ hab) (eg_mono E h2))

/-- Gluing: edges of `S` avoid the deep part `D`. -/
def RS' (R S : V → V → Prop) (D : V → Prop) (a b : V) : Prop :=
  (¬ D a ∧ ¬ D b ∧ EqvGen R a b) ∨ S a b

def GE (R S : V → V → Prop) (D : V → Prop) (x y : V) : Prop :=
  (D x ∧ D y ∧ EqvGen R x y) ∨
    ∃ a b, ¬ D a ∧ ¬ D b ∧ EqvGen R x a ∧ EqvGen R y b ∧ EqvGen (RS' R S D) a b

theorem glue (R S : V → V → Prop) (D : V → Prop) (hS : ∀ a b, S a b → ¬ D a ∧ ¬ D b)
    (x y : V) : EqvGen (fun a b => R a b ∨ S a b) x y ↔ GE R S D x y := by
  have T := @EqvGen.trans V R
  have Sy := @EqvGen.symm V R
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with h | h
      · by_cases hu : D u
        · by_cases hv : D v
          · exact Or.inl ⟨hu, hv, EqvGen.rel _ _ h⟩
          · exact Or.inr ⟨v, v, hv, hv, EqvGen.rel _ _ h, EqvGen.refl _, EqvGen.refl _⟩
        · exact Or.inr ⟨u, u, hu, hu, EqvGen.refl _, Sy _ _ (EqvGen.rel _ _ h), EqvGen.refl _⟩
      · obtain ⟨hu, hv⟩ := hS u v h
        exact Or.inr ⟨u, v, hu, hv, EqvGen.refl _, EqvGen.refl _, EqvGen.rel _ _ (Or.inr h)⟩
    | refl u =>
      by_cases hu : D u
      · exact Or.inl ⟨hu, hu, EqvGen.refl _⟩
      · exact Or.inr ⟨u, u, hu, hu, EqvGen.refl _, EqvGen.refl _, EqvGen.refl _⟩
    | symm u v _ ih =>
      rcases ih with ⟨h1, h2, h3⟩ | ⟨a, b, ha, hb, h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1, Sy _ _ h3⟩
      · exact Or.inr ⟨b, a, hb, ha, h2, h1, EqvGen.symm _ _ h3⟩
    | trans u v w _ _ ih1 ih2 =>
      rcases ih1 with ⟨h1, h2, h3⟩ | ⟨a, b, ha, hb, h1, h2, h3⟩ <;>
        rcases ih2 with ⟨k1, k2, k3⟩ | ⟨c, d, hc, hd, k1, k2, k3⟩
      · exact Or.inl ⟨h1, k2, T _ _ _ h3 k3⟩
      · exact Or.inr ⟨c, d, hc, hd, T _ _ _ h3 k1, k2, k3⟩
      · exact Or.inr ⟨a, b, ha, hb, h1, T _ _ _ (Sy _ _ k3) h2, h3⟩
      · have hbc : EqvGen (RS' R S D) b c :=
          EqvGen.rel _ _ (Or.inl ⟨hb, hc, T _ _ _ (Sy _ _ h2) k1⟩)
        exact Or.inr ⟨a, d, ha, hd, h1, k2, EqvGen.trans _ _ _ h3 (EqvGen.trans _ _ _ hbc k3)⟩
  · have E1 : ∀ u v, R u v → EqvGen (fun a b => R a b ∨ S a b) u v :=
      fun u v h => EqvGen.rel _ _ (Or.inl h)
    have E2 : ∀ u v, RS' R S D u v → EqvGen (fun a b => R a b ∨ S a b) u v := by
      intro u v h
      rcases h with ⟨_, _, h⟩ | h
      · exact eg_mono E1 h
      · exact EqvGen.rel _ _ (Or.inr h)
    rintro (⟨_, _, h⟩ | ⟨a, b, _, _, h1, h2, h3⟩)
    · exact eg_mono E1 h
    · exact EqvGen.trans _ _ _ (eg_mono E1 h1)
        (EqvGen.trans _ _ _ (eg_mono E2 h3) (EqvGen.symm _ _ (eg_mono E1 h2)))

theorem GE_out {R S : V → V → Prop} {D : V → Prop} {x y : V} (hx : ¬ D x) (hy : ¬ D y) :
    GE R S D x y ↔ EqvGen (RS' R S D) x y := by
  constructor
  · rintro (⟨h, _, _⟩ | ⟨a, b, ha, hb, h1, h2, h3⟩)
    · exact (hx h).elim
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl ⟨hx, ha, h1⟩))
        (EqvGen.trans _ _ _ h3 (EqvGen.rel _ _ (Or.inl ⟨hb, hy, EqvGen.symm _ _ h2⟩)))
  · intro h; exact Or.inr ⟨x, y, hx, hy, EqvGen.refl _, EqvGen.refl _, h⟩

theorem GE_deep {R S : V → V → Prop} {D : V → Prop} {x y : V} (hx : D x) (hy : ¬ D y)
    (h : GE R S D x y) : ∃ a, ¬ D a ∧ EqvGen R x a := by
  rcases h with ⟨_, h, _⟩ | ⟨a, _, ha, _, h1, _, _⟩
  · exact (hy h).elim
  · exact ⟨a, ha, h1⟩

/-- Pulling an equivalence closure back along an injection whose range contains every edge. -/
theorem eg_embed {W : Type*} (ι : W → V) (hι : Function.Injective ι) (Q : V → V → Prop)
    (hQ : ∀ a b, Q a b → (∃ x, ι x = a) ∧ (∃ y, ι y = b)) (x y : W) :
    EqvGen Q (ι x) (ι y) ↔ EqvGen (fun a b => Q (ι a) (ι b)) x y := by
  constructor
  · intro h
    have key : ∀ a b, EqvGen Q a b → a = b ∨
        ∃ x' y', ι x' = a ∧ ι y' = b ∧ EqvGen (fun a b => Q (ι a) (ι b)) x' y' := by
      intro a b h
      induction h with
      | rel u v huv =>
        obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hQ u v huv
        exact Or.inr ⟨x', y', rfl, rfl, EqvGen.rel _ _ huv⟩
      | refl u => exact Or.inl rfl
      | symm u v _ ih =>
        rcases ih with h | ⟨x', y', h1, h2, h3⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨y', x', h2, h1, EqvGen.symm _ _ h3⟩
      | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨x', y', h1, h2, h3⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨x'', y'', k1, k2, k3⟩
          · exact Or.inr ⟨x', y', h1, h2, h3⟩
          · have : y' = x'' := hι (h2.trans k1.symm)
            subst this
            exact Or.inr ⟨x', y'', h1, k2, EqvGen.trans _ _ _ h3 k3⟩
    rcases key _ _ h with h | ⟨x', y', h1, h2, h3⟩
    · rw [hι h]; exact EqvGen.refl _
    · rw [← hι h1, ← hι h2]; exact h3
  · intro h
    induction h with
    | rel u v huv => exact EqvGen.rel _ _ huv
    | refl u => exact EqvGen.refl _
    | symm u v _ ih => exact EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

end Generic

/-! Union-find on labels stored in a list. -/

def ufStep (L : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let la := L.getD e.1 0
  let lb := L.getD e.2 0
  L.map (fun z => if z = la then lb else z)

def ufRun (N : ℕ) (E : List (ℕ × ℕ)) : List ℕ := E.foldl ufStep (List.range N)

def UInv (N : ℕ) (L : List ℕ) (r : ℕ → ℕ → Prop) : Prop :=
  L.length = N ∧ ∀ x y, x < N → y < N → (L.getD x 0 = L.getD y 0 ↔ EqvGen r x y)

theorem getD_ufStep (L : List ℕ) (e : ℕ × ℕ) (x : ℕ) (hx : x < L.length) :
    (ufStep L e).getD x 0 =
      if L.getD x 0 = L.getD e.1 0 then L.getD e.2 0 else L.getD x 0 := by
  simp only [ufStep, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hx]
  simp

theorem UInv_step {N : ℕ} {L : List ℕ} {r : ℕ → ℕ → Prop} (h : UInv N L r) (e : ℕ × ℕ)
    (he1 : e.1 < N) (he2 : e.2 < N) :
    UInv N (ufStep L e) (fun u v => r u v ∨ (u = e.1 ∧ v = e.2)) := by
  obtain ⟨hl, hr⟩ := h
  refine ⟨by simp [ufStep, hl], ?_⟩
  intro x y hx hy
  rw [eg_add, getD_ufStep L e x (by omega), getD_ufStep L e y (by omega),
    ← hr x y hx hy, ← hr x e.1 hx he1, ← hr e.2 y he2 hy, ← hr x e.2 hx he2, ← hr e.1 y he1 hy]
  by_cases h1 : L.getD x 0 = L.getD e.1 0 <;> by_cases h2 : L.getD y 0 = L.getD e.1 0 <;>
    simp only [h1, h2, if_true, if_false] <;> constructor <;> intro H <;>
    first
    | omega
    | (rcases H with H | ⟨H1, H2⟩ | ⟨H1, H2⟩ <;> omega)
    | tauto

theorem UInv_run (N : ℕ) : ∀ (E : List (ℕ × ℕ)) (L : List ℕ) (r : ℕ → ℕ → Prop),
    UInv N L r → (∀ e ∈ E, e.1 < N ∧ e.2 < N) →
    UInv N (E.foldl ufStep L) (fun u v => r u v ∨ (u, v) ∈ E)
  | [], L, r, h, _ => by
    have : (fun u v => r u v ∨ (u, v) ∈ ([] : List (ℕ × ℕ))) = r := by
      funext u v; simp
    rw [this]; exact h
  | e :: E, L, r, h, hE => by
    have h1 := UInv_step h e (hE e (by simp)).1 (hE e (by simp)).2
    have h2 := UInv_run N E _ _ h1 (fun e' he' => hE e' (by simp [he']))
    have : (fun u v => (r u v ∨ (u = e.1 ∧ v = e.2)) ∨ (u, v) ∈ E) =
        (fun u v => r u v ∨ (u, v) ∈ e :: E) := by
      funext u v
      apply propext
      rcases e with ⟨e1, e2⟩
      simp only [List.mem_cons, Prod.mk.injEq]
      tauto
    rw [List.foldl_cons, ← this]; exact h2

theorem ufRun_iff (N : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N)
    (x y : ℕ) (hx : x < N) (hy : y < N) :
    (ufRun N E).getD x 0 = (ufRun N E).getD y 0 ↔ EqvGen (fun u v => (u, v) ∈ E) x y := by
  have h0 : UInv N (List.range N) (fun _ _ => False) := by
    refine ⟨by simp, fun x y hx hy => ?_⟩
    rw [eg_empty]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range, hx, hy]
  have := (UInv_run N E _ _ h0 hE).2 x y hx hy
  have e : (fun u v => False ∨ (u, v) ∈ E) = (fun u v => (u, v) ∈ E) := by funext u v; simp
  rw [e] at this
  exact this

end OMA.P400778


namespace OMA.P400778
open Relation

/-! Union-find with labels packed in base `64` digits of a natural number. -/

def gt (L x : ℕ) : ℕ := L / 64 ^ x % 64

def relab (la lb L N : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih L => (if L % 64 = la then lb else L % 64) + 64 * ih (L / 64)) N) L

def packL : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 64 * packL ds

def pack (N : ℕ) (f : ℕ → ℕ) : ℕ := packL ((List.range N).map f)

def ufP (N L0 : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  E.foldl (fun L e => relab (gt L e.1) (gt L e.2) L N) L0

theorem gt_lt (L x : ℕ) : gt L x < 64 := Nat.mod_lt _ (by norm_num)

theorem gt_zero (L : ℕ) : gt L 0 = L % 64 := by simp [gt]

theorem gt_succ (L x : ℕ) : gt L (x + 1) = gt (L / 64) x := by
  simp only [gt, Nat.div_div_eq_div_mul, pow_succ']

theorem gt_cons_zero {d : ℕ} (R : ℕ) (hd : d < 64) : gt (d + 64 * R) 0 = d := by
  rw [gt_zero]; omega

theorem gt_cons_succ {d : ℕ} (R x : ℕ) (hd : d < 64) : gt (d + 64 * R) (x + 1) = gt R x := by
  rw [gt_succ]; congr 1; omega

theorem relab_succ (la lb L N : ℕ) :
    relab la lb L (N + 1) = (if L % 64 = la then lb else L % 64) + 64 * relab la lb (L / 64) N :=
  rfl

theorem gt_relab (la lb : ℕ) (hlb : lb < 64) :
    ∀ N L x, x < N → gt (relab la lb L N) x = if gt L x = la then lb else gt L x := by
  intro N
  induction N with
  | zero => intro L x hx; omega
  | succ N ih =>
    intro L x hx
    have hd : (if L % 64 = la then lb else L % 64) < 64 := by
      split_ifs
      · exact hlb
      · exact Nat.mod_lt _ (by norm_num)
    rw [relab_succ]
    rcases x with _ | x
    · rw [gt_cons_zero _ hd, gt_zero]
    · rw [gt_cons_succ _ _ hd, ih _ _ (by omega), gt_succ]

theorem gt_packL : ∀ (ds : List ℕ), (∀ d ∈ ds, d < 64) → ∀ x, gt (packL ds) x = ds.getD x 0
  | [], _, x => by simp [packL, gt]
  | d :: ds, h, x => by
    have hd := h d (by simp)
    have h' : ∀ d ∈ ds, d < 64 := fun d' hd' => h d' (by simp [hd'])
    rcases x with _ | x
    · simp only [packL]; rw [gt_cons_zero _ hd]; simp
    · simp only [packL]; rw [gt_cons_succ _ _ hd, gt_packL ds h' x]; simp

theorem gt_pack (N : ℕ) (f : ℕ → ℕ) (hf : ∀ x < N, f x < 64) (x : ℕ) (hx : x < N) :
    gt (pack N f) x = f x := by
  unfold pack
  rw [gt_packL]
  · simp [List.getD_eq_getElem?_getD, hx]
  · intro d hd
    simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨a, ha, rfl⟩ := hd
    exact hf a ha

def PInv (N L : ℕ) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ x y, x < N → y < N → (gt L x = gt L y ↔ EqvGen r x y)

theorem PInv_step {N L : ℕ} {r : ℕ → ℕ → Prop} (h : PInv N L r) (e : ℕ × ℕ)
    (he1 : e.1 < N) (he2 : e.2 < N) :
    PInv N (relab (gt L e.1) (gt L e.2) L N) (fun u v => r u v ∨ (u = e.1 ∧ v = e.2)) := by
  intro x y hx hy
  rw [eg_add, gt_relab _ _ (gt_lt _ _) N L x hx, gt_relab _ _ (gt_lt _ _) N L y hy,
    ← h x y hx hy, ← h x e.1 hx he1, ← h e.2 y he2 hy, ← h x e.2 hx he2, ← h e.1 y he1 hy]
  by_cases h1 : gt L x = gt L e.1 <;> by_cases h2 : gt L y = gt L e.1 <;>
    simp only [h1, h2, if_true, if_false] <;> constructor <;> intro H <;>
    first
    | omega
    | (rcases H with H | ⟨H1, H2⟩ | ⟨H1, H2⟩ <;> omega)
    | tauto

theorem PInv_run (N : ℕ) : ∀ (E : List (ℕ × ℕ)) (L : ℕ) (r : ℕ → ℕ → Prop),
    PInv N L r → (∀ e ∈ E, e.1 < N ∧ e.2 < N) →
    PInv N (ufP N L E) (fun u v => r u v ∨ (u, v) ∈ E)
  | [], L, r, h, _ => by
    have : (fun u v => r u v ∨ (u, v) ∈ ([] : List (ℕ × ℕ))) = r := by
      funext u v; simp
    rw [this]; exact h
  | e :: E, L, r, h, hE => by
    have h1 := PInv_step h e (hE e (by simp)).1 (hE e (by simp)).2
    have h2 := PInv_run N E _ _ h1 (fun e' he' => hE e' (by simp [he']))
    have : (fun u v => (r u v ∨ (u = e.1 ∧ v = e.2)) ∨ (u, v) ∈ E) =
        (fun u v => r u v ∨ (u, v) ∈ e :: E) := by
      funext u v
      apply propext
      rcases e with ⟨e1, e2⟩
      simp only [List.mem_cons, Prod.mk.injEq]
      tauto
    unfold ufP at h2 ⊢
    rw [List.foldl_cons, ← this]; exact h2

theorem ufP_append (N L : ℕ) (E F : List (ℕ × ℕ)) : ufP N (ufP N L E) F = ufP N L (E ++ F) := by
  simp [ufP, List.foldl_append]

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

variable {n K : ℕ}

theorem mem_internal (n K x y : ℕ) : (x, y) ∈ internalSides n K ↔
    (x % 2 = 0 ∧ y % 2 = 1 ∧ 2 ≤ x ∧ x + 2 ≤ 2 * K ∧ y < 2 * n) ∨
    (x % 2 = 1 ∧ y % 2 = 0 ∧ x < 2 * K ∧ 2 ≤ y ∧ y + 2 ≤ 2 * n) := by
  simp only [internalSides, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (⟨a, b, ⟨ha, hb⟩, h1, h2⟩ | ⟨a, b, ⟨ha, hb⟩, h1, h2⟩) <;> omega
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨y / 2, (x - 2) / 2, ⟨by omega, by omega⟩, by omega, by omega⟩
    · exact Or.inr ⟨(y - 2) / 2, x / 2, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- `atSide` for an arbitrary finset of sides. -/
def atS (P : Finset Point) (f g : Flag n K) : Prop :=
  f ≠ g ∧ S_oeis_a400778.midpoint f = S_oeis_a400778.midpoint g ∧
    if S_oeis_a400778.midpoint f ∉ internalSides n K ∨ S_oeis_a400778.midpoint f ∈ P then
      f.1.1 = g.1.1
    else
      f.1.1 ≠ g.1.1 ∧ f.1.2.val % 2 = g.1.2.val % 2

def mid' (s r c : ℕ) : Point :=
  if s = 0 then (2 * c + 1, 2 * r) else if s = 1 then (2 * c + 2, 2 * r + 1)
  else if s = 2 then (2 * c + 1, 2 * r + 2) else (2 * c, 2 * r + 1)

abbrev sd (f : Flag n K) : ℕ := (f.1.2.val + if f.2 then 1 else 0) % 4

theorem side_eq (f : Flag n K) : side f = sd f := rfl

theorem midpoint_eq (f : Flag n K) :
    S_oeis_a400778.midpoint f = mid' (sd f) f.1.1.1.val f.1.1.2.val := by
  unfold S_oeis_a400778.midpoint mid'
  rw [side_eq]
  have : sd f < 4 := Nat.mod_lt _ (by norm_num)
  generalize sd f = s at this ⊢
  rcases s with _ | _ | _ | _ | s <;> simp

theorem mid'_eq (s r c s' r' c' : ℕ) (hs : s < 4) (hs' : s' < 4) :
    mid' s r c = mid' s' r' c' ↔
      (s = s' ∧ r = r' ∧ c = c') ∨
      (s = 0 ∧ s' = 2 ∧ r' + 1 = r ∧ c' = c) ∨ (s = 2 ∧ s' = 0 ∧ r' = r + 1 ∧ c' = c) ∨
      (s = 1 ∧ s' = 3 ∧ r' = r ∧ c' = c + 1) ∨ (s = 3 ∧ s' = 1 ∧ r' = r ∧ c' + 1 = c) := by
  unfold mid'
  rcases s with _ | _ | _ | _ | s <;> rcases s' with _ | _ | _ | _ | s' <;>
    simp [Prod.ext_iff] <;> omega

def adj (s rf cf rg cg : ℕ) : Prop :=
  (s = 0 ∧ rg + 1 = rf ∧ cg = cf) ∨ (s = 1 ∧ rg = rf ∧ cg = cf + 1) ∨
  (s = 2 ∧ rg = rf + 1 ∧ cg = cf) ∨ (s = 3 ∧ rg = rf ∧ cg + 1 = cf)

def reflects (P : Finset Point) (f : Flag n K) : Prop :=
  S_oeis_a400778.midpoint f ∉ internalSides n K ∨ S_oeis_a400778.midpoint f ∈ P

instance (P : Finset Point) (f : Flag n K) : Decidable (reflects P f) := by
  unfold reflects; infer_instance

theorem flag_ext {f g : Flag n K} : f = g ↔
    f.1.1.1.val = g.1.1.1.val ∧ f.1.1.2.val = g.1.1.2.val ∧ f.1.2.val = g.1.2.val ∧ f.2 = g.2 := by
  constructor
  · rintro rfl; simp
  · rcases f with ⟨⟨⟨a, b⟩, c⟩, d⟩
    rcases g with ⟨⟨⟨a', b'⟩, c'⟩, d'⟩
    rintro ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    rw [Fin.ext h1, Fin.ext h2, Fin.ext h3, h4]

set_option maxHeartbeats 1000000 in
/-- Explicit form of the side relation. -/
theorem atS_iff (P : Finset Point) (f g : Flag n K) :
    atS P f g ↔
      (reflects P f ∧ g.1.1.1.val = f.1.1.1.val ∧ g.1.1.2.val = f.1.1.2.val ∧
        g.1.2.val = (if f.2 then f.1.2.val + 1 else f.1.2.val + 3) % 4 ∧ g.2 = !f.2) ∨
      (¬ reflects P f ∧ adj (sd f) f.1.1.1.val f.1.1.2.val g.1.1.1.val g.1.1.2.val ∧
        g.1.2.val = (f.1.2.val + 2) % 4 ∧ g.2 = f.2) := by
  have hf : sd f < 4 := Nat.mod_lt _ (by norm_num)
  have hg : sd g < 4 := Nat.mod_lt _ (by norm_num)
  unfold atS reflects
  rw [midpoint_eq f, midpoint_eq g, mid'_eq _ _ _ _ _ _ hf hg]
  rcases f with ⟨⟨⟨⟨rf, hrf⟩, ⟨cf, hcf⟩⟩, ⟨i, hi⟩⟩, bf⟩
  rcases g with ⟨⟨⟨⟨rg, hrg⟩, ⟨cg, hcg⟩⟩, ⟨j, hj⟩⟩, bg⟩
  simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, adj, sd] at *
  generalize hM : mid' ((i + if bf = true then 1 else 0) % 4) rf cf = M
  by_cases hr : M ∉ internalSides n K ∨ M ∈ P
  · simp only [hr, if_true, true_and, not_true, false_and, or_false]
    interval_cases i <;> interval_cases j <;> cases bf <;> cases bg <;> simp <;> omega
  · simp only [hr, if_false, false_and, false_or, not_false_eq_true, true_and]
    interval_cases i <;> interval_cases j <;> cases bf <;> cases bg <;> simp <;> omega


/-- Boundary condition by side. -/
def bndC (n K s r c : ℕ) : Prop :=
  if s = 0 then r = 0 else if s = 1 then c + 1 = K else if s = 2 then r + 1 = n else c = 0

theorem not_internal_iff (s r c : ℕ) (hs : s < 4) (hr : r < n) (hc : c < K) :
    mid' s r c ∉ internalSides n K ↔ bndC n K s r c := by
  unfold mid' bndC
  rcases s with _ | _ | _ | _ | s <;> simp [mem_internal] <;> omega

theorem reflects_iff (P : Finset Point) (f : Flag n K) :
    reflects P f ↔ bndC n K (sd f) f.1.1.1.val f.1.1.2.val ∨
      mid' (sd f) f.1.1.1.val f.1.1.2.val ∈ P := by
  unfold reflects
  rw [midpoint_eq, not_internal_iff _ _ _ (Nat.mod_lt _ (by norm_num)) f.1.1.1.isLt f.1.1.2.isLt]

/-- The unique side partner of a flag. -/
def pF (P : Finset Point) (f : Flag n K) : Flag n K :=
  if reflects P f then
    ((f.1.1, ⟨(if f.2 then f.1.2.val + 1 else f.1.2.val + 3) % 4, Nat.mod_lt _ (by norm_num)⟩),
      !f.2)
  else
    (((⟨min (if sd f = 0 then f.1.1.1.val - 1 else if sd f = 2 then f.1.1.1.val + 1
          else f.1.1.1.val) (n - 1), by have := f.1.1.1.isLt; omega⟩,
       ⟨min (if sd f = 1 then f.1.1.2.val + 1 else if sd f = 3 then f.1.1.2.val - 1
          else f.1.1.2.val) (K - 1), by have := f.1.1.2.isLt; omega⟩),
      ⟨(f.1.2.val + 2) % 4, Nat.mod_lt _ (by norm_num)⟩), f.2)

theorem atS_iff_pF (P : Finset Point) (f g : Flag n K) : atS P f g ↔ g = pF P f := by
  rw [atS_iff, flag_ext]
  unfold pF
  by_cases h : reflects P f
  · simp only [h, if_true, not_true_eq_false, false_and, or_false, true_and]
  · have h'' : ¬ bndC n K (sd f) f.1.1.1.val f.1.1.2.val :=
      fun hh => h ((reflects_iff P f).2 (Or.inl hh))
    simp only [h, if_false, false_and, false_or, not_false_eq_true, true_and]
    rcases f with ⟨⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨i, hi⟩⟩, b⟩
    rcases g with ⟨⟨⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩, ⟨i', hi'⟩⟩, b'⟩
    simp only [sd, bndC, adj] at h'' ⊢
    interval_cases i <;> cases b <;> cases b' <;> simp at h'' ⊢ <;> omega

theorem atS_symm (P : Finset Point) (f g : Flag n K) : atS P f g → atS P g f := by
  unfold atS
  rintro ⟨h1, h2, h3⟩
  refine ⟨Ne.symm h1, h2.symm, ?_⟩
  rw [← h2]
  split_ifs at h3 ⊢
  · exact h3.symm
  · exact ⟨Ne.symm h3.1, h3.2.symm⟩

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

/-! Computable transfer step on codes. Codes `< 2n` are the old frontier ends
(`2r` is the north-east end, `2r+1` the east-south end of row `r`); the code
`2n + 8r + 2i + b` is end `b` of arc `i` in row `r` of the new column. -/

def nfr (n j : ℕ) : ℕ := 2 * n + 8 * (j / 2) + 1 + j % 2

def cPartner (n : ℕ) (first : Bool) (v h : ℕ → Bool) (x : ℕ) : Option ℕ :=
  let t := x - 2 * n
  let r := t / 8
  let i := (t % 8) / 2
  let b := t % 2
  let s := (i + b) % 4
  let other := 2 * n + 8 * r + 2 * ((if b = 1 then i + 1 else i + 3) % 4) + (1 - b)
  let nb (r' : ℕ) := 2 * n + 8 * r' + 2 * ((i + 2) % 4) + b
  if s = 0 then (if r = 0 ∨ h (r - 1) = true then some other else some (nb (r - 1)))
  else if s = 2 then (if r + 1 = n ∨ h r = true then some other else some (nb (r + 1)))
  else if s = 1 then none
  else (if first = true ∨ v r = true then some other else some (2 * r + (i + 2) % 4))

def fPartner (n : ℕ) (v : ℕ → Bool) (j : ℕ) : ℕ :=
  if v (j / 2) = true then (if j % 2 = 0 then j + 1 else j - 1)
  else 2 * n + 8 * (j / 2) + 2 * ((j % 2 + 2) % 4) + (1 - j % 2)

def alongC (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

def pW (t : ℕ) : Bool := ((t % 8) / 2 + t % 2) % 4 == 3

def cEdge (n : ℕ) (first : Bool) (v h : ℕ → Bool) (x : ℕ) : List (ℕ × ℕ) :=
  match cPartner n first v h x with
  | some y => if x < y then [(x, y)] else []
  | none => []

def colSel (n : ℕ) (first : Bool) (v h : ℕ → Bool) (p : ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (8 * n)).flatMap fun t => if p t then cEdge n first v h (2 * n + t) else []

def frE (n : ℕ) (v : ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range (2 * n)).flatMap fun j => if j < fPartner n v j then [(j, fPartner n v j)] else []

def sE (n s : ℕ) : List (ℕ × ℕ) := (List.range (2 * n)).map fun j => (j, gt s j)

def canon (n : ℕ) (R : ℕ → ℕ → Bool) : ℕ :=
  pack (2 * n) fun j => (List.range (2 * n)).findIdx fun i => R i j

def readOut (n L lo : ℕ) : Option ℕ :=
  if (List.range (10 * n - lo)).all (fun t =>
      (List.range (2 * n)).any fun j => gt L (lo + t) == gt L (nfr n j)) then
    some (canon n fun i j => gt L (nfr n i) == gt L (nfr n j))
  else none

def initL (n : ℕ) : ℕ := pack (10 * n) fun x => if x < 2 * n then x else x - x % 2

def nob : ℕ → Bool := fun _ => false

def pre (n s : ℕ) (v : ℕ → Bool) : ℕ :=
  ufP (10 * n) (initL n) (sE n s ++ frE n v ++ colSel n false v nob pW)

def post (n L : ℕ) (h : ℕ → Bool) : Option ℕ :=
  readOut n (ufP (10 * n) L (colSel n false nob h fun t => !pW t)) 0

def stepFn (n : ℕ) (s : Option ℕ) (v h : ℕ → Bool) : Option ℕ :=
  match s with
  | none => none
  | some s => post n (pre n s v) h

def baseFn (n : ℕ) (h : ℕ → Bool) : Option ℕ :=
  readOut n (ufP (10 * n) (initL n) (colSel n true nob h fun _ => true)) (2 * n)

def accFn (n s : ℕ) : Bool :=
  let L := ufP (2 * n) (pack (2 * n) id)
    (sE n s ++ (List.range n).map fun r => (2 * r, 2 * r + 1))
  (List.range (2 * n)).all fun j => gt L j == gt L 0

/-! The geometric side. -/

variable {n : ℕ} [NeZero n]

def openE (K : ℕ) (P : Finset Point) (f g : Flag n K) : Prop :=
  alongArc f g ∨ (atS P f g ∧ (S_oeis_a400778.midpoint f).1 ≠ 2 * K)

theorem npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

def colF (K : ℕ) (c : Fin K) (x : ℕ) : Flag n K :=
  (((Fin.mk (min ((x - 2 * n) / 8) (n - 1)) (by have := @npos n _; omega), c),
    Fin.mk (((x - 2 * n) % 8) / 2) (by omega)), decide ((x - 2 * n) % 2 = 1))

def oldF (c : ℕ) (y : ℕ) : Flag n (c + 1) :=
  (((Fin.mk (min (y / 2) (n - 1)) (by have := @npos n _; omega), Fin.mk (c - 1) (by omega)),
    Fin.mk (y % 2) (by omega)), decide (y % 2 = 0))

def imgF (c : ℕ) (y : ℕ) : Flag n (c + 1) :=
  if y < 2 * n then oldF c y else colF (c + 1) (Fin.last c) y

def vb (k : ℕ) (P : Finset Point) (r : ℕ) : Bool := decide ((2 * k + 2, 2 * r + 1) ∈ P)
def hb (c : ℕ) (P : Finset Point) (r : ℕ) : Bool := decide ((2 * c + 1, 2 * r + 2) ∈ P)

@[simp] theorem colF_r (K : ℕ) (c : Fin K) (x : ℕ) :
    (colF (n := n) K c x).1.1.1.val = min ((x - 2 * n) / 8) (n - 1) := rfl
@[simp] theorem colF_c (K : ℕ) (c : Fin K) (x : ℕ) : (colF (n := n) K c x).1.1.2 = c := rfl
@[simp] theorem colF_i (K : ℕ) (c : Fin K) (x : ℕ) :
    (colF (n := n) K c x).1.2.val = ((x - 2 * n) % 8) / 2 := rfl
@[simp] theorem colF_b (K : ℕ) (c : Fin K) (x : ℕ) :
    (colF (n := n) K c x).2 = decide ((x - 2 * n) % 2 = 1) := rfl
@[simp] theorem oldF_r (c y : ℕ) : (oldF (n := n) c y).1.1.1.val = min (y / 2) (n - 1) := rfl
@[simp] theorem oldF_c (c y : ℕ) : (oldF (n := n) c y).1.1.2.val = c - 1 := rfl
@[simp] theorem oldF_i (c y : ℕ) : (oldF (n := n) c y).1.2.val = y % 2 := rfl
@[simp] theorem oldF_b (c y : ℕ) : (oldF (n := n) c y).2 = decide (y % 2 = 0) := rfl

theorem imgF_lt {c y : ℕ} (h : y < 2 * n) : imgF (n := n) c y = oldF c y := by
  simp [imgF, h]
theorem imgF_ge {c y : ℕ} (h : ¬ y < 2 * n) : imgF (n := n) c y = colF (c + 1) (Fin.last c) y := by
  simp [imgF, h]

theorem flag_ext' {K : ℕ} {f g : Flag n K} : f = g ↔
    f.1.1.1.val = g.1.1.1.val ∧ f.1.1.2.val = g.1.1.2.val ∧ f.1.2.val = g.1.2.val ∧
      (f.2 = true ↔ g.2 = true) := by
  rw [flag_ext]
  cases f.2 <;> cases g.2 <;> simp

def alongF {K : ℕ} (f : Flag n K) : Flag n K := (f.1, !f.2)

theorem openE_iff (K : ℕ) (P : Finset Point) (f g : Flag n K) :
    openE K P f g ↔ g = alongF f ∨ (g = pF P f ∧ (S_oeis_a400778.midpoint f).1 ≠ 2 * K) := by
  unfold openE alongArc alongF
  rw [atS_iff_pF]
  have : (f.1 = g.1 ∧ f.2 ≠ g.2) ↔ g = (f.1, !f.2) := by
    rcases f with ⟨f1, f2⟩; rcases g with ⟨g1, g2⟩
    cases f2 <;> cases g2 <;> simp [eq_comm]
  rw [this]

theorem code_decomp {x : ℕ} (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n) :
    ∃ r i bb, r < n ∧ i < 4 ∧ bb < 2 ∧ x = 2 * n + (8 * r + 2 * i + bb) :=
  ⟨(x - 2 * n) / 8, ((x - 2 * n) % 8) / 2, (x - 2 * n) % 2, by omega, by omega, by omega,
    by omega⟩

theorem colF_along (K : ℕ) (c : Fin K) (x : ℕ) (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n) :
    colF (n := n) K c (alongC x) = alongF (colF K c x) := by
  obtain ⟨r, i, bb, hr, hi, hbb, rfl⟩ := code_decomp hx1 hx2
  have ha : alongC (2 * n + (8 * r + 2 * i + bb)) = 2 * n + (8 * r + 2 * i + (1 - bb)) := by
    unfold alongC; split_ifs <;> omega
  rw [ha, flag_ext']
  simp only [colF_r, colF_c, colF_i, colF_b, alongF, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, true_and, and_true]
  omega

set_option maxHeartbeats 1000000 in
theorem colPartner (c : ℕ) (P : Finset Point) (x : ℕ) (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n) :
    (cPartner n (decide (c = 0)) (vb (c - 1) P) (hb c P) x = none ∧
      (S_oeis_a400778.midpoint (colF (n := n) (c + 1) (Fin.last c) x)).1 = 2 * (c + 1)) ∨
    (∃ y, cPartner n (decide (c = 0)) (vb (c - 1) P) (hb c P) x = some y ∧
      pF P (colF (n := n) (c + 1) (Fin.last c) x) = imgF c y ∧
      (S_oeis_a400778.midpoint (colF (n := n) (c + 1) (Fin.last c) x)).1 ≠ 2 * (c + 1)) := by
  have hn := @npos n _
  obtain ⟨r, i, bb, hr, hi, hbb, rfl⟩ := code_decomp hx1 hx2
  have e0 : 2 * n + (8 * r + 2 * i + bb) - 2 * n = 8 * r + 2 * i + bb := by omega
  have e1 : (8 * r + 2 * i + bb) / 8 = r := by omega
  have e2 : (8 * r + 2 * i + bb) % 8 / 2 = i := by omega
  have e3 : (8 * r + 2 * i + bb) % 2 = bb := by omega
  have e4 : min r (n - 1) = r := by omega
  have hr2 : r = 0 ∨ 2 * (r - 1) + 2 = 2 * r := by omega
  have hc2 : c = 0 ∨ 2 * (c - 1) + 2 = 2 * c := by omega
  unfold pF
  rw [midpoint_eq]
  simp only [reflects_iff, sd, bndC, colF_r, colF_c, colF_i, colF_b, e0, e1, e2, e3, e4,
    Fin.val_last, cPartner, vb, hb, mid', decide_eq_true_eq]
  clear hr2 hc2
  rcases r with _ | r <;> rcases c with _ | c <;>
  simp only [add_tsub_cancel_right, Nat.mul_succ, Nat.zero_add, Nat.mul_zero, Nat.add_zero] <;>
  interval_cases i <;> interval_cases bb <;> simp only [Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceMod, decide_true, decide_false, Nat.add_zero, Nat.zero_add,
    if_true, if_false, Bool.not_true, Bool.not_false, Nat.one_mod, Nat.zero_mod,
    Bool.false_eq_true, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, true_or, or_true,
    eq_self_iff_true, ↓reduceIte] <;>
  split_ifs <;>
  (try simp only [true_or, or_true, not_true_eq_false, eq_self_iff_true, false_or, or_false,
    not_or] at *) <;>
  first
  | contradiction
  | exact absurd ‹_› ‹_›
  | exact Or.inl ⟨rfl, by omega⟩
  | exact Or.inl ⟨trivial, by omega⟩
  | (refine Or.inr ⟨_, rfl, ?_, by omega⟩
     simp (disch := omega) only [imgF_lt, imgF_ge]
     rw [flag_ext']
     simp only [colF_r, colF_c, colF_i, colF_b, oldF_r, oldF_c, oldF_i, oldF_b, Fin.val_last,
       decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, true_and, and_true,
       Bool.true_eq_false, Bool.false_eq_true, iff_true, iff_false, true_iff, false_iff,
       not_false_eq_true, not_true_eq_false, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd,
       Nat.reduceMul, Nat.reduceSub, Nat.reduceEqDiff, reduceIte]
     omega)


/-! Frontier and embedding of the prefix grid. -/

def frf (k : ℕ) (j : Fin (2 * n)) : Flag n (k + 1) :=
  (((⟨j.val / 2, by omega⟩, ⟨k, by omega⟩), ⟨j.val % 2, by omega⟩), decide (j.val % 2 = 0))

def ι {k : ℕ} (f : Flag n (k + 1)) : Flag n (k + 2) :=
  (((f.1.1.1, Fin.castSucc f.1.1.2), f.1.2), f.2)

theorem ι_injective (k : ℕ) : Function.Injective (ι (n := n) (k := k)) := by
  intro f g h
  rw [flag_ext] at h ⊢
  simpa [ι] using h

theorem midpoint_ι {k : ℕ} (f : Flag n (k + 1)) :
    S_oeis_a400778.midpoint (ι f) = S_oeis_a400778.midpoint f := by
  rw [midpoint_eq, midpoint_eq]; rfl

theorem alongF_ι {k : ℕ} (f : Flag n (k + 1)) : alongF (ι f) = ι (alongF f) := rfl

theorem pF_ι {k : ℕ} (P : Finset Point) (f : Flag n (k + 1))
    (hf : (S_oeis_a400778.midpoint f).1 ≠ 2 * (k + 1)) : pF P (ι f) = ι (pF P f) := by
  have hrefl : reflects P (ι f) ↔ reflects P f := by
    rw [reflects_iff, reflects_iff]
    rw [midpoint_eq] at hf
    rcases f with ⟨⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨i, hi⟩⟩, b⟩
    simp only [ι, sd, Fin.castSucc_mk] at hf ⊢
    apply or_congr_left
    unfold mid' at hf
    unfold bndC
    interval_cases i <;> cases b <;> simp at hf ⊢ <;> omega
  unfold pF
  by_cases h : reflects P f
  · rw [if_pos (hrefl.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hrefl.1 h')), if_neg h]
    rw [flag_ext']
    rw [midpoint_eq] at hf
    rcases f with ⟨⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨i, hi⟩⟩, b⟩
    simp only [ι, sd, Fin.castSucc_mk, Fin.val_castSucc] at hf ⊢
    unfold mid' at hf
    interval_cases i <;> cases b <;> simp at hf ⊢ <;> omega

theorem frontier_iff {k : ℕ} (f : Flag n (k + 1)) :
    (S_oeis_a400778.midpoint f).1 = 2 * (k + 1) ↔ ∃ j, f = frf k j := by
  rw [midpoint_eq]
  constructor
  · intro h
    rcases f with ⟨⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨i, hi⟩⟩, b⟩
    simp only [sd] at h
    unfold mid' at h
    have key : c = k ∧ ((i = 0 ∧ b = true) ∨ (i = 1 ∧ b = false)) := by
      interval_cases i <;> cases b <;> simp at h ⊢ <;> omega
    obtain ⟨rfl, hib⟩ := key
    refine ⟨⟨2 * r + i, by omega⟩, ?_⟩
    rw [flag_ext']
    simp only [frf]
    rcases hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  · rintro ⟨j, rfl⟩
    simp only [frf, sd]
    unfold mid'
    have := j.isLt
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h] <;> omega

theorem frf_ι_oldF (k : ℕ) (j : Fin (2 * n)) : ι (frf k j) = oldF (k + 1) j.val := by
  rw [flag_ext']
  simp [ι, frf, oldF_r, oldF_c, oldF_i, oldF_b]
  omega

theorem fPartner_spec (k : ℕ) (P : Finset Point) (j : Fin (2 * n)) :
    pF P (ι (frf k j)) = imgF (k + 1) (fPartner n (vb k P) j.val) ∧
      (S_oeis_a400778.midpoint (ι (frf k j))).1 ≠ 2 * (k + 2) := by
  have hj := j.isLt
  obtain ⟨r, e, he, hr, hje⟩ : ∃ r e, e < 2 ∧ r < n ∧ j.val = 2 * r + e :=
    ⟨j.val / 2, j.val % 2, by omega, by omega, by omega⟩
  constructor
  · rw [frf_ι_oldF]
    have e5 : min ((2 * r + e) / 2) (n - 1) = r := by omega
    have e6 : (2 * r + e) / 2 = r := by omega
    have e7 : (2 * r + e) % 2 = e := by omega
    have hR : reflects P (oldF (n := n) (k + 1) j.val) ↔ (2 * k + 2, 2 * r + 1) ∈ P := by
      rw [reflects_iff]
      simp only [oldF_r, oldF_c, oldF_i, oldF_b, sd, bndC, mid', hje, e5, e6, e7,
        add_tsub_cancel_right]
      have e8 : min r (n - 1) = r := by omega
      interval_cases e <;> simp [e8]
    unfold pF fPartner vb
    by_cases hm : (2 * k + 2, 2 * r + 1) ∈ P
    · rw [if_pos (hR.2 hm)]
      simp only [hje, e6, e7, hm, decide_true, if_true]
      interval_cases e <;> simp (disch := omega) only [imgF_lt, imgF_ge, if_true, if_false,
        Nat.reduceEqDiff, reduceIte] <;> rw [flag_ext'] <;>
        simp [colF_r, colF_c, colF_i, colF_b, oldF_r, oldF_c, oldF_i, oldF_b] <;> omega
    · rw [if_neg (fun h => hm (hR.1 h))]
      simp only [hje, e6, e7, hm, decide_false, Bool.false_eq_true, if_false]
      interval_cases e <;> simp (disch := omega) only [imgF_lt, imgF_ge] <;> rw [flag_ext'] <;>
        simp [colF_r, colF_c, colF_i, colF_b, oldF_r, oldF_c, oldF_i, oldF_b, sd] <;> omega
  · rw [midpoint_ι]
    have : (S_oeis_a400778.midpoint (frf (n := n) k j)).1 = 2 * (k + 1) :=
      (frontier_iff _).2 ⟨j, rfl⟩
    omega

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

variable {n : ℕ} [NeZero n]

theorem openE_symm {K : ℕ} {P : Finset Point} {f g : Flag n K} (h : openE K P f g) :
    openE K P g f := by
  unfold openE at *
  rcases h with h | ⟨h1, h2⟩
  · left; unfold alongArc at *; exact ⟨h.1.symm, h.2.symm⟩
  · right; refine ⟨atS_symm P f g h1, ?_⟩; rw [← h1.2.1]; exact h2

theorem midpoint_x_le {K : ℕ} (f : Flag n K) :
    (S_oeis_a400778.midpoint f).1 ≤ 2 * f.1.1.2.val + 2 := by
  rw [midpoint_eq]; unfold mid'; split_ifs <;> simp <;> omega

theorem pF_ne_alongF {K : ℕ} (P : Finset Point) (f : Flag n K) : pF P f ≠ alongF f := by
  intro h
  have h2 := congrArg (fun g : Flag n K => g.1.2.val) h
  have hi := f.1.2.isLt
  unfold pF alongF at h2
  split_ifs at h2 <;> simp at h2 <;> omega

theorem openE_self_along {K : ℕ} (P : Finset Point) (f : Flag n K) : openE K P f (alongF f) :=
  (openE_iff K P f _).2 (Or.inl rfl)

/-- Embedding the prefix grid carries edges to edges. -/
theorem openE_ι {k : ℕ} {P : Finset Point} {f g : Flag n (k + 1)} (h : openE (k + 1) P f g) :
    openE (k + 2) P (ι f) (ι g) := by
  rw [openE_iff] at h ⊢
  rcases h with rfl | ⟨rfl, h⟩
  · exact Or.inl (alongF_ι f)
  · refine Or.inr ⟨(pF_ι P f h).symm, ?_⟩
    rw [midpoint_ι]
    have := midpoint_x_le f
    have := f.1.1.2.isLt
    omega

def Rr (k : ℕ) (P : Finset Point) (a b : Flag n (k + 2)) : Prop :=
  ∃ f g, a = ι f ∧ b = ι g ∧ openE (k + 1) P f g

def Ss (k : ℕ) (P : Finset Point) (a b : Flag n (k + 2)) : Prop :=
  openE (k + 2) P a b ∧ ¬ Rr k P a b

def Dd (k : ℕ) (a : Flag n (k + 2)) : Prop :=
  ∃ f, a = ι f ∧ (S_oeis_a400778.midpoint f).1 ≠ 2 * (k + 1)

theorem Rr_symm {k : ℕ} {P : Finset Point} {a b : Flag n (k + 2)} (h : Rr k P a b) :
    Rr k P b a := by
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  exact ⟨g, f, rfl, rfl, openE_symm h⟩

theorem deep_R {k : ℕ} {P : Finset Point} {a b : Flag n (k + 2)} (h : openE (k + 2) P a b)
    (ha : Dd k a) : Rr k P a b := by
  obtain ⟨f, rfl, hf⟩ := ha
  rw [openE_iff] at h
  rcases h with rfl | ⟨rfl, _⟩
  · exact ⟨f, alongF f, rfl, alongF_ι f, openE_self_along P f⟩
  · refine ⟨f, pF P f, rfl, pF_ι P f hf, ?_⟩
    exact (openE_iff _ P f _).2 (Or.inr ⟨rfl, hf⟩)

theorem Ss_out {k : ℕ} {P : Finset Point} (a b : Flag n (k + 2)) (h : Ss k P a b) :
    ¬ Dd k a ∧ ¬ Dd k b :=
  ⟨fun ha => h.2 (deep_R h.1 ha), fun hb => h.2 (Rr_symm (deep_R (openE_symm h.1) hb))⟩

theorem openE_split {k : ℕ} (P : Finset Point) (a b : Flag n (k + 2)) :
    openE (k + 2) P a b ↔ Rr k P a b ∨ Ss k P a b := by
  constructor
  · intro h; by_cases hr : Rr k P a b
    · exact Or.inl hr
    · exact Or.inr ⟨h, hr⟩
  · rintro (⟨f, g, rfl, rfl, h⟩ | h)
    · exact openE_ι h
    · exact h.1

/-! The code map for the step. -/

def ιN (k : ℕ) (x : ℕ) : Flag n (k + 2) :=
  if h : x < 2 * n then ι (frf k ⟨x, h⟩) else colF (k + 2) (Fin.last (k + 1)) x

theorem ιN_imgF (k : ℕ) (y : ℕ) : ιN (n := n) k y = imgF (k + 1) y := by
  unfold ιN imgF
  split_ifs with h
  · exact frf_ι_oldF k ⟨y, h⟩
  · rfl

theorem colF_not_ι (k x : ℕ) (f : Flag n (k + 1)) :
    colF (n := n) (k + 2) (Fin.last (k + 1)) x ≠ ι f := by
  intro h
  have := congrArg (fun g : Flag n (k + 2) => g.1.1.2.val) h
  have := f.1.1.2.isLt
  simp [ι, colF_c] at *
  omega

theorem colF_inj {K : ℕ} (c : Fin K) {x y : ℕ} (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n)
    (hy1 : 2 * n ≤ y) (hy2 : y < 10 * n) (h : colF (n := n) K c x = colF K c y) : x = y := by
  rw [flag_ext'] at h
  simp only [colF_r, colF_i, colF_b, decide_eq_true_eq, true_and] at h
  omega

theorem ιN_inj (k : ℕ) {x y : ℕ} (hx : x < 10 * n) (hy : y < 10 * n)
    (h : ιN (n := n) k x = ιN k y) : x = y := by
  unfold ιN at h
  split_ifs at h with h1 h2 h2
  · have := ι_injective k h
    simp [frf, flag_ext'] at this
    omega
  · exact absurd h.symm (colF_not_ι k y _)
  · exact absurd h (colF_not_ι k x _)
  · exact colF_inj _ (by omega) hx (by omega) hy h

theorem frf_ne_deep (k : ℕ) (j : Fin (2 * n)) : ¬ Dd k (ι (n := n) (frf k j)) := by
  rintro ⟨f, hf, h⟩
  have := ι_injective k hf
  subst this
  exact h ((frontier_iff _).2 ⟨j, rfl⟩)

theorem notD_iff (k : ℕ) (a : Flag n (k + 2)) :
    ¬ Dd k a ↔ ∃ x, x < 10 * n ∧ a = ιN k x := by
  constructor
  · intro ha
    by_cases hc : a.1.1.2.val = k + 1
    · refine ⟨2 * n + (8 * a.1.1.1.val + 2 * a.1.2.val + (if a.2 then 1 else 0)), ?_, ?_⟩
      · have := a.1.1.1.isLt; have := a.1.2.isLt; split_ifs <;> omega
      · unfold ιN
        rw [dif_neg (by omega), flag_ext']
        have := a.1.1.1.isLt; have := a.1.2.isLt
        simp only [colF_r, colF_c, colF_i, colF_b, Fin.val_last, decide_eq_true_eq]
        refine ⟨?_, hc, ?_, ?_⟩ <;> cases a.2 <;> simp <;> omega
    · let f : Flag n (k + 1) :=
        (((a.1.1.1, ⟨a.1.1.2.val, by have := a.1.1.2.isLt; omega⟩), a.1.2), a.2)
      have hfa : a = ι f := by
        rw [flag_ext]; simp [ι, f]
      by_cases hm : (S_oeis_a400778.midpoint f).1 = 2 * (k + 1)
      · obtain ⟨j, hj⟩ := (frontier_iff f).1 hm
        refine ⟨j.val, by have := j.isLt; omega, ?_⟩
        unfold ιN
        rw [dif_pos j.isLt, hfa, hj]
      · exact absurd ⟨f, hfa, hm⟩ ha
  · rintro ⟨x, hx, rfl⟩
    unfold ιN
    split_ifs with h
    · exact frf_ne_deep k _
    · rintro ⟨f, hf, _⟩
      exact colF_not_ι k x f hf

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

/-! Facts about the code layer. -/

def alongR (n : ℕ) (x y : ℕ) : Prop := 2 * n ≤ x ∧ x < 10 * n ∧ y = alongC x

theorem alongC_bounds {n x : ℕ} (h1 : 2 * n ≤ x) (h2 : x < 10 * n) :
    2 * n ≤ alongC x ∧ alongC x < 10 * n := by
  unfold alongC; split_ifs <;> omega

theorem alongC_alongC {n x : ℕ} (h1 : 2 * n ≤ x) : alongC (alongC x) = x := by
  unfold alongC; split_ifs <;> omega

theorem gt_initL {n : ℕ} (hn : n ≤ 6) (x : ℕ) (hx : x < 10 * n) :
    gt (initL n) x = if x < 2 * n then x else x - x % 2 := by
  unfold initL
  rw [gt_pack _ _ _ x hx]
  intro y hy; split_ifs <;> omega

theorem initL_inv {n : ℕ} (hn : n ≤ 6) : PInv (10 * n) (initL n) (alongR n) := by
  intro x y hx hy
  rw [gt_initL hn x hx, gt_initL hn y hy]
  let Q : ℕ → ℕ → Prop := fun x y => x = y ∨ alongR n x y
  have hQ : Equivalence Q := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨h1, h2, rfl⟩)
      · exact Or.inl rfl
      · have := alongC_bounds h1 h2
        exact Or.inr ⟨this.1, this.2, (alongC_alongC h1).symm⟩
    · rintro x y z (rfl | ⟨h1, h2, rfl⟩) (rfl | ⟨k1, k2, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k1, k2, rfl⟩
      · exact Or.inr ⟨h1, h2, rfl⟩
      · exact Or.inl (alongC_alongC h1).symm
  have key : EqvGen (alongR n) x y ↔ Q x y := by
    rw [← hQ.eqvGen_iff]
    exact eg_congr (fun a b h => EqvGen.rel _ _ (Or.inr h))
      (fun a b h => by
        rcases h with rfl | h
        · exact EqvGen.refl _
        · exact EqvGen.rel _ _ h) x y
  rw [key]
  simp only [Q, alongR, alongC]
  constructor
  · intro h
    split_ifs at h with h1 h2 h2
    · exact Or.inl h
    · omega
    · omega
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · right; refine ⟨by omega, hx, ?_⟩; split_ifs <;> omega
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · rfl
    · split_ifs at h3 <;> split_ifs <;> omega

theorem fPartner_lt {n : ℕ} (v : ℕ → Bool) {j : ℕ} (hj : j < 2 * n) : fPartner n v j < 10 * n := by
  unfold fPartner; split_ifs <;> omega

theorem cPartner_lt {n : ℕ} {first : Bool} {v h : ℕ → Bool} {x y : ℕ} (hx1 : 2 * n ≤ x)
    (hx2 : x < 10 * n) (hy : cPartner n first v h x = some y) : y < 10 * n := by
  unfold cPartner at hy
  simp only at hy
  split_ifs at hy <;> simp at hy <;> omega

theorem mem_sE {n s a b : ℕ} : (a, b) ∈ sE n s ↔ a < 2 * n ∧ b = gt s a := by
  simp only [sE, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩

theorem mem_frE {n : ℕ} {v : ℕ → Bool} {a b : ℕ} :
    (a, b) ∈ frE n v ↔ a < 2 * n ∧ b = fPartner n v a ∧ a < b := by
  simp only [frE, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    split_ifs at h with h1
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hj, rfl, h1⟩
    · simp at h
  · rintro ⟨h1, rfl, h3⟩
    exact ⟨a, h1, by simp [h3]⟩

theorem mem_colSel {n : ℕ} {first : Bool} {v h : ℕ → Bool} {p : ℕ → Bool} {a b : ℕ} :
    (a, b) ∈ colSel n first v h p ↔ ∃ t, t < 8 * n ∧ a = 2 * n + t ∧ p t = true ∧
      cPartner n first v h a = some b ∧ a < b := by
  simp only [colSel, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, hm⟩
    split_ifs at hm with hp
    · unfold cEdge at hm
      split at hm
      · rename_i y hy
        split_ifs at hm with hlt
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨t, ht, rfl, hp, hy, hlt⟩
        · simp at hm
      · simp at hm
    · simp at hm
  · rintro ⟨t, ht, rfl, hp, hc, hlt⟩
    refine ⟨t, ht, ?_⟩
    simp only [hp, if_true, cEdge, hc, hlt, List.mem_singleton]

theorem cPartner_W {n : ℕ} (v h : ℕ → Bool) (t : ℕ) (hp : pW t = true) :
    cPartner n false v nob (2 * n + t) = cPartner n false v h (2 * n + t) := by
  unfold pW at hp
  simp only [beq_iff_eq] at hp
  unfold cPartner
  have e : 2 * n + t - 2 * n = t := by omega
  simp only [e]
  have h0 : ¬ ((t % 8 / 2 + t % 2) % 4 = 0) := by omega
  have h2 : ¬ ((t % 8 / 2 + t % 2) % 4 = 2) := by omega
  simp only [h0, h2, if_false]

theorem cPartner_NS {n : ℕ} (v h : ℕ → Bool) (t : ℕ) (hp : pW t = false) :
    cPartner n false nob h (2 * n + t) = cPartner n false v h (2 * n + t) := by
  unfold pW at hp
  simp only [beq_eq_false_iff_ne] at hp
  unfold cPartner
  have e : 2 * n + t - 2 * n = t := by omega
  simp only [e]
  split_ifs <;> first | rfl | omega

theorem cPartner_first {n : ℕ} (v v' h : ℕ → Bool) (x : ℕ) :
    cPartner n true v h x = cPartner n true v' h x := by
  unfold cPartner; simp

/-- Edges of the full step list. -/
def stepE (n s : ℕ) (v h : ℕ → Bool) : List (ℕ × ℕ) :=
  sE n s ++ frE n v ++ colSel n false v nob pW ++ colSel n false nob h fun t => !pW t

theorem mem_col2 {n : ℕ} {v h : ℕ → Bool} {a b : ℕ} :
    ((a, b) ∈ colSel n false v nob pW ∨ (a, b) ∈ colSel n false nob h fun t => !pW t) ↔
      2 * n ≤ a ∧ a < 10 * n ∧ cPartner n false v h a = some b ∧ a < b := by
  rw [mem_colSel, mem_colSel]
  constructor
  · rintro (⟨t, ht, rfl, hp, hc, hlt⟩ | ⟨t, ht, rfl, hp, hc, hlt⟩)
    · refine ⟨by omega, by omega, ?_, hlt⟩
      rw [← cPartner_W v h t hp]; exact hc
    · simp only [Bool.not_eq_true'] at hp
      refine ⟨by omega, by omega, ?_, hlt⟩
      rw [← cPartner_NS v h t hp]; exact hc
  · rintro ⟨h1, h2, hc, hlt⟩
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * n + t := ⟨a - 2 * n, by omega⟩
    cases hp : pW t
    · right
      exact ⟨t, by omega, rfl, by simp [hp], by rw [cPartner_NS v h t hp]; exact hc, hlt⟩
    · left
      exact ⟨t, by omega, rfl, hp, by rw [cPartner_W v h t hp]; exact hc, hlt⟩

theorem mem_stepE {n s : ℕ} {v h : ℕ → Bool} {a b : ℕ} :
    (a, b) ∈ stepE n s v h ↔ (a < 2 * n ∧ b = gt s a) ∨ (a < 2 * n ∧ b = fPartner n v a ∧ a < b) ∨
      (2 * n ≤ a ∧ a < 10 * n ∧ cPartner n false v h a = some b ∧ a < b) := by
  unfold stepE
  simp only [List.mem_append]
  rw [← mem_col2, mem_sE, mem_frE]
  tauto

theorem stepE_bound {n s : ℕ} (hs : ∀ j < 2 * n, gt s j < 2 * n) (v h : ℕ → Bool) :
    ∀ e ∈ stepE n s v h, e.1 < 10 * n ∧ e.2 < 10 * n := by
  rintro ⟨a, b⟩ he
  rw [mem_stepE] at he
  rcases he with ⟨h1, rfl⟩ | ⟨h1, rfl, _⟩ | ⟨h1, h2, hc, _⟩
  · have := hs a h1; constructor <;> simp <;> omega
  · exact ⟨by simp; omega, fPartner_lt v h1⟩
  · exact ⟨h2, cPartner_lt h1 h2 hc⟩

theorem post_pre (n s : ℕ) (v h : ℕ → Bool) :
    post n (pre n s v) h = readOut n (ufP (10 * n) (initL n) (stepE n s v h)) 0 := by
  unfold post pre stepE
  rw [ufP_append]

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

/-! Canonical labelings of an equivalence on `[0, 2n)`. -/

theorem findIdx_congr' {α : Type*} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.findIdx p = l.findIdx q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findIdx_cons, List.findIdx_cons, h a (by simp),
      findIdx_congr' l (fun x hx => h x (by simp [hx]))]

theorem canon_congr {n : ℕ} {R R' : ℕ → ℕ → Bool}
    (h : ∀ i j, i < 2 * n → j < 2 * n → R i j = R' i j) : canon n R = canon n R' := by
  unfold canon pack
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact findIdx_congr' _ fun i hi => h i j (List.mem_range.1 hi) hj

theorem canon_gt {n : ℕ} (hn : n ≤ 6) (R : ℕ → ℕ → Bool) (j : ℕ) (hj : j < 2 * n)
    (hR : R j j = true) :
    gt (canon n R) j < 2 * n ∧ R (gt (canon n R) j) j = true ∧
      gt (canon n R) j = (List.range (2 * n)).findIdx fun i => R i j := by
  have hlt : (List.range (2 * n)).findIdx (fun i => R i j) < (List.range (2 * n)).length :=
    List.findIdx_lt_length_of_exists ⟨j, List.mem_range.2 hj, hR⟩
  have hval : gt (canon n R) j = (List.range (2 * n)).findIdx fun i => R i j := by
    unfold canon
    rw [gt_pack _ _ _ j hj]
    intro y _
    have : (List.range (2 * n)).findIdx (fun i => R i y) ≤ (List.range (2 * n)).length :=
      List.findIdx_le_length
    simp only [List.length_range] at this
    omega
  have := @List.findIdx_getElem _ (fun i => R i j) (List.range (2 * n)) hlt
  simp only [List.length_range] at hlt
  refine ⟨by omega, ?_, hval⟩
  simp only [List.getElem_range] at this
  rw [hval]; exact this

theorem canon_spec {n : ℕ} (hn : n ≤ 6) (R : ℕ → ℕ → Bool)
    (hr : ∀ a, a < 2 * n → R a a = true)
    (hs : ∀ a b, a < 2 * n → b < 2 * n → R a b = true → R b a = true)
    (ht : ∀ a b c, a < 2 * n → b < 2 * n → c < 2 * n → R a b = true → R b c = true →
      R a c = true) :
    (∀ j, j < 2 * n → gt (canon n R) j < 2 * n) ∧
    ∀ a b, a < 2 * n → b < 2 * n →
      (EqvGen (fun u v => (u, v) ∈ sE n (canon n R)) a b ↔ R a b = true) := by
  refine ⟨fun j hj => (canon_gt hn R j hj (hr j hj)).1, ?_⟩
  intro a b ha hb
  constructor
  · intro h
    let Q : ℕ → ℕ → Prop := fun u v => u = v ∨ (u < 2 * n ∧ v < 2 * n ∧ R u v = true)
    have hQ : Equivalence Q := by
      refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
      · rintro x y (rfl | ⟨h1, h2, h3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1, hs _ _ h1 h2 h3⟩
      · rintro x y z (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨k1, k2, k3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨k1, k2, k3⟩
        · exact Or.inr ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, k2, ht _ _ _ h1 h2 k2 h3 k3⟩
    have : Q a b := by
      rw [← hQ.eqvGen_iff]
      refine eg_mono (fun u v huv => EqvGen.rel _ _ ?_) h
      rw [mem_sE] at huv
      obtain ⟨hu, rfl⟩ := huv
      obtain ⟨c1, c2, _⟩ := canon_gt hn R u hu (hr u hu)
      exact Or.inr ⟨hu, c1, hs _ _ c1 hu c2⟩
    rcases this with rfl | ⟨_, _, h3⟩
    · exact hr a ha
    · exact h3
  · intro h
    obtain ⟨a1, a2, a3⟩ := canon_gt hn R a ha (hr a ha)
    obtain ⟨b1, b2, b3⟩ := canon_gt hn R b hb (hr b hb)
    have heq : gt (canon n R) a = gt (canon n R) b := by
      rw [a3, b3]
      apply findIdx_congr'
      intro i hi
      rw [List.mem_range] at hi
      cases h1 : R i a <;> cases h2 : R i b
      · rfl
      · exact absurd (ht _ _ _ hi hb ha h2 (hs _ _ ha hb h)) (by simp [h1])
      · exact absurd (ht _ _ _ hi ha hb h1 h) (by simp [h2])
      · rfl
    have ea : EqvGen (fun u v => (u, v) ∈ sE n (canon n R)) a (gt (canon n R) a) :=
      EqvGen.rel _ _ (mem_sE.2 ⟨ha, rfl⟩)
    have eb : EqvGen (fun u v => (u, v) ∈ sE n (canon n R)) b (gt (canon n R) b) :=
      EqvGen.rel _ _ (mem_sE.2 ⟨hb, rfl⟩)
    rw [heq] at ea
    exact EqvGen.trans _ _ _ ea (EqvGen.symm _ _ eb)

/-! The prefix states and the step. -/

variable {n : ℕ} [NeZero n]

def oc (K : ℕ) (P : Finset Point) (f g : Flag n K) : Prop := EqvGen (openE K P) f g

open Classical in
noncomputable def ocB (k : ℕ) (P : Finset Point) (i j : ℕ) : Bool :=
  if h : i < 2 * n ∧ j < 2 * n then
    decide (oc (k + 1) P (frf k ⟨i, h.1⟩) (frf k ⟨j, h.2⟩))
  else false

open Classical in
noncomputable def st (k : ℕ) (P : Finset Point) : Option ℕ :=
  if ∀ f : Flag n (k + 1), ∃ j, oc (k + 1) P f (frf k j) then
    some (canon n (ocB (n := n) k P))
  else none

theorem ocB_spec (hn : n ≤ 6) (k : ℕ) (P : Finset Point) :
    (∀ j, j < 2 * n → gt (canon n (ocB (n := n) k P)) j < 2 * n) ∧
    ∀ a b (ha : a < 2 * n) (hb : b < 2 * n),
      (EqvGen (fun u v => (u, v) ∈ sE n (canon n (ocB (n := n) k P))) a b ↔
        oc (k + 1) P (frf k ⟨a, ha⟩) (frf k ⟨b, hb⟩)) := by
  have key : ∀ a b (ha : a < 2 * n) (hb : b < 2 * n),
      ocB (n := n) k P a b = true ↔ oc (k + 1) P (frf k ⟨a, ha⟩) (frf k ⟨b, hb⟩) := by
    intro a b ha hb
    unfold ocB
    rw [dif_pos ⟨ha, hb⟩]; simp only [decide_eq_true_eq]
  obtain ⟨h1, h2⟩ := canon_spec hn (ocB (n := n) k P)
    (fun a ha => (key a a ha ha).2 (EqvGen.refl _))
    (fun a b ha hb h => (key b a hb ha).2 (EqvGen.symm _ _ ((key a b ha hb).1 h)))
    (fun a b c ha hb hc h h' => (key a c ha hc).2
      (EqvGen.trans _ _ _ ((key a b ha hb).1 h) ((key b c hb hc).1 h')))
  exact ⟨h1, fun a b ha hb => (h2 a b ha hb).trans (key a b ha hb)⟩

theorem Rr_range {k : ℕ} {P : Finset Point} {u w : Flag n (k + 2)} (h : EqvGen (Rr k P) u w) :
    u = w ∨ ((∃ f, u = ι f) ∧ (∃ g, w = ι g)) := by
  induction h with
  | rel a b hab =>
    obtain ⟨f, g, rfl, rfl, _⟩ := hab
    exact Or.inr ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, h1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h2⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨k1, k2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, k2⟩

theorem Rr_iff_ι {k : ℕ} {P : Finset Point} (f g : Flag n (k + 1)) :
    EqvGen (Rr k P) (ι f) (ι g) ↔ oc (k + 1) P f g := by
  rw [eg_embed ι (ι_injective k) (Rr k P)
    (fun a b ⟨f, g, h1, h2, _⟩ => ⟨⟨f, h1.symm⟩, ⟨g, h2.symm⟩⟩)]
  have : (fun a b : Flag n (k + 1) => Rr k P (ι a) (ι b)) = openE (n := n) (k + 1) P := by
    funext a b
    apply propext
    constructor
    · rintro ⟨f', g', h1, h2, h⟩
      rw [ι_injective k h1, ι_injective k h2]; exact h
    · intro h; exact ⟨a, b, rfl, rfl, h⟩
  rw [this]; rfl

theorem openE_eq (k : ℕ) (P : Finset Point) :
    openE (n := n) (k + 2) P = fun a b => Rr k P a b ∨ Ss k P a b := by
  funext a b; exact propext (openE_split P a b)

theorem ιN_lt {k a : ℕ} {f : Flag n (k + 1)} (h : ιN (n := n) k a = ι f) : a < 2 * n := by
  by_contra hc
  unfold ιN at h
  rw [dif_neg hc] at h
  exact colF_not_ι k a f h

theorem ιN_frf {k a : ℕ} (ha : a < 2 * n) : ιN (n := n) k a = ι (frf k ⟨a, ha⟩) := by
  unfold ιN; rw [dif_pos ha]

theorem ιN_col {k a : ℕ} (ha : ¬ a < 2 * n) :
    ιN (n := n) k a = colF (k + 2) (Fin.last (k + 1)) a := by
  unfold ιN; rw [dif_neg ha]

theorem notD_ιN (k : ℕ) {a : ℕ} (ha : a < 10 * n) : ¬ Dd k (ιN (n := n) k a) :=
  (notD_iff k _).2 ⟨a, ha, rfl⟩

theorem frf_ιN (k : ℕ) (j : Fin (2 * n)) : frf (k + 1) j = ιN (n := n) k (nfr n j.val) := by
  have hj := j.isLt
  rw [ιN_col (by unfold nfr; omega), flag_ext']
  simp only [frf, colF_r, colF_c, colF_i, colF_b, Fin.val_last, nfr]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h] <;> omega

section Step
variable (k : ℕ) (P : Finset Point)

/-- One edge of the open relation in the code picture. -/
theorem openE_code {a b : ℕ} (hA : a < 10 * n) (hB : b < 10 * n)
    (h : openE (k + 2) P (ιN (n := n) k a) (ιN (n := n) k b)) :
    Rr k P (ιN (n := n) k a) (ιN (n := n) k b) ∨ alongR n a b ∨
      (a < 2 * n ∧ b = fPartner n (vb k P) a) ∨
      (2 * n ≤ a ∧ cPartner n false (vb k P) (hb (k + 1) P) a = some b) := by
  by_cases h2 : a < 2 * n
  · rw [ιN_frf h2, openE_iff] at h
    rcases h with h | ⟨h, _⟩
    · left
      refine ⟨frf k ⟨a, h2⟩, alongF (frf k ⟨a, h2⟩), ιN_frf h2, ?_, openE_self_along P _⟩
      rw [h, alongF_ι]
    · right; right; left
      refine ⟨h2, ιN_inj k hB (fPartner_lt _ h2) ?_⟩
      rw [h, (fPartner_spec k P ⟨a, h2⟩).1, ιN_imgF]
  · rw [ιN_col h2, openE_iff] at h
    rcases h with h | ⟨h, hm⟩
    · right; left
      have hb' := alongC_bounds (n := n) (by omega) hA
      refine ⟨by omega, hA, ιN_inj k hB hb'.2 ?_⟩
      rw [h, ιN_col (by omega), colF_along _ _ _ (by omega) hA]
    · right; right; right
      have hc := colPartner (n := n) (k + 1) P a (by omega) hA
      simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false] at hc
      rcases hc with ⟨_, hc⟩ | ⟨y, hy, hp, _⟩
      · exact absurd hc (by omega)
      · refine ⟨by omega, ?_⟩
        rw [hy, ιN_inj k hB (cPartner_lt (by omega) hA hy) ?_]
        rw [h, hp, ιN_imgF]

theorem openE_RS {a b : ℕ} (hA : a < 10 * n) (hB : b < 10 * n)
    (h : openE (k + 2) P (ιN (n := n) k a) (ιN (n := n) k b)) :
    RS' (Rr k P) (Ss k P) (Dd k) (ιN (n := n) k a) (ιN (n := n) k b) := by
  rcases (openE_split P _ _).1 h with h | h
  · exact Or.inl ⟨notD_ιN (n := n) k hA, notD_ιN (n := n) k hB, EqvGen.rel _ _ h⟩
  · exact Or.inr h

variable (s : ℕ)

def CR (u w : ℕ) : Prop := alongR n u w ∨ (u, w) ∈ stepE n s (vb k P) (hb (k + 1) P)

variable {k P s}

theorem bridge (hs1 : ∀ j, j < 2 * n → gt s j < 2 * n)
    (hs2 : ∀ a b (ha : a < 2 * n) (hb : b < 2 * n),
      (EqvGen (fun u v => (u, v) ∈ sE n s) a b ↔
        oc (k + 1) P (frf k ⟨a, ha⟩) (frf k ⟨b, hb⟩)))
    (x y : ℕ) (hx : x < 10 * n) (hy : y < 10 * n) :
    EqvGen (CR (n := n) k P s) x y ↔ oc (k + 2) P (ιN (n := n) k x) (ιN (n := n) k y) := by
  have hbd : ∀ u w, CR (n := n) k P s u w → u < 10 * n ∧ w < 10 * n := by
    rintro u w (⟨h1, h2, rfl⟩ | h)
    · exact ⟨h2, (alongC_bounds h1 h2).2⟩
    · exact stepE_bound hs1 _ _ (u, w) h
  let ιF : Fin (10 * n) → Flag n (k + 2) := fun a => ιN (n := n) k a.val
  have hιF : Function.Injective ιF := fun a b h => Fin.ext (ιN_inj k a.isLt b.isLt h)
  have conv : ∀ a b : Fin (10 * n), EqvGen (CR (n := n) k P s) a.val b.val ↔
      EqvGen (fun a b : Fin (10 * n) => CR (n := n) k P s a.val b.val) a b :=
    eg_embed Fin.val Fin.val_injective _
      (fun u w h => ⟨⟨⟨u, (hbd u w h).1⟩, rfl⟩, ⟨⟨w, (hbd u w h).2⟩, rfl⟩⟩)
  have hRS : ∀ u w : Flag n (k + 2), RS' (Rr k P) (Ss k P) (Dd k) u w → ¬ Dd k u ∧ ¬ Dd k w := by
    rintro u w (⟨h1, h2, _⟩ | h)
    · exact ⟨h1, h2⟩
    · exact Ss_out u w h
  have step1 : oc (k + 2) P (ιN (n := n) k x) (ιN (n := n) k y) ↔
      EqvGen (RS' (Rr k P) (Ss k P) (Dd k)) (ιN (n := n) k x) (ιN (n := n) k y) := by
    unfold oc; rw [openE_eq, glue _ _ _ Ss_out]
    exact GE_out (notD_ιN (n := n) k hx) (notD_ιN (n := n) k hy)
  have step2 := eg_embed ιF hιF (RS' (Rr k P) (Ss k P) (Dd k))
    (fun u w h => by
      obtain ⟨h1, h2⟩ := hRS u w h
      obtain ⟨a, ha, rfl⟩ := (notD_iff k u).1 h1
      obtain ⟨b, hb, rfl⟩ := (notD_iff k w).1 h2
      exact ⟨⟨⟨a, ha⟩, rfl⟩, ⟨⟨b, hb⟩, rfl⟩⟩) ⟨x, hx⟩ ⟨y, hy⟩
  rw [step1]
  change _ ↔ EqvGen _ (ιF ⟨x, hx⟩) (ιF ⟨y, hy⟩)
  rw [step2]
  change EqvGen _ (Fin.val ⟨x, hx⟩) (Fin.val ⟨y, hy⟩) ↔ _
  rw [conv]
  -- the two relations on `Fin (10 n)` generate the same equivalence
  refine eg_congr ?_ ?_ _ _
  · -- code edges are open edges
    intro a b hab
    apply EqvGen.rel
    have hA := a.isLt; have hB := b.isLt
    show RS' _ _ _ (ιN (n := n) k a.val) (ιN (n := n) k b.val)
    rcases hab with ⟨h1, _, h3⟩ | hab
    · apply openE_RS k P hA hB
      rw [ιN_col (by omega), openE_iff]
      left
      rw [h3, ιN_col (by have := alongC_bounds h1 hA; omega), colF_along _ _ _ h1 hA]
    · rw [mem_stepE] at hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, _, h3, _⟩
      · have hb2 := hs1 _ h1
        rw [← h2] at hb2
        refine Or.inl ⟨notD_ιN (n := n) k hA, notD_ιN (n := n) k hB, ?_⟩
        rw [ιN_frf h1, ιN_frf hb2, Rr_iff_ι, ← hs2]
        exact EqvGen.rel _ _ (mem_sE.2 ⟨h1, h2⟩)
      · apply openE_RS k P hA hB
        rw [ιN_frf h1, openE_iff]
        right
        obtain ⟨e1, e2⟩ := fPartner_spec k P ⟨a.val, h1⟩
        refine ⟨?_, e2⟩
        rw [e1, ← ιN_imgF, h2]
      · apply openE_RS k P hA hB
        have hc := colPartner (n := n) (k + 1) P a.val h1 hA
        simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false] at hc
        rw [ιN_col (by omega), openE_iff]
        right
        rcases hc with ⟨hc, _⟩ | ⟨y, hy, hp, hm⟩
        · rw [hc] at h3; exact absurd h3 (by simp)
        · rw [h3] at hy
          cases hy
          exact ⟨by rw [hp, ιN_imgF], hm⟩
  · -- open edges are generated by code edges
    intro a b hab
    have hA := a.isLt; have hB := b.isLt
    rw [← conv]
    change RS' _ _ _ (ιN (n := n) k a.val) (ιN (n := n) k b.val) at hab
    have rel_of : ∀ u w, CR (n := n) k P s u w → EqvGen (CR (n := n) k P s) u w :=
      fun u w h => EqvGen.rel _ _ h
    have part_edge : ∀ u w, u < 10 * n → u < w →
        ((u < 2 * n ∧ w = fPartner n (vb k P) u) ∨
          (2 * n ≤ u ∧ cPartner n false (vb k P) (hb (k + 1) P) u = some w)) →
        CR (n := n) k P s u w := by
      rintro u w hu hlt (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (mem_stepE.2 (Or.inr (Or.inl ⟨h1, h2, hlt⟩)))
      · exact Or.inr (mem_stepE.2 (Or.inr (Or.inr ⟨h1, hu, h2, hlt⟩)))
    rcases hab with ⟨_, _, h⟩ | ⟨hop, hnr⟩
    · rcases Rr_range h with h | ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
      · rw [ιN_inj k hA hB h]; exact EqvGen.refl _
      · have ha2 := ιN_lt hf
        have hb2 := ιN_lt hg
        rw [ιN_frf ha2, ιN_frf hb2, Rr_iff_ι, ← hs2] at h
        refine eg_mono (fun u w huw => EqvGen.rel _ _ (Or.inr ?_)) h
        exact mem_stepE.2 (Or.inl (mem_sE.1 huw))
    · rcases openE_code k P hA hB hop with h | h | h
      · exact absurd h hnr
      · exact rel_of _ _ (Or.inl h)
      · rcases lt_trichotomy a.val b.val with hlt | heq | hlt
        · exact rel_of _ _ (part_edge _ _ hA hlt h)
        · rw [heq]; exact EqvGen.refl _
        · rcases openE_code k P hB hA (openE_symm hop) with h' | h' | h'
          · exact absurd (Rr_symm h') hnr
          · exact EqvGen.symm _ _ (rel_of _ _ (Or.inl h'))
          · exact EqvGen.symm _ _ (rel_of _ _ (part_edge _ _ hB hlt h'))

end Step

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

variable {n : ℕ} [NeZero n]

theorem nfr_lt {j : ℕ} (hj : j < 2 * n) : nfr n j < 10 * n := by unfold nfr; omega

theorem Rr_oc {k : ℕ} {P : Finset Point} {u w : Flag n (k + 2)} (h : EqvGen (Rr k P) u w) :
    oc (k + 2) P u w :=
  eg_mono (fun a b h => EqvGen.rel _ _ ((openE_split P a b).2 (Or.inl h))) h

theorem step (hn : n ≤ 6) (k : ℕ) (P : Finset Point) :
    st (n := n) (k + 1) P = stepFn n (st (n := n) k P) (vb k P) (hb (k + 1) P) := by
  by_cases hc : ∀ f : Flag n (k + 1), ∃ j, oc (k + 1) P f (frf k j)
  · have hst : st (n := n) k P = some (canon n (ocB (n := n) k P)) := by
      unfold st; rw [if_pos hc]
    rw [hst]
    show _ = post n (pre n _ (vb k P)) (hb (k + 1) P)
    rw [post_pre]
    obtain ⟨hs1, hs2⟩ := ocB_spec (n := n) hn k P
    have hinv := PInv_run (10 * n) _ _ _ (initL_inv hn) (stepE_bound hs1 (vb k P) (hb (k + 1) P))
    have key : ∀ x y, x < 10 * n → y < 10 * n →
        (gt (ufP (10 * n) (initL n) (stepE n (canon n (ocB (n := n) k P)) (vb k P) (hb (k + 1) P)))
            x = gt (ufP (10 * n) (initL n)
              (stepE n (canon n (ocB (n := n) k P)) (vb k P) (hb (k + 1) P))) y ↔
          oc (k + 2) P (ιN (n := n) k x) (ιN (n := n) k y)) :=
      fun x y hx hy => (hinv x y hx hy).trans (bridge hs1 hs2 x y hx hy)
    generalize ufP (10 * n) (initL n)
      (stepE n (canon n (ocB (n := n) k P)) (vb k P) (hb (k + 1) P)) = L at key
    have hall : ((List.range (10 * n - 0)).all fun t =>
        (List.range (2 * n)).any fun j => gt L (0 + t) == gt L (nfr n j)) = true ↔
        ∀ f : Flag n (k + 1 + 1), ∃ j, oc (k + 1 + 1) P f (frf (k + 1) j) := by
      simp only [Nat.sub_zero, zero_add, List.all_eq_true, List.mem_range, List.any_eq_true,
        beq_iff_eq]
      constructor
      · intro H f
        by_cases hD : Dd k f
        · obtain ⟨g, rfl, _⟩ := hD
          obtain ⟨j0, hj0⟩ := hc g
          have h1 : oc (k + 2) P (ι g) (ι (frf k j0)) := Rr_oc ((Rr_iff_ι g _).2 hj0)
          obtain ⟨j, hj, he⟩ := H j0.val (by have := j0.isLt; omega)
          have h2 := (key _ _ (by have := j0.isLt; omega) (nfr_lt hj)).1 he
          rw [ιN_frf j0.isLt] at h2
          refine ⟨⟨j, hj⟩, ?_⟩
          rw [frf_ιN]
          exact EqvGen.trans _ _ _ h1 h2
        · obtain ⟨t, ht, rfl⟩ := (notD_iff k f).1 hD
          obtain ⟨j, hj, he⟩ := H t ht
          exact ⟨⟨j, hj⟩, by rw [frf_ιN]; exact (key _ _ ht (nfr_lt hj)).1 he⟩
      · intro H t ht
        obtain ⟨j, hj⟩ := H (ιN (n := n) k t)
        refine ⟨j.val, j.isLt, ?_⟩
        rw [frf_ιN] at hj
        exact (key _ _ ht (nfr_lt j.isLt)).2 hj
    unfold readOut st
    by_cases hc2 : ∀ f : Flag n (k + 1 + 1), ∃ j, oc (k + 1 + 1) P f (frf (k + 1) j)
    · rw [if_pos (hall.2 hc2), if_pos hc2]
      congr 1
      apply canon_congr
      intro i j hi hj
      unfold ocB
      rw [dif_pos ⟨hi, hj⟩]
      have e1 := frf_ιN (n := n) k ⟨i, hi⟩
      have e2 := frf_ιN (n := n) k ⟨j, hj⟩
      simp only at e1 e2
      rw [e1, e2]
      have := key _ _ (nfr_lt hi) (nfr_lt hj)
      by_cases h : gt L (nfr n i) = gt L (nfr n j)
      · have h' := this.1 h
        simp only [h, beq_self_eq_true]
        simp only [decide_eq_true_eq]; exact h'
      · have h' : ¬ oc (k + 2) P (ιN (n := n) k (nfr n i)) (ιN (n := n) k (nfr n j)) :=
          fun h'' => h (this.2 h'')
        simp only [beq_eq_false_iff_ne.2 h]
        simp only [decide_eq_false_iff_not]; exact h'
    · rw [if_neg (mt hall.1 hc2), if_neg hc2]
  · have hst : st (n := n) k P = none := by unfold st; rw [if_neg hc]
    rw [hst]
    show st (k + 1) P = none
    unfold st
    rw [if_neg]
    intro hall
    simp only [not_forall, not_exists] at hc
    obtain ⟨g, hg⟩ := hc
    obtain ⟨j, hj⟩ := hall (ι g)
    rw [frf_ιN] at hj
    change oc (k + 2) P _ _ at hj
    unfold oc at hj
    rw [openE_eq, glue _ _ _ Ss_out] at hj
    by_cases hD : Dd k (ι g)
    · obtain ⟨a, ha, hga⟩ := GE_deep hD (notD_ιN k (nfr_lt j.isLt)) hj
      rcases Rr_range hga with h | ⟨_, ⟨g', hg'⟩⟩
      · exact ha (h ▸ hD)
      · obtain ⟨t, _, rfl⟩ := (notD_iff k a).1 ha
        have ht := ιN_lt hg'
        rw [ιN_frf ht, Rr_iff_ι] at hga
        exact hg ⟨t, ht⟩ hga
    · obtain ⟨t, _, ht'⟩ := (notD_iff k _).1 hD
      have ht := ιN_lt ht'.symm
      rw [ιN_frf ht] at ht'
      have := ι_injective k ht'
      subst this
      exact hg ⟨t, ht⟩ (EqvGen.refl _)

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

variable {n : ℕ} [NeZero n]

theorem cPartner_first_ge {v h : ℕ → Bool} {x y : ℕ} (hx : 2 * n ≤ x)
    (hy : cPartner n true v h x = some y) : 2 * n ≤ y := by
  unfold cPartner at hy
  simp only [true_or, if_true] at hy
  split_ifs at hy <;> simp at hy <;> omega

def ιB (x : ℕ) : Flag n (0 + 1) := colF (0 + 1) (Fin.last 0) x

theorem ιB_surj (f : Flag n (0 + 1)) : ∃ x, 2 * n ≤ x ∧ x < 10 * n ∧ f = ιB x := by
  refine ⟨2 * n + (8 * f.1.1.1.val + 2 * f.1.2.val + (if f.2 then 1 else 0)), ?_, ?_, ?_⟩
  · omega
  · have := f.1.1.1.isLt; have := f.1.2.isLt; split_ifs <;> omega
  · unfold ιB
    rw [flag_ext']
    have := f.1.1.1.isLt; have := f.1.2.isLt; have := f.1.1.2.isLt
    simp only [colF_r, colF_c, colF_i, colF_b, Fin.val_last, decide_eq_true_eq]
    refine ⟨?_, by omega, ?_, ?_⟩ <;> cases f.2 <;> simp <;> omega

theorem ιB_inj {x y : ℕ} (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n) (hy1 : 2 * n ≤ y)
    (hy2 : y < 10 * n) (h : ιB (n := n) x = ιB y) : x = y :=
  colF_inj _ hx1 hx2 hy1 hy2 h

theorem frf_ιB (j : Fin (2 * n)) : frf 0 j = ιB (n := n) (nfr n j.val) := by
  have hj := j.isLt
  unfold ιB
  rw [flag_ext']
  simp only [frf, colF_r, colF_c, colF_i, colF_b, Fin.val_last, nfr]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h] <;> omega

section Base
variable (P : Finset Point)

def EB : List (ℕ × ℕ) := colSel n true nob (hb 0 P) fun _ => true

def CRB (u w : ℕ) : Prop := alongR n u w ∨ (u, w) ∈ EB (n := n) P

theorem mem_EB {a b : ℕ} : (a, b) ∈ EB (n := n) P ↔
    2 * n ≤ a ∧ a < 10 * n ∧ cPartner n true (vb (0 - 1) P) (hb 0 P) a = some b ∧ a < b := by
  unfold EB
  rw [mem_colSel]
  constructor
  · rintro ⟨t, ht, rfl, _, hc, hlt⟩
    exact ⟨by omega, by omega, by rw [cPartner_first _ nob]; exact hc, hlt⟩
  · rintro ⟨h1, h2, hc, hlt⟩
    exact ⟨a - 2 * n, by omega, by omega, rfl, by rw [cPartner_first _ (vb (0 - 1) P)]; exact hc, hlt⟩

theorem EB_bound : ∀ e ∈ EB (n := n) P, e.1 < 10 * n ∧ e.2 < 10 * n := by
  rintro ⟨a, b⟩ he
  obtain ⟨h1, h2, hc, _⟩ := (mem_EB P).1 he
  exact ⟨h2, cPartner_lt h1 h2 hc⟩

theorem openE_codeB {a b : ℕ} (ha1 : 2 * n ≤ a) (ha2 : a < 10 * n) (hb1 : 2 * n ≤ b)
    (hb2 : b < 10 * n) (h : openE (0 + 1) P (ιB (n := n) a) (ιB b)) :
    alongR n a b ∨ cPartner n true (vb (0 - 1) P) (hb 0 P) a = some b := by
  unfold ιB at h
  rw [openE_iff] at h
  rcases h with h | ⟨h, hm⟩
  · left
    have := alongC_bounds (n := n) ha1 ha2
    refine ⟨ha1, ha2, colF_inj (Fin.last 0) hb1 hb2 this.1 this.2 ?_⟩
    rw [h, colF_along _ _ _ ha1 ha2]
  · right
    have hc := colPartner (n := n) 0 P a ha1 ha2
    simp only [decide_true] at hc
    rcases hc with ⟨_, hc⟩ | ⟨y, hy, hp, _⟩
    · exact absurd hc hm
    · have hy1 := cPartner_first_ge ha1 hy
      rw [hy, colF_inj (Fin.last 0) hb1 hb2 hy1 (cPartner_lt ha1 ha2 hy) ?_]
      rw [h, hp, imgF_ge (by omega)]

theorem bridgeB {x y : ℕ} (hx1 : 2 * n ≤ x) (hx2 : x < 10 * n) (hy1 : 2 * n ≤ y)
    (hy2 : y < 10 * n) :
    EqvGen (CRB (n := n) P) x y ↔ oc (0 + 1) P (ιB (n := n) x) (ιB y) := by
  have hbd : ∀ u w, CRB (n := n) P u w → (2 * n ≤ u ∧ u < 10 * n) ∧ (2 * n ≤ w ∧ w < 10 * n) := by
    rintro u w (⟨h1, h2, rfl⟩ | h)
    · exact ⟨⟨h1, h2⟩, alongC_bounds h1 h2⟩
    · obtain ⟨h1, h2, hc, _⟩ := (mem_EB P).1 h
      exact ⟨⟨h1, h2⟩, cPartner_first_ge h1 hc, cPartner_lt h1 h2 hc⟩
  let ιW : Fin (8 * n) → Flag n (0 + 1) := fun t => ιB (2 * n + t.val)
  have hιW : Function.Injective ιW := fun a b h =>
    Fin.ext (by have := ιB_inj (by omega) (by omega) (by omega) (by omega) h; omega)
  let sh : Fin (8 * n) → ℕ := fun t => 2 * n + t.val
  have hsh : Function.Injective sh := fun a b h => Fin.ext (by simp only [sh] at h; omega)
  have conv := eg_embed sh hsh (CRB (n := n) P)
    (fun u w h => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbd u w h
      exact ⟨⟨⟨u - 2 * n, by omega⟩, by simp only [sh]; omega⟩,
        ⟨⟨w - 2 * n, by omega⟩, by simp only [sh]; omega⟩⟩)
    ⟨x - 2 * n, by omega⟩ ⟨y - 2 * n, by omega⟩
  have step2 := eg_embed ιW hιW (openE (0 + 1) P)
    (fun u w _ => by
      obtain ⟨a, ha1, ha2, rfl⟩ := ιB_surj u
      obtain ⟨b, hb1, hb2, rfl⟩ := ιB_surj w
      exact ⟨⟨⟨a - 2 * n, by omega⟩, by simp only [ιW]; congr 1 <;> omega⟩,
        ⟨⟨b - 2 * n, by omega⟩, by simp only [ιW]; congr 1 <;> omega⟩⟩)
    ⟨x - 2 * n, by omega⟩ ⟨y - 2 * n, by omega⟩
  have ex : sh ⟨x - 2 * n, by omega⟩ = x := by simp only [sh]; omega
  have ey : sh ⟨y - 2 * n, by omega⟩ = y := by simp only [sh]; omega
  have fx : ιW ⟨x - 2 * n, by omega⟩ = ιB x := by simp only [ιW]; congr 1 <;> omega
  have fy : ιW ⟨y - 2 * n, by omega⟩ = ιB y := by simp only [ιW]; congr 1 <;> omega
  rw [ex, ey] at conv
  rw [fx, fy] at step2
  unfold oc
  rw [conv, step2]
  refine eg_congr ?_ ?_ _ _
  · intro a b hab
    apply EqvGen.rel
    have ha := a.isLt; have hb' := b.isLt
    change CRB P (2 * n + a.val) (2 * n + b.val) at hab
    show openE (0 + 1) P (ιB (2 * n + a.val)) (ιB (2 * n + b.val))
    unfold ιB
    rw [openE_iff]
    rcases hab with ⟨h1, h2, h3⟩ | hab
    · left
      rw [h3, colF_along _ _ _ h1 h2]
    · obtain ⟨h1, h2, hc, _⟩ := (mem_EB P).1 hab
      have hcp := colPartner (n := n) 0 P _ h1 h2
      simp only [decide_true] at hcp
      right
      rcases hcp with ⟨hcp, _⟩ | ⟨y, hy, hp, hm⟩
      · rw [hcp] at hc; exact absurd hc (by simp)
      · rw [hc] at hy
        cases hy
        exact ⟨by rw [hp, imgF_ge (by omega)], hm⟩
  · intro a b hab
    have ha := a.isLt; have hb' := b.isLt
    change openE (0 + 1) P (ιB (2 * n + a.val)) (ιB (2 * n + b.val)) at hab
    have part : ∀ u w, 2 * n ≤ u → u < 10 * n → u < w →
        cPartner n true (vb (0 - 1) P) (hb 0 P) u = some w → CRB (n := n) P u w :=
      fun u w h1 h2 hlt hc => Or.inr ((mem_EB P).2 ⟨h1, h2, hc, hlt⟩)
    have e1 : 2 * n ≤ 2 * n + a.val := by omega
    have e2 : 2 * n + a.val < 10 * n := by omega
    have e3 : 2 * n ≤ 2 * n + b.val := by omega
    have e4 : 2 * n + b.val < 10 * n := by omega
    rcases openE_codeB P e1 e2 e3 e4 hab with h | h
    · exact EqvGen.rel _ _ (Or.inl h)
    · rcases lt_trichotomy a.val b.val with hlt | heq | hlt
      · exact EqvGen.rel _ _ (part (2 * n + a.val) (2 * n + b.val) e1 e2 (by omega) h)
      · rw [Fin.ext heq]; exact EqvGen.refl _
      · rcases openE_codeB P e3 e4 e1 e2 (openE_symm hab) with h' | h'
        · exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl h'))
        · exact EqvGen.symm _ _
            (EqvGen.rel _ _ (part (2 * n + b.val) (2 * n + a.val) e3 e4 (by omega) h'))

end Base

theorem base (hn : n ≤ 6) (P : Finset Point) : st (n := n) 0 P = baseFn n (hb 0 P) := by
  have hinv := PInv_run (10 * n) _ _ _ (initL_inv hn) (EB_bound (n := n) P)
  have key : ∀ x y, 2 * n ≤ x → x < 10 * n → 2 * n ≤ y → y < 10 * n →
      (gt (ufP (10 * n) (initL n) (EB (n := n) P)) x =
        gt (ufP (10 * n) (initL n) (EB (n := n) P)) y ↔ oc (0 + 1) P (ιB (n := n) x) (ιB y)) :=
    fun x y hx1 hx2 hy1 hy2 => (hinv x y hx2 hy2).trans (bridgeB P hx1 hx2 hy1 hy2)
  unfold baseFn
  change _ = readOut n (ufP (10 * n) (initL n) (EB (n := n) P)) (2 * n)
  generalize ufP (10 * n) (initL n) (EB (n := n) P) = L at key
  have hnfr : ∀ j, j < 2 * n → 2 * n ≤ nfr n j ∧ nfr n j < 10 * n := fun j hj =>
    ⟨by unfold nfr; omega, nfr_lt hj⟩
  have hall : ((List.range (10 * n - 2 * n)).all fun t =>
      (List.range (2 * n)).any fun j => gt L (2 * n + t) == gt L (nfr n j)) = true ↔
      ∀ f : Flag n (0 + 1), ∃ j, oc (0 + 1) P f (frf 0 j) := by
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
    constructor
    · intro H f
      obtain ⟨x, hx1, hx2, rfl⟩ := ιB_surj f
      obtain ⟨j, hj, he⟩ := H (x - 2 * n) (by omega)
      rw [show 2 * n + (x - 2 * n) = x by omega] at he
      refine ⟨⟨j, hj⟩, ?_⟩
      rw [frf_ιB]
      exact (key _ _ hx1 hx2 (hnfr j hj).1 (hnfr j hj).2).1 he
    · intro H t ht
      obtain ⟨j, hj⟩ := H (ιB (2 * n + t))
      rw [frf_ιB] at hj
      exact ⟨j.val, j.isLt, (key _ _ (by omega) (by omega) (hnfr _ j.isLt).1
        (hnfr _ j.isLt).2).2 hj⟩
  unfold readOut st
  by_cases hc : ∀ f : Flag n (0 + 1), ∃ j, oc (0 + 1) P f (frf 0 j)
  · rw [if_pos (hall.2 hc), if_pos hc]
    congr 1
    apply canon_congr
    intro i j hi hj
    unfold ocB
    rw [dif_pos ⟨hi, hj⟩]
    have e1 := frf_ιB (n := n) ⟨i, hi⟩
    have e2 := frf_ιB (n := n) ⟨j, hj⟩
    simp only at e1 e2
    rw [e1, e2]
    have := key _ _ (hnfr i hi).1 (hnfr i hi).2 (hnfr j hj).1 (hnfr j hj).2
    by_cases h : gt L (nfr n i) = gt L (nfr n j)
    · have h' := this.1 h
      simp only [h, beq_self_eq_true]
      simp only [decide_eq_true_eq]; exact h'
    · have h' := fun h'' => h (this.2 h'')
      simp only [beq_eq_false_iff_ne.2 h]
      simp only [decide_eq_false_iff_not]; exact h'
  · rw [if_neg (mt hall.1 hc), if_neg hc]

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

variable {n : ℕ} [NeZero n]

def pairJ (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

theorem frf_inj (k : ℕ) : Function.Injective (frf (n := n) k) := by
  intro a b h
  rw [flag_ext'] at h
  simp only [frf] at h
  apply Fin.ext
  omega

theorem pF_frf (k : ℕ) (P : Finset Point) (j : Fin (2 * n)) :
    pF P (frf k j) = frf k ⟨pairJ j.val, by unfold pairJ; have := j.isLt; split_ifs <;> omega⟩ := by
  have hj := j.isLt
  have hR : reflects P (frf (n := n) k j) := by
    rw [reflects_iff]
    left
    simp only [frf, sd, bndC]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h]
  unfold pF
  rw [if_pos hR, flag_ext']
  simp only [frf, pairJ]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h] <;> omega

section Acc
variable (k : ℕ) (P : Finset Point)

def Ex (a b : Flag n (k + 1)) : Prop := atS P a b ∧ (S_oeis_a400778.midpoint a).1 = 2 * (k + 1)

def Df (a : Flag n (k + 1)) : Prop := ¬ ∃ j, a = frf k j

theorem Ex_out (a b : Flag n (k + 1)) (h : Ex k P a b) : ¬ Df k a ∧ ¬ Df k b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hd => hd ((frontier_iff a).1 h2), fun hd => hd ((frontier_iff b).1 ?_)⟩
  rw [← h1.2.1]; exact h2

theorem Ex_frf (a b : Fin (2 * n)) : Ex k P (frf k a) (frf k b) ↔ b.val = pairJ a.val := by
  unfold Ex
  rw [atS_iff_pF, pF_frf]
  constructor
  · rintro ⟨h, _⟩
    have := congrArg Fin.val (frf_inj k h)
    exact this
  · intro h
    refine ⟨congrArg (frf k) (Fin.ext h), (frontier_iff _).2 ⟨a, rfl⟩⟩

def AE (s : ℕ) : List (ℕ × ℕ) := sE n s ++ (List.range n).map fun r => (2 * r, 2 * r + 1)

theorem mem_AE {s a b : ℕ} : (a, b) ∈ AE (n := n) s ↔
    (a < 2 * n ∧ b = gt s a) ∨ (∃ r, r < n ∧ a = 2 * r ∧ b = 2 * r + 1) := by
  unfold AE
  rw [List.mem_append, mem_sE]
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨r, hr, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, rfl, rfl⟩
  · rintro (h | ⟨r, hr, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, rfl, rfl⟩

theorem full_eq (p : Placement n (k + 1)) :
    (fun a b => alongArc a b ∨ atSide p a b) =
      fun a b : Flag n (k + 1) => openE (k + 1) p.val a b ∨ Ex k p.val a b := by
  funext a b
  apply propext
  unfold openE Ex
  have : atSide p a b ↔ atS p.val a b := Iff.rfl
  rw [this]
  by_cases h : (S_oeis_a400778.midpoint a).1 = 2 * (k + 1) <;> tauto

theorem frontier_conn (hn : n ≤ 6) (s : ℕ) (hs : canon n (ocB (n := n) k P) = s) (a b : Fin (2 * n)) :
    EqvGen (fun x y => openE (k + 1) P x y ∨ Ex k P x y) (frf k a) (frf k b) ↔
      gt (ufP (2 * n) (pack (2 * n) id) (AE (n := n) s)) a.val =
        gt (ufP (2 * n) (pack (2 * n) id) (AE (n := n) s)) b.val := by
  obtain ⟨hs1, hs2⟩ := ocB_spec (n := n) hn k P
  rw [hs] at hs1 hs2
  have hbd : ∀ e ∈ AE (n := n) s, e.1 < 2 * n ∧ e.2 < 2 * n := by
    rintro ⟨u, w⟩ he
    rcases mem_AE.1 he with ⟨h1, rfl⟩ | ⟨r, hr, rfl, rfl⟩
    · exact ⟨h1, hs1 _ h1⟩
    · constructor <;> simp <;> omega
  have h0 : PInv (2 * n) (pack (2 * n) id) (fun _ _ => False) := by
    intro x y hx hy
    rw [eg_empty, gt_pack _ _ (fun z hz => by simp; omega) x hx,
      gt_pack _ _ (fun z hz => by simp; omega) y hy]
    rfl
  have hinv := PInv_run (2 * n) _ _ _ h0 hbd a.val b.val a.isLt b.isLt
  have e : (fun u v => False ∨ (u, v) ∈ AE (n := n) s) = fun u v => (u, v) ∈ AE (n := n) s := by
    funext u v; simp
  rw [e] at hinv
  rw [hinv]
  rw [glue _ _ (Df k) (Ex_out k P), GE_out (fun h => h ⟨a, rfl⟩) (fun h => h ⟨b, rfl⟩)]
  rw [eg_embed (frf k) (frf_inj k) _ (fun u w h => by
    have : ¬ Df k u ∧ ¬ Df k w := by
      rcases h with ⟨h1, h2, _⟩ | h
      · exact ⟨h1, h2⟩
      · exact Ex_out k P u w h
    obtain ⟨⟨j, rfl⟩, ⟨j', rfl⟩⟩ := (⟨not_not.1 this.1, not_not.1 this.2⟩ :
      (∃ j, u = frf k j) ∧ ∃ j, w = frf k j)
    exact ⟨⟨j, rfl⟩, ⟨j', rfl⟩⟩)]
  rw [eg_embed Fin.val Fin.val_injective (fun u v => (u, v) ∈ AE (n := n) s) (fun u w h =>
    ⟨⟨⟨u, (hbd _ h).1⟩, rfl⟩, ⟨⟨w, (hbd _ h).2⟩, rfl⟩⟩)]
  refine eg_congr ?_ ?_ _ _
  · intro x y hxy
    rcases hxy with ⟨_, _, h⟩ | h
    · have h' : oc (k + 1) P (frf k x) (frf k y) := h
      rw [← hs2 x.val y.val x.isLt y.isLt] at h'
      rw [← eg_embed Fin.val Fin.val_injective (fun u v => (u, v) ∈ AE (n := n) s)
        (fun u w h => ⟨⟨⟨u, (hbd _ h).1⟩, rfl⟩, ⟨⟨w, (hbd _ h).2⟩, rfl⟩⟩)]
      exact eg_mono (fun u v huv => EqvGen.rel _ _ (mem_AE.2 (Or.inl (mem_sE.1 huv)))) h'
    · rw [Ex_frf] at h
      unfold pairJ at h
      have hx := x.isLt
      split_ifs at h with hpar
      · apply EqvGen.rel
        exact mem_AE.2 (Or.inr ⟨x.val / 2, by omega, by omega, by omega⟩)
      · apply EqvGen.symm
        apply EqvGen.rel
        exact mem_AE.2 (Or.inr ⟨x.val / 2, by omega, by omega, by omega⟩)
  · intro x y hxy
    apply EqvGen.rel
    rcases mem_AE.1 hxy with ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩
    · left
      refine ⟨fun h => h ⟨x, rfl⟩, fun h => h ⟨y, rfl⟩, ?_⟩
      show oc (k + 1) P (frf k x) (frf k y)
      rw [← hs2 x.val y.val x.isLt y.isLt]
      exact EqvGen.rel _ _ (mem_sE.2 ⟨h1, h2⟩)
    · right
      rw [Ex_frf]
      unfold pairJ
      rw [if_pos (by omega)]
      omega

theorem accept (hn : n ≤ 6) (p : Placement n (k + 1)) :
    singleLoop p ↔ ∃ s, st (n := n) k p.val = some s ∧ accFn n s = true := by
  unfold singleLoop connected
  rw [full_eq]
  have hn0 := @npos n _
  have j0 : 0 < 2 * n := by omega
  have hmono : ∀ f g : Flag n (k + 1), oc (k + 1) p.val f g →
      EqvGen (fun a b => openE (k + 1) p.val a b ∨ Ex k p.val a b) f g :=
    fun f g h => eg_mono (fun a b h => EqvGen.rel _ _ (Or.inl h)) h
  have hacc : ∀ s, accFn n s = true ↔ ∀ j, j < 2 * n →
      gt (ufP (2 * n) (pack (2 * n) id) (AE (n := n) s)) j =
        gt (ufP (2 * n) (pack (2 * n) id) (AE (n := n) s)) 0 := by
    intro s
    unfold accFn AE
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨_, hall⟩
    have hc : ∀ f : Flag n (k + 1), ∃ j, oc (k + 1) p.val f (frf k j) := by
      intro f
      have := hall f (frf k ⟨0, j0⟩)
      rw [glue _ _ (Df k) (Ex_out k p.val)] at this
      by_cases hD : Df k f
      · obtain ⟨a, ha, hfa⟩ := GE_deep hD (fun h => h ⟨_, rfl⟩) this
        obtain ⟨j, rfl⟩ := not_not.1 ha
        exact ⟨j, hfa⟩
      · obtain ⟨j, rfl⟩ := not_not.1 hD
        exact ⟨j, EqvGen.refl _⟩
    refine ⟨canon n (ocB (n := n) k p.val), by unfold st; rw [if_pos hc], ?_⟩
    rw [hacc]
    intro j hj
    exact (frontier_conn k p.val hn _ rfl ⟨j, hj⟩ ⟨0, j0⟩).1 (hall _ _)
  · rintro ⟨s, hst, ha⟩
    unfold st at hst
    split_ifs at hst with hc
    cases hst
    rw [hacc] at ha
    refine ⟨⟨frf k ⟨0, j0⟩⟩, fun f g => ?_⟩
    obtain ⟨a, hfa⟩ := hc f
    obtain ⟨b, hgb⟩ := hc g
    have hab := (frontier_conn k p.val hn _ rfl a b).2 ((ha a.val a.isLt).trans (ha b.val b.isLt).symm)
    exact EqvGen.trans _ _ _ (hmono _ _ hfa) (EqvGen.trans _ _ _ hab (EqvGen.symm _ _ (hmono _ _ hgb)))

end Acc

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

/-! Splitting sums over placements. -/

theorem sum_powerset_union {α : Type*} [DecidableEq α] (A : Finset α) :
    ∀ (B : Finset α) (f : Finset α → ℕ), Disjoint A B →
      ∑ t ∈ (A ∪ B).powerset, f t = ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, f (a ∪ b) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro f _; simp
  | insert x B hx ih =>
    intro f hd
    rw [Finset.disjoint_insert_right] at hd
    have hxAB : x ∉ A ∪ B := by
      rw [Finset.mem_union]; rintro (h | h)
      · exact hd.1 h
      · exact hx h
    rw [Finset.union_insert, Finset.sum_powerset_insert hxAB, ih f hd.2,
      ih (fun t => f (insert x t)) hd.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_powerset_insert hx]
    simp only [Finset.union_insert]

def bits (m r : ℕ) : Bool := Nat.testBit m r

theorem bits_add (N m : ℕ) (hm : m < 2 ^ N) :
    bits (2 ^ N + m) = fun r => if r = N then true else bits m r := by
  funext r
  unfold bits
  rcases lt_trichotomy r N with h | rfl | h
  · rw [if_neg (by omega), Nat.testBit_two_pow_add_gt h]
  · rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hm]; rfl
  · rw [if_neg (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : 2 ^ N + m < 2 ^ (N + 1))
      (Nat.pow_le_pow_right (by norm_num) h)), Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem bitsum (f : ℕ → Point) (hf : Function.Injective f) :
    ∀ (N : ℕ) (ψ : (ℕ → Bool) → ℕ),
      ∑ b ∈ ((Finset.range N).image f).powerset, ψ (fun r => decide (f r ∈ b)) =
        ∑ m ∈ Finset.range (2 ^ N), ψ (bits m) := by
  intro N
  induction N with
  | zero =>
    intro ψ
    simp only [Finset.range_zero, Finset.image_empty, Finset.powerset_empty,
      Finset.sum_singleton, Finset.notMem_empty, decide_false, pow_zero, Finset.range_one]
    congr 1
    funext r; simp [bits]
  | succ N ih =>
    intro ψ
    have hnot : f N ∉ (Finset.range N).image f := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro x hx h; have := hf h; omega
    rw [Finset.range_add_one, Finset.image_insert, Finset.sum_powerset_insert hnot, ih ψ]
    have e : ∀ b : Finset Point, (fun r => decide (f r ∈ insert (f N) b)) =
        fun r => if r = N then true else decide (f r ∈ b) := by
      intro b; funext r
      by_cases h : r = N
      · subst h; simp
      · rw [if_neg h]; simp [Finset.mem_insert, hf.eq_iff, h]
    simp only [e]
    rw [ih (fun χ => ψ fun r => if r = N then true else χ r), pow_succ, mul_two,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [bits_add N m hm]

/-! New sides of a column. -/

def newV (n k : ℕ) : Finset Point := (Finset.range n).image fun r => (2 * k + 2, 2 * r + 1)

def newH (n c : ℕ) : Finset Point := (Finset.range (n - 1)).image fun r => (2 * c + 1, 2 * r + 2)

theorem newV_inj (k : ℕ) : Function.Injective fun r : ℕ => ((2 * k + 2, 2 * r + 1) : Point) := by
  intro a b h; simp only [Prod.mk.injEq] at h; omega

theorem newH_inj (c : ℕ) : Function.Injective fun r : ℕ => ((2 * c + 1, 2 * r + 2) : Point) := by
  intro a b h; simp only [Prod.mk.injEq] at h; omega

theorem mem_newV {n k x y : ℕ} : (x, y) ∈ newV n k ↔ x = 2 * k + 2 ∧ y % 2 = 1 ∧ y < 2 * n := by
  simp only [newV, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩; omega
  · rintro ⟨rfl, h2, h3⟩; exact ⟨y / 2, by omega, rfl, by omega⟩

theorem mem_newH {n c x y : ℕ} :
    (x, y) ∈ newH n c ↔ x = 2 * c + 1 ∧ y % 2 = 0 ∧ 2 ≤ y ∧ y + 2 ≤ 2 * n := by
  simp only [newH, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩; omega
  · rintro ⟨rfl, h2, h3, h4⟩; exact ⟨y / 2 - 1, by omega, rfl, by omega⟩

theorem internal_succ (n k : ℕ) :
    internalSides n (k + 2) = internalSides n (k + 1) ∪ (newV n k ∪ newH n (k + 1)) := by
  ext ⟨x, y⟩
  rw [Finset.mem_union, Finset.mem_union, mem_internal, mem_internal, mem_newV, mem_newH]
  omega

theorem internal_one (n : ℕ) : internalSides n 1 = newH n 0 := by
  ext ⟨x, y⟩
  rw [mem_internal, mem_newH]
  omega

theorem disj1 (n k : ℕ) : Disjoint (internalSides n (k + 1)) (newV n k ∪ newH n (k + 1)) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  rw [mem_internal] at h1
  rw [Finset.mem_union, mem_newV, mem_newH] at h2
  omega

theorem disj2 (n k : ℕ) : Disjoint (newV n k) (newH n (k + 1)) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  rw [mem_newV] at h1
  rw [mem_newH] at h2
  omega

variable {n : ℕ} [NeZero n]

theorem openE_local (K : ℕ) (P P' : Finset Point)
    (h : ∀ x y, x < 2 * K → ((x, y) ∈ P ↔ (x, y) ∈ P')) :
    openE (n := n) K P = openE K P' := by
  funext f g
  apply propext
  have hm := midpoint_x_le f
  have hc := f.1.1.2.isLt
  by_cases h2 : (S_oeis_a400778.midpoint f).1 = 2 * K
  · unfold openE; simp [h2]
  · have hlt : (S_oeis_a400778.midpoint f).1 < 2 * K := by omega
    have e0 := h (S_oeis_a400778.midpoint f).1 (S_oeis_a400778.midpoint f).2 hlt
    have e : S_oeis_a400778.midpoint f ∈ P ↔ S_oeis_a400778.midpoint f ∈ P' := by
      simpa using e0
    unfold openE atS
    simp only [e]

theorem st_local (k : ℕ) (P P' : Finset Point)
    (h : ∀ x y, x < 2 * (k + 1) → ((x, y) ∈ P ↔ (x, y) ∈ P')) :
    st (n := n) k P = st (n := n) k P' := by
  have e := openE_local (n := n) (k + 1) P P' h
  unfold st ocB oc
  rw [e]

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

def Gop (n : ℕ) (g : Option ℕ → ℕ) (o : Option ℕ) : ℕ :=
  ∑ mv ∈ Finset.range (2 ^ n), ∑ mh ∈ Finset.range (2 ^ (n - 1)),
    g (stepFn n o (bits mv) (bits mh))

def Fb (n : ℕ) (g : Option ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.range (2 ^ (n - 1)), g (baseFn n (bits m))

def accO (n : ℕ) (o : Option ℕ) : ℕ :=
  match o with
  | none => 0
  | some s => if accFn n s = true then 1 else 0

variable {n : ℕ} [NeZero n]

noncomputable def FS (k : ℕ) (g : Option ℕ → ℕ) : ℕ :=
  ∑ P ∈ (internalSides n (k + 1)).powerset, g (st (n := n) k P)

theorem FS_zero (hn : n ≤ 6) (g : Option ℕ → ℕ) : FS (n := n) 0 g = Fb n g := by
  unfold FS Fb
  rw [internal_one]
  simp only [base hn]
  have := bitsum _ (newH_inj 0) (n - 1) (fun χ => g (baseFn n χ))
  exact this

theorem vb_union {k : ℕ} {a b : Finset Point} (ha : a ⊆ internalSides n (k + 1)) :
    vb k (a ∪ b) = vb k b := by
  funext r
  unfold vb
  congr 1
  apply propext
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · have := ha h; rw [mem_internal] at this; omega
    · exact h
  · exact Or.inr

theorem hb_union {c : ℕ} {a b : Finset Point}
    (ha : ∀ y, (2 * c + 1, y) ∉ a) : hb c (a ∪ b) = hb c b := by
  funext r
  unfold hb
  congr 1
  apply propext
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact absurd h (ha _)
    · exact h
  · exact Or.inr

theorem vb_union' {k : ℕ} {a b : Finset Point} (hb' : b ⊆ newH n (k + 1)) :
    vb k (a ∪ b) = vb k a := by
  funext r
  unfold vb
  congr 1
  apply propext
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · have := hb' h; rw [mem_newH] at this; omega
  · exact Or.inl

theorem FS_succ (hn : n ≤ 6) (k : ℕ) (g : Option ℕ → ℕ) :
    FS (n := n) (k + 1) g = FS (n := n) k (Gop n g) := by
  unfold FS
  rw [internal_succ, sum_powerset_union _ _ _ (disj1 n k)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_powerset] at ha
  have e1 : ∀ b ∈ (newV n k ∪ newH n (k + 1)).powerset,
      g (st (n := n) (k + 1) (a ∪ b)) = g (stepFn n (st (n := n) k a) (vb k b) (hb (k + 1) b)) := by
    intro b hb'
    rw [Finset.mem_powerset] at hb'
    rw [step hn, st_local k (a ∪ b) a, vb_union ha, hb_union]
    · intro y hy
      have := ha hy
      rw [mem_internal] at this
      omega
    · intro x y hx
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact h
        · have := hb' h
          rw [Finset.mem_union, mem_newV, mem_newH] at this
          omega
      · exact Or.inl
  rw [Finset.sum_congr rfl e1, sum_powerset_union _ _ _ (disj2 n k)]
  have e2 : ∀ bv ∈ (newV n k).powerset, ∀ bh ∈ (newH n (k + 1)).powerset,
      g (stepFn n (st (n := n) k a) (vb k (bv ∪ bh)) (hb (k + 1) (bv ∪ bh))) =
        g (stepFn n (st (n := n) k a) (vb k bv) (hb (k + 1) bh)) := by
    intro bv hv bh hh
    rw [Finset.mem_powerset] at hv hh
    rw [vb_union' hh, hb_union]
    intro y hy
    have := hv hy
    rw [mem_newV] at this
    omega
  rw [Finset.sum_congr rfl fun bv hv => Finset.sum_congr rfl fun bh hh => e2 bv hv bh hh]
  unfold Gop
  have inner : ∀ bv : Finset Point, ∑ bh ∈ (newH n (k + 1)).powerset,
      g (stepFn n (st (n := n) k a) (vb k bv) (hb (k + 1) bh)) =
      ∑ mh ∈ Finset.range (2 ^ (n - 1)), g (stepFn n (st (n := n) k a) (vb k bv) (bits mh)) := by
    intro bv
    have := bitsum _ (newH_inj (k + 1)) (n - 1)
      (fun χ => g (stepFn n (st (n := n) k a) (vb k bv) χ))
    exact this
  simp only [inner]
  have := bitsum _ (newV_inj k) n
    (fun χ => ∑ mh ∈ Finset.range (2 ^ (n - 1)), g (stepFn n (st (n := n) k a) χ (bits mh)))
  exact this

theorem FS_iter (hn : n ≤ 6) : ∀ (k : ℕ) (g : Option ℕ → ℕ),
    FS (n := n) k g = Fb n ((Gop n)^[k] g)
  | 0, g => FS_zero hn g
  | k + 1, g => by
    rw [FS_succ hn, FS_iter hn k, Function.iterate_succ_apply]

theorem T_eq (hn : n ≤ 6) (k : ℕ) : T n (k + 1) = Fb n ((Gop n)^[k] (accO n)) := by
  rw [← FS_iter hn]
  unfold T FS
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_coe_sort (internalSides n (k + 1)).powerset]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := accept (n := n) k hn p
  unfold accO
  rcases hst : st (n := n) k p.val with _ | s
  · rw [if_neg]
    rw [h]; rintro ⟨s, hs', _⟩; rw [hst] at hs'; cases hs'
  · by_cases ha : accFn n s = true
    · rw [if_pos (h.2 ⟨s, hst, ha⟩)]; simp [ha]
    · rw [if_neg]
      · simp [ha]
      · rw [h]; rintro ⟨s', hs', ha'⟩; rw [hst] at hs'; cases hs'; exact ha ha'

end OMA.P400778


namespace OMA.P400778
open Relation OMA.S_oeis_a400778

def succ (n s : ℕ) : List (Option ℕ) :=
  (List.range (2 ^ n)).flatMap fun mv =>
    (List.range (2 ^ (n - 1))).map fun mh => post n (pre n s (bits mv)) (bits mh)

def baseL (n : ℕ) : List (Option ℕ) :=
  (List.range (2 ^ (n - 1))).map fun m => baseFn n (bits m)

def ix (S : List ℕ) (o : Option ℕ) : ℕ :=
  match o with
  | none => S.length
  | some t => if t ∈ S then S.idxOf t else S.length + 1

def fv (u : List ℕ) (e : ℕ) : ℕ := u.getD e 0

def MVL (I : List (List ℕ)) (u : List ℕ) : List ℕ := I.map fun row => (row.map (fv u)).sum

def bsum (B : List ℕ) (u : List ℕ) : ℕ := (B.map (fv u)).sum

def wv (n : ℕ) (S : List ℕ) : List ℕ := S.map fun s => if accFn n s = true then 1 else 0

theorem fsum_range (f : ℕ → ℕ) : ∀ N, ∑ x ∈ Finset.range N, f x = ((List.range N).map f).sum
  | 0 => rfl
  | N + 1 => by
    rw [Finset.sum_range_succ, fsum_range f N, List.range_succ, List.map_append, List.sum_append]
    simp

theorem sum_flatMap {α β : Type*} (F : α → List β) (g : β → ℕ) :
    ∀ l : List α, ((l.flatMap F).map g).sum = (l.map fun x => ((F x).map g).sum).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap F g l]
    simp

theorem Gop_some (n s : ℕ) (g : Option ℕ → ℕ) : Gop n g (some s) = ((succ n s).map g).sum := by
  unfold Gop succ
  rw [sum_flatMap, fsum_range]
  congr 1
  apply List.map_congr_left
  intro mv _
  rw [fsum_range, List.map_map]
  rfl

theorem Gop_none (n : ℕ) (g : Option ℕ → ℕ) (h : g none = 0) : Gop n g none = 0 := by
  unfold Gop
  simp [stepFn, h]

theorem Fb_eq (n : ℕ) (g : Option ℕ → ℕ) : Fb n g = ((baseL n).map g).sum := by
  unfold Fb baseL
  rw [fsum_range, List.map_map]
  rfl

def Agr (S u : List ℕ) (g : Option ℕ → ℕ) : Prop :=
  g none = 0 ∧ u.length = S.length ∧ ∀ t ∈ S, g (some t) = fv u (S.idxOf t)

theorem agr_eval {S u : List ℕ} {g : Option ℕ → ℕ} (h : Agr S u g) (o : Option ℕ)
    (ho : ix S o ≤ S.length) : g o = fv u (ix S o) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases o with
  | none =>
    show g none = u.getD S.length 0
    rw [h1, List.getD_eq_default _ _ (by omega)]
  | some t =>
    simp only [ix] at ho ⊢
    split_ifs at ho ⊢ with ht
    · exact h3 t ht
    · omega

theorem fv_MVL (I : List (List ℕ)) (u : List ℕ) (i : ℕ) :
    fv (MVL I u) i = ((I.getD i []).map (fv u)).sum := by
  unfold fv MVL
  by_cases hi : i < I.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map]
    rfl
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp

theorem Gop_agr {n : ℕ} {S u : List ℕ} {g : Option ℕ → ℕ} {I : List (List ℕ)}
    (h : Agr S u g) (hI : S.map (fun s => (succ n s).map (ix S)) = I)
    (hle : ∀ row ∈ I, ∀ e ∈ row, e ≤ S.length) : Agr S (MVL I u) (Gop n g) := by
  refine ⟨Gop_none n g h.1, by rw [← hI]; simp [MVL], ?_⟩
  intro t ht
  rw [Gop_some, fv_MVL]
  have hlt : S.idxOf t < S.length := List.idxOf_lt_length_of_mem ht
  have hrow : I.getD (S.idxOf t) [] = (succ n t).map (ix S) := by
    rw [← hI, List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp [List.getElem_idxOf]
  rw [hrow, List.map_map]
  congr 1
  apply List.map_congr_left
  intro o ho
  apply agr_eval h
  apply hle ((succ n t).map (ix S))
  · rw [← hrow, List.getD_eq_getElem _ _ (by rw [← hI]; simpa using hlt)]
    exact List.getElem_mem _
  · exact List.mem_map.2 ⟨o, ho, rfl⟩

theorem acc_agr (n : ℕ) (S : List ℕ) : Agr S (wv n S) (accO n) := by
  refine ⟨rfl, by simp [wv], ?_⟩
  intro t ht
  have hlt : S.idxOf t < S.length := List.idxOf_lt_length_of_mem ht
  unfold fv wv accO
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp [List.getElem_idxOf]

theorem iter_agr {n : ℕ} {S : List ℕ} {I : List (List ℕ)}
    (hI : S.map (fun s => (succ n s).map (ix S)) = I)
    (hle : ∀ row ∈ I, ∀ e ∈ row, e ≤ S.length) :
    ∀ j, Agr S ((MVL I)^[j] (wv n S)) ((Gop n)^[j] (accO n))
  | 0 => acc_agr n S
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Gop_agr (iter_agr hI hle j) hI hle

theorem Fb_agr {n : ℕ} {S u : List ℕ} {g : Option ℕ → ℕ} {B : List ℕ} (h : Agr S u g)
    (hB : (baseL n).map (ix S) = B) (hle : ∀ e ∈ B, e ≤ S.length) : Fb n g = bsum B u := by
  subst hB
  rw [Fb_eq]
  unfold bsum
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro o ho
  exact agr_eval h o (hle _ (List.mem_map.2 ⟨o, ho, rfl⟩))

theorem T_vec {n : ℕ} [NeZero n] (hn : n ≤ 6) {S : List ℕ} {I : List (List ℕ)} {B : List ℕ}
    (hI : S.map (fun s => (succ n s).map (ix S)) = I)
    (hle : ∀ row ∈ I, ∀ e ∈ row, e ≤ S.length)
    (hB : (baseL n).map (ix S) = B) (hBle : ∀ e ∈ B, e ≤ S.length) (j : ℕ) :
    T n (j + 1) = bsum B ((MVL I)^[j] (wv n S)) := by
  rw [T_eq hn]
  exact Fb_agr (iter_agr hI hle j) hB hBle

theorem prop_id (I : List (List ℕ)) (B : List ℕ) (c0 c1 : ℕ) (X Y Z : List ℕ)
    (h : ∀ i, fv X i + c0 * fv Y i = c1 * fv Z i) :
    ∀ j, bsum B ((MVL I)^[j] X) + c0 * bsum B ((MVL I)^[j] Y) = c1 * bsum B ((MVL I)^[j] Z) := by
  have key : ∀ j i, fv ((MVL I)^[j] X) i + c0 * fv ((MVL I)^[j] Y) i =
      c1 * fv ((MVL I)^[j] Z) i := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      intro i
      simp only [Function.iterate_succ_apply', fv_MVL]
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro e _
      exact ih e
  intro j
  unfold bsum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro e _
  exact key j e

theorem fv_check (L : ℕ) (c0 c1 : ℕ) (X Y Z : List ℕ) (hX : X.length = L) (hY : Y.length = L)
    (hZ : Z.length = L)
    (h : (List.range L).all (fun i => fv X i + c0 * fv Y i == c1 * fv Z i) = true) :
    ∀ i, fv X i + c0 * fv Y i = c1 * fv Z i := by
  intro i
  by_cases hi : i < L
  · simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h i hi
  · unfold fv
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp

end OMA.P400778


namespace OMA.P400778
open OMA.S_oeis_a400778

def S2 : List ℕ := [262208, 532480]
def I2 : List (List ℕ) := [
  [1, 0, 0, 1, 0, 1, 2, 2],
  [0, 1, 2, 2, 2, 2, 2, 2]]
theorem hI2 : S2.map (fun s => (succ 2 s).map (ix S2)) = I2 := by decide +kernel
def B2 : List ℕ := [0, 1]
theorem hle2 : ∀ row ∈ I2, ∀ e ∈ row, e ≤ S2.length := by decide +kernel
theorem hB2 : (baseL 2).map (ix S2) = B2 := by decide +kernel
theorem hBle2 : ∀ e ∈ B2, e ≤ S2.length := by decide +kernel
theorem T2v (j : ℕ) : T 2 (j + 1) = bsum B2 ((MVL I2)^[j] (wv 2 S2)) :=
  T_vec (by norm_num) hI2 hle2 hB2 hBle2 j

end OMA.P400778


namespace OMA.P400778
open OMA.S_oeis_a400778

def S3 : List ℕ := [3238789184, 3255574528, 4362338368, 4362608640, 33824832, 17309760]
def I3 : List (List ℕ) := [
  [4, 5, 5, 4, 2, 3, 0, 1, 5, 4, 4, 5, 0, 1, 2, 3, 1, 0, 3, 2, 0, 1, 2, 3, 0, 1, 2, 3, 6, 6, 6, 6],
  [2, 3, 0, 1, 6, 6, 6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [1, 0, 3, 2, 0, 1, 2, 3, 0, 1, 2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [0, 1, 2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6],
  [3, 2, 1, 0, 2, 3, 0, 1, 5, 4, 4, 5, 0, 1, 2, 3, 1, 0, 3, 2, 0, 1, 2, 3, 0, 1, 2, 3, 6, 6, 6, 6],
  [5, 4, 4, 5, 0, 1, 2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 0, 1, 2, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]]
theorem hI3 : S3.map (fun s => (succ 3 s).map (ix S3)) = I3 := by decide +kernel
def B3 : List ℕ := [0, 1, 2, 3]
theorem hle3 : ∀ row ∈ I3, ∀ e ∈ row, e ≤ S3.length := by decide +kernel
theorem hB3 : (baseL 3).map (ix S3) = B3 := by decide +kernel
theorem hBle3 : ∀ e ∈ B3, e ≤ S3.length := by decide +kernel
theorem T3v (j : ℕ) : T 3 (j + 1) = bsum B3 ((MVL I3)^[j] (wv 3 S3)) :=
  T_vec (by norm_num) hI3 hle3 hB3 hBle3 j

end OMA.P400778


namespace OMA.P400778
open OMA.S_oeis_a400778

def S4 : List ℕ := [22201777258560, 22201794043904, 22270546542656, 22270546812928, 26803834716224, 26803851501568, 26804958265408, 26804958535680, 4401302085696, 8799331819584, 4402409119808, 8800455368768, 4604239290432, 9002269024320, 4672992059456, 9071038308416, 4676213538880, 9074260058112, 4608567803968, 9006614323200, 21995635089472, 21995618574400, 26800629751872, 26800613236800]
def S4a : List ℕ := [22201777258560, 22201794043904, 22270546542656, 22270546812928, 26803834716224, 26803851501568]
def I4a : List (List ℕ) := [
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 18, 19, 16, 17, 9, 8, 11, 10, 13, 12, 15, 14, 4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 21, 20, 22, 23, 23, 22, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [16, 17, 18, 19, 18, 19, 16, 17, 24, 24, 24, 24, 24, 24, 24, 24, 4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 18, 19, 16, 17, 16, 17, 18, 19, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 2, 3, 0, 1, 6, 7, 4, 5, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [5, 4, 7, 6, 1, 0, 3, 2, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [20, 21, 21, 20, 22, 23, 23, 22, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [2, 3, 0, 1, 6, 7, 4, 5, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]]
set_option maxHeartbeats 0 in
theorem hI4a : S4a.map (fun s => (succ 4 s).map (ix S4)) = I4a := by decide +kernel
def S4b : List ℕ := [26804958265408, 26804958535680, 4401302085696, 8799331819584, 4402409119808, 8800455368768]
def I4b : List (List ℕ) := [
  [1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [15, 14, 13, 12, 11, 10, 9, 8, 2, 3, 0, 1, 6, 7, 4, 5, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 2, 3, 0, 1, 6, 7, 4, 5, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [11, 10, 9, 8, 15, 14, 13, 12, 6, 7, 4, 5, 2, 3, 0, 1, 9, 8, 11, 10, 13, 12, 15, 14, 4, 5, 6, 7, 0, 1, 2, 3, 19, 18, 17, 16, 17, 16, 19, 18, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 21, 20, 22, 23, 23, 22, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [19, 18, 17, 16, 17, 16, 19, 18, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]]
set_option maxHeartbeats 0 in
theorem hI4b : S4b.map (fun s => (succ 4 s).map (ix S4)) = I4b := by decide +kernel
def S4c : List ℕ := [4604239290432, 9002269024320, 4672992059456, 9071038308416, 4676213538880, 9074260058112]
def I4c : List (List ℕ) := [
  [14, 15, 12, 13, 10, 11, 8, 9, 16, 17, 18, 19, 18, 19, 16, 17, 23, 22, 22, 23, 21, 20, 20, 21, 4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 1, 0, 7, 6, 5, 4, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 16, 17, 18, 19, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 16, 17, 16, 17, 18, 19, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [23, 22, 22, 23, 21, 20, 20, 21, 4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [7, 6, 5, 4, 3, 2, 1, 0, 6, 7, 4, 5, 2, 3, 0, 1, 23, 22, 22, 23, 21, 20, 20, 21, 4, 5, 6, 7, 0, 1, 2, 3, 19, 18, 17, 16, 17, 16, 19, 18, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 1, 0, 7, 6, 5, 4, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [22, 23, 23, 22, 20, 21, 21, 20, 6, 7, 4, 5, 2, 3, 0, 1, 23, 22, 22, 23, 21, 20, 20, 21, 4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 21, 20, 22, 23, 23, 22, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [6, 7, 4, 5, 2, 3, 0, 1, 24, 24, 24, 24, 24, 24, 24, 24, 4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 18, 19, 16, 17, 16, 17, 18, 19, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 2, 3, 0, 1, 6, 7, 4, 5, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]]
set_option maxHeartbeats 0 in
theorem hI4c : S4c.map (fun s => (succ 4 s).map (ix S4)) = I4c := by decide +kernel
def S4d : List ℕ := [4608567803968, 9006614323200, 21995635089472, 21995618574400, 26800629751872, 26800613236800]
def I4d : List (List ℕ) := [
  [12, 13, 14, 15, 8, 9, 10, 11, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [18, 19, 16, 17, 16, 17, 18, 19, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [17, 16, 19, 18, 19, 18, 17, 16, 16, 17, 18, 19, 18, 19, 16, 17, 9, 8, 11, 10, 13, 12, 15, 14, 4, 5, 6, 7, 0, 1, 2, 3, 19, 18, 17, 16, 17, 16, 19, 18, 18, 19, 16, 17, 16, 17, 18, 19, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 1, 0, 7, 6, 5, 4, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24],
  [9, 8, 11, 10, 13, 12, 15, 14, 4, 5, 6, 7, 0, 1, 2, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 13, 12, 15, 14, 9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [3, 2, 1, 0, 7, 6, 5, 4, 2, 3, 0, 1, 6, 7, 4, 5, 21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24],
  [21, 20, 20, 21, 23, 22, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 0, 1, 2, 3, 4, 5, 6, 7, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]]
set_option maxHeartbeats 0 in
theorem hI4d : S4d.map (fun s => (succ 4 s).map (ix S4)) = I4d := by decide +kernel
def I4 : List (List ℕ) := I4a ++ I4b ++ I4c ++ I4d
theorem hS4 : S4 = S4a ++ S4b ++ S4c ++ S4d := rfl
theorem hI4 : S4.map (fun s => (succ 4 s).map (ix S4)) = I4 := by
  have e : S4.map (fun s => (succ 4 s).map (ix S4)) =
      (S4a ++ S4b ++ S4c ++ S4d).map (fun s => (succ 4 s).map (ix S4)) := rfl
  rw [e]
  simp only [List.map_append, hI4a, hI4b, hI4c, hI4d]
  rfl
def B4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
theorem hle4 : ∀ row ∈ I4, ∀ e ∈ row, e ≤ S4.length := by decide +kernel
theorem hB4 : (baseL 4).map (ix S4) = B4 := by decide +kernel
theorem hBle4 : ∀ e ∈ B4, e ≤ S4.length := by decide +kernel
theorem T4v (j : ℕ) : T 4 (j + 1) = bsum B4 ((MVL I4)^[j] (wv 4 S4)) :=
  T_vec (by norm_num) hI4 hle4 hB4 hBle4 j

end OMA.P400778


namespace OMA.P400778
open OMA.S_oeis_a400778

theorem id4 : ∀ i, fv ((MVL I4)^[3] (wv 4 S4)) i + 512 * fv ((MVL I4)^[1] (wv 4 S4)) i =
    64 * fv ((MVL I4)^[2] (wv 4 S4)) i :=
  fv_check 24 512 64 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem id3 : ∀ i, fv ((MVL I3)^[3] (wv 3 S3)) i + 16 * fv ((MVL I3)^[1] (wv 3 S3)) i =
    16 * fv ((MVL I3)^[2] (wv 3 S3)) i :=
  fv_check 6 16 16 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem id2 : ∀ i, fv ((MVL I2)^[2] (wv 2 S2)) i + 0 * fv (wv 2 S2) i =
    4 * fv ((MVL I2)^[1] (wv 2 S2)) i :=
  fv_check 2 0 4 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem rec4 (j : ℕ) : T 4 (j + 4) + 512 * T 4 (j + 2) = 64 * T 4 (j + 3) := by
  have h := prop_id I4 B4 512 64 _ _ _ id4 j
  simp only [← Function.iterate_add_apply] at h
  rw [T4v, T4v, T4v]
  exact h

theorem rec3 (j : ℕ) : T 3 (j + 4) + 16 * T 3 (j + 2) = 16 * T 3 (j + 3) := by
  have h := prop_id I3 B3 16 16 _ _ _ id3 j
  simp only [← Function.iterate_add_apply] at h
  rw [T3v, T3v, T3v]
  exact h

theorem rec2 (j : ℕ) : T 2 (j + 3) = 4 * T 2 (j + 2) := by
  have h := prop_id I2 B2 0 4 _ _ _ id2 j
  simp only [← Function.iterate_add_apply, zero_mul, add_zero] at h
  rw [T2v, T2v]
  exact h

theorem T2_1 : T 2 1 = 1 := by rw [T2v]; decide +kernel
theorem T2_2 : T 2 2 = 4 := by rw [T2v]; decide +kernel
theorem T3_1 : T 3 1 = 1 := by rw [T3v]; decide +kernel
theorem T3_2 : T 3 2 = 16 := by rw [T3v]; decide +kernel
theorem T3_3 : T 3 3 = 240 := by rw [T3v]; decide +kernel

theorem a_mono : ∀ k, a001353 k ≤ a001353 (k + 1) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    show a001353 (k + 1) ≤ 4 * a001353 (k + 1) - a001353 k
    omega

theorem a_rec (k : ℕ) : a001353 (k + 2) + a001353 k = 4 * a001353 (k + 1) := by
  have := a_mono k
  show 4 * a001353 (k + 1) - a001353 k + a001353 k = 4 * a001353 (k + 1)
  omega

theorem T3_eq : ∀ j, T 3 (j + 1) = 4 ^ j * a001353 (j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => rw [T3_1]; decide
    | 1, _ => rw [T3_2]; decide
    | 2, _ => rw [T3_3]; decide
    | m + 3, ih =>
      have e1 := rec3 m
      have h3 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have e2 := a_rec (m + 2)
      rw [h3, h2] at e1
      have e3 : 4 ^ (m + 3) * (a001353 (m + 4) + a001353 (m + 2)) =
          4 ^ (m + 3) * (4 * a001353 (m + 3)) := by rw [e2]
      simp only [pow_succ] at e1 e3 ⊢
      nlinarith [e1, e3]

theorem T2_eq : ∀ j, T 2 (j + 2) = 4 ^ (j + 1) := by
  intro j
  induction j with
  | zero => exact T2_2
  | succ j ih => rw [rec2, ih]; ring

end OMA.P400778

theorem OMA.solution : type_of% @OMA.S_oeis_a400778.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    match k, hk with
    | 1, _ => exact OMA.P400778.T2_1
    | j + 2, _ => exact OMA.P400778.T2_eq j
  · intro k hk
    match k, hk with
    | j + 1, _ => exact OMA.P400778.T3_eq j
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    exact OMA.P400778.rec4 j
