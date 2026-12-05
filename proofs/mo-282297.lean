import OMAStatements.S_mo_282297

-- Problem: mo-282297 (statement written in this run, statements/mo-282297.lean)
-- Credit: @julianibarz

namespace OMA.Mo282297

def radix (b : Bool) : ℕ := if b then 7 else 5

instance (b : Bool) : NeZero (radix b) := ⟨by cases b <;> decide⟩

abbrev Digit (b : Bool) := Fin (radix b)
abbrev Alt (b : Bool) := alternatingGroup (Digit b)

instance (b : Bool) : IsSimpleGroup (Alt b) :=
  alternatingGroup.isSimpleGroup (by cases b <;> simp [radix])

def enc (b : Bool) : ℕ ≃ ℕ × Digit b := Nat.divModEquiv (radix b)

-- A permutation acts on the quotient block labels and inside each block.
def pack (b : Bool) (f : ℕ → Alt b) (q : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  (enc b).trans (({
    toFun := fun x => (q x.1, (f x.1).1 x.2)
    invFun := fun x => (q.symm x.1, (f (q.symm x.1)).1.symm x.2)
    left_inv := by rintro ⟨x, d⟩; simp
    right_inv := by rintro ⟨x, d⟩; simp
  } : Equiv.Perm (ℕ × Digit b)).trans (enc b).symm)

@[simp] theorem pack_apply (b : Bool) (f : ℕ → Alt b) (q : Equiv.Perm ℕ)
    (x : ℕ) (i : Digit b) :
    pack b f q ((enc b).symm (x, i)) = (enc b).symm (q x, (f x).1 i) := by
  simp [pack]

theorem pack_inj {b : Bool} {f g : ℕ → Alt b} {q r : Equiv.Perm ℕ}
    (h : pack b f q = pack b g r) : f = g ∧ q = r := by
  have key (x : ℕ) (i : Digit b) : (q x, (f x).1 i) = (r x, (g x).1 i) := by
    apply (enc b).symm.injective
    simp only [← pack_apply, h]
  exact ⟨funext fun x => Subtype.ext (Equiv.ext fun i => congrArg Prod.snd (key x i)),
    Equiv.ext fun x => congrArg Prod.fst (key x (⟨0, by cases b <;> decide⟩ : Digit b))⟩

@[simp] theorem pack_one (b : Bool) : pack b 1 1 = 1 := by
  ext n
  obtain ⟨⟨x, i⟩, rfl⟩ := (enc b).symm.surjective n
  simp [Equiv.Perm.one_apply]

theorem pack_mul (b : Bool) (f g : ℕ → Alt b) (q r : Equiv.Perm ℕ) :
    pack b f q * pack b g r = pack b (fun x => f (r x) * g x) (q * r) := by
  ext n
  obtain ⟨⟨x, i⟩, rfl⟩ := (enc b).symm.surjective n
  simp [Equiv.Perm.mul_apply]

theorem pack_inv (b : Bool) (f : ℕ → Alt b) (q : Equiv.Perm ℕ) :
    (pack b f q)⁻¹ = pack b (fun x => (f (q⁻¹ x))⁻¹) q⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [pack_mul]
  simp
  exact pack_one b

def atPoint {b : Bool} (x : ℕ) (a : Alt b) (y : ℕ) : Alt b := if y = x then a else 1

@[simp] theorem atPoint_self {b : Bool} (x : ℕ) (a : Alt b) : atPoint x a x = a :=
  if_pos rfl

@[simp] theorem atPoint_one {b : Bool} (x : ℕ) : atPoint x (1 : Alt b) = 1 := by
  funext y
  simp [atPoint]

def vertexPerm (b : Bool) (x : ℕ) : Alt b →* Equiv.Perm ℕ where
  toFun a := pack b (atPoint x a) 1
  map_one' := by simp
  map_mul' a c := by
    rw [pack_mul]
    simp only [mul_one, Equiv.Perm.one_apply]
    congr 1
    funext y
    by_cases h : y = x <;> simp [atPoint, h]

def liftPerm (b : Bool) : Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun q := pack b 1 q
  map_one' := pack_one b
  map_mul' q r := by
    rw [pack_mul]
    simp [Pi.one_def]

-- The two towers alternate between blocks of five and seven digits.
inductive Generator : Bool → Type
  | bottom (b : Bool) (x : ℕ) (a : Alt b) : Generator b
  | upper (b : Bool) (g : Generator (!b)) : Generator b

def Generator.perm : {b : Bool} → Generator b → Equiv.Perm ℕ
  | _, .bottom b x a => vertexPerm b x a
  | _, .upper b g => liftPerm b g.perm

def tower (b : Bool) : Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure (Set.range (@Generator.perm b))

abbrev Tower (b : Bool) := tower b

def generator {b : Bool} (g : Generator b) : Tower b :=
  ⟨g.perm, Subgroup.subset_closure ⟨g, rfl⟩⟩

def vertex (b : Bool) (x : ℕ) : Alt b →* Tower b :=
  (vertexPerm b x).codRestrict (tower b) (fun a =>
    Subgroup.subset_closure ⟨.bottom b x a, rfl⟩)

theorem vertex_inj (b : Bool) (x : ℕ) : Function.Injective (vertex b x) := by
  intro a c h
  have hp : pack b (atPoint x a) 1 = pack b (atPoint x c) 1 :=
    congrArg Subtype.val h
  simpa using congrFun (pack_inj hp).1 x

theorem lift_mem (b : Bool) {q : Equiv.Perm ℕ} (hq : q ∈ tower (!b)) :
    liftPerm b q ∈ tower b := by
  induction hq using Subgroup.closure_induction with
  | mem q h => obtain ⟨g, rfl⟩ := h; exact (generator (.upper b g)).2
  | one => simp
  | mul p q _ _ hp hq => simpa only [map_mul] using (tower b).mul_mem hp hq
  | inv p _ hp => simpa only [map_inv] using (tower b).inv_mem hp

def liftTower (b : Bool) : Tower (!b) →* Tower b :=
  ((liftPerm b).comp (tower (!b)).subtype).codRestrict (tower b) (fun q => lift_mem b q.2)

theorem repr {b : Bool} (p : Tower b) :
    ∃ (f : ℕ → Alt b) (q : Tower (!b)), p.1 = pack b f q.1 := by
  rcases p with ⟨p, hp⟩
  induction hp using Subgroup.closure_induction with
  | mem p hp =>
    obtain ⟨g, rfl⟩ := hp
    cases g with
    | bottom b x a => exact ⟨atPoint x a, 1, rfl⟩
    | upper b g => exact ⟨1, generator g, rfl⟩
  | one => exact ⟨1, 1, (pack_one b).symm⟩
  | mul p q _ _ hp hq =>
    obtain ⟨f, u, rfl⟩ := hp
    obtain ⟨g, v, rfl⟩ := hq
    exact ⟨_, u * v, pack_mul b f g u.1 v.1⟩
  | inv p _ hp =>
    obtain ⟨f, u, rfl⟩ := hp
    exact ⟨_, u⁻¹, pack_inv b f u.1⟩

noncomputable def dropTower (b : Bool) : Tower b →* Tower (!b) where
  toFun p := (Classical.choose_spec (repr p)).choose
  map_one' := by
    apply Subtype.ext
    exact (pack_inj ((Classical.choose_spec (repr (1 : Tower b))).choose_spec.symm.trans
      (pack_one b).symm)).2
  map_mul' p q := by
    have hp := (Classical.choose_spec (repr p)).choose_spec
    have hq := (Classical.choose_spec (repr q)).choose_spec
    have hmul : (p * q).1 =
        pack b (fun x => (repr p).choose ((Classical.choose_spec (repr q)).choose.1 x) *
          (repr q).choose x)
          ((Classical.choose_spec (repr p)).choose.1 *
            (Classical.choose_spec (repr q)).choose.1) := by
      change p.1 * q.1 = _
      exact (congrArg₂ (· * ·) hp hq).trans (pack_mul _ _ _ _ _)
    exact Subtype.ext (pack_inj
      ((Classical.choose_spec (repr (p * q))).choose_spec.symm.trans hmul)).2

theorem drop_eq {b : Bool} {p : Tower b} {f : ℕ → Alt b} {q : Tower (!b)}
    (h : p.1 = pack b f q.1) : dropTower b p = q :=
  Subtype.ext (pack_inj ((Classical.choose_spec (repr p)).choose_spec.symm.trans h)).2

@[simp] theorem drop_vertex (b : Bool) (x : ℕ) (a : Alt b) :
    dropTower b (vertex b x a) = 1 :=
  drop_eq (f := atPoint x a) rfl

@[simp] theorem drop_lift (b : Bool) (q : Tower (!b)) :
    dropTower b (liftTower b q) = q :=
  drop_eq (f := 1) rfl

theorem radix_large (b : Bool) : 1 < radix b := by cases b <;> decide

theorem move_digit (b : Bool) (i j : Digit b) : ∃ a : Alt b, a.1 i = j := by
  let : MulAction.IsPretransitive (Alt b) (Digit b) :=
    alternatingGroup.isPretransitive_of_three_le_card _ (by cases b <;> simp [radix])
  exact MulAction.exists_smul_eq (Alt b) i j

theorem tower_transitive : ∀ (n : ℕ) (b : Bool) (x y : ℕ), x + y = n →
    ∃ p : Tower b, p.1 x = y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b x y hn
    by_cases h : x = y
    · exact ⟨1, h⟩
    have hlt : x / radix b + y / radix b < n := by
      have hx := Nat.div_le_self x (radix b)
      have hy := Nat.div_le_self y (radix b)
      by_cases hz : x = 0
      · have hh := Nat.div_lt_self (show 0 < y by omega) (radix_large b)
        omega
      · have hh := Nat.div_lt_self (show 0 < x by omega) (radix_large b)
        omega
    obtain ⟨p, hp⟩ := ih _ hlt (!b) _ _ rfl
    change p.1 (enc b x).1 = (enc b y).1 at hp
    obtain ⟨a, ha⟩ := move_digit b (enc b x).2 (enc b y).2
    refine ⟨vertex b (enc b y).1 a * liftTower b p, ?_⟩
    change (pack b (atPoint (enc b y).1 a) 1 *
      pack b 1 p.1) x = y
    rw [← (enc b).symm_apply_apply x]
    rw [Equiv.Perm.mul_apply, pack_apply, pack_apply]
    simp only [Equiv.Perm.one_apply, Pi.one_apply, Subgroup.coe_one, hp, atPoint_self, ha]
    exact (enc b).symm_apply_apply y

theorem conjugate_vertex {b : Bool} {p : Tower b} {f : ℕ → Alt b} {q : Tower (!b)}
    (hp : p.1 = pack b f q.1) (x : ℕ) (a : Alt b) :
    p * vertex b x a * p⁻¹ = vertex b (q.1 x) (f x * a * (f x)⁻¹) := by
  apply Subtype.ext
  change p.1 * pack b (atPoint x a) 1 * p.1⁻¹ = _
  change _ = pack b (atPoint (q.1 x) (f x * a * (f x)⁻¹)) 1
  rw [hp, pack_inv, pack_mul, pack_mul]
  simp only [mul_one, mul_inv_cancel, Equiv.Perm.one_apply]
  congr 1
  funext y
  by_cases h : y = q.1 x
  · subst y
    simp [atPoint]
  · have h' : q.1.symm y ≠ x := by
      intro hh
      apply h
      rw [← hh, Equiv.apply_symm_apply]
    simp [atPoint, h, h']

theorem distinct_vertex_commute {b : Bool} {x y : ℕ} (h : x ≠ y) (a c : Alt b) :
    vertex b x a * vertex b y c = vertex b y c * vertex b x a := by
  apply Subtype.ext
  change pack b (atPoint x a) 1 * pack b (atPoint y c) 1 =
    pack b (atPoint y c) 1 * pack b (atPoint x a) 1
  simp only [pack_mul, mul_one, Equiv.Perm.one_apply]
  congr 1
  funext z
  by_cases hz : z = x
  · subst z
    simp [atPoint, h]
  · simp [atPoint, hz]

theorem trivial_center (b : Bool) (a : Alt b) (h : ∀ c : Alt b, c * a = a * c) :
    a = 1 := by
  have hm : a ∈ Subgroup.center (Alt b) := Subgroup.mem_center_iff.mpr h
  rw [alternatingGroup.center_eq_bot (by cases b <;> simp [radix])] at hm
  exact hm

theorem injective_or_trivial {A H : Type} [Group A] [IsSimpleGroup A] [Group H]
    (r : A →* H) : Function.Injective r ∨ ∀ a, r a = 1 := by
  rcases (inferInstance : r.ker.Normal).eq_bot_or_eq_top with h | h
  · exact Or.inl (r.ker_eq_bot_iff.mp h)
  · exact Or.inr fun a => r.mem_ker.mp (h.symm ▸ Subgroup.mem_top a)

-- If one bottom block survives, all do by transitivity and simplicity.
-- A kernel element must then fix every block label and centralize each block group.
theorem kills_vertex_of_not_injective {b : Bool} {H : Type} [Group H]
    (r : Tower b →* H) (hr : ¬ Function.Injective r) (x : ℕ) (a : Alt b) :
    r (vertex b x a) = 1 := by
  by_contra h
  have inj (y : ℕ) : Function.Injective (r.comp (vertex b y)) := by
    rcases injective_or_trivial (r.comp (vertex b y)) with hy | hy
    · exact hy
    · obtain ⟨t, ht⟩ := tower_transitive _ (!b) y x rfl
      have hc := congrArg r (conjugate_vertex
        (p := liftTower b t) (f := 1) (q := t) rfl y a)
      simp only [map_mul, map_inv, Pi.one_apply, one_mul, inv_one, mul_one, ht] at hc
      exact False.elim (h (hc.symm.trans (by simp [show r (vertex b y a) = 1 from hy a])))
  apply hr
  apply r.ker_eq_bot_iff.mp
  apply le_antisymm ?_ bot_le
  intro p hp
  rw [Subgroup.mem_bot]
  have hp1 : r p = 1 := r.mem_ker.mp hp
  obtain ⟨f, q, hrepr⟩ := repr p
  have hc (y : ℕ) (c : Alt b) :
      r (vertex b y c) = r (vertex b (q.1 y) (f y * c * (f y)⁻¹)) := by
    simpa [hp1] using congrArg r (conjugate_vertex hrepr y c)
  have hfix (y : ℕ) : q.1 y = y := by
    by_contra hne
    have hne' : y ≠ q.1 y := Ne.symm hne
    have hall (c : Alt b) : c = 1 := by
      apply trivial_center b
      intro d
      apply inj y
      change r (vertex b y (d * c)) = r (vertex b y (c * d))
      simp only [map_mul]
      rw [hc y c]
      simpa only [map_mul] using congrArg r (distinct_vertex_commute hne' d (f y * c * (f y)⁻¹))
    exact (exists_ne (1 : Alt b)).elim fun c hnc => hnc (hall c)
  have hf : f = 1 := by
    funext y
    apply trivial_center b
    intro c
    have heq : c = f y * c * (f y)⁻¹ := by
      apply inj y
      simpa [hfix y] using hc y c
    calc
      c * f y = (f y * c * (f y)⁻¹) * f y := congrArg (· * f y) heq
      _ = f y * c := by simp [mul_assoc]
  have hq : q.1 = 1 := Equiv.ext hfix
  apply Subtype.ext
  rw [hrepr, hf, hq, pack_one]
  rfl

theorem hom_ext {b : Bool} {H : Type} [Group H] {r s : Tower b →* H}
    (h : ∀ g : Generator b, r (generator g) = s (generator g)) : r = s := by
  ext p
  obtain ⟨p, hp⟩ := p
  induction hp using Subgroup.closure_induction with
  | mem p hp => obtain ⟨g, rfl⟩ := hp; exact h g
  | one => exact (map_one r).trans (map_one s).symm
  | mul p q hp hq ep eq =>
    change r (⟨p,hp⟩ * ⟨q,hq⟩) = s (⟨p,hp⟩ * ⟨q,hq⟩)
    rw [map_mul, map_mul, ep, eq]
  | inv p hp ep =>
    change r (⟨p,hp⟩ : Tower b)⁻¹ = s (⟨p,hp⟩ : Tower b)⁻¹
    rw [map_inv, map_inv, ep]

theorem factors {b : Bool} {H : Type} [Group H]
    (r : Tower b →* H) (hr : ¬ Function.Injective r) :
    r = (r.comp (liftTower b)).comp (dropTower b) := by
  apply hom_ext
  intro g
  cases g with
  | bottom b x a =>
    change r (vertex b x a) = r (liftTower b (dropTower b (vertex b x a)))
    simp [kills_vertex_of_not_injective r hr x a]
  | upper b g =>
    change r (liftTower b (generator g)) =
      r (liftTower b (dropTower b (liftTower b (generator g))))
    simp

-- Each generator has finite depth, so following one with nontrivial image
-- bounds the number of times a surjection can factor through a lower quotient.
theorem surj_target_of_generator {H : Type} [Group H] {b : Bool} (g : Generator b)
    (r : Tower b →* H) (hs : Function.Surjective r) (hg : r (generator g) ≠ 1) :
    Nonempty (Tower false ≃* H) ∨ Nonempty (Tower true ≃* H) := by
  induction g with
  | bottom b x a =>
    have hi : Function.Injective r := by
      by_contra hn
      exact hg (kills_vertex_of_not_injective r hn x a)
    cases b with
    | false => exact Or.inl ⟨MulEquiv.ofBijective r ⟨hi, hs⟩⟩
    | true => exact Or.inr ⟨MulEquiv.ofBijective r ⟨hi, hs⟩⟩
  | upper b g ih =>
    by_cases hi : Function.Injective r
    · cases b with
      | false => exact Or.inl ⟨MulEquiv.ofBijective r ⟨hi, hs⟩⟩
      | true => exact Or.inr ⟨MulEquiv.ofBijective r ⟨hi, hs⟩⟩
    · apply ih (r.comp (liftTower b)) _ hg
      intro y
      obtain ⟨p, hp⟩ := hs y
      exact ⟨dropTower b p, (DFunLike.congr_fun (factors r hi) p).symm.trans hp⟩

theorem surj_target {H : Type} [Group H] [Nontrivial H] {b : Bool}
    (r : Tower b →* H) (hs : Function.Surjective r) :
    Nonempty (Tower false ≃* H) ∨ Nonempty (Tower true ≃* H) := by
  classical
  by_cases h : ∃ g : Generator b, r (generator g) ≠ 1
  · obtain ⟨g, hg⟩ := h
    exact surj_target_of_generator g r hs hg
  · have he : r = 1 := hom_ext (by simpa using h)
    obtain ⟨y, hy⟩ := exists_ne (1 : H)
    obtain ⟨p, hp⟩ := hs y
    exact (hy (hp.symm.trans (DFunLike.congr_fun he p))).elim

def basePerm (b : Bool) : (ℕ → Alt b) →* Equiv.Perm ℕ where
  toFun f := pack b f 1
  map_one' := pack_one b
  map_mul' f g := by simp [pack_mul]; rfl

theorem exponent_of_bottom_kernel (p : Tower false) (hp : dropTower false p = 1) :
    p ^ 60 = 1 := by
  obtain ⟨f, q, he⟩ := repr p
  have hq : q = 1 := (drop_eq he).symm.trans hp
  subst q
  have hf : f ^ 60 = 1 := by
    funext n
    change f n ^ 60 = 1
    have hc : Nat.card (Alt false) = 60 := by
      change Nat.card (alternatingGroup (Fin 5)) = 60
      rw [nat_card_alternatingGroup]
      norm_num [Nat.factorial]
    rw [← hc]
    exact pow_card_eq_one'
  apply Subtype.ext
  change p.1 ^ 60 = 1
  rw [he]
  change (basePerm false f) ^ 60 = 1
  rw [← map_pow, hf, map_one]

theorem drop_not_inj (b : Bool) : ¬ Function.Injective (dropTower b) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : Alt b)
  apply ha (vertex_inj b 0 (h (by simp)))

-- A hypothetical isomorphism would send the order-seven generator
-- into the kernel of the quotient dropping the five-digit layer.
theorem towers_not_iso : IsEmpty (Tower true ≃* Tower false) := by
  refine ⟨fun e => ?_⟩
  let r := (dropTower false).comp e.toMonoidHom
  have hr : ¬ Function.Injective r := by
    intro hi
    apply drop_not_inj false
    intro p q hp
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    exact congrArg e (hi hp)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hd : 7 ∣ Nat.card (Alt true) := by
    change 7 ∣ Nat.card (alternatingGroup (Fin 7))
    rw [nat_card_alternatingGroup]
    norm_num [Nat.factorial]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 7 hd
  have hp := exponent_of_bottom_kernel (e (vertex true 0 a))
    (kills_vertex_of_not_injective r hr 0 a)
  have hv : (vertex true 0 a) ^ 60 = 1 := e.injective (by simpa using hp)
  have hpow : a ^ 60 = 1 := vertex_inj true 0 (by simpa using hv)
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [ha] at hdiv
  norm_num at hdiv

instance (b : Bool) : Nontrivial (Tower b) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : Alt b)
  exact ⟨vertex b 0 a, vertex b 0 1, fun h => ha (vertex_inj b 0 h)⟩

end OMA.Mo282297

open OMA.S_mo_282297 OMA.Mo282297

theorem OMA.solution : type_of% @OMA.S_mo_282297.main := by
  refine ⟨Tower false, inferInstance, ⟨Tower true, inferInstance, ?_⟩, ?_⟩
  · refine ⟨⟨liftTower false, dropTower false, ?_⟩, inferInstance, towers_not_iso⟩
    exact MonoidHom.ext (drop_lift false)
  · intro H hH h
    let := h.2.1
    obtain ⟨i, r, hir⟩ := h.1
    have hs : Function.Surjective r := fun y => ⟨i y, DFunLike.congr_fun hir y⟩
    rcases surj_target r hs with hIso | hIso
    · obtain ⟨e⟩ := hIso
      refine ⟨e.toMonoidHom, e.symm.toMonoidHom, ?_⟩
      apply MonoidHom.ext
      intro p
      exact e.symm_apply_apply p
    · obtain ⟨e⟩ := hIso
      refine ⟨e.toMonoidHom.comp (liftTower true),
        (dropTower true).comp e.symm.toMonoidHom, ?_⟩
      apply MonoidHom.ext
      intro p
      change dropTower true (e.symm (e (liftTower true p))) = p
      rw [e.symm_apply_apply, drop_lift]
