import OMAStatements.S_mo_415917

/-!
# Proof for MathOverflow 415917

We take `G = DihedralGroup 0 × DihedralGroup 0` (the direct product of two copies of the infinite
dihedral group) and `i (x, y) = (f y, x)`, where `f : DihedralGroup 0 →* DihedralGroup 0` multiplies
every integer rotation/reflection index by `3`.

* `G` is finitely presented: it is isomorphic to the `PresentedGroup` on four involutory generators
  `a₁, b₁, a₂, b₂` where `{a₁, b₁}` commutes with `{a₂, b₂}` (8 relations total).
* `i` is injective since `f` is injective.
* The image `G₁ = i(G) = f(D) × D` is the preimage of the order-2 subgroup `{r 0, sr 0}` under the
  surjection `(x, y) ↦ mod3 x : G →* DihedralGroup 3`, so `G₁.index = 3` (finite index `> 1`).
* The witness `w = (sr 0, 1)` belongs to `H₂ = Core_{G₁}(G₂)`: for any `g = i (x, y) = (f y, x)` in
  `G₁`, we have `g * w * g⁻¹ = (f (y * sr 0 * y⁻¹), 1) = i (i (y * sr 0 * y⁻¹, 1)) ∈ G₂`.
* However `w ∉ H₁ = Core_G(G₁)`, because `(r 1, 1) * w * (r 1, 1)⁻¹ = (sr (-2), 1) ∉ G₁`.
-/

namespace OMA.P_mo_415917

/-- The infinite dihedral group `D_∞`. -/
abbrev D : Type := DihedralGroup 0

/-- The direct product `D_∞ × D_∞`. -/
abbrev G : Type := D × D

/-- View an element of `ZMod 0` with syntactic type `ℤ`. -/
def toInt (i : ZMod 0) : ℤ := i

lemma toInt_zero : toInt 0 = 0 := rfl
lemma toInt_one : toInt 1 = 1 := rfl
lemma toInt_add (i j : ZMod 0) : toInt (i + j) = toInt i + toInt j := rfl
lemma toInt_sub (i j : ZMod 0) : toInt (i - j) = toInt i - toInt j := rfl
lemma toInt_inj {i j : ZMod 0} (h : toInt i = toInt j) : i = j := h

/-- The 8 defining relations for `D_∞ × D_∞` on the 4 generators `Bool × Bool`:
`(false, false) = a₁`, `(false, true) = b₁`, `(true, false) = a₂`, `(true, true) = b₂`. -/
def relsFinset : Finset (FreeGroup (Bool × Bool)) :=
  { FreeGroup.of (false, false) * FreeGroup.of (false, false),
    FreeGroup.of (false, true) * FreeGroup.of (false, true),
    FreeGroup.of (true, false) * FreeGroup.of (true, false),
    FreeGroup.of (true, true) * FreeGroup.of (true, true),
    FreeGroup.of (false, false) * FreeGroup.of (true, false) *
      (FreeGroup.of (false, false))⁻¹ * (FreeGroup.of (true, false))⁻¹,
    FreeGroup.of (false, false) * FreeGroup.of (true, true) *
      (FreeGroup.of (false, false))⁻¹ * (FreeGroup.of (true, true))⁻¹,
    FreeGroup.of (false, true) * FreeGroup.of (true, false) *
      (FreeGroup.of (false, true))⁻¹ * (FreeGroup.of (true, false))⁻¹,
    FreeGroup.of (false, true) * FreeGroup.of (true, true) *
      (FreeGroup.of (false, true))⁻¹ * (FreeGroup.of (true, true))⁻¹ }

/-- The relation set as a `Set`. -/
abbrev rels : Set (FreeGroup (Bool × Bool)) := (relsFinset : Set (FreeGroup (Bool × Bool)))

/-- The finitely presented group model for `D_∞ × D_∞`. -/
abbrev P : Type := PresentedGroup rels

def a₁ : P := PresentedGroup.of (false, false)
def b₁ : P := PresentedGroup.of (false, true)
def a₂ : P := PresentedGroup.of (true, false)
def b₂ : P := PresentedGroup.of (true, true)

lemma a₁_mul_a₁ : a₁ * a₁ = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, false) * FreeGroup.of (false, false))
    (by simp [rels, relsFinset])
  simpa [a₁, PresentedGroup.of] using h

lemma b₁_mul_b₁ : b₁ * b₁ = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, true) * FreeGroup.of (false, true))
    (by simp [rels, relsFinset])
  simpa [b₁, PresentedGroup.of] using h

lemma a₂_mul_a₂ : a₂ * a₂ = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (true, false) * FreeGroup.of (true, false))
    (by simp [rels, relsFinset])
  simpa [a₂, PresentedGroup.of] using h

lemma b₂_mul_b₂ : b₂ * b₂ = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (true, true) * FreeGroup.of (true, true))
    (by simp [rels, relsFinset])
  simpa [b₂, PresentedGroup.of] using h

lemma commute_of_commutator_eq_one {H : Type*} [Group H] {x y : H}
    (h : x * y * x⁻¹ * y⁻¹ = 1) : Commute x y := by
  have h1 : x * y * x⁻¹ = y := eq_of_mul_inv_eq_one h
  exact mul_inv_eq_iff_eq_mul.mp h1

lemma comm_a₁_a₂ : Commute a₁ a₂ := by
  apply commute_of_commutator_eq_one
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, false) * FreeGroup.of (true, false) *
      (FreeGroup.of (false, false))⁻¹ * (FreeGroup.of (true, false))⁻¹)
    (by simp [rels, relsFinset])
  simpa [a₁, a₂, PresentedGroup.of] using h

lemma comm_a₁_b₂ : Commute a₁ b₂ := by
  apply commute_of_commutator_eq_one
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, false) * FreeGroup.of (true, true) *
      (FreeGroup.of (false, false))⁻¹ * (FreeGroup.of (true, true))⁻¹)
    (by simp [rels, relsFinset])
  simpa [a₁, b₂, PresentedGroup.of] using h

lemma comm_b₁_a₂ : Commute b₁ a₂ := by
  apply commute_of_commutator_eq_one
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, true) * FreeGroup.of (true, false) *
      (FreeGroup.of (false, true))⁻¹ * (FreeGroup.of (true, false))⁻¹)
    (by simp [rels, relsFinset])
  simpa [b₁, a₂, PresentedGroup.of] using h

lemma comm_b₁_b₂ : Commute b₁ b₂ := by
  apply commute_of_commutator_eq_one
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of (false, true) * FreeGroup.of (true, true) *
      (FreeGroup.of (false, true))⁻¹ * (FreeGroup.of (true, true))⁻¹)
    (by simp [rels, relsFinset])
  simpa [b₁, b₂, PresentedGroup.of] using h

lemma involution_zpow_mul {H : Type*} [Group H] (a b : H) (ha : a * a = 1) (hb : b * b = 1)
    (i : ℤ) : (a * b) ^ i * a = a * (a * b) ^ (-i) := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hsemi : SemiconjBy a (a * b)⁻¹ (a * b) := by
    show a * (a * b)⁻¹ = a * b * a
    rw [mul_inv_rev, ha_inv, hb_inv, mul_assoc]
  have hz := (hsemi.zpow_right i).symm
  rw [inv_zpow, ← zpow_neg] at hz
  exact hz

/-- Homomorphism from `DihedralGroup 0` to any group with two involutions `a` and `b`. -/
def dihedralHom {H : Type*} [Group H] (a b : H) (ha : a * a = 1) (hb : b * b = 1) : D →* H where
  toFun
    | .r i => (a * b) ^ toInt i
    | .sr i => a * (a * b) ^ toInt i
  map_one' := by
    change (a * b) ^ toInt 0 = 1
    rw [toInt_zero, zpow_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · change (a * b) ^ toInt (i + j) = (a * b) ^ toInt i * (a * b) ^ toInt j
      rw [toInt_add, zpow_add]
    · change a * (a * b) ^ toInt (j - i) = (a * b) ^ toInt i * (a * (a * b) ^ toInt j)
      rw [toInt_sub, ← mul_assoc, involution_zpow_mul a b ha hb (toInt i), mul_assoc, ← zpow_add,
        neg_add_eq_sub]
    · change a * (a * b) ^ toInt (i + j) = a * (a * b) ^ toInt i * (a * b) ^ toInt j
      rw [toInt_add, mul_assoc, ← zpow_add]
    · change (a * b) ^ toInt (j - i) = a * (a * b) ^ toInt i * (a * (a * b) ^ toInt j)
      rw [toInt_sub, mul_assoc, ← mul_assoc ((a * b) ^ toInt i) a,
        involution_zpow_mul a b ha hb (toInt i), mul_assoc a ((a * b) ^ (-toInt i)),
        ← mul_assoc a a, ha, one_mul, ← zpow_add, neg_add_eq_sub]

def ψ₁ : D →* P := dihedralHom a₁ b₁ a₁_mul_a₁ b₁_mul_b₁
def ψ₂ : D →* P := dihedralHom a₂ b₂ a₂_mul_a₂ b₂_mul_b₂

lemma comm_ψ₁_ψ₂ (x y : D) : Commute (ψ₁ x) (ψ₂ y) := by
  have h1 : Commute (a₁ * b₁) a₂ := comm_a₁_a₂.mul_left comm_b₁_a₂
  have h2 : Commute (a₁ * b₁) b₂ := comm_a₁_b₂.mul_left comm_b₁_b₂
  have h3 : Commute a₁ (a₂ * b₂) := comm_a₁_a₂.mul_right comm_a₁_b₂
  have h4 : Commute (a₁ * b₁) (a₂ * b₂) := h1.mul_right h2
  rcases x with i | i <;> rcases y with j | j
  · exact (h4.zpow_left (toInt i)).zpow_right (toInt j)
  · exact (h1.zpow_left (toInt i)).mul_right ((h4.zpow_left (toInt i)).zpow_right (toInt j))
  · exact (h3.zpow_right (toInt j)).mul_left ((h4.zpow_left (toInt i)).zpow_right (toInt j))
  · exact (comm_a₁_a₂.mul_right (h3.zpow_right (toInt j))).mul_left
      ((h1.zpow_left (toInt i)).mul_right ((h4.zpow_left (toInt i)).zpow_right (toInt j)))

def ψ : G →* P where
  toFun p := ψ₁ p.1 * ψ₂ p.2
  map_one' := by simp
  map_mul' p q := by
    change ψ₁ (p.1 * q.1) * ψ₂ (p.2 * q.2) = (ψ₁ p.1 * ψ₂ p.2) * (ψ₁ q.1 * ψ₂ q.2)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (ψ₁ q.1), (comm_ψ₁_ψ₂ q.1 p.2).eq,
      mul_assoc, ← mul_assoc (ψ₁ p.1)]

def genToG : Bool × Bool → G
  | (false, false) => (.sr 0, 1)
  | (false, true) => (.sr 1, 1)
  | (true, false) => (1, .sr 0)
  | (true, true) => (1, .sr 1)

lemma genToG_rels : ∀ r ∈ rels, FreeGroup.lift genToG r = 1 := by
  intro r hr
  simp only [rels, relsFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [genToG]

def φ : P →* G := PresentedGroup.toGroup genToG_rels

lemma ψ_comp_φ : ψ.comp φ = MonoidHom.id P := by
  apply PresentedGroup.ext
  rintro ⟨_ | _, _ | _⟩
  · change ψ₁ (.sr 0) * ψ₂ 1 = a₁
    rw [map_one, mul_one]
    change a₁ * (a₁ * b₁) ^ toInt 0 = a₁
    rw [toInt_zero, zpow_zero, mul_one]
  · change ψ₁ (.sr 1) * ψ₂ 1 = b₁
    rw [map_one, mul_one]
    change a₁ * (a₁ * b₁) ^ toInt 1 = b₁
    rw [toInt_one, zpow_one, ← mul_assoc, a₁_mul_a₁, one_mul]
  · change ψ₁ 1 * ψ₂ (.sr 0) = a₂
    rw [map_one, one_mul]
    change a₂ * (a₂ * b₂) ^ toInt 0 = a₂
    rw [toInt_zero, zpow_zero, mul_one]
  · change ψ₁ 1 * ψ₂ (.sr 1) = b₂
    rw [map_one, one_mul]
    change a₂ * (a₂ * b₂) ^ toInt 1 = b₂
    rw [toInt_one, zpow_one, ← mul_assoc, a₂_mul_a₂, one_mul]

lemma fst_zpow (p : G) (n : ℤ) : (p ^ n).1 = p.1 ^ n :=
  (MonoidHom.fst D D).map_zpow p n

lemma snd_zpow (p : G) (n : ℤ) : (p ^ n).2 = p.2 ^ n :=
  (MonoidHom.snd D D).map_zpow p n

lemma φ_comp_ψ : φ.comp ψ = MonoidHom.id G := by
  have h₁ : φ (a₁ * b₁) = (.r 1, 1) := by simp [φ, a₁, b₁, genToG]
  have h₂ : φ (a₂ * b₂) = (1, .r 1) := by simp [φ, a₂, b₂, genToG]
  have ha₁ : φ a₁ = (.sr 0, 1) := by simp [φ, a₁, genToG]
  have ha₂ : φ a₂ = (1, .sr 0) := by simp [φ, a₂, genToG]
  ext ⟨x, y⟩
  · change (φ (ψ₁ x * ψ₂ y)).1 = x
    rw [map_mul, Prod.fst_mul]
    have hy : (φ (ψ₂ y)).1 = 1 := by
      rcases y with j | j
      · change (φ ((a₂ * b₂) ^ toInt j)).1 = 1
        rw [map_zpow, h₂, fst_zpow, one_zpow]
      · change (φ (a₂ * (a₂ * b₂) ^ toInt j)).1 = 1
        rw [map_mul, map_zpow, ha₂, h₂, Prod.fst_mul, fst_zpow, one_zpow, mul_one]
    rw [hy, mul_one]
    rcases x with i | i
    · change (φ ((a₁ * b₁) ^ toInt i)).1 = .r i
      rw [map_zpow, h₁, fst_zpow, DihedralGroup.r_one_zpow]
      rfl
    · change (φ (a₁ * (a₁ * b₁) ^ toInt i)).1 = .sr i
      rw [map_mul, map_zpow, ha₁, h₁, Prod.fst_mul, fst_zpow, DihedralGroup.r_one_zpow]
      change DihedralGroup.sr (0 + i) = DihedralGroup.sr i
      rw [zero_add]
  · change (φ (ψ₁ x * ψ₂ y)).2 = y
    rw [map_mul, Prod.snd_mul]
    have hx : (φ (ψ₁ x)).2 = 1 := by
      rcases x with i | i
      · change (φ ((a₁ * b₁) ^ toInt i)).2 = 1
        rw [map_zpow, h₁, snd_zpow, one_zpow]
      · change (φ (a₁ * (a₁ * b₁) ^ toInt i)).2 = 1
        rw [map_mul, map_zpow, ha₁, h₁, Prod.snd_mul, snd_zpow, one_zpow, mul_one]
    rw [hx, one_mul]
    rcases y with j | j
    · change (φ ((a₂ * b₂) ^ toInt j)).2 = .r j
      rw [map_zpow, h₂, snd_zpow, DihedralGroup.r_one_zpow]
      rfl
    · change (φ (a₂ * (a₂ * b₂) ^ toInt j)).2 = .sr j
      rw [map_mul, map_zpow, ha₂, h₂, Prod.snd_mul, snd_zpow, DihedralGroup.r_one_zpow]
      change DihedralGroup.sr (0 + j) = DihedralGroup.sr j
      rw [zero_add]

def equivPG : P ≃* G := MonoidHom.toMulEquiv φ ψ ψ_comp_φ φ_comp_ψ

lemma isFinitelyPresented_G : Group.IsFinitelyPresented G :=
  Group.IsFinitelyPresented.equiv equivPG

/-- Tripling the rotation/reflection index on `DihedralGroup 0`. -/
def tripleD : D →* D where
  toFun
    | .r j => .r (3 * j)
    | .sr j => .sr (3 * j)
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · change DihedralGroup.r (3 * (i + j)) = DihedralGroup.r (3 * i + 3 * j)
      rw [mul_add]
    · change DihedralGroup.sr (3 * (j - i)) = DihedralGroup.sr (3 * j - 3 * i)
      rw [mul_sub]
    · change DihedralGroup.sr (3 * (i + j)) = DihedralGroup.sr (3 * i + 3 * j)
      rw [mul_add]
    · change DihedralGroup.r (3 * (j - i)) = DihedralGroup.r (3 * j - 3 * i)
      rw [mul_sub]

@[simp] lemma tripleD_r (j : ZMod 0) : tripleD (.r j) = .r (3 * j) := rfl
@[simp] lemma tripleD_sr (j : ZMod 0) : tripleD (.sr j) = .sr (3 * j) := rfl

lemma tripleD_injective : Function.Injective tripleD := by
  rintro (a | a) (b | b) h
  · rw [tripleD_r, tripleD_r, DihedralGroup.r.injEq] at h
    have h' : 3 * toInt a = 3 * toInt b := h
    exact congrArg DihedralGroup.r (toInt_inj (by omega))
  · rw [tripleD_r, tripleD_sr] at h
    cases h
  · rw [tripleD_sr, tripleD_r] at h
    cases h
  · rw [tripleD_sr, tripleD_sr, DihedralGroup.sr.injEq] at h
    have h' : 3 * toInt a = 3 * toInt b := h
    exact congrArg DihedralGroup.sr (toInt_inj (by omega))

/-- The self-embedding `i (x, y) = (tripleD y, x)` of `D_∞ × D_∞`. -/
def emb : G →* G where
  toFun p := (tripleD p.2, p.1)
  map_one' := by simp
  map_mul' p q := by simp

@[simp] lemma emb_apply (p : G) : emb p = (tripleD p.2, p.1) := rfl

lemma emb_injective : Function.Injective emb := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [emb_apply, Prod.mk.injEq] at h
  exact Prod.ext h.2 (tripleD_injective h.1)

/-- Reduction modulo `3` from `DihedralGroup 0` to `DihedralGroup 3`. -/
def mod3 : D →* DihedralGroup 3 where
  toFun
    | .r j => .r (toInt j : ZMod 3)
    | .sr j => .sr (toInt j : ZMod 3)
  map_one' := by
    change DihedralGroup.r ((toInt 0 : ℤ) : ZMod 3) = DihedralGroup.r 0
    rw [toInt_zero, Int.cast_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · change DihedralGroup.r ((toInt (i + j) : ℤ) : ZMod 3) =
        DihedralGroup.r ((toInt i : ZMod 3) + (toInt j : ZMod 3))
      rw [toInt_add, Int.cast_add]
    · change DihedralGroup.sr ((toInt (j - i) : ℤ) : ZMod 3) =
        DihedralGroup.sr ((toInt j : ZMod 3) - (toInt i : ZMod 3))
      rw [toInt_sub, Int.cast_sub]
    · change DihedralGroup.sr ((toInt (i + j) : ℤ) : ZMod 3) =
        DihedralGroup.sr ((toInt i : ZMod 3) + (toInt j : ZMod 3))
      rw [toInt_add, Int.cast_add]
    · change DihedralGroup.r ((toInt (j - i) : ℤ) : ZMod 3) =
        DihedralGroup.r ((toInt j : ZMod 3) - (toInt i : ZMod 3))
      rw [toInt_sub, Int.cast_sub]

@[simp] lemma mod3_r (j : ZMod 0) : mod3 (.r j) = .r (toInt j : ZMod 3) := rfl
@[simp] lemma mod3_sr (j : ZMod 0) : mod3 (.sr j) = .sr (toInt j : ZMod 3) := rfl

def proj3 : G →* DihedralGroup 3 := mod3.comp (MonoidHom.fst D D)

@[simp] lemma proj3_apply (p : G) : proj3 p = mod3 p.1 := rfl

lemma proj3_surjective : Function.Surjective proj3 := by
  rintro (k | k)
  · refine ⟨(.r (k.val : ℤ), 1), ?_⟩
    change DihedralGroup.r ((k.val : ℤ) : ZMod 3) = DihedralGroup.r k
    simp
  · refine ⟨(.sr (k.val : ℤ), 1), ?_⟩
    change DihedralGroup.sr ((k.val : ℤ) : ZMod 3) = DihedralGroup.sr k
    simp

/-- The subgroup `{r 0, sr 0}` of order `2` in `DihedralGroup 3`. -/
def K : Subgroup (DihedralGroup 3) where
  carrier := {x | x = .r 0 ∨ x = .sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

lemma mem_K_iff (x : DihedralGroup 3) : x ∈ K ↔ x = .r 0 ∨ x = .sr 0 := Iff.rfl

lemma card_K : Nat.card K = 2 := by
  let e : K ≃ Bool :=
    { toFun := fun ⟨x, _⟩ => if x = .r 0 then false else true
      invFun := fun b => if b then ⟨.sr 0, Or.inr rfl⟩ else ⟨.r 0, Or.inl rfl⟩
      left_inv := by
        rintro ⟨x, hx | hx⟩
        · subst hx; simp
        · subst hx; simp [-DihedralGroup.r_zero]
      right_inv := by
        rintro (_ | _) <;> simp [-DihedralGroup.r_zero] }
  rw [Nat.card_congr e]
  simp

lemma index_K : K.index = 3 := by
  have h := K.card_mul_index
  rw [card_K, DihedralGroup.nat_card] at h
  omega

lemma range_emb_eq_comap_K : emb.range = K.comap proj3 := by
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := rfl
  ext ⟨x, y⟩
  simp only [MonoidHom.mem_range, Subgroup.mem_comap, proj3_apply, mem_K_iff]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    simp only [emb_apply, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases b with j | j
    · left
      rw [tripleD_r, mod3_r]
      change DihedralGroup.r ((3 * toInt j : ℤ) : ZMod 3) = DihedralGroup.r 0
      rw [Int.cast_mul, h3, zero_mul]
    · right
      rw [tripleD_sr, mod3_sr]
      change DihedralGroup.sr ((3 * toInt j : ℤ) : ZMod 3) = DihedralGroup.sr 0
      rw [Int.cast_mul, h3, zero_mul]
  · intro hx
    rcases x with j | j
    · rw [mod3_r] at hx
      simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false] at hx
      have hdvd : (3 : ℤ) ∣ toInt j := (ZMod.intCast_zmod_eq_zero_iff_dvd (toInt j) 3).mp hx
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(y, .r k), ?_⟩
      simp only [emb_apply, Prod.mk.injEq, and_true]
      exact congrArg DihedralGroup.r (toInt_inj hk.symm)
    · rw [mod3_sr] at hx
      simp only [DihedralGroup.sr.injEq, reduceCtorEq, false_or] at hx
      have hdvd : (3 : ℤ) ∣ toInt j := (ZMod.intCast_zmod_eq_zero_iff_dvd (toInt j) 3).mp hx
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(y, .sr k), ?_⟩
      simp only [emb_apply, Prod.mk.injEq, and_true]
      exact congrArg DihedralGroup.sr (toInt_inj hk.symm)

lemma index_range_emb : emb.range.index = 3 := by
  rw [range_emb_eq_comap_K, Subgroup.index_comap_of_surjective K proj3_surjective, index_K]

lemma finiteIndex_range_emb : emb.range.FiniteIndex :=
  ⟨by rw [index_range_emb]; omega⟩

/-- Witness element `(sr 0, 1) ∈ H₂ \ H₁`. -/
def witness : G := (.sr 0, 1)

lemma witness_mem_G₁ : witness ∈ emb.range :=
  ⟨(1, .sr 0), by simp [witness]⟩

lemma witness_mem_H₂ :
    witness ∈ ((emb.comp emb).range.subgroupOf emb.range).normalCore.map emb.range.subtype := by
  refine ⟨⟨witness, witness_mem_G₁⟩, ?_, rfl⟩
  intro g
  rcases g.2 with ⟨⟨x, y⟩, hxy⟩
  change (g : G) * witness * (g : G)⁻¹ ∈ (emb.comp emb).range
  rw [← hxy]
  refine ⟨(y * .sr 0 * y⁻¹, 1), ?_⟩
  have hsr : tripleD (.sr 0) = .sr 0 := by simp
  simp only [MonoidHom.comp_apply, emb_apply, witness, Prod.mk_mul_mk, Prod.inv_mk, map_one,
    map_mul, map_inv, hsr, mul_one, mul_inv_cancel]

lemma witness_notMem_H₁ : witness ∉ emb.range.normalCore := by
  intro hw
  have hconj : (.r 1, 1) * witness * ((.r 1, 1) : G)⁻¹ ∈ emb.range := hw (.r 1, 1)
  rcases hconj with ⟨⟨x, y⟩, hxy⟩
  simp only [emb_apply, witness, Prod.mk_mul_mk, Prod.inv_mk, Prod.mk.injEq] at hxy
  have h1 : tripleD y = .sr (-1 + -1) := by
    simpa using hxy.1
  rcases y with k | k
  · rw [tripleD_r] at h1
    cases h1
  · rw [tripleD_sr, DihedralGroup.sr.injEq] at h1
    have h2 : 3 * toInt k = -1 + -1 := h1
    omega

end OMA.P_mo_415917

theorem OMA.solution : type_of% @OMA.S_mo_415917.main := by
  refine ⟨OMA.P_mo_415917.G, inferInstance, OMA.P_mo_415917.isFinitelyPresented_G,
    OMA.P_mo_415917.emb, OMA.P_mo_415917.emb_injective, OMA.P_mo_415917.finiteIndex_range_emb,
    ?_, ?_⟩
  · rw [OMA.P_mo_415917.index_range_emb]
    omega
  · dsimp only
    intro hle
    exact OMA.P_mo_415917.witness_notMem_H₁ (hle OMA.P_mo_415917.witness_mem_H₂)
