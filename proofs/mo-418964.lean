import OMAStatements.S_mo_418964

open Matrix OMA.S_mo_418964

namespace OMA.P_mo_418964


abbrev SL2 := SpecialLinearGroup (Fin 2) ℤ

/-- Entries. -/
def e (X : SL2) (i j : Fin 2) : ℤ := X.1 i j

theorem e_mul (X Y : SL2) (i j : Fin 2) :
    e (X * Y) i j = e X i 0 * e Y 0 j + e X i 1 * e Y 1 j := by
  simp only [e]
  show (X.1 * Y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem e_inv (X : SL2) :
    e X⁻¹ 0 0 = e X 1 1 ∧ e X⁻¹ 1 1 = e X 0 0 ∧ e X⁻¹ 0 1 = -e X 0 1 ∧ e X⁻¹ 1 0 = -e X 1 0 := by
  simp only [e]
  rw [show (X⁻¹).1 = adjugate X.1 from rfl, Matrix.adjugate_fin_two]
  simp

theorem e_one : e 1 0 0 = 1 ∧ e 1 1 1 = 1 ∧ e 1 0 1 = 0 ∧ e 1 1 0 = 0 := by
  simp [e]

theorem e_det (X : SL2) : e X 0 0 * e X 1 1 - e X 0 1 * e X 1 0 = 1 := by
  have := X.2
  rw [Matrix.det_fin_two] at this
  simpa [e] using this

theorem e_ext {X Y : SL2} (h00 : e X 0 0 = e Y 0 0) (h01 : e X 0 1 = e Y 0 1)
    (h10 : e X 1 0 = e Y 1 0) (h11 : e X 1 1 = e Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem mem_sanov {X : SL2} : X ∈ sanov ↔ ∃ a b c d : ℤ,
    e X 0 0 = 4 * a + 1 ∧ e X 1 1 = 4 * d + 1 ∧ e X 0 1 = 2 * b ∧ e X 1 0 = 2 * c := by
  change (e X 0 0 % 4 = 1 ∧ e X 1 1 % 4 = 1 ∧ e X 0 1 % 2 = 0 ∧ e X 1 0 % 2 = 0) ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨e X 0 0 / 4, e X 0 1 / 2, e X 1 0 / 2, e X 1 1 / 4, by omega, by omega, by omega,
      by omega⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    omega

/-- The Sanov subgroup. -/
def G : Subgroup SL2 where
  carrier := sanov
  mul_mem' := by
    intro X Y hX hY
    obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := mem_sanov.1 hX
    obtain ⟨a', b', c', d', h1', h2', h3', h4'⟩ := mem_sanov.1 hY
    refine mem_sanov.2 ⟨4 * a * a' + a + a' + b * c', 4 * a * b' + b' + 4 * b * d' + b,
      4 * c * a' + c + 4 * d * c' + c', c * b' + 4 * d * d' + d + d', ?_, ?_, ?_, ?_⟩ <;>
    · simp only [e_mul, h1, h2, h3, h4, h1', h2', h3', h4']; ring
  one_mem' := by
    obtain ⟨h1, h2, h3, h4⟩ := e_one
    exact mem_sanov.2 ⟨0, 0, 0, 0, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring,
      by rw [h4]; ring⟩
  inv_mem' := by
    intro X hX
    obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := mem_sanov.1 hX
    obtain ⟨i1, i2, i3, i4⟩ := e_inv X
    exact mem_sanov.2 ⟨d, -b, -c, a, by rw [i1, h2], by rw [i2, h1], by rw [i3, h3]; ring,
      by rw [i4, h4]; ring⟩

theorem e_A : e A 0 0 = 1 ∧ e A 1 1 = 1 ∧ e A 0 1 = 2 ∧ e A 1 0 = 0 := by
  simp [e, A]

theorem e_B : e B 0 0 = 1 ∧ e B 1 1 = 1 ∧ e B 0 1 = 0 ∧ e B 1 0 = 2 := by
  simp [e, B]

theorem A_mem : A ∈ G := by
  obtain ⟨h1, h2, h3, h4⟩ := e_A
  exact mem_sanov.2 ⟨0, 1, 0, 0, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring,
    by rw [h4]; ring⟩

theorem B_mem : B ∈ G := by
  obtain ⟨h1, h2, h3, h4⟩ := e_B
  exact mem_sanov.2 ⟨0, 0, 1, 0, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring,
    by rw [h4]; ring⟩

theorem wordMap_of0 : wordMap (FreeGroup.of 0) = A := by simp [wordMap]
theorem wordMap_of1 : wordMap (FreeGroup.of 1) = B := by simp [wordMap]

theorem A_range : A ∈ wordMap.range := ⟨FreeGroup.of 0, wordMap_of0⟩
theorem B_range : B ∈ wordMap.range := ⟨FreeGroup.of 1, wordMap_of1⟩

theorem range_le (w : FreeGroup (Fin 2)) : wordMap w ∈ G := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rw [map_one]; exact G.one_mem
  · intro i
    fin_cases i
    · exact (show wordMap (FreeGroup.of 0) = A from wordMap_of0) ▸ A_mem
    · exact (show wordMap (FreeGroup.of 1) = B from wordMap_of1) ▸ B_mem
  · intro x hx
    rw [map_inv]; exact G.inv_mem hx
  · intro x y hx hy
    rw [map_mul]; exact G.mul_mem hx hy

theorem e_A_zpow (k : ℤ) :
    e (A ^ k) 0 0 = 1 ∧ e (A ^ k) 1 1 = 1 ∧ e (A ^ k) 0 1 = 2 * k ∧ e (A ^ k) 1 0 = 0 := by
  induction k using Int.induction_on with
  | zero => simpa using e_one
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨a1, a2, a3, a4⟩ := e_A
    rw [_root_.zpow_add_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e_mul] <;> simp only [h1, h2, h3, h4, a1, a2, a3, a4] <;> ring
  | pred k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨i1, i2, i3, i4⟩ := e_inv A
    obtain ⟨a1, a2, a3, a4⟩ := e_A
    rw [_root_.zpow_sub_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e_mul] <;> simp only [h1, h2, h3, h4, i1, i2, i3, i4, a1, a2,
      a3, a4] <;> ring

theorem e_Ainv : e A⁻¹ 0 0 = 1 ∧ e A⁻¹ 1 1 = 1 ∧ e A⁻¹ 0 1 = -2 ∧ e A⁻¹ 1 0 = 0 := by
  obtain ⟨i1, i2, i3, i4⟩ := e_inv A
  obtain ⟨a1, a2, a3, a4⟩ := e_A
  rw [i1, i2, i3, i4, a1, a2, a3, a4]; norm_num

theorem e_Binv : e B⁻¹ 0 0 = 1 ∧ e B⁻¹ 1 1 = 1 ∧ e B⁻¹ 0 1 = 0 ∧ e B⁻¹ 1 0 = -2 := by
  obtain ⟨i1, i2, i3, i4⟩ := e_inv B
  obtain ⟨a1, a2, a3, a4⟩ := e_B
  rw [i1, i2, i3, i4, a1, a2, a3, a4]; norm_num

/-- The descent: every Sanov matrix is a word in `A` and `B`. -/
theorem descent : ∀ n : ℕ, ∀ X : SL2, X ∈ G →
    (e X 0 0).natAbs + (e X 1 0).natAbs = n → X ∈ wordMap.range := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hn
    obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := mem_sanov.1 hX
    have hdet := e_det X
    by_cases hq : e X 1 0 = 0
    · -- `X` is upper unitriangular, a power of `A`
      have hp : e X 0 0 * e X 1 1 = 1 := by rw [hq] at hdet; linarith
      have hp1 : e X 0 0 = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
        · exact h
        · omega
      have hd1 : e X 1 1 = 1 := by rw [hp1, one_mul] at hp; exact hp
      have hXA : X = A ^ b := by
        obtain ⟨z1, z2, z3, z4⟩ := e_A_zpow b
        exact e_ext (by rw [hp1, z1]) (by rw [h3, z3]) (by rw [hq, z4]) (by rw [hd1, z2])
      rw [hXA]
      exact Subgroup.zpow_mem _ A_range b
    · have hp0 : e X 0 0 ≠ 0 := by omega
      rcases lt_or_gt_of_ne (show (e X 0 0).natAbs ≠ (e X 1 0).natAbs by omega) with hlt | hgt
      · -- `|p| < |q|`: use `B` or `B⁻¹`
        by_cases hs : (0 < e X 0 0 ∧ 0 < e X 1 0) ∨ (e X 0 0 < 0 ∧ e X 1 0 < 0)
        · -- same sign: multiply by `B⁻¹`
          set Y := B⁻¹ * X with hY
          obtain ⟨b1, b2, b3, b4⟩ := e_Binv
          have y00 : e Y 0 0 = e X 0 0 := by rw [hY, e_mul, b1, b3]; ring
          have y10 : e Y 1 0 = e X 1 0 - 2 * e X 0 0 := by rw [hY, e_mul, b4, b2]; ring
          have hYG : Y ∈ G := G.mul_mem (G.inv_mem B_mem) hX
          have hlt' : (e Y 0 0).natAbs + (e Y 1 0).natAbs < n := by rw [y00, y10]; omega
          have := ih _ hlt' Y hYG rfl
          have hXY : X = B * Y := by rw [hY, mul_inv_cancel_left]
          rw [hXY]; exact Subgroup.mul_mem _ B_range this
        · -- opposite signs: multiply by `B`
          set Y := B * X with hY
          obtain ⟨b1, b2, b3, b4⟩ := e_B
          have y00 : e Y 0 0 = e X 0 0 := by rw [hY, e_mul, b1, b3]; ring
          have y10 : e Y 1 0 = e X 1 0 + 2 * e X 0 0 := by rw [hY, e_mul, b4, b2]; ring
          have hYG : Y ∈ G := G.mul_mem B_mem hX
          have hlt' : (e Y 0 0).natAbs + (e Y 1 0).natAbs < n := by rw [y00, y10]; omega
          have := ih _ hlt' Y hYG rfl
          have hXY : X = B⁻¹ * Y := by rw [hY, inv_mul_cancel_left]
          rw [hXY]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ B_range) this
      · -- `|q| < |p|`: use `A` or `A⁻¹`
        by_cases hs : (0 < e X 0 0 ∧ 0 < e X 1 0) ∨ (e X 0 0 < 0 ∧ e X 1 0 < 0)
        · set Y := A⁻¹ * X with hY
          obtain ⟨b1, b2, b3, b4⟩ := e_Ainv
          have y00 : e Y 0 0 = e X 0 0 - 2 * e X 1 0 := by rw [hY, e_mul, b1, b3]; ring
          have y10 : e Y 1 0 = e X 1 0 := by rw [hY, e_mul, b4, b2]; ring
          have hYG : Y ∈ G := G.mul_mem (G.inv_mem A_mem) hX
          have hlt' : (e Y 0 0).natAbs + (e Y 1 0).natAbs < n := by rw [y00, y10]; omega
          have := ih _ hlt' Y hYG rfl
          have hXY : X = A * Y := by rw [hY, mul_inv_cancel_left]
          rw [hXY]; exact Subgroup.mul_mem _ A_range this
        · set Y := A * X with hY
          obtain ⟨b1, b2, b3, b4⟩ := e_A
          have y00 : e Y 0 0 = e X 0 0 + 2 * e X 1 0 := by rw [hY, e_mul, b1, b3]; ring
          have y10 : e Y 1 0 = e X 1 0 := by rw [hY, e_mul, b4, b2]; ring
          have hYG : Y ∈ G := G.mul_mem A_mem hX
          have hlt' : (e Y 0 0).natAbs + (e Y 1 0).natAbs < n := by rw [y00, y10]; omega
          have := ih _ hlt' Y hYG rfl
          have hXY : X = A⁻¹ * Y := by rw [hY, inv_mul_cancel_left]
          rw [hXY]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ A_range) this

/-! ### Ping-pong -/

/-- Integer vectors with odd first and even second coordinate. -/
abbrev V : Type := {v : Fin 2 → ℤ // v 0 % 2 = 1 ∧ v 1 % 2 = 0}

def act (g : SL2) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![e g 0 0 * v 0 + e g 0 1 * v 1, e g 1 0 * v 0 + e g 1 1 * v 1]

theorem act_parity (g : G) (v : V) : act g v.1 0 % 2 = 1 ∧ act g v.1 1 % 2 = 0 := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := mem_sanov.1 g.2
  obtain ⟨hv0, hv1⟩ := v.2
  obtain ⟨s, hs⟩ : ∃ s, v.1 0 = 2 * s + 1 := ⟨v.1 0 / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, v.1 1 = 2 * t := ⟨v.1 1 / 2, by omega⟩
  simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [h1, h2, h3, h4, hs, ht]
  constructor
  · have : (4 * a + 1) * (2 * s + 1) + 2 * b * (2 * t) =
        2 * (4 * a * s + 2 * a + s + 2 * b * t) + 1 := by ring
    rw [this]; generalize (4 * a * s + 2 * a + s + 2 * b * t) = K; omega
  · have : 2 * c * (2 * s + 1) + (4 * d + 1) * (2 * t) = 2 * (2 * c * s + c + 4 * d * t + t) := by
      ring
    rw [this]; generalize (2 * c * s + c + 4 * d * t + t) = K; omega

instance : MulAction G V where
  smul g v := ⟨act g v.1, act_parity g v⟩
  one_smul v := by
    apply Subtype.ext
    obtain ⟨h1, h2, h3, h4⟩ := e_one
    show act ((1 : G) : SL2) v.1 = v.1
    rw [Subgroup.coe_one]
    funext i; fin_cases i <;> simp [act, h1, h2, h3, h4]
  mul_smul g h v := by
    apply Subtype.ext
    show act ((g * h : G) : SL2) v.1 = act (g : SL2) (act (h : SL2) v.1)
    rw [Subgroup.coe_mul]
    funext i; fin_cases i <;> simp [act, e_mul] <;> ring

theorem smul_val (g : G) (v : V) : (g • v).1 = act g v.1 := rfl

def XA : Set V := {v | (0 < v.1 1 ∧ v.1 1 < v.1 0) ∨ (v.1 0 < v.1 1 ∧ v.1 1 < 0)}
def YA : Set V :=
  {v | (0 < v.1 0 ∧ -v.1 0 < v.1 1 ∧ v.1 1 ≤ 0) ∨ (v.1 0 < 0 ∧ 0 ≤ v.1 1 ∧ v.1 1 < -v.1 0)}
def XB : Set V := {v | (0 < v.1 0 ∧ v.1 0 < v.1 1) ∨ (v.1 1 < v.1 0 ∧ v.1 0 < 0)}
def YB : Set V := {v | (0 < v.1 0 ∧ v.1 1 < -v.1 0) ∨ (v.1 0 < 0 ∧ -v.1 0 < v.1 1)}

def gens : Fin 2 → G := ![⟨A, A_mem⟩, ⟨B, B_mem⟩]
def Xs : Fin 2 → Set V := ![XA, XB]
def Ys : Fin 2 → Set V := ![YA, YB]

theorem actA (v : Fin 2 → ℤ) : act A v 0 = v 0 + 2 * v 1 ∧ act A v 1 = v 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := e_A
  simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2, h3, h4]
  constructor <;> ring

theorem actAinv (v : Fin 2 → ℤ) : act A⁻¹ v 0 = v 0 - 2 * v 1 ∧ act A⁻¹ v 1 = v 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := e_Ainv
  simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2, h3, h4]
  constructor <;> ring

theorem actB (v : Fin 2 → ℤ) : act B v 0 = v 0 ∧ act B v 1 = 2 * v 0 + v 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := e_B
  simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2, h3, h4]
  constructor <;> ring

theorem actBinv (v : Fin 2 → ℤ) : act B⁻¹ v 0 = v 0 ∧ act B⁻¹ v 1 = v 1 - 2 * v 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := e_Binv
  simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2, h3, h4]
  constructor <;> ring

theorem lift_injective : Function.Injective (FreeGroup.lift gens) := by
  refine FreeGroup.injective_lift_of_ping_pong gens Xs Ys ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨⟨![3, 2], by decide⟩, Or.inl ⟨by decide, by decide⟩⟩
    · exact ⟨⟨![1, 2], by decide⟩, Or.inl ⟨by decide, by decide⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint XA XB
      rw [Set.disjoint_left]
      intro v h1 h2
      simp only [XA, XB, Set.mem_setOf_eq] at h1 h2
      omega
    · show Disjoint XB XA
      rw [Set.disjoint_left]
      intro v h1 h2
      simp only [XA, XB, Set.mem_setOf_eq] at h1 h2
      omega
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint YA YB
      rw [Set.disjoint_left]
      intro v h1 h2
      simp only [YA, YB, Set.mem_setOf_eq] at h1 h2
      omega
    · show Disjoint YB YA
      rw [Set.disjoint_left]
      intro v h1 h2
      simp only [YA, YB, Set.mem_setOf_eq] at h1 h2
      omega
    · exact absurd rfl hij
  · intro i j
    fin_cases i <;> fin_cases j
    · show Disjoint XA YA
      rw [Set.disjoint_left]; intro v h1 h2
      simp only [XA, YA, Set.mem_setOf_eq] at h1 h2; omega
    · show Disjoint XA YB
      rw [Set.disjoint_left]; intro v h1 h2
      simp only [XA, YB, Set.mem_setOf_eq] at h1 h2; omega
    · show Disjoint XB YA
      rw [Set.disjoint_left]; intro v h1 h2
      simp only [XB, YA, Set.mem_setOf_eq] at h1 h2; omega
    · show Disjoint XB YB
      rw [Set.disjoint_left]; intro v h1 h2
      simp only [XB, YB, Set.mem_setOf_eq] at h1 h2; omega
  · intro i
    fin_cases i
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
      have hv' : v ∉ YA := hv
      show gens 0 • v ∈ XA
      have e0 : (gens 0 • v).1 = act A v.1 := rfl
      obtain ⟨p0, p1⟩ := v.2
      obtain ⟨c0, c1⟩ := actA v.1
      simp only [XA, YA, Set.mem_setOf_eq] at hv' ⊢
      rw [e0, c0, c1]
      omega
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
      have hv' : v ∉ YB := hv
      show gens 1 • v ∈ XB
      have e0 : (gens 1 • v).1 = act B v.1 := rfl
      obtain ⟨p0, p1⟩ := v.2
      obtain ⟨c0, c1⟩ := actB v.1
      simp only [XB, YB, Set.mem_setOf_eq] at hv' ⊢
      rw [e0, c0, c1]
      omega
  · intro i
    fin_cases i
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
      have hv' : v ∉ XA := hv
      show (gens 0)⁻¹ • v ∈ YA
      have e0 : ((gens 0)⁻¹ • v).1 = act A⁻¹ v.1 := rfl
      obtain ⟨p0, p1⟩ := v.2
      obtain ⟨c0, c1⟩ := actAinv v.1
      simp only [XA, YA, Set.mem_setOf_eq] at hv' ⊢
      rw [e0, c0, c1]
      omega
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
      have hv' : v ∉ XB := hv
      show (gens 1)⁻¹ • v ∈ YB
      have e0 : ((gens 1)⁻¹ • v).1 = act B⁻¹ v.1 := rfl
      obtain ⟨p0, p1⟩ := v.2
      obtain ⟨c0, c1⟩ := actBinv v.1
      simp only [XB, YB, Set.mem_setOf_eq] at hv' ⊢
      rw [e0, c0, c1]
      omega

theorem wordMap_eq : wordMap = G.subtype.comp (FreeGroup.lift gens) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simp [wordMap, gens]
  · simp [wordMap, gens]

end OMA.P_mo_418964

open OMA.P_mo_418964

theorem OMA.solution : type_of% @OMA.S_mo_418964.main := by
  refine ⟨?_, ?_⟩
  · rw [wordMap_eq, MonoidHom.coe_comp]
    exact Subtype.val_injective.comp lift_injective
  · ext X
    constructor
    · rintro ⟨w, rfl⟩
      exact range_le w
    · intro hX
      exact descent _ X hX rfl

