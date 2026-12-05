import OMAStatements.S_mo_298623

-- Problem: central extensions of Suzuki 2-groups (MathOverflow 298623)
-- Upstream: statements/mo-298623.lean (declaration OMA.S_mo_298623.main)
-- Credit: @oddscope11


open Polynomial

namespace OMA.K298623

abbrev F := GaloisField 2 6

theorem card_F : Nat.card F = 64 := by
  rw [GaloisField.card 2 6 (by norm_num)]
  norm_num

instance finF : Finite F := Nat.finite_of_card_ne_zero (by rw [card_F]; norm_num)

theorem two : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2
  exact_mod_cast this

theorem add_self (x : F) : x + x = 0 := by linear_combination x * two

theorem sq_add (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by linear_combination x * y * two

theorem four_add (x y : F) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring, sq_add, sq_add]
  ring

theorem sixteen_add (x y : F) : (x + y) ^ 16 = x ^ 16 + y ^ 16 := by
  rw [show (x + y) ^ 16 = ((x + y) ^ 4) ^ 4 by ring, four_add, four_add]
  ring

theorem pow64 (x : F) : x ^ 64 = x := by
  letI : Fintype F := Fintype.ofFinite F
  have h := FiniteField.pow_card x
  rwa [← Nat.card_eq_fintype_card, card_F] at h

theorem pow63 (x : F) (hx : x ≠ 0) : x ^ 63 = 1 := by
  have h := pow64 x
  have : x * (x ^ 63 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hx
  · exact sub_eq_zero.1 h

theorem exists_w : ∃ w : F, w ^ 6 = w + 1 := by
  by_contra hcon
  push Not at hcon
  have hf : ∀ a : F, a ^ 6 + a + 1 ≠ 0 := by
    intro a h
    exact hcon a (by linear_combination h - (a + 1) * two)
  let g : F[X] := X ^ 16 * (X ^ 6 + X + 1) ^ 7 + (X ^ 6 + X + 1) ^ 3 + X ^ 4 * (X ^ 6 + X + 1) + 1
  have hdeg : g.natDegree = 58 := by
    simp only [g]
    compute_degree!
  have hev : ∀ a : F, g.eval a = 0 := by
    intro a
    have e : g.eval a = a ^ 16 * (a ^ 6 + a + 1) ^ 7 + (a ^ 6 + a + 1) ^ 3 +
      a ^ 4 * (a ^ 6 + a + 1) + 1 := by simp [g]
    rw [e]
    obtain ⟨f, hfe⟩ : ∃ f : F, a ^ 6 + a + 1 = f := ⟨_, rfl⟩
    have h6 : a ^ 6 = f + a + 1 := by linear_combination hfe - (a + 1) * two
    have h8 : a ^ 8 = a ^ 2 * f + a ^ 3 + a ^ 2 := by linear_combination a ^ 2 * h6
    have h16 : a ^ 16 = a ^ 4 * f ^ 2 + f + a + 1 + a ^ 4 := by
      rw [show a ^ 16 = (a ^ 8) ^ 2 by ring, h8, sq_add, sq_add]
      linear_combination h6
    have h32 : a ^ 32 = a ^ 8 * f ^ 4 + f ^ 2 + 1 + a ^ 2 * f + a ^ 3 := by
      rw [show a ^ 32 = (a ^ 16) ^ 2 by ring, h16, sq_add, sq_add, sq_add, sq_add]
      linear_combination h8 + a ^ 2 * two
    have h64 : a ^ 64 = a ^ 16 * f ^ 8 + f ^ 4 + a ^ 4 * f ^ 2 + f + a := by
      rw [show a ^ 64 = (a ^ 32) ^ 2 by ring, h32, sq_add, sq_add, sq_add, sq_add]
      linear_combination h6 + two
    rw [pow64] at h64
    rw [hfe]
    have hf0 : f ≠ 0 := hfe ▸ hf a
    apply mul_left_cancel₀ hf0
    linear_combination -h64
  have hzero : g = 0 := by
    letI : Fintype F := Fintype.ofFinite F
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f := fun x : F => x)
      (fun _ _ h => h) hev ?_
    rw [hdeg, ← Nat.card_eq_fintype_card, card_F]
    norm_num
  rw [hzero] at hdeg
  simp at hdeg

noncomputable def w : F := exists_w.choose

theorem hw : w ^ 6 = w + 1 := exists_w.choose_spec

theorem w0 : w ≠ 0 := by
  intro h
  have := hw
  rw [h] at this
  simp at this

theorem w9 : w ^ 9 ≠ 1 := by
  intro h
  have : (1 : F) = 0 := by
    linear_combination (w^6 + w^5 + w^4 + w^3 + w) * hw + (w^3 + w^2 + w + 1) * h +
      (-w^12 - w^11 - w^10 - w^9 + w^6 + w^5 + w^4 + w^3 + w^2 + w + 1) * two
  exact one_ne_zero this

theorem w21 : w ^ 21 ≠ 1 := by
  intro h
  have : (1 : F) = 0 := by
    linear_combination (w^20 + w^19 + w^18 + w^16 + w^12 + w^11 + w^10 + w^7 + w^4 + w^2 + w) * hw +
      (w^5 + w^4 + w^3 + w + 1) * h +
      (-w^26 - w^25 - w^24 - w^22 + w^20 + w^19 + w^12 + w^11 + w^5 + w^4 + w^3 + w^2 + w + 1) * two
  exact one_ne_zero this

theorem w3 : w ^ 3 ≠ 1 := fun h => w9 (by rw [show w ^ 9 = (w ^ 3) ^ 3 by ring, h, one_pow])

theorem order_w : orderOf w = 63 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (pow63 w w0) ?_
  intro p hp hd
  have hmem : p ∈ Nat.primeFactors 63 := Nat.mem_primeFactors.2 ⟨hp, hd, by norm_num⟩
  have h63 : Nat.primeFactors 63 = {3, 7} := by decide +kernel
  rw [h63] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact w21
  · exact w9

theorem exists_pow (x : F) (hx : x ≠ 0) : ∃ k : ℕ, k < 63 ∧ x = w ^ k := by
  let u : Fˣ := Units.mk0 w w0
  have hu : orderOf u = 63 := by rw [← orderOf_units]; exact order_w
  have hc : Nat.card Fˣ = 63 := by rw [Nat.card_units, card_F]
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu, hc]
  have hmem : Units.mk0 x hx ∈ Subgroup.zpowers u := by rw [htop]; trivial
  rw [← mem_powers_iff_mem_zpowers] at hmem
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n % 63, Nat.mod_lt _ (by norm_num), ?_⟩
  have h1 : w ^ n = x := by
    have := congrArg Units.val hn
    simpa [u] using this
  rw [← h1]
  conv_lhs => rw [← Nat.div_add_mod n 63, pow_add, pow_mul, pow63 w w0, one_pow, one_mul]

/-! The trace functional. -/

noncomputable def τ (x : F) : F := x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 + x ^ 32

theorem τ_add (x y : F) : τ (x + y) = τ x + τ y := by
  unfold τ
  have h8 : (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
    rw [show (x + y) ^ 8 = ((x + y) ^ 4) ^ 2 by ring, four_add, sq_add]
    ring
  have h32 : (x + y) ^ 32 = x ^ 32 + y ^ 32 := by
    rw [show (x + y) ^ 32 = ((x + y) ^ 16) ^ 2 by ring, sixteen_add, sq_add]
    ring
  rw [sq_add, four_add, h8, sixteen_add, h32]
  ring

theorem τ_sq (x : F) : τ x ^ 2 = τ x := by
  unfold τ
  rw [sq_add, sq_add, sq_add, sq_add, sq_add]
  linear_combination pow64 x

theorem τ01 (x : F) : τ x = 0 ∨ τ x = 1 := by
  have h : τ x * (τ x - 1) = 0 := by linear_combination τ_sq x
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

open Classical in
noncomputable def L : F →+ ZMod 2 := AddMonoidHom.mk' (fun x => if τ x = 0 then 0 else 1) (by
  intro x y
  rw [τ_add]
  rcases τ01 x with h | h <;> rcases τ01 y with h' | h' <;> rw [h, h']
  · simp
  · simp
  · simp
  · rw [add_self]
    simp
    decide)

open Classical in
theorem L0 (x : F) (h : τ x = 0) : L x = 0 := by
  show (if τ x = 0 then (0 : ZMod 2) else 1) = 0
  rw [if_pos h]

open Classical in
theorem L1 (x : F) (h : τ x = 1) : L x = 1 := by
  show (if τ x = 0 then (0 : ZMod 2) else 1) = 1
  rw [if_neg (by rw [h]; exact one_ne_zero)]

def bit (k : ℕ) : Bool := Nat.testBit 9127914245025074208 (k % 63)

def tab (k : ℕ) : ZMod 2 := if bit k then 1 else 0

theorem tab_mod (k j : ℕ) : tab (k + j) = tab (k % 63 + j) := by
  unfold tab bit
  rw [Nat.mod_add_mod]

theorem tab_rec (k : ℕ) : tab (k + 6) = tab (k + 1) + tab k := by
  have h : ∀ r < 63, tab (r + 6) = tab (r + 1) + tab r := by decide +kernel
  have h0 := tab_mod k 0
  rw [add_zero, add_zero] at h0
  rw [tab_mod k 6, tab_mod k 1, h0]
  exact h _ (Nat.mod_lt _ (by norm_num))

theorem w8 : w ^ 8 = w ^ 3 + w ^ 2 := by linear_combination w ^ 2 * hw

theorem w16 : w ^ 16 = w ^ 4 + w + 1 := by
  rw [show w ^ 16 = (w ^ 8) ^ 2 by ring, w8, sq_add]
  linear_combination hw

theorem w32 : w ^ 32 = w ^ 3 + 1 := by
  rw [show w ^ 32 = (w ^ 16) ^ 2 by ring, w16, sq_add, sq_add]
  linear_combination w8 + w ^ 2 * two

theorem τ_sq_arg (x : F) : τ (x ^ 2) = τ x := by
  unfold τ
  linear_combination pow64 x

theorem τw : τ w = 0 := by
  unfold τ
  rw [w8, w16, w32]
  linear_combination (w + w ^ 2 + w ^ 3 + w ^ 4 + 1) * two

theorem τ1 : τ 1 = 0 := by
  unfold τ
  linear_combination 3 * two

theorem τw3 : τ (w ^ 3) = 0 := by
  have a12 : w ^ 12 = w ^ 2 + 1 := by
    rw [show w ^ 12 = (w ^ 6) ^ 2 by ring, hw, sq_add]
    ring
  have a24 : w ^ 24 = w ^ 4 + 1 := by
    rw [show w ^ 24 = (w ^ 12) ^ 2 by ring, a12, sq_add]
    ring
  have a48 : w ^ 48 = w ^ 3 + w ^ 2 + 1 := by
    rw [show w ^ 48 = (w ^ 24) ^ 2 by ring, a24, sq_add]
    linear_combination w8
  have a96 : w ^ 96 = w ^ 4 + w := by
    rw [show w ^ 96 = (w ^ 48) ^ 2 by ring, a48, sq_add, sq_add]
    linear_combination hw + two
  have : τ (w ^ 3) = w ^ 3 + w ^ 6 + w ^ 12 + w ^ 24 + w ^ 48 + w ^ 96 := by
    unfold τ
    ring
  rw [this, hw, a12, a24, a48, a96]
  linear_combination (w ^ 3 + w + w ^ 2 + w ^ 4 + 2) * two

theorem τw5 : τ (w ^ 5) = 1 := by
  have a10 : w ^ 10 = w ^ 5 + w ^ 4 := by linear_combination w ^ 4 * hw
  have a20 : w ^ 20 = w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 := by
    rw [show w ^ 20 = (w ^ 10) ^ 2 by ring, a10, sq_add]
    linear_combination a10 + w8
  have a40 : w ^ 40 = w ^ 5 + w ^ 3 + w ^ 2 + w + 1 := by
    rw [show w ^ 40 = (w ^ 20) ^ 2 by ring, a20, sq_add, sq_add, sq_add]
    linear_combination a10 + w8 + hw + w ^ 4 * two
  have a80 : w ^ 80 = w ^ 5 + w ^ 2 + w := by
    rw [show w ^ 80 = (w ^ 40) ^ 2 by ring, a40, sq_add, sq_add, sq_add, sq_add]
    linear_combination a10 + hw + (w ^ 4 + 1) * two
  have a160 : w ^ 160 = w ^ 5 + w ^ 2 := by
    rw [show w ^ 160 = (w ^ 80) ^ 2 by ring, a80, sq_add, sq_add]
    linear_combination a10 + w ^ 4 * two
  have : τ (w ^ 5) = w ^ 5 + w ^ 10 + w ^ 20 + w ^ 40 + w ^ 80 + w ^ 160 := by
    unfold τ
    ring
  rw [this, a10, a20, a40, a80, a160]
  linear_combination (3 * w ^ 5 + w ^ 4 + w ^ 3 + 2 * w ^ 2 + w) * two

theorem L_pow (k : ℕ) : L (w ^ k) = tab k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 6
    · interval_cases k
      · rw [pow_zero, L0 _ τ1]; decide +kernel
      · rw [pow_one, L0 _ τw]; decide +kernel
      · rw [L0 _ (by rw [τ_sq_arg, τw])]; decide +kernel
      · rw [L0 _ τw3]; decide +kernel
      · rw [L0 _ (by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, τ_sq_arg, τ_sq_arg, τw])]; decide +kernel
      · rw [L1 _ τw5]; decide +kernel
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      rw [tab_rec, ← ih (j + 1) (by omega), ← ih j (by omega), ← map_add]
      congr 1
      rw [pow_add, hw]
      ring

/-! The groups. -/

structure Gg where
  z : F
  x : F

theorem Gg.ext {g h : Gg} (hz : g.z = h.z) (hx : g.x = h.x) : g = h := by
  cases g
  cases h
  cases hz
  cases hx
  rfl

namespace Gg

noncomputable instance : Mul Gg := ⟨fun g h => ⟨g.z + h.z + g.x * h.x ^ 4, g.x + h.x⟩⟩
noncomputable instance : One Gg := ⟨⟨0, 0⟩⟩
noncomputable instance : Inv Gg := ⟨fun g => ⟨g.z + g.x * g.x ^ 4, g.x⟩⟩

@[simp] theorem mul_z (g h : Gg) : (g * h).z = g.z + h.z + g.x * h.x ^ 4 := rfl
@[simp] theorem mul_x (g h : Gg) : (g * h).x = g.x + h.x := rfl
@[simp] theorem one_z : (1 : Gg).z = 0 := rfl
@[simp] theorem one_x : (1 : Gg).x = 0 := rfl
@[simp] theorem inv_z (g : Gg) : (g⁻¹).z = g.z + g.x * g.x ^ 4 := rfl
@[simp] theorem inv_x (g : Gg) : (g⁻¹).x = g.x := rfl

noncomputable instance : Group Gg := Group.ofLeftAxioms
  (by
    intro g h k
    apply Gg.ext
    · simp only [mul_z, mul_x, four_add]
      ring
    · simp only [mul_x]
      ring)
  (by
    intro g
    apply Gg.ext <;> simp)
  (by
    intro g
    apply Gg.ext
    · simp only [mul_z, inv_z, inv_x, one_z]
      linear_combination (g.z + g.x * g.x ^ 4) * two
    · simp only [mul_x, inv_x, one_x]
      exact add_self _)

def equiv : Gg ≃ F × F where
  toFun g := (g.z, g.x)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Gg := Finite.of_equiv _ equiv.symm

theorem card : Nat.card Gg = 64 * 64 := by
  rw [Nat.card_congr equiv, Nat.card_prod, card_F]

theorem sq (g : Gg) : g * g = ⟨g.x ^ 5, 0⟩ := by
  apply Gg.ext
  · rw [mul_z]
    linear_combination g.z * two
  · rw [mul_x]
    exact add_self _

theorem order2 {g : Gg} (h : orderOf g = 2) : g.x = 0 ∧ g.z ≠ 0 := by
  have h1 : g ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one g
  rw [pow_two, sq] at h1
  have h2 : g.x ^ 5 = 0 := congrArg Gg.z h1
  have hx : g.x = 0 := pow_eq_zero_iff (by norm_num) |>.1 h2
  refine ⟨hx, fun hz => ?_⟩
  have : g = 1 := by
    apply Gg.ext
    · exact hz
    · exact hx
  rw [this, orderOf_one] at h
  norm_num at h

theorem order2' (z : F) (hz : z ≠ 0) : orderOf (⟨z, 0⟩ : Gg) = 2 := by
  apply orderOf_eq_prime
  · rw [pow_two, sq]
    apply Gg.ext
    · show (0 : F) ^ 5 = 0
      norm_num
    · rfl
  · intro h
    exact hz (congrArg Gg.z h)

theorem mem_center (g : Gg) : g ∈ Subgroup.center Gg ↔ g.x = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    by_contra hx
    have h1 := congrArg Gg.z (h ⟨0, w * g.x⟩)
    simp only [mul_z] at h1
    have h2 : g.x ^ 5 * (w * (w ^ 3 - 1)) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact w0 h4
      · exact w3 (sub_eq_zero.1 h4)
  · intro hx h
    apply Gg.ext
    · simp only [mul_z, hx]
      ring
    · simp only [mul_x]
      ring

theorem card_center : Nat.card (Subgroup.center Gg) = 64 := by
  rw [← card_F]
  refine Nat.card_congr ⟨fun g => g.1.z, fun z => ⟨⟨z, 0⟩, (mem_center _).2 rfl⟩, ?_, fun _ => rfl⟩
  rintro ⟨g, hg⟩
  apply Subtype.ext
  apply Gg.ext
  · rfl
  · exact ((mem_center g).1 hg).symm

noncomputable def scale (u : Fˣ) : MulAut Gg where
  toFun g := ⟨(u : F) ^ 5 * g.z, u * g.x⟩
  invFun g := ⟨((u⁻¹ : Fˣ) : F) ^ 5 * g.z, ((u⁻¹ : Fˣ) : F) * g.x⟩
  left_inv g := by
    apply Gg.ext
    · show ((u⁻¹ : Fˣ) : F) ^ 5 * ((u : F) ^ 5 * g.z) = g.z
      rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    · show ((u⁻¹ : Fˣ) : F) * ((u : F) * g.x) = g.x
      rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv g := by
    apply Gg.ext
    · show (u : F) ^ 5 * (((u⁻¹ : Fˣ) : F) ^ 5 * g.z) = g.z
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    · show (u : F) * (((u⁻¹ : Fˣ) : F) * g.x) = g.x
      rw [← mul_assoc, Units.mul_inv, one_mul]
  map_mul' g h := by
    apply Gg.ext
    · show (u : F) ^ 5 * (g.z + h.z + g.x * h.x ^ 4) =
        (u : F) ^ 5 * g.z + (u : F) ^ 5 * h.z + (u * g.x) * (u * h.x) ^ 4
      ring
    · show (u : F) * (g.x + h.x) = u * g.x + u * h.x
      ring

noncomputable def scaleHom : Fˣ →* MulAut Gg where
  toFun := scale
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Gg.ext
    · show ((1 : Fˣ) : F) ^ 5 * g.z = g.z
      simp
    · show ((1 : Fˣ) : F) * g.x = g.x
      simp
  map_mul' u v := by
    apply MulEquiv.ext
    intro g
    apply Gg.ext
    · show ((u * v : Fˣ) : F) ^ 5 * g.z = (u : F) ^ 5 * ((v : F) ^ 5 * g.z)
      push_cast
      ring
    · show ((u * v : Fˣ) : F) * g.x = (u : F) * ((v : F) * g.x)
      push_cast
      ring

theorem suzuki : OMA.S_mo_298623.SuzukiTypeA Gg := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    refine ⟨2, ?_⟩
    have : g ^ (2 ^ 2) = (g * g) * (g * g) := by
      rw [show (2 ^ 2 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two]
    rw [this, sq, sq]
    apply Gg.ext
    · show (0 : F) ^ 5 = 0
      norm_num
    · rfl
  · refine ⟨⟨0, 1⟩, ⟨0, w⟩, fun h => ?_⟩
    have h1 := congrArg Gg.z h
    simp only [mul_z] at h1
    have h2 : w * (w ^ 3 - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact w0 h4
    · exact w3 (sub_eq_zero.1 h4)
  · refine ⟨⟨1, 0⟩, ⟨w, 0⟩, fun h => ?_, order2' _ one_ne_zero, order2' _ w0⟩
    have h1 : (1 : F) = w := congrArg Gg.z h
    exact w3 (by rw [← h1, one_pow])
  · refine ⟨scaleHom.range, ?_, ?_⟩
    · exact Group.isSolvable_of_surjective scaleHom.rangeRestrict_surjective
    · intro a b ha hb
      obtain ⟨hax, haz⟩ := order2 ha
      obtain ⟨hbx, hbz⟩ := order2 hb
      have hq : b.z / a.z ≠ 0 := div_ne_zero hbz haz
      refine ⟨⟨scaleHom (Units.mk0 ((b.z / a.z) ^ 38) (pow_ne_zero _ hq)), ⟨_, rfl⟩⟩, ?_⟩
      apply Gg.ext
      · show ((b.z / a.z) ^ 38) ^ 5 * a.z = b.z
        have : ((b.z / a.z) ^ 38) ^ 5 = ((b.z / a.z) ^ 63) ^ 3 * (b.z / a.z) := by ring
        rw [this, pow63 _ hq, one_pow, one_mul, div_mul_cancel₀ _ haz]
      · show (b.z / a.z) ^ 38 * a.x = b.x
        rw [hax, hbx, mul_zero]
  · rw [card, card_center]
    norm_num

end Gg

structure Pg (c : F) where
  a : ZMod 2
  z : F
  x : F

theorem Pg.ext {c : F} {g h : Pg c} (ha : g.a = h.a) (hz : g.z = h.z) (hx : g.x = h.x) : g = h := by
  cases g
  cases h
  cases ha
  cases hz
  cases hx
  rfl

namespace Pg

variable {c : F}

noncomputable def ff (z x z' x' : F) : F := z * x' ^ 16 + x * z' ^ 4

noncomputable instance : Mul (Pg c) := ⟨fun g h =>
  ⟨g.a + h.a + L (c * ff g.z g.x h.z h.x), g.z + h.z + g.x * h.x ^ 4, g.x + h.x⟩⟩
noncomputable instance : One (Pg c) := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : Inv (Pg c) := ⟨fun g =>
  ⟨-g.a - L (c * ff (g.z + g.x * g.x ^ 4) g.x g.z g.x), g.z + g.x * g.x ^ 4, g.x⟩⟩

theorem mul_a (g h : Pg c) : (g * h).a = g.a + h.a + L (c * ff g.z g.x h.z h.x) := rfl
theorem mul_z (g h : Pg c) : (g * h).z = g.z + h.z + g.x * h.x ^ 4 := rfl
theorem mul_x (g h : Pg c) : (g * h).x = g.x + h.x := rfl
theorem one_a : (1 : Pg c).a = 0 := rfl
theorem one_z : (1 : Pg c).z = 0 := rfl
theorem one_x : (1 : Pg c).x = 0 := rfl
theorem inv_a (g : Pg c) : (g⁻¹).a = -g.a - L (c * ff (g.z + g.x * g.x ^ 4) g.x g.z g.x) := rfl
theorem inv_z (g : Pg c) : (g⁻¹).z = g.z + g.x * g.x ^ 4 := rfl
theorem inv_x (g : Pg c) : (g⁻¹).x = g.x := rfl

noncomputable instance : Group (Pg c) := Group.ofLeftAxioms
  (by
    intro g h k
    apply Pg.ext
    · simp only [mul_a, mul_z, mul_x]
      have key : L (c * ff g.z g.x h.z h.x) +
          L (c * ff (g.z + h.z + g.x * h.x ^ 4) (g.x + h.x) k.z k.x) =
          L (c * ff h.z h.x k.z k.x) +
          L (c * ff g.z g.x (h.z + k.z + h.x * k.x ^ 4) (h.x + k.x)) := by
        rw [← map_add, ← map_add]
        congr 1
        unfold ff
        rw [sixteen_add, four_add, four_add]
        ring
      linear_combination key
    · simp only [mul_z, mul_x, four_add]
      ring
    · simp only [mul_x]
      ring)
  (by
    intro g
    apply Pg.ext
    · simp only [mul_a, one_a, one_z, one_x, ff]
      simp
    · simp only [mul_z, one_z, one_x]
      ring
    · simp only [mul_x, one_x]
      ring)
  (by
    intro g
    apply Pg.ext
    · simp only [mul_a, inv_a, inv_z, inv_x, one_a]
      ring
    · simp only [mul_z, inv_z, inv_x, one_z]
      linear_combination (g.z + g.x * g.x ^ 4) * two
    · simp only [mul_x, inv_x, one_x]
      exact add_self _)

def equiv : Pg c ≃ ZMod 2 × F × F where
  toFun g := (g.a, g.z, g.x)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (Pg c) := Finite.of_equiv _ equiv.symm

theorem sq (g : Pg c) : ∃ a, g * g = ⟨a, g.x ^ 5, 0⟩ := by
  refine ⟨(g * g).a, ?_⟩
  apply Pg.ext
  · rfl
  · rw [mul_z]
    linear_combination g.z * two
  · rw [mul_x]
    exact add_self _

theorem sq0 (g : Pg c) (hx : g.x = 0) : g * g = 1 := by
  apply Pg.ext
  · rw [mul_a, hx]
    unfold ff
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [h2]
    simp [one_a]
  · rw [mul_z, hx, one_z]
    linear_combination g.z * two
  · rw [mul_x, hx, one_x]
    simp

theorem sq_ne (g : Pg c) : g * g ≠ 1 ↔ g.x ≠ 0 := by
  constructor
  · intro h hx
    exact h (sq0 g hx)
  · intro hx h
    obtain ⟨a, ha⟩ := sq g
    rw [ha] at h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 (congrArg Pg.z h))

theorem isPGroup : IsPGroup 2 (Pg c) := by
  intro g
  refine ⟨2, ?_⟩
  have : g ^ (2 ^ 2) = (g * g) * (g * g) := by
    rw [show (2 ^ 2 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two]
  rw [this]
  apply sq0
  rw [mul_x]
  exact add_self _

theorem sq_comm (g k : Pg c) : Commute (g * g) k ↔ L (c * (g.x ^ 5 * k.x ^ 16)) = L (c * (k.x * g.x ^ 20)) := by
  obtain ⟨a, ha⟩ := sq g
  rw [ha]
  constructor
  · intro h
    have h1 := congrArg Pg.a h.eq
    simp only [mul_a, ff] at h1
    have e1 : g.x ^ 5 * k.x ^ 16 + 0 * k.z ^ 4 = g.x ^ 5 * k.x ^ 16 := by ring
    have e2 : k.z * 0 ^ 16 + k.x * (g.x ^ 5) ^ 4 = k.x * g.x ^ 20 := by ring
    rw [e1, e2] at h1
    linear_combination h1
  · intro h
    show _ * _ = _ * _
    apply Pg.ext
    · simp only [mul_a, ff]
      have e1 : g.x ^ 5 * k.x ^ 16 + 0 * k.z ^ 4 = g.x ^ 5 * k.x ^ 16 := by ring
      have e2 : k.z * 0 ^ 16 + k.x * (g.x ^ 5) ^ 4 = k.x * g.x ^ 20 := by ring
      rw [e1, e2]
      linear_combination h
    · simp only [mul_z]
      ring
    · simp only [mul_x]
      ring

/-- Nondegeneracy of the commutator pairing. -/
def Nondeg (c : F) : Prop := ∀ z : F, z ≠ 0 → ∃ y : F, L (c * (z * y ^ 16)) ≠ L (c * (y * z ^ 4))

theorem mem_center (hc : Nondeg c) (g : Pg c) : g ∈ Subgroup.center (Pg c) ↔ g.z = 0 ∧ g.x = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hx : g.x = 0 := by
      by_contra hx
      have h1 := congrArg Pg.z (h ⟨0, 0, w * g.x⟩)
      simp only [mul_z] at h1
      have h2 : g.x ^ 5 * (w * (w ^ 3 - 1)) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · exact w0 h4
        · exact w3 (sub_eq_zero.1 h4)
    refine ⟨?_, hx⟩
    by_contra hz
    obtain ⟨y, hy⟩ := hc g.z hz
    apply hy
    have h1 := congrArg Pg.a (h ⟨0, 0, y⟩)
    simp only [mul_a, ff, hx] at h1
    have e1 : (0 : F) * 0 ^ 16 + y * g.z ^ 4 = y * g.z ^ 4 := by ring
    have e2 : g.z * y ^ 16 + 0 * 0 ^ 4 = g.z * y ^ 16 := by ring
    rw [e1, e2] at h1
    linear_combination -h1
  · rintro ⟨hz, hx⟩ h
    apply Pg.ext
    · simp only [mul_a, ff, hz, hx]
      have e1 : h.z * 0 ^ 16 + h.x * 0 ^ 4 = (0 : F) := by ring
      have e2 : (0 : F) * h.x ^ 16 + 0 * h.z ^ 4 = 0 := by ring
      rw [e1, e2]
      ring
    · simp only [mul_z, hz, hx]
      ring
    · simp only [mul_x]
      ring

theorem card_center (hc : Nondeg c) : Nat.card (Subgroup.center (Pg c)) = 2 := by
  have : Nat.card (ZMod 2) = 2 := by simp
  rw [← this]
  refine Nat.card_congr ⟨fun g => g.1.a, fun a => ⟨⟨a, 0, 0⟩, (mem_center hc _).2 ⟨rfl, rfl⟩⟩, ?_,
    fun _ => rfl⟩
  rintro ⟨g, hg⟩
  apply Subtype.ext
  apply Pg.ext
  · rfl
  · exact ((mem_center hc g).1 hg).1.symm
  · exact ((mem_center hc g).1 hg).2.symm

noncomputable def π : Pg c →* Gg where
  toFun g := ⟨g.z, g.x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem quot (hc : Nondeg c) : Nonempty ((Pg c ⧸ Subgroup.center (Pg c)) ≃* Gg) := by
  have hs : Function.Surjective (π : Pg c →* Gg) := fun g => ⟨⟨0, g.z, g.x⟩, rfl⟩
  have hk : Subgroup.center (Pg c) = (π : Pg c →* Gg).ker := by
    ext g
    rw [mem_center hc, MonoidHom.mem_ker]
    constructor
    · rintro ⟨hz, hx⟩
      exact Gg.ext hz hx
    · intro h
      exact ⟨congrArg Gg.z h, congrArg Gg.x h⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hs)⟩

end Pg

/-- The distinguishing property. -/
def Pr (P : Type) [Group P] : Prop := ∀ g h : P, g * g ≠ 1 → h * h ≠ 1 →
  ∃ k : P, k * k ≠ 1 ∧ (Commute (g * g) k ∧ Commute (k * k) g) ∧
    (Commute (h * h) k ∧ Commute (k * k) h)

theorem Pr_congr {P Q : Type} [Group P] [Group Q] (e : P ≃* Q) (hP : Pr P) : Pr Q := by
  intro g h hg hh
  have tr : ∀ g : Q, g * g ≠ 1 → e.symm g * e.symm g ≠ 1 := by
    intro g hg h1
    apply hg
    have := congrArg e h1
    simpa using this
  obtain ⟨k, hk, ⟨h1, h2⟩, h3, h4⟩ := hP (e.symm g) (e.symm h) (tr g hg) (tr h hh)
  have hm : ∀ a b : P, Commute (a * a) b → Commute (e a * e a) (e b) := by
    intro a b hab
    have := hab.map e
    rwa [map_mul] at this
  refine ⟨e k, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h1
    apply hk
    apply e.injective
    rw [map_mul, h1, map_one]
  · simpa using hm _ _ h1
  · simpa using hm _ _ h2
  · simpa using hm _ _ h3
  · simpa using hm _ _ h4

def mu (s i k : ℕ) : Bool := bit (s + (5 * i + 16 * k)) == bit (s + (k + 20 * i))

def nd (s : ℕ) : Bool := (List.range 63).all fun i => (List.range 63).any fun j =>
  bit (s + (i + 16 * j)) != bit (s + (j + 4 * i))

theorem tab_eq (a b : ℕ) : tab a = tab b ↔ bit a = bit b := by
  unfold tab
  cases bit a <;> cases bit b <;> decide

theorem nondeg (s : ℕ) (h : nd s = true) : Pg.Nondeg (w ^ s) := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := exists_pow z hz
  rw [nd, List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.any_eq_true] at h1
  obtain ⟨j, -, hj⟩ := h1
  refine ⟨w ^ j, ?_⟩
  have e1 : w ^ s * (w ^ i * (w ^ j) ^ 16) = w ^ (s + (i + 16 * j)) := by ring
  have e2 : w ^ s * (w ^ j * (w ^ i) ^ 4) = w ^ (s + (j + 4 * i)) := by ring
  rw [e1, e2, L_pow, L_pow, Ne, tab_eq]
  simpa using hj

theorem comm_pow (s i k : ℕ) (g h : Pg (w ^ s)) (hg : g.x = w ^ i) (hh : h.x = w ^ k) :
    Commute (g * g) h ↔ mu s i k = true := by
  rw [Pg.sq_comm, hg, hh]
  have e1 : w ^ s * ((w ^ i) ^ 5 * (w ^ k) ^ 16) = w ^ (s + (5 * i + 16 * k)) := by ring
  have e2 : w ^ s * (w ^ k * (w ^ i) ^ 20) = w ^ (s + (k + 20 * i)) := by ring
  rw [e1, e2, L_pow, L_pow, tab_eq, mu, beq_iff_eq]

def goodCheck (s : ℕ) : Bool := (List.range 63).all fun i => (List.range 63).all fun j =>
  (List.range 63).any fun k => (mu s i k && mu s k i) && (mu s j k && mu s k j)

theorem good (s : ℕ) (hs : goodCheck s = true) : Pr (Pg (w ^ s)) := by
  intro g h hg hh
  rw [Pg.sq_ne] at hg hh
  obtain ⟨i, hi, hgi⟩ := exists_pow g.x hg
  obtain ⟨j, hj, hhj⟩ := exists_pow h.x hh
  rw [goodCheck, List.all_eq_true] at hs
  have h1 := hs i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.2 hj)
  rw [List.any_eq_true] at h2
  obtain ⟨k, -, hk⟩ := h2
  simp only [Bool.and_eq_true] at hk
  have hkx : (⟨0, 0, w ^ k⟩ : Pg (w ^ s)).x = w ^ k := rfl
  refine ⟨⟨0, 0, w ^ k⟩, (Pg.sq_ne _).2 (pow_ne_zero _ w0), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (comm_pow s i k _ _ hgi hkx).2 hk.1.1
  · exact (comm_pow s k i _ _ hkx hgi).2 hk.1.2
  · exact (comm_pow s j k _ _ hhj hkx).2 hk.2.1
  · exact (comm_pow s k j _ _ hkx hhj).2 hk.2.2

def badCheck (s i j : ℕ) : Bool := (List.range 63).all fun k =>
  !((mu s i k && mu s k i) && (mu s j k && mu s k j))

theorem bad (s i j : ℕ) (hs : badCheck s i j = true) : ¬ Pr (Pg (w ^ s)) := by
  intro H
  have hix : (⟨0, 0, w ^ i⟩ : Pg (w ^ s)).x = w ^ i := rfl
  have hjx : (⟨0, 0, w ^ j⟩ : Pg (w ^ s)).x = w ^ j := rfl
  obtain ⟨k, hk, ⟨h1, h2⟩, h3, h4⟩ := H ⟨0, 0, w ^ i⟩ ⟨0, 0, w ^ j⟩
    ((Pg.sq_ne _).2 (pow_ne_zero _ w0)) ((Pg.sq_ne _).2 (pow_ne_zero _ w0))
  rw [Pg.sq_ne] at hk
  obtain ⟨m, hm, hkm⟩ := exists_pow k.x hk
  rw [badCheck, List.all_eq_true] at hs
  have hb := hs m (List.mem_range.2 hm)
  rw [(comm_pow s i m _ _ hix hkm).1 h1, (comm_pow s m i _ _ hkm hix).1 h2,
    (comm_pow s j m _ _ hjx hkm).1 h3, (comm_pow s m j _ _ hkm hjx).1 h4] at hb
  simp at hb

theorem final : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro H
  have n5 : Pg.Nondeg (w ^ 5) := nondeg 5 (by decide +kernel)
  have n1 : Pg.Nondeg (w ^ 1) := nondeg 1 (by decide +kernel)
  obtain ⟨e⟩ := H Gg (Pg (w ^ 5)) (Pg (w ^ 1)) Gg.suzuki Pg.isPGroup Pg.isPGroup
    (Pg.card_center n5) (Pg.card_center n1) (Pg.quot n5) (Pg.quot n1)
  exact bad 1 0 22 (by decide +kernel) (Pr_congr e (good 5 (by decide +kernel)))

end OMA.K298623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := OMA.K298623.final
