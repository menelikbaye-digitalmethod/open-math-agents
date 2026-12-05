import OMAStatements.S_mo_301162
import Mathlib

namespace OMA.P_mo_301162

structure G5 where
  x : ZMod 5
  y : ZMod 5
  z : ZMod 5
  a : ZMod 5
deriving DecidableEq

def cc (a : ZMod 5) : ZMod 5 := 3 * a * (a - 1)

def mul5 (g h : G5) : G5 :=
  ⟨g.x + h.x, g.y + h.y + g.a * h.x, g.z + h.z + g.a * h.y + cc g.a * h.x, g.a + h.a⟩

def one5 : G5 := ⟨0, 0, 0, 0⟩

def inv5 (g : G5) : G5 :=
  ⟨-g.x, -(g.y - g.a * g.x), -(g.z - g.a * g.y + cc (-g.a) * g.x), -g.a⟩

theorem h5 : (5 : ZMod 5) = 0 := by decide

theorem G5.ext' {g h : G5} (h1 : g.x = h.x) (h2 : g.y = h.y) (h3 : g.z = h.z)
    (h4 : g.a = h.a) : g = h := by
  cases g; cases h; simp_all

instance : Mul G5 := ⟨mul5⟩
instance : One G5 := ⟨one5⟩
instance : Inv G5 := ⟨inv5⟩

instance instGroup : Group G5 :=
  Group.ofLeftAxioms
    (fun g h k => by
      apply G5.ext'
      · show g.x + h.x + k.x = g.x + (h.x + k.x); ring
      · show g.y + h.y + g.a * h.x + k.y + (g.a + h.a) * k.x =
          g.y + (h.y + k.y + h.a * k.x) + g.a * (h.x + k.x); ring
      · show g.z + h.z + g.a * h.y + cc g.a * h.x + k.z + (g.a + h.a) * (k.y)
            + cc (g.a + h.a) * k.x =
          g.z + (h.z + k.z + h.a * k.y + cc h.a * k.x) + g.a * (h.y + k.y + h.a * k.x)
            + cc g.a * (h.x + k.x)
        unfold cc; linear_combination (g.a * h.a * k.x) * h5
      · show g.a + h.a + k.a = g.a + (h.a + k.a); ring)
    (fun g => by
      apply G5.ext'
      · show 0 + g.x = g.x; ring
      · show 0 + g.y + 0 * g.x = g.y; ring
      · show 0 + g.z + 0 * g.y + cc 0 * g.x = g.z; unfold cc; ring
      · show 0 + g.a = g.a; ring)
    (fun g => by
      apply G5.ext'
      · show -g.x + g.x = 0; ring
      · show -(g.y - g.a * g.x) + g.y + (-g.a) * g.x = 0; ring
      · show -(g.z - g.a * g.y + cc (-g.a) * g.x) + g.z + (-g.a) * g.y + cc (-g.a) * g.x = 0
        ring
      · show -g.a + g.a = 0; ring)

theorem mul_def (g h : G5) : g * h = mul5 g h := rfl
theorem inv_def (g : G5) : g⁻¹ = inv5 g := rfl
theorem one_def : (1 : G5) = one5 := rfl

def equivProd : G5 ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 where
  toFun g := (g.x, g.y, g.z, g.a)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv g := rfl
  right_inv t := rfl

instance : Finite G5 := Finite.of_equiv _ equivProd.symm

theorem card_G5 : Nat.card G5 = 5 ^ 4 := by
  rw [Nat.card_congr equivProd]
  simp

theorem pow_five (g : G5) : g ^ 5 = 1 := by
  obtain ⟨x, y, z, a⟩ := g
  revert x y z a
  decide

def A1 : Subgroup G5 where
  carrier := {g | g.x = 0 ∧ g.a = 0}
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · show g.x + h.x = 0; rw [h1, h3]; ring
    · show g.a + h.a = 0; rw [h2, h4]; ring
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show -g.x = 0; rw [h1]; ring
    · show -g.a = 0; rw [h2]; ring

def A2 : Subgroup G5 where
  carrier := {g | g.x = 0 ∧ g.y = 0 ∧ g.a = 0}
  mul_mem' := by
    rintro g h ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨?_, ?_, ?_⟩
    · show g.x + h.x = 0; rw [h1, h4]; ring
    · show g.y + h.y + g.a * h.x = 0; rw [h2, h5, h3]; ring
    · show g.a + h.a = 0; rw [h3, h6]; ring
  one_mem' := ⟨rfl, rfl, rfl⟩
  inv_mem' := by
    rintro g ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · show -g.x = 0; rw [h1]; ring
    · show -(g.y - g.a * g.x) = 0; rw [h1, h2, h3]; ring
    · show -g.a = 0; rw [h3]; ring

theorem comm1 : ⁅(⊤ : Subgroup G5), ⊤⁆ ≤ A1 := by
  rw [Subgroup.commutator_le]
  intro g _ h _
  obtain ⟨x, y, z, a⟩ := g
  obtain ⟨x', y', z', a'⟩ := h
  refine ⟨?_, ?_⟩ <;>
  simp only [commutatorElement_def, mul_def, inv_def, mul5, inv5] <;> ring

theorem comm2 : ⁅A1, ⊤⁆ ≤ A2 := by
  rw [Subgroup.commutator_le]
  intro g hg h _
  obtain ⟨x, y, z, a⟩ := g
  obtain ⟨x', y', z', a'⟩ := h
  obtain ⟨h1, h2⟩ := hg
  simp only at h1 h2
  subst h1 h2
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [commutatorElement_def, mul_def, inv_def, mul5, inv5] <;> ring

theorem comm3 : ⁅A2, (⊤ : Subgroup G5)⁆ ≤ (⊥ : Subgroup G5) := by
  rw [Subgroup.commutator_le]
  intro g hg h _
  obtain ⟨x, y, z, a⟩ := g
  obtain ⟨x', y', z', a'⟩ := h
  obtain ⟨h1, h2, h3⟩ := hg
  simp only at h1 h2 h3
  subst h1 h2 h3
  rw [Subgroup.mem_bot, one_def]
  apply G5.ext' <;>
  simp only [commutatorElement_def, mul_def, inv_def, mul5, inv5, one5] <;>
  first | ring1 | (unfold cc; linear_combination (-x' * a' ^ 2) * h5)

theorem lcs3 : (⊤ : Subgroup G5).lowerCentralSeries 3 = ⊥ := by
  apply le_bot_iff.mp
  show ⁅⁅⁅(⊤ : Subgroup G5), ⊤⁆, ⊤⁆, ⊤⁆ ≤ ⊥
  exact le_trans (Subgroup.commutator_mono
    (le_trans (Subgroup.commutator_mono comm1 le_rfl) comm2) le_rfl) comm3

def g0 : G5 := ⟨1, 0, 0, 0⟩
def h0 : G5 := ⟨0, 0, 0, 1⟩

theorem lcs2 : (⊤ : Subgroup G5).lowerCentralSeries 2 ≠ ⊥ := by
  intro hb
  have hm1 := Subgroup.commutator_mem_commutator (Subgroup.mem_top g0) (Subgroup.mem_top h0)
  have hm2 := Subgroup.commutator_mem_commutator hm1 (Subgroup.mem_top h0)
  have hm : g0 * h0 * g0⁻¹ * h0⁻¹ * h0 * (g0 * h0 * g0⁻¹ * h0⁻¹)⁻¹ * h0⁻¹ ∈
      (⊤ : Subgroup G5).lowerCentralSeries 2 := by
    simp only [commutatorElement_def] at hm2
    exact hm2
  rw [hb, Subgroup.mem_bot] at hm
  revert hm
  decide

end OMA.P_mo_301162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301162.main) := by
  intro h
  obtain ⟨e⟩ := h 5 (by norm_num) (by norm_num) OMA.P_mo_301162.G5
    OMA.P_mo_301162.card_G5 OMA.P_mo_301162.lcs3 OMA.P_mo_301162.lcs2
  set u := e.symm (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) with hu
  have h1 : u ^ 5 = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow]
    exact OMA.P_mo_301162.pow_five _)
  have h2 : (e u) ^ 5 = 1 := by rw [← map_pow, h1, map_one]
  rw [hu, MulEquiv.apply_symm_apply] at h2
  revert h2
  decide
