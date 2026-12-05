import FormalConjectures.Wikipedia.Kaplansky
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Murray's units in prime characteristic

We specialize the construction of A. G. Murray, arXiv:2106.02147, to parameters
`t = w = 0`. The four coefficients live in the Laurent algebra on three generators.
The defining group relations determine their multiplication, and Frobenius gives the
identity needed for both inverse products. Three infinite dihedral groups distinguish
the two terms that witness nontriviality.
-/

namespace Murray
open Kaplansky

def ga : PromislowGroup := PresentedGroup.of (0 : Fin 2)
def gb : PromislowGroup := PresentedGroup.of (1 : Fin 2)
def gc := ga * gb
def gx := ga ^ 2
def gy := gb ^ 2
def gz := gc ^ 2

private theorem rels : gb⁻¹ * ga * ga * gb * ga * ga = 1 ∧
    ga⁻¹ * gb * gb * ga * gb * gb = 1 := by
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  let s : Set (FreeGroup (Fin 2)) := {b⁻¹ * a * a * b * a * a, a⁻¹ * b * b * a * b * b}
  have h₁ := @PresentedGroup.one_of_mem _ s (b⁻¹ * a * a * b * a * a) (by simp [s])
  have h₂ := @PresentedGroup.one_of_mem _ s (a⁻¹ * b * b * a * b * b) (by simp [s])
  simp only [map_mul, map_inv] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem flip_of_rel {G : Type*} [Group G] (u v : G)
    (h : u⁻¹ * v * v * u * v * v = 1) : SemiconjBy u (v ^ 2) (v ^ 2)⁻¹ := by
  change u * v ^ 2 = (v ^ 2)⁻¹ * u
  calc
    u * v ^ 2 = (v ^ 2)⁻¹ * u * (u⁻¹ * v * v * u * v * v) := by simp only [pow_two]; group
    _ = (v ^ 2)⁻¹ * u := by rw [h, mul_one]

private theorem ax : SemiconjBy ga gx gx := (Commute.refl ga).pow_right 2
private theorem gb_comm_gy : SemiconjBy gb gy gy := (Commute.refl gb).pow_right 2
private theorem ay : SemiconjBy ga gy gy⁻¹ := flip_of_rel _ _ rels.2
private theorem bx : SemiconjBy gb gx gx⁻¹ := flip_of_rel _ _ rels.1

private theorem az : SemiconjBy ga gz gz⁻¹ := by
  have h₁ : gx * gb = gb * gx⁻¹ := by simpa using bx.inv_right.eq.symm
  have h₂ : gy * ga⁻¹ = ga⁻¹ * gy⁻¹ := by
    calc
      gy * ga⁻¹ = ga⁻¹ * (ga * gy) * ga⁻¹ := by group
      _ = ga⁻¹ * gy⁻¹ := by rw [ay.eq]; group
  change ga * gz = gz⁻¹ * ga
  calc
    ga * gz = (gx * gb) * ga * gb := by unfold gx gz gc; simp only [pow_two]; group
    _ = gb * ga⁻¹ * gb := by rw [h₁]; unfold gx; group
    _ = gb⁻¹ * (gy * ga⁻¹) * gb := by unfold gy; group
    _ = gz⁻¹ * ga := by rw [h₂]; unfold gy gz gc; simp only [pow_two]; group

private theorem cz : SemiconjBy gc gz gz := (Commute.refl gc).pow_right 2
private theorem bz : SemiconjBy gb gz gz⁻¹ := by
  change gb * gz = gz⁻¹ * gb
  calc
    gb * gz = ga⁻¹ * (gc * gz) := by unfold gc; group
    _ = ga⁻¹ * (gz * gc) := by rw [cz.eq]
    _ = ga⁻¹ * (ga * gz⁻¹) * gb := by rw [az.inv_right.eq]; simp [gc, mul_assoc]
    _ = gz⁻¹ * gb := by group

private theorem square_comm {G : Type*} [Group G] {a z : G}
    (h : SemiconjBy a z z⁻¹) : Commute (a^2) z := by
  change SemiconjBy (a^2) z z
  simpa [pow_two] using ((show SemiconjBy a z⁻¹ z by simpa using h.inv_right).mul_left h)
private theorem cxy : Commute gx gy := square_comm ay
private theorem cxz : Commute gx gz := square_comm az
private theorem cyz : Commute gy gz := square_comm bz

def coord (v : ℤ × ℤ × ℤ) : PromislowGroup := gx ^ v.1 * gy ^ v.2.1 * gz ^ v.2.2

theorem coord_zero : coord 0 = 1 := by simp [coord]

theorem coord_add (v w : ℤ × ℤ × ℤ) : coord (v + w) = coord v * coord w := by
  rcases v with ⟨i, j, k⟩
  rcases w with ⟨l, m, n⟩
  change gx^(i + l) * gy^(j + m) * gz^(k + n) = _
  simp only [coord, zpow_add, mul_assoc]
  rw [← (cxz.zpow_zpow l k).left_comm, ← (cxy.zpow_zpow l j).left_comm,
    ← (cyz.zpow_zpow m k).left_comm]

theorem mov_a (i j k : ℤ) : ga * coord (i, j, k) = coord (i, -j, -k) * ga := by
  simpa only [coord, inv_zpow, zpow_neg] using
    (((ax.zpow_right i).mul_right (ay.zpow_right j)).mul_right (az.zpow_right k)).eq

theorem mov_b (i j k : ℤ) : gb * coord (i, j, k) = coord (-i, j, -k) * gb := by
  simpa only [coord, inv_zpow, zpow_neg] using
    (((bx.zpow_right i).mul_right (gb_comm_gy.zpow_right j)).mul_right (bz.zpow_right k)).eq

theorem mov_c (i j k : ℤ) : gc * coord (i, j, k) = coord (-i, -j, k) * gc := by
  simp only [gc, mul_assoc, mov_b]
  rw [← mul_assoc, mov_a, neg_neg, mul_assoc]

theorem aa : ga * ga = coord (1, 0, 0) := by simp [coord, gx, pow_two]
theorem ab : ga * gb = gc := rfl
theorem ac : ga * gc = coord (1, 0, 0) * gb := by rw [← aa]; exact (mul_assoc _ _ _).symm

theorem ba : gb * ga = coord (-1, 1, -1) * gc := by
  have h : ga * gy⁻¹ = gy * ga := by simpa using ay.inv_right.eq
  calc
    gb * ga = ga⁻¹ * gz * gb⁻¹ := by unfold gz gc; simp only [pow_two]; group
    _ = gx⁻¹ * (ga * gz) * gb⁻¹ := by unfold gx; group
    _ = gx⁻¹ * gz⁻¹ * (ga * gy⁻¹) * gb := by rw [az.eq]; unfold gy; group
    _ = coord (-1, 1, -1) * gc := by
      rw [h]
      simp only [coord, zpow_neg_one, zpow_one, gc, mul_assoc]
      rw [(cyz.inv_right).left_comm]

theorem bb : gb * gb = coord (0, 1, 0) := by simp [coord, gy, pow_two]
theorem bc : gb * gc = coord (-1, 0, -1) * ga := by
  calc
    gb * gc = (gb * ga) * gb := by exact (mul_assoc _ _ _).symm
    _ = coord (-1, 1, -1) * (ga * gy) := by rw [ba]; unfold gc gy; simp only [pow_two]; group
    _ = coord (-1, 0, -1) * ga := by
      rw [ay.eq]
      have h : gy⁻¹ = coord (0, -1, 0) := by simp [coord]
      rw [h, ← mul_assoc, ← coord_add]
      rfl

theorem ca : gc * ga = coord (0, -1, 1) * gb := by
  calc
    gc * ga = ga * (gb * ga) := by exact mul_assoc _ _ _
    _ = coord (-1, -1, 1) * (ga * gc) := by rw [ba, ← mul_assoc, mov_a]; simp [mul_assoc]
    _ = coord (0, -1, 1) * gb := by rw [ac, ← mul_assoc, ← coord_add]; rfl

theorem cb : gc * gb = coord (0, -1, 0) * ga := by
  calc
    gc * gb = ga * gy := by unfold gc gy; simp only [pow_two]; group
    _ = coord (0, -1, 0) * ga := by rw [ay.eq]; simp [coord]

theorem cc : gc * gc = coord (0, 0, 1) := by simp [coord, gz, pow_two]

/-- The three variables, their inverses, and the two values of the factor h. -/
structure LaurentFrame (R : Type*) where
  x : R
  xi : R
  y : R
  yi : R
  z : R
  zi : R
  h : R
  hi : R

namespace LaurentFrame

variable {R : Type*} (v : LaurentFrame R)

def invertYZ : LaurentFrame R := ⟨v.x, v.xi, v.yi, v.y, v.zi, v.z, v.hi, v.h⟩
def invertXZ : LaurentFrame R := ⟨v.xi, v.x, v.y, v.yi, v.zi, v.z, v.hi, v.h⟩
def invertXY : LaurentFrame R := ⟨v.xi, v.x, v.yi, v.y, v.z, v.zi, v.h, v.hi⟩

variable [CommRing R]

def coeffP : R := (1 + v.x) * (1 + v.y) * (1 + v.z) * v.h
def coeffQ : R := ((1 + v.x) * (v.xi + v.yi) + (1 + v.yi) * (1 + v.zi)) * v.h
def coeffR : R := ((1 + v.yi) * (v.x + v.y) + (1 + v.x) * (1 + v.z)) * v.h
def coeffS : R := v.zi + (4 + v.x + v.xi + v.y + v.yi) * v.h
/-- The four coefficients of the proposed inverse. -/
def invP : R := v.xi * v.invertYZ.coeffP
def invQ : R := -v.xi * v.coeffQ
def invR : R := -v.yi * v.coeffR
def invS : R := v.zi * v.invertYZ.coeffS

end LaurentFrame

open LaurentFrame

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 4000000 in
theorem inverse_mul_coeffs (v : LaurentFrame R)
    (hx : v.x * v.xi = 1) (hy : v.y * v.yi = 1) (hz : v.z * v.zi = 1)
    (hh : v.zi * (1 - v.z)^2 * v.h * v.hi = v.z * v.h + v.zi * v.hi) :
    v.invP * v.coeffP + v.x * v.invQ * v.invertYZ.coeffQ +
      v.y * v.invR * v.invertXZ.coeffR + v.z * v.invS * v.invertXY.coeffS = 1 ∧
    v.invP * v.coeffQ + v.invQ * v.invertYZ.coeffP +
      v.xi * v.zi * v.invR * v.invertXZ.coeffS + v.yi * v.invS * v.invertXY.coeffR = 0 ∧
    v.invP * v.coeffR + v.x * v.invQ * v.invertYZ.coeffS +
      v.invR * v.invertXZ.coeffP + v.yi * v.z * v.invS * v.invertXY.coeffQ = 0 ∧
    v.invP * v.coeffS + v.invQ * v.invertYZ.coeffR +
      v.xi * v.y * v.zi * v.invR * v.invertXZ.coeffQ + v.invS * v.invertXY.coeffP = 0 := by
  rcases v with ⟨x, xi, y, yi, z, zi, h, hi⟩
  simp only [invP, invQ, invR, invS, coeffP, coeffQ,
    coeffR, coeffS, invertYZ, invertXZ, invertXY] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind only

set_option maxHeartbeats 4000000 in
theorem mul_inverse_coeffs (v : LaurentFrame R)
    (hx : v.x * v.xi = 1) (hy : v.y * v.yi = 1) (hz : v.z * v.zi = 1)
    (hh : v.zi * (1 - v.z)^2 * v.h * v.hi = v.z * v.h + v.zi * v.hi) :
    v.coeffP * v.invP + v.x * v.coeffQ * v.invertYZ.invQ +
      v.y * v.coeffR * v.invertXZ.invR + v.z * v.coeffS * v.invertXY.invS = 1 ∧
    v.coeffP * v.invQ + v.coeffQ * v.invertYZ.invP +
      v.xi * v.zi * v.coeffR * v.invertXZ.invS + v.yi * v.coeffS * v.invertXY.invR = 0 ∧
    v.coeffP * v.invR + v.x * v.coeffQ * v.invertYZ.invS +
      v.coeffR * v.invertXZ.invP + v.yi * v.z * v.coeffS * v.invertXY.invQ = 0 ∧
    v.coeffP * v.invS + v.coeffQ * v.invertYZ.invR +
      v.xi * v.y * v.zi * v.coeffR * v.invertXZ.invQ + v.coeffS * v.invertXY.invP = 0 := by
  rcases v with ⟨x, xi, y, yi, z, zi, h, hi⟩
  simp only [invP, invQ, invR, invS, coeffP, coeffQ,
    coeffR, coeffS, invertYZ, invertXZ, invertXY] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind only

noncomputable section

/-- Laurent polynomials, with integer triples as exponents. -/
abbrev L (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ × ℤ)
abbrev GA (p : ℕ) := MonoidAlgebra (ZMod p) PromislowGroup
abbrev basis (p : ℕ) := MonoidAlgebra.of (ZMod p) PromislowGroup
def m (p : ℕ) (v : ℤ × ℤ × ℤ) : L p := AddMonoidAlgebra.single v 1

def coordHom : Multiplicative (ℤ × ℤ × ℤ) →* PromislowGroup where
  toFun v := coord v.toAdd
  map_one' := coord_zero
  map_mul' v w := coord_add v.toAdd w.toAdd

def emb (p : ℕ) : L p →+* GA p :=
  (AddMonoidAlgebra.lift (ZMod p) (GA p) _ ((basis p).comp coordHom)).toRingHom

lemma emb_single (p : ℕ) (v : ℤ × ℤ × ℤ) (t : ZMod p) :
    emb p (AddMonoidAlgebra.single v t) = MonoidAlgebra.single (coord v) t := by
  simp [emb, coordHom, basis, MonoidAlgebra.of_apply]

lemma emb_m (p : ℕ) (v : ℤ × ℤ × ℤ) : emb p (m p v) = basis p (coord v) :=
  emb_single p v 1

lemma m_mul (p : ℕ) (v w : ℤ × ℤ × ℤ) : m p v * m p w = m p (v + w) := by
  simp [m, AddMonoidAlgebra.single_mul_single]

def flipA : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (v.1, -v.2.1, -v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

def flipB : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (-v.1, v.2.1, -v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

def flipC : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (-v.1, -v.2.1, v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

abbrev twist (p : ℕ) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ)) :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod p) f

lemma twist_m (p : ℕ) (f) (v) : twist p f (m p v) = m p (f v) := by
  simp [twist, m]

lemma basis_move (p : ℕ) (g : PromislowGroup) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ))
    (hg : ∀ v, g * coord v = coord (f v) * g) (u : L p) :
    basis p g * emb p u = emb p (twist p f u) * basis p g := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
  | single v t =>
    simp [twist, emb_single, basis, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hg]

def pack (p : ℕ) (P Q R S : L p) : GA p :=
  emb p P + emb p Q * basis p ga + emb p R * basis p gb + emb p S * basis p gc

/-- Multiplication by a coset representative acts on coefficients before multiplying representatives. -/
lemma rowTerm (p : ℕ) (g k : PromislowGroup) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ))
    (hg : ∀ v, g * coord v = coord (f v) * g) (u : L p) :
    basis p g * (emb p u * basis p k) = emb p (twist p f u) * basis p (g * k) := by
  rw [← mul_assoc, basis_move p g f hg, mul_assoc, ← map_mul]

lemma scale_pack (p : ℕ) (t P Q R S : L p) :
    emb p t * pack p P Q R S = pack p (t * P) (t * Q) (t * R) (t * S) := by
  simp only [pack, map_mul, mul_add, mul_assoc]

lemma add_pack (p : ℕ) (P Q R S E F G H : L p) :
    pack p P Q R S + pack p E F G H = pack p (P + E) (Q + F) (R + G) (S + H) := by
  simp only [pack, map_add, add_mul]
  abel

lemma row_a (p : ℕ) (P Q R S : L p) : basis p ga * pack p P Q R S =
    pack p (twist p flipA Q * m p (1, 0, 0)) (twist p flipA P)
      (twist p flipA S * m p (1, 0, 0)) (twist p flipA R) := by
  have hg : ∀ v, ga * coord v = coord (flipA v) * ga := fun v ↦ mov_a v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p ga _ flipA hg, basis_move p ga flipA hg,
    aa, ab, ac, map_mul, emb_m, mul_assoc]
  abel

lemma row_b (p : ℕ) (P Q R S : L p) : basis p gb * pack p P Q R S =
    pack p (twist p flipB R * m p (0, 1, 0)) (twist p flipB S * m p (-1, 0, -1))
      (twist p flipB P) (twist p flipB Q * m p (-1, 1, -1)) := by
  have hg : ∀ v, gb * coord v = coord (flipB v) * gb := fun v ↦ mov_b v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p gb _ flipB hg, basis_move p gb flipB hg,
    ba, bb, bc, map_mul, emb_m, mul_assoc]
  abel

lemma row_c (p : ℕ) (P Q R S : L p) : basis p gc * pack p P Q R S =
    pack p (twist p flipC S * m p (0, 0, 1)) (twist p flipC R * m p (0, -1, 0))
      (twist p flipC Q * m p (0, -1, 1)) (twist p flipC P) := by
  have hg : ∀ v, gc * coord v = coord (flipC v) * gc := fun v ↦ mov_c v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p gc _ flipC hg, basis_move p gc flipC hg,
    ca, cb, cc, map_mul, emb_m, mul_assoc]
  abel

set_option maxHeartbeats 1500000 in
lemma pack_mul (p : ℕ) (E F G H P Q R S : L p) :
    pack p E F G H * pack p P Q R S = pack p
      (E * P + m p (1, 0, 0) * F * twist p flipA Q + m p (0, 1, 0) * G * twist p flipB R +
        m p (0, 0, 1) * H * twist p flipC S)
      (E * Q + F * twist p flipA P + (m p (-1, 0, 0) * m p (0, 0, -1)) * G * twist p flipB S +
        m p (0, -1, 0) * H * twist p flipC R)
      (E * R + m p (1, 0, 0) * F * twist p flipA S + G * twist p flipB P +
        (m p (0, -1, 0) * m p (0, 0, 1)) * H * twist p flipC Q)
      (E * S + F * twist p flipA R + (m p (-1, 0, 0) * m p (0, 1, 0) * m p (0, 0, -1)) * G * twist p flipB Q +
        H * twist p flipC P) := by
  conv_lhs => lhs; unfold pack
  simp only [add_mul, mul_assoc, row_a, row_b, row_c, scale_pack, add_pack, m_mul,
    Prod.mk_add_mk, add_zero, zero_add]
  congr 1 <;> ring
/-- The characteristic - dependent identity shared by all four product coordinates. -/
lemma murray_frobenius {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (z zi : R) (hz : z * zi = 1) :
    zi * (1 - z)^2 * (1 - z)^(p - 2) * (1 - zi)^(p - 2) =
      z * (1 - z)^(p - 2) + zi * (1 - zi)^(p - 2) := by
  have hp2 := hp.out.two_le
  have fac (t : R) : t^2 * t^(p - 2) = t^p := by rw [← pow_add, show 2 + (p - 2) = p by omega]
  have hs : (-1 : R)^(p - 2) = -1 := by
    calc
      _ = (-1 : R)^p := by simpa using fac (-1)
      _ = -1 := by simpa [zero_pow hp.out.ne_zero] using sub_pow_char (p := p) (0 : R) 1
  have hinv : z * (1 - zi) = (-1) * (1 - z) := by rw [mul_sub, hz]; ring
  have hpow : z^(p - 2) * (1 - zi)^(p - 2) = -(1 - z)^(p - 2) := by
    rw [← mul_pow, hinv, mul_pow, hs, neg_one_mul]
  have hred : zi * z^p * (1 - zi)^(p - 2) = -(z * (1 - z)^(p - 2)) := by
    calc
      _ = (z * zi) * z * (z^(p - 2) * (1 - zi)^(p - 2)) := by rw [← fac z]; ring
      _ = _ := by rw [hz, hpow]; ring
  calc
    _ = zi * (1 - z)^p * (1 - zi)^(p - 2) := by rw [← fac (1 - z)]; ring
    _ = _ := by rw [sub_pow_char, one_pow]; linear_combination -hred

private lemma apply_flipA (i j k : ℤ) : flipA (i, j, k) = (i, -j, -k) := rfl
private lemma apply_flipB (i j k : ℤ) : flipB (i, j, k) = (-i, j, -k) := rfl
private lemma apply_flipC (i j k : ℤ) : flipC (i, j, k) = (-i, -j, k) := rfl

def actual (p : ℕ) : LaurentFrame (L p) :=
  ⟨m p (1, 0, 0), m p (-1, 0, 0), m p (0, 1, 0), m p (0, -1, 0), m p (0, 0, 1), m p (0, 0, -1),
    (1 - m p (0, 0, 1))^(p - 2), (1 - m p (0, 0, -1))^(p - 2)⟩

lemma pack_one (p : ℕ) {P Q R S : L p} (h : P = 1 ∧ Q = 0 ∧ R = 0 ∧ S = 0) :
    pack p P Q R S = 1 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  simp [pack]

lemma unit_products (p : ℕ) [Fact p.Prime] :
    let v := actual p
    let u := pack p v.coeffP v.coeffQ v.coeffR v.coeffS
    let w := pack p v.invP v.invQ v.invR v.invS
    u * w = 1 ∧ w * u = 1 := by
  let v := actual p
  have hx : v.x * v.xi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  have hy : v.y * v.yi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  have hz : v.z * v.zi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  let _ : CharP (L p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (L p)).injective p
  have hh := murray_frobenius p v.z v.zi hz
  constructor
  · rw [pack_mul]
    apply pack_one
    simpa only [v, actual, invP, invQ, invR, invS, coeffP, coeffQ,
      coeffR, coeffS, invertYZ, invertXZ, invertXY, map_mul, map_add, map_sub,
      map_pow, map_one, map_neg, map_ofNat, twist_m, apply_flipA, apply_flipB, apply_flipC, neg_neg, neg_zero] using
      mul_inverse_coeffs v hx hy hz hh
  · rw [pack_mul]
    apply pack_one
    simpa only [v, actual, invP, invQ, invR, invS, coeffP, coeffQ,
      coeffR, coeffS, invertYZ, invertXZ, invertXY, map_mul, map_add, map_sub,
      map_pow, map_one, map_ofNat, twist_m, apply_flipA, apply_flipB, apply_flipC, neg_neg, neg_zero] using
      inverse_mul_coeffs v hx hy hz hh


open DihedralGroup

private abbrev AffineModel := DihedralGroup 0 × DihedralGroup 0 × DihedralGroup 0

private def da : AffineModel := (r 1, sr 0, sr 0)
private def db : AffineModel := (sr 0, r 1, sr 1)

private def reprGen (i : Fin 2) : AffineModel := if i = 0 then da else db

private def affineRep : PromislowGroup →* AffineModel :=
  PresentedGroup.toGroup (f := reprGen) (by
    rintro w (rfl | hw)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      decide
    · rw [Set.mem_singleton_iff] at hw
      subst w
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      decide)

private theorem affineRep_a : affineRep ga = da :=
  PresentedGroup.toGroup.of _
private theorem affineRep_b : affineRep gb = db :=
  PresentedGroup.toGroup.of _

private def rotation (v : ℤ × ℤ × ℤ) : AffineModel :=
  (r ((2 : ZMod 0) * Int.cast (R := ZMod 0) v.1),
   r ((2 : ZMod 0) * Int.cast (R := ZMod 0) v.2.1),
   r ((2 : ZMod 0) * Int.cast (R := ZMod 0) v.2.2))

private theorem affineRep_coord (v : ℤ × ℤ × ℤ) : affineRep (coord v) = rotation v := by
  have hx : affineRep gx = (r 2, r 0, r 0) := by rw [show gx = ga^2 from rfl, map_pow, affineRep_a]; decide
  have hy : affineRep gy = (r 0, r 2, r 0) := by rw [show gy = gb^2 from rfl, map_pow, affineRep_b]; decide
  have hz : affineRep gz = (r 0, r 0, r 2) := by
    rw [show gz = (ga * gb)^2 from rfl, map_pow, map_mul, affineRep_a, affineRep_b]
    decide
  simp only [coord, map_mul, map_zpow, hx, hy, hz, rotation, Prod.pow_mk,
    Prod.mk_mul_mk, r_zpow, r_mul_r, zero_mul, add_zero, zero_add]

private theorem coord_injective : Function.Injective coord := by
  rintro ⟨i, j, k⟩ ⟨l, m, n⟩ h
  have h' := congrArg affineRep h
  simp only [affineRep_coord, rotation, Prod.mk.injEq, r.injEq] at h'
  change 2 * i = 2 * l ∧ 2 * j = 2 * m ∧ 2 * k = 2 * n at h'
  grind

private theorem coord_separate (v w : ℤ × ℤ × ℤ) (e : PromislowGroup)
    (he : e = ga ∨ e = gb ∨ e = gc) : coord v * e ≠ coord w := by
  intro hh
  have h := congrArg affineRep hh
  rcases he with rfl | rfl | rfl <;>
    simp only [map_mul, affineRep_coord, rotation, gc, affineRep_a, affineRep_b, da, db,
      Prod.mk_mul_mk, sr_mul_r, r_mul_r, r_mul_sr, sr_mul_sr, Prod.mk.injEq,
      reduceCtorEq, and_false, false_and] at h

private theorem coord_coeff (p : ℕ) [Fact p.Prime] (f : L p) (w) :
    (emb p f).coeff (coord w) = f.coeff w := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v r =>
    rw [emb_single]
    simp [Finsupp.single_apply, coord_injective.eq_iff]

private theorem other_coeff (p : ℕ) [Fact p.Prime] (f : L p) (w) (e : PromislowGroup)
    (he : e = ga ∨ e = gb ∨ e = gc) :
    (emb p f * MonoidAlgebra.of (ZMod p) PromislowGroup e).coeff (coord w) = 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      hf, hg, zero_add]
  | single v r =>
    rw [emb_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    simp [coord_separate v w e he]

/-- Multiplication by z shifts the coefficient at height k to the one at k − 1. -/
private theorem boundary_coeff (p n : ℕ) (i k : ℤ) (hi : i = 0 ∨ i = 1) (hk : k ≤ 0) :
    (((1 + m p (1, 0, 0)) * (1 + m p (0, 1, 0)) * (1 + m p (0, 0, 1))*
      (1 - m p (0, 0, 1))^n).coeff (i, 0, k)) = if k = 0 then 1 else 0 := by
  classical
  induction n generalizing k with
  | zero =>
    have hk1 : k ≠ 1 := by omega
    rcases hi with rfl | rfl <;> by_cases h : k = 0 <;>
      simp [h, m, AddMonoidAlgebra.one_def, add_mul, mul_add, Prod.mk_add_mk, Prod.zero_eq_mk, hk1, eq_comm]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]
    have step (f : L p) : (f * m p (0, 0, 1)).coeff (i, 0, k) = f.coeff (i, 0, k - 1) := by
      simp [m, Prod.neg_mk, Prod.mk_add_mk, sub_eq_add_neg]
    rw [step]
    rw [ih k hk, ih (k - 1) (by omega), if_neg (by omega : k - 1 ≠ 0), sub_zero]

theorem nontriv (p : ℕ) [Fact p.Prime] (Q R S : L p) :
    ¬ IsTrivialUnit (pack p ((1 + m p (1, 0, 0)) * (1 + m p (0, 1, 0)) * (1 + m p (0, 0, 1))*
      (1 - m p (0, 0, 1))^(p - 2)) Q R S) := by
  classical
  rintro ⟨c, g, h⟩
  have hloc (i : ℤ) (hi : i = 0 ∨ i = 1) : g = coord (i, 0, 0) := by
    by_contra hn
    have hh := congrArg (fun f : MonoidAlgebra (ZMod p) PromislowGroup => f.coeff (coord (i, 0, 0))) h
    simp only [pack, MonoidAlgebra.coeff_add, Finsupp.add_apply, coord_coeff,
      other_coeff p Q _ ga (Or.inl rfl), other_coeff p R _ gb (Or.inr (Or.inl rfl)),
      other_coeff p S _ gc (Or.inr (Or.inr rfl)), add_zero,
      boundary_coeff p (p - 2) i 0 hi le_rfl, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg hn] at hh
    exact one_ne_zero hh
  have bad := coord_injective ((hloc 0 (Or.inl rfl)).symm.trans (hloc 1 (Or.inr rfl)))
  exact (by decide : ((0, 0, 0) : ℤ × ℤ × ℤ) ≠ (1, 0, 0)) bad

end
end Murray

open Murray in
theorem OMA.solution : type_of% @Kaplansky.UnitConjecture.counterexamples.i := by
  intro p hp
  let v := actual p
  obtain ⟨hu, hw⟩ := unit_products p
  exact ⟨⟨pack p v.coeffP v.coeffQ v.coeffR v.coeffS, pack p v.invP v.invQ v.invR v.invS, hu, hw⟩,
    nontriv p v.coeffQ v.coeffR v.coeffS⟩
