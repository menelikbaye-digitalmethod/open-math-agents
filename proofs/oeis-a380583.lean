import OMAStatements.S_oeis_a380583

-- Problem: oeis-a380583
-- Credit: @yongukpark
-- Elementary proof of a(p) = 1 mod p^3 for primes p >= 7.
-- 1. Euler operator: X G' = G H mod X^(p+1), so t A_t = p sum c_m A_(t-m).
-- 2. In ZMod (p^3) the coefficients below p agree with 1 + p B + p^2 B^2 / 2,
--    B = sum_(m<p) (c_m / m) X^m, hence a(p) = c_p + (p^2/2) [X^p] B^2 and c_p = 1 + p^3.
-- 3. [X^p] B^2 mod p is a sum over a x + b y = p of e(a) e(b) / (x y), e(d) = d^2 w(d mod 4);
--    it telescopes along the Euclid step with a quadratic potential per class mod 4,
--    leaving -(71/128) sum a^4 + (76/128) sum a^2 = 0 mod p.

namespace A583
open Finset

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quadSet (p : ℕ) : Finset Quad :=
  ((Ico 1 p) ×ˢ ((Ico 1 p) ×ˢ ((Ico 1 p) ×ˢ (Ico 1 p)))).filter
    (fun t => t.1 * t.2.2.1 + t.2.1 * t.2.2.2 = p)

theorem mem_quadSet {p a b x y : ℕ} : (a, b, x, y) ∈ quadSet p ↔
    0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a * x + b * y = p := by
  simp only [quadSet, mem_filter, mem_product, mem_Ico]
  constructor
  · omega
  · rintro ⟨ha, hb, hx, hy, he⟩
    have h1 := Nat.le_mul_of_pos_right a hx
    have h2 := Nat.le_mul_of_pos_right b hy
    have h3 := Nat.le_mul_of_pos_left x ha
    have h4 := Nat.le_mul_of_pos_left y hb
    have h5 := Nat.mul_pos ha hx
    have h6 := Nat.mul_pos hb hy
    omega

/-- one Euclid step -/
def nxt : Quad → Quad
  | (a, b, x, y) => if y < x then (a, b + a, x - y, y)
      else if x < y then (a + b, b, x, y - x) else (1, 1, a, b)

def prv : Quad → Quad
  | (a, b, x, y) => if a < b then (a, b - a, x + y, y)
      else if b < a then (a - b, b, x, y + x) else (x, y, 1, 1)

theorem eq_one_of_mul {p u v : ℕ} (hp : p.Prime) (hu : 1 < u) (hv : 0 < v) (hup : u < p)
    (he : u * v = p) : False := by
  have hd : u ∣ p := ⟨v, he.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · subst h; omega
  · omega

theorem nxt_mem {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    nxt t ∈ quadSet p := by
  obtain ⟨a, b, x, y⟩ := t
  rw [mem_quadSet] at ht
  obtain ⟨ha, hb, hx, hy, he⟩ := ht
  simp only [nxt]
  split_ifs with h1 h2
  · rw [mem_quadSet]; refine ⟨ha, by omega, by omega, hy, ?_⟩
    rw [← he, Nat.mul_sub, Nat.add_mul]
    have : a * y ≤ a * x := Nat.mul_le_mul_left a h1.le
    have := Nat.mul_comm a y
    omega
  · rw [mem_quadSet]; refine ⟨by omega, hb, hx, by omega, ?_⟩
    rw [← he, Nat.mul_sub, Nat.add_mul]
    have : b * x ≤ b * y := Nat.mul_le_mul_left b h2.le
    have := Nat.mul_comm b x
    omega
  · have hxy : x = y := by omega
    subst hxy
    rw [mem_quadSet]; refine ⟨one_pos, one_pos, ha, hb, ?_⟩
    have h' : x * (a + b) = p := by rw [← he]; ring
    rcases Nat.lt_or_ge 1 x with hx1 | hx1
    · exact (eq_one_of_mul hp hx1 (by omega) (by
        have := Nat.le_mul_of_pos_right x (show 0 < a + b by omega)
        have : x ≠ p := by
          intro hxp; subst hxp
          have : x * (a + b) > x := by
            have := Nat.mul_lt_mul_of_pos_left (show 1 < a + b by omega) hx; omega
          omega
        omega) h').elim
    · have : x = 1 := by omega
      subst this; omega

theorem prv_nxt {p : ℕ} (hp : p.Prime) (t : Quad) (ht : t ∈ quadSet p) :
    prv (nxt t) = t := by
  obtain ⟨a, b, x, y⟩ := t
  rw [mem_quadSet] at ht
  obtain ⟨ha, hb, hx, hy, he⟩ := ht
  simp only [nxt]
  split_ifs with h1 h2
  · simp only [prv]; rw [if_pos (by omega)]; ext <;> simp <;> omega
  · simp only [prv]; rw [if_neg (by omega), if_pos (by omega)]; ext <;> simp <;> omega
  · have hxy : x = y := by omega
    subst hxy
    have h' : x * (a + b) = p := by rw [← he]; ring
    have hx1 : x = 1 := by
      by_contra hne
      have hd : x ∣ p := ⟨a + b, h'.symm⟩
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · exact hne h
      · subst h
        have := Nat.mul_lt_mul_of_pos_left (show 1 < a + b by omega) hx; omega
    subst hx1
    simp [prv]

theorem nxt_inj {p : ℕ} (hp : p.Prime) : Set.InjOn nxt (quadSet p : Set Quad) := by
  intro s hs t ht h
  rw [← prv_nxt hp s hs, ← prv_nxt hp t ht, h]

theorem nxt_surj {p : ℕ} (hp : p.Prime) : Set.SurjOn nxt (quadSet p : Set Quad) (quadSet p) := by
  have hmap : Set.MapsTo nxt (quadSet p : Set Quad) (quadSet p) := fun t ht => nxt_mem hp t ht
  exact (Finset.surjOn_of_injOn_of_card_le _ hmap (nxt_inj hp) le_rfl)

theorem sum_nxt {p : ℕ} (hp : p.Prime) {M : Type*} [AddCommMonoid M] (f : Quad → M) :
    ∑ t ∈ quadSet p, f (nxt t) = ∑ t ∈ quadSet p, f t := by
  apply Finset.sum_nbij nxt (fun t ht => nxt_mem hp t ht) (nxt_inj hp) (nxt_surj hp)
  intro _ _; rfl


section weights

def w (p : ℕ) [Fact p.Prime] (d : ℕ) : ZMod p := if d % 4 = 0 then (19 : ZMod p) / 16 else if d % 4 = 2 then (5 : ZMod p) / 4 else 1

def al : ℕ → ℕ → ℤ
  | 0, 1 => 71 | 0, 3 => 71 | 1, 0 => 76 | 3, 0 => 76 | 1, 1 => 71 | 3, 3 => 71
  | 1, 3 => 71 | 3, 1 => 71 | 1, 2 => 80 | 3, 2 => 80 | 2, 1 => 71 | 2, 3 => 71 | _, _ => 0
def be : ℕ → ℕ → ℤ
  | 0, 1 => -76 | 0, 3 => -76 | 1, 0 => -76 | 3, 0 => -76 | 1, 1 => -66 | 3, 3 => -66
  | 1, 3 => -62 | 3, 1 => -62 | 1, 2 => -80 | 3, 2 => -80 | 2, 1 => -80 | 2, 3 => -80 | _, _ => 0
def ga : ℕ → ℕ → ℤ
  | 0, 1 => 76 | 0, 3 => 76 | 1, 0 => 71 | 3, 0 => 71 | 1, 1 => 71 | 3, 3 => 71
  | 1, 3 => 71 | 3, 1 => 71 | 1, 2 => 71 | 3, 2 => 71 | 2, 1 => 80 | 2, 3 => 80 | _, _ => 0

def F (p : ℕ) [Fact p.Prime] (a b : ℕ) : ZMod p :=
  ((al (a % 4) (b % 4) : ZMod p) * a ^ 2 + (be (a % 4) (b % 4) : ZMod p) * a * b
    + (ga (a % 4) (b % 4) : ZMod p) * b ^ 2 - 76) / (128 : ZMod p)

theorem two_ne {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd two_pos this
  omega

theorem F_step1 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) (hab : ¬ (a % 2 = 0 ∧ b % 2 = 0)) :
    F p a (b + a) - F p a b = (a : ZMod p) * b * w p a * w p b := by
  have h2 := two_ne hp7
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  simp only [F, w]
  push_cast
  have h3 : (b + a) % 4 = (b % 4 + a % 4) % 4 := by omega
  rw [h3]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
  · first
    | (exfalso; omega)
    | (rw [ha, hb]
       simp only [al, be, ga]
       norm_num
       simp only [show (128 : ZMod p) = 2 ^ 7 by norm_num, show (16 : ZMod p) = 2 ^ 4 by norm_num,
         show (256 : ZMod p) = 2 ^ 8 by norm_num, show (4 : ZMod p) = 2 ^ 2 by norm_num]
       field_simp
       ring)

theorem F_step2 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) (hab : ¬ (a % 2 = 0 ∧ b % 2 = 0)) :
    F p (a + b) b - F p a b = (a : ZMod p) * b * w p a * w p b := by
  have h2 := two_ne hp7
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  simp only [F, w]
  push_cast
  have h3 : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
  rw [h3]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
  · first
    | (exfalso; omega)
    | (rw [ha, hb]
       simp only [al, be, ga]
       norm_num
       simp only [show (128 : ZMod p) = 2 ^ 7 by norm_num, show (16 : ZMod p) = 2 ^ 4 by norm_num,
         show (256 : ZMod p) = 2 ^ 8 by norm_num, show (4 : ZMod p) = 2 ^ 2 by norm_num]
       field_simp
       ring)

theorem F_bd {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (a b : ℕ) (hab : (a + b) % 2 = 1)
    (hb' : (b : ZMod p) = -a) :
    (a : ZMod p) ^ 2 * w p a * ((b : ZMod p) ^ 2 * w p b) =
      (a : ZMod p) ^ 2 * F p a b + (-71 * (a : ZMod p) ^ 4 + 76 * (a : ZMod p) ^ 2) / 128 := by
  have h2 := two_ne hp7
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  simp only [F, w]
  rw [hb']
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
  · first
    | (exfalso; omega)
    | (rw [ha, hb]
       simp only [al, be, ga]
       norm_num
       simp only [show (128 : ZMod p) = 2 ^ 7 by norm_num, show (16 : ZMod p) = 2 ^ 4 by norm_num,
         show (256 : ZMod p) = 2 ^ 8 by norm_num, show (4 : ZMod p) = 2 ^ 2 by norm_num]
       field_simp
       ring)

theorem F_one {p : ℕ} [Fact p.Prime] : F p 1 1 = 0 := by
  simp only [F, al, be, ga]; norm_num


def weight (p : ℕ) [Fact p.Prime] (t : Quad) : ZMod p :=
  ((t.1 : ZMod p) ^ 2 * w p t.1) * ((t.2.1 : ZMod p) ^ 2 * w p t.2.1) /
    ((t.2.2.1 : ZMod p) * t.2.2.2)

def pot (p : ℕ) [Fact p.Prime] (t : Quad) : ZMod p :=
  -((t.1 : ZMod p) / t.2.2.2) ^ 2 * F p t.1 t.2.1

def bdry (p : ℕ) [Fact p.Prime] (a : ℕ) : ZMod p :=
  (-71 * (a : ZMod p) ^ 4 + 76 * (a : ZMod p) ^ 2) / 128

theorem cast_ne {p : ℕ} [Fact p.Prime] {n : ℕ} (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

theorem inc {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (t : Quad) (ht : t ∈ quadSet p) :
    weight p t = pot p (nxt t) - pot p t + (if t.2.2.1 = t.2.2.2 then bdry p t.1 else 0) := by
  obtain ⟨a, b, x, y⟩ := t
  have ht' := ht
  rw [mem_quadSet] at ht'
  obtain ⟨ha, hb, hx, hy, he⟩ := ht'
  have hlt := (mem_quadSet.mpr ⟨ha, hb, hx, hy, he⟩)
  simp only [quadSet, mem_filter, mem_product, mem_Ico] at hlt
  have hrel : (a : ZMod p) * x + b * y = 0 := by
    have : ((a * x + b * y : ℕ) : ZMod p) = 0 := by rw [he]; exact ZMod.natCast_self p
    exact_mod_cast this
  have hx0 : (x : ZMod p) ≠ 0 := cast_ne hx (by omega)
  have hy0 : (y : ZMod p) ≠ 0 := cast_ne hy (by omega)
  have hbx : (b : ZMod p) = -(a * x) / y := by
    field_simp; linear_combination hrel
  have hcop : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have : 2 ∣ p := by
      rw [← he]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _) (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h2) _)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 this
    omega
  simp only [nxt, weight, pot]
  rcases lt_trichotomy x y with hlt' | hxy' | hgt
  · -- x < y
    rw [if_neg (by omega), if_pos hlt', if_neg (by omega)]
    dsimp only
    have hyx : ((y - x : ℕ) : ZMod p) = y - x := by push_cast [Nat.cast_sub hlt'.le]; ring
    have hyx0 : (y : ZMod p) - x ≠ 0 := by
      rw [← hyx]; exact cast_ne (by omega) (by omega)
    have hs := F_step2 hp7 a b hcop
    have hr : ((a + b : ℕ) : ZMod p) / ((y - x : ℕ) : ZMod p) = a / y := by
      rw [hyx, div_eq_div_iff hyx0 hy0]; push_cast; rw [hbx]; field_simp; ring
    simp only [add_zero]
    rw [hr, show F p (a + b) b = F p a b + (a : ZMod p) * b * w p a * w p b by rw [← hs]; ring]
    rw [hbx]
    field_simp
    ring
  · -- x = y, so x = y = 1
    subst hxy'
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl]
    dsimp only
    have hx1 : x = 1 := by
      by_contra hne
      have h' : x * (a + b) = p := by rw [← he]; ring
      have hd : x ∣ p := ⟨a + b, h'.symm⟩
      rcases (Nat.dvd_prime hp.out).1 hd with h | h
      · exact hne h
      · subst h
        have := Nat.mul_lt_mul_of_pos_left (show 1 < a + b by omega) hx; omega
    subst hx1
    have hab : a + b = p := by simpa using he
    have hodd : (a + b) % 2 = 1 := by
      rw [hab]; exact Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    have hb' : (b : ZMod p) = -a := by
      have : ((a + b : ℕ) : ZMod p) = 0 := by rw [hab]; exact ZMod.natCast_self p
      push_cast at this; linear_combination this
    have hb0 : (b : ZMod p) ≠ 0 := cast_ne hb (by omega)
    have hbd := F_bd hp7 a b hodd hb'
    simp only [F_one, Nat.cast_one, div_one, mul_one, mul_zero, sub_zero, zero_sub, bdry]
    rw [hbd]
    ring
  · -- y < x
    rw [if_pos hgt, if_neg (by omega)]
    dsimp only
    have hxy : ((x - y : ℕ) : ZMod p) = x - y := by push_cast [Nat.cast_sub hgt.le]; ring
    have hs := F_step1 hp7 a b hcop
    simp only [hxy, add_zero]
    rw [show F p a (b + a) = F p a b + (a : ZMod p) * b * w p a * w p b by rw [← hs]; ring]
    rw [hbx]
    field_simp
    ring

theorem sum_weight {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ t ∈ quadSet p, weight p t = ∑ a ∈ Ico 1 p, bdry p a := by
  rw [Finset.sum_congr rfl (fun t ht => inc hp7 t ht), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_nxt hp.out, sub_self, zero_add, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun t => t.1) (fun a => (a, p - a, 1, 1))
  · intro t ht
    simp only [mem_filter, quadSet, mem_product, mem_Ico, mem_coe] at ht ⊢
    omega
  · intro a ha
    simp only [mem_filter, mem_coe, mem_Ico] at ha ⊢
    exact ⟨mem_quadSet.mpr ⟨by omega, by omega, one_pos, one_pos, by omega⟩, by simp⟩
  · intro t ht
    obtain ⟨a, b, x, y⟩ := t
    simp only [mem_filter, mem_coe] at ht
    obtain ⟨ht, hxy⟩ := ht
    rw [mem_quadSet] at ht
    obtain ⟨ha, hb, hx, hy, he⟩ := ht
    subst hxy
    have hx1 : x = 1 := by
      by_contra hne
      have h' : x * (a + b) = p := by rw [← he]; ring
      have hd : x ∣ p := ⟨a + b, h'.symm⟩
      rcases (Nat.dvd_prime hp.out).1 hd with h | h
      · exact hne h
      · subst h
        have := Nat.mul_lt_mul_of_pos_left (show 1 < a + b by omega) hx; omega
    subst hx1
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · intro a _; rfl
  · intro t _; rfl

theorem psum {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (hk1 : 1 ≤ k) (hk : k < p - 1) :
    ∑ a ∈ Ico 1 p, (a : ZMod p) ^ k = 0 := by
  have h1 : ∑ x : ZMod p, x ^ k = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [ZMod.card]; exact hk)
  have h2 : ∑ x : ZMod p, x ^ k = ∑ a ∈ range p, (a : ZMod p) ^ k := by
    apply Finset.sum_nbij' (fun x : ZMod p => x.val) (fun a : ℕ => (a : ZMod p))
    · intro x _; simp only [mem_coe, mem_range]; exact ZMod.val_lt x
    · intro a _; simp
    · intro x _; simp
    · intro a ha; simp only [mem_coe, mem_range] at ha; exact ZMod.val_cast_of_lt ha
    · intro x _; simp
  rw [h2, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos] at h1
  simpa [zero_pow (by omega : k ≠ 0)] using h1

theorem quad_sum_zero {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ t ∈ quadSet p, weight p t = 0 := by
  rw [sum_weight hp7]
  simp only [bdry, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [psum 4 (by norm_num) (by omega), psum 2 (by norm_num) (by omega)]
  simp

end weights

open Polynomial Finset

section ode
variable {R : Type*} [CommRing R]

/-- Euler operator `X d/dX`. -/
noncomputable def E (f : R[X]) : R[X] := X * derivative f

theorem E_mul (f g : R[X]) : E (f * g) = E f * g + f * E g := by
  simp only [E, derivative_mul]; ring

theorem E_sub (f g : R[X]) : E (f - g) = E f - E g := by
  simp only [E, derivative_sub]; ring

theorem E_one : E (1 : R[X]) = 0 := by simp [E]

theorem E_X_pow (m : ℕ) : E (X ^ m : R[X]) = C (m : R) * X ^ m := by
  rcases m with _ | m
  · simp [E]
  · simp only [E, derivative_X_pow]; push_cast; ring

theorem E_pow (f : R[X]) (m : ℕ) : E (f ^ m) = C (m : R) * f ^ (m - 1) * E f := by
  simp only [E, derivative_pow]; ring

theorem coeff_E (f : R[X]) (t : ℕ) : (E f).coeff t = (t : R) * f.coeff t := by
  rcases t with _ | t
  · simp [E]
  · simp only [E, coeff_X_mul, coeff_derivative]; push_cast; ring

/-- logarithmic derivative relation modulo `X ^ N` -/
def LD (N : ℕ) (f h : R[X]) : Prop := X ^ N ∣ E f - f * h

theorem LD_mul {N : ℕ} {f g h k : R[X]} (h1 : LD N f h) (h2 : LD N g k) :
    LD N (f * g) (h + k) := by
  unfold LD at *
  have : E (f * g) - f * g * (h + k) = (E f - f * h) * g + f * (E g - g * k) := by
    rw [E_mul]; ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

theorem LD_one {N : ℕ} : LD N (1 : R[X]) 0 := by simp [LD, E_one]

theorem LD_pow {N : ℕ} {f h : R[X]} (h1 : LD N f h) (m : ℕ) : LD N (f ^ m) (C (m : R) * h) := by
  induction m with
  | zero => simpa using (LD_one (R := R) (N := N))
  | succ m ih =>
    have := LD_mul ih h1
    rw [pow_succ]; convert this using 1; push_cast; simp only [C_add, C_1]; ring

theorem LD_prod {N : ℕ} {ι : Type*} (s : Finset ι) (f h : ι → R[X])
    (hf : ∀ i ∈ s, LD N (f i) (h i)) : LD N (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LD_one (R := R) (N := N))
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact LD_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem E_dvd {N : ℕ} {q : R[X]} (hq : X ^ N ∣ q) : X ^ N ∣ E q := by
  obtain ⟨r, rfl⟩ := hq
  rw [E_mul, E_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_right _ _)

theorem LD_congr {N : ℕ} {f g h : R[X]} (hfg : X ^ N ∣ f - g) (h1 : LD N f h) : LD N g h := by
  unfold LD at *
  have : E g - g * h = (E f - f * h) - E (f - g) + (f - g) * h := by rw [E_sub]; ring
  rw [this]
  exact dvd_add (dvd_sub h1 (E_dvd hfg)) (dvd_mul_of_dvd_left hfg _)

/-- truncated geometric series `∑_{j < N} X^(k j)` -/
noncomputable def S (N k : ℕ) : R[X] := ∑ j ∈ range N, X ^ (k * j)

theorem S_mul (N k : ℕ) : (1 - X ^ k) * (S N k : R[X]) = 1 - X ^ (k * N) := by
  have := geom_sum_mul (X ^ k : R[X]) N
  simp only [S, ← pow_mul] at *
  rw [show (1 - X ^ k) * ∑ j ∈ range N, (X : R[X]) ^ (k * j) =
    -((∑ j ∈ range N, (X : R[X]) ^ (k * j)) * (X ^ k - 1)) by ring, this]
  ring

theorem dvd_X_pow_of_le {N M : ℕ} (h : N ≤ M) : (X ^ N : R[X]) ∣ X ^ M := pow_dvd_pow X h

theorem LD_S {N k : ℕ} (hk : 1 ≤ k) : LD N (S N k : R[X]) (C (k : R) * X ^ k * S N k) := by
  unfold LD
  set D := E (S N k : R[X]) - S N k * (C (k : R) * X ^ k * S N k)
  have hSm := S_mul (R := R) N k
  have hE : (1 - X ^ k) * E (S N k : R[X]) = C (k : R) * X ^ k * S N k - C ((k * N : ℕ) : R) * X ^ (k * N) := by
    have h1 := congrArg E hSm
    rw [E_mul, E_sub, E_sub, E_one, E_X_pow, E_X_pow] at h1
    linear_combination h1
  have hD : (1 - X ^ k) * D = X ^ (k * N) * (C (k : R) * X ^ k * S N k - C ((k * N : ℕ) : R)) := by
    simp only [D]
    linear_combination hE - (C (k : R) * X ^ k * S N k) * hSm
  have hkN : N ≤ k * N := Nat.le_mul_of_pos_left N hk
  have : D = S N k * ((1 - X ^ k) * D) + X ^ (k * N) * D := by
    linear_combination (-D) * hSm
  rw [this, hD]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_X_pow_of_le hkN) _) _)
    (dvd_mul_of_dvd_left (dvd_X_pow_of_le hkN) _)

theorem LD_one_sub {N m : ℕ} (hm : 1 ≤ m) :
    LD N (1 - X ^ m : R[X]) (-(C (m : R) * X ^ m * S N m)) := by
  unfold LD
  have hSm := S_mul (R := R) N m
  have : E (1 - X ^ m : R[X]) - (1 - X ^ m) * -(C (m : R) * X ^ m * S N m) =
      -(C (m : R) * X ^ m * X ^ (m * N)) := by
    rw [E_sub, E_one, E_X_pow]; linear_combination (C (m : R) * X ^ m) * hSm
  rw [this]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_X_pow_of_le (Nat.le_mul_of_pos_left N hm)) _)

/-- log-derivative of the factor `(1 + X^(2k)) S_k` -/
noncomputable def hfac (N k : ℕ) : R[X] :=
  C (k : R) * X ^ k * S N k + C ((2 * k : ℕ) : R) * X ^ (2 * k) * S N (2 * k)
    - C ((4 * k : ℕ) : R) * X ^ (4 * k) * S N (4 * k)

theorem LD_fac {N k : ℕ} (hk : 1 ≤ k) :
    LD N ((1 + X ^ (2 * k)) * S N k : R[X]) (hfac N k) := by
  have h1 := LD_mul (LD_mul (LD_S (R := R) (N := N) hk) (LD_S (R := R) (N := N) (k := 2 * k) (by omega)))
    (LD_one_sub (R := R) (N := N) (m := 4 * k) (by omega))
  have hcong : X ^ N ∣ S N k * S N (2 * k) * (1 - X ^ (4 * k)) - (1 + X ^ (2 * k)) * (S N k : R[X]) := by
    have h2 := S_mul (R := R) N (2 * k)
    have : S N k * S N (2 * k) * (1 - X ^ (4 * k)) - (1 + X ^ (2 * k)) * (S N k : R[X]) =
        -(X ^ (2 * k * N) * ((1 + X ^ (2 * k)) * S N k)) := by
      rw [show 4 * k = 2 * k + 2 * k by ring, pow_add]
      linear_combination (S N k * (1 + X ^ (2 * k))) * h2
    rw [this]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_X_pow_of_le (by nlinarith)) _)
  have := LD_congr hcong h1
  convert this using 1
  simp only [hfac]; ring

end ode

section cx
open Polynomial Finset
variable {R : Type*} [CommRing R]
theorem coeff_XS {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m < N) :
    (X ^ k * S N k : R[X]).coeff m = if k ∣ m then 1 else 0 := by
  simp only [S, mul_sum, ← pow_add, finsetSum_coeff, coeff_X_pow]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hq : 1 ≤ q := by
      rcases q with _ | q
      · simp at hm
      · omega
    rw [Finset.sum_eq_single (q - 1)]
    · rw [if_pos]; rw [Nat.mul_sub, mul_one]; have := Nat.le_mul_of_pos_right k hq; omega
    · intro j _ hj
      rw [if_neg]
      intro h
      apply hj
      have : k * q = k * (j + 1) := by rw [h]; ring
      have := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
    · intro h
      exfalso; apply h
      rw [mem_range]
      have := Nat.le_mul_of_pos_left q (show 0 < k by omega)
      omega
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    apply hd
    exact ⟨j + 1, by rw [h]; ring⟩

end cx



/-- the integer coefficients `c_m` of the log-derivative -/
def cz (n m : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, (if k ∣ m then (k : ℤ) ^ 3 else 0) + ∑ k ∈ Icc 1 n, (if 2 * k ∣ m then 2 * (k : ℤ) ^ 3 else 0)
    - ∑ k ∈ Icc 1 n, (if 4 * k ∣ m then 4 * (k : ℤ) ^ 3 else 0)

theorem reindex {M : Type*} [AddCommMonoid M] (n m c : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) (hmn : m ≤ n)
    (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, (if c * k ∣ m then f k else 0) = ∑ d ∈ m.divisors.filter (c ∣ ·), f (d / c) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun k => c * k) (fun d => d / c)
  · intro k hk
    simp only [mem_coe, mem_filter, mem_Icc, Nat.mem_divisors] at hk ⊢
    exact ⟨⟨hk.2, by omega⟩, dvd_mul_right c k⟩
  · intro d hd
    simp only [mem_coe, mem_filter, mem_Icc, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, -⟩, q, rfl⟩ := hd
    have hq : 0 < q := by
      rcases q with _ | q
      · simp at hdm; omega
      · omega
    rw [Nat.mul_div_cancel_left q (by omega)]
    have := Nat.le_of_dvd (by omega) hdm
    have := Nat.le_mul_of_pos_left q (show 0 < c by omega)
    exact ⟨⟨hq, by omega⟩, hdm⟩
  · intro k _; exact Nat.mul_div_cancel_left k (by omega)
  · intro d hd
    simp only [mem_coe, mem_filter] at hd
    exact Nat.mul_div_cancel' hd.2
  · intro k _; rw [Nat.mul_div_cancel_left k (by omega)]

theorem w_eq {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (d : ℕ) :
    w p d = 1 + (if 2 ∣ d then (1 : ZMod p) / 4 else 0) - (if 4 ∣ d then (1 : ZMod p) / 16 else 0) := by
  have h2' := two_ne hp7
  simp only [w]
  rw [show (16 : ZMod p) = 2 ^ 4 by norm_num, show (4 : ZMod p) = 2 ^ 2 by norm_num]
  have h4 : 4 ∣ d ↔ d % 4 = 0 := Nat.dvd_iff_mod_eq_zero
  have h2 : 2 ∣ d ↔ d % 4 = 0 ∨ d % 4 = 2 := by omega
  by_cases ha : d % 4 = 0
  · rw [if_pos ha, if_pos (h2.2 (Or.inl ha)), if_pos (h4.2 ha)]; field_simp; ring
  · by_cases hb : d % 4 = 2
    · rw [if_neg ha, if_pos hb, if_pos (h2.2 (Or.inr hb)), if_neg (fun h => ha (h4.1 h))]; field_simp; ring
    · rw [if_neg ha, if_neg hb, if_neg (by tauto), if_neg (fun h => ha (h4.1 h))]; ring

theorem cz_cast {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : 1 ≤ m) (hmp : m < p) :
    (cz p m : ZMod p) = ∑ d ∈ m.divisors, (d : ZMod p) ^ 3 * w p d := by
  have h2 := two_ne hp7
  unfold cz
  rw [Int.cast_sub, Int.cast_add]
  have e1 := reindex (M := ZMod p) p m 1 le_rfl hm hmp.le (fun k => (k : ZMod p) ^ 3)
  have e2 := reindex (M := ZMod p) p m 2 (by norm_num) hm hmp.le (fun k => 2 * (k : ZMod p) ^ 3)
  have e4 := reindex (M := ZMod p) p m 4 (by norm_num) hm hmp.le (fun k => 4 * (k : ZMod p) ^ 3)
  simp only [one_mul, Nat.div_one] at e1
  have c1 : ∀ k : ℕ, ((if k ∣ m then (k : ℤ) ^ 3 else 0 : ℤ) : ZMod p) =
      if 1 * k ∣ m then (k : ZMod p) ^ 3 else 0 := by intro k; rw [one_mul]; split_ifs <;> simp
  have c2 : ∀ k : ℕ, ((if 2 * k ∣ m then 2 * (k : ℤ) ^ 3 else 0 : ℤ) : ZMod p) =
      if 2 * k ∣ m then 2 * (k : ZMod p) ^ 3 else 0 := by intro k; split_ifs <;> simp
  have c4 : ∀ k : ℕ, ((if 4 * k ∣ m then 4 * (k : ℤ) ^ 3 else 0 : ℤ) : ZMod p) =
      if 4 * k ∣ m then 4 * (k : ZMod p) ^ 3 else 0 := by intro k; split_ifs <;> simp
  simp only [Int.cast_sum, c1, c2, c4]
  rw [show (∑ k ∈ Icc 1 p, if 1 * k ∣ m then (k : ZMod p) ^ 3 else 0) =
      ∑ d ∈ m.divisors.filter (1 ∣ ·), (d : ZMod p) ^ 3 by simpa using e1, e2, e4]
  simp only [w_eq hp7, mul_add, mul_sub, mul_one, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
    ← sum_filter]
  simp only [one_dvd, filter_true_of_mem (fun _ _ => trivial)]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro d hd
    obtain ⟨q, rfl⟩ := (mem_filter.mp hd).2
    rw [Nat.mul_div_cancel_left q (by norm_num)]
    push_cast
    rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]
    field_simp
  · apply sum_congr rfl
    intro d hd
    obtain ⟨q, rfl⟩ := (mem_filter.mp hd).2
    rw [Nat.mul_div_cancel_left q (by norm_num)]
    push_cast
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]
    field_simp
    ring

theorem cz_prime {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) : cz p p = 1 + (p : ℤ) ^ 3 := by
  have hodd : ¬ 2 ∣ p := by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 h; omega
  unfold cz
  have e1 := reindex (M := ℤ) p p 1 le_rfl (by omega) le_rfl (fun k => (k : ℤ) ^ 3)
  simp only [one_mul, Nat.div_one] at e1
  rw [e1, reindex p p 2 (by norm_num) (by omega) le_rfl,
    reindex p p 4 (by norm_num) (by omega) le_rfl]
  rw [Nat.Prime.divisors hp.out]
  have h1p : (1 : ℕ) ≠ p := by omega
  have f2 : ({1, p} : Finset ℕ).filter (2 ∣ ·) = ∅ := by
    ext d; simp only [mem_filter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h⟩
    · omega
    · exact hodd h
  have f4 : ({1, p} : Finset ℕ).filter (4 ∣ ·) = ∅ := by
    ext d; simp only [mem_filter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h⟩
    · omega
    · exact hodd (dvd_trans (by norm_num) h)
  rw [f2, f4]
  simp only [one_dvd, filter_true_of_mem (fun _ _ => trivial), Nat.div_one, sum_empty, add_zero,
    sub_zero]
  rw [sum_pair h1p]
  push_cast; ring

/-- `c_m / m` as a divisor sum over pairs `(d, j)` with `d * j = m` -/
theorem cz_div {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : 1 ≤ m) (hmp : m < p) :
    (cz p m : ZMod p) * (m : ZMod p)⁻¹ =
      ∑ q ∈ m.divisorsAntidiagonal, (q.1 : ZMod p) ^ 2 * w p q.1 / q.2 := by
  rw [cz_cast hp7 m hm hmp, Nat.sum_divisorsAntidiagonal (fun a b => (a : ZMod p) ^ 2 * w p a / b),
    sum_mul]
  apply sum_congr rfl
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hq0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd0
  have hm' : (m : ZMod p) = d * (m / d : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdm]
  have hqp : m / d < p := lt_of_le_of_lt (Nat.div_le_self m d) hmp
  have hdp : d < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdm) hmp
  have h1 := cast_ne (p := p) hq0 hqp
  have h2 := cast_ne (p := p) hd0 hdp
  rw [hm']
  field_simp

theorem conv_eq {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ i ∈ Ico 1 p, ((cz p i : ZMod p) * (i : ZMod p)⁻¹) * ((cz p (p - i) : ZMod p) * ((p - i : ℕ) : ZMod p)⁻¹)
      = ∑ t ∈ quadSet p, weight p t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := quadSet p) (t := Ico 1 p) (g := fun t => t.1 * t.2.2.1)]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    rw [cz_div hp7 i hi'.1 hi'.2, cz_div hp7 (p - i) (by omega) (by omega), sum_mul_sum, ← sum_product']
    symm
    apply Finset.sum_nbij' (fun t => ((t.1, t.2.2.1), (t.2.1, t.2.2.2)))
      (fun u => (u.1.1, u.2.1, u.1.2, u.2.2))
    · rintro ⟨a, b, x, y⟩ ht
      simp only [mem_coe, mem_filter] at ht
      obtain ⟨ht, hax⟩ := ht
      rw [mem_quadSet] at ht
      simp only [mem_coe, mem_product, Nat.mem_divisorsAntidiagonal]
      omega
    · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ hu
      simp only [mem_coe, mem_product, Nat.mem_divisorsAntidiagonal] at hu
      simp only [mem_coe, mem_filter, mem_quadSet]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
      have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h1; omega)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h3; omega)
      have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at h3; omega)
      exact ⟨⟨ha, hb, hx, hy, by omega⟩, h1⟩
    · rintro ⟨a, b, x, y⟩ _; rfl
    · rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩ _; rfl
    · rintro ⟨a, b, x, y⟩ _
      simp only [weight]
      rw [div_mul_div_comm]
  · rintro ⟨a, b, x, y⟩ ht
    rw [mem_quadSet] at ht
    obtain ⟨ha, hb, hx, hy, he⟩ := ht
    simp only [mem_Ico]
    have := Nat.mul_pos ha hx
    have := Nat.mul_pos hb hy
    omega


section assemble
open Polynomial

theorem E_C {R : Type*} [CommRing R] (a : R) : E (C a) = 0 := by simp [E]

theorem E_Cmul {R : Type*} [CommRing R] (a : R) (f : R[X]) : E (C a * f) = C a * E f := by
  rw [E_mul, E_C]; ring

theorem E_add {R : Type*} [CommRing R] (f g : R[X]) : E (f + g) = E f + E g := by
  simp only [E, derivative_add]; ring

theorem E_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by
  simp only [E, derivative_sum, Finset.mul_sum]

theorem E_map {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) (f : R[X]) :
    E (f.map φ) = (E f).map φ := by
  simp [E, Polynomial.derivative_map, Polynomial.map_mul]

theorem LD_map {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) {N : ℕ} {f h : R[X]}
    (hl : LD N f h) : LD N (f.map φ) (h.map φ) := by
  unfold LD at *
  have := Polynomial.map_dvd φ hl
  simpa [Polynomial.map_sub, Polynomial.map_mul, E_map, Polynomial.map_pow] using this

theorem LD_coeff {R : Type*} [CommRing R] {N : ℕ} {f h : R[X]} (hl : LD N f h) {t : ℕ}
    (ht : t < N) : (t : R) * f.coeff t = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal t, f.coeff q.1 * h.coeff q.2 := by
  have := (Polynomial.X_pow_dvd_iff.mp hl) t ht
  rw [coeff_sub, coeff_E, coeff_mul] at this
  exact sub_eq_zero.mp this

noncomputable def Gz (n : ℕ) : ℤ[X] := ∏ k ∈ Finset.Icc 1 n, ((1 + X ^ (2 * k)) * S (n + 1) k) ^ (k ^ 2)

noncomputable def Hz (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.Icc 1 n, C ((k ^ 2 : ℕ) : ℤ) * hfac (n + 1) k

theorem LD_G (n : ℕ) : LD (n + 1) (Gz n ^ n) (C (n : ℤ) * Hz n) := by
  apply LD_pow
  unfold Gz Hz
  apply LD_prod
  intro k hk
  exact LD_pow (LD_fac (Finset.mem_Icc.mp hk).1) (k ^ 2)

theorem coeff_CXS {R : Type*} [CommRing R] (c : R) {N k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m < N) :
    (C c * X ^ k * S N k : R[X]).coeff m = if k ∣ m then c else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_XS hk hm hmN]; split_ifs <;> simp

theorem Hz_coeff (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : (Hz n).coeff m = cz n m := by
  simp only [Hz, finsetSum_coeff, coeff_C_mul, hfac, coeff_add, coeff_sub]
  simp only [cz, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [coeff_CXS _ hk1 hm (by omega), coeff_CXS _ (by omega) hm (by omega),
    coeff_CXS _ (by omega) hm (by omega)]
  split_ifs <;> push_cast <;> ring

theorem Hz_coeff0 (n : ℕ) : (Hz n).coeff 0 = 0 := by
  simp only [Hz, finsetSum_coeff, coeff_C_mul, hfac, coeff_add, coeff_sub, mul_assoc,
    coeff_X_pow_mul']
  apply Finset.sum_eq_zero
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem eval_S (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) : (S N k : ℤ[X]).eval 0 = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [S, eval_finset_sum, eval_pow, eval_X]
  rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero]
  rw [Finset.sum_eq_zero (fun j _ => zero_pow (by positivity)), zero_add]

theorem G_coeff0 (n : ℕ) : (Gz n ^ n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow, Gz, eval_prod]
  rw [Finset.prod_eq_one, one_pow]
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [eval_pow, eval_mul, eval_S _ _ (by omega) hk1]
  simp [zero_pow (show 2 * k ≠ 0 by omega)]

theorem map_g (n : ℕ) : (OMA.S_oeis_a380583.g n).map (Nat.castRingHom ℤ) = Gz n := by
  simp [OMA.S_oeis_a380583.g, Gz, S, Polynomial.map_prod, Polynomial.map_sum]

theorem a_cast (n : ℕ) : ((OMA.S_oeis_a380583.a n : ℕ) : ℤ) = (Gz n ^ n).coeff n := by
  rw [← map_g, ← Polynomial.map_pow, coeff_map]
  rfl

/-- the exact integer recurrence at the top coefficient -/
theorem top_rec (p : ℕ) (hp : 0 < p) :
    (Gz p ^ p).coeff p = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, (Gz p ^ p).coeff q.1 * (Hz p).coeff q.2 := by
  have h := LD_coeff (LD_G p) (show p < p + 1 by omega)
  simp only [coeff_C_mul] at h
  have h' : (p : ℤ) * (Gz p ^ p).coeff p =
      (p : ℤ) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, (Gz p ^ p).coeff q.1 * (Hz p).coeff q.2 := by
    rw [h, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne') h'

section modp3
variable (p : ℕ) [hp : Fact p.Prime]

abbrev Rr := ZMod (p ^ 3)

theorem cop (m : ℕ) (h1 : 1 ≤ m) (hm : m < p) : Nat.Coprime m (p ^ 3) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h; have := Nat.le_of_dvd (by omega) h; omega

theorem inv_mul (m : ℕ) (h1 : 1 ≤ m) (hm : m < p) : (m : Rr p) * (m : Rr p)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one m (cop p m h1 hm)

theorem p3 : (p : Rr p) ^ 3 = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 3)

noncomputable def cc (m : ℕ) : Rr p := (cz p m : Rr p)

noncomputable def Bp : (Rr p)[X] := ∑ m ∈ Finset.Ico 1 p, C (cc p m * (m : Rr p)⁻¹) * X ^ m

noncomputable def Th : (Rr p)[X] := ∑ m ∈ Finset.Ico 1 p, C (cc p m) * X ^ m

theorem E_Bp : E (Bp p) = Th p := by
  rw [Bp, Th, E_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_Ico.mp hm
  rw [E_Cmul, E_X_pow, ← mul_assoc, ← C_mul, mul_assoc, mul_comm _ (m : Rr p), inv_mul p m hm'.1 hm'.2,
    mul_one]

theorem coeff_Bp (i : ℕ) : (Bp p).coeff i = if i ∈ Finset.Ico 1 p then cc p i * (i : Rr p)⁻¹ else 0 := by
  simp only [Bp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem coeff_Th (i : ℕ) : (Th p).coeff i = if i ∈ Finset.Ico 1 p then cc p i else 0 := by
  simp only [Th, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

noncomputable def i2 : Rr p := ((2 : ℕ) : Rr p)⁻¹

noncomputable def K : (Rr p)[X] := 1 + C (p : Rr p) * Bp p + C ((p : Rr p) ^ 2 * i2 p) * Bp p ^ 2

theorem two_inv (hp7 : 7 ≤ p) : (2 : Rr p) * i2 p = 1 := by
  have := inv_mul p 2 (by norm_num) (by omega); simpa [i2] using this

theorem E_K (hp7 : 7 ≤ p) : E (K p) = K p * (C (p : Rr p) * Th p) := by
  have h2 : C (2 : Rr p) * C (i2 p) = 1 := by rw [← C_mul, two_inv p hp7, C_1]
  have h3 : C (p : Rr p) ^ 3 = 0 := by rw [← C_pow, p3, C_0]
  rw [K, E_add, E_add, E_one, E_Cmul, E_Cmul, E_pow, E_Bp]
  simp only [C_mul, C_pow, Nat.cast_ofNat]
  linear_combination (C (p : Rr p) ^ 2 * Bp p * Th p) * h2 - (C (i2 p) * Bp p ^ 2 * Th p) * h3

theorem K_coeff0 : (K p).coeff 0 = 1 := by
  simp [K, coeff_Bp, pow_two, mul_coeff_zero]

/-- the coefficients of `G^p` below `p` agree with those of `K` in `ZMod (p^3)` -/
theorem A_eq_K (hp7 : 7 ≤ p) : ∀ t < p, (((Gz p ^ p).coeff t : ℤ) : Rr p) = (K p).coeff t := by
  have hLD := LD_map (Int.castRingHom (Rr p)) (LD_G p)
  have hK : LD (p + 1) (K p) (C (p : Rr p) * Th p) := by
    unfold LD; rw [E_K p hp7, sub_self]; exact dvd_zero _
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htp
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [G_coeff0, K_coeff0]; simp
    · have hmapH : (C (p : ℤ) * Hz p).map (Int.castRingHom (Rr p)) = C (p : Rr p) * (Hz p).map (Int.castRingHom (Rr p)) := by
        simp [Polynomial.map_mul]
      have e1 := LD_coeff hLD (show t < p + 1 by omega)
      have e2 := LD_coeff hK (show t < p + 1 by omega)
      have hsum : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal t, ((Gz p ^ p).map (Int.castRingHom (Rr p))).coeff q.1 *
            ((C (p : ℤ) * Hz p).map (Int.castRingHom (Rr p))).coeff q.2 =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal t, (K p).coeff q.1 * (C (p : Rr p) * Th p).coeff q.2 := by
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        dsimp only
        rw [hmapH, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, coeff_C_mul]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [Hz_coeff0, coeff_Th]
        · rw [ih i (by omega) (by omega), Hz_coeff p j hj (by omega), coeff_Th,
            if_pos (Finset.mem_Ico.mpr ⟨hj, by omega⟩)]
          simp [cc]
      have hu := inv_mul p t ht0 htp
      have e3 : (t : Rr p) * ((((Gz p ^ p).coeff t : ℤ) : Rr p)) = (t : Rr p) * (K p).coeff t := by
        have := e1.trans (hsum.trans e2.symm)
        rw [coeff_map, eq_intCast] at this
        exact this
      calc (((Gz p ^ p).coeff t : ℤ) : Rr p)
          = (t : Rr p)⁻¹ * ((t : Rr p) * (((Gz p ^ p).coeff t : ℤ) : Rr p)) := by
            rw [← mul_assoc, mul_comm _ (t : Rr p), hu, one_mul]
        _ = (t : Rr p)⁻¹ * ((t : Rr p) * (K p).coeff t) := by rw [e3]
        _ = (K p).coeff t := by rw [← mul_assoc, mul_comm _ (t : Rr p), hu, one_mul]

end modp3
end assemble

section final
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime]

theorem coeff_top_E (f : (Rr p)[X]) : (E f).coeff p = (p : Rr p) * f.coeff p := coeff_E f p

theorem KTh_top (hp7 : 7 ≤ p) :
    (K p * Th p).coeff p = (p : Rr p) ^ 2 * i2 p * (Bp p ^ 2).coeff p := by
  have hTp : (Th p).coeff p = 0 := by rw [coeff_Th, if_neg (by simp)]
  have e2 : (p : Rr p) * (Bp p ^ 2).coeff p = 2 * (Bp p * Th p).coeff p := by
    rw [← coeff_top_E, E_pow, E_Bp]
    simp only [pow_one, Nat.cast_ofNat, mul_assoc, coeff_C_mul]
    all_goals norm_num
  have e3 : (p : Rr p) * (Bp p ^ 3).coeff p = 3 * (Bp p ^ 2 * Th p).coeff p := by
    rw [← coeff_top_E, E_pow, E_Bp]
    simp only [Nat.cast_ofNat, mul_assoc, coeff_C_mul]
    all_goals norm_num
  have h3 : (3 : Rr p) * ((3 : ℕ) : Rr p)⁻¹ = 1 := by
    have := inv_mul p 3 (by norm_num) (by omega); simpa using this
  have h2 := two_inv p hp7
  have hz : (p : Rr p) ^ 2 * i2 p * (Bp p ^ 2 * Th p).coeff p = 0 := by
    have : (Bp p ^ 2 * Th p).coeff p = ((3 : ℕ) : Rr p)⁻¹ * ((p : Rr p) * (Bp p ^ 3).coeff p) := by
      rw [e3, ← mul_assoc, mul_comm _ (3 : Rr p), h3, one_mul]
    rw [this]
    linear_combination (i2 p * ((3 : ℕ) : Rr p)⁻¹ * (Bp p ^ 3).coeff p) * p3 p
  have hb : (Bp p * Th p).coeff p = i2 p * ((p : Rr p) * (Bp p ^ 2).coeff p) := by
    rw [e2, ← mul_assoc, mul_comm (i2 p), h2, one_mul]
  have hK : K p * Th p = Th p + C (p : Rr p) * (Bp p * Th p) +
      C ((p : Rr p) ^ 2 * i2 p) * (Bp p ^ 2 * Th p) := by rw [K]; ring
  rw [hK, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hTp, hz, hb]
  ring

theorem phi_inv (i : ℕ) (h1 : 1 ≤ i) (hi : i < p) :
    (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) ((i : Rr p)⁻¹) = (i : ZMod p)⁻¹ := by
  have h := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)) (inv_mul p i h1 hi)
  rw [map_mul, map_one, map_natCast] at h
  exact eq_inv_of_mul_eq_one_right h

theorem Z_zero (hp7 : 7 ≤ p) : (p : Rr p) ^ 2 * i2 p * (Bp p ^ 2).coeff p = 0 := by
  set φ := ZMod.castHom (dvd_pow_self p (by norm_num : 3 ≠ 0)) (ZMod p)
  have hφ : φ ((Bp p ^ 2).coeff p) = 0 := by
    rw [pow_two, coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ p)]
    simp only [map_mul, coeff_Bp, Finset.mem_Ico, Nat.sub_zero, Nat.sub_self]
    simp only [lt_irrefl, and_false, if_false, mul_zero, zero_mul, add_zero, zero_add,
      Nat.lt_irrefl, show ¬ (1 ≤ 0) from by omega, false_and, map_zero]
    rw [← quad_sum_zero hp7, ← conv_eq hp7]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [if_pos ⟨hi'.1, hi'.2⟩, if_pos ⟨by omega, by omega⟩, map_mul, map_mul,
      phi_inv p i hi'.1 hi'.2, phi_inv p (p - i) (by omega) (by omega)]
    simp [cc, φ]
  set Z := (Bp p ^ 2).coeff p
  have hZ : Z = ((Z.val : ℕ) : Rr p) := (ZMod.natCast_zmod_val Z).symm
  have hdvd : p ∣ Z.val := by
    have : ((Z.val : ℕ) : ZMod p) = 0 := by
      rw [← hφ, hZ, map_natCast]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨q, hq⟩ := hdvd
  rw [hZ, hq, Nat.cast_mul]
  linear_combination (i2 p * q) * p3 p

theorem final_mod (hp7 : 7 ≤ p) : (((Gz p ^ p).coeff p : ℤ) : Rr p) = 1 := by
  have hp0 : 0 < p := hp.out.pos
  have htop := congrArg (fun z : ℤ => (z : Rr p)) (top_rec p hp0)
  simp only [Int.cast_sum, Int.cast_mul] at htop
  have hterm : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal p,
      (((Gz p ^ p).coeff q.1 : ℤ) : Rr p) * (((Hz p).coeff q.2 : ℤ) : Rr p) =
        (if q.1 = 0 then cc p p else 0) + (K p).coeff q.1 * (Th p).coeff q.2 := by
    rintro ⟨i, j⟩ hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    dsimp only
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : j = p := by omega
      subst hj
      rw [if_pos rfl, G_coeff0, K_coeff0, coeff_Th, if_neg (by simp), Hz_coeff j j (by omega) le_rfl]
      simp [cc]
    · rw [if_neg (by omega)]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Hz_coeff0, coeff_Th, if_neg (by simp)]; simp
      · rw [A_eq_K p hp7 i (by omega), Hz_coeff p j hj (by omega), coeff_Th,
          if_pos (Finset.mem_Ico.mpr ⟨hj, by omega⟩)]
        simp [cc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← coeff_mul] at htop
  have hif : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, (if q.1 = 0 then cc p p else 0) = cc p p := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have : (Finset.HasAntidiagonal.antidiagonal p).filter (fun q => q.1 = 0) = {(0, p)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [this, Finset.card_singleton, one_smul]
  have hcp : cc p p = 1 := by
    rw [cc, cz_prime hp7]; push_cast; rw [p3, add_zero]
  rw [hif, hcp, KTh_top p hp7, Z_zero p hp7, add_zero] at htop
  exact htop

end final
end A583

theorem OMA.solution : type_of% @OMA.S_oeis_a380583.main := by
  intro p hp hp7
  haveI := Fact.mk hp
  have h := A583.final_mod p hp7
  rw [← A583.a_cast] at h
  have h' : ((OMA.S_oeis_a380583.a p : ℕ) : ZMod (p ^ 3)) = ((1 : ℕ) : ZMod (p ^ 3)) := by
    rw [Nat.cast_one]; exact_mod_cast h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
