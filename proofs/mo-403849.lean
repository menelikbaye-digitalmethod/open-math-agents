import OMAStatements.S_mo_403849
import Mathlib

-- Problem mo-403849: the number of distinct directions from the origin hexagon to the hexagons within
-- distance n is 6 * (totient 1 + ... + totient n).
-- Upstream: statements/mo-403849.lean (declaration OMA.S_mo_403849.main)
--
-- Proof. Two nonzero lattice vectors have the same normalized vector exactly when they are positive
-- multiples of one primitive vector (gcd of the coordinates equal to 1), and dividing by the gcd does not
-- increase the hexagon distance. So the count is the number of primitive (a, b) with distance at most n.
-- The 60 degree rotation (a, b) -> (-b, a + b) preserves the distance and the gcd and permutes six
-- sectors; in the sector a >= 1, b >= 0 the distance is a + b = k, and (a, k - a) is primitive exactly
-- when a is coprime to k, which gives totient k points for each k.
-- The same formula appears in the MathOverflow answer to the question.

namespace OMA.P_mo_403849
open OMA.S_mo_403849 Finset

noncomputable def nrm (z : ℂ) : ℂ := (‖z‖ : ℂ)⁻¹ * z

theorem hexCenter_re (a b : ℤ) : (hexCenter a b).re = a + b / 2 := rfl
theorem hexCenter_im (a b : ℤ) : (hexCenter a b).im = b * Real.sqrt 3 / 2 := rfl

theorem hexCenter_smul (g a b : ℤ) : hexCenter (g * a) (g * b) = (g : ℂ) * hexCenter a b := by
  apply Complex.ext <;> simp [hexCenter_re, hexCenter_im] <;> ring

theorem hexCenter_ne (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : hexCenter a b ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  have h2 := congrArg Complex.re h0
  simp only [hexCenter_re, hexCenter_im, Complex.zero_re, Complex.zero_im] at h1 h2
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hb : (b : ℝ) = 0 := by
    rcases mul_eq_zero.mp (by linarith : (b : ℝ) * Real.sqrt 3 = 0) with h | h
    · exact h
    · exact absurd h h3
  have ha : (a : ℝ) = 0 := by rw [hb] at h2; linarith
  rcases h with h | h
  · exact h (by exact_mod_cast ha)
  · exact h (by exact_mod_cast hb)

theorem nrm_smul (g : ℤ) (hg : 0 < g) (z : ℂ) : nrm ((g : ℂ) * z) = nrm z := by
  unfold nrm
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [norm_mul]
  have : ‖(g : ℂ)‖ = (g : ℝ) := by
    rw [show ((g : ℂ)) = ((g : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hg']
  rw [this]
  by_cases hz : z = 0
  · simp [hz]
  · have hz' : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    have hg'' : ((g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg'.ne'
    rw [Complex.ofReal_mul, mul_inv, show ((g : ℂ)) = ((g : ℝ) : ℂ) by push_cast; rfl]
    field_simp

-- equal normalizations of primitive vectors force equality
theorem nrm_inj (a b c d : ℤ) (h1 : Int.gcd a b = 1) (h2 : Int.gcd c d = 1)
    (h : nrm (hexCenter a b) = nrm (hexCenter c d)) : a = c ∧ b = d := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at h1; simp at h1
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at h2; simp at h2
  have n1 := norm_pos_iff.mpr (hexCenter_ne a b hab)
  have n2 := norm_pos_iff.mpr (hexCenter_ne c d hcd)
  set t : ℝ := ‖hexCenter a b‖ / ‖hexCenter c d‖ with ht
  have tpos : 0 < t := div_pos n1 n2
  have key : hexCenter a b = (t : ℂ) * hexCenter c d := by
    unfold nrm at h
    have e1 : hexCenter a b = (‖hexCenter a b‖ : ℂ) * ((‖hexCenter a b‖ : ℂ)⁻¹ * hexCenter a b) := by
      have : ((‖hexCenter a b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n1.ne'
      field_simp
    rw [e1, h, ht]
    push_cast
    field_simp
  have kre := congrArg Complex.re key
  have kim := congrArg Complex.im key
  simp only [hexCenter_re, hexCenter_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at kre kim
  have s3 : Real.sqrt 3 ≠ 0 := by positivity
  have hb : (b : ℝ) = t * d := by
    have : ((b : ℝ) - t * d) * Real.sqrt 3 = 0 := by linear_combination 2 * kim
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h s3
  have ha : (a : ℝ) = t * c := by linear_combination kre - (1/2 : ℝ) * hb
  -- t is an integer by Bezout
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * c + v * d = 1 := by
    refine ⟨Int.gcdA c d, Int.gcdB c d, ?_⟩
    have := Int.gcd_eq_gcd_ab c d
    rw [h2, Nat.cast_one] at this
    linear_combination -this
  have tint : t = ((u * a + v * b : ℤ) : ℝ) := by
    push_cast
    rw [ha, hb]
    have : ((u * c + v * d : ℤ) : ℝ) = 1 := by exact_mod_cast huv
    push_cast at this
    linear_combination (-t) * this
  set m : ℤ := u * a + v * b
  have mpos : 0 < m := by exact_mod_cast (tint ▸ tpos)
  have ha' : a = m * c := by
    have : (a : ℝ) = (m : ℝ) * c := by rw [ha, tint]
    exact_mod_cast this
  have hb' : b = m * d := by
    have : (b : ℝ) = (m : ℝ) * d := by rw [hb, tint]
    exact_mod_cast this
  have hm1 : m ∣ (Int.gcd a b : ℤ) := by
    exact Int.dvd_coe_gcd (Dvd.intro c ha'.symm) (Dvd.intro d hb'.symm)
  rw [h1] at hm1
  have m1 : m = 1 := by
    have := Int.le_of_dvd one_pos hm1
    omega
  rw [m1, one_mul] at ha' hb'
  exact ⟨ha', hb'⟩


theorem gcd_lin (a b p q r s : ℤ) (h : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    Int.gcd (p * a + q * b) (r * a + s * b) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    have h1 := Int.gcd_dvd_left (p * a + q * b) (r * a + s * b)
    have h2 := Int.gcd_dvd_right (p * a + q * b) (r * a + s * b)
    have hD : (p * s - q * r) * (p * s - q * r) = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
    have e1 : s * (p * a + q * b) - q * (r * a + s * b) = (p * s - q * r) * a := by ring
    have e2 : p * (r * a + s * b) - r * (p * a + q * b) = (p * s - q * r) * b := by ring
    apply Int.dvd_coe_gcd
    · have hx := dvd_sub (dvd_mul_of_dvd_right h1 s) (dvd_mul_of_dvd_right h2 q)
      rw [e1] at hx
      have hy := dvd_mul_of_dvd_right hx (p * s - q * r)
      rwa [← mul_assoc, hD, one_mul] at hy
    · have hx := dvd_sub (dvd_mul_of_dvd_right h2 p) (dvd_mul_of_dvd_right h1 r)
      rw [e2] at hx
      have hy := dvd_mul_of_dvd_right hx (p * s - q * r)
      rwa [← mul_assoc, hD, one_mul] at hy
  · apply Int.natCast_dvd_natCast.mp
    have h1 := Int.gcd_dvd_left a b
    have h2 := Int.gcd_dvd_right a b
    apply Int.dvd_coe_gcd
    · exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    · exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

noncomputable def Prim (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun p => hexDist p.1 p.2 ≤ n ∧ Int.gcd p.1 p.2 = 1)

def sidx (p : ℤ × ℤ) : Fin 6 :=
  if 1 ≤ p.1 ∧ 0 ≤ p.2 then 0 else if p.1 ≤ 0 ∧ 1 ≤ p.1 + p.2 then 1
  else if p.1 + p.2 ≤ 0 ∧ 1 ≤ p.2 then 2 else if p.1 ≤ -1 ∧ p.2 ≤ 0 then 3
  else if 0 ≤ p.1 ∧ p.1 + p.2 ≤ -1 then 4 else 5

theorem mem_Prim (n : ℕ) (p : ℤ × ℤ) : p ∈ Prim n ↔
    (|p.1| ≤ n ∧ |p.2| ≤ n ∧ |p.1 + p.2| ≤ n) ∧ Int.gcd p.1 p.2 = 1 := by
  simp only [Prim, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hexDist, max_le_iff]
  constructor
  · rintro ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨abs_le.mp h1, abs_le.mp h2⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩


def inB (n : ℕ) (p : ℤ × ℤ) : Prop := |p.1| ≤ n ∧ |p.2| ≤ n ∧ |p.1 + p.2| ≤ n

theorem mem_Prim' (n : ℕ) (p : ℤ × ℤ) : p ∈ Prim n ↔ inB n p ∧ Int.gcd p.1 p.2 = 1 := mem_Prim n p

def R0 (p : ℤ × ℤ) : ℤ × ℤ := p
def R1 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)
def R2 (p : ℤ × ℤ) : ℤ × ℤ := (-p.1 - p.2, p.1)
def R3 (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)
def R4 (p : ℤ × ℤ) : ℤ × ℤ := (p.2, -p.1 - p.2)
def R5 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, -p.1)

theorem g1 (p : ℤ × ℤ) : Int.gcd (R1 p).1 (R1 p).2 = Int.gcd p.1 p.2 := by
  simp only [R1]; convert gcd_lin p.1 p.2 0 (-1) 1 1 (by norm_num) using 2 <;> ring
theorem g2 (p : ℤ × ℤ) : Int.gcd (R2 p).1 (R2 p).2 = Int.gcd p.1 p.2 := by
  simp only [R2]; convert gcd_lin p.1 p.2 (-1) (-1) 1 0 (by norm_num) using 2 <;> ring
theorem g3 (p : ℤ × ℤ) : Int.gcd (R3 p).1 (R3 p).2 = Int.gcd p.1 p.2 := by
  simp only [R3]; convert gcd_lin p.1 p.2 (-1) 0 0 (-1) (by norm_num) using 2 <;> ring
theorem g4 (p : ℤ × ℤ) : Int.gcd (R4 p).1 (R4 p).2 = Int.gcd p.1 p.2 := by
  simp only [R4]; convert gcd_lin p.1 p.2 0 1 (-1) (-1) (by norm_num) using 2 <;> ring
theorem g5 (p : ℤ × ℤ) : Int.gcd (R5 p).1 (R5 p).2 = Int.gcd p.1 p.2 := by
  simp only [R5]; convert gcd_lin p.1 p.2 1 1 (-1) 0 (by norm_num) using 2 <;> ring

theorem s0 (p : ℤ × ℤ) (h : 1 ≤ p.1 ∧ 0 ≤ p.2) : sidx p = 0 := by
  unfold sidx; rw [if_pos h]
theorem s1 (p : ℤ × ℤ) (h : p.1 ≤ 0 ∧ 1 ≤ p.1 + p.2) : sidx p = 1 := by
  unfold sidx; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_pos h]
theorem s2 (p : ℤ × ℤ) (h : p.1 + p.2 ≤ 0 ∧ 1 ≤ p.2) : sidx p = 2 := by
  unfold sidx; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_pos h]
theorem s3 (p : ℤ × ℤ) (h : p.1 ≤ -1 ∧ p.2 ≤ 0) : sidx p = 3 := by
  unfold sidx; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_pos h]
theorem s4 (p : ℤ × ℤ) (h : 0 ≤ p.1 ∧ p.1 + p.2 ≤ -1) : sidx p = 4 := by
  unfold sidx; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_pos h]
theorem s5 (p : ℤ × ℤ) (h : p.2 ≤ -1 ∧ 0 ≤ p.1 + p.2) : sidx p = 5 := by
  unfold sidx; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]; rw [if_neg (by rintro ⟨_, _⟩; omega)]
theorem cover (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) : (1 ≤ p.1 ∧ 0 ≤ p.2) ∨ (p.1 ≤ 0 ∧ 1 ≤ p.1 + p.2) ∨ (p.1 + p.2 ≤ 0 ∧ 1 ≤ p.2) ∨ (p.1 ≤ -1 ∧ p.2 ≤ 0) ∨ (0 ≤ p.1 ∧ p.1 + p.2 ≤ -1) ∨ (p.2 ≤ -1 ∧ 0 ≤ p.1 + p.2) := by
  have : ¬(p.1 = 0 ∧ p.2 = 0) := by rintro ⟨h1, h2⟩; rw [h1, h2] at hp; simp at hp
  omega
theorem t0 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 0) : 1 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases cover p hp with h | h | h | h | h | h
  · exact h
  · rw [s1 p h] at hk; exact absurd hk (by decide)
  · rw [s2 p h] at hk; exact absurd hk (by decide)
  · rw [s3 p h] at hk; exact absurd hk (by decide)
  · rw [s4 p h] at hk; exact absurd hk (by decide)
  · rw [s5 p h] at hk; exact absurd hk (by decide)
theorem t1 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 1) : p.1 ≤ 0 ∧ 1 ≤ p.1 + p.2 := by
  rcases cover p hp with h | h | h | h | h | h
  · rw [s0 p h] at hk; exact absurd hk (by decide)
  · exact h
  · rw [s2 p h] at hk; exact absurd hk (by decide)
  · rw [s3 p h] at hk; exact absurd hk (by decide)
  · rw [s4 p h] at hk; exact absurd hk (by decide)
  · rw [s5 p h] at hk; exact absurd hk (by decide)
theorem t2 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 2) : p.1 + p.2 ≤ 0 ∧ 1 ≤ p.2 := by
  rcases cover p hp with h | h | h | h | h | h
  · rw [s0 p h] at hk; exact absurd hk (by decide)
  · rw [s1 p h] at hk; exact absurd hk (by decide)
  · exact h
  · rw [s3 p h] at hk; exact absurd hk (by decide)
  · rw [s4 p h] at hk; exact absurd hk (by decide)
  · rw [s5 p h] at hk; exact absurd hk (by decide)
theorem t3 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 3) : p.1 ≤ -1 ∧ p.2 ≤ 0 := by
  rcases cover p hp with h | h | h | h | h | h
  · rw [s0 p h] at hk; exact absurd hk (by decide)
  · rw [s1 p h] at hk; exact absurd hk (by decide)
  · rw [s2 p h] at hk; exact absurd hk (by decide)
  · exact h
  · rw [s4 p h] at hk; exact absurd hk (by decide)
  · rw [s5 p h] at hk; exact absurd hk (by decide)
theorem t4 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 4) : 0 ≤ p.1 ∧ p.1 + p.2 ≤ -1 := by
  rcases cover p hp with h | h | h | h | h | h
  · rw [s0 p h] at hk; exact absurd hk (by decide)
  · rw [s1 p h] at hk; exact absurd hk (by decide)
  · rw [s2 p h] at hk; exact absurd hk (by decide)
  · rw [s3 p h] at hk; exact absurd hk (by decide)
  · exact h
  · rw [s5 p h] at hk; exact absurd hk (by decide)
theorem t5 (p : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hk : sidx p = 5) : p.2 ≤ -1 ∧ 0 ≤ p.1 + p.2 := by
  rcases cover p hp with h | h | h | h | h | h
  · rw [s0 p h] at hk; exact absurd hk (by decide)
  · rw [s1 p h] at hk; exact absurd hk (by decide)
  · rw [s2 p h] at hk; exact absurd hk (by decide)
  · rw [s3 p h] at hk; exact absurd hk (by decide)
  · rw [s4 p h] at hk; exact absurd hk (by decide)
  · exact h
theorem fiber_eq (n : ℕ) (k : Fin 6) (R S : ℤ × ℤ → ℤ × ℤ)
    (hR : ∀ p, Int.gcd (R p).1 (R p).2 = Int.gcd p.1 p.2)
    (hS : ∀ p, Int.gcd (S p).1 (S p).2 = Int.gcd p.1 p.2)
    (hSR : ∀ p, S (R p) = p) (hRS : ∀ p, R (S p) = p)
    (hRb : ∀ p, inB n p → inB n (R p)) (hSb : ∀ p, inB n p → inB n (S p))
    (hRk : ∀ p, Int.gcd p.1 p.2 = 1 → sidx p = 0 → sidx (R p) = k)
    (hSk : ∀ p, Int.gcd p.1 p.2 = 1 → sidx p = k → sidx (S p) = 0) :
    #{p ∈ Prim n | sidx p = k} = #{p ∈ Prim n | sidx p = 0} := by
  refine Finset.card_nbij' S R ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Prim'] at hp ⊢
    exact ⟨⟨hSb p hp.1.1, (hS p).trans hp.1.2⟩, hSk p hp.1.2 hp.2⟩
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Prim'] at hp ⊢
    exact ⟨⟨hRb p hp.1.1, (hR p).trans hp.1.2⟩, hRk p hp.1.2 hp.2⟩
  · intro p _; exact hRS p
  · intro p _; exact hSR p

theorem card_Prim (n : ℕ) : #(Prim n) = 6 * #{p ∈ Prim n | sidx p = 0} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := sidx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Fin.sum_univ_six]
  have e1 := fiber_eq n 1 R1 R5 g1 g5 (by intro p; simp [R1, R5]; try ring_nf) (by intro p; simp [R1, R5]; try ring_nf)
    (by intro p; simp only [inB, R1, abs_le]; omega) (by intro p; simp only [inB, R5, abs_le]; omega)
    (fun p hp hk => s1 _ (by have := t0 p hp hk; simp only [R1]; omega))
    (fun p hp hk => s0 _ (by have := t1 p hp hk; simp only [R5]; omega))
  have e2 := fiber_eq n 2 R2 R4 g2 g4 (by intro p; simp [R2, R4]; try ring_nf) (by intro p; simp [R2, R4]; try ring_nf)
    (by intro p; simp only [inB, R2, abs_le]; omega) (by intro p; simp only [inB, R4, abs_le]; omega)
    (fun p hp hk => s2 _ (by have := t0 p hp hk; simp only [R2]; omega))
    (fun p hp hk => s0 _ (by have := t2 p hp hk; simp only [R4]; omega))
  have e3 := fiber_eq n 3 R3 R3 g3 g3 (by intro p; simp [R3, R3]; try ring_nf) (by intro p; simp [R3, R3]; try ring_nf)
    (by intro p; simp only [inB, R3, abs_le]; omega) (by intro p; simp only [inB, R3, abs_le]; omega)
    (fun p hp hk => s3 _ (by have := t0 p hp hk; simp only [R3]; omega))
    (fun p hp hk => s0 _ (by have := t3 p hp hk; simp only [R3]; omega))
  have e4 := fiber_eq n 4 R4 R2 g4 g2 (by intro p; simp [R4, R2]; try ring_nf) (by intro p; simp [R4, R2]; try ring_nf)
    (by intro p; simp only [inB, R4, abs_le]; omega) (by intro p; simp only [inB, R2, abs_le]; omega)
    (fun p hp hk => s4 _ (by have := t0 p hp hk; simp only [R4]; omega))
    (fun p hp hk => s0 _ (by have := t4 p hp hk; simp only [R2]; omega))
  have e5 := fiber_eq n 5 R5 R1 g5 g1 (by intro p; simp [R5, R1]; try ring_nf) (by intro p; simp [R5, R1]; try ring_nf)
    (by intro p; simp only [inB, R5, abs_le]; omega) (by intro p; simp only [inB, R1, abs_le]; omega)
    (fun p hp hk => s5 _ (by have := t0 p hp hk; simp only [R5]; omega))
    (fun p hp hk => s0 _ (by have := t5 p hp hk; simp only [R1]; omega))
  rw [e1, e2, e3, e4, e5]
  ring

theorem gcd_sub (a k : ℤ) : Int.gcd a (k - a) = Int.gcd a k := by
  convert gcd_lin a k 1 0 (-1) 1 (by norm_num) using 2 <;> ring

theorem card_S0 (n : ℕ) : #{p ∈ Prim n | sidx p = 0} = ∑ k ∈ Finset.Icc 1 n, k.totient := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => (p.1 + p.2).toNat) (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Nat.filter_coprime_Ico_eq_totient k 1]
    refine Finset.card_nbij' (fun p => p.1.toNat) (fun x => ((x : ℤ), (k : ℤ) - x)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, mem_Prim', Finset.mem_coe, Finset.mem_Ico] at hp ⊢
      obtain ⟨⟨⟨hb, hg⟩, h0⟩, hf⟩ := hp
      have h0' := t0 p hg h0
      refine ⟨by omega, ?_⟩
      have e2 : p.2 = (k : ℤ) - p.1 := by omega
      have e1 : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
      rw [e2, gcd_sub, ← e1, Int.gcd_natCast_natCast] at hg
      rw [Nat.Coprime, Nat.gcd_comm]; exact hg
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, mem_Prim', Finset.mem_coe, Finset.mem_Ico] at hx ⊢
      obtain ⟨⟨h1, h2⟩, hc⟩ := hx
      refine ⟨⟨⟨?_, ?_⟩, s0 _ (by omega)⟩, by omega⟩
      · simp only [inB, abs_le]; omega
      · rw [gcd_sub, Int.gcd_natCast_natCast, Nat.gcd_comm]; exact hc
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, mem_Prim'] at hp
      obtain ⟨⟨⟨hb, hg⟩, h0⟩, hf⟩ := hp
      have h0' := t0 p hg h0
      ext
      · simp only; omega
      · simp only; omega
    · intro x _
      simp
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, mem_Prim', Finset.mem_coe, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨hb, hg⟩, h0⟩ := hp
    have h0' := t0 p hg h0
    simp only [inB, abs_le] at hb
    omega

theorem dir_eq (n : ℕ) :
    directions n = (fun p : ℤ × ℤ => nrm (hexCenter p.1 p.2)) '' (Prim n : Set (ℤ × ℤ)) := by
  ext v
  simp only [directions, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_Prim']
  constructor
  · rintro ⟨a, b, hab, hd, rfl⟩
    have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr hab
    set g := Int.gcd a b with hgdef
    have ha : a = (g : ℤ) * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
    have hb : b = (g : ℤ) * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
    refine ⟨(a / g, b / g), ⟨?_, Int.gcd_div_gcd_div_gcd hg⟩, ?_⟩
    · have g1 : (1 : ℤ) ≤ |(g : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hg
      simp only [hexDist, max_le_iff] at hd
      obtain ⟨⟨d1, d2⟩, d3⟩ := hd
      refine ⟨?_, ?_, ?_⟩
      · refine le_trans ?_ d1
        conv_rhs => rw [ha]
        rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) g1
      · refine le_trans ?_ d2
        conv_rhs => rw [hb]
        rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) g1
      · refine le_trans ?_ d3
        have : a + b = (g : ℤ) * (a / g + b / g) := by
          conv_lhs => rw [ha, hb]
          ring
        rw [this, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) g1
    · show nrm (hexCenter (a / g) (b / g)) = nrm (hexCenter a b)
      conv_rhs => rw [ha, hb]
      rw [hexCenter_smul, nrm_smul _ (by exact_mod_cast hg)]
  · rintro ⟨p, ⟨hb, hg⟩, rfl⟩
    refine ⟨p.1, p.2, ?_, ?_, rfl⟩
    · by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at hg; simp at hg
    · simp only [hexDist, max_le_iff]
      exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩

end OMA.P_mo_403849

open OMA.P_mo_403849 in
theorem OMA.solution : type_of% @OMA.S_mo_403849.main := by
  intro n
  rw [dir_eq, Set.InjOn.ncard_image, Set.ncard_coe_finset, card_Prim, card_S0]
  intro p hp q hq h
  simp only [Finset.mem_coe, mem_Prim'] at hp hq
  obtain ⟨e1, e2⟩ := nrm_inj p.1 p.2 q.1 q.2 hp.2 hq.2 h
  exact Prod.ext e1 e2
