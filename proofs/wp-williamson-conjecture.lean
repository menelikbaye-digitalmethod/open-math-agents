import OMAStatements.S_wp_williamson_conjecture
import Mathlib

namespace OMAW
open OMA.S_wp_williamson_conjecture

section Bridge


/-- base of the evaluation `g ↦ Bb` of the group ring `ℤ[C₃₅]` -/
def Bb : ℕ := 2204647215890
/-- `Bb ^ 35 - 1` -/
def Mm : ℕ := Bb ^ 35 - 1
/-- `1 + Bb + ... + Bb ^ 34` -/
def Jj : ℕ := Mm / (Bb - 1)
/-- digit offset used when reading off a coefficient -/
def hh : ℕ := 2 ^ 39
def Hh : ℕ := hh * Jj

/-- The 17 free positions: representatives of the nonzero residues mod 35 up to sign. -/
def pos : Fin 17 → ℕ := ![21, 7, 15, 1, 22, 8, 29, 30, 16, 2, 23, 9, 10, 31, 17, 3, 24]

/-- `Σ_j y_j Bb^j` for the 0/1 sequence `y = (x+1)/2` of the symmetric ±1 sequence `x` with `x 0 = 1`
and `x (pos t) = 1 ↔ f t`. -/
def Yof (f : Fin 17 → Bool) : ℕ :=
  1 + ∑ t : Fin 17, if f t then Bb ^ (pos t) + Bb ^ (35 - pos t) else 0
/-- number of `+1` entries of the full sequence -/
def wtOf (f : Fin 17 → Bool) : ℕ := 1 + 2 * (Finset.univ.filter fun t => f t = true).card

/-- residue of `x*x + 140·J` in `ℤ/(Bb^35-1)`: its base-`Bb` digits are `PAF_x(s) + 140`. -/
def keyOf (Y wt : ℕ) : ℕ := (4 * (Y * Y) + (175 - 4 * wt) * Jj) % Mm
def keyF (f : Fin 17 → Bool) : ℕ := keyOf (Yof f) (wtOf f)
/-- target for the sum of the four keys -/
def Tkey : ℕ := (140 + 560 * Jj) % Mm

/-- For a symmetric integer test sequence `w`, the residue of `Σ_j w_j Bb^j`. -/
def Wres (w : Fin 35 → ℤ) : ℕ := ((∑ j : Fin 35, w j * (Bb : ℤ) ^ (j : ℕ)) % (Mm : ℤ)).toNat
def Wsq (w : Fin 35 → ℤ) : ℕ := (Wres w * Wres w) % Mm
/-- digit 0 of `(w*x)^2 + 140·(Σw)^2·J + hh·J`, i.e. `‖w*x‖² + cOf w`. -/
def qOf (W2 K : ℕ) : ℕ := ((W2 * K + Hh) % Mm) % Bb
def cOf (w : Fin 35 → ℤ) : ℕ := (140 * (∑ j, w j) ^ 2).toNat + hh
def nOf (w : Fin 35 → ℤ) : ℕ := (∑ j, w j ^ 2).toNat

/-- bit permutation induced by the multiplier 2 (x ↦ x(2·)) on the 17 free positions -/
def tau : Fin 17 → Fin 17 := ![1, 0, 7, 9, 11, 8, 10, 12, 15, 13, 16, 14, 2, 5, 3, 6, 4]

/-- the properties of a quadruple of bit-vectors used by the search -/
def Sol (f1 f2 f3 f4 : Fin 17 → Bool) : Prop :=
  (keyF f1 + keyF f2 + keyF f3 + keyF f4) % Mm = Tkey ∧
  (2 * (wtOf f1 : ℤ) - 35) ^ 2 + (2 * (wtOf f2 : ℤ) - 35) ^ 2 + (2 * (wtOf f3 : ℤ) - 35) ^ 2 +
    (2 * (wtOf f4 : ℤ) - 35) ^ 2 = 140 ∧
  ∀ w : Fin 35 → ℤ, (∀ j, w (-j) = w j) → (∀ j, |w j| ≤ 16) →
    cOf w ≤ qOf (Wsq w) (keyF f1) ∧ cOf w ≤ qOf (Wsq w) (keyF f2) ∧
    cOf w ≤ qOf (Wsq w) (keyF f3) ∧ cOf w ≤ qOf (Wsq w) (keyF f4) ∧
    qOf (Wsq w) (keyF f1) + qOf (Wsq w) (keyF f2) + qOf (Wsq w) (keyF f3) + qOf (Wsq w) (keyF f4)
      = 140 * nOf w + 4 * cOf w


def conv (u v : Fin 35 → ℤ) : Fin 35 → ℤ := fun s => ∑ j, u (s - j) * v j

section Ring
variable {R : Type*} [CommRing R]

def ev (b : R) (u : Fin 35 → ℤ) : R := ∑ j : Fin 35, (u j : R) * b ^ (j : ℕ)
def JR (b : R) : R := ∑ j : Fin 35, b ^ (j : ℕ)

lemma pow_fin_add (b : R) (hb : b ^ 35 = 1) (i j : Fin 35) :
    b ^ ((i + j : Fin 35) : ℕ) = b ^ (i : ℕ) * b ^ (j : ℕ) := by
  rw [← pow_add, Fin.val_add, pow_eq_pow_mod ((i:ℕ) + j) hb]

lemma ev_conv (b : R) (hb : b ^ 35 = 1) (u v : Fin 35 → ℤ) :
    ev b (conv u v) = ev b u * ev b v := by
  unfold ev conv
  have key : ∀ j : Fin 35, ∑ s : Fin 35, (u (s - j) : R) * (v j : R) * b ^ (s : ℕ)
      = ∑ i : Fin 35, ((u i : R) * b ^ (i : ℕ)) * ((v j : R) * b ^ (j : ℕ)) := by
    intro j
    rw [← Fintype.sum_equiv (Equiv.addRight j) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, pow_fin_add b hb]
    ring
  rw [Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => ((u i : R) * b ^ (i : ℕ)) * ((v j : R) * b ^ (j : ℕ)))]
  simp_rw [← key]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mul_JR (b : R) (hb : b ^ 35 = 1) : b * JR b = JR b := by
  unfold JR
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => b * b ^ j),
    Fin.sum_univ_eq_sum_range (fun j => b ^ j)]
  have h1 := Finset.sum_range_succ (fun j => b ^ j) 35
  have h2 := Finset.sum_range_succ' (fun j => b ^ j) 35
  simp only [hb, pow_zero] at h1 h2
  simp_rw [← pow_succ']
  linear_combination h2.symm.trans h1

lemma pow_mul_JR (b : R) (hb : b ^ 35 = 1) (k : ℕ) : b ^ k * JR b = JR b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, mul_JR b hb, ih]

lemma ev_mul_JR (b : R) (hb : b ^ 35 = 1) (u : Fin 35 → ℤ) :
    ev b u * JR b = ((∑ j, u j : ℤ) : R) * JR b := by
  unfold ev
  rw [Finset.sum_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, pow_mul_JR b hb]

lemma JR_mul_JR (b : R) (hb : b ^ 35 = 1) : JR b * JR b = 35 * JR b := by
  have := ev_mul_JR b hb (fun _ => 1)
  rw [show ev b (fun _ => 1) = JR b by simp [ev, JR]] at this
  rw [this]; simp

lemma ev_const (b : R) (k : ℤ) : ev b (fun _ => k) = (k : R) * JR b := by
  simp [ev, JR, Finset.mul_sum]

lemma ev_add (b : R) (u v : Fin 35 → ℤ) : ev b (fun s => u s + v s) = ev b u + ev b v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

lemma ev_delta (b : R) (k : ℤ) : ev b (fun s => if s = 0 then k else 0) = (k : R) := by
  simp [ev]

end Ring
/-- The only fact about the literal value of `Bb` used below. -/
lemma Bb_ge : 2 ^ 41 ≤ Bb := by
  unfold Bb; norm_num

lemma two_le_Bb : 2 ≤ Bb := le_trans (by norm_num) Bb_ge

lemma one_le_pow_Bb : 1 ≤ Bb ^ 35 := Nat.one_le_pow _ _ (by have := two_le_Bb; omega)

lemma Mm_add_one : Mm + 1 = Bb ^ 35 := by
  unfold Mm; have := one_le_pow_Bb; omega

lemma Jj_eq : Jj = ∑ k ∈ Finset.range 35, Bb ^ k := by
  rw [Nat.geomSum_eq two_le_Bb]; rfl

lemma Mm_int : (Mm : ℤ) = ((Bb : ℤ) - 1) * ∑ s : Fin 35, (Bb : ℤ) ^ (s : ℕ) := by
  have h := geom_sum_mul (Bb : ℤ) 35
  rw [Fin.sum_univ_eq_sum_range (fun s => (Bb : ℤ) ^ s)]
  have : (Mm : ℤ) = (Bb : ℤ) ^ 35 - 1 := by
    have : ((Mm + 1 : ℕ) : ℤ) = ((Bb ^ 35 : ℕ) : ℤ) := by rw [Mm_add_one]
    push_cast at this; linarith
  rw [this, ← h]; ring

lemma Mm_pos : 0 < Mm := by
  have := Mm_add_one
  have h2 : 2 ^ 35 ≤ Bb ^ 35 := Nat.pow_le_pow_left two_le_Bb 35
  omega

abbrev bZ : ZMod Mm := (Bb : ZMod Mm)

lemma hbZ : bZ ^ 35 = 1 := by
  have h : ((Bb ^ 35 : ℕ) : ZMod Mm) = ((Mm + 1 : ℕ) : ZMod Mm) := by rw [Mm_add_one]
  push_cast at h
  rw [ZMod.natCast_self, zero_add] at h
  exact h

lemma Jj_cast : (Jj : ZMod Mm) = JR bZ := by
  rw [Jj_eq, JR, Fin.sum_univ_eq_sum_range (fun s => bZ ^ s)]
  push_cast; rfl

lemma digit (c : Fin 35 → ℤ) (h0 : ∀ s, 0 ≤ c s) (h1 : ∀ s, c s ≤ (Bb : ℤ) - 2) (N : ℕ)
    (hN : (N : ZMod Mm) = ev bZ c) : ((N % Mm % Bb : ℕ) : ℤ) = c 0 := by
  set S : ℤ := ∑ s : Fin 35, c s * (Bb : ℤ) ^ (s : ℕ) with hS
  have hev : ev bZ c = ((S : ℤ) : ZMod Mm) := by
    rw [hS]; push_cast [ev]; rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ => mul_nonneg (h0 s) (by positivity)
  have hSM : S < Mm := by
    have : (Mm : ℤ) - S = ∑ s : Fin 35, ((Bb : ℤ) - 1 - c s) * (Bb : ℤ) ^ (s : ℕ) := by
      rw [Mm_int, hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hpos : 0 < ∑ s : Fin 35, ((Bb : ℤ) - 1 - c s) * (Bb : ℤ) ^ (s : ℕ) := by
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro s _
      have := h1 s
      have hb : (0 : ℤ) < (Bb : ℤ) ^ (s : ℕ) := by have := two_le_Bb; positivity
      exact mul_pos (by linarith) hb
    linarith
  have hmod : ((N : ℤ)) % (Mm : ℤ) = S := by
    have : ((N : ℤ) : ZMod Mm) = ((S : ℤ) : ZMod Mm) := by rw [Int.cast_natCast, hN, hev]
    rw [ZMod.intCast_eq_intCast_iff'] at this
    rw [this]; exact Int.emod_eq_of_lt hS0 hSM
  have hsplit : S = c 0 + (Bb : ℤ) * ∑ i : Fin 34, c i.succ * (Bb : ℤ) ^ (i : ℕ) := by
    rw [hS, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  push_cast
  rw [hmod, hsplit, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (h0 0) (by have := h1 0; linarith)
open Fin.NatCast

def Good (x : Fin 35 → ℤ) : Prop := (∀ j, x j = 1 ∨ x j = -1) ∧ (∀ j, x (-j) = x j) ∧ x 0 = 1
def fOf (x : Fin 35 → ℤ) : Fin 17 → Bool := fun t => decide (x ((pos t : ℕ) : Fin 35) = 1)
def yN (x : Fin 35 → ℤ) : Fin 35 → ℕ := fun j => if x j = 1 then 1 else 0

lemma sum_split {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∑ j : Fin 35, G j = G 0 + ∑ t : Fin 17, (G (pos t) + G (35 - pos t)) := by
  rw [Fin.sum_univ_eq_sum_range G]
  simp only [Finset.sum_range_succ, Fin.sum_univ_succ, Finset.sum_range_zero, Fin.sum_univ_zero, pos]
  simp
  abel

lemma pos_neg : ∀ t : Fin 17, (((35 - pos t : ℕ)) : Fin 35) = -((pos t : ℕ) : Fin 35) := by
  decide

lemma pos_le : ∀ t : Fin 17, pos t ≤ 35 := by decide

lemma sum_split_sym {M : Type*} [AddCommMonoid M] (y : Fin 35 → M) (hy : ∀ j, y (-j) = y j)
    (g : ℕ → M → M) :
    ∑ j : Fin 35, g j (y j) = g 0 (y 0) + ∑ t : Fin 17,
      (g (pos t) (y ((pos t : ℕ) : Fin 35)) + g (35 - pos t) (y ((pos t : ℕ) : Fin 35))) := by
  have := sum_split (fun k => g k (y (k : Fin 35)))
  simp only [Fin.cast_val_eq_self, Nat.cast_zero] at this
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pos_neg t, hy]

lemma Yof_eq (x : Fin 35 → ℤ) (hx : Good x) :
    Yof (fOf x) = ∑ j : Fin 35, yN x j * Bb ^ (j : ℕ) := by
  have hy : ∀ j, yN x (-j) = yN x j := fun j => by simp [yN, hx.2.1 j]
  have := sum_split_sym (yN x) hy (fun k a => a * Bb ^ k)
  rw [this, Yof]
  simp only [yN, hx.2.2, if_true, pow_zero, mul_one]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun t _ => ?_)
  by_cases h : x ((pos t : ℕ) : Fin 35) = 1 <;> simp [fOf, h]

lemma wtOf_eq (x : Fin 35 → ℤ) (hx : Good x) :
    wtOf (fOf x) = ∑ j : Fin 35, yN x j := by
  have hy : ∀ j, yN x (-j) = yN x j := fun j => by simp [yN, hx.2.1 j]
  have := sum_split_sym (yN x) hy (fun _ a => a)
  rw [this, wtOf, Finset.card_filter, Finset.mul_sum]
  simp only [yN, hx.2.2, if_true]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun t _ => ?_)
  by_cases h : x ((pos t : ℕ) : Fin 35) = 1 <;> simp [fOf, h]

lemma wtOf_le (f : Fin 17 → Bool) : wtOf f ≤ 35 := by
  have := Finset.card_le_univ (Finset.univ.filter fun t => f t = true)
  simp only [Fintype.card_fin] at this
  unfold wtOf; omega

lemma x_eq_y (x : Fin 35 → ℤ) (hx : Good x) (j : Fin 35) : x j = 2 * (yN x j : ℤ) - 1 := by
  rcases hx.1 j with h | h <;> simp [yN, h]

lemma Yof_cast (x : Fin 35 → ℤ) (hx : Good x) :
    (Yof (fOf x) : ZMod Mm) = ev bZ (fun j => (yN x j : ℤ)) := by
  rw [Yof_eq x hx, ev]; push_cast; rfl

lemma ev_x (x : Fin 35 → ℤ) (hx : Good x) :
    ev bZ x = 2 * (Yof (fOf x) : ZMod Mm) - JR bZ := by
  rw [Yof_cast x hx, ev, ev, JR, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [x_eq_y x hx j]; push_cast; ring

lemma Y_JR (x : Fin 35 → ℤ) (hx : Good x) :
    (Yof (fOf x) : ZMod Mm) * JR bZ = (wtOf (fOf x) : ZMod Mm) * JR bZ := by
  rw [Yof_cast x hx, ev_mul_JR bZ hbZ, wtOf_eq x hx]
  push_cast; rfl

lemma keyF_eq (x : Fin 35 → ℤ) (hx : Good x) :
    (keyF (fOf x) : ZMod Mm) = ev bZ (conv x x) + 140 * JR bZ := by
  have hw := wtOf_le (fOf x)
  rw [keyF, keyOf, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega), Jj_cast, ev_conv bZ hbZ, ev_x x hx]
  push_cast
  linear_combination (4 : ZMod Mm) * Y_JR x hx - JR_mul_JR bZ hbZ

lemma abs_sum_le35 (f : Fin 35 → ℤ) (K : ℤ) (h : ∀ j, |f j| ≤ K) : |∑ j, f j| ≤ 35 * K := by
  calc |∑ j, f j| ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 35, K := Finset.sum_le_sum fun j _ => h j
    _ = 35 * K := by simp

lemma conv_bound (u v : Fin 35 → ℤ) (Ku Kv : ℤ) (hu : ∀ j, |u j| ≤ Ku) (hv : ∀ j, |v j| ≤ Kv)
    (s : Fin 35) : |conv u v s| ≤ 35 * (Ku * Kv) := by
  apply abs_sum_le35
  intro j
  rw [abs_mul]
  exact mul_le_mul (hu _) (hv _) (abs_nonneg _) ((abs_nonneg _).trans (hu 0))

lemma conv_sym (u v : Fin 35 → ℤ) (hu : ∀ j, u (-j) = u j) (hv : ∀ j, v (-j) = v j)
    (s : Fin 35) : conv u v (-s) = conv u v s := by
  unfold conv
  rw [← Fintype.sum_equiv (Equiv.neg (Fin 35)) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.neg_apply]
  rw [show -s - -j = -(s - j) by abel, hu, hv]

lemma conv_zero_sym (u : Fin 35 → ℤ) (hu : ∀ j, u (-j) = u j) :
    conv u u 0 = ∑ j, u j ^ 2 := by
  unfold conv
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zero_sub, hu, sq]

lemma Bb_int_ge : (2 : ℤ) ^ 41 ≤ (Bb : ℤ) := by exact_mod_cast Bb_ge
lemma hh_int : (hh : ℤ) = 2 ^ 39 := by unfold hh; push_cast

lemma Wres_cast (w : Fin 35 → ℤ) : (Wres w : ZMod Mm) = ev bZ w := by
  unfold Wres
  have hM : (0 : ℤ) < (Mm : ℤ) := by exact_mod_cast Mm_pos
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne'), ZMod.intCast_mod]
  push_cast [ev]; rfl

lemma x_abs (x : Fin 35 → ℤ) (hx : Good x) (j : Fin 35) : |x j| ≤ 1 := by
  rcases hx.1 j with h | h <;> simp [h]

lemma q_eq (x : Fin 35 → ℤ) (hx : Good x) (w : Fin 35 → ℤ) (hws : ∀ j, w (-j) = w j)
    (hwb : ∀ j, |w j| ≤ 16) :
    ((qOf (Wsq w) (keyF (fOf x)) : ℕ) : ℤ)
      = ∑ j, conv w x j ^ 2 + 140 * (∑ j, w j) ^ 2 + 2 ^ 39 := by
  set u := conv w x with hu
  have husym : ∀ j, u (-j) = u j := conv_sym w x hws hx.2.1
  have hub : ∀ j, |u j| ≤ 560 := fun j => by
    have := conv_bound w x 16 1 hwb (x_abs x hx) j; linarith
  have huub : ∀ s, |conv u u s| ≤ 35 * (560 * 560) := fun s => conv_bound u u _ _ hub hub s
  have hS : |∑ j, w j| ≤ 560 := by have := abs_sum_le35 w 16 hwb; linarith
  have hS2 : (∑ j, w j) ^ 2 ≤ 560 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  set K : ℤ := 140 * (∑ j, w j) ^ 2 + 2 ^ 39 with hK
  have hd := digit (fun s => conv u u s + K)
    (fun s => by have := abs_le.mp (huub s); have : 0 ≤ (∑ j, w j) ^ 2 := sq_nonneg _; linarith)
    (fun s => by have := abs_le.mp (huub s); have := Bb_int_ge; linarith)
    (Wsq w * keyF (fOf x) + Hh) (by
      have e1 : ev bZ (fun s => conv u u s + K) = ev bZ (conv u u) + (K : ZMod Mm) * JR bZ := by
        rw [show (fun s => conv u u s + K) = fun s => conv u u s + (fun _ => K) s from rfl,
          ev_add, ev_const]
      rw [e1, ev_conv bZ hbZ, hu, ev_conv bZ hbZ]
      unfold Wsq Hh
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Wres_cast, keyF_eq x hx,
        ev_conv bZ hbZ, Nat.cast_mul, Jj_cast, hK]
      have hwJ := ev_mul_JR bZ hbZ w
      have hhz : (hh : ZMod Mm) = ((2 ^ 39 : ℤ) : ZMod Mm) := by
        rw [← Int.cast_natCast, hh_int]
      rw [hhz]
      push_cast at hwJ ⊢
      linear_combination (140 * (ev bZ w + ∑ j, (w j : ZMod Mm))) * hwJ)
  unfold qOf
  rw [hd, conv_zero_sym u husym, hK]; ring

lemma cOf_int (w : Fin 35 → ℤ) : ((cOf w : ℕ) : ℤ) = 140 * (∑ j, w j) ^ 2 + 2 ^ 39 := by
  unfold cOf
  rw [Nat.cast_add, Int.toNat_of_nonneg (by positivity), hh_int]

lemma nOf_int (w : Fin 35 → ℤ) : ((nOf w : ℕ) : ℤ) = ∑ j, w j ^ 2 := by
  unfold nOf
  rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]

lemma digit_unique (c c' : Fin 35 → ℤ) (h0 : ∀ s, 0 ≤ c s) (h1 : ∀ s, c s ≤ (Bb : ℤ) - 2)
    (h0' : ∀ s, 0 ≤ c' s) (h1' : ∀ s, c' s ≤ (Bb : ℤ) - 2) (h : ev bZ c = ev bZ c') :
    c 0 = c' 0 := by
  set N : ℕ := (∑ s : Fin 35, c s * (Bb : ℤ) ^ (s : ℕ)).toNat
  have hN : (N : ZMod Mm) = ev bZ c := by
    have hnn : 0 ≤ ∑ s : Fin 35, c s * (Bb : ℤ) ^ (s : ℕ) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (h0 s) (by positivity)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast [ev]; rfl
  rw [← digit c h0 h1 N hN, digit c' h0' h1' N (hN.trans h)]

lemma ev_add4 {R : Type*} [CommRing R] (b : R) (p q r t : Fin 35 → ℤ) :
    ev b (fun s => p s + q s + r s + t s) = ev b p + ev b q + ev b r + ev b t := by
  simp [ev, add_mul, Finset.sum_add_distrib]

lemma sum_id (x1 x2 x3 x4 : Fin 35 → ℤ) (g1 : Good x1) (g2 : Good x2) (g3 : Good x3)
    (g4 : Good x4)
    (hsum : ∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0)
    (w : Fin 35 → ℤ) (hws : ∀ j, w (-j) = w j) (hwb : ∀ j, |w j| ≤ 16) :
    ∑ j, conv w x1 j ^ 2 + ∑ j, conv w x2 j ^ 2 + ∑ j, conv w x3 j ^ 2 + ∑ j, conv w x4 j ^ 2
      = 140 * ∑ j, w j ^ 2 := by
  have hub : ∀ x, Good x → ∀ j, |conv w x j| ≤ 560 := fun x hx j => by
    have := conv_bound w x 16 1 hwb (x_abs x hx) j; linarith
  have huub : ∀ x, Good x → ∀ s, |conv (conv w x) (conv w x) s| ≤ 35 * (560 * 560) :=
    fun x hx s => conv_bound _ _ _ _ (hub x hx) (hub x hx) s
  have hwwb : ∀ s, |conv w w s| ≤ 35 * (16 * 16) := fun s => conv_bound w w _ _ hwb hwb s
  have hB := Bb_int_ge
  have key := digit_unique
    (fun s => (conv (conv w x1) (conv w x1) s + conv (conv w x2) (conv w x2) s
      + conv (conv w x3) (conv w x3) s + conv (conv w x4) (conv w x4) s) + 2 ^ 39)
    (fun s => 140 * conv w w s + 2 ^ 39)
    (fun s => by
      have := abs_le.mp (huub x1 g1 s); have := abs_le.mp (huub x2 g2 s)
      have := abs_le.mp (huub x3 g3 s); have := abs_le.mp (huub x4 g4 s)
      linarith)
    (fun s => by
      have := abs_le.mp (huub x1 g1 s); have := abs_le.mp (huub x2 g2 s)
      have := abs_le.mp (huub x3 g3 s); have := abs_le.mp (huub x4 g4 s)
      linarith)
    (fun s => by have := abs_le.mp (hwwb s); linarith)
    (fun s => by have := abs_le.mp (hwwb s); linarith)
    (by
      have hx : ev bZ (conv x1 x1) + ev bZ (conv x2 x2) + ev bZ (conv x3 x3)
          + ev bZ (conv x4 x4) = 140 := by
        rw [← ev_add4, show (fun s => conv x1 x1 s + conv x2 x2 s + conv x3 x3 s
          + conv x4 x4 s) = fun s => if s = 0 then (140 : ℤ) else 0 from funext hsum, ev_delta]
        push_cast; rfl
      rw [show (fun s => (conv (conv w x1) (conv w x1) s + conv (conv w x2) (conv w x2) s
          + conv (conv w x3) (conv w x3) s + conv (conv w x4) (conv w x4) s) + (2 : ℤ) ^ 39)
          = fun s => (fun s => conv (conv w x1) (conv w x1) s + conv (conv w x2) (conv w x2) s
          + conv (conv w x3) (conv w x3) s + conv (conv w x4) (conv w x4) s) s
            + (fun _ => (2 : ℤ) ^ 39) s from rfl,
        show (fun s => 140 * conv w w s + (2 : ℤ) ^ 39)
          = fun s => (fun s => 140 * conv w w s) s + (fun _ => (2 : ℤ) ^ 39) s from rfl,
        ev_add, ev_add4, ev_add, ev_const]
      have e140 : ev bZ (fun s => 140 * conv w w s) = 140 * ev bZ (conv w w) := by
        simp [ev, Finset.mul_sum, mul_assoc]
      simp only [e140, ev_conv bZ hbZ] at hx ⊢
      linear_combination (ev bZ w * ev bZ w) * hx)
  rw [conv_zero_sym _ (conv_sym w x1 hws g1.2.1), conv_zero_sym _ (conv_sym w x2 hws g2.2.1),
    conv_zero_sym _ (conv_sym w x3 hws g3.2.1), conv_zero_sym _ (conv_sym w x4 hws g4.2.1),
    conv_zero_sym w hws] at key
  linarith

lemma extract (A : SqMatrix 35) (hA : IsWilliamsonMatrix A) :
    ∃ x, Good x ∧ ∀ s, (A * A) s 0 = conv x x s := by
  obtain ⟨hpm, hsym, v, rfl⟩ := hA
  have hv : ∀ j, v j = 1 ∨ v j = -1 := fun j => by
    have := hpm j 0; simpa [Matrix.circulant_apply] using this
  have hvs : ∀ j, v (-j) = v j := fun j => by
    have := hsym.apply j 0; simpa [Matrix.circulant_apply] using this
  have hv0 : v 0 * v 0 = 1 := by rcases hv 0 with h | h <;> simp [h]
  refine ⟨fun j => v 0 * v j, ⟨fun j => ?_, fun j => by simp [hvs], hv0⟩, fun s => ?_⟩
  · rcases hv 0 with h | h <;> rcases hv j with h' | h' <;> simp [h, h']
  · simp only [Matrix.mul_apply, Matrix.circulant_apply, sub_zero, conv]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (-(v (s - j) * v j)) * hv0

/-- THE BRIDGE (to be proved): Williamson matrices of order 35 give four bit-vectors whose keys sum
to the target, and every symmetric bounded integer test sequence gives a spectral identity. -/
theorem bridge (h : HasWilliamson 35) :
    ∃ f1 f2 f3 f4 : Fin 17 → Bool,
      (keyF f1 + keyF f2 + keyF f3 + keyF f4) % Mm = Tkey ∧
      ∀ w : Fin 35 → ℤ, (∀ j, w (-j) = w j) → (∀ j, |w j| ≤ 16) →
        cOf w ≤ qOf (Wsq w) (keyF f1) ∧ cOf w ≤ qOf (Wsq w) (keyF f2) ∧
        cOf w ≤ qOf (Wsq w) (keyF f3) ∧ cOf w ≤ qOf (Wsq w) (keyF f4) ∧
        qOf (Wsq w) (keyF f1) + qOf (Wsq w) (keyF f2) + qOf (Wsq w) (keyF f3) + qOf (Wsq w) (keyF f4)
          = 140 * nOf w + 4 * cOf w := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hE⟩ := h
  obtain ⟨x1, g1, e1⟩ := extract A hA
  obtain ⟨x2, g2, e2⟩ := extract B hB
  obtain ⟨x3, g3, e3⟩ := extract C hC
  obtain ⟨x4, g4, e4⟩ := extract D hD
  have hsum : ∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0 := fun s => by
    have := congrFun (congrFun hE s) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [e1, e2, e3, e4] at this
    rw [this]; split_ifs <;> norm_num
  refine ⟨fOf x1, fOf x2, fOf x3, fOf x4, ?_, ?_⟩
  · unfold Tkey
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    have hx : ev bZ (conv x1 x1) + ev bZ (conv x2 x2) + ev bZ (conv x3 x3)
        + ev bZ (conv x4 x4) = 140 := by
      rw [← ev_add4, show (fun s => conv x1 x1 s + conv x2 x2 s + conv x3 x3 s
        + conv x4 x4 s) = fun s => if s = 0 then (140 : ℤ) else 0 from funext hsum, ev_delta]
      push_cast; rfl
    push_cast
    rw [keyF_eq x1 g1, keyF_eq x2 g2, keyF_eq x3 g3, keyF_eq x4 g4, Jj_cast]
    linear_combination hx
  · intro w hws hwb
    have q1 := q_eq x1 g1 w hws hwb
    have q2 := q_eq x2 g2 w hws hwb
    have q3 := q_eq x3 g3 w hws hwb
    have q4 := q_eq x4 g4 w hws hwb
    have hc := cOf_int w
    have hn := nOf_int w
    have hs := sum_id x1 x2 x3 x4 g1 g2 g3 g4 hsum w hws hwb
    have p1 : 0 ≤ ∑ j, conv w x1 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p2 : 0 ≤ ∑ j, conv w x2 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p3 : 0 ≤ ∑ j, conv w x3 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p4 : 0 ≤ ∑ j, conv w x4 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x1)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x2)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x3)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x4)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : (((qOf (Wsq w) (keyF (fOf x1)) + qOf (Wsq w) (keyF (fOf x2))
          + qOf (Wsq w) (keyF (fOf x3)) + qOf (Wsq w) (keyF (fOf x4)) : ℕ)) : ℤ)
          = ((140 * nOf w + 4 * cOf w : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
lemma ev_one (u : Fin 35 → ℤ) : ev (1 : ℤ) u = ∑ j, u j := by simp [ev]

lemma rowsum (x : Fin 35 → ℤ) (hx : Good x) : ∑ j, x j = 2 * (wtOf (fOf x) : ℤ) - 35 := by
  rw [wtOf_eq x hx]
  push_cast
  rw [Finset.mul_sum]
  have : ∑ j : Fin 35, x j = ∑ j : Fin 35, (2 * (yN x j : ℤ) - 1) :=
    Finset.sum_congr rfl fun j _ => x_eq_y x hx j
  rw [this, Finset.sum_sub_distrib]
  simp

lemma rowsum_sq (x1 x2 x3 x4 : Fin 35 → ℤ)
    (hsum : ∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0) :
    (∑ j, x1 j) ^ 2 + (∑ j, x2 j) ^ 2 + (∑ j, x3 j) ^ 2 + (∑ j, x4 j) ^ 2 = 140 := by
  have h1 : (1 : ℤ) ^ 35 = 1 := one_pow _
  have := congrArg (ev (1 : ℤ)) (funext hsum)
  rw [ev_add4, ev_delta, ev_conv 1 h1, ev_conv 1 h1, ev_conv 1 h1, ev_conv 1 h1] at this
  simp only [ev_one, Int.cast_id] at this
  linear_combination this

lemma sol_of_good (x1 x2 x3 x4 : Fin 35 → ℤ) (g1 : Good x1) (g2 : Good x2) (g3 : Good x3)
    (g4 : Good x4)
    (hsum : ∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0) :
    Sol (fOf x1) (fOf x2) (fOf x3) (fOf x4) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Tkey
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    have hx : ev bZ (conv x1 x1) + ev bZ (conv x2 x2) + ev bZ (conv x3 x3)
        + ev bZ (conv x4 x4) = 140 := by
      rw [← ev_add4, show (fun s => conv x1 x1 s + conv x2 x2 s + conv x3 x3 s
        + conv x4 x4 s) = fun s => if s = 0 then (140 : ℤ) else 0 from funext hsum, ev_delta]
      push_cast; rfl
    push_cast
    rw [keyF_eq x1 g1, keyF_eq x2 g2, keyF_eq x3 g3, keyF_eq x4 g4, Jj_cast]
    linear_combination hx
  · rw [← rowsum x1 g1, ← rowsum x2 g2, ← rowsum x3 g3, ← rowsum x4 g4]
    exact rowsum_sq x1 x2 x3 x4 hsum
  · intro w hws hwb
    have q1 := q_eq x1 g1 w hws hwb
    have q2 := q_eq x2 g2 w hws hwb
    have q3 := q_eq x3 g3 w hws hwb
    have q4 := q_eq x4 g4 w hws hwb
    have hc := cOf_int w
    have hn := nOf_int w
    have hs := sum_id x1 x2 x3 x4 g1 g2 g3 g4 hsum w hws hwb
    have p1 : 0 ≤ ∑ j, conv w x1 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p2 : 0 ≤ ∑ j, conv w x2 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p3 : 0 ≤ ∑ j, conv w x3 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have p4 : 0 ≤ ∑ j, conv w x4 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x1)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x2)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x3)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : ((cOf w : ℕ) : ℤ) ≤ ((qOf (Wsq w) (keyF (fOf x4)) : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    · have : (((qOf (Wsq w) (keyF (fOf x1)) + qOf (Wsq w) (keyF (fOf x2))
          + qOf (Wsq w) (keyF (fOf x3)) + qOf (Wsq w) (keyF (fOf x4)) : ℕ)) : ℤ)
          = ((140 * nOf w + 4 * cOf w : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this

/-- the multiplier `x ↦ x(2·)` -/
def mul2 (x : Fin 35 → ℤ) : Fin 35 → ℤ := fun j => x (2 * j)

def mul2Equiv : Fin 35 ≃ Fin 35 where
  toFun j := 2 * j
  invFun j := 18 * j
  left_inv := by decide
  right_inv := by decide

lemma good_mul2 (x : Fin 35 → ℤ) (hx : Good x) : Good (mul2 x) := by
  refine ⟨fun j => hx.1 _, fun j => ?_, ?_⟩
  · simp only [mul2]; rw [mul_neg, hx.2.1]
  · simp only [mul2, mul_zero]; exact hx.2.2

lemma conv_mul2 (x : Fin 35 → ℤ) (s : Fin 35) : conv (mul2 x) (mul2 x) s = conv x x (2 * s) := by
  unfold conv mul2
  refine Fintype.sum_equiv mul2Equiv _ _ (fun j => ?_)
  simp only [mul2Equiv, Equiv.coe_fn_mk, mul_sub]

lemma two_mul_eq_zero : ∀ s : Fin 35, (2 * s = 0 ↔ s = 0) := by decide

lemma pos_tau : ∀ t : Fin 17, 2 * ((pos t : ℕ) : Fin 35) = ((pos (tau t) : ℕ) : Fin 35) ∨
    2 * ((pos t : ℕ) : Fin 35) = -((pos (tau t) : ℕ) : Fin 35) := by decide

lemma fOf_mul2 (x : Fin 35 → ℤ) (hx : Good x) : fOf (mul2 x) = fOf x ∘ tau := by
  funext t
  have e : mul2 x ((pos t : ℕ) : Fin 35) = x ((pos (tau t) : ℕ) : Fin 35) := by
    unfold mul2
    rcases pos_tau t with h | h <;> rw [h]
    rw [hx.2.1]
  simp only [fOf, Function.comp, e]

lemma sol_iter (k : ℕ) : ∀ x1 x2 x3 x4 : Fin 35 → ℤ, Good x1 → Good x2 → Good x3 → Good x4 →
    (∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0) →
    Sol (fOf x1 ∘ tau^[k]) (fOf x2 ∘ tau^[k]) (fOf x3 ∘ tau^[k]) (fOf x4 ∘ tau^[k]) := by
  induction k with
  | zero =>
    intro x1 x2 x3 x4 g1 g2 g3 g4 hsum
    simpa using sol_of_good x1 x2 x3 x4 g1 g2 g3 g4 hsum
  | succ k ih =>
    intro x1 x2 x3 x4 g1 g2 g3 g4 hsum
    have := ih (mul2 x1) (mul2 x2) (mul2 x3) (mul2 x4) (good_mul2 x1 g1) (good_mul2 x2 g2)
      (good_mul2 x3 g3) (good_mul2 x4 g4) (fun s => by
        simp only [conv_mul2]; rw [hsum (2 * s)]; simp only [two_mul_eq_zero])
    rw [fOf_mul2 x1 g1, fOf_mul2 x2 g2, fOf_mul2 x3 g3, fOf_mul2 x4 g4] at this
    simpa only [Function.iterate_succ', Function.comp_assoc] using this

theorem bridge2 (h : HasWilliamson 35) :
    ∃ f1 f2 f3 f4 : Fin 17 → Bool, ∀ k : ℕ,
      Sol (f1 ∘ tau^[k]) (f2 ∘ tau^[k]) (f3 ∘ tau^[k]) (f4 ∘ tau^[k]) := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hE⟩ := h
  obtain ⟨x1, g1, e1⟩ := extract A hA
  obtain ⟨x2, g2, e2⟩ := extract B hB
  obtain ⟨x3, g3, e3⟩ := extract C hC
  obtain ⟨x4, g4, e4⟩ := extract D hD
  have hsum : ∀ s, conv x1 x1 s + conv x2 x2 s + conv x3 x3 s + conv x4 x4 s
      = if s = 0 then 140 else 0 := fun s => by
    have := congrFun (congrFun hE s) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [e1, e2, e3, e4] at this
    rw [this]; split_ifs <;> norm_num
  exact ⟨fOf x1, fOf x2, fOf x3, fOf x4, fun k => sol_iter k x1 x2 x3 x4 g1 g2 g3 g4 hsum⟩


end Bridge


/-- Unbalanced binary search tree keyed by naturals; each node carries the list of payloads
inserted under its key. -/
inductive Tr (α : Type) : Type where
  | leaf : Tr α
  | node (l : Tr α) (k : ℕ) (vs : List α) (r : Tr α) : Tr α

/-- Force a tree to weak head normal form before passing it on (keeps kernel evaluation shallow). -/
def Tr.force {α β : Type} (t : Tr α) (f : Tr α → β) : β :=
  match t with
  | .leaf => f .leaf
  | .node l k vs r => f (.node l k vs r)

def Tr.ins {α : Type} (k : ℕ) (v : α) : Tr α → Tr α
  | .leaf => .node .leaf k [v] .leaf
  | .node l k' vs r =>
      cond (Nat.blt k k') (Tr.force (Tr.ins k v l) fun l' => .node l' k' vs r)
        (cond (Nat.blt k' k) (Tr.force (Tr.ins k v r) fun r' => .node l k' vs r') (.node l k' (v :: vs) r))

/-- Insert `(key x, val x)` for every `x` in the list, forcing the tree after each step. -/
def Tr.insAll {α β : Type} (key : β → ℕ) (val : β → α) : List β → Tr α → Tr α
  | [], t => t
  | x :: xs, t => Tr.force (Tr.ins (key x) (val x) t) fun t' => Tr.insAll key val xs t'

def Tr.find {α : Type} (k : ℕ) : Tr α → List α
  | .leaf => []
  | .node l k' vs r => cond (Nat.blt k k') (Tr.find k l) (cond (Nat.blt k' k) (Tr.find k r) vs)

def Tr.toList {α : Type} : Tr α → List (ℕ × List α)
  | .leaf => []
  | .node l k vs r => Tr.toList l ++ (k, vs) :: Tr.toList r

/-- Group a list of `(code, value)` pairs by code: a list of `(code, values)`. -/
def groupP (l : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  Tr.toList (Tr.insAll (fun x => x.1) (fun x => x.2) l Tr.leaf)

/-- Bits at the residues `b % m`, `b ∈ B`. -/
def maskOf1 (m : ℕ) (B : List ℕ) : ℕ :=
  B.foldl (fun acc b => Nat.lor acc (Nat.shiftLeft 1 (Nat.mod b m))) 0

/-- Bits at `a % m + b % m` (no reduction), given the mask `mb = maskOf1 m B`. -/
def maskSum (m : ℕ) (A : List ℕ) (mb : ℕ) : ℕ :=
  A.foldl (fun acc a => Nat.lor acc (Nat.shiftLeft mb (Nat.mod a m))) 0

/-- Bits at `m - d % m`, `d ∈ D`. -/
def maskNeg (m : ℕ) (D : List ℕ) : ℕ :=
  D.foldl (fun acc d => Nat.lor acc (Nat.shiftLeft 1 (Nat.sub m (Nat.mod d m)))) 0

/-- Copies of a mask shifted by `-m, 0, m, 2m`. -/
def spread (m x : ℕ) : ℕ :=
  Nat.lor (Nat.lor x (Nat.shiftLeft x m)) (Nat.lor (Nat.shiftLeft x (Nat.mul 2 m)) (Nat.shiftRight x m))

/-- The spread mask of all residue sums `a % m + b % m`. -/
def mabOf (m : ℕ) (A B : List ℕ) : ℕ := spread m (maskSum m A (maskOf1 m B))

/-- Offset attached to `c`: `T % m + m - c % m`. -/
def offC (T m c : ℕ) : ℕ := Nat.sub (Nat.add (Nat.mod T m) m) (Nat.mod c m)

/-- Some `d ∈ D` (through its mask `md`) may complete `c` to a solution modulo `m`. -/
def hitC (T m mab md c : ℕ) : Bool :=
  !(Nat.beq (Nat.land mab (Nat.shiftLeft md (offC T m c))) 0)

/-- The pair `(c, d)` may complete to a solution modulo `m`. -/
def hitD (T m mab c d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mab (Nat.add (offC T m c) (Nat.sub m (Nat.mod d m)))) 1) 1

/-- No `a ∈ A`, `b ∈ B` with `(a + b + s) % M = T`. -/
def exactNone (M T : ℕ) (A B : List ℕ) (s : ℕ) : Bool :=
  A.all fun a => B.all fun b => !(Nat.beq (Nat.mod (Nat.add (Nat.add a b) s) M) T)

/-- Exclusion of `(a + b + c + d) % M = T` over four lists. Residues modulo `m1` and `m2` are used
as filters through bit masks; an exact scan is done only when both filters hit. -/
def subOK (M T m1 m2 : ℕ) (A B C D : List ℕ) : Bool :=
  C.all fun c =>
    cond (hitC T m1 (mabOf m1 A B) (maskNeg m1 D) c && hitC T m2 (mabOf m2 A B) (maskNeg m2 D) c)
      (D.all fun d =>
        cond (hitD T m1 (mabOf m1 A B) c d && hitD T m2 (mabOf m2 A B) c d)
          (exactNone M T A B (Nat.add c d)) true)
      true

/-- Coarse groups of a list of `(code, K)` pairs by `K % m5`; inside each coarse group the values
`K` are split into fine lists by `code`. Result: `(K % m5, fine lists)`. -/
def cg (m5 : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × List (List ℕ)) :=
  (Tr.toList (Tr.insAll (fun x => Nat.mod x.2 m5) (fun x => x) S Tr.leaf)).map fun g =>
    (g.1, (groupP g.2).map Prod.snd)

/-- Insert all pairs `(ga, gb)`, `gb ∈ G2`, for every `ga` in the list. -/
def pairIns (m5 : ℕ) (G2 : List (ℕ × List (List ℕ))) :
    List (ℕ × List (List ℕ)) → Tr (List (List ℕ) × List (List ℕ)) → Tr (List (List ℕ) × List (List ℕ))
  | [], t => t
  | ga :: G1, t =>
      Tr.force (Tr.insAll (fun gb => Nat.mod (Nat.add ga.1 gb.1) m5) (fun gb => (ga.2, gb.2)) G2 t)
        fun t' => pairIns m5 G2 G1 t'

/-- Tree of all pairs of coarse groups `(ga, gb)`, keyed by `(ga.1 + gb.1) % m5`. -/
def pairTree (m5 : ℕ) (G1 G2 : List (ℕ × List (List ℕ))) :
    Tr (List (List ℕ) × List (List ℕ)) :=
  pairIns m5 G2 G1 Tr.leaf

/-- Full exclusion for one case: lists of `(code, K)`; no four entries (one per list) have
`K`-sum congruent to `T` modulo `M`. -/
def caseOK (M T m5 m1 m2 : ℕ) (S1 S2 S3 S4 : List (ℕ × ℕ)) : Bool :=
  (cg m5 S3).all fun gc => (cg m5 S4).all fun gd =>
    (Tr.find (Nat.mod (Nat.sub (Nat.add (Nat.mod T m5) m5) (Nat.mod (Nat.add gc.1 gd.1) m5)) m5)
        (pairTree m5 (cg m5 S1) (cg m5 S2))).all fun ab =>
      ab.1.all fun A => ab.2.all fun B => gc.2.all fun C => gd.2.all fun D =>
        subOK M T m1 m2 A B C D

/-- Insert all pairs `(c, d)`, `d ∈ Ld`, `c.1 ≤ d.1`, for every `c` in the list. -/
def labIns (m7 : ℕ) (Ld : List (ℕ × ℕ)) : List (ℕ × ℕ) → Tr (ℕ × ℕ) → Tr (ℕ × ℕ)
  | [], t => t
  | c :: cs, t =>
      Tr.force (Tr.insAll (fun d => Nat.mod (Nat.add c.2 d.2) m7) (fun d => (c.1, d.1))
          (Ld.filter fun d => Nat.ble c.1 d.1) t)
        fun t' => labIns m7 Ld cs t'

/-- Every quadruple `a ∈ La, b ∈ Lb, c ∈ Lc, d ∈ Ld` of labelled keys `(label, key)` with sorted
labels whose keys sum to `T7` mod `m7` has a label quadruple accepted by `ok`. -/
def cover4 (m7 T7 : ℕ) (ok : ℕ × ℕ × ℕ × ℕ → Bool) (La Lb Lc Ld : List (ℕ × ℕ)) : Bool :=
  La.all fun a => Lb.all fun b =>
    cond (Nat.ble a.1 b.1)
      ((Tr.find (Nat.mod (Nat.sub (Nat.add (Nat.mod T7 m7) m7) (Nat.mod (Nat.add a.2 b.2) m7)) m7)
          (labIns m7 Ld Lc Tr.leaf)).all fun cd =>
        cond (Nat.ble b.1 cd.1) (ok (a.1, b.1, cd.1, cd.2)) true)
      true

/-- Survivor mask: bit `j` is set iff the `j`-th element passes `ok`. -/
def maskOf (ok : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | y :: ys => Nat.add (cond (ok y) 1 0) (Nat.mul 2 (maskOf ok ys))

/-- The elements selected by a mask. -/
def survOf : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, y :: ys => cond (Nat.beq (Nat.mod m 2) 1) (y :: survOf (Nat.div m 2) ys) (survOf (Nat.div m 2) ys)

/-! ### Helper lemmas -/

lemma force_eq {α β : Type} (t : Tr α) (f : Tr α → β) : Tr.force t f = f t := by
  cases t <;> rfl

lemma blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt_eq]

lemma blt_false_iff (a b : ℕ) : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, blt_iff]

lemma ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

lemma blt_self (k : ℕ) : Nat.blt k k = false := by
  rw [blt_false_iff]; omega

lemma find_ins_self {α : Type} (k : ℕ) (v : α) (t : Tr α) : v ∈ Tr.find k (Tr.ins k v t) := by
  induction t with
  | leaf => simp [Tr.ins, Tr.find, blt_self]
  | node l k' vs r ihl ihr =>
    rw [Tr.ins]
    cases h1 : Nat.blt k k' with
    | true =>
      simp only [cond_true, force_eq]
      simp only [Tr.find, h1, cond_true]; exact ihl
    | false =>
      cases h2 : Nat.blt k' k with
      | true =>
        simp only [cond_true, cond_false, force_eq]
        simp only [Tr.find, h1, h2, cond_true, cond_false]; exact ihr
      | false =>
        simp only [cond_false]
        simp [Tr.find, h1, h2]

lemma find_ins_mono {α : Type} (k k' : ℕ) (v x : α) (t : Tr α) (hx : x ∈ Tr.find k t) :
    x ∈ Tr.find k (Tr.ins k' v t) := by
  induction t with
  | leaf => simp [Tr.find] at hx
  | node l k0 vs r ihl ihr =>
    rw [Tr.ins]
    simp only [Tr.find] at hx
    cases h1 : Nat.blt k' k0 with
    | true =>
      simp only [cond_true, force_eq]
      simp only [Tr.find]
      cases h3 : Nat.blt k k0 with
      | true => rw [h3] at hx; simp only [cond_true] at hx ⊢; exact ihl hx
      | false => rw [h3] at hx; simpa only [cond_false] using hx
    | false =>
      cases h2 : Nat.blt k0 k' with
      | true =>
        simp only [cond_true, cond_false, force_eq]
        simp only [Tr.find]
        cases h3 : Nat.blt k k0 with
        | true => rw [h3] at hx; simpa only [cond_true] using hx
        | false =>
          rw [h3] at hx; simp only [cond_false] at hx ⊢
          cases h4 : Nat.blt k0 k with
          | true => rw [h4] at hx; simp only [cond_true] at hx ⊢; exact ihr hx
          | false => rw [h4] at hx; simpa only [cond_false] using hx
      | false =>
        simp only [cond_false]
        simp only [Tr.find]
        cases h3 : Nat.blt k k0 with
        | true => rw [h3] at hx; simpa only [cond_true] using hx
        | false =>
          rw [h3] at hx; simp only [cond_false] at hx ⊢
          cases h4 : Nat.blt k0 k with
          | true => rw [h4] at hx; simpa only [cond_true] using hx
          | false => rw [h4] at hx; simp only [cond_false] at hx ⊢; exact List.mem_cons_of_mem _ hx

lemma find_insAll_mono {α β : Type} (key : β → ℕ) (val : β → α) (l : List β) (t : Tr α)
    (k : ℕ) (x : α) (hx : x ∈ Tr.find k t) : x ∈ Tr.find k (Tr.insAll key val l t) := by
  induction l generalizing t with
  | nil => exact hx
  | cons y ys ih => rw [Tr.insAll, force_eq]; exact ih _ (find_ins_mono _ _ _ _ _ hx)

lemma find_insAll_mem {α β : Type} (key : β → ℕ) (val : β → α) (l : List β) (t : Tr α)
    (y : β) (hy : y ∈ l) : val y ∈ Tr.find (key y) (Tr.insAll key val l t) := by
  induction l generalizing t with
  | nil => simp at hy
  | cons z zs ih =>
    rw [Tr.insAll, force_eq]
    rcases List.mem_cons.1 hy with rfl | h
    · exact find_insAll_mono _ _ _ _ _ _ (find_ins_self _ _ _)
    · exact ih _ h

lemma toList_of_find {α : Type} (k : ℕ) (x : α) (t : Tr α) (hx : x ∈ Tr.find k t) :
    ∃ vs, (k, vs) ∈ Tr.toList t ∧ x ∈ vs := by
  induction t with
  | leaf => simp [Tr.find] at hx
  | node l k0 vs r ihl ihr =>
    simp only [Tr.find] at hx
    simp only [Tr.toList, List.mem_append, List.mem_cons]
    cases h1 : Nat.blt k k0 with
    | true =>
      rw [h1] at hx; simp only [cond_true] at hx
      obtain ⟨ws, h, h'⟩ := ihl hx
      exact ⟨ws, Or.inl h, h'⟩
    | false =>
      rw [h1] at hx; simp only [cond_false] at hx
      cases h2 : Nat.blt k0 k with
      | true =>
        rw [h2] at hx; simp only [cond_true] at hx
        obtain ⟨ws, h, h'⟩ := ihr hx
        exact ⟨ws, Or.inr (Or.inr h), h'⟩
      | false =>
        rw [h2] at hx; simp only [cond_false] at hx
        rw [blt_false_iff] at h1 h2
        have : k = k0 := by omega
        subst this
        exact ⟨vs, Or.inr (Or.inl rfl), hx⟩

lemma groupP_mem (l : List (ℕ × ℕ)) (x : ℕ × ℕ) (hx : x ∈ l) :
    ∃ F ∈ (groupP l).map Prod.snd, x.2 ∈ F := by
  obtain ⟨vs, h1, h2⟩ := toList_of_find _ _ _
    (find_insAll_mem (fun x : ℕ × ℕ => x.1) (fun x => x.2) l Tr.leaf x hx)
  exact ⟨vs, List.mem_map.2 ⟨_, h1, rfl⟩, h2⟩

lemma cg_mem (m5 : ℕ) (S : List (ℕ × ℕ)) (x : ℕ × ℕ) (hx : x ∈ S) :
    ∃ g ∈ cg m5 S, g.1 = x.2 % m5 ∧ ∃ F ∈ g.2, x.2 ∈ F := by
  obtain ⟨vs, h1, h2⟩ := toList_of_find _ _ _
    (find_insAll_mem (fun x : ℕ × ℕ => Nat.mod x.2 m5) (fun x => x) S Tr.leaf x hx)
  obtain ⟨F, hF, hxF⟩ := groupP_mem vs x h2
  exact ⟨_, List.mem_map.2 ⟨_, h1, rfl⟩, rfl, F, hF, hxF⟩

lemma pairIns_mono (m5 : ℕ) (G2 G1 : List (ℕ × List (List ℕ)))
    (t : Tr (List (List ℕ) × List (List ℕ))) (k : ℕ) (y : List (List ℕ) × List (List ℕ))
    (hy : y ∈ Tr.find k t) : y ∈ Tr.find k (pairIns m5 G2 G1 t) := by
  induction G1 generalizing t with
  | nil => exact hy
  | cons ga G1 ih => rw [pairIns, force_eq]; exact ih _ (find_insAll_mono _ _ _ _ _ _ hy)

lemma pairIns_mem (m5 : ℕ) (G2 G1 : List (ℕ × List (List ℕ)))
    (t : Tr (List (List ℕ) × List (List ℕ))) (ga gb : ℕ × List (List ℕ))
    (ha : ga ∈ G1) (hb : gb ∈ G2) :
    (ga.2, gb.2) ∈ Tr.find ((ga.1 + gb.1) % m5) (pairIns m5 G2 G1 t) := by
  induction G1 generalizing t with
  | nil => simp at ha
  | cons g G1 ih =>
    rw [pairIns, force_eq]
    rcases List.mem_cons.1 ha with rfl | h
    · exact pairIns_mono _ _ _ _ _ _ (find_insAll_mem (fun gb => Nat.mod (Nat.add ga.1 gb.1) m5)
        (fun gb => (ga.2, gb.2)) G2 t gb hb)
    · exact ih _ h

lemma labIns_mono (m7 : ℕ) (Ld Lc : List (ℕ × ℕ)) (t : Tr (ℕ × ℕ)) (k : ℕ) (y : ℕ × ℕ)
    (hy : y ∈ Tr.find k t) : y ∈ Tr.find k (labIns m7 Ld Lc t) := by
  induction Lc generalizing t with
  | nil => exact hy
  | cons c Lc ih => rw [labIns, force_eq]; exact ih _ (find_insAll_mono _ _ _ _ _ _ hy)

lemma labIns_mem (m7 : ℕ) (Ld Lc : List (ℕ × ℕ)) (t : Tr (ℕ × ℕ)) (c d : ℕ × ℕ)
    (hc : c ∈ Lc) (hd : d ∈ Ld) (hcd : c.1 ≤ d.1) :
    (c.1, d.1) ∈ Tr.find ((c.2 + d.2) % m7) (labIns m7 Ld Lc t) := by
  induction Lc generalizing t with
  | nil => simp at hc
  | cons g Lc ih =>
    rw [labIns, force_eq]
    rcases List.mem_cons.1 hc with rfl | h
    · have hdf : d ∈ Ld.filter (fun d => Nat.ble c.1 d.1) :=
        List.mem_filter.2 ⟨hd, (ble_iff _ _).2 hcd⟩
      exact labIns_mono _ _ _ _ _ _ (find_insAll_mem (fun d => Nat.mod (Nat.add c.2 d.2) m7)
        (fun d => (c.1, d.1)) _ t d hdf)
    · exact ih _ h

lemma key_lemma (m t s r : ℕ) (hm : 0 < m) (ht : t % m = (s + r) % m) :
    (t % m + m - r % m) % m = s % m := by
  have h1 := Nat.mod_lt r hm
  have e : (t % m + m - r % m) + r % m = t % m + m := by omega
  have : Nat.ModEq m ((t % m + m - r % m) + r) (s + r) := by
    have h2 : Nat.ModEq m ((t % m + m - r % m) + r) ((t % m + m - r % m) + r % m) :=
      Nat.ModEq.add_left _ (Nat.mod_modEq r m).symm
    rw [e] at h2
    refine h2.trans ?_
    unfold Nat.ModEq; rw [Nat.add_mod_right, Nat.mod_mod, ht]
  exact Nat.ModEq.add_right_cancel' r this

/-! ### Bit masks -/

lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

lemma foldl_lor_testBit {β : Type} (g : β → ℕ) (l : List β) (acc i : ℕ)
    (h : acc.testBit i = true ∨ ∃ x ∈ l, (g x).testBit i = true) :
    (l.foldl (fun acc x => Nat.lor acc (g x)) acc).testBit i = true := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons y ys ih =>
    simp only [List.foldl]
    apply ih
    rcases h with h | ⟨x, hx, hxi⟩
    · left; simp [h]
    · rcases List.mem_cons.1 hx with rfl | hx'
      · left; simp [hxi]
      · right; exact ⟨x, hx', hxi⟩

lemma one_shl_bit (n : ℕ) : (Nat.shiftLeft 1 n).testBit n = true := by
  rw [shl_eq, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

lemma shl_bit (x s i : ℕ) (h : x.testBit i = true) : (Nat.shiftLeft x s).testBit (s + i) = true := by
  rw [shl_eq, Nat.testBit_shiftLeft]; simp [h]

lemma maskOf1_bit (m : ℕ) (B : List ℕ) (b : ℕ) (hb : b ∈ B) :
    (maskOf1 m B).testBit (b % m) = true := by
  unfold maskOf1
  exact foldl_lor_testBit (fun b => Nat.shiftLeft 1 (Nat.mod b m)) B 0 _
    (Or.inr ⟨b, hb, one_shl_bit _⟩)

lemma maskSum_bit (m : ℕ) (A : List ℕ) (mb a i : ℕ) (ha : a ∈ A) (hi : mb.testBit i = true) :
    (maskSum m A mb).testBit (a % m + i) = true := by
  unfold maskSum
  exact foldl_lor_testBit (fun a => Nat.shiftLeft mb (Nat.mod a m)) A 0 _
    (Or.inr ⟨a, ha, shl_bit _ _ _ hi⟩)

lemma maskNeg_bit (m : ℕ) (D : List ℕ) (d : ℕ) (hd : d ∈ D) :
    (maskNeg m D).testBit (m - d % m) = true := by
  unfold maskNeg
  exact foldl_lor_testBit (fun d => Nat.shiftLeft 1 (Nat.sub m (Nat.mod d m))) D 0 _
    (Or.inr ⟨d, hd, one_shl_bit _⟩)

lemma spread_bit (m x v u : ℕ) (hv : x.testBit v = true)
    (h : v = u ∨ v + m = u ∨ v + 2 * m = u ∨ v = u + m) : (spread m x).testBit u = true := by
  unfold spread
  simp only [lor_eq, shl_eq, shr_eq, Nat.testBit_lor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with rfl | rfl | rfl | rfl
  · left; left; exact hv
  · left; right; refine ⟨by omega, ?_⟩; simpa using hv
  · right; left; refine ⟨by first | omega | simp [Nat.mul_eq], ?_⟩; simpa [Nat.mul_eq] using hv
  · right; right; rw [Nat.add_comm]; exact hv

lemma hitD_of (T m mab c d : ℕ) (h : mab.testBit (offC T m c + (m - d % m)) = true) :
    hitD T m mab c d = true := by
  unfold hitD
  change Nat.beq (Nat.land (Nat.shiftRight mab (offC T m c + (m - d % m))) 1) 1 = true
  rw [beq_iff, land_eq, shr_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  simpa using h

lemma hitC_of (T m mab md c u : ℕ) (hu : mab.testBit u = true) (hle : offC T m c ≤ u)
    (hmd : md.testBit (u - offC T m c) = true) : hitC T m mab md c = true := by
  unfold hitC
  have hb : (Nat.land mab (Nat.shiftLeft md (offC T m c))).testBit u = true := by
    rw [land_eq, shl_eq, Nat.testBit_land, Nat.testBit_shiftLeft]; simp [hu, hmd, hle]
  cases h : Nat.beq (Nat.land mab (Nat.shiftLeft md (offC T m c))) 0 with
  | false => rfl
  | true =>
    rw [beq_iff] at h
    rw [h, Nat.zero_testBit] at hb
    exact absurd hb (by decide)

lemma hits (M T m : ℕ) (A B D : List ℕ) (a b c d : ℕ) (hm : m ∣ M) (pm : 0 < m)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D) (hs : (a + b + c + d) % M = T) :
    hitC T m (mabOf m A B) (maskNeg m D) c = true ∧ hitD T m (mabOf m A B) c d = true := by
  have hra := Nat.mod_lt a pm
  have hrb := Nat.mod_lt b pm
  have hrc := Nat.mod_lt c pm
  have hrd := Nat.mod_lt d pm
  have htm := Nat.mod_lt T pm
  have hsum : (a % m + b % m + c % m + d % m) % m = T % m := by
    rw [← hs, Nat.mod_mod_of_dvd _ hm]
    have := (((Nat.mod_modEq a m).add (Nat.mod_modEq b m)).add (Nat.mod_modEq c m)).add
      (Nat.mod_modEq d m)
    exact this
  have hx : (maskSum m A (maskOf1 m B)).testBit (a % m + b % m) = true :=
    maskSum_bit m A _ a _ ha (maskOf1_bit m B b hb)
  have hoff : offC T m c = T % m + m - c % m := rfl
  have hspread : (mabOf m A B).testBit (offC T m c + (m - d % m)) = true := by
    unfold mabOf
    apply spread_bit m _ _ _ hx
    rw [hoff]
    have hdm := Nat.div_add_mod (a % m + b % m + c % m + d % m) m
    rw [hsum] at hdm
    obtain ⟨q, hq⟩ : ∃ q, q = (a % m + b % m + c % m + d % m) / m := ⟨_, rfl⟩
    rw [← hq] at hdm
    have hq4 : q < 4 := by
      rw [hq, Nat.div_lt_iff_lt_mul pm]; omega
    interval_cases q <;> omega
  refine ⟨?_, hitD_of T m _ c d hspread⟩
  refine hitC_of T m _ _ c _ hspread (by omega) ?_
  rw [Nat.add_sub_cancel_left]
  exact maskNeg_bit m D d hd

lemma subOK_sound (M T m1 m2 : ℕ) (A B C D : List ℕ) (h1 : m1 ∣ M) (h2 : m2 ∣ M)
    (p1 : 0 < m1) (p2 : 0 < m2) (h : subOK M T m1 m2 A B C D = true)
    (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) :
    (a + b + c + d) % M ≠ T := by
  intro hs
  obtain ⟨hC1, hD1⟩ := hits M T m1 A B D a b c d h1 p1 ha hb hd hs
  obtain ⟨hC2, hD2⟩ := hits M T m2 A B D a b c d h2 p2 ha hb hd hs
  unfold subOK at h
  rw [List.all_eq_true] at h
  have hcC := h c hc
  rw [hC1, hC2, Bool.and_true, cond_true, List.all_eq_true] at hcC
  have hdD := hcC d hd
  rw [hD1, hD2, Bool.and_true, cond_true] at hdD
  unfold exactNone at hdD
  rw [List.all_eq_true] at hdD
  have hab := hdD a ha
  rw [List.all_eq_true] at hab
  have hab' := hab b hb
  have e : Nat.beq (Nat.mod (Nat.add (Nat.add a b) (Nat.add c d)) M) T = true := by
    rw [beq_iff]; rw [← hs]; show (a + b + (c + d)) % M = _; rw [Nat.add_assoc (a + b)]
  rw [e] at hab'
  exact absurd hab' (by decide)

/-! ### Main theorems -/

theorem survOf_maskOf (ok : ℕ → Bool) (ys : List ℕ) (y : ℕ) (hy : y ∈ ys) (hok : ok y = true) :
    y ∈ survOf (maskOf ok ys) ys := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    have hm : maskOf ok (z :: zs) = cond (ok z) 1 0 + 2 * maskOf ok zs := rfl
    have hm2 : Nat.mod (maskOf ok (z :: zs)) 2 = cond (ok z) 1 0 := by
      rw [hm]; show (_ + _) % 2 = _; cases ok z <;> simp
    have hd2 : Nat.div (maskOf ok (z :: zs)) 2 = maskOf ok zs := by
      rw [hm]; show (_ + _) / 2 = _; cases ok z <;> simp <;> omega
    rw [survOf, hm2, hd2]
    rcases List.mem_cons.1 hy with rfl | h
    · rw [hok]; simp
    · cases ok z
      · exact ih h
      · exact List.mem_cons_of_mem _ (ih h)

theorem caseOK_sound (M T m5 m1 m2 : ℕ) (h5 : m5 ∣ M) (h1 : m1 ∣ M) (h2 : m2 ∣ M)
    (p5 : 0 < m5) (p1 : 0 < m1) (p2 : 0 < m2) (S1 S2 S3 S4 : List (ℕ × ℕ))
    (h : caseOK M T m5 m1 m2 S1 S2 S3 S4 = true)
    (a b c d : ℕ × ℕ) (ha : a ∈ S1) (hb : b ∈ S2) (hc : c ∈ S3) (hd : d ∈ S4) :
    (a.2 + b.2 + c.2 + d.2) % M ≠ T := by
  intro hs
  obtain ⟨ga, hga, hga1, A, hA, haA⟩ := cg_mem m5 S1 a ha
  obtain ⟨gb, hgb, hgb1, B, hB, hbB⟩ := cg_mem m5 S2 b hb
  obtain ⟨gc, hgc, hgc1, C, hC, hcC⟩ := cg_mem m5 S3 c hc
  obtain ⟨gd, hgd, hgd1, D, hD, hdD⟩ := cg_mem m5 S4 d hd
  unfold caseOK at h
  rw [List.all_eq_true] at h
  have h' := h gc hgc
  rw [List.all_eq_true] at h'
  have h'' := h' gd hgd
  rw [List.all_eq_true] at h''
  have e : (ga.1 + gb.1 + (gc.1 + gd.1)) % m5 = (a.2 + b.2 + c.2 + d.2) % m5 := by
    rw [hga1, hgb1, hgc1, hgd1]
    have := ((Nat.mod_modEq a.2 m5).add (Nat.mod_modEq b.2 m5)).add
      ((Nat.mod_modEq c.2 m5).add (Nat.mod_modEq d.2 m5))
    unfold Nat.ModEq at this
    rw [this, ← Nat.add_assoc]
  have hT : T % m5 = (ga.1 + gb.1 + (gc.1 + gd.1)) % m5 := by
    rw [e, ← hs, Nat.mod_mod_of_dvd _ h5]
  have hkey : Nat.mod (Nat.sub (Nat.add (Nat.mod T m5) m5) (Nat.mod (Nat.add gc.1 gd.1) m5)) m5
      = (ga.1 + gb.1) % m5 :=
    key_lemma m5 T (ga.1 + gb.1) (gc.1 + gd.1) p5 hT
  rw [hkey] at h''
  have h3 := h'' _ (pairIns_mem m5 (cg m5 S2) (cg m5 S1) Tr.leaf ga gb hga hgb)
  simp only [List.all_eq_true] at h3
  exact subOK_sound M T m1 m2 A B C D h1 h2 p1 p2 (h3 A hA B hB C hC D hD)
    a.2 b.2 c.2 d.2 haA hbB hcC hdD hs

theorem cover4_sound (m7 T7 : ℕ) (p7 : 0 < m7) (ok : ℕ × ℕ × ℕ × ℕ → Bool)
    (La Lb Lc Ld : List (ℕ × ℕ)) (h : cover4 m7 T7 ok La Lb Lc Ld = true)
    (a b c d : ℕ × ℕ) (ha : a ∈ La) (hb : b ∈ Lb) (hc : c ∈ Lc) (hd : d ∈ Ld)
    (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) (hcd : c.1 ≤ d.1)
    (hs : (a.2 + b.2 + c.2 + d.2) % m7 = T7 % m7) :
    ok (a.1, b.1, c.1, d.1) = true := by
  unfold cover4 at h
  rw [List.all_eq_true] at h
  have h1 := h a ha
  rw [List.all_eq_true] at h1
  have h2 := h1 b hb
  have hab' : Nat.ble a.1 b.1 = true := (ble_iff _ _).2 hab
  rw [hab', cond_true, List.all_eq_true] at h2
  have hkey : Nat.mod (Nat.sub (Nat.add (Nat.mod T7 m7) m7) (Nat.mod (Nat.add a.2 b.2) m7)) m7
      = (c.2 + d.2) % m7 := by
    refine key_lemma m7 T7 (c.2 + d.2) (a.2 + b.2) p7 ?_
    rw [← hs]; congr 1; ring
  rw [hkey] at h2
  have h3 := h2 _ (labIns_mem m7 Ld Lc Tr.leaf c d hc hd hcd)
  have hbc' : Nat.ble b.1 c.1 = true := (ble_iff _ _).2 hbc
  simpa [hbc'] using h3


/-! ### Search data and kernel-friendly definitions -/
def M7 : ℕ := Bb ^ 7 - 1
def M5 : ℕ := Bb ^ 5 - 1
def MH1 : ℕ := 100591
def MH2 : ℕ := 100801
def posL : List ℕ := [21, 7, 15, 1, 22, 8, 29, 30, 16, 2, 23, 9, 10, 31, 17, 3, 24]
def PwN (t : ℕ) : ℕ := Nat.add (Nat.pow Bb (posL.getD t 0)) (Nat.pow Bb (Nat.sub 35 (posL.getD t 0)))
/-- contribution of the bit pattern `p` of a group of `len` positions starting at `off` -/
def gvN (off : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len + 1, p => Nat.add (gvN off len p) (cond (Nat.testBit p len) (PwN (Nat.add off len)) 0)
/-- number of set bits among the lowest `len` bits -/
def popN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | len + 1, p => Nat.add (popN len p) (cond (Nat.testBit p len) 1 0)
def gl0 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [16222627248595243481035255203761269986150836683072611312314513612189390204629042130737770790881139108483561129606815044674994250815203951249681331223898513726032575061441269392233735551779714286382141226831841395546011549780385843560715138320884100000000000000, 4106718354134393414763370027908820067984279862530323040684586355587793508115127033291605664238687945739399287192005650163054217901081811318637346794045170128108440034180156872813694822999985651261511184174343922422036902403389574941384892452246738688561016261502319805723089716520521523180237644250972518876739598064227014780157954916760290000000]
  | 2 => [4106718354134393414763370027908820067984279862530323040684586355587793508115127033291621886865936540982880322447209411433040368737764883929949661307657359518313069076310894643604575962108469212391117999219018916672852106354639256272608790965972771263622457530894553541274869430806903664407069485646518530426519983907787729918478839016760290000000]
  | _ => []
def gl1 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [7358377853685895587269643107544209797954676373422833249068464830095381306988423858372333523604131208718597691598154318048411204431712275300063315860493096809475019861021377110587459201840473940328801679089944147567043625989018468349000000000000000, 471551949595376546145820131481939588951172327680250787637487497020811993931355199647230605797528919676234243909871684041743393968239963597280681002606228301434739538855608564133237017345561968797820005997651187020122892729721336414879814154127248383398995602561577840168003054175924781660745435542774498686095725674873006452069111229126651178841676111858910855013160247694942096231540410000000000000000000002204647215890, 35765169998036754453961047399907918531178060950930114820406311707152846282032255123768398483869007517359583861251465076046219578286854956794284174494961371030521596277160147299532589920811027862813043581434284948949785540088801338834581974721976319291237328690000000000000, 1862755330891587192225608498014512723184767472602585983385230561876966019728751602434050537229550791238542481722955770694416331813455821322715192696636794394381911585423546125853400436672794047288297997413503958148704703147275374459541836311060271470676438909537801048493274709656626490212554993497315745044721671710047009008100000000, 9053865185886753512752013755183051761656503123214068622347592508482910502134230935540013770171577516000870025988905792497126806034741414742752116278068101553835666953366299288332161122191024703563639098504064356935085802466472476093574713085752847225068394290752004505571965124955197057823558320307201099810129194978943220707732539532995655376385761961000000]
  | 2 => [471551949595376546145820131481939588951172327680250787637487497020811993931355199647230605797528919676234243909871684041743393968239963597280681002606228301434739538855608571491614871031457556067463113541860984974799266152554585483344644249508555371822853974895101444299211772773616379815063483953978930398371025738188866945165920704146512200218786699318112695487100576496621186175687977043625989018468349002204647215890, 35765169998036754453961054758285772217073648220573222364616109661829219704865504192233228579250314505783442233584988680177428296884546554948602222906165802742796896340476007792629399395830888884190154168893486789423725868890480428778729541765602308309705677690000000000000, 471551949595376546145820131481939588951172327680250787637487497020811993931355199647230605797528919676234243909871684041743393968239963597280681002641993471432776293309569611533144935876740029748750120818057498727275739011753591538648212637996255900758579463813042916214222632462779738455029610037735869716617321952033153751601701149937679041654719693293195803962945787783743435066122384721976319291237328692204647215890, 1862755330891587192225608498014512723184767472602585983385230561876966019728751602434057895607404477134129751366063314904214286489829244155964261161466889775688900009281918459377004567881512644979896151731552369353136415422575437775402329407869746490537460286648388507695115183596955291891644937644882788670710690178396009008100000000, 471551949595376546145820131481939588951172327680250787637487497020811993931355199647232468552859811263426469518369698554466578735712566183264066233168105267454468290458042614670466568136800511279542961768345603351936348551044051607576450948521630294984419148687431240604675848223213079658158939500923203389243001049332548288380171500597327617751213912907404129722816874185154651225037725745044721671710047011212747215890, 1862755330891587192225608498014512723184767472602585983385230597642136017765506056395097937137469322416603432653070591100728038966302103354970316465035278263389428945007407377318476482892372334143254791697678453110075733668871651619689135843650192281704301722581382482778223659442166579013893828079290467021040962947375699008100000000, 9053865185886753512752013755183051761656503123214068622347592508482910502134230935540013770171577516000870025996264170350812701622011057850296326076022777927258500202434764118427542429179448561935972622108195565653683494064626794141985917517465122525131710151245101315046984985976574168411017522147675040138930874068887368274776165522014123725385761961000000, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399244360980580681332737367123940306389335902451150465731511616542619998473012255539725634553039029514472368003539234748749767465088224446565388289781179102486288370574423699166200676344232359989261727248133221529117487584438942950743267297204073616801091776134038733935417231162214260057824137075174761117732539532995655376387966608215890, 9053865185886753512752013755183051761656503123214068622347592508482910502134230935540049535341575552755323987036305700415657984095692344857572522589775254400117699208490067686816030129708384287424890563580110576513372657423266760268069674456783368821345554438051537095492776152818010101404992605256150885350217996317777802682454515852286892705075761961000000, 9053865185886753512752015617938382653243695348822566636860315693250383104720214320770575647137597244752472460039443022047918044577223137698522810694399915009656989668558995925126555504102610127109764951904501029729133090764469889597532861790455994500442853832588315565843435801394106595624606813581910756436619407533936718023477584254667365423394770061000000]
  | 3 => [471551949595376546145820131481939588951172327680250787637487497020811993931355199647230605797528919676234243909871684041743393968239963597280681002641993471432776293309569618891522789562635617018393228362267296681952112434586840607113042733377562889182437836146566520345431351060471336609347658448940301428892622015349014244698510624957540063031830280752397644436886116585422525010269951765602308309705677692204647215890, 471551949595376546145820131481939588951172327680250787637487497020811993931355199647232468552859811263426469518369698554466578735712566183264066233168105267454468290458042622028844421822696098549186069312555401306612721973877300676041281043902937283408277521020954844735884566820904677812476987912127635101518301112648408781476980975617188639128324500366605970196757202986833741169185292788670710690178396011212747215890, 1862755330891587192225608498014512723184767472602585983385230597642136017765506056395105295515323008312190702296178135310525993642675526188219384929865373644696417368865779710842080614101090931834852946015726864314507445944171714935549628940459667301565323099691969941980064133382495380692983772226857510647029981415724699008100000000, 471551949595376546145820131481939588951172327680250787637487497020811993931355199647232468552859811263426469518369698554466578735712566183264066233203870437452505044912003662070374486667978572230473076588751915059089194833076306731344849432390637812344003009938896316650895426510068036452443113995884574419764597326492695587912761421408355480564257494341689078672602414273955990059619700467021040962947375701212747215890, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399244360980580681332737367123940306389335902451150465731511616542619998473012255539725634560397407368158263590808877856293977263042900819988221538849643932581669677562847557538534199948363568707859418846287539577528692016151218250806583157697170426276111637155415844522876433002688200386625816165118908684776165522014123725387966608215890, 9053865185886753512752013755183051761656503123214068622347592508482910502134230935540049535341575552755323987043664078269343879682961987965116732387729930773540532457558532516911411436696808145797224087184241785231970349021421078316480878888495644121408870298544633904967796013839387211992451807096624825679019675407721950249498141841305361054075761961000000, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399244360980580681332737367123940306389335902451150465731511616542655763643010292294179595600438937433003546064490164863570173776795377292847420544904947500970157378091783283027452141420278579567548582204927505703612448955469464547020427444503606206721902803996851777516851516111164045597912938414009343092454515852286892705077966608215890, 9053865185886753512752015617938382653243695348822566636860315693250383104720214320770575647137597244752472460046801399901603940164492780806067020492354591383079822917627460755221936811091033985482098475508632238447730782362624207645944066222168269800506169693081412375318455662415483706212066015422384696765421086623880865590521210243685833772394770061000000, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399246223735911572919929592732438320902059087218623068317495001773181875439031984291328068603576259065263606546020957704520461881420037902386711004973875739280682752486009122712326529744669032783309015546130635033075636289142090226117726839040384677072562452572948271736465724436923916684314349630168258433477584254667365423396974708215890, 9053865185886753512752015617938382653243695348822566636860315693250383104720214320770611412307595281506926421086842929966449222638174067813343217006107067855939021923682764323610424511619969710971016416980547249307419945721264173772027823161486516096720013979887848155764246829256919639206041098530860541976708208872771299998199560573958602752084770061000000]
  | 4 => [471551949595376546145820131481939588951172327680250787637487497020811993931355199647232468552859811263426469518369698554466578735712566183264066233203870437452505044912003669428752340353874159500116184132961713013765568255909555799809679527771944800767861382272419920782104145107759634606761162407089006132039897389808556081009570896428216501941368081800890919146542743075635080003767267510647029981415724701212747215890, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399244360980580681332737367123940306389335902451150465731511616542655763643010292294179595607797315286689441651759807971114383574750053666270253793973412331065538685080207141399785665024409788286146273803081823752023653387181739847083743304996703016196922665018228888104310717951637985926714617503953490659498141841305361054077966608215890, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399246223735911572919929592732438320902059087218623068317495001773181875439031984291328068610934636918949502133290600812064671679374714275809544254042340569376064059474432981084660053348800241501906707144284953081486840720854365526181042699533481486547582313594325382323924926277397857013116028720112406000521210243685833772396974708215890, 9053865185886753512752015617938382653243695348822566636860315693250383104720214320770611412307595281506926421094201307820135118225443710920887426804061744229361855172751229153705805818608393569343349940584678458026017637319418491820439027593198791396783329840380944965239266690278296749793500300371334482305509887962715447565243186562977071101084770061000000, 471551949595376546145820131481939588951172327680250787637487506074677179818108712399246223735911572919929592732438320902059087218623068317495001773217640609030021045782029650976166983794784606971887819340868193127190748668743260097644137764551760003368706573577994820715252361595870502924919207570597660172611822394886986339917266993373480435761315317900009385873702224403150969002840408199560573958602752086974708215890]
  | 5 => [471551949595376546145820131481939588951172327680250787637487506074677179818108712399246223735911572919929592732438320902059087218623068317495001773217640609030021045782029658334544837480680194241530926885077991081867122091576509166108967859933066991792564945911518424846461080193562101079237255981802091884887122458202846833014076468393341457138425905359211226347642553204830058946987975243186562977071101086974708215890]
  | _ => []
def gl2 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [19960578675108628452719404737355299123649769465106986016738027659671069846174274135104601412101030698260640029614193099456284663748780710628688253708848389158481586099320290189373987379585340709457789499953734948366320127865975039489014074322210565459387547687939177907645968904768650901369476479329307840014815234844669278533490439974580170149225347529731179096694900000, 3337666816101174772735508869073008084500447197852753843630266356431674605737483816823660090625305355379029270816354173740667158293047982042751106880436165137866383077975366284312381200610230872849784545818210698506955610000000000000000, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316109495094974398904773083563223805705564646038068012901284140156847427202469910510674329457120459882969689857138796709088951501898663662630445241858699623694616638832707838492632301527537254841322886198317845932116577490200554268450782365890169328332594904061705950308671319588107290813999669000000004860469346531528268492100, 78849582462004287472816780332715316032126650237316803544766802463758035554371548989794187082625904498604287403652934848656170967518552362423638634511967366987156861813024983792307545658093986013413496452242903989793138355750547836208408129351564142831855725343862554565521000000000000, 844922179596705431342465676133003561491081602765875336169647220716889161466461766187339667096269861717019566232417986542833032717361277325389974412318715204245616709086468174349810321694241162743320528301372104413139197630173941120365173698488520122010768599677101664706708327461336970978539807813750729415458709000000000]
  | 2 => [19960578675108628452719404737355299123649769465106986016738027659671069846174274135104601412101030698260640029614193099456284663748780713966355069810023161893990455172328374689821185232339184339724145931628340685850136951526065664794369453351481381813561288355097470955628011655875531337534614345712385815381099547225869888764363289759125988359923854485341179096694900000, 213889980309169085662832293665641578683488984815004578278406187770327201175566137781216481111712426564444153409398079840669247450169043599544780186461620301926195174423110167749148136678538246297278295188271792088037650010030582568157413194570373781074158620498276567026268915645096763777233479804516668108200237355551016791538804811924211901720765543515988866640781253974249170149230207999077710624963392100, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316109495094974398904773083563223805705564646038068012901284140156847427202469910510674329460458126699070864629874305578161959586399110860483199085488965980126291244570191655316292392152842610220352157014672019672783735783248536311201889246326334466198977982037072234621052520198338163663784214818210703367424956531528268492100, 19960578675108628452719404737355299123649769465106986016738027659671069846174274135104680261683492702548112846394525814772316790399018027432233020511312147194035957648310084376456613284083944996861442434802391119333838680228398678123526041689197722321200572671731485453304062890782064397821719383319100978370565782680877686662842004117412025874569210084296700096694900000, 78849582462004287472816780332715316032126650237320141211582903638530771063240621997878687529823757252447917670009366523261908451335376022514263939867346396257973215986765650950600593640136737120293932617380770372871113722034860217409018360224413927377673936042369510175521000000000000, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316109495094974398904773083563223805705564724887650474905571612973627759917785942637324566773924004649772153615174351080637941296085746288534943846146103276629465295003675357044994725166171766808689873355179658957100369797746212362436795779386621571236584697200061700856507527996236642378142500855725348723023912052528268492100, 19960578675108628452719404737355299123649769465107830938917624365102412311850407138666092493703796573596809676834909988617751125514968050295784523570565408724714004085863123222091348656910730683870108215157980565075406596040324849810708315484953885987688919792352317105276142845889016075067964999451318608614492336509375986860951776945558709957039098259146637805694900000, 844922179596705431342465676133003561491081602765875336169647220716889161466461766187343004763085962891792301741287059550917533164559130079233604678675146878851354192903291834440435627049620192014136882475112771571432245612216692227245609863626386505088743965961414045907318558334186755524358018512257685025458709000000000, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316110340017153995610204426028899938709126137119670778776620309804068144091631376972440516796787556152831406876705029127075494334931381023907770631833111942409820884449416924960806651337858949082485629518846147304220990629398184442391902731063867816852716914830305627410336026296434752150970647539807818611198761990237268492100, 844922179596705431342465676133003561569931185227879623642464001049604477498588416424656470641036664180777601786789535532627219799987181823994261815971650052901787676605020536773448956206208529730477390114397088205446743288267927133778670150731424111803906955427649500915116456812901113810395533157613283980979709000000000]
  | 3 => [213889980309169085662832293665641578683488984815004578278406187770327201175566137781216481111712426564444153409398079840669247450169043599544780186461620301926195174423110171086814952779713019032787164261279876588484847862784426198423769626244979518557975444158367192331624294674367580131407220471674961156182280106657897227703942678307289877087049855897189476871654103758794988359928714954687710624963392100, 19960578675108628452719404737355299123649769465106986016738027659671069846174274135104680261683492702548112846394525814772316790399018030769899836612486919929544826721318168876903811136837788627127798866476996856817655503888489303428881420718468538675374313338889778501286105641888944833986857249702178953736850095062078296893714853901957844085267717039906700096694900000, 213889980309169085662832293665641578683488984815004578278406187770327201175566137781216481111712426564444153409398079840669326299751505603832253003241953017242227301073347484552692903481002004332832666737261586275120275914529186855561066129419029952041677172860700205660780883012083920639046504788308975653858331341564430287991047715914005040076516091352197274770132818117081025874574070553643231624963392100, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316109495094974398904773083563223805705564724887650474905571612973627759917785942637324566777261671465873328387909859949710949380586193486387697689776369633061139900741159173868654815791477122187719144171533832697767528090794194405187902659822786709102967775175427985168888728606467515227927046673936047229979522052528268492100, 19960578675108628452719404737355299123649769465107830938917624365102412311850407138666092493703796573596809676834909988617751125514968053633451339671740181460222873158871207722538546509664574314136464646832586302559223419700415475116063694514224702341862660459510610153258185596995896511233102865834396583980776648890576597091824626730104528167737605214756637805694900000, 213889980309169085662832293665641578683488984815004578278406187770327201175566137781217326033892023269875495875074212844230738531771809474880949833682337191087661636189297507416244406540255265863510713174814625120755011287355972542569731909774619397783245088672626377347963156807840084305534851908929807305830411296671381965237293332046222670320442645180695574968242590945227709957043958728493169333963392100, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316110340017153995610204426028899938709126137119670778776620309804068144091631376972440516800125222968932581649440537996148502419431828221760524475463378298841495490186900741784466741963164304461514900335200321044888148922446166485143009611500032954719099992805671911722717226906665625000755193358018517118154371990237268492100, 19960578675108628452719404737355299123649769465107830938917624365102412311850407138666171343286258577884282493615242703933783252165205367099329290373029166760268375634852917409173974561409334971273761150006636736042925148402748488445220282851941042849501944776144624650934236831902429571520207903441111746970242884345584394990303341088390565682382960813712158805694900000, 844922179596705431342465676133003561569931185227879623642464001049604477498588416424659808307852765355550337295658608540711720247185034577837892082328081727507525160421844196864074261561587559001293744288137755363739791270310678240659106315869290494881882321711961882115726687685750898356213743856120239590979709000000000, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316110340017153995610204426028899938709126215969253240780907782620848476806947409099090754113591100919633870634740583498624484129118463649812269236120515595344669540620384443513169074976493461049852616675707960329204782936943842536377916144560320059756706707968661377958172234704564103715113479395533162473753327511237268492100]
  | 4 => [213889980309169085662832293665641578683488984815004578278406187770327201175566137781216481111712426564444153409398079840669326299751505603832253003241953017242227301073347487890359719582176777068341535810269670775567473767283030485827422561093635689525493996520790830966136262041354736993220245455467268701840374092671310724156185582297083015442800403733397885001005667901626844085272577509253231624963392100, 213889980309169085662832293665641578683488984815004578278406187770327201175566137781217326033892023269875495875074212844230738531771809474880949833682337191087661636189297510753911222641430038599019582247822709621202209140109816172836088341449225135267061912332717002653318535837110900659708592576088100353812454047778262401402431198429300645686726957561896185199115440729773528167742465684103169333963392100, 19960578675108628452719404737355299123649769465107830938917624365102412311850407138666171343286258577884282493615242703933783252165205370436996106474203939495777244707861001909621172414163178601540117581681242473526741972062839113750575661881211859203675685443302917698916279583009310007685345769824189722336527196726785005221176190872936383893081467769322158805694900000, 213889980309169085662832293665641578683488984815004578278406187770327201175566137781217326033892023269875495875074212844230817381354271479168422650462669906403693762839534824219789173342719023899065084723804419307837637191854576829973384844623275568750763641035050015982475124174827241167347876892722114851488505282684795461689536236036015808676193193016903983097594155088059565682387821283058690333963392100, 213889980309169085662832293665641578663528406139895949825686783032971902051916368316110340017153995610204426028899938709126215969253240780907782620848476806947409099090754116928767735735045407476092367697492213618910847665023079750781951776344146357868260336829165601798816428881887492062134069871941229991824579129023024996485197623089785944027662270553435314794976564898025213743860980708937511237268492100]
  | 5 => [213889980309169085662832293665641578683488984815004578278406187770327201175566137781217326033892023269875495875074212844230817381354271479168422650462669906403693762839534827557455989443893796634573953796812503808284835044608420460239741276297881306234580464695140641287830503204098057521521617559880407899470548033791675897854674102419093784042477505398104593328467004872605383893086328238668690333963392100]
  | _ => []
def gl3 : ℕ → List ℕ
  | 0 => [0]
  | 1 => [383245978543381831019551963340131184715811707937500066696735496230762965775040215061144771723421071195363478083065771159629499445919751300673017544314784889429784872630499133036423740610945970516896081942342748494248189051006958697520246979038701241839947802366242957245577497736532737769924103686010000000000, 44006034203631542561604274153588436894692621106688451222790653619383636569545844039699997217116699884319742706858417967545147856697054204069673290101958567816357688773697802787390242138390818017763193012546677037722800573744190677869687687195487061930381355874749715105747080889679718754255555308380197663969297119336512757570986907957061332737404199317359141686539409945607762410000, 1513923312558330085419654199158813133712319178198806163881362210359253092925030170838597621774679932870874236289204211656627733662433877474272635418814667929791167334214630256407610722524887798257600543223900000000000000000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423844749495557080253190205825236543580558362600145561242166625126605179250772464735355327969175430178929356277027601272040427733369886564790478824611026698795799343753257331265235230254958455978821927016185367729100186313165477792660585439935000342805615092011312348864216504191387720212749421425237940673459469000, 173835512448946724086188718816594529374189501241572298718884214031021745711560868198976496575817001743240968615280839429917385831407624058672912043252186799843779906273636869894001047629821148265236909973707008639463829182655148309749575330061182220056030089741700287507908965633242698900000000000]
  | 2 => [44006034203631542561604274153588436894692621106688451222790653619383636569929090018243379048136251847659873891574229675482647923393789700300436255876998782877502460497118873982753720221456589177392692458466428338395818118058975567299472559825986194966805096485695685622643162832022467248503744359387156361489544098375213999410934710323304289982981697053891879456463513631617762410000, 383245978543381831019551963340131184715811707937500066696735496230762965775040215061146285646733629525448897737264929972763211765097950106836898906525144142522709902801337730658198420543816844753185286153999376227910622928481231332939061646968492409174162432622650567968102385534790338313148003686010000000000, 44006034203631542561604274153588436894692621106688451222790653619383636569545844039699997217116699884319742706858417967545147856697054204069673290101958567816359202697010361117475661792589976830896905331724875843886681935954549930962612717366325659552156035807620589342036285101336346487917989185854470299388111787266303924905201538213468943459929087115616742229763309945607762410000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423845132741535623635021225377199883711743078411853498742233321862101410013738239775570389113947153600000551640505684337811587362869332484541779497628571013580688773538129961764368266678699066924792443912267310071848680561354528799619282960181979381506856931959114715107173749768885456745487191349341626683459469000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414295339596780250407322525120863323265221018113106390023322180809248924062566693923144326864203876732143667269739662858445496562899111467516547411600442986477213440944526752297160636314330728537032763266257408818940568720786172858249409232119679318372662998220305925549241595587037571891107964647886281221879000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423844749495557080253190205825236543580558362600145561242166625126605179250772464735355327970689353491487686362447255471199240867082205742989284988492388909155052436678287502103832852029638388849696163305389579385727919975599355266933220858749668272596782426225942605271827226716275518470349964649137940673459469000, 383245978543555666532000910064217373434628302466874256197977068529481849989071236806856332591620047691939295084809012128244780285349668686504425168373457801473037059430342912942697377480839971564525903090607985404221896059646422526702902127348450817170008984586298987335319198024040646735557346384910000000000, 44006034203631542561604274153588436894692621106688451222790653619383636569545844039700171052629148831043828895577234562074522046198295776368392174315989589562069249641896779283966059140134058986378473851976594423554208197802863589912939873995330841836654992744643716153376902037944955664229262317019661493151952267646262332901048090177117362827145899604867050652172652644507762410000, 173835512448946724086188718816594529374189501241572298718884214031021745713074791511534826661236655942399781748993158608116191995288986269032165136177216970682377528048316802764875283919025359921864643636140886113736464601469816239540742664275812476463640812266588085765509508857142698900000000000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423844749495557080427025718274183267666747081416740090616356126368177477969656678766377073680736298377905852852844603015281396348650725994707864656018650757468711387005444131109015136528595325872822974646006515994337096286872486432124414622590148652555190422072494568920246593933088007720658387058480639573459469000]
  | 3 => [44006034203631542561604274153588436894692621106688451222790653619383636569929090018243379048136251847659873891574229675482647923393789700300436255876998782877503974420431432312839139875655747990526404777644627144559699480269334820392397589996824792588579776418566559858932367043679094982166178236861428996908358766305005166745149340579711900705506584852149479999687413631617762410000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414678585575323632238342077084203454449936829821043890090018916305479687028341734138205471635927297803339030747822728629605126062345031218817220429144757771366643225817157251430197060054941674507549659348199751567434816909837179816946929479098718019614502946022672168506487173084774104628877888751572291221879000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423845132741535623635021225377199883711743078411853498742233321862101410013738239775570389115461076912558881725925338536970400496581651662740585661509933223939941866463160132602965888453378999795666680201471521728476414223788406273891918378996647311298024266173744971514784472293773255003087734573241626683459469000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414295339596780250407322525120863323265221018113106390023322180809248924062566693923144328378127189290473752689393862017258630275218289666322711292962653345730306365974697590894782410994263599411269052470469065446674231154663647130884828046787609109539997212850562333159964120474835829491651188547886281221879000, 44006034203631542561604274153588436894692621106688451222790653619383636569929090018243552883648700794383960080293046270012022112895031272599155140091029804623214021365317850479329537223199830146007973297896345724227225742117648479342724746625829974873078733355589686670272983980287704158477451368026620190672199246684963574740995892543360320072723397341399788422096756330517762410000, 383245978543555666532000910064217373434628302466874256197977068529481849989071236806857846514932606022024714739008170941378492604527867492668306530583817054565962089601181510564472057413710845800815107302264613137884329937120695162121716795278241984504223614842706598057844085822298247278781246384910000000000, 44006034203631542561604274153588436894692621106688451222790653619383636569545844039700171052629148831043828895577234562074522046198295776368392174315989589562070763565209337614051478794333217799512186171154793229718089560013222843005864904166169439458429672677514590389666106249601583397891696194493934128570766935576053500235262720433524973549670787403124651195396552644507762410000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423845132741535623808856737826146607797931797228448028116422823103673708732622453806592134825508021798977048216322686081052555978150171914459165329036195072253600816790316761608148172952335936818793491542088458337085590535061537439083112142837127691256432262020296935163203839510585744253396156982584325583459469000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414295339596780424242834974067587409453939834707635764212823422381547642946780724944890038425072075708640243086741406099414111843738541384902378819224501659389256693131326596077066909951200622538080393087405674055850542427794812322078591887267989067947993059402525981579331337287325079800073597890585181221879000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423844749495557080427025718274183267666747081416740090616356126368177477969656678766377073682250221690464182938264257214440209482363045172906670819900012967827964479930474301947612758303275258743697210935210727650964829949306363906397050041404816582346357756287124825327857316457975805978258930282380639573459469000]
  | 4 => [97017780789440399670030533367194637926934632677082037267048169069510276754492219060414678585575323632238342077084203454449936829821043890090018916305479687028341734138205473149850610361669116167476927788418259774664209417623384310506968130619736150847328090027818834734874545381785948552411408195168479343714654089582348293766647810781837160652928576117209697972572362229421112651572291221879000, 44006034203631542561604274153588436894692621106688451222790653619383636569929090018243552883648700794383960080293046270012022112895031272599155140091029804623215535288630408809414956877398988959141685617074544530391107104328007732435649776796668572494853413288460560906562188191944331892139885245500892826091013914614754742075210522799767930795248285139657388965320656330517762410000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414678585575323806073854526030927540638655646415573264279520157877778405912555765159951183196795496779835606564824471870573741343184461136203051836768816444278686478003957095210103333691811568508597289169348016804344790616845819280776112134247027769189833007204892224536576914785061612537843521994271191221879000, 97017780789396393635826901824633033652781044240187344645941480618287486100872835423845132741535623808856737826146607797931797228448028116422823103673708732622453806592134827021945111535378301742340280211369111862491092657971492917557282612853909715346932446745794727015869689667727831292669993713324197495414913355747561651795621047599596234927191570814562035473542510996700206484325583459469000, 97017780789440399670030533367194637926934632677082037267048169069510276754492219060414295339596780424242834974067587409453939834707635764212823422381547642946780724944890039938995388266970328506395605258227245556057719583708542700586712018642349618161497434674688684631133493412316682291617330683584204861672286594714010701935918859115327274032782389190053862175123337400616821790585181221879000]
  | 5 => [97017780789440399670030533367194637926934632677082037267048169069510276754492219060414678585575323806073854526030927540638655646415573264279520157877778405912555765159951184710718809338165691984478671029386875055503639335009215718131026803531779403034127933807725108371744439382833578373559673432078453050723293553411530948914957560357167221835148632147299439672859870138386745894271191221879000]
  | _ => []

def bucketY (n0 n1 n2 n3 : ℕ) : List ℕ :=
  (gl0 n0).foldr (fun a acc => (gl1 n1).foldr (fun b acc => (gl2 n2).foldr (fun c acc =>
    (gl3 n3).foldr (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d :: acc) acc) acc) acc) []
def filt : List (ℕ × ℕ) := [
  (512105417260800091354000435790853512155766389711878741855042350738628751042380737783988195371278244280086902837272180353569416479295067946370130311337983940391678595109005411366049338137660715000621849083754597907294605085722143999680364629988475872974212053914810276774589781814546465759075154170692278098117493580601167096041312721813783276085953697254741306232959291471474503350637641524020063208422218708585561266649048, 549755969008),
  (487584715881797091288414986396846263051167886844504702491191668402626207484704454408202764361528942058958487030295548013795945439602157346995105026044070376378832416675526321953344035277501501566828441632004372850217901987013588654305881650622542917957373476041879362713477146507577154120947095820026298090242958862060557884230862296059280146293959169198469329164114395713392888205741978638479804457690323271441273507771468, 549755969008),
  (447974352115720011078191434020962118540005609809517494393792485588624279067504891872247688858945067139868540285712434942148128654716448369860982390350149123118492713372848071185737434895910759324797918238279870454262808077411698499515300732948254225313439267805709773812581381444537179038155461537788408181974473025515266362420120264413060811745822815640335919612965789695005654965675633578074070841282582965619845723057108, 549755969008),
  (391859670113789565564262227299359177597924950177879600625541531306055714638538807833800109425039252545542542101902595681190622011311194186383713113764336436513101159100444226608015230213167746782586297057751043765179604097776399278784081379563519355281063745018244284121597852501283574413297057074718711624965428872449242412000641595057131700488974572118126373808332595410328261283500625762205828397233439452725351520014498, 549755969008),
  (323013085472780531064710947591538242973609288943966301207707717874189308352701233641056103496408749288676299740270038450633868894247029467753952044799237338839453501061195307067814028903237200562706472936023080811308322373835655371336784956380434601606686615632143285974596325829740859458272545286549853039472588422426930428662546488177855520971446015273578560311539430733967673605219680889824055396323518005402863436611250, 549755967888),
  (247564773537442641618527487504376413809685143698349894509381765834127748975776361692604436517987718342156674032111544949616368943172268554887900258263512739865563186660363012360249600850447528921534996921616367386738944334610053430560158369603845648972478963667999780357638579733238894462568545305381776660002598823548541351122013277391154377506895275562356908793805697494269980580383294550936971461372670507329019775406558, 549755969008),
  (145238000475202297548901476420441172598186802206936811296815856238319770404236783868836886975631264017172639922495378401490859781221425972552504185143212208399403877077733742729207719928497100464365131366194692452183017071997599995132422754340614934889781983581453618729352533197396729628119980297362260156346182086436750572461727975531269419164127002055046369978628334515983842886719399888697716956718369367628290827561928, 549755955008),
  (69789688539887508220591453939207954551203159476831458142491478638349038575820996578262677427800271638535821456354170068660640858527022367602915691199038485675583251012202174083292326488884157295043995775289612837487809814647590170396343252063086969575833266949968008830688285296676629788888933136384637270373803147735956419583077390701832539653153140304953703330092553649615701522328270976785278347780404790098630047936128, 549755969008),
  (1039605692800314020895773109639032416651642418457644014884304916852923007256764200489524100041324239833696326437058920201563276452499237749676970647628593594046472114172308877652384609565369078176035929813883926739399528344175837984384092596838699098122118468601579404747070205973412333754501897704442439414676259146746887556257799946056736789466075269722642341946028465489999933354403180034462528535520443686004735236509615543700387, 549755969008),
  (1039605692707418286825507457946139911447671514874783249628323700363793518237313669301325724870884735885046809375091251446128289659839017494244757622617157091934881060517476805227882919546582612688161884648246191851681073799360614097701160111620183043242788782634822701443089647401659131790676354640654616376947744890827194348734348848243947933177335913051615159966777261712883724697030883304981339842942684310908958724462878716044049, 549755967888),
  (1039605692618294968352029415970149503501064565296171404884282331648647979062540226689462325328720507935069831160541045471560190913650306046178910979113547248928791626925625612051693997647436879328001899057064069348350999372783668854117293400926467491899553669615867728077860326144984653683027724195236232721178573986608056353976565009875631704213390044560791062929634192594792260351861295915562466510308126214525099421991720667514347, 549755969008),
  (1039605692536244929122504694524259140635486075324930889769466311918675253500191447432119823593247216293160852209245399200162421254968012829666114937963493325444885255852768502448925667720700227167899932584901209572716259286225907808892779306112199845352705353860608967030522818929123313351494994381367367711994127465752630333432332669212176341003940605797315312432597895323830199679508404370647207851545722796115874360820450680552587, 549755969008),
  (1039605692462211273036113138311764694520353311814129373378973211286438596658445462542823423878703523534755714454853859347961454043562411094096933477619820835848339130460854544039416073529449913167003614549739688174099029847560205384500518549364258382502591844981651620613369872527020564297282650410602454925951186086976477407753628963908605570550334007509028389564551968736048462480325959101516997931766898287924581330979142514063457, 549755969008),
  (1039605692440048331405206585475901161794898766588329108693188237779325268769118414574263812103901408838828682580857288137809073449093177996760879711120744199932410755148177534671089068459684918976575382638570664002485571550942949924356565486922879015959842194895829188196149277277777645843946244797122024800051079429725651934577130273994311003126686313936473624435480187619879887889682298999031420639130613550096144427549447842997127, 549755955008),
  (1039605692356112084377310196784521681485575631018478122022435676132417186831087111015055373840618137838018844893086747813787697458344607174199949136434536381665594748246500318259750184806185430924352279966022392463168197321885723518191480551774919473478973881816542906072024058614565165881651264245138939194525109110771200390108549292643724848690198433881257351651904915739915541065029774634158016545110385793117076798768273429503499, 549755967888),
  (1039605692319802584258522883576075410719920922774819203516190936215890320926331556608324351308877613335878437185181566385201864275905833082144245402595354940850654830271788458265146523066343230806779993823928065386475062113646085188192972080473783504660012143749218784973587722456900058544906602472199132070111604562468120854884533197996563872390196919899364015698408441719929933847963754619222939119191724446714343903155130291306477, 549755969008),
  (1039605692304241369921904546590585364077297263156057237347350093659498374668425482168476085837240539246228990201538669579229521706343435206166711393486418050005732709398804453755212879826664449793079254027373197445888109360077899863321790932797140730935467299847314299326042687562462574434079211227270031565457833147801521354485303836631203536626230188574016860713422815499173578386990142964489397773624988516779564246110517782859707, 549755969008)]
def wvL : List (List ℤ) := [
  [8, 8, 7, 7, 6, 5, 4, 2, 1, 0, -2, -3, -4, -6, -6, -7, -8, -8, -8, -8, -7, -6, -6, -4, -3, -2, 0, 1, 2, 4, 5, 6, 7, 7, 8],
  [8, 7, 6, 4, 1, -2, -4, -6, -8, -8, -7, -6, -3, 0, 2, 5, 7, 8, 8, 7, 5, 2, 0, -3, -6, -7, -8, -8, -6, -4, -2, 1, 4, 6, 7],
  [8, 7, 4, 0, -4, -7, -8, -6, -3, 1, 5, 7, 8, 6, 2, -2, -6, -8, -8, -6, -2, 2, 6, 8, 7, 5, 1, -3, -6, -8, -7, -4, 0, 4, 7],
  [8, 6, 1, -4, -8, -7, -3, 2, 7, 8, 5, 0, -6, -8, -6, -2, 4, 7, 7, 4, -2, -6, -8, -6, 0, 5, 8, 7, 2, -3, -7, -8, -4, 1, 6],
  [8, 5, -2, -7, -7, -2, 5, 8, 5, -2, -7, -7, -2, 5, 8, 5, -2, -7, -7, -2, 5, 8, 5, -2, -7, -7, -2, 5, 8, 5, -2, -7, -7, -2, 5],
  [8, 4, -4, -8, -3, 5, 8, 2, -6, -8, -2, 6, 7, 1, -6, -7, 0, 7, 7, 0, -7, -6, 1, 7, 6, -2, -8, -6, 2, 8, 5, -3, -8, -4, 4],
  [8, 2, -6, -6, 2, 8, 2, -6, -6, 2, 8, 2, -6, -6, 2, 8, 2, -6, -6, 2, 8, 2, -6, -6, 2, 8, 2, -6, -6, 2, 8, 2, -6, -6, 2],
  [8, 1, -8, -3, 7, 5, -6, -6, 4, 7, -2, -8, 0, 8, 2, -7, -4, 6, 6, -4, -7, 2, 8, 0, -8, -2, 7, 4, -6, -6, 5, 7, -3, -8, 1],
  [8, 0, -8, 1, 8, -2, -8, 2, 7, -3, -7, 4, 7, -4, -6, 5, 6, -6, -6, 6, 5, -6, -4, 7, 4, -7, -3, 7, 2, -8, -2, 8, 1, -8, 0],
  [8, -2, -7, 5, 5, -7, -2, 8, -2, -7, 5, 5, -7, -2, 8, -2, -7, 5, 5, -7, -2, 8, -2, -7, 5, 5, -7, -2, 8, -2, -7, 5, 5, -7, -2],
  [8, -3, -6, 7, 0, -7, 6, 2, -8, 4, 5, -8, 1, 7, -6, -2, 8, -4, -4, 8, -2, -6, 7, 1, -8, 5, 4, -8, 2, 6, -7, 0, 7, -6, -3],
  [8, -4, -3, 8, -6, -2, 7, -6, 0, 7, -7, 1, 6, -8, 2, 5, -8, 4, 4, -8, 5, 2, -8, 6, 1, -7, 7, 0, -6, 7, -2, -6, 8, -3, -4],
  [8, -6, 0, 6, -8, 5, 1, -6, 8, -4, -2, 7, -8, 4, 2, -7, 7, -3, -3, 7, -7, 2, 4, -8, 7, -2, -4, 8, -6, 1, 5, -8, 6, 0, -6],
  [8, -6, 2, 2, -6, 8, -6, 2, 2, -6, 8, -6, 2, 2, -6, 8, -6, 2, 2, -6, 8, -6, 2, 2, -6, 8, -6, 2, 2, -6, 8, -6, 2, 2, -6],
  [8, -7, 5, -2, -2, 5, -7, 8, -7, 5, -2, -2, 5, -7, 8, -7, 5, -2, -2, 5, -7, 8, -7, 5, -2, -2, 5, -7, 8, -7, 5, -2, -2, 5, -7],
  [8, -8, 7, -6, 4, -2, 0, 2, -4, 6, -7, 8, -8, 7, -6, 5, -3, 1, 1, -3, 5, -6, 7, -8, 8, -7, 6, -4, 2, 0, -2, 4, -6, 7, -8],
  [8, -8, 8, -8, 7, -7, 7, -6, 6, -6, 5, -4, 4, -3, 2, -2, 1, 0, 0, 1, -2, 2, -3, 4, -4, 5, -6, 6, -6, 7, -7, 7, -8, 8, -8]]
def okEl (K : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: t => Nat.ble (qOf x.1 K) x.2 && okEl K t
def wtL (n0 n1 n2 n3 : ℕ) : ℕ := 1 + 2 * (n0 + n1 + n2 + n3)
def lid (n0 n1 n2 n3 : ℕ) : ℕ := n0 + 3 * (n1 + 6 * (n2 + 6 * n3))
def nid (n0 n1 n2 n3 : ℕ) : ℕ := (n0 + n1 + n2 + n3) * 1000 + lid n0 n1 n2 n3
def tabL : List ℕ := [
  1,
  3,
  1,
  31,
  1023,
  0,
  1023,
  1048575,
  0,
  1023,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  31,
  1023,
  0,
  33554431,
  1125899906842623,
  33554431,
  982963378446335,
  1264710473338875576741292662776,
  0,
  1051124524645375,
  0,
  0,
  33554431,
  0,
  0,
  0,
  0,
  0,
  1023,
  1048575,
  0,
  554135271237631,
  1099116216070012924480844688826,
  1125899906842623,
  587528264454927321015361722298,
  696917249747768643270434282388951961887294013123626765619130,
  0,
  1221379526268395863190240083419,
  652116671853573347572251300568389025797126521985500020991451,
  0,
  1125624492060655,
  0,
  0,
  0,
  0,
  0,
  1023,
  0,
  0,
  1123699675594731,
  947872380299749206913940184047,
  0,
  1256197191394238949090215751654,
  1380395301529173244099893456047785292142176170128230776040870,
  0,
  1236580441338301437553462146550,
  1004178392589461012985558512516156011467939489861615673568758,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1242543607408177001556170743806,
  0,
  0,
  1257745190956256270764199509998,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  31,
  1023,
  0,
  33554431,
  1125899906842623,
  33554431,
  1046726475431419,
  1255348565073579771872470350842,
  1125899906842623,
  1125624491015099,
  1250284683059550147635348570091,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  33554431,
  1125899906842623,
  33554431,
  30734173390070498367543141676691144574,
  1321032848045413112274678855562543687692318599441438181660117032319020953420,
  42535295865117307932921825928971026430,
  1337070531186907867497416614394188503104239320055921627197739455932690517516,
  1121019240058606222352064542113980264577203094544836876176958967037225835659143739074427704646242165346204258363462770029262861139834528920181422900744,
  844380124031844512371539321384195281260957871635127639893432400339181432694,
  1692431132937562297994164529927069603262860385712863723168984066236658158134,
  1489969806323439013217523177626154021921503733380574729554637838930306675587104738849703851127532045356737604065814497420064628601334183789891947790906,
  0,
  33715205460655204669132859143257227198,
  1773360663687979177150258528014436453237906826340964927007315102360273366909,
  0,
  0,
  0,
  0,
  826832741986303,
  1247379328948588208714300780518,
  0,
  197374204905738702371645835651756188819620000273391986553006092904537083468,
  2274912901269322424675331848142814095016454196305597040002863026478385976190602175328551552594681201122207075016569945202465258604971573113691922384328,
  1120512213974842023728226485521537814107650860907331872826706816974846898142,
  283973845473914416150438614169346434385440258095580765776990479874537129816053443357984641695370354657768471339469676725320406040470464639811475932736,
  1515398090847604790969799548391692601687659223682521113139585728771371906778523607308524518640850873344413988669816444232855422767253325531481834294436208513780046672278081575573791522079671610912345844968103508734331768645308733408630257224178396237581046173513453438492486718480681248633794127134720,
  306814123686014249382621958974536595675863091022821960702035285907149089058465448309256164305974111926386485881585370892972025903794622524377620514170,
  457749859384961654599039191115054121555327467029300532240628661249390559058995044769479115654837435328956434068295869942807033570545843079902595597906,
  1472295494428191697563280470606053057673075266717048700047321031987204091563750952842319912590165348450312055544422568030244345174201887892807329793286806826821803416892920770646930707156764233392489530327913004949358001641375959598632925986353360367640678624772956109255196207590653890376219945763376,
  0,
  1451674361627838037246499911863275329012574290396825042667560390563007975389,
  1488314215576333459486062781169149341836007450584607304007767852009429304103862547295464591070028765530228563558790461205128000937721927043456908117347,
  0,
  0,
  0,
  0,
  554149564316671,
  0,
  0,
  1001139123084295961857431470149437124478387856969403832589160859949503203730,
  3235252746317441790779929696241647504325533384967135992167263048087965508058353465474523075616608108084059140232439610659305575970277032677342708300626,
  0,
  1704102157261698656248319440713895005496537343487270037479164636599306649290402902653526282876931179203111757224085678904881250999970546611610450455312,
  4019732398031410641881971302596398525209880117747234954826745987994649813820355393855639346518607457587111934827829174397754698658248346263520953504797790987266162408536637878922966896938891572098743315426733108075620624602816863871401616677851796364513121987860195192156855185495141352385318446206528,
  2145445817014102112140549994576794028194124864969954398751131007337575283720293514832106285379808002629517879489879057762526563407791641297112950487025,
  2935359778363551091240120666470092840260192892364673050497185549299336121585131562862259971296102524128075845374264815843207463722550998799956876209009,
  712929511590257143089262810183426519798050425805874467874629190228496314093917815479255285944362358579120007640852250100875795268934993075807698483698733444390656236192958345464283541488653431122978737034309264509675763180105668269786438419774277030093387367087882423688051377172159894808897857266273,
  1912507847520053885169530156516388071290899311289031439407547962873946416479764643987139594617656313256798826526670151458910614904531845656946311035888,
  890152145172733858855847527596259881221518662379107409037224236504254286011,
  2014784805283962029742845598734814938785235047694571386724797679298318145062103097163114510259139618316363272362061062157730281360496374790593584376739,
  0,
  554149564316671,
  0,
  0,
  33554431,
  0,
  0,
  28910680782212978145496420659372978650,
  1281176989195693097557172806116686068140623092094028784327498567923376319195,
  0,
  1399300421791216493282297955520882433384491927407965778831884631695375135569,
  2571203184325895613450789314212187031513292627762776991743794604128444017942377089188695328027254915424417106800866501275131786036932357153646428270609,
  0,
  0,
  1988953002318611566805637405630164403670019086179643864741254788681133223142715041389054128905523607222235728992778617131382225142748552600102564756033,
  986686560899855606615050445751389867999945125729230820313059504253142736627,
  0,
  1111990997294954336883183353210345405130121541225559754495552894913382672123,
  0,
  0,
  1125899906842623,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1255348565073579771872470350842,
  0,
  0,
  0,
  1125899906842623,
  0,
  0,
  0,
  0,
  0,
  0,
  1023,
  1048575,
  0,
  843875170107391,
  940677108919114806645908996030,
  0,
  627296778864564405979412289434,
  1474491709222810516461784839509303781822334493008827361507210,
  0,
  632564955682830229453670299547,
  1443301228997374720774513086681251056999031612085215038274971,
  0,
  0,
  930776145482530160973229031355,
  0,
  0,
  0,
  0,
  1118959221334015,
  1106253997444089696763708407226,
  1125899906842623,
  832566248935928699970507504673222611188725824691444161688449243911487761172,
  2632612057988495714526546107827582089019838838454673716795093583835122289819736887618970819140893096561057732736809016059626951025873246071053468984116,
  1412979831121719949880028320202341908316926795784291410736980211942767196084,
  1317104077266021234685885174383384549164336983469121568173605899634619501032199400463137626495799648830239489264620753725094200065615799841768515051796,
  340394559591593630313549467321160151297603913077840715342748011420269212649604682226038959595357774206118944462028879551145259913124357634171914882205155763781920042874534540382094588122470195692987602989165670035319706401588825539742509006414975994583866852949132291267851554693001055114020936229392,
  2547405668308112727841824951779161002229052493974772576213595727058398181444206282738458486453785652516336561172018037311577632209411663633210274688158,
  983457933134695291653922903236912140078945482279867737484276043687567900311942610132264626218967069180048924009232539799204236883486987845162619308436,
  529968235509359056088078494410757286812101935961143609860282746270448057672769766591275396887325608669254192302836997151796812811216503052464621867045813853362825554984525369040824901328939073018671684687679036891477443762685228818060821191460686767619464404363755367580893933473340324172920775648650,
  2616969492704073921392384032619890006088507845930508972015493867863652205908182697615152733397404545624031626017330722806783844052090030319594770999519,
  1768050513289197614619778944576341639161702795264311415977915756802085825521,
  2971384282459415232324582486428907595921108613803176163050646910884902689368347745659486136672105124374097696974172702249481943218242295432386700338811,
  0,
  0,
  1106253997444089696763708407226,
  0,
  509545296120550168957341898174,
  1485481219763044387309715643910825280785197059920961957262782,
  0,
  431790322275223961593296099520663609275996815804444357512304387489714038481199976302820346729296003264465591723127994300962075291732919277350991713044,
  1366621800528419574096674634640559899968827125539618865187227024768841266627545692692853598148009024214905234806476708225138434343038164371528012041434253406832395041443651216276925243027584209051255428392288074648506856809569419619096566320346964582383535174293531806556750252144735341621411194618128,
  510986057322227248851189077130735826227953420286233487755761004945281363624227910515617359134978026374196988993024132572795203479017761320188623181754,
  1402905735769869131284465367317286498236615892215858899034607635462131371498805591924692194000333680730707617884351090607076321030674952610609554700935986367754061282844151639969969968714145066167356964244642801821212632264050960662649636224048839543004434843576097042669393554788979450781998138392576,
  31006659241987495620258710029275708179810705229474262939203501882149226000986892462318491947316363744233188268856456226215456204560040001068746411307394064058714110120100416973858946596912717691032164873120545075050964238042272638961978974843358174131043337769131184891986261715027600692676072433850711196759769943113597810626596179673128044879743300952906902179496349981985609243449119054433987401547901297287483932635682948608175017762127195276106092293832172332523366631565756372350547261386433339748933011235785393688967742744453758703839687978807525622323306943474047856325429454178978132086235648,
  239815638724197878307605681498388091208059927360820822702971695133410114792420946055606602019782588188398626645933900652018731799977745151638014835422045985952941821260221934034992474178522965166031811052162850905791365804905843803213392913745509820071965943561416173787225858500076128392540166106394,
  2868353039784200444525930228844465699902772874046639697032534605270272314989319670237212002205176424511348802006253397227398730253499644502978781813283189801796540666809545091093248270712694618830996621840382936868001732396802648283325443097570804392994894804702135255703843804010876128420915458082186,
  2243674606565339576752910062797058703098462586867108447452942312840013553483085902227391037894320447020948369693339042178525878437177823575896652814693117203735151808501242706910485740304807452294102963901080350922623714820078549381319271555023553522342862261965116518718271499116386345671401499757384023975008988323882381822916960643670924736168682064534830479848209675294801507590933029118445605651112613962518984412043001026917375362691802110795668624338554625026439738835339167753813364427969305570720088294643293040251077977838413608609147630563346582044338437897008686835390321141730995373483016,
  2872643686457640810770527677323059582828970255568018857416463333718555454981598347738755839603636568603255536401375560844951256767672525012642738111122683897964508311030747695817064871522236682309527112210925131403184317216935191063941217841899513505735961577420212088614611573643354293623554495168666,
  2237597857720328967331427205710696459466639746483105772730545333265320117574226696971886464544192156473716032250563879174047417468687738063569499657550,
  6885980259304132937770083826859157324640992127023572447170378865299924926132453581204895207936132183822117708745164259796636782450540830012172997579981795233192252276419329015655964585793626234085388622304410287292678932975138955720388634364921217999799768413023923631657863618989124501335766198666650,
  2543991235865767051700115094359738435814632291021285137373002043744177915430744379774272196455272679582654660699335695921610395196013075815591823659518,
  0,
  1485481219763044387309715643910825280785197059920961957262782,
  0,
  514798652208449917984825785819,
  1548636836823033376111514073107131126769017202335512511634907,
  0,
  697093133363440231298101093071377673757036790025347811240199006354789164596172249954154379325758830471519307396515576157907314647609194035443371643776,
  4050898279792298801001945002259690808675254095646989317112474413233971561651321547360877494052119692163562523276759526593187750051625273071759877167916883169527897924515796837871891600230575339194859992152769196653974623750445083759202012587548841051020559690173617762929774289674460248596412750114954,
  0,
  86531993548672489010960374443300087646448429000240046310642966830015193737169402497514761076111129969791909701491664750956017375039737321751703580658346372629636106492813009989804944668738124130090355622643130393126491306844876623166789188220019239037637604466391201767985417132233901904016190736512,
  87543301271035093490457664898764436418466392351440457634476081020611996654304339266217019293278357487780524188062946850246309285840176670410020160926786275059873213270399801933908665701002429347650029563965732191590035719434587789713225365542560890950629103525209310714819305171546355982907511582628215643243085623314742390200130109769902176278013179629644671035065062880052780449315637868209440630618928532321287330057943421595753375491529941263868637989961451183435272872247990157378885922803084302005339149781442123451489900380198516752303000626000936401656410855341464397091571540242958473295036416,
  4298377291677761441417727636515230178261453046889126217672174122936015565849879243692554475302767111706300067784462376668648574758145552526454496621514064079640539500476140567226477914411958995648173786573570191004643245814363688771989448262033180981088377495855306031366293120570095619484709250406536,
  9630784671629017972679306227209545452749820727141678906906246539423942738787629218747083208525756736829811033562996031284036617961415987412767603363016208785972465783045891172124596234553426436575751303207025689150337272053923242309909891477502982527460389542625111747535816403455567740949926162017472,
  1163710300422958664507059449410537375212740146593310212301025920668371334220173543402764623227968943720042111508661811314789016425276285328431207578936667060637944437027634222111654585807027154362599622178405970723385561781587149553396901588439805409304499205861526288187600943843166881140107866828465758953323740977387817966317701212179410778030137527627353257492018364185205817147674623564463654311636693607003861516219900192215180476403239767898204664477995357598502728275222457773135322937491369901577729124675851780721943605331709209128879429481299309299743104168965325593647591238389321610960896,
  1449331815032046774866690218953114629946971526672029810214543793961509200126680847542264827210189806497154109615057517016773779229095177491366042780633436866419631411143662779312265758885265196535675776090207768809299297420016691226001936092255655922355038135438950212017276261539662339618038965812744,
  1274977153505260117229541670441404147903774580738377215000447437320282970020482272018171114224055170112979498115908385278128135265241638509352298317248,
  1438839624266948653382932632453221622354492809525727492133390443010573336097097564557751499020165541784428651255287129701773025652971317102047198164732969993204605486916308125908225326953055180659154155963915137573914564053163915205964754824253125960484463859497760618165352172277106604405239295053002,
  2966084689426584644562777810482570165296434206760003108342753171360437533536890010378677065008817277816618112082097846532108038328033585155935244753176,
  514798652208449917984825785819,
  1548636836823033376111514073107131126769017202335512511634907,
  0,
  1125882722254591,
  0,
  0,
  1700065267491897412595413331444859343883857321475528105567475491786078059345,
  1555628670027055589889919173275897335284053256156216631986165443479467526922930250076281154229745513907475355751233319092177406782205071552085177932747,
  0,
  2481060873978896709585503119127271781094107174775813073662621874045439916620566305977407988984161345655173329390477537725959990293223071389765272871625,
  6872266583241829647442236129587073127691477913723001721947992871563360248264389761785156987955089382805017877731775267440991748709516483029322001786413501244642939093794469802545677177596591982424253083476280568935233393058645149642648927487621491695498882115772576731550781274539246124699936629457024,
  2737595302538293642045620956952485216245429948789864025668779907849163893542611972395798231178268320068080393284670722667845989190589529560058146744779,
  1077010039121291913673739965707178885146848328659151039152157715924551144874741527784585269215102916546645582684171201068798446364786654926025877629569,
  1368228386333926000254524528686635044026482457430544581500503497011353970770755333858495467193755021653378283078254554027856058679646508386227880108671211634416183131508092977830591028701471045365779632975480520386901519121153073648793278624937941932263557350626065432916153636584648303626052895910025,
  3128836267526257866701537368191556951944516041244820419263785931923273323466439863992467211464713589130259759359562367236252896379445409567682422205386,
  1393440565210301155338124180512756228822475046442360382604945049978308261697,
  3135954614256747080084186501835070828081234236822142203276658024002015805951559175379436054995499255668809595852800828545277220213030541758195730681483,
  1526406916128162806013424526316202263786834824606616924848462345993367559134,
  0,
  1255251394061731601831299644894,
  1125899906842623,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1474491709222810516461784839509303781822334493008827361507210,
  0,
  0,
  1443301228997374720774513086681251056999031612085215038274971,
  554568080581265388447286820319,
  0,
  930776145482530160973229031355,
  1125899906842623,
  0,
  1048575,
  1023,
  1023,
  0,
  0,
  562675008397291,
  0,
  0,
  454200265445226547740849139687,
  1568922429790724893749684392832963577805700597826909347995111,
  0,
  473779840802049768462703361911,
  1380498980575451563993245830479086138712643914449667405829479,
  0,
  0,
  1225478394155262095585471078271,
  0,
  0,
  0,
  0,
  1090578094749675,
  1148382434120367849309494173679,
  0,
  885905972251664934514862684548632470705841003366397615068933217010837036872,
  950699049639940938687698178095885201751991402800587363829535060087570381681721034716318468256192057111610485551420389644818058278257623298222816960008,
  0,
  1046748836282714343403786009058418423455874022223369871521709359370385512467641563395196389500645077536408438096501427124111789122951304319168376080704,
  3364309493624684095414375903798291054389550489837828474226924859410326218247985123224580920222990481076823564070243924237339528149967225936806487259857364332692115120216352562117005415296753363263897826947196854518108969633010519186049834070262876908470389867408138672653358746619266959865037195479812,
  0,
  2572964800498844540222214439209585170194593313392842166185411234583278118765312908085614951534411898386437922908191128183066026995326601762165047607779,
  8174976441170152106939340433509275058148839597670070552031085801362062256343133398687593401481382749496763647982873492706440730608972861070946265164037770189911758283031560961783008090199958488957865486072491298704834816897538135646387036181716996928227450746002588605267735947298110825109735310624998,
  2705502311903199292291067995100232695027065401588711044666607517254057767024952479021492624485296820161705976872432114691942672054631872020069075064939,
  0,
  2689671205001845199662301772026120276690897172003065238324428968657602009193244822160500676202969972075766768740788903223524138348905809345179794104226,
  1198618067027363484007113637038707597310744656008302114621367227274040646075,
  0,
  0,
  1125899906842623,
  475252873315434857015815169391,
  1579693280891103532409893445571908856073450766153713051429991,
  0,
  157112926437993096456668792661906488149967176262632081111382875986027563386869477434270334402671005042110291290416009498819105016613201384525031801408,
  2685575423386040068553963904555703448343253263263227769376735330995836405489367652788933708330197806964949896390251995243664300450471171355983531666790013205806058571489202086944805523792816254774779928808592093989950070119454226834269592405130465921656004252951877609093114266281268344619628288151364,
  314558802312068793532298515565195399231929670087256214688406884487496024727488147371266669251205527645785018419874502219530139305299784922576122212327,
  692013881982133919536072299086829047327835671795482775065567541451193385627588384203286890077611212076978093703703785400433780970375900847366960656880717047502142981734687593736165429506377374688164915424698460351913348333278149504941367898638629458402054105961281909043984900499270128088794630620160,
  8578253798144706523530443823877266067113251493289790364904870052243055661081686413726539614709087163021051509109954085966166059172769338338797545895014540051576301118149507130225075549533624341522486443482336439876810832036709844901051011432158153788778347085801550992665795277393039395383671928075354446331719313603518880585333744347813018336382659728014843934159390668211278664396543886208051297709116779585098872115566390430707112175795300781878154715733597459837847480996218074704369885683995070954113072809608912029001342569269385292740188237516106263721557122229039415007474462438491510867888128,
  690116306560865532887095642885666052172756288062846336379514627044927307036081660768166521406715557479727565645509173333984537352257006882557806068873365500783354697900510571998611439669852268201409073937963978746852453372644369884247895326579469021637142355585084615703908585218178872951729290085700,
  3397331432575774655515683648395957300444337132539982413987081361077695859463601295484200381000752805932981806299222532599466536066297511504329997083778611107149017106913238630879645907858057314890074984422227077947738147787498848313870889586162560502970714527383867178281938248573887636612294082088355,
  7176446598371515318552496372378204756486970503236680276520714299705819696285138932567827392290792938698974235240578683009081019390470374183611529033953172217831392506434238619861647852260945147825047547802498565429027936399741982395997922706658303868299686829948751198429635196767626447445583947860282316938607939055976546074011769607050988377037940172204772665013257672205655881997422455799539908366658390255437997673371732463802774665691883996121141720074748814740656578329992962697519573175964159290866447287583325161530087134945815647012007530243616721763908767063185514398458216094859928059021568,
  715493520876043328028008979846337062448112502974865512604729320165749920808235275487105860984933458371831168467252121017265611650887297299218704841157576937712036762836843291173177296780818172361964706684168091036506323025572968080073003319588882673008666564515827003914066172287587258654985036467558,
  1146484058169001389510730713241542687663324364808360243720363447175958035021873630558781806166792468487674756717518754135966994029165807748540807266403,
  3402271215341093167746577648955939938048151784596582735752332304541176353249404548496250778671148864145335562115346010533391593045810997990382839589876784637451917164178109536011024336769839521224811008423843928544904184846744098446842304781457345090491562969666051302431949723390114136751584301157734,
  2783381096704827936320579853032622247561106434234342836920198177798664495242980553384759637095063190562914310240161344572842520684832236722890891734254,
  0,
  1579693280891103532409893445571908856073450766153713051429991,
  632507530240178282174879825911,
  455244580688391806698093444471,
  1504287446034760473121850097882863024064854724654017940284791,
  0,
  723599473608527430730100006816603883589469838206386114943978517672846041259870899661417404517464526595573714063385100617405725170940513775038883343843,
  4652046535380519119927370866485358406755398416120717330936460309051180303042198240625102695490532726063261724099098763553299796900853260388652860582445945535746362452232365310021359558016168933740774656518791997678052864125747130959106941154339852008166239133621607737998833006781297784883055412583842,
  1630880485362512000580533922205824880769936744602212444273530350142629667447254823986311219973500968781947685023429582845977368355322813727044472090467,
  1676317475839915273060147262906293715480492473390864320394651582478851031603940564450593723698007869626697517816358575567244928002229996122105881749709931315690739833104583521275532995522735417208960866632859155239703208538220504141848241466427709819203976722841655624299000505671162000200722198699168,
  7688360019271653306468095104898096449861600280940636291414503697386662900235082944656335515920355094420278861131897723538370210980738825783676380609034452088145027617605890204369085198834732118510306637985227464523910763922824976942708262942488642289377291221390885165605429197932366128625345884730677581091831052686684595882288474831090949379445027388138993238140718618073260447822723183263446276576712506846976071334101980040985121576571242108963789622192607211436495116611954985685548423857724499483926203817857883372708776047431601041159591073071749260932051395331421512075340659129531218906841088,
  3725637397307905979680670673906555167485234141149407701010798844994311556206824989530893466770300109633506126564733760858157764657396859077468791835214192094702912087496855776064157054245806082341640281874008595597548450812386891034352543393240838604873247702486628597645921093763590908245305257592098,
  3064305316249724406936681958059536231060171970081534546817213322342725548598840463817563825669010751991033960061281467933011607933324986982540113607341130171144535774792984019699499747059036901444636923836362662165338605809549071852976400060757346426610644590017575659437006760883613674568393641102496,
  231307086688502923615508622823904645080349412051301574790239780395599684038881011750821783628195611524106997918676484954860408301827943619518647666595572328336783031201787564658831020067838967684600611529243732274213649366399027067869905197438246524180908014497842929754112027293218890744346063794158872518139241385708261899615462934628941556808411517709389497280794259121467903647855622202297083429672635566176725496041088316771518989798435886683102005538760693095997835857959361357373763502546361133604775920624243976916484281482309060422028692474352480264011345774080696074653677987178262134000768,
  3712838459435854569666506001579935358218142148351980302891203687428405207051516199318707773797060213896337922389288845788088334291489623267416202411633802572200061161419124301191733678664990510457115647800323657016254484066060121010223858680365940795668713011622030960625889634876177700026840034532768,
  1140090277694271813032788338318301091683906699496256470193331305076175071525777270233214212815518222303495602691918701060703644497041280917506345305442,
  686224229172578268977830825812831850413794964139491158972484224468079623031047763987338062337503806162289852297327811801088204145875468612401871224260525236156585489219804668909040524072804008903478853098224265270024949999571908263668682655973564494001733548123351233011641431612542309585839334311202,
  1200942248212415319195574306756958295654341255933325171045736648615753758710855120569098619485844681693178645409368473562101996260648558328825069072356,
  455244580688391806698093444471,
  1504287446034760473121850097882863024064854724654017940284791,
  1107914608290896228022224678887,
  0,
  0,
  0,
  862637868101485223219425496608312347983863328089844842246559023160497184499,
  2839086320970077959558949478500957050223276338346182279480303027635598590230732165755279958431921579081548495355507393101923781685822771862208254906595,
  0,
  1266194037645893363049602914418031519255133888295898439770270824271565186390603044113278899113881587993700175876030288874888744129657817053505511555234,
  4688561054963064266512647124841291913405405418226318430674261815665453539610222437088656563932523577201334991679901584713662136784739052852321894598381616634456798076961247791198649588742707335190411973243163286138291463052184992667976520103432516167648043423992461201395158412266408306701332073676960,
  3210502518032872274267672052037736150050040230085231963307344165137774656997193362412809396291636979006035869853202755468517010355271585216400862975283,
  1535520518808143354808546289689097273312111595837438765537133381539474057685841146055816280266312617539596400395070885448909892627994647136189605645618,
  4355637600246501621179195722152757116582743314002576671567337779709060907668260001238068962935891677673003567537232765791412179401025626554565314458844503108419261430476461191861985047053581678150684846890899952423186820073337680477775019196114656342493175030124950738823453173575896989457886550066208,
  1549835327545670599546648126137586512680993872910012064625597724968481598657434734475576347017968539633717997109552754451406961338157417453958544530659,
  1520794452802044704447406478074077814335991788882117090686805126988476339955,
  1501254772892081765813158835040286286486175819499826032402362447227273795069537957155304528789465606850606060536519746068564074671274735558063272351031,
  324654681061607489667532507832438399740791816800910411650844723593855612899,
  1125349882527735,
  1225243595624356097257080471542,
  1125899906842623,
  0,
  0,
  0,
  562675008397291,
  0,
  0,
  454200265445226547740849139687,
  1568922429790724893749684392832963577805700597826909347995111,
  0,
  473779840802049768462703361911,
  1380498980575451563993245830479086138712643914449667405829479,
  1089379367066708559498787356151,
  0,
  1225478394155262095585471078271,
  1125899906842623,
  0,
  1048575,
  1023,
  0,
  0,
  0,
  33554431,
  0,
  0,
  1054431642644479,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  9883493628322477846340668833811922928,
  1734814148142145600558065683391415691700574588421146434332966205175390256537,
  0,
  644494959540614068458088542351084684576696340120191037201766307528951314905,
  1821447626628417909842541331794481297907170747787940374791716021408161540548975195233513442918499632349494994480055191656445582071887739698484738627593,
  0,
  1522364107674526446222227322571073384455477298723565316294175067470793648607,
  1769328598380166142470219187084865384641045938570989975400775345179424019738350228876468637250218988435498036314882723082270602543570708754292536805577,
  0,
  0,
  1309838942623741492660146146008644040223169402028854151719834110580321005054,
  0,
  0,
  0,
  0,
  0,
  1245019485199279193088858242039,
  0,
  423739450518662961893519593396753157093464907125920977107551238678313122521,
  1053586770630364211463796289571426895943027000246870188776210948564337705176217262432107564518485302544069229602961076070453302858989237111987514489769,
  0,
  363408251197145892992180664581634181406688927257688125889183468708526802049699982017446048271833738532865056370197194499449015342451753926837616480584,
  540205410274623034443729987586173966749142599885736250925911367020321425223009432176697024216497652805915924709824087316243726843645062174169501282759564252067018097709310694419625907885023642593218268235355345175300386974483319572418246898539316768580398511338253624209171806292007171858522423722240,
  202964472179098366390620810871867375534823492938551493594106265924148957303187519908060498379888780098341262797007163602974498765579107807339309140393,
  2702985556955747704962973888041638175547617245043629152048512355117300413196347842591610203910509011292326067443322126089239223787124844808416745165000,
  102842378341040387736552827817107948307314090709536741389233670603943461936231998769673026753880353405466050354480872315991464116893295958064341966516042735718372852871974745264505428641487762994008394173336527758948794761368099566909708320806280283697515383067545706515876110183599832213485066228168,
  1840358666541688076393653842161617634689254176188010939140563007894156562805465699269880896012579215567971958693375376673828717366773200915269947069413,
  1744223674646124216976665541252456984003808917360053784645797549918062328543,
  2821142956947186992049719700078377099655564909600266866266879290120250407913531433585829702392312608259523681040236933074156378252705878773013707438519,
  1568074180042116502400097406422515680649594051095550171374654585205210199485,
  0,
  1245019485199279193088858242039,
  1125899906842623,
  0,
  1266402233192724891835759001575,
  0,
  0,
  3231204317836792627258289365903484428937527326029251575820312035238855179601862599612604774247818299962219519418808604116547237742671444784652455664424,
  873014968501436838290505420663504932456740222750246722686308585851483446271,
  502042145215236319526882596748216352800406561828813632221840603149388225226804227863128807459030613771588004096468603977259235907812311114892804561152,
  3207745924080941771631432097438502822373105720080182959002987001015703595421234256730327300960638690775801215790246261188140396167131487848911818511349396039517871539849355221465155448697807241959313824736842749055967402412348467243665733490652089826877996184933796562430529477082121329770420989075712,
  1007119319705500698987546166091325051410817570696803881703021311834101769197118253152555222714436278525680339889007446466709347158538437872158696896494,
  1311500324780693102801003476885431252553211847479855346493227005855758649282458235726611449933874406674063822041656573350931489181325337916256222775780,
  193708617662958744193514406703278051203432011205361449884781372990569072016720131972040621149211066954031762668894909035141505009128215708805756746758445318911228358302231330727189615255881656198689059491952849515304754287713528208596848622438774706335489052668791125109296984545357031698838723758532,
  1210038473981082245857055112076268425876243768767274075214096114277609258083761068836844280941263044409486662784672293301072316574777793536201132965864,
  1580264106439950008673530561558407704853730517567074330718999880994002422124,
  1210805585813229249334125364682694721174341781079375470118177549065863290342919616750808134869935206612858588086678266505724517835314909047092764813286,
  876051819409431146257787316947602021757720022097208232309557140768474255737,
  0,
  1266402233192724891835759001575,
  1125899906842623,
  0,
  0,
  0,
  0,
  1519319662389387984946919624524182167835946907620008137830640910908538480430,
  0,
  1363984613733216572970414940737181600766068195294952955171752090405016937742,
  2230510954938442059370292751268436392649724690145247519720285451328298292661406791363924867766366086014693359299842528326356764253489535590837640881414,
  1632302579369350169524661020581900245820962061708246320266118035569717960686,
  1639088065318012672791786145318912323350324299824003473924788511329775902158,
  1514447400064515856727630111749486969942619158383173227826751716912575729008955551066734433547658995004261824951244592251273377832157371501625790298562,
  784244965374267566956417852537323727124999493185396458479042808641423777518,
  42367517158315020237239187943966223359,
  895673589736213168158355255875061720866943002168907311682402973342764661582,
  21267647932558653966460912964485513215,
  33554431,
  1125899906842623,
  33554431,
  0,
  0,
  0,
  0,
  1125899906842623,
  0,
  0,
  1261228773730001897272639475694,
  1125899906842623,
  840024736104447,
  1252790975168255145529243959274,
  1125899906842623,
  33554431,
  1125899906842623,
  33554431,
  31,
  1023,
  31,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1051124524645375,
  0,
  0,
  0,
  1125899906842623,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1099116216070012924480844688826,
  0,
  0,
  696917249747768643270434282388951961887294013123626765619130,
  0,
  1221379526268395863190240083419,
  652116671853573347572251300568389025797126521985500020991451,
  0,
  0,
  1254961542007214312678561410971,
  1125899906842623,
  0,
  1048575,
  1023,
  0,
  0,
  0,
  0,
  0,
  1125899906842623,
  0,
  1380395301529173244099893456047785292142176170128230776040870,
  1098942544099884880754260049407,
  1236580441338301437553462146550,
  1004178392589461012985558512516156011467939489861615673568758,
  1107915203308856896815408016879,
  1125891249536511,
  1225439632676020544549666396543,
  1125899906842623,
  0,
  1048575,
  1023,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1242543607408177001556170743806,
  1125899906842623,
  0,
  1257745190956256270764199509998,
  1125899906842623,
  33554431,
  1125899906842623,
  33554431,
  31,
  1023,
  31,
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  1048575,
  1023,
  0,
  1048575,
  1023,
  31,
  1023,
  31,
  1,
  3,
  1]
def tab (i : ℕ) : ℕ := tabL.getD i 0
def k7of (n0 n1 n2 n3 : ℕ) : ℕ :=
  match bucketY n0 n1 n2 n3 with
  | [] => 0
  | y :: _ => Nat.mod (keyOf y (wtL n0 n1 n2 n3)) M7
def chk1 (n0 n1 n2 n3 : ℕ) : Bool :=
  Nat.beq (maskOf (fun y => okEl (keyOf y (wtL n0 n1 n2 n3)) filt) (bucketY n0 n1 n2 n3)) (tab (lid n0 n1 n2 n3)) &&
  (bucketY n0 n1 n2 n3).all fun y => Nat.beq (Nat.mod (keyOf y (wtL n0 n1 n2 n3)) M7) (k7of n0 n1 n2 n3)
def allLabs : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun a => (List.range 6).flatMap fun b => (List.range 6).flatMap fun c =>
    (List.range 6).map fun d => (a, b, c, d)
def labsBy (s : ℕ) : List (ℕ × ℕ) :=
  (allLabs.filter fun l => Nat.beq (l.1 + l.2.1 + l.2.2.1 + l.2.2.2) s).map fun l =>
    (nid l.1 l.2.1 l.2.2.1 l.2.2.2, k7of l.1 l.2.1 l.2.2.1 l.2.2.2)
/-- canonical representatives (up to the multiplier and reordering) of the label quadruples -/
def cases7 : List (ℕ × ℕ × ℕ × ℕ) := [(6046, 7184, 7349, 9370), (6046, 8277, 9372, 10300), (6046, 8277, 9372, 10476), (6046, 8365, 9370, 10386), (6046, 8365, 9370, 10390), (6046, 8367, 9295, 10313), (6046, 8367, 9295, 10463), (6048, 7259, 7351, 9475), (6048, 7261, 7366, 9282), (6048, 8260, 9295, 10388), (6048, 8262, 9282, 10373), (6048, 8262, 9282, 10403), (6048, 8264, 9475, 10388), (6048, 8367, 9278, 10298), (6048, 8367, 9278, 10478), (6061, 7154, 7274, 9460), (6061, 7156, 7261, 9475), (6061, 7244, 7274, 9190), (6061, 7257, 7259, 9402), (6061, 7257, 7366, 9475), (6061, 7291, 7366, 9295), (6061, 8187, 9265, 10298), (6061, 8187, 9265, 10478), (6061, 8264, 9402, 10298), (6061, 8264, 9402, 10478), (6061, 8294, 9477, 10373), (6061, 8294, 9477, 10403), (6061, 8365, 9280, 10281), (6061, 8365, 9280, 10495), (6061, 8369, 9460, 10281), (6061, 8369, 9460, 10495), (6061, 8459, 9280, 10371), (6061, 8459, 9280, 10405), (6061, 8472, 9295, 10373), (6061, 8472, 9295, 10403), (6063, 7154, 7246, 9280), (6063, 7154, 7274, 9278), (6063, 7366, 7379, 9385), (6063, 8170, 9385, 10373), (6063, 8170, 9385, 10403), (6063, 8277, 9400, 10281), (6063, 8277, 9400, 10495), (6063, 8369, 9278, 10281), (6063, 8369, 9278, 10495), (6134, 7169, 7274, 9368), (6134, 7244, 7349, 9372), (6134, 7257, 7364, 9370), (6134, 8187, 9280, 10386), (6134, 8187, 9280, 10390), (6134, 8279, 9355, 10373), (6134, 8279, 9355, 10403), (6134, 8292, 9370, 10371), (6134, 8292, 9370, 10405), (6134, 8367, 9385, 10285), (6134, 8367, 9385, 10491), (6136, 7079, 7259, 9295), (6136, 8264, 9265, 10300), (6136, 8264, 9265, 10476), (6136, 8294, 9475, 10296), (6136, 8294, 9475, 10480), (6138, 7154, 7364, 9297), (6138, 7244, 7349, 9402), (6138, 7366, 7454, 9385), (6138, 8262, 9190, 10371), (6138, 8262, 9190, 10405), (6138, 8279, 9385, 10193), (6138, 8279, 9385, 10583), (6138, 8367, 9280, 10356), (6138, 8367, 9280, 10420), (6138, 8472, 9370, 10371), (6138, 8472, 9370, 10405), (6151, 7079, 7276, 9477), (6151, 7242, 7257, 9265), (6151, 7257, 7456, 9475), (6151, 7261, 7469, 9282), (6151, 7291, 7456, 9295), (6151, 7349, 7349, 9250), (6151, 7379, 7454, 9385), (6151, 8174, 9355, 10281), (6151, 8174, 9355, 10495), (6151, 8174, 9490, 10386), (6151, 8174, 9490, 10390), (6151, 8245, 9355, 10386), (6151, 8245, 9355, 10390), (6151, 8247, 9477, 10300), (6151, 8247, 9477, 10476), (6151, 8260, 9263, 10313), (6151, 8260, 9263, 10463), (6151, 8292, 9492, 10300), (6151, 8292, 9492, 10476), (6151, 8294, 9282, 10268), (6151, 8294, 9282, 10508), (6151, 8384, 9205, 10281), (6151, 8384, 9205, 10495), (6151, 8457, 9263, 10296), (6151, 8457, 9263, 10480), (6151, 8457, 9295, 10268), (6151, 8457, 9295, 10508), (6151, 8459, 9385, 10356), (6151, 8459, 9385, 10420), (6151, 8472, 9265, 10313), (6151, 8472, 9265, 10463), (6153, 7064, 7274, 9282), (6153, 7154, 7291, 9355), (6153, 7154, 7379, 9297), (6153, 7242, 7274, 9490), (6153, 7257, 7364, 9175), (6153, 8170, 9190, 10298), (6153, 8170, 9190, 10478), (6153, 8174, 9370, 10268), (6153, 8174, 9370, 10508), (6153, 8247, 9460, 10281), (6153, 8247, 9460, 10495), (6153, 8262, 9400, 10356), (6153, 8262, 9400, 10420), (6153, 8279, 9492, 10285), (6153, 8279, 9492, 10491), (6153, 8292, 9175, 10371), (6153, 8292, 9175, 10405), (6153, 8369, 9477, 10356), (6153, 8369, 9477, 10420), (6153, 8399, 9355, 10298), (6153, 8399, 9355, 10478), (6168, 7064, 7169, 9372), (6168, 7139, 7274, 9368), (6168, 7152, 7244, 9355), (6168, 7154, 7184, 9263), (6168, 7154, 7291, 9400), (6168, 7156, 7169, 9490), (6168, 7156, 7274, 9175), (6168, 7184, 7471, 9370), (6168, 7244, 7379, 9402), (6168, 7349, 7366, 9250), (6168, 8157, 9385, 10285), (6168, 8157, 9385, 10491), (6168, 8170, 9368, 10281), (6168, 8170, 9368, 10495), (6168, 8369, 9190, 10268), (6168, 8369, 9190, 10508), (6168, 8399, 9400, 10298), (6168, 8399, 9400, 10478), (6168, 8459, 9175, 10373), (6168, 8459, 9175, 10403), (6258, 7079, 7381, 9295), (6258, 7152, 7291, 9282), (6258, 8082, 9278, 10373), (6258, 8082, 9278, 10403), (6258, 8082, 9372, 10283), (6258, 8082, 9372, 10493), (6258, 8264, 9173, 10300), (6258, 8264, 9173, 10476), (8082, 9370, 9385, 11376), (8082, 9370, 9400, 11391), (8082, 9385, 9400, 11406), (8157, 9205, 9280, 11391), (8157, 9205, 9385, 11496), (8157, 9278, 9295, 11479), (8157, 9278, 9297, 11481), (8157, 9280, 9385, 11571), (8157, 9295, 9297, 11498), (8157, 9355, 9385, 11316), (8157, 9355, 9460, 11391), (8157, 9385, 9460, 11421), (8170, 9385, 9402, 11316), (8170, 9385, 9460, 11374), (8170, 9402, 9460, 11391), (8174, 9175, 9280, 11404), (8174, 9175, 9372, 11496), (8174, 9263, 9370, 11376), (8174, 9263, 9400, 11406), (8174, 9280, 9372, 11601), (8174, 9370, 9400, 11513), (8187, 9175, 9280, 11421), (8187, 9175, 9355, 11496), (8187, 9263, 9265, 11494), (8187, 9263, 9278, 11301), (8187, 9263, 9282, 11511), (8187, 9263, 9475, 11498), (8187, 9265, 9282, 11513), (8187, 9278, 9475, 11513), (8187, 9280, 9355, 11601), (8260, 9263, 9278, 11408), (8260, 9282, 9402, 11299), (8260, 9297, 9372, 11284), (8264, 9263, 9282, 11374), (8264, 9263, 9402, 11494), (8264, 9265, 9265, 11423), (8264, 9265, 9353, 11511), (8264, 9282, 9402, 11513), (8279, 9190, 9278, 11286), (8279, 9190, 9490, 11498), (8279, 9278, 9490, 11586), (8279, 9400, 9460, 11284), (8279, 9400, 9492, 11316), (8279, 9460, 9492, 11376)]
/-- label id after applying the multiplier: `(n0, n1, n2, n3) ↦ (n0, n2, n3, n1)` -/
def rotid (j : ℕ) : ℕ :=
  nid (j % 1000 % 3) (j % 1000 / 18 % 6) (j % 1000 / 108) (j % 1000 / 3 % 6)
/-- compare-and-swap sorting network on four items, by a key -/
def cswap {α : Type} (key : α → ℕ) (x y : α) : α × α := cond (Nat.ble (key x) (key y)) (x, y) (y, x)
def sort4By {α : Type} (key : α → ℕ) (q : α × α × α × α) : α × α × α × α :=
  let p1 := cswap key q.1 q.2.1
  let p2 := cswap key q.2.2.1 q.2.2.2
  let p3 := cswap key p1.1 p2.1
  let p4 := cswap key p1.2 p2.2
  let p5 := cswap key p3.2 p4.1
  (p3.1, p5.1, p5.2, p4.2)
def inCases (q : ℕ × ℕ × ℕ × ℕ) : Bool := cases7.contains (sort4By (fun x => x) q)
def okc (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  inCases q || inCases (rotid q.1, rotid q.2.1, rotid q.2.2.1, rotid q.2.2.2) ||
    inCases (rotid (rotid q.1), rotid (rotid q.2.1), rotid (rotid q.2.2.1), rotid (rotid q.2.2.2))
def svL (n0 n1 n2 n3 : ℕ) : List (ℕ × ℕ) :=
  (survOf (tab (lid n0 n1 n2 n3)) (bucketY n0 n1 n2 n3)).map fun y =>
    (Nat.mod y M5, keyOf y (wtL n0 n1 n2 n3))
def sv (j : ℕ) : List (ℕ × ℕ) :=
  svL (j % 1000 % 3) (j % 1000 / 3 % 6) (j % 1000 / 18 % 6) (j % 1000 / 108)
def caseChk (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  caseOK Mm Tkey M5 MH1 MH2 (sv q.1) (sv q.2.1) (sv q.2.2.1) (sv q.2.2.2)
def caseAt (i : ℕ) : ℕ × ℕ × ℕ × ℕ := cases7.getD i (0, 0, 0, 0)
def nCases : ℕ := 195

/-! ### Kernel-checked computations -/
def tg0 : (List.range 4).all (fun p => (gl0 (popN 2 p)).contains (gvN 0 2 p)) = true := by decide +kernel
def tg1 : (List.range 32).all (fun p => (gl1 (popN 5 p)).contains (gvN 2 5 p)) = true := by decide +kernel
def tg2 : (List.range 32).all (fun p => (gl2 (popN 5 p)).contains (gvN 7 5 p)) = true := by decide +kernel
def tg3 : (List.range 32).all (fun p => (gl3 (popN 5 p)).contains (gvN 12 5 p)) = true := by decide +kernel
def t1_0_0_0 : (List.range 6).all (fun n3 => chk1 0 0 0 n3) = true := by decide +kernel
def t1_0_0_1 : (List.range 6).all (fun n3 => chk1 0 0 1 n3) = true := by decide +kernel
def t1_0_0_2 : (List.range 6).all (fun n3 => chk1 0 0 2 n3) = true := by decide +kernel
def t1_0_0_3 : (List.range 6).all (fun n3 => chk1 0 0 3 n3) = true := by decide +kernel
def t1_0_0_4 : (List.range 6).all (fun n3 => chk1 0 0 4 n3) = true := by decide +kernel
def t1_0_0_5 : (List.range 6).all (fun n3 => chk1 0 0 5 n3) = true := by decide +kernel
def t1_0_1_0 : (List.range 6).all (fun n3 => chk1 0 1 0 n3) = true := by decide +kernel
def t1_0_1_1 : (List.range 6).all (fun n3 => chk1 0 1 1 n3) = true := by decide +kernel
def t1_0_1_2 : (List.range 6).all (fun n3 => chk1 0 1 2 n3) = true := by decide +kernel
def t1_0_1_3 : (List.range 6).all (fun n3 => chk1 0 1 3 n3) = true := by decide +kernel
def t1_0_1_4 : (List.range 6).all (fun n3 => chk1 0 1 4 n3) = true := by decide +kernel
def t1_0_1_5 : (List.range 6).all (fun n3 => chk1 0 1 5 n3) = true := by decide +kernel
def t1_0_2_0 : (List.range 6).all (fun n3 => chk1 0 2 0 n3) = true := by decide +kernel
def t1_0_2_1 : (List.range 6).all (fun n3 => chk1 0 2 1 n3) = true := by decide +kernel
def t1_0_2_2 : (List.range 6).all (fun n3 => chk1 0 2 2 n3) = true := by decide +kernel
def t1_0_2_3 : (List.range 6).all (fun n3 => chk1 0 2 3 n3) = true := by decide +kernel
def t1_0_2_4 : (List.range 6).all (fun n3 => chk1 0 2 4 n3) = true := by decide +kernel
def t1_0_2_5 : (List.range 6).all (fun n3 => chk1 0 2 5 n3) = true := by decide +kernel
def t1_0_3_0 : (List.range 6).all (fun n3 => chk1 0 3 0 n3) = true := by decide +kernel
def t1_0_3_1 : (List.range 6).all (fun n3 => chk1 0 3 1 n3) = true := by decide +kernel
def t1_0_3_2 : (List.range 6).all (fun n3 => chk1 0 3 2 n3) = true := by decide +kernel
def t1_0_3_3 : (List.range 6).all (fun n3 => chk1 0 3 3 n3) = true := by decide +kernel
def t1_0_3_4 : (List.range 6).all (fun n3 => chk1 0 3 4 n3) = true := by decide +kernel
def t1_0_3_5 : (List.range 6).all (fun n3 => chk1 0 3 5 n3) = true := by decide +kernel
def t1_0_4_0 : (List.range 6).all (fun n3 => chk1 0 4 0 n3) = true := by decide +kernel
def t1_0_4_1 : (List.range 6).all (fun n3 => chk1 0 4 1 n3) = true := by decide +kernel
def t1_0_4_2 : (List.range 6).all (fun n3 => chk1 0 4 2 n3) = true := by decide +kernel
def t1_0_4_3 : (List.range 6).all (fun n3 => chk1 0 4 3 n3) = true := by decide +kernel
def t1_0_4_4 : (List.range 6).all (fun n3 => chk1 0 4 4 n3) = true := by decide +kernel
def t1_0_4_5 : (List.range 6).all (fun n3 => chk1 0 4 5 n3) = true := by decide +kernel
def t1_0_5_0 : (List.range 6).all (fun n3 => chk1 0 5 0 n3) = true := by decide +kernel
def t1_0_5_1 : (List.range 6).all (fun n3 => chk1 0 5 1 n3) = true := by decide +kernel
def t1_0_5_2 : (List.range 6).all (fun n3 => chk1 0 5 2 n3) = true := by decide +kernel
def t1_0_5_3 : (List.range 6).all (fun n3 => chk1 0 5 3 n3) = true := by decide +kernel
def t1_0_5_4 : (List.range 6).all (fun n3 => chk1 0 5 4 n3) = true := by decide +kernel
def t1_0_5_5 : (List.range 6).all (fun n3 => chk1 0 5 5 n3) = true := by decide +kernel
def t1_1_0_0 : (List.range 6).all (fun n3 => chk1 1 0 0 n3) = true := by decide +kernel
def t1_1_0_1 : (List.range 6).all (fun n3 => chk1 1 0 1 n3) = true := by decide +kernel
def t1_1_0_2 : (List.range 6).all (fun n3 => chk1 1 0 2 n3) = true := by decide +kernel
def t1_1_0_3 : (List.range 6).all (fun n3 => chk1 1 0 3 n3) = true := by decide +kernel
def t1_1_0_4 : (List.range 6).all (fun n3 => chk1 1 0 4 n3) = true := by decide +kernel
def t1_1_0_5 : (List.range 6).all (fun n3 => chk1 1 0 5 n3) = true := by decide +kernel
def t1_1_1_0 : (List.range 6).all (fun n3 => chk1 1 1 0 n3) = true := by decide +kernel
def t1_1_1_1 : (List.range 6).all (fun n3 => chk1 1 1 1 n3) = true := by decide +kernel
def t1_1_1_2 : (List.range 6).all (fun n3 => chk1 1 1 2 n3) = true := by decide +kernel
def t1_1_1_3 : (List.range 6).all (fun n3 => chk1 1 1 3 n3) = true := by decide +kernel
def t1_1_1_4 : (List.range 6).all (fun n3 => chk1 1 1 4 n3) = true := by decide +kernel
def t1_1_1_5 : (List.range 6).all (fun n3 => chk1 1 1 5 n3) = true := by decide +kernel
def t1_1_2_0 : (List.range 6).all (fun n3 => chk1 1 2 0 n3) = true := by decide +kernel
def t1_1_2_1 : (List.range 6).all (fun n3 => chk1 1 2 1 n3) = true := by decide +kernel
def t1_1_2_2 : (List.range 6).all (fun n3 => chk1 1 2 2 n3) = true := by decide +kernel
def t1_1_2_3 : (List.range 6).all (fun n3 => chk1 1 2 3 n3) = true := by decide +kernel
def t1_1_2_4 : (List.range 6).all (fun n3 => chk1 1 2 4 n3) = true := by decide +kernel
def t1_1_2_5 : (List.range 6).all (fun n3 => chk1 1 2 5 n3) = true := by decide +kernel
def t1_1_3_0 : (List.range 6).all (fun n3 => chk1 1 3 0 n3) = true := by decide +kernel
def t1_1_3_1 : (List.range 6).all (fun n3 => chk1 1 3 1 n3) = true := by decide +kernel
def t1_1_3_2 : (List.range 6).all (fun n3 => chk1 1 3 2 n3) = true := by decide +kernel
def t1_1_3_3 : (List.range 6).all (fun n3 => chk1 1 3 3 n3) = true := by decide +kernel
def t1_1_3_4 : (List.range 6).all (fun n3 => chk1 1 3 4 n3) = true := by decide +kernel
def t1_1_3_5 : (List.range 6).all (fun n3 => chk1 1 3 5 n3) = true := by decide +kernel
def t1_1_4_0 : (List.range 6).all (fun n3 => chk1 1 4 0 n3) = true := by decide +kernel
def t1_1_4_1 : (List.range 6).all (fun n3 => chk1 1 4 1 n3) = true := by decide +kernel
def t1_1_4_2 : (List.range 6).all (fun n3 => chk1 1 4 2 n3) = true := by decide +kernel
def t1_1_4_3 : (List.range 6).all (fun n3 => chk1 1 4 3 n3) = true := by decide +kernel
def t1_1_4_4 : (List.range 6).all (fun n3 => chk1 1 4 4 n3) = true := by decide +kernel
def t1_1_4_5 : (List.range 6).all (fun n3 => chk1 1 4 5 n3) = true := by decide +kernel
def t1_1_5_0 : (List.range 6).all (fun n3 => chk1 1 5 0 n3) = true := by decide +kernel
def t1_1_5_1 : (List.range 6).all (fun n3 => chk1 1 5 1 n3) = true := by decide +kernel
def t1_1_5_2 : (List.range 6).all (fun n3 => chk1 1 5 2 n3) = true := by decide +kernel
def t1_1_5_3 : (List.range 6).all (fun n3 => chk1 1 5 3 n3) = true := by decide +kernel
def t1_1_5_4 : (List.range 6).all (fun n3 => chk1 1 5 4 n3) = true := by decide +kernel
def t1_1_5_5 : (List.range 6).all (fun n3 => chk1 1 5 5 n3) = true := by decide +kernel
def t1_2_0_0 : (List.range 6).all (fun n3 => chk1 2 0 0 n3) = true := by decide +kernel
def t1_2_0_1 : (List.range 6).all (fun n3 => chk1 2 0 1 n3) = true := by decide +kernel
def t1_2_0_2 : (List.range 6).all (fun n3 => chk1 2 0 2 n3) = true := by decide +kernel
def t1_2_0_3 : (List.range 6).all (fun n3 => chk1 2 0 3 n3) = true := by decide +kernel
def t1_2_0_4 : (List.range 6).all (fun n3 => chk1 2 0 4 n3) = true := by decide +kernel
def t1_2_0_5 : (List.range 6).all (fun n3 => chk1 2 0 5 n3) = true := by decide +kernel
def t1_2_1_0 : (List.range 6).all (fun n3 => chk1 2 1 0 n3) = true := by decide +kernel
def t1_2_1_1 : (List.range 6).all (fun n3 => chk1 2 1 1 n3) = true := by decide +kernel
def t1_2_1_2 : (List.range 6).all (fun n3 => chk1 2 1 2 n3) = true := by decide +kernel
def t1_2_1_3 : (List.range 6).all (fun n3 => chk1 2 1 3 n3) = true := by decide +kernel
def t1_2_1_4 : (List.range 6).all (fun n3 => chk1 2 1 4 n3) = true := by decide +kernel
def t1_2_1_5 : (List.range 6).all (fun n3 => chk1 2 1 5 n3) = true := by decide +kernel
def t1_2_2_0 : (List.range 6).all (fun n3 => chk1 2 2 0 n3) = true := by decide +kernel
def t1_2_2_1 : (List.range 6).all (fun n3 => chk1 2 2 1 n3) = true := by decide +kernel
def t1_2_2_2 : (List.range 6).all (fun n3 => chk1 2 2 2 n3) = true := by decide +kernel
def t1_2_2_3 : (List.range 6).all (fun n3 => chk1 2 2 3 n3) = true := by decide +kernel
def t1_2_2_4 : (List.range 6).all (fun n3 => chk1 2 2 4 n3) = true := by decide +kernel
def t1_2_2_5 : (List.range 6).all (fun n3 => chk1 2 2 5 n3) = true := by decide +kernel
def t1_2_3_0 : (List.range 6).all (fun n3 => chk1 2 3 0 n3) = true := by decide +kernel
def t1_2_3_1 : (List.range 6).all (fun n3 => chk1 2 3 1 n3) = true := by decide +kernel
def t1_2_3_2 : (List.range 6).all (fun n3 => chk1 2 3 2 n3) = true := by decide +kernel
def t1_2_3_3 : (List.range 6).all (fun n3 => chk1 2 3 3 n3) = true := by decide +kernel
def t1_2_3_4 : (List.range 6).all (fun n3 => chk1 2 3 4 n3) = true := by decide +kernel
def t1_2_3_5 : (List.range 6).all (fun n3 => chk1 2 3 5 n3) = true := by decide +kernel
def t1_2_4_0 : (List.range 6).all (fun n3 => chk1 2 4 0 n3) = true := by decide +kernel
def t1_2_4_1 : (List.range 6).all (fun n3 => chk1 2 4 1 n3) = true := by decide +kernel
def t1_2_4_2 : (List.range 6).all (fun n3 => chk1 2 4 2 n3) = true := by decide +kernel
def t1_2_4_3 : (List.range 6).all (fun n3 => chk1 2 4 3 n3) = true := by decide +kernel
def t1_2_4_4 : (List.range 6).all (fun n3 => chk1 2 4 4 n3) = true := by decide +kernel
def t1_2_4_5 : (List.range 6).all (fun n3 => chk1 2 4 5 n3) = true := by decide +kernel
def t1_2_5_0 : (List.range 6).all (fun n3 => chk1 2 5 0 n3) = true := by decide +kernel
def t1_2_5_1 : (List.range 6).all (fun n3 => chk1 2 5 1 n3) = true := by decide +kernel
def t1_2_5_2 : (List.range 6).all (fun n3 => chk1 2 5 2 n3) = true := by decide +kernel
def t1_2_5_3 : (List.range 6).all (fun n3 => chk1 2 5 3 n3) = true := by decide +kernel
def t1_2_5_4 : (List.range 6).all (fun n3 => chk1 2 5 4 n3) = true := by decide +kernel
def t1_2_5_5 : (List.range 6).all (fun n3 => chk1 2 5 5 n3) = true := by decide +kernel
def t2a : cover4 M7 (Nat.mod Tkey M7) okc (labsBy 8) (labsBy 9) (labsBy 9) (labsBy 11) = true := by decide +kernel
def t2b : cover4 M7 (Nat.mod Tkey M7) okc (labsBy 6) (labsBy 8) (labsBy 9) (labsBy 10) = true := by decide +kernel
def t2c : cover4 M7 (Nat.mod Tkey M7) okc (labsBy 6) (labsBy 7) (labsBy 7) (labsBy 9) = true := by decide +kernel
def t3_0 : (List.range' 0 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_1 : (List.range' 5 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_2 : (List.range' 10 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_3 : (List.range' 15 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_4 : (List.range' 20 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_5 : (List.range' 25 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_6 : (List.range' 30 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_7 : (List.range' 35 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_8 : (List.range' 40 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_9 : (List.range' 45 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_10 : (List.range' 50 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_11 : (List.range' 55 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_12 : (List.range' 60 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_13 : (List.range' 65 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_14 : (List.range' 70 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_15 : (List.range' 75 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_16 : (List.range' 80 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_17 : (List.range' 85 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_18 : (List.range' 90 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_19 : (List.range' 95 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_20 : (List.range' 100 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_21 : (List.range' 105 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_22 : (List.range' 110 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_23 : (List.range' 115 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_24 : (List.range' 120 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_25 : (List.range' 125 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_26 : (List.range' 130 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_27 : (List.range' 135 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_28 : (List.range' 140 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_29 : (List.range' 145 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_30 : (List.range' 150 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_31 : (List.range' 155 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_32 : (List.range' 160 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_33 : (List.range' 165 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_34 : (List.range' 170 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_35 : (List.range' 175 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_36 : (List.range' 180 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_37 : (List.range' 185 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel
def t3_38 : (List.range' 190 5).all (fun i => caseChk (caseAt i)) = true := by decide +kernel

/-! ### Glue between the mathematics and the search (statements) -/

/-- extension of a bit-vector to all naturals -/
def ext (f : Fin 17 → Bool) (t : ℕ) : Bool := if h : t < 17 then f ⟨t, h⟩ else false
/-- number of set bits among positions `off, ..., off + len - 1` -/
def cntN (g : ℕ → Bool) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cntN g off len + cond (g (off + len)) 1 0
def lab0 (f : Fin 17 → Bool) : ℕ := cntN (ext f) 0 2
def lab1 (f : Fin 17 → Bool) : ℕ := cntN (ext f) 2 5
def lab2 (f : Fin 17 → Bool) : ℕ := cntN (ext f) 7 5
def lab3 (f : Fin 17 → Bool) : ℕ := cntN (ext f) 12 5
/-- the label id of a bit-vector -/
def nidF (f : Fin 17 → Bool) : ℕ := nid (lab0 f) (lab1 f) (lab2 f) (lab3 f)

/- Package A: bit patterns -/
/-- bit pattern of the positions `off, ..., off + len - 1` of `g` -/
def patN (g : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | off, len + 1 => Nat.bit (g off) (patN g (off + 1) len)
/-- contribution of the positions `off, ..., off + len - 1` of `g` -/
def sumN (g : ℕ → Bool) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => sumN g off len + cond (g (off + len)) (PwN (off + len)) 0

theorem patN_testBit (g : ℕ → Bool) : ∀ (len off i : ℕ),
    Nat.testBit (patN g off len) i = (decide (i < len) && g (off + i))
  | 0, off, i => by simp [patN]
  | len + 1, off, 0 => by simp [patN]
  | len + 1, off, i + 1 => by
      rw [patN, Nat.testBit_bit_succ, patN_testBit g len (off + 1) i]
      have h : off + 1 + i = off + (i + 1) := by omega
      rw [h]
      simp

theorem patN_lt (g : ℕ → Bool) : ∀ (len off : ℕ), patN g off len < 2 ^ len
  | 0, off => by simp [patN]
  | len + 1, off => by
      rw [patN, Nat.bit_val, pow_succ]
      have := patN_lt g len (off + 1)
      cases g off <;> simp <;> omega

theorem popN_eq (g : ℕ → Bool) (off p : ℕ) : ∀ len : ℕ,
    (∀ i < len, Nat.testBit p i = g (off + i)) → popN len p = cntN g off len
  | 0, _ => rfl
  | len + 1, h => by
      have ih := popN_eq g off p len (fun i hi => h i (by omega))
      show Nat.add (popN len p) (cond (Nat.testBit p len) 1 0) = cntN g off len + cond (g (off + len)) 1 0
      rw [ih, h len (by omega)]
      rfl

theorem gvN_eq (g : ℕ → Bool) (off p : ℕ) : ∀ len : ℕ,
    (∀ i < len, Nat.testBit p i = g (off + i)) → gvN off len p = sumN g off len
  | 0, _ => rfl
  | len + 1, h => by
      have ih := gvN_eq g off p len (fun i hi => h i (by omega))
      show Nat.add (gvN off len p) (cond (Nat.testBit p len) (PwN (Nat.add off len)) 0) =
        sumN g off len + cond (g (off + len)) (PwN (off + len)) 0
      rw [ih, h len (by omega)]
      rfl

theorem patN_bits (g : ℕ → Bool) (off len : ℕ) :
    ∀ i < len, Nat.testBit (patN g off len) i = g (off + i) := by
  intro i hi
  simp [patN_testBit, hi]

theorem cntN_le (g : ℕ → Bool) (off : ℕ) : ∀ len, cntN g off len ≤ len
  | 0 => le_refl 0
  | len + 1 => by
      have := cntN_le g off len
      show cntN g off len + cond (g (off + len)) 1 0 ≤ len + 1
      cases g (off + len) <;> simp <;> omega

theorem cntN_add2 (g : ℕ → Bool) (off a c : ℕ) (hc : off + a = c) : ∀ b,
    cntN g off (a + b) = cntN g off a + cntN g c b
  | 0 => rfl
  | b + 1 => by
      show cntN g off (a + b) + cond (g (off + (a + b))) 1 0 =
        cntN g off a + (cntN g c b + cond (g (c + b)) 1 0)
      rw [cntN_add2 g off a c hc b, ← hc, Nat.add_assoc off a b]
      ring

theorem sumN_add2 (g : ℕ → Bool) (off a c : ℕ) (hc : off + a = c) : ∀ b,
    sumN g off (a + b) = sumN g off a + sumN g c b
  | 0 => rfl
  | b + 1 => by
      show sumN g off (a + b) + cond (g (off + (a + b))) (PwN (off + (a + b))) 0 =
        sumN g off a + (sumN g c b + cond (g (c + b)) (PwN (c + b)) 0)
      rw [sumN_add2 g off a c hc b, ← hc, Nat.add_assoc off a b]
      ring

theorem cntN_range (g : ℕ → Bool) (off : ℕ) : ∀ len,
    cntN g off len = ∑ i ∈ Finset.range len, if g (off + i) = true then 1 else 0
  | 0 => rfl
  | len + 1 => by
      rw [Finset.sum_range_succ, ← cntN_range g off len]
      show cntN g off len + cond (g (off + len)) 1 0 = _
      rcases Bool.eq_false_or_eq_true (g (off + len)) with h | h <;> simp [h]

theorem sumN_range (g : ℕ → Bool) (off : ℕ) : ∀ len,
    sumN g off len = ∑ i ∈ Finset.range len, if g (off + i) = true then PwN (off + i) else 0
  | 0 => rfl
  | len + 1 => by
      rw [Finset.sum_range_succ, ← sumN_range g off len]
      show sumN g off len + cond (g (off + len)) (PwN (off + len)) 0 = _
      rcases Bool.eq_false_or_eq_true (g (off + len)) with h | h <;> simp [h]

theorem ext_fin (f : Fin 17 → Bool) (t : Fin 17) : ext f (t : ℕ) = f t := by
  simp [ext, t.isLt]

theorem PwN_fin (t : Fin 17) : PwN (t : ℕ) = Bb ^ pos t + Bb ^ (35 - pos t) := by
  have h : posL.getD t 0 = pos t := by fin_cases t <;> rfl
  unfold PwN
  rw [h]
  rfl

theorem cnt_split (g : ℕ → Bool) :
    cntN g 0 17 = cntN g 0 2 + cntN g 2 5 + cntN g 7 5 + cntN g 12 5 := by
  have h1 : cntN g 0 17 = cntN g 0 2 + cntN g 2 15 := cntN_add2 g 0 2 2 rfl 15
  have h2 : cntN g 2 15 = cntN g 2 5 + cntN g 7 10 := cntN_add2 g 2 5 7 rfl 10
  have h3 : cntN g 7 10 = cntN g 7 5 + cntN g 12 5 := cntN_add2 g 7 5 12 rfl 5
  rw [h1, h2, h3]
  ring

theorem sumN_split (g : ℕ → Bool) :
    sumN g 0 17 = sumN g 0 2 + sumN g 2 5 + sumN g 7 5 + sumN g 12 5 := by
  have h1 : sumN g 0 17 = sumN g 0 2 + sumN g 2 15 := sumN_add2 g 0 2 2 rfl 15
  have h2 : sumN g 2 15 = sumN g 2 5 + sumN g 7 10 := sumN_add2 g 2 5 7 rfl 10
  have h3 : sumN g 7 10 = sumN g 7 5 + sumN g 12 5 := sumN_add2 g 7 5 12 rfl 5
  rw [h1, h2, h3]
  ring

theorem card_cnt (f : Fin 17 → Bool) :
    (Finset.univ.filter fun t => f t = true).card = cntN (ext f) 0 17 := by
  rw [Finset.card_filter, cntN_range]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if ext f (0 + i) = true then 1 else 0) 17]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Nat.zero_add, ext_fin]

theorem Yof_sum (f : Fin 17 → Bool) : Yof f = 1 + sumN (ext f) 0 17 := by
  unfold Yof
  rw [sumN_range]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if ext f (0 + i) = true then PwN (0 + i) else 0) 17]
  refine congrArg (fun s => 1 + s) (Finset.sum_congr rfl (fun t _ => ?_))
  rw [Nat.zero_add, ext_fin, PwN_fin]

theorem tg_mem (gl : ℕ → List ℕ) (off len N : ℕ) (g : ℕ → Bool) (hN : 2 ^ len ≤ N)
    (h : (List.range N).all (fun p => (gl (popN len p)).contains (gvN off len p)) = true) :
    sumN g off len ∈ gl (cntN g off len) := by
  rw [List.all_eq_true] at h
  have hp := h (patN g off len) (List.mem_range.2 (lt_of_lt_of_le (patN_lt g len off) hN))
  rw [popN_eq g off _ len (patN_bits g off len), gvN_eq g off _ len (patN_bits g off len)] at hp
  simpa using hp

theorem foldr_mono {α : Type} (x : ℕ) (F : α → List ℕ → List ℕ)
    (hF : ∀ a acc, x ∈ acc → x ∈ F a acc) :
    ∀ (l : List α) (acc : List ℕ), x ∈ acc → x ∈ l.foldr F acc
  | [], _, h => h
  | a :: l, acc, h => hF a _ (foldr_mono x F hF l acc h)

theorem foldr_mem {α : Type} (x : ℕ) (F : α → List ℕ → List ℕ)
    (hF : ∀ a acc, x ∈ acc → x ∈ F a acc) (a : α) (hx : ∀ acc, x ∈ F a acc) :
    ∀ (l : List α) (acc : List ℕ), a ∈ l → x ∈ l.foldr F acc
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, acc, h => by
      rcases List.mem_cons.1 h with h | h
      · subst h
        exact hx _
      · exact hF b _ (foldr_mem x F hF a hx l acc h)

theorem mem_bucket (la lb lc ld : List ℕ) (a b c d : ℕ) (ha : a ∈ la) (hb : b ∈ lb)
    (hc : c ∈ lc) (hd : d ∈ ld) :
    Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈
      la.foldr (fun a acc => lb.foldr (fun b acc => lc.foldr (fun c acc =>
        ld.foldr (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d :: acc)
          acc) acc) acc) [] := by
  have m3 : ∀ (a' b' c' : ℕ) (l : List ℕ) (acc : List ℕ),
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈ acc →
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈
        l.foldr (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a') b') c') d :: acc) acc :=
    fun a' b' c' l acc h => foldr_mono _ _ (fun _ _ h => List.mem_cons.2 (Or.inr h)) l acc h
  have m2 : ∀ (a' b' : ℕ) (l : List ℕ) (acc : List ℕ),
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈ acc →
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈
        l.foldr (fun c acc => ld.foldr
          (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a') b') c) d :: acc) acc) acc :=
    fun a' b' l acc h => foldr_mono _ _ (fun c' acc h => m3 a' b' c' ld acc h) l acc h
  have m1 : ∀ (a' : ℕ) (l : List ℕ) (acc : List ℕ),
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈ acc →
      Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d ∈
        l.foldr (fun b acc => lc.foldr (fun c acc => ld.foldr
          (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a') b) c) d :: acc) acc) acc) acc :=
    fun a' l acc h => foldr_mono _ _ (fun b' acc h => m2 a' b' lc acc h) l acc h
  refine foldr_mem _ _ (fun a' acc h => m1 a' lb acc h) a ?_ la [] ha
  intro acc
  refine foldr_mem _ _ (fun b' acc h => m2 a b' lc acc h) b ?_ lb acc hb
  intro acc
  refine foldr_mem _ _ (fun c' acc h => m3 a b c' ld acc h) c ?_ lc acc hc
  intro acc
  exact foldr_mem (Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d)
    (fun d acc => Nat.add (Nat.add (Nat.add (Nat.add 1 a) b) c) d :: acc)
    (fun _ _ h => List.mem_cons.2 (Or.inr h)) d
    (fun _ => List.mem_cons.2 (Or.inl rfl)) ld acc hd

theorem lab_bounds (f : Fin 17 → Bool) : lab0 f ≤ 2 ∧ lab1 f ≤ 5 ∧ lab2 f ≤ 5 ∧ lab3 f ≤ 5 :=
  ⟨cntN_le _ _ _, cntN_le _ _ _, cntN_le _ _ _, cntN_le _ _ _⟩
theorem wtOf_lab (f : Fin 17 → Bool) : wtOf f = wtL (lab0 f) (lab1 f) (lab2 f) (lab3 f) := by
  unfold wtOf wtL lab0 lab1 lab2 lab3
  rw [card_cnt, cnt_split]
theorem Yof_mem_bucket (f : Fin 17 → Bool) :
    Yof f ∈ bucketY (lab0 f) (lab1 f) (lab2 f) (lab3 f) := by
  have e : Yof f = Nat.add (Nat.add (Nat.add (Nat.add 1 (sumN (ext f) 0 2)) (sumN (ext f) 2 5))
      (sumN (ext f) 7 5)) (sumN (ext f) 12 5) := by
    rw [Yof_sum, sumN_split]
    simp only [Nat.add_eq]
    ring
  rw [e]
  exact mem_bucket _ _ _ _ _ _ _ _
    (tg_mem gl0 0 2 4 (ext f) (by norm_num) tg0)
    (tg_mem gl1 2 5 32 (ext f) (by norm_num) tg1)
    (tg_mem gl2 7 5 32 (ext f) (by norm_num) tg2)
    (tg_mem gl3 12 5 32 (ext f) (by norm_num) tg3)
theorem lab_tau (f : Fin 17 → Bool) :
    lab0 (f ∘ tau) = lab0 f ∧ lab1 (f ∘ tau) = lab2 f ∧ lab2 (f ∘ tau) = lab3 f ∧
      lab3 (f ∘ tau) = lab1 f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 + cond (ext f 1) 1 0 + cond (ext f 0) 1 0 =
      0 + cond (ext f 0) 1 0 + cond (ext f 1) 1 0
    omega
  · show 0 + cond (ext f 7) 1 0 + cond (ext f 9) 1 0 + cond (ext f 11) 1 0 +
        cond (ext f 8) 1 0 + cond (ext f 10) 1 0 =
      0 + cond (ext f 7) 1 0 + cond (ext f 8) 1 0 + cond (ext f 9) 1 0 +
        cond (ext f 10) 1 0 + cond (ext f 11) 1 0
    omega
  · show 0 + cond (ext f 12) 1 0 + cond (ext f 15) 1 0 + cond (ext f 13) 1 0 +
        cond (ext f 16) 1 0 + cond (ext f 14) 1 0 =
      0 + cond (ext f 12) 1 0 + cond (ext f 13) 1 0 + cond (ext f 14) 1 0 +
        cond (ext f 15) 1 0 + cond (ext f 16) 1 0
    omega
  · show 0 + cond (ext f 2) 1 0 + cond (ext f 5) 1 0 + cond (ext f 3) 1 0 +
        cond (ext f 6) 1 0 + cond (ext f 4) 1 0 =
      0 + cond (ext f 2) 1 0 + cond (ext f 3) 1 0 + cond (ext f 4) 1 0 +
        cond (ext f 5) 1 0 + cond (ext f 6) 1 0
    omega


/- Package B: symmetry, filters, sorting network, label arithmetic -/
theorem Sol_swap12 {f1 f2 f3 f4 : Fin 17 → Bool} (h : Sol f1 f2 f3 f4) : Sol f2 f1 f3 f4 := by
  unfold Sol at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  generalize keyF f1 = k1 at *
  generalize keyF f2 = k2 at *
  generalize keyF f3 = k3 at *
  generalize keyF f4 = k4 at *
  generalize (wtOf f1 : ℤ) = u1 at *
  generalize (wtOf f2 : ℤ) = u2 at *
  generalize (wtOf f3 : ℤ) = u3 at *
  generalize (wtOf f4 : ℤ) = u4 at *
  refine ⟨?_, by linarith, fun w hs hb => ?_⟩
  · rw [← h1]; congr 1; omega
  obtain ⟨a, b, c, d, e⟩ := h3 w hs hb
  exact ⟨b, a, c, d, by omega⟩
theorem Sol_swap23 {f1 f2 f3 f4 : Fin 17 → Bool} (h : Sol f1 f2 f3 f4) : Sol f1 f3 f2 f4 := by
  unfold Sol at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  generalize keyF f1 = k1 at *
  generalize keyF f2 = k2 at *
  generalize keyF f3 = k3 at *
  generalize keyF f4 = k4 at *
  generalize (wtOf f1 : ℤ) = u1 at *
  generalize (wtOf f2 : ℤ) = u2 at *
  generalize (wtOf f3 : ℤ) = u3 at *
  generalize (wtOf f4 : ℤ) = u4 at *
  refine ⟨?_, by linarith, fun w hs hb => ?_⟩
  · rw [← h1]; congr 1; omega
  obtain ⟨a, b, c, d, e⟩ := h3 w hs hb
  exact ⟨a, c, b, d, by omega⟩
theorem Sol_swap34 {f1 f2 f3 f4 : Fin 17 → Bool} (h : Sol f1 f2 f3 f4) : Sol f1 f2 f4 f3 := by
  unfold Sol at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  generalize keyF f1 = k1 at *
  generalize keyF f2 = k2 at *
  generalize keyF f3 = k3 at *
  generalize keyF f4 = k4 at *
  generalize (wtOf f1 : ℤ) = u1 at *
  generalize (wtOf f2 : ℤ) = u2 at *
  generalize (wtOf f3 : ℤ) = u3 at *
  generalize (wtOf f4 : ℤ) = u4 at *
  refine ⟨?_, by linarith, fun w hs hb => ?_⟩
  · rw [← h1]; congr 1; omega
  obtain ⟨a, b, c, d, e⟩ := h3 w hs hb
  exact ⟨a, b, d, c, by omega⟩
def gBhor : List ℤ → ℤ
  | [] => 0
  | a :: t => a + (Bb : ℤ) * gBhor t
def gBsum : List ℤ → ℤ
  | [] => 0
  | a :: t => a + gBsum t
def gBsq : List ℤ → ℤ
  | [] => 0
  | a :: t => a * a + gBsq t
def gBw (l : List ℤ) : Fin 35 → ℤ := fun j => l.getD (j : ℕ) 0
def gBpair (l : List ℤ) : ℕ × ℕ :=
  ((gBhor l % (Mm : ℤ)).toNat * (gBhor l % (Mm : ℤ)).toNat % Mm,
    140 * (gBsq l).toNat + ((140 * (gBsum l) ^ 2).toNat + hh))
def gBok (l : List ℤ) : Bool :=
  Nat.beq l.length 35 && (List.range 35).all fun j =>
    decide (l.getD ((35 - j) % 35) 0 = l.getD j 0) && decide (-16 ≤ l.getD j 0) &&
      decide (l.getD j 0 ≤ 16)
theorem gB_hor_sum (b : ℤ) : ∀ l : List ℤ,
    ∑ i ∈ Finset.range l.length, l.getD i 0 * b ^ i =
      (List.foldr (fun a acc => a + b * acc) 0 l)
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, List.foldr_cons]
    rw [← gB_hor_sum b t, Finset.mul_sum, add_comm]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
theorem gB_hor_eq : ∀ l : List ℤ, gBhor l = List.foldr (fun a acc => a + (Bb : ℤ) * acc) 0 l
  | [] => rfl
  | a :: t => by simp only [gBhor, List.foldr_cons, gB_hor_eq t]
theorem gB_map_sum (g : ℤ → ℤ) : ∀ l : List ℤ,
    ∑ i ∈ Finset.range l.length, g (l.getD i 0) = (l.map g).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [gB_map_sum g t]
    ring
theorem gB_sum_eq : ∀ l : List ℤ, gBsum l = (l.map fun x => x).sum
  | [] => rfl
  | a :: t => by simp only [gBsum, List.map_cons, List.sum_cons, gB_sum_eq t]
theorem gB_sq_eq : ∀ l : List ℤ, gBsq l = (l.map fun x => x ^ 2).sum
  | [] => rfl
  | a :: t => by simp only [gBsq, List.map_cons, List.sum_cons, gB_sq_eq t, pow_two]
theorem gB_pair_eq (l : List ℤ) (hl : l.length = 35) :
    Wsq (gBw l) = (gBpair l).1 ∧ 140 * nOf (gBw l) + cOf (gBw l) = (gBpair l).2 := by
  have e1 : ∑ j : Fin 35, gBw l j * (Bb : ℤ) ^ (j : ℕ) = gBhor l := by
    simp only [gBw]
    rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0 * (Bb : ℤ) ^ i) 35, ← hl, gB_hor_sum,
      gB_hor_eq]
  have e2 : ∑ j : Fin 35, gBw l j = gBsum l := by
    simp only [gBw]
    rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0) 35, ← hl, gB_map_sum (fun x => x),
      gB_sum_eq]
  have e3 : ∑ j : Fin 35, gBw l j ^ 2 = gBsq l := by
    simp only [gBw]
    rw [Fin.sum_univ_eq_sum_range (fun i => l.getD i 0 ^ 2) 35, ← hl,
      gB_map_sum (fun x => x ^ 2), gB_sq_eq]
  refine ⟨?_, ?_⟩
  · unfold Wsq Wres gBpair; rw [e1]
  · unfold nOf cOf gBpair; rw [e2, e3]
theorem gB_ok_spec (l : List ℤ) (h : gBok l = true) :
    l.length = 35 ∧ (∀ j, gBw l (-j) = gBw l j) ∧ (∀ j, |gBw l j| ≤ 16) := by
  unfold gBok at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, fun j => ?_, fun j => ?_⟩
  · have := (h2 j j.isLt).1.1
    unfold gBw
    rw [← this]
    congr 1
  · have := h2 j j.isLt
    unfold gBw
    rw [abs_le]; exact ⟨this.1.2, this.2⟩
def gBfilt : List (List ℤ) → List (ℕ × ℕ)
  | [] => []
  | l :: t => gBpair l :: gBfilt t
def gBallok : List (List ℤ) → Bool
  | [] => true
  | l :: t => gBok l && gBallok t
def gB_filt_eq : filt = gBfilt wvL := by decide +kernel
def gB_wvL_ok : gBallok wvL = true := by decide +kernel
theorem gB_okEl_gen {f1 f2 f3 f4 : Fin 17 → Bool} (h : Sol f1 f2 f3 f4) :
    ∀ ls : List (List ℤ), gBallok ls = true → okEl (keyF f1) (gBfilt ls) = true
  | [] => fun _ => rfl
  | l :: t => by
    intro hok
    simp only [gBallok, Bool.and_eq_true] at hok
    obtain ⟨hl, ht⟩ := hok
    obtain ⟨hlen, hs, hb⟩ := gB_ok_spec l hl
    obtain ⟨p1, p2⟩ := gB_pair_eq l hlen
    obtain ⟨a, b, c, d, e⟩ := h.2.2 (gBw l) hs hb
    simp only [gBfilt, okEl, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨?_, gB_okEl_gen h t ht⟩
    rw [← p1, ← p2]
    omega
theorem okEl_of_sol {f1 f2 f3 f4 : Fin 17 → Bool} (h : Sol f1 f2 f3 f4) :
    okEl (keyF f1) filt = true := by
  rw [gB_filt_eq]; exact gB_okEl_gen h wvL gB_wvL_ok
theorem gB_perm_all {α : Type} (P : α → α → α → α → Prop)
    (h12 : ∀ a b c d, P a b c d → P b a c d) (h23 : ∀ a b c d, P a b c d → P a c b d)
    (h34 : ∀ a b c d, P a b c d → P a b d c) (a b c d : α) (h : P a b c d) :
    P a b c d ∧ P a b d c ∧ P a c b d ∧ P a c d b ∧ P a d b c ∧ P a d c b ∧ P b a c d ∧ P b a d c ∧ P b c a d ∧ P b c d a ∧ P b d a c ∧ P b d c a ∧ P c a b d ∧ P c a d b ∧ P c b a d ∧ P c b d a ∧ P c d a b ∧ P c d b a ∧ P d a b c ∧ P d a c b ∧ P d b a c ∧ P d b c a ∧ P d c a b ∧ P d c b a :=
  ⟨h, (h34 _ _ _ _ h), (h23 _ _ _ _ h), (h34 _ _ _ _ (h23 _ _ _ _ h)), (h23 _ _ _ _ (h34 _ _ _ _ h)), (h23 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ h))), (h12 _ _ _ _ h), (h34 _ _ _ _ (h12 _ _ _ _ h)), (h23 _ _ _ _ (h12 _ _ _ _ h)), (h34 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h))), (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ h))), (h23 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h)))), (h12 _ _ _ _ (h23 _ _ _ _ h)), (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ h))), (h12 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h))), (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h)))), (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ h)))), (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h))))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ h))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ h)))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ h)))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h))))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ h))))), (h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (h12 _ _ _ _ (h23 _ _ _ _ (h12 _ _ _ _ h))))))⟩
theorem sort4By_inv {α : Type} (key : α → ℕ) (P : α → α → α → α → Prop)
    (h12 : ∀ a b c d, P a b c d → P b a c d) (h23 : ∀ a b c d, P a b c d → P a c b d)
    (h34 : ∀ a b c d, P a b c d → P a b d c) (q : α × α × α × α)
    (h : P q.1 q.2.1 q.2.2.1 q.2.2.2) :
    P (sort4By key q).1 (sort4By key q).2.1 (sort4By key q).2.2.1 (sort4By key q).2.2.2 := by
  obtain ⟨a, b, c, d⟩ := q
  have hp := gB_perm_all P h12 h23 h34 a b c d h
  simp only [sort4By, cswap, Bool.cond_eq_ite]
  split_ifs <;> simp only at * <;> tauto
theorem sort4By_sorted {α : Type} (key : α → ℕ) (q : α × α × α × α) :
    key (sort4By key q).1 ≤ key (sort4By key q).2.1 ∧
    key (sort4By key q).2.1 ≤ key (sort4By key q).2.2.1 ∧
    key (sort4By key q).2.2.1 ≤ key (sort4By key q).2.2.2 := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [sort4By, cswap, Bool.cond_eq_ite]
  split_ifs <;> simp only [Nat.ble_eq] at * <;> omega
theorem sort4By_map {α : Type} (key : α → ℕ) (q : α × α × α × α) :
    (key (sort4By key q).1, key (sort4By key q).2.1, key (sort4By key q).2.2.1,
        key (sort4By key q).2.2.2) =
      sort4By (fun x => x) (key q.1, key q.2.1, key q.2.2.1, key q.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [sort4By, cswap, Bool.cond_eq_ite]
  split_ifs <;> simp only [Nat.ble_eq] at *
theorem gB_sq_bound (s : ℕ) (hs : s ≤ 17) (h : (2 * ((1 + 2 * s : ℕ) : ℤ) - 35) ^ 2 ≤ 140) :
    6 ≤ s ∧ s ≤ 11 := by
  interval_cases s <;> revert h <;> norm_num
theorem pattern_of_rowsum (s1 s2 s3 s4 : ℕ) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) (h34 : s3 ≤ s4)
    (hb : s4 ≤ 17)
    (h : (2 * ((1 + 2 * s1 : ℕ) : ℤ) - 35) ^ 2 + (2 * ((1 + 2 * s2 : ℕ) : ℤ) - 35) ^ 2 +
        (2 * ((1 + 2 * s3 : ℕ) : ℤ) - 35) ^ 2 + (2 * ((1 + 2 * s4 : ℕ) : ℤ) - 35) ^ 2 = 140) :
    (s1 = 8 ∧ s2 = 9 ∧ s3 = 9 ∧ s4 = 11) ∨ (s1 = 6 ∧ s2 = 8 ∧ s3 = 9 ∧ s4 = 10) ∨
      (s1 = 6 ∧ s2 = 7 ∧ s3 = 7 ∧ s4 = 9) := by
  have q1 := sq_nonneg (2 * ((1 + 2 * s1 : ℕ) : ℤ) - 35)
  have q2 := sq_nonneg (2 * ((1 + 2 * s2 : ℕ) : ℤ) - 35)
  have q3 := sq_nonneg (2 * ((1 + 2 * s3 : ℕ) : ℤ) - 35)
  have q4 := sq_nonneg (2 * ((1 + 2 * s4 : ℕ) : ℤ) - 35)
  have b1 := gB_sq_bound s1 (by omega) (by linarith)
  have b2 := gB_sq_bound s2 (by omega) (by linarith)
  have b3 := gB_sq_bound s3 (by omega) (by linarith)
  have b4 := gB_sq_bound s4 (by omega) (by linarith)
  clear q1 q2 q3 q4
  obtain ⟨l1, u1⟩ := b1
  obtain ⟨l2, u2⟩ := b2
  obtain ⟨l3, u3⟩ := b3
  obtain ⟨l4, u4⟩ := b4
  interval_cases s1 <;> interval_cases s2 <;> interval_cases s3 <;> interval_cases s4 <;>
    revert h <;> norm_num
theorem gB_nid_mod (n0 n1 n2 n3 : ℕ) (h0 : n0 ≤ 2) (h1 : n1 ≤ 5) (h2 : n2 ≤ 5) (h3 : n3 ≤ 5) :
    nid n0 n1 n2 n3 % 1000 = n0 + 3 * (n1 + 6 * (n2 + 6 * n3)) := by
  unfold nid lid; omega
theorem rotid_nid (n0 n1 n2 n3 : ℕ) (h0 : n0 ≤ 2) (h1 : n1 ≤ 5) (h2 : n2 ≤ 5) (h3 : n3 ≤ 5) :
    rotid (nid n0 n1 n2 n3) = nid n0 n2 n3 n1 := by
  unfold rotid
  rw [gB_nid_mod n0 n1 n2 n3 h0 h1 h2 h3]
  congr 1 <;> omega
theorem sv_nid (n0 n1 n2 n3 : ℕ) (h0 : n0 ≤ 2) (h1 : n1 ≤ 5) (h2 : n2 ≤ 5) (h3 : n3 ≤ 5) :
    sv (nid n0 n1 n2 n3) = svL n0 n1 n2 n3 := by
  unfold sv
  rw [gB_nid_mod n0 n1 n2 n3 h0 h1 h2 h3]
  congr 1 <;> omega
theorem mem_labsBy (n0 n1 n2 n3 : ℕ) (h0 : n0 ≤ 2) (h1 : n1 ≤ 5) (h2 : n2 ≤ 5) (h3 : n3 ≤ 5) :
    (nid n0 n1 n2 n3, k7of n0 n1 n2 n3) ∈ labsBy (n0 + n1 + n2 + n3) := by
  unfold labsBy
  refine List.mem_map.2 ⟨(n0, n1, n2, n3), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
  · unfold allLabs
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨n0, by omega, n1, by omega, n2, by omega, n3, by omega, rfl⟩
  · simp
theorem nid_sum_mono (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (ha0 : a0 ≤ 2) (ha1 : a1 ≤ 5) (ha2 : a2 ≤ 5)
    (ha3 : a3 ≤ 5) (hb0 : b0 ≤ 2) (hb1 : b1 ≤ 5) (hb2 : b2 ≤ 5) (hb3 : b3 ≤ 5)
    (h : nid a0 a1 a2 a3 ≤ nid b0 b1 b2 b3) : a0 + a1 + a2 + a3 ≤ b0 + b1 + b2 + b3 := by
  unfold nid lid at h; omega

/-! ### Assembly -/
theorem chk1_all (n0 n1 n2 n3 : ℕ) (h0 : n0 ≤ 2) (h1 : n1 ≤ 5) (h2 : n2 ≤ 5) (h3 : n3 ≤ 5) :
    chk1 n0 n1 n2 n3 = true := by
  have hn3 : n3 ∈ List.range 6 := List.mem_range.mpr (by omega)
  interval_cases n0 <;> interval_cases n1 <;> interval_cases n2
  · exact List.all_eq_true.mp t1_0_0_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_0_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_0_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_0_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_0_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_0_5 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_1_5 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_2_5 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_3_5 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_4_5 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_0 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_1 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_2 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_3 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_4 n3 hn3
  · exact List.all_eq_true.mp t1_0_5_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_0_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_1_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_2_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_3_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_4_5 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_0 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_1 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_2 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_3 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_4 n3 hn3
  · exact List.all_eq_true.mp t1_1_5_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_0_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_1_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_2_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_3_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_4_5 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_0 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_1 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_2 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_3 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_4 n3 hn3
  · exact List.all_eq_true.mp t1_2_5_5 n3 hn3
def cases7_length : cases7.length = 195 := by decide +kernel
theorem case_at (i : ℕ) (hi : i < 195) : caseChk (caseAt i) = true := by
  obtain ⟨k, hk⟩ : ∃ k, k = i / 5 := ⟨_, rfl⟩
  have hk2 : k < 39 := by omega
  interval_cases k
  · exact List.all_eq_true.mp t3_0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_3 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_5 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_6 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_7 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_8 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_9 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_10 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_11 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_12 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_13 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_14 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_15 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_16 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_17 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_18 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_19 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_20 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_21 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_22 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_23 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_24 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_25 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_26 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_27 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_28 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_29 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_30 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_31 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_32 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_33 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_34 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_35 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_36 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_37 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact List.all_eq_true.mp t3_38 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
theorem case_all (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ cases7) : caseChk q = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have h := case_at i (by rw [← cases7_length]; exact hi)
  have e : caseAt i = cases7[i] := by
    unfold caseAt
    exact List.getD_eq_getElem cases7 (0, 0, 0, 0) hi
  rw [← e]; exact h

theorem M7_dvd : M7 ∣ Mm := Nat.dvd_of_mod_eq_zero (by decide +kernel)
theorem M5_dvd : M5 ∣ Mm := Nat.dvd_of_mod_eq_zero (by decide +kernel)
theorem MH1_dvd : MH1 ∣ Mm := Nat.dvd_of_mod_eq_zero (by decide +kernel)
theorem MH2_dvd : MH2 ∣ Mm := Nat.dvd_of_mod_eq_zero (by decide +kernel)
def M7_pos : 0 < M7 := by decide +kernel
def M5_pos : 0 < M5 := by decide +kernel

/-- `Sol` for all powers of the multiplier. -/
def SolAll (f1 f2 f3 f4 : Fin 17 → Bool) : Prop :=
  ∀ k : ℕ, Sol (f1 ∘ tau^[k]) (f2 ∘ tau^[k]) (f3 ∘ tau^[k]) (f4 ∘ tau^[k])

theorem nidF_tau (f : Fin 17 → Bool) : nidF (f ∘ tau) = rotid (nidF f) := by
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds f
  obtain ⟨t0, t1, t2, t3⟩ := lab_tau f
  unfold nidF
  rw [t0, t1, t2, t3, rotid_nid _ _ _ _ b0 b1 b2 b3]

theorem mem_sv_of_ok (f : Fin 17 → Bool) (hok : okEl (keyF f) filt = true) :
    (Yof f % M5, keyF f) ∈ sv (nidF f) := by
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds f
  have hchk := chk1_all _ _ _ _ b0 b1 b2 b3
  unfold chk1 at hchk
  rw [Bool.and_eq_true] at hchk
  have hmask := Nat.eq_of_beq_eq_true hchk.1
  unfold nidF
  rw [sv_nid _ _ _ _ b0 b1 b2 b3]
  unfold svL
  refine List.mem_map.mpr ⟨Yof f, ?_, ?_⟩
  · rw [← hmask]
    refine survOf_maskOf _ _ _ (Yof_mem_bucket f) ?_
    show okEl (keyOf (Yof f) (wtL (lab0 f) (lab1 f) (lab2 f) (lab3 f))) filt = true
    rw [← wtOf_lab]; exact hok
  · show (Yof f % M5, keyOf (Yof f) (wtL (lab0 f) (lab1 f) (lab2 f) (lab3 f))) = (Yof f % M5, keyF f)
    rw [← wtOf_lab]; rfl

theorem key7_of (f : Fin 17 → Bool) :
    keyF f % M7 = k7of (lab0 f) (lab1 f) (lab2 f) (lab3 f) := by
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds f
  have hchk := chk1_all _ _ _ _ b0 b1 b2 b3
  unfold chk1 at hchk
  rw [Bool.and_eq_true] at hchk
  have h := List.all_eq_true.mp hchk.2 (Yof f) (Yof_mem_bucket f)
  have h2 := Nat.eq_of_beq_eq_true h
  rw [← wtOf_lab] at h2
  exact h2

/-- the sum of the label components -/
def sumF (f : Fin 17 → Bool) : ℕ := lab0 f + lab1 f + lab2 f + lab3 f

theorem wtOf_sumF (f : Fin 17 → Bool) : wtOf f = 1 + 2 * sumF f := by
  rw [wtOf_lab]; rfl

theorem sumF_le (f : Fin 17 → Bool) : sumF f ≤ 17 := by
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds f
  unfold sumF; omega

theorem sumF_mono (f g : Fin 17 → Bool) (h : nidF f ≤ nidF g) : sumF f ≤ sumF g := by
  obtain ⟨a0, a1, a2, a3⟩ := lab_bounds f
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds g
  exact nid_sum_mono _ _ _ _ _ _ _ _ a0 a1 a2 a3 b0 b1 b2 b3 h

theorem mem_labs (f : Fin 17 → Bool) :
    (nidF f, k7of (lab0 f) (lab1 f) (lab2 f) (lab3 f)) ∈ labsBy (sumF f) := by
  obtain ⟨b0, b1, b2, b3⟩ := lab_bounds f
  exact mem_labsBy _ _ _ _ b0 b1 b2 b3

/-- final contradiction from a solution whose sorted label quadruple is one of the cases -/
theorem no_sol_in_cases (h1 h2 h3 h4 : Fin 17 → Bool) (hS : Sol h1 h2 h3 h4)
    (hq : (nidF h1, nidF h2, nidF h3, nidF h4) ∈ cases7) : False := by
  have hc := case_all _ hq
  unfold caseChk at hc
  have e1 := mem_sv_of_ok h1 (okEl_of_sol hS)
  have e2 := mem_sv_of_ok h2 (okEl_of_sol (Sol_swap12 hS))
  have e3 := mem_sv_of_ok h3 (okEl_of_sol (Sol_swap12 (Sol_swap23 hS)))
  have e4 := mem_sv_of_ok h4 (okEl_of_sol (Sol_swap12 (Sol_swap23 (Sol_swap34 hS))))
  exact caseOK_sound Mm Tkey M5 MH1 MH2 M5_dvd MH1_dvd MH2_dvd M5_pos (by decide) (by decide)
    _ _ _ _ hc _ _ _ _ e1 e2 e3 e4 hS.1

theorem mem_cases_of_inCases (q : ℕ × ℕ × ℕ × ℕ) (h : inCases q = true) :
    sort4By (fun x => x) q ∈ cases7 := by
  unfold inCases at h
  exact List.contains_iff_mem.mp h

/-- a solution (in any order) whose sorted label quadruple is one of the cases is impossible -/
theorem no_sol_of_inCases (g1 g2 g3 g4 : Fin 17 → Bool) (hS : Sol g1 g2 g3 g4)
    (hin : inCases (nidF g1, nidF g2, nidF g3, nidF g4) = true) : False := by
  have hS' := sort4By_inv nidF Sol (fun _ _ _ _ h => Sol_swap12 h) (fun _ _ _ _ h => Sol_swap23 h)
    (fun _ _ _ _ h => Sol_swap34 h) (g1, g2, g3, g4) hS
  have hm := sort4By_map nidF (g1, g2, g3, g4)
  have hq := mem_cases_of_inCases _ hin
  rw [← hm] at hq
  exact no_sol_in_cases _ _ _ _ hS' hq

theorem stage7 (g1 g2 g3 g4 : Fin 17 → Bool) (hS : Sol g1 g2 g3 g4) :
    (k7of (lab0 g1) (lab1 g1) (lab2 g1) (lab3 g1) + k7of (lab0 g2) (lab1 g2) (lab2 g2) (lab3 g2) +
      k7of (lab0 g3) (lab1 g3) (lab2 g3) (lab3 g3) + k7of (lab0 g4) (lab1 g4) (lab2 g4) (lab3 g4)) % M7 =
      (Nat.mod Tkey M7) % M7 := by
  have h := hS.1
  have h7 : (keyF g1 + keyF g2 + keyF g3 + keyF g4) % M7 = Tkey % M7 := by
    rw [← h, Nat.mod_mod_of_dvd _ M7_dvd]
  rw [← key7_of g1, ← key7_of g2, ← key7_of g3, ← key7_of g4]
  have hm : (keyF g1 % M7 + keyF g2 % M7 + keyF g3 % M7 + keyF g4 % M7) % M7 =
      (keyF g1 + keyF g2 + keyF g3 + keyF g4) % M7 :=
    Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))
      (Nat.mod_modEq _ _)) (Nat.mod_modEq _ _)
  rw [hm, h7]
  exact (Nat.mod_mod _ _).symm

/-- the three label-sum patterns are covered -/
theorem okc_of_sorted (g1 g2 g3 g4 : Fin 17 → Bool) (h0 : Sol g1 g2 g3 g4)
    (o12 : nidF g1 ≤ nidF g2) (o23 : nidF g2 ≤ nidF g3) (o34 : nidF g3 ≤ nidF g4) :
    okc (nidF g1, nidF g2, nidF g3, nidF g4) = true := by
  have hrow := h0.2.1
  rw [wtOf_sumF g1, wtOf_sumF g2, wtOf_sumF g3, wtOf_sumF g4] at hrow
  have hpat := pattern_of_rowsum (sumF g1) (sumF g2) (sumF g3) (sumF g4)
    (sumF_mono _ _ o12) (sumF_mono _ _ o23) (sumF_mono _ _ o34) (sumF_le g4) hrow
  have hst := stage7 g1 g2 g3 g4 h0
  rcases hpat with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact cover4_sound M7 (Nat.mod Tkey M7) M7_pos okc (labsBy 8) (labsBy 9) (labsBy 9) (labsBy 11) t2a
      (nidF g1, k7of (lab0 g1) (lab1 g1) (lab2 g1) (lab3 g1))
      (nidF g2, k7of (lab0 g2) (lab1 g2) (lab2 g2) (lab3 g2))
      (nidF g3, k7of (lab0 g3) (lab1 g3) (lab2 g3) (lab3 g3))
      (nidF g4, k7of (lab0 g4) (lab1 g4) (lab2 g4) (lab3 g4))
      (e1 ▸ mem_labs g1) (e2 ▸ mem_labs g2) (e3 ▸ mem_labs g3) (e4 ▸ mem_labs g4) o12 o23 o34 hst
  · exact cover4_sound M7 (Nat.mod Tkey M7) M7_pos okc (labsBy 6) (labsBy 8) (labsBy 9) (labsBy 10) t2b
      (nidF g1, k7of (lab0 g1) (lab1 g1) (lab2 g1) (lab3 g1))
      (nidF g2, k7of (lab0 g2) (lab1 g2) (lab2 g2) (lab3 g2))
      (nidF g3, k7of (lab0 g3) (lab1 g3) (lab2 g3) (lab3 g3))
      (nidF g4, k7of (lab0 g4) (lab1 g4) (lab2 g4) (lab3 g4))
      (e1 ▸ mem_labs g1) (e2 ▸ mem_labs g2) (e3 ▸ mem_labs g3) (e4 ▸ mem_labs g4) o12 o23 o34 hst
  · exact cover4_sound M7 (Nat.mod Tkey M7) M7_pos okc (labsBy 6) (labsBy 7) (labsBy 7) (labsBy 9) t2c
      (nidF g1, k7of (lab0 g1) (lab1 g1) (lab2 g1) (lab3 g1))
      (nidF g2, k7of (lab0 g2) (lab1 g2) (lab2 g2) (lab3 g2))
      (nidF g3, k7of (lab0 g3) (lab1 g3) (lab2 g3) (lab3 g3))
      (nidF g4, k7of (lab0 g4) (lab1 g4) (lab2 g4) (lab3 g4))
      (e1 ▸ mem_labs g1) (e2 ▸ mem_labs g2) (e3 ▸ mem_labs g3) (e4 ▸ mem_labs g4) o12 o23 o34 hst

theorem core (g1 g2 g3 g4 : Fin 17 → Bool) (hsort : SolAll g1 g2 g3 g4)
    (o12 : nidF g1 ≤ nidF g2) (o23 : nidF g2 ≤ nidF g3) (o34 : nidF g3 ≤ nidF g4) : False := by
  have h0 : Sol g1 g2 g3 g4 := hsort 0
  have hok := okc_of_sorted g1 g2 g3 g4 h0 o12 o23 o34
  unfold okc at hok
  rw [Bool.or_eq_true, Bool.or_eq_true] at hok
  rcases hok with (hin | hin) | hin
  · exact no_sol_of_inCases g1 g2 g3 g4 h0 hin
  · have h1 : Sol (g1 ∘ tau) (g2 ∘ tau) (g3 ∘ tau) (g4 ∘ tau) := hsort 1
    rw [← nidF_tau, ← nidF_tau, ← nidF_tau, ← nidF_tau] at hin
    exact no_sol_of_inCases _ _ _ _ h1 hin
  · have h2 : Sol ((g1 ∘ tau) ∘ tau) ((g2 ∘ tau) ∘ tau) ((g3 ∘ tau) ∘ tau) ((g4 ∘ tau) ∘ tau) :=
      hsort 2
    rw [← nidF_tau g1, ← nidF_tau g2, ← nidF_tau g3, ← nidF_tau g4, ← nidF_tau (g1 ∘ tau),
      ← nidF_tau (g2 ∘ tau), ← nidF_tau (g3 ∘ tau), ← nidF_tau (g4 ∘ tau)] at hin
    exact no_sol_of_inCases _ _ _ _ h2 hin

theorem no_williamson_35 : ¬ HasWilliamson 35 := by
  intro hW
  obtain ⟨f1, f2, f3, f4, hS⟩ := bridge2 hW
  have hAll : SolAll f1 f2 f3 f4 := hS
  have hsort := sort4By_inv nidF SolAll
    (fun _ _ _ _ h k => Sol_swap12 (h k)) (fun _ _ _ _ h k => Sol_swap23 (h k))
    (fun _ _ _ _ h k => Sol_swap34 (h k)) (f1, f2, f3, f4) hAll
  obtain ⟨o12, o23, o34⟩ := sort4By_sorted nidF (f1, f2, f3, f4)
  exact core _ _ _ _ hsort o12 o23 o34

end OMAW

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_williamson_conjecture.main) :=
  fun h => OMAW.no_williamson_35 (h 35 (by norm_num))
