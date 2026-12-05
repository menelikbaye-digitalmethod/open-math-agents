import OMAStatements.S_oeis_a338942
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A338942: Lexicographically earliest sequence of distinct positive terms such that a(n) is present in 3*a(n+1).

Source: https://oeis.org/A338942
Credit: @ddanila

Proof outline:
1. Bound the position and prefix of a decimal occurrence in a small candidate.
2. Certify the finite prefix and the sixteen transitions of a scalable block.
3. Prove that distinct blocks never collide, and never meet the finite prefix.
4. Prove that the explicit model satisfies every greedy minimum condition.
5. Use uniqueness of the greedy sequence to transfer the model's recurrence.

The finite certificates use kernel reduction. Minimality in the infinite tail
is symbolic; the only smaller valid candidates are earlier in the same block.
-/

namespace A338942
open OMA.S_oeis_a338942

-- Decimal occurrence bounds

lemma width_unique {a d e : ℕ} (hd : 10^d ≤ a) (hd' : a < 10^(d+1))
    (he : 10^e ≤ a) (he' : a < 10^(e+1)) : d = e := by
  have h₁ : d < e+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    omega
  have h₂ : e < d+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    omega
  omega

lemma contains_bound {a b d h : ℕ} (hd : 10^d ≤ a) (hd' : a < 10^(d+1))
    (hb : b < a*10^h) (hc : Contains a b) :
    ∃ p s r : ℕ, p < 10^h ∧ s < h ∧ r < 10^s ∧
      b = (p*10^(d+1)+a)*10^s+r := by
  obtain ⟨e,p,s,r,he,he',hr,hb'⟩ := hc
  have heq := width_unique hd hd' he he'
  subst e
  have ha : 0 < a := lt_of_lt_of_le (pow_pos (by decide) _) hd
  have hs : s < h := by
    by_contra hh
    have hp : 10^h ≤ 10^s := Nat.pow_le_pow_right (by decide) (by omega)
    have : a*10^h ≤ (p*10^(d+1)+a)*10^s+r := by
      calc
        a*10^h ≤ a*10^s := Nat.mul_le_mul_left a hp
        _ ≤ (p*10^(d+1)+a)*10^s := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    omega
  have ht : 1 ≤ 10^s := Nat.one_le_pow s 10 (by decide)
  have hp : p < 10^h := by
    by_contra hh
    have : a*10^h ≤ (p*10^(d+1)+a)*10^s+r := by
      calc
        a*10^h ≤ 10^(d+1)*p := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ p*10^(d+1)+a := by rw [Nat.mul_comm]; omega
        _ ≤ (p*10^(d+1)+a)*10^s := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    omega
  exact ⟨p,s,r,hp,hs,hr,hb'⟩

-- Finite prefix and periodic block

/-- OEIS terms 1–206; the last entry begins the scalable block. -/
def initial : List ℕ := [1, 4, 8, 6, 2, 7, 9, 3, 10, 34, 78, 26, 42, 14, 38, 46, 82, 94, 98, 66, 22, 74, 58, 86, 62, 54, 18, 60, 20, 40, 80, 160, 534, 178, 594, 198, 660, 220, 734, 578, 526, 842, 614, 538, 846, 282, 940, 980, 1660, 5534, 5178, 1726, 5754, 1918, 6394, 8798, 6266, 5422, 8474, 6158, 5386, 8462, 6154, 8718, 2906, 4302, 1434, 478, 826, 942, 314, 438, 146, 382, 794, 598, 866, 622, 874, 958, 986, 662, 554, 518, 506, 502, 834, 278, 426, 142, 474, 158, 386, 462, 154, 514, 838, 946, 982, 994, 998, 666, 222, 740, 580, 860, 620, 540, 180, 600, 200, 400, 800, 1600, 5334, 1778, 3926, 4642, 8214, 2738, 4246, 8082, 2694, 898, 966, 322, 774, 258, 861, 287, 429, 143, 381, 127, 424, 808, 936, 312, 104, 347, 449, 483, 161, 387, 129, 43, 81, 27, 90, 30, 100, 334, 778, 926, 642, 214, 714, 238, 746, 582, 194, 398, 466, 822, 274, 758, 586, 862, 954, 318, 106, 354, 118, 394, 798, 266, 422, 1407, 469, 823, 941, 647, 549, 183, 61, 87, 29, 97, 99, 33, 11, 37, 79, 93, 31, 77, 59, 53, 51, 17, 39, 13, 44, 48, 16, 55]
/-- Sixteen terms at OEIS indices 206–221. -/
def seed (r : ℕ) : ℕ := ([55, 85, 95, 65, 155, 385, 795, 265, 755, 585, 195, 650, 550, 850, 950, 1650])[r]?.getD 0

/-- One less than the decimal length of a block seed. -/
def baseExp (r : ℕ) : ℕ := if r < 4 then 1 else if r = 15 then 3 else 2

/-- Next seed; crossing a block boundary multiplies the first seed by 100. -/
def nextSeed (r : ℕ) : ℕ := if r = 15 then 5500 else seed (r+1)

/-- Candidate sequence, to be proved greedy independently of its recurrence. -/
def model (n : ℕ) : ℕ :=
  if n < 205 then initial[n]?.getD 0
  else seed ((n-205)%16) * 100^((n-205)/16)

lemma seed_bounds (r : ℕ) (hr : r < 16) :
    55 ≤ seed r ∧ seed r ≤ 1650 ∧
    10^(baseExp r) ≤ seed r ∧ seed r < 10^(baseExp r+1) ∧
    0 < nextSeed r ∧ 3*nextSeed r ≤ 10*seed r := by
  interval_cases r <;> decide

lemma seed_occurs (r : ℕ) (hr : r < 16) :
    ∃ p s : ℕ, 3*nextSeed r = (p*10^(baseExp r+1)+seed r)*10^s := by
  interval_cases r
  · exact ⟨2, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨4, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨4, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩

set_option maxRecDepth 100000 in
lemma seed_blockers : ∀ (r : Fin 16) (p : Fin 10),
    (p.val*10^(baseExp r.val+1)+seed r.val)%3 = 0 →
    (p.val*10^(baseExp r.val+1)+seed r.val)/3 < nextSeed r.val →
    ∃ j : Fin 16, j.val ≤ r.val ∧
      (p.val*10^(baseExp r.val+1)+seed r.val)/3 = seed j.val := by
  decide +kernel

lemma decimal_scale (d k : ℕ) : 10^(d+2*k) = 10^d*100^k := by
  rw [pow_add, pow_mul]
  norm_num

lemma scaled_width (r k : ℕ) (hr : r < 16) :
    10^(baseExp r+2*k) ≤ seed r*100^k ∧
    seed r*100^k < 10^(baseExp r+2*k+1) := by
  rw [decimal_scale, show baseExp r+2*k+1 = (baseExp r+1)+2*k by omega,
    decimal_scale]
  exact ⟨Nat.mul_le_mul_right _ (seed_bounds r hr).2.2.1,
    Nat.mul_lt_mul_of_pos_right (seed_bounds r hr).2.2.2.1 (pow_pos (by decide) _)⟩

lemma scaled_occurs (r k : ℕ) (hr : r < 16) :
    Contains (seed r*100^k) (3*(nextSeed r*100^k)) := by
  obtain ⟨p,s,h⟩ := seed_occurs r hr
  refine ⟨baseExp r+2*k,p,s,0,(scaled_width r k hr).1,
    (scaled_width r k hr).2,pow_pos (by decide) _,?_⟩
  rw [show baseExp r+2*k+1 = (baseExp r+1)+2*k by omega,decimal_scale]
  calc
    3*(nextSeed r*100^k) = (3*nextSeed r)*100^k := by ring
    _ = _ := by rw [h]; ring
-- Infinite-tail minimality

lemma scaled_blockers (r k b : ℕ) (hr : r < 16)
    (hb : b < nextSeed r*100^k)
    (hc : Contains (seed r*100^k) (3*b)) :
    ∃ j ≤ r, b = seed j*100^k := by
  have hbound : 3*b < seed r*100^k*10^1 := by
    have h := Nat.mul_le_mul_right (100^k) (seed_bounds r hr).2.2.2.2.2
    norm_num only [pow_one]
    calc
      3*b < 3*(nextSeed r*100^k) := Nat.mul_lt_mul_of_pos_left hb (by decide)
      _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  obtain ⟨p,s,t,hp,hs,ht,he⟩ := contains_bound
    (scaled_width r k hr).1 (scaled_width r k hr).2 hbound hc
  have hs0 : s = 0 := by omega
  subst s
  have ht0 : t = 0 := by norm_num at ht; omega
  subst t
  rw [show baseExp r+2*k+1 = (baseExp r+1)+2*k by omega, decimal_scale] at he
  simp only [pow_zero,mul_one,add_zero] at he
  have he' : 3*b = (p*10^(baseExp r+1)+seed r)*100^k := by
    rw [he]; ring
  have hm : 100^k % 3 = 1 := by simp [Nat.pow_mod]
  have hd : (p*10^(baseExp r+1)+seed r)%3 = 0 := by
    have h := congrArg (fun x : ℕ => x%3) he'
    simpa [Nat.mul_mod,hm] using h.symm
  let c := (p*10^(baseExp r+1)+seed r)/3
  have hc3 : p*10^(baseExp r+1)+seed r = 3*c := by omega
  have he3 : 3*b = 3*(c*100^k) := by rw [he',hc3]; ring
  have hbe : b = c*100^k := by omega
  have hlt : c < nextSeed r := (Nat.mul_lt_mul_right (pow_pos (by decide : 0 < (100 : ℕ)) k)).mp (by omega)
  obtain ⟨j,hjr,hj⟩ := seed_blockers ⟨r,hr⟩ ⟨p,by norm_num at hp; exact hp⟩ hd hlt
  exact ⟨j.val,hjr,by rw [hbe]; change ((p*10^(baseExp r+1)+seed r)/3)*100^k = _; rw [hj]⟩
-- Finite-prefix certificates

-- The first term of the periodic block is included as the final certificate value.
def initialExp (n : ℕ) : ℕ :=
  if initial[n]?.getD 0 < 10 then 0 else
  if initial[n]?.getD 0 < 100 then 1 else
  if initial[n]?.getD 0 < 1000 then 2 else 3

set_option maxRecDepth 100000 in
lemma initial_bounds : ∀ n : Fin 205,
    0 < initial[n.val+1]?.getD 0 ∧
    10^(initialExp n.val) ≤ initial[n.val]?.getD 0 ∧
    initial[n.val]?.getD 0 < 10^(initialExp n.val+1) ∧
    3*(initial[n.val+1]?.getD 0) < (initial[n.val]?.getD 0)*100 ∧
    ∃ p : Fin 100, ∃ s : Fin 2, ∃ t : Fin 10,
      t.val < 10^s.val ∧
      3*(initial[n.val+1]?.getD 0) =
        (p.val*10^(initialExp n.val+1)+initial[n.val]?.getD 0)*10^s.val+t.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma initial_minimal : ∀ n : Fin 205,
    ∀ p : Fin (3*(initial[n.val+1]?.getD 0)/10^(initialExp n.val+1)+1),
    ∀ s : Fin 2, ∀ t : Fin (10^s.val),
    let z := (p.val*10^(initialExp n.val+1)+initial[n.val]?.getD 0)*10^s.val+t.val
    z%3 = 0 → z/3 < initial[n.val+1]?.getD 0 →
    ∃ j : Fin 206, j.val ≤ n.val ∧ z/3 = initial[j.val]?.getD 0 := by
  decide +kernel
-- Distinctness and separation of scales

lemma model_initial (n : ℕ) (hn : n ≤ 205) : model n = initial[n]?.getD 0 := by
  by_cases h : n < 205
  · simp only [model,if_pos h]
  · have : n = 205 := by omega
    subst n
    decide

lemma model_tail (k r : ℕ) (hr : r < 16) :
    model (205+16*k+r) = seed r*100^k := by
  have h : ¬205+16*k+r < 205 := by omega
  simp only [model,if_neg h]
  rw [show (205+16*k+r-205)%16 = r by omega,
    show (205+16*k+r-205)/16 = k by omega]

lemma model_next (k r : ℕ) (hr : r < 16) :
    model (205+16*k+r+1) = nextSeed r*100^k := by
  by_cases h : r = 15
  · subst r
    rw [show 205+16*k+15+1 = 205+16*(k+1)+0 by omega,model_tail _ _ (by decide)]
    norm_num [seed,nextSeed,pow_succ]
    ring
  · rw [show 205+16*k+r+1 = 205+16*k+(r+1) by omega,model_tail _ _ (by omega)]
    simp only [nextSeed,if_neg h]

set_option maxRecDepth 100000 in
lemma initial_distinct : ∀ i j : Fin 205,
    initial[i.val]?.getD 0 = initial[j.val]?.getD 0 → i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma initial_range : ∀ i : Fin 205,
    0 < initial[i.val]?.getD 0 ∧ initial[i.val]?.getD 0 ≤ 8798 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma initial_disjoint_small : ∀ i : Fin 205, ∀ r : Fin 16, ∀ k : Fin 2,
    initial[i.val]?.getD 0 ≠ seed r.val*100^k.val := by
  decide +kernel

lemma initial_disjoint (i r k : ℕ) (hi : i < 205) (hr : r < 16) :
    initial[i]?.getD 0 ≠ seed r*100^k := by
  by_cases hk : k < 2
  · exact initial_disjoint_small ⟨i,hi⟩ ⟨r,hr⟩ ⟨k,hk⟩
  · have hp : 10000 ≤ 100^k := by
      exact Nat.pow_le_pow_right (by decide : 0 < 100) (by omega : 2 ≤ k)
    have hh := (initial_range ⟨i,hi⟩).2
    have hs := (seed_bounds r hr).1
    dsimp only at hh
    intro he
    nlinarith

set_option maxRecDepth 100000 in
lemma seed_injective : ∀ r s : Fin 16, seed r.val = seed s.val → r = s := by
  decide +kernel

lemma tail_order (r s k l : ℕ) (hr : r < 16) (hs : s < 16) (hkl : k < l) :
    seed r*100^k < seed s*100^l := by
  have hp : 100^k*100 ≤ 100^l := by
    simpa only [pow_succ] using
      (Nat.pow_le_pow_right (by decide : 0 < 100) (by omega : k+1 ≤ l))
  have hpos : 0 < 100^k := pow_pos (by decide) _
  calc
    seed r*100^k ≤ 1650*100^k := Nat.mul_le_mul_right _ (seed_bounds r hr).2.1
    _ < 55*(100^k*100) := by omega
    _ ≤ 55*100^l := Nat.mul_le_mul_left _ hp
    _ ≤ seed s*100^l := Nat.mul_le_mul_right _ (seed_bounds s hs).1

lemma tail_injective (r s k l : ℕ) (hr : r < 16) (hs : s < 16)
    (he : seed r*100^k = seed s*100^l) : k = l ∧ r = s := by
  have hkl : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have := tail_order r s k l hr hs h; omega
    · exact h
    · have := tail_order s r l k hs hr h; omega
  subst l
  have hrs : seed r = seed s := (Nat.mul_right_cancel (pow_pos (by decide) k) he)
  have hf := seed_injective ⟨r,hr⟩ ⟨s,hs⟩ hrs
  exact ⟨rfl,congrArg Fin.val hf⟩

lemma model_injective : Function.Injective model := by
  intro i j he
  by_cases hi : i < 205 <;> by_cases hj : j < 205
  · rw [model_initial i (by omega),model_initial j (by omega)] at he
    exact congrArg Fin.val (initial_distinct ⟨i,hi⟩ ⟨j,hj⟩ he)
  · rw [model_initial i (by omega)] at he
    have heq : j = 205+16*((j-205)/16)+(j-205)%16 := by omega
    rw [heq,model_tail _ _ (Nat.mod_lt _ (by decide))] at he
    exact False.elim (initial_disjoint i _ _ hi (Nat.mod_lt _ (by decide)) he)
  · rw [model_initial j (by omega)] at he
    have heq : i = 205+16*((i-205)/16)+(i-205)%16 := by omega
    rw [heq,model_tail _ _ (Nat.mod_lt _ (by decide))] at he
    exact False.elim (initial_disjoint j _ _ hj (Nat.mod_lt _ (by decide)) he.symm)
  · have hiq : i = 205+16*((i-205)/16)+(i-205)%16 := by omega
    have hjq : j = 205+16*((j-205)/16)+(j-205)%16 := by omega
    rw [hiq,hjq,model_tail _ _ (Nat.mod_lt _ (by decide)),
      model_tail _ _ (Nat.mod_lt _ (by decide))] at he
    obtain ⟨h₁,h₂⟩ := tail_injective _ _ _ _ (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) he
    omega
-- Assemble the greedy rule and identify its unique sequence

lemma initial_occurs (n : ℕ) (hn : n < 205) :
    Contains (initial[n]?.getD 0) (3*(initial[n+1]?.getD 0)) := by
  obtain ⟨_,hd,hd',_,p,s,t,ht,he⟩ := initial_bounds ⟨n,hn⟩
  exact ⟨initialExp n,p.val,s.val,t.val,hd,hd',ht,he⟩

lemma initial_blockers (n b : ℕ) (hn : n < 205)
    (hb : b < initial[n+1]?.getD 0)
    (hc : Contains (initial[n]?.getD 0) (3*b)) :
    ∃ j ≤ n, b = initial[j]?.getD 0 := by
  have h := initial_bounds ⟨n,hn⟩
  dsimp only at h
  have hbound : 3*b < (initial[n]?.getD 0)*10^2 := by
    have := h.2.2.2.1
    norm_num only [Nat.reducePow]
    omega
  obtain ⟨p,s,t,hp,hs,ht,he⟩ := contains_bound h.2.1 h.2.2.1 hbound hc
  have hpbound : p < 3*(initial[n+1]?.getD 0)/10^(initialExp n+1)+1 := by
    have hple : p*10^(initialExp n+1) ≤ 3*b := by
      calc
        p*10^(initialExp n+1) ≤ p*10^(initialExp n+1)+initial[n]?.getD 0 := Nat.le_add_right _ _
        _ ≤ (p*10^(initialExp n+1)+initial[n]?.getD 0)*10^s :=
          Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
        _ ≤ 3*b := by omega
    have hh := (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (10 : ℕ)) (initialExp n+1))).mpr hple
    have hh' := Nat.div_le_div_right (c := 10^(initialExp n+1)) (by omega : 3*b ≤ 3*(initial[n+1]?.getD 0))
    omega
  have hemod : ((p*10^(initialExp n+1)+initial[n]?.getD 0)*10^s+t)%3 = 0 := by
    rw [← he]; omega
  have hediv : ((p*10^(initialExp n+1)+initial[n]?.getD 0)*10^s+t)/3 = b := by
    rw [← he]; omega
  obtain ⟨j,hj,hje⟩ := initial_minimal ⟨n,hn⟩ ⟨p,hpbound⟩
    ⟨s,hs⟩ ⟨t,ht⟩ hemod (by dsimp only; rw [hediv]; exact hb)
  exact ⟨j.val,hj,by simpa only [hediv] using hje⟩

lemma model_positive (n : ℕ) : 0 < model n := by
  by_cases hn : n < 205
  · rw [model_initial n (by omega)]
    exact (initial_range ⟨n,hn⟩).1
  · have he : n = 205+16*((n-205)/16)+(n-205)%16 := by omega
    rw [he,model_tail _ _ (Nat.mod_lt _ (by decide))]
    exact Nat.mul_pos (by have := (seed_bounds ((n-205)%16) (Nat.mod_lt _ (by decide))).1; omega)
      (pow_pos (by decide) _)

lemma model_occurs (n : ℕ) : Contains (model n) (3*model (n+1)) := by
  by_cases hn : n < 205
  · rw [model_initial n (by omega),model_initial (n+1) (by omega)]
    exact initial_occurs n hn
  · have he : n = 205+16*((n-205)/16)+(n-205)%16 := by omega
    rw [he]
    rw [model_tail _ _ (Nat.mod_lt _ (by decide)),
      model_next _ _ (Nat.mod_lt _ (by decide))]
    exact scaled_occurs _ _ (Nat.mod_lt _ (by decide))

lemma model_blockers (n b : ℕ) (hb : b < model (n+1))
    (hc : Contains (model n) (3*b)) : ∃ j ≤ n, b = model j := by
  by_cases hn : n < 205
  · rw [model_initial n (by omega)] at hc
    rw [model_initial (n+1) (by omega)] at hb
    obtain ⟨j,hj,he⟩ := initial_blockers n b hn hb hc
    exact ⟨j,hj,by rw [model_initial j (by omega)]; exact he⟩
  · let k := (n-205)/16
    let r := (n-205)%16
    have hr : r < 16 := Nat.mod_lt _ (by decide)
    have he : n = 205+16*k+r := by dsimp [k,r]; omega
    rw [he,model_tail k r hr] at hc
    rw [he,model_next k r hr] at hb
    obtain ⟨j,hj,hbe⟩ := scaled_blockers r k b hr hb hc
    refine ⟨205+16*k+j,by omega,?_⟩
    rw [model_tail k j (by omega)]
    exact hbe

lemma model_sequence : IsSequence model := by
  refine ⟨by decide,fun n => ⟨model_positive _,?_,model_occurs n,?_⟩⟩
  · intro j hj he
    have := model_injective he
    omega
  · intro b _ hc hf
    by_contra hh
    obtain ⟨j,hj,he⟩ := model_blockers n b (by omega) hc
    exact hf j hj he

lemma unique_sequence {a : ℕ → ℕ} (ha : IsSequence a) : a = model := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ha.1.trans model_sequence.1.symm
    | succ n =>
      have han := ha.2 n
      have hmn := model_sequence.2 n
      apply Nat.le_antisymm
      · apply han.2.2.2 _ hmn.1
        · rw [ih n (by omega)]; exact hmn.2.2.1
        · intro j hj
          rw [ih j (by omega)]
          exact hmn.2.1 j hj
      · apply hmn.2.2.2 _ han.1
        · rw [← ih n (by omega)]; exact han.2.2.1
        · intro j hj
          rw [← ih j (by omega)]
          exact han.2.1 j hj

lemma model_recurrence (n : ℕ) (hn : 221 ≤ n) : model n = 100*model (n-16) := by
  have hn' : ¬ n < 205 := by omega
  have hn'' : ¬ n-16 < 205 := by omega
  simp only [model,if_neg hn',if_neg hn'']
  have hmod : (n-205)%16 = (n-16-205)%16 := by omega
  have hdiv : (n-205)/16 = (n-16-205)/16+1 := by omega
  rw [hmod,hdiv,pow_succ]
  ring

end A338942

theorem OMA.solution : type_of% @OMA.S_oeis_a338942.main := by
  refine ⟨⟨A338942.model,A338942.model_sequence⟩,?_⟩
  intro a ha n hn
  rw [A338942.unique_sequence ha]
  exact A338942.model_recurrence n hn
