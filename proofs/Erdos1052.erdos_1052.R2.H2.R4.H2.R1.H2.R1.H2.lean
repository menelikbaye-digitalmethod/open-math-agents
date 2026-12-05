import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1
import Mathlib

/-!
# The higher Fermat-base tower for Erdős 1052

This proves H2 of drdedge's merged reduction #72007 (multiplicative
expansion and marked-character tests). The forest bounds, characters and
geometric packing argument are adapted from the owner's locally checked H1
proof for the height-zero sibling and the earlier fixed-core chain bound.
Katsurado's #73711 uses a related sum over prime terminal exponents in
a different dyadic branch.

For a = 2^k the exponent m = a*p^i can be even. Euler's theorem modulo
a*p+1 makes m+1 composite on an unbounded progression of i. On those
layers the H1 packing bound applies again. Between those layers the
expansion ratio is nondecreasing by multiplicativity.
-/

namespace TowerExpansion



abbrev Info := ℕ × Multiset ℕ

/-- Expand an odd prime through (q+1)/2 and one factor of two. Record a new terminal exponent exactly when the child contains only twos. -/
def step (q : ℕ) (prev : ∀ r, r < q → Info) : Info :=
  if h : 3 ≤ q then
    let child : Info := ((((q+1)/2).primeFactorsList.attach).map fun r =>
      prev r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega)).sum
    (child.1 + 1, if child.2 = 0 then {child.1 + 1} else child.2)
  else (1, 0)

def label : ℕ → Info := Nat.lt_wfRel.wf.fix step

def info (n : ℕ) : Info := (n.primeFactorsList.map label).sum

theorem info_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    info (a*b) = info a + info b := by
  unfold info
  rw [((Nat.perm_primeFactorsList_mul ha hb).map label).sum_eq]
  simp

@[simp] theorem info_one : info 1 = 0 := by simp [info]

theorem info_prime {q : ℕ} (hq : q.Prime) : info q = label q := by
  simp [info, Nat.primeFactorsList_prime hq]

@[simp] theorem info_two : info 2 = (1,0) := by
  rw [info_prime Nat.prime_two]
  unfold label
  rw [WellFounded.fix_eq]
  rfl

theorem info_odd {q : ℕ} (hq : q.Prime) (h : 3 ≤ q) :
    info q = ((info ((q+1)/2)).1+1,
      if (info ((q+1)/2)).2 = 0 then {(info ((q+1)/2)).1+1} else (info ((q+1)/2)).2) := by
  rw [info_prime hq]
  conv_lhs => unfold label; rw [WellFounded.fix_eq]
  simp only [step, dif_pos h, List.attach_map_val]
  rfl

def mass (n : ℕ) : ℕ := 2 ^ (info n).1

@[simp] theorem mass_one : mass 1 = 1 := by simp [mass]
@[simp] theorem mass_two : mass 2 = 2 := by simp [mass]
theorem mass_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass (a*b) = mass a * mass b := by simp [mass,info_mul ha hb,pow_add]
theorem mass_pos (n : ℕ) : 0 < mass n := by simp [mass]

def deficit (n : ℕ) : ℚ := 1 - (n : ℚ)/(mass n : ℚ)
def cost (k : ℕ) : ℚ := 2 / ((2:ℚ)^k - 2)
def budget (s : Multiset ℕ) : ℚ := (s.map cost).sum

/-- The lower bound detects each terminal. The upper bound reserves a reciprocal at the root to pay for the next expansion. -/
structure Bounds (n : ℕ) : Prop where
  le_mass : n ≤ mass n
  empty : (info n).2 = 0 → n = mass n
  prime : ∀ k ∈ (info n).2, k.Prime
  lower : ∀ k ∈ (info n).2, 1/(2:ℚ)^k ≤ deficit n
  upper : (info n).2 ≠ 0 → deficit n + 1/((n:ℚ)-1) ≤ budget (info n).2



theorem deficit_nonneg {n : ℕ} (hn : n ≤ mass n) : 0 ≤ deficit n := by
  have hm : (0:ℚ) < mass n := by exact_mod_cast mass_pos n
  simp only [deficit, sub_nonneg]
  exact (div_le_one hm).2 (by exact_mod_cast hn)

theorem deficit_mul_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    deficit (a*b) = deficit a + (a:ℚ)/mass a * deficit b := by
  simp [deficit,mass_mul ha hb, Nat.cast_mul, div_eq_mul_inv]
  ring

theorem deficit_left {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≤ mass b) :
    deficit a ≤ deficit (a*b) := by
  rw [deficit_mul_eq ha hb]
  have := deficit_nonneg h
  apply le_add_of_nonneg_right
  positivity

theorem bounds_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (A : Bounds a) (B : Bounds b) :
    Bounds (a*b) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hi := info_mul ha0 hb0
  have hm := mass_mul ha0 hb0
  have hbgt (n : ℕ) (H : Bounds n) : deficit n ≤ budget (info n).2 := by
    by_cases he : (info n).2 = 0
    · have hn := H.empty he
      have : (mass n : ℚ) ≠ 0 := by exact_mod_cast (mass_pos n).ne'
      simp only [he,budget,Multiset.map_zero,Multiset.sum_zero,deficit]
      nth_rw 1 [hn]
      simp [this]
    · have := H.upper he
      have h1 : 1 ≤ n := by
        by_contra! hh
        have : n = 0 := by omega
        simp [this,info] at he
      have h1' : (1:ℚ) ≤ n := by exact_mod_cast h1
      have : 0 ≤ 1/((n:ℚ)-1) := by positivity
      linarith
  have hD : deficit (a*b) ≤ deficit a + deficit b := by
    rw [deficit_mul_eq ha0 hb0]
    have hv := deficit_nonneg A.le_mass
    have hw := deficit_nonneg B.le_mass
    unfold deficit at hv
    nlinarith [mul_nonneg hv hw]
  refine ⟨by rw [hm]; exact Nat.mul_le_mul A.le_mass B.le_mass, ?_, ?_, ?_, ?_⟩
  · simp only [hi, Prod.snd_add, add_eq_zero, hm]
    rintro ⟨h₁,h₂⟩
    rw [← A.empty h₁, ← B.empty h₂]
  · simp only [hi, Prod.snd_add, Multiset.mem_add]
    exact fun k h => h.elim (A.prime k) (B.prime k)
  · simp only [hi, Prod.snd_add, Multiset.mem_add]
    intro k h
    rcases h with h|h
    · exact (A.lower k h).trans (deficit_left ha0 hb0 B.le_mass)
    · rw [Nat.mul_comm]
      exact (B.lower k h).trans (deficit_left hb0 ha0 A.le_mass)
  · simp only [hi, Prod.snd_add]
    intro h
    have hsum : budget ((info a).2 + (info b).2) = budget (info a).2 + budget (info b).2 := by
      simp [budget]
    rw [hsum]
    have hden (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
        1/((x:ℚ)*y-1) ≤ 1/((x:ℚ)-1) := by
      have hx' : (2:ℚ) ≤ x := by exact_mod_cast hx
      have hy' : (2:ℚ) ≤ y := by exact_mod_cast hy
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith [mul_nonneg (show (0:ℚ) ≤ x by positivity) (show (0:ℚ) ≤ y-1 by linarith)]
    push_cast
    by_cases he : (info a).2 = 0
    · have := B.upper (fun hh => h (by simp [he,hh]))
      have := hbgt a A
      have := hden b a hb ha
      rw [mul_comm (b:ℚ)] at this
      linarith
    · have := A.upper he
      have := hbgt b B
      have := hden a b ha hb
      linarith

theorem bounds_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (A : Bounds ((q+1)/2)) : Bounds q := by
  let a := (q+1)/2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hqa : q+1 = 2*a := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
    dsimp [a]; omega
  have hi := info_odd hq hq3
  change info q = ((info a).1+1, if (info a).2 = 0 then {(info a).1+1} else (info a).2) at hi
  have hm : mass q = 2*mass a := by simp [mass,hi,pow_succ,mul_comm]
  have haM : a ≤ mass a := A.le_mass
  have hle : q ≤ mass q := by omega
  have hp : (0:ℚ) < mass a := by exact_mod_cast mass_pos a
  have hqa' : (q:ℚ)+1 = 2*a := by exact_mod_cast hqa
  have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hd : deficit q = deficit a + 1/(2*(mass a:ℚ)) := by
    simp only [deficit,hm,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    nlinarith
  by_cases he : (info a).2 = 0
  · let k := (info a).1+1
    have hleaves : (info q).2 = {k} := by simp [hi,he,k]
    have hap : a = mass a := A.empty he
    have hmq : mass q = q+1 := by omega
    have hpow : 2^k = q+1 := by simpa [mass,hi,k] using hmq
    have hpow' : (2:ℚ)^k = (q:ℚ)+1 := by exact_mod_cast hpow
    have hq' : (3:ℚ) ≤ q := by exact_mod_cast hq3
    have hpk : k.Prime := Nat.Prime.of_mersenne (by simpa [mersenne,hpow] using hq)
    have hd' : deficit q = 1/((q:ℚ)+1) := by
      simp only [deficit,hmq,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    refine ⟨hle, by simp [hleaves], ?_, ?_, ?_⟩
    · simpa [hleaves] using hpk
    · simp [hleaves,hpow',hd']
    · intro _
      simp only [hleaves,budget,Multiset.map_singleton,Multiset.sum_singleton,cost,hpow',hd']
      have h₁ : 0 < (q:ℚ)-1 := by linarith
      have h₂ : 0 < (q:ℚ)+1 := by linarith
      have h₃ : (q:ℚ)+1-2 = q-1 := by ring
      rw [h₃]
      have := one_div_le_one_div_of_le h₁ (show (q:ℚ)-1 ≤ q+1 by linarith)
      simp only [div_eq_mul_inv] at *
      linarith
  · have hleaves : (info q).2 = (info a).2 := by simp [hi,he]
    refine ⟨hle, by simp [hleaves,he], by simpa [hleaves] using A.prime, ?_, ?_⟩
    · intro k hk
      have hlow := A.lower k (hleaves ▸ hk)
      rw [hd]
      linarith [show (0:ℚ) ≤ 1/(2*(mass a:ℚ)) by positivity]
    · intro _
      rw [hd,hleaves]
      have hbudget := A.upper he
      have ham' : (a:ℚ) ≤ mass a := by exact_mod_cast haM
      have hden : (q:ℚ)-1 = 2*((a:ℚ)-1) := by linarith
      have hfrac : 1/(2*(mass a:ℚ)) ≤ 1/(2*((a:ℚ)-1)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [hden]
      have hsum : 1/(2*((a:ℚ)-1)) + 1/(2*((a:ℚ)-1)) = 1/((a:ℚ)-1) := by field_simp; ring
      linarith

theorem bounds (n : ℕ) (h : 0 < n) : Bounds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; constructor <;> simp [deficit,budget]
    have h2 : 2 ≤ n := by omega
    by_cases hp : n.Prime
    · by_cases ht : n = 2
      · subst n; constructor <;> simp [deficit,budget]
      · apply bounds_prime hp (by omega)
        apply ih <;> omega
    · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq h2).1 hp
      subst n
      have ha2 : 2 ≤ a := by by_contra! hh; interval_cases a <;> simp_all
      have hb2 : 2 ≤ b := by by_contra! hh; interval_cases b <;> simp_all
      apply bounds_mul ha2 hb2
      · apply ih _ (by nlinarith) (by omega)
      · apply ih _ (by nlinarith) (by omega)



theorem cost_le {k : ℕ} (hk : 4 ≤ k) : cost k ≤ (5:ℚ)/(2*2^k) := by
  have h : (16:ℚ) ≤ 2^k := (show (2:ℚ)^4 ≤ 2^k from pow_le_pow_right₀ (by norm_num) hk)
  unfold cost
  apply (div_le_div_iff₀ (by linarith) (by positivity)).2
  linarith

/-- Removing the least odd exponent advances the next admissible index by two. The remaining upper bound is a geometric series of ratio one quarter. -/
theorem finite_budget (s : Finset ℕ) : ∀ u : ℕ, 4 ≤ u →
    (∀ k ∈ s, u ≤ k ∧ Odd k) →
    ∑ k ∈ s, cost k ≤ (10:ℚ)/(3*2^u) := by
  induction s using Finset.induction_on_min with
  | empty => intro u hu _; simp; positivity
  | insert k s hmin ih =>
    intro u hu hall
    obtain ⟨huk,hodd⟩ := hall k (by simp)
    have hki : k ∉ s := fun h => (lt_irrefl k) (hmin k h)
    have hs := ih (k+2) (by omega) (by
      intro j hj
      obtain ⟨_,ho⟩ := hall j (Finset.mem_insert_of_mem hj)
      refine ⟨?_,ho⟩
      have := hmin j hj
      obtain ⟨i,hi⟩ := hodd
      obtain ⟨b,hb⟩ := ho
      omega)
    rw [Finset.sum_insert hki]
    refine (add_le_add (cost_le (by omega : 4 ≤ k)) hs).trans ?_
    have hpow : (2:ℚ)^u ≤ 2^k := pow_le_pow_right₀ (by norm_num) huk
    rw [pow_add]
    calc (5:ℚ)/(2*2^k) + 10/(3*(2^k*2^2)) = 10/(3*2^k) := by ring
         _ ≤ 10/(3*2^u) := by gcongr

theorem packed {s : Multiset ℕ} (hn : s.Nodup) {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ k ∈ s, m+2 ≤ k ∧ Odd k) :
    budget s ≤ (5:ℚ)/(6*2^m) := by
  let t : Finset ℕ := ⟨s,hn⟩
  have H := finite_budget t (m+2) (by omega) (by simpa [t] using h)
  change budget s ≤ _
  have he : budget s = ∑ k ∈ t, cost k := rfl
  rw [he]
  refine H.trans_eq ?_
  rw [pow_add]
  ring



def extendPos (w : ℕ → ℕ) (h1 : w 1 = 1)
    (hm : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → w (a*b) = w a*w b) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else w n
  map_one' := by simp [h1]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha,hb,hm ha hb]

def expand : ℕ →* ℕ := extendPos mass mass_one (fun ha hb => mass_mul ha hb)
theorem expand_eq {n : ℕ} (hn : n ≠ 0) : expand n = mass n := by simp [expand,extendPos,hn]

def marked (k : ℕ) : ℕ →* ℕ := extendPos (fun n => 2^((info n).2.count k)) (by simp)
  (fun ha hb => by simp [info_mul ha hb,pow_add])

theorem marked_eq {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    marked k n = 2^((info n).2.count k) := by simp [marked,extendPos,hn]

theorem expand_two : expand 2 = 2 := by rw [expand_eq (by decide),mass_two]
theorem expand_ge (n : ℕ) : n ≤ expand n := by
  by_cases h : n = 0
  · simp [h]
  rw [expand_eq h]
  exact (bounds n (Nat.pos_of_ne_zero h)).le_mass

theorem odd_half {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : 1+q = 2*((q+1)/2) := by
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  omega

theorem expand_step {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : expand q ≤ expand (1+q) := by
  rw [odd_half hq h3,map_mul,expand_two,expand_eq hq.ne_zero,expand_eq (by omega)]
  simp [mass, info_odd hq h3, pow_succ,mul_comm]

theorem marked_two (k : ℕ) : marked k 2 = 1 := by simp [marked_eq (by decide : 2 ≠ 0)]
theorem marked_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < marked k n := by rw [marked_eq hn.ne']; positivity

theorem marked_step (k q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) :
    marked k q ≤ (if q = 2^k-1 then 2 else 1)*marked k (1+q) := by
  let a := (q+1)/2
  have ha : 0 < a := by dsimp [a]; omega
  have heq := odd_half hq h3
  change 1+q = 2*a at heq
  rw [heq,map_mul,marked_two,one_mul,marked_eq hq.ne_zero,marked_eq ha.ne',info_odd hq h3]
  change 2 ^ (if (info a).2 = 0 then {(info a).1+1} else (info a).2).count k ≤ _
  by_cases h : (info a).2 = 0
  · rw [if_pos h]
    by_cases hk : k = (info a).1 + 1
    · have hm := (bounds a ha).empty h
      have hqk : q = 2^k-1 := by
        rw [hk,pow_succ]
        change q = mass a*2-1
        omega
      rw [if_pos hqk]
      simp [hk,h]
    · simp [h,hk]
      split <;> omega
  · rw [if_neg h]
    split <;> omega

/-- A repeated terminal absent from the core violates the character marked at its Mersenne prime. -/
theorem unique_marks {c x l : ℕ} (hc : c ≠ 0) (hx : x ≠ 0) (hl : l ∣ x)
    (pass : ∀ r (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = r then 2 else 1)*g (1+q)) → g x ≤ 2*g c)
    (large : ∀ k ∈ (info l).2, k ∉ (info c).2) : (info l).2.Nodup := by
  apply Multiset.nodup_iff_count_le_one.2
  intro k
  by_cases hk : k ∈ (info l).2
  · obtain ⟨t,rfl⟩ := hl
    have hl0 : l ≠ 0 := by rintro rfl; simp at hx
    have ht0 : t ≠ 0 := by rintro rfl; simp at hx
    have H := pass (2^k-1) (marked k) (marked_two k) (fun n hn => marked_pos hn k) (marked_step k)
    rw [marked_eq hc, Multiset.count_eq_zero.mpr (large k hk), pow_zero, mul_one,
      map_mul,marked_eq hl0,marked_eq ht0] at H
    have hpos : 0 < 2^((info t).2.count k) := by positivity
    by_contra! bad
    have big : 4 ≤ 2^((info l).2.count k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ (info l).2.count k)
    nlinarith
  · simp [Multiset.count_eq_zero.mpr hk]



/-- A late cyclotomic layer costs at least twice its size when all of its large
Mersenne terminals occur at most once. -/
theorem layer_gain {m d l : ℕ} (hm : 5 ≤ m) (gap : ¬ (m+1).Prime) (hd : m ≤ d)
    (heq : (2^m+1)*l = 2^m*2^d+1)
    (distinct : (∀ k ∈ (info l).2, m < k) → (info l).2.Nodup) :
    2*l ≤ mass l := by
  let a := 2^m
  let b := 2^d
  change (a+1)*l = a*b+1 at heq
  have ha : 32 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hab : a ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hl0 : 0 < l := by
    by_contra! hh
    have hh0 : l = 0 := by omega
    simp [hh0] at heq
  have hlb : l ≤ b := by nlinarith
  have hb2 : b < 2*l := by nlinarith
  have HL := bounds l hl0
  by_contra! h
  have hmass' : mass l = b := by
    have hx := HL.le_mass
    have he : (info l).1 = d := by
      rcases lt_trichotomy (info l).1 d with hh|hh|hh
      · have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (info l).1 + 1 ≤ d)
        rw [pow_succ] at hh'
        change mass l * 2 ≤ b at hh'
        omega
      · exact hh
      · have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ (info l).1)
        rw [pow_succ] at hh'
        change b * 2 ≤ mass l at hh'
        omega
    simp [mass,he,b]
  have ha' : (32:ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hap : (0:ℚ) < a := by linarith
  have hbp : (0:ℚ) < b := by linarith
  have heq' : ((a:ℚ)+1)*l = a*b+1 := by exact_mod_cast heq
  have hD : deficit l = ((b:ℚ)-1)/(((a:ℚ)+1)*b) := by
    simp only [deficit,hmass']
    field_simp
    nlinarith
  have hsmall : deficit l < 1/(a:ℚ) := by
    rw [hD,div_lt_div_iff₀ (by positivity) hap]
    nlinarith
  have hlarge : (5:ℚ)/(6*a) < deficit l := by
    rw [hD,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0:ℚ) ≤ (a:ℚ)-32 by linarith)
      (show (0:ℚ) ≤ (b:ℚ)-32 by linarith)]
  have hmin (k : ℕ) (hk : k ∈ (info l).2) : m < k := by
    have hv := (HL.lower k hk).trans_lt hsmall
    by_contra! hh
    have hp : (2:ℚ)^k ≤ a := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hh
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hp)) hv
  have hbound := packed (distinct hmin) (by omega : 2 ≤ m) (by
    intro k hk
    have hkm := hmin k hk
    have hko := (HL.prime k hk).odd_of_ne_two (by omega)
    refine ⟨?_,hko⟩
    have hne : k ≠ m+1 := fun e => gap (e ▸ HL.prime k hk)
    omega)
  have hnon : (info l).2 ≠ 0 := by
    intro hz
    have he := HL.empty hz
    have hlm : (mass l:ℚ) ≠ 0 := by exact_mod_cast (mass_pos l).ne'
    have hz' : deficit l = 0 := by unfold deficit; nth_rw 1 [he]; simp [hlm]
    rw [hz'] at hlarge
    linarith [show (0:ℚ) ≤ 5/(6*a) by positivity]
  have hu := HL.upper hnon
  have hl' : (1:ℚ) ≤ l := by exact_mod_cast hl0
  have hpos : 0 ≤ 1/((l:ℚ)-1) := by positivity
  have hePow : (2:ℚ)^m = a := by dsimp [a]; norm_cast
  rw [hePow] at hbound
  linarith



/-- Each fixed higher base has arbitrarily late exponents for which the
first candidate terminal exponent is composite. Use the whole modulus
a*p+1, including when p divides a+1. -/
theorem composite_often {a p : ℕ} (ha : 0 < a) (hp : 2 ≤ p) (N : ℕ) :
    ∃ i, N ≤ i ∧ ¬ (a*p^i+1).Prime := by
  let D := a*p+1
  have hD : 1 < D := by dsimp [D]; have := Nat.mul_pos ha (by omega : 0 < p); omega
  have hc : p.Coprime D := (Nat.coprime_mul_right_add_right p 1 a).mpr (by simp)
  let t := D.totient*(N+1)
  have ht : N+1 ≤ t := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (by omega))
  have eqp : p^t ≡ 1 [MOD D] := by
    simpa [t,pow_mul] using (Nat.ModEq.pow_totient hc).pow (N+1)
  have ed : a*p^(t+1)+1 ≡ D [MOD D] := by
    simpa [D,pow_succ] using ((eqp.mul_right p).mul_left a).add_right 1
  have hdiv : D ∣ a*p^(t+1)+1 := (Nat.modEq_zero_iff_dvd).mp (ed.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hp' : p < p^(t+1) := calc
    p = p^1 := by simp
    _ < p^(t+1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : D < a*p^(t+1)+1 := by dsimp [D]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hp' ha) _
  refine ⟨t+1,by omega, fun prime => ?_⟩
  rcases prime.eq_one_or_self_of_dvd D hdiv with h | h <;> omega



def level (a p i : ℕ) := (2^(a*p^i)+1)/(2^a+1)

theorem level_eq {p : ℕ} (ho : Odd p) (a i : ℕ) :
    (2^a+1)*level a p i = 2^(a*p^i)+1 := by
  have h : 2^a+1 ∣ 2^(a*p^i)+1 := by
    simpa [pow_mul] using (ho.pow (n := i)).nat_add_dvd_pow_add_pow (2^a) 1
  exact Nat.mul_div_cancel' h

theorem level_pos {p : ℕ} (ho : Odd p) (a i : ℕ) : 0 < level a p i := by
  have hh := level_eq ho a i
  by_contra! h
  have hz : level a p i = 0 := Nat.eq_zero_of_le_zero h
  rw [hz, Nat.mul_zero] at hh
  exact Nat.noConfusion hh

/-- Each consecutive quotient is an integer strictly between two powers of two. -/
theorem layer_exists {p : ℕ} (ho : Odd p) (hp : 2 ≤ p) (a i : ℕ) :
    ∃ l : ℕ, (2^(a*p^i)+1)*l = 2^(a*p^i)*2^((a*p^i)*(p-1))+1 ∧
      level a p (i+1) = level a p i * l := by
  let m := a*p^i
  let A := 2^m
  have hdvd : A+1 ∣ A^p+1 := by simpa using ho.nat_add_dvd_pow_add_pow A 1
  obtain ⟨l,hl⟩ := hdvd
  have hpow : A^p = A*2^(m*(p-1)) := by
    change (2^m)^p = 2^m*2^(m*(p-1))
    rw [← pow_mul, ← pow_add]
    congr 1
    have he : p = 1+(p-1) := by omega
    calc m*p = m*(1+(p-1)) := congrArg (m*·) he
         _ = _ := by ring
  have hs : 2^(a*p^(i+1)) = A^p := by simp [A,m,pow_succ p i,← pow_mul,Nat.mul_assoc]
  refine ⟨l, ?_, ?_⟩
  · change (A+1)*l = A*2^(m*(p-1))+1
    rw [← hl,hpow]
  · have h₁ := level_eq ho a i
    have h₂ := level_eq ho a (i+1)
    change (2^a+1)*level a p i = A+1 at h₁
    rw [hs,hl,← h₁,Nat.mul_assoc] at h₂
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^a)) h₂

def MarkPass (c x : ℕ) : Prop := ∀ r (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
    (∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = r then 2 else 1)*g (1+q)) → g x ≤ 2*g c

theorem carry_bound {b x l : ℕ} (hx : b*x ≤ expand x) : b*(x*l) ≤ expand (x*l) := by
  rw [map_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul hx (expand_ge l)

theorem tower_impossible (c a p : ℕ) (hc : c ≠ 0) (ha : 0 < a) (hp : 2 ≤ p) (ho : Odd p)
    (hpass : ∀ i, expand (level a p i) ≤ 2*expand c*level a p i ∧ MarkPass c (level a p i)) : False := by
  let b := (info c).2.toFinset.sup id + 5
  have grow (j : ℕ) : ∃ i, 2^j*level a p i ≤ expand (level a p i) := by
    induction j with
    | zero => exact ⟨0,by simpa using expand_ge (level a p 0)⟩
    | succ j ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨i,hi,hgap⟩ := composite_often ha hp (s+b)
      have hsi : s ≤ i := by omega
      have bounded (t : ℕ) (hst : s ≤ t) : 2^j*level a p t ≤ expand (level a p t) := by
        induction t, hst using Nat.le_induction with
        | base => exact hs
        | succ t _ ih =>
          obtain ⟨l,_,he⟩ := layer_exists ho hp a t
          rw [he]
          exact carry_bound ih
      have hbound := bounded i hsi
      have hm : b ≤ a*p^i := by
        have htwo := Nat.lt_two_pow_self (n := i)
        have hpow : 2^i ≤ p^i := Nat.pow_le_pow_left hp i
        have hmul := Nat.le_mul_of_pos_left (p^i) ha
        omega
      have hm5 : 5 ≤ a*p^i := by dsimp [b] at hm; omega
      obtain ⟨l,hl,hstep⟩ := layer_exists ho hp a i
      have hdeg : a*p^i ≤ a*p^i*(p-1) := Nat.le_mul_of_pos_right _ (by omega)
      have hlpos : l ≠ 0 := by rintro rfl; simp at hl
      have HG := layer_gain hm5 hgap hdeg hl (fun hlarge =>
        unique_marks hc (level_pos ho a (i+1)).ne'
          (show l ∣ level a p (i+1) by rw [hstep]; exact dvd_mul_left _ _)
          (hpass (i+1)).2 (by
            intro k hk hkc
            have hb' : k ≤ (info c).2.toFinset.sup id :=
              Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hkc)
            have := hlarge k hk
            dsimp [b] at hm
            omega))
      rw [← expand_eq hlpos] at HG
      refine ⟨i+1,?_⟩
      rw [hstep,map_mul,pow_succ]
      calc 2^j*2*(level a p i*l) = (2^j*level a p i)*(2*l) := by ring
           _ ≤ _ := Nat.mul_le_mul hbound HG
  obtain ⟨i,h⟩ := grow (2*expand c+1)
  have hb := h.trans (hpass i).1
  have hh := Nat.le_of_mul_le_mul_right hb (level_pos ho a i)
  have hj := Nat.lt_two_pow_self (n := 2*expand c+1)
  omega

end TowerExpansion

open TowerExpansion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1.H2 := by
  classical
  intro c hc _ k p _ hp ho _
  have hc0 : c ≠ 0 := by obtain ⟨v,hv⟩ := hc; omega
  obtain ⟨i,hi⟩ : ∃ i, ¬ (expand (level (2^k) p i) ≤ 2*expand c*level (2^k) p i ∧
      MarkPass c (level (2^k) p i)) := by
    by_contra hn
    exact tower_impossible c (2^k) p hc0 (by positivity) hp.two_le ho
      (fun i => Classical.byContradiction (fun h => hn ⟨i,h⟩))
  refine ⟨i, ?_⟩
  intro x _ h
  exact hi ⟨h.1 expand expand_two expand_ge (fun _ hq h3 => expand_step hq h3), h.2⟩
