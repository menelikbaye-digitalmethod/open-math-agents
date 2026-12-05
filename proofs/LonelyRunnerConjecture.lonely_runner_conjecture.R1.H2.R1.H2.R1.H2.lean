import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {47, 67, 79, 103}

Step H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
`x i` divisible by `p` and one or two `x i` divisible by 7, some `s` has `s * x i % (7 * p)` in
`[p, 6p]` for all `i`, so `s / (7p)` is a lonely time.

Proof. Scaling by a unit mod `7p`, folding signs and sorting reduce `x` to residues
`(1, a1, ..., a5)` mod `p` with `1 ≤ a1 ≤ ... ≤ a5 ≤ p / 2` (`solve_of_sorted`). For each such tuple
the kernel (`mainCheck`, by `decide +kernel`) either finds `s ≤ p / 2` putting all six residues in
`[p/7, 6p/7]` mod `p`, so that `7s` works mod `7p` (bitmask rows, vectorized over `a5` with guard
bits), or checks a certificate covering every lift: with `s = 7α + pβ`, a runner `x ≡ t (mod p)`,
`x ≡ c (mod 7)` is lonely when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]` (`key_mod`), and the
certificate lists pairs `(α, β)` whose boxes cover all residue vectors `c` mod 7 (`coverOK`, with
`c = 1` on the first slot not divisible by 7 after scaling).
The sieve is that of Rosenfeld (arXiv:2509.14111) with the setup of Trakulthongchai
(arXiv:2511.22427); the seven-runner case itself is a theorem of Barajas and Serra (2008).
-/
namespace LR7

/-! ## Kernel helpers -/

/-- `force x f = f x`, but the kernel evaluates `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Run `f lo`, `f (lo + 1)`, ..., `f (lo + n - 1)` on a state, stopping at the first `none`. -/
def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

/-! ## Slot sums -/

/-- `slots B f n = ∑_{a < n} f a * 2^(B * a)`: the values `f a` side by side in slots of `B` bits. -/
def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

/-! ## Rows: the level `p` test -/

/-- `s * a mod p` lies in `[p/7, 6p/7]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (7 * (s * a % p)) && Nat.ble (7 * (s * a % p)) (6 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 7 * (s * a % p) ∧ 7 * (s * a % p) ≤ 6 * p := by
  simp [good, Nat.ble_eq]

/-- Bit `s < W` is set iff `good p a s`. -/
def row (p W a : ℕ) : ℕ := slots 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := slots_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_slots (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

/-- The rows `0..h` of `p` (with `h = p / 2`, row width `W = h + 1`) in slots of `W + 1` bits. -/
def TB (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (slots (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

/-- Guard bit `W` of slot `a` is set iff the slot `m &&& row a` is zero. -/
def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a normalized tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one or two entries divisible by 7 has a lonely
time `s / (7p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 6 → ℕ, (∀ i : Fin 6, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ y i)).card →
    (Finset.univ.filter (fun i => 7 ∣ y i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (7 * p) ∧ s * y i % (7 * p) ≤ 6 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 6, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _
  refine ⟨7 * s, fun i => ?_⟩
  have h1 : 7 * s * y i % (7 * p) = 7 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts to level `7p` -/

/-- `1 ≤ v ≤ 5`. -/
def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 5

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 5 := by simp [okv, Nat.ble_eq]

/-- The time `(7α + pβ) / (7p)` is lonely for a runner `y` with `y ≡ t (mod p)` and `y ≡ c (mod 7)`
when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]`. -/
theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 7 = c % 7)
    (h : okv ((7 * (α * t % p) / p + β * c) % 7) = true) :
    p ≤ (7 * α + p * β) * y % (7 * p) ∧ (7 * α + p * β) * y % (7 * p) ≤ 6 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 7 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 7 * ρ % p := ⟨_, rfl⟩
  have h7ρ : 7 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 7 := ⟨_, rfl⟩
  have hβ : β * y % 7 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 7 = (j + m) % 7 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 7 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 7 := ⟨_, rfl⟩
  have hjmq : j + m = 7 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 7 * (β * y / 7) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (7 * α + p * β) * y = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by
    calc (7 * α + p * β) * y = 7 * (α * y) + p * (β * y) := by ring
      _ = 7 * (p * (α * y / p) + ρ) + p * (7 * (β * y / 7) + m) := by rw [← hA, ← hB]
      _ = 7 * p * (α * y / p) + 7 * ρ + 7 * p * (β * y / 7) + p * m := by ring
      _ = 7 * p * (α * y / p) + (p * j + f) + 7 * p * (β * y / 7) + p * m := by rw [h7ρ]
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (j + m) + f := by ring
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (7 * q + r) + f := by rw [hjmq]
      _ = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by ring
  have hr5 : p * r ≤ p * 5 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 7 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Masks `zm < 64` with one or two bits set. -/
def VMV : ℕ := 282673290876798

def zeroSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => zm.testBit i)
def freeSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => !zm.testBit i)

theorem mem_zeroSlots {zm i : ℕ} : i ∈ zeroSlots zm ↔ i < 6 ∧ zm.testBit i = true := by
  simp only [zeroSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem mem_freeSlots {zm i : ℕ} : i ∈ freeSlots zm ↔ i < 6 ∧ zm.testBit i = false := by
  simp only [freeSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true']
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem valid_of_card : ∀ zm < 64,
    1 ≤ (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card →
    (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card ≤ 2 → VMV.testBit zm = true := by
  decide +kernel

theorem free_len : ∀ zm < 64, VMV.testBit zm = true →
    1 ≤ (freeSlots zm).length ∧ (freeSlots zm).length ≤ 5 := by
  decide +kernel

/-- `⌊7 (α t_i mod p) / p⌋`, the seventh of the circle where runner `i` sits at time `α / p`. -/
def jv (p : ℕ) (t : List ℕ) (α i : ℕ) : ℕ := 7 * (α * t.getD i 0 % p) / p

theorem jv_lt {p : ℕ} (hp : 0 < p) (t : List ℕ) (α i : ℕ) : jv p t α i < 7 := by
  rw [jv, Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (α * t.getD i 0) hp
  omega

/-- Bit `c` (`c < 6`) is set iff `okv ((j + β (c + 1)) mod 7)`. -/
def amk (j β : ℕ) : ℕ := slots 1 (fun c => bif okv ((j + β * (c + 1)) % 7) then 1 else 0) 6
def AT : ℕ := slots 6 (fun k => amk (k / 7) (k % 7)) 49
def amask (j β : ℕ) : ℕ := (AT >>> (6 * (7 * j + β))) &&& 63

theorem amask_spec : ∀ j < 7, ∀ β < 7, ∀ c < 6,
    (amask j β).testBit c = okv ((j + β * (c + 1)) % 7) := by
  decide +kernel

theorem amask_lt : ∀ j < 7, ∀ β < 7, amask j β < 64 := by
  decide +kernel

/-- The six bits of `A` spread to positions `0, B, ..., 5B`. -/
def spread (A B : ℕ) : ℕ := slots B (fun a => bif A.testBit a then 1 else 0) 6

/-- `spread A st` for `st ∈ {1, 7, 49, 343}`, by one multiplication. -/
def spr (A st : ℕ) : ℕ :=
  bif Nat.beq st 1 then A else (A * slots (st - 1) (fun _ => 1) 6) &&& slots st (fun _ => 1) 6

theorem spr_eq : ∀ A < 64, ∀ k < 4, spr A (7 ^ k) = spread A (7 ^ k) := by
  decide +kernel

def goSp : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc => force (7 * st) fun st' => force A fun A' => goSp As st' (acc * spr A' st)

/-- The box `∏ₖ A_k` of the grid `[0, 6)^n` (base 7 digits), as a bitmask. -/
def prodSp (l : List ℕ) : ℕ := goSp l 1 1

def idx : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 7 * idx ds

def allb : List ℕ → List ℕ → Bool
  | A :: As, d :: ds => A.testBit d && allb As ds
  | _, _ => true

theorem goSp_spec : ∀ (l ds : List ℕ) (k st acc r : ℕ), l.length = ds.length →
    (∀ d ∈ ds, d < 6) → (∀ A ∈ l, A < 64) → st = 7 ^ k → k + l.length ≤ 4 → acc < 2 ^ st →
    r < st → (goSp l st acc).testBit (r + st * idx ds) = (acc.testBit r && allb l ds) := by
  intro l
  induction l with
  | nil =>
    intro ds k st acc r hl _ _ _ _ _ _
    cases ds with
    | nil => simp [goSp, idx, allb]
    | cons d ds => simp at hl
  | cons A As ih =>
    intro ds k st acc r hl hds hA hst hk hacc hr
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.length_cons] at hk
      have hd : d < 6 := hds d (by simp)
      have hA0 : A < 64 := hA A (by simp)
      have hsp : spr A st = spread A st := by rw [hst]; exact spr_eq A hA0 k (by omega)
      have hb : ∀ a < 6, acc * (bif A.testBit a then 1 else 0) < 2 ^ st := by
        intro a _
        cases A.testBit a <;> simp [hacc]
      have hacc' : acc * spr A st < 2 ^ (7 * st) := by
        rw [hsp, spread, slots_mul]
        exact lt_of_lt_of_le (slots_lt hb) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hidx : r + st * idx (d :: ds) = (r + st * d) + 7 * st * idx ds := by
        simp only [idx]; ring
      have hr' : r + st * d < 7 * st := by
        have : st * d ≤ st * 5 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goSp, force_eq, force_eq, hidx,
        ih ds (k + 1) (7 * st) (acc * spr A st) (r + st * d) hl
          (fun d' hd' => hds d' (by simp [hd'])) (fun A' hA' => hA A' (by simp [hA']))
          (by rw [hst, Nat.pow_succ, Nat.mul_comm]) (by omega) hacc' hr']
      rw [hsp, spread, slots_mul, Nat.add_comm r, testBit_slots hb hd hr]
      simp only [allb]
      cases A.testBit d <;> simp

theorem allb_63 : ∀ (ds : List ℕ) (l : List ℕ), l.length = ds.length → (∀ A ∈ l, A = 63) →
    (∀ d ∈ ds, d < 6) → allb l ds = true := by
  intro ds
  induction ds with
  | nil => intro l _ _ _; cases l <;> simp [allb]
  | cons d ds ih =>
    intro l hl hA hd
    cases l with
    | nil => simp at hl
    | cons A As =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have h63 : A = 63 := hA A (by simp)
      have hd0 : d < 6 := hd d (by simp)
      simp only [allb, h63, ih As hl (fun A' h => hA A' (by simp [h])) (fun d' h => hd d' (by simp [h])),
        Bool.and_true]
      interval_cases d <;> decide

theorem allb_map (fl : List ℕ) (g h : ℕ → ℕ) (hab : allb (fl.map g) (fl.map h) = true) :
    ∀ i ∈ fl, (g i).testBit (h i) = true := by
  induction fl with
  | nil => simp
  | cons a fl ih =>
    simp only [List.map_cons, allb, Bool.and_eq_true] at hab
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hab.1
    · exact ih hab.2 i hi

/-- The box of `(α, β)`: zero slots and the first free slot (`c = 1`) are conditions, the other free
slots are the coordinates. -/
def boxV (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α β : ℕ) : ℕ :=
  bif zl.all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7) then
    prodSp (fl.map (fun i => force (jv p t α i) fun j => amask j β)) else 0

/-- The boxes `(α, β)` for the `β < 7` marked in `mask`. -/
def orBeta (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α mask : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6].foldl
    (fun acc β => acc ||| (bif mask.testBit β then boxV p t zl i0 fl α β else 0)) 0

/-- Each entry `d` of `as` stands for the value `α = d % 64` with the `β` marked in `d / 64`. -/
def orAll (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (as : List ℕ) : ℕ :=
  as.foldl (fun acc d => acc ||| orBeta p t zl i0 fl (d % 64) (d / 64)) 0

/-- The boxes listed in `as` cover the normalized grid of the zero mask `zm`. -/
def coverOK (p : ℕ) (t : List ℕ) (zm : ℕ) (as : List ℕ) : Bool :=
  match freeSlots zm with
  | [] => false
  | i0 :: fl => Nat.beq (orAll p t (zeroSlots zm) i0 fl as) (prodSp (fl.map (fun _ => 63)))

theorem testBit_foldl_or {β : Type} (l : List β) (f : β → ℕ) (init i : ℕ)
    (h : (l.foldl (fun acc x => acc ||| f x) init).testBit i = true) :
    init.testBit i = true ∨ ∃ x ∈ l, (f x).testBit i = true := by
  induction l generalizing init with
  | nil => left; simpa using h
  | cons a l ih =>
    rcases ih (init ||| f a) h with h1 | ⟨x, hx, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · left; exact h1
      · right; exact ⟨a, by simp, h1⟩
    · right; exact ⟨x, by simp [hx], h2⟩

theorem coverOK_sound {p : ℕ} (hp : 0 < p) {t : List ℕ} {zm : ℕ} {as : List ℕ} {i0 : ℕ}
    {fl : List ℕ} (hfs : freeSlots zm = i0 :: fl) (hlen : fl.length ≤ 4)
    (hc : coverOK p t zm as = true) (c : ℕ → ℕ)
    (hcz : ∀ i < 6, zm.testBit i = true → c i = 0)
    (hcf : ∀ i < 6, zm.testBit i = false → 1 ≤ c i ∧ c i ≤ 6) (hc0 : c i0 = 1) :
    ∃ α β, β < 7 ∧ ∀ i < 6, okv ((jv p t α i + β * c i) % 7) = true := by
  rw [coverOK, hfs] at hc
  have heq := Nat.eq_of_beq_eq_true hc
  have hfl : ∀ i ∈ fl, i < 6 ∧ zm.testBit i = false := fun i hi =>
    mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_of_mem _ hi)
  have hds : ∀ d ∈ fl.map (fun i => c i - 1), d < 6 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have := hcf i (hfl i hi).1 (hfl i hi).2
    omega
  have hfull : (prodSp (fl.map (fun _ => 63))).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    have := goSp_spec (fl.map (fun _ => 63)) (fl.map (fun i => c i - 1)) 0 1 1 0 (by simp) hds
      (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; norm_num) (by norm_num)
      (by simp; omega) (by norm_num) (by norm_num)
    rw [Nat.zero_add, Nat.one_mul] at this
    rw [prodSp, this, allb_63 _ _ (by simp) (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; rfl)
      hds]
    rfl
  rw [← heq] at hfull
  rcases testBit_foldl_or _ _ _ _ hfull with h0 | ⟨d, -, hαb⟩
  · simp at h0
  rcases testBit_foldl_or _ _ _ _ hαb with h0 | ⟨β, hβ, hbox'⟩
  · simp at h0
  have hβ7 : β < 7 := by simp at hβ; omega
  set α := d % 64
  have hbox : (boxV p t (zeroSlots zm) i0 fl α β).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    cases hm : (d / 64).testBit β
    · rw [hm, cond_false] at hbox'; simp at hbox'
    · rw [hm, cond_true] at hbox'; exact hbox'
  refine ⟨α, β, hβ7, ?_⟩
  unfold boxV at hbox
  cases hcond : ((zeroSlots zm).all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7))
  · rw [hcond] at hbox; simp at hbox
  rw [hcond, cond_true] at hbox
  simp only [force_eq] at hbox
  rw [Bool.and_eq_true, List.all_eq_true] at hcond
  have hspec := goSp_spec (fl.map (fun i => amask (jv p t α i) β)) (fl.map (fun i => c i - 1))
    0 1 1 0 (by simp) hds
    (fun A hA => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact amask_lt _ (jv_lt hp t α i) _ hβ7)
    (by norm_num) (by simp; omega) (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at hspec
  rw [prodSp, hspec] at hbox
  simp only [Nat.testBit_one_zero, Bool.true_and] at hbox
  have hall := allb_map fl _ _ hbox
  intro i hi
  cases hz : zm.testBit i
  · have hmem : i ∈ freeSlots zm := mem_freeSlots.mpr ⟨hi, hz⟩
    rw [hfs] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hc0, Nat.mul_one]; exact hcond.2
    · have h1 := hall i hmem
      have hci := hcf i hi hz
      rw [amask_spec _ (jv_lt hp t α i) _ hβ7 _ (by omega)] at h1
      rwa [show c i - 1 + 1 = c i by omega] at h1
  · rw [hcz i hi hz, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (jv_lt hp t α i)]
    exact hcond.1 i (mem_zeroSlots.mpr ⟨hi, hz⟩)

/-- Read 13-bit digits until a zero digit. -/
def readA : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 8192) 0 then ([], n / 8192) else
      (n % 8192 :: (readA k (n / 8192)).1, (readA k (n / 8192)).2)

def zmStep (p : ℕ) (t : List ℕ) (zm n : ℕ) : Option ℕ :=
  bif VMV.testBit zm then
    (bif coverOK p t zm (readA 10 n).1 then some (readA 10 n).2 else none)
  else some n

/-- Every zero mask with one or two bits has a cover, read from the certificate `c`. -/
def liftOK (p : ℕ) (t : List ℕ) (c : ℕ) : Bool := (forUp (zmStep p t) 64 0 c).isSome

theorem liftOK_sound {p : ℕ} {t : List ℕ} {c : ℕ} (h : liftOK p t c = true) :
    ∀ zm < 64, VMV.testBit zm = true → ∃ as, coverOK p t zm as = true := by
  rw [liftOK, Option.isSome_iff_exists] at h
  obtain ⟨c', hc'⟩ := h
  intro zm hzm hv
  refine forUp_sound (P := fun zm => VMV.testBit zm = true → ∃ as, coverOK p t zm as = true)
    ?_ 64 0 c c' hc' zm (Nat.zero_le _) (by omega) hv
  intro a s s' hs ha
  rw [zmStep, ha, cond_true] at hs
  cases hcov : coverOK p t a (readA 10 s).1
  · rw [hcov] at hs; simp at hs
  · exact ⟨_, hcov⟩

def inv7 (c : ℕ) : ℕ := c ^ 5 % 7

theorem inv7_spec : ∀ c < 7, 1 ≤ c → inv7 c * c % 7 = 1 := by decide +kernel
theorem mul7_ne : ∀ a < 7, ∀ b < 7, 1 ≤ a → 1 ≤ b → 1 ≤ a * b % 7 := by decide +kernel

theorem Q_of_lift {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true) : Q p t := by
  intro y hy hlo hhi
  -- the mask of the slots divisible by 7
  let zf : ℕ → ℕ := fun i => if h : i < 6 then (if 7 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hzf : ∀ a < 6, zf a < 2 ^ 1 := by
    intro a ha; simp only [zf, ha, dite_true]; split <;> norm_num
  obtain ⟨zm, hzm⟩ : ∃ zm, zm = slots 1 zf 6 := ⟨_, rfl⟩
  have hzm64 : zm < 64 := by rw [hzm]; simpa using slots_lt hzf
  have hbit : ∀ i : Fin 6, zm.testBit i = decide (7 ∣ y i) := by
    intro i
    have := testBit_slots hzf (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hzm, this]
    simp only [zf, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card =
      (Finset.univ.filter (fun i => 7 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hv : VMV.testBit zm = true := valid_of_card zm hzm64 (by omega) (by omega)
  obtain ⟨as, has⟩ := liftOK_sound hl zm hzm64 hv
  obtain ⟨hf1, hf5⟩ := free_len zm hzm64 hv
  obtain ⟨i0, fl, hfs⟩ : ∃ i0 fl, freeSlots zm = i0 :: fl := by
    cases h : freeSlots zm with
    | nil => rw [h] at hf1; simp at hf1
    | cons i0 fl => exact ⟨i0, fl, rfl⟩
  have hlen : fl.length ≤ 4 := by rw [hfs] at hf5; simp at hf5; omega
  obtain ⟨hi06, hi0z⟩ := mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_self)
  -- residues mod 7
  let cr : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ % 7 else 0
  have hcr0 : ∀ i < 6, zm.testBit i = true → cr i = 0 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : 7 ∣ y ⟨i, hi⟩ := of_decide_eq_true h1.symm
    simp only [cr, hi, dite_true]
    exact Nat.mod_eq_zero_of_dvd h7
  have hcr1 : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : ¬ 7 ∣ y ⟨i, hi⟩ := of_decide_eq_false h1.symm
    simp only [cr, hi, dite_true]
    have h2 := Nat.mod_lt (y ⟨i, hi⟩) (show 0 < 7 by norm_num)
    have h3 : y ⟨i, hi⟩ % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨hc01, hc06⟩ := hcr1 i0 hi06 hi0z
  obtain ⟨d, hd⟩ : ∃ d, d = inv7 (cr i0) := ⟨_, rfl⟩
  have hd7 : d < 7 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
  have hdc : d * cr i0 % 7 = 1 := by rw [hd]; exact inv7_spec _ (by omega) hc01
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, Nat.zero_mul] at hdc; simp at hdc
    · exact h
  let c' : ℕ → ℕ := fun i => d * cr i % 7
  have hc'z : ∀ i < 6, zm.testBit i = true → c' i = 0 := by
    intro i hi hz; simp only [c', hcr0 i hi hz, Nat.mul_zero, Nat.zero_mod]
  have hc'f : ∀ i < 6, zm.testBit i = false → 1 ≤ c' i ∧ c' i ≤ 6 := by
    intro i hi hz
    obtain ⟨h1, h2⟩ := hcr1 i hi hz
    have h3 := Nat.mod_lt (d * cr i) (show 0 < 7 by norm_num)
    exact ⟨mul7_ne d hd7 (cr i) (by omega) hd1 h1, by show d * cr i % 7 ≤ 6; omega⟩
  have hc'0 : c' i0 = 1 := hdc
  obtain ⟨α, β, hβ7, hall⟩ := coverOK_sound hp hfs hlen has c' hc'z hc'f hc'0
  refine ⟨7 * α + p * (β * d % 7), fun i => ?_⟩
  have hi := hall i i.isLt
  have hcong : (jv p t α i + (β * d % 7) * cr i) % 7 = (jv p t α i + β * c' i) % 7 := by
    have e1 : (β * d % 7) * cr i ≡ β * d * cr i [MOD 7] := Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
    have e2 : β * (d * cr i % 7) ≡ β * (d * cr i) [MOD 7] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    have e3 : (β * d % 7) * cr i ≡ β * (d * cr i % 7) [MOD 7] := by
      refine e1.trans ?_
      rw [Nat.mul_assoc]
      exact e2.symm
    exact Nat.ModEq.add_left _ e3
  rw [← hcong] at hi
  have hcri : cr i = y i % 7 := by simp [cr, i.isLt]
  apply key_mod p α (β * d % 7) (y i) (t.getD i 0) (cr i) hp
  · rw [← hy i, Nat.mod_mod]
  · rw [hcri, Nat.mod_mod]
  · exact hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftOK p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a5)`, `lo ≤ a1 < lo + n`, `a5 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  force (p / 2) fun h =>
  force (TB p) fun T => force (RR p) fun R => force (OO p) fun O => force (GG p) fun G =>
  force (2 ^ (h + 1) - 1) fun M =>
  force ((T >>> ((h + 1 + 1) * 1)) &&& M) fun m0 =>
  forUp (fun a1 s =>
    force (m0 &&& ((T >>> ((h + 1 + 1) * a1)) &&& M)) fun m1 =>
    forUp (fun a2 s =>
      force (m1 &&& ((T >>> ((h + 1 + 1) * a2)) &&& M)) fun m2 =>
      forUp (fun a3 s =>
        force (m2 &&& ((T >>> ((h + 1 + 1) * a3)) &&& M)) fun m3 =>
        forUp (fun a4 s =>
          force (m3 &&& ((T >>> ((h + 1 + 1) * a4)) &&& M)) fun m4 =>
          force (zeroBits T R O G m4 >>> ((h + 1 + 1) * a4)) fun K =>
          bif Nat.beq K 0 then some s else
          forUp (fun a5 s =>
            bif K.testBit ((h + 1 + 1) * (a5 - a4) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5] s
            else some s) (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a5)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (hp : 0 < p)
    (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
      a5 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5] := by
  simp only [mainCheck, force_eq] at h
  have hra : ∀ a ≤ p / 2,
      (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 hlo hhi h1 h12 h23 h34 h45 h5
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5]) ?_ n lo cs cs' h a1 hlo hhi h1
      a2 a3 a4 a5 h12 h23 h34 h45 h5
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 g12 g23 g34 g45 g5
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ p / 2 →
      Q p [1, b1, c2, c3, c4, c5]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega) b3 b4 b5 g23 g34 g45 g5
  intro c2 s2 s2' hs2 c3 c4 c5 k23 k34 k45 k5
  refine forUp_sound (P := fun d3 => ∀ d4 d5, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 k34 k45 k5
  intro d3 s3 s3' hs3 d4 d5 l34 l45 l5
  refine forUp_sound (P := fun e4 => ∀ e5, e4 ≤ e5 → e5 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 l45 l5
  intro e4 s4 s4' hs4 e5 m45 m5
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h] at hs4
  set m4 := row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) b1 &&& row p (p / 2 + 1) c2 &&&
    row p (p / 2 + 1) d3 &&& row p (p / 2 + 1) e4 with hm4
  have hm4lt : m4 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = decide (m4 &&& row p (p / 2 + 1) a5 = 0) := by
    intro a5 ha5 ha5'
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m4 a5 hm4lt ha5']
    congr 1
    have : (p / 2 + 1 + 1) * a5 = (p / 2 + 1 + 1) * e4 + (p / 2 + 1 + 1) * (a5 - e4) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha5]
    omega
  have hgood : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = false → Q p [1, b1, c2, d3, e4, a5] := by
    intro a5 ha5 ha5' hf
    rw [hK a5 ha5 ha5'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)) 0
  · rw [hk0, cond_false] at hs4
    refine forUp_sound (P := fun f5 => e4 ≤ f5 → f5 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5]) ?_ _ e4
      s4 s4' hs4 e5 m45 (by omega) m45 m5
    intro f5 s5 s5' hs5 hf5 hf5'
    cases hbit : (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (f5 - e4) + (p / 2 + 1))
    · exact hgood f5 hf5 hf5' hbit
    · rw [hbit, cond_true] at hs5
      unfold liftStep at hs5
      split at hs5
      · simp at hs5
      · rename_i c cs
        cases hl : liftOK p [1, b1, c2, d3, e4, f5] c
        · rw [hl] at hs5; simp at hs5
        · exact Q_of_lift hp hl
  · have hk : zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4) = 0 :=
      Nat.eq_of_beq_eq_true hk0
    exact hgood e5 m45 m5 (by rw [hk]; simp)

/-! ## Normalization: scale by a unit, fold signs, sort -/

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem solve_of_sorted (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hQ : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ p / 2 →
      Q p [1, a1, a2, a3, a4, a5]) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) → 1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hx hlo hhi
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 7 := (Nat.coprime_primes hP (by norm_num)).mpr (by omega)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu7 : u % 7 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 6 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 6, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hQt := hQ (f (Tuple.sort f 1)) (f (Tuple.sort f 2)) (f (Tuple.sort f 3))
    (f (Tuple.sort f 4)) (f (Tuple.sort f 5))
    (by have := hm 0 1 (by decide); omega) (hm 1 2 (by decide)) (hm 2 3 (by decide))
    (hm 3 4 (by decide)) (hm 4 5 (by decide)) (hf _).2
  have hget : ∀ i : Fin 6, [1, f (Tuple.sort f 1), f (Tuple.sort f 2), f (Tuple.sort f 3),
      f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 = f (Tuple.sort f i) := by
    intro i
    fin_cases i
    · simp [hg0]
    all_goals rfl
  let e : Fin 6 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 7 * p - 1
  let y : Fin 6 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (7 * p)
  have hy : ∀ i : Fin 6, y i % p = [1, f (Tuple.sort f 1), f (Tuple.sort f 2),
      f (Tuple.sort f 3), f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 := by
    intro i
    rw [hget i]
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 7 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (7 * p) p _ hp0 (Dvd.intro_left 7 rfl) (by omega) (hbne _)
  have h7y : ∀ i : Fin 6, 7 ∣ y i ↔ 7 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have he : e i % 7 = 1 ∨ e i % 7 = 6 := by
      simp only [e]
      split
      · left; rfl
      · right; omega
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu7, Nat.one_mul,
      Nat.mod_mod]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 7 by norm_num)
    generalize x (Tuple.sort f i) % 7 = r at hr ⊢
    rcases he with he | he <;> rw [he] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 7 ∣ y i)).card =
      (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h7y i))
  obtain ⟨s, hs⟩ := hQt y hy (by omega) (by omega)
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((7 * p - 1) * (u * x (Tuple.sort f i))) =
        (7 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (7 * p) = 0
    · exfalso
      have : (7 * p - 1) * (s * u * x (Tuple.sort f i)) % (7 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (7 * p) (7 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 7 * p by omega)
      omega

-- p = 47, a1 in [1, 2]: 4324 prefixes, 18 bad tuples
theorem c47_0 : mainCheck 47 1 2
    [0x1f040007c10000b08f83000161671c000c8b4e240004837836655f040007c1000332e0006424e3c001f17000142e71ef820001e19f060006c2ce3c000387e478000f113107c1000150cf840007c5c0007053018e2b32e000a87e62000038c3c2ca4e71e000445821ee2fc8f,
    0x0f810003e040003847c3000030af86000481f91e0007c32c15f020007c08000c0a9960002c1271c0000c3e238000f829873e04000d847c30000d08f86000462391c000344be09f020003c41e180013169c48001f06000787f2240006041c8121570d38e0006243e2dc8f,
    0x1f020007c08000e0ef830000a2671e000183f8440008051c1ce45f020007c0800060c7830003a15f0c0008c64e20000e850c53e197020007c20001f080001c478440013914422e04000f84000262e70e0000429e30e06f84000583f9120009c8463df080009c54e27c23c8f,
    0x1e04000d837c10001b06f820000a10728000144ce1c000d822c2be04000d837c1000332e0003424e48001f17000265df020007c30001f0c0008c4f848000f839c93e18000f860007c5c001995ccb8000b29e070001e2611ef860004a27c2fe14,
    0x0f810003e040001837c1000090cf840000e227120007c12c0df020007c08001f0a0007c2800131938a000380cd0af81000060df040003024e4c0003089c48001f069827c08001f0a00078a8001a04483cca8001d143090001e1271cf850000e2860ff15,
    0x3e04000f810000e0f32c0001448e50000087f090000b0e3069ca3e04000f810003e080001859c98002411e140000e21f06f810003e080006869c9800010fe120000e0a626f810001e10000f171c38001f04f840003e51c100004829c31f080008440627c29e12,
    0x0f810003e04000f860003e1800110c9c38000f16f867c08001f020004c1be080005853c380023113870001e15e06f81000260df040002453e14000f17000240cc039970003e18001c151c50001f086897c30000511f070001e24f0ef86000082381df17,
    0x1f020007c08000f08f820001419f0a00078b8000d0c601ccb8001f020007c18000509391000262e70e0003423e0df020007c18000a08f85000442470e0004c13e0df020004c23e14000389f0880013053917c18000511f070003c18f0a787000442a30ff17,
    0x0f810003e040007847c1000030a787000703e30e0005813e19f020007c08000314f820002010f0e0000444e1c0007874cbb6040005847c10000e08f86000602e7100007c2e65df020002c53e180013169c48001f060000c47c1c0003043c44a3cf0e000a8b323e511387,
    0x0f810003e04000f830001811f0a00078ae6300003847c1be04000f810003e080003049ca0002613e140000a19704f810003e080005047c2800362b3880001e11e04f810000c11f0a000984f8500003067c1be08000f0700012183147870004c2a211387,
    0x0606f810003e140003037c08001f0a00078a8000d08381cca8001f040007c10000b0878b000062e712000c8bce3df040007c10001f0a0004c5ce1c000d83782be080005043c380026133870001e0cf02f82000442270e0003420a2460ef85000422430ff15,
    0x0c13e040001827c0800060cf810000c10f0a000944b23c00078d7c2ce3c0004827c08000d04f810001c1df0a000c85ce28000f01ccb66540006827c08000b08f850004a23316000780e65b32a0003c41e180013169c48001f06000b87bc280001042c33e1671e0009c4385262d98b,
    0xccb8001706e81000240732c0002c33e14001f17000665b32e0007c10001f040003043e14001f170000e29e059970003e080001059c7000070fc8e0001a05f06f820001e10001c169c38001f04f840005027e1c0000833e15f080000464a2270ff17,
    0x332e000241be040001837c0800130a7890007c5c0002063c1981732e000241be04000f840003e10001f170004640f099970001e080007077c2800270f3890001c04f0af820003e10000207f0a0000e1ab037c10001e139870000e26728f840004e1fa2fe13,
    0x0f042810001e085020001833e040005857c2000111b98c0001811e025873c60001704b810001a09f020006821e20000e169c38001d02202ccb4e500006827c0800060a7840000a267100005c1665cf180002c53e180013169c48001f060001c4781c0008056821e30f10000b0b441f319388,
    0x0508f810001629f020007c30001f0c0009454e24001997340be180006827c0800332c000642ce4c001f16000160920318eccb0000d04f810002e157080005094e1c0007829c79e29b020007c30003e2c0001c73e09f0c0002c3f2240008059c80621f0c0006478e1e62d389,
    0x0c19f020003413e040006827c08000b14f860004c5a7120007c18000d04f810001a09f020001423e1400088ccc68001b08f057831e040005813c40001708f8500022367100001813c0732c78d0000a11f0a000184ce200019954c0c45a7240000c3ce20000687142b818f1a0001454c1fc25388,
    0x120732c000cca80009039960001e14001f150002655f0a0007c10001f040001824e48000388f0a0001b08f817c10001f040000c21e1c001f150002411f059950000a18728000144ce1c000c847c0be08000288e438000f14f850000c23e2be14] = some [] := by
  decide +kernel

-- p = 47, a1 in [3, 3]: 1771 prefixes, 46 bad tuples
theorem c47_1 : mainCheck 47 3 1
    [0x0b18f820000a0a71e000582be08000f03ccb8002a1f9880003e040001847c10000306f820000a0df0c00064578340002047c14e5271c0000c1be080002837c300033119870000a0980d9973c38000f06f86000422730e000081cc45f0538e000282790e000101ae18f1a787000783712f987,
    0x160cf820001e215040005433e08000f03ccb800330e9970003e040005837c10000306f82000340df0a000c45f2280000910862e0b12a78b0004e3c0004833c58003e1e0007c1cc4271e000141be14001f0f0002a14c0438a9c78003c17c870003e1732b9970007c3db21c8b,
    0x0b067c1000050538f0002c15f04000781e65c001b0fe450001f020002823e080004837c10000a0878d000502b9120006c20a0a72278d000120df04000681be10000907cc4000271ee843c4000090af84000421f310000381ae1071e789000501f910000501941332e78d000661f32f988,
    0x0b067c1000050538f0002a19f04000781e65c001b0fe450001f020003c1be080005857c10000a08f85000243bc1a000741361432478d0004e400002843c40001f200000839e227200002c19e14000f900003a15d05390000221f9100005c1aa1732e78d000661cf21988,
    0x5833e080002829c7800150cf820003c0f32e000a87e620000f810001a0a71c0006823e140005047c28001e1dc89000280da0af829c70000c04787000220cf0e000844661c000688ccb9e1c0002837c280012119870004e51f0b38e000222390e000341ae1732e38c000662332f987,
    0x07810002415f040000c1be080002837c30003a1d987000240a328f810001411f04000241be080001857c20002815c890001e09f02000141be0800078d0007834000a826c21e340004833c48003a1d9870004249c06d829c88001f1a0006c21624f1a000483b02652be0d,
    0x3c0800120af82000060df04000141be18001087f068001906c867c08000a06f82000140df040007c1be10001889f060000f04f810000c0df040001819e34001087f0680010066887833e080013940001e50000c857c24e50001c940003219d09394000061f418794,
    0x07810000611f040000c23e080002847c3000210fe0d000240a328f81000020cf160007019e080007847c18002211c8b000084d504f810004e380009857c18003e1c0007419a0a71c0002823e0c001f0e0003c0a52938e0002435e160000426659b073930004623e1dc8b,
    0x3c08000308f82000060df04000141be18001d0ecc380012051947c08000f06f820001615f040002823e140010883c900006107897c08000306f820001e34001e0d0003c0990a78d0000a0df0a000587661c000f855414e38000f8d0001e25e0a78d0004228f29e0d,
    0x0f02000581ce380005839c7000091278d000421fc1a000601c651f020007c10001f040003443e10000889e450000116e027c08001f040007c30002211e0d0001c1db0cb820003e18000087e450001308f867c1000100fe0a0003a10f1af860007c3b819c8a,
    0x0f02000302be080004837c1000030c78d000502b9120003c13e040005037c10000a06f820000a18724000706722c0007827c08001f080007c20002111e0d0001e2e522f840003e10000987e448000f0d3927c20000811e090006458f1a7840007c3a72dc89,
    0x07810001411f040002823e080001857c20001117c890001e09f020005c19e080001837c1000030af83000421f9140007030629f020009c88000f1a000f068001d081913c68000b085830003e44000a829ca4e44000f8d0000e18f0878d0003e47913e0d,
    0x07810001411f04000241be080005043c68002815c890001e09f020003414e380005067c28000c0cf85000743b30e0003c63e040001837c10000a06f85000201fc1a000101aa0a72338e000120df0a0004c3f2240001027c236167260006c6f21c0008833c28e30f12000083e837c19c89,
    0x07810001e20508000501be100005043c68002111e0d0002a0d808f810003e08000f820003c0e724000187722c0002127013e04000f82000320df08000788e62000078b887be0800078900072240001047c11e24001e090003c0e7287890002620f29c89,
    0x1e040005037c10000a06f820003e0df080004c41e500007827c08000d0538e0001419f0a0003033e14001d0ecc3800100c7857c08000a06f820001e30001e0c000300b32e78c000060df0a000b8766200006897c2ce38000f8c000161332e78c000462332fe0c,
    0x3c08000a06f82000140df04000241e658001409e458000f04f810001e0df040002c2be080003887c28002111e0d0003818b12f81000140df04000082be1000060ce4580015044840c81e340013920001e48000f82341ce480019920000e18d1b3920001833c1a792,
    0x07810002e0cf040000c1be080005867c1800210fc8a0003e10c0cf810001615f040002c2be080005047c280021107920003818b12f81000040df040003c68003c1a000742aa0820678d0002611f06000843f2280007027c2ce44000f8d0001e28a1678d0004228f29e0d,
    0x0781000020cf160007019e080007847c18002211c8b0000635504f810001e15f040006823e140005047c2800300fe0c0001e31f020009c70001a0af830007c380003831c5ce380013930007c380009029c9ce38001c930001e29d073930007c3b912793,
    0x1e040007837c10000b053920001224f1a0008447834000e062c4be040006829c7000010538e000061cf18000e87661c00078c7c08001f0a0007c28001311e0c000062f32af850003e14000b0ecc3800271cf850003c3390e0001819820e18f850003243c1be0c,
    0x0f020007419e14000d047c28000a08f850004223c1a000346ba15f020007c10001f040002c19e24001107e448000114e027c08001f040002423e1400180ce4580005071901c6be080013920001e480004029ca4e480019920003e1a6273920007224328792,
    0x07810000a0e71c000283be140003877c28003a1d9870000c34f0af810003e08000f820000a0df0c000444f2280009064013e04000f820001e30001e0c0003a0df0478c0000a0df0c000c04f228000b063c53e08000f8c0004c48f1078c0000e4be1de0c,
    0x0f810003e0400138e0000a0df0c000f8700007064043c0ce38000f81000060df040003c68003c1a0005816655f020007c28001f0a000c84225c000f82642be04000f850007c380008827c2ce38000f8d0002c0df0a78d000522be1de0d,
    0x0f810003e04000a057c18000708f830003c3b310000681ca3df020007c08001f040000c23e14000f0fcc38001e0af027c08001f040003423e0c0008879cb0000f06b827c08001d08f830005c3b30e0007c1aa15f04000785800102c78b0002c3e00fc8b,
    0x7c08001f02000181be140007037c20001e239880003e14710f810003e04000f820001c0df0a000483e65c000f057813e04000f82000320df08000788e620000d82386be0400078900072240005867c11e24001e090001e1b32e7890005c3a311c89,
    0x7c08001f02000541b6080005892c1800230fc8a0004c3df04f810003e04000f850003e1400090ecc40001f04c857c08000206f820001e34001e0d0002e08f0278d0003e14001187e450001905310181be14000f8d0001e1672478d0007c39621e0d,
    0x7c08001f020007c28001f0a0004876620000b03782be04000f810003e080001833c5800220fc890001c25a04f810003e080003839c90003019c8b0001a2de047810003e14001187e448000206f857c10000c17e090002c1a724f850003c3b917c89,
    0x3e04000f810003e0c000f830001e4730e000184e2595067810003e040008857c10000f1a000f0680017047813c680027200002423e18000f900003019e0518e7c08001f060007c80001408f839c80001f1a0007819a30f1a000443f22c221e0d,
    0x3e04000f81000160df0a0002c1be1400088bcc3800050a7877c08001f02000141be1000078c0007830000f057c08000f040006c33e10001088a458001f02f82000380df08000444661c000f032c2be08000f8c0000a18f1678c0003e44f25e0c,
    0x7c08001f020007c30001f0c000588e61c0007097833e04000f810004e380005047c18003e1c0004413e0671c000741ae080005047c18003111c8b0002611f04f810003e18001f0e0003608e0d38e000301cf16000242161c706f860002834f29f0e,
    0x7c08001f02000181be080013940001e500004837c0ce50000f810004e38000e837c30003e1c0005c1be0671c0007c20001f08000c841e4800078b9c93e10000f840007c3800048c7c24e38000f940002a15f09394000302ee1c794,
    0x3e04000f810000c10f040009ca0000f280004823e067280007c0800271c000282be0c001f0e0002209f0338e000320d7040002c2160c001089cc40001408f837c08000a08f830007c380007849c8ce38000f940003e0ce11394000625fe1c794,
    0x7c08001f020009c880006063890003e44000f814814e44000f810000c0df040009c90000f240006c11c067240007c20001f080004c3f224000e027c23e04000f840003e44000c037c24e44001f12000060db093920004e55d23c8b,
    0x7c08001f02000181be080005832c2000301388b0001e11f04f810003e040001837c10000506f85000643df200007014e41f02000281be080005832c2000161d9870003a1671cf81000140df08000443f22c000f829c81e2c000f120000a0f32b392000364300e792,
    0x7c08001f020000811e200008833c48002113988000060df04f810003e040005059c70000d0a789000261f9120000c1be09f020000c14e380003839ca0001e1dc8a000060df04f810001e10001987cc40000f10f840001c27c0e0005028649f08000707702c30e794,
    0x7c08001f020007c20001f08000e077224000d823423e04000f810004e400009837c28001f20000742ae06720000281be080013920001e48000e037c0ce48000f840003e400007876c24e40001f120001435f093920004620d20792,
    0x7c3000170ae810002e15d020007c300012239870003e04d1af860001209f020002413e04000f86000384730e0001c0b609f0c0002413e04000d047c18001e1c0004813e0671c0006823e0c000f910c40001f06f827c0800150fc8b000665cf16b86000543f915f0e,
    0x0a851c88000a06f81000140df02000383be0c001e0ee44800090b3115c1ce40000f820003e080006887c20003c1dc8a0003610f18f820003e080003841c18003a1d987000320cf02f820000e107060008c47830000c833c0be0800148bf060001f0c0005c80e4761d987,
    0x5c2ba04000c027c08001804f810000a0df0c0000c4665c000f863c43e08000c027c08001804f810001a19f0a00078700018047019c70001f080007c2000191798700030044043877c20001f080000c4665c0007087c0be100002897c3800160c3947c20000f29f0e,
    0x0b857408000c027870001615f020000829e1c000f0e0000234e0338e0003e08000f820003e18000088e450000c02f067c10001f040007c200011119870001805608f820003e10001888e450000e02f847c100009107870000c31f0cf840003024d29f0e,
    0x0b857408001f0c0000c13e04000f86000621e9120001c09e25f0c0002413e040004827c080019093930003c380009027c0ce38000f830003e0c000f0fcc38001e02f067c18001f060004c47224000f82680be0c0004879c48000f12b067c18000f27f0e,
    0x0c027c08000304f810001e085020000c43e100007910004638c033910003e180007821408001f0c0008c47224000d02780be18000f830003e0c000690e458001e02f067c18001f06000a457224000384780be0c000487cc48000308b867c18000f20f91,
    0x0c027c08000304f810001e085020002c316100007910003e19a053910001209f020005c12e040006067c200009139880003019f08f827c08001f060007c1800110fc8b0002e05704f830003e0c000907cc40001902f047c180034165870000620b16f83000021f916f91,
    0x3009f020002413e04000b825c08001706f840001e4400138f9c88000904f810002e09702000141be18000f0ecc40000206f017814e38000f850003e14000f0fcc380012047817c28001f0a000f0772280007819c73e14000288e4a8001308f837c28003c1af91,
    0x13910003e18000f830003e0c000f910002c057073910001209f020003413e040006047c28001f220007c08e167220009c80001f0c0007c80001d08a869c80001f060007c80001408f839c80000b245870001e34624f830003225d22f90,
    0x0c027c08001804f810001804f100002819e20000889cc4000040a682ccb9e2000138e0000c09f02000581be14001f0e0000e1cf0338e0000c09f02000241be14001f0e0003214a163019c70000f08000cc3e6200007887c2000130fc88000425d60cf840002e47917f0e,
    0x6013e0400138e0003e10000f840007c380001837824e38000f850004e40000f850003e40000e056014e40000b825c08001f0a000f870001f0a6019c70001f080007c80000f0ed849c80002413c88000101df0ab840003e42e1d988] = some [] := by
  decide +kernel

-- p = 47, a1 in [4, 4]: 1540 prefixes, 66 bad tuples
theorem c47_2 : mainCheck 47 4 1
    [0x1e040003823c6800030a7870000a10728000504f21c0008023c6be040003829c9000332e0003424e48001f17000265df020007c30001f0c000d05e8240013927c30001f0c000f8b8001608b86ccb8000b29e070003a0cf12f860003223e17f17,
    0x0f020004813e180003027c30000904f86000282b90e0005029a31f020000c2be10000d037c2000090af8400058279100003c13e0400078d0001208f120007c68001b085893c68000504f840003e340004820ca9620f1a000b04781c00010a4cace50b0e0006443c37029c87,
    0x07810002409f0c0001813e180004827c3000262fc880000c10d18f810000615f06000142be0c0006827c18003a2fc880001a10718f810001e340013940003e3400058a90a1e34000787000721c000a853c69e1c001e070001e283287870001023929c87,
    0x3c08001204f860000c09f0c0002413e18000a09e43800100478d7c08000a08f850000a0a71e0006413e140018083c78000f14f81000140df0a0009ca00039280006c34e467280005013e14000c08e438001f0d197ccb0001f28000642221a31f394000685cf1fc94,
    0x07810000a0df0c000141be180007837c30001413c870002814d18f810003011f040006023e08000c047c1000091078f0004e41f020003c68000308f820003e340004845c31e340007841410001f1a0001c59e20f1a000304723c00100f2c10e4cf0e000604705191bc87,
    0x1e040002837c3000332e0003c1be18001f17000265df020002823e140008833c38001904f85000222390e0006c19815f020003c60001404f850003e300003067829410f180005013e14000f8c0003a08b1678c000124fc0e0003410c19f0b393000704d719c87,
    0x1e040003027c2800332e000143be14001f17000265df020005c11e34000d037c2000180cf84000501f9100003c13e040007037c20000f12000f048001b073933c48000504f840007c5c0006077c2665c001f090001e0a726789000721ec2fe09,
    0x0f020005c11e340003023c40000d0478800058279100003c13e040003829c900011047870000e08f0e000c05f21c0007827c08001f080007c20000c15e090006458f1a7840003e10000c886438000b0e7887c20000411e070004e52726f840007c2f325c87,
    0x1e04000b823c68000a0af840001215f0800078bf21c0007827c08000504f830000a09f060007411e0c00018cf85800332ef810002809f060001c23e0c00090bf04800132c5043c69e2c00078800072200002833c69e20001e08000080e71c7880000c3a217c88,
    0x3c0800170478d000340df080006033e10001609e440000f04f810001819f0a0004419e1c000c827c28001815c870001e31f02000281be140004837c2800131be090001808f0a38c3c48000506f840000e3390e0005c2063490a78c0002823c0e0002c23e15204787000785fc15c87,
    0x07810001619f060001c43e0c000a821ca0000111c940001835206f810001411f0a0003011e30000c827c28001519c880001e31f02000682be0c0009047c18000f19e090004e3a72878d0001e1c001c870001e3091a787000781c0001836014c4cf0e000e44505cc13c87,
    0x1e04000902ccb000050538f000200e728000c041e3c00078a7c0800130478c000220cf0e0007819e1c000888e438000f18f810003e14000f850002253c14000149ce39f0a0007c28003011c870001e3032ef850003023c0e0007414e39f0a000e44545f829887,
    0x3c08000c0cf85000220cf0e000141be14000888e438000f18f810002608f1a0006023e08000c047c1000091078f0004e41f020002c11e30001393000724c0006040c2ae0a7260006023e08001808e438001f0878c3438001f260000810a20e0f393000545cb1fc93,
    0x0f810003e040003027c28001e04b85000201fc140007c34c3df020007c08000f1a0002411e24000f8d0003e0450c78d0001c0df080003c1be1000160af048000f10f857c0800332a0007c680018046062c59e340007950001e265299950007829e1ae09,
    0x0f810003e040009023c68000304f860007c5d90e0007012c19e08f810003e040005037c28001404f85000601f4140003c49615f02000281be140001837c28003413e0a0000408b1678a7c08000304f860003c35910000781665f32c0003ca0001d0b3940003c59811c94,
    0x7c08001f02000141e65c0013940007250000e057c0ce50000f810001e340005067c10001f1a0002013e04f1a0007c20001f080007c672200001897c23e04000f840003e34000b823421e34000f940003e095093940003e34c19c94,
    0x7c08001f020003c68000d059950003e34000b837c09e34000f810002409f0c0009ca00039280003853a067280007c28001f0a000244664800030c7c2be04000f850003e340005867c29e34000f940003e14d053940007825e1bc94,
    0x7c08001f020001833e140002837c2800310e9920001a1b32af810003e040001847c10000308f82000301f926000987ce4df020006023e08000c047c10001c151920004c42626f81000140df040003c6800022a78d000784bc0e0000c1b0167293930000a3990ef8d,
    0x3e04000f810000c09f0a0007413e1400160af048000f0c7857c08001f020003c58000c04f850007c2c0003835c09e2c000f840003e10000408f048000804f847c08001f08000f858000b0e5043c58003e126070004a39f0af840006047e17e09,
    0x7c08001f02000381be100007837c20002c15e090004c3cf1af810003e04000f850003e14000f0be43800050cf855c0800150478d0000c0a7260006c6f21c0008823c63e04000f850007854000e043c63e140007950001e1271cf850007c2ce19e15,
    0x0f810003e04000d027c28000f14000f0500001045077809e28000f810001e2c0003027c28003e160007c0a008f160007c18001f06000843f250000489781be04000f830007c2c00048d7c19e2c000f8a0004e39f0678a0007023e2de0a,
    0x7c08001f0200014166580013940007250000a837c0ce50000f810001e30000d829c98001f180002c24e4df020007c28001f0a000403f82800030a382be04000f850003e300005837c29e30000f94000240dd0b3940007825519c94,
    0x7c08001f020003c60000306f850003e30000d856409e30000f810003e10000f840003c5f9100000c4be11f020001011e34001393000724c0007075c0ce4c000f840003e3000070d3c21e30000f9300038097093930007221e19c93,
    0x0f810003e040001877c20002724000cc900010045047c0ce48000f8100066580003029ca0003e2c0004823e0732c0007c28001f0a000286f82400030c7c2be04000f850007c580001827c2e658001f120004e51b0b392000545bc15992,
    0x7c08001f020000c2e65800139200066480019167c0ce48000f810003e10000f84000301f926000385b811f020003c68000f0af820003e34001310989be04000f840003e34000b053c21e34001f120001e09b093920002635c13992,
    0x7c08001f020004816658000b039c90000a1be090000411b0478a7c08001f020003c11e300005849c98001e19c870006654726f81000240b32c0005418e50000087e4a0001806b043863e040007850000c3390e0003c6be14001a12f03800271cf850003a35c19c94,
    0x7c08001f020007c28001f0a000786721c000f85244be04000f810001e34000c047c10001f1a0002c23e04f1a0002c11e30001393000724c0007075c0ce4c000f850003e34000f827c29e34000f930004a39f0b3930007051318f8d,
    0x1f020007c08001f0c0007c30001417c870002a1170cf810003e04000c827c28001c04f85000322390e0007c2bc0df020006413e14000e027c28001e2e000042980732e0007c30001b19e090001c14e0470d7c30000511f070001e24f0ef860006824b1bf17,
    0x0f810003e040007037c2000130af840007c5c000e840c6e65c000f81000180df04000301be08001f170003a09702483ccb8001406f820000a0df040002c6f21c0005883c6be040007890007824000d82ccb1e240007890003c18f0e789000521e62fe09,
    0x0f810003e040009027c18000f043870007c5c00070a3c3be04000f810003e14000f850007c5c000784682be0400078d0000e11f060007c68001004f813c68001f0a0007c68000f0b3923c68001611f070001e1ca10f850003a37a2f60a,
    0x0f810003e040009023c6800090e7880007c5c000e043c6be04000f81000180b32c0004414e3c001f17000100df03997000240b32c0001414e3c001807e4400007113907c08000f0a000905f82800078d7c28000a0ef880001a0a524f850007c5cd1fc88,
    0x7c08001f020007c18001f060000441e3c00128f7c1be04000f810003011f0a0003c3800390e0003059e04f0e0003c60000604f860003e30000f847009e30000f830003e30000b855019e30001f070001608f067870002221719c87,
    0x7c08001f02000682be0c000f85441800141af8c0003e14b1af810003e04000a036c10000a06f820007c2f9100001ca1e2df02000242be080007853c10001618f0b000141480c78b7c08000306d820005c2fc120003c2ce50f1a0007838000b061823c38003929c87,
    0x7c08001f020004813e1800138f0001e3c000d867c0ce3c000f810001e300009027c18001f180007c23804f180007c28001f0a000c04721c000f02782be04000f850003e300004897c29e30001f0f0001615f0738f0002a3190e78f,
    0x7c08001f020007c28001f0a0005467220000e05ccbbe04000f810001008f160001824e50001f0be440001f0d38f7c08000d0478b0001e1c001c870000211f027870003e14000f0bb050001f0458b6c28003e0e000742a608f0e000b85e02051fc87,
    0x1c33e0400078d0001209f020002c13e18000f8d000320b32a78d0001209f020002413e040005827c3000100fe0a0001a09e02b86ccb00009039960002a09f0c0007c680007031953c68000f0a000f8bf220000981304be14000587cc50000f14f850001023c2af8d,
    0x070cf81000140df020007c28001f0a000c439e380007877c0be140005027c08000a04f810001a11f040006439e38000e84ccbce38000a023c08000a06f820001e340001153c68001f0a000705f24c0007849c996140002877c7000271cf827c28003c2af8d,
    0x7c30000f1a0003c13e04000f860003e34000e823c31e340004827c0800332c0007c30003e2c000240be1b32c0007c28001f0a0007c68001b04f817c28001f0a000f8b0001906d85ccb00023133900003e10c0cf85000601fe2cf8d,
    0x0e857c08000a06f810001e0df020006823e0c000b8ce44000010278a7c19e300005027c08000a04f810001c19f0400038bf21c00070a7c34e48000a023c08000606f820003c5f90e0007c1ae09f020002c19608001816f048000808f837813e040003929c4000060aa837410e48001f0b,
    0x3e14000e847c08001d08f810003e14001488b050000f1838d7c28000f160002813e04000f850007c2c000f813829e2c0001827c080014087820007c2c00078c6c11e2c00078900078240005822c39e24001e090002e1150a789000221de17e09,
    0x130278b0000609f020000c13e0400078a0007828000b813c19e280004827c08000904f810001e14001e0be440001a0258b7c28000f1a0000c13e0c000f8d000240d60250b3c68000304f830003e34000f844cb9e34001f0a0001825706f85000621df1be0a,
    0x7423e040007837c08000f06f810002c11f0600030572200013907c2be100005027c08000304f810002810f040007c6d21c0001865c13e14f120005011e040005832c10001e1600040b1e2c0004837c10001a1bc880002a0d804f813c68000c139880002811f04a053c48003013f0b,
    0x7423e04000f85000140df020007c28003c2a0006c1bc05f0a0003c58000304f810002810f04000f858001f0538f3c580014047810003e14001f0b0000605b0a78b000120df04000686721c000f847c09e30000f950002e11f0b995000542c321e15,
    0x0c13e040001827c08001d0cf810001409f0a0003061828000b0118a4e3cf1a0003c5800060278d0002809f0a000f8580007038963c5800160cf810002809f0a000f8580019039963c58000f060005c6721c0007867c18002e1ef0a0001808e14f83000701f62df0b,
    0x0b0a5810000611f020007c18001f060000c6f828000b812c53e0c0005027c080006047810001614b04000d05721c000f817c29e1c000a023c0800100af820003c2c0008163c58001f06000486721c000f017813e0c0010099c38000b045877c1800362df0b,
    0x07837c08001f0a000ccb0001f0a000f8b0000c02f05ccb0000a04f810002808f020002c19608000f0b0000e0460678b0002808f020007c2800100fe0a0002a1a71ef85000220df04000f8b0001b09394ccb0001e15387000063cf14f85000601f415f0b,
    0x3c1be040009057c08001406d810002e15f06000785800102c78b0001211f02000501b604000e847c1800191bc880003e0671e78d0003e08000f820002a3790e000382a610e02f820003e08000b8de438000f06a017c10003210c930003c0d60af82000701cc1ff0b,
    0x2e11d020002413e040005037c08000504f840003837e160003c33e11f020002413e04001996000280df08000f8b000332f9960000c09f020003c28003e2fc880001e35f0a000641be10001f160002409c0268dccb0001a12f8a000360930cf850007223e17f16,
    0x0609f020000c13e04000f830003e0c001c07f048000b047897c18001f0a0003c68001f0a0007c6800312cf853c6800070cf810003e14001488f04800130878c7c28001f060007c68001e06a023c68000c15f090003818f0af830004829f1be09,
    0x01827c08000904f810001e340001827c18001f1a0007c2265cf1a0002413e040006019c88000f14000f0500018073913c500009039960001e14001f17e4400013026097c28000f063910003e34000f842c39e34000f8a0000c10d10f85000622171be0a,
    0x0a06f810003e14000e867c08001f0a000a03f82800060cccb3e140005027c080006047810001408f14000b04f828000f835c13e04000a023c08001f0a000705f24c0007849c996140001836c10000f1a00008a9e34000e8ae440001d045837c28003c2af8d,
    0x2413e040004827c080009039960002c18f14000f8bf220000202340e65f32c0002413e040002813c600009073930002c3290e000701e654f18000240e658000a833c50000619c870003e1b32f9960001a0b32a000186721c0001016416654f1a000549e61c000f850003c3210fe15,
    0x281be040005037c080009039960001e14001f17e440000f1af850001409f020005011e040004837c10000c17e090001e21f027890002808f02000241be08000887f0480015024029ca1e240003029c90003a17c870000a0d7053923468001e139870001e29f0a000043c82ae2fe09,
    0x3e140004837c08000a0cf810003e1400060bf04800160d3927c28000906f810001e34000f850003e340004047c29e34000f820003e08000d0be43800312f38e7c10001f040007c68000710b823c68001e13987000140df0af82000702b324f8d,
    0x0f840001609f020002c13e04000f84000201fc120003c39e31f080002463e040001857c08001f08000785f21c000901346c445f080007433e040001827c18002415e09000340de0ad813c68000b0af830003c58001997ccb000111ef890000e18f12f840006246811f16,
    0x1e340005037c080009039960001610f100007c680017021893421e340005037c0800050278c0006654000f8d0000604f1878d000120732c0004414e44001c8744880004059967c0ce440007850000c3390e0000c09c31f0a000f8a800132af850007825f1bc88,
    0x2c13e040005827c08001f060007c18003911c940003005f0cf830002c11f02000582be040005057c20002911c870002805b0a38e3c68000f04f810002609f0a0003c6000022e78c0003e0c00038de438001e02d867c18000d11e070000c09f0cf83000122180ef8c,
    0x2c13e04000b047c0800070cf810000609f0c000585f250000b02301e65f32c0005823e040007827c08000d08f830001e300001173c60001f0a0007c2800010fc940003c10f1af850003e140004873c78001f039167c2800240fe0f0002609906f85000485b10ef8c,
    0x140df020003c60001f0a0007c28001f18000702bc04f180000c13e04000a023c08002728000e4a00027203819ca00014047810000c0df040007c60000716f813c60001f0a000a04f21c000f822c5b614000f940001a1450d3940003a3110fc94,
    0x2c13e040008847c08001d0cf810000a09f08000e85f21c0007817c21e34000b047c08001d0cf810001e10f0600078b000332f9960003e14000f85000742f90e0007809e2db0a0007c28001911390000200431878d7c2800320f3900000219f06e047c28003025f16,
    0x0e867c08000f04f810002c19f020003c18003a17c870001e19f060003c6800070cf810000a11f0a0007c68000b0338f3c68000c0af810002e11f0a0007c6800170278b2c68000508f8500028279100002012e05f0c392000061e7100005c10e49f06000286a21f225c88,
    0x7c18000f1a0001c33e04000f830003e34000f035011e340005813c38000f180007c18001f180003809e1cf180007c28001f0a0007c68000c08e853c68001f0a0007c60001508f853c60002510f870001225f0af830000e3df1af8c,
    0x3a19f02000ccb0000604f81000020e720000f8b0000b03997ccb0000f04f810000a04f180006033e0c000f0ce438001302d0348366540003027c0800180cf830007c58000c818c9e6580007850000c3390e0003c6be14000e901c38000f06f850003c37e2de15,
    0x03867c0800070cf81000120732c0005814e3c00038df04800332ef869c90000f180002c09e340009027c30001f18000580a05550678c000120732c0004813e18000f8c0001009a06e813c60000f0a000546f21c00078d7c28000f1f3870002609c0cf850001e38b1af8c,
    0x2c09e200019960003e14000f850007c580002847c2e65800078b0002808f02000441be08001f0b0003404f1078b0002808f02000441be08001f0b0000650f0478b0003e14000c87cc90000d0c78d7c28002e119870004e4e724f850007c2cf1dc88,
    0x240e6580002813c600009039960001e1400028ce440000f1af850002808f020005011e040003029c90003617c880000a0d70539234680014047810002608f0e000385f21c000f03cca9e300002861ca0002813c87000060de0458b3c38000511c870001e29f0a000546d222a17c87] = some [] := by
  decide +kernel

-- p = 47, a1 in [5, 5]: 1330 prefixes, 47 bad tuples
theorem c47_3 : mainCheck 47 5 1
    [0x0f810003e04000f860003e18000694f040001c0628a7833e04000f810001a0a71c0003c38003c0e0007c08e4cf0e0009c90000504f840007c48000f857c0ce48000f860007c48000d848c73e18001f070000609f0c7870001228f17e07,
    0x3e04000f810001a12724000241665c000594f03800130878a7c08001f020006813e0c000d027c18001e126080004e4cb12f810003409f060006813e0c000d09f0400017083907c08000f0c0001457c24000f837c30001d203070001e31f0c0002899c27921e07,
    0x0f810003e04000f860003e18000594f038001508b867c08001f020002823e0c0006047c18000811e07000040d00538e7c08000a08f830001811f06000484f820000d05681b809f020007c3000111c78b0001011f04b037c30001511f070001e08f0ef860001a4f32f98e,
    0x7c08001f020007c30001f0c000584e65c000a845c33e04000f810004e50000a027c28001f280000c2be067280005013e14000a027c28002612f8a00004154053927c08001f0c0007ca0000e0c78a9ca0001e1ef070002e1671ea860001449f14f94,
    0x7c08001f020002c11e240001827c30001213e080001620f12f810003e040013920000609f0c000f890001f0af819c90001f080007c20000411e070001a15f08f810003e10001f12000060db093920001423e0e000041ae19c04f840001631e2478b,
    0x0f810003e040005823c48000504f840003c27c0e0009c81e25f020007c08000a0af830001615f060006039e2c000d05681b809f020001c23e0c00078800078200007097c09e200004827c18000515f090001e1252478b0003e200004823458a10f100002854848c17e08,
    0x7c08001f020007413e100002827c20000717e070001c19f08f810003e040002837c28001406f850000e33c100007428e41f020002c19610000c023c38000411e070001428f10f810000a09f0800078900005079959c90000a11f070003e1332e787000482031bf12,
    0x7c08001f020002823e0c0006047c1800180e78b000360e61cc027c08001f020009c90000308f850007c480005013c2ce480009827c18000f10000f040001304f813c40001304f830007c480009859c9ce48000f880001c1de0c788000122be25e08,
    0x0f810003e040004823c48000f10000f04000271f3907c08001f020000811e240004823c38000613e070004e38f12f810000c0a728000141665c000197f038001206f827c08000f080003057c240006020c93e10000f880001814b06f84000781f12fe08,
    0x7c08001f020007c20001f08000d84b81c0013947c20001f020006010e4c0007867c18001f26309000260d40530e7c08000b0cf830000a1df060001857240000b022c1be04000f840001433e12000442ce4df080003c40000f087880000e2f80fe08,
    0x0f810003e04000f840003e10000208f038000d0af847c08001f020003c48000a04f860007c240005827c09e240013920000c09f06000f890000704f819c90001f08000f848000b065843c4800161ff07000160e71ef840007822e13e07,
    0x3e04000f810003e10000f840004427c100008ca3e11f020007c08000906f850002209f0a000384f8200019952c43e040005027c28000f0e000f038000a14f813c38001f080001857c24000e869c9be10001f07000120df087870000c57c11e07,
    0x1f020007c08000d0a789000122cf0e000184f81c00138e3c4be04000f810002e15f040003c40003c10000147be04f10000301be080006037c10000b15e07000121830670a7c08000f080005c55c240003021c53e10000f880000608b0ef84000681d91fe08,
    0x1f020007c08000f120001413e10001f090001609f027890003e040005057c20000f10000f04000100938e1809e20000f830003e0c000a12f03800272478a7c08001f06000f8480026227031499e24000f880001215d067880000e2fe13e08,
    0x7c08001f020001c23e0c00078800078200007097c09e20000f810001614b080002429e1000080af03800232a7877c080027260004c13e0c000f93000360661d3930002815f060007c9800271ca839c98001f100000419c14f047880001e4e40fe08,
    0x7c08001f020002c1ce4c00058b7c18001f263090000214f0738e7c08001f020007c20001f08000984f81c0002856c23e04000d037c10001a06f82000142df14000781be04000f84000342be120003413e19f080003c40000f087880001629413e08,
    0x0f810003e040006827c18000d04f830003e2bc100005c11e29f020007c08000a04f850000a15f08000e0466380007843c63e040005867c18001f0a883000362bc100003413c0cb0af810001e10f06000484e6380002027819e1671c0007838000f047053c3800021de07,
    0x7c08001f02000141be14000787000781c00050a7c09e1c000f810003e10000f84000182391e000201b611f020009c98001c0cf820003e4c000e816414e4c000f840003e4c00028a7c24e4c001f070003a09f08787000062df27c8f,
    0x7c08001f020007c18001f060002857820000f831051e04000f810002a087280003c38003c0e0002c33e04f0e0009c98001404f850003e4c000d812c44e4c000f830003e4c000a847c1ce4c001f070000209f06787000142f411e07,
    0x3e04000f810003e14306000542ae0c000808f038001e0b38e7c08001f020006023e080005837c10001e15e080003c0cd10f810001a15f040006023e08001909f0380011083907c08001106f820001e4c000e829c98001011f070003015c046849c70003c0ef93,
    0x0f860002a15702000542ae04000f860001c2bc0e0001848c04f14d860001209f020002413e04000f86000182331c0003413c05c06f860001209f020002c11e0c000f0af038001f062143c50000f160003c58001b025883c580039160003c2b618f160004c7182180e78b,
    0x3e180005847c08000b08f810003e18000f09ccb8001f049847c30000904f810001209f020007c30001d15e070003c14e14f860002c11f020007413e100007940003a16728000281665c00078a7040001902d02c8b9e28000907cc88001f049847c30001f14f94,
    0x7c30000904f810004e48000f860007c48000f861c4ce480013940001209f020007c30001f280003c31a067280007c28001f0a0007ca00007265817c28001f0a000f890001202f859c9000120ef950001e10e0cf850000425f29f12,
    0x3c197020003433e04000b847408000f04f840002820f2a0000812e19f08f810001209f020007c28001f0a0007c50001e0518f7c28001608f810000609f0c0003ca0000406f819ca0001f0a0007c50000f06f017c2800070f39000006089107867c28001f14f94,
    0x3433e040002819c70001f080007c2000031de070000440804f817c20000904f810000815f020000c13e180007940003a16728000142be04000b067c28001d15e070003a15c0338e0003e1000068a704000272478a3c2000130e796000300dc047876c20001e12f94,
    0x4e500002819c70000506f810000c14f0c0007ca000061330e9ca0000a04f810000609f02000301be08000f940003e08e033940000609f02000301be08001409f038001f02a825430e380007840003c27e240003c0be10000c0e7c38001f04f840005c25c10f94,
    0x3433e040004827c08000b065810000a09f06000304e6380006023823e0db020002413e04000b047c08000304f860001e50000e859ca0000e06f810002609f060007c5781c000382542aa19f060005c22e0c00058af040000f18f013c5000170e7960001608b0c9853c40003c0ef94,
    0x9ca0001b06981000160cb02000182be0c000f940001a0df033940001409f020007c20001f080007ca0001f04a849ca0002726000181be08000f93000360450408d9c98001f080007c98000702b849c9800071df0d0001635504f840003451f27e08,
    0x3433e040006837c08001608f810003a19f080007c51820000f851842e047140002813e040001827c08000c06f820003427c0e0007c3245df040005011e040005037c10001425e070003e04f147890000c0df04000b897c24000d827c08e28000b157c380016067864823e08000f94,
    0x542ae040002013c4800070af810000609f0c000584f820000781ccace440013920003415f020003c58000f160007410e48f160007c20001f08000f890000306d849c90001f08000f84981c00128e7c2be10001f0b0001a09e0878b000062b42278b,
    0x0b0cf810001611f020005c23a0400078b0001e2c0009825833404f160002413e04000f850003e140015097c500017033907c28001108f810000a09f080007890001e021049c90001f0a0006c5781c00118e3c6be14001f0b000260a720f85000081f811f12,
    0x2a157020000c13e0400078a0000e0970a0007c50000f132943c50000904f810001209f020003c58000f160006c09620f160007c18001f06000689781c0007049c93e0c000f830003e2800138e7c19e28001f0b0001620b0678b0007820b1478b,
    0x05847c08001f0c0002c13e04000f86000281cf180007413e0df0c0002413e040008847c08000504f840000c34f160004c22409f0af810001c0df020007c3000181078c0001615f06f860000a09f08000d84f81c0006026823e04f12000605ce20000f043c5be18001f12,
    0x2c23e040004827c08001108f810000a09f080007890001e021049c90000904f810002c11f020005811e2c000f8a7038001004b86540e658000f850003e140014107c50000f033937c28001f0a00034a781c00038e4c0be14000f0b3c3800160678b7c28000f17f12,
    0x1c19f02000341be040006857c08001106f850003c48000d85480ce480005027c08001f080007c2000040fe110003c09f02f840002808f02000281be08000c089c68000f0cf819c98001f08000303ce34000a010c1ce4df080000441e340013917c20000f27f12,
    0x13920001209f020001813e040003839c88003e240001c14e467240002413e04000d811c9800060e7860007c48000a863808e32724000400ce5000048b7c30000a12f8a0003e054052133c60000f0a0003c9f81c00138e7c28000f193880002209f0cf850007823c0ff12,
    0x0e15f020001c2be040009813c480012047880001827c100003c54654f10000682be040002013c48000704f850007c24c0e000702b80970278b0002a047280001c13e1400038a3c58001c04f856409e2c0007840001c27c0e0003c0be1000068bcc40000f10f840007c24f2bc90,
    0x1c2be04000d057c08001f080007c20003425a080002a15b02f840001e280013940001614b060007c500015063913c50000b04f810001219f060007c50001f067013c50001f080007ca0000d04e849ca00013113870001e35f0af840001e2d120f8a,
    0x1c2be04000d057c080015023940002819f0a000a04be280004872c2ae04f160002813e040001827c08001806f820003c2ac100000809a0df053930000609f02000601be08000b8af038001f043879c98000f080007ca38200007817c2000172198d0001e21f080007c52022c0fc8f,
    0x5c23a0400078a0004e500002827c28001f140006c24850f140002413e040008847c08000504f840001827c100007c22c15f020007c18001f060007c5000271cf833c50001f060007ca0001f064019ca000070f9880001234f10f830006241528f8a,
    0x03027c08000604f810002a047280003c20000d29e070001e05f080003c48000b04f810000e09f06000f848001e0630c3c480027240001c13e0c001f090001c0e5247890003019f06000f89000150cf839c9000290fe0c0002215706f84000301fa25f09,
    0x2604f120001009e240003027c08000f08000384f81c0007817c20001906f810004e500005027c28001f280004419e2a728000142be040003827c28003c13e070003e0570b3910000e09f0a0007ca000050470b140ce500018073cb0000c04f057c20001e12f94,
    0x4c09e240002013c480015023940002c14f10000384f81c000c812c48a50f100000c13e040001827c0800090478d0005027c100007c14e4cf1a0000c13e040004823c68002a13e070000e1df053930001c1df040001453e50000705085be09f02000604721c000f84000365321df09,
    0x7c2000030cf810004e48000f840007c48000d84540ce480013940000619f020007c20001f280007821e067280007c28001f0a0007ca0001b0a6089ca0001f0a000f89000071c9817c28000f206070004e4150af840001825f29f12,
    0x5408e50000a853c080027240001c1be14001f12000300cf026889c90000304f810000609f020003c20000a12f940001e05f080005011e040003037c10001121e080002e065273900000c0df04000f89000150458d9c90000f206070004e45f08000503b03df27f12,
    0x5408e500002057c0800050af81000120df0a0001c6781c0003897c2ce380001827c08000304f810001e10000f947040000f02f840004e4c0003037c10001f260001c2ae06726000181be08000f930003409406e019c9800111de070002c15906f840007c25f27e07,
    0x2c196040002057c08000e06f81000160cb10000503f820001394182ce38000f840002808f020007c20001629e080000808e02f037c200014047810003e10001c093c6000180b3947c20001106f820001e4c000e829c98001411e07000360c31cf840000c30c0ef93] = some [] := by
  decide +kernel

-- p = 47, a1 in [6, 6]: 1140 prefixes, 37 bad tuples
theorem c47_4 : mainCheck 47 6 1
    [0x07039970002215f02000442be040001823c58000315f07000240b32ab859c78000304f810000609f020003c30001b11f070001e31f0c0009c80000504f830003e40000204780c2567200001413e0c000f90000020841eb819c80002015c8b0004254f12f860000a2be0ef90,
    0x0f860002e15702000ccb8001f0c000f8b8000522e86ccb8000f0e0003c22a04000f860007c1c000d817431e1c0003847c0800271c000f838001f025053c38000f04f840007c5c000f849c9665c000f8e0001a0de0d38e000481de2fe0e,
    0x0608f810002e15702000ccb8001404f850007c5c0011944cae65c0001827c08000304f810001e18000e901838000f18f860000609f020001413e0c000288f838001e0b3939c70000504f830007c5c000b857c0e65c00010a9c48000f18f86000685cb20789,
    0x3e18000b855c0800332e0007c30003e2e000148ba1b32e0002413e040004827c08001f0c0005447c1c000b013c3be180004827c0800271c000f07000312d3939c70000b047830007c5c000f02481e65c000f8e0003c1a72338e0007237e2fe0e,
    0x3e180002013c3800332e0007c30003e2e0006c3245732e0002413e040004827c08001f0c000787bc1c0003019c7ba18000f850003e14000a08f83800190318f7c28001f0a000f8b8000c02f85ccb800211398a0000609f0cf850001627e2f994,
    0x0e0732e0003c38000304f81000040a722000f838000b152943c38000304f810000609f020003c300018207890001e31f0c0007c18001f06000f838001b04d833c38001f060004841e44000605ccbbe0c00018acc88001f06f860001e29329f07,
    0x1c0e65c0001827c08000304f810001e18000e901838000f18f860001209f020002413e04000c841c88001e1ef070001a0950ae819c78000b06f810001409f060003487c1c000d853c6be0c0005027c18000511f0f000024dc06f853c080003159910000659f0c0003451643e0fe16,
    0x0381ccb8001906f81000320df02000386be0c000e901838000a068819c81e1c0005027c08000a04f81000162df040000c57c1c00008e7c1665cf0e0001811e040006847c100017119070003e0df0af810001a11f04000304be20000f837c2be0400148bf060001f0c0005c83c5d310d07,
    0x0f0e0007c30000b0338f0003e18001f070001404b1a7870001209f020004409e200006823c68003e0e0003409634f0e0003c13e04000f86000743dd100005013e04510f860001e0c00068a7c40001708d027c18000c1b98a000160861cf830004648f15f07,
    0x7c30000904f810003e0c000f830000c23e0e0008c72a19f060002413e0400138f0003e18001f0f0000a0570d38f0003815f020002c24e50000808f838001f0ad819ca0001f06000f878001f08f839c7800181d3890003209f0cf830004a4be0ff0f,
    0x1a0df02000341be04000f850003e14000488f07000180338f7c28000a04f810002808f020009ca00033280007c0aa127280005011e040005037c10001e0e0007011a04f0e0007c2800151150f0000e2e720f850007c50000b869ca0003229f07,
    0xccb8001708b810002a117020003c13e10001f170000a25d0d9970001209f020007c28001f0a000f8b8000c02f85ccb8001906f810004e44000791000360cd022849c88001f0a0001441e24000e823443e14001f110002c09e0b391000185cd12791,
    0x19970001209f020002413e040009027c30003e2e0003c39e2332e0002413e040004827c08001204f860007c5c000f02743665c0006019c78000707391000241df100001412e0472138f0001e140005077c40001006f017c28002217c8a0002c19a04f850003221e1ff17,
    0x5c22e040001827c08000b04f810004e440007910003e043133910001209f020003c40000504f840003e200004013458a10f100007c18001f060002457c1c0007872c5be0c000f830003e200006033439e20001f110003e0d5093910001c1cf10791,
    0x0b845c08000904f810001e200004827c18001f100002009a2c5087880001209f020000c23e040013910001e440007896009212722000381be040009827c1800260f38b0001619f0738f0002815f060007c40001f0ab013c40003e22000041ae083093910007055f10791,
    0x5c22e040004827c08001906f810004e44000791000360cd022849c88000904f81000320df020001813e18000b08f83800271cf863c38001f0a0007c28000c0f98c000020b32e6017c28001f0a0004047c1c000b037c0be14001f110001231b0b3910007c1d610791,
    0x01827c08001f0c0007c18001f060004841e4400028accbbe0c0004827c08000f0e0001c12e14001f070001621f0a78700016067200007c3000031198c0001e04720f860003e0c001f070000c14f067870002a333120002810c16622f830000e27319f07,
    0x0609f020009c78000a027870001409f0a000f878001f0b38f0001209f020000409e1c000a027c28000e11f070003e1672878b0001e09f020005013e14001f0f000300672138f0001e0c000188f838001708d027c18001e14609000162df06000c83ec3c31678a,
    0x0b0af81000665c0007880001208f120007c4000070d9973c40000f023870000204f0e000581be140001073c48001d027893c38000604f81000120df0a000f8b8001706f85ccb8000f080007c40001004d817c20000c15f090000e38404f84000781fc2ef88,
    0x0708f810000609f020002c13e040009847c18000b11f170003e1332e78a0003e14000f844408001f0a000f070000912e859c70000b06f810003e140005083c50000a10f837c28000f087830003c1c0001036c09e1c001f0e0001e09f0b38e0000a24e15f07,
    0x0f840001609f020002c13e04000f840000e247100003c49635f08000502b6040005057c08001f080008462e200005857c0be100005837c08000304f83000162191a0003014e3ce0a7880001209f0a0007838000206d813c38000612f8d000300f32af840004a2d711f07,
    0x3e10000c837c0800120cf810003e1000150f5c40000906f817c20001906f810001e1c000f840007c1c0005845c09e1c000f850003e1400038a5c40001606f817c28001f0a000f838001f0a38a3c3800281878e0002c09e0af840001e27c1df07,
    0x2c13e040005827c08000a027870001e09f080003039e24000f857c21e340007880000204f0e0001413e10000f880002e04d1a7880001e09f020001413e10000f880004e3da027880001e0c00018af8380023285827c1800191af890001214f18f830006838f22f88,
    0x2c13e040007880003e0c000f830003e200007866c19e200001847c0800271e0004c13e14001f0f0002009f088819c78001c0af810003215f080007c40001f0ab013c40001f06000f878001b0cf839c78001c1af890003609f0cf83000781f41ef88,
    0x320df02000182be040002837c0800090678b000341cf120004019a04f167870003e100002837c08001f080003c40000f087880003e08000f82000601cf12000382be19f040007c1000160f38b000160c10ab817c10000f1348b0001810f12f82000062c312f88,
    0x320df02000641be04000f850003e1400038a5c40001606f817c28000304f810002808f02000241be080008883c48001f08e813c48000f0e000241be08001f070003e04a064043c38001f0a000f838001d0a9823c38003916f890003e08e16f850006631c11f07,
    0x05827c08000b04f810003e0c000f830003e40f140004812418e02f830003e111020001c2be04000c857c20001e0e0001023604f0e0002c316040006857c20001011e0e000061940af847c08001f060001c42e40000e869483e0c00090ecc48000f133937c18003c1df07,
    0x2c13e040005827c08001f060007c18000311f0f0002419f02f830003e111020001c2be04000c857c20001e0e0001023604f0e0002c316040006027c3000121198c0003c05f0d38e0003e0c0007098c60001c0b30f7c1800131338c0003218f18f830002a40913f07,
    0x05832c08001f08881000160df020003c21e0c000b08f07000120cf846c1be040001827c080006047810002e0df040001444e2c0002817c14e50000a023c08000a08f820001a227160003c21e31604f81000060db040002c46650000206742be0df04000545e6240008047c14e50001f07,
    0x1f060001c2be040005862c08001f060001c42e400009849c83e0c0003023c080006047810003e0c00050a3c48000a04f81384be0c000a023c08000908f820003c1c00060c7809e1c0004847c10000326789000380a424f867c08001415c890001008c0c7893c18003c1df07,
    0x2809e1c0000813c38000f04f810001e0c00018af838001708d027c1800130af810001618b020001423e14001d0f783800070cf859c78000f100005c23e14000f880003208f1a7880000a11f0a0007c4000170338f3c400019133920003c10a1af830005c1e724f88,
    0x2c0ce3c0008813c40000f04f810001e0c00068a7c40001708d027c18000f0e0002c316040005027c28003e0e0007c33404f0e000702be04000a027c28003e0e0003059e20f0e0005013e140003897c40000b020843c61e20000089e498000f0cf830000e49311f07,
    0x0f830000e15f02000702be04000f830001629f100002c09e15f060001811e04000a023c08001f060006c40e2c0001046c0b409f060005011e040004847c10001e0e0002831e04f0e0000c31e2c0008089c9800100278b7c11e200004893c580027227897c18002725f07,
    0x160df020002c1be04000f850003e14000388f87800271ef850000c08f020005011e040013940006650000588948ce50000a023c08000306d820003c1c0001016c19e1c000f850002a22a1e0001c5ce41f0a000f8a0000704f859ca0003229f07,
    0x0f830001618b020003c40001f060007c40000605390741800271e0000c0e658000f830007c3c000f847c1ce3c000f850003e14001f0f0002209f0b38f0003e14000f880001605f0a7880000a25f240007022a0860af830001a27e1ef88,
    0x180671e0006009e200006837c08000f0a0001c53a200019957c280014047810002808f020001814e480006897c40001b028829c94e40000787000220b32a000f838000f112103c3800050c3940007c1c00130fccb9e1c000f123050000f14f850001e22725f07,
    0x0f85000340df020003c38001f0a000f838000516e8548b9e1c00138f000340df020007c28003e1e0005c1ae11f0a0007c10001f04000f878001b073917c10001f04000f838000710f823c38003623c89000040dd0af820006631e1ff07] = some [] := by
  decide +kernel

-- p = 47, a1 in [7, 8]: 1785 prefixes, 51 bad tuples
theorem c47_5 : mainCheck 47 7 2
    [0x0f860003e18000f850003e14000507cc50002728f867c28001f0c0002c11e0c00078b000722c000383286ac18f160009c70000b047830003e380007887034e38000f850003e380003089c9be14001f0b0002a0de0a78b0006628621c8b,
    0x0c11e2c0008049c8800332a0001c0be10000f950000204d0858bcca8000f0c000480be0c0009017c18002015c8b0000a06620f860002405f06000480be0c0005889c48001f06f860002805f0a0007ca8001708d83cca8000311989000380cf167890001a2172bc8b,
    0x7c30001f0c000cca8000702f840003e540004047c36654000f860001608f060003c580039160003c2b618f160002413e0c0004827c180002127880000208c1938e7c30001302f840003e5400128e3c6e654001f0b0003e1060a78b0003e5721bc8b,
    0x01823c58000f059970001205f08000240be10000a87e458001d0a4017c24e500007860002405f06000480be0c00100ae4580011039957c30000602f830000c05f060004c3f830000f827c300027200009c8000100a601ccace40001e100003609f033900000e1f917390,
    0x120b32a0003c30000304f850000609f0a000443ce400002819883e180006819c700009039950001e2c001c8b0003e10f0e78b0003e0c000f830003438f100007c1be18000f830000a1df1c0005c0ce4df06000f85800120af833c5800171dc8b,
    0x01823c58000f0c000480be0c0009017c18002015c8b0000a0712cf860001c04f1a0007c28001f0a0007ca8000f0a388cca8001302f830002605f06000583f248000f027c1be18000f850004e400000817c2e654001e100000205f0b3900000621f2b390,
    0x09853c58000e0ef830002405f06000480be0c00190de4580016027039881e2c0003077c10000d08f820001a11f04000283e628000e013460e20f14000340be100006817c20001a29e0c0003e180001817c1800120f98a0001e21f0af8300048239140002c1be14f140008c49a57c1998a,
    0x120b32a0003c30000304f850000609f0a0000c3f8300007892c13e180006819c700009039950001e2c001c8b0003e10f0e78b0003e0c000f83000121fc180007c1be18000f830001e1df1c0000c3e655f06000f85800271ef830002c1df1dc8b,
    0x3e18000f860003411f060006823e0c00058e3c40000f1b18e7c30001f0c0005c09e1c0009819c90002712f870004e50b0ef860000c0df04000181be080010897c3800231c5827c30000b065820001821f0e0005009e0a5287870003c2c0008163c58003925c8b,
    0x7c30001f0c000240be100019970004e5c0006844c3665c000f860003e14000f85000241f3140000c13e19f0a0009ca0000f02f840007c50000a827c34e50000f850007c50000f843844e50001f170003e14b119970004426a29397,
    0x0f860003e180003013c680015033920000e239240003019e35f0c0007c3000150238a0000608f14000483e628000f829c73e18000d013c680002033910002c1f9240005c14e48c1a7860001e14000587cc50000f14f850000a239140001c0cc45f0a0007c39a2212398a,
    0x240732a0003c30001202f830002405f060002c44e24000f837c30000502f850003a09f080009c880033220007c13e127220004c0be0c0009817c1800060ff140000659f0c0002c0be0c000d953c40000e02b044c1e654001f110000e0c7133910003c53315991,
    0x3c1665c0007860000c05f06000180be0c00140b9c80001f04f8600002167220009ca00009039970007c50000302440be167280004c0be0c0009817c1800120f9910000659f0c0000c0be10001f140002a11f073940004c23c200007c2be12720000084b61fe29e0c,
    0x251c78b0002a067240007c18001f060001c3ce2400030d9c94e45f06000183be080006817c20000d02f840006628f100007424e46528f820003a05f040003c60003c180007811a04f180007c1800130f3890000a115047097c18001f18000781be10f18000205b01cf1fe0c,
    0x1e180008813c58001f060007c1800130fc8b0003e0df0c0006420e440001817c28000302f85000241f3220000c7bc15f0c0002c24e500007811c5800130fc8b00006067223943c58001f060003cb0001f0b3937c18003c2c0007428e25f060003c41e1c41c796,
    0x3c30000f099950002605f060004c0be0c000a879c800010083907c300019083910002605f060004c0be0c000907cc8800032cf860003e14000f850002c1f9240007821e1df0a0007c280023133900001e04c087037c28002611e10000360b32cf850006629f2b390,
    0x383be0c0000859c88001302f830002605f06000483e6440004018c7be0e722000183be080006817c20000d02f84000522fc180007c30000308f820000611f04000303e6280019959c89e280007817c1000120f98a0002e05f0af8300042239140005c0be15f060000440e1f32398a,
    0x07077c180007033910001805f06000300be0c00140bcc8800231ef839c88000d0278c0003c047060003c09e3000148bf060001f0c0007c10001f04000243f83000058a3c63e08000f820001c34f100007c24e4df040006464e200013927c23e08000088cc5084cb1fe0c,
    0x180be1800138e0003e10000f840003e380003867c24e38000f850004e50000f850007c50000c067c2ce50000601ccb0001f0a0007c70000916f859c70001f08000f8a0001702f849ca0001515c88000260dd0af840001e22e28f8e,
    0x180be1800138e0003205f0c000241be14000f8e0002e1b32f38e0000605f0a000301be08000c037c10003e1a7880001e0970d997000180df04000601be08000f8e0001e0851b38e0001e10001e145438001f04f840005c5f910000482b205f080007438a2521af8e,
    0x1205f080007c28000b025860003e1400078e344000160678a7c28001402f86000180df04000601be080004887c38000210f867c10000a06f820003e14000c878c4800100678a7c28000502f820003c50000984540ce50001717e44000061078a7c28000f0ff14,
    0x0f840003e18000f860003e10000c0e7c38000c04f867c200027280001829e1c000f840007c50000b817c24e50000f860002405f0a000f8a0000604b869ca000332c0003cb0000f0c687ccb000392c000482820d709996000163be28796,
    0x13940003e18000f860001605f08000f8a0000202b869ca0000502f840003a0470e000640ae10001f140001804f1b3940003e180002827c20002c187880003a0a51cf860001e0c0013897c380014025877c18002816f880001824d02f830003e1da1bf14,
    0x3e180007817c20001f0c0000c0be1000098a9c8000160ad040c0be180003043c10001f0c000140be080005879c80001f04f860002e15d04000140be08000f140003a167280003c0be080005079c48001f067897c30000510f900003e14f10f820006048f11f14,
    0x7c30000502f840003e0c000f83000241fc180006c30e21f060009ca0001f0c000480be14001f140002c09f0d394000240732c000140be10001f140002205f0b3940003e0c000c0e9c48001904f867c18001118f88000381271ef830003248f2df14,
    0x1802f830001604b0c000780ae0c0002817c20000a2c7880000829f0cd853c400006087820000c0df04000140be080004873c40001f0538e3c5800170ae820000a05f0400078a0001d0b3940000605f060008c4be1c000f832c59e1c0012895c40001f0938f3c58000f0ff14,
    0x05812c300012039950003e14000f8500024573140003c54a3df0a000301be080005037c10000502f820003c50000984540ce500007870000a05f040007c38000f198953c38001f0a0007c38000a1738e7c28000310f8c0000e41f04f85000023dc0ff14,
    0x05812c30000a02f860001619f0a0006c0be14000f140003a167280007c20000302f850003e10001f0d1c40000b1878d7c20001f040007c10000e1a787000061d708f820003e080012093c7800231e68d7c10000315e0f0002c0df08f82000065950ff14,
    0x0f850000a06722000140e65c000f8500072280011907c33e1400078b00012067260007c28003e160000833e14f160007c18001f06000f858000b105833c58001f06000844ce3800118ec8bbe0c001f0a0001215f0678a000061fe17c8a,
    0x0e05f080004c0be140013910002805f0a000f888001702b849c88000f160001413e100009817c20003e160007c20c14f160007c18001f06000f85800261ef833c58001f06000f888001f06a849c88000c13988000220b32af830005847313f0b,
    0x1c0be10000a063c18001408f830002605f08000106ce200003907c29619f080003833e080003043c10001408782000121f3120009c84e4a722000181be080005832c10001e1600040b1e2c0002817c1000030f989000020db045892c40000c139880002811f04a053c48003013f0b,
    0x0e05f080004813e18001391000240df08000f888001604f849c88001e04b860000c09f0c000cca800392a0000c13e1b32a0002c31e30000785000302f9140006430a2df0a0002c09610001f110003e0a6273910003e540009957c28003a17c95,
    0x1302f850003e18000f860001604f0a000884f228000e819c8ba1800078b000140a7220001c0ae14001f0b0000e1df0a78b0003e18000a027c28003e1600088bba18f160003c18002e223880002610702f830002c2a70e0004008e29f06000404841fc21f0b,
    0x09817c28001f0c0007c30000b027850002c48f0e0001c94e45d0c0003c58000a053910000e0570a000f85800070ef853c58001f0c0005013e14001f0b0003e1160c78b0001e0c000a923c3800080338e7c18002e1ef0a0001604e14f83000785a71df0b,
    0x1302f850000219f0a0007c18001f06000144722800128f8cabe0c0007067c10000902f860000a05f0a0002451e1c0013919ca1e280005847c1000100af820003c2c0008163c58001f060008c49e1c000e819c8be0c0010099c38000b045877c18003c2df0b,
    0x3411f060007c28001e02b830003e1400010c9c4000322a70a7c28000e0cf820000c0df040002c19608000f0b0002058f160009c90001f0a0007c9000150aa829c90000302f830003e48000f835414e48001a09cc40000f079157c28001f25f0b,
    0x140c7830001e18f0a000180be0c000b817c18001e1600040b1e2c0003855c20000602f830001405f08000246663c00060c5424c4671e0007c10001f040001c3e63c00018f8489c19f040007c10000e227870001005c08d067c10003210c930003c0d60af820002424b0ff0b,
    0x240be100009027c300027240000c0be10000f920001c0df0d3920002409f0c0005811e2c0000817c2000050fc8a0003e18f1678a00004067220003c28000511c8a0002c19a04f850000a05f080007c90000f165829c90001a12f8a0002a0890ef850007859f2588a,
    0x1202f830002409f0c0004c0be0c0005817c18000c247870003c0f32e78d0002409f0c0009c88000f14000e450001a063113c500009033920001e14000f174c4800160cd027c28000a02f830007c44000f019494e44000f8a0001204f10f85000121fe23c8a,
    0x09027c30001204f8600004067220005809e28000288e450000808b86ccb9e28000f025c3000060e7860000a067260006861e1c000b06cca9e3000048b7c30001f0238a000161f9140003c32c08713391000160732a0003c64e200009027c0ce4a722000549e61c000f85000045df19c95,
    0x2823e180004847c300002033910001e14000288e450001f0c40a7c28000e0cf820004e480004837c10001f240007809608617392000140df04000241be0800088acc48001f0d9972c48000702b820003e480009837c14e48000f09cc38000f14f850001e1e728f92,
    0x3e100013910000c05f0c0007c20003e22000543360d704f840000c09f0c0003c60001f080007c6000060e2863c21e30000f850003e14001f11000403df067059c88001f0a0007c60001d02b053c60003611c870001a21e0af84000122ae22f8c,
    0x7c20001f0c0007c30001f08000b859a1c000a023c33e10001391000061df0a0007c20003e220007c12a127220007c30000b02f830007c44000f864c1ce4400199600078580007813c2e6580007960000205f09996000141fe23e16,
    0x7c300027220007c30000b02f830007c44000f864c1ce44000601cca8001f0c0002c0be0c00090bcc48001408f837c30001f0a0007c28003e2200024636167220007c28000f0e7930002c0df0cb850003821f120004809410f12f85000542cf27f11,
    0x0a09f080009c880009033920001604f08000f8880017093910000c09f0c0001839e1800199500072540005813c4665400048b7c30000b025840007c44000f829c7ce440007850004c2df18000200ce49f0a000f8a800132af850006626c23c95,
    0x7c300027240007c30001902b840003e48000f867414e48000b023c58001f0c000ccb0003c2c0001c5361b32c0007c28001f0a0007c90001a02f859c90001f0a00098478400003836c33e14000f960002605b0b9960000c2d525e16,
    0x1f0c0002814e44000f860001e0c000a0b3c38000b0218b7c18000902f850003e180002847c28001f240006c0be1a7240003409e200003815c2800030e78d0002a05f0b3910000a11f0a0007c90000d08f869c9000030f3880002004f1af830005229f25188,
    0x7c30001f0c000080ce44000c811c80002611e100001a26722f860003e180004823c600016053900001630b0e0009c9a655f0c000640ce44000902ccb0002e23c8a0000a0cc033937c30000f0a0003c64e200004019c93e14000e901c38000f06f85000784792be10,
    0x0f860003e180001019c8800160538f0003e48000e837434e48000f86000240732a000301e654000f8c0002c0de0c78c0003206722000780ba0c000f8c0003e0cb0c78c0001e14001f11944000050468d7c28000f1f3870003605806f850001c1db24f8c,
    0x0f015c18001e02b830003e14000f85000522a7100006c0ce45f0a0003c580027240000c0be0c001f0b0003e0d5053920000611f040000c0be0c001f0b0003e08b0c78b0003e14000f920001c11f0b3920005c2330e0001c3e659f0a0001077c2d525388,
    0x02033910000a21f0c0002c31e300007850001e327100001483219f0a0009c90000a06f820000e057040007c90001306f829c90000a06f820002608f0e0007c9000110c6071464e480001943c380016167870000e0db0c68c3c58000511c870001e29f0a0001058621f24787] = some [] := by
  decide +kernel

-- p = 47, a1 in [9, 23]: 3060 prefixes, 53 bad tuples
theorem c47_6 : mainCheck 47 9 15
    [0x0f850003e140006013c4000050478800028273100003440e41f0a0007c2800040278b0001804f1200030578240002023c09e29f0a0002c09e2c000387ccb8001e153870000e1cf16f850001e1000068bcc40000f10f84000261f910000040ce39f08000943ac29f21988,
    0x0f850003e14000f840003e10000a8bcc4000110cf857c20001f0a000240be0c0004817c18003e14000341080d50a78a0001205f06000240be0c001f0a0000604f0ef850003e100009889c3800271f3147c200003199870001a1b32ef840002c2f91df0a,
    0x1f0a0007c28000b0278b0000e1f32e0007854e1c0003873c5be14000f85000300df04000601be08001f0acc4000120240a8c7be14000c037c10001806f820000a2fe14000306ca3a41ef850001e10000b90cc68000f10f840005027e1c0002433a05f08000983f429927c8e,
    0x3e14000f850001205f06000240be0c0004099c380003027877c28001f0a0007c20001f080004c472380001887c2be100001817c18000302f830003c280007853c50001f08000605ce1c000d015c13e10000f09cc38001a02b827c20003c29f0a,
    0x0f850003e140005819c780003027890007c280008817c29e28000f850002c08f160005024e38001f0a0003a15e0278a0003605f0c000300ce3800060bcc4000231c6897c28000f06000f878e2c00058b7c18001119f09000162150cf830007c28b23e09,
    0x1a067200003c50000c0338f0001211f02000f85000091af012c59e28000a819c7000332a000140ce4c000f950001c08311193cca800130338f0002a0671c000f850000f0e18e3c50000e093910003e540007012c3e25b32a000549e61c0003067c132119033930002223927f0a,
    0x0c027880000a05f0a000140be140007840003c2b3100003c43e10000a017c28002720000240be0c000f900003a0722b3900001205f06000240be0c001287f048001f0c78b3c48001202f860003e40000b067c2ce40001508e438000f10f840006234f2cf90,
    0x02819c80000502f850000a05f0a0003c20000f213870001e31102f84000180732a0005013e0c000788000662000038a7c19e2000078b0000e09f060007c58001e0618e3c580012039960003e2c0006039c71e2c001f080002a0432cf84000421de17988,
    0x0c027880000804f160002c09e2c00078400060273100003c43e10000f850003e140002823c40001f2a0006428a4332a0007c280011027870003e54000182100ce39f0a0002411e30000f0a9c38000e053907c28001611c87000060470ef84000385711d387,
    0x0c027880000a05f0a000140be140009813c400030139880000219f0a9959c80000c0af82000300df040005c09e34000609cc4000071f3903c68001806f820000c04f1a000605ce1c000f821008a34f16000480be0800070a7c8000040cf833c2be08000c08e438001f080002c5aa43c1398d,
    0x7c20000c039950002615f060007c20003310000781bc15f08000642be08000c857c10001f08000983f8240001879ca3e1000078b0000a05f040007c580018045893c58000502f820003e2c0019977c11e2c001f080003810d047880005029f17988,
    0x3e10000a017c2800090a7870003e100009889c3800271f3147c200027200000c13e18000f840003e400000817c24e40000f830003e0c000f900000a05f073900003e0c000e0a9c3800302a58b7c18000b29e070001a09508f830006827428f90,
    0x0502f850004e400004817c18001202f860003e40000b067c2ce400006057c10000a0af820001e10000f0b9c38000f10f840000c0671e000140be08000f90000160e5273900000a05f040007c5ce1c000d83ccb4e4c000388f098000f10f84000523a324f90,
    0x0a05f0a0000c2b60c0009856c1800180cf830001e43c12000440be19f0ab830001815f04000282be080007840001c29f200003c43e1000138f0000a05f04000f878000e0af839c78000502f820007c3c000c067c1ce3c000e0cb038001f04f840007827e1f18c,
    0x0a05f0a000140ce4000078b00026067280007c58000b132923c58001402f850002c0671e0003c20000e14f900001e21f080007c10001f04000787e6200002839c83e08000f820003e2c000b813c11e2c000594f038001f04f840002623224f8b,
    0x500be140001817c20000b027850001605f080007854e1c000f847c29e300001817c20000702b8500032057080001c3e62000068184a1c2cf100005013e140002827c20000c139880002208f02e857c20000f06000b87bc2800058b7c18000711e070001e19f06000445d826c29988,
    0x2805f0a0000c0be10000f830003e0c00090acc40001a027887c180014087820000a05f0a0009ca0003c28000540be167280003c58000502f820003e2c000f862c41e2c000f830003e2c0008017c19e2c000f940003211f073940007039f17e14,
    0x09857c180005033900001e2c0001817c18001f160007c31620f160007c20000b0a5830003e1000018ccc4000160b38f7c20001f040007c10003e1ee090000216720f820003e08000f8b0000a1df0478b0002823c0e0005c1a210228f820004c1f926f8b,
    0x02823c40000d0ef85000121cf0a0003c2000130fc88000020671cf840001e240005852c18000704f830007c240006813c61e240009857c18000704f830007c24000f835c31e24000c067c1800130f18c0002405f0c7851c1800290fe0c0002818724f840005c3be13c88,
    0x1411e200006013c4800070f9970001e10000987e44000010338e7c20001f0a0007c2800160278800018279100003c44a51f0a0007c28000c039960007c2730e0000c1ce39f0a0005408e5000128b7c50000e1468b7c2800010fc940001c34f16f840003c39f15c88,
    0x05033c40001606f85000120df0a0004c09e20000987e440000f0a7071c71e24000b857c10001806f820002e04f1a0002c572200007829c99e24000c037c1000060278d0002c2730e0006c2ce38f1a000480be0800048af870001c02c027c2e65c000c08e438001f08000403fc2722bc88,
    0x0f840003e14000f850003e1000098ac440000f14d057c20000f12000601be08000f840007c240003822862c10f120007c28000502f820007c24000a037c29e240013940001e50000c017c2ce50001c940002c04f093940005c27810794,
    0x2c0be14000a857c20001f060007c18000727c880001a15f0cf830002810f040002c0be140002817c10001f2660d0003e09f033930001605f0a000140be08001187f090000d147883423e08000f830000633c24000702be19f060002439e48000f847c13e0c001f09,
    0x7c20000304788000261a7240007c20002413c880001e36624f840002a04714000480e658000f840002c25f140006c31629f080003c2800100339000068279100003c53e14000c819c90001a12f8a000360930cf850001e40c0e0008c8ce49f08000804ac38f29e12,
    0x0387ccb8001f0a0007c2800180278800048279100002c5e65df0a000601be08000c037c10000f08000a04fc38000486740be10000f850000a05f04000884f220000b83987be140002817c1000110fe0d000220471d3932c28000f206070004e45f080008c3884fc25e0d,
    0x0188ccb8001f0a0007c2800050c78c0007c380003067c2ce38000c037c10001806f820001e10001717e44000090ce817c20001f0a000140be08000f930002005f0b3930000a05f04000f8700005033931c70001811e070002409702f840003e4f61d987,
    0x0302f840000205f080003c28000502f840000a2b9100003c53e14000c037c10000906f820000a05f04000b84e61c000b82ccbce400004837c100027280003ca0001d0ce849ca00006053920003c2730e0003c53e14000f9400006427253940003c27910794,
    0x3409e1c0001817c20001f060007c180012139870001e1df0cf830003e14000f850003205708000485661c000b84346be14000f850004e48001e120001e10f0b3920003e0c00060af848000302f857c18003e24000380be0e724000848261d011e12,
    0x06047c18000302f840002405f060009c90003c240005833a0e724000040be100009017c1800050338f000642730e000781be18f120003c28000502f840007834f14000541121df0a0005814e3c001e09c440001202b037c28003e240001843a0e724000c03f259315e12,
    0x01817c20000102f840002c04f14000140be10000d097c50000a08d02ccb4e4800138e0000a06726000140be10001f0e0003e08f0f38e0003e047140004816658001f0e0003e10c1538e000160732a000c84be4c000f850000c2fe0e000700e45632d392000462fe1d987,
    0x050f392000240732c0003c28001903392000183b30e0005009e25f0a0007c20000306f820003e1000028be440000f0c7827c20000f140007c20001f140007408e19f080001c0ae08000f8a0003018706f850003058f100007c08c45f080005077049715888,
    0x01813c4800060278a000180671c0003c18001b14f090003404e14f830003e14000f850001205f0c0003057c240009863c6be14000f850001234f10000785661c00130e8c9be140007817c30001413c880002a18f12f85000061e7100004009e35f060001c9f425b15987,
    0x09017c18001202f830001e140002839c78001d14c880002405606f850001e240001887c10002724000f848001d072123c48000908f820001e05f04000f848001902f863c48000702b82000242b30e0003c53e14000f92000300a7293920007047e13e12,
    0x09017c18001202f830002c04f14000240e658000c09e440001c0c882641942cf140009c70001303995000260cf10000f870000f113139c70001f0238a000120732c000f87000132e78a9c70000b039950000e2b30e0007c28002e119870001c2f32d9950003a4ee1dc88,
    0x0b013c500005033930003e047140002c0e654000b935c50001f0a000241be080004837c100006053920006c279100003c08e50424789000120df040004c11e1c000488cc380012099953c3800050c394000502730e0006c2180672938e0000a2390e000101ae0b32b392000663332b987,
    0x07850001604f120000c09e240002839c90001e139870003c0611ef850001405f080003c50000c02f840003e280004015c23e14000f820003e08001f094c38001f0c9847c10001f040007c50000106f823c50001d11c870003e1160cf820004a2df15c88,
    0x13027880001205f06000240be0c0001943c38002811c87000060540c5832c51e200003813c40001202f820002405f040003c4fc20000f840001e340002817c10001f1a000341c644f1a000140be08000f8d000380e32278d0001653c0e0003c53e0a7280004047050f1bc87,
    0x3c20000902f830001205f06000480be18001508e438000f10f840001605f0a0001c13e140003827c2800010fc940001809e0af840001605f06000480be14000909f840001804f85148ce400019960001e58000781702e658001c96000625df0b9960003c20f12796,
    0x0f080003c40000704f830000a05f06000f8400009029837c20000b02f850000e09f0a0001c13e14000087e4a0000c04f057c20001202f830000a06728000f8400025223815c29e200019960001e58000b819c76658001c96000665e7259960006020b1c796,
    0x07840002c04f10000300e658000a811ca0002011c940001c34f16f840000a08f100004409e1c0004823c60001611c87000060470ef840003e14000f850001c27e100000c09422728f850003e14000309e43800251c3877c28000919e070000e0cf0ef850007c54f1dc87,
    0x09813c40000b02f850002419f0a000241be14000087e4a000130a483ccb4e50000b813c6800060278d0002405f04000604721c000f840004e440002817c10003e220001414e3e722000140be08001f110003a0671f3910000e53314000140be0980b3940007c2171bf11,
    0x061c7890002e04f1a0001809e34000685ccb8000d24f8d0002c0671c38b3c68000f10000740be180006817c30003e10000202a604f147880003e08000f820007c200003823c69e20000f820002e3790e0000809e0cf1af820003e32c0e000442aa0e728f82000663ec23f08,
    0x0f840003e10000c817c30000504f86000521fc180001831e35f080007c2000060278d0001206728000f840001d093913c40000e02f860003c0570c000f840000c18d843c40000f060005c4b21c000d01386be0c00038cf038000f0cf83000601fc19f08,
    0x7c20001f08000480be0c000501ccb0003e10000741b610f100007c20000502f820000a05f04000f840001c086823c40000502f820004e50001c940002c04f093940000605f06000584f21c000f823c59e24000f94000425f32d394000201fa11c94,
    0x3e10000f840003e14000f850000e2be100003443c15f080007c20000502f820004e50001c940002c04f093940000a05f04000140be08000a08e438000b1a7887c20001f0a000184f21c000b823c3be14000f940001a1450d3940004c2190fc94,
    0x0f840003e10000f830003e0c0003087ca000020cf847c18001f080001413e14000787000781c000293480be10f0e0003c60000502f860003e300007097821e30000f830003e30000f835029e30001f070003a197067870004e25f19e07,
    0x7c20001f080009c800005053920003e400007843c1ce40000f840003005f0c000ccb000392c0003433e1332c0007c28001f0a00014472480011919c93e10000f850003e40001214782ce40000f960002605b0b9960001e21b21c96,
    0x2c0be10000c815c20000504f840001e0c00038cf038000f0cf8300032057080001413e100006067c28001721e070002e15f0878d0001e200003815c28001f100001059e0a4207880001618b0a0007c4000070878c3c4000050e3920002004f1af830003c31628f88,
    0x0b02f8400032057080001413e10000783000502df100003c33e0c0001817c20000f18000140be14000f8c0003608b0e78c0000a05f080005013e14000508f038001f093949c98001404f850003e30000b842c41e3000050a7c38000f0cf830001623c26f8c,
    0x0302f840000605f080007c28001f0a0003466628000806480b40df0a000140be080002817c10000f02f820001e50000c046c1ce500002817c10000f0e000f03800170858c3c38001f0a0000c43e300003907c13e14000f87000464df0a787000582c910f94,
    0x1e200002817c20001f0a0007c28001f100005c1aa14f10000140be080002817c10000302f830003e200007823449e200013940000605f060007ca0000f139969ca0001f0a0007ca0000902f859ca0002a179870000e1f32cf850002e53c16e88,
    0x0502f840000a05f080004433e100007850004429f100003c53e140002817c100027280001814e48000f9400006427253940000a05f040004c11e1c0006083038001f0878c3c40000702b820003e500008815434e50001109e438000f14f850003431f29e07,
    0x0f850004e500002863c60001f0a0007ca0000d0a2869ca0001f080007c20001f0a0003066628000603782be10000f820003e08000f9400038117053940003e08001813f038001e067077c10001223e070001804d0af82000784de28e0f] = some [] := by
  decide +kernel

theorem sorted47 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 47 / 2 → Q 47 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 23 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c47_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol47 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 47 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 47 ≤ s * x i % (7 * 47) ∧ s * x i % (7 * 47) ≤ 6 * 47 :=
  solve_of_sorted 47 (by norm_num) (by norm_num) sorted47

-- p = 67, a1 in [1, 3]: 17985 prefixes, 44 bad tuples
theorem c67_0 : mainCheck 67 1 3
    [0x0f040007c18000b0af840001e44f1e000146e63c0005921c7be08000f830006680000c859ca8003e400004d03e080005843c6000160a78c0000c2a7180002c64e5df060004829e3c001f200000c14b0858ccd0000211598c0004e5e72a78c0000e2ba4138c,
    0x1e08000f830000619f080001440e6400130cf0c8001f020007c1800140cf850002819f0a0000c56640000b837c10000b0af840002819f0a0001c57250000e849cd3e0c00078f000663c0002932c59e3c001c8f0004651f0a78f0005c8792998f,
    0x0f820003e08000b092c2000060e3940000e2b9280007c08001f040002c2be10000a067c28002317c970000a1872f0967c10001d0a7840001819f0a00068ece28000d867c23e0800139c0007870000b847434e7000079c0002a1df0b39c0007251a3de1c,
    0x1f020007c08000512f850004e60001e180003605f060007c08001f080007c400021159900003e05f060007c20000f0ef860006c7a3140007c10001f1000098546400007852c5be10000f980001c19b113980004e2f127e18,
    0x3e04000f810001814f22000302ce5400108bcc880002173987c18001f02000302be200002859cc000363d18a0000c61c06c087c08000f080007c30000715e190003e05f080007c300005179910001e1c620f84000262bc220002c3ce55f0c000b8f0e2e315991,
    0x1f040007c1000060cf830002414f1e000f908001f020007c10001f08000142be2000108dcc78001c10f037c10001f08000242be20000f2000066873400003c60002718000342360cf18000f06000071f19c3c60003e43f20,
    0x2c11e30000d837c10001b06f8200008167380008c64e28000283cce8a70f140006c1be080019a10001219f10000f90800010428b9cd6684000f890003e2400118df0c800090539a7c48001f12000f908001e06e89cd08002219e0a0001a3c718f89000306251df21,
    0x07810001211f040002423e0800139c00078700000829ce3e04000f830003e0c000f89000423e7180007c23e04000f830003e1800028b9c60001e0931b7c18001f0c000cc866480002827c33e0c000f9c000301dd0d39c0007253323e1c,
    0x0f810003e04000f860003e1800128d9c60000724f867c08001f02000ccf800090e78c0007c7c000e81481667c000f850003e1400030e9c58001c06f855c08001f0a000f8f8000e04f867c28001419e0a000381df0cf850002443e3f38b,
    0x0b0278d0006684000b847408000f0c000f908001b028047c30000606f81000667c0001887c38003e3e000541ce5333e0007c28001f0a000f908000d0a787cd08001f0a000f8f8000f247907c28001419c8b0000a1662af860000e31e43f1f,
    0x05813c68001708e810002e11d020003c30002a3d38b0003605008f860000c0df02000181be040004887c3800031538d0003e2673678e0003e14000f850003c84000605cd08001f0a0001c5664c0009819cc3e14001d0de458000f18f860006862315f21,
    0x05813c680033420005c23a040007860007c84000d814023e180004827c0800333c000143ce50001f1e000240734199e0003e14000f850007c84000d85481e684000f850007c78000981742e678000f0de458001f0af860004a3be3ff1e,
    0x7c30000606f810000c0df020007c3000051938b0003a04f20f860003e10000f840003e1800130ccc90001d02f067c20001f08000143be24000f1f0002410c0399f0001e1400008a9c58000f022027c28000815e0b000041d70cf85000042a717f1f,
    0x5c23a0400199e0000609f020001833e14001f1e0003c0734399e0001209f020002413e040007885428001e3e0006c1667c000783000121df0c000f8f0001f08f830001c1df0a000185ce28000f827c1800061bc8a0003e1cf1678a0000e2a117f1f,
    0x300e678000f830003e0c0007885428001e3e0007c1e67c000f820003e08000f860004629326000300b619f080007c10001f0c000f0c8001f08f82000061df0a0009054e2c0008817c1ae08000f990003a20e0d399000082be3fe19,
    0x3e10000f830003e0c0005857c3000271438d0004e64b26f830003e08000f820001614b12000906664c000c015423e08000f820001621f0c000905725c000c898cfbe0c000787000063f12e0001c21805f0e00088dbe34000785109be1c001f1e,
    0x03037c08000906f810002e0df02000344be14001d1f9c50001b061047c0e67c0004837c08001706f810002419f0a0009850e34000f815c2ce64000782000061df0c00030c463400078d7c1000070ee850000c2bc380003c5060df040007869228000f896c30e3c001f1e,
    0x1f0a0005c1ba04000b837408001f0a00078f800334399f0003e08000f820003e1400098fe4a8001502f857c10001f040004c3be1800018acc80000a227907c10000c0ef86000463bc360007c20001e14f900003e19710f85000402d929f1f,
    0x0e0733e000cd00000b0278b0000670f16000f900001f080007c18001f060000c2be20001f1e000060733f99e0003e0c0001857c40003e400003c94e71f060003c38003e3c0004cf3e1c000e9ccc50000f1cf87000787bc3938b,
    0x1d08f810006674000f890001e18001f1d0002675f0c0003413e040006827c0800050ef880000e2b92c0007c23e0b33e0003413e040002877c40003e3a0000c1667f33a0007c48003c3f38b0002e11f04f89000262fc18000143be15f0c000885cc29e3ff1d,
    0x66780008837c08001e06f810001c16732000f8f0000f0339bccf0001106f810003c0df020000c3be14001f1e0001e3df0399e0001e10000f860004e327140007c0be10000f860000a2f3220007c10000316f8a000322071ef860007c7bc3338a,
    0x0f820003e080005847c18001808f890004033c240007c08001f040002c23e0c00078f000723c00030b9cd3e080013940001419f0a000f8a000191068a7c1000090cf850007c5000078498e4e50001f0f0002824b2478f0002233e29c8f,
    0x0f820003e080005849ca0001808f89000642b91e0007c08001f040007c18000508f880003e64000b889cc8001f060001423e2000098af09000120c9057c1be0800139c0003e640001857c1ce70001c9c0003e21b1339c000402df33c8e,
    0x1e44f1e0000c2be0c0005847c1800010878f000642b91e0007c08000f040002423e0c0005067c38001317c8f0001e2c41ef820003e24000f890007848000c853493e08000f890007c5000078498e4e50000f920000a21f12792000066ba29e12,
    0x0f820003e080001847c18001a08f87000463391c0007c08001f040002c23e0c0001059cd0003a2998a0000c2e734f820002a15b060007433e14000f14cc500016073957c10000e08f87000222b91c0005443e1e72a000787800103c78f000602e315c8f,
    0x1e04000f830003e0c0006843c78002215c8d0001e45f020003c100015093990001611f120004c5f23c000e027c08001f060007c38003e280003c1be08000f870007c500005867c3be0c001c9b0000419f0f39b0006033e29c8d,
    0x07810000a11f0a0009cc8000f1e000e4780002153197c08000f040002423e0c0005067c38002117e120003809f020009ca0001208f850007c50000185781be0800139b0007c500008039ccce50001f0f000221273678f000202fe29c8f,
    0x7c08001f020007c18000512792000442bc240007c13e04000f810002814f080007429a1000008bf090000b08f827c08001f060003c88003c220007c11a0db020003c3800132f98a0004e71f0e0007c88000f22f87000662bc25e11,
    0x3e04000f810004e500009857c30003e280002463e0a7280007c08000210f870001e44001e110003621f04f810001221f0c0003423e18000b16cc58002530f827c08000d0af870007c50000f830003e440006041c69e3cf22000045467d72fe11,
    0x7c08001f020003c18000112f880003c593140001412c05f060007c08001f0e0007c38003019e130001a11f04f810000c1272c0001823e14000f16cc58001f04f810003e1c000f14cc60000f0cf830001e440001213c88001043e11,
    0x7c08001f02000383be0c0005857c3800111f98b0001c4ce16f810003e04000a043c18000f24000f09000090cf813c900014087830003619f08000cc618400011164819e3cf020006c33e1000090acc58000308f0790dbe0c000f920002810b1e7920004e79f31e12,
    0x07810002e0df040006c1be080004867c28001e2e98a0003a0ca0af810000c0df040009ca0000d10f840007c500007827c08000606f820001615f080004476630000f864d03e08000e853c20003e280003814e627280003ce0001e088859ce000021679c,
    0x0f810003e040005829cb8000b08f850003e64000a889cc8001f020007c18000f1a000e468000708f837c08001f060001823e14001f160000c11f06f810001e18001f160003e0df0c000f868001f0af86000462d733c8d,
    0x0f810003e04000f830000a15f0800078b000072b3960003e04000f82000061df0800078aa62c0007827c4be04000f82000261df0c000445e6280002835c13e0400078d00072340006037c11e3400078d0003c14f1678d0002629e2d88d,
    0x0f810003e040001847c18001d0cf840003c50000a04300ce50000f810003e080004857c3000101539e0001c15f0ef810003e0800139c0003e60000c816c14e600005057c20001f300007419e0a730000f8e000051af869ce0000f37f14,
    0x0f810003e04000f83000061333a000445ce740003027c1be04000f810000611f04000443be10000f970001811f033970003e0c000f850003e5c000e83380ce5c000f85000462b91a0003c13e155060004c5f834000f880006c5273af97,
    0x03877c08001f060007c18000f0c000d8ae628000f837c30001f040007c10000c0939a0003e60000e871c14e60000f820000a12734000f8ae6280003816c1be08000604ccf0001f300004c0ba0e7300007868000f18f86000366201dc8d,
    0x684be18000f830003e0c000f85000784c000f097c18001f040007c10000308f89000303f91a0007c49631f040007c1000130999e00004333160003809e0df040007c2800231498b0000e04f06f820003e4c000f894cf3e14000f98,
    0x0c027c08000904f810002e097020002c31610000f1600022113053960001209f020005c12e040003067c20001e2e98b0003e09f06f81000181df020005039e18000f974450001d06f861cc800160ef840003c533180007c3ce6e7280006c8f828000f85000062cf31f16,
    0x1f0a0005c1ba04000f840003e1000090ae47000180278e7c48001f040007c10001f0a000c45f2340001817c2be08000f82000221a7380003cc0001d033980003e10000614cc580013067817c20002617e0d0002e19f0af84000422a91ef98,
    0x06819ca0001f060007c18001f12000b8a6628000a813c4be0c000f820003e080006857c20000e29c8d000361e728f820003e08000f89000723c0008037c4be08000a863c20001e2998b0001c0c718f820003e3c000f867823e24000f98,
    0x0b837408001f120009ca0001f12000f8a0001d02b099ca0000906f81000060df02000342be100007980003a067300003c10001f12000485662c00078f7c1000150839c0007c5000010198a3e0800018c9c58001f0eb087c48003c26f98,
    0x7c20001f060007c18001f08000f8b0000b0cf847c18001f040007c10001f0800078ae62c00038e9cabe10000f820000c25f0a000f8b0001d06c829cb000130ef86000222bc22000741ae05f04000786800100af043c68002e2dc8d,
    0x07821408000f042810003e18000f86000184b91e0007423209f0c0005c12e040006827c0800170af840003c58000981c8ece580006827c0800060af8400044333160009cc3808f160007c30001e2b98c0003e0c001b0be45000304278b7c30000f2ff16] = some [] := by
  decide +kernel

-- p = 67, a1 in [4, 4]: 4960 prefixes, 49 bad tuples
theorem c67_1 : mainCheck 67 4 1
    [0x130478f0002e25704000544ae080004837c4800141dc8a0003e040001847c10000308f820001e30001e0c00016201327023c60000f24000141be18000f920001408f1a7920000a0df0c0007c9000040a7023851e48001f0c000101160678a3c60001f27e0c,
    0x2608f1e0005c4ae08000a895c10000906f8900028379140007c08000a06f82000668000078c0007830000f08c901a300005037c10002738000e4e0000d043949ce0000d0678a0007c800003853c56680001f0c0003c1073878c000222bc41c9c,
    0x2608f1e0005c4ae08000a895c10000906f8900028379140007c08000b0ef820000c0df0a0003c60003c180002821e44f180003c98000a08f850003e4c00058d3c79e4c000a037c38001f260001c16674f26000f860001f0af873c60001f27e0c,
    0x0e0cf820001e3c000b057c10001206f870007c3c000f81000140df04000cd00000f18000f060000d16f84cd00001f100007c40003e1e0009ccbe20000f880007c800003826c46680001f0c000060cb1078c000103ae1fe0c,
    0x07810000611f040000c23e080008889cc800281fe0d0002408b24f81000260df04000cd00001712e830007c800019a17c08001f0c0007c30000c1de0d0003c0cf12f860003e18001f200002409e0d9a00003c300007863c60000231e0c,
    0x0f020006823e18000d047c30000f18000f060000f06f810003e08000f820001610f0e000e45722c0009096013e04000f820000a0df0c0007c90000f26f023c90000506f860003e480001847c11e48001f0c0001e11f1278c000522f43fe0c,
    0x1e04000b833c100017067820000a0e72e000e45f228000f843033e040005053c98001a08f850001e30001e0c0001614c0cf810003e1c000f870003e44000f826c39e44000f870003e44000f067419e44001f0c0003015f0e78c000122cf23e0c,
    0x0f020003c78003340000341ce64001f0f0006685f020002c3be080004023c88000f18000f060000f22f810003e14000f850007c3c0013947829e3c000f850007c8000199e3c8be14001f0c0002621f0a78c0003c3dc41e0c,
    0x3c08000606f87000300df120002c21e1c001e0ef060001006b897c08000f1e0003019e440006043c60003e1e0004019e3df020003c10001e06b870007c3c000e83082be0800078b000722c0008832c5be08001e0b0001e3570e78b000743f819c8b,
    0x1e255040006823e1c000f880003e2000180cf070001f020002c1be080007900004e68001f100003c25d0539a000060df04000601be1c000f0f0002078f1e0007c40003e200003c3c85cf20000f8d0000b06f889cd0003235f0f,
    0x07810000611f040000c1be080002837c30001c1be0c0001e45f020002c1be080001837c10001806f870003c3c0009813c78000c0af820001a0df0a000045f830000f863c91e300001847c28001621c8b0001e48f267900007c34c140005c19a1e73278c0001229233f0f,
    0x1e040005837c10000306f82000300df0e000d8878300009835c43e040005837c10000306f820001e38001e0e0001e45f020007c28001f0a000a05f228000b098d0be14000f8500034439140003011c0da10f850003e380013957c29e38001f0f,
    0x0f020002c1be080001837c10001806f870003c3c0009813c78000a06f820003e20000f88000283bc180003c13e040007900001615f08000f8800007073943c80001f10000f880000f1581f3c8000031de0a0002c19f0af88000202dc19f0f,
    0x07810001211f04000342be080007047c38001915e0e0000c15f08f810002e0cf040000c1be08000b865c18001c1be0c0000231504f810002a0db040003823e0c00048bf060001f0cf897c18001610f830001e4b914000684be20f240005c778280007879ca9e38001f0f,
    0x07810001211f040002c396080007047c38001e1e0004c09e3c0006823c98001f100007c40000f26e0d000164d006f810003e14000f850007c400009a17c1be14000f850007c40000b067c29e40000a0ad058000806f886c28003e21f0f,
    0x0781000160df040000c1be080002837c40001e1e0004c09e3c0007833c98001f0e0007c3800041de0c0001620a0ef810003e14000f850006668000f895c2ce68000f850003c439140005c1161df0a000f8d0001310f879cd0003235f0f,
    0x0f02000341be140006837c28001806f87000322bc1c0007c19015f020007c10001f040004c1be1c00100cf070000736f810003e0800139a00066680003837c14e680006037c38003914c8b0003618f16f820007c68000f887c3ce68001f0f,
    0x030e78a0006684000a885c1000161078a0007c84000f810001411f040003c9000030af840003e480019a05c11e480004837c10001a06f840007c84000f844c2e6840007890003e480013997c48000a19f0a000160d60af89000344be43c8a,
    0x0f02000cd08000306f82000380df0e000f908001342f810000611f040003c90000906f890003e480008822c93e04000f860003e18001f210000210c06f86cd08001f0c0007c90000130f863c90001819f0a0001610f1af860007884b27c8a,
    0x3e04000f81000020df040000c1be20001f210003810f24f810003e0400078f0000611f12000f878000106f81cd00001510b82000141272c000f900000604f81cd00000f0a000f878000f24f850003c28000e053c50002e1fc8a,
    0x1f020007c08000606f820001211f06000f900001204d837c08001f020002823e08000b057c20003e4000048118073400003c8800140658c0003e440007863861e440007870003e440007917c38002617f0a0000611d06f870007081f22c8a,
    0x3e04000f810003e1c000f870003e480003837409e48000f81000260df08000642be10001f20000260e738f810001e080007887c48001e1f60d0003e05f040007c38001f24000701861df040007858000608d833c58001f25c8b,
    0x1f020007c08001f060007c18001117c8a0000e09f067810003e04000f870003e1c000a0ce450001a0b1a07c0800190af820000a11f0a000306722c000905cd03e04000f830001e440002874819e4400018cf85000272c3871c18003938f91,
    0x0f810003e040002847c18000d08f830001e49c1c0006033e0df020007c08000f220003423e0c000f91000080df027910001e080001857c38001e1f60d0003e05f04000583be0c000f910001e11f040007858000208d833c58003939c8b,
    0x1f020007c08000e0ef820001625f0e0007c90001c08f813c90001f02000cd08001606f850007c840006912c83e040006057c10001606f850003e48000e818cf1e4c0007860007c840007917c30000b2858b0002a1071af860006c85f2460d,
    0x0f810003e04000f830003e0c00130ff060000812f837c08001f020002c23e08000f890001e480007893c90001f100007c400039380006c09a223380007c18003c1fc8b0004e61f10000f8e0001f0ac897c18003e1ef92,
    0x1f020007c080014087820000a15f08000f90800120af827c08001f020000c23e0800078800066640010197c40001f060007c18002221c8b0000a15f06f810003e0c00088af068001f0ad877c18003e3200090cbe20000f91,
    0x3e04000f810000c0df040003c22e0c000b0fe45000190cf827c08001f020002823e080002857c20000b25e0e000320b33af810001e44000f854418001f220007c09e440007843c18001f220003c51e48f2200048be62c000f87000743f914f91,
    0x03877c0800070ef810000204f200003c30002917e0d0001e45f0c0002c3be040007930002c0df0e0007c9800050478f3c98001f0a0007c28001e4200048118173420007c28001f260005043e14f26000e86f22c00078c7c30003c1bf21,
    0x03877c08003342000742be040000877c28003e420003c29a3f3420000c13e040007930001e34001e0d0003e10f0678d0001e400008857c18003e20000640e484f20000442be0c001f100002408b267900007c34000f86000122be21e0d,
    0x0f860001209f020002413e04000f860007c84000f013036684000f870001e44000f860003e440008817431e440003013c98001f0e000749f22800028ccd03e1c0007850003e440003840813e14001f1a4450000f14f85000722fe1ef91,
    0x0c13e040004827c08001f060007c18001115e0d0000e28a1af830001209f020003413e04000787000522bc1a0009cdbe1c0006057c08001608f86000422e3340006c31e04f260007c18000f220003008640f22000a86f22c00078d7c38003936f91,
    0x0f240007c30000f042810003e18000f92000361df04f860001209f020005c12e040013990003e480009826c2ce640006827c08001f0c000d87f2280006037c4be180003853c18001e40000307e680000f99000180df12f86000643f115f20,
    0x0c027c08000304f810001e085020004423e0c000a0de4580012119a1cd00001f0a0005c12e04000f850000c439160007433e11f0a0003413e04000f850001e440003903c88000f0e0007c93228000f011013e1c001f0bf050000f1cf870003034916f91,
    0x01827c08000904f810003e0c000f83000322d914000700963df060007c28001f0e0007c28001419c8a0001605f0ef850003a21f020007c28003c3e0007c0ae09f0a0007c18000f220000909e44000f9f0000811f0af830005037916f91,
    0x1f08000281be04000c037c08001f08000645726c0006867c2be10000f820003e08000f840003087c180003849e39f080007c10001d0af830006c3f9140002c92c0df04000143be0c0007910000484f2200078680013061043c68001323e0d,
    0x3e100007821408000f042810003e10000f92000162cf1a7920003e14000b825c08001f080007c90000616f857c20000f220007c28001f220000c4be14f220003c38001f220003c8be1c001d0de460001f0af87000702b640f92,
    0x1e085020007c40001f060007c18001115e0d0001e08710f830002e097020007c38001f0e0002457830000f853463e1c0006057c08001f10000a45f830000e055c23e20000f83000364f9140006c0b61df06000606ce280007087c3be0c000f91,
    0x0a08f810003e20000f830003e0c001f21f06000170af817c40001f040007c10000f1a000f06800272ef820003e08000f88000283b916000602b621f040007c18002915c8b0001c04f06f820003e340007847043e0c000f91,
    0x1f080003c10a040007821408001f08000245722c0007833813e100007930002e097020007c20001f260005841e2df080003c88000f0aa830003e440004813c99e440007855418001f220003c51e48f22000f85f228000f870003839e26f91,
    0x3c10a040019a00003e0c000f830007c80000d023c0be0c000b825c08000f220003c38001f220003c8be1c0007930003215f080007c980014059a03c98001f060007c88001e02e833c8800111be0a0001019506f870003c4de23e0d,
    0x07821408001704b810003e0c000f83000122b9160005c13e05f060005c12e040006827c08000f0e0007c93228000f011013e1c0006057c08001d0af84000184f9160003c0b8133400007c18000f220000909e44000b8bf050001e06f87000522e01cf91,
    0x078214080033400003413e040007843c18003e40000480983f3400005c12e040007910001e1c000f910001e45f0e0007c28001f0a000f900001d03399cd00001f0a0007c88001f046853c88002136e0a0001a1850af870005481f23c8a,
    0x1e480019a00002c21f02000641be10000f9200026093407920003e1c0003887c08001f0e0007c90000b06f073c900006027930003e1c001f200000e05b0f9a00001e14000a0ce450001210b027c28000e16f990001a1970ef850007c3fc3cf92,
    0x05811c78000e023940003e18000f86000322bc180002c61c49f0c0003c88000d04f810000a15f0e0007c88000726f023c88000d04f810001a15f0e0007c88001f0f3973c88001f0c000a45f8300004081809e09f0c0003057c50000f830003649f2360c,
    0x06067c08000d04f810001a09f020003c1800341fe0d0001209c02f830003e1c0006827c08001f0e000506f830000b827c2be1c0006057c08001f0e0003c880002427910001618b0a000a45f83000099d7c31e4800058b3cc0000f0cf83000102bc18f91,
    0x0f830002c15f02000302be04000f830001e440001213c88001f040007c10001f06000906ce5c0007013c1be08000f820001e1c000513f880000f26f870000a11f100004887838000e897043e0800070af8b800040a9837c38003c3cf91,
    0x7c18001f0e000302be04000f83000302bc3e0006c0b61df060007c10001f040007c180021153970000805f06f820003e08000f870003e4c0005017c3be080006057c20001f260006823c05f04000e8b9e2c0007087c3be0c000f91,
    0x1f0a0001821e04000f870003e14001b10e45000333af877c28000f1e0003c88001f0a000f878000e027853c88000f04000ccf0003e1e000ccf3e08000f870003e44000987081be08000f9e000162df0ef850003835f23f0f] = some [] := by
  decide +kernel

-- p = 67, a1 in [5, 5]: 4495 prefixes, 64 bad tuples
theorem c67_2 : mainCheck 67 5 1
    [0x120939c0000e09f100007c48001f1200060d7828000f810001e300009027c30001204f860007c30000f823c91e300013990000c09f0c000f860001d053993c60001f12000f8c8001712f869cc8001417f0a0001e28f04f890005c33e33e0a,
    0x09049ce0000704f880003e24000f890004837e180007c08000606f85000340df0a0003c50003c140007439e3cf140009cd0001204f850007c6800078b3c84668000f890007c6800028d7c4ce68001f0a0000e0971278a000746951fe0a,
    0x02069ce0000704f880000e09f100000c11e2000110cf050001f020000c2be10000d037c280011047920002c33c140009ce3614f1c000681be10000d037c20003419e0b0003e11a1078c0001e2400028ef868001f0c8827c48000e15c920002e0870af890003e3be19e0a,
    0x5c39e280002829cc8001f120007c48001233e0a0003e0400078c0004e700006833c50003e180005c10e70f180007c40001f10000f860000404f883c60001f100007ce0001d08e889ce0001417f0a0001a10e20f880001e71e1960a,
    0x0b873c50000c0478c0003e24000f890004433c140007c08000b0678c0004e700002827c18001f380007429a327380007c40001f10000f8c8000504b889cc8001f10000f8c8001e10c839ce0001217f0a0001e457126880007465539e0b,
    0x2608f180003011e30000f890003e24000d0cf058001f020001813e1400139c0001e28001e0a0000819f0b39c0003e20000f880007c680002837c44e68000f880007c6800058f7c4ae20001f0a0001019f1278a0002271e35e0a,
    0x120939c0000e09f100007c48001f1200048cf828000f810001e300005047c28000904f870007c30000d823c39e3000139a0003209f0a000f860000a0539a3c60001f12000f8d000170ef887c480028158910001e08f14f890007c33e35e0a,
    0x4824e700004837c40001606f880000e117100008867828000f810000c1df040001c3be08000b871c10000817e0a0003e09f0e78b0000e1df040005c38e08000b0cf058001342f879cd8000f12000a06ce480013997c48001417f0a0000a20f06f890003c30f3be0b,
    0x0f020003c60000306f890002609f12000f86000180719e7c0800090ef850004e700005037c48001f380005418e2df020007c30001f0c000f860001f073993c60001f0c0007ce0001f0c7029ce0000321f0a0001e14b26f860005c30d39e0a,
    0x07810001219f0a000681be140002837c3000282fe0a0002a0c716f810001e30000a037c40000d0678a0007c300007827c08000b0af840003a14f08000f860001d105843c60001306f840001e70000e844c14e70000a0bf850001f0cb843c80001e18f9c,
    0x0781000220a72e0009ce0000506f860003e70000a831c5be0400078c0001409f0e0002413e1c001f0c0001e31f020007c28001f0a000f860001a087853c60001f0a0007ce0001d0c7877c28000c17f0a0002a0cf22f850003a73a19e0a,
    0x3c0800070478f0002809f120003c50003c140004c18a29f020003c60000a04f870001209f0e000f860000f18f810003e14000f850007c300005877029e30000f850007c68000b02783be14001f0a0006074f2678a0001c33c17e0a,
    0x07810000c0df0a000681be1400078a00078280009831453e040006023c600027380001c16678000f9c0004a71f020003c78000f16000f058000b0458f3c58000c06f820003e3c000e822c69e3c001f0a0003824f1678a000582f435e0a,
    0x3c080007053950002209f120004811e2800040bf050000f04f81000240b3400009ce0000d0678a0003e700007827c08001f080007c20001e18000501ba20f180007c20001f380000c33a21f08000285fc28000f887c20003c31f0c,
    0x07810001e3000139c000240b340000f860000f04f810002409f0e0000c2be0c00078a00078280008894013e040004847c18000908f830007c30000d877421e3000139400066500002829ce4e50001f0a0001411f0678a0003431c39e0a,
    0x07810001e300008827c48000a0878a0007c300007827c08000d053990000a09f060001413e0c00040bf050000f1cf810003e20000f880007c300001827c41e30000f880001e70000e899ce0001817f0a000260b33ef880001829218f9c,
    0x07810000e0df100009ce0000d0678a0003e700007827c08000606f850001819f0a0002413e1c00091af050000f268027c08000a06f85000140df0a00078600009105023c60000306f850003e70000f8518a4e70000191f850000724e859cc0003c31f0c,
    0x3c08000f18000501be200006833c50003e180005419011f020001c19e3c0007893c10000b0478a000102fc140009cd3e040003037c10000606f820007c30000f069cd9e300009837c10000f380009cd4e7000130bf850001f08f083c50001f1ef9c,
    0x0f020003c600027380003419e28001f0c0001815d06f810001e0872a0001833e080003067c1000132be0a0001c29f020007c20001f08000f860000f04f043c60001f080007ce0000c04f867c20000617f0a0001809f0cf840003a7332be0a,
    0x3c080007079a00001e185060003c50003c140003c23e0400078c0001411f0a0002413e1c001f0c0001e31f02000682be0c0007873c18003e180007c2be1cf180003c98002726000642a674f26000f85000333a793000482cb3be0a,
    0x0f020004821e3000139c0001e08f140007ce0000f1cf810000c09f0a0001813e140003827c48002219e0a0000c10312f810003e0c000f83000782c0007825c2be20000f830003e700002057c1ce70001f0b000260970678b0007c6591de0b,
    0x0f020002413e200002827c18000504f83000246fc140004442009f020003c60000a04f870001209f0e000f860000f18f810003e14000f850007c300001877c29e30000f850004e4c0003067c29e4c001c930003608b0a7930002c6cf23f0c,
    0x1e0400078c0001411f0a0004419e4c001f0c0001e31f020003c10e54000f890003e24000f9c0004e59f020007c38001f0e000f860001f0ae027c38001f0e0007ce000190af827c38001220f0a000180e72af870004e49b39f0c,
    0x07810000c0df0a000283be14000a037c38001435e0b000180cf26f810002e21d040001833e0800078a000782800070a7c08001a0af820001e1d5040007860001c067823c6000060cf820002c35f1c0007c2ae24f26000f850000b26b823c50003c31f0c,
    0x1e040005043c680027320003c23e20001f190001214d1af81000220a72e0007c48001f12000f8d0002734f810003e18000f860003c300007863c60001f0c000f8c80015067897c30003e14f970003013342f860001829a33f0c,
    0x0f020003c60002732000141be18001f0c0002010d18f810000c1df040007c48001f12000407782c000b897c08000308f820000611f04000f860001a0799f3c60001f12000f8c8000e049899cc8001c15f0b000267cd04f890005c31633e0b,
    0x07810001e0cf1e0009cd0003342000f8d0002532f810003814f180007c48001f12000e867828000b897c08001f0e0007c38003c160009cabe1c000f870007c68000a057c4be1c001f0b0000e0970f9a10006830343e0b,
    0x7c08001f020001813e14000f025c2800361ae0a0004e64516f810003e04000a027c18001404f830003c300001027c09e30000a027c1800272e000f0b8000e06f819cb8000f0c0003077c340001022c6be18000f97000080a62ef86000582ac17f0c,
    0x0f810003e04000f860003e18001f0c000240df0cf810003e040001847c10000308f820007c300005087c09e300004847c10000f16000f058000b06f813c58001f0c000247fc34000f852c6be18001f0b0002625f0c78b0003c37e19e0b,
    0x1f020007c08000604f850003c0970a000705f828000706781be04000f810001e340004827c40001e180001422604f180002c1be100013950006654000b05540ce540007827c20003e1a0004c14c64f1a000f8a800170c3039ca8002725f0c,
    0x0f810003e040009827c30001304f86000382fc140004823e0df020007c08000a04f870001209f0e0007860000204f813c60001f0a0007c28003e34000481be15f020007c28003e34000781981733e000f0f800272ad877c28002627f0c,
    0x3e04000f810001e340005829ca8003e1a0000451a04d1f3990003e040001829cc00016073980000e73c14000283be15104f810003e10000f84000482b32a0005441e11f020007c20003e1a0003099e20f1a000a057c5400099d7c43e10001f0c,
    0x0f810003e040001823c68000904f8800068374140009ccce71f020007c08000a06f850002809f0a000786f828000b037c2be040005037c28000a06f850003e73414000744b61df020009cc0003c300006c29c4e7300003cc00013049886424e60001f0c,
    0x1f020007c08001304f870001609f0e000f860000728b813c60001f020007c30001f0c000f860000b16f813c60001f060007c18003c140002843e04f140007c18001e1a0007c31e34001f0a0000e11f0678a0006037419e0a,
    0x1f020007c08001f060007c18001a19e0a0001c11d06f810003e04000f870003e1c00100cf0500015128827c08001a0af820001e2c001e0b0003221b0278b0003e0c00079b0004e52736000f858000508f877c18003c14f9b,
    0x0f810003e04000f870003e1c00028ff86800070af877c08001f02000101be0800078a00078280004867c09e28000d057c10001710e820003c30000c025409e30000f870000c3be1a0003c11e0d70e000f8500017045873c50003e19e0a,
    0x0f810003e04000a047c18001408f830004033c140006c4a61df020007c08000f1a0005023e0c001f0d0003415f0278d0003e08000f82000782c0013991c11e2c000f820007c34000f867811e34001f0b0003019f0478b0005c34a3be0b,
    0x1f020007c080027360003423e0c000f9b0003e05f0b39b0003e040006847c18000d08f8300070287400003c40e31f020007c10001f04000d0678280019a17c3be08000f820003e6c000e855c14e6c000f0b000161420478b0007c34819e0b,
    0x1f020007c08001f0a0007c28000a1fe0b0000e5df0af810003e040003067c10000f14000f050001b12d813c50000b0539a0001e1d5040007860001804a813c60001f0a000986be38000f069cdbe14001f0a000667f34078a0001867a19e0a,
    0x1f020007c08000b06f85000140df0a000f860000f20f813c60001f020002c1be140005037c28003e18000782be04f180007c10001f04000905665400070b7c4be08000f820001869f1c0006413e1c00070af858000f04f87000502b32bf0c,
    0x0f810003e04000f860003e18000f1a3050000e12f867c08001f020005c13e1c0013940006650000308740ce500005857c20001306f840001e70000e819ce0001f0c000c861e400005027c3be18000f940000c13342f860001835f39994,
    0x1f020007c08001f0c0007c3000341859e0001e41f0cf810003e040013990001e480013920004865f027920002815f080004c1be1000079c0003a1e7380007c30003e320004c3be1a732000f890002730f063c90001f1cf9c,
    0x3e04000f810003e14000f85000323fc140003c5be19f0a0007c0800030cf84000260df080003ce0001d0339c0001e205080009ca0003328000740b4127280007c28000f200003c3163df0a000e480000c0c78b7c28001e1af9c,
    0x1f020007c08001e04b860002409f0c0007ce00024283819ce0001f020005013e0c0003063c18001f380003023e067380005013e0c0001827c4000191fe0a0001a1cf1ef810001e14001e0b0003e21f0a0003c58000616f850006028f21e0b,
    0x7c08001f020001813e14000e827c28001e3260a0003e1570cf810003e040003027c28001d04f850001e70000e819ce0001f080007c20003e180005809e20f180007c20003e180007c43e10000c8ae480001c04b887c2000392cf9c,
    0x3e04000f810000c09f0a0007413e14000a0a3c80001f0ab867c08001f020001813e180006027c28000725e0b0003e1cf1cf810003e10000f840003c30c140006c23e04000f840002437e180007c4361df080001c57240000d833c93e10000f9c,
    0x7c08001f020002c2be10000e853c20000f38000740ce70000f810003e18000f860001e3cc160005833625f020003c60001f12000f860001806f813c60001f0c000f860001910f843c60000615c900003e15a04f860004033c14f9c,
    0x1f020007c08000b0af84000260df08000e066650000f855c33e04000f810003815f040007c48001415e170002a18f12f810000c0df040007c480034159940002a09612f810001e400007900002c08f1879000072400003047c13e24000f9c,
    0x1f020007c08001f10885000140df0a0003ce0001d0339c0003e04000f860003e18001a0af0b80015067867c08001f080007c20001815393000361cf26f810003e10001e0b3c80000c04d867c20001015e110002209f0cb840007028720f9c,
    0x3e04000f810000c19f080004c1be1000079c0001411c0339c0003e04000f850003e1400111af86000050cf855c08001f0e0007c38003e19e0a0002009f0ef810003e1400030cf058001f085877c2800302078b0003e19b0ef850000c35e18f9c,
    0x3e04000f81000140df0e000241be24000f9c0001e21f0339c0003e040009857c10000c06f820003e700011983c63e040002857c10000f260009c98001502d823c98000f08000b0cfc30000f02283be10001f13000360d112f840004c35539393,
    0x1f020007c08001408f830001e400007900003e04e147900003e04000a047c18000d0cf830003437c16000ccebc19f020007c10001f040006c7782c000f827c48001f04000606f8280004035c3be08001f100002e0d304f890000c4a726790,
    0x0f810003e040005837c28001f120009066650000b057c4be04000f810002619f08000381be10000f190002819d033990003e08000f82000282cf220007c19e25f040007c10000f360007414e6c000b913c50001d08e877c10001f37f19,
    0x0f0ee810003a15f02000742be04000482cd08000e1de0b0001410c0f9a13c70000304f810000609f02000383be0c000f0d0000e05a0478d0000609f020001c12e14000f0e3050001f0ad819cd8000704b850002828b20000481e681b0ad81000422bc260007c30000f21f0d,
    0x3e18000c847c0800160af810003e1800060cf050001e1139b7c30000a04f810000c08f020007c30001e1de0b0001a25f06f860004e700005847c10001e340009cdce680001836c10001f380007c1bc0a7380001486628000e82642be18001f0d,
    0x01033990001604b180007c28001f0a000a86782c0006113c7be1400078d0000609f020003c30003e1a0003c6be180001827c08000504f830007c340003013c79e34000f850001e40000c857c09e40001c900003808d0af860006837416790,
    0x130278d0000804f1a0007c28001f0a000386f828000f812c6b61400078c0000609f020003c30003e180003c6a005f0c0009cd0001a08f830007c300004819cd1e30000f850007c680005812c7be14000c0ae480000f24f860001a3b329f0c,
    0x1f0c0003c60001d08f810003e18001f0c0002c04b1a78c0001209f020007c28001f0a000787982c0005107c33e140005037c08000904f880007c3000070c9cc8001f0a0009057258000b813c43e14000c90e4b0001f08d867c28001c19f19,
    0x4e700001827c08000b04f810002c09f060007ce00005063999ce0001f0a0005823e04000f850003e700005860809e39b0a0000c09e30000f850001e440006013c6be140007870007c37c14000781be1c000f91000240de04f870003e3bc16791,
    0x27380002413e04001399000220df08000f8c800110239c9cc8000904f810003e1c000f870003e700005845c0be1c0001019cd0000f0a0005c7f82800018d6433e14000f870007c64000f074c0ce64001f0bf050000b0ef850003029f39e0b,
    0x1f0c0002413e0400078f0003e18000f8f0003e1940678f0001209f020003c60001f0c000f860001b12d833c60001a0ef810001e1400160ae4b00004032967c28000b04f870007c30001299741ce6c000e11f050000f06f85000163fc15f0c,
    0x0f840001609f020002c13e04000f840003c340001013c21e34000f850003e20000f840003c33c160000c0b615f080007c18001f060003cd8000904a859cd8001f060000c87c300008827c43e0c00038af088000608f856c18001f37f0d,
    0x1e30000b875c0800150eb810001e10001f0c0001e05f080003c680027380003c40003e180001c63e2000139a0001209f0a000f868000b0658f3c68000904f850007c68000a029ce4668001b218c50001c10f840003e71e1af0c,
    0x01037c08000f1a000380ce700007880007c34000f847c400027320009cd8000f08a830007c64000e811cdce640005819cd0000c0cf840007c34000f893c61e340007850003e6c0004019ce3e140014109c50001f10f850003c3be33f0d] = some [] := by
  decide +kernel

-- p = 67, a1 in [6, 7]: 7714 prefixes, 50 bad tuples
theorem c67_3 : mainCheck 67 6 2
    [0x2608f140001c13e1c000f880003e2000180bf850001f020004411e48000d037c20000f120003857248000b821c2be240013960001215f08000f8b0001104a853874658000f880007c580005867444e5800028dcc70000f26f890003277c2c78e,
    0x0f020004813e180019a10003e24001f210002685f020003c50001204f850003e24001f0a0002421906f810004e540013940007c280006921ca9e2800139a0007c54000b838cd4e54000f940000a09f1339a000402fe1539a,
    0x0f020003c50001304f880002609f10000f850001210c837c08001104792000340df080003c48000519c920001e09f020007c28001f0a000f850000f173973c50001f0a000306fc2c0009028cb3e140013121c68000f24f890003833e2bf0a,
    0x1e0400078a00066840001837c40003e140004d0be040008823c90001a06f840003019f08000985f2480007827c08001f0a0007c28003e140006c33610f140007c28003e420001422e17342000146e638000f890001033e4278e,
    0x07810002208f240003413e140007890001c2b9240003c13e040001867c380033420004414e68001f210001e09f020007c20001f08000f8b000130ce849cb0001f08000f8b000130ad84cd08001d3d38d000120ce08f890002c2fe15f21,
    0x07810000615f08000242be100004857c20001e42b0a0001e09f020003c30a0c000b865c18000d0cf830002e326140009ca300df020004413e0c00079200072480007843c51e480002827c2000011af8c0003c19b0b9a10007c48000f890007483a43c92,
    0x07810002208f24000681be100007890004c2f9240003c13e0400078a0000a0a7320004816678001f0a0001e29f020007c28001f0a000f850000f193963c50001f0a000f8b000120cd859cb0001f2938d000060c33cf890002c33e41f0a,
    0x0781000220cf24000681be100007890001c2b9240005c4be040005823c50001d10f820003a21f04000985fc280013984013e04000a037c10000506f820007c2d214000ccf4e70d14000141be0800060cf858001c048849cd4e6000118e9c68000f26f890005277e16798,
    0x1f020007c08001f060007c18001319f0a0002011e06f810003e040004023c88002738000cce00014122067c0ce700007857c10000f0af820000e33e140007833c25f020007c18001e160001c1a608f16000f8e0000204f889ce0003239f0b,
    0x3e04000f810002409f060007c48003e42000701300c512f810003e04000f850003e14001f210003210d0af810004e5c000f880003e5c0004837c43604000f850003c280007853c5000191d98d0001645f12f85000424cb1bf0a,
    0x0f810003e040002829cb8001f10000f908000f08f897c08001f020002411e3c000f890007c840004037c0e6840005049cb0001f10000a05fc580006037c43e040007850003c28000e053c50001e3298d0002418f12f850000c2e11ff0a,
    0x1f020007c08001306f850001e24001f210003e05f120007c08001806f850004e600007980001411f033980003e08000f820007c2c000d837c11e2c000f820007c2c0007123c53e08001f180002011d04f890007c2cb1c798,
    0x0f810003e040005829ca8001f0e000c053e3000068d7c3be04000f810006684000f870007c580005077c0ce58000f025c28001604f850007c58000884740ce5c0007860007c840019a17c3000121de0d000240930ef86000502be43f16,
    0x0f810003e040003037c28000f10000185fc28000e817c40001f020007c20001f080001473e3000010c7c23e040007857c1000170ce820001e5c0013969cb8001f08000285fc28000f023c33e10000a0df0e0001f08f880001433c14f97,
    0x2c3be040005877c080005033970001e1800048cf85800272cf860001e1df02000244be04000b037c38000c18f0a0003e1c7133980003e14000f850003c84001397cd08001f0a000185fc28000f029ce3e1400030ef868001a0e2857c30003e2df21,
    0x0b0ef81000140df02000281be040007860003233e140002c50405f0c0002813e040005027c0800090539a0001831e160000823409f0f3950000c08f020001c1be08000a0bf850002536f813c50000706f820003c2fe140004019e0570438b0003c340009863c6800102878d,
    0x0a855c08000a06f810001e0df020006823e0c001d163850001510f839cc8000a04f810001409f020002c33e0800048cf850001e0c3015011e30000a023c08000606f8200004339240007c1ae09f020002c19608000f0b0000438f160003cf800120e682ccf8003217e1f,
    0x05037c08000f180007c28001f0a0007c60001902e853c60000a04f810002808f02000ccf000393c0007c12c0f33c0007c38001f0e0007c60001e04b873c60001f0a000385fc280009015c3be14001f1e0001e19f0b99e0006641f19c9e,
    0x0906f81000120df020007c38001f0e0005853e30000b85284be1c0004837c08000c073950006678001c9e000240d30399e0001e2c0007837c30003e160002c51604f160003c10003e16000382862df04000f8f0001b06f820002c32a17c9e,
    0x04837c08000906f810001e2c000c035c48003e160009ccba04f160007c30001108f810003e18000f8c0000605f0c78c0002211f020007c30001f180002841e35f0c0003c10003e160004021e2df04000f890001f10f820000c35f19d0b,
    0x66840013970001209f020004813e18000f970003e08e173970004e580004827c08001204f860007c58000c027c36684000481cd00001304f880007c580001029cbce580002927c40001e14000600ac20f14000888723c000f85000065ee17f0a,
    0x1d08f810001209f02000281be04000c037c20001e2c000544ce580004827c08000a06f81000300df080001467c2c000b867c39e2c000e077c0800140e7860007c2c6140004431e4470278b000260df0e0007865c280000827c39e4b33e000548ce34000f850000c28323f16,
    0x1f0a0003c58001708e810003e14001f0b0001209f0a78b0000609f020000c13e04000f850003c280007853c50001f0e0007c38003e160000493e1e72a0007c38001618f970003c05708f87000243f31a0002812411e0ef850000433c17f0a,
    0x0f160003c50000b04f810002611f06000f8500017053953450001f0a0005823e04000f850007c2c000c027c2ce540002813c60001f0a000f850002734f813c50000f0e0002466644000f014c23e1c00188d9c8800303ef870006c83e1770a,
    0x3c2ba040007857408001f100007c40001f180007c29a08f180009cb0003342000241be14001f160002a0f343396000221df02000241be14001f160002e0b3413960003e20000f8c00066833420003077c34000f840002c58f1a78c,
    0x0f840004e580019a00003e10001f16000240b341396000140df020003c60001f080007c60001e0819f3c60001c0ef810001e14001f160003e1df0a000141be20000f8c0006677340000f8f8001f12f850003c30a17e1f,
    0x0a06f810003e1400078a0003e14001f0a0001c2a72c0000c13e040003023c08000f1a0003c68001f0678b3c680014047810003e1400020b9cd800150478b7c28000306d820007c28000702c101e28001f0d0001209f0a78d000482b22c78d,
    0x272c000281be04000481cd00000f0a000f8b000262cf850003e24000a023c08001f12000f8b0000104f899cb0001f0e0007c38000a16f8c0001a31e12f870003e1c00070bf850000f073957c3800261af8e000020960ef850007855c15f16,
    0x0b04f810002c11f020003c50000f087830007c2800060acd00001f0e0002409e4c000f870002e32e160000c0e675f0e0007c28001f0a0005c65c2c0006816c3be14000f850007c28000a039cb1e28000319e468001b0cc877c28003e15f20,
    0x33400007c380015067810003e1c001f200001805f0f9a00002411f020005419e04000b847418003e4000058336073400007c10001f040007858001008f823c58001f040001467c28000f861c0be0800110ee468000f1ae877c10003a41f0b,
    0x33400007c38001406d810003e1c001f200000605b0f9a00002411f02000501b604000e847c18003e40000782be073400007c10001f04000c057c540002017c3be08000f8200008327360003c1a805f040007893234000f83583be08001f0b,
    0x1f060001823e040003047c08001f06000f8b0001f02d067c18000608f810000c11f020007c18003e2c000580be0e72c0007c10001f040001467c28000d06cd03e08000f820003c2c0008213c5800301ef8d0000a19706f820000c83a15f0b,
    0x1f060001823e040003047c08001f06000685787c000b89600be0c0003047c08000608f810003e0c00090acc88000a025858cb3e0c000f820003e0800078ccc8800051a38794b3e08000f820000832736000249be1c402f82000283b9300006c43e08001f0b,
    0x0f140002c416040004819cb0000f0a000f85000072c8837c2800272e0005011e04000a885c10003e140001c84e70f140007c38001f0e0007cb80006053957c38001f0e000285fc540008829cb2e1c00028d7cd0000f1ef850001431f2ff0a,
    0x080ce58000e077c08001c0ef810001e1400060bf8b000072c8837c28001f100005011e04000f880003c28000b023409e2800078c0003e20000f8c0003209b1078c0000c19f040007c60001d039a03c6000031bf120000209a10f850004c2cd19f0a,
    0x0f850001625f02000303be04000f850001437e160003c3cc59f0a0003c50000f180007c28003e140003c21e30f140007c10001f04000f850001706f023c50001f040007c60001d0450b3c6000181e78d0003e15808b82000242df19f0a,
    0x3e1c0002019ce0000f160007c38003e160000c78c6170e78b0004e540008847c08001f0e000f8a8000d10f099ca8001108f810001e0df0c000f8a80007213979ca8000f06f860007c2c0001011c61e28f16000046f26c000f820006429f2ff15,
    0x078b0000e247020000809e440001837c38003e160009cdac1cf16000183ae040003881c08001806b870007c2c000e083c61e2c000f840003e1000018cf850001f0ef087c20001f080002467c280012151008e45f0800034df834000f820001c38e15f0b,
    0x1f020007c08001f0a0007c28002a24b8a0004e61f0a0007c080027280009cd0001f280001433a067340005c3be0c0002827c20001e2438d0003e24000f850003e50000a04742ce50000f9a0003e1490539a0003e50f3fc90,
    0x1f020007c080027280007c38001f2800034218067280007c08000a0af830003e1c00198e0003015f0ef810004e700007880007c7000030188e3e200002827c18001f280002413e0e728000f870000f1cf880005c4ae38f94,
    0x1f020007c0800030cf840000a09f080007ce8000c22f01cce8001f020007c28001f0a0001c50e2c0001837c2be04000f845418000f100007ce800050399d7440001f0a0000c5162c000a869ca3e14001a0dcc5800170af880003e53826f9d,
    0x1f020007c08001f08a83000161df060007ce8000f16f81cce8001f020003033e10000a027c38001f3a0003813a0733a0007c28001f0a0003c5ae280001027c2be04000f850000a2a71a0003c69a11f0a0002cbf834000f880001e2b120f9d,
    0x3e04000f810003e115060003c4000143c78b0002009702f880003e040008867c20001f0e0003ce8000404681cce8001f0a0007c28003e260006013c1df0a0007c28003e26000384c261f0a000706f230000f847c40003e26f9d,
    0x0a12f810001a06738000184be0400078600074487180001c08a35f0c0009ca000333c0003014e64000f940004e6d9033940003e14000f850003e500007031ce3e14000f850003e780006815c2e678000f0de458001f0af860002229f3cb94,
    0x3e18000f0934080027380007c30003e38000740ae1a7380002413e04000f850003e1400060b7c50001f0c58f7c28001608f810000a0a7360003ca0000406f819ca0001f0a000f8e0001704b059ce00018173900001e21b0cf85000162c62cf94,
    0x3e180013940001209f020007c30001f280005018a04f14f860003e1c0004827c08001f0c0002c66844000084ccebe180002897c08001f0e0007ca0000b1258a7c38000f0a0003454e580007117c280011179910001419608f850001829f3cf94,
    0x27280007c38001e126810003e1c000f94000160df12f870003e180001827c08001f0c0007ca0000f24e817c30000f260007c30003e26000740bc1df0c0003c20003e260003c0be10000f21f060001f04f840000e59f29f13,
    0x0b847408001f0c0007c48001f0c0002861e2c000d816c4be18000f850002211f020007c28001e38000480b6167380007c48001f0a0000464e5c000e833c4be140002827c20001e240003c49e4800058cf858001b0c78b7c28003a39f12,
    0x3e24000f890000206738000241be1400038ab890001702e877c48001f120000c13e040005037c28000115f120002a04f24f890001e4c0003075c10003e260007c49e4c000f067c10003e260007c13e04f26000a06fc58000f840006c73423f13,
    0x0f093408002738000284be040007840007c700006029ce3e1000139400066780002827c40001f280007809a2b33c0002c13e040002827c40001f28000741c6727280003c38001f3c0003c73e1c00028c7d0000170e7840003a28f3df1c] = some [] := by
  decide +kernel

-- p = 67, a1 in [8, 9]: 6201 prefixes, 36 bad tuples
theorem c67_4 : mainCheck 67 8 2
    [0x1f020007c080027320001413e10001f190002425f113990003e04000d027c1800333c000e4f0001006b81ccf0000d04f830001e1c00028ae470000104f817c38001604f830007c64000b069cc4e64000f9e0002679f0e000045e057e33c9e,
    0x1f020007c08000504f840003e1c00120b2c90001f0ed087408001f020005013e1400199e0007278000f88306be040002857c20001f0e0000c5e258000b895c23e040005857c20001e3200088c22167320007cf0001f0d3967c38003c1ff19,
    0x1f020007c08000d04f830001a09f0600014572380004045c4b20df020007c0800050af840000a15f080008c5f2380009869cc3e040007910003e151060007c88001f027910001e10f060007c88000c0a5107c19e44000917cc58001f0e0003054635f34f91,
    0x3e1c000f860003e24000f860007c840002817c4be18000f880003e20000f870007c84000d027446684000f880003e180010948c68000a02f897c30000504f840000a2bc2e000200be11f12000b8a6628000a027c3be18000f9a,
    0x0f08a810003e18000f890003e1800108bcc60000c06d897c30000904f810003e111020002c2be10000f1900022155033990003e24000f86000142b318000140be25f0c000cd00003c400004813e273400003d00001e0a984cd00003c41f19,
    0x2732000581be04000d037c0800333c000f8c800110d99e9cc8001606f81000340df020002c1ce50001f1900016127373990003e08000f8200024433180007c13e24000f820003c40f140007c0be24001f1e0002e1450ef820004e2ee33c9e,
    0x182be040004847c08001f060007c18002c1e78a0003e19f060002813e040003023c08000b0a5820003c400008203c80000f120009ca800332a0007c13e24000f830003c6291c0001832c05f120007ca8001f0c68c7c18003c41f10,
    0x1f080002c13e040005827c08001f080001454e2c000f831873e1000139a0001415f020007c20001f34000484be127340003c88000904f850003e44000c819cd1e440004827c28001f220007c31e04f22000f85f228000f870007239f34f91,
    0x0b04f810004e640005837c08000f087830007c640007845c0ce64000f844408000f220003c38001f220006c09625f0e0007c28001f0a000f8c8001702b859cc8001f0a0007c88001d02f853c88002136e0a0000e08d0af870006655f34f91,
    0x1f100009cc8001f10000641be10001f19000300e738e880003e1c000f880003e1c000f9a0003a04e1139a0001a25f020007c38003e32000783ac067320003c28001f34000ccfbe14000392f050000f24f850003c43e32792,
    0x05013c68001f120007c30001f0c0004069e28000287780ba2570c0007c40001f100007812e1c000f9100036043107910003e20000c027c38001f220005812e24f220007c30002517c960004e61f100003c5fc28000f830007060736f91,
    0x3e0c0007900003015f020007c18003e200006c2be19f06000302be04000c057c08001f060002451e48000d857c33e0c000f820003e08001f1000038222343823c80001f04000e076654000f890000a2b9240000cfbe1cf0c000105725931bf10,
    0x0f870003e1c0008857c080009059a1000643b3160001ccce5df0e0007c38000304f810001e34001e0d0000e3170e78d0004e580003825c28003e2c0000c1ce5e72c0001c12e14001f160002e047113960007c34000f86000402b62de0d,
    0x7c38001f0e0006043e04000786000262fc1a000280a61df0c0007c3800333c0006414e50000f9e0003426728f870003e14000f850007c580003815c3be14000f850007c580008837c2ce58000f0de458001f0af860004a29e3cf16,
    0x1f0e0007c38000304f810001e18001e0d000240950ef860003e1c000f880001a16732000f870002628f887c38001f060007c18003e1c000180be1df060007c18003e2c000780ac21f06000f868001f06f86000723342de0d,
    0x1f0e0007c38001906f810001e1800018acc9800150e6037c30001f0e000ccf000090539a0003e78000b845c0be1c0003023c08000706f82000043fe1c0006c1b021f0e0001c1be08000f9e0003e0871799e0003c3400078c7c30000235e0d,
    0x1c43e0400078e0000e11f020009ca8003e1c0007442e1a72a0002413e04000f850003e1400199a0002209f0b39a0003e111020003013e18001f0e0003e1c000f8500042323160007c2162df0a0007ca8000508f859cd000331799a,
    0x3e1c000f87000160cb020001413e0c000f0ee460000f023181473e1c000f870000611f020003c68003c1a0001c21e39f0e0007c28001f0a0003874e280008097c3be14000f850003c5e7140007c40003e1a000401be08a08f850000e2b61de0d,
    0x078e0003e180005827c08001f0c000f870000b20f863c70000904f810003e111020002c2be10001f0e0003e1c00199d0003e18001f1d0002e1970399d0001e10f06000f8e8000d10f03cce800341be0c0003e14816f86000442b327f0e,
    0x222672a000341be040005057c08000a16f85000222f3340007c38001f0c0007c20001f0800078700016108823c70001f100007c30002115c8c0000e4733af860003e1000100a9c90001804a887c20000321e0c000102df0af860006076515f0e,
    0x0f870003e1c0003013c78000f0c000787ce28000782183be18000f870003e200006023c68003e1c000040be1e72c0007c40000904f890007c380004817843e1c0007830007c58000d880c53e0c00060dcc50001c0cf830007233e2df0e,
    0x3e1c000f870003e0c000f830007037316000300bc1df060007c300014047810003e18000f0e0001e1cf1c0005011e04000f860004828b200002c29605f0e0007c1800091f98b0003e2000088a9c80000b2278b7c30003c39f0e,
    0x1f0c0007839a04000f073408001f0c000787ce280007922c53e18000f880003e20000f8600060333260003023e21f0c0007c40000b047830003c3e714000ccf9c1df100003c280033160003483e14001e0b000280950cf850007230d2198b,
    0x0f860003c1cd020007839a04000f8600042333160003471e2df0c000ccf000272c0007c30003e2c000480be1b33c0003c7800030478a0003e3c000f8118a1e3c0007850003e3c0013147c28001417c8a000100d70cf850003a79d1f38a,
    0x2c1df020007c28000f100007c28003c38000382b005f100007c30001f080007c200003167900000c0672cf840002808f020007c28000f2e0007c2ce5c000f840004828f3e0007c23e20000f9c0002209b0af840001033116f97,
    0x0e11f020009cb8000b04f810002c09f060007cb800110cb829cb8001f0a0007c22204000f85000243b3160007c33e05f0a0002c1be04000f850001e44000f015c2ce5c0007843c18003a3b28a0003e1c000f910003e157087910004231e2f98b,
    0x01813c78001f0e0007c20001f08000f0a8000504f849ca8001f0a0003c40001f0a000f0ece28000b857c40001f0e0007c280033160007409614f160007c20003e1dc8c0003e05f100007c58000804f857c2000334398b,
    0x0a845c08000904f81000160cb020005013e0c00060ecc58001f0858f3c58000904f810000611f020001413e10001c0d9c5000010539a1cb9e340007037c08000f0a000485ce28000d817c28000704f83000165fc1a0007c40000b17f0a0003608106f850003e3dc2b98b,
    0x7c20000b06581000160cb020007c20003217c8c0004055b024877c2000130cf810002619f020007c20002c1bc8c0001e0431cf840003e14000f850003c5e7140003c76675f0a0007c2800192f38a0003e1c916f8500078331160007812415f080001c53e5dc39e0d,
    0x3e1c0001847c08001f060007c180013167910003c1cf02f830000611f020007c38000f1a000f068001e0e9029cb8001f0a0007c2800123b98b0003e20000f830003e5c000a825c2be0c000f8d0001809f0a78d0001645d2fe0d,
    0x3e20000f870003e1c000a047c18001e3a0007c46674000f880000a0df020003c68003c1a000740b620f1a0007c10001f04000147e62c000681784be08000f820003a3d3160003c5be19f040007c68000f16b097c10003e3be0d,
    0xcce8000308f810003e0c000f830007c74000281781e6740001847c0800272e0001413e10000f97000163233b3970003e14000f85000262fc1a0007c40001f060007cb8001a02e839cb8003c1988b0000a16734b830001e43a3af97,
    0x05832c08000308f810001c0df020001c13e0c000597f068001f100000c23e040007037c08000f08a83000462f936000781e68333a0002c09e280006067c20000c1f38a000267a72c78f0001e1400050e9c50000f043077c2800341938a000060a532f850007c5972fc9b,
    0x0b065810000611f020007c28001f0a00078bce28000f880003e1c000f870000c0df04000f8e8000c20f87cce8001f0e0000c23e08001f1d0002e04e0f99d0003e1400038acc58000f02c827c28003019c8b0003c0cf1af850000e43e3b98b,
    0x1f100007c40000c0278b0001e1000060fcc58002734f840003e2000199e0001c09f060007cf0000504f88ccf0000b04f810001c09f060007874a2800068a9cbbe200007027c18001f3c0007c38001d3998a0000e30716f840001c7ac1be1c,
    0x7c38000f100007c38000706f85000705bc1a0007c2821df100000c13e04000f870001e1000090ecc980009029877c2000272e000182be08000f97000300622ef880002815f040007cb8000d04b879cb8002215e13000080b33ef840003a3fc38f97] = some [] := by
  decide +kernel

-- p = 67, a1 in [10, 11]: 4900 prefixes, 60 bad tuples
theorem c67_5 : mainCheck 67 10 2
    [0x09059a10001e09f0e0007c28001f0a000506722c00070e9ca3e1400078d0002c0672c0001c09e4c001f0d0003e180009017c18001202f830007c34000f837c39e34000f850004e400007027c29e40001c900003809f0a7900007c35115390,
    0x0f0278d0001e09f0e0007c28001f0a000506f22c000f873878205f0a0004813e1c0009027c38001e12f830005037c180007c300027280006823e0c001f1400048546185839ca0001f0a000f8a0001d0b394000623fe180000c08e20b20f85000263be29c8b,
    0x0f0c000280be1c000f850003e14001f21000061db02f860001e09f10000240be100004817c20001629e0c0003e09f0c000240be100013980007260000f01ccfce60000f850007c840002817c46684001f180001210f18f85000662b83fc98,
    0x07860001409f120007c28001f0a000f908000f18f860003e1c000f870001205f08000506722c0000817023e18000f870001205f080007c70001b027927c38001f0a0007c70000b025853c70001219e0b0003206732f850001833e42f8e,
    0x7813a1c0005017c38001f0a0007c28003e420001c63e173420003c680009027900002208f20000f868001f0c000480be0c0007930007c340005893c51e34000f850007c84000d073c2e684000f930001009f0a7930001c87e1b98a,
    0x1e04f1a000280be1c000f850003e14001f210003a14e159a10002409f0e0004813e1c000a819cb800281be0c0003e18000f890003e2400010af060001e0e78e7c48001f0a000f908000d02b83cd08001c19c8a0001e4db12b850003a3bc43e0c,
    0x3c30000a02f870006684000c817c48003e420003c63e180005817c38000b02f870000621f06000506722c00078c7c30000b047830001e4c001e130004660f260003c28003e420003c53e14000f930003425202f850007c34b1de13,
    0x07860001405f0e000cd08001902f890007c8400078c7c300005033940002c0672c0005408e64000f0de4580012023947c30000a06f870001605f12000e06662800121accf1e280007850007c8400078a7c28001419c8a0003c24102f850001e3bc4398a,
    0x1e1800078d00066840003817c20003e1a0007c13e180002819ca0001f0a0007c28000e29c8b0003e15f0c0004413e1c0013990007c34000f88441ce64000f850007c84000f05481e684000f990000a0733d3990002c87e1be0c,
    0x0604f0a0007c38001f0e000240be10001f210003c09e0f9a10001e340009817c28001302f850007c34000f860003e1c0007930007c340007027039e340013960001e58000583cd0ce58000f93000221272c7930007c3502fe13,
    0x241668400078d0002605f0a0004c0be14001f0d0004e5df0a78d0002409f0e0000c13e140001827c280039168920000404b1cf899ca8001f060007c18003e1a0002c9320cf1a0007c180029173900003e24f14f8300024339200006c0901272cf83000602cf2df0d,
    0x09059a10001e340004813c800011047900007c34000f860000a067280007c28001f0a00038a722c0008819ccbe140009817c18001302f830007c34000f873451e34000f850001e580005017c2ce58001c960001e31f0b396000684fc33f0d,
    0x0484cd08000e0ef830002605f0a0004c0be1400108af098001f0c000580ce68000e057c10001c0af820002833916000ccf4684f22000300be0c0006017c18001e1a000340ac08f1a000300be0c00098ae458001e08f853c8800201fe0b0000e21f0b398000422872df0d,
    0x1e04f1a0004813e1c0009027c38001e12f830005037c180007c300011033990003e14000f850003c37916000440ce65f0a0009ca0001e02b830007c50000d019cdce50000f850007c50000e859ca0001815c960003e07340685000602f32ff14,
    0x07860000a06728000580ce58000a811cc8001e1bc8b0002404728f860003e1c000f870000e04f26000a06f830000f077c30001f0e0001809e4c00190dcc50001d033947438000f0a000445e64400078a7c28002c19c960001804718f850007850e1b99e,
    0x3c300011033990003e14000f850007437c180007c2be18000f870003e1c0006817c48000a1bc8b0004e61f0c0007c38000a06f820007c5000139b9ca0001f0a000f8a0001102e879cd8002915e0b0003e06732f850006629d37f14,
    0x0f04f870001e180013940003005f12000f8a00015030947c30001e04b870000c09f0e000ccf800393e0004c21c2f33e0007c18001f06000886f830000f837c30001f06000f8a0001002f839ca0001f3e000044b011f0799f000442be35c9f,
    0x3e1c0007860003e0c000f8300070333140007c1be18000b019cd0001f0e000ccf000333c0001ccce61f0e000640ce680005819cc0000b1fc980001e31f0c0007c18000d1d98a0000a10b22f830007c780004029cc3e0c001f0d,
    0x0f08f870000611f0e0007c18001f06000405784c000f860002a15f04000740be080005819cc0001e1a000340ac08f1a0009cd0001702f890007c68000d896c0ce68000f830007c68000782741ce6800188ff860001b113987c18002721f0d,
    0x0f0c0003c23e200009817c18001302f8300070333140000c20605f0c0005c3be080006017c18000c02f83000163f9300003c63e1800139a0001611f04000f8d0001302f859cd0000f02f820007c68000b895c1ce68000a93e4500018045816c19e48001f0d,
    0x07860003e1c000f870001805f060007caf830000f837c3000160339a0001805f06000300be0c000f0d0001e31f0c0007c10001f04000ccf0001608f877c10001f040007c7722c00119b9ce3e08001f1e0003605c0599e0001e5441df0d,
    0x0e0ef830002c06734000300be0c0006017c18001e1a0004428c70f1a000703be100006817c20000f26000f098001f0c0007c10001f04000245e64400058e98dbe08000f82000262b3220003c8cc6df040007c98001f0af823c98003629f0d,
    0x7c30001f0c0009cd800272c0003cb0000f085869cb0001f0c0007c38001806f840003837c180002c5ae1df0c0007c38001602791000222f3220003853e1df0c0002c0be24000f9b000020570f39b0007c58000f850005469f1c796,
    0x0f860003e180003033c70000102f84000422b9160006c26285f0c0007c30000f0e000040be1000038ee458000f1cf8700004067340003c28000c199910001e29f0a000400ce64000b8e4c50001208b837c38003e17e0a0004e70802f850003e3932fe19,
    0x07860002c0672c0009cd8001302f830003e6c0001967c30001f0e0007c38001302f83000122f322000200ac1df0c0007c38000f0a000445e64400078a7c28001712e830003e6c000a826c3ce6c00060ae478000f06f850003e56114f9b,
    0x3e18000f860001804f14000780ae20000c8bcc500013139a17c30001f0c0007c38000602f880007c680004845c34e68000f87000320672c000445e644000684783be180007817c40003e34000780ce6e734000985be44000f85000322fe3588a,
    0x7c30001f0c000080ce6800078500018333220003c53e14000f860004e500005037c10003e28000142361a7360003c38000a06f8200044479160007c4be1c0007817c48003e28000080ce69f0e000785d82800078a7c28001f37f14,
    0x580ce58000f870003e1c000785000222f3220001409a3df0a0003c30000306f82000060df04000886e628000f847c30001f0e0000c1be08000b8ee458001f10f860001e05f100003066628000b816013e1c001310f050001f08f850003e3bc28796,
    0x1402f860004e50000a821cd8000f14000cc50000e0d3953c50001f0e0007c3800333e00078d000303f39a0003e1c0003023c78003e280005413e1e7280003c0be2000120df060000e10b867c38003e140007c2800013ff1a,
    0x0b039ca0001f0e0007c38000f08000f9080001131a17c20000f1a0002c096180007880007c34000a831c63e20000f870000a05f0a000f868000402f873c68000502f850007c68000d826c3ce68001e0c9c50001c10f84000302fe35f0d,
    0x1f08000600be0c000f870003e10001f210002a18f099a10001e34000f870003e10001f0d0003211a0e78d0003e14000f850007c340009025c1be20000f850007c68000d06643be14000c0ce458001f08f88000262b643f0d,
    0x0f860003e20000f860003e2000090ecc50001c02f887c300006087820003e180002817c100009179910003a0d342f860004e68000f880007c680009817844e680007817c10003e340001c32e1673400060e4e28000c81ccebe20001f0d,
    0x1802f830001e34000f015c18000f10000f868001204b837c40000b025860004e6c0005813c20001f360007c0ca667360003009e280005813c20003e1a0002426684f1a0003c28001f360003c53e14001a0c9c50001f10f850001c57c19f0d,
    0x1a073400007c38001f0e0000c0be20000f140003a167280007c20001f0c0007c2000122b98a0003221f0cf840003e08000f82000222f93e0004432c11f040007c10000f360007c34e6c00108a9cc8001706f087c10001c37f14,
    0x08819cc800070cf840003e14000f850001833c320003c31e49f0a0003c70000a06f820000a05f040007c70000b12d043c70000a06f820000a05f040007c70001f0e0007c2800123598a0001e25d0cf850003e65c140005c20e65f0a0004453051f36f8e,
    0x3e1c000f870001e180007827c48003e1a0001008e35f0c0007c38001402f880001405f10000f86800262c99f7c38000c02f880001805f120007cd8001a0a7917c38000508f880003a55f1c0003420e59f0c0003c5fc28000f83000402df37f0d,
    0x1e18000a017c40000c02f880001e0c00060dcc50001c0cf830003e1c000f870003e24000f950001e25f0c0007c38000f02f820003e38000d829ce3e1c000f890003e380003017c39e3800048af8b0000b20f830003435f2af8e,
    0x1f100009cd8000c0278a0003e20000f9b0002a267360007c38001f0e0007c40003e340006c19c21f0e0007c380003027930003e6c000d03783ce6c0005893c50003e340005c0ce527340008c67828000f850003c6ca3598a,
    0x3e140003013c70000902f860003e1400130d7c70000a119a0146be140013940001205f0c0007c28003e280007828e6e7280007c10001f04000f8a0002538f029cd8001f04000986be54000f87000162b93a0001009445f12f85000522df37f14,
    0x3e18000f860000c05f120001c0be24000a0ce45000012e78d1ccbe18000f860001608f060003c58003c160000439e0d60c7900001e4c0005823c18001f260003034660f26000480be20000f930000e6e3307930007c2c000f850001850f27e0b,
    0x0f860003e180003017c48000702f890002433c16000cd09641f0c0007c300005033940001808f16000306782c0007928cf3e180005817c480009039a10000635f320006c11e4df0c0003c500039140004848608f2678a0007828000f850007240729c8a,
    0x1a44f160001c0be1000199f0001e14000f9f000267df0a0003c30001202f830001e40001c900000604714f860001e340013960003e34000f837c30001502f830003e340002043c91e34001f100000a04620f850001031f1be0b,
    0x01823c80000702f84000667c0007850003e7c00099f7c28000f0c000183be0c0003077c1800311ff0c0001006734f860003e24000f890003c37e180007c1be18000f890003e7c0004017c4e67c00010ef858001d12f850002e3593fc90,
    0x1f0a0007c30000902f840003e1400100ae480001c113997c28001f0c000ccf8001f0a0007cf8001702f867c28001f0e0007c38003e240003813c1df0c0007c38003e240006813e1cf240007858000f041853c58001f3fe0b,
    0x1f0a0003809e480013980003e14001f180002a0970b3980002a0672e0003439e4c000f85000284f9140003456685f0a0007c18001f06000f860001f0c0007c18003e180007c1be2400050be478001b06f890001e4f31ff0c,
    0x1f0a0002c19e30000f890003e14000e0ce450001f033987c48000d08f820001e4c000f850003e4c000a886c29e4c000e817c1000272e000f0b8001f0c0007c48001f260005048e30f260007cb8001304f897c28003920f93,
    0x1205f080003c30001802f830003005f06000246fc300004817023e18000f850004e64000f850003e64000f85440ce64000f015c18001f0a0001869e50000101742be180019a00003e6400011f3c96680001e200002405e0b9a00001667c167a0,
    0x0f860003e180013990000205f080007cc800333c6069cc8001f0c0007c38001f0e000186782c0005847c3be180003013c98000f0a000b0672580005017833e14000f870003e640007877c24e64001f0bf050000b0ef850001667425e0b,
    0x091af850002a0672e0007c18001f06000b05f85c0001947c2c055f120003423e080007920001205f08000f890001b0ad843c90001d10f820001205f08000146b240000f857c43e10000f830003c300007833c60000c17f100002a0550af890003037915f0c,
    0x0f0c0007c28001e02b830003e14000a0b3ca0000340f860002204f200007c48001f12000f0b8001f06f860006678000f850007c78000f81742e678000f890007c780007073c1be24000f970000c15f133970006844b29e17,
    0x1f0c0007c300006027930001e1400160ce4b0000a02f067c28001f0c000ccf0000a06f820007c78000f037c36678000f870003e1c00048df088001e04f877c30001f0e000f8f0000f1ed897c38000e21e0a0002004f20f850007c79939c96,
    0x03817c20001f0a0009cc8001f0a0007cc8000d10f859cc8001402f86000180df040009ca800332a0002869a3272a000ccf0001f0a000f8f0001e0c605ccf0000502f820003e64000201ccf4e64000f950002a0950b3950003a67e3dc8a,
    0x13980001405f0a0002443e1c0004837c28003e300001853a167300007c30001f0c000141be08001f180000c09d0d3980003e180002837c10000f260001c31e4c0007840003e65c160007c13e1000050af90800120ac817c20003e30f93,
    0x0f850003e240002819cc8001f0a000549f22800139b7c480027300004c0be18000f85000663c000a817829e3c000f820003e08001f180003c21b12f820003e08000f1e0003e0b33c0007c78000106f823c78001f1bf1e,
    0x1f080009cc800160cf850003e10000f990002a0d711399000180df040007c38001f08000686fc30000b885c13e100005037c10000502f820003e64000f825c0ce64000f870003c780001837c16678000c8be478001106f877c20003c2ff1e,
    0x2732000440be100002817c48001402f840003e640007925c44e6400078d0000605f0a000500be10000f8d0003c1643278d0003e08000f820003e34000f825839e34000f820003c78000f82ccf0002215c8f0002411f10f820004029733f1e,
    0x1f08000ccf00005127920003e10001f1e0002679f0e0007c30001f0c0007c20001f260005831e10f260007c18001f060007c68001d063813c98001f060007c68001702e833c68001417c8a0000605106f870003e4df1b08a,
    0x04817c20001f0c0007c18001f060007c68001d063813c980006087820000a05f120003c38001e3c000303e678000f860000a05f040007c9800150af863c98001f060007c68000814b867c18002620c8a0001e05806f87000207df1bf1e,
    0x1205f080007c30001f060007c18002e19c8a0003604f18f830000c10f040004809e340007870003c78000607ccf0001f0c0007c48001d27e0b0001c11f12f860003e0c001e17000060570cf830001e5c000f097c38000f35f1e,
    0x5408e3c0007930003e14000f850003e4c000e837c29e4c0006037c10000a06f820000a05f0400078f0000306f82ccf0000a06f820001e1c000f930002e08602f870003e14000f99e450000712f867c2800171fc8a0001a04d0af870003029827f1e] = some [] := by
  decide +kernel

-- p = 67, a1 in [12, 17]: 8774 prefixes, 56 bad tuples
theorem c67_6 : mainCheck 67 12 6
    [0x0c13e180009027c3000272c000481be10001f1600022097093960003c0970c000601be1000199f000667c000606307667c000a073c30000602f870005c2fc140005419821f0c78b0003c0570e000f8b0001e10f879cb0001f3e0004c10631e0999f000723ea2d99f,
    0x078b0002405f06000180be0c0004817c18003e160001441e40f160003c28000102f840000205f08000f858000f08f850001e440005817c18001f220006408c45f0a0003c38001f220003c73e1c000f1ad85000303ef870004a35e23f0b,
    0x19a10002409f0c0007c40001f10000f908000c0cf08cd08001204f860000619f08000241be10001f210001a193059a1000040672c0003c50003c140007c28001f10000c85ce34000d829cbbe20000f8a0006675c1078a0003859f23e0a,
    0x2c0be180009017c18000602f830001205f06000906fc2c000f839ce1e2c0007850000205f08000040be1000090bcc70000f26f850001e440005817c18001f22000ccebe140007870003e440003016c1be1c000b9d7450000f26f870004a34f18f91,
    0x0f860001608f100007c30001f12000985ae5c0007033c4be18000481cd08001f0c0007c4800391e0001c19e25f0c000780ae2000078a0007828000f850002405f10000305fc5800139b1cb3e18000f8a0004e6df12000805d44311fe0a,
    0x1f080009cb0000602f860003e10001f160000a097093960000c09f0c0003c88001f080007c88001510b843c8800140e7860003c0570e000f8b0001f0a000580be1c000f910000e5db107910000a2b9180003c7be20102f84000382ae2cf91,
    0x1f080009cb000160478b0003e10001f160001e38702f840000c09f0c0007c38001f08000186fc2c0004867c3be10000d087c30000b02f890007c58000f850003e1c001f0bf0500007159a07c38001f1c38a0001c1cf14f840003e47c15f16,
    0x0f860004e58000f860003e24001f160002205d13396000161cb080007c30001f120004859e30000581ccfbe180007817c38001e02b870007c58000f850000605f0e000305723c0013955c3be18000f9b0002a0971339b000542fe2dc8f,
    0x272c000601be10000d087c3000090339b0007c58000f850003e240005037c10001f12000f8b0001b04a899cb0001f0e0007c3800121798e0001609f12f870003e1c000710f050000f153977c38000f1c48a0001e29e12f870006667e21f16,
    0x4e580003017c38000f02f870003c0570e000f8b0001f0a0007c20001f0c0007c20003e2c0001c11e19f080007c30001f080007c88000e047867c20000b02f870003e44000a827c31e44000f9b0003025f0939b000302fe2cb91,
    0x7c20000602f860002c08f160007c200033320003033c127320003c88001f0e0007c20001f22000381be21f080003c28001412f880003e44000a011c8be14000f870007c2fc140002c3be14001f190000e0df0ef840000e71e16f91,
    0x580ce580007910001e14000b017c38001f220005008e45f0a0007c20001f0c0007c2000231be0a0002209f0cb840003e18000f840001e30000f887c20000602b870004c43c140007c33e14001f0c0003004f1078c0007c4162278c,
    0x7c20000602f830000c05f060007c20003e160003836685f080007c28001f0a0007c20003e160005c0b015f080007c280006027930003e44000e857c11e4400058c7c18001f220005c33a14f22000f8d1e30000f870001030f23f0b,
    0x02821cb8001f0c0007c18001f06000f85f828000f8298abe0c000f850003e140007870003e4400078e7c38001f0a000780ae2400070b3c60001302e867c28001f060007c88000e02d857c18000f24e0a0000411706f870007028f24f91,
    0x03017c18000102f840002605f060000c0be10000e0bf05000273331c9cb0000102f840001e440007870003e4400078e7c38000f0a000400ce6400108ef8580027384017c2800150539b0003e440007117c28002136e0a0003c04714f870003e71f23e0a,
    0x180be0c000f850003e140007870003e5dc140003c73e1c00078b0001805f06000140be08001f0b0004670f160007c28000502f820007c2c000f027429e2c0007817c10000f220001cd1e4400120ce468000f1cf870006c2d014f91,
    0x3e180000817c20001f0c000cd00003e2c0002831c2a72c0007c38001f0c0007c3800061bf0b0001e1060ef860001e14000f87000423be160002c3be140008813c98003e2c0007c33e14000fa00001e2a7339a0000703cf3be20,
    0x4e700000817c20001e02b880000a05f080007ce0001b04f889ce0001f0e0005043e18000f870003e70000e879ce0001812f860003e1c00108ef8580012139a07c38000f02f880004c41f220007c28000725e0a0001a30f24f87000782df39e0a,
    0x040be10000f870001e14000f87000082bc400002c3be1400078b000140df04000140be08001f0b000160853878b0001e44000f870007c2c0001812c89e2c0000829cd0001f220009ca3e14000c0df0c0000f199a07c38003935f0b,
    0x1e02b880001211f0c0002c21e180007817c40002616f910003e14001397000140df04000600ae20000f9700022057053970003e1c000f870003e5c000e879ce0001f0e000f880e30000503188b625f0e0002467c2800010c7443c25f0e0002081631f2fe0a,
    0x240733a0004c0be24000f880003e2000048bcc6800333f1a17c40000f1e000241be100004837c20003e1e0007c24a50f1e000300ce500005813c48001e140007c28001f10000445e63400078c3c23e2000098c3cc800333b2197c40003a1ff0a,
    0x1608f100003c78001e02b880002405f10000785000151058b3c50000b067870004e68000f015c38001f34000440be1e734000180be1c000f015c38003e1e0003c3964cf1e0003c0be20000f9a000121dd031149cd0001e3a60d000120570cf897c40001f35f0a,
    0x1f080003c28001f100007c20000a14f8b0003e21f0a0007c4800272a0007c20001f2a0005413e25d080003c80001f120007c80000406f827c28001f100007c80001e0d3953c80001a1bc8c0000205712f840003429f2198d,
    0x500be14000a855c20001f060007c18000f17f0a0003c18c0af830002810f040003c80000502f820003e40000e072c69e40000f890003e240007950000a4672a0007c18001f20000380b625f0c000c8bbe34000f867c18000b20f95,
    0x0f840001205f06000240be0c000f840003e2c0003893c7be10000f850003e14000f840003e2c000f84340ce68000f8500022047220007cd0000a0399e7c28000b18f83000382a7220003c81a45f0a0002466644000f870004634f34f8b,
    0x3e14000f850000c05f0e000180be1c00038ab87000061078f7c28001f0a000141be08000f067c10000115f0e0002021a0678e7c28000f26000280be1c001f130003e0df0a7930001a05f0c000f89800042eb87cd09e4c00140df8b0001f08000245062f937f13,
    0x1f0a0007c280027300000c0be20000f980003c1431d3980003e140002837c30000f080000457c38000381342be10000f820003e0800130e9c58000306d897c10001f040007cc00008162067c14e60000f0dcc58001f04f840003c29e1ef98,
    0x1f0a0007c28001f060007c18000615c960003a04b0a7830003e140008817c30000502f82000122bc2e0007c4800050ef820000a05f04000787000023c78e0003e0c00090af0e0001f0e9887c1800381879c0003e1e62af830002c2892df0e,
    0x1404f830002605f08000480be0c0007880003c4e716000583bc05f100000c33e100009017c18000b027840007c4d1180002014e55f093980001e280005813c20001f140002461e10f14000480ce6c000f8a0003e14000a8de458000f20f880002e7551ef8a,
    0x05867c28000b0cf850000625f0a0003c2000131938b0001e05f08000240be0c0004817c18000504f880004431f140003c6be15f06000240be0c0002827c40000318f8a0002e25f0af830001e1c00028a9c580009029a17c38000b39e0b0002e1cf08000806b261f1538b,
    0x0602f870003e14000f850003e2000118b7c50000f1450f7c28000506f820001e4c0007840007c4c00078c7c20001f0a0007c40001018f8a0001819e10f850000a05f04000f898001d0a58a3c9800163938d0002a0703ef84000342b33ff13,
    0x05817c48000304f860003e0c000f830003e28000d847c33e0c000f850003e14000787000422f3220007c2be1c000f850000605f08000f898000c04d853c98001f060007c500015065853c98000221c8d0001004f06f87000062df3af8a,
    0x0f880001a2df0a0002459e14000f88000262f9180007c20000f1a000240be0c000f880007c3400050a7c41e34000f870003e1c001f0d0000e08f0e78d0003e1c00038acca0001f041857c38003c1938a0001e44f10f870001e2ba2df0d,
    0x0a08f18000640be1c0003017c38000702f87000262f9180007c20001f0a0007c28000f10000f8680004047857c40001f0a000500be1c001f0d000124970a78d0000c0a738000f8f8001604785ccf8003c1938a0000c45f0ef88000463fe2df0d,
    0x1f080007c20001f060007c1800091878a0002e19708f830003e100002817c10000f22000f088000718b843c88000502f820000a05f04000485e6740013987c33e10000f83000222cf140001ce3e19004f830003e440010176c19e44001f0d,
    0x1f080007c20001f060007c18001f36000280be11b060007c20000502f820001e44000f0d0001c1c20878d0003e14000f8800020333160008cabe15f080007c18001f360003c13e15b060007c88001904e087c18001f37f0d,
    0x7c20001f080007c18001f06000cce8001f0cf830003e100002817c10000502f820003c340008017821e34000f890000a05f04000c85f230000d88348be10000f830004458f14000300be25f0c000f8e8000b02683cce800333bf0d,
    0x3e10000f840002405f060003c40003e1a0007c23e20000f840004e6c000501cd00001f36000140aa12736000140be240006813c50003e1a0000c0ce59f08000240e680000f9b0003e14001a0c9c50000f20f88000462cf41f0d,
    0x321c70a000240be0c0013960002a21706000f8b0001f0a38d9cb0001410f850001405f0e0005c43a1c000f1f4c58001f080007c30001f0c000386f240000f095c1be18000f860001e4c000a822c0ce58001e13000141b3407930001e2be2c793,
    0x3e10000f840001e140003013c98003e2c0007823e14000f840003e2400199e0007c580006827424e58000f890001e1c000d0d7c70000602b847c38000702b820001e38914000400b609f0a0007cf000133cf87000162be2d38f,
    0x0f880003e200002823c5800040539c00050339160007c20001f100003009e34000901ccf0003c1938a000445f33cf880002804f1a000440be0c000b119c50000f187916c40000f0e000506f22c000a860c0be1c000e9ccc50000f1cf870003e46939c8b,
    0x0a5b3420001c09e34000f870003e1c000b8d645800272878d3c38000f10000340be180006817c30003e180007c20000502f820000a05f04000f860001f04f880003e1c000c8d9c50001e0478d7c3800121d98a0003a2652ef870007840f3df0c,
    0x0702f870002e04f220005409e440001857c38001d23c8b0004e64f267910001e200005812c3800090af870007c300009852c3be20000f820003e08001f0c0003e09f100007c10001f2338e0001804f26f86000442bc260004029604f26f860003a37e33f0c,
    0x0f840003e100007880002e1d706000d06722c000f847c40001f08000780ce6c0019a00007c640008816c266800006813c5000190339c0007c64000f07340be1000078500068327140007c43e14000fa00003007340f850004a2bc33ca0,
    0x0f840003e10000f850003e14001f190002405f0b3990003e100002817c10000502f820003e540003097424e640002817c10000f0e0007ca8002638f870003e14000c119c50003342f827c2800141de0a0001a04d0af870005c33916f95,
    0x0a02f830006674000f870003e1c001f1d000160d312f870001e340004817c40000702f860003e340005862c19e340002813c58000702f860003e34000783c0e9e3400078200028339160004c3be0800038ecc58001f12f820003e37c3bc8b,
    0x3e0c000c023c6800160278d0003e0c00180ce458001f100009cc8000b027840003e0c001f19000162dc073990001604f080000c09e28001f190004c5b33f3990001e14001a0c9c50000d1ee817c28001417c8a0001e49f0a00010ca02f33738a,
    0x07880001604f080002c09e1000078500068327140007c43e140002817c10000502f820000605f060009863e34000909140be200002817c10000302f83000422fc200007c24687340000300be2400030d9c5000080ec817c24e54000b8bf050000f24f850003a37939997,
    0x160678d0003c067360007c08e340007850002a37916000347ba05f0a0007c20001f08000600ae0c001b0ce458001f100007c20001802b830004c339160008cde681f080003c500027140004c13e10f14000f050001f02f850007c3382138a,
    0x1f0a000500be10000a017c20001f0a000608ce28000b863c7be14000a017c2000333a0007c28003e3a0003421e1733a0007c10001f040008c578500006017c4be08000f820007c74000f897c38000915f1b0001815602f870004c3873df1d,
    0x0f080001413e200002827c40000f0e0002ce782c000b873c20001202f8600066800009023c58001f400003c43e10000f830003e0c00090ccc50000b1278d7c18001f060007d0000272e78a7c18001417c8a0000605106f870003a51f41e0b,
    0x07840000a09f100001413e200007870003a733140005c39e100005857c30003340000180be24000fa00003e24404f840003e0c000f830003e50000b858cbbe0c000f830003e50000b82781ce50000c8a3cb8001f06f870004629f40f94,
    0x07840000a09f100001413e200008817c18001d3998a0004a50404f840000e09f0a0001c13e140005853c58000619e0b0000e4d80af840000a09f0a000680be1400038d5c60001706d853c98001a02f850000e327220007c2e68333e000f85f228000f870001e72723e0b,
    0x0f080004443e0c0008887c18001102f830003a733140003c60845f080004443e080008887c10000f16000f058000f02f840004e500002817c10001f28000741607e728000140be08000f940003619f053940007c2c000f870004e45f29e0b,
    0x1f0e0005442e0c0019a00003e1c000fa000066873400003c0be200007817c40001f0e00018cf82c000f840003e18000f86000784c000390346be18000f860003e800006057c36680000f930002825f0e7930001283c17e13,
    0x07079a00000615f0e000240be0c000793000784c0009879cb1e4c000f880003e200004817c18001f200001c19e29f100007c10001f040005c6782c000f840003e08000f900003e09f0c0007c98001b04f860001a41b19e13] = some [] := by
  decide +kernel

-- p = 67, a1 in [18, 33]: 3876 prefixes, 7 bad tuples
theorem c67_7 : mainCheck 67 18 16
    [0x0f840003e10000f830003e0c000a0be450000d04a847c18001f08000680be14000d017c28000a19f0b0003e1c0007930003405f0a0007c98000530f843c98001f060007c9800333a3833c9800111be0a000122333af830003e4e31bc8a,
    0x3e10000f840003e0c000f830007c2c0003027c22e0c000f8400022047220006408e4400048acc88001f0e0007c28001f0a000f85800041ef843c58001f060007c98000a0af833c98002c15e110003608f0af830002235e27f0b,
    0x7c20001f08000680be14000d017c28003e17c8a0002474f22f840003e1000199e0000a05f040007cf0000f12f84ccf0000502f820000a05f040001067c2c0007932873e100007817c10001f3c0007c2cc5333c00014678440008811433e0a72e000a056035f26f9e,
    0x1102f830001614f16000680be14000d017c2800111bf0b0003e1c0007840000a05f04000140be08000b0be4500013021837c20000502f820000a05f040003059e3000139a7c20000f02f820000633914000342be08f22000608f8280001067c2be0df04000687aa7b323c8a,
    0x0f870003e1c000f860003e1800048ce450001c02f877c30001f0e0009cb0000a02f880007c58000f076c0ce580002827c20000c02f89000343fe160006440e45f0e0007c30003e2c000c109e2df0c0002877c28000f830001c2fe2d98d,
    0x1605f080002c0be10000f890001e18000e8fe450001712f860004e580002827c20000a1cf880007c58000e041c7ce580002827c20000702b880007c58000f07c504e58000f89000302cf180003c61e2df120009077830000f830007280e17f16,
    0x02817c200027340001809e4c0007850007c6800199f7c28000502f820006678000c015c40001f3c000741ca5b33c0003c38000a02f880007c6800078e7c38000f02f890003e7800099e7c38000919f0a000140632ef850007c68b3d48a] = some [] := by
  decide +kernel

theorem sorted67 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 67 / 2 → Q 67 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 33 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c67_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol67 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 67 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 67 ≤ s * x i % (7 * 67) ∧ s * x i % (7 * 67) ≤ 6 * 67 :=
  solve_of_sorted 67 (by norm_num) (by norm_num) sorted67

-- p = 79, a1 in [1, 3]: 29679 prefixes, 39 bad tuples
theorem c79_0 : mainCheck 79 1 3
    [0x0f830003e0c000d857c2000051279100024533220007c10001f06000cd3000190d3990007c98001399741a6980005857c2000160c78e0000c3271c0002c74e71f060001439e38001f260000c18b0a58fcd3000331998e000121a72e5913c70003e4d38e,
    0x0f830003e0c000d857c200005127910000a3f3220007c08001f06000cd2800140ef860007c940003057c1e6940003857c2000273c000f0f000180ab839cf0000f24000cc9000080c784c929e48001c920002a2a73c792000789722b992,
    0x0f830003e0c0005867c280005127920000a3f3240007c08001f060007c2000190d3990007c940003857c1e694000f840003419f100001c67264000d869d0be0c0007910006644000304c531e44001c910001e225427910002451e4b991,
    0x1e08000f830003615f080001840e5c00038ce4b8001f020007c1800070af84000281df0c000186ce380007877c1000170ad84000181df0c0001c6725c0008849cbbe0c0013a10007884000b85643ce840007a10003e195113a10007261a47e21,
    0x7c08001f020005c2be100009077c48000719c9b0004e7a730f810003e0400050b7c20002732000e4c8001702e859cc8000d0af840000c1df120001c672600013989cf3e040007860003c8e71a0007c23015f0c000f8c8000f18f860005c9661bc99,
    0x0f810003e040005053c9800131339700042373260009ce3e0c000f810002820f0a000244be2000128de4e000063ce036053e04000f860003e1800038cf0e800273a8865c08001f0c000146e64c000f840002633c260002c4ce5df0c000986c433c3b993,
    0x7c10001f04000602be0c0004863c7800231d38c0003417344f820003e080019a70000a19f12000f938000d069877c4be08000f8a0003e28001110cca80005147957c10001f14000f938000d0cf8acd38000e1de0c000465cf2af8a0000647c3bf27,
    0x0f020001c2be0c0003857c1800050ef890004e3271a000401ae25f020007c20001f080001443e1800028f9c70002734f810003e1000139f000787c000f82000121df0c0008c64e3400119acd33e10001f1f0000a1df0d3a10005263937e1f,
    0x3e04000f810003e0c0004867c4000071b3900003e09f060810003e04000f840004e80001e200001c09308f810003e0c0004867c400005193900003e09f020005033e20000f250003e14000fa00002620f233a00000c3241ff25,
    0x0f810003e04000f850000a1df10000f918001110f85cd18001f020007c2800273e000f0f8001f06f820000619f06000303be1800120cf100002330f82000301df0c000f918001f08000f8f8000f0d3a19cf8003e4ff23,
    0x3e04000f810003e0c000f890000e373260000813e0df020007c08001f080007c480023189930000c1df08f810003e0c000f8a0000a33328000281be29f020002c44e80000f250003e14000913cc78000724f887c48003c41f25,
    0x3e04000f810003e0c000f870003c90000f83cd20001f020007c28000610f860007c940002823c63e04000f830003e1c00110e9c78000104f855c18001f14000f928001d14e827c18000c29c8c0003e19614f87000245221bf24,
    0x3e10000f830003e0c0006087c3000231d38d0003205d08f830001209f020007c20000a0ef86000444a7180007433e09f080007c1800140ef8600044347180003414a65f060002c44e80001722cc88001f0a000446fc300007907c31e48001f25,
    0x0e847c080033460007c48001f12000f918001f08389cd18001d08f810001a15f02000143be2c00038de4c8000d08791785be040006857c0800050ef8b0007c8c0019a5cd18001f120001474e30000e877c2be24001a0ff060001f0c0004114c3764738c,
    0x0f830003e0c0001013c98001f0e38d0007c880005873c1e688000f830000a1df140007c40003e440007c1b8233440007c30001f0c0008476654000f857430e0c000f860000a3f3260007c10002e1b98c0001630f1af860004e42e4538d,
    0x0f8a00066900005813c60001f14000f920001f0a0007c10001f040007c50003e4a0004c5668df040007c10001f0e000f920001e0e904cd30001f0e000f928001602f82cd2800051bc8c0001e30a12f8a000443ba4938f,
    0x7c28001f0a000781be04000793000664c0007851c09e4c000f850003c0df020000843e1c001f24000221dc0a181cd20001f0c0007c3000271d38c0003e19014f850003e18001e229c68001f04000f898000b0ee863c98003329993,
    0x3c10000507399000180cf1c0001439e3800198ccc7000180a38f7c1000030cf830000615f060003c880039220003c23e0800139a0000a11f12000f8d0001f14d889cd0000508f880007c68000f887c54e68001f110004280f1c7910005c6a31bc91,
    0x0f04000683be280000839cb8001208f8a000403b9220007c08000a0af830004e7800079200072480002093c93e080013980003411f0c000f8c0001b067939cc0001a08f860007c600009879cf4e60001f12000082cf2a7920006632a31c92,
    0x3c10001a0cf8b0000e127300004823e2c00190ce488001f020007c18001f060001823e1c000f9e0001e1861af820003e0c000f8a0007c5c00048d7c54e5c000f8a0007c5c0004039d0ce5c001ca10001e2cf2cf8a0007c5f21fc92,
    0x3c10001a0cf8b000020e7300004823e2c00190ce488001f020003c23e0c000e053c18000f24000e490000f06f820003e28000f8a0007c5c00078a3c64e5c000f8a0007c5c000f889cb8003e240005822c2830a7920004633e2fc91,
    0x1449e48000d067c500001073970000a15f140008467854000f810002611f060009cf0000f22000e488001f040007422a0c0001867c2000311be130002e11b163033ca800030cf840003e780013971c7ce78001f110003e287167910004035b3dc91,
    0x0f04000243be0c0001857c18000f22000e488001f02000282be0c00139e000041a73e0007cf000101739e7c10000508f830002c29f0c000b8d6634000f892cabe0c0002847c40001f3c0001c38e6273c000f8880010487920006036319c92,
    0x07820000619f060000c2be0c0007920007248000f810000a0e732000141ce740009843ca8002119e15000023dc06f820003e20000f880000637c2a0004c53e0df100007c40002a3398c0004c7df14f880003c440007923c8800221dc91,
    0x07810001419f060002833e0c0007920007248000d827c0800130af830003a155060001423e1400108ecc78001b04f810004e600001887c30003e300008ceb21a7300002c33e14001f180003a1673c000f890000f14f853c90001e32f9e,
    0x07810003419f080001424e700005843c88003219c920000e09f020007c18001f060000c3be1400190de488000b04f810003e0c000f880007c600003057c1ce60000f880007240000f035441e40001e100003e10b107900006c6221dc90,
    0x1e040002839cc0001a0cf880001419f100008c772400007837c0800090cf830004e780007910007244000f820003e10000f840003e70000b897c24e70000f840003e70000e067824e70001f110003e1090a791000643dd39c91,
    0x1e04000f830003e0c000785cd30001319c920000825a0cf810001615f080009cf0000f22000e488001f040007c18000c0af840000433c260006849e4df060003c7800331e0002023e0cf1e000f07800234078f000403392398f,
    0x7c08001f020007c18001a0ef840007c60000f827c08001f020007c40001f100007ce0001d04c087c08001f060007c5000334c0007c11a0db020007c40003e300005023a2a738000f93000334f9a60006639339f18,
    0x3e04000f810003e0c0007940007850000f827c08001f020007c40001f10000886f248000e826043e04000f830001e2df0a0004478e940009823c1be04000f880001e70000c08181ce70000f940000410f22f880002631824f9c,
    0x1f020007c08001f0e0007c3800221bc910000211f0ef810003e040008849cc000334c000cd30000f18c81cd3000272e000182be18001f17000301a73d3970003e1c001f170003e0c001f260001610b12f8a0003c63e2fc91,
    0x3e04000f810004e5c000c047c48003e2e000643ce7a72e0007c08000c10f870001e50001e140001808b027940003e18000f8600044339220002088c25f0cf810003e18001f170003e0c000f94000361334af860004633e35e14,
    0x7c08001f02000384be0c0005057c4800112398d0001c54e1af810003e04000a063c18000f28000f0a0000e18f813ca0001f080007c20002219c920000e3900c7927c20001f080004866634000f85744be10000f94000261234a7940002c67c27e14,
    0x3e04000f810004e700013a00003e70000f827c08001f020007c40001f10000f8c0001404f819cc0000f060002c3161400090ecc68000504b017c18001f10000f8c0000f0cf830001e400007883c80000641c90,
    0x0f810003e04000a077c20000c0cf840003e78000f013814678000f810004e600005057c20003e300005013e067300003c18000b12f850003e78000d817c18000f10000f8c0000f0cf830001e40000e083c80002e31c90,
    0x7c08001f020007c18001f0e000f8b86300005853c3be04000f810003e08000f89000263f31a0006c4b409f020007c10001f0e00078be6380003055c13e040005842c5000031998d0001c32732d830003c7c000584384ce7c001f18,
    0x1706e81000120df020000c1be0400078d00066340006833c89e340000837c08001f100007c4000211d98c0000e04b06f880001e080001877c2800221cc92000120570af820003e2000018fcc60002736f820007c34000f84000243b31998d,
    0x07821408002730000304be040005857c20003e300001c0be267300003c10a04001399000281df08000f8c800273339c0001625f020003443e10001f180001610f293980001e18001f190003e0c0007903c6000020eb847c3000362ef9c,
    0x0f042810001e08502000304be04000a077c2000163b98c0001c09f1239b0003e2c00139c0003e2c000f19000262d1053990001625f020007c5800231898e0003e1c71cf8b0001e18000f9c0003e0c001b0ee468001a08c0b7c30000f3bf19] = some [] := by
  decide +kernel

-- p = 79, a1 in [4, 4]: 8436 prefixes, 43 bad tuples
theorem c79_1 : mainCheck 79 4 1
    [0x7c10001f04000181be280003837c50002821c8c0006696732f820003e08000d047c38000f1c000e47000011a2883c89e38000795000240df0e0007ca800160eb823ca8001206f870003e540010983c61e54001f0e0003e10f1678f0007032c1fc8e,
    0x1f040007c10000606f8a0000e0df14000507f230000f810003e080019a70001e38001c8e0000821f0478e0003e2c000f8b0007c480008037c11e58000f8b0003e58000b047c5e69c001f0e000060e732f8b000323152dc8e,
    0x0f820003e080003037c50000706f8a000483d91c0007c08001f04000cd30000506f850007c44000b837c11e440005037c28000606f850007c440002833c11e4400078c00072300019a64051e30001e0c0002c2674278c0006c46c4dc8c,
    0x1e04000f820002e2d70a0000c33e14001f110001e0df020007c10000506f840000a0df08000646f2380007827c08001406f84000280df08000f888001e0cf820001e30001c8c000183334e000f06000170929c3c60001e4fc8c,
    0x0f020007c1000334e0003c78003c1e0004d3be04000f82000141df06000041ce84001c8ce468001704f810003e28000f8a0003e50000b033c93e28000f8a0003e50000e83785669c001f0f000080de1478f0007c48c21e0f,
    0x3c08001f04000cd3800160739e0007c9c0007837c08001f04000cd300017067880007c48000b827c08001f0a0007c28003e240007022e08f240007c28003e4c000241be1734c0007878001508d033c78003625e0f,
    0x0f020007c10000606f8a000180df1000078900013027920003e080006037c28001a06f850003c44000f013c88001f0c0007c3000281bc8c0003c18f187820003e18000d13e460001c0af897c3000301be0c0003624b1cf860004037919f11,
    0x0f810003e04000f880003e20001e100003e0d20af810003e04000f840003e10000f11f07800190cf820001e540002857c18001f2a0003c0be08000f840003e54000e845c31e54000f900000e19e087900001238f31e10,
    0x0c11e58000b895c10001f140007c50001f2a0007c08000a06f82000140df040003c600039180007c10e70f180003ca0001406f880003e50000906cd38001f140007ca0001f16f8a0007c30000f8b7c50003a23f27,
    0x0f020002423e080007857c10000f1e000f078000c039a70002e0cf040007c38001f0e000d93723000139b7c08001f140007c50001f28000081ce79f140007c38001f28000081ce79f140007c78000806f873c78002e4fe0f,
    0x0781000160df040000c1be08000c037c38001e4e000300e69c0019a60003e20000f880007c98000f087c08001f0a0007c28003e4c0005c2bc0b34c0007c28003e25e100003c21804f850001e3c000d053c7800023de0f,
    0x0f810003e04000f850003e14001f270003a14e1ef810003e04000a837c100027340009cd000140d9a67c08000f280001c38e0c000f940002a09e027940003e14000f940004c79f14000f8d0000f0af8a0002253c2139a,
    0x0f810003e040007067c10000506f860007c9c0006837c0e69c000f81000060df040002423e18001f260001809f039a6000020df040003c78003c1e000041be0734c0003c28001e24e100000e29f0a0007c78000b14f850006031e4de0f,
    0x0f810003e04000794000240df0a0007ca000334d9a70003e04000f820004e640007990001c099033990003e08000f8400032379180005413411f020007c20001f280003c1be11f04000f8c800030ef867c20000f29f27,
    0x1f020007c08001f100007c40003e4c0007c0863334c0007c08001f04000501ce6c001f27000140a738f810003e080001877c30003e260005410e3df020003c20003e260007c13e1000071af860001710f840005c4ee4ec8c,
    0x1f020007c08000a0af880004e7000139c0000c1e740f810003e04000c077c30001106f880007c9c0007881863e040007820000a0df0c000f898001f02f820001e10001f130003811f040007ce000273af840005c4e81939c,
    0x7c08001f020007c38001f0e0006077234000a8b5c53e1c000f810001619f040002823e18000f260001a19e139a60001619f040009cd0002734000545e69df020003c18000c2be100002010b04f830007c680007867c1800381ff26,
    0x07810000611f040000c1be080007847c38001f2c0001418c4df020007c50000306f820003e280007950003e21f020007c30001f0c000f928001e04f8a7c30001f0c000f928001406f86cd28000a1af8c0000e39f14f86000247f118f95,
    0x3e04000f810000a0df0a0007c50001f2a00038abe2c000f810003e08000f8a0003e540002837c09e54000f820003e10000f960002a09a08f810003e10001ca00004e6df04000f100001f14f8b0007c44f2c795,
    0x0f020003c8800140af840001e20001f110003621f020007c10001f040007c3800301c7970003e29f020007c10000906f840007c440004036c11e44000f870003e540007837c11e5400180d64b8000e12f88000603be4bf11,
    0x3e04000f810001619f040007c38001e2748d0003e14b0ef810003e040003037c10001f0e000e500001504f877c080006067820003e20000798000260db033980001415f080003ca00002267940003e600005857c3ce60001f27,
    0x0f810003e04000f830003e0c000f950001e05f0e0007c08000f220003023e14001f110000410b2a7910001e500006047c28001f280005009658f280007c18003e22000701be2800170ee460001906f870003235f2df11,
    0x0f860001e5000078a5408001f0c000f898000606f86cd38001f040007c10001f0c000f898001802d87cd28001f040007c38001f28000182be08f280009cf000333c0007c54e7800199e0002c15d0ef860006233e4b99e,
    0x0a037c0800170ee810001606730000301be1c0007940002004f280007c10001f040007c30003e26000300bc19f040007c10001f08000f898000c02b047c10001f0800028af8400007017c23e0800140d64c000030e5867c20000a4ef94,
    0x1e500007930003e14000f850007c4c0019a73ca0001f040007c10000f06f860003e500006097811e50000f820001e1c001f130002808e02f870003e14000311e4600005033987c10001c1939d000280d70af870007033e4eb13,
    0x3ca0001f0e0007c40001f0e0007ca0001106f87cd38001f040007c10001f0c0007ca0001812e867c10001f040007c30001e260006c39e4c0007840003c999180007c13e1000060cccb8001710f840007239119f13,
    0x0794000120df020000c1be040013a00003e500013a05009e50000f86000020df020007c30001f28000102be18f280003c10001f0c0007898000f047930001e10000f11e460001c08f820007c800007867c20003e23f13,
    0x0c027c08001f0c0003c10a04000f86000323b91a000545be09f0c0002413e04000b825c08000f0e0009cd0002134f870001a09f020007c30002119c8d0001605a0af860001e10f060007930001004f81cd30003e340007c5be1c001f13,
    0x07039a70000609f020000c13e04000786000723000058c7c30000f260007c58001f16000f898000a0278b3c98001f060007c18003e260002c42e0cf260007c18001f2c0003c0ce5df06000f860001f06f86000504b33bf13,
    0x7c300018047940003e28000f860000a539180006c0ae29f0c0003c90001804f810003e18001f12000184b34a0006013e040001837c20003e240002c99604f240003c28001b29c8e0001e29f0a0003067c6000078f7c28001e27f25,
    0x3c98001f0c0003c1be04000f860007c4c000f818529e4c000f820003e080005057c20001e240003c99e48000f820003e18000694e460000706f817c10000f1200078a3238000f827c48001d33f0c0003e20306f890004236919f12,
    0x0304f810006694000b097c08000f0c000f928000f08f860001e4c0019a60001e11f10000f898000b021963c98001f160007c58003e26000340a62f34a0003c18003e4c0007c5be0c00038df860001c0cf830001e5891bf13,
    0x0f860001215f020007c18001f06000f930000b12e067c18001f040007c10001f0c000e06f2300008017c4be18000f820004e78000f130000678f260007c18003e4c0007009e0df04000f8f000071ab067c1800192df13,
    0x1e2dd02000281be040005037c08000f0a000513783c00078f7c28001f040007c10001f0c0007ca0001c0c9823ca0001f040007c30003e240000c0be19f040007c40003e24000181be21f040002c8783c000f8a0003c47e25e10,
    0xcd38000304f810001e085020009cc0000f300002c0a69e7300000c13e04000782140800190ab840001e500001133ca0001f060007c18001e23c8d0003c0df140007c18000919e100000c05a0ee830007c60000f037c50003626f94,
    0x0c13e040001827c08001f060007c1800091b99e0003e11d0ef830003e140006827c08001f0a000489783c0019a67c50000f220007c28003e22000c129e44000f830007c440018253c88001f320003c7be28000f94,
    0x02823c60001716b810002a2d7020003c2000281fc8c0003621f080003c88000f042810000c29f06000f888000f079253c88001f0e0007c38003e2200030ae698000f870006c4f91c000505669df0e000746fc30000d887c20003e23f26,
    0x07821408001f100007c18001f060007cb0000c08f887c18001f0e0003413e04000f87000544591a0007c0ae15f0e0001413e04000f870005c479180001c0b621f0e0007c18001f2c000780ae09f060002461e40000f075c5ae0c001f13,
    0x1f0e0002409e440005813c68001f0e00060772340007817c53e1c000e897c08001d12f810003e1c000f95e470000102f897c50001f0c0007c30001e4c000cd3e698000f86000503391a0002cb1e35f0c000c467834000f83000184311bf26,
    0x0f870006698000e897c08001f0e000f930000102f897c50000f220003ca0001f0e000f888001d0ef8b3ca0001f0c0007c30003e220002459e55f0c0007c30001f280003816695f0c0008c6725c000f830002653e4d711,
    0x0e29f020001c53e04000f890003e24000a0fa460000a08f8a7c48000f280002c5be040002857c38001f280007c10640f28000685be040002857c38001f280007c3ce68f280003c3000091dc8c0001e55f0c000606f230000f830002655f29e0f,
    0x0a036c08001406d810003e1c000f870005233c200007831e48f0e000501b6040019a5000668c001e2300046952039a30003e2c000f8b0003e50000f033893e2c000f870003e50000f820007c8c000f890004231f29e23,
    0x7c38000f22000444be04000f870007c440005083c39e44000a056c08000f2a0007c38001f2a0007c39e54000f840003e10001f110002098f260007c20001f2a0007c10000519c970002e0df0ef840001663919f13] = some [] := by
  decide +kernel

-- p = 79, a1 in [5, 6]: 14910 prefixes, 59 bad tuples
theorem c79_2 : mainCheck 79 5 2
    [0x09823c78001712b820003e28000f8a000603fe1c0007c08000308f820000611f040003c60003c180007c11e48f180009cf0000506f860007c780003901c6ce78000f8a0007c78000b8b5c14e7c001f0c000340df1478c000183be3de0c,
    0x07810000611f040000c23e0800078c00078300007837c08000f1e0007c50001f14000f878000f06f810004e780013990007c3c000f067c11e3c000f8a0006660000c889cf4e60001f0c0000e11d153980005037e1fe0c,
    0x1e0400078e0003e2c000f8b0007c3800088b4013e04000882cd30001a08f850001e30001e0c0001214c0ef810001e44000d057c18003e1c0005011644f1c0007c58001f220006c10a7cf22000f86000070739a7c58003e3ef91,
    0x1e0400078f0003e28000f8a0007c3c00050f5013e04000882cd30000f0ea82000320df0e000d06e6600002875c13e04000f850003e14001f0f0000625f0a7910003e14000f910000609714f850003c30000f0a3c60001b23e0c,
    0x1e04000c053c88000606f850001e30001e0c0001214e22f810003e08000f820003e2c000fa10004a85f020007c10000b06f850007c7c000e073c6be08000f8b0006660000a829cf8e60001f0c0000e0e734f8b0005035e3fe0c,
    0x3c08000b0af8b0003e24000f890005833c1a0007c4be04000d867c20000c06f840004e6c001c9b000180da08f810001e080001857c20003e3e0000c2b619f040007c48003e3e0003c23e08000f9b0003e11810f89000343df4351f,
    0x0f020002c1be080001837c10001806f870003c3c000b0a641be040005047c10000906f820004e70000f0e0001e09f020007c28001f0a000d0f683000039a9d03e14000f850001a41f240007c3ca5df0a0007ce0000d14b859ce0003e1ff0e,
    0x07810000a0df080007c38001f0e000f870001f0ef810003e08000f82000240df12000f870001212a027c08001f040007c58001521e0d000220df16f820003e1c0008909cb0000d0af087c10000c19f0d0003e11510b870002833c1bf0f,
    0x1f020007c08000e0cf820002611f0c000a87783000139c9ccbe04000f810002215f040009cd00039340005c0ba0a734000502be080002847c30003a1de0c0003c1b24cf810001e0c0007900003011204f830003c340007867c18001e21e0d,
    0x1f020007c08001f120007c4800181de0d0003c24a167810003e040003037c38002732000e4c8000f1eb819cc800273e0000c2be10001f1f0001811d033a10003e24001f1f0003e08001f190000c10f28f8b0005c7dc1bc9b,
    0x0f810003e04000f035c48000f1a000f0680007127813c68001f020009cf8000506f860007c7c0004057c0ce84000f840003e10001f0f0000a20f1cf840003e10001f1f0003e08001f0d0003a2e738e84000783b43fe0d,
    0x1e04000c057c10001f0e0007c38003e1c0003c73e040005037c10001f100007c4000272a0003c13e040003037c10000b0658a0001e84000b833024e84000f870007c380008827c39e38001f150001e29f10f870001c3e818fa1,
    0x3e04000f810000c0df040002c196280007a10002408c033a10003e040013a00000a0df0e0007d00001b16f019d00001f080007c20003c180007c43e10000f840003e80000c077424e80000f8c0001221f0878c0002885741e0c,
    0x0f810003e040003037c1000070cf840003447e1c0006411e45f020007c08000306f820003e28000a0ff870000804f8a7c08001f100007c40000c1e60c0003c29204f810003e20001e0d0001409f1078d0001e34000b845c41e34000fa1,
    0x3e04000f810000c15f0c0001c40e180007a10002a20c033a10003e04000f820000a0df0c0007d00001f02c029d00001f040007c20001f22000101be11f020007c20003c1a000601ae11f040003c68001f14e8b7c20001f22fa1,
    0x7c08001f020007c30001f0c000f870001206f867c08001f020007c38001f0e0007d08001c08f077c08000f220007c58001f2200014fb404f220007c30003e1c000543ae15f0c000306724c0013987c38003e3ef91,
    0x3e04000f810003e18000f860007c380007862813e04000f810000c0df040003c38003e1c000780be1c00139e0003e20001f0f0002a0df1078f0003e180007930002a2a73c000e498001f10f870001831f25f0e,
    0x3e180013a10001e44000f860003e44000f827c300027400006013e04000f860003e80000f827c30001f080007c20001f4000074238067400007c20003c180007c43e10001e0c000180df1078c0001a8761d9a7,
    0x0f850003009f020006013e04000f850000647c180004c52e05f0a0000c13e040001827c08001f0a000308f8340007817c30000f042810004e70001e1c0003e0530539c0002211f060003c8000021e7900007c70000d857c3000361ef90,
    0x0f860003e14000f830003e0c000a0cf068000b103917c18001f040007c10001f0c0003073e44000c047c5be18000f820003e140007a20001605b16f820003e0c000790000047cf200007d1000050ab867c1800363ef90,
    0x0f850003e2c0006077c08001f0a0007c880017025853c88001f0c0001821e04000f850003e440009877c33e140007820003e18000fa1000362df04000701be10000f1f000380a73e0007ce8001508f867c28000e43f1f,
    0x1e0df020007c28000506f810003e140007910000438f220007c10001f040007c20000d43e0d0003c2df040007c10001f080002883e480003019cd3e08000f860002443932000383bc0df04000606ce4c0009077c2be10001f1f,
    0x0f85000120df020001433e04000f850003e440001817c29e440007920000a19f020007c28001f22000480bc14f240003c10000f120007c80000e1cf820001e1c000f900001e1df0400068d78300007897c38003e3ef91,
    0x1c31e44000b875c0800150eb810001e1000050ff068000f18f840004e84000790000160cf180007c80000a0230e4c19e40000f8b0003e2c001f1e0000605f1739e0003e2c000f900003605f167900003e98000f880002a4183d3a6,
    0x03027c0800170eb810002a1d7020003c20000a3de0d0000e21f080003c880027400003c60003c180003c09644f180003c78000906f850007c3c0001022c89e3c0004837c28003e1e0005434e80f1e000f860000b10f840003447a1fe0c,
    0x0f840001e40000b825c08001f080007c80002630f880004e8000078f0003e10001f0f0001a04f18f840003e14000f850003e40000d01542ce80000f850007c3c0007912811e3c00108d7c60000f08f880001835f21f0f,
    0x3e200001837c08001f160007c40000b21a0c0004e61f10000041be040000837c08000f080005c878300007887c20000f04000141be18001f1f0000c7df040007c58003e3e00018fbe0800090cf098000f18f84000643de4371f,
    0x27400007c40001f060007c18000f200003c41e40000f820003e08000f840003e80000a099ce3e08000f820003e10000c0cf0e800170ac887c10001f0600024cf8340002017c1be0800030c9c6800070d39c7c18001740f90,
    0x030ef810002814f020007c18001f060003c80000e06f880003e08000f820003e10000fa10001c05b0cf820003e08000f840003033c3a000380b619f040007c18001f42000741a4067420001463e60000f837c4000274af90,
    0x09823c60000f0478c0003e24000f890006037e180007c0800090cf85000340df0a0003c5800392a0005c10c19f160009cd0000506f860007c68000103950ae1a7340007c48003e34000141863673739a0007c54000f8a0000a6ee19c95,
    0x0f020003c60000a08f850001e28001f0c0002e29f02000183be08000f890003e2400090de510000e16f810004e640004857c10003e180001414e64f180007c48003328000441ce64f28000f0a0000f2af8a0000437e19994,
    0x0f810003e04000f860003e1800050ef868001206f867c08001f020000c11e340013980007860000f8a3444e6000139c0003e2c000f9c0003e0520b39c0003e18000f9c0003a09f0d9a70003e600003825c2ce60001f0c,
    0x3e04000f810001e340002857c58003e1a0002c13e067320007c08001d059a40004e60001e180003628f213980003e10000f840000a39f380002013e11f020007c20003e1a0002436498f1a0007cc00014062825c24e60001f0c,
    0x3e04000f810000608f1a0002c1162800050ef86800273339c7c08001f02000281be14000a027c2800061df0d0002614d26f81000140df0a000281be1400051c9c88001d12d877c08003348000f120000c059a7cd20000f30000742ce60001f0c,
    0x3e04000f810001e340013980007c34000f814011e34000f810004e64000f8a0003c300013993c60001f0a0007c2800171cc950004e71f0a0007c28003e1a000582ae0cf1a0007cc0001312f859cc0001e1bf0c,
    0x0f810003e040008827c18001f14000f0b8001204f819d08001f020007c28001f0a000f86000050cf813c60001f0e0007c38003e180003439e04f180007c28003e340009ce3e14000f970001e09f0e7850000c3be35e17,
    0x7c08001f020009cc8000c04f860007c640005057c0ce64000f810000c15f080003cb000392c0001c3ba04f2c0007c18001f060002c7fc30000f837c08001f060003c7000053cf843c70003e2c0007c58000f38f8e,
    0x7c5000334e0007c40001f10000f938001f020007c5800080478d0003e2800070cf868000306f827c5000090ef820003e2c00139f0000a09e179a70003e2000060cf868000f1c7827c40001f3e0007c48003e1b39f,
    0x0f810003e04000f850003e1400050d7c70001f0a3097c08001f020003c60001f16000f860000c199a70003e10000f840001435f1c0007013e257020007c20003e180005424e70001f13e480001206f8b7c28003e18f9c,
    0x0f810003e040006057c18001f0e0003877c300004857c3be04000f810000611f040003c20a08000f8f0002211f0339c000280db040007c38001f1e0006c0a6127380009cf0001e1a0002419410f1a0003cf0001e10182cd20001f1ff0d,
    0x7c08001f020002c2be100002827c20000f1c0000929e38000f810001615f080001413e10000f9c0002409f0339c0003e0c000f830005031f1e0003c1be1c000f830000643c2e0007023e29f0600058a9e40000f0a7c38000f38f8e,
    0x1e340019a70001e300007860007c300019a77c30001f0e0002813e04000f870007c34000d027439e3400139c0003e1c000f8e0003005b0f39c0002625f04000f860000e06f813c60003a27e12000221652ef860000c70f1df0c,
    0x19a70003e1c0005827c08001f0e000f938001614b07cd38000904f810003e14000f850007c9c000e017c2e69c000f830003e0c00180c7c70000404b811c3be0c000f830000e44f200003ca9e15f06000648e6400007097c3be0c001f0d,
    0x669c00139b000300df020004c23e0c000f9b000280e34f39b0001409f020000c13e040003043c10003e4e000780a42734e0001811e040003837c10001f360004c4be1a7360005c1be08000290e4a8001f0729d7c08002e419900003e1c000f8e,
    0x3c60000f147810003e14000f850007c30000319680be1800078d0001409f02000244be08001f0c0001808d1a78c0001409f020009cf8003e1a0002c24e7cf1a0007c2800091fc960000211702f8b0003e7c000f8b7c3000151d39f,
    0x1f0c0003c6800190af810003e18001f0d000282cf2278d000060a7300009ce0001f0c0007ce0001d04f86cd38001f080007c20003e1a00098c6698f1a0007c20001f38000280be12738000408784400039f3c33e10001f0c,
    0x1d0af810002604f1a0009ce0000f059a40003e70000602cd2669c0001827c08000304f810001e18000a0ff86800031e9017c30000b04f810004e60001e180003a09d133980002c09f060007ce0001d12b849ce0003e300007c13e18001f0c,
    0x742be040009813c680027380006028e60000f0c0000e0de0278c0004e640005027c08000f0c000f8c8000726f860003e10000f840007c64000f027c0be10000f840003e700009028d3ce70000613e480000306f057c30003c31f0c,
    0x078d0001621f020007c18001f06000f8680005027833c68000a04f810000c08f020003c98003e1a0005009630f260001811e0400139f0004e7c000d841864e7c000f830003e700008037c0ce70000f930003e18001f19,
    0x3e140004837c0800030ef810003e14000f8f000280df0a78f000020df020001823e04000f850003e3c000f8a7c28001f040007c10000b1c79d0003e1870ef820003e0800079b0000a0c70939b0003e500001037c53e08001f19,
    0x0f840001609f020002c13e04000f84000023a7240002c09649f080001c33e040003867c08001f080002863e380007817c28001f060007c18001a18f8e0003206538f830003e0c000f0d0004068f1a000648e640000f097c28003635f0d,
    0x0f850003e24000a036c08001f0a000f128000e02e097c28001f08000501b604000f840003e700013177c2be10000f820003e08000f9c0002e09d0339c0003e08000f0d000209cf1a000f928000b06f057c1000364ff0d,
    0x3c6800334e0003c600005047910007c300007051c69e3000139a00066980004837c28003e1a000703be04f1a000543ae040004837c28003e340005c13c2734e0003c40003e1800088d9e3df10000f88a240000f840001437e34f0c,
    0x0b04f810001609f020006833e040001827c30001f393910001c05f0d9a70003e14000e877c08001f0a00078d0001b081859cd0001d0cf810003e14000d0ef8c8001f085887c28000f060003c80000f0cf830007240000b820823e0c001f0d,
    0x0d0cf810003e14000f830003e0c000f1a0000219f0739a0003e100003023c08001f080003863e3c000782543be10000a023c08001f080006060e4400078c7c2be10000f830005031f1e0000d0ce79f06000308f2400003827c21e0c001f0d,
    0x3e1c000f8b0003e24000f870003e38000701785be1c000f840004e70000f840003e380008877c21e3800078d0003e10001f0d0000c05f16f840001e08001f0d0003e25f0400058b7844000f0b7c1000273ef8e,
    0x0f85000280db02000343be04000f850005033c30000681ba2df0a000501b60400078f0003e14000f8f0000468b1078f0003e08000f8200010339440003c1a805f040007c10001f1e000300be0a7380001883e600008833c2be08001f0d,
    0x3e240008877c08000f1a0007c48003e1a0000c1be24f1a0009cc800110cf810003e24001f190003604328f8b0003e10000f840007c6400010f74226067360007c20003e1a00098ece71d08000088787c000f82000203df37f0d,
    0x1e3400038b1c08000202793000060df12000f86800273eb093c68000612b81000380df100003c1be20001f0d0003e2951678d0003e18000f86000063be18000140ce85f0c0003c2000091df0c0001e39f0800028fce40000f820001e43e19f0d] = some [] := by
  decide +kernel

-- p = 79, a1 in [7, 11]: 27440 prefixes, 40 bad tuples
theorem c79_3 : mainCheck 79 7 5
    [0x0f810003e04000f860003e18001f150003e2c000f810003e14000f850007c54000f8a0002809f100004813e0c00028c7cb8000f1a7947c08001f0a0001463e5c0005846433e14000f9f000100970b39f000424be2be14,
    0x0f810003e040003027c28000604f850001e8c00060acd18001f020007c58001e04b850001e88000f817c50001f060007c180012199910003e19f060007c18000f320002c63e19f06000f0c8001104e869cc8001f44799,
    0x1f020007c08001f160007c40001f46000241be21f020007c08001f0a0007c28001f460003813a073460007c50001f100002861e380000827c53e20000f850004a41f18000643162df0a000f877834000c067c1be14001f16,
    0x0c039a40003e28000f8a0001e09f080003cc00005213980003e180019a30003e1800078c0001e18f180007c18001f06000e8a9e340007013c4be0c000f830003e8c0004817c5668c000c9f9c70001e04d897c18001c30f8c,
    0x1f0a0009cc0000b04f810003e14000f980002a11e033980000609f020009cb8001f0a0007cb800324eb859cb8001f060007c18001f300007c50001f060007cb8000502f839cb8000f299910000209f0e7850004e43e2af98,
    0x3e280005037c08001f140003c28001f180003863e14000f890003e28000f890007c580004817849e58000f870003e1c000fa3000669b3460007c38001f18000780ac1cf18000f888000f22f850004e3fc2d991,
    0x3c48001f140007c38001f0e000147663c000f810003e280004857c20001a06791000289e71a0002418e7df120003ca80018047910003e540005113c51e54000f870003e540003130820674f2a000988ce30000f880007c9df2b98f,
    0x3e04000f810001e4c0002827c20003e260002c13e04f260007c0800090af840001e48001e120003e24000f830003e0c00070cf0d80017162917c50001f06000f898000504f833c98001f24000142320e2387920001c30f41e12,
    0x1f020007c08001f060007c1800061be120002e2c522f8a0003e040004847c10003346000cd1800170268acd18000f2a0002c23e08000f950003e24000f830003e540004847819e54001f230006691f079a30001431b3de1b,
    0x0f810003e040009827c18000f100007ca8001d02f880003e040009827c18001304f830003e5400078114e9e5400078a0001e3c00198f0003c05f140003c2800031938d0003829f0a0007c78000f10f850001233e3b98f,
    0x542ae04000f890003e240007860001e3000058c7c30000f260003c580003047960007c4c000401249be2c000f830003e0c001f130000c05912f830003e0c001f1d0003e29f16000f860001f06f86000463de3a78c,
    0x0f890004e7c000f890001e18000f9f0001e25f0c0003c98001f120002c13e20001f13000301df1339e0001e2c0005827c40003e260003c73e2c000783000063e71c0003c0be0c00038df860001c0cf830005c4d53d38e,
    0x0f860003e2c000f830003e0c00038e3c6000110af867c18000a04f810003e24000f860002048f18000400be25f0c0007c58000f082820003c4c00010b3c98001f0600078ee63c0001017c4be0c000b8d786000071ab067c1800321ff13,
    0x7c50001f120007c48000f0af870003e78000d027c53e24000f8a0003e2c0003825c38001f280007c59205f140007c4800050af870003e500004827c51e500007860003e54f180005c29c45f0c000f86f230000f830004a39b3d18d,
    0x0f830000c11f020001823e04000f83000063f3440000853406732f830000c11f020009cf8001f060007cf8000d0ce839cf8001f040007c10000e3b38d0003e24000f820001e50000f8b0001a333320001880a71d0cf830004038f18f94,
    0x1f10000381be0400078a0001e1400018c9c68001910f850003e24000f890003e20000f950001005b12f880003e240019a50003e540009833c81e540006023c78001f2938e0004e85f140007d28001b10f850003e54d19c90,
    0x7c08001f020007c20001f08000388ce300009027c23e04000f810001619f06000343be0c00091bcc680016045837c08000b0cf830001e40001e100003829b06f810003e10000b119c60000c28f837c20001f200007011c1cf2a7900007c8cf27e10,
    0x0f810003e040007910000a09f08000f888000b04f813c88001f020006010e6c0005027c3800123798d0003e20000f830003e0c00088fe470000c0ef0b7c48001f06000f888001208f867c18001319e0e0003c0a732f830007043e23c8e,
    0x7c08001f020003c88000e06f870007c44000f897c08001f020007c50000506f86000403a7180007c40001f040007c1000211de100003e25f020007c10003e220007c33e1000048dcc6000233ef840006636e2338c,
    0x7c08001f020001413e100002827c20003e46000783181f3460007c08001f14000501be14000f92000100df027920003e2800139c0001e70000f880000a09f080007c90001e0cf8a0007c700003878cc4e70000fa4,
    0x0f8a0004e68000f850003e14001f110003e14e0339a0003e24000f89000140df040007cd8001f021827c50001f120003c38003e340003cabe1c000f850007c44000c025c4be1400130d7c70000f2af870000e97e3538c,
    0x0609f020007c48001f120002c13e1400098d9c6000061139b7c48001f160005c41e04000f8b0007c44000e85605ce70000f890003e2c001f110001409e139a20001e0c000b23cc6800050e7927c18003e380007c30003e45f11,
    0x3e04000f810003e18000f86000283f91a0000813a21f0c0007c08001a04f830001e38001e0e0003e1c0013980003409f060007cc0001f12a0a7c08001f0c0007cc0000406f869cc0003e1c0003889e4cf1c0002894231c31e0e,
    0x1f020007c080027300002411e38000f980003e2471cf810003e04000c825c48003348000cd2000061b3977c08001f060007c18001a1fe0e0003e1c000f830003e600005847c1ce60000fa40000814f2af830006671f319a4,
    0x0f810003e04000f840003e10001f0f0003e20000f810003e240009837c100001187990001a08f20f810003e24000f8b0007c3c000f870003e10000917cc60000804f897c200011199990000a29f16f840001c4392bf0f,
    0x0f810003e040013970001a09f16000f8b8001f100007c08000c0cf840001819f08000b077858000a8b540be1c000f850003e1400018cf0b0001a0af0a7c08001f0a000f8b800020c1845c53e14000b96e4600002046956c5be14001f0f,
    0x0f870003e1c000f880000a0df0c000f938001c0ae097c38001f0e0007c4800100af820003e80000a017c3e69c000f88000180df040007d00001d026887c38000f080003c88000622f840003c34000f827c20001541c8d,
    0x1e240005827c08001f060007c1800091a5920002209b0cf890003e14000f870003e14000f980003e05f120007c38001f0a0003c8800062339f0003e0c000f980001e08f0ef830007c44000f867c18003c1df1f,
    0x0f890002c21f020007c48000f060002c87c3c0005867c18001f0e0007c38000b04f850003e60000d01784be1c000f870002c11f0a000f8f8000504b879cf8000b14f850003e60000a82743ce7c000e19f06000070cf830002e63e3f98c,
    0x0f830003e1c000f870003e0c00060ecc60001c087877c18000f120007c58001f06000607f234000d837c48001f0e0000c23e080007980001e49f120007c58001e3e0005c3ce7c00060df860000f0458b7c18000e3ef98,
    0x0d037c08001a06f810001e400008847c28001f200007c380027300007843e04000903cd18001f300007c0b00ca0b3980003e2c000f8b0003e6000058b7c2ce7c0007820003e40000f8900016339460006459645f040008065036e3ef98,
    0x0f870003e1c0008857c08000f08f8b000283b9180009ceb621f0e0007c38000304f810001e34001e0d0001c11f0e7930001e580001827c28001f2c000381b61cf2c0000c13e14000f960002e04e227960007c34000f860002033439e0d,
    0x0f870003e1c0008857c08000f0c000506f2300007927c30001f0e0007c40000f26000f870001302f873c98001f100007c58003e1c0001c09e2df0e0007c58001f2c000340e491f16000f898000f24f86000646532df0e,
    0x0f860001e380001827c08001f0c000f870001d025933c70000304f810006690000f8600078340009887c36690000f830003e0c001f0e0003e1c000f830003e900002053cabe0c001f0d0001e24b14f860001030f3df0e,
    0x3e18000c837c08001906f810003e18000c0ce498000f10e8a7c30000a04f810001409f020007c30000721e0d0002e07346f860001e540003837c10001e1c0007c38000706f820007c54000d026c19e54000491f868001b1639f7c30000f3df0e,
    0x341be0400078e000340df02000141be18001f0e0001e19f0278e0002c0df02000cd20000506f860003e90000f8698c6690000f820003e08001f0e0002629f16f820003e08000fa40001c49f059a400058373200005c59e0df0400028f5850f2170e,
    0x7c40000304f810003e200013980004e6000058c7c23e200001827c08001f100003c13e100007a40003e233480007c18001f060001c7fc380008066c0be1c000f830003a3fe1c000741be1c001f180003609b14f830004839c1afa4,
    0x0f08a810000609f020003c70000f04f840007c38000d8498c9e380001827c08000b04f810001e09f080003d20001310481cd20001f060007c1800382bc8c0000814f2af830003e0c001f0e0003e1c00180c7c68001f145947c18001918fa4,
    0x1f140006833e040005077c08000f0a000507fc38000b8a7c28001f100007c40001f14000f8a8000c1af883ca8001f080007c20003e2a0004c0ae2df080007c20001f3a000140aa1273a0007d2800134af850005c8e919f15,
    0x3c5ba04000f880003e2000078a0003e3c0007812073e28000f870003e1c000f025c30001f3a000141ce7e73a0007c38000908f860003e90000788580be1c000482cd30001f1e000041be1f3480001c66660000f850006035f48f9d] = some [] := by
  decide +kernel

-- p = 79, a1 in [12, 15]: 13915 prefixes, 52 bad tuples
theorem c79_4 : mainCheck 79 12 4
    [0x3c09e340007827c38001f0a0007c28000221f0d0001e49f16e850002409f0e0004813e1c00078c00078300007883c79e3000139a0003c25f06000f8d00027361909cd0001f0a000f8d0001f141827c28003e180000408c2272ef850007037e35e0c,
    0x1e180007930003e2c000f8b0007c4c000603605be18000b897c1000150278e0001a05f1200024778300008816c2be180007870004e78001f130001e4df0e0007c5800332e0003c73e1c001e170002e05d093970005033c2799e,
    0x1c0be2c00078d0000609f0a0000c13e14001f0d0003410f2c78d0002409f0e0000c13e1400078c000783000139b4c29e30000f830003e0c001f0d0001628b0678d0003e0c00018e9cb0001f127907c18003e18000200ce64c0878c0007883e1be0c,
    0x0702f8b0002409f0e0004813e1c00078c0007830000f860001e34000f850003e14001f0d000362180a78d0003e0c000f830007c340008077c19e34000f830007c68000884742ce68001f0c0002609d0b39d0003835235e0c,
    0x03817c5800020678d0002411f0a0003c60003c180007c30001f0e0007c38000b10f820002c39e1a0004d39c39f0e0007c38001f120005c75c3400058e6c4be1c000f89000665c000a027c4be1c001f0c0001c2672e78c000123b32fe0c,
    0x1e1800078d0003e14000f850007c340004037c43e18000f870003e1c0006817c4800091de0c000140990ef860003e1c0005037c10003e1a0005439608f1a0007c2800332e0001ce4e5c001e170002c0570b3970006830d39997,
    0x7c30001f0c0009cd0000904f830007c6800068e7c34e68000f860000a09f080003c90003c240007c31e48000f880003e20000b13f0600016106137c30000f0a000f8d0000f14f850007c480007024c0be14001f0d,
    0x05099d08001f0e0007c20001f0800044f78300006817c43e1c0007860000c05f060009cc8001e1a0007c13e18000f870000c05f060007898000f0c7930003e10001e260000e0df0ef840003e64000f887c20001c19f0d,
    0x7c38000f1a0007c38000b02f8a0007c340007933c68000602f890003e1c0003017c4800101de0c0003021f14f870004e800002827c48003e1a0007c30000f06000f90000272ef830001e980019a47c18003e27f0d,
    0x07077c1800070339e0004e800006017c18001e1a000300be20f1a0002443e1c0001817c38002732000f0c8001f0c0007c10001f040002cdf830000809cd14e6df040007c10003e400004c11e127400007cc80015025831423e08001f13,
    0x0786000669c0002819cd0001f16000f938001f16f86000120df10000280be1c000f8b000183be1a0006c4be180005017c3800140278f0007c9c000f079ce669c00078a0001c3be1a000702341df14000149723c000f850006263e4e78f,
    0x0f860003e180005017c38000b047880001c3be1a0003c43e1df0c0007c30000f280007812e2c000f94000320d90d3a00003e0450e000780ae20000f9b000380970d39b0001e3c00078f0004e79d0e78f000783c000f85000166f03278f,
    0x669c000a017c300027340003c28003e340003c53e14000a017c30001f120007c48002746000340bc273460003c38000906f82000383273a0007011c19f0e0007c48003e34000100b611f0e0007d18001f12f850003c4f419f27,
    0x19a70003e140003867c20001f0a0009ce8001902f859ce8001402f860001e38000c037c10001f1c000142669cf1c000281be08000f850005c4fc180007c1be19f0a000140be08000f8e0003e1c001f1d000200db0b39d0003849f1d39d,
    0x3e1400008b7c48000f0e0007c2800061f39d000080534ef870003e18000f860003e14000f940003005f0a7940003e08000f820003e380001837c52e18000f820003e38000f867c3800111f98c0002206730f820003e38d29e0c,
    0x1e340019a70000e0cf180003c09e44001f0d0001a04f2878d0003e1c000f87000120df0a000f868001e16d013c68001f0e000241be14001f1a0002209f0f39a0001e20001713f060000f18f880003447c180007c20001e41f0d,
    0x7c20000f260007c32214000f840007c4c000d042879e4c0006037c10000f1c0007c20001f1c0001c13e10f1c000281be080002817c10003e2600088e3e0a734000140be08000f8e0001e44f2c78e000443d93a0007c4465df080004061247e4ff13,
    0x240be10000f860003e0c000f830003e6c000c057c1ce6c0003043c10000c02f8a0000a05f040003c70001f0e0007c30001f1200030666780007825823e24000f830001e540001087c33e0c001e150002815f067950000830e36f8e,
    0x1205f080007c30001f060007c18003e40000382e69df060001821e080006017c50000502f820001e38000f870003e18000f890007c80000f8b3463e24000f83000183332e0009cbbe0c00038cf0a8001b02d897c18000f2af8e,
    0x0602f830004e80000f8a0003e28000f9b0001e117153a00000c10f04000300be0c0002817c10000f1c0007c3800170ae820000a05f04000f900002734a849d00001f140007cd8001e0270a9cd800071fe110001e3c72af8a0003880418f8e,
    0x0f864428000f1c000240be180006817c28001f1c0007c38001f080003c98001f08000f89800180af043c98001f040007c10001f1c0009cdbe08000f820007c4c0003883c8be08000fa4000260df059a4000123fe26f8e,
    0x0f850001205f0c000240be18000f850004c35f1c0009d00e39f0a0003ca0000902f860003e14000f940002c161367940003e08000f820003e5000050e3c11e50000f8200058373200007c3800131ff0c000140dd12f850007848f37e0c,
    0x0f0c0003009e30000f8a0001e1400028df860000f0cf850002410f180000c43e0c00078b0000c37e180007021e21f0c0009cf0000b047830007c78000d02cd14e78000f8a0007c78000b833c54e78001d16cc70001f16f850004e9fe3de1d,
    0x2605f0a0004c0be14000f870003e1c00038e7c68000b1af8a7c38000f0c000180be240005813c28003e180001c63e180002827c4800272e000f860000f24f860001e0c00030e7c68001b0ef830003e5c000d877c18001e49f0c,
    0x048d7c28001d16f850003e0c000f83000605f31e000542cc68e16f890003415f040003c90000b025850007c48000f856851e48000e887c10000b025850000a3592c0002443e147053970003e0c001f120003c0df10792000745b31c0007c2be24001f0c,
    0x0c897c28000522f850000c05f120009cb8003c2e0003c2e28a72e0003043e140003881c18000b025850003c300006812841e30000f820003e08000c8df89000334f3997c10001f04000346fc480000907c49435f040007cb8001f02a829cb8003631f0c,
    0x13980004e78000f870003e1c001f180004e61f140007c30001f0c000140be14001f180003815e0d3990003e180002817c28001f1a0003c33614f1a0003c18001f1a000383be0c000c0e3c80001714f830000a3be3cf8d,
    0x3c60001902f860003205f0c0003c20003e18000182ca61f08000600be0c000c017c18000502f830007c30000b03cd21e30000f8b0003e2c000f930001a05b167930003e2c000f930002625f0ef8b0003e98000f880003834d27f0c,
    0x13980003e18000f860001605f08000f860001002f8a7c30001f100004c13e1c000f880007c60000701cd24e60000f860003e20001f0c0002a15710f860001e0c0007a60003225f06000e530001f14f83000784be31f0c,
    0x0902f840003e18000f830003e0c001f0c0003e04b0678c0000c10f040009cf8000502f820003c6000031f9cc0001f0c0007c48003e18000485be09f0c0007c18001f3e000302e695f06000f918000102f83cd18003e19f18,
    0x0f860003e180003817c20000702f890000a31f3a0004013e25f0c0007c3000140278f0001e2800028de478000f28f8a0004e5c0009817c20001f2e0007c31a5a72e0004c0be10000f970002e08e1f3970000634b420004c08a11f14000846a48b940f97,
    0x1f0c0007c30000b047830001608f060002467c580007967c58001f0c0005009e3c00078a0000a3791e0007c28001f100007c40000919f160001608e10f8b0003e2000008de4780011059a67c4000131be0f0002a09610f8a0004235f45c8f,
    0x7c28001f0a0007c20001f0800014672680000817c2be10000f85000180df04000301be08000e97e478001706f8a7c28000f2c000301be08001f160001609f0a7960003e10001f16000083c61339d7c20003a3e98d0004e85f0ef840001c33c4df16,
    0x3c28003344000500be100004827c48001f4400094ebe14000a017c5800272e0004811e50000f970001a05908f850003e0c000f830003e88000f877c50001f060007cb80019045877c18000529c920000610706f8a0003e5fe3998e,
    0x1604f0a0002c09e14000b017c48000f02f870000a3271a0007c5648e72e0007c58001f160001c12e1c001f1c0002a29b1739c0003e2c0002887c3800331cf8c000161cf28f8b0003212732000f8e0001f0c0003c77c34000f83000145e73df1c,
    0x2c05f120007c58001f160003c18003e380007c30001f0a0007c28000b04f870003e300007852c39e30000f850000a05f0e0007c8800070ac0b9ce0000a02f870003e300003870c29e3000190ee4c0000f12f830004e36e38b8c,
    0x3e280002887c30000f180007c50001f180007c2800272e000281be08000f8a0003e5c000c031813a2a7380007c38001f0e0007cb8000b04e879ce0001f0e0007c60000e02f873c8800051bf0f0004a85f12f8a0002e76836f8c,
    0x7c50001f140007c20001f0800075066340002215013e19f120007c50000604f86000160cf0e000146724c0013219cdbe2800139a0001a04f22000f8d000130cf0a9cd0001f08000f8d00015127937c2000111b9910001e3df12f840006237e34791,
    0x3c28001f14000cd28000702f880003e9400078f7c28001f140007c58000a04f870003e80000b8a7c28001f160009cc8003c320002c3be2d7140003c20001f400003c43e10000f990002e0cd28f84000103df41e19,
    0x0f8a0003e18000f860002a05f060007d00001b04f0a7c30001f140002c43e100001887c20000b199980003e14000f860001605f060003881e30000d027c53e18000793000724c0003867c19e4c001e130003e1c32c7930006c55741c93,
    0x01827c30001204f860002605f080004c0be1000018d2d08001f053215041e48000f025c30002740000481be10000fa000022059091999d00000510f860001e3c001e0f0003e280005813c20001f400007c4ce80000f8f0001e10b2478f0000e80f43e0f,
    0x1f140007c50001806f84000240df08000146724c000f850003e28000f890003e24000fa50000a05b16f890003e2c00139800066600000817c54e7c000f890007c7c000a817c4ce7c001f180003812743398000603574b998,
    0x05017c30001f160007c58001404f830004c54f180005c1ce75b160003c28001302f840002605f080002466634000d8a7c28001f16000480be0c00080ef078001b14f850001e200007a10000c85f10000e508000332f880000a4331a7a1,
    0x7c58000f140007c58000302f84000703bc1e0003c7be28000f025c30001f0e0007c3800333a000540be2df0e0005043e18000501cd300007199980003e14000f8700078900007047c5be1c001f1d0003c10c0f9a40001c3344999d,
    0x7c58001204f860003e20000f88000323b93c0009cebe20000f025c30001f16000480be0c000f9b000220d316a829cd8000908f860001e3c001e0f0003e14000f880003e6c000c877c44e6c000f8f0002805e1078f0004235f37e0f,
    0x1f160003c50001f100007c4000131be0f0002009f16f8a0003c0970c0007c58001202f830001840f180002c3ce69d160002423e180003017c380007199980003e14000f880001e98000981785be20001ca60003e216099a60006637c1e7a6,
    0x1425f160002c0be2c0003017c38000602f8700024373300007c28001f0c0007c30001f100002c8783c000f8a0003e180001837c1000081c78c000061273af860003e2000188d3c60001904e887c30000c1d98c0003e10f18f88000368344878c,
    0x1e140009819d00000302f8b0001e3c001e0f0003c1e43cf850003e18000f860003e200006903c60001f140007c10001f040005881e30000f847c10001f0400024666340006817833e08000f8f000060df10f820004637345e0f,
    0x06837c50000502f850000a05f0a0003c4000063478c0002409202f880000a05f0a0009d00000f0278c0003e80000f86740ce80000f870003e1c000f15cc68001f0ef8b0003e1c000fa00003e19f160000c6fc30000f840006855634fa0,
    0x07813ca8001f160007c58000702f870005c6b31a000388ce69f160007c30001f0c0003c60000f180007c29e28f180007c30000b025870007c5711c0000c0be2df0c000443be08000f900000605f16f860007c30000f840007c6b33078c,
    0x0f8b0003e14000f850003e20000f103c60001f0c3087c28000c06f820003e2c0007840001e80000f8b7c20001f0a0007c400027380007c53e140002817c1000101d98d0001a09f16f8a0003e700009a77c20000f41e24,
    0x3e1800078b0003e18000f890001430f2c0007c4be2c000f840003e18000f840001e80000c015434e80000f820003e08000711cc68001f08f8b0003e0800091fcc680027347892c10000419c8d0001a05608f82000123331afa0] = some [] := by
  decide +kernel

-- p = 79, a1 in [16, 39]: 17550 prefixes, 39 bad tuples
theorem c79_5 : mainCheck 79 16 24
    [0x0f0a0001c0be200003817c40000f08000a077234000d03042be10000d067c10001a0cf820001e24001c920001e05f0a0009cc8000d02f870003e640003085c14e640008887c10001f320005c1228a732000f890000f10f840005c75533c92,
    0x07850001205f10000cd18000f080007d18001f0aa840003e28000f8a0003e24000911f0700010049a27c28001f14000240be0c001f180001805f153980001205f06000f8c0001b14902cd3800191dc8c0000604e06f840006c9fa31991,
    0x0f840003809f120007c40001f08000e508001d1339e7c20000f0a0009ce8001f08000f8e8000f1ef850002405f060003c98003c260003c7be14000f880007c740004957c46698000f930000605710f840007838e3be13,
    0x0904f890002a0473c0007c18001f0600078c323400139e3c3960c0007850000608f1e000500be1000050ff070001a0429b7c28000f28000500be10000f940004e71f0a0007c18001f280007c50000f1dc8c0003e09b0ed830006681d29991,
    0x0f850003e14000f830003e0c000f186468000b0a5872c18001f080002814e60000f8400078380005826c2be100007940003e10000f9400016253087940003e0c000f940003e28000f8e0001e05b0678e0007235529c92,
    0x3e280002817c30001f060007c1800301ba0e0004e81f08f830001e14000f870003e1c001f180003e1df0a000500be18000793000784c000a066813e14000f830007c600000813c1e698000f930000209f067930003463119e13,
    0x0e067400007c48001f060007c18000733e0e0001a05d12f860001e140007017c38000f26000f0980018047937c280027300007c48003e30000400c461f0a0007c18003e30000741bc1a7300007c98001f0cf830007272a3198c,
    0x0e067400003c28000b02f830001605f06000b8c783800050d181be14000f840003e18000f840003e64000f033c4be1800139d0003e10001f1d0001008308f850003e18000f990003409f0d39d0001e4c000d863c98001e3be13,
    0x09817c20001302f840003e0c000f830004037c1c0002409e39f100002833e10000d017c38000f26000f098001c14f8b3c980027300002c09e10001f180003e14000f830007c6000080a5c1ce60000f930003e20912f83000343fe3be13,
    0x4c0be10000f8a0003e280019a5000669400060184be689f140002833e100013980002405f06000f8c0001708b889cc0001f14000780ae1c00090fcc60001b0478c7c5000110ef830007c6000129a5c44e60001f25000181cc1b9a5000704ae319a5,
    0x3e10000f850003e20000f840007c9c0008837c2be10000f850001419f040007c20000f46000302e68c00139e0003e24000f9e0003c2df12f850003e200007900004e75f10000e480001702b043c80003e4efa3,
    0x3e28000f8a0001609f0a0003c0be1c000f9e0001e3c71af8a0003e280013990000e0970e0007ca000150439c7c50000b02f850000a21f0e0007ca0002730f8a0001e18000f990001e25f0c000f86f230000f830006431d32f94,
    0x7c18001f0a0007c28001f06000f8c0001d06f069cc00033460007c48001f060007cf0000e02d897c30001f0a0007c38001f460006c12a1df0a0007c38003e300007c2a20a73c0004887830000f867c1800394cfa3,
    0x1e28000501cd20000c0278c0001e05f100007c78001f0a000241be080004837c10001802b880003e3c0018237c50001f0e0007c3800343ba0e0002e1872ef870003e1c00060ecc60001c123997c3800051bc8c0006698b22f870004036748f8f,
    0x0f080007c28002742000240be0c000fa10001c45806f840003e140006817c38001110f820002247c1a0003c43e100002817c10000502f820003c48000f890000a05f040007d08001b043159d0800201be0c0002a21f0539b0003030e43f12,
    0x7c28001f0a0007c40001f10000e0972300005831c43e14000f850003c19f040007833e08001712e460000b227927c28000f26000280be2c000f930001855f0a7930003e20000f93000086df165959cb800281bf1a0001c28f2af880007233e2ee93,
    0x7c20001f080007c18001f06000506f230000f842473e0c000f840000a05f04000140be08000f120002090f24000140be080002817c10000529c9a000249e740f840003e0c00048fe460001b045937c1800221be0c000262df0ef830000c3b819f12,
    0x0f840003e100005817c18000b02f8300028379180006423e14000f840000a05f04000140be08000f120003e24000f870003e1c00008ee488001908f850003e1c000713e46000334af8b7c3800221be0c0000e0e734f870005035819f12,
    0x0f840003e10000f8a0001e1c000f8e0003829f0e0007c20001f12000700be18000f8e0002a09f093a00003e24000e017c30003e2e000202be25f080003c18003e2e0009cbbe0c00028c1cd000170ef83000284be40b8e,
    0x0f0278d0001a2df0a0006458e140007880003437c180007c20000f22000240be0c0002827c50003e220001c1be28f220007c38001f0e000f888001e12f873c88001f0e000847e6600005822c2be1c000fa60000205f0ef880000c4fe23ca6,
    0x1e04f1a0004c3be140005872c28000702f870003437c180007c20000704f830000e09f060001411e3000070df060001b0c7963c68001f160007c5800394c0002c51e2f34c0007c580026268900002c0934ef8b0003e98000f880003c34727ca6,
    0x5c33e14000b867c28001f060007c18003019e150003005d124057c18000f08000140be080002817c10001e220004c21e440002817c10000502f820003c340007887c20001f06000e8d1e38000e896c3be0c00060c7ca800273ca8a7c18003a23f0d,
    0x0f880000615f060007c58001f10000f88b830000b817c5aa2000028d7c280017027930003e2000160c9c98001f080007c30001f0c0007cf8001b02b869cf8001f0c0007cf80017164829cf8001319e130003a05f10f860007c37e34f9f,
    0x1f100007c48001f0e0007c38003e46000040be21f0e000281be140005017c58001f10000b064e4c000f840003e08000f820007c8c0006919cfbe24000f820001e5c00088b7c4ce5c001e170003419d0f3970007833e47e15,
    0x7c18000d04f890001e34000f830007c34000507384be200007960001604f080007c18001f2c0001431e45f060007c50001f140007cb0000608f0a3cb0001f14000f868001f0a000487663c0007907c40001b2df0d,
    0x1e200007813c60001f160007c5800031bf0c0003e100002827c5000334c000480be28000fa6000241634cf880002405f14000180be28000c0df8600005043017c51e300007870003e98000a860c0be1c00060fcc70000f1cf870004659f22fa6,
    0x07880001e04f180007c38001f0e0000c6fc300007907c400017027950001a05f0c000340be1800060ccc980001027937c40002732000340be18000f990002e150463869cc8001f0e0007cc800170eb829cc800201de130001e2672ef87000728274ef99,
    0x03817c580007027910003e1c000f870003e98000f8718f669800078c0001a05f0c000340be18001f0c0003e10000f8a0003e28001f0c0003a05e1478c0003e1c000fa60001c15e14f87000183f31c0001c10605514f87000069a71df0c,
    0x03817c380017027950002a04f260000c2be1c00058dcc98000d1ad870cc4e5c00078c0001604b0e000242be1c001f0c0003e20000f820003e08001f0c0000e08f2a78c0003e0800118e4c9800272ef860000649f200004029604f26f860003a37e43f0c,
    0x0f080007c40000602f8a0001e1c000e8ccc7000170e7840003e200003891c10000f160006863e500007817c20002730000140be08000f98000465df113980000a05f040007cc0000f207829cc000131be0e0003405316f870003491f3198e,
    0x05817c200027400007c48001f120007c60001f1248d9d000027380002c0be200002877c58001f380003821e527380004413e100003815c58001f380002c0ce827380007c48001f180002c91e51f120004c7783c000f830003c73a46b8c,
    0x7c58000504f840001e400007830003e400007867c18002738000600be28000f8b0003e70000c02cd23e2c000f850003e14000f9c0003a167380007c28001f200007c4000141dc8d0000c7cf22f830002e31f38f90,
    0x0f840003e100002817c40001e02b890004437c240005441a3df080007c20000902f880004e64001c990003c11f160002c0be200009817c4800141fe0e0003e11f160003c18003a1e38c0003619f06000f8c8001b0cf83000647b41dc99,
    0x0f840003e100006817c28000d02f850001233c1c0006018e05f0e0007c20000d02f850001e58001e160002004728f8b0003e08000f820002637c1c0007c13e1c000f8200078940006097c43e08000f960002615f059a50006037c4be16,
    0x3c38001602f860002c05f0c0003c1800141dc8d0002e1cf060000c0be100001817c20000f14000f074e30000f8a7c38000f2c000140be14000f960001e44c1c7960000a05f0a0007cb00012088823869e5800190ce480000f0cf83000064be33c8d,
    0x1f0e0007c38000b02f840001e05f140002c7f234000f823c4be1c000f870003e2c0003825c50003e320001c23a1e7320007c5800050af8a000344be1c0006458e51f0e0003c30003e320003c20265f0c000f86f230000f83000268be33c8d,
    0x2c0be100013a00003e24000f890007c800009827c4ce80000f8b0003e2c000c8a9ce0003e320009cf3e2c000f8b0000406738000f8c8001716d849d00001f120009074e30000f024c5be24001a0ff060001f06000a08dc6784138c,
    0x7c30000504f840001e2c000f860007c380007967c5800273a0001413e10000f860003e7400068f7c34e74000f880003e20000f9d0003a2273a0007c40003e1c0006808e11f160002866640000f830000e30f35f0e,
    0x7c28000902f840001605f080007c28001e1d38c0001c2334cf850003e2c000f8b0003e14000f920004e673480007c10001f040007c90001f12f820003e0800090ecc80001f0e0002461e40000f897c1000234afa4] = some [] := by
  decide +kernel

theorem sorted79 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 79 / 2 → Q 79 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 39 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c79_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol79 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 79 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 79 ≤ s * x i % (7 * 79) ∧ s * x i % (7 * 79) ≤ 6 * 79 :=
  solve_of_sorted 79 (by norm_num) (by norm_num) sorted79

-- p = 103, a1 in [1, 2]: 45526 prefixes, 6 bad tuples
theorem c103_0 : mainCheck 103 1 2
    [0x0f060007c20001b0cf850001e68f2e00014a665c00059b1cbbe0c000f8400066c8000c889d00003e640004d93e0c0005867c280016107920000c3e7240002c94e91f080001449e48001f320000c20b0c593cd9000331f99200012227405973c90003e65392,
    0x0f810003e04000f890003e2400030fe4f8000508e897c10001f020005c3ae140013a200072880006847414e880007871428000314f8c0000e3f93c0009cf4e9df020007c48001e5f3900003e18001f220000441f133a20005cc6621ca2,
    0x1f020007c08000a0a799000262e73e000847e6640013a47c18001f020005051e1400048b7c5000251fca40000c99c06c0c7c08000f0c0007c40000721e250003e05f0c0007c4000051f9990001e24630f86000063fc320002c5ce7df10000987c443c4b999,
    0x3615f060006c2be0c000c077c18000910793000464a71e0007c10001b08f8300066c80002893c90003e640009d4164b3640007c68001f1a0008ca789c0004839d43e34000f8d0007cc80019aecd90000e25e0f0001e3274ef8d00078cb945392,
    0x7c20001f0a0007c20000b1058d000483f33a000040be1970a0007c10001f040007c7000265d38f0003005508f820003e08000f8e00078a4000d037c2be080002887c4800071f3920001c65f18f820007ca40006887464ea4001f30,
    0x1d08f8100066bc000f8c0001e24001f2f00026bdf120007423e040006857c08000514f8e0000e43944000683be043059b10001a15f020001453e38001f2f00066c735e0007c6000052338f0002e1df0af8c000684bc1e0001453e21f120004174c4365f38f] = some [] := by
  decide +kernel

-- p = 103, a1 in [3, 5]: 58849 prefixes, 36 bad tuples
theorem c103_1 : mainCheck 103 3 3
    [0x0f830003e0c0006043c90000512792000663f3240007c10001f060000c33e10000797000725c000a0c7c19e5c0013a10000a15f18000f90800120af039d0800050af8a0007c84000f8a7c6ce84001f170001c70e24797000388731fc97,
    0x7c18001f060001c2ce7c0009057c7000321fc970003e04000f830003e100003057c48001f4e0003060444e073a70003e10000f8d0007c78000d887c6ae0c000f8d0007c780004049d5ce78001cab000163cf38f8d000263fe3dc97,
    0x01923cb8001a12f8d000021273c000482be3400190fe4b8001f020003c1800274e000182be2c000fa70001e4442ef830003e38000f8e0007870000f84584be0c000f8e0007c7c0005879d3ce7c000f9c0000815f1c79c000664ba3fe1c,
    0x7c18001f060001c2ce7c0009057c70003221c970003e04000f830003e100003057c58001323c970001e69a08f830003e10000f8d00078700009057c6be0c000f8d0007c780004049d5ce78000f9c0000a31f1a79c000423cb57e1c,
    0x3c10001f060009d38001b10f870003e9c000f810003e0c000b853c20001e0c685000444bc3800028ea811f04000502b6100002867c28002221c980000e7550af830004ea0000fa70003a1873f3a70003c5c0001a83cb8001147c97,
    0x1e04000f830003a195080003cb800392e0006c13e04000f830001629f08000683be2800110fe4a0001b04f810003e14000f8500066cc0019ae5c29e0c000f85000643d9280009cfbe2c001f17000261cf167970007c7e327c97,
    0x1e04000f830003029f0a0006053e1400110fe4a0001b04f810003e0c000f840000a19f180004c978740003827c08001f080006843e1400090fcc8000110cd857c18000f2a000e4a800275279500078540011a93ca8000f53c95,
    0x1e040007857c20000a16f85000142df0a000887f250000d827c08000f060005033e1c000a067c38002223c980001609f020007c50001f14000f8f8000f0af830003e28001c950003e28f2a000f0a8000f0cf0a9d48000f53c95,
    0x1e04000f830003029f0a0006053e14001112e4a0000f06f810003e0c000f840001619f1a0004c8f25c000f820003e10000f8b00078680009867c19e68000f8b0001ea4000a857c5cea4000f9a0003a2d50a79a000705331e7a9,
    0x0f020003c1800140cf880001814f2e000848664c000b837c08001f080007c20000b0cf8d000263f92e0007c10001f080007c58003e3c000785be0c000f8b0007c78000c067c24ea4001ca90001e19e173a90007c7b3207a9,
    0x1e04000f830004e9c000797000725c0012a77c08001f060007c2000060af8b000423fc38000481ae35f020007c20001e126870007c78000d837024e780013a90007c78000c04953ce78001f170000c14752797000203fe3dc97,
    0x3e04000f810003e2c000f8b000786c000d817c18001f020007c20000a0af88000263f3260006c0be0c000f840000e25f0e0007d20001f040007c58001f480000432e1274c0007cd8000e0a58b3cd8001f48fa6,
    0x3e04000f810001c15f16000382be2c000897cc78000f3a7837c08001f02000282be2c00079a0007868000f0b7c18001b14f860003621f0c0000c9f86400069b3cbbe0c0007857c5000122198f0003e10000f9a0002818b2e79a0007864131e1a,
    0x4c19e5c000b8d5c1800151ab830000e11f1a000a0af23c000f820000619f060000c2be0c000792000724800061b34b9e4800079c0002411f120007ce000054b9b03ce0001208f890003e7000109f3c79e70001f120003e14f1c793000703ec27c92,
    0x4861e48000b8d5c1800151ab830000e11f1a000c49723c000f810001e5c0019b30001e4c001e130000ea8b2e7930003e38000f8e0007c5c000a037c71e70000f8e0003e70000a87cd93e38001f130001615b1c793000705e91fe13,
    0x3e04000f810001411f060003ca0003c280007c13e04000f810001411f060006030e54001090f0a8001f04f810002a317060004823e30001b17e488001f04f810001e14001c8f0003629f0a000f078000714f850002463e33c8f,
    0x3e04000f810001411f060000c21640001f320003e09f020007c08000a08f830000a19f16000f998001f04f810002a317060004823e30001f320000a09f039b20001e14001218f0a0001b14f850003c3c00058a7c28002e33c8f,
    0x3e04000f81000020df040003ca0003c280007c1a209f020007c08000106f820002811f120007cd8001f068827c08000f18e82000161a74a0007cd8001c06f81cd80000f0a000e47800071ef85000723c000f8a0006049f37c8f,
    0x7c08001f020007c18001f0e0003cf8000b0a7877c08001f020007c10001f12000b8bf23c000d896813e04000f820003e1c000f17e47800060ab827c08000b0858a0007c679220001421e65f06000f8f800040ae84384ce7c001f18,
    0x0c0df020003cc8000904f810000611f0c000f8c80033679b00003e300004827c08001f18000f9880002039b37c600009039b20003e30001f190002e0654af8c0001e14001c8f0003629f0a000cc78001b14f850007463923c8f,
    0x1a0df02000cd88000306f810001e2c0019a60004899f160007c30001f080007c20003a32c8f0001805f0cf840001e08000f860003e74000381818be08000f840003e7400079d7c10001f4c0007833e2c000f9b,
    0x3e0c000b825c08001f060002c31610000f19000040cf320005c12e04000f830000c19f080007ce00018025963ce0001f0a0007c28001823c8f0003e29f0a0007c28003021c8f0003e29f0a000c511e3c000f8a7c28003c2df19,
    0x3c08001f040003ca0000608f870007c500005846413e04000f820000c0df14000142ce90000f120002604f240007c30001f0c0005079e640001a11ccbe08000f860007c5000098e7c63e18000f0fccc80015065891463e18001f13,
    0x3c08001f040004823e300009047c60001e240004c09e48000f820003e28000f8a000683fc200005c13e04000f860003e18000faa000361df0d3aa0003e18000faa000322950d3aa00078c00009037c366c0001f13,
    0x0f02000441ce900003037c50000d06f8c0003c480009813c90000f04000501be10000a037c20003421e0f0003809f020009d58000e0af840003eac0013a87c10000f06f860003eac000c069cf4eac000610f878001d152203c78002c27f12,
    0x7c08001f02000281be280003847c28003e260002c2ce7df020007c08000d06f870001a0df0e000f898001b18f820001620b0e0002c3be14000f97f080000f02f8200066c40013b10002e0df0f9b10001e900009075c1ce90001f12,
    0x3e04000f810003e30000f8c00078400001837c13e04000f81000262df04000502be24000faa0001a5d8033aa000222df04000502be24000faa000122df033ac0001e10001514f898000f18f840007c40000f880003e5d755e10,
    0x7c08001f020007c30001f0c000989f8400007857033e04000f810003e08000f8b000644be28000283be2df020007c10001f12000f8a783c0002875c13e04000f86000304fc20000681ae19f0400024c1e40000b03344be18000f96,
    0x3e10000f8e0001e085020007c20001f2e0003c61a09f080007c28001704b810003e10000718f890001f186027c200027560007c28001f2e000180be29f0a0006033e0c000f14000040cf28000756ce60000f833c73e10001f28,
    0x3e30000b8b5c08001516b810001e10000715f078001b10f840001e085020003c10a04000f8c0007840000d011ca3e300007930003019f06000f8980027547930003019f06000f8980023547930007c400003887c20001f55f13,
    0x0c09f020005c5ae04000a8b5c08000f080000cbf83c000d887c20000f2a0009d40000f180007ca8000f28f8c0001e4c0004837c28003e260009d51e4c0004837c28003e26000740c6aa750000488f8700005887c20003e51f13,
    0x3e300000813c980001033a80001e10000513f088001b10f840003e08000f820003e30001f14000201cf2cf8c0003e08000f8b0002656c220004409e55f160007c58003e280005c0ae2d704000f88723c000d887c20001f2afac,
    0x3e100007821408000f2e0007c20001f2e0007c43e10000b825c08001704b810003e10000713f078001f10f840004eac000c067c18001e280000819e500007853c18001f2e0003c1aa0675600044f783c000f887c20000f2ff14,
    0x1e085020003c10a04000f830003e0c0006103088001f04f8e0002e097020007c50001f140009d80001604d81cd800027560007433e10000f14000045cf280007c18001f560007c3b20e7560007d80000f14f8e3c18000f2ff14,
    0x01037c0800130af810000a0df020001873e0c000f14000040cf280007c10001f040007c20003423e25000380d608f820003e08000f84000083cf32000180ba21f040007c30000f56000741ceac00060f9cc800160af867c20002a51f14,
    0x5c12e04000b825c0800061cf810001e2c000796000382cf2c0005c12e040013aa0002215f080007d5000072ac859d50001c1af810002215f080001897840000a017812a367500003c18001f540003c43e0c00018f9c80000c160887c18002738f96] = some [] := by
  decide +kernel

-- p = 103, a1 in [6, 8]: 48691 prefixes, 13 bad tuples
theorem c103_2 : mainCheck 103 6 3
    [0x1f040007c10001f180007c60003023f0f0003e04000f820003411f0c0003c70003621f0f0000c65f04f8e0004e88000d047c30003e440003423a0a7460007c60003e440001c89e61f1800080b7260000f8d0007c3df46722,
    0x7c08001f020009d1000130af860007c8800079a5c3be04000f810000c21f0e0009cf8003c3e000545be09f020003423e180006847c30000e27f0f0000a30810f827c08000f0600078880013067910003e7c000f8e0003c3c621f11,
    0x7c08001f020009d10001f0e000f910001d0af877c08001f02000442be08000f870003e900001877c0ce900005847c10001f100007d20000e04f887c08000f060007888001306791000365fc280007c70003a45f11,
    0x1a11f02000281be04000f880003e2000160ff888002756f880003e08000f820003e2400120ff8880014033ab7c10001f04000cd88000f2400008f9e48000f880002c3f334000381b621f040007d8800120cf84cd88003c3ef92,
    0x3e280001827c08000c0cf810003e28000f220001e627440002413e040006827c08001f140005c9fc3c0003817c2be280006827c08000b10f85000324be1e0001009e48b1078f0001e0c000f11000260cf2200028ebe50000f877c18000e45f11,
    0x3c880033660007c60001f18000f880001614f8c3c88002744000cd90000906f890007c4400070b7809e4400088b7c08000906f890007c88000a877c4e6cc000f8c0007c40000692142ae33364000f8aa250000f840007c3f244f11,
    0x383be0400098c7c08001f120007c48002a21f0f0003e1c524f890003e380001813c80001f1c000f8880011053a20001831f020007c70003e220003423e29f1c0003c30002621f0f0000604320f860003c55c280007c18003c23f22,
    0x3e240013a20001831f020003c18003e440006c33e0c0019b20001e3c000f890007c3c0000819d1be240006827c08001c08f850007c88000b8a5c14e880005877c28003e1e0007c54e84001c1e8ca0001b0cf830005887e44794,
    0x0c027c08000304f810001e340009077c20000f3c000186ce78000f860003e24000f86000103e72a0006c0aa25f0c0007c18001f060001c81e480007026863e0c000f83000123cd22000784be340007128ca8000508b867c18000f22f9e,
    0x1f0c0007c68001708e810003e18000311e4a8001c06f8d7c30001f0e0002813e04000f8600078c4000901786be180001827c08001f0e000307e650000d815c6be1c00078b0003c98000c0b9d30001f620007833e2c000f9b,
    0x0f180006c6be04000d8d7c08000f0c0001494e44000e0c7c30000f1478100066cc0005847c50003e660009d13e30000c0d7c0800160ef8a000624cf200007c73e35d140003c28003e66000345be14000a11e48000170c7850002c6b666790,
    0x9d38001f100007433e04000f880001e68000f8d0000611f020007433e040001827c18001f4e0004433e1274e0007c28001f0a000e8ce6500019b33863e14000f850003c64f200003c2be2800108f3d18002756f8a000143f446f9a,
    0x7c68001f180007c48001f120007d38001e02f8d7c48001f1a0007c70000704b8a0003e68000f8e240be34000f8c0000a15f140007cd0000904f8d3cd0001f120007cd9e3c00059628a3e38b12000f88723c000f830004845b4e590] = some [] := by
  decide +kernel

-- p = 103, a1 in [9, 12]: 51255 prefixes, 15 bad tuples
theorem c103_3 : mainCheck 103 9 4
    [0x7c08001f02000182be100003057c2000071f9a80002e15f1af810003e040003057c2000060af84000063f13c0007833c25f020007c18001f060008c872780001a67c1be04000f830000e8c71e0006c646bdf1000030fe63c0013ab5c43e0c001f16,
    0x3e04000f810003e2c0007940007850000303780e6b8000f810003e2c0005837c48001f5c0003c33e2df020007c600005053a50003c5b3220003c32e31f020003c2800271e0007c5be14001c8f000180ce36f850007249f5de14,
    0x3e2c000f8c0003e2c0005857c2000241f99d0001e34b02f8b0003e34000f8b0003e38000b169c78000802f8d7c58001f180007c70003952000680be35f18000181be08000093e4900005033a17c58003e520007c380010447b0,
    0x7c48001f120007c58001f1c000509784c000b816c73e24000f850003e2c000f850002e5b9220005809e2df0a0002c1be04000f850001ea8000f8a0004e9c0007a00000c9e7400009d38000d0478e7c28001754fa0,
    0x07890002c2df02000345be040007830002e559220002c33e0c000f8a0003e280007877c28003e3c0003c7be24000f8a0001609f0a000f8a0000504b8a9d40000b04f850007c500002017c51e500008a1f078001b0cf830006443e3df14,
    0x0f120003c1be28000f870003e1c000a12e478001f02000242be100004857c20000f20000e480000c0c5907c48000f3a0006011e44000f9d000382a34a79d0003e1c000f9d0004a85f1cf870007c40000f880000c8173bc90,
    0x0f810003e0400079b0000a09f08000f8d800140af813cd8001f02000242be100002827c2000124d99700024ba758f810003e0c000f83000224391e0006833c31f020007c18003e360004413e30f36000888783c000f8e6c23e0c001f12,
    0x1f020007c08000f280005013e1c000f94000060de039af0003e04000c027c58001404f870003ebc000708340e6bc0002829d28000a04f8c0003ec00003027c0e6c00007850003e50000f8a0003c3c000c053c78000761c8f,
    0x0f810003e04000f830003e0c000294e480000b12f8e6c08001f020007c30001f0c0003ca7844000f0a7823e04000c047c10000f10000d8df23c0003096c0be20000f830003c6f9200003052e19f060002cb9640000182741be20000f9d,
    0x7c48000f280007c48000604f8e0003e500000817c4e6bc0004827c08001f120001813e2c001f250002408f38f8900012073600003c7800391e00034dae2cf1e0004c1be30001f25000200a74d3a50007c3c000f85000784574dc8f,
    0x1f120007c48000e06f810001e20000f1cf088001f06f880003e240007037c0800030cf830006040f2a0005c0e6bcf120003c5000060ef840003c536240007c0be280007850000c5391e0007053e14000711f8a8000f04f850007cbbc38795,
    0x3e04000f810003e10000f840006c45c1e0009d63e30000f810001619f060002c3be0c000fa318880016045837c08000b0cf830000c29f060002d1e83c000f8b247be04000f84000184fe22000781e6cdf18000c87bea0000c853c5be30001f10,
    0x7c48001f120007c60001f18000f88000050ef8ccd98001f12000345be040009057c58003e220002c1ae267440005408eb00001827c58003e440005811e273660007c60003e200007c63604f20000c8ae63c000f84000783fa44f11,
    0x3e30000d897c08001b12f810001e10001f100002009b02f840001e440005832c08001f18000f880001202f0c3c88001f160007c58003e22000780b62cf220007c58003e540007c5a8067540007d90003364f84000303fa55f11,
    0x0f200006c4be04000d897c08000f08000f880001f100003c880027580003c60003e200009d63e300013a20000e09f0a000f88800071332a3c88000704f850007c880009029d64e88001c93e478001718f840007cab621e0f] = some [] := by
  decide +kernel

-- p = 103, a1 in [13, 19]: 59570 prefixes, 29 bad tuples
theorem c103_4 : mainCheck 103 13 7
    [0x1e1c0006837c08000b0af81000220df0a0003d80001f16f870001409f020007c20001f08000e8b9e44000f8b7c38001404781000140df0400058bce4c000f8a7c4be04000f840003c3c0003a13c78001125c99000160df04f84000044592bf0f,
    0x1a0df02000341be04000f850003e1400048fe498000f3a5157c28000a04f810002808f020009d480039520001cb8e827520005011e040005037c10000f2f1920003e38000f85000383df2e0009d21e4df0a000f94800171b3a90004c75f2fca9,
    0x0f8b0003e280005827c08001f14000f920000d2ef8b7c50001f0a0007c22204000f850007c900008013c5ce900005837c08001f0a000307e6680008825c53e140007843c18001f5a2910003e1c0007950001614c04795000449141fe15,
    0x7c20001f100002c13e04000f840007c90000c045c0ce90000f880001415f020007c20003c38000285ae21f080002c1be04000f8c0001c42350000344be0df180003ca8003c2a0007c3800272a0004c6bc10f38000047f890921e15,
    0x2c196040005057c08000b06f810001e54001e150003e1c000f840003e20000f8400016433240000c69e61f080007c40001f08000f0e0001804a887c20001f1400038846680000827c62e28001f150003419f14f840001e60b21e15,
    0x7c1800070af810000e15f020007c1800282739100062c8f36f830000c08f020003cb8001f060007cb8001a065143cb80014047810001211f040004c972a4000f8e0001211f040007cb800170a6929cf0003623c900003634736f830003e5cb5b391,
    0x7c50000b06f810003e14000f850003eb40001845c53e140003023c0800273c0007c50001f3c000380ae2a73c0005011e040001836c1000172f3910003e1c000f850003e78000f82742ce78001f30000020a752f850002c3cd5af9e,
    0x3e1c000f870003e24000f890000c439320005429e31f0e0007c38001f1c0000c09e4c001f140000a15f0f3a20003e38000f8c0007c5000018a5c73e1c0007830007c88000f8e7c18000c279900000404f32f830000c3fe45f14,
    0x1615f080007c70001f1c0002c0be10001f290003c0d20d9b00003e2c0004817c30001f160003ce8001f161053ce8001f040007c10003924000441be2df040007c10003e52000040be0a752000f890000102f823ce8003e61c92,
    0x1f0c8850003e38000f8e0001a05f0a0007980001f0e0007c20001f1a0007c2000322238f0001205f1af840003e08000f820005248f1e000284ae11f040007c10001e520001c6cea40002907c7800170af8b7c10002e61f29,
    0x3c09e4c0007827c38001f0a0007c28001427c910003c39f16f850002409f0e0004813e1c000f097c1800262738f0003e300013a00003c25f06000f9000026427959d00001f0a000f900001f161827c28001e2598f0000e8e758f850006243e40795,
    0x0e05f160003c98000304f850000609f0a000f898001a0879c3c98001204f870000609f0a0000c13e1400128fe4f0001f180007c18001f06000f898002742f890003e0c00028f9ce0001f127905c18003631c900003a14744f890006044f45f13,
    0x3c09e640009027c38000304f850000609f0a00098cce3c000f860001e4c000f8b0003e2c001f130003608b167930003e0c000f830007c4c0008077c19e4c000f83000668c0001877c5be0c001e230000e2d15d3a3000063fa4df13,
    0x1f180007c60000c02f830001805f060007898000c3418c3c98001f180000c0be1c00139f000787c000f860003e08000f820002e8671e00004c3e31f080007c10001e4d38f000281df08f820003e7c000b817c43e10001f19,
    0x3e14000f890000c05f060007c28001f29e12000160cf12f850003e100013a00003e10001f200003e1335a0007c10001f040007cd000050cb847c10001f040007cd000020cf823cd0001e2dc90000160de0af820005044b43f2d,
    0x7c68001f180007c48001f12000f898001414f899d38001f1a000640ae1c0003825c50003e260007c41c65f1a0007c6000050af8a0003e680004827c69e68000f890003a8671e0007021e65f12000f88723c000f830004045f4ff13,
    0x3e24000c815c38001f180003c18000c279900003e180007990003e30000f890007c640007817c49e640007940001609f0a0007ca00016043ab3ca0000b04f850003e500009819d09e5000089ef078000f12f830003a51d4338f,
    0x1f18000640ae1c000f8c0001e0c000613cc80001f0c0007c68001f180003c48001f420009d0be24000f8d000362df040007ca000171a7133ca0000f02f8b0003e500009027c61e50000a107cb0001712f830007045f42f94,
    0x1e02b8a0003c057140003c98000f0a000f898001f180009d00000a06f820001e05f12000f900000d053a79d00001f1c0007c70003e400001443e3a74e0007c70003e260007c38002e239900000638608f850007c9b321f13,
    0x3c30001f180001c0be2800078500028479200005c31e14000f8c0004eac0004817c20001f560005c63e180013a400066b8001f240003a0d35d3a40001e5400199500018067483950007254000f8b000243de49995,
    0x3c30001f180001c0be28000785000284b9200005c31e14000f8c0000621f060003c88003c220007021e21f0c0009cf8000b047830003e7c000908cd7be300005823c18001f3e0000c1aa0644939f0007c44000f8b000184be49e11,
    0x7c30001f0c0000c19e50000f8b00040427280003411e51f0c0007c30000a093a50003e2c000490f08800273ef8c000320673c000080ce88000399f088000f0cf8c0001e2800198f0002808754f8a000723c000f85000744be5598f,
    0x0926f850003a2df0a0007c18001f06000e08e63c000a859901c2df12000682be080007980001604b0a000f8c0001f0ad0a3cc0001d10f820001604b0a000149b270000f0e040be15f080007c18001e240003c19e4800111ce478001f0af89000304f921f12,
    0x0c897c2800052ef850000c05f120009d18003c46000742cc827460002853e140007920001604b0a000f890001f180007c10001f04000d8c38440013a53ccb608000f820007c480002017c41e48000fa30000a05f113a30002867e25e23,
    0x3e14000f850003e0c000f830007c4511e0007c30001f0a0001808e880007960007858000f857c58001f180009d08003c420004c0a831f160007c1800301e798000360df120007cb0001b06f89000688701fe16,
    0x3e18000f860003e20000783000787391e0004c43e0c000f860001611f040007c48001639f110001209f12f8600066b8000f890001e8c000d899d18001f10000f0b0001f16000ccb00013042967c18001b5cfa3,
    0x0f8b0003e2c000f015c18001202f830003c54000f850003e2c0013a0000160cb040007880000d025023c80001f0e0007c3800301fe1a0003a04f165870003e1c001f200004278804f837c3800161ef9a0001009302f8e7c38003a2bf10,
    0x0e05f120009d60001204f860002605f120007d60000b26d8b9d60001204f860004e840003027c48001f42000441ae1a742000780ae200009017c40001f580006c32e36758000480be20000fa10002e0d7173a10002c4df1e0007c50001f59398,
    0x1405f0c0002c11e0c0007900001e60001f100001608b307900003e280001817c20001f140003d600030633ac0003e34000f8a0003ec4000f850001e20001f100003e35f10000f8c0001002c8a7c40001f59398] = some [] := by
  decide +kernel

-- p = 103, a1 in [20, 51]: 52360 prefixes, 21 bad tuples
theorem c103_5 : mainCheck 103 20 32
    [0x1f0a0007c28001302f870002605f0e000148724c0006817c53e14000f85000300df040009cf0003c3c00030dbe2a73c0003cd0001806f820003e680006073ca3e280007840003e68000f8b0003e78000b010c33e10001f0f,
    0x0b047880001e50000f015c40001202f880007c500007882cd1e50000f025c58001e02b880004eb00019ac0003e367580002c21e2c000f015c60001e1e0008d01e2cf1e0001c1be30000590f948001f093295059e68001f2c0001220f0311e9d60003259f0f,
    0x0f8b0000c09f120007c580027420009d08000508f8bcd98000604f890003e2c0013a50001e94000a017c3be2c0003017c60001e02b8c0000a4074c0007c280002033ac0003c3c00088b5021e3c000fa10002a0674a3a10001840743f0f,
    0x481be380005833c60000f1e000780ae30001f0f0003e14000f890003e2c000f890007c50000981744e6bc000f8b0003e24000faf0001e2d604f890001605f18000f8780018085816c59e3c000fa60000e0674b3a60006471c1f3a6,
    0x0f015c40001e02b880001e3c0007817c68003e1e0007c5000273e000180be1c0007817c40001f3e0005c21c5273e0007c60001f180007cf8000324f8c9d48001f18000f878000b08f8c3c78001425c910003e3474af8c0000443e53f0f,
    0x1f0a0007c28001f060007c18003e4a58f0003e2b364f850003e140004877c10000f24000f090001f12000140be280002817c10001e2e0007c70001f060003929e3c000d8a7c33e0c000f920001865f0c792000184fe2fe12,
    0x7c400027420002c09e24000f880003e84000b8824bce84000f8c0001604f120007c40003e4a000600be31f10000400ce98000f8c0003e840002817464e940007817c68000d27f170003e14001f310002c10d18f880004cb2720fa1,
    0x0f8a0003e280007890001e05f1a0007c98001804e8a7c48001f140007c70000704b8d0003e4c000f057c51e4c000f8e0000a21f1a000f950001302f8e7c500019093a20003e84f1e00014b3639f12000f88723c000f830000a3fe54b93,
    0x7c40001202f830001604f120007c40000d27f170001e51f1af880004e940005813c48001f10000f92800151a7977c40001e02b8c0000e05718000f9280027444899d28000308f8c000785f9220007c50001421c8f0003c32340f8d00024cfe2ff25,
    0x7c48001f12000241be140003017c58001e2d38f000363872cf890003e240005037c28001e0cf820005c5b9200002ca9e59f120003cd8000a02f8b0003e6c00061d7c49e6c0006817c30001f36000685be1673e000a08fc78000f880007243e3ee9b,
    0x07813c88001902f8b0000c05f160001c0be2c000d11f080001f080007c48001f120003c60003e2a0003011e55f180007c48003364000f8a8001f1270f3ca800180cf830007cbc0009023c4e6bc000fb20001614b16f8c000345be2bcb2,
    0x241be34000f890003e24000f8b0007cbc00080a7c4e6bc0002837c3000060239e0001a05f0c000a08fc78000f840003e08000f820007cbc0007876c4be08000f820004e6c00058b3c48e08001e1b000469961679b0006052e5f39b,
    0x7c20001f080003c680006027970007c88000f880003e100009017c18003364000f8f0001102d84cd90001f140007c50003e3c000540be1273c0003c28000e23f150001e09f0a0007d90001714f850003c8be3d98f,
    0x7c18000d04f890001e34000f83000165bc200007c4000273c0002c09e10000f830007c780004017c1ce78000f8a0003e28001f1e00006a4f2cf8a0001e14000711f8a8000f04f850005c4331e0002ca3229f0a0002093aace3de10,
    0x0f8c0003e30000f8b0003e2c001410e478000102b8c7c58001f18000340be180006817c30001d33b100003e2000079d0001a05f0c0007ce8000b0658c2ce8001f160007ce8000d04e8b3ce8002c37e0f0001e2673ef8b00072a2766f9d,
    0x3c40001f18000cd90001902f8e0003ec8000f840003e30000b895c10001712b820007c4391e0007868809f10000440be1c0003891c10000325f100003e34e28f8c0001e2c0007ae0004e95f16000e570000f24f8b000604fe207ae,
    0x0702f8b0002e04f320005409e640001857c58001d33c8f000202dd0339f3cc8000f180002c0962c0006817c50003e200004c2961df180007c10001f04000f880001f04f8c0003e08000f999cb000273ef860000659f280004029604f36f860003a47e53f10,
    0x3e10000f840004ea40003023ce0003e200007c40001f08000140be2c0005017c58003e200006c23e30000f850003e14001cac0003611f180007c28003e520009d4e6c4000fac0001a057153ac000403ea21f31,
    0x3e240005817c20001f180003c18002722e900000e19f060000c0be10000f8c0003e24000910f078000b0858f7c48000f280002c13e14000f940004ea0f280002c13e14000f940004ea0f2800044f783c000d867c18001f50f94,
    0x7c38001f0e0003c5800030279b0007c580005967c58001f0e000180be14000f8d0003e940008846c3e6c80003017c28001f1a0007d28000502d8d9d28000f10000f8b0001f16f880003ec8000f830002245d4bcb2,
    0x7c70000504f840001e2c000f8e0007c58000b011c3be2c00079d0000c05f0a0007c70003e3a0000c0be3a74a000180be140003815c68003e3a000083061234a79d0001e20001f160003e2df10000508f240000f8300006c4f45f16] = some [] := by
  decide +kernel

theorem sorted103 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 103 / 2 → Q 103 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 51 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c103_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol103 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 103 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 103 ≤ s * x i % (7 * 103) ∧ s * x i % (7 * 103) ≤ 6 * 103 :=
  solve_of_sorted 103 (by norm_num) (by norm_num) sorted103

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [LR7.sol47, LR7.sol67, LR7.sol79, LR7.sol103]
