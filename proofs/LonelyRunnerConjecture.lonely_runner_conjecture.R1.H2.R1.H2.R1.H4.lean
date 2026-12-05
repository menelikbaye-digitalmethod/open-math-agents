import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {19, 61, 71, 83, 97}

Step H4 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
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

-- p = 19, a1 in [1, 9]: 495 prefixes, 45 bad tuples
theorem c19_0 : mainCheck 19 1 9
    [0x1f020007c08000606f820004a203087830004a203087830000e21f04f810003e040005047c1000090a0872c2000090a0872c20000f0ac827c08000206f82000101650c383000101650c3830003e0820c7057c0800250e7850004a1cf0a0001c31e14e06f820000820609383000061470f2883c21e0c0001851c3ca20f08783,
    0x3009f020006013e04000c027c080027113870004e2270e0001040c10d0af027c08000304f810000609f02000843ce180010879c30000f0af819c30000f042810004c1e70c000983ce180011082c1be09f020000449e14f080000449e14f080003c2be09f02000d8372100003883c2262670c0001c41e11313386,
    0x1804f810003009f020006013e040006851438e100006851438e100007050c20e18e04f810001209f020002413e040004051031e0c0004051031e0c0003053c1be09f020005c12e040002879c4000050f3880003e09f033880001a0e310000341c6200003833423e09f020000c196200007049439e167100003824a1cf0b388,
    0x07853c08000a06f810001e0df020002028818f060002028818f060009c34e1df020007c10001f04000cc48e100019891c20001e03306342be08000f820001e10f060003c21e0c0002043009e0df040002c2960c0005852c180007027837c10002713c84000141070d3881c2960c0005041c34e2070a583,
    0x6013e040001827c08000f04281000642670c000c84ce180006041c1ba09f020002413e04000b825c08000a087850001410f0a0005c0be086087850001a09f020001819e140003033c280013046835c09e140007843c18000f087830000c1270cf827c08000f0be0400006212122863419e140001884848a18d06785,
    0x3e04000f81000360a7100006c14e20001f099c18001105088444be04000f81000021c904785000021c9047850005c2730a0003c2c621f020002c116140005822c28001e13383000140e30c2057c08000b0458500008206093830000a1c60ae822821e0c0002081824e0c000287182ba08a08783000721be13383,
    0x07039890001611f020001c0e6240013889c38000c139850002009f02785cc48000304f810000609f02000843ce18001283e430001503007cc4ce180005827c08001b053860000e0f90c0009c3be04a073860001608f0a000e84ca10000f819c4160f312000d837210000d821841e1670c000303ca0fa13c86,
    0x07039890001611f020001c0e6240008828439a14000609cc28001004f813c2e6240004827c08000904f810001608f06000d84ce0c000d82140c61c30d989000160cb020001414e20000284f0400002066027409c12710000341c620000203f040000804b81cc4ce200001832c400016045830439a16710000a43681e709e08,
    0x07039890001e0df02000142be040004051031e0c001b099c18000e03287943060f3120002813e040005027c08000d08f820001c267080000c33e0a70f9890002808f02000181be08001c07e43000260c7037c13e040005832c10001e133840000c08b02784cc48000211306e4200004106053819e11f040009c27c26c0f383,
    0x05847c08000304f810001609f020006c14e18000383e4300033127849c43e040004827c0800050af810000a0a70e000684f81c0005054848611e033870001e09f020007814e18000383e430001504f81883ce180005822c280004103049c18000b04188342960db02000b833814000d821841e1670c0009418611c0fc86,
    0x05847c08000904f81000160cb020001414e20000284f0400002066027409c127100002413e040002857c08000505387000501bc0e000282a424308f019c38000604f810001a0a70e000181f81c0004057413e0670e000281ce20000203f0400004047833c0ce20000f074c180007063859c44e1c000806c82ce0dc11e07,
    0x0f06f810001614b02000381be040005059c38000607e07000181650cd819c38000a04f810002808f02000181be080017099c2000260c7037c13e04000a023c08000308f820006017c0e0004409015f053870004821f040004c2ce0c0019893823a08f020005c3f210000f82342ce1a30e000884ce12707e07,
    0x1c0e6240001827c08000b04f810004e18f06000e84ca10000f819c4160f3120002413e040001877c08000304785000461130a0002c23e04f0a0003c13e040005023c28003813985000140e60cf813c280018043841c180004103049c180003107842c1be04000785f020001f042863019e140010863048612707985,
    0x50096100005827c08000b04f81000180a710000141ce10000f01081ca20f08000142be040002857c08000c0a7840001822308000082c421d027840001e09f020002c11614001e079c18001905286142960df020002c11614001e079c18001905286142960df02000103be10000c029034e20f08000981e82030b384,
    0x1609f020002c13e040006013c180002087830000a127060003c23604f06000142be040007827c08000b04585000082210b1840004e20d0a2877c08000f04f810001608b0a00010442163080009c41a1450ef81000220870c0002434e0c000282342c818f06000443780c0002071c30814f087830004c1390d383,
    0x0b04f8100026067100002c09e0c0001883c180006093830002c09b022883c1800050af810001e09f020002c11614001c069c20000f09186102be040003027c080007093880004613c100005814625b033880000c1cf060004c2ce0c0019893c0b208f060002c4780c0011063c20e20f060000c28e13c11383,
    0x0b04f810004421d020003c13e04000c021c20e0c0002081824e0c001188cc49e0db020008843a040007827c080018043841c180004103049c180023119893c1b6040008811c28000304585000441330a0007c08e1cf0a0000c116140012834c280018022876011e140016038c28000e051873419e140001049c1b01900f985,
    0x05832c0800050af81000160df020009439e140010088c2ce0c0003863c2ce21f020000c13e040003023c08000b04784000321a7080005411e065107840002808f020006811e100010859c2000070e7855809e100001836c1000010a8869c1800070a5031c38e09f02000e432e100003867c1481cf080002034e0f80f384,
    0x05813c1800230cf81000061df020001839e0c0009859c1800050e7859c41e0c0003023c080014047810001208f060006434e0c000b012c21208f060005011e040004847c1000390d3840001a14f086827c08002410f82000081f30b3840006624e08e823c08000309f030001c1060c2882c11e0c0004098c2621590d383,
    0x15023870000a0670e0009c41e100013883c20001b0fc84000320a710d819c3800270c0000410a04f060000410a04f06000f83000270f1099c30001004c019c40001004c019c40003e0c0001c1080660f3860000a0731218300070133060005c0880b3131882c2820c001c04cc18001702202cc4c620b0a083000660cf11f06,
    0x140ce180002819c38001f027850003e04f0a000f0372100004056c14e1e70c000440ce180005823c18000b04783000361f3060000410e0670f3860001206710000240ce20000487f8300010043819c3ce180006838c400003065880001805c05809381ce200001832c40000c02e02c049c0e710000481ae1f908788,
    0x0a0670c000440ce18000188042960c000188042960c000d87cc180026113879c300011033860001a11f040003423e08000f87e4200004030899c3ce180003037c10000606f82000341ee0c0001c43e0a70c0002c19608001389e420000f07189182be08001389e420000f07189182be08001209e031a2190f983,
    0x24166240013889c380027113870000610b0a00040278140008015416624f0a000580ce18000b019c30001402585000101bc0a000340e4247073860002a0670c0007809e10001b06e4200015050881c0c41e70c0007809e10001b06e4200015050881c0c41e70c000b84f20c000108380e624f0a000041b212613e05,
    0x120b312000140c61e10c000140c61e10c0000c21614000804f02800270c9893c28000b047830001608f06000240e624000b06f028000904701843262470a000240ce200006838c400003065880003409f033879c40000d07188000060cb100006813e0670f3880001817906000500b40b3127850007418f11e05,
    0x03123850002a0440c7830002a0440c78300012073120005837814000a8198304213123850001a11f040003423e08000a012c28002009e0500006049089893c28000606f82000160cb040000844c1b908000780ce18f06f82000160cb040000844c1b908000780ce18f06f820001a17c08000c84ba08f0a000442220e713e05,
    0x01021873c280001021873c280004027840001604f08000a02f2100004811c3ce20f08000580ce18000a819c300005039890c18002013f060001e0d6031899c300015033860000a073121830004027e0c0003c1ac063133860002006710000481f2100001026c0ce20f08000041f220000a813028c205047840007c18f11c84,
    0x020430e785000020430e7850000804f080002c09e10001405e4200033127853c20000b0478300012095023830002e08f06000743e60c0008817c10e18f0a38300012095023830002e08f06000743e60c0008817c10e18f0a3830004e20000788000421df0338800072200002812821a16710000603840f808788,
    0x2711387000262670e0009c44e1c000081cc48a10000108702b210000c813c28c2050e784000262670e0009c44e1c000081cc48a10000108702b210000c813c28c2050e7840004e180008813c18003e0c0008449e0e70c0002809e0c001f060003e051044839c30001809c830003e057047830004227e0d983,
    0x00810c39e14000b019c3000150338600002073122840006c1b9080004c4ac04f0b3860003609f02000240ce200002859c4000140a7880003409f033879c40000c027830000608f06000e03660c000681cc4cc18f060000c41e0c001484cc18001802c829c44e18000a04e418000208d815814620d060001c3b210611983,
    0x9c41e10000b019c300015033860000a073121830006c1b9080001414e23313386000200a70e000540ce1c0001823c28003809e050003e08a093873c280002033860001408f0a0008c1f814000d819c31e140001026c09e0c000887f830001e020882c2401e70c0003c2f810000f813c23c08f0a000e421e20a0de05,
    0x13889c380016033860002a0670c000140e6243060000c47c180003014848c20d0b3860000e1df040001411e100005823c2000050fc840006624d052883c20000a053860003a05f04000783660c000785c449e0e70c000140be08000506e4200019026829c31e10000c03f020000f025031811e100004084c1b41ac0bc84,
    0x01021873c28001b04f810000c084027840002208d02784000201a80bc840000c08f030879c31a14000d827c080006042013c200011046813c2000100d405e420000604781843ce18d0a0004408e0c0006013c18000c0b98300062253045053c180027100003c40001d047019c400039100000808a08f07188000041f306788,
    0x33133860001608f06000240ce200006838c400003065880003e0b1121869c400010053870002a0670e0000c11e14001c04f028001f045049c39e140006829c38001602785000161fc0a000280ca1a70e7850003206710000783a60c0003831c24e2270e000742b20c0007843c1cc20f0a0007c3c20f108788,
    0x01021873c2800080a2063c180009033880001a0e3100000c19620000201983c618a073880004819f040001411e100005823c20000e0dc84000080a1124813c29e100003037c10000b065820004e27c0a0003c1c62460af820000a05f04000041f2100003813c18a08f08000401f810000f828848a16710000743c814f11c84,
    0x16033860004c2270e0003009e0c0004853c1800380d9830001a073133063c18000d08f82000140a70c000740be08001706f028000b02f823c24e18000784141000040af820004e27908000904662670ef820001e05f04000e03660c0005012c21608f06000644720c0005817c11c10f06000d02ec18b11983,
    0x8c31e140011863c280011023830001804f06000302e60c0018099c44818f060003423e08000784141000040af820004e27908000100c22670e6847c10000f082820000815f040009c4f210000201844ce1cd08f820000608b06000402660c000b010422608f06000204720c0003011c14620f060008032814f11983,
    0x15022063c1800030e7850004c1a30e0005809e14000587f028000a032869c39e140006847c10000606f82000160cb040009c4f2100011099431e0c108f820000611f040002423e08000c06f028000602f828c39a140003815c1000170fc840004e21d027837c1000060bc83000020c6023885c11e14000484183e60ce11e05,
    0x080a2063c180012129013c280004022063c18001b027850004e27c0a000804ac0460d1881c29e0c0009094809e140002011031e0c000d813c28002713e0500040256023068c40e14f060007c10001f04000502f2100003051839e11f040007c10000306c840000c0cf08f82000200fc08000780c625f04000643ce2760dc84,
    0x09059890000a073120009c31e0c0013863c18002e13c830004220f08386cc48000f0a0004810e047080004810e047080007c280006049893c28000b040863c18000b040863c18001f0a0002414e18f0a0000813604f0600008358139060006013e04e09286341800020d604e418001804f813824a18d06000384e00cf0cf85,
    0x1604f08000c84ce180019099c30001003388000020f9100004808e204051863c200003047850000608f0a000500961000060530200017027853c20000a047850000409b027830003c25f0a0007c10a18c067850000409b027830003c25f0a0007c10a18c06785000081df080004c0ce20f080008019a1a911e04,
    0x0103989142000010398914200011027830001404f06000602720c000882c04ce18f060000c11e140005023c28000404b013c20000f0be040003e08b092873c28000a0478500008096027840001e17c080007c1161250e785000040670c000282f20c0012863c29e0c000886f0180001045019c31610f06000602b01070dc83,
    0x321338600042267100000c11e0c0001883c18001409c830000411b02b028c41a0c0001823c28000a0478500008096027840001e17c080002822e058052863c280016027850003206710000302f220000f814814e1cf0a0001839e0c000985e418001e026850810c1cf060002c4780c000184340ce20f060004022e16911c83,
    0x32133860003a0b3120002c10218f060000813604f060001849e18000c027c09c1250c6830003a0b3120002c10218f060000813604f060001849e18000c027c09c1250c6830001e140005019c38001f0a0004c14e1cf0a0001414e1c000f850002608d06785000200fc0e0009c40e1270e0008c3e813806f85,
    0x32133860000624f0a0001819e14000e819c40003110f8500032067113863c28000b047840003a05f04000140be08000c03f020000f025031811e100004823c28000502f820001814c08000500e225b047850001e05f040005c2f20c0013878c4be08f0a000e432e10000b810c33e08f08000cc39e16613e04,
    0x02063c1800060c7850002c04f0a0001839e0c000985e4180016025859030c1cf06000740be080010895c10000f02f82000141b9060007c1101270c7830001211f040003c0be08000f85b0200003127846c11e140003815c10000c0be040000c062123885c11e14000184f818000e083061441608f060003430c25f0bc83] = some [] := by
  decide +kernel

theorem sorted19 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 19 / 2 → Q 19 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 9 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c19_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol19 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 19 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 19 ≤ s * x i % (7 * 19) ∧ s * x i % (7 * 19) ≤ 6 * 19 :=
  solve_of_sorted 19 (by norm_num) (by norm_num) sorted19

-- p = 61, a1 in [1, 4]: 17169 prefixes, 57 bad tuples
theorem c61_0 : mainCheck 61 1 4
    [0x07820003611f060006c23e0c0002871cb8002519e170001640d1cf820000619f06000ccf000190b3930007c7800099e7c10000b08f830002c14f16000184ce2c0008885c1ce4cf160003c39e2c001f1e0001c18c0838dccf000211398b0004e5672678b0004642e3d38b,
    0x3c10001b08f830003611f060002c34e4800191d9c60001f020007423e0c000e847c18000b0cf85000422731c000ccf3e080003847c1800272e000f0b8001d082939cb800110ef850004c2731c0007c3be133380007cb80015113970006877927e17,
    0x0f020002c3be0c0005033c48000c0a78900046367120007439825f020007c20001f080007c40000615c92000080da10f810003e100004877c30000517e160003e08000f88000546e7120005831e25f080004c56624000a052c4ca58f10000f8dca36119e16,
    0x1f020007c08001f0c0007c30000613c930000231f0cf820003e040001887c20000614f88000462b926000989be09f020001829e100003859c90000713c920003e1272af820003e1800071c9c50001f06000789262c00018794a064df0c000944ec76615c92,
    0x3e04000f810003e0c00139600078580004077c1be04000f810003e0c000f88000244331c0006833a11f020007c2000090ef86000623e7120007c10001f100004474e2c0006057c23e0c000f960000e19911396000643a717e16,
    0x0f810003e040005033c78000c0b393000422731e0001cb1e3df020007c0800140c783000121df0c000144f858000e870c63e217020003c2000090ef860000e2bc2e0007c0be100007857c4000051398f0001e1c61cf840000627c1e000382864272f3960006643c2f98f,
    0x1f040007c1000030af830001e1cf160004c74e2c000f810003e08000f840001414f22000cc74e34000a839cd3e08000f840000c14f1200078f0001e08083ccf000160a78b0004e2a7120000819a2cd12f84000722b9120000834c60f2278b0000e2a617f1e,
    0x3e08000f820000615f060005443e14001f1e0003e04000f820003e100002867c38003e3a0000413c1333a0007c20000310f870007c74000d078c93e0800078b0004e2c0006846c19e2c001e0b000341e73278b000063be3b38b,
    0x7c3000333c000181be04000f860007c7800199bccf0000606f810006670000f860007c70000e8334266700005813c5000031078a0007c780006819c9e6780007850007c7000099c7c28001417c8a000041db0cf850000a37e39e19,
    0x0e847c0800333a0002c09e240007860007c7400099d7c30000d04f810001a09f02000143be2000071c9c50001f08f82cce0000d04f810000a1df10000f8e8000e0af84cce8000f0ef880000a2e712000102bc10d0599c0006833c12000143be15f0c0009c5524a71771d,
    0x3e180006827c08000d04f810003e1800151d1c58001f060003413e040006827c08001f0c000184ce28000f817023e1800199c0002c21d0a000f8e0001a08f82cce0000b0ef850007c700006024c212073380007851824000a076c2ce48f0c0009448c2ee3938a,
    0x5c1be04000b837c08000c06f810001e3c00198f0001a35f0678f000220df02000781be040008067c2800211738a0003e0cf1a58a0001e100008067c2800051938a0003e05f080006c43e180009919c48001f04000f878001f0ac883c7800332198f,
    0x1f040007c10000d0678b0001610f16000844e62c000f810003e08000d047c30001a08f86000623b91a000081e06cf1cf820004e500002837c38003e280003423a0a72a000141be18001f140004e4c90f3950005227c16000081be19e0f99e0005451d2bc8e,
    0x3e08000f8200004127260007826678001d13cc48001f020007c1000140ef850000619f0a00080678400010126433a11f04000301be14000d037c28002313e100000e3e726f820001e2c00198b000060d30e3923c58003c160007c19e40f16000c89822bc2198b,
    0x7c10001f040001c1ce480009037c40002017e110003e04000f820004e5c0003037c28001f2e000543980a72e000301be14000c037c40003315989000321cd12f8200012167300007cb80007093939cb8002417c890003e227305910003a5f91d989,
    0x7c10001f04000241ce640009037c40002113e110003e04000f820004e5c000e833c28001f2e0006038628b0b3970004e480003037c40003e24000742bc0a7240003c23e20001f12000261272f3920002027c1a0001423c1df10f850007c4b217c8d,
    0x07810003e08000d047c30001a08f86000462f91a0003c1be04000f820004e5c0003037c28001f2e0003c1be040005877c30000f1c000e470000906f863c70000606f850003e5c0003841c9ce5c001f0e0003614b1478e0006628f2fc8e,
    0x07810003e080005087c3000050ef8600030333160003c1be04000f820004e5c000b043c70001f2e0003c1be04000f850003e14001109e470000610f857c10001f0a0007cb8001d0cf859cb8000115e0b000261f338f850006231f2fe11,
    0x1e04000f820000a0df0a000181be14001109e470000f06f810003e080002837c20000506f8400030333160003c13e04001393000160cb10000f898000806f829c98000b0a5840007c4c000e849cb8000913e0b000667a53068b0001e6b012f97,
    0x07810003e080013970003e11f0a0007cb8000908c827c08001f04000783be0c0003077c18001317e110002e09f020001423e0c00078e00072380000837c11e380013980003e5c0005859ca4e5c001f0e0000c0cf1478e0000625e2fc8e,
    0x07810003e080013970002c10f1c0007cb8000f06f810003e080000833c60001906f8700022379180005c13e04000f850003e14001089cc50001e0a4837c10001f0a0007cb8001f0a2879cb8001113c8a0000e69f0ef850003c4df2fc8c,
    0x3c08000506f850004e5c0003037c28001f2e0003c1be040007820001810f160002c23e1c000c8ccc58001c04f81000340df0e000381be1400108acc48000f0cf820001c0df0a0007cb80018093929cb8001115c890003e1dc0a7900006629f2f989,
    0x07810000a0df0a0009cb8001d067850003e5c0001111cbbe040007820001810f160002c23e1c001089cc58001c04f810004e480001867c28003e24000481c249f040002423e14001f12000101272f3920003227c160002443e1cd0a78f0006c4b91b98b,
    0x3e04000f810003019f06000cce800273a0002423e0733a0007c08001c0e784000321d708000309662c00070b343be080001867c1800070af830003c4b314000740be08000a047c1800362518a0003e2160f3920001e4000010d3c8000101be10,
    0x3e04000f81000341df060003c88003c22000481be04f220007c08000508f830000a11f06000844e62c0007817c10000d0cf850003011f0e0008c4f83c0007817c10001c08f830001e58000408541ce58000f910003614b0e7910004229626f96,
    0x0781000160df040000c1be08000c839cc0000f2e000380ce5c0000833c60001f0e0007c38001f2c000783be04000f850003e14000909cc50000d053937c28001f0a0007cb00013047877c28003817e0a0003e1cf1af850000c5b214f97,
    0x1f020007c08000f08f830003e1c00098af088000b10d877c08001f020007c10001f10000f07c62c00078b7011e04000f820003e1c000917cc48000f08f027c08001c08f83000262bc220003c71e2df04000f079e240003835c43e1c000f96,
    0x3423e040005037c080027280005023e0c001f140003a0de033940003e08000f820000819f080004c4f23000078c4023e08000f820002818f060008c4f234000e837c0be08000a047c18003e28000142be0a72800078c0001d0f398000042b624798,
    0x0c019ca8000a06f81000300df020001c23a0c000f1400026159073940003e08000f820000e14f08000c05f83c000c853c7be08000f820000e15f06000c44a628000a837c0be080013980001e6000078b3c14e60001e180003415e09398000622741ff14,
    0x13930001e085020007c30001f0c000f8980003053929c98001f100003413e04000f880007c4c0003967c44e4c0006827c08001f100008c4a62c000e877c23e200007830003c4b9180003c4be0c00170b9c48000f12f83000467be27e0f,
    0x0c1df040005c42e08000a885c10001606f8800028339120007c08000908f82000060df040003c58003c160007c11e40f160003c88000506f860003e44000f82cce9e440006037c28001f220002c3666cf22000f858000f067893c58001f23e0b,
    0x160cf820002c19f040000c31e240002851cd0001419c890003e04000d833c10001c067820001e2c001e0b0001e4333c78b0003e20000f880003e44000c057c41e44000f880003e44000b087819e44001f0b0002e20713399000347b913c99,
    0x3c0800120af82000060df04000141be1800030ef058001906c867c08000a08f8200066780000833c58003e3c0003c13e040002837c10000f1a000f068001b093963c680009067890007c78000d823c8e678000f8d0000a2cf1278d0006c79113e0d,
    0x0f02000482be080001837c10000506f86000522672a000641b219f02000281be080005037c10000f16000f058000f04f810003e1c000f870007c38000f837c39e38000f870007c38000e823c39e38001f0b0001e1db0678b0002447e1de0b,
    0x3c08000308f8200066780001049c98003e3c0004cf3e040004847c10000306f820001e2c001e0b000220c716f810003e18000f860005037c180003c39641f0c0007c30003e3c000542be1b33c000f858002726f860007227c3de0d,
    0x0f020007429a080001837c10000f16000f05800110638b7c08000a08f8200066780008039cd0003e3c0003c13e040007910001a0df080007c8800091ad853c88000906f840003e44000a82ccf1e44001f0b0001e1a72478b000702783de0b,
    0x07810003a14d040000c1be08000d037c28001e3dc890002408b20f81000140df04000281be080008039cc8001e1cc8a0001e09f02000181be08000a057c20001e1de0c000261df0599d000260df08000907fc380003872c2be11f040007858000a069873c5800022de0b,
    0x07810001211f040002423e0800078b000782c000c04245be04000b833c10000306f820003821f06000e457224000e84603be04000f860003e18000b0ff060001f0470f7c30001f0c000187f2240007827c1be18001f0b0003021f0c78b000783341fe0b,
    0x3c08000908f82000060df040003c58003c160004418e2df02000283ce5c0008833c50000c0f39700072279140003c6be04000f850003e1400020cf068001b0d99c3c28001f0a000a04f228000602ccf3e14001f0b0001619c0a78b0006837439e0b,
    0x3c0800030cf85000340df0a000681be14001a1ef060003138c037c08001f040007c10001007399000722b912000306a009f020007c10000706f850003e400009063c8be080001847c28001f200001c1b608f200007858001c063873c5800022de0b,
    0x1e040003087c18001408f830001e11f0600078772280007051c73e04000f820003e080005842c38003915c890001835004f810003e0800139900072640006037c14e64000e877c18000915c890003c0df10f820003c2c0001993c5800022de0b,
    0x3c080018103970000808f1e0002419e2c00160df058000f1af810001e1d5040003c3aa080006833c58002113e0b0006679f020007c28001f0a000606f830000b873c6be14000f850007228000b023c29e28001e0a000060cf16f85000383be1fc8a,
    0x3e04000f810001e380003037c28003e1c0006c08c14f1c0007c08000506f820001e34001e0d000220df0278d0000a0df04000381be1000140ae448000310f857c08000306f840007c380003033c49e38000f8d0002a0df0878d0003027e1de0d,
    0x7c08001f02000302be080003037c280028159970003415f06f810003e04000f870003e1c000a0df058000f08f077c080006067820001614b08000604f82c000f847813e04000f870003c380007873c70000b1ba090001e21f0cf870001225c17f0e,
    0x0f810003e040003043c10001d0af840003c479120003c43e11f020007c08001f0c0007c30000e1dc8a0002e21f0cd81000280db040009cd0003934000245be09f020007c30002e1dc890001609f06f860001e340001163c6800102de0d,
    0x3e04000f810001e44000a047c18001f22000401be04f220007c08000a08f820004e68001c9a0003e04f0b39a0003e1c000f870007c38000d8740e1e38000f870007c38000f830453e1c000f9a0003610f1a7870007225b23f0e,
    0x7c08001f02000302be08000c845c28003e3c0002843e1733c0007c08001406f820000c1df06000f8f0000604781ccf0001406f820000c11f060004c87224000884ccebe040007860002a43c1a0003c8be1800070af848001f06f860007229f21f1e,
    0x3e04000f810003e14000f85000783b1140003856671f020007c08001f04000301be20001f0f0000e45404f810003e0800139a00072680007847813e04000f850007c3c0007057811e3c001f1a0002221b0b39a000102ba1fc9a,
    0x3e1800078e0002e15d020007c30003e1c000400be18f1c0007c10001f040007c30003c1a0004c33c08f1a0007c10000306f850007c380007093411e380013980007260000588ccf3e08001f0d0003e1a027398000706b931e0d,
    0x7c30000a06f81000140df020007c3000381dc8a0003611f02f860003e08000f820003e18000c89e4c00006063156033e08000f82000260df0a000f878000b06f877c10001306f850007c3c000f820c19e3c000f0d0001415c0c78d000502f01fe0d,
    0x170ae810003e1c000c027c08001f0e0007870000f0e78e0003e180001827c08001f0c00098a72240003813c4be1800199d0003e18001f1d0003c09e0f99d0001811f06000f8e8001d11397cce80013153890001c0df0e9860001226329f0e,
    0x190cf810003009f020006013e040001866c2000263bc8a0001a05f0d91ecce8000904f810003e14000f850007870000d033c0be14000b825c08000f0e000505ce54000c82580be1c000f850001224b26000100940b23af850003e700002835c2be1c001f0e,
    0x0f8600066780000813c78001f0c000f8f000030278f7c30000b0258e0001e0471c0007c30003e1dc890001e04f1cf860001608f140004819e28001f1e0001a38b1599e0001e14000a0be450001a045907c28001417c8a000280d30cf850007c79e1fc8a,
    0x0c09e4000199e0003e14000f850007c7800068e7c2e6780001827c08000304f810001e18000a90f068000f22f860000609f020006823e0c001f1e0003c0cd0399e0003e14000b0fe45000160878f7c28001e19989000220c70af860007837e1ff1e,
    0x3009f020006013e040001813c80001506f850003c41c1a0006c14e68f220003c78000802791000380df0a000f878002124902ccf0001f100007c40003e1e0003c40e04f1e0003c20001521e0b0001e21f08000b857c5000078c7c20001e1ff1e,
    0x0f850000c19f020001833e04000f850006027c1a0000832a0e72cf850000c10f020003c88001f0a0007c88000102c844ce9e440007820002c0df080007878001e0478f0002c0df080007c8800233cf077c10002e159890004e5e72cf850007224915f0f,
    0x7c280006087810003e1c000f85000643b1140003c0ba1df0a0003c780006087810003e14001f0f0002218b147053c78000f040003019e24001f0f000143d502f820003e1c00120b6448000106b877c100021179890003e1cb1a585000722bc39f0f] = some [] := by
  decide +kernel

-- p = 61, a1 in [5, 9]: 13125 prefixes, 58 bad tuples
theorem c61_1 : mainCheck 61 5 5
    [0x3c08001a06f850003009f0c0004813e14000609ccf00010047907c080013053990003e1c000f870007c5d4120003c13e04000a057c20001306f840003c2c000e026c19e2c000f8700078580003837c3ce580007960000608f20f870006027125f0b,
    0x7c08001f020007c28001f0a00034d782400139a7c28001f020001833e100009837c20001e160000813c04f160009cc800190ee840003e640007017c24e64000f850003e64000f865424e640007093cb0001b0e68a7c28001f33f0b,
    0x3e04000f810000c09f0c0003013e14000609cc980033393977c08001f020001813e180006027c28002c12e160003a0df0ef810003e10000f8400018273260006c23e04000f840000637e2e000742ae21f08000604b26c00068e9cb3e10001f0b,
    0x7c08001f02000502be100008857c20001e160000813c04f160007c08001f0c0007c30001c15e090001614f0cf810000608f180003413e0c00020af048001e08e837c08001f0c0000c6fc300001848ccbe18001490e848001b08f837c30003c2bf0b,
    0x0f810003e040003067c20001306f840003c2c0001027809e2c000f810003e14000f850004831f1a000241e671f020001413e1c0002827c3800121be0a000140e724f810003e1400060ccc9000120999c7c280026127960003e1c508f850001829e1bf0b,
    0x3e04000f810002815f080004c1be10000f993050000a061113c23e04000f810001615f040003c29a08000e0af04800160458f0c53e040003037c10001306f82000182bc120009cc3e11f020009cb0003c2c000387c66272c0003cb0001b10382042ce58001f0b,
    0x1f020007c0800090cf850001c0df0a0007858000a069813c58001f020002c2be080007853410001c131930001e3d80af810003e10000f840003e640007815024e64000f840003e64000e823424e64001a09e4880007047867c20003c2df0b,
    0x7c08001f020007c28001f0a000d05f82400038b782be04000f810000c19f040002c14e5000030df04800272ee027c08000f180001833e08001f0c0003c1df020007c28003e180006c33c21f0a0007850000f0a78a0002431c17e0a,
    0x1e04000602ccd8001f0e0007c38000b33e090003e21f020009cd000050af830003e20000f9a0004e69f020007c30001f0c0007c68000306f869cd0001f0c0007c68000d04b877c30000113e100000608f10f860004829534f8d,
    0x1f020007c08001a04f850001c09f0a0003cd0000804a819cd0001f020001413e14000f880001e64000f889cc8001f060007c18001c19f0b0001419f06f810003e0c000a0bf05000050ed857013e0c001c0e3c5000070ef887c18001b34f99,
    0x0f810003e04000e827c20001f0e000d8bf8240007085c3be04000f810003e18000f86000182fe2e0004013e19f020009cd0000504f840003e680001827c0ce68000f860001e340002830849e34000790f070001d0aa877c30001734f8d,
    0x742be040006847c08001d08f810001e09f08000c85be64000f073026678000f860000609f020007c30002017e0a0002e05d0af860001609f020007c30000f1a00008b1e340002827c28000f34000148ce68001089cc5000110878a7c30001c34f8d,
    0x03857c0800170eb810003e10000f84000742fc120003c2be05f080007c300027340007c30000f1a00008b1e340005827c08001f0c000c05664c000a857c0be18000f840003e680002825c24e68001189f098000d06f866c20001734f8d,
    0x1a11f020000c13e0400139a0001e09f080003c6800022c78d0000609f020002c13e040001843c48003817e090003e1e7313950003e0c000f83000202bc2a000282e671f0c0007c18001f340005c08a0e7340004c54e24000e837c30003c2cf8d,
    0x3423e04000f860004e68000f860003e6800119e6c34e680004827c08000308f810002209f0e000d04e648000d877c24e48000b057c08001f0c0003067828000f85480be180001827c18001f340001c2c64a7340001c4e6280007897c1be18000f8d,
    0x3423e04000f86000140df020007c30000623e0a0004e49f0c0002813e040001827c08000608782000302fc12000ccf3e08f120001811e04000f86000582fc140001c19e2df0c000581be0800079a0004e627340004c54e24000f02384be18000f8d,
    0x03857c08001f0c0009cd0001f0c0003c6800022c78d0001409f020007c20001f08000985ce440003927c13e100003023c08001f0c000306664c00058b8cbbe18000f840003e680007818ccbe1000118a4c88000e047867c20003c2cf8d,
    0x5c32e040005037c08000a06f810001615f08000b867828000d857433e040005027c08000f16000301be08001f0b0003e0870278b0002808f020003c38001e18e090004e55f0e000181be08001f0b0001e04a0a78b0003c6c000607ccd800102879b,
    0x3c33a040007867408000f023970001e14001117f050003338f850001e2c0013990000609f0c000f858001f0ca849cc8001708e810000609f0c000f858000b0e58e3c58000a04f870003e64000e827c24e64001489cc70000f08f850007c2de3260a,
    0x07811cb8000a06f81000140df020003c28003c140002c53e140013990001409f02000441be08000f990003e08d133990003e1c000f870003e64000f8718ace64000f87000242fc120007809845f0e000f850000f1ef850000c2db33e0a,
    0x139a0000611f020007c18001f060007cd0001610f839cd0000a04f810000c08f020002c29608000f9a0002e1df0b39a0001e2c0008057c10003e16000185ce64000f830007c2c0002822c19e2c000e0ef850000b045877c18000f1cf99,
    0x0a06f810004e6800078c0001e14001f0c0004e69f0a0009cc8001404781000120df040007cc80001021822c54e64000a023c08000906f820003e640008829cd4e640007870007c300008011c63e1c001a0af048001e0ef850001827e16f99,
    0x08887c08000a06f810004e600005867c18003e300001c0be0e7300000c13e040001827c08000f08000f8678240005104c0be100003023c08000f220009c88000512f813c88001706f820007c600005823c64e60001f110000e0d504f840006c32c13391,
    0x0781000240cf120007c38001f0e000c057c2400050d783be040004857c2000090af840001e2000110ae480000f04f810004e500002827c20003e28000382e26c8193940003e1c001f140000229f0c7037c38002619e100001c09306f88000747b937f14,
    0x0781000160cf120001419e400007880004c2be120003c1be040002829c98001f0e0007c38001e26f09000221d004f810003e14000f850003e54000e025c2ce54000f850003e540003827c2ce5400171acc68001e0af880001637e12f95,
    0x7c08001f020002c1be10000f880000a33e14000cce3e207020007c08000c06f82000180df040007848001004f813c48001306f820003e2000028c7c58000b04d887c080027300009cc0000f20f849cc0003c30000101be09a113980003429617f09,
    0x3e04000f810003e10000f84000242fe120004c3be11f020007c080027280007c40003e28000781be21f020001813e1400139200078480004835c0ce48000f840007c500005853c51610000f920001e41e10f840007c51235e12,
    0x7c08001f020007c22a0c0007880003c2f6120004c10a05f100007c080027280002c29610001f14000240850af819ca0001304f830002609f06000c057c2400078a9cabe0400199c0007c50000983c8e4e5000079c0001817338f88000302fe13f14,
    0x3e04000f810002409f0c0001813e18001f1e000100df0399e0003e040013930000c09f0c000f89800140ce819c98001f0a0007c28001213f0a0003605f0e0007c28000f180004c13a14f18000e46000070af870002c27e2678c,
    0x4c09e240013940000e0733c000141be18001f140002e14f133940004e540001827c0800120af820003e540003857c0ce540001827c08000c06f820007c500002819ca8e500007840001c279220002c4be1000060ccc88001f04f840004027e29c91,
    0x6678000f860001609f020007c30001e260005434e4c0004827c08001f100007c40001f16000582be2333c0007c18001f06000d849e340009015c33e0c000f830003e2c0007817c4360c000c0c7cc8000d04f887c18003e3df13,
    0x0b847408001f0c0002c19604000f86000645271c0006421e0df0c0002813e040001827c0800272c0003c5800023878b0001e24000f860007c24000d864c11e240006037c10003e120007822c1cf12000f8b0000e047877c30003c38f8b,
    0x3e14000c047c08001f0e0007c28003e140007c0ba1df0a0006023e04000d037c08001f0a000f850001002f853c50001f040007c10001e120003c59e24000f820003e2c0003875411e2c00088ce4b0000a06f877c10001e15f09,
    0x1813e0400199e0003e20000f880007c78000c83c0e4e5333c0001009e240008877c0800090af870003c2be12000201e67333b3940001e2c000b057c38001f160002c11e24f160007c40001f16000342be20f160005097830000f840005427a3cf8b,
    0x03027c0800333c000140ce500007840007c78000087c4f3e10000c837c08000b065810000e09f06000384f244000c824c3be073380003c58000704f830003e2c0003863849e2c0007880003e2c000f813413e2000050df888001c10f84000682743c78b,
    0x1c0e6780006837c080027280002c33e0c001f140003e047153940000609f020000c13e040007840002c7be120002c4be100003023c08000f22000e488001b0250a3c88001706f820007c50000b82781ce50001f110000e0d504f840000a2fe29c91,
    0x13930001609f020007c30001f0c000f898000802b869c98001f100000c09e28000f880003e2c000f814c41e2c0007827c08001f100007c58000704f817c40000f060009857c24000b867c18003a1e38c0000808f18f830003c27626f8b,
    0x0f830000c11f020001823e04000f8300050433320002071611f02f830000c11f020001823e04000f830002428f2c0004c0ce69f060007c10001f04000784800080a7823c48001f040003c58000c1e7873c58000919c96000141e02c7837c10000f17f09,
    0x1a19f02000345be04000f840003e10000c899ca0000f08f880003e1c000a056c08001f0e000304ce30000c81cce3e1c0005057c08001f0e0003cd800010268fccd8001f080001854e300007847c40000f3898a0001809e0ef840002036318f9b,
    0x3c22a040004827c08000f100001413e0c000489cc6800140cd817c40001f0e0007c22204000f870001e6c0000815c2666c000f850003e14000509cc68000b02d877c28001f0a0007089e2c000f837c40001d2b98a0002409f0cf85000062fc30f9b,
    0x13990003e20000f880000a09f06000f8c8000710e819cc8000904f810003e111020007413e100007920000c667240007c28001f0a000cc68001d047853c68001f0a0001454e740005837c43614000f8d000320d70a78d0001c28916f92,
    0x4e640004827c08001f060007c18003e320009ccbe200013920000604f220002413e18000f920002a047323920003e14000f850006634000e823c29e34000f830001a24f380007c1be20000f8d000061df0af83000746521398d,
    0x3e14000f880003e20000f850000430f140003071e21f0a0009cd0000f120007c28001f120001c90e68f120007c40001806f820007c680007823c44e680013980003e240005819cc1e24001e180003a15c09398000786bc1ef89,
    0x7c30000f0e000341be04000f86000442b9180004c09a19f0e0002813e040005027c08001f0c000e46800140278f3c6800272c000281be08001f160001c0560af87000140df04000f8b000273109a9cb0003e1a000341be18f1a0008057032c2dc8d,
    0x0f870003e1c0001813c78000f0c0001857234000782183be18000f870003e200006023c68000715e0e0002e0672cf870003e200005023c70000913e0e0001205e10f870001e0c000d0f3c48001b1018a7c18000c1b98a0003819f060001c4b842715e15,
    0x7c20000b04f810001609f020007c20003e2c000680e679f08000502b6040005057c08001f08000f8b0001902b849cb0000b06f810000609f060000c49e44000f053409e323340003c70003c1c0007c38000f1c000246b610f1c000244c230735f16,
    0x2c19604000f844408000b06f810001e38001e0e0003e1c0013960000c08f020005c1be08001f16000160a7313960002808f020002823e08001f160002c11f03396000060db04000a87b230000f857c19e3c001f0e0001615d0478e0007031e2de0e,
    0x7c38001f0e0007c30001f0c000144ce28000b011c3be18000f870003e200006823c5000141d38a000160672cf870003e200004823c70000913e0e0003c20b02f870003e18000d0f3c4800011a78f0cabe20001f0ae448001f06000c87e854b3118a,
    0x3e0c0003857c0800070af810003e0c00140c9c5000232878e7c180006047810001e40000f830003e40000f833c800014047810001211f04000a067838000f870001211f040007c8000272ab823c80003615c890003e1a326f830003231f2138a,
    0x1f060007423e04000f850003e0c000c8cf070000802f857c180006047810003e20000f830003e40000881ccdbe20000a023c08000908f82000462bc1c0007c38001f0a0007c80001d04e885c280009167950002e19f0af83000666e314f90,
    0x1e04f1a0003c13e1c000f850003e1400190dcc50002724f877c28001204f870002409f0e0002811e3000130d9c48001f0c0009ca0001a08f830007c500013958cbce50000f850007c50000e859ca0001e199890004e68718f850004627e29e0c,
    0x090599b0002409f0e0004813e1c0005023c60000513e0c0003e1800078d0003e14000f850007c34000e85cce1e340013940003c05706000f8680027243143c68001f0a000f8a000090af83cce0001e199890001e0e734f850000227e29f0d,
    0x05817c38000f04f880003e10000f840004e78000c077c266780007860002405f06000480be0c000f0d0003e0df0c000180be0c001393000784c0004019c9be18000f84000063be360005c1b81df080007c98000f02d887c2000273df0d,
    0x07860000e06730000300be0c0006017c18001e1a0003c63e18000e077c20000c02f830004e4c001e130001611406f860003e08000f820004224f1e0004040a2e72af820003e080012093c78000702f837c10001f260001408c65505393000122e713f0d,
    0x0a06728000500be18000a017c30000f0a000cc50000714f850002805f0c000500be180008837c100028173890003c1920599c0001e1c0004837c10003e360000ca3e1c0004837c10003e360001c41e05f0e000f850000f1ef85000462663798a,
    0x02817c30002728000141be180005817c28003e2800098abe167280004c0be140004817c3800333c0009cf0001f0a886ccf0001f100007c40003e28000100be227280003c2000181b3890002e21f08000f8f0000f18f84000722de2939e,
    0x240be100001817c38000f0c0002c0be1000060dcc50002724f860003e20000c815c38001f1000018df22c000a079c9be200003027c38001f100001c49e3c000c017c3be2000078300018373140007033e0c00170b9c48000f12f830003e55e1b98a,
    0x05857c20000a0cf840001e1c0005817c20001e36000303e66c000a066c20000302f850001605f08000a869e3c0002865c1ba2272c0007c10001f04000e458000206f823c58001f04000186ce240003037c13e1c001f0b0002411f10f820000477e37c8b] = some [] := by
  decide +kernel

-- p = 61, a1 in [10, 12]: 4641 prefixes, 56 bad tuples
theorem c61_2 : mainCheck 61 10 3
    [0x1f0c0007c3000030478a0001e14000a0be450000202d867c28001f0c0001c0be10000c817c40001e19e0b000667b33af860004e6000199c0007c600001087c366700006013c50003e300001424e667300007ce0000f14f850004427e31c9c,
    0x7c30001f0c0000c11e280007850002833914000080b619f0a0007c30002732000140be1c000f990002821f0d3990001205f08000180be1c00090cf0580015073927c30000a04f870003e64000f049c94e6400060bcc70000f08f850007070f33c8a,
    0x4814e64000901cce0000b053980001e14000618cc480007243817c28000f0c000480be0c0009017c18002a18f8d0002406634f860004e4c0009017c18001f260003c63e1800078a000722800119394c1e28001e0a000240cc04f85000682dd27c8a,
    0x4814e64000901cce000030478a0001e14000a0be4500001033937c28000f0c0006823e0c0003047c1800191bf0c0001006734f860003411f060001823e0c00090ccc48000f18f86000140cf1400044566240013971cd1e28000a0ae448000f14f85000264fe19989,
    0x3e18000f860000608f140004c21e28000a0be450000f153937c30001f0c0002c11e0c0005823c18000f1ae0b0001e4071ef860004e600005823c18003e300007434e600008029ca8003e3000094b9e2a730000f087224000f850003e37313f18,
    0x1f0c0007c300005033930001a07338000309e62400038e9c9be18000f860000a05f0e000140be1c000f0c305800020258dc8dbe180003017c38000602f8700074333120003459e45f0c0003c50003914000c0f3608b1a78a0007828000f85000443f92dc8a,
    0x0f850001205f080009cc8001f0a0007cc80007033927428000f0c0002843e0c000f850003c333120002811e15f0c000600be0c000c017c18001e199890001205c08f860001811f060007cc8001d063929cc8002113c9a0006674616f850007c31c3af99,
    0x1f0a000302666c0009087c38001f0a000305f22800078e9ccbe140007860001204f180007c28001e199890001408f0af860003e0c000f830007033c160007c1be18000f830001e50000e847c1ce50001c940002e05f0af83000262743c794,
    0x7c28000f0c0002409e30000f850003c333120002811e15f0c0001423e200013990003e14000f990003a227320007c18001f06000486782c000f837c30001f060007cc8000c0f99e7c18001d22c890003a1c722f830001e64b35e0b,
    0x4814e640007860003411f060001823e0c0009093ca0000b1ee037c3000120399c0000a05f0e0003c28001327c8a000464c102f850001e30000f015c18003e180001809c45f0c0009cd0003e18000540ce68f18000e4d0000f14f850004838f29f0c,
    0x3e1400070b7c1800060ef830003e140009093ca00002126039ca3e140006847c10000d08f820003e1400048de4500014087881813e1400078c0001205f08000f860001f0c000140be0c001f0c0003e0871078c000323fc140003c1b421f0a00060cc42661df0c,
    0x3e14000b019c900027300007c28003e300005412e167300003c44e640008019c98001f0a000589f22800068ac8e3e14000f830003e0c001f0c0003e18000f830006624000f830c41e30001c890001205f06789000602fa19989,
    0x1f0a0003c3000060ef830003e1400180acc48000f18f860001a11f040009c98001f0a0007c98001d0ae829c98000602f830000c05f06000f86782c0004847013e180013970003e4c0003019cbce4c0007970002c1170b397000364d01fe17,
    0x1302f850000609f0a0009cc0000b027850007c60000e810422a167300005823e14000a017c38000702b850000c34f280008cb0c05f0b3940001e300005847c28003e180007c30000f06000f8600002033987c18000b23c890003614f02f830001e36737f0c,
    0x4c0be140007860003e0c000f8300038339140007c1be180006847c10000d02f840001e44001e11000361df0a7910000604f18000240be10000f0ccc48000908e027c30001f06000b8666240009019ca3e0c000f910001608b067910006c63915e11,
    0x048d7c28000d1af850003e0c000f83000702f3120003c292366307830001a11f040002814e480004817c20002c17c900001205b0af887c20001d10f820001205f08000146b240000f857c43e10000f830003c300007833c60002221c890003021f0af830003037915f0c,
    0x1e180005023c68001e02b830003c057060003c6a6240009018ca3e180005817c38000f18000780ae0c001f0c0000c04e22f860003a0471a0003c280039380008ce3e140001817c38003e180005809634f180007ce0000f14f85000502ee19c9c,
    0x0e0af830001e3df0a000180be0c0003017c180012279890004048d1af839cc8000510f850001e300003815c28003e180007c30001f040007c10002015e110003e22526f840003e08001f0c0003c1043078c0006c439120003c24e5df04000844a45782ff0c,
    0x02819c98001402f860002805f0c0003c280039140003c7be140013990002805f0c000441be08000f990004e567253990003e1c000f870003e6400048b3c63e1c000f87000182f3120005c0ce61f0e000f850000f1ef850003e66417c8a,
    0x7c3000050399e0003e0c000f830002228f34000286e679f06000743be08000f86000140a7280008866624000b073c4be180005847c1000100af820001e640013929cc8001f06000305e6240003075833e0c00059af0480015053947c18000f28f99,
    0x600be1c000f850003e0c000f8300050439140006c3b615f060002c10e24000e817c10001702f87000222b312000540960831e7890001e34000f850003e340007812c29e34000f830003e34000e841879209f060003857c24000e827c2960c001f18,
    0x180be0c0009087c30000c02f830001405f0600078c0001d0f3980003e100006017c18001f0800098672280006837c33e10000f820003e08001e0cc44800050cb847c10001f04000cc4e63c0003817c1be08001f141c4800010f3947c10003e19f18,
    0x0f830002405f0c0007c28001f060009067228000e859892e0c000e817c10000b08f820003e0c000f180001039f073980000611f040003c0be08001989cc780016046017831e3c000f850001e340005812c29e34000a0ef850001202f857c18003e30f8d,
    0x05017c30000a02f860001e300007850007c3000058e2c6be14001392000140df040004809e28001f120001e1b237392000140df040004416670001f120004a5d70c48b9c90000f0e000f86000081058c7c38002e159890001e1df0a000189a027e19c8a,
    0x3c28000304f860000609f0c0003c09e28000a0ae4480009027117c28000a02f8600066700006013c50001f380003c53e14000f840003e1000050bf880000d20f827c20001f080007ce0000d0cf84cce0001a15e090001e32728f840004e61f39c89,
    0x0f0a0003c09e440001823c88000f0278a000242fc140002409c45f0a0007c30001f0c0002819e2800060bf050000f14f850003e1800139a00072680007027c34e680007890007224000a036c31e24001e09000360c3347890003829835c89,
    0x1e04e860000609f0c0000c13e180009039cd0001417c89000103ce1b99ecce0001e04b860003c0970c0003c50003c140007c28000f22000481be10000f910004c6b336791000240df080007c88000e121963c88003e140000c09634c1278a0000c4de23e0a,
    0x1e04e860001405f0c000280be180005829cc0003621c890003405304f069cc0001204f860002409f0c0003c50003c140007c2800030cf840004e50001c940000818f04c849ca0000906f840001e700006037836670001f0a0001635f1078a0001025f39c94,
    0x1e140007013c8000030e5900001e28001e0a0002421208f850002204f1e0004409e24000c821ca8000e17c890000a10f12f850003e0c000f83000542fc2a0003c1be18000f83000582f9120003c1be18001f0a0002e04b0678a000342f42be0a,
    0x130878a0003e18000f860000c04f12000305722400199c8c9be180005823c40000b047880001805f100005884e34000f850003e0c000f830007854000e025c33e0c000f830004e60000301cce3e0c000f9500004067313950003226531e15,
    0x1a21f0e0007c30001f0c0006410e6800048ce4480016066897c3000110278f000667000078a0007828000f850003e180013940007250000a817c34e500013970001e5c0003027c34e5c001f0a000160472e78a0000a5f835e0a,
    0x0f027430001204f860006670000b019ca0001f380007031c0a32899c0003c0970c0007812e180005833c3800183678c0003e1e32b99b0001610f0c000180be1c00028ce478001f0d99b4839e44000f015c38001f380003839a1b33800078500023267873c50000f39e0a,
    0x1f0a0007c28000602f860000e05f100007ce0001606f85cce0001f0a0003c88000b047890003e44000c067c29e440006037c10001806f820003e700001833c2e6700007840003e440007887c20001e2fb090000a29302f840000a31f38f91,
    0x0f850003e14000f860001e24001c89000280db0c7890003e14000f840003e10000f91000241df0a7910003e180013970001e5c0002887c2ce5c000f840003e440007023c33e10001f090000605f093970003029f23c89,
    0x180be180009017c18000602f830001205f06000f087224000f876c33e0c0006057c10000c0af820001e10001716e448000f10f840001805f06000140be08000791000046cf22000140be08000f103050001c02f857c18000715c940000e0d504f840001c73812f91,
    0x24073380003c88001402f850000e48f1e0007c88000f033963c88001f0c0007c30001f10000f880000b02e887c30001f040007c10001f220000c0be19f040007c10003e20000245be21f04000886f830000f84000502df22f10,
    0x1402f850003e18000f830003e0c001316e448001202b867c18001f08000240be14000f840001e4400011b3c88001f0c0007c20001617c890001c08f0cf840003e0c00058ce4a0000f04f867c18000314f890003c09f08d83000282b912f91,
    0x2405f060007c28001f0a0007c38003e2c0002c1be1df0a0007c20000c02f830003e10000610cc70000f06f827c20001f0a0007c20003e2c0002433c15f080007c38003e36000500be1df0a0004c4ce28000281783be10000f91,
    0x0f850003e14000c879ca0000405398000342bc120009ca8e51f0a0007c2800333c0003c09e24001f1e0001c2550b99e0003e20000f880001c2fa140007009e29f0a0003c20003e3c0003c63e1000018bf848000f18f84000682be1ff1e,
    0x3e14000f850003e10000f840000e32e14000147be15f080007c28001a0cf820001e24001e090001a45f0a789000300df04000601be0800028cf85000060f3997c28001f080000c59e400009819ca3e10001f090003019f08789000122cf21e09,
    0x7c28001f0a0009cd0000e08f830003e680003817c2ce68000f850002810f040005021e0800050acc90000f1f3997c28001102f860002205f0c0001467c280013943c53e140002817c10001f34000782467a7340007848001402d863c48000225e09,
    0x09039cd0000f0a000481be100009037c20003e140003c7be140008837c100014087820001e24001e090000e60f167890003e1c000f870007c2800078f7c28001f0e000105ce44000b08ccdbe1c001f090003e1d2087890003c28325e09,
    0x03825c200015033930001205f06000240be0c000c09f070001e0648694d1e380007850003e1c000f870001467c120004043e1df0a0002c0be0c0005817c18001e140007029e28000f870007274000182783e67400079d0000c36726f870006270417f0a,
    0x1c12e100008029ca8001404f830002809f060007caf824000a8218d446672a0003c50001f0e0007c38003e140002458a68732f870002405f06000480be0c001f0a0003e14000f870007274000f03303e67400079d0001a05f08f870007027e15c9d,
    0x540ce4c0007850001605f060002c0be0c000f0a0003814f140001823e080007067c10000e0cf820001243c120009cd4e4cf200007c38001f0e0000c5f82400078f7c28001f0e0001858e40000182ccebe1c00138b78480017027897c38003c3df0a,
    0x081ce5400078a0002405f06000480be0c001f0a0003e140003047c10000b06582000160cb04000145f824000f821cc4e54000f870003e1c001f0a0000e69e0e78a0003e1c00098d1c80001802f887c38000e133900001e24b20f870001654f21f0a,
    0x580ce500005833c60001903394000260672e0007850001f0a000441be080004837c10000906f82000022fc120009cd4e527240007c38001f0e0000c5f8240013957c38001f0e000387ce3000078d9ca3e1c001c0df8480007053977c38003339f0a,
    0x0785000120e7320007c38001f0e000f8500023288017c280011033980002410f1e0004c1ce60001f0a0001629f0a0007c10001f04000f048000d02f823c48001f040000861e2c000703583be08001f09000140df0ef820003428317e09,
    0x2c0be1400199e0003e20000f880007c78000b88c8e66780002817c28000502f850000e05f0e000b056648000f82783e6740009817c38000702f870007c78000e85743e678000f880002428f160004ce4e65f10000284e62c000f840001e43e1ff1e,
    0x05817c2800333c0007c40000f08000f8f0000f18f840002805f0a0009ca0000902f830007c50000f873854e500004817c18000902f830007c78000d077c16678000f880007c50000c855c1ce50000509f888000f18f840002827e3df14,
    0x2c0be1400199e0000a05f0a0003c20003e3c0003c63e100004813c88001404f830000e09f06000704ce44000f02781e670000a027c18000704f830007c78000d853c4e6780007880004428f160009cc3e20000609cc58001c10f84000682743c78b,
    0x02899ca000333c0007c40000f08000f8f00018066907c20001f0a0007c28000902f870003e68000c019cabe14000f850001205f0e0007cd0000c06f05ccf0001f100009854e300008013c43e14000909f060001710f840004079f3538c,
    0x2c0be1400199e0000a05f0a0001c89e2c001f1e000667733c000301be080002837c10001e0cf820004c2a7180007c34e6a728000141be08000e817c30003e3c0004c3163f33c0003c40000917f0a0003e09f10000485f240000f840003c2be3c790,
    0x3e100006823c68001f100007c20003e3c0007041a1333c0009cd0001202f870003e10000f9a0000619f0999e0001e140009017c18001f2a00084abe14000f880003e540007887c28000613f0d0000a05710f840003e68618f95,
    0x05857c20000f1e0007c30001f0c000f878001f0c1813c78001f100001c0ae14000f880001428f160002c8ce4df100005013e14000f880007c3c0007885c21e3c0007830007c2bc120005c33e0c00170b9c48000f12f83000683f42678b,
    0x078f0000605f08000144ce640002827c20003e1e0007833c10f1e0007c28001f0a0001413e10001f0f000240672a78f0003e14000788000342be320004c12815f100003c18001f2a0009cabe0c001b0b9c48001b10f830001e5761e78b] = some [] := by
  decide +kernel

-- p = 61, a1 in [13, 30]: 5985 prefixes, 21 bad tuples
theorem c61_3 : mainCheck 61 13 18
    [0x03307890002c0df0a0007c40001f100000c57c240003810829e39f100005c2be08000c037c100007047910001c27922000200b41d7053980004e4c0001023c78001f260007c28c5e7260007c40001f26000381ba2272e000486e63c000f840005873e2e78f,
    0x0f840001605f0a0009cc0001f080007cc000150af849cc000090ef82000141df040007c200023173900004674f20f840001605f0a0009c90001e1200040d9e240002817c10001f300005c41e327300007c90001f0e2027c20003c37f09,
    0x1c0be200007890000e1df0a000501be1c001f09000626cf20789000060df0a0000c1be140007840000a2b9220001452605f080007c10001f04000f848000e0e5823c48001f0400078be630000f07582be08000911cc58001f04f840004e67923709,
    0x150af840002e15d080007c18001f0600034566300006847c33e0c000a043c10000b02f850004e48001e120002a05b044849c9000090ef820000a05f040004457c5c000c01783c46e7340007c1800071598c0001608f18f860003e480003167434e48001f09,
    0x0d0cf830001a05f0e000440be180002819c90001e12000500b618f120007c2000272e0007c20003e2e0000c0be1272e0007c10001f040005c53244000d875c23e08000f820007c5c0005837c14e5c001b11f060001106a847c10003c25f09,
    0x1f10000240be0c0004817c18001f10000344f250000501305ce60f10000480be080001023c78001f10000484e63c000f840001e440002817c10003e22000740b60cf22000140be08001f110003e05f0479100074533140002c0963cb100002c4ce2a217f11,
    0x038bccf00019063910003a0c71e0004409e3c000909cc7800272e7913c78000506f86000220733c0003c40002515c90000260cb0af880003e08000f820004437c180006809640722b820003e0800018ecc78000b2258f3c10000c19c8b0003e09f10000e08ce28c2f98f,
    0x241b33a000240be0c000f870003e1c000b093c70001d10e867c38000702f880003004724000580ce64000392cc58001f080003c88000502f820007c44000e816c19e44000f870007c44000f873c8800121598e0001614f1cf870007867819f11,
    0x1e06f880001605f0a0007c38001f0e0007cb0000502e87cce8000702f880003004724000580ce64000392cc58001f080003c88000502f820007c44000f826c19e44000f870007c44000f82181ce58000f9d0000e05d0f99d0004c29f2df11,
    0x5033e1c000f880003e0c000f830001824f1c0006836671f060003c20000502f820000a05f040001c572500006813853e100002817c10001f100001cb662c0007017033e10000f830003c4400078e3c8800211598e0003e09410f830000a26639f11,
    0x0902f830000c15f100007c38001f0e0001c53e240002869ca3e1c0007840001e440005017c18003e220000833e0df080007c10001f040006093e24000f827c20001f04000f88800190a7823c88003c21c8b0000615e0ef820006663317f11,
    0x240be0c0003083c48001802f870004e600019980003e0cf1a3980001e100007910001405f06000f88800020cf837c20001f040007c1000121398f0003e09f080007c10003e220002c39635f04000f8c000010f3947c1000331f998,
    0x3e200004817c3800272c0007c40001f2c000581ba2272c0003c20000502f820003e20000e0df0c8001b02c037c20000502f820000a05f040001c4f8300006020c2be100001817c18001e220000cb1e4400191ccc50001e0d99d7c40000f2df11,
    0x3e10000f840003e14000f850004e700006853856670000f840004e480002817c10001f24000540be127240007c38001f0e000104f830000f02743be10000f850003e48000e017c3be14001f1c0002e08d1999c0007c6b316f92,
    0x1406f87000320c7220000809e440001817c38002a22b890004a68106f873c88001f100000c0be1c000f88000724000070c9c93e200003817c30001f10000886f830000f840001e0800018a7c4800120278b7c10003e200000409e41f04000888c629913c90,
    0x3c68001202f830000e127340003c28003e1a0000c09635f0a000140be080013920000605f06000f868000d02f829c90001f0e0007c38002316f890001e26732f870003e1c000f920003a05d086079c90001421e0a0002c0590ef85000662db25f0d,
    0x3e10000f840003e18000f860000a279260005411e19f080007c20000b0599c0001204f16000885724c0000913c0be200004813c6000030278b00038339160007423e2000078300074307120003c33e0c00170b9c48000f12f830003e74e23c8b,
    0x4811e280005817c20001f0c0007c30000b19c8a0004e57136f860003e20000f880003c0970e000a85f22800078a9c9be20000f880003009f0e000185f23800078c7c23e20000f860005c2e7120000cabe21f0c000f857224000f83000342e731c8a,
    0x2c0be100005817c20000d027890001e1800040c9c4800333af860003e20000f880002e1d70a000f05f2280013987c40001f100006c0ce68000f0be450001d0939a5c4000120e78c000482e7120003821e31f10000d067824000f830006655b2e78c,
    0x0f860003e20000f880001e0c00170b9c48000f12f830000605f080003c78001f0c000f878001d087063c78001f100001c0ae14000b13e450000f0258a7c40000b0ef850007c3c000d017c2be20000f0a3048000f12f83000385fe1fc8a,
    0x02827c20000504f840001e20000783000022793a0007c43e0c0013970000a05f080003c0be18000f970003e107153970003e14000f850003e5c0004011431e35f0a0007c28003c17c8a0002a0580af88000142731a0002862a15f06000104d06a738f97] = some [] := by
  decide +kernel

theorem sorted61 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 61 / 2 → Q 61 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 30 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c61_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c61_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c61_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c61_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol61 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 61 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 61 ≤ s * x i % (7 * 61) ∧ s * x i % (7 * 61) ≤ 6 * 61 :=
  solve_of_sorted 61 (by norm_num) (by norm_num) sorted61

-- p = 71, a1 in [1, 2]: 14910 prefixes, 39 bad tuples
theorem c71_0 : mainCheck 71 1 2
    [0x0f830003e0c000d857c200005107900000a3b3200007c10001f06000cd1000190d3960007c88001396741a6880005857c2000160c78d0000c2e71a0003c64e65f060004831e40001f220000c18b0a58dcd1000211798d0004e6672c78d0000e2fa4538d,
    0x7c18001f060006c2be100002883c8000051b9900003e04000f83000668c0005877c30003e46000342be0f3460001c2be100001877c30000217e1b000181e72af830001618f20000f918001e10f85cd1800131679d0003a1a73d39b000664b247991,
    0x1e08000f830003615f080001838e5400028de4a8001f020007c1800070af84000061df0c000086786c00030f5823e08000b856c20000b0ef860000c327160009cabe0c00139d000787400058b7c2ce7400079d0003a1852539d0004e3792fe1d,
    0x3c08001f060001c2be1000050a7c3800232138d0003609f020007c1800070af840000a24736000085f86c000d827c08001f0c0007c3000051638c0000e60e18f860003e1800028b9c60000f187847c3000211798c000301e73af860000c2fe4738c,
    0x0f020007c18000612f85000281df120008c7ce2c000f857c08001f060007c50001f140008466650000f837c08000f080006c43e18001b208c60001f040007c5000112938b0003615014f8400026333160007831e25f140000c74c7f835994,
    0x3e04000f810002a19f080001031e2c00020c9c58001e02f830003e04000f850004e5c001c970003e09f020007c2800090ef880007c84000f817c18000c10f860007c840008a07c2e684001f1700022227313970003c87931c97,
    0x0f810003e04000f85000281df120000c5f2600007057c1be04000f810003e14000f8a00006331300007c1be040007840003621f0c000f904e2c000f820003e2800110b1c70001f0af84000062d91c0002c43e25f140009908633c3438e,
    0x0f810003e04000f840003e2000128be4b0000f02f830003e04000f840004e64001c990001c09308f810003e140006897c50002217e1b0003e05f060007c40001e420007c26684000f990004a5e72cf880005254717f21,
    0x1f020007c08000f0a284000121df120001c67254000f895843e04000f810002e157080009cb800392e0007422a0672e000342be100004877c48000719c980000a3e7301827c08000f0c00078fce2c000784102be18001f170001e31f0c0009864c2f031c97,
    0x7c08001f02000cd00002734000f0d000030319a7c18001f020007c30001f0c0009066640000f817c18000f08000243be200018919c58001f040007c30003e400003c33e10000f9a0000c19b1539a0004e2de41e1a,
    0x1f020007c08000a0a791000261e72a000845e64400010b9cd3e0c000f810002820f0a000243be20001f209c58000634e036053e04000f860003e1800038cf0d80027368865c08001f0c000145e644000f84000062fc220002c3ce55f0c000b900e2e319991,
    0x0f04000cd10001b08f830002418f20000f910001f020007c28001f0a0002c31e280011901478001406c857c10001f0a0001433e28001f22000668b3460005033e2800008b9c68000c0799f7c28000817e0d000021dd147143c68003e43f23,
    0x3c100033460000c33e10000a897c30003e460007c08001f060007c18000f20000cc80000f06f820003e0c0002867c40001e44000cd1e68800078d0004e340006856c19e34001e0d0004e58f2078d0000833e4538d,
    0x0f04000cd10001b08f830002418f20000f910001f020007c28001f0a0002833e1c001f210001e0df040007c2800050c78c0007c84000f853c2668c0006067c3800221738c0002e1333ef85000222f9180002838618f2678d0000e2ee4338d,
    0x7c10001f040002c23e0c0002861ce800231b38b000341733ef820003e080019a30000a19f10000f91800030cd885c23e08000f890003e2400108ecc980005127937c10001f12000f918001e06e89cd1800221be0b0004654f26f89000306a51ff23,
    0x7c10001f040006c23e0c0002867c4000011738d0003e04000f820003e14000b063c6800011738d0001e0da0af820003e14000f8a0004c3bc360007421e21f040007c50001e460007c2e68c000f8f3060000a0c78f7c50001c35f23,
    0x3c08001f040007c38001f0e0008874e34000f847c08001f04000cd1800273a000f0e8001f08f810003e18000f860000a2e7180001453e19f040007c30003e46000cd0e68c000f9d0002e1cf0d39d000588e519e1d,
    0x3e04000f810003e140001897c30003e46000741bc15f040007c08001f08000543be1800028c9c58001a08e827c08001f080003c7800271e000541be09f020000c3be18001f230003a112079a30003e3c0002949cf000031fe1e,
    0x0f810003e04000f85000061df0c000f918001508f857c10001f020007c1800090ef860000a327160007c13e04000f83000221df100008c6ce38000f827c08000d10f860007c8c0019a13c2be0c00079e0000a18d1139e0000a30e47e1e,
    0x7c08001f020005423e0c00139c0007870000f827c08001f020005423e0c000a077c3000011738e0003e09f02000301e67c0004887c3800051938d0003e09f020005039e18000f210003e14001f1c0003218f1b39c0000c3a61bf21,
    0x3e04000f810003e140002887c38003e3e0007c2a825f020007c08001f08000303be180009939c70000506f847c08001f080009ce8003c3a0007c1000100ef860007c7c000f033c2be10000f9d0002621f0f39d000725be43e1d,
    0x1f020007c08000d08f82000161df140000c6ce30000b027c4be04000f810001a11f040009cb800392e0005c2aa0672e000742be080005079cc0003e440007c4668df020003c30001e3f38e0003e0c001f17000021c62ef860004c32717c97,
    0x7c08001f02000782be0c0000873c8800271b38b0000647144b810003e04000a083c1800090ef8800038827160003449c29f020007c30001f0c0001474e3000090a7c32e04000f8600024433220007c1000011bf0b000183a73af86000463332338b,
    0x1f020007c08000b065820003e280009949c58001f049847c08001f020002c19608000a077c30003e3e0007c12611f020006023e08000f8a0007c7c000f81305667c000a073c30001e420007c28001628f8b0003e18e1210d7c50003c39f21,
    0x3e04000f810001608f180007c38003e460003849e073460007c08001f0a0007c38003e4000058198173420007c28000512f880007c8c000e03742be040007860007c80000282442be1800088ccc5800262ab877c30003e4138b,
    0x1f020007c08001f0c0007c30003e460003c0b61b3460007c08001f060007c38003e420001813e0df020007c18001f10000f918000604f837c08001f0c000f90800232ef83cd0800111998b0003e1d510f860007c8d44338b,
    0x6680000b847408000f0a0002443e1c001f200001e29f0a0007c18001f060003c30003e400007c1be18000f830003e2400008d9c60000302f897c18001f12000805f86c000402740be14000f0ce458000f18f86000443c719f21,
    0x1f0c0002413e040004827c08001f0c0000c8ce2c000e023c8be180004827c08000904f810003e1800028c9c58001a0599f7c3000090399f0000e28f0e000146ce30000f025809e480005879ce0001e420007c28002e23f0b0000e4500ef860004230317f21,
    0xcd18001f060007c1800273c000f0f0001110f839cf0000904f810001e14000f8a0007c8c000f827c28001f060003043e18001f210003819f079a10003e28001f210001e51f0a0007cf0001112f8a9cf0003e43c97,
    0x1f0a0007c18001f060003443e18001f230006684f0af830003e08000f820001818f1e000f918000102f84cd18001f040003c580027160007c23e080001877c4000071b38f0000e04f06f820007c2c00030b9cf0000227e1e,
    0x0904f810001209f020003c18001f100004c84e2c000f887c18000904f8100066840001897c30003e420004c31e4b3420003c28000312f860000c3271a0003c13e14000f880007c84000f817c18000619f0b0001450f20f880007c8732138d,
    0x3e0c0004827c08001f060003043e180009929c58001f14f817c18000904f810003e0c0001877c3000332618b0000e12736f830001e14000a073c3000051b38c0003604c0cf850000421f0e0007908001f08f850002c33a16000783061c33078b000042c719f21,
    0x3e10000f840001e0c0007880007c88000f847c18001f0800058516040002879cc8001e420006c0e6840007850001e3400138d0003e05f0a0002433e2800028bcc80001f02f830003e3400078d7c40003e45f21,
    0x0f830003e10000f830003e2000118b9c68000b027847c18001f080007c18001f10000d91462c0009815843e100007850003219f0e000146ce30000f847c2800050cf87000483e71c0005013c05f0a000a86722c000e893c63e20001f21,
    0x7c20001f080007c50001f0e000f900001204f84cd00001f08000cd10001f0e000f91000071399f7c20001f0c0007c30003e400004c09c133400007c30003e440007c1800151750e000162c70ef860000e3c719f20,
    0x3e10000f840001e0c000e087c30003c4738b0003e11f060007c20001f0a0003c38003e440003c8be1c000f850001a21f0c0007900001f0b9a00001e28001f220003e15f06000505fc3800078a7c38003c37f20,
    0x0e847c08001d08f810003e24000f890000a367180005c2be11f120007423e0400199f0000a21f14000f8f80003039a0ccf8000d0af810000a21f140001c5f25c000f857c26680000f890007c7c000f851c4e67c00008ff060001f0c0004104c2f63f38c,
    0x1e0c0019a10002611f020007c40003e420007c0be0c0009847c080033440007c40003e440007c0be0c000f8a0003e28001f210003606336f8a0003e28001f220003e1400090bf068000736d8a7c40003e4538f,
    0x3e0c000f830001e140001087c38001e42000302e684000f820003e080005087c30000517c990001805f08f830003e08000793000664c0006017c23e0c0008077c3000061bc950003c11f0a000f898000f0c18e3c98003e43993] = some [] := by
  decide +kernel

-- p = 71, a1 in [3, 3]: 6545 prefixes, 81 bad tuples
theorem c71_1 : mainCheck 71 3 1
    [0x07820000a0e72c0003019e34000485cd1000211798d000301471af820001615f060000c2be0c00079000072400007847c1000272e0001423e20001f170003e25b0f3970000a11f0e000f8b8001f0ef899cb8003e200000c21a2c7107900002633e2fc90,
    0x0f04000141ce580006033c6800090b9a2000422f31a0007c08001810f840003021f080003c800039200006018c41f040009cc00033460007cc0001e0878c9cc0000b0af840003e60000788741ce60001f100003810f287900002631531c90,
    0x0f040006043e0c0001857c18001208f8900074573160007c08000a0af830001415f060000c3be1800108ccc68000d0f0167c1000060af830001e4c001e130001651f0c7930003011f0e000cc5e634000d0a7c3be0c000f930003018b1a7930002630f3de13,
    0x1e080001867c1800030af830000a15f12000845f84c000f810003021f080006043e1000079000072400009a37c10001908f830001e50001e140003e2033e7940000615f08000c8ae62c000f8898f4e70001f100001618b287900002437c29c90,
    0x0f040000c33e0c0001867c18001208f89000422fc260007c080005073960004e6c0002847c28001f360003c1be08000f8a0003e2800188cf088001f0a7937c50001f140007cd800150cf857c50001017e0f0003214726f8a0006239e37c8f,
    0x1e080005857c1800030af830001e40001c900003e040005057c18000a0af830000c11f0c0004c59e740007927c1000272e0001823e18001f17000360de0d3970000c11f0c000f8b8001706f859cb8003e20000282162df0c7900002636c23c90,
    0x0f02000403ce6800050a7c38000510f87000423331a0006c13e04000f830003e0c0004853c80002217c8e0001609f020007c18001f0c000f0a000070b9a17c18001f0c000c85c6340005053c6be0c000f9400022133447940002037345e14,
    0x0f02000282be0c0005057c1800030ef8600064339200003c1be040005847c18000b08f830003211f120004c5f240000f820000a11f060003ca0003c28000541a684f280003c6800331a0003453e0cf1a000f068003342794000622dc2998d,
    0x0f02000282be0c0005057c18001f0af86000262cf3a0006c13e04000c087c20001810f840001e40001c900000e09f020009cc00033460007cc0001d0878c9cc0000b0af840003e600006859cdce60001f100003810f287900006433347c90,
    0x0f02000602be0c00139b0003619f0a0007cd8001b04f810003021f080006043e100001873ca000131be140000e09f020006422e0c000d067c20003117e110003e18b087910004e70000f9b0000c11f0739b0003c400008203c80001131c90,
    0x0f020001c2e68400139b0001e40001c900003609f020007c18001f060004823e2400088de478000b04f810003e0c000f860007c580006047c1ce58000f860007c580002047c1ce6c001f100001a25f0c7900004433e2dc90,
    0x3c08000a08f830004e6c0007900007240000d827c080005073950000c11f0e0001823e1c00088fe470000b04f810003e14000f850004e8400070a3c2e684000f850003e6c000e846c2ce6c001f100002419e0b9a1000462df37c90,
    0x3c08000f0af83000180e7360003c800039200001c13e040006839cb0000b0ef830003415f0e000845f23c0003827c08001f080007c20002217e140004e69f100007c20001117c8f0004e59f10000f880001f10f84000222df37c90,
    0x07810000c15f100006833e2000079000072400003827c08000d07395000161df06000682be1c00018de470000704f810003e10000f84000668c0003927c2268c000f840001e700006837824e70001f100001c13246790000745791dc90,
    0x1e04000c087c20001810f840001e40001c900000e09f020007c18001f06000302e68800110be470000b04f810003e0c000794000785000078cccfbe0c00139c0001e700007043c1ce70001f100000812738790000602fc29c90,
    0x0f020006833e100006049ce000140a5940002637c280001c13e04000f830003e0c000a052c98001f360002c13e04000f830003e2000018cf0a00031479217c40001f100007cd800272cf880003c400007883c8000391dc90,
    0x1e04000c087c20001810f840001e40001c900001e0df020000c33e0c0005857c1800060a789000422f31a0007c10001108f830001e50001e1400022133467940003021f08000845e6340013989cb1e34001f100002014f28790000423bc29c90,
    0x0f02000182be20000d067c40000f20000e480000f06f810001219f060002c2be0c0005853c6800211798d0003e08000f840003e1000188bf08800020af08cd03e10000f840001e700006837824e70001f100001c25f087900007455f35c90,
    0x0f020001424e540005077c20000a0ef84000063791c0001c13e04000f830003e0c0003057c4800111bc8f0001609f020007c1800120af840003e64000e049cb3e0c00139c0003e64001395181ce64001c9c000361ce1f39c0007241733c8f,
    0x1e04000d843c18000e073990001810f20000c85f2400003827c0800010b39a0002819f0a0003c33e1400098ce480000b04f810003e1c000f870007c54000b85643ce54000f870007238000b033c39e38001e0e000161de0a78e0006c5421bc8e,
    0x07810003e0c000f830000c15f120004c672400003095c1be040000849cd0000f0838d0001810f20000845e634000f820003e0c0006057c20002017e110003424f22f830001e3c001c8f0000411f0739c000783c00119c3c78000f39c8f,
    0x1e04000f830003e0c0005863c80002217c8e0001609f020006053e1400139b0000a11f0a0007cd8000b04f810003e0c0007910007844000d055c19e440003047c28001f360005c54e6c001f110003a14c299a2000503fc299a2,
    0x3c08000b14f830004e6c0002847c28001f360001850e6df020002c23e0c0005847c18001908f89000422f31a0007c1000272c0007839a14001f160003e1580f3960002411f0a000f8b000050b39b1cb0001917e0d0003e1cf2878d000723de2d98d,
    0x0f02000141ce54000a067c28000f0cf85000624391c0003048639f020004c23e0c0009847c18000c08790000422f31a0007c100027340000c33e10000f9a0001c0e72b39a0001615f080007cd00019133959cd0000917a0d0003e1cf2678f0003e6b921c8f,
    0x3e08000f820004e540002847c40003e2a0007c08001f04000182be0c000793000784c0004906430608f260007c38001f0e00078b66300000833c3be08000f870007c54000c899cece54000f930002684b1a793000242fe2be13,
    0x07810000e173420009ca8000f26000f098000f0af810001e08000a047c1800030cf84000603f3160007013e0400139a0000619f080007cd000090cf037c1000130af840007c540002039cd4e54000f930003e143427930002633e2be13,
    0x3c08000e0ef830001625f06000302be2400180fcc58000e26f810001419f060007c50001f14000f0a0001f0ef810003e10000f8400044339200007c10001f080004c6662c0007866853e10000f940000614f20f840007844a3de14,
    0x3c080003065900003e20000f88000668c000f837c08000f040002c3be0c0007057c38002317c8f0003809f020007c20001f08000c85f2400002857c1be08000f840001e700008837824e70001c9c0001c1b340f84000442f34679c,
    0x07810003e0c000f830001c15f0c000f8b0003346f810001e08000a057c2000140af84000222fc220007013e04000f830001815f08000805f8440007837c10000f1e000e47800273878f000783c00119c3c78000f39c8f,
    0x07810000e173420007c38001f0e000f8a8000f0af810001e08000a047c18000a0cf84000462f91e0007013e0400139a0000619f080007cd000090cf037c10001f0e000f8a8000f1c6847c38002019e0e0003c14b26f87000422f346f9a,
    0x1f020007c08001f060007c30003e2e0001c2be0df020007c0800050af840000a15f08000c86f8480013997c10001f06000046be1000080ef0a0001d02f820003e1800198b0002a0ce0c78b000722c00078b3c88000245e11,
    0x3e04000f810004e60000d067c28001f30000701be15f020007c080015087830001e44001e110004e65f040009cd000140ef840003e680007817c10000c0af840003e60000c86741ce60001f110002e10f0a7910003c63319e11,
    0x1f020007c0800020af830001c19f10000cc69844000a837c13e04000f810001e15f06000cd18003346000541be09f020007c20001f080004c67848000f827c08001f0800078a80002333950007c8c0019a2cd18000733f15,
    0x7c08001f020009cc0000f10f850003e60000e819cc0001f02000502be0c0004867c28001117e110001e15f040007c20001f08000c85f240000b83140be08000f840003e6000038d7c44e60001c9c000161570939c000262fa2ef98,
    0x0f810003e04000f830003e24000f16cc60001f06f894c08001f02000782ae10000f055c20001117e110001e15f040007c18001d0ca84000462f91e000740be08000f890001e70000304744ce70001c9c0001c14f1ef89000784c91e79c,
    0x3e04000f810003e14000f85000784c000e81602ce60000f810001c25f060001c4ba1000088bf088002732f820004e680001867c20001f340003c0be08000f850003e60000903742ce68000f930000a10f0b9a10007039c313a1,
    0x1f020007c08001f06000cd10003344000603be0df020007c08001f080007c2000131998d0002021408f820003e0c0004877c3000111d98b0003a05f040007c2000221998b0002619d08f830003c440003943c88003829e11,
    0x7c08001f020009ca8003342000f8a8000706f819ca8001f020007c20001f08000f088000e22f820004e680006867c28001f340003c0be08000f840007c540003835c24e54001f11000322170af84000222df35f15,
    0x1f020007c08001f06000482be10001f150001211f06f810003e040003877c2000070ef8400024373160009cbbe08000f830003e24000f16cc68001d02f820003e24001f150000c11f12f830001e480007893c90003c29e12,
    0x7c08001f020007c30001f0c000c8be63400010980cbe19f040007c08000214f880001e40001c900002209f027930004e580002847c40003e2c00084aae0a72c0007c30003e2c0007c18003e200004429410e0c790000422fe2dc90,
    0x3e04000f810000c15f120006023e2400118cf09000053b3987c08001f020009cb80003085900007c5c000f8a2c83e040007047c48001e08b89000442fc240009cc1e45f020003c30003e2e0007c18003421c8c0001645f0c000046462fe2ee12,
    0x7c08001f020007c18000f26000f098000a0cf813c98001f020007c18001c0c784000642f31a000740be08000a077c2000140ef840003e613180003c0be080007853420000f340000423e0e7340007c98001f08c853c98001f30f9a,
    0x0f810003e04000f830001415f0e0007cc8001f026039cc8001f020007c18001c0a3940007c58000c057c0ce580009847c38000f24000f090001f040003c48003e2c000781be24000f920002413144f890006631f33f16,
    0x7c08001f020007c18001f0a000f8a8001c069019ca8001f020007c18000a0cf84000422f31a0003c0be08000a077c2000030cf84000462fc220003c0be08000f850007c54000284381ce6800108bf068001c0e78d7c28000e2af9a,
    0x0f810003e040005867c180033420009d0800050b99f7c08001f020009cd000030cf840003e68000c0a7c2be040007097c18000912f8400024373160007c10000b0a5840003e68000c845c3ce68001f210001634f259a10001c6bc2998d,
    0x3e04000f810004e680002877c28001f340006053e15f020007c0800272a0003c98003c260009cc3e04000f840003e10001e110003e08000f840007c540003037424e68001f110001e10b0e793000723b42fe11,
    0x7c08001f02000384be0c0005057c4800121b98b0001c4ce16f810003e040003063c18000f24000f09000090cf813c90001f080007c20002219c900000820f209845c08001f08000446662c000f85744be10000f9200026123427920001a71c23e12,
    0x0f020007c1000030af830004e7400079d0001e09f020007c1000090af830002825f0e000847662c0007827c08001f080007c20001f32000602260a7320007c20001e2a00018cce54000f9d0001c20f16f84000603e31bb15,
    0x1e04000f820004e68000e847c38001f340007c53e04000f820003e0c0002847c40001f360005c13e04000f830003e1800190b8c68000f1ab832c10001f0c0007cd000180ab867c18001e1cd0d0003614f28f86000622d736f9a,
    0x0f020001423e14000f8a0003e2800079b0003c29f020003c10001f120007c48001317e120003809f020009cb0001208f850007c5800060d581be08000f890007c580007037c53e24001b0df058001a08f8a7c48003e2cf9b,
    0x3e04000f810000c11f0e0007822e1c00108bcc68000f1b3987c08001f020007c18001308f870003e64000f827c08001f060003823e2400098be478001f04f810001e1800198c0003e0df0c000f060000b18f86000662de3398c,
    0x0f810003e040003047c38001e08b87000184b3180003c6ce61f020007c08001f060000c21e3400188e4c68001f04f810003e0c0001843c70003e2e0007c13e040007860007c5c000f837c30000419e0b0002e1d70af860005243e2fe14,
    0x0f810003e0400139a0001e3400198d0002e09c0278d0003e04000f830003e1800088be470001f04f810003e0c000a057c20001f360007c13e04000f860003e680002845c33e0c001f0d0003e18a0a78d0006850f3798d,
    0x3e04000f810003e1c000f870003e640006877c13e04000f810003e0c000f86000243331a0007c13e04000f830001e38001c8e0003e09f020007c30001f320006c3b419d06000f87000030a5863c70000739c8e,
    0x0f810003e04000f830001e28f080007cd8001f04f810003e040013950003a14d08000f8a8000b08f827c08001f060001443e14000f980003e08d06d810001e1c001f150000a12230f870003c38000e073c70002e2bc8e,
    0x7c08001f020007c180027380003ce0001f04f810003e04000f870003e1c001f150001611f04f810003e0c0005862c28003e2e88c0002608f06f810003e1c001f150003c1e330f830003c380007873c70000639c8e,
    0x3e04000f810003e0c0003067c48001e2c0002433a0672c0007c08001f06000602be10000f19cc60001a08f837c08000f040003c6800331a0007c0be080003057c20000635c8f0001e11f040007858001508d053c5800331998b,
    0x0f02000281be08000f880003e20000f17cc60000f04f81000140df040007c38001f0e000447662c0007827c08001f080007c20001e2a0001474e54000f840003e64000d846414e64001a1d2c5800050ad897c2000391df15,
    0x3c08000b08f830003e20000f880003c54000e019ca8001f040007c10001f0e00070b72380013987c08001f040007c48001f32000581bc25f040007c38001f32000081be21f04000f8e8001e08f897c40001f33f15,
    0x0f810003e04000f830000619f080007cc0001e04d833c08001f020002823e08000a857c20002a2b98b0003e2071af810003e0c00078a0003e67316000780be280005057c20001f300007428a0e73000078a0001c147940000a61017e14,
    0x1f020007c08001f06000ccf800273e000501360df020007c08000a08f820003e28000f154c6000091ad8a7c08001f060007c50003e2e0001813a0e72e0009ce0003e2e000182bc0e72e00078a0000f14794000123f017e14,
    0x7c08001f020007c18000508f880003e64000384540ce64000f810003e0c0006047c50003e2c0006c0860e72c0003c10000f24000f090001f02f820000c11f0c000f8b0001e06f820003e48000f89000784f42de12,
    0x1f020007c08000a0478c0003e1c000f980003a0450f3980003e04000f830003e1c00008df0a0000604f837c08001f060003c23e20000f170000c6272e0003c3000231998b0003e0df0c000c864e2c00078c7c30003921f17,
    0x7c08001f020007c18001f0c000f0ae62c0003057c1be04000f810003e080007870003e6400139a7c38001f040003c7000391c0004023e09f020007c30003e2e0007c1ce5c001f0e000201560cf87000662cb33c8e,
    0x1f020007c08001f060007c38001f36000440bc0e7360007c08001f040007c4000122b98b0001818f16f810003e08000f87000223391e0007853e040006047c50001f36000741a22a736000f8712300011225c43e1c001f16,
    0x070ef810004e640001827c08000f0c000cc60000718f860001209f020002413e040003045c3800211b98b0001e15f0f39a0001e0c0002847c38003e2c0000414c65f060001c4be20001f160003225f06000f860000f24f860007239f3398c,
    0x05033980003e0c000f830001e1800198c0003e0df0c0007c10001f040007c38003e2e0001c2be1df040007c10001f0e0003cc8000f053990003e24001f17000060de053970007c3000058c7c3000362af99,
    0x070ef810003e0c000f830000a2df120007cc8001e031969cc8001f040007c10001a0ef84000442fc280006c21e49f040007c10001d0ef840003e64000f017c14e64000e8a7c20000c2f98b0003c05f06d820003c30000f86000226731798c,
    0x0609f020000c13e040007830001e18000c8ecc58001c0cf830001209f020007c50001f140004466634000f887c13e280006827c0800030878b00008473160006c29a44f160007c5000381f98d0001209a02f83000142cf1a0003c5be18001f17,
    0x7c3000090af810001e0c000f860007c5c0013957c18001f040007c10001f0c000f088001402f823c88001f040009cf0000f3c000643be11f04000482be1000190de470001f04f830003c2c00019e3c58000c2398b,
    0x3009f020006013e04000f840003e10000f15000046672a0007c18001f060007c50001f34000240b629f060007c18001f140007cd0000b02f839cd0001f080000c5e634000c077c23e0c00018bcc68000b0af8a7c2000222ff15,
    0x1804f810003009f020007c20001f0800078a80002333950003e0c000f830003e20000f16cc68001704c817c18001f060003c39a1400040ecc58001704c817c18001f08000446662c000d029cdbe1000110c3c5800073c7877c20001d33f15,
    0x1804f18000140ce580003027c08000f100000c6e6300007817c4000272a000140ce600002863c60003e2a0009cc063272a0007c38001f0e000f8a8000f14f837c38001f0e000847662c0000816c48c61f0e000a06722c000f84000663362b98b,
    0x0c0278c0000a0672c0005033e04000784000662f3180006c43e10000f820003e08000905cd00001f320005814c5e7320007c10001f0e0007cc8001902f873c10001f0e000cc5f24000038b7c4be1c00048b3cf0000710f84000668b428f99,
    0x02819cc00005033960003a1df02000242be1c001716cc68001d0ec8314ece68000f820003e0800078c00066300006017411e30000f820000a15f0c0004c5e6880009837c0be080002857c3000191dc90000260df02f820007c30000f84000422f31b98c,
    0x1f080009ca80027300007c20003318000300be10f180005c12e04000b825c08001f08000845f24000139d7c40000f06000182be18001f150001e19f06000182be18000f980001e19f06000f860001d08f88000222de3798c,
    0x3e10000f830003e0c000f84000262f3180009cebe200013990002e097020007c20001f320002c08e51f080007c180033420007cc8001704c039cc8001814f850005238c280006c11641f06000f908000f08f880002845f3398c,
    0x0f840003e0c000f830003e10000f98000361da10f840003e08000f820003e10001f160002c04d093960003e080007940007850000e835c0be08000f870007c580011a2740be08000f940001420b16794000485b117e14,
    0x7c20001f060007c18001f0800064c7238000f887c20001f040007c10001f08000f8b00016026849cb0001f040003ca0003c28000301be05f040003c58003316000301be05f04000f058001f10f840004033c2998b,
    0x0f830001a11f020007c18001f100007cd8000802b889cd8001f040007c10001f10000846e62c000c01781be08000f820003015f080000c6e630000305cd03e080007077c28001e2c00018dce5800050cf05800070878c7c40001737f16,
    0x0f830003e1c000f830003e1c000f9b0003e1cc0739b0003e08000f820001e2c00198b0003005e06f820003e08000f870002847c240000423e1df040003043e14000f160000c6e72c0007c58000b087873c58003e2c98b] = some [] := by
  decide +kernel

-- p = 71, a1 in [4, 4]: 5984 prefixes, 110 bad tuples
theorem c71_2 : mainCheck 71 4 1
    [0x1f040007c10000606f89000120df12000507722c000f810003e08000d047c30000f1a000f0680022413990411e340007930000a0df0e0007c98000424f823ca0000506f860003e4c00030c3c59e4c001f0d000301020678b3c68001f27e0d,
    0x1f040007c10001e08b890002c11f12000507722c000f810003e08000c067c18000f1a000f06800030cf823c80001f140007c50003e20000401be29f040007c50001f260007443e28f26000f86800170d39d0006c8f917c9d,
    0x07833c80001206f890000c0df12000241be2400008ce4e8001f020003c10000506f840001e34001e0d0000c1cb20f82000280df080009cf000393c0009cf3e0800078b000722c0012952c99e2c001e0b0001e1873c78b000123393dc8b,
    0x7c10001f040001423e200009037c38003e200007c08001f04000cd18000d14f850007c8c000f067853e080009037c28000f1e000f078001f047103c780002073970007c8c000f0430a668c000f8f000181733e78f0006233621e0f,
    0x7c10001f040001423e240002847c38001817e0f0003e04000f82000668800078d0007834000e0a7c16688000f880003e20000f100001e20f200007c400027300003c1a423344000f868000c12d883c68002731f10,
    0x7c10001f040001423e200002847c40003e200007c08001f040005023e140006033c68001117c8c0001a2b342f820003e1c000f870007c400006097c3be08000f870004e60000b05ccfbe1c001c98000320e72af870007441c1d398,
    0x0f020007c10001a08f860001e34001e0d0001e0df020007c100033460003453e14001f230001e0df020003ca0000d06f850003e500003077c11e500013990003e500019232c31e50001f0d000360cb1478d0007c8c817e0d,
    0x0f020007c10001a08f860001e34001e0d0001e0df020007c10001408f850000a0df0a000f08722c000b827c08001f0e0007c38001f26000241be0b3420007c380039180007c39e30001e0c0001c21f0cf87000224f81bc8c,
    0x1e04000f820001821f0c000143be18001f100001e0df020007c100033460000c43e28001f230001e0df020007c28001f0a000f88000151438f7c28001f0a000f91800050cf85cd18001a1be0b0003e0e73cf850003c43e4688b,
    0x07810003e080006087c30000c10f860007c400007837c08001f040001019e30000c837c3800341bc8c0002e09f020007c28001f0a000f880000906f82cd08001f0a000f90800170e78c7c28002c19e0b0002e1272cf850003273e21c8b,
    0x0f020007c10000c0ef850001a29f0a000205f8340007837c08001f04000141be100002837c20003e200003c13e040007940002619f0a000f880001a0af823c80000b0af840003e50000614cd18000417e0c0003e2a73078c000302f621f23,
    0x07810003e08000b8a5c28000d14f85000123341a0003c1be04000f820000a0df08000141be1000140ce458000f04f81000240df0a0001819e1c001110f07000273cf820004e64001399000668b346000f0c800272a7069cc8001e47399,
    0x07810003e080019a30002212732000f918001346f810003e08000c067c18000f1a000f068001704f810003e28000f8a0007c40000f8a581be08000f8a0007c8c0006035c5668c001f0d000020df1478d0004447e21e0d,
    0x07810003e080019a30001a10f1a000f918000f06f810003e080019a2000320df0e000f910001704f810003e14000f85000783c0008037c53e08000f850007c88000b867453e14000f8f0001229f0a78f0001e5ba47c8c,
    0x1e0400078a14280033460003453e14001f230001e0df020003c10000606f890001611f0e000f880001c04f81000260df120009cf0003e200003c33e080013990004e640009a22c1e68c001e19000101273d3990007c43c46e0e,
    0x1e040005897c280033460003453e14001f230001e0df020003c10000506f840001e34001e0d0003809f02000501be1400078f000783c00129e7c10000e06f840007c8c0009a22c1e68c001f0d000380c73c78d000422f83de0d,
    0x0f020007c10000506f850001e34001e0d0001e09f020007c1000010678b0002e0cf0e000a06722c0007827c08001f080007c20001f240006843e10f040007c20001f24000cd1668c001f0d000240df0878d000022fe47e0d,
    0x0f020007c100033460000c33e10001f230001e09f020007c100033440003c68003c1a0005c13e04000f880003e20000f100001e20f200007c40002730000641ae23346000f86800191078c3c68003621e0d,
    0x1e04000f82000668c0002837c20003e200003c13e04000f820000619f0a000641be1c00108bf068001704f81000280df08000501be10001f100001229f047900001e30001c8c0004a60f18000f060000d06f843c60002730c8c,
    0x1e04000f82000668c0002837c20003e460003c13e04000f820000619f0a0003019e34001a0de460001704f810003e1c000f870007838000d03643be08000f870007c8c0005846c3e68c001f0e0003e0df0e78e000588f917e0e,
    0x07810003e08000c067c18000f1a000f068001704f810003e08000a047c28000608f87000222f9180005c13e040007930003415f06000f880001f048033c98001a0af830003e4c000a042c39e4c001f0d0001c15f0678d000402fe21e0d,
    0x1e04000f8200066880004837c50003e440005c13e04000f82000080cf260003019e3400108bf068001704f810003e14000f85000303fc1c0005c53a15f040007c280039180006822e1df0a000f06000272cf87000622de45c8c,
    0x1e040002847c28001408f85000180cf1a000445f23000010f682be040007820000c0df12000241be24001f100003809f020007c38001f0e000f0700010067937c10001f0e000c05f230000584cd1361c001f0e000200cf1af87000302de21e0e,
    0x1e040007867c2800030cf85000320df0e000b077230000207782be040007820000a0df080003c68003c1a0007013e040001867c20000b0af84000203fc1c0003428c1df04000501be1c001c11e458000207395cd0ce68001f0d0000e1df0878d000722e333e0d,
    0x1e04000f82000300df12000302be24001f100001e09f020007c10001f0e0007c38003c1e0003c13e04000f840003e10001f220002419f059a20003e10001f220002e29f100007c7800070ef880001c8ac1be0f,
    0x0f810003e04000f860003e18001f100003c09f027900003e040019a30004e78001c9e000220df0339e0003e14000f850007c40000b8a742be04000f850007c440007037c33e14000f9e0001a19f0b39e0005837a23f10,
    0x3e04000f81000668c00139e00072780008837c0ce78000f810001e44000d047c30003e220007c13e04000f850003e14001e0f0003e09f020007c28003e22000342b62b3460007c78001f14f85000448f119e0f,
    0x7c08001f020003c1be140003037c28001918c9d0004e75f040007c08000a06f870002a1df0c000a06722c00139e7c10001f080007c2000141de0d0003e09f020007c20000f240000889e4800100cf05800090678b7c20003622f92,
    0x0f810003e04000c047c50002738000f880001f04f810003e04000a077c3000140ef860007c40000f827c08001306f870000c0df0e000807f834000f827c08000f0a0007908000f14f850007c700013967c28001f27f21,
    0x7c08001f020007c28001f0a000f908001e0a4847c08001f02000301be240003039cd8001e200003c33e08000f870003e1c001e0e0001e05f040007c28003e420001c1b61f342000f870000512f877c28002e21e0e,
    0x7c08001f020007c28001f0a000f88000040ef857c08001f020007c30001f0c000f880001e0cf820001e4c0002837c20001f260003c0be08000f850007c440003887c29e44001f1b000261df0cf850001233e43f10,
    0x1f020007c08001f100007c40003e200005c46689f020007c08000c12f860003015f0c000f88000190cf820001e4c0003037c38001f26000301964df040003c20001f260003c43e10001a1cf058000f10f840003230f27f10,
    0x7c08001f020003c98001406f840003e4c000c887809e4c000f81000240df120009cf0003e200000c43e080003037c48000f1c000f070000f02f820001e1c000f93000164df0e000f87000072cf87000522f93de0e,
    0x7c08001f020003c98001a0af830003e4c0019a13c98001f020001423e0c00139e0003c400007817c10001f0e0007c38001525e0d0001e05f040007c38001f260001823e1cf260007870000f0e78e000102f83de0e,
    0x7c08001f020007c38001f0e000f0700003087813c70001f02000cd08000b06f850007c8400039d5423e04000f890003e24001f100003e08000f870003e48000d837c4be1c001f0e0002214f1af87000522fe21e0e,
    0x07810006688000f8a0003e28000f940004e61f020007c10001f040003c58003916000105b009f020007c10001c08f830007c440001047c16688000f8a0007c440008037c52e08001f0b000100df1539e000423393dc8b,
    0x3c08000610f830001e4c0005867c18001f260003c8200df020007c10001f040003053e10001b11e460001f14f810003e080006847c18003e2048c0000e45f10f820004e78000f93000240df0539e0003c2c00019e3c58001d27c8b,
    0x0f020002423e080001837c1000272c0003cb0003144f81000160df040000c1be080004837c50001e46000300e68c000f850003e14000b10e458000f2278b5c28001f0a0005ca7838000f8a3843e14001f160003215f0f3960001837843f23,
    0x0781000160df040000c1be080005039ca8001e46000300e68c0019a20003e1c000f870001e58000f077c08001f0a0007c28003e440005c33a29f0a0007c28003c1e0007c53e1400078f000280df1478f000402fe46796,
    0x07810002815f08000302be100013960001e58000601cd18001f040007c10001f0e00098872300013987c08001f040007c48001f240006023625f040007c38001f24000387361df04000f8b0001606f897c38001f25f23,
    0x1e040002837c28000c06f850004e5800079600018073460007c10001f040002c1be1c00080ce458000222e027c08001f040007c20003c1a0007411e14f1a0007c20001821e0f0001e0d70af820003e340013997c20003e45f23,
    0x3e04000f810001c19f04000141be18001f230001a0df039a30003e040019a10000a0df0c000f908001c06e81cd08001f140007c50003e460005453a073460003c28003e420003c53e1400030df858001714f85000283be47f21,
    0x3e04000f810003425f040002c1ce5c001f230002c21f039a30003e040000837c10000c0878c0007c880000837c0e6880000837c10000608f870007c880006027c0e6880007850003447c1e0001c53e14000d0b7c60000b14f85000422fe47f22,
    0x3e04000f81000240df0a0002c3be14000f23000668b3460007c08001f04000141be18000f11e460000f1e5947c08001f040007c20000919c8b0002a09a08f810003e10000795000100df0539500078540003159cc800062b399,
    0x1f020007c08001d12f820000611f14000a06f23000058f7c53e04000f810001408f200009cb800272e000385668df02000684be08000c841cc0003e44000345e68df020003c18001e2060f0003619f06000f8b800070cf830003233917397,
    0x7c08001f02000502be0c00078b000722c0003837c09e2c000f810003e18000f860004e5c000e017034e5c0007820003e10000393f068001f02f820003e10000f110002e11f04000f858001506f863c58001825f11,
    0x7c08001f02000143be14000a037c38001c1bc8b000341f344f810003e040007930000c0e72a0007c98002730f810001e08000f840007c44000f817c10001f08000f888001c06c867c1000091bf0b0000e54f1af840007445f27c8c,
    0x3e04000f810006684000f890001e4c00010d3c98001f020007c38001f0e0007ca0001504d077c08001f0a0007c2800281fc9d0003e25f140007c28003e420000463e1f3420003869e30000b837c50003642f93,
    0x7c08001f020000c1be08000f8a0003e50000c826c53e04000f81000060df04000141be18000f930002609d027930000e1df040007c50001f260004c12e25f140003c28001e42000302e68400061f7c58001d064847c28001f27f21,
    0x7c08001f02000303be0800078a0003e4c00139b7c50001f02000cd10001f120007ca0001c0ae893ca0001f0c0007c30001f26000644b604f260003c18003e440004d13e0c00058bf8f000170cf830003233e44b93,
    0x0f810003e040009823c88000f140007ca0002736f8a0003e040019a10000c0df120007c980017125813c98001f0e0007c38001f260005413604f260003c28003e420007c3be1400090bcc78001c14f85000302db28f93,
    0x3c08000b08f820001611f040003c3800291960f0002e1df020003c80001c067820001e20001f100002a21f020003c98000c08f830007c40000a023c99e400006047c18001f26000cd09e4c00130f9c58001810f87000722fa43f10,
    0x0f810003e040002837c10001f12000a064e5c00039a7c4be04000f810000c0df040007c38001621c8b0003809f0ef810003e10000f840007c43c1c0007c22825f020007c20000f240000889e4800100d9c5800010d3977c20003622f92,
    0x0f810003e040019a10001e20001f100002e05f100007c08001f040007c20003e220007409808f220007c10001d0ef830007c40000f875413e04000f840007c440001047c11e44000c8d9c58001f08f880007442a23e0d,
    0x1f020007c08000b08f820003e2400080bf078000914f897c08001f02000cd10001f12000f910001f12b057c08000608f820001e20000f100003820f200003c18003e440004d13e0c00130f9c58001f10f83000022fe43f10,
    0x7c08001f020007c30001f0c000749d22c0010957c13e18000f810000a0df040007c38001227e0d0001209f0ef810001e480002837c20001f2400048118073460007c30001f240007c31e48000e96cc58001b0a7877c30003c1bf23,
    0x7c08001f020004411e4c0007870005043e420000413c05f0e0007c08001f0c0007c30001b27c8b0003e15710f810003e0c000f830007838000f833c70001f06000f8880003227940007c38000f837c38003e22f94,
    0x3e04000f810003a25f040007c3800141fc8c0001e2510af810003e040007940003e1c000f940002e0970ef810003e0c000f830005c47916000442be0df020007c18001f280003c23e1800098be460000f06f86000583df29c8c,
    0x1f020007c08000506f820001819f0a000788d230000b033c42009f020007c08000606f820003e1c00060fe458001c04f877c08001f080007c20002c1be0e0002e1130ef810003e100007920000444f24000787662c0003069cebe10001f23,
    0x7c08001f02000441be100002837c20001e46000442be133460007c08001f040007c38000919e0e0003a0de0ef810003e08000f870006843c1a000741ae21f020007c48000f240003c49e48000f0ecc58000508f897c38000e46f92,
    0x0f810003e040003831c80001f10000e4e000050aa819ce0001f02000304be18000f880007c8c000a833c9be040007820001e15f0e000f888001f02f820001e10001f110003811f04000f8e0002732f840007446c1bc9c,
    0x0f810003e0400058a7c28001f0e0008067838000b897c3be04000f810001e4c000f870003e4c0013987c08000f040007c20003e220007c0be08000f840007c44000e036433e08001f150003e1040b395000164fe23e0e,
    0x1f0c0003ca00013027910003e18000f94000142df0c7940001e4c000b895c08001f0c0007c9800050c601cd08001f140007c50001f260007c39604f260003c28000621c8b0001e29f0a000f0cf22c00078a7c28001939f21,
    0x3ca000190cf810003e14000f850003e50000f8a7c28000904f810001209f020006823e0c000f940002804b207940001209f020006823e0c0007930000438f260007c28000621c8b0003e21f140007061e38000f837c50003c1cf93,
    0x3c98001f0c0003c1be04000f860003e4c000a013c63e18000f820003e080003047c38001f260004856684000f820003e18000f920003411f047920001e24000f920003e21f120005c6dc30000f867c48000f27f21,
    0x0308f810000611f020007c18001f0600060772300007847c30001f040007c10001f120007c90001802f89cd08001f040002423e1c000794000047cf280007c18001f24000580bc25f06000586722c000e837c30003c3ef94,
    0x0f860001e480004827c08001f0c000f888000f047863c88000904f810001209f020007c30003e220001411e4df0c000303be04000a037c50001f240003c62804f240003c28001e420003c53e14000b187858000c066867c28003917f21,
    0x1c33e04000c027c08001f0a0007c28002e23e0d0000605f12f850003009f020006013e040001877c3000301dc8b0002e28a033953ca0001f080007c20000f240004009e48000f840000e53c1a0000c4be15f080001467c2c000a077c2be10001f23,
    0x19a3000140df020003c1be04000a063c18003e460003433e233460007c10001f040001c2ae10001f1100006053467910003e0800078b000722c0004812c11e2c000e847c18001021e0f0000e04f06f820007c2c00030b9cf0001817c9e,
    0x1804f810003009f020001c43a140001867c28003e23c8c000667df119a20003009f02000244be140001867c28000f240004009e48000f870003e1c001c8b000380530e78b0001e10000f93f070000f10f840007c2c000d867c20003622f92,
    0x1804f810003009f020007c20001f080003c900010027920003e18000f890003e18000b11e460000e06f017c30000f042810003e1800040ce458001d0478b7c30001f08000f071e58000d817c2be1000130b3cc8001906d897c20003622f92,
    0x3009f020006013e04000f840003e10000f230001804c099a30003e18000f890003e18001c1ee460001d026837c30000f042810003e1800048ce458000106f015813e18000f8400018373360006c0be15f080005067c2c000f06681be10000f92,
    0x3009f020006013e04000f840003e10000f2300024273460002413e04000f850003e14000f11e460000f14f827c28001704b81000280df14000608f22c000f82383ce70000f84000283bc1a000541be15f080006867c2c0009067c29e10000f92,
    0x3009f020006013e04000f840003e100007920002004f240003c88001f0a0007c28003e220007c1be09f0a0007c38001f0e000f88800170e5813c88001f08000306e66c000981783be10000c0b4cd8001e0cf853c20000a46f92,
    0x1406f81000321df020002c3be140001867c28000f240004009e48000f820003e080001837c28003e220003c49e31f040007c10000f16000e45800273cf820001e10000a0ef068001f04f840007c2c0019a07c20000a46f92,
    0x0f240003c88001f140007c50003e220001453e04f220002413e040019a10003421f0c0007c9000130d9213c90001f0e0007c38003918000404e68df0e0003c28003e420007c3be14000f8c000183050ef850000c4ee23c8c,
    0x03867c0800070cf810003e280007850000c439160003c53e140007910003009f02000141be18001f11000120b3447910003009f02000141be18001f1100018473420007c50001f27a0d0003e21f14000045f85400078f7c28001939f21,
    0x09813c88001f0c0007c50001f0c000f880001702e8a7c300033420002413e040007850007c840009a17c28000f260007c30003e200000413e18f260007c50001f260003c51e04f26000f0d000252af850005039f27710,
    0x1f0c0007c28001f060007c18003e440001c0ac15f060007c10001f040007c30001623c8b0002a10f22f890003e08000f850003c400008203c80001f06000f910000e027837c10000717c990000a1570cf830004031939f10,
    0x3e140004837c08001d0ef810003e14001f210003e04e0b9a10003e180007930003e14000f93000361940a7930001e08000f840003c44000b847c10001f080007c98001210b877c10000b1858b0003e1580cf84000622c927f11,
    0x0381cd18000a06f81000140df020003c28003e44e0e0000e29f0a0007c10001f040007c48001f280006c13e273420007c10001406f870003e500006067c11e50000f890007c84000f8198ebe08000f1f3c58000714f850003e4d842f94,
    0x1512b81000140df02000281be040007850007c89c1c0001c53e14000f820003e080009039cd0001b29c8b0001805f08f820003e0800078f000783c000587cd1be080005837c20003e220003c0bc11f04000f878000b14f85000483bc41e0f,
    0x0f280007c50000f042810003e28000f94000668cf280002413e04000f880003e20000f940003a218027940003e0c000f830003e4c0007015c2be0c000f830003c400007883c80000b3478b0001011f10f830001453917f10,
    0x0f280002413e04000f830003e0c000f940001605c067940003e280007910003e28001f110001004b287910002c21f020003c28003819e0f0001e29f0a0007c18003e220007431a0b3440007879e2c00078a7c28001e23f22,
    0x1f0a000cd08001510b810003e14001f210003e25f0a0007c10001f040007c28000f25c8b0000605f0af820003e080001837c40003e22000080be08f220003c20003c1a0007c13e10001e0d000140cf0af840003231f27f11,
    0x3e14000c027c08001f080007c20003e46000303be15f080000c13e040007821408001f0a0003c9f230000f057c48000f042810001219f060000459e54000b0a6c11c067380007c20000f240000889e4800108bcca800080ad047c48003622f92,
    0x1a15f02000342be04000f830003e0c00060ee460001e06f890003e08000f820004e70001c9c0003e0930339c0003e080005852c20001e23c8b0003411f02f820003e0c001e0f0003e19f060003c78001f06f890004e67139e0f,
    0x7c48000b0af810002a0cf020007c480039380007819c3df120003c98001f0c0007c30001f260003819e25f0c0003c10001f08000f888001708f820003e10001f110003e05f04000f8e0000f06c867c2000272ff11,
    0x3e100007821408000f042810003e10001f230003614d099a30003e240007821408001f080003c90000f127920003e0c000f83000183cc1a0007c33e0c000f830006c439160005c13e05f06000c05e854000f867c18003a46f92,
    0x33460007c48000206f810003e240007920001e24f240007c10001f040003c20003e460007c13e10000f820003e1800199b0000625d02f820003e180007950003a0c6053950007854000f067c20003a46f92,
    0x3e140004837c08001d0ef810003e1400199a0003005f0b39a000020df020003c98001f0a0007c980016033957c28000f040003c20003e220007023e080002837c30003e22000701b219f04000f8d0001b0af840005c47c1b99a,
    0x2e097020005c12e04000f830003e0c000f100001c0df100003ca00033420001433e10000f94000100b3427940003e14000f850003e50000d842c69e50000f830007c84000f831c9e68400120b9c680015068857c40000f29f10,
    0x3e20000c077c08001406d810003e20001f100003a0cf28f880000619f020003c98001f10000f880001a027897c40000f040003c20003e220007023e080005057c18003e220007c33e0800181bf05800040eb837c2000393bf10,
    0x3e1c0001837c0800140ad810003e1c00199a0000805d0f39a000020df02000502b604000f870001e4c0001213c98000f040003c20003e220007023e080002837c30003e22000701b219f04000f8d000060c58b7c20001334f93,
    0x0f870001e085020007c50001f0e000506f8380001817c53e1c00078214080033440007c38003e44000683ae073440007c30001f0c000988722c000f8284d3e180007830007c88000f8a7c1800151750e000381510ef83000522df29f22,
    0x3c10a040007821408001614f810000a1df08000988722c000f887c266800007920000e29f02000503be10000f920001e1c9207920003e24000f890003e480006827c09e4800078300050379180006c33e0c00030b9c60001b0cf830003444f26f92,
    0x01857c08000b08f810003e0c000f8300070439180003c73605f060007c10001f040001c53a10000a0de458000716e817c10001f040007c48000f240003c49e48000f830007033c1a0007c33e0c00038c7c58001f0cf830001836116f92,
    0x3e0c0002857c0800050af810003e0c001f220001c05f14f830000a15f020007c30001f06000f910001f032167c18000f040007c20001e220007c0be08000f84000122fc1e0007c0be0800090ccc78000a0af847c18001929f11,
    0x0b0a7c08000714f810003e24000f8900050379180007842605f120000c09e400019a20003211714000f910001f0a791cd100018027920000a15f14000a45ce5c0005042c14e5cf200007c48003e440003873e25344000047f830000f830007888f2de0f,
    0x2c29f020001c53e04000f890001e1800140de46000090e7017c30000f200003413e040002847c40003e200007c12680f200003413e040002847c40003e200001443e10f200007c48001017e0f0003e21f12000185f830000f83000383be21e0f,
    0x3e180007930001a09f020007c30001f26000383b609f0c0003413e040019a20003e18001f22000465cf04f860003e20000f880003c400007883c80001f10000f910001f12f880006033c2c0007c1800393bf10,
    0x1f0c0003c80000d04f810001e0c001f100000604520f830001a09f020003413e04000f8600028379180007829805f0c000cd08001d08f850007c4000038e3c9800150e7850007c840009897c3e68400038bf060000f0cf83000203341cf93,
    0x3e0c000f8a0003a21f020007c18003e200009cdbe280006827c0800160ef810003e0c001f100000e38f260007c28001f0a000c066834000c879cbbe14000f850003c840008876c0e684000f8df06000170a38d5c18000e42f93,
    0x05867c080033440007c40000f06000f910001344f830003e08000f820003e2400108bf070001d08d067c10001f040007c48003e440005823e0b3440007c40001e200003c41e4000090bcc70001e12f83000502ec45f10,
    0x150ad810002a0cf02000502b604000a057c18003017e0f0001e35f0799f0003e180007930003e18000f930001e14f0c7930001e08000f840007c44000f817c10001f08000f88800060ef057c10002e1998b0000816734f86000364f917f11,
    0x280db02000501b6040008877c08000f120003c90001c12792000280db02000443be0400139e0007278001398440ce780002813c58000c08f8300028379160005c0e684f280004c21e3400120d6458001f040007cf000090cd037c48003e42f92,
    0x7c18000f220007c28001f06000f888000c0b9a20003e08000f820003e0c001f100003804f06f820003e08000f870007c440005097c3be08000f850007c400008813c11e40001d0e3c60000b0cf857c18003c23f22,
    0x3342000501b604000a056c0800160ae830007c84000f0348466840002836c0800140ad810002815f060003c9800071c7930001e08000f840007c440007847c10001f08000f888001b0cc847c10000318f8b000320cf1cf84000322f022f93,
    0x0f850000a25f02000344be04000f85000602fc1e0007c5667df0a0001833e040007930003e14000f930002205f0a7930001e08000f840003c44000f023c88001f080007c98001c06c867c10002e1998b000361e72ad84000722c919f11,
    0x19a10002815b02000444be040005837c28003e420006c09e4b3420003c98001312f81000060df0a0007c98001e12e853c98001f080007c20003e220003c2161cf260007c20003e220007c10000519c8b0003e1703ef840002e4fe23c8b] = some [] := by
  decide +kernel

-- p = 71, a1 in [5, 5]: 5456 prefixes, 92 bad tuples
theorem c71_3 : mainCheck 71 5 1
    [0x033a78b0002e217040007c48001f1200060df82c000f810001e340001837c10000506f860007c340005853ca1e340001837c10000506f860007c340003886c29e34000f890004e4c0006027c51e4c001c930002c25e0c7930007866a1be0b,
    0x033a78d0002e217040007c48001f120009077c34000f810001211f040000c1be0800078b000782c0018a13c81e2c00139b000340df0a000f8d800070ea036414e6c000f890007c6c0003023c9be28001f0b000160df1278b0007c6cd23e0b,
    0x1e0400078d000060df04000281be24001f0d0001e4d80af810000611f040009ce8000f16000f05800110638b7c08001f0c0007c30003c18000743be18f180007c30001f3a0007c54e74001f0b0001645f0c78c0002c35c3de0b,
    0x0f020006c326080001837c10000f16000f05800080c38b7c08000f1a0007c48001f12000f868000f04f810003e14000f850007c34000f029cb1e34000f850007c6c000a039cf3e14001f0b0002219f0a78b0005c35437e0b,
    0x078100016167320007c50001f14000306725c0001034c53e04000f820003e0800078b000782c00070b7c08001f040001c2be10000f0d0004c70f1a0007c50001f1e0004033a08f1e000f85800170ae897c5000171ff0d,
    0x1e040001059cb0001f120007c48001f3a00094ebe040002837c2000273c000241be28000f9e0004e71f020003c10000606f840003c34000f023c68001f120007ce8000f1ef820003c2c000f093c5800022de0b,
    0x3c08000f1a0000c1be080002837c30003e1a0006419c35f020002c1be08000f8a0003e280019a3000268df02000302be080013990007c340005859cc9e34000f8a0007868000f88681be28000f990003c19715399000583121b9a3,
    0x1e0400078d000060df04000141be18001f0d000320ce1af810001e0df040000c23e140005047c2800031ff0e0001e14a10f810003e1c000f870007830000f065c39e30000f870004e4c000a87282ce68000f8c0000c11b0e793000582e727e0c,
    0x1e040004847c10002736000141be18001f1b0001e2c808f81000160df040007c50001f14000cd18001346f810003e14000f850003437c160007c1ce79f0a0007c28003e360005423e28f0a000f91800272cf850001a47e37e0b,
    0x0f020003c68000a06f820000e19f14000f868000f04f81000140df04000281be080019a3000668c0007827c08001f080007c20003c180005411210f180007c2000221c7910004e55f100007c60001d08f88000282f147e0c,
    0x0781000140df040007c40001f10000cd18000f04f810001e1d5040002833e140006067c2800031ff0e0002018f0af81000140df040003c60003c18000341be10f180007c4000061ff0e0001e10336f880003e300012983c60002931e0c,
    0x07810000a0df08000501be100019a3000668c0009a37c08001f040007c10001f12000f868001712f810003e0800078b000782c000f822819e2c000f890001e480006037c11e48001f0b0002411f1278b0000834f25e0b,
    0x1f020007c08001f0c0007c30003c18000303be19f020007c08000c0af820004e64001f0d000180df0278d0004e780019a30003e78000c855c0ce78000f860003e780001827c34e78000f8c0003e18507399000682f047e0c,
    0x7c08001f020007c30001f0c000f86800273cf860003e04000f870003e1c001f0d0003811e0ef81000060df040009cc00039300006013a067300007c3000191ff0e0003409f0ef860001e300007863c60002327e0c,
    0x1f020007c08000506f820000c0df0a000d05e658000d057c1be04000f810000c0df040003c60003c180004412e067320007c20001f08000d05e658000b887423e04000f840002a3ee360007040a48d04f840003e300006137c21e30001f0d,
    0x1f020007c08000606f850000c0df0a0007868001006f013c68001f020007c10001f0c000f0c8001b0cd027c08001f040007c20003e36000301b611f020007c20003e36000442ae11f040007cc80014079a37c30003c35f0d,
    0x1f020007c0800050cf840001e30001e0c0000a21f033990003e04000f820000a0df0c000887782c000f057c13e04000f82000140df080007ce8001b02d829ce80033420007ce8001e0cf820003e30000a03cd09e30001f0d,
    0x0f810003e04000f870003e1c001f0d0001e11e0ef810003e04000f860003e18001f0d000240df0cf810001e3800078b000782c0008826c1be04000f860007c380005827c31e38001f0b000361db08f860006873419e0b,
    0x7c08001f02000743be0800078c00078300019209cc3e04000f810001608f280002c2be1c001f0d0003009f0278d0003e0c000f83000425dc160007c1be04000f83000183fe1c0003c23e18000f8c0002e24506f860006c37017e0c,
    0x0f810003e040006037c38000d06f870003c340004037c09e34000f810003e18000f860007864000a842c33e040007820000615f080007ce8001f02f820003e18000f9d0003c19f040007cc8000b0e7937c30003c35f0d,
    0x7c08001f02000181be080019a3000668c0007847c13e04000f81000060df04000281be1400090df058001d051977c08000a06f82000140df0a0006077c34000e896c3be04000883ccf800061ff0e0003c25f0cf820001e3000038b3c60003817e0c,
    0x0f810003e0400139c0001610f0c000f868000708f813c68001f020000c1be080008837c38002c19e0b0003608718f810001e1dd040001c1be1c001f0d0001e09d0278d0001e14001f1c0000671f0a000f108000f18f850003873e1b60b,
    0x1f020007c08001f0a0007c2800221de0c000040cf0af810003e04000f820001e2c001e0b00038087033960003e08000a037c38003e1a0007c09c1cf1a0007c28002742000703667df04000f858000806f853c5800332de0b,
    0x1f020007c08001f0a0007c2800121be0b000040cf0af810003e04000f820003e18000f900000409f027900003e0800078c0007830000e075813e04000f850007c380002837c33e08000f8c0000e18f16f850002642e1de0c,
    0x7c08001f020006033e0c000d047c18000621e0c0000611f06f810003e04000f82000061df08000506782c0007029cb3e04000f820000e15f06000907782c0002835c13e04000a047c18000f3a0004033e0a73a0003867c2c000e8a9cb1e2c001f0d,
    0x1f020007c08000606f820001211f06000606f82c0009026c1be04000f810001411f040004421e2c00120cf058001712f857c08000206f820004e60001c980001a097033980001e1c000f0e0003c0df0e0007cc00010079237c3800312bf0e,
    0x3e04000f810004e7000078b000782c0008826c1be04000f810003e1c000f870003037c18000502be1df02000601be08000d057c1800261be0c0004c75f0cf810003e1c000f0e0001e1cf1c000f858000f0e3833c58000f3bf0e,
    0x7c08001f02000682be0c0013980007260000684540ce60000f810003e08000a047c18001f3c000141ae09f020007c10000308f850004c37c18000684be08f020003c38001e1c0007c2be1c000f980000a0df0af87000783081ff0e,
    0x1f020007c0800070af830000e15f06000786800050b1963c68001f020007c30001f0c000e4b8001f06b819cb8000f040000c2be10000c0cf058001f02f820003e1800079d0003c19f04000f8b8001f063069cb8003c35f0d,
    0x3e04000f810003415f06000682be0c00020cf05800263af867c08001f020007c1000272e000e4b8000506b827c08001f040007c3800261be0c0004e61f020007c38001e1c0003c39e38001f170000e11f0af870006033417f0e,
    0x7c08001f020007c50001f14000f868000106f8a7c08001f020001011e380004869cb8003e1a0003c13a04f1a0007c38001f0e000f06000272cf870001e14000f8f0002e29f0a0007c60001714f85000702dd1ff0d,
    0x3e04000f810003e14000f85000443bc180003853c15f020007c08001f040003053e10000f0d0004c70f1a0007c10001406f870002833c160003472809f020007c28001f1e0009ce1e3c00068cf8580005159a17c28001f1ff0d,
    0x3e04000f810003e14000f8500078300003037c3be04000f810003e080013960007c340005067c09e34000f82000220cf16000f868001b0c7813c68001f0a000707fc380008067c2be08000f8c0000e21f0a78c000782c93be0c,
    0x3e04000f810003e14000f850006837c160009cb3e1c000f810003e08000f8a0000c3fc16000644be09f020007c100005073980007c38000c897c13e04000f850007c38000a837c51e1400078c0001e2940678c000382da1fe0c,
    0x1f020007c08000b06f85000160df0a0004877830000e05783be04000f810001615f08000501be1c00090ef060001d0ef847c08000f040003c58003c160007c0be08000b037c2000021ff0e0001e3df04000f85800072a78c3c58003e1be0b,
    0x7c08001f020004c1be1c000a037c38003e1a000345be04f1a0007c08000f1c0003c60003c18000782be040007820003e10001f0d0003e05f040007c20003e1c0007c43e08000f8c000081df0878c0001c37c17e0c,
    0x3e04000f81000240df120003c58003c160003c09e34000f810004e740002837c30001f3a0007c34e74000f840003e1000060c3c88002732e841c08001f080007ce8001f04000f858000f081993c58003c35f0d,
    0x3c08000906f82000120df040003c48000f3e0003c13e0400139d0003e20000f880003e740007827c08001f080007c20003e1a0003013e1273a0007c20003e1a0001c2be10f1a0007cf800233ef89000282df3bf0d,
    0x7c08001f020007c30001f0c0007ce8001f1539d0003e04000f870003e1c0013930002e0470e7930000c0df040003c58003c16000740ce78000f860004437c180005c21e31f0e0007c58001006f873c5800163de0b,
    0x3e04000f810002c1df040002c43e1c000f9d0003e2a73a0007c08001506f820003e24000e8fd868001e12e827c08001506f820003e24000f9d0001009f12f810001e18001e0c0001631f0c0003c60001f06f860003a41f3be0b,
    0x3e04000f810003e18000f860003e740003815434e74000f810003e1c000f870004c3be1a0004014681f020000c1be08000f8a0003e74000d02740ce78000f860007830000d027c3be1800078c0002c1cb16f860001e76c17e0c,
    0x3c0800050af840000a15f080003c40001e37e0c0003621f020007c10001f040003c4800171fe0b0002c25f020007c10000906f840007c340003047c14e740004837c20003e1a000281ae08f1a0007889e2c000b897c40001f3bf0d,
    0x7c08001f02000181be080004837c20003639e0b0002008f20f810003e040001837c10000b06f850003e3c0008827c09e3c0005037c1000050af840003e3c0009837409e3c0005857c20003c1660c000320d314f047c10000f400007c3800021c7a0,
    0x1f020007c08000c0af820003e1c000f9d0003e1da04b810003e04000a837c10001f0e0007c78001f02c029ce0001506f820000c15f060007c78001f0339d0001e18001e0c0001631f0c000e460000f24f86000702db1fe0c,
    0x1f020007c08000c0af820003e1c000f9d0003e1da04b810003e04000a037c10001f0e000f870000a04f819ce0001406f820000a11f06000f870000604b819ce0000f0c000106782c0003022c8be1800108ccc58000d0e2037c30003e39f0e,
    0x3e04000f810000608f1a0007c38001f1e0005013e1df020007c08000a0478d0003e1c001f0e0001409f0339c0003e0c000f830007c380008857c1be04000f830004653c180003c23e1800098be460000f06f86000363de38e0c,
    0x1f020007c08001506f820001610b0600078e00003043019ce0001f020002823e0800078700066540010157c38001806f820002a15706000287f830000e88781be040003853c18002419e0b0001809f08603ccf8003e2a000c91be1c001f0e,
    0x7c08001f02000682be0c000c847c18003e380006023e067380007c08001f040003433e0c001f1c0002011f04f810003e080007870005035f1e0007c0be1c000e047c18000322d900003e0d512f820005c57918000784be1c001f0e,
    0x0f860003a15f02000742be04000f860002437c180003c09631f0c0007c38001804f810003e1800020cf05800170878c7c38000f1e0007c38001f1e000140be1e734000702be10000f8f0003a0673c0007cd0001f0ea087c30001d1ef9e,
    0x07877408001d0af810004e78000b047c38001f3c0007c11e2a73c0000c13e040001827c08000f0c000f060000b18f860001e3c0013990003e3c0007819cc9e3c000d047c18001f1e000742ae0cf1e000f860000f24f86000082df1fe0c,
    0x0f860000804f1a0009cf0001f0c0007cf0001f0cb019cf0001f0e0002413e04000f860007830000d027c3be18000f850003e14000f8f0003e29f0a0007c28001f1e0007c53e14001f0c0002c0cb14f860003437c37e0c,
    0x3e18000c027c08001804f810003e1800160b70d0001a139a37c30001804f810004e74000f860007830000f827c30001f080007c20001e1a000541bc04f1a0007c20001f3a0004c43605f08000f86000160a7863c60001f3bf0d,
    0x3e18000c027c08001804f810003e1800180bf060001a139a37c30000904f810004e74000f860003e74000a017434e74000f850003e14000f0d0000480f1a0007c28001f3a000040be1673a0007cd000190c78c7c28001f3bf0d,
    0x1e1dd020003c6800273a000303be10001f0d0003e1c10b39d0000609f020000c13e040007860003439f1e0004812e05f0c0003c10a040013990007c340011994821e34000a047c18001f3a0007c4be0673a0007860001c0c78c000387121be0c,
    0x7c30000d08f810001a11f020007c30003c180002c30644f180007c10001f040007c30000a1de0b0003e18312f820003e080019a10003c34000a812411e340004837c20000f3a000541940a73a000f86000180af863c60001f3bf0d,
    0x3e18000c027c0800273c0007c30001f3c0006c33a0673c0002413e040004827c08001f0c000f060000f1ad863c60001704b810001e1c001393000064df0e0002c2be10000f9e0003a1071f39e0007c3000111a7c38003c35393,
    0x07029ce8001f0e0006013e04000f870002837c16000385ce79f0e0000c13e040001827c08000f0c000f060000b18f860004e70000f870007864000c017c3ce640004847c18003e380009ce8e0a738000f860000b18f86000182f639e0c,
    0x07877408000304f810000609f02000542ce6400051cf05800040ef813c14e700001827c0800273c0000c23e1c000f9e0002e0663739e0003e0c000f830003e3c000f872c4be0c000f830003e3c000f897c18001e180007c30001b1fe0c,
    0x1e1dd020000c13e040001827c08000f0c000f060000b18f860001e3400139d0001611f0e000f86800150339d3c68001f060007c18003e1a0005809e0cf1a0007c18001f3a0001c7ba0e73a000f860001f06f86000482df3be0c,
    0x0e0539d0000609f020000c13e040007860003a3f61a0004812e05f0c0007c38000904f810003e1c001b0df0580027301857c38000d04f810003e1c00180ef868001202f887c38000508f83000283bc160007c4b60a7300007860001e0ef86000182f41de0c,
    0x3c3ba040005037c08000a06f810001e30001e0c0000a2cf1e78c0003e08000f82000381df080007ce8000a16f829ce8001f040009cc8003c320005c1be0a732000784be0c000f9d000320cf02f820007c30000f860001a45f3be0c,
    0x1f0c000281be040005037c08001f0c0008077830000f017843e18000f820003e08000f860002833c160007c30625f040007c10000e08f830003c340003903c68000e08f830001e740008031814e74001a0ce458000e0a78c7c30001f3bf0d,
    0x1f0c0002413e040004827c08001f0c000d06e82c000a812c8be180004827c08000904f810003e18001b0df058000d1d39d7c30001f0a0007c2800061df0d0003e05f0e0007c2800111ff0e0002408f02f850003c30000f867c38000227e0c,
    0x078d0000609f020007c48001f12000f868000b0b39b3c68000304f810001e08502000583be10001f0d0001e3830878d0003e0c000f83000363fc160002c73e18000f830007c6c000f81681ce6c001e0ce458001d06f86000346e729f0d,
    0x0c027c08001f0c0003c10a04000f86000282e728000780b609f0c0002413e04000f850003e14000f0d0000480f1a0007c18001f06000f07782c000f017833e0c000f830007c394160007c0bc15b060007cd000080ab867c18002c35f0d,
    0x0f1a0007c30000f042810003e18001f0d0000e05c0c78d0003e1c000f850003e14001f0d0000604b0a78d0001e38000f860007c380005817c3be18000f850007c38000e827829e38000f9a000160db0d99f0007c3a726f0d,
    0x7c30000e0339d0003e14000f850003e43c18000281be19f0a0006013e04000c027c08001f0c000f058001b0c9813c58000f1e0005c3ae10000f8f0003a0673c0007c28001f1e0007c29e3c001f0b0001e4a72cf850001839f3ce0b,
    0x273c0009ce8001112f81000300d7120007ce800060539c9ce8000904f810001e3c0002837c30001f1e0002013e18f1e0002413e040002837c30001f3a000180ce7273a0003c28001f1e0002c53e14000d0b7c60001b14f85000682f92ef8f,
    0x03867c08000904f810001209f020006823e0c00079e0002009f0339e0001209f020007c28001f0a0007c78001f14f850004e6c0001867c18003e360006814a767360007c28001f1e0007c53e14000e0cf858001c093967c28003c16f9e,
    0x4e780004827c08001f140007c50001f1e0002013e18f1e0002413e040004827c08000506f860003e78000f0198ece78000f870003e1c001e0c0002409f0e78c0001e14000f8f0002e29f0a0007c6000190ef85000167c323e0c,
    0x273a0006013e040009813c68000f18000f060000b045913c6000273c0005c3ae040005857c30001f3a0007c39a1673a000543ae040005857c30001f3c0002c19e2e73c0003c20000c1df0d0000e21f080007c60000b10f840006c3553be0c,
    0x0d08f810003e18000c037c08001f0c000b873e40000e833c8be18000f820003e080009857c20001419e0b0003c25e10f820003e08000f86000443bc16000741be05f040005023e0c000f0d0000440f1a0003867c2c0007830c8be18000f9d,
    0x6013e04000f860004e70000f860007c70000f027c30000904f810002e097020009cc00039300003c42e0a7300003413e04000f86000283bc160007412e25f0c000ccf8003e38000580e47e7380003c60000f0c78c000124b02fe0c,
    0x273c0002c09638000f840003e10000f9e0003e1010339e0003e08000f820000a0df120007ce800190cf829cf0001f040003c90000f24000600e68df040007c20003a1d70d0003e1df080007858000d081873c5800022de0b,
    0x0904f810001209f020007c50001f140007c78000702f063c78000904f810000204f1a0006843e18001b0df0580014133983c70001f0e0007c38003c180004813e1cf180003c28001f1e0005c53e14000f8c000183050ef850001834f1fe0c,
    0x3009f020007c30000f042810003e18001e0b0003e1a7380007c28001f0e0007c28001b21e0c0001c0612af870001a09f020007c280003207910000809f0cf850003e1c000f0e0001e1cf1c0007c58000906f877c28002727f0e,
    0x1112f810003009f020003c70001e06b890007c3800070198ece7000078f0001209f020003c28001f1e0002c53e14000f870003e1c000f8f0004e55f0e0007c38003e1c0006438c067380002ca9e2c00058a7c28003e39f0e,
    0x1e047380003c78000a06f810001e14000f8f0001629f0a0007c10001f040007c48001f3a0001423e25f040007c10001406f870003e3c000f813c11e3c000f890003e74000381784be08000f1f3c58000714f85000782fc1af8f,
    0x1f080003c10a0400139c0003e10001f1c0003c10f0739c0003e14000f870003e1000170d7060001d0e6857c20000d04f810003e1400079f0003e04d0b99f0003e1c000f0e0001e1cf1c000f8f8000c06f877428000f3bf0e,
    0x3c1be04000f850002c19f020007c28000f3e0007c09a1733e0007c10001f040007c480014167920000a2dc12f820003e08000f850000a3fe1a000344be15f040007c38001e1c0003c39e38001f1f0001411f0f99f000202cf25f0e,
    0x0c09f020005c3ae04000a875c08000f0800038ef8300003887c20000f1a0009ce0001906f8a0007c34000a019ce1e3400078f0000e0df0a000f868000d0258f3c68000706f850003e3c0003851ce1e3c000491f0a0000b10f84000102df1ff0d,
    0x09813c6800040278d00002067380003c20000e1be0b0000e21f080007c10001f04000482e680000f900003e059047900003e08000f870003e780008813c6be1c000f870003e40000b815c3ae0800108be500000710f840003a7972160c,
    0x1f08000601be040007900003e10000f900003e21f080007c10001f040007c20002417e0c0002405f103820003e080007861418001e1a00004e9e340007861418001f200007833e08001d0ce45800130670c7c40000b3bf0d,
    0x3e2000139c0001e3c000f880003e3c000f881c0ce70000f820003e080007840002e43c180007c13e10000f820001e18d0a000f8e0000d06f829ce0000306f870003e3c0006917c11e3c00160bf098001710f840007033e38e8f,
    0x0f88000060df020000c1be04000f880004c37c160009cb3e200000837c08000106f810001e10000b90f060000f10f840001e080002837c30001f3a0006433e080001837c38001f3a00018ebe08001613b058000f18f840005435f3be0b,
    0x3e200003097c08000f1a0007c40003e1a0007c4020cf1a0007c20000506d810003e10000f900001e116027900001e08000f84000482e7280006433e080003063c18003e1a0003814e7400060b9ca8001b1270b7c20003a1af9d,
    0x1f080003c10a0400139c0003e10001e0b000040df0878b0002e097020005c12e04000f840007035f1e0006c23e1c0006827c0800070a783000263fc180006c1be08f260001c29e0c000f0e0000474f1c000f858000116c837c38003639f0e,
    0x1e085020003c10a04000f830003e0c000f1c0003e1a7380007c38000d04f810003e1c00110df060000a031957c38000d04f810003e1c000f0e0001e1cf1c0007c18000f3e000780a41b33e000f0f800120c603ccf8000e39f0e,
    0x9ce0001704b810003e0c000f83000782c000b887c1ce70000f870001a09f020007c38003e380007423a0a738000302be04000f870002e43c180007c20e0570e0007c18000a1af900003604e10f830003e2c0007857c19e2c001f0e,
    0x139c0002e097020003413e04000c067c18003e380007c34e70000b825c08000d04f810003019f06000787000023a78e0003e14000f85000283fc1800098abe1c000f85000143fc180001c13e29f0a0000c5ce300007857c38003639f0e,
    0x139c0003e1c0006057c08001f0e0007870000f0e78e0003e08000f820001e2c001e0b0003e0860739c0003e08000f870007437c180004823e1df04000ccf8000f3e0001413e0733e0007c580013067073c58003a39f0e,
    0x4e70000b825c08001f140007c50001f1e000480be28f1e0003c7000010278d0002210f24000f870001e06d843c70000504f810001e1c001f0e0004c55f0e0003c28001f1e0005c53e1400018b9c60000f0ef85000082df1ff0e] = some [] := by
  decide +kernel

-- p = 71, a1 in [6, 6]: 4960 prefixes, 100 bad tuples
theorem c71_4 : mainCheck 71 6 1
    [0x09823c58000f0478b0003e20000f880002637e160007c08000604f850000c09f0a0003c500039260001888e75f140009cb8000908f850007c5c000206143ce6272e0007c40003e2e000301bc16040f880007c4c000f89000785d131c93,
    0x3e240009839ca8001f100007c40003e460007c08000f16000681be14000f890007c2c0005837c49e2c0013960002409f0a000f858000b1f2163c58001f10000f8b0001410d859cb000142738e0002609e14f880002633e47f0b,
    0x3c08000b0cf830003e20000f88000724c0002034c43e04000c047c10001808f820003e24000a0c7c68000e12f810003c0d7040009cf0001e160000cf1e2c000f880000e3171a000141668df10000f898000304f893c9800362df0b,
    0x3c0800090a78b0001411f0a0003c50001b1ad0b0002e29f020003c10e78000b871c10000f12000e05e6780007097c0800272e0001c2ba08001f170004e6672e0003c900033240003410e64f24000f090001e04f890005c2ec2f992,
    0x07810001e2c000c027c30000f06f860007c2c0008833c5be04000f89000668c000f890007c8c0007827c08001f0a0007c28003e160004433e14f160007c28001e2c0006c2ce5800030ee4d8001f085867c28003e17f16,
    0x1f020007c0800130af830001415f060000c73e30000e097833e04000f810000611f040000c23e0800098d7c600014087917c08001e06b820003011f040002c6f24c000c836c4be040003037c100009199910003e09f073980003c78000c82081ce78001f0b,
    0x3e04000f810003e14000f850001437e2c0006c33a29f0a0007c0800060cf84000260df080007858000b069013c580027320007c50003c2a0006008e6672a0007c28001f32000cd0668c000f950002e11f147850000c3382bf0b,
    0x1f020007c08001f0a0007c28003e160006c33a29f0a0007c08000908f820003e24001f0b0002409f0278b0004e64000f890003e64000f81083ce64000f850003e64000c037c2ce64001f1e0000809f12f850001839f33f0b,
    0x7c08001f020007c28001f0a000f858002732f850003e04000f860003e18001f0b0002a0cf0cf81000180df040003c500039280007c23e28000f85000163cb18000643be19b0a000f8a0001f0af8a000604be17c94,
    0x1f020007c0800272c0003013e14001f160002424906e019cb0001f020001813e180006027c2800181af99000104970d1957c08001f080007c20000919e150003611f020007c20003e2c000742ae21f08000589ce38000d8a90abe10001f0b,
    0x1f020007c0800272c0004c1be10000f0b0002084f160007c08001c0af820003e24000c8c7cc8000d159a07c08001f0e0007c3800333c000640a61e73c0007c38003e2c0003812e1e72c000f8f000170ad879cf000323df0b,
    0x1f020007c0800272c000381be14000f0b0002084f160007c08001f0c0007c300007193900002a0cf0cf810003e10000f84000183333c0003013c21f020007c20003e2c0007c43e1000110ee4800007047867c20003a2df0b,
    0x1f020007c0800090cf850001c0df0a0002cc9e38000e837c3be04000f810001615f040003c29a0800028c7c680009207917c08001f080007c20000c18f8d0004675e08f810003e1000139c0003c08c099a000078700003823c33e10001f0b,
    0x0f810003e04000f860003e18001f0b000260d70278b0003e04000f850003e14001f0b0001421f0ab810001e30000f890003e30000e011cc4e54000f850003e30000d857419e30000f950003a11f0cf850006459719f0b,
    0x7c08001f020002c21e18000f8a0007c2c000d822c53e04000f810001209f0e000141be18001f0b0003409f0278b0001609f0e0007c5000071af8c0002811f14f810001e14001e210001e31f0a0003d08001d064847c28003e17e21,
    0x7c08001f020001c1be14000f890002633e2c000583ae25f020007c08000606f84000060df080007858000806e013c58001f040007c1000333c0004013e0673c0007c10003940000481bc0b340000f8f0001610f829cf000323df0b,
    0x0f810003e040006053c68000a06f850003c2c0004037009e2c000f810003e18000f860000e327200005419e19f020007c10001f040002c73e300008877c53e10000f820001635f180007c23e0800020ee480001f08f82000063191bf0b,
    0x7c08001f020009cb0001f12000f8b000180cf819cb0001f020007c20001f080007c68000b04f897c08001e06b820004e78000f0b0000678f160007c20001f1a0004813e1272c000f8f0001704d897c20001e1bf0b,
    0x0f810003e04000787541800030cf830001a30f1c0005c18c1df020007c08001f080007c20000c18f8d000240b340f810003c0d7040009cf000333c000641b625f020007c20000b1a78e0000e7010ef840007c7800050a9cabe10001f0b,
    0x3e04000f810003e0c000f83000123be160007c3164df060007c08000608f850001e50001c940002009f027940001e340009827c48001f1a000382ce6672e0007c18001f1a0003c1ce6e72e000f8a0001f14000706345f223c94,
    0x0f810003e04000f830003e0c0000927c6000120af037c08001f020000c23e08000f890002834f18000387ac09f020006023e08000c047c10001e160005023e04f160007c18000c1af8c0003211f04f830003c78000f839cf000362df0b,
    0x3e04000f810001215f060007c50000119c930000a14f26f8a0003e04000f035c1000273c000785800033c78b0001e34000f8a0003e340007046c53e040008837c10001f1a000741ce58f1a000f8f0001c10f829cf000393ff0b,
    0x0f810003e040005867c18001f120000481e380002037c43e04000f810001a11f060007423e0c000f0b000220d50278b0003e08000f820000a3df1a000382b625f040007c10001618f8d0003610f10f820003c78000e889cf0000c1799e,
    0x7c08001f020009cb0001f12000f8b0000106d897c08001f020003423e0c00139e0006678000790541be04000f820003e08000f8d0003a255043810003e08000f8d0003e08d073960007c780001a13c99e24001f0b,
    0x3e04000f81000320c71a0009cf0001e160000cf1e2c000f810003e20000f880003230f1c000681a621f020007c10001f040001c7be30000e867853e10000f820003835f180006843a11f04000f8f000150cf847c1000393ff0b,
    0x1e040019a3000120a7320007c40003e460004d1be040001843c9800272e0007c40003e2e0000c4240df020007c28001f0a000f918000f0af8a0003e14001f170000e6272e000a07623c0007927c48001f31f17,
    0x3c08000506f860004e58000f880007c58000a872423e04000f8a000140e72a0007c40001e46000300e68c000f850003e1400090bcc88000e1af8a7c28001f0a000f8b000190af879cb000181dc8f0003a097147850001e3461df23,
    0x1e040006067c20000c0cf840002629f080007918000f04f810000a09f060009cb0000604f870007c58000f8a7c08001a08f830000611f06000185ce40000f8a7c4be100001847c18003e2c0007c24e6672c000647f238000f880001431e17f23,
    0x1e040004837c50001f0e0007c38003e460007c43e040005037c5000272c0007c40003e2c0001c9be04000f820003e080019920000e49f120007c10003e2c000103be0a72c0007c90000724f890003c58c17992,
    0x3e04000f810003c0970c0004813e18001f230001a0570d9a30003e04000f025c30001f12000186fc2c000a837c4be040001029cb8001f12000f9180027300817c50000f0a000186fc2c0004023c5be14000313e470001c14f85000742fe4739c,
    0x7c08001f020007c28001f0a000885f24c0007857c50001f020000c33e10000f880003c8c0019a0cd180027300007c40001f30000684be217020007c28001f300006c2c65a730000d8d7238000e097c50001f31f23,
    0x7c08001f020007c28001f0a000f918001f0ab087c08001f020004813e0c00139a0001e68000703740ce680013970003e24001c930001c1df12f810003e14001f170002419e06f850003e4c000f8a000685d91bc93,
    0x7c08001f020007c28001f0a000f918000f0af8a0003e04001399000180df040007cc8001804f819cc800272e0003c48003e2e0007c0be24000f850007c5c000f056814e6400088fe470001f04f89000542cf35f17,
    0x1f020007c0800190af840003e20001f230000805f159a30003e040006027c18000f12000746e648000f8a7c48000f180007c40001f180005c12a21f020003023e0c000f8c0000a4273000070972380007927c48001d18f98,
    0x1f020007c0800140af840003e1c000a8c1ce0001f10f870003e04000e057c10001f0a4820001c31f1a0004c56685f02000181be08000f870002631f1a0004413c1df02000301be08000f0b000046cf16000a077c700003893c43e1c001f16,
    0x3e04000f810003e0c000f830000e30f1c000302be1df060007c08000908f820003e1c001f160003e0470f3960001e3400139d0003e340007027409e34000f830003e34000b067c13e0c000f9d0003009f1539d0001e39c2cf8d,
    0x1f020007c080027300007c2a20c000f980003a0f3467810003e04000a036c10000a06f820000c37e2c0002c53e25f02000242be080007853c10000a16f8c0003e24e26f81000060db040007cc0001d078a29cc0001e1c0007c3800102a78e,
    0x3e04000f810001619f060007c40001e2c0005444e58000f810001a11f060007c4000011878e0000c0df10f810003e08000f820003e34000f820c49e34000f820003c2c0005034c11e2c00038fb870000f1321e7c4000191bf0b,
    0x0f1a0003c60000b145810002811f0e0007c6000140258d3c60000304f810004e5c000a047c38001f1a0000c0964cf1a000400ce600002827c38001f180001011c0633278c0001e0c001f170001e25f06000d099e38000f860003c5d31af8c,
    0x078c0003e1c000f890003e1c000f8c000160cb12f870000611f020005019e040007860003e300004037c0be18000f820003e08001f170000611f0ef820003e08001f170000805f12f820003c4e71e0007813e18000f99,
    0x3c60000304f81000180672e0003c30001f180001813e25f0c0003c680027300000c13e14000f8c0001e3431078c0006688000d027c38001f1a0004c26688f1a0003c18001f300007c4be0c000c149c78001c0cf830002c2df32f8c,
    0x1f0c000cd18001406f810003e18001f0b0003e1920278b0004e5c0007893c08001f0c000f85800050ef869cb8001f140007c50003e2e000100be2a72e0003c2800031af990002e29f0a000987787000078f7c28003e47f0b,
    0x7c300033460007c28001f0a000f918001f0c685cd18000904f810004e58000f860003c2c0011983c58000904f810004e7800199e0001a0734739e0003e14001f160003415f073960003e78000b889cf0000f37f0b,
    0x1f0c000cd18001406f810003e18001f0b0003e1920278b0001e300004827c08001f0c000f858000d213983c58000904f810001609f0e0007c6000273078c0001e1400088d7cc8000302c877c28000c26f11000060930cf850000e30f31f0b,
    0x3e180013970001209f020007c30003e160004013e1a72e0003c60000904f810003e18001f0b0001a4273078b000381df020000413e28000f8c000200a7313970001e14001e210004e6df0a000e508002342f85000548df30f8c,
    0x3a15f020003c60001708e810001e09f080007c60000c199a30001e2c0004827c0800273c000f858001e0c19e3c58001f100007c40003e160009cc1e30000f880000a367200007c21e41f100007cf0001f08a889cf0001f19f23,
    0x1d0af810001e195020009cc8000f04f840003e64000d85cd18000904f810001209f020009cf000333c0007c09e0e73c000081be040002827c18001e1600008c1e2c000a027c18001f32000744ba167320007cf0001f04f839cf0001f19f0b,
    0x668c0005037c08000f06f810002818f06000f918001f06686cd18000a04f810001409f020003423e08001f23000241733f9a30002808f02000181be08000f0b000220420478b000160cb040001483e34000f020c49e10f020003cf00003066829cf0003e2ff0b,
    0xcd18001f0c0002c13e04000f860007c8c000b03483668c0004827c08001608f81000160b33e000f918001e059a0cd180013033950003e1800018df858001f06f815c30001304f85000123fc2a0007c0be1733e0005494e38000d037c13e18000f8c,
    0x668c0004827c08000a06f810001209f10000f9180033419a30001209f02000281be04000582ccf8000f3000064196127300007c28001f0a000146fc2c000981345be14000f8500030359400007c2140df0a000788ce38000b837c43e14000f8c,
    0x3c33a040007867408001f140007c5000041df0b000360a72ef8a0004e580019a30000609f0c000f8b0000b0f9a39cb0001f120007c48003e2c0007c48e0672c0007c48003e460003c50a6b346000c076868000f85000724fe17f16,
    0x1e19d020003c33a04000f8a0001e1400050cf8b8001714f850001e2c0013990000609f0c000f8580033419a30002e11d020009ce0003e160004424e70f160007c50001f3200094aba067320007ce0000f08f850000a43e1739c,
    0x0381cd1800130278b0003e280007850000c37e160005c53e14000f860000609f020007c30001319b0b0001206732f860003e24000f860003e60000c027c4be18000f890003e600000817c54e6000180ed0a8001714f850000e33c46f98,
    0x0f0ce810001e19d02000140ce600001837c4800041df0b000100df0c3099cc0000904f810004e640009027c30001f320007c09c367320009cb8002738000f8b8001f0cb839cb8000f14000f8b8000f1ef8a0003e70000f85000444982f39c,
    0x07867408000f0ce810003e280007850000c37e160005c53e140005027c080027320003833e08000f990001e422413990003e24000f890007c5c0008837c13e24000f890007c5c0003017454e5c000610cc70000f1ef850007c5df33390,
    0x3c33a040007867408001f140003c28000a19f170002e29f0a0003c58000a04f810001c19f04000f858000f027943c58001f120007c48003e160004413e273420007c48000518f8d0000e34f14f890003e8400078a7c28003e2df0b,
    0x0e073460003c49e040007811cb8000f0a000186fc2c000e032c5be14000f860001409f020007c3000091ff0b0001e51f04f860001409f020007c30001a19f0b0000e04f22f860001e2800060d7c6000080278c7c50000c2198e0003c19f0a00078bdc59d19f0b,
    0x3e1400078b0004e64000f850007c2c0004016c2e68c000f860003e28000f85000063df1a000580be19f0a0002c13e04000f860007c2c000f865409e2c000f8a0003e64000f011c54e64001f200003c09d0cf850002266721f0b,
    0x7c28000f16000cd18001f0a000f8580033419a30003e180005027c08001f0a0003066644000f8a6c13e18000f840003e10001f0b0002e04b0cf840003e10001e150000c56732000f0a80017082869ca8003e16f99,
    0x1f0a0007c30001f140007c28001b1a90b0002c05f0cf850001409f020009cc8001f0a0007cc8001402f859cc800272e0007c300027200003c0be18f200007c50003e2e0005409e35f14000f880001e04985cd00003841390,
    0x1f0a000281be040005037c08001f0a0006c6a42c000f0798d3e140005027c08000a04f810003e1400020ef85800334630c7c280006047810001e180013900001e2df0c0003c5000061af8c0001e11f14000f880001f04f860000c5be17390,
    0x7c28000a06f810001e0df020007c280019193900003a28736f850001409f020002813e04000f850003431f1a000381668df0a0005011e040019a10003c2c0003903c58000b065820000e3171a0003893e25f020007d08001708f897c28002321f0b,
    0x07867408000a06f81000140df020003c28000b1e58c0001e18302f850001e2c0005027c08000e0cf820007c2c0007813ca1e2c000a023c08003342000f85800252c78b000667c001c9f0001609f0f99f000727c00078a7c28003e2df0b,
    0x0f85000120df02000241be04000f85000382e720000741be1df0a0007c30000106f810003e1400060bcc88001e14f867c28001f040007c10003e2e000300be19f040007c10003e2e0007414e64000610cc70001108f867c28003e16f99,
    0x3e140000837c080027320007c28001f320007c2ba26732000041be04000f8a0003e1400020ef858001f02e0a7c28001f040007c10000419f0b0003c09f0c0007c10001f320007c23e08000610cc70001f04f860007c5df33390,
    0x1e195020003c32a04000f840003e100003909ce000180af817c20000a04f810000609f02000301be08000f16000120d50d3960000609f02000301be0800050ccc90000112f825c0e684000f840003031f1a0005c14e65f08000c474e48000f85043be10001f0b,
    0x1708e810003e14000f870003e1400038ce498000e26a817c38000a04f810000609f02000301be08000f0b0004058f160005011e04000f8500078840007011cc3e14000f870001638b180005009e4df0e0007d08001a04b877c28002a2df0b,
    0x0c13e040001827c08000b145810001409f0a000a8b2e300001012c2e68272c0003c5800272e0001413e14001f0b000281e72e78b00020067300002c23e14001f0b000320734478b0001e0c001f170001e25f0600048de638000f86000163fe2ff0b,
    0x7c30001f0a0003c60001f0a0007c6000140aa813c60000f160007c48001f0c000f858000602f897c300014047810003e14001f0b0000605b0a78b0003e24000f8c0004e60f180007d08001e04f867428003e2df0b,
    0x3e14001396000181df020007c28003e2c0003808e61f0a000241be040003047c08001f0a0001473e300007873463e14000f820003e08000f0b0001e34f160007c10001f1a000581ba08f1a0007d08000f223857c10003a2df0b,
    0x3e140005037c080027300007c28001f300003c2be280013990003e24000f850007c5c0008017c2ce64000f870003e1c000f99000320c73d3990003e1c00078e0002405f0f397000783800068e7c50003e2e78e,
    0x140ce600005037c08000a06f810001e14000d0b7c60000b14f850004e64000f890003e24001f170002e067323970003e1c000f870003e640004946c3ce64000f870007c5c000e04784be1c000e0ff070001b14f850003c31c33f17,
    0x0f02397000140df02000281be040007850000c2fe2e000481bc05f0a0002813e040005027c08001a12f820004c2f9280007813e133460003c60000306f820003e30000e81cd11e300001837c10001f180006c19624f18000487f838000f8a0003c88c1cf8c,
    0x0f85000120df020007c48001f0a000605be60000f8a7c28000106f81000020df020007c28002217c930003e29f0a0007c10001f040003cc8001d053990003e08000f170004e6272e000887f838000f8a7c28001c33f17,
    0x3215f02000cd18001f080007c20003c2a00018ace640004827c08001f100007c4000171a78c0003e0d30af880001e2c000a027c18003e16000481668cf160007c20003e160003c0a821f080007ca800070539e7c20003e44f99,
    0x33460003c1be0400078b0003e1d106000f8580003071a33c58000a04f810003e10000f8400078540003159cc8001404781000060df04000146724c000f81381c658000f840007c2c0005063c21e2c000f95000301673cf840002232e16f99,
    0x0609f020000c13e04000f830003e0c00050b7cc000052339a7c18001f0a000703be04000f850007250000b011c29e5000078d0003e14000f8d0000c0570b3990003e0c000f8d0001e0e7373970007c50000f8a0003431f1bc94,
    0x07837c0800120af810004e580007097c18003e2c0008caba2672c0002423e04000a036c0800273c000ccf0000d0739a9cf0001f040007c10001f1a000540be08f1a0007c10001e16000281a608f16000f8f0000c06f829cf0001b1bf0b,
    0x0f85000120df02000403be04000f850000c2df1a0007c53e140000837c08000608f810003e14000c0b7c68001f14f850003e08000f82000243333c0007c3161df040007c10001e2e000083360672e000c87f8380008845c2be08000f99,
    0x0e15f020007c48000f180007c48001f180001484e600005027c08001f080007c200027380003c09e2db080001811e04000f890000a37e160007c34e5df120007c20001f180007822404f18000f8e000070cb857c20000f18f98,
    0x3e28000f890003004f1a0007c48001f300003c530067300000c13e040004813c58001f1400078b800273b3970001611f020007c48001f300004914e727300003c18001b1af0b0000e19f060002c7fc380005867c18001f31f17,
    0x1f0a0007c4800100ef810003e14000f8d0001c05d12f850003e10000c8a7c08001f080007c68001902f843c68001f040007c10001a2c78e0001805f12f820003e08000f17000046672e0007c90000106f823c90003c2bf17,
    0x3e100005827c08000b04f810003e100001997c68000e033997c2000130ef81000161cb020007c20000e16f8d0000e6a732f840001e09f020009ca8003c2a0005010a15f033950002609f0a0003cc0001d073980003e54000d87ccfbe10000f8c,
    0x078d0001e3000058a2c08000f04f840003e30000a012c69e300019a20004e5c0007827c20001f1a0004c51e2cf1a000400ce600007827c40001f18000382e688f180003c18003e2e0001c33e0c000f15e47800070cf83000302fa45f17,
    0x3e20000c057c0800272c0007c40003e2c000440aa2272c0007c20001406d810003e1000048ccc88000e02a887c20001f040007c10000f1a000140ba08f1a0007c10001e16000281a608f16000f908001206f82cd08000d1bf0b,
    0x0206f81000161cb02000141be04000b855c18000f1800080c1e30000f840003e18000f84000302df320007813e19b080005011e04000f84000482f926000ccf962df080007c30003c2a000346ba1e72a0009ca8001d06f827c20003c2ef8c,
    0x01037c08000c0af810004e580001867c18003e2c0003c3ba2272c0007c20001406d810003e1000010f3c700007380877c20001f040007c10001f1a0003c7bc08f1a0007c10001f1a0007c11a0e72c0001c7dc380002842c73e08001f0b,
    0x1f060002409e5000078d0003e0c000f8d0001204f1af8a0003e1c0005813c98001f060007cc0000b18f877c18001f0a0007c28001f30000540ba1df0a0007c28001f1a0007428618f1a000407be38000f857c50003e2ef8d,
    0x1628b020009cb80010033980001e18001f170002689f0c0004c43e040005892c08000508f88000163df180009cf4e58f180003c58001904b880007c2c0004819cb9e2c0005827c40003e160009cb4660f160003084e38000f830007c5c321f0b,
    0x10033980001204f16000400ce60000783000023be160001c33e0c000f8a0001624b020007c50001f1a000680ae25f14000302be04000f8a0003e340008819cb8000b04f85000123be160003c91e50f18000b08723c000d867c18000f33f17,
    0x2c516040013970001611f020003c18003e2e0001c33e0c000b057c08000f180002813e14000f8c0003e16730000302be040002827c28003e2e0006422e2a72e0001c38e14000f8c0003e1e7300009884e380003867c18001f30f8c,
    0x1628b020009cb80010033980001e0c001f170000e19f060003c68001f120007c48001f1a000700b624b1a0003c58000c0539d0007c2c0002819cb9e2c000f890007c2c000b829cb3e2400028ee4f8000b0cf830003c36929f0b,
    0x1f060007c4800272c0007c18003e2c000200be25f060000823e040003047c08001f06000ccf0001d066819cf0001f040007c10001f1a0006c21625f040007c10001e16000282a608f160007cf0001508f895c10001f1bf0b,
    0x3e0c0013960003a15f020007c18003e2c000244b205f10b830000c11f020001823e04000f830000a387200002008c1e734f830003e08000f820003c2c0003924811e2c000f820001e340009054811e3400028eb880001c08f887c10000f1bf0b,
    0x0c0af810004e580003057c08003342000f8b0001210f01cd08001406d810000c11f020003423e0c00008c3c70001f0f1a33c98001f040007c10001e16000281a608f160007c10001f1a000302ba08f1a0007d08000b06f82cd08003929f0b,
    0x272c000501b60400078d0000a21f060007858000a06d853c58000506d810002619f020001831e0c001f160003a2550d3960003e10000f8400012333220005809e45f080003c10001f1a0001008e35f04000c079e440007847c1000362df0b,
    0x1f0a0000c43e04000f870003e14000d0b7c68000f02a877c28000608f810000c11f020007c28002416f8d0001605f14f850003e08000f820003c5c0001199cb8001f04000e059e38000f892c23e0800050fcc7000140c7937c28003c2bf17,
    0x142be040002857c080002027910003a1df0a000246fc2c0009877c0ce6000078c000380df100000c3be14000f8c0001e2d70678c0003e18000f860003e300013188ca9e300007820000237e160006c23e0800010ff870001b08f820003c34f1cf8c,
    0x7c48001206f870001e2c000f890007c2c00091f7c49e340013970002619f020007c48003e2e0006c08649f120007c20001f08000f8b800040ee844c0ce64000f840007c2c001115101be10f1a0006073274000f820003c5db1b30b,
    0x1e2c0003891c08000202791000060df12000f858000f073993c58000612b81000380df100003c1be20001f0b0001e2971278b0003e18000f860001639f180009cebe180007840001639f18000442aa21f0800028ece38000f82000345e721f0b] = some [] := by
  decide +kernel

-- p = 71, a1 in [7, 8]: 8555 prefixes, 49 bad tuples
theorem c71_5 : mainCheck 71 7 2
    [0x07890003e28000f870003e1c00050bcc78001f020007c5000090af84000340cf2200014672440003062c9be240013950003008f220007ca8000a08f8a9ce8001f0e0007ca800013878bccfbe1c0013119c60001f10000086a62fe3af95,
    0x0f810003e0400139d0001608f100007898001f140007c08000604f850000c09f0a000245f870000f890003e0c000f830001a2f3340006820446734f810003e0c001f1d000260cf0d39d000403792e0002412e1450cf830001434f19f13,
    0x3e04000f810003e0c000f83000062fe3a0000c11e05f120007c08001208f870004e68000f130001e51f14000ccf8000b045850003e7c00099f7c48001f060007cf8001f0cf830007c68000f867c18001335f13,
    0x1e040007890001a09f0a0007c38001f3e0003c13e04000a027c5000272a0007c38001f2a0003c13e04000f840003e10000f9f000467df120007c20001f2a0005c22a1672a0008867234000f847c40003e3af95,
    0x3e04000f810000a09f0a0007c3800031878d0003c1df120007c08001f0c0007c30003e280005832e04f280003013e140002827c20000f3e0003c53e24000f860007c500001820c59e50000917cc60001306f875430003e28f9f,
    0x1f020007c0800060478b0000a09f0800058a3e2c0007046c4be04000f810003e28000a027c28000b1a78c000140df14f810003e280002857c20000a1798f0003e25f020002c2be1000058b3c60002732a857c50000f400007c3800021c7a0,
    0x7c08001f020007c28001f0a0007cf8001f120007c08001f140007c40003e3a0000c3be21f020007c20001f080007cf800272ae087c20001f08000f8e8000a06f857c20002219c8d0004a5df0af840002a56a27f1d,
    0x7c08001f020005c13e14000f880003e7c00119f7c48001f020003013e14000f870003e7c000e017c4800272a0007c38001f2a0001c13e0672a0003c20001f2a0009cabe1000118c3c90002738f840006475d16f95,
    0x3e04000f810003e10000f840000630f1a000440cc55f120007c08000c04f850001a09f0a0003cf8000f14f890000c09f060007c40000c17c910003a0df10f810003e1000058c2c5800170c78b7c2000122f98c0004e5c10af840000e34416f9f,
    0x1f020007c08001f140002423e0c001f140001a2df14f810003e04000f890001611f04000385fc7400058f7c4be04000f890001e3800138e0004e61f020001c1be08001f14000060f340f8a0007c38000f870005c7a23b38e,
    0x0f810003e04000f8a0003e20000f1d0002e2273a0007c08001f120007c40000f2a0000412e0672a0007c18001f06000248663c0001037c33e04000f830000634f180007c33e0c00140de46000160ef867c18000e3af95,
    0x0f810003e040009827c18001f100007ca800273b3950003e040009827c18001f0e0007ca800170e7019ce8000f140007c3800331e000780be28000785000062cf1a0007053e14000f8f000120960ef85000247521798f,
    0x2c3be04000f890003e240007860001e3000058c7c30000f260003c58001e04b870003e2c0002813c99e2c000f830003e0c001f130002e04714f830003e0c000f8b0000205f0678b0007c30000f837c30001e28f8b,
    0x1e50000f8a0003e2800078c0001e30000b852c51e30000f890003e240006037c10003e280002481e4df120007c48000f0e000185fc4c0007897c38000606f820000c2f920000200be29f12000f860000f1cf8700004387187a0,
    0x9ce8001b069810003e20000f880007c740007893c44e740005027c08001f080007c200039220002424e74f220005011e040003037c10000f160000899e2c000f84000584cf1a000780b821f08000f888001206f087c20002e3cf8b,
    0x0f8a0003e24000f890001e18001f1d0001e25f0c0003c58001f140001423e20000f8b0002205f1478b0003e240006023c60001f160000423e24f160003c18003e260000c08629f060001c6be30000e067c18003e3cf8b,
    0x3e18000e087c08001f060007c1800231c78c000300570cf830001409f020007c48001f0c0008879e300001017c4be18000a023c08000f082820001e2c0001133c58001f060007898e38000782784be0c000b117c60001904b863c1800131ef8b,
    0x0f8a0003a11f020007c50000f0a000a083e2c00010b680be14000f860003e28000f8600078700007837034e7000199f0003e180007960001e35f0d3960001e09f080007cf8001f120007cb000232cf850003a2ec38796,
    0x3a11f020003c50001906f810001e1400028b3cb0001c14f850001409f020000c13e04000a043c1000282138e0003e24000f870003e1c00058c9c7000273af8a0003e1c00048bf090001a039a27c38002219e120001638b06f85000744fe3be12,
    0x3e24000f890001609f020004c23e0c001f130000605f1339d0003e14000f870003e1400030c7c58001e026877c28000b06f810003e14001f130003e28000f870001e80000b817823e1c001e200002411e0b9a0000126fe267a0,
    0x7c48001f120009ca8001404f830003e540003017c4ce74000f890003e1c000f870000c31f160004812e05f14000381be040007850007c74000e0a7c28001f0e0007ca8000f0e3819ca8003a1c98c0002a0880ef850001c3163af95,
    0x7c20001f120002c13e04000f840003e7c0008829cf3e10000f850000619f020007c20001f3e0007c2b21333e0003c50001f0a000e091e34000f857c50000304f880003c50000e0a3ca0002a1bc8c0000c19f0af84000282cf19f14,
    0x0f840003e240005827c08001f080003cf800334599f0003e14000f8a0003e1000050c3c68001f0a70d7c20001f140007c28000b1678d0003805b12f850004e70000f140001e28f280009ce0001c0cf857c20001c3ff14,
    0x0f840001609f020007c38001f08000f8f0001f10f840002a14f02000342be04000f840000e31f160007c43e1000078a0001209f0a00078a0001c147940003e1c001f1e0003e15f140000c6683c000f887c20003923f14,
    0x3ca0001608f810001e280003829ce0003e28000040ce71f14000ccf80017127810000a0df10000f8a000272b31a3ca0001f0e0007c38000f180002823e25f0e0003c2800121798f0003829f0a0007c60000f1ef85000483bc2878c,
    0x05827c08001608f810001e280019a00001e800001818d03e280013950001e4c0007843c18003e260007809e38f260007c28001f0a0007ca8001b02f870003e14001f130003e15f140007d00001340f870001e34e267a0,
    0x272a0005823e040007037c08001708b830003e5400121d7c44e54000f870001c0df020007c38001f2a0003c38e0672a0003c50001f0e0001873e2c00078f7c50000f0a0002461e34000f087c28000b1fc8d0002208732f850001e5fc38f95,
    0x07810003e240004827c30001104f8600046339400006c53225f020007c480013053960001e3c001c8f0003e200007930000a09f080007c98001e1219a3c98000504f840003e4c0001031c20668f26000f878001f0e000045f446247c8f,
    0x7c08001f020001413e100002827c20000b17e100001c05f100007c08001f140007c38001f360004813a29f020007c50001f0e0000c66260000182683be20000b027c18001e220000cd9e44000b989c58001706f047c38000f37f11,
    0x7c08001f020007c20001f08000388ce300009027c23e04000f810001619f06000343be0c0005933c580016045837c08000b0cf830001e40001e100003829b06f810003e10000f113c58000c28f837c20001f200007c3a20863c7900007c8df27e10,
    0x3e04000f810003e10000f840003e4e7180007c40001f020003c88000604f830007c44000f812c31e440003027c18001f0e0000479e2c000d823c3be04000f840007c4400088a7c21e440013a20001435f0ef840006c44f17e22,
    0x1f020007c08000f220001413e10001f110003e04b0c7910003e04000c021c98000a04f87000244f31a0007c40001f060007c1800091e78b0003c1d612f830003e0c001f110002411f0cf83000183a3160003878408f20f830001e53e23c8e,
    0x1f020007c08000b0cf830001a1df060002c99e2c000f880003e04000f8a0001614b080009066634000f047c53e04000f8a0002609f060000c5b23c0007855851e240019a10007884000b8a7c266840007a10001c39f0f9a10001e71f25e21,
    0x0f810003e040007910004e74001f110001c0473a7910003e040002827c30000304f860003c8c000606300e68c000f840003e1000188e3ce0001f100007c20002718000604be10f22000e460001506f849ce8003a4738c,
    0x7c08001f020007c20001f08000f918001f100007c08001f140009ce0000f380003c93629f020007c50001f0e000e47800030c7927c08001f080003c91e2c00078b3c53e10000f8f000320df0ed840003e4da47c8f,
    0x3e1c000f860001609f020007c30001f26000241161cf260002413e040007880003e1c000f930001e41f100007c18001f0600088666340004855c33e0c000f8300078880009018513e200007a20001809f0ef830003238717f1a,
    0x1619f020007c48001f120003c28000b2658b0003829f0a0007c40001f100006012e18001f110002005f107910003e200019a10007c44000f0148466840001039ca800152738c0003c21f140007d08000f1ef85000122cb39e21,
    0x1f100007c48001f100003c13e10000f9b0002e05d08f880000609f020007c40000f04f840003c4400078b3c88001f060007c18001f36000741be18000f83000603e7180001c0b625f06000c473e2c000f827c30000717f11,
    0x0f880003e28000f880001811f06000f918001e0939a7c40001f120007c400014087820007c8c0009015c5668c000f890001619f040003096634000f851853e240006037c10001b2538c000120df12f880003c5000010b3ca0000216794,
    0x1f120007c48000b0278c0002408f18000046ce3000068c6c53e24000f890001e1cf02000241be14000f930001c15d127930000e07346000241be14000f930003e29f120003c2000051738c0003e2000180dcc60000f18f84000625df2738c,
    0x6053e040007873c08001b12f810001e1000088d9c60001f100003c88000b04f81000240f33e000f888000b065942c88000b04f810006688001f110001a4dc027910003019f060005099e2c00139c7c49e4c000fa20001037144f84000122fe23e22,
    0x6053e040002013c88000614f810001e1000028b9c60001f100007c48001f120001416680000c101c60000914f827c48001f0e0007c38001c2278b0003209712f870003e1c000f923c58001804e897c3800091679e0001e31f08000508b64c72538c,
    0x0f84000160cb020002c19604000f840003c44f160007c40001f140007c50001f08000446ce300005924c0be10000f8a0006684001e210001a09f139a10000c08f20000105f840000d037c0be28001f210001e3cd28f840002634b39e21,
    0x03067c0800060cf810003e0c000f830007840000f880003e28000f8a0000a19f080003493238000984780be28000f850003e1400038ccc680016039a37c28001f06000305e634000d82742be0c000f900000c35d0a7900003a4b31be10,
    0x1f100007c40000f140003c21e0c000712e478001f12f8a0003e1c0005837c08001f0e0003c9800020e7930003e14000f850002e4a7180007c23e14000f85000443392e0007c2be28001a0b7c78001f0c78d7c2800131af93,
    0x1f06000142be040002857c08001f06000a074e30000d813c8be0c0002857c0800050af810003e0c00028be478000d109011cb3e0c000f820003e08000f11ccb000010ea84740be08000f820001e480001233c90001e1998b000340cf18f820000636718f92,
    0x7c18000a0cf810003e20000f8300048334320007c2bc21f060002833e04000f880003e0c000c8f4c68001e039a27c18001f040007c10001f240007c48001f040007c90001b14f883c9000111c78d0003011f06f820001a4df2598d,
    0x2c1be040002837c08001f0e0007c3800281d38c000360580af870000a0df020001423e0400199f000667c0019a1483667c000f820003e08000f920003e24000f820003e480007826c39e48000f9f0003a1c706f820005841b26f92,
    0x3e0c0002857c08000d0af810003e0c000c0fe470000e20f817c1800050af810001a15f020007c1800182278b0001c04f167830003e08000f820001e48000f890003e08000b113c58000c0a2012c8be08000a0ef058000f1a78b7c10000f28f92] = some [] := by
  decide +kernel

-- p = 71, a1 in [9, 10]: 6930 prefixes, 58 bad tuples
theorem c71_6 : mainCheck 71 9 2
    [0x1f020007c08001f0c0007c30000a1f98c0003e19a102810003e04000d027c18001a04f830007c3d11a0007c380027300006813e0c000f980003e25414f810003e18000f980004e5cc0d398000402f9180003c94e79f0c0009879858d3198c,
    0x1f020007c08001f0c0007c30003a2f38b0003e19a102810003e040019a00002809f0a000f878001f0e0005013e14000a027c28003e1e0003023e04f1e0007c300033180006822e1b340000e460001b0c7913c6000334798c,
    0x7c08001f02000cd00000504f840003e8000078b7c0e680000f810003409f060006813e0c00060fcc600017127857c08000d04f830001e38001e0e0001e25f0278e0002c09f060007d00001f0731acd00003e1c0007c23e0cf1c000707ce2c637e0e,
    0x1f020007c08000908f830001211f06000307e630000f870003e04000f890001611f040008c67234000686cd0be04000f89000140df040001c5f8380002825c4be040007940006650000d8a7c31e50001e140001e2df047940006631e1f994,
    0x7c08001f020007c4800110478c0007c3c000a013c4be1c000f810001808f280003429e3800018bcca0001910f870003e0c000f830007c3c0009883c4be04000f8300042373180003c1be1800098be460000f06f860001c83e1fe0e,
    0x0f810003e04000c067c2000180cf840007c5e7160002413205f100007c08000c0cf840004e58001e160003e1c000f850003e14001517cc60001a0af0a7c08001f0a000b8b8e2c000906141be29f0a0007cb00006063911ce3e14001f0f,
    0x7c30000f08a810001e115020007c3000124738b0001e04d24f860001209f020002413e04000f860006630000f823c53e18000f844408000b0af840001e80000f870001615f080008074e2c000f813851e2c001f0c000120cf0c78c0001085f4198c,
    0x090cf810001e1c000f840003e100007990004281f0e0002413e0400078800066840007a10003e05f100002c196040002827c18001f400001cd3e1c000f84000183a3160007c0be20001f19000240df093990004a2cf40799,
    0x0f880006680000f88000240cf160007d00001f0e0007c30001f100007c300027260002813e18f260000c13e04000f860001e640007815c36680000784000383e71600098ba005f08000f898001f04f840001848f33393,
    0x19a0000320df020002c196040009847c18001f400007c38001f120007c480006087820003e80000c863c6be24000f890001e500019940003629f027940002e0df04000a074e2c0006827c0be24000f940002a08f167940004a2cd43994,
    0x1209f020009cc0001f060007c18001f200002c83e200013970002e1cf020004c53e18001f17000164c7253970003e14000f850007c5c0007847c3be14000f830003e40000f837c40000619f0b0002e14e16f83000745d11938b,
    0x4e5c0004827c08001f140007c50003e1e000340bc2a72e0009cc0001d10f81000142df0c000f8b80010053989cb8000f0e0003c600033180003009c31f0e0003c28003e1e000343be14000f8c0000e08d18f850000a47e1f98c,
    0x1e0472e0007c38001f0e0003c28003e1e0002c53e1400199f0001e240006029ce8003e3e0003c93e24000f87000120df04000f878000602f87ccf8000906f82000462fc2c0007c0be240015143c58000714f850007c5cf43f1f,
    0x782ae04000f870003e10000f840007254000e84443ce640004827c08000f100005013e0c000890f878001104b817c40001f0e0005013e0c00060e9c58001f02e837c38001f08000307462c000f817c40001f2a000581ba1273200008e2e42c1dc95,
    0x0a845c08000904f810001e20000a027c18001f2198c0002209702f880003e140001847c08001f0a000f878001f14f850001c0df020007c28003e1e0007c53e140019a10001e84000181850be20001f190003e28d193990004a2fe2ff0f,
    0x7c48001f120005c38e040007840007c7c000f097c20001f120002c196040003827c1800281dc8d0001e08b06f890001e400003827c18001f200003c19a2733e0001411e30000f900003e2000070de460001e0af840004e2de3ef90,
    0x7c48001f0e0007c38000f080008067234000e087c20001f120002c13e040003827c18003e3e0007829e2733e0007c38000704f830007c7c000c03784be1c0019a20004e88000b013063e20001ca20003c0c404f84000462fe3f3a2,
    0x7c20001f120002c13e04000f840007c7c001397042be10000f890001e20000f84000264391a0007c23e20000f830003e0c001f1f0001a18f1399f0003e0c00060e8c580013061017c4000191998b0002209f0cf830004e6ee3f38b,
    0x7c20001f120003c40001f080007884e2c000f847c40001f0a0004c33e04000f840007234000c867c2be100007037c08001f0a000f07ce2c0006827c4be140019a10001e8400068a580be20001f0d000361070b9a10007838b43c8d,
    0x1e200003897c08001812f810001e10000c0f9c58001c10f840001609f020002c13e040019a20004e88000f897c40000b04f810000e29f060008c67838000f897c09e38000d8a7c18001c1d38b0003e1c000fa20002015f06f840004e2d91b3a2,
    0x7c20001f10000cd00001f08000f878001f0e0007c40001f120007c200027160006c4b421f080007c4800272c000f878001c06f827c40000606f820003e80000f05340be24001f0b0002a09f0878b000647f82c38b,
    0x05832c08001f088810004e6000078e0007838000f870003e24000f890002e0df04000a06ce2c0006827c0be24000f890001411f04000f8f80006033957c48000306d820003e60000e027c53e24001f0e0001c15f0478e0004e2ce3fe0e,
    0x1f0e0007c3800110af810000608f16000287662c0001842c81615f0e0007c38000304f810001e30001c8c0002a2222a3073c6000272c0000c13e14000f960003a1e7380000c13e14000f960003e05d073960007c30000f86000108572dc8c,
    0x1f0e0007c3800110af81000120b340000906f2300013959cb3e1c000f870000609f020000c21e50000c0de4600015153977c380027380000c11e50001f1c0003e21e0af870001e2c00198b0003405e1078b000722c000f860005031e3998b,
    0x0f860003e1c0019a30003e18001f23000221df0d9a30003e1c000f880003e18000f9d0003c04d0ef860003e14000f850007834000a81782ce68000f850003e740008827c43e14000f8d0003218f18f850007231c47e0d,
    0x1f0c0007c40001f100007c300039180002413e21f0c0003c38000304f810003e1800090ecc58000f0c8017c38001f100003ca0003c280003c73e1c0013980004e600002857c1e68c001f0c0000209f0d398000202e631c8c,
    0x0f860003e20000f880003e18001f230001209f10f860001e1c0004827c08001f0c0003c7a62c000b813033e1c000f8800066800019a00001e39f0e0002c11628001f230001e0a730f880003c300007863c6000152dc8c,
    0x1f0e0007c38000304f810001e18001c8c0001e49f0c0007c38001f100000c11e2c00060dcc5800070278b7c38001f060007c18001f2c000180be1df060007c18001f2c0007413e0e72c000f860001f06f86000383972dc8c,
    0x7c38001f0e0000c13e0400078600030379180000c09e1df0c0007c38001f100004821e30001c936460001b1018f7c38001f060007c18003e1c000480961df060007c18003316000780b621f06000e458001f06f86000723321d98b,
    0x0f870003e1c0001827c08000304f8500048379180000c2c655f0e0007c380027380002421e2c001f1c0001e20f16f870003e0c000f8300018379180003421e3df060007c18003e380001014e59f06000d09f22c000f860006037e3998b,
    0x7c38001f0e0007c40000f18000e4600019025873c60001f0e0007c40000f28000f0a0001204f887c38001f060007c18001d1ee0d0001e0df0c0007c18003e38000384be21f06000f860000604f860004e6061fc8c,
    0x1e1c000f860003e0c000f830007c3b9180007409219f0e0002813e040003023c08000f28000f0a000111278b7c3800273a0007c30003c1a0004c12681f0c0007c18001f3a0007c0be28000f8d000021170cf830003a59f3be0d,
    0x05057c08001f0c0007c18001f06000f0a0000f18f067c18000a04f810000c08f020001c53e0800140cccc8001f0e0001811e04000f86000262c72e0007823e25f0c0007c18001e1c0006c19e38000f940000a1170cf83000462cf21f0e,
    0x1e1c0004857c08001f060007c18000c3998b0003e0df0e0007c40001f100007c5000041fc8c0003e29f0e0007c40000f0c000485f230000f887c30001f060007870000f2278e0001e50000f837c30002723f0e,
    0x320df020001423e0400078e0000c18f06000f870001f0e0001423e040002837c08000f28000f0a0001e065055031e50000f820003e0800118bf068000b0a78d7c10001f04000f870000a06d823c70001f280007c1be08f28000445b28621de14,
    0x1f0e0007c38001310f810000611f12000a06f230000a847c43e1c000f870002c21f020001821e3400118bf0680007153177c38000d10f810000609f120004c5f230000d817c43e1c000783000183b3160007420e15f06000845e65c000f860005c57935e0d,
    0x0f870003e1c0001019ce0000f0c000306f2300006811813e18000f870003e200008823c6000131fc8c0001205e10f870003e200001823c58003e1c0001c23e2170e0003c18003e1c0003c0be0c00140ce458001c0cf830007871f1ff0e,
    0x0f870003e1c0001019ce0000f0c0004c5f2300006811813e18000f870003e200001827c28003e2a0004c0bc21f0e0007c40000d0a78d000303bc1a0007446689f0e0003c18003e2a0003c0be0c00150ce458001c0cf83000662fe2bc8c,
    0x2423e040004847c08001f060007c18001317c8c0001e0df0c0003c38001f120007c48000c1bc8c0003c04312f870001e380001029cb8003e1c0007c0be1c000f830007c380003017c19e38000e0cf090001d06f860003037e1dc8c,
    0x3e1c000f870003e0c000f830003a3dc1a0000c89e3df060007c38001f100003c60003918000200be21f0e0007c40000f28000f870000708f885c38001f06000f870001e02f830007c30000f860003c39c1bc8c,
    0x1c33a04000f870003e10000f840003e580007077c40001f0a0006453e04000f850003c70000e859ce0001f0e0007c28001f1e000680bc1df0a0007c20001f1e0003c23e2000038c7c5800060cf857c20002723f1c,
    0x1f100009ce0001f10000441be10000f8f0002e21d0339c0001209f020003c38001106f840003e5800078e7c38000b14f810001e14001f1c0004e6df0a0000c13e28000f8f0003221f0e0007d08002736f850005835b2cf8f,
    0x0304f810004e70000f8a0003e28001f1c0003e0de1539c0001209f020003c38000a04f830007c3800038e7c38001d10f810001e14001f1c0004285f0a0007c50003e1c0001c73e1c000fa10001e08a28f85000442de39ca1,
    0x0c837c08001f0a000381be04000f850004e7c000f01302e67c000f890000c08f020007c48001217992000268ce24f890001e1c000f8500012333240009cd3e1c0005832c10001e1c0007039e38001f1f0001e09f0b99f000644b317f0e,
    0x3e1c000f880003e0c000f8300072327220004c53605f060007c40001f0e0005021e08000b15cc58000e02f887c380006047810001e34001e0d0003a2673a0007c1800172d98b0003e05f140007c6800130cd847c1800173be0d,
    0x3e20000f880003a1df020003c13e10001f15000300591139d0003e20000d877c08000f04f840003e74000d88240ce740001877c08001104f840007c540009827c44e54000783000183b3160002c33e0c00108bccb800070cf83000622dd3bf15,
    0x7c40001f100007c18001f06000f8a800120cd817c18001f100001811e0400078d000783400030d9ce8001f120007c48003e2a0007c08a1272a0007c18000c1f98b0003c05912f860003e34000f867c18000f20f9d,
    0x7c20000b04f810001e1c000f840003c3b3160001c43e1c00139c0001e3c000f840003e3c0007847c40001f140007c50003c28000601be2a7380007c50001f1e0003c73e1c000f940001610b067940000835f1fe14,
    0x1f080009ce000120cf810003e10001f1c0001e11f100001c33e040007870003e10000f960001e39f0e0007c28001f0a000f8e0001f14f850003e1400078f0001e39f0e00030a782c000f8a7c28003e38f8f,
    0x3e1c00139c0003e1c0003837c28001f1e0002c2821df100000c13e04000f870001e10000290e498001c10f840002808f02000182be08001f1c0003e15f0d39c0002815f040007c78001b0ce073c78002c17e130003814e04f840006233a39c93,
    0x3e1c0005037c08001f0e0001453e24000f960004e59f100000c1be04000f870001e1000030fe498001c10f840003e08000f820003e74000f86784be08000f820003e580007017c14e58001613b058001f04f840003e59f3b88b,
    0x1609f020002c13e04000f830003e0c00061ccc580017099a37c1800272a0001c2be04000c857c20001e1c0007c3800070af810003215f08000f8a8001f0b3950003e0c000c8c9cc0001b1239a7c18000117e180003218f26f830001c43317f0e,
    0x7c38001f0e0007c30000f060007077230000b867c18001f0e0009ce8001f140007ce8001f02f8a0003e24000f890003e580003015c4ce58000f860003e580003017c4be18000d143c5800170cf830003471f2de0d,
    0x2c1be040002837c08000508f810002811f060007870001f0e000141be040002847c08001408f83000602f4280007c18410e0b3960003e08000f82000242f324000245140cf24f820003e0800198bcc90001d1339d7c1000342858b0003e14d24f820001e58317f0e,
    0x160df02000141be04000b857c08000e0af830003c38000f870000a0df020001423e04000f842418000a1fc8c0003e05f0939c0003e08000f820001e780007067c14e78000f820003e3f9180006c21e21f04000f8f0001f044049cf0003241f0e,
    0x743be04000d877c0800030ef810001e0c00060ecc58000b0cf830003e2800078f0003e28000f8f0001615c1478f0004e70000f8a0001e5c000c8a140ce5c0005827c28001f1e0006c08670f1e0007cb8001b0cf830000a47e38b8f,
    0x7c40001f100007c50001f140007c78000d147883c78001f10000240ce540019a10007c38000c825c46684000787000160cf18000f870002734f870001e14000f8f0001a1df0a0007d08001342f85000163e127f0e,
    0x3e14000d037c08000f1c0007c28003e1c0007c3800272c000681be04000f850003e58000f8a7043e14000f820003e08000f960001e49e12e820003e08001f0e0001e041083093c70002e1998b0003a18712f85000242df2df0e] = some [] := by
  decide +kernel

-- p = 71, a1 in [11, 11]: 2925 prefixes, 38 bad tuples
theorem c71_7 : mainCheck 71 11 1
    [0x0f0c0003c09e30000f850003e1400130ce458001a043857c30001f0e0007c38000f22000e488000f18f860003e1c000f8a0003e50000d017c53a1c000f850003e500002027c29e50001f110002821f0a7910003e8471bc9e,
    0x09059a00001e09f0e0007c28001f0a000107fc3000078f9ccbe140008877c1800110ef830001e2c001c8b0003e180007940003411f060007ca0000e2678a10e9e50000f850003e50000182ccf9e50001f0b0002409f0a7910000c59729c8b,
    0x07860001e09f10000240be1000078b000722c0003011c5be1800078c0003e14000f850007c30000f057c30000f0e0003c0be10001f0c0004469f0e0007c28003e260003c73e1c001f0b0001e1273ce85000304fe19c8b,
    0x03047910003e1c000f870001e2c001c8b000121334078b0001e300001827c28000304f850007c30000f860003e1c0003017c18003e180000d1ce64f180009ce0003e32000480a60f340000f85800232f39c3c58001529c8b,
    0x01823c58001e12f830001207340000480be24001010e458001f0c0007c38001f0a0007c28001f42000443be173420007c38001302f830003c300011953419e30000f850003e840001817c2e68400018ef858000b0521c7c28001f43f0c,
    0x241668000078c0000609f0a0000c13e14001f0c000260673678c0000e1170e0002423e1c00078b000722c00068d38a1e2c000f830003e0c001f0c000280461b3973c60001f060006ca4e3c000f893c73e0c001f0b0001620b0678b0004e71a19c8b,
    0x1e180005823c500033400003c88003922000cd03e180008819cc00033420003411e2c000fa10004e69f0c0003c38001202f8a0003c30000f073c60000f0a000f900000f14f850007c440007917c28003627f0c,
    0x1e09f0e0003c300027320000c13e14001f0c0001e49f0c0007812e1c0003027c3800273c000e4f00007259a19cf0001f060007c18003e180007c1be18000f830007c640004027c1ce64000f9e0003a0d90b39e000722ce27c9e,
    0x3c13e1c0007860001e50000c0a7c28001f280006039e15f0c0007812e1c0003027c3800273c000e4f00007259a19cf0001f060007c180039160007c1be18000f830003e50000d827843e0c001f0b0000209d0739e000043793dc8b,
    0x1605f0e0003c30002732000180be24000f0c0003e09f0c0007812e1c000f880003e20000fa10000205e119a10003e0c000f83000083b9160007c1be18000f830007c64000a817c43e0c00100ef858001a02f897c18001e43f0c,
    0x1f0c0007c30001f080007c200027460005443e19f080007c30000702f850001605f100007860000f0c78c0001e1c0003897c2800101bc8b0000805f14f870003e10000f200001e39f0e000f918001b08b02cd18001e41f0c,
    0x3e18000f8600066800005817c40003e40000cd1e680000f860001a09f100009cc0003c300006c12e227300007c28001f0a000245f244000f867c38001f0a000f900000f1cf870003e60000f855444e60001f0c,
    0x0f870001e18000f87000060a738000f860000b18f860000a05f100007c38000f16000e458000a04d873c58001f060007c18003e180007c1be18000f830007c640003017c1ce64001f0b0003e04b0678b000043be19c8b,
    0x1f0e0003c30001f0e000600be24001f0c0000e31f0c0003c23e20000f870004e60001e180002a05b0f3980001205f0a000240be14001f0c0000e31f0c0003c18000f44000580861df060007cc0001912f83000543332fe18,
    0x05033990002409f0e0007c48001f120007860001f0c0007812e1c000c815c3800010278b0000237916000183ba0472c78b0000c09f0e0009cf000393c000340ce6e73c0003c1800071b38f0001e3df060007cf0001f12f83000045f817f0c,
    0x3c54e740008819cc0001f060007c18001e180007c30001f0e0007c38000b033970007c6400078a7c3ce64000f870001e48001e120000a29f0f39e0003e0c001f19000100570ef890003e48000f837c48003c25f0c,
    0x02819cc8000916f870003e0c000f830000e3671e0000cb3e1e02af890002c1df04000640ae1c0006817c50001429c8b0003e29f10f870003a1df040003c90003c240006c0b620f240007c18001e1ab940000209f0ef890003e48000f037c51e48001f0c,
    0x07860003c0970e000640ae1c000c017c48003e180003c93e180005817c38000902f850001205f0a000f860000718f860003e20000f8800024379160003009e41f100003c18000c1b9900003c21f060000477c2c000c897c18001f43f0c,
    0x1e180002817c40001f060007c1800011bc8b0003e0df0c0007c38001f0e0000c0be14000f0c0003c1df0c0007c3800030278b0007c4c0009045c3e684000f830007c4c0004019cd3e0c000c0b1c70001802f897c18001e43f0c,
    0x3c6000060af870003e0c000f830007c3000070d3c59e300003077c10002732000300be24001f0c0003e180007930001e10504000f898001c0b39b3c98001f06000f8980013033993c9800201df0b000320472cf830007867c27f0c,
    0x3c60001f0e0007c38001f12000f86000170af893c600011027910003a05f080002c09e44001f0c0003e18000f820003e080019970001405f0f3970003e08000f190001e0a732000f8b8000312f029cb8000f2bf19,
    0x0f097c1800090e7910004e640006017c48003e320009cb3a1e7320002843e1c000c815c38000d02f8a0003c300000837c39e30000f820003e0800108bf090000b207927c10001f04000f8c8001d10f829cc8000a2338e0000e04a133977c10003c31f0c,
    0x3c60000708b870000a09f0e000780ae24001f0c0003e18000f025c38000604f870004e78001f0c000060a73c78c0000604f260003c580039160005c51e4cf160003c1800161af940001c39f06000f858000e16f83000303383dc8b,
    0x07860001e11f100007c18001f06000246f22c000f837c30001f0e0007c38000f22000f860000716f860003e14000f850007c30000e827c39e30000f830001e88000d017c2be0c001f110003405f0af830007c338167a2,
    0x1f0c0007c300027340003c28001f340003c53e14000f860003e1c0006897c10003e320002c11e1b3400007c38000f20000cc80001002f86cd00000b065820007c64000f881c0ce64001f100001e24604f850003247e33990,
    0x1c0be10000f860003e1800199f0003e50000c017c31e500009017c40000f1a0003c28001f1a0007c4be14000f830003e0c000f940003a0d30c7940003e0c000f8d000061d70cf830003e7c00078a7c28000f1af9a,
    0x1f120005031e0c0003063c18000f0a000a06786000078a7c28000b0e5820003e10000f8400014879160003032e25f08000181be080005832c10001418fa10003e21f0e7930003e1000078d0004068f1a0002cc163c00139c7c28003c26f8d,
    0x3e10000f860003e18000f840002033916000540ba1df0c0007c28001f0e0007c20001f1a0001c3ce68000f830003e0c000f8d000101570cf830003e0c0007a20003e21f06000e510000404f83cd10000f1af9a,
    0x078d0003e240005817c38001f120007c68000d04f093c68000502f87000320570e0003c13e10000f8d0004e68f1a0001413e1c000f8900078339160002c24e6db120003c180021179970003e1800091bcc58000c0539b7c18001f34f8d,
    0x1f12000140be1c0007860003e24001e0ce458001b04f860003e140009017c40001f0a0007c68000102f897c28000502f870003e14000f8d0004e68f1a0003c18002a19c8b0003819f060003c9662c0019a27c18001f34f8d,
    0x7c30001f0a0007c18001f060009063e500004055c33e0c000f840003e18000f8400020339160006c11c19f08000503be08000f840001e340001133c68001f06000187722c0003887433e0c00058ecc58000304f047c18000b34f8d,
    0x0f850003e1c000f870003e14000b0ccc80000502f877c28001f08000180be0c000f840001e340001133c68001f040007c10003e400007c4be08000f820007c800002017c1668000100be480000b06f057c10000b34f8d,
    0x7c20001802f830003005f060007c20003e180003c23e2000078d0001e50000f840007c30000a012c69e30000f015c18000704f830003e3400060dcd08001802f8a0003e500003852c99e5000180bf080000f08f880001039e18fa1,
    0x7c400033400003c38001f10000f900000f1cf870003e18000f860003e20001f130002415f10f860003e18000881cd18003e320001c2be1b3400001c09e2c001f130003c19f0e0002ce782c000f84000344fe41c8b,
    0x1f10000cd00000f0e0007c40003e400003c73e1c000f860003e180007840007c4c000b887c20001f040007c10003e32000180be0b3400007c10003e260007833e1c000e10f058001f04f84000266be33f13,
    0x7c380005039a00003e1c0003963c88003e26000348be1cf260003c60001f0e0003c40003e180003c63e20000f820003e08001f0c0003e09f0c0007c10003e260004009e4df0c0003086638000f840005c4d129f0c,
    0x0f180000c0be1c000f830003e0c001f0c0000616630f860000c10f040007c48001f12000f860000a0e7893c60000902f87000667c0007940000e2cf280007c1800091bc8b0003a0df0c000f8f8000702d897c18003116f94,
    0x1e1c0019a00003e28000f8a0007c800009a07c380027320003c08e300005817c20003e320003c73e1c0007860001605f08000f8c800110210d7c30000f06000286fc30000e067c1800151750e0002824602f830007c80a19f19] = some [] := by
  decide +kernel

-- p = 71, a1 in [12, 12]: 2600 prefixes, 57 bad tuples
theorem c71_8 : mainCheck 71 12 1
    [0x1f0c0007c30001f140003c2800041df0b0001e3df0a0007c30000702f840003205f10000f888000e173957c3000273a000cd08003e220002843e1b3420007c50003e3a0001823e2a73a0007d08000f1ef850001c37e3bca1,
    0x1f0c0007c30001f140007c5000041df0b0000448a22b8a7c30001f0c0002c11e0c0005823c18000e17c9000014505067907c300027300002c11e0c000f980003a1a7300007c50001f300006c5162273a0005884e34000f850000c2dd31c90,
    0x1f0a0007c30000702f840003e14001f110003409f0cf850003e1800139e0003e14001f0b0003e1433c78b0003e20000f880007c2c0009016c43e18000f880003e780005015c44e78000fa10001c09f10f850000433e17ca1,
    0x7c30001f0c0001c0be10000c817c40003e22000384be18f220007c30000502f870001e1400028ef8580003049867c28000f18000cd08001f180004813e1b3420009ca8001f180001818e54f18000f0a8001342f850003c32617ca1,
    0x0f850001e4400139e0003e14001f110002821f0a7910001e180003819cb8001f0a000186fc2c000c81642be18000f830003e0c001f110003e0df0c0007c18001f3c0009cebe2800030de4a0001f0af8a000685a329f11,
    0x3e140008813c80001f140007c2800051bc900003e09f14f850001e2c0004813ca0001f0a000f858001204f853c88001f060007c18003e160007c30001f06000f8b8000e10f8a7c1800122198e0002e05f0af830002433e2ff0b,
    0x3e18000f860004e780003027c50003e160003c70678f160007c30001402f8a0001e14000a8ca8880011027927c28001f060007c18003e160002c09e20f200007c18001f3c0009cabe0c001f100000c04720f85000442f143c90,
    0x1f0c0007c30000b047830001608f06000385f2400007929cebe18000f860000a05f0e000140be1c00028ef858001c1399f7c30002730000780ae0c000f980001a0cf20f860004e540019950000c067303950007854000f850003c2de23995,
    0x480e6840009817c28001f080007c20003e3a28c0003e21f080003c30001802f830003005f060007888001f04f860003005f06000600be0c000f0b0001e1df0c0007c20003c440004809e31f100003d10001e06604cd10002e23f0b,
    0x0f860003e180004827c40001710b840007c440004027c31e44000f860001e300005872c20001f180003c8a004f180002c0be280007850002c61e160003019a19f0a000580be1c000f8c0000e6272e78c0001e84000605cd08002817ca1,
    0x3e18000f860003e10000f840002633e220003c0ae21f080007c30000c06f820004e58001e16000280570d3960001e480006037c10001f24000cd1c670f240007c20001f2400038a3e10f240007cb000031c5857824e58001f0b,
    0x3e18000f860001605f10000040be10001f0b0001404b1e78b0003e18000f870003e1c001f0b0002c0df0c78b0001605f140003c280039420008d0be14000f87000123331e0007c51c49f0e0007d08002736f85000243fe17ca1,
    0x7c30001f0c0007c50001f14000f888000802f8a7c30001f0c0007c38001f0e000f888001908f863c880009047920001e14001ca10004685f0a0007c38001f3000034a3e28f0e0007d08001e0ef85000742db31f11,
    0x3c30000902f8a0002605f060009ce0003c38000200ce65f0c0003411e2c00078c0002605f060007c60000f16f860001605f140003c280039420008d0be140003815c48001f180006c0be28f180007ce0002736f85000582cc19ca1,
    0x07860003e1400078c0003e14000f8c000120530af860001e2c000f890003e24001f0b0001e09f0c0000c23e08000f850007c2c000181cd09e2c000f890003e30000a017c49e30000f960002005f12f850003832e17e16,
    0x3c30000902f8a0004e5c00139c0007c2c0002019cbbe180005817c38001e02b830003c05706000f858000622f860001605f140003c280039420008d0be140003815c38003e2e0005c1921272e0007ce0000f14f85000142fc23e1c,
    0x07057c1800130ef850000c05f060009ce0001e16000244063cf160007043e140013970000e14706000f8b8001f0c0007c10001f04000f8e8e3400010514d3a11f040007c10003e2e00080abe0c702f820003e700006847414e70001f11,
    0x0f860003e18000f015c18001e02b83000142cf1a0003c21e49f0c0007c30002730000780ae0c000f980004e54e06f860001605f14000cd080039420001c8a01df0c000443be0c000f980004c555033980003e84000f850003e60617c90,
    0x7c30001f0c0007c50001f14000f888000712d8a7c30001f0c0002411e480019a1000728400079498bbe18000f870003e1c000f8c0004e5910eb860003e1c000f8c0001605f1478c0003e84000f850007c47c3998f,
    0x0602f890003e18000f860002a04734000f8b800273b3970000a05f0e000180be1c000785000342df180003c7be14000f860001605f06000985be30000a032c7be180005817c18003e2e0006012e1a73a0003887c3c000f8a0003c7762f98f,
    0x0602f890001608f060009cc0001604f890003e600006887c34e60000f025c30001e04b860001e28000d0b7c600008243117c50001e02b830002405f06000b05be300013953819e300009017c18001f300007c40a2e730000787e634000f850003e7be2ef98,
    0x05017c300033460007c20001f080007c60001d0ef84cd1800273c000600be0c000a027c18001f3c0007428c2e73c000600be0c000a027c18001f3c0006c196533460007c20001f180007423e20001f14cc68000f0af880000c3be46e9e,
    0x1405f0c000cd18001f080007c2000332a0003c228167320009cf0001f100007c40001f3c000280ae2273c0003c58001404f830007c2c000b03cd1ce78000f840007c2c0004815c43e10000f950002c0dd093990000c33e17995,
    0x05017c3000140c7830003e20000f88000183332a0006454e55f10000702be08000f840003e10001f110000e05f087910001e2c0005832c10003e16000185ce78000f840007c2c0009037843e10000a0ecc6800060af827c20000f26f9e,
    0xcd1800273c000140be100001817c20001f3c0003059a333460007c280027300007c28001f30000040e68e7300007c18001f060007cf000272af830003e0c001c900003e11f100003c80001f0af88000582de31c90,
    0x1302f850002818f060007c40001f100001867858000f870c1be20000e057c10001f080007c2000331e000cd19e45d08000181be080005832c10000325f11000260df04181cd18001f080007858001b0878b0007c3c000c031824e68000f9e,
    0x668c00139e0001e2c0001817c20003e160002c2668e73c0007c28000502f840003e140019950000e08f24f850003e0c000f830003e78000c017c1ce78000f830007c2c000e092c43e0c000f950002a09f073950007c2ca1b995,
    0x7c500005039a30003e0c000f83000163271c0006c49e21f060003423e080007910003e28001f110003005f147910001e2c000b845c10003e160006c11610f160007c18003e160003473e0cf16000c06e838000e017c3be0c000f9e,
    0x1f140000c13e140007860003e2800078d5c60001f12f860004e78000d017c40001f140007cf0000f1478b8cf0001802f890002809f0a0007cf0000f1ce889cf0000f060000c67c2c000e067c18001e1f98d0000810f1ef830004639e16f9e,
    0x7c5000140a5910001e18000f8a0007c5c0001842c2be1800139e0003405f100007c50001f3c0003c51c4273c0003c58001602f880007c2c0007879cf1e2c0007830007c2c000e067c1800121be0e0001e1d904f830002231f3df0b,
    0x3e18000281cd18001f060007c18000619e160000e1570cf830001a11f040007c30000f1e000cc78001c0ae063c78000f160005c22e08001f0b0000c2e73c0007c18003e16000040be0cf16000f878001604f033c78003616f9e,
    0x3e18000281cd18001f060007c18000c1938e000268d50cf830001a11f040007c30000902f840007c440009866c39e440007841410001708b820001e780009817414e78000f830003c2c0009821419e2c00188df070000f0539a3c18003c39f0b,
    0x0a073460007c28001f060007c18000b19c900004e55f060003423e0800078b0002e11704000f85800061739e0001e105040007c280027340003c21e167340007c18003e16000580b609f060007cd0001b02f857c18003a16f9e,
    0x9cf0001204f860003c05706000480be0c000f9e0002c11f1139e0003c0970c000780ae0c0009017c18001f3c000743ba0e73c0005039e18000785000663c000d8a7c28000702b870000633e16000cd11e18f22000f878001b14f850007447e16f9e,
    0x2818f060007c28001e02b830003e1400018cf0b000070d3967c28000d08f820001e2c0005832c10003e16000185ce780007910003e1400198f0003e29f0a0000c0be0c001f0b0000e1ce2278b0007c3c000f8a7c28003616f9e,
    0x7c20001f0c0007c30001f08000f918001202f867c20001f0a0009cc0001f080007cc0001f08605cd18001f0c0007c28002816f920000609f0cb850000c0e7380003c60000f0c78c0003c7c0019a2ccf8001730f8c,
    0x0f180005c09e18000b813c30000f080007c60000b10f840001e440013980000a09f140007c600018027913c60001f0e0007c38003e220007811c1cf220007c38001f30000642ba1e7300007d10001b10f84000202df19e22,
    0x3c600017027860002e04f0c0003c20001f180003429a19f08000600be0c000c017c180012039a10003e30000b03cd19e3000078b0001809f0e000f85800273c78b0002605f0e000f85800233c78b00016373260007c40001f3df0b,
    0x078c0003005f06000600be0c0007880003e3000038c7c40000f22000482be080007840003e30000f827c20000f16000140be08001f0b0004e78f16000140be08001f0b0004678f160000c73e34000e087c20001f3df0b,
    0x7c20000f220002c11628000f840007c440007823841e440003031ca80027300007c20001f300005c088755113980003e14000f850007c4400078f3c39e44000f850003e600000815853c1e730000606b2800001017c39e10000f8c,
    0x07910004e74000f8a0003e28001f110003629d0939d0001e30000c017c480033440007c600003023913c60000f0c0003c13e10000f8c0003009f0c0003c18001417f170003819f060007d10001f12f830001e3763af8c,
    0x4e740007827c40001f060007c18003e2e0007c13e1800078c0003e28000f8a0003e30000f825c54e74000a017c380033440007c600010447910003e0c001f170003e29f0c0007d10000508f8acd10003c2df11,
    0x7c30001f100007c18001f060004c646380004077843e0c000f840003e18000f840003c44000f863c8800273c0007c20001f3c000703ac21f080007c18001e160000cf1e2c00028d9c70001a02f847c18003e23f0b,
    0x7c4000273a000180be0c000f880007c74000a837c46684000f840004e78000f840007c440009037843e10000f820003e0800078d000121df08f820003e08000f0b0000678f160007c68001602f82cd08000d1bf0b,
    0x3e180002817c20001f0c0001413e10000f8c0001c4e72cf860004e60000f860000a09f080007c60001208f069cc0000f04f850001e20001c900003e11f100003c18000a1bf0b0003225f060007c80001b10f83000202df19c90,
    0x0502f840004e60000f830003e0c001c900003e11f10000180be180005817c30000502f840000a33e160007831e29f080007c28001f0a0007cc0001f0a38d9cc0001f06000a859e34000d017c2be0c000f90000260590af880007285f30194,
    0x0602f860001605f100007c50001f14000485e63c000b02c91be280013980001825f0c0002c0be20000f980002e08b293980003e1c000f870001e300009077009e30000785000242f31e0000c1163df0a000887783c00078a7c28000f30f8c,
    0x3e10000f880003005f060007c20001f3c000140ae21f080001433e080007920003e10000f920001c51f087920000c0df040007c40003c2c0001c0aa1a72c000140be08000f920003e24f067920007c580004817c24e58001f0b,
    0x3e18000f870003e18000f870004e800005855c3be1800078b0003e180002817c10003e16000144be0cf160005c2ba08000f870007c2c0003852c39e2c000f8a0007c740006087853e18000fa00001609714f870003033e173a0,
    0x7c30001402f870003e0c000f830004e38000688cd1be0c000f840003e18000f840007c44000d017c33e1000139e0003e10000f9e0001a0b240f840003e0c001f110002e09d0cf830007c380009825c19e38001f0b,
    0x7c50001802f890001e18000783000482fe220007033e0c000f870001405f0a0007c38001f300001c9be29f0e0003c60001f0e0007c6000160e7113c60000502f850003e30000802c8fbe18000f0e3068001f12f830001e4973cf8c,
    0x3e18000f860001804f1e0003c50003e2e0009cbbe28000f860001208f240000409e34001f170000a05d0d3970003e1c000f870003e30000b83683be180007850003e300003823463e1400018e7c6800190ef850004657c23f17,
    0x3e0c0001819ce000273c0007c18001e160000cf1e2c0007860000c05f100007c18003e2e0007c1be18000f820003e08000f110001c0632ef860003e08000f9e0003e11f04000f076234000f847c10003c2df0b,
    0x0f015c18001e02b830003e28000f8a0001a37a160007c19e45f14000780ae0c0006097c30003342000e508001f0678ecd08001f0e0007c38001f180003c3261cf180003c28001f180001c11a31f0a0007d08001b0ef850000832a17ca1,
    0x0f015c18001e02b830003e28000f8a000242cf1a000504ce75f140009cc0000c12f860001e05f100007cc000262aa819cc0001f0e0007c38001f18000781bc1cf180007c38001f180002c0be28f180001c75c34000f85000182cf1af8c,
    0x1f140006843e1800078c0001e14000f8c0001631b14f850001e480005037c10001f140007c90000f146913c90000a06f820000e25f040007c9000090411d3c71e480007870003e3000139e100be1c00050fcc70000f0ef85000663ee2ef8c,
    0x1804f1e000300ce5c000f870001e1400090bcc7800061e2877c28001f0c0007c30000f140007c900017026827c50001f0c0003c0be20000f92000320970c7920003e1c00078c0001e18f18000487e638000f817c28000f30f8c] = some [] := by
  decide +kernel

-- p = 71, a1 in [13, 13]: 2300 prefixes, 35 bad tuples
theorem c71_9 : mainCheck 71 13 1
    [0x7c50000304f860003e24000f89000162fc340007c28000a02f860006684000f8a0003e840006819cabe28000f840003e1000058c9c68000b0678d7c20001f080007d08000e10f097c2000031998d0003a08714f84000322df4339d,
    0x7c50000b0539a0000604f080007c50000b17e1a0003e14000f860003e18000f8a0003e70000e037854e70000f86000667c000f96000120df0d99f0001e24000f960004e59f120007cf8000f24f890000470f19c9f,
    0x09029ce0000304f860003e24000f89000162fc340007c34a75f120007812e18000f025c30000f14000345fc800009025c33e28001396000240df080007cb000170670f9cb0001f120007cb0001f124119cb000261f38c0001e51f1400024c8c2f93ef96,
    0x07850001405f0c000cd08001f140007d08000f1ef850001605f0c0009ce0001f140007ce0001714f850003e10000f8400078540005825824e54000f840003e70000601cd06684000f950000205f153950006439b39e15,
    0x07850003205f10000cd08001f140007d08001342f850003e18000f860003e2400088e9cc0001714f850003e1800139500078540004015c34e54000f890003e84000c027c4be18000f950002209d153950003e2cb43e15,
    0x0702f890001405f0c000280be18000a811ca8000117e15000100550d39d9ca8001204f860004e7000078a0003e70000f850000619f080009cc80039320001c08e36732000241be10000f9c0004e5f342000f8c80002033997c50001f38fa1,
    0x1e140005017c300033420007c50001f420003c7be140007067c10001f120007c48000c2198e0001e3df0a000301be0800139900072640007885c14e64000f890003e840006017c4e684001f19000121df093990003e84119c99,
    0x0f0a000280be180005017c30001f140000c6785400078f7c28000e0cf820003e24000f890000639f160003c53e140006037c10001806f820001431f160007c31e41f040007c4800273a0005409e27342000f0e8001304f8a7c48001938fa1,
    0x1e140001833c880033420005408e54000fa10001e3df0a0007c30001f0c0003c50000c2198e0003c19f0a0007c20001f080003459e300001817c43e18000f840003e840001817c43e1800100d9c60001e10f8a000302df38fa1,
    0x3443e1c000f860003e18000f89000162f93e0005819a25f0c0004409e500019a10001e28000fa10003e14000f860001e3c001e0f0002a05f0d3990003e2400079c000360950d39c0007c3c00078f7c50001f42f9c,
    0x0f0a0007c30001f0c0007c50001f380005c53e140008813ca00033420007c50001f420003c53e14000f86000667c000f960002209f0d3960001e24000f960003e19f120007cf8001f06f890000e8611af9c,
    0x1f140007c30001f0c0007c4800091799e000302a63cf890001608f100002c11e20000f8a0002c4271a0007c28001f060007c18003c2a0009cf3e0c000f830004e60000188cd0be0c000f950002405f14f89000627e731e15,
    0x03817c4800180ef83000181df06000384be0c00130df0a8001f0a0007c30001f0c0003c50000b1998e0003c08302f8a0003e18000f880007c400005823c43e18000f880007c40000c017c41e4000038cf070001f10f8a0004c36731f10,
    0x0702f890002409f0c0009ce0001302f890003e700009824c30a627380007812e18000f025c30000b067870001a2fe400002873e0d512f870001610f0c0003c78003c1e0003c31644f1e000780ae1c000f9c0003e1910739c0007c3c000f8a0003c73e41e0f,
    0x072739c0000a0df0c000141be1800078a0003080f180007c28000e0cf820003e24000f890003e84000e839cebe24001396000120df040007cb000272a78f9cb0001f120007cb0000b12f869cb000143f38c0000805612f8a0005441d16f96,
    0x280be18000f8a0000619f080007c500039320000c13e2a7320007812e180001867c2000272a000f0a8000d04f849ca800140e7860003e28001110f078001f0a000580be1c0007a100018333420007ca800050399f7c50002724fa1,
    0x1405f0c0003c280033420009ca8003c2a0004d0be140007067c10000c06f820004e64001c990001e217053990003e1c000f87000182f31c0001c3281df0a0007c38001f420005411e39f0e0007ca80006023999ca8003e41c99,
    0x1f0a0007c28001b02f870001e2800058b7c88001f0af8a0003e1400139b0004e78001f1b000321df0b39b0001e180001813c78001017e0f000240b340f860001e0c001f1b0003819f06000f8f0001f14f830005c6c71999e,
    0x3e14000f850003e0c000f83000162df220009cf3e0c000f850002805f0e0003ca00039280005811e44f280003c30000e02f880007c40000f827c30001f06000f880001f04f860007c50000f8a0007c41323c94,
    0x7c28001f0a000700be24000f8a0000a33c1e000040ae29f0a0007c2800170e78b0003e2800138d7c58001a059a07c28001202f89000160673c0006c8be2c0003843c7be140007830000e31f160007c3000381f38c0001021f14f830003e2dc41e15,
    0x121f3400003c28001f060007c18003c340007c1be140008813ca0000f0c0003c50000519c940003e09f0c0007c40001f100008877854000f827c28001f060007880001f06f860003e68000f827c50003c35f10,
    0x1f0c0003c28001f0c000480be0c00068ccc70000f14f850000a25f040007c30000f280007c58001106d863ca00033420002423e08000fa10001e29f0a0003c0be08000f8b0003805f0c78b0007c500019a2ccf8001829c9f,
    0x2c11e0c000f8a0003c057060007c5000071738d000360cf1af8a0003c0970c000780ae0c0013950007854000f815c3ce540019a10003e28000fa10000208d0399f7c5000110ef830003e84000f047c3e684000f950004a6170f395000683cb43e15,
    0x140c7830002611f0c000780ae0c0013950007854000f850001c19f040003c80000b065820007c40000d899cb9e40000f870003e1c00060bcc70000b1420e3433e1c000f870007c40000f873471e40000f950001851f0f395000223ae21e1a,
    0x07850002e04f220003409e44001395000785400018184abe14000f8a0003e20000f880007c40000f887c28001f040007c10000b2258c0003e09f0c0007c10003e200003c13e18000f95000060d710f820006266a21e15,
    0x1f0a0007c28001f060007c18001f2c000140ba0e72c0007c20000f220007c20001f22000188ce6c0007860003e10000f960003e11f0c0007c18001f220007c13e18000c0ce510000e04f047c18000f23f1b,
    0x7c28001f0a0007c18001f06000445e6780006087c2be0c000f840001e44000f840003e440005812c29e440007860003e1000068c9c90001e0af860003e0c000f910003e0df0c0006464e60000e813823e0c001f1b,
    0x480be0c0007850003e1c000f870003e580000967c28001f080007c30001f080003086638000b023433e10000f860003e10000f960000e1080cf850003e1c0007910000428f220006467288000281783be10001f1b,
    0x0f850003e14000f830003e0c00018d7c5800080ed857c18001f08000440ce54000f840003c6c0007859cd8000f220007c20001f220003013c15f080007c18001f220007c3000011fe150001e09a08f83000327d017f1b,
    0x08833c88000502f850000a05f0a0003c2000201ef8b0000e21f08000301be080007900001605f12000f8800033439a00003e1c000f870004a35f16000704e289f0e0007c38003e200007c3241cf2000050616780003887c20001f23f20,
    0x3e2000139c0003e1c0007840003e2c0007817c20001f0c0007c30001f10000f8800001047887c30001f0c000600be28001f10000240b3400007c38001f16000642b818f16000046784c0007887c2000271bf20,
    0x1f080007c28001f0a0007c20000d17e1a0002005a0af880006680000f870003e10001f200003a18f16f840003e140002817c10001e2000008b9e40000f87000262fc34000640be1df0a0007cc66380013187c40000f2ff10,
    0x0605f080000c0be10000f830003e0c000f100003820f200009ce0003342000140be10000f9c000120734339c0001e140002817c20001f380003c53e14000f830003e840009a17c2800061938d000465c704f880004239717f10,
    0x3e1c0019a00003e28000f870007c800008846c53e1c00139c0001604f0a0007c38001f380001cf1e127380003c30000b02f840003e7000139c7c30000f060002c89e30000e067c1800261d38c000021c602f83000102fe40f9c,
    0x33400000c0be100005813c28000b02f840007c80000a892c8668000078b0000e0570a0002c0be10000f8b0002a0734078b0002821f0a000280be1c000f8b000041273878b0001e0c001f1b3c60001f0c0002c7fc380007897c18001f38f8b] = some [] := by
  decide +kernel

-- p = 71, a1 in [14, 16]: 5335 prefixes, 52 bad tuples
theorem c71_10 : mainCheck 71 14 3
    [0x1e14000f8a0003e10000f840007c8c00078a7c28001f140003433e0c000f89000062f32e0003c53e140007940004e70001f140000c0d71539c0003e10001f14000668b33e000f8e0000b0cf849ce0002718f9f,
    0x3e240006017c18001302f840003e24000c1e3c580008028889cf3e2400078a0001419f080007c4800261f38c0003e140009017c18001202f83000643cf160003c9be280013960004e58000701ccfce58001c960003e04f1cf89000066be1f396,
    0x7c28001f0a0007c20001f080007ca8001f14f850003e14000f880003e200019a10002209f10f850002809f060003c70003c1c0007c53e14000f840003e54000b037424e64001f0e0000a05f099a10000433343e0e,
    0x0f850003e14000f880003e200019a10001a3dc10f850003e140013990003e24001f190002419f093990004e78000f890007838000f817053e24000f880007c640003817c44e64001f0e0003808f119a1000664b343e0e,
    0x1f0a0007c28000902f830004e60001e180000806630f8a0003e1400199f0003e24000f9f0003612738f850001a05f0e0007c48000a17e0e0004c79f14000140be08000f14000042cf280007cc0000304f899cc0000f17f14,
    0x02819cc0000f0a000040be100000817c20000c1d38c0000e29f0a0007c48000f280007c48003e28000085b624f28000241be08000f890003c3f31a0001c53e140002817c10003e28000cd0667c00180dcc60001702e877c48001f3f38c,
    0x180be240003819cb8000902f830001205f06000145f838000f037c3668c0007850003e1c000f870001654f160004043e1df0a0002c0be0c0005817c18002e1f38c0003e28000f870004e800000817c3e680001e20000220672ef87000506781d3a0,
    0x0602f890002c09f120009ca8001404f830003e54000d8398c4e5400078a0003e1c000f870004683c1c0003c7be280009017c18001202f830003c3f31a0007c28001f0e0007ca80003119a07c38002e1d38b0001a05f08f870006466618f95,
    0x0e0672e0003c28000b02f830001605f06000b87ce30000f8a0003e240007067c10001f12000f0e8000c08f899ce8000908f820003e24000f1f3c58000f1ef850001e05f04000245e634000b067c1e680000f9d0001205f1339d0000633343e1d,
    0x0b027c48001302f890002405f06000cd08003342000484183734200014abe1c0009017c18001202f830003078f16000480be24318f830001e3c000f015c38003e1e0007c28000702b870007c3c000c01cd11e3c001f210003c1ce1d9a10007c3f01d9a1,
    0x0c02f830001e140009017c18001202f830006c3e7180006c53e14000f89000160cb040007c48003342000741cc55f120002423e08000f89000287e7180001c53e140013960004e580003996c3ce58001c960003c05e139a10001838f17396,
    0x040e72a0003c50001202f830002405f060008c8fc3c000f850003e240005832c10001f12000f0e8000502f899ce8000908f820003e24000f1f3c58001342f8a0000605f06000145e6340007949ca9e34000f9d0000e05d1339d0001e6b21be1d,
    0x0f0a0001c0ce5c000f870003e1c00170f9c60001b14f85000220673a0001c0e67c0009839ce8001e3e78b0000e29f0a0007c10001f04000486f8380007927c48001f04000b87ce30000703583be0800170e9c5800272cf890007c7bc27992,
    0x07850003e24000f870003e1c00038cccb8001b14f8500026067340003c78000302f840007c3c00058a7c28001f040007c10003e3c0007021a39f040007c10003e1e0007816680001e20000140df0ef820000c2de1f3a0,
    0x0f0a0007c48000602f870003e24000f1f3c58000f1ef850002205f080000c0be100001817c2000381c38c0003e28000f820003e08001f140003225b047940003e08001f140000c0df10f820001837318000181be21f04000305f45232538c,
    0x3c2800130339a0001e3c000e817c38003e1e0005438c69f0a000601ae240006017c30000c02f8600070387180007c50001f040007c1000231be0e0003e11f040007c10003e1e0007c23e0800060dcc60001f08f82000326be1f38c,
    0x7c50000f04f840003e0c000f83000142f31a0007c31a25b060003c28001f14000500be1000079a0003c25f0a000680be1c0007017c38000f3e000302e67c000f83000062fc1c000580ae29f06000f06e230000f867c18001f3ef9a,
    0x3e10000a027c18001404f830003e10001e1e3c5800273af880003e14000f850003e10001f140002e1180b3990003e140019a10007c64000c893c54e640003023c80003e280001413e28f28000f908000f08f88000142fe299a1,
    0x7c2000130af830002615f060007c20003e2878b0001e15f100009cc800190af820003e10001f190003a127320009cf0000502f820007c64000b8118ace640007900001e400002813c71e40001e100002408d02f88000784e741f19,
    0x0a017c28001402f850003e0c000f830004c33c30000781be2800199f0000a05f0a000140be08000f14000042cf28000140be140002817c10001f3e000cd0667c000f830001c2f31a00098f3e2800098e9c68001f0c6877c18000f17f14,
    0x3e2800199f0003e280005017c18001e280003c51e50000f840003e28000f840002a567180005c3ae29f080007c10001f040007cf8001202f02ccf8001f040003ca9e2c0003017c53608000398f058000e12b847c1000173ff14,
    0x0302f840003e20000f830003e0c000310f07000140d9a37c180014087820002205f0c000140be08000f140002024f28000402be08000f88000787a7180002c11e41f100007c18000f160007c18614f16000f058000e0cf047c18000b3ff14,
    0x2615f06000440e68c000b817c18000302f830003c500008093ca0001f080007c30001f08000c07665c0009017c33e10000f820003e08000a959c60000e26b847c10001f0400048ae634000d837833e08000c17f058000d02b047c10000b3ff14,
    0x0902f830000205f080003c500033400009d00000302d867c5000272a0009cd0000302f840003e54000d029cd4e540007850001e1c000f95000161df0a000280be0c000f9a0003829f0a0007d00001340f87000266972b38c,
    0x1e280005813c28001f0c0003c1800141f38c0002e19f060003ca0000502f850002205f04000f8a000263cf8a0003e24000f890007c500005817c49e50000f860003e7c000d026c4be1800058bccb0001b02f830002e6a619f14,
    0x1f140007c50000b08f850001e18001c0f9c60000f12f860003e2800139e0000a11f10000f8f0000f127857c50001602f880000e057100004869e2c000a879cd3e280005827c40003e3c000783bc0a73c0009064e2c000f83000543fe3de0e,
    0x3e28000f8a0001611f0a0003c1800381f38c0001619f060007c50001f120007c4800231898d0004e79f140003ca000090278b0007c50000f014c5667c000f890007c500003824c49e5000058d9c58000b0cf830003e7f41c78b,
    0x3e0c0004813ca0000c0278d0003e0c00060bcc68001c093997c18001a02f8700014073440007c180002187900001e46534f830001e280003815c38003e1e000388b21df140000c23e1c001f0f0003e1400090bf068001b0d39b7c18003945f0f,
    0x1f0a0007c28000602f8a0000a08f18000506e630000b899cc3e14000f850003205f0e0003009e3400060ef068001b073967c28000602f870000e05f0e000885e668000a8a1c9be140007880003c3b3180001c70e71f100004c5f230000f84000666a33f98c,
    0x3e14000f850003e20000f88000143b318000483c255710f850003e14000c037c10000f1a000f068000332e853c68002738000240e67c001f1c0003e28e04f850003e20001f1c0001809f1139c0007c34000f84000666a347e0d,
    0x3e14000f850000c04f220003c68003c1a0000ccba14f1a0007c28001f100007c40000a1d98c0000e1d710f850003e08000f820007c3a316000501ba29f040007c1000031798c0001a0d610f820007c34000f840004c4341de0d,
    0x1f0a0007c28001f100007c4000221799a0003e2a52cf850003e140002837c10001e0cf820000e633180009cb866df0a0003c980006023960003e4c000f853c98001f100007c98000a1c39d2841e4c00140df8b0001f080001859837936f93,
    0x7c28001f0a0007c18001f060006cc4e2c000b8a146be14000f85000121df040003c90003c240007c48000f1c000140be08001f0e0004a75f0b3970003e0c001f0e0002e1990638e0003e480004041413818f240008c65037e2fe12,
    0x0602f8a0001a1df0a0006438e140007840003a4e7160006c43e10000f890003e2400078c00066300003857851e30000f890003019f060000c5963c000b86641be24000c067c18001f300005c3320df12000f860000b10f840005839f2798c,
    0x1f100007c28001f0a0007c40003e380007c53e140002837c10000f260003c20001f260003c63e10000f850000a05f04000f8b8001a04d059ce0000502f820003e4c000a017c51e4c000e0bf078001710f84000422fe2ef93,
    0x1f100007c48001f120007c4000241b38b0001a1de12f88000140df0a0003c98000f080007c98000f18f840003e08000f820003e74000d067c4be08000f820003e4c0002037c11e4c000896f058001f04f84000623333ef93,
    0x2c0be20000f850003e14000f87000243b318000541be1df0a000601be08000c037c10000f0800078e0001c0939c0003e140002817c1000301b98c0003e29f0a0007c38001c1b38b0002805f14f870001e80000604cd00002e39e20,
    0x05817c280027300007c18001f06000cc60000f06f890003e100001817c50001f0800078e0000602a849ce0001d02f820003e10000f980003420f0af840003e0c00078f0003e0df120007c600012027847c18003e3998c,
    0x3e1c0002827c28000f140007c38003e1c0000c09e1df140007c48001f120007c38003e1c0003013e25f0e0007c30001f0c000f8e000160ca849ce0000f060005c9e630000b867c1800163338c000021c602f83000062f638f0e,
    0x7c38001f120007c48001f0e000f870000c04f897c38001f0a0007c28001f0e000f870001e0a5013c70001f0a0001413e10001f1c0003a1071339c0001e0c000f980003c25f06000e510002344f83000422fa38f0e,
    0x050478c000261df0a0002c3961400078800044379180007c20000704f83000667c0003813c88003e3e0007c29e5333e0001c13e0c0019a20007288000f81345e688000c067c18003e3e0003c33a1733e0007d10000f18f880001c7f32998b,
    0x0a18f18000241be140004837c28000f100004c5f230000f840003e24000f890002407340000306f230000f0acd03e24000f870003e1c001f0dcc58001d123827c38001f0e000cc5f2400007816c4be1c00048b3cf0000304f880007c7df25c90,
    0x07840000e09f060001c13e0c000788000422f9200007043e10000f850003e140002827c50003e1a0003ca3e10000f850006684001f0d0001605f0a78d0003005f140005890e38000c8a3ca3e14001f210001418904f88000422de1b9a1,
    0x0c0ef850000619f0a0007c18001f0600064df230000f8694c3e0c0007840000a05f040003c88003c220007c0a01df080009cd0000502f820003c340007887c20001f06000f8d0001312e023453e0c000f910001431f06791000622e023f0d,
    0x1f080007c20001f120002c09e20001f0d000321df10f840003e100004817c28000702b880007c34000a089cbbe10000f890001e09f100004c5f230000d017c4be10000783000246f3160002c33e0c000395e45800070cf830006453e35f0d,
    0x05872c2800030af830004e580007880007c580013167c4000190cf850000c04734000340be1800140df8d0001f080009cd8000502f820003e6c000f85346ce6c0007930001e4c000c821cd8e58001e130002809302f880001c37e2c793,
    0x1f100007c28001f0a0007c38003e340002c4161df0a0007833e080003011cb0001f10000a06fc58000f840003e140002817c10003e3e0008903e1733e0007c38000f260005c10c06734000f0980007303887c38003e35398,
    0x7c48001f100007c18001f06000f8b000030af83ccf8000f080007c30001f0c000f8f8001f04f840004e6c000f880003e6c00008118dbe10000f830007c58000f839cb0001619e0b0002609e10f830007c7e62d88c,
    0x7c40001f0a0007c28001f10000f8b0000f12b877c28000f08000140be08000f880003c7d316000ccfbe10000f850000a05f04000386f230000181582be10000c015c18003e2c000742ce6c000b0cf058000f06f827c40003c2cf9b,
    0x0f890001e09f080007c48000f0600048de62c0005867c18001f0a0007c28001f14000f868001f0a78d0003e14000f8a0007c34000a81782ce5c0009019ce0001f24000180be25f0a0007cb8001b0cf830007c6b229f0d,
    0x7c18000b027840001e34000f830007c34000b8394c1e340013960001604f080007c18003e2c000200be0e72c0007c50001f14000f8b000030260a1494e6c000f8a0007c34000f85000142f31e0003871c28820783000662fa35f0d,
    0x2405f06000480be0c000b017c3800110ef830003a4b9180007c28001f080007c20000302f830003c34000a827c09e34000f840000605f0600078d000273139a0002e29d04000445ce7000078b4c4be10000b98cc60000c053989ca8000e35f0d] = some [] := by
  decide +kernel

-- p = 71, a1 in [17, 19]: 3439 prefixes, 48 bad tuples
theorem c71_11 : mainCheck 71 17 3
    [0x07880001e04f180007c38001f0e000a06722c0007907c400017027910001a05f0c000340be18000e91d8600001027937c4000272a000340be18000f95000320432eb869ca8001f0e0007ca800170eb829ca8002c27e0b0003e24726f870007272746f95,
    0x3c2000120478c0003e1c000f870003e88000d887c2000090478d0000a05f0a000140be1400078de458000b10f840003e28000f8a00078500009817c51e50000f870003e880007874816688000f940000805f147940003e8961be14,
    0x0f080001853e0c0019a20002405f140007d10001b10f840002407340000684be08000d097c10002117ca00000e21f08000140be080002817c1000131bf0c0003a0673078e0001e1c00079e0004e65f0e000e4f0000f1cf87000168b42079e,
    0x0f080003c60000704f890000a09f0e000f860000b10f840000e04f22000cd10001302f870003e880005887c20001f060007c18003e180007c33e0c000f830003e880001827c4be18000494f058000304f897c30001f4539f,
    0x1e1000078c0003019f060006033e0c001f0c0001621f08000480e680000f870003e1c00108be500000710f840003e24000f890007c300007857c49e30000f870001e78000e83784be1c001c9e0000e05d0f39e0001437e1879e,
    0x0f080001411e300006027c38001302f8700050339160007c40000504f8a0000a05f0a000140be14000e8dd860000c04f057c20003342000600be28001f21000180cf1b9a10000c05f0a000f908000314f87cd0800121de0b0004e71f0a78b0007c85f1bc8b,
    0x0f080002c19e300008853c58000502f8300050339160007c400012039a00003e1c000f8700030359400003c63e100002817c10000f20000f08000030250d1c71e40000f870001e78000186cd0be1c000f900002c15f0e790000522cb3de10,
    0x0f080003c60003344000241be14001f0c0001621f080002c0be24000d097c10001a12f82000122cf3c0001c43e100002817c10003340000f860001c0af82cd00000f0e0007d10000f1ef870003e8000078e7c38001f23ca0,
    0x0f10000480e680000f870003e1c00048b3cf0000102b877c400017027910001a05f0c000340be18000e91e458001f080007c10001f04000f8c80016053179cc8001f04000f8c8001606f877c10001c21e0b0003618b12f870007c3172bf19,
    0x03817c380017027910002a04f220000c2be1c000e91e45800273a7933c88000f180002c0961c0004857c38003e180007c40001f040007c10003e180001c11e44f180007c10001f2338e0001804f26f86000184331c0004029604f26f860003a37e3bf0c,
    0x1f080007c20001f0c0007c30003e18000282be10f180007c200018043930001e40001e100001a04314f880002805f12000500be24001f0c0003a11f100003c1800171bc8b0001e19f060007c80000f0cf83000264fe19e10,
    0x7c20001f080007c18001f06000f080001e06f880003e10000f8a0003e28000f8d0000e19f0878d00066840003023ca0003e420003c23e20000f830003e34000603cd09a34000f900003c08f147900003e34a19e10,
    0x3e10000f840003e0c000f830007840000f880003e100019a10003005f14000f908000b0258f7c20001f0a0007c28001f1a0009ccbe10000f830003e34000e859caba0c000f900001029d0a790000202fe42f8d,
    0x7c20001f08000640ce64000c017c5000171bc8b0001e11f100007c20000e02f870001205f0e000f860001d08f880003e14000f850007c30000107782be10000f850003c84001399cd08001f21e0b0003e25f0ef85000302fc19f21,
    0x07880003029f0a000cd08001802f8a0007c840007013453e200007840000a05f04000140be0800050ce458001c10f840001e3400139c0003e340007947c20000302f830003e34000b82140e684000f9c0002e1550339c0002e35619c9c,
    0x3c4000090af870000605f060003c80003c200001418e05f100003c20000302f830000605f06000286722c000e087c20001f040007c100039400007c13e10000f820001e780003035c14e78000f900001e1dd04790000722ce3de10,
    0x1f080007c20001f140007c3800051bc8b0003a1d504f840003e100019a20003e1c001f190001a15d0ef840003e18000f860007c64000a823c33e100007830003e880007867c1800151750e000021c602f830007851f45b19,
    0x3e10000f840003e0c000f830003e54000d017c24e54000f840001e340002817c10001f1a0009ce9e34000f890003e240013920003a055093950003e0c000f8d0003e19f060007c90001f0cf83000264cf1b392,
    0x7c20001f080007c40000902f8a0007c64000c017c24e64000f840003e20000f870004e38000f877c20001f0a0007c28001f2a0005413e167320007c28001e42000080ba23342000f870000202f853c70003917f21,
    0x7c38001f100009ce0001f0e0007ce0001d119a39ce0001f10000340be18000f87000584fc160007c20000502f820000a05f04000306784c000f8a682be200013990004e640008819cbce64001c990003a09e0f3990003e7271be0b,
    0x7c38001f10000601be24000f87000782c000e884c39e2c000f880001a05f0c0007c3800221de130003e10000f820003e0800010df09800171399f7c40001f0400028666480006905c4be08001f0b0003419f0e78b000664a51be0b,
    0x7c20001f080007c18001f060007cc0001706f880003e10000f8a0003e1c000f940000819f087940003e14000f85000182e71a0003c23e20000f830003e500002837c2ce60000fa20000c05714f850003c61f2938d,
    0x0f870003e20000f8a0003e1c000f940002805f14f880001e100002817c10001f0e0001c64e4400078c7c20000502f820000a05f04000b05f84c000b887c20001f140007ca000170a78d7c50000616f8f000380a53cf870006639f29391,
    0x3e1c000f880001e50000f870003e500005082c59e500007840001205f060007c380007193910001e31f080007c10001f04000b09d82c000f827c20001f040007ca0001206f823ca00034169910000605b0ef820003e3392cf94,
    0x3e20000f880001e500003017c28001f280001c1e47cf280003c20001f0c0007c30000323e0b0003e09f08000140be080002817c10000c19e130002e21f080007c30001f280002c13e1a72e0003cb80019027869cb8001f39391,
    0x0f880003e200007940001e2c001e0b0001205f1199f0001e10000f860003e1800100e9c88001710f840003e08000f820000437c260007c13e10000f820003e50000903781667c001f0b000080cf22f82000443bc3fe0b,
    0x0f10000140be14000c017c50000602f850000e33c160004009e51f100003c20000502f820001e4c001e130003821f08000140be080002817c10001918f9c0003814e04f840003005706000106785c000f869cc9640000f93000260a73a7930001e4331de13,
    0x1e20000b895c38000302f830001e2c001e0b0004c59f100003c20000302f830001e4c001e130003821f080007c10001f040004464e74000f827c20001f040003863e40000b837c33e08001f0b0003805e05396000605bc2760b,
    0x0f880003e1c000f850003e1400180bf078001910c077c28000f08000140be080002817c10001c39e0b0002e21f08000140be08000f87000784c000b887c20001f0a00068a3e300006829ce3e14000f930001205d0e7930001c51f19e13,
    0x0f880003e1c0006017c48001f0e000305f83c000d897c43e1c0007840001e18d0a0003453e1400160bf098001710f840003e08000f820003843c160007c13e10000f82000785c0002817c14e5c0007970000a0d70ef82000582df21e17,
    0x02817c28000312f870002825f0a0000c1be1c00160bf098001102f077429e4c0007880003e28000f8a0003e50000f8a7c40001f040007c10001b20f8c0003e10000f820003e50000f867c10001416f8f0002e04f0cf820004635e29992,
    0x0f870003e2000199f0003e1c001f1f000120db1199f0001e100008817c28001f0e000f098001710f840003e08000f82000225bc160007c13e10000f820007c7c000f02483667c000f930000e0de0ef82000687fc17e13,
    0x3e1c000f880003e24000f87000244bc16000544ae21f0e0003c20000c02f860003e1c00028c7c80000f10f840001805f0c0004009e4c001613b058000f18f840001e08000f109c6800190cf820001c2fc240004c0a61df0400024b6649c21e0b,
    0x1712b870000615f0e0000c1be240003817c38002c2760b000340d33e5893c98000f100003ca0000502f870003e50000594441be20000f860003e18000d907c60001f080003c10001f280007c33e0800008df858001f14f820003c53325e0b,
    0x0f840003e10000f830003e0c000f900000c09f08b830003e10000f8a0003e1c0007a00003e133400007c40001f0e000086782c0007815c43e10000f830003e400005027c43e0c00048d7c58000704f877c18001f20fa0,
    0x32057080009cc0000f100003c18001f200003c33e0c000f8a0000a05f080007c50001f280002013e28f280007c28001f0a0007ca0000c08f859cc0001f0a0007c80001302c857c4000051de0d000021d30af83000702ce28f90,
    0x0f8a0003e1c000f850003e14000f980000c05e0ef850000a05f04000140be08000f8a0001e5000078a3ca000333e0007c38001f30000242667e7300007c28003e3e000781181733e000f108001302d877c2800251af94,
    0x0f28000280be0c0004817c40000502f890003e50000781ccf9e500004817c18000c02f860003415f060007ca0001f067853ca0000f080003c880027220007c33e100007820000237c160007023e08000f910003e28402f82000165271b391,
    0x500be240013980001e200007830003e40000f887c18001f080007c20001f0c000f0d8001b02b849cd8001f080007c3000272a000300be1272a0002c0be14000f900003e11f100007ca8001802f830002a31f31e1b,
    0x02827c20000504f840001e200007830003e400007867c18000f28000140be100007817c30001f280000c9667cf280007c28001f0a0007ca0000f0a3013ca0001f0a0007c80001302c857c40002817c8d0002208f1ef830002e7331d38d,
    0x07940004e700004817c40000f16000f05800333e7940003e180004817c40001f0c0007ca0001d06986ccf8000f080007c300027220003c33e10000782000143271a0007023e08001f0b000080cf22f820002833e3fe0b,
    0x1f06000140be100002817c20001f060007c8000232e3827c40000502f840000a05f080007c18001f200001c83e20000f8a0003e2800038cf058000f18a877c50000f0a0004464e3400078a7c28001217e0d0002c04706f85000402df21e0f,
    0x0f830003005f140007c28001f060007c80001302c857c40001f080007c20001f060007c80001f06f880003e100000823c58001f380006423a067380007c2800271a0009ccbe10001e0d0001e3cb0af83000683df2138d,
    0x7c18001802f8a0003e14000f830003e40000981642be20000f840003e10000f830003e40000f837c40001f080003c0be1800160bf098000b14f867c20001f0a0001864e340013997c20001317f130003a05d0af830004e45f2138d,
    0x7c18000502f840003e14000f830003c30c160008cc3e200002817c10000502f820003e0c0007900003820f200007c38001f0e0007d00000e2478c7c38001f0a0007d00000e04f873428001d1ce0d0003605e0af830002439618f90,
    0x0f830001405f0e0000c0be1c000f830001e40000e083c80001f080007c20001f060001c6f82c000f837c40001f040007c1000393c0007c33e0a73c0007c10001f40000300ac0b340000f8f0000d0af829cf000273af90,
    0x1f0a000cd00000b02f840003e14000f8c0001e39f0e0002c0be1000199f0003e14000f8c0000e10f2878c0003e08000f820003e800001867c16680000f820007c7c000f897c10001317e0e0000a05104f87000283df40f8c,
    0x7c20001f080007c18001f06000406fc2c000e821c53e10000f840003405f0a0003c70003c1c0007c38000f26000680be14000f930000e35f10f840003e0c000f930000605f1539a0007c380007850430c28f1c000207882de27e0e] = some [] := by
  decide +kernel

-- p = 71, a1 in [20, 35]: 3876 prefixes, 15 bad tuples
theorem c71_12 : mainCheck 71 20 16
    [0x0f870003e1c000f860003e18000b199c60001908b877c30001f0e000640ae10000f8a0007c38000d8a3c83e1c0002827c200019023960007c3800058198b3e1c000f860004431f160004c11a2df0c0004c6724c000f83000326c117f0e,
    0x1f0e0007c38001f0c0003c1800151750e000021c602f830003e1c0001817c20000f14000285f2340008813893e280013990001421f0a0007cc8000f08d079ce0001f0c0007cc8001604f849cc800121fe0d0003e29f060001460c2dd33c94,
    0x1f140002c0be10000f860001e0c000e9964680014123017c18000f0e0000c0be10000f8a0007c380001824c53e1c000f015c48000502f850007c3800038e7c38001f0c0000c5ce30000c029cabe18001a0dcc60000f0cf830007036e1d38c,
    0x1f0e0007c38001f0c0003c1800261d38c000021c602f830003e1c0002817c10001f14000585f2340001817c53e1c000f890003e2400110c7c58001308f897c38001f0c0000c63e2c000701cd03e24000b14cc60001b02f830003e2f121e1f,
    0x3e1c000f870003e180007830000643e1c0007c53e0c000f870000a05f040007c50001617c8d0000605f14f870003e24000f890003e480006819cc3e1c000f860003e48000b824d03e2400118ff06800170cf830001e3db16f92,
    0x3e0c0001817c200033400007c18001f400009cdbe2800078e0000605f080007c18003e1c000781984cf1c0007c28001f0a000f870001f0e0007c28001f400009cabe14000a0dcc60001f0af8a0003036727f0e,
    0x1f060003c380033400007c18001f400003c53e1c0002817c10000502f820003e0c000b0be46800170c7817c18000502f820001e05f040008863e2c0007917c38000f02f820003e80000f04483668000110cf068001f02f8a0003e2f61cfa0,
    0x1605f080002c0be100005017c38000f0c000e8af2340003057823e18000c815c20000504f840001825f10000a06e640000b887c21e4c00078b0000e057100007c5800160339c3c58000b04f880003e2c0003873c91e2c000b0d7cb8001f060001066873120f8b,
    0x0b02f840001605f08000280be1c000783000163fe1c0006c33e0c0002817c10001f120007c48001f240005c12681f120003c5800030278d0003e2c000a82ccf9e2c000f890003e2c0003021ce3e24000e177c68000b0cf830000a33c3ef8b,
    0x0f830003e1c000f870003e0c000fa0000181170ef860000a05f040007c48001f060007c90001f0cf830003e1c000f8a0003e800005825c53e1c000f890003e48000f82382be1c00060d3060001f0cf830001e49f4148d,
    0x3e180002827c20000f160007c30001f16000280ba1a7380001413e100002827c20001f0c000f8e0000c033957c30001f100007c4000091b9900002e0a72cf880003e20000f8b0003605b1078e0003e88000f830003a2e81bca2,
    0x3e180002827c20000f160007c30001f16000141181dd0c78e0004e540002827c20001f0c000f8a8000802f869ca8001f100007c40003e2a00088d9e41f100007c40001f160006c0b620f1c0001463e60000f830007c73a1c68b,
    0x7c18001f12000180be14000f830003e480003017c4be0c000f840003e10000f830003c540002879ca8001f040007c10001f240007c4be08000f820001e740002817c14e74001e1d0002a04f06f820002249917f15,
    0x0f160001413e10000f880001e0c000f8b0001c08316f830003e1c000f870000c09f0c0007c58000f1c78b0003e14000f850007288000901782e688000f850000e30f2c0007c4321dd0a000f910000f0cf830004431f17ca2,
    0x3e140019a00001e38000f850007c38000f870001605f080002c0be10000f85000262e718000389be11f0a0007c10001f040007c9000030cf82cd00001f04000f870000402f823c7000031bf0c0003a18712f850002c2cb2df0e] = some [] := by
  decide +kernel

theorem sorted71 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 71 / 2 → Q 71 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 35 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_9 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 17 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_10 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_11 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c71_12 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol71 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 71 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 71 ≤ s * x i % (7 * 71) ∧ s * x i % (7 * 71) ≤ 6 * 71 :=
  solve_of_sorted 71 (by norm_num) (by norm_num) sorted71

-- p = 83, a1 in [1, 5]: 53500 prefixes, 21 bad tuples
theorem c83_0 : mainCheck 83 1 5
    [0x0f830003e0c000d857c200005127920000a433240007c10001f06000cd4000190d39a0007ca00005139cd3e0c0005857c2000160c78f0000c3271e0003c74e75f060004831e48001f280000c18b0a58fcd4000211998f0004e7673478f0000e33a5138f,
    0x0f810003e040007851420000310f890000e339300007c4ac21f020007c0800170ab840004e74001c9d0006695d0339d0001a15f08000343be2400030ce4d00023345820cdbe040007860003c9671c0003c20815f0c0007ce8000f18f860007c9671dc9d,
    0x1f020007c08000a0a795000181e732000846e65400010d9cf3e0c000f810002820f0a000244be20001b248c6000063ce036053e04000f860003e1800038cf0f800273e8865c08001f0c000146e654000f840002633c2a0002c4ce65f0c000b920e36319995,
    0x3e14000f850002e0dd02000284be20000f2700066a734e0007c10001f040000c4b61800028de4c8001e0af837c10001f04000743be1800110ccca000070a7947c1000180ef860007c905180007c20001e3298c0003e18f253a30000a36933f27,
    0x0e847c08001d08f810003e24000f890000a367180005c2be11f120007423e040019a50000a21f14000f9280003039a6cd28000d0af810000a21f14000946f274000f857c26698000f890007c9400039a7c2be2400008ff060001f0c0004134c3b64b38c,
    0x3c1000050739a000180cf1e000242e6a000108ccc7800180a38f7c1000030cf830000615f060003c900039240003c23e0800139b0000a11f12000f8d8001f14d889cd8000508f880007c6c000f887c54e6c001f1200066a0f2e792000263be37c92,
    0x07820003419f160001c24e640009047c58003219c920003e04000f830003e0c000c847c50001f3e0001850e7df040007c18001408f8a0007c60000c877c1ce600013a30007c600004039d1ce60001ca30003e29b173a3000746111fc91,
    0x3c10001a0cf8b000020e7320004823e2c00190de490001f020007039e0c00139f0000a11f0a0007cf8000f06f820004e60000a047c28003e300006c3bc167300003024e84001f180000e0e13f39800072379180002c21648b2e58c0002637e31c92,
    0x745be04000f830003e0c0007860003e74000f837c30001f040007c1000070ab840003e7800139b3c7be08000f8200012127440007ce8001202e839cf0000c0af840005c6b31a000540ae0df040007888001e0c7910007863125c91,
    0x3e08000f820000c0df160001c1be2c000a11e4600032487927c10001f040006823e1c00078f000783c0000842452e08f1e0003cb8000508f880003e5c0005087c11e5c0009037c38001f2e0002c46694f2e000f878000f0878c3c78001f2fe0f,
    0x1f040007c1000050c78c00024167460005087230000f810003e080019a90001e3c001e0f0001825f059a90003e2c000f8b0003e5c0008037c11e5c000f8b0003e5c000c06cd43e2c001f0f0002e2c7193a20003231a53ca2,
    0x7c10001f04000181be2c0003837c58001421c8c0003e04000f8200066a000078f000783c000e0a7c166a00002837c28002746000e518001306f829d18001306f8b0007ca0000b07785e6a0001f0f0003c1074678f0007ca191bca3,
    0x0c41e300019a90002a25704000241be24001f290003e040004847c10000908f82000240cf1a000a06f230000587681669734e0003cb0001a06f850003e58000b85c949e5800078b0003e5800139f7c5800361bf0c000100cf18f8b0002847652f96,
    0x1f020007c0800334e0007c38003e4e0002c4361df020007c08001f040007c4000081be0f0001e2dc047810003e08000f87000285f9180003c23c09f020007c58003e4e0001902e2f34e000f87d834000303745be1c000f96,
    0x120b3a20002e257040007c58001f160009087c3c000f810000611f040000c23e0800078c0007830000b82cd31e300013a00000a0df0c000f90000223af08743ce80000f8b0007c800001847c5ce80001f0c0003a29f1678d0001c3f335e0c,
    0x0f020002c1be08000790000300df0e000f880001306b887c08000b06f82000060df040001424e7400140cf070000f22f810003e14000f850006033c1c0003413e29f0a0007c28003e200006c23e14f200003063e380009a47c53e14001f0f,
    0x3c08000b06f82000060df040000c1be28000f0f0003c04f1e0003c19e48000f880003e20001f1f000085d704f810003e14000f850003e88000c84cd3ce88000f850007c7c000c027c44e8800018ef868001f0ed887c28003c3df0f,
    0x3c08000906f8a000340df0e0000c1be28001a1fd06000080af837c08001f040007c10001a06f840006c43c180009d0be04000f820001c0df080007d10000904c849d10000506f840003e88000b037c14e8800040ef868000e2d09a7c2be10001f0f,
    0x3023e040005037c08000a06f810001615f08000b8ff8300002033c2ba073500007c10001f040002833e10001f200002010f053a00003e080002837c30003e21e0c000360c746f82000280df08000f9000007119a87c10000f1c0007c3800022be0e,
    0x6013e04000f870003e10000f840003c80000c02380ce80000f860003e24000f860002837c180005413e0df120003c10a04000f860006037c180007c1161db0c0007c20000f240003c49e48000e13f8600003067897c38003640f92,
    0x3c88001f100007c18001f060007c88000f045883c88001704b810003e1c000f870003e440006023c39e440006057c08001f1000050778300003029cfbe20000f830001c7fc1c0006c0b61df06000746fc300007087c3be0c001f21] = some [] := by
  decide +kernel

-- p = 83, a1 in [6, 15]: 58500 prefixes, 30 bad tuples
theorem c83_1 : mainCheck 83 6 10
    [0x130478c0001e08f180007c48001f120004c7fc30000f81000240cf1a000681be1400078b0006c37e180003cabe2c00139b000340df0a000f8d800072739c9cd8001f12000f8d8000d1ef8a7c48002621e160003c0860af8b0007431b39f1b,
    0x3c0800120678d0000a0df0c0003c5800361bf0c0003e2df020004811e30000f890003e24001f290001e09f020007c28001f0a0007ce0001a0878c3c28001f0a0007ce0001e04705cd480003218a00002c0d708f8b0002c39e1bf29,
    0x3e04000f810003e0c000f830001843e180004c12e29f020007c0800060ef850001e5c001c970002009f027970001819f0a0003033e14000a0ff860001016d881d1be04000f830000e3be36000143a61273af830007c5c0008827c19e5c001f0d,
    0x078d0001625f020003c600005047910007c3000050e3c69e3000139a00066a40004837c48003e1a0005c09c3cf1a000480e6a00004837c48003e340005c166a27340003c40003e18000042c6a5f10000f88a240000f840001437e34f0c,
    0x7c08001f020001813e180006027c2800071b99e000260cd1ed897c08001f020001813e1800079600078580000834809c1cf2c0007c20001f08000246fc5c000d847c08001f08000246fc5c000e855c43e10000f960002215f08796000724f941e16,
    0x684be04000f860001609f020007c30000f1a00008b1e340004827c08000308f810002209f0e00028c9e38000a82642c48a7320007c50001f0c000146725000039b7c53e18000f8a0000e3f33c0002813e25f14000f8a0640000e847c51618001f23,
    0x7c58001f16000281be040009037c20001f4a0004c23a2f34a0007c58000a06f81000240df080007d28000f1cd847c58001c0ef810001e2800050d7c60000f1ef8a000260df0e000486be300007021c6b21e7400006474e70000f850000e35e32fa5,
    0x0f890003e28000f890001e18001f1e3c60001b141917c30001f140007c48000508f880003e580004817c59e58000f8b00032097100007cb0001c0ab8a3cb0000b04f880000a3271c000745b605f120009064e38000f830007078742f96,
    0x1f020007c08001f0c0007c3000211998d0001a0d50cf810003e040002827c20000504f84000583f91c0003c89c39f020009cc8000504f840003e640006043c83e04000f860003e640001027c34e6400148cf068001f0e0004862495a44f99,
    0x7c40001f120007c40001816f8400066367380006c09e25f100007c48001f10000503be10000fa20000a257113a20003e28000f8a00018473180007450205f120007c50001f440006c09e2a744000f097230000f850005039f4539c,
    0x1f06000302be04000c057c08001f060008067880000d857c33e0c0006057c0800180af810003e0c000f22cc60001b0af867c18001f040007c10001e200003091608f200007c10000f3398c0003e2400071df060000f063877c10003c2ff10,
    0x0608f810003621f020006c43e04000786000503b9180003c9be180001827c08000304f810001e34001e0d0003e1c0007970000629f060007cb800074319e3cb8000314f830003e5c0006818cf1e5c001f0d000124871cf860006c5b929e0d,
    0x3c38001b10f810003621f020003c30002c1bc8c0001e1df0c0002413e040019a60001e50001c940001e39f0e0009cf0002746000f8f0001b1278a9cf0000504f8a0007c780004083c7e698001f140000808f14f860003231b4dca3,
    0x1419e50000d887c08001b10f810001e180018a3f068001008f817c30000904f8100066980006023c68001f4c0007c38000904f81000120cf1c000487f838000d8a3883e067300003c60003918000602e698f18000f060002740f860003299f21c8c,
    0x1f0c0003c22a04000f8b0003e18001f160003a05d16b860001209f020007c28001f0a0007d30001b10f867c28001f088810001e38001e0e0003e1c000f850007c580003815c5e698000f8e0000209f0a78e0003a9b027e0e,
    0x2433e040007863c08001f080007c20003e2c0007c23004f2c0002413e0400139f0001809f0c0007cf8001f0ca819cf8000a0af810001e38001e0e0003e1c000f840007c580003827c24e7c000f8e000360cb0878e000167f41be0e,
    0x1f0e0007c38000b065810000a09f060007c8783800021b4c31611f0e0007c38000308f810001e34001e0d0002a19f0e78d0003e14000f850003e41c1c0000809e1df0a0007c2800341e7970003e20001f0d0002e0d30a7950007272c1de0d,
    0x1e115020002413e040007960001809f0c000f8b0002738b813cb0000904f810003e111020003c70003c1c0007c1e6a0f1c0007c28001f0a000506f230000f8a8cdbe14000f850007c58000f853cb0001f1c0001c33e14f1c000306f03182de0e,
    0x3e1c000f870000e05f160000c11e44000190f868002730f8b7c38001f0e000784be0c00078c00078300004176813e1cf180009ce0000304f850003e70000e879ce0000304f850003e7000139b8cfce70001f0c0004e8673278c0004245d39e0c,
    0x3c68000506f860001205f0e0003c09e44001f0d0003e18b2878d0001205f0e000cd48000906f890007c34000f0b6809e34000c817c30000906f89000243bc340002018e6df16f890001e20001f290001e31f10000688f830000f840007ca7c1be0c,
    0x0f864428000c06f890001205f0c000340be1400078e0003e1c000f840000605f0a0007c20003a1be0c0003e18b1af840003e08000f820003e540005095c23e08000f820003e540001917811e54001f200006690a08f820002831940f8e,
    0x120b34c0003c13e1c000f850003e1400018ff860000604e097c3be140008877c1800110ef830001e44001c910003e1800139a0003411f060007cd0000244c83c54ce68000f850003e68000c877c53e14001f110001e5dc0a7910000835735c91,
    0x09059a70003e1c000f870001e44001c910003a1f34c7910001e300001827c28000304f850007c30000f860003e0c000f830007c3000031d7c19e30000f830004e700009027c1e698001f110002015f067910000237e1939c,
    0x2821e4400078c0002215f06000442be0c001f0c0003e18000f870003e1c0008813c80001f4e000342be1f34e0007c38001f12000f860000f124973c60001f120007d38000c02d89cd3800051dc900001e44d04f890001639f4ff0c,
    0x02819cc8000922f870003e0c000f830000e3671e0004c3cc72430f890002c1df04000640ae1c0006817c500007299900003e29f10f870003a1df040003c90003c240006c0b620f240007c18001e1ab940000209f0ef890003e48000f037c51e48001f0c,
    0x0f097c18000526f870004e640006017c48003e320007c4ce727320002843e1c000c815c38000d02f8a0003c300000837c39e30000f820003e0800048df090000b207927c10001f04000f8c8000b12f829cc800192538e0001a2470339d7c10003c31f0c,
    0x3e18000f860001e480009817c20001f240003c33e10f2e0007c30000b02f890004e70001e1c0002c0550d39c0001c05f10000780ae2000098cf8880002467951c8be180005813c20001f240007412405c107920003e70000f850002231f25e1c,
    0x0e1df0a000140ce74000f830003e0c0015175c60001f0c0003423e08000e817c48000902f84000063331e0007c5ce6df120002c14e780004817c20001e220003813814f220007c18003c440006c54e79f060003d10001f066829d10002729f11,
    0x0e0af830003821f0a000180be0c0003017c18001e220004141e44000e087c28000f2e0001c28e0c001f170003e18000f820003e0800060ccca800253ef847c10001f04000f8b80003087823cb800131de150002815f08f82000323063bf11,
    0x0f8a0003e14000f830003e0c0008929c70001b0ea8a7c180017127820000a05f120007c5000031b98f0003e24b18f8a0003e2c000f85000064f31e0002c09e2df0a0007c18001e46000404be0e746000d8772340003015c53e14000f98] = some [] := by
  decide +kernel

-- p = 83, a1 in [16, 41]: 23751 prefixes, 15 bad tuples
theorem c83_2 : mainCheck 83 16 26
    [0x0b047880001e3c000f015c40001202f880007c3c0007882ca9e3c0005833c38001e02b880004e880019a20003e211093a20000c05f0e000780ae1c001f0f0003e280003837c38002a4998d0003019f08f8b5c38003e440002441e062333a20004633e49f0f,
    0x09037c20001206f840001e28000f015c3800221839c0003e14000f890003e2c000f890007c3c0001823c5be24000f8b0003e24000fa50000609f16f890001e08742000f878000436f8b7c50001e39c8c0004e84738f89000526194bf0f,
    0x7c50001f140002c23e14000786000703e7180003c4be18000f8a0003e2c0002847c4000192138c0002605d16f8a0003e2c0003815c40001d2198d0002c21f16f8a0001609f10000a07f238000f872c79e2c00120c9c70001f06000846449193bc8e,
    0x0f015c40001e02b880001e280009019d10002a4998d0002405710f8a0004e680004813c78000f02f880003e68000b84387ce68000f870003e1c000f9a0003e1e34539a0003e1c000c8e9c60000f28f8a00028379180009d04e89f0e0008c69a6a24d28c,
    0x3e24000f890003e20000f88000704b9180001c5be257100007c48000a06f850003c19f04000b8972300005873c93e240007970001405f16000f8b8001f127970003e20001f170001c0d210c853cb800281bf1a0001e2cf2cf880006643947f17,
    0x1f080007c20001f060007c1800141bc8c0004e71f08f830003e100002817c10000502f820002473320000cd4ce71f08000140be080002817c10001e240004121e48000f83000123f9180007009215b04f83000063fc180005809609e0ef83000123301bf12,
    0x1f080007c20000b027890003e20000f9c0003a05610f840003e10000c017c38001f10000f900001e08603cd38001f140007c50001f38000100be2a7400007c50000d1df120003e14001f270000c59f159a70002e72345c8c,
    0x7c40001202f830001604f080007c40001f2668f0000805b1658f7c400027400002c09e10000f880007c80000e889d00001f140007c50003e400003c0be2a7400007c50003c25c8c0001e3970ef8a000186f318000400a62a336f880003e4e919f20,
    0x7c4000070af830004e68000f880007c68000d833844e680001877c48000a02f8b0003e2000140df8f0001f080007c30001f0c000286fc44000603cd3be18000f860001e5c000c865c1ce68001e170003a05f10f860001e3be34797,
    0x1f100007c48001f120007c40003e3c000300b625f10000141be180005017c58001f10000a06fc68000f840003e08000f820007c9c000383744e69c000f820001e5c0002837c14e78001e170000205f10f820001e3bc3c797,
    0x3c40000702f870003e2c000f8b0000637e180003c83e20000b813ca8000d02f860001a05f0c00074aec300000813cbbe200013990001a05f0c0007cc800160ef869cc8001f160007cc8001f163829cc800221de170003e25f0cf8b0007283950f99,
    0x03817c580017027950002a04f2a0000c2be2c000e95e4780027427973ca8000f180002c0962c0006817c50003e180007c40001f040007c10003e180001c11e54f180007c10001f2b3920001804f2ef860000649f200004029604f2ef860003a37e43f0c,
    0x7c20001f080003c40001f160009063e34000f847c40001f08000180be28000f8b0003e640008816c266a00003017c50000312f870003e640001879cebe100007850004c31f2a0003c13e14000fa80000c06740f85000648f940f99,
    0x1f060006011e34000b013c68001f060009063e34000f880004e640005813c20001f060007cc8001f12d8b7c18000b027840002c19f140007cc8001f143219cc8000f0a0009863e540007827c2800151d5130002825616f850004a3be42f99,
    0x2405f16000780ce8c0008873ca8000f0a0006cabe3400058d180be14000f840003e10000c015c1800061bf0c0003e20000f840003e2800108ef860000b159287c20001f14000a07fc30000f0a7c33e10000f10e478000602f850007291f1bf0c] = some [] := by
  decide +kernel

theorem sorted83 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 83 / 2 → Q 83 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 41 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c83_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol83 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 83 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 83 ≤ s * x i % (7 * 83) ∧ s * x i % (7 * 83) ≤ 6 * 83 :=
  solve_of_sorted 83 (by norm_num) (by norm_num) sorted83

-- p = 97, a1 in [1, 3]: 55320 prefixes, 6 bad tuples
theorem c97_0 : mainCheck 97 1 3
    [0x0f060007c20001b0cf850000a2cf2a000149e6540005991cabe0c000f8400066bc000c879cf8003e5e0004d7be0c0005867c2800160e7910000c3a7220002c8ce89f080001449e44001f2f0000c1cb0c592cd7800331d991000061cb325953c88003e5f391,
    0x1f020007c0800090b9aa000181e73a000187f2740013a27c18001f020005051e1400048b7c5000251fca20000c91c06c0c7c08000f0c0007c4000071de230003e05f0c0007c40003c5538f0003a24a2cf86000187731e0002c5ce75f10000f15625a727ca2,
    0x1d08f8100066b0000f8c0001e24001f2c00026b1f120007423e040006857c0800190f39f0004a3b93e000602360735d39f0001a15f020002c3ce7c001f2c00066bb3580007c6000051d38f0003a1df0af8c000263bc240006443c1df120009c84c39857f2c,
    0x1e08000f830000e1673a000482be3400190ee4a8001f020007c18001f080003029e58001091e4a0001c06f820003e10000f8c0007c70000d8c7c21e0c000f8c0007c700008887c24e70001ca80001e14f34f8c0007c73225c96,
    0x1e04000d853c2000040a7940001614f2a0008477250000d827c08000f060001424e900005867c68003221c950001609f020007c50001f14000f8e8001e14f830003e28001c930003e28f26000f09800150af8a9d38000f4fc93,
    0x3e04000f810004e740003057c48003e3a000604ce9273a0007c08001114f840001e5c001c970003205c047970003e18000f86000747f31c0007c33e04000f860007c740007869d44e74001f170003e1520c7970004243e3bc97] = some [] := by
  decide +kernel

-- p = 97, a1 in [4, 7]: 58829 prefixes, 13 bad tuples
theorem c97_1 : mainCheck 97 4 4
    [0x1f040007c10001f140007c50003e600007c08001f040005023e0c0006067c20003e60000541be0b3600005423e0c00079200078480005847411e480007890005853c260003cd3e24000f920002a10d0cf89000784fe61c91,
    0x3e04000f810001411f060001433e20001f300003e09f020007c08000a08f830000618f1c000f978001f04f810000e21f060001423e20001f2f0000a09f039af0001e14001215f0a0001b14f850003c3c00058a7c28003e5fc8f,
    0x3e04000f81000140b3560004c43614000f9900024333600007c08001f060007c38001f320003423e0df020007c18001f0e000a07f2380001827c3be04000f8a000684f91c0004c166a9f06000c07f838000c854d5be1c001f18,
    0x07810003e080003037c50000c06f880003c480009813c90001f04000301be14000d037c28001e220004c09e44000f860003e18001a13d07000020cf8c7c10001f0c00028a7c4c000e057c4be1800060e7d10002548f8c7c30003a25f11,
    0x7c08001f020007c30001f0c000f888001718d027c08001f02000441be1000139f0003c4800012c3c90001f0a0007c28003e220003412e067500007c28001f50000741be31d0a000f8f8000406f85cd80001f2df12,
    0x0f810003e040009847c30001308f860002c47c1c0009d14e7df020007c0800060ef880004e80001ca00002a05d053a0000241df0c000242be18001d11f070000a0cf827c08000f0600078980013067930003c400009833c80003227e10,
    0x7c08001f020009d38000308f8d0007c440007810c11e44000f810001e4c0007900007840000a817414e80000f880003e20001f110003c2de10f810001e0c001f130003e21f06000f880001710f83000744be23e0e,
    0x07897408001a12f810000c09f020003c20000a23e0f0003621f080003ca8002750000501be1c000f95000280a7511a60001e4c0001867c28003e260000c09654f260003c60003e260009d43e300001aff080000b10f840006839f2bf13,
    0x01037c0800170a7810000a0df020002c1ce80000794000200cf280007c10001f040007c20001e52e0e0000805708f820003e08000f840006842732000180b621f040007c30001e4a0007c34e9400098ee4f8000606f866c20003a4af94,
    0x7c08001f020007c28001f0a000c087c38000b8a3463e14000f810003e080013a80003c3c00078e3c78001f040007c60001f220004423e067440007c28001f220007053c0a744000f940000a08b8c9d40003c39f0f,
    0x1e25d02000684be04000f8c0001e20001f100000609f100009d10003360000242be1c000fa20002625f0f9b00001e3c000b057c38003e1e000384be04f1e0007c60003e1e000181ae30f1e000e0a664c000f840002c39e45f0f,
    0x1f0a0001833e040003067c08001f0a0003086660000a036c0ac35f0a0001821e040013a20003e14000fa20003c28c093a20001e08000b037c20001e1e0004c11e3c000b037c20000f220004c11e4400099ee49800253cf8a7c28000d23f0f,
    0x3e2c0008897c08000f1e0007c58003e1e0000c1be2cf1e0009cf800110cf810003e2c001f1f0003604330f8d0003e10000f840007c7c000e849d08001f08000f87800150ef843c88003647c930004c99f16f840003c7db2330f] = some [] := by
  decide +kernel

-- p = 97, a1 in [8, 12]: 53500 prefixes, 3 bad tuples
theorem c97_2 : mainCheck 97 8 5
    [0x3e34000f8c0003e24000f890007c90000a812c6be30000f8d0002e2cf020001c12e28001f17000262273ef8d0003e300002857c50003e2e0005c09a2df180003c30000b1d99f0003825f0c000f084e38000f830001e3fe49993,
    0x3e04000f810001e4c0002827c20003e260002c13e04f260007c0800090af840001e48001e120001c5df027920003e0c000f83000463fc360007c59a6df140007c18003e260001812e1a7380007c90001f06792000663be39e12,
    0x07890002c2df02000345be040007830007c4f31c0002c33e0c000f8a0003e280005827c28001f3c0009cf3e24000f8a0002c11f0a0007ca0000504b8a9d4000140ef850003e500008827c51e50000e1ff078001b0cf830003651f3d98f] = some [] := by
  decide +kernel

-- p = 97, a1 in [13, 22]: 58500 prefixes, 18 bad tuples
theorem c97_3 : mainCheck 97 13 10
    [0x7c38001f0e0003cb0001f1a000f870000b04f87cd60001f0e0000c23e04000f8d000726c000e867c69e6c000f830003e0c001f0e0003e05f100007c18003e2c0003c13e20001f1b0000209f16f8300004b2e1dc9b,
    0x1615f080002833e100007950001605f080003c70001f0e0007c58001f1a0007c58000b1fe280001205f18f8d0003e08000f820003e70000709585be08000f820003e540007037411e5400058ff138001d0b3a87c10001c2af8e,
    0x7c30001f0c0007c28001f0a000f8c8001c0cd8a7c28001f0c000281be0800139e0007c64000f019d29e640007870003e30000fa70003e35f0e0007c28001f4e0003cd3e1c001f1e0000629f053a50001839f5dd19,
    0x07860003e300003817c50000f0a0005097240000b863c28001f180000c43e0c00078b0000a3b92c0007c5be180007990001608f060007cc8001414f0c3cc8000b047830003e640002968d21e64000f11cc70001716f850007271d33c90,
    0x7c28001f0c0003cc8001f0a0007cc8000418f853cc8001f0c0009cf0001f0a000f8f0001f0898ccd70001f060007c18002225e110003e0df160007c18001f320003021e21f060007d70001f06f8b0005c79f33890,
    0x0926f850003a2df0a0007c18001f06000e08e63c000a859901c2df12000682be080007980001604b0a000f8c0001f0ad0a3cc0001d10f820001604b0a0001c778740004887c28e0a73a0007c18001e240003c19e48000e9dcc70001f0af890004c3b821f12,
    0x1f180009d28001f060007c18001f4a0007c30001f160007c60001f16000889663c000d017c63e2c0006017c68001f160007d28000a02d82cd58001f060001c7663c000f827463e0c001c0ef078001e04d857c18003920fab,
    0x3e100007980001a04f360007c20003e300007c21e600008819d20000f260007c20001f2600024326bcf260007c28001f0a000f8c0000e28f853cc0001f0a0007c98000f2a7853c98003e2198e0002004f10f85000328be30f93,
    0x04817c20001f0c0007c18001f06000789263c000c816c63e0c0003043c10000e1af820001e1c000f1e0000c1e73c0007c30001f120007498e380007047c4be18000f83000584b9200000c0ae19f06000d071e5c000f097c38003c2ff1e,
    0x1f14000280be1800078c0001e14000b127c98000f06f850004e780005037c10001f14000f8f0000314f829d28000a06f820001e05f12000f8f0000f0c1130c7ce78000787000124271c0007c63e1c000a0fe47000170e7850003e97c3d38e,
    0x3e18000f860003e28000f8a000284791e0007819c2970c0007c30000602f880001e40001e100001e69d0c7900004e740005823c40001f3a0002013e1a73a0007c50001f3a0007454e88001f100003609b14790000243b34be10,
    0x1f140003c28001302f830003e28001f100001e0c902f850000a11f040009d30001f140007d30000d0f39f9d30001708b820002e11704000f880002748f8500066a8000fa60002e0e3553a60001ea8000b8370566a8001f15,
    0x3e180005823c40001f0c000480be0c001f2b0000e10f2ef860002409f160007c30000f28000e4a0001204f06cd58001e02b880001e28001e0f0003e140009827c68003e4a0009d0be0674a0007c7800061ef8a000789791dc94,
    0x0f2c000cd58001f1a0007c68001f2c0007c58001f080001c0be14000f840003e580007042c29e580005816c28001f08000f958001f0e28fcd58000f040000c8f83c000d837c1000182238f000260511af820001843e56f96,
    0x1f0a0007c28001e02f840001e38001e0e0002e10f30f850003e140002827c58000504f8b0007c500005177c29e50000f830003e0c001f140003e28000f8300026427220009cfbe1c001f0e0001804d06f87000543fe29e0e,
    0x0b047880001e50000f015c40001202f880003c3c000a882c81e3c0005833c38002752000780ae1c000fa90003e32752000180be1c000f015c38003e280003c39660f280003c0be20000fa9000121dd0311e9d4800321cfa70003e05f191a06440001f53f0f,
    0x0502f850002805f0a000641be140013a80001e90000a879d20001f100003cc8001f10000f8c8000806f883cc8001f040007c10001021f0f000180de10f820003e08001f190004e74f2af820007ca0000f840001a42c1cfa4,
    0x2605f080004c0be10000f830003e0c00048ff8c00013107987c18000f0a0000c0be280005813c20001e1c0004c29e38000c017c38000b027840003c4c0009853c98001f06000247fc600007872c43e0c000f1c4c80000f10f097c18003a27f0e] = some [] := by
  decide +kernel

-- p = 97, a1 in [23, 48]: 23751 prefixes, 4 bad tuples
theorem c97_4 : mainCheck 97 23 26
    [0x0906f89000140df120006419e640008813cd800123398f0002e0cc2af899ce8000906f89000060df120003c60003c200004c19615f180007c10001f0400088af8500008875009e65f0c0007c1000383338e0004e75f0c000f880001f04f8c000643cf4fe10,
    0x07840002221f060004443e0c000787000503f91c0005c39e100008887c10001110f820001e2c001c960001e05f080009cf8000502f820007c7c000f8c5c14e7c0002817c10003e3e0005440c8e73e000f8b0001f16f870001239547c96,
    0x3e10000f840003e0c000f830003a3f322000280ba29f080007c20000502f820001e38001e0e0000e89f0878e0004e780002817c10001f3c0000c0be2e74a0007c18001f3c0007c68e55f06000f870000348e833c70001f3de0e,
    0x0a09f080001413e1000078b0001e0c000191f070001716f830001e680003017c28000f02f860007c680007848529e680003017c28000f02f860007c680007812c99e680007880000c3e7200007c5be2000140ee4800017107830003e8bc35390] = some [] := by
  decide +kernel

theorem sorted97 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 97 / 2 → Q 97 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 48 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 23 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c97_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol97 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 97 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 97 ≤ s * x i % (7 * 97) ∧ s * x i % (7 * 97) ≤ 6 * 97 :=
  solve_of_sorted 97 (by norm_num) (by norm_num) sorted97

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H4 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol19, LR7.sol61, LR7.sol71, LR7.sol83, LR7.sol97]
