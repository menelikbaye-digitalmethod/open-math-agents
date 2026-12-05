import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {37, 41, 53, 73, 107}

Step H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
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

-- p = 37, a1 in [1, 1]: 1140 prefixes, 0 bad tuples
theorem c37_0 : mainCheck 37 1 1
    [] = some [] := by
  decide +kernel

-- p = 37, a1 in [2, 2]: 969 prefixes, 91 bad tuples
theorem c37_1 : mainCheck 37 2 1
    [0x0e29f04000541ce380006023c40000508788000062b3100007c08000308f8200066480009839c60003e240001c12610d0d992000060df040005819e1c0003069c38001c059101869e1c0009033c40003e240002411620715992000421b30e000081ce3e71c788000462ae25387,
    0x2322f820002a0e71c0003011e200002843c4000050f9880003e040004847c10000306f82000340df0a0000c366280003859c5c440f140000c1be080005839c5800070dc8b000320d320b029c70000c06f850000e1b3140005c2be0b320000c837220000303182ce2cf10000045ce1b115988,
    0x0714f82000221271c0003011e200002843c4000050f9880003e04000b833c10000306f820000615f060000c366240007865c1a648f120000c1be080009057c1800020de0e000380b1205839c70000b067880000e1b310000781080e71e7880002618f1e0007c1ce3cf10000843ce1bc1d988,
    0x038a7c1000160af820001808f100001421e20000287cc40001f020004c1be08000e835410000308f830000a1b916000301be0a3199910003a0d5040009c70003c1c0007c1e64671c000242be0c001087cc40001804b853c1e644000f8e0000c1150b38e0005847917e0e,
    0x0709cc9000150738e0003c0f3240001428e38001307f070001f020007c10001f04000681be10000186cc5000032278a7c10001f04000681be10000386f070001f099917c10000f10000cc40000f0418a3c400039100003849e28f10000043ca19315988,
    0x3c0800090af82000060df040004c1ce30001186e46000090538d7c08000a06f82000140df04000282be10000988e458000f04f810000c0df040005419e1c0002861c38003320a829c68000906f840003c480006824c26648000886cc38001f0938d9c6000270df12,
    0x3c08000308f820006648000d849c68003e240004c93e04000b833c10000306f820000615f06000c8466240003082c4be04000a837c10002718000e46000020e7869c6000060af830007c48000f027c1e648001f0c0003e0c70d38c0000a1be25c8c,
    0x3c08000308f820006648000c839c68003e240004c93e04000e053c1000190ab820001411f0a00084466280003083c2be040001837c10002718000e460001d047879c60000906f850007c480018903c56648001f0c0003e1470f38c000461fe2598a,
    0x0f020001c34e30001992000260e718000f890001324f810003e08000f8200016167160000c4662400008a7013e04000f820004e34001c8d0000c19f0538d000220cf12000f890001208f82cc90001f1a0004c18a2461738d000441be25c8d,
    0x07810003a155040000c1be08000d037c2800030d98a000100f320f81000140df04000cc90000a0ef840007c480007827c08000606f820004e2c001c8b0000e1a32138b0000a0df08000f890001b0af82cc90003e160007c20228f0f38b0004423e25c8b,
    0x3c08000a08f8200066480005057c20003e240003c13e04000b833c10000306f820000615f060000c36624000686284be040003037c1000050738b000481b916000581e041f0538f0000c11f06000f890001f0530fcc9000130de090004e3a716789000622be25c8c,
    0x3c08000a08f8200066480005057c20003e240003c13e040009837c10001d06a820001e185060008c478380009053c53e04000a837c10002716000e45800231b9919c58000b085830007c48000f043016648001f0b000300e71d38b0002427e25c8b,
    0x1e040003839c58003324000144ce2c001f120002649f020007c10001f040001429e20001086cc400010067887c08001f040007c2000060fc8b000080e320d047c10001f08000f890001a08e02cc9000310dc880000e2651cf84000461fe2598a,
    0x3c08000908f820001215f040003c21e28001087cc50003324f810000611f040002c23e08000e053c4800030d9890001a18a12f810003e0c000f830000e1b9180000c23e09f060007c1800070d989000180b324f83000221bc120008861e25f06000084344670f989,
    0x0f020006c2be0c0008857c1800030af83000384a30c0003c29c19f020007c10001f040002824e38001307f070001220e027c08001f040002c23e0c001286e460000b0af837c10000f12000cc48000806f823c48003c120007c2160cf12000cc5323210f989,
    0x1e040007867c10000306f82000160e7160001c3722c00058a945be040005047c10000906f820004e38001e0e0001e09f020007c28001f0a000c88662400138c888462df0a0007c28002e212860006648406f027c28001f1c000081ce2c310f850004e1ee21e0e,
    0x0f020002423e080005057c1000060838b000481f9160002013e15f020005c19e080001837c1000070ef830004c1fc1c0009c7a00df02000541be080009847c18002013386000040d10538b3c30000c08f830000a1e70c000601b609320786000421f30c0007c2be0e718000388c21fc1d386,
    0x1e040009859c58000c06f85000160e7160001c3722c000585541be04000f820003e0800138e00078380005076013e04000f820000e0df0a000f880000d0af82cc80000506f850007c400004867c16640000f8e0001a24f0f38e000461e421e0e,
    0x07810004a3170a000301be14000e837c2800070de0e0001615506f810003e08000f820001a0e71a000143f23400138c7c08001f040009c580039160003833a0a7160002c1ce3c001f101430001a0a7867c10003e160003c1ce36716000445481991bc8b,
    0x1e040002837c28000c06f850004e38001e0e000140e31cf810003e08000f820000e0cf1000014366200004061c43e04000f820003e10000b129c30000e14f047c10001f080008436620000f851c7be08000f8e0003e1010b38e000784a70fe0e,
    0x3c08000908f820001215f040003421e1c00100a9c380004167877c08000308f820001611f040006428e38000106f07000140938f7c08001f060007c1800070dc8c0000611f04f830003e0c00110a9c3800070cf827c180021119870004e2cf0ef83000722f91b387,
    0x0f020005c19e080001837c1000070ef83000041bc1c0001042e09f020007029e080006857c10000b0e5850004223c1c0003c28c21f02000081be0800138c0007230000f821c1ce3000138f000783c0009047c1ce3c001f0c000241671f38c0004a1fc1fc8c,
    0x07810003615f06000482be0c0009057c1800260fe0e0004e3d006f810003e08000f820001415f08000843e6200000887823e04000f820002411f06000804ce180007034c23e080006047c1800260e386000280e71ef82000241f30c0007c18e2a718000607f039111386,
    0x0f02000242e6400006833c3800271c000f0700010067877c0800140af84000180df08000681be10000286cc40000110f047c08000f04000242be10001b108c3000090b9907c10000a0af84000262230e0003c23e08000f8e0003e1070738e0004e1f113e0e,
    0x3c08001d0738b000260e71e0002c1ce2c000287e458002718f810002815f08000301be10000d037c2000050d9880000221e08f810001e080004857c2000220dc8b000060e616f820000c19f080001c3e6200007847c10001e179860002e0df0938b0005237117988,
    0x1f020007c0800180af830004e30001c8c0000e0df0338c0003e04000f820001a29f080001894e1c000b047c13e04000f820002411f06000cc4c6200002835c13e040007860004e180004857c11e180019860004830a0e7860004427918386,
    0x7c08001f020002c1e64800138d0007234000b837c0ce34000f810003210f0c0004819e180001079c300015085867c08000f04000242be10001088e458001f02f82000320df080000c3ce18000183cc93e08000f8d0001e2671938d0004e19919c8d,
    0x3e04000f8100066480004839c70003e24000782ce39f020007c08001f040000c1be14001306f07000170530e7c08001f040005c1ce2c000307e458000b0cf827c08000f08000f890001f04f840007c2f30c000641ca39f08000c44422670df12,
    0x7c08001f02000cc8800130af840007c44000e814816644000f810000c10f040009c600039180007c11c19f020007c18001f060001837234000382741be04000f830007c440005856813e0c001f0c0001815d0738c0007847211c8c,
    0x0f810003e040007039c7800050738b0000e1f916000741981df020007c08001f040007c20000e251870002a09a08f810003e08000a057c180010113860000a0d704f810003e1000160f9c30000606b847c1000220f9860001e16716f840004c1f817386,
    0x7c08001f020001c29e1c000a831c380013133870000e34b0ef810003e04000f840003e10000e128c30001406d847c08000f04000141ce38001b108c30001f02f820003e10001f100c30003320f82000061b30e000602ce2df08000044ce1a817387,
    0x1f020007c0800130b38f0004e2c001c8b0002a0df0338b0003e04000f840003e10000e128c30001406d847c08000f04000641ce34001386a468001f02f820003e10000207f07800061ec047c10003e16000181be127160008c3402260fc8b,
    0x3e04000f810001e11f04000143ce30000386e46000211ea84cc8be04000f810003a14f040009c6800391a000700e64671a0002c23e080003041c6000070dc8c0002a1460d38c7c08000f060003884e1c0002047c13e0c000f8d0001e19f060009c3042b819c8d,
    0x1f020007c08001f060007c18003212c8c0000637022a833c08001f020007c1000090af84000061f314000083ae09f020007c10000b08786000202270c0004023e09f020007c180023113860002611e06f82000241f30c0001c3041221af83000662b91b386,
    0x7c08001f02000502be0c00138d0007234000f81183ce34000f810002011f060004823e0c001086cc50000f0b9917c08000f04000242be10001106e458001f02f820000611f060001c3e6280000853c53e08000f8d0000e39f0938d000461f315c8d,
    0x7c08001f020003019e240007057c1800210f9890002a0f320f810003e040003047c18001208f83000202270c000782bc11f020003c1000090af840007c4270e0007c0be080008047c18002213386000101cf0cf82000221f30c0002c3960cf12000b08662a70f989,
    0x7c08001f02000241e6440005837c2800060fc8c000122671ef810003e040002837c20001d0af84000061b3140005029e29f020003c10000b0cf840006c4230c0007c0be08000e037c2000070d98a0002010f14f82000461bc14000081bc10f0a78a0007c4331398a,
    0x3e04000f81000180cf12000301ce2c001087cc4800071c7897c08001f020004c1e6400004857c20003621186000200f3239907c08000f06f840001215f08000883722c0005889c63011f020004819e24000287cc48001f040004c37824000e037c2063a316000b880e1e30d989,
    0x3c080033240000c1be080009033c40003e240004c93e040001837c10000306f82000180df0a0008c52620000c023c2be040005823c30001606f850007c48000f85846e6480002837c2800050f3860002810f04f85cc8000140fc860003e14714788000422de25988,
    0x0f020000c1be080001837c1000120678800042273100000c31621f02000281be080005037c10000b0678800022273100003c13e040003037c10000906f840003c480006824c266480007870004e1c000f821c79e1c001e07000042271e787000041be25387,
    0x078100066480005847c100005087880007c480009927c08001d06a820003a0d504000081ce38000889cc4000040af037c08001406f820000a11f06000f890001306f82cc90000508f830000c1e70c000041ca3e71a786000281f90c000142c638d107870006c4a311387,
    0x3c080033240007019e1c0009033c40003e240004c93e04000f820003e080001833c400031139880001e21f020007c100011067890007c480009047c166480001839c6800060d3870003a1471af82000702790c0006c1cc3cb10787000384bc1f989,
    0x0f02000442be0c0009057c18000b067880000e1b3100007c20815f020007c10001f040003439e2000090acc40000f10f810003e080007890006624000a037c11e2400138f000783c0004035c14e3c001f090001a1a71e7890004619c1f989,
    0x0f810003e040002837c10000506f8500042193120003853e15f020007c08000606f820001e0cf0e0004c44e1c000d023c53e04000f840003e10001908cc4800180ae847c08001f08000645ce1c000f859473e10001006f038000506d851833e10001f12,
    0x3e04000f81000220df08000141be10000f120002a15b099920003e04000f82000181a71a0009c372340006861043c09f020007c10000f12000cc48001304b013c48001906f840000e1f91a0002c3161df04000f848000d0b38f3c48003e24989,
    0x1f020007c080006087820001415f080007890000d04984cc90001f02000501be080005057c180022133860000e35f04f810002a0df040002c2160c001988e45800140538b7c08000a08f83000061e70c0000410e2cf0e586000281f90c000741a610216787000422c30df12,
    0x3e04000f81000280df08000241be10000f120003e0d2099920003e04000f820000c0c712000b8866200007857813e04000f820000e0d708000788322c000709cc83e040007870004e1c000c037c11e1c001e070004a3cf12787000021be25387,
    0x1f020007c0800140af820003214f12000f890001f0538c7c08001f020000c166440005843c50003e240001811e073240007c18001f0600048466240008857c1be04000f830004e18000f832c39e18001c860001025f06786000441fe25386,
    0x0f810003e04000a037c10000508f830007c480003023c0e648000f810000611f040001423e14001f120002411f039920006644000c847c18003e220007013e07322000182be0c001f11000220d30520ccc88001c0fc860003a0d70b38c0004c1fe23c8c,
    0x0f810003e040003057c18000508f830007c480006033c0e648000f810003e080005843c48003e240003c2be09f020007c1000090738b00042233120004023e09f020001423e0c0003079c3000232138d7c1000140fc860003e0e61f38d0007047e25c8d,
    0x7c08001f020003c29e1c000e033c38003e240005809e1f3240007c0800170738d000321271a000f890000406a047c2be040007820001e240019890003e05f040003419e1c0001869c380005161877c10003e120006c21215f06789000642be25387,
    0x7c08001f020003c23e080003853c4800210f9890001e25324f810003e040019910001610f14000f888000d10f01cc88000b047860002410f0c000cc48618000f85cc93e040007830007c440009917c1800140fc860001420b14f830006627e23186,
    0x1f020007c08001f060007c180032253870000c1de06f810003e040004847c10000f14000cc500017021873c50000308f820000c1170a000d894e180008845413a15f020007c18001e22000041180f3220007c50000b0cf033c50003e2398a,
    0x1f020007c0800030cf830002e15f060007884e1c000707cc83e04000f810002815f060002c2be0c000086f07800211918f7c08000f040007429e28001710cc40001f02f820001c0e71e0000c3683c000185781be08000f090003810f067890000a1f311989,
    0x7c08001f020002c11e180004833c3800050f3860006640b0ef810003e040019920000a0df08000f890000306d845c13e04000f850003e140019883070001f0738e7c28001f0a000f890001e04b85cc9000120fe060004e38b0ef850006623917f12,
    0x1f020007c08000c059900000611f0a000a880e1c000e84cc83e04000f810002a0df040002c19e1c00048c9c38001f046877c08001506f820001811f060008c4783c000d023c2be040007860004e18000a859c61e18001e060003a0e71e786000622a70f386,
    0x1f020007c080009087860000a0df0a0000c44e180019913c33e04000f810003e080007870004e1c000a016c11e1c000f820000a0df0a000f880001902f02cc800005067860007c40000e053c16640001f070001a2651c787000461ae21387,
    0x0f810003e040004843c30000506f850000a1e70c0007426641f020007c08001f040000c1ce340011099c3800071ad027c08001f040001820e2c000089e4580027166827c08000906f85000062670c0009c69c18f04000a03f818000f836023a16716000084b22e30f386,
    0x7c08001f020005023e0c0007870004e1c000d837c09e1c000f810003e080002869c78001311e0f0002c1030af027c08001f04000301ce3c000988f07800060ab827c0800271a000e468000108b035414e34001f07000422e71a7870004c1b81b387,
    0x7c08001f02000441e6440005837c2800070d3870003c0df0af810003e04000f82000060e71a0001834e1c00038d6813e04000f820004e3c001e0f0002a09f0338f000060df0a0001c3723000138cc493e08000f8f0002211f0738f000384b113e0f,
    0x7c08001f020002c1e6480001839c68002213387000261671af810003e04000c843c30000c06f84000441e70c0003c21e1df020003c10001a0878800026273100007c0be08000c837c20000313386000060f324f82000301fc0c0000829e0cf08787000703670f386,
    0x0f810003e04001990000120df08000f880003324781cc80001f020007c10000b0b38b000021b9160009c59a09f020007c10000906f84000441f3100005414a39f02000241be14001f100002a16716f820003c22c0c000041b811f0a7880006447e21988,
    0x3e04000f810002815f040001823e1400098a9c38000e0ed827c08001f02000502be080005059c780011113860003408f0af810003e0c000f83000223270e0003043c09f060007c180012153860001825e0af83000441e7140009c79e1df06000044662b623387,
    0x1f020007c08000a04786000443cf0c000143ce18000d047c13e04000f810003e14000f850007c40000d82342be04000f830003e0c000387cc4000030ef837c08001f06000f880000b08f857c18000b11e060003e1470cf830004e1f91bf10,
    0x0f810003e040003047c18000c08f830000a1e70c0000c33e15f020007c08001f040001820e2c001007e4580027166827c08001f040009c78003c1e0004023e09f020004823e0c0001899c300027163867c10001f1e0005418e2e71e0008444e19213e0f,
    0x0f810003e04000f850003e14001106cc50001606f857c08001f020007c1000060838b000021b9160009c59a09f020007c1000271e000f078001504f819c78001f0a0000c366280001867c2be08000f8f0001e0cf1538f000481bc21e0f,
    0x3e04000f81000180f3200003c1ce3c000207f07800011738e7c08001f020007c20001f08000cc40000c0af847c08000f040006c1ce3c000207f078001f02f820003e10000f10cc480013079107c10001f100000c2b010d06788000662611b988,
    0x1f020007c080014087820001e1c0013870000609f027870003e040003043c1000271e000f078000f0af827c08001f060007c18002e233860000e19f04f830003e0c000f119c30000508d02c093e0c001f070002811f0738f000723341f387,
    0x7c08001f020003c23e080005059c780022153870003a1671ef810003e040019910001a10f0e000f888001504981cc88000b04786000201671c0004c44e180009903c33e040007830007c440009917c18001c0fe06000121471ef83000322fe23387,
    0x0f810003e04000f830003e0c00110a9c38001f0af837c08001f020007c10001b0938d000062a70e000182ae09f020007c1000271e000f078001008f827c08001f06000885662400060a781be08000f8f0003814d0738f000662640fe0f,
    0x3e04000f810000e15f060002c23e0c0013119c30001708f837c08001f020007c1000050cf83000481b3120004023e09f020007c10000f10f850003c4470e0003c23c09f020005823e0c000286cc4800080c789781be0800078f0001814d0738f0004e18919e0f,
    0x7c08001f02000502be0c00138f000783c0009127c0ce3c000f810000c11f060003023e0c0013071c300015087887c08000f04000083be10000387cc40001f02f820002011f060000c4ce18000b03184be08000f8f0003c15f0738f0004e18313e0f,
    0x0f810003e040019910003211f06000f888000d06685cc88001f020007c10000b0738b000021b9160004023e09f020007c1000271e000f078001504f819c78001c08f830007c440006057816644000f8f000360de0b38f0005c46919e0f,
    0x0f810003e040003897c2800271e000f078001306f819c78001f02000141be100007037c2000210d9880002610f14f810001e080003067c2000070f9880003e05f04000701be10001106cc5000090ce857c10001f1e0007c2ce2e71e000c88881e311e0f,
    0x1406f810001604f0e000144be140001053c38001e24000141ce3f3240007c10001f04000141be140009899c30000e06f857c10001f040002839e1800180a9c3000271a3877c10000f08000cc54624000f827c20001b0ed06000160c60cf84000242230df12,
    0x3324000241be040004837c08000306f850007c48000183480cc37324000041be04000f840003e10001f120002205e099920001e080001873c3000030f386000160cd02f820003e10000988cc48000902b857c1000110ff060001c24f0cf840006023e25386,
    0x3324000241be040001837c08000f0e0009c38000b029923c38000106f810003e10000f840007c48000e8374266480007820000a0cf0c0003084e180006853043e08000f840003c43312000cc83e08000f870000c0db087870006233e25387,
    0x042be040004857c08001f060007c1800050fc8c0003617324b830003e08000f820001412718000143f230000a85740be08000f820003a15f08000f894e1c0006857c0be08000f830003c47310000140be0db040007830000f067860006427223386,
    0x140df020000c2be04000a036c0800180a7830000c1f9160007c1b80671a0000c23e040002836c08000f0c0009c30001c06f813c30000f040002c39610000307e4680031245077c10000a0af8300064279160007c0be08001f060001c1df087860003c4a20f386,
    0x0906f81000120df020000809e240008833c48002213387000020c71eb81cc90000106f810000607320000641be100006109c30001902487c481618000e847c08001906f84000222a70c0000c0cc32324786000240cf120004846624000f82000241b3120006c2aa0d9087890004e1f313386,
    0x300e6440004837c08000306f81000280df080007880002122601cc80000906f81000060df02000241be14001286e458001c089835c0ce2c0007820001e0df0a000183e624000301782be08000f83142000210f9890000c0d322f82000161b9120002c1961df0938b0000c18917f10,
    0x0611f020007c28001f060007c180030113860000e0560af830003e08000f82000121cf0c000884ce18000d047c0be08000f820003e14000f100001204d059900003e0c000908cc48000e027837c1000250eb860003e1450cf83000041e70df10,
    0x0a06f810000211f02000141be040007850004a1b3140003c53e14000f820003e080006847c18001e200002409a0b3200007c1000140878a0004a1b3140003009e29f040007023e0c000911cc40000e06b817c1000140df0a0003011f06f85000384610df10,
    0x3c10a040007821408000e0ef810002815f080008847230000f815414e30000782140800231af810002215f0800078880033259910001604f0c0002821e180009889c30002116f823c30000f06000183ce180007822833e0c001487cc30000f0cf83000403270df11,
    0x05047c08001908f810003e0c000f830003c44001992cc88001f040007c1000070e38d0000a1f91a000083be05c08f820003e08000a057c20001111c8b0004839f02f820003e0c000307e458001802f837c10000c11c8b0003614712f83000622c211f11,
    0x1990000060df020000809e240005833c48003e2000014602072239900003e10000a851c08001f08000f880001e02f04cc800026163810003e10001106cc40001b079917c200012067890000a1f3120007c10001e119860001e0cf10f84000784b623f10,
    0x1c1df02000cc88000b027860001610f0c000f88800211999248166440006827c08000d04f810000a11f0a0001c3f234000788240be1671a0003413e040002847c28003e22000342e6433220003c23e140009889c300013026829c5e640000e0df030001f06000f08f03460f386,
    0x0e0ef8100066440007857c08000f06000f888001322f830003e08000f820000a15f08000983e628000f842438c29f040007c1000060ef840007c440009811c166440007860004e1800110e7c11e18001e060000615708f830004c1fe23386,
    0x0a833c080015067810000a073200003c48003312000341ce3cf120005019e04000181cc80001008f830004a1e70c0004c1b404f147860003a11f020004023e0c0008889c3000071aa843c19e180008857c20003c213870003e08001f090002e0cb0c789000242b311989,
    0x3e0c0019910003e14000f830007c44000d817c2be0c000f820003e08000f830007c40000f013016640000f82000161a71c000f888000f02f82cc88001f0a000f880001202f82cc8000170df0e0001619f0af830004c1be21e0e,
    0x060af810002815b020000809e240005837c280009179890001a1e5183813c480006087810000607320000701be10000386cc50001d0af843c50001d08f81000380df080008836628000f81142cc34f140004819e24000287cc48001f04000747e618000d051833e10f120006084a1bc1f989] = some [] := by
  decide +kernel

-- p = 37, a1 in [3, 3]: 816 prefixes, 81 bad tuples
theorem c37_2 : mainCheck 37 3 1
    [0x1e040006829c68000d047870002e14f0e000843661c0009031c3be040005057c20000a0af840001e20001c880001e09f020009c60000504f840007c3000100b382e64a7180001413e10001f0c0000611e06d059c60003e10000184aa09f087880005c3230dc88,
    0x0f02000681be140003829c58001204f85000421bc14000601b615f020000c4be100003077c20000f10000e440000f04f81000140df080001413e10000806f050001f082820c31e280002827c20001617986000060c50a4827824e2c001f080001418b14788000461be17c88,
    0x07810001219f0a0001c14e2c0009027c2800320dc880003a1450cf810001624b060005818e1c0005833c400021119870004e3641ef810002611f060003c50003c140002822c09b0678a0003409f06000443661c000f833c29e1c000f8a000320cb0e78a000782720fe0a,
    0x1e040005853c5000070ef850002409f0a000483f220000607342be040002827c1800271c0001813e0c000f8e000023de06f810004e2c000d027c18003e160003c29c1a7160006813e0c001f0b000060e71d38b000282390c0005c2820cf14786000644be17c88,
    0x0f020001414e2c0003829c58001106788000641b910000383cc39f02000341c6300006829c78000b12788000261f9100007c18811f020007c28001f0a000f050000318f853c50001f0a000a86661c0019919c7be14000f8a0000809f0a78a0001a37911e0a,
    0x07810001415f08000282be1000078800072200007827c0800030af830002415f060003413e0c0009863c7800040b38e7c080027180003413e0c001f0c0004645f0938c0001a09f06000f860002716f849c60003e100003c49618f10000187661a20fc88,
    0x07810001415f08000282be1000078800072200007827c08000504f830004e380003027c18001f1c000102bc0df020001814e300003027c18001e179860000a0830d9919c58000604f830003e380006029c5ce38001f080003e0cf127880004419f1dc88,
    0x0f02000601ce300003039c6000090af830000e3b30e000342b20df02000681be080005829c7000050a78a000441fc14000482a009f020007c20001f08000043782800078a1c33e10000f84000243330e0009858c39f080007840000f087880006618c19c88,
    0x0f020001414e2c00138e0001628f0e0007c7000020c38e7c08000604f850000a0a71a0003c400039100003028c21f020007c18001f060003c69824000990945be0c000f830003e38000a827c1ce38001f08000121df067880007828b1dc88,
    0x3c08000308f830000611f06000242be0c000986e44000040af037c08000a0af820001e0870e0003011e20000888cc380012087887c08000308f82000160df04000685f824000d057c1c830f120002c1be0800078e0001a0cd0538e0000827c0e000281160cd12788000042f910f8e,
    0x0f810003e040006023c30000506786000061f30c0002c39e19f020007c080027180003016648001f0c0002e0a61af810003e14000f8500078280005087c2ae04000f850007c30000d84782ce30000f8a0006448f0cf85000601f619e0a,
    0x7c08001f020009c600009047880007c30000c85946be04000f810003208f0e000cc900033240009474e35f020007c20001f0800060572200003897c23e04000f840007c300003029c5ce30001f120003c10c0f992000601be19992,
    0x7c08001f020001414e340002827c20001e1b987000381271af810003e040006057c18001a04f83000421f30c0003c30a24f020006c13e0c0006827c18001413c880001c11f06f810002c09f060007860000b04e039c6000100fc860000815f08f03cc9000330df0c,
    0x7c08001f020001414e340002827c20001f1a986000381271af810003e040005037c28001404f85000401fc14000187be15f02000281be140002837c20001415c880006640f14f81000160b3220007860001e0a8849c60003411e070006640f14388000061d811f0c,
    0x0f810003e0400138c0000a0df08000f8600023227887c08001f020009c68000a0cf820003e34000f81185ce340003037c10001306f82000542f910000401be08910f81000180df04000f86000020538d9c60003613c860002e11f04788000421df1bf0c,
    0x0f810003e0400138d0001811f060007c68001f08f819c68001f020009c6000090878a0007c3000130e7c0ce30000f850003e14000e09e440000606f857c08001f0a000f860000d04d859c68002411e070001e0cf10f85000241971bf0c,
    0x3e04000f810004e300004837c28003e18000187be15f020007c08000308f820001611f040004c3661c000b839c73e040004857c1000090af820003023c120007c28e25f02000281be08001f0c000120a71d38c000782790c000602162b124589000661be19e0a,
    0x3e04000f810000c09f0a0007413e1400040ae440000f1070a7c08001f020009c58000c04f850007c2c00128e7c0ce2c000f840003e10001107e44000060ef847c08001f08000f85800150538c7c20002a11c860000e20714f84000604be17c88,
    0x3e04000f810004e2c0002827c20003e160009473e067160007c08000c0af830001e28001e0a0001e20f0278a0001211f060003413e0c001088cc3800051ef837c08001604f830007c2c0008917c24e2c000f8a0001c08e0e78a0006619e17e0a,
    0x0f810003e04000a057c20000504f840006027c140004413e1080ef810003e04000a027c18001a04f83000322330c0007c1bc15f020001414e380003027c18001d1d9870003011f06f810000a09f060007858003122f059c58000715c860003e11d07992000624a811f0b,
    0x0f810003e0400138b0000a09f08000f85800251cf819c58001f020007c28001f0a000f05000050cf855c08001b0538c0000c1df08000f86261c0002899c63e04000f850007c2c00038c5c24e2c000f8a0000409f0a78a0006619c17e0a,
    0x3e04000f810003409f0a0003c50003c140003c41e04f140007c080011043860003009f0a000c04e6180005853c33e04000f830003e0c000987f0480022187897c18001f06000cc3e6180007861c5be0c000f8a0001811f0678a000702f30de0a,
    0x0f810003e040009847c18001a04f83000243730c000601300e716f810003e04000f850003e1400060bcc3000050cf855c0800120538c0000a1df06000786261c00138c9473e04000f85000182f30c0001c14e35f0a0003c50000f0a78a000221b419e0a,
    0x0f810003e040009847c18000f14000f050000f107813c50001f020009c58000f0a6820007c2c0004047c0ce2c00138d000140df040007c680017042897c08000706f820007c2c000a839c68e2c000f8a0001a24f0478a0002019f1be0a,
    0x7c08001f020007c28001f0a000f05000050cf855c08001f020002423e080005872c1000130fe090000e21320f81000220e7180003411e24000187f04800231e6897c08001f0a000f058618000a829c63e14000f8a0001c08b12f850001c3a621e0a,
    0x7c08001f020007c20001f08000883f2200003077c23e04000f810004e300006827c18003e18000142be0df020002c14e2c0006827c1800130de09000320cb12f810003e10001f0c0000a08a0838b9c60002e11c860003e0f324f84000221b325f0c,
    0x3e04000f810003e10000f84000441f910000183be11f020007c0800060538c0000c09f06000c83622000060a7c1be0400138b0000c09f06000f858000a12f837c08001f08000f858001b087839c5800310de110003e0cb12f840003a35f1df0b,
    0x1f020007c0800190b38c000240f324000305e61c00138c1c5be04000f810001815f040003c400039100000413e04f100002433e080006037c1000030de0a000120d60518b7c08000f08000305e61c0005863413e10001f080003008714f840004a47e19c88,
    0x7c08001f020004c2be100002827c2000300fa0a000061f322f810003e0400138c0000a09f08000f86000020a784280ce30000f830003e0c000886f04800051e7897c18001f06000f860000c0ae839c60001613c860001e10f12f830004e46619c88,
    0x3e04000f810004e300003047c18003e180003823e0df020007c08000a08f820000611f04000803f220000902cc83e04000a036c10000f12000f048000b02f033c48001706f820007c300003828c74e30001f09000140b3207890001e3fe19e09,
    0x1f020007c080027160001413e10001f0b000083c40cf819c58001f02000082be100003027c2800130fc880000441b0b8927c08001f060007c1800220dc88000102040af837c08001f06000f858002122f839c58001e25c860003e1050ef830001e3bc13f0b,
    0x0f810003e0400138b0001610b06000f858001808f837c08001f020002823e080001847c100019119870000e21f08f810004e380005837c10001f1c0008c6be0671c000301be08001f0b0001e0960738b000042bc0e000541aa107047870007221f1d30b,
    0x7c08001f020002c14e300005023c4800110de090004e3261cf810003e0400138d0000608b100007c6800170a5887c0800070538c0000c09f0a0004437824000f849c63e040007830003e340007867c18003411c860003a1410ef83000163df1bc88,
    0x7c08001f020007c18001f060005866618000604502bc0df020007c08000908f820000e15f04000705261c000b859c73e040001847c10000f12000f048000f0af813c48001f06000483661c0006849c73e0c001f090001620e14789000461dc15e09,
    0x7c08001f020007c18001f060006446618000506781be04000f810000611f040003c48003c120003c2be04f120009c70000b08f820003e380005019c5ce38000f830003e38000b82141ce38001f090001a19e067890001e3f30de09,
    0x3e04000f810004e300005847c18003e180007c19e29f020007c08001406d820001e24001e090001605e067890001215f04000242be08000807f050001e0a78a7c08000306d820007c300011917c2ce30001f090001214b14789000261f415e09,
    0x7c08001f02000682be0c000c847c1800100de0a00014156087037c08001f020009c70000b06f820003e380005019c5ce380004857c1000090af82000061fc120007c28e25f020002c19608000f8e0001e09d0738e0007c25c0e0000411214f14789000621be16f8e,
    0x7c08001f020009c70001708f830003e380003042c3960671c0007c080027160005c23e0c001f0b0004e34e0338b0003e08000f8200078240007874c11e24000f820007c2c0002837414e38001f090003a11f047890003c33e17e09,
    0x7c08001f020002c1be14000c835c2800030fe090003e14712f810003e04000e857c20000f14000f050000608e857c08001f040007c1000220dc880000810f109825c08001f040007876618000f83742be08000f8a0000a18f1278a0001239c13e0a,
    0x3e04000f810004e340004847c18001f1a0008c5be0671a0007c08000308f820001611f040007c70000c0af819c70001406d82000140df040007c70000c04f819c70000706f820003e34000d831c64e34000f07000040db047870007c3210d987,
    0x1f020007c080027180002c1be14001f0c0003e0580b38c0003e040001847c10000f0e000cc38001206f819c7000090af820001e14f040007c70001004f819c70000a06f820007c30000f83986ce30001f070002a14f107870007c30e1b987,
    0x3e04000f810003e14000f850003e380006037c2be04000f81000320a7180003411e20000986e440000b0f38c7c08001f080007c20001f1c0009463e1271c0007c20002e199860000c1970af840003623c0c0001013c15f08000cc9221d20cf8e,
    0x0f810003e04000f850003e14000f8e0001419f0af810003e040001867c18001a04f83000221b30e0001c31e1df020004413e0c0002827c20001f1c000281ba0671c0007c28000c17986000280a71af85000781fc0c000781a611f0a000403342df1d987,
    0x1f020007c08001f0a0007c2800061bc880000635f0af810003e0400138b0003409f06000f858001f021039c58000308f830000a09f080003c70000108f819c70001f0a000f858000a08f859c5800380fe060001e08d0cf85000342d00cf8e,
    0x1f020007c08000d06f840000a09f080007c70001204f819c70001f020001c14e2c0004873c5000220de0a0001c2231ef810001a25f08000141be10000f8e000060de0338e0001e1400060bcc30000e0618c7c2800280f38a0001c25908f85000163cf1de0a,
    0x1f020007c08001206f85000120df0a0007c7000071af819c70001f02000301be080002857c10001f1c0004413e0671c0000433e0800078800072200004867c09e200007840005c3330c0007c11015f080007c40001f0af840006019b1dc88,
    0x742be04000c019c68001d08f810001e09f08000b85f2200003012c39a1671a0000c13e040001827c08000f0c000cc3000170a38d3c30000b04f810002c09f060007860000b04e039c60001604f830001c2fc12000cc8bc0f320000f830000f0af843c30003e18986,
    0x0e857c080027180007423e040004837c20003e180006c08e2a7180009c68002716000702be08001f0b000320671a38b0000609f02000301be08001f0c0000a0671a38c000180df04000f85800232138e9c5800140ff060002c08f159900003023e19f0b,
    0x050338d000300671a0007c20001f080005c7261800138d6c0be100004827c08001f0a0007c2800171c986000340cf02f85000140df020002c16644000f0c0001608f1138c0003e10000f8ee440000912f857c2000280de110001e1df0a7840000e3b30ff0c,
    0x300671c0009c68000f06f810001209f060007c68001302f031414e3400138c0000611f020002816648001f0c0004e2df0338c0000c09f020004c13e0c001f0c000040a71b38c0001e14000e8ee440000412b817c2800140df120002608b08f850007c2d61bf0c,
    0x0d08f810004e340005827c08000f04f840003e3400128e7c0ce340001827c08000b04f810002208f0c0007860000d0af829c60001f060007c18001f1a000080ae0e71a0007c180039103910003e04e08f83000161fe0c0001841415708f83000601b00ff0c,
    0x138c000140df02000601be04000a047c18003e180003839c067180002813e040001827c080006087820007c300001053c20c067180001811e040003837c10000f1a0000848a0a71a0005c1be08001a0bd050000b14f837c08002914f870003e0c70a6893c38003e18f8d,
    0x180338d0000609f020002c13e04000b027c1800131b9860001e08c06f013c30000904f810000611f020002c166440009879c88000d0f891700ce340005019c78000a04f830000c3f30c0002c2ce3cb023860002609f0a0005049e3c0007887c2be04001206cc78001304e83cc81e18001f0c,
    0x600ce340005037c08001806f810003015f060007860000c0ad839c60000a04f810003e10000f840003c3630e0001453e09f080001811e040007860006618000e037c09e18000f8400038279100003c0ae09f08000f830001704a843c30003e18986,
    0x180338d000140df02000281be04000883cc88001e180004c0ac167180002813e040001827c08000c06f82000421b30e000101ac05f059900002808f02000281be08000186cc38000906e017811e1c0003037c100019113900001c25f08f810000621f0e0001c11a15225991000383930ff0c,
    0x0e037c08000a06f81000140df02000441e644000f0c000260560b38c0004e340001827c08000c06f820003e34000e83740ce34000a023c08000a06f820003e34000f85740ce340003037c10002a17c880001e25f08f81000481b31e000382b608107991000221871ff0c,
    0x27180009c68000306f810003c15f06000f86000050338d1c60000106f810003e10000f840007c300009817c24e30000f820003e08000f8d0000c19f0538d0003e08000609e440000710f845c10003a0d1880000a0d708f820007825f1bf0c,
    0x0304f810004e300005892c08000b087860007c3000068a3c3ce300004827c0800160af810001209f0a0003c680018087819c68000f04f810000609f0a000f860000d0af849c60000f060007477824000f01204be0c00198f7438001b0b20f7c18003616f8d,
    0x0c847c08001908f810003e0c000f83000422230e0003c0be15f060002813e040003023c08000f08f82000282730e0003c0be0830c7870002808f020002c23e08001d0cf858000a127887813e04000f830007c2fc12000780bc09f060006453e1c000689642be0c000f8d,
    0x0304f810004e34000f830003e0c000f8d0002c0da0338d0001209f02000280ce3c0006023c30001e180001414e2e7180007c28001f0a0007c68001f0a4019c68001f06000e041e3c000b826c2be0c000507f830000304f857c18000f1ff0c,
    0x138d0004e30000f850003e14001f0c0003e1480338d0001409f020005011e040003037c10001f1a000341664271a0005011e040001847c10003e180002414e3a7180007c280019113900003e07320e850004c19f0e0000832609d06f850005c32721187,
    0x281be0400138c0003e14000f850007c300006067c2ce300005027c080014047810000c0df040003c68001902d839c680014047810000611f04000f860001d0538f9c60001f0a000a85f220000f810c73e14000906cc78000304f837c28003616f8d,
    0x2718000241be040003057c0800160a7870007c30000b059c74e300000837c08000608f81000020df0a000f86000170a38d9c60001f040007c1000030f9860001a10f0ef820003e08000c88f050000f0af817c1000060ff060002010f14f82000661de19986,
    0x0f850000a067180001813e04000f850005c3330c000340ce35f0a0009c5800050338e0003e14001f0b0002408c0f9923c2800050338c000240f320000f85800070d9909c58000f08000786661c0001898c73e100006067c80000f10f840004e4330df0b,
    0x642be0400138b0003e10000f840007c2c0009053c20c067160000c13e0400138c0002c09f06000f860001d06f019c60000b04f810002c09f06000f858000c027869c58001f08000f860001e0310e9c6000030ef860002a08f0cf84000302be19f0b,
    0x642be0400138b0003e10000f840007c2c0001919c63e100005027c08000304f8100066400013900001805e059900000609f02000301be08001f0b000220df0538b0003e10000c88cc3800170338c7c20001f200002c33e13320000883082f30f390,
    0x642be04000e037c08001f080007c20002619c880004242718f840001409f020000c13e040006037c10002e19986000220de02c029c60000304f81000180df04000785800271b38b0003e1000190ccc3800060338d7c2000030de0f0001c1a51ef840003833111f0b,
    0x070af810000a0671c000140ce300004837c28001e199870001e1671d38c0000609f020000c13e040008857c1000310dc880002e09c02e859c70000304f810002615f0400048366480006077810e0df020002c11e20001886e440001604f81383ce2c001b128c30001f08000b05064930dc88,
    0x3e100005827c08000b04f810003e10000e8ecc38001d04f857c20000b04f810004e30000f840007c3000018e7c29e10000f830003e0c001186f048000f0e5897c18001f06000f860001d06b019c60001a133860001425f08e830007223619e09,
    0x05827c08000b04f8100004067180003c13e10001186f048001905991680ce38000f850004e34000f850003e340005815c2ce340001019c60001f0a0008c37824000b817c23e140007830003e340007867c180038133860002e08608f830003e37c15e09,
    0x1f0a0009c7000030ef810003e14000f8e0003405f0b38e0003e100006067c08001f08000b86661800078a3c29e10000f820003e08000f8e0002e09d0338e0003e08001186f050001d0738c7c1000050c78a0001615b08f820001e3df1de09,
    0x3e100005827c08000b04f810003e10000c88cc3800271a99174200027180002c13e04000f840007c300003867c0ce30000f830003e0c001f0c0003a0d60338c0003e0c001986cc380017023877c1800130dc870003a15708f830002437e19987,
    0x7c20000b04f810001609f020007c20002a17c880004e2f324f840000e29d020000c2be04000f840007c2d1100009c5e441f080003c13e040009827c28001e1800078294067180009c78000f1e0003413a0e71e000e478001f0a9917c20000f1bf0c,
    0x6c2be0400138c000300df02000542be0c001f0c0003e0411738c0000609f020000c13e04000784000241f9100007c09415f080001811e040002837c10003e18000441be0a718000141be08001107cc30001106f811c39e18000887cc30001f04f84000461ee19c88,
    0x140ce300001837c08000306f810002814f0e000305e61c0007814c91e1c0000837c08000106f810001e10001886e440001f025057c20001f040007c1000230dc880001e2251cf820003e08000186cc3800170738b7c10002211c870003e09f08000c030a3b911987,
    0x140ce300001837c08002716000381ce3c001f0b0004e3071b38b000020df02000041be04000784000621b9100007c09415f080007c10001f04000b86661800138c700be08000f820007c2c000b823434e2c000608e438001f04f840007024f1bf0b,
    0x05827c08000b04f8100004067180003c13e10001986cc38001a021869c64e2c0008847c0800271a0001413e10000f8d0000229f0938d00004067180001413e1000090bcc30001808381987ce2c0007830003e340007867c18003e0fc86000062261ef830004841f1b987,
    0x601be040006057c080015067810001e1c0019870003e056067870003e10000a033c08001f0800004378280007019c6ba10000f820003e0800190bcc30002716f847410001f040000c378280007063c53e08001f07000080df04787000422330d987,
    0x1609f020004423e04000f830003e0c00090bcc30001f029907c18001608f810004e3000138f0007c30000a029c7ce30000f850003e14001d0bcc38001004f81cc8be14000f830007c300005856c0ce30000f8f0001619f0af83000641be1878f,
    0x9c58000c0af810004e380008831c38003e160003c4ce3a7160007c20000506d810003e10001f0b0002015502f849c58001f040007c100034139870001014402f047c10001f040007c70001f043839c70001a0fc860000c0d708f82000163df1df0b,
    0x140df020000c1be040003057c08000906f85000682730e000cc83e067160007c2000050af810003e10000186f05000271730c7c20001f040007c1000030d9870002e0e716f820003e08001186f050000f0af817c10003e0fc860004e3d808f820007c2f30d987] = some [] := by
  decide +kernel

-- p = 37, a1 in [4, 4]: 680 prefixes, 81 bad tuples
theorem c37_3 : mainCheck 37 4 1
    [0x3e04000f810003c0970a0005813e14000a07e430000b0e78a7c08001f020001413e100002827c20003e10000384be04f100001413e100002827c20003e10000147be04f100003c13e1000040ae430001d0938c3c3000200fe060003e1332138c0005827e11e07,
    0x1f020007c08001e04b850002c09f0a00050472180019103c43e04000f810003409f060003c38003c0e0009c7be04f0e0003c50001a04f830003e280002022429e21f020001c12e14000f8a00036154046063c50003e0e0003c1ba10f0e000485502510de07,
    0x7c08001f020007812e14000b027c28001211e07000161cf14f810003e04000d027c18001a04f830001823c0e000281a60a61cf810003409f060006813e0c000a09f840000d1258a7c08000f0c000e4300010086833c51e18001e060002c1671c786000382331dc86,
    0x0f810003e040002833c30000a04787000281f90c0004818e1cb10f810003e04000602cc9000120538f0005023c0e000cc94e3dd020007c28001f0a0007c50001f022853c50001f0a0007c500032247867c28000c0fe060002c12718f850007c49f15c86,
    0x7c08001f02000641ce30000b829c60003e100002c31604f100007c080033240003c38003c0e0001c58e04f0e0007c20001f08000f840001204f847c08001f08000f890000c04f034c26648001f070003a1231e787000421be25e07,
    0x1f020007c08000504f840000a09f08000f840000e12f813c40001f020006813e0c000d027c1800140fc86000140d30530e7c08000604f830000c09f06000f840001d04f813c40000504f830004c2790c0007c12415f07992000641fc0c0004c13612716f830007842519f08,
    0x0f810003e040002837c20000506f840007c200005862c09e20000f810001419f04000582be08001c09e43000061a3877c08001306f82000260df04000f84000061cf813c40000c06f820006c2790c0002c19e08508789000681f40c0001c22e0860738d0003c27e11e07,
    0x0f810003e040008823c30000104787000281f90c000482422e51cf810003e04000a047c28000308f850007c20000f811869e20000f830003e0c001f080003404b067880003e0c000309e430001d087857c18002e0fe060001808f0ef830007c22c21e07,
    0x0f810003e040002847c18000508f830002c2390c0003c41e19b020007c08000b08f820001e1c001e07000200a71ef81000160df040009c7000331c0006023a0df020004c1be08001b09e4300013069047c16648001f07000360cf04787000321871be07,
    0x0f810003e040002827c20000504f840007c200004063c09e20000f810001e28000d027c18001f140003033e04f140003413e0c0006827c18003e100003c1b604f100005813e0c000f8a0001e19f0678a000501a7220002c1360d6087870004c27e11e07,
    0x0f810003e040002827c20000504f84000282b90c0006426649f020007c08001f0a0007c28001c12f8a000280df0af810001624b060002c3be0c000f08000240c7027880003e14001e100000424f06a847c28000f200003811e11106f850001e2b40ff08,
    0x7c08001f02000241be100004837c20003e100002031e04f100007c08000f0a6820002615f04000d84f21800038d9c5be040009837c10001306f820007c2000030e7c09e200006037c10001e13c860002e0a716789000181b3160001034e39f0538b0001e2b90df08,
    0x3e04000f810001e280007027c28001f140002c39621f020007c08001804f85000141671e000c846218000c823c43e04000f830003e0c000909f03800071e5887c08001f060007c50000c08f833c50001317f070003808b0ef830001e2df15e07,
    0x7c08001f020006813e0c000d027c18001211e07000161cb10f810003e04000f850003e14001b08e430002120f857c08000d12f83000060cf0e000a04781c00030c9c7be04000f850001e280007853c50001e0ee060001e0cf0ef85000062c610f8a,
    0x1f020007c08000c08f830001811f06000f840001206f813c40001f020003c5000060d38f0003e280000867c09e280009827c18001304f830007c200007812c39e200007850003e28000f837c28001e1e6060002c09506f850002219f15f08,
    0x0f810003e04000f850003e14000f8a0003e0450a78a0003e040007867c1000020cf820005c2390c0007c11e21f020002c1162400138f000723c0006887c0ce3c000f850003e280002027c29e28000f8f000361631938f0000c35b15c8f,
    0x3e04000f810000a09f080001413e10001f080000e25f027880003e040002827c20000504f840007c20000e827c09e20000f830003e0c00080af0380010040857c1be04000f8300078440001857c23e0c0013910003011f079910003823c0fe11,
    0x3e04000f810000c11f060001823e0c001f0800036117027880003e040001847c10000308f820007c2000030e7c09e200007890004e3c001f09000340df0338f0002e0df04000f848002616d833c48001f1e000201aa0a71d38f0006219e13f08,
    0x3e04000f810000a09f080001413e10001406cc700031259917c08001f02000182ae100003851c20001e100004081e20000f830003e0c001a07cc70001e0530d742be04000f83000301bc200000433e1030af830002818f20000542664451cf83000463a80df08,
    0x7c08001f020004423e0c0008847c18003e100004488e04f100007c08000308f820000611f04000f840003224f813c40000b06f82000160df040002031e2c000d053c1be040006037c1000090c58b0004641f05991000181b3160007418611705991000303c717f08,
    0x3e04000f81000160cf120003c1ce3c001d09f038000f1318c341be04000f810003e10000f840003c200007843c40001f040007c10003613c860003c0cf12f820003e08000f09e4300007087097c10000b1fe060004e31f08f820002218e13f08,
    0x1f020007c08001208786000160a71c000503f2180006893c31e04000f810000c09f0a0005013e14001f080001215f027880001409f0a0002413e14001f080003e04c0a7880001e0c001109e430000708f827c1800281de06000220871ef83000381dc13f08,
    0x3e04000f810003e0c000f830007c20000d012c19e20000f810000418f140001834e3c000c8ae430000504e841c33e04000f850003e14001f080003e1641ef810003e0c000c8ae430000c08f857c18001e1e6060001c1d70af830007c4b91ff08,
    0x02833c300033240005422e040007827c20003e240002811a047139920001209f020003c50000c047860003e28000f822839e28000c837c08001d04f840007c4800108f3c4e6480007850003e2800138e7c28000c0ff06000020a718f85000281fe24f8a,
    0x0a855c080033240001c23e040007827c20003e24000782981f3240000c13e040001827c08000f0c000e430000506d012451e180005827c08000504f830007c480009843c3e64800138b0001e2c000781641ce2c001f06000220e716786000781cc17c86,
    0x150ab810000609f020000c13e040001827c28003413e070002c05e0a6079c60000304f810000609f020006424e2c000a8af03800100930b1c39e28000f830003e0c000a08f8480014046847c0be0c000f830004c23e120004c2ce2df060007830000f06786000501c31bc86,
    0x0381cc90000304f810000609f020003c3000390c000700ca2cf0c0002413e04000f850003e14000f8a0001e1f224f850001c0df020002413e0c000a099c60000908287781ce30000f850003e280009817c23e14001f060002441e0a786000701ee25c86,
    0x542ae04000d834c08001b069810001e18001c860000a0da0248a3c30000a04f810001409f02000702be08001609f038001f0a78a3c48000604781000260df04000f84e81c0007887c13e0400138b0001e2c00130f1c14e2c001f06000423e7167860003424f17c86,
    0x0a0cf0c000341be04000f850003e14000f8a0006448f0cf850001409f020002813e040005823c30002c0fc860001608f127870002808f02000281be08001409f03800271ef813c48001f0a0007c50000e045897c2800170f7060001e08f0cb850003c25c15e07,
    0x0e15f020002c096200007857408000704f850005427e100009c6be15f020005809e1c000d057c08001904f850003c4800060578166480003027c08000704787000221bc0e000041ce2df0338c0001e10001d0998400012020857c20003016f870000a0e718f84000621ac0ff12,
    0x19920001604b100007c20001f08000f89000060d38c7c20000a04f810001e240008057c10003e12000342ce3cf120000c13e040006037c1000190d38c0003e08c0c5813c40001f08000f84800060338e7c2000280df0c0003e15504f84000681e719f09,
    0x2c096200019920003e10000f840007c48000f04303e6480001827c08000b04f810000a09f060005847218000e827c0820f3220002c13e040002827c18003e240008c69a1f3240007c2000361278b0003e0cb12f84000141fe0c0005c1a808518f840001a2f625c86,
    0x2c096200019920003e10000f840007c4800138f6c266480005027c08000304f81000180df04000184fc200006867c11e200001827c08000f0e000f0380017039923438001f08000185fc20000f81cc83e10000f870001614f087870004433e11e07,
    0x0b845c08000304f810001609f020009c600027180007c24e3e7180000c13e040005827c080012059910001823c0e0007c24e39f020007c18001f06000e430000d026833c30001f06000c84fc200007843c4be0c001f060003009f0738c000201e719c86,
    0x0b845c08000304f810001609f020001413e0c000e07e4300017067813841e180004827c08000308f810004e3000138c0003e1271f38c0001c0df020002413e0c000e07e430001d04b037c2be040019910007844000d813046644001f0c000081f32338c0003c27c2338c,
    0x2e117020006c1a6040005832c08000e08f83000381f90c000441bc05b099910001409f020000c13e040003043c10002c13e070002e11f047880000c08f020004c1be08000a07e430000806e817811e180006037c10003013f080001a0df08f81000181fe0c0001c1e641c08f82000744a71bc86,
    0x0b845c08001606f81000140df02000241be10001c06f038000106f841c34e30000b037c08000a06f81000120df080006434e30000d847c0cc3e71a0007c10001f04000f848000c0af823c48001f04000f848001108f823c48000a0cf870002447320f82000701a719f09,
    0x1992000320df020002c196040009847c18003e24000282be0f3240002813e040001827c080006087820007c480003057c266480003023c08000706f820006c2790c0004c2a60db04f810002e0df04000a047c24000d84501160df020003c38000a0a7823c3800021de07,
    0xcc90000304f810001609f020002411e18001f120002610f0f9920001209f02000342be040002827c20003e240007c0bc142099920003e0c000f830002c2390c000742c635f060007c18001a1078b0001e28f02f830001e1fe0c0003011c1460ef83000663be25c86,
    0x1992000360d3020002c196040005047c18003e24000782bc133240002813e040001827c08000f0e000f0380017039923438000604781000260df04000d84f2180001857c0b808f0c000301be08000b0af848000122d837013e04000f87000423df067870005823a25e07,
    0xcc90000d06f810003e111020002c2be10001f120000a127199920001409f020000c13e04000787000781c000b81cc91a1c000a023c08000a06f82000782790c0005c09e28f12000181be08001608f848001006f819c79e28000f870001e19f08787000721b625e07,
    0x320df020001423e040002837c08000f0e000f03800251878a3c38000508f810000a0df020009c6800271a000202340e61f38d0003e08000f820007c240006057c11e24000f820007c24000e816811e24000f87000160df04787000342be1338d,
    0x0304f810000609f020002c23e040007860007218000e013449e180004827c08000b0af810000609f0a000d04f81c0003842c08e14f10000682be040008029c68002e11e070001a0590b9923c40000f06000904fc200001813843e0c001f06000020a51af830007c22e13c86,
    0x0908f810001211f020007c18001f06000e430000d026833c30000a04f810001e240009829c60003e120001c0e0419047890000c08f020000411e1c000b08f038001d04f81cc90001f06000f848001802a029c7360c001f060001809f067860007c24619c86,
    0x01827c08000904f810003e0c000f83000301f90c0001c3ce35f060002413e04000e811c50000108786000381f90c0005812e10f027860003e14000f850004823c0e000284e649f0a0007c18001e14f080001811f0af83000181fe0c0002831e15f060001047c4a613c86,
    0x2423e04000c847c08001f060007c1800180fc860003a10f0af830001409f020001811e040006029c5800140fc860003a054086023c300014047810004e3400138d0001010f02e829c68001f06000104fc20000b813c43e0c000f8d0000609a0af83000721a61338d,
    0x360d3020003c23e040007037c0800060af83000102b90c000741ae167180002813e040003023c08001306f82000681f90c00048226057067860002808f020000c23e08001409f03800170278a3c48000b0658200036292120003409214f14689000181de0c0006c18e34f0e000484bc28617c86,
    0x1b069810000a11f02000141be040002847c1800340fc860002411302b833c30000508f810000a0df020001423e0c001308e43000060b18c7c1be04000f820003e08001f090001815f047890003e08001f090003a11f04789000081fe0c0004021c15f06f820007424617c86,
    0x06837c08001606f81000340df02000641ce300014869c60001006d81cc91e28000b037c08001a06f81000060df0a0006434e30000d81442ce30f140007c10001f04000f84800051cf823c48001f04000f848000b0a5823c48000c0df0c0004e3071af820002c20f15f09,
    0x7c28000f140002c13e04000f850003e28000788cc91e280001827c08000f120007c28003e120002c2ae04f120007c18001f060007c500006107833c50001f06000f848000b04f813c4800070ef860003a09b0af830001c2db15f09,
    0x5422e040001827c08000b04f810000a09f06000284f81c000f03cc91e240004827c08000308f810001e14001b09e43000271cf85000160df020002813e0c00078a0000444f140000c13e0c000a08f088001f0938ccc9000030c791000280d608f850004c4b90cf8a,
    0x0a845c08001606f81000140df02000cc80003c200006c19e2b320000581be040005037c08000906f850004c2390c000442b20dd08f810003e08000f820007c240005855c11e24000f820007c240008847c11e24000f90000161e516f82000721bc13e10,
    0x0f140000c13e040001813c48000a04f850003e28000d812c49e280001827c08000a039910000a09f0a0007c5000100a5843c09e280005847c08000f0c000e43000160a7893c30000f06000704f81c000701243be0c000f860000e2cd04f83000401d715c86,
    0x3c50000908f810003e0c000f830003e280006047c19e280005027c080006047810001614b040007c50000b025073c50000f120002c29608001f090003015f047890003e0c001f090000c04c047033c4800160d3870003c14c04f830000a35f15e07,
    0x0609f020000c13e04000f830003e0c000c08e4300009127887c18001f0a0003c13e04000f850001e280007853c50000f04f810003e14001908e430001302f847c28001f06000f088000b0228c341e644000791000320870af83000401f90cf8a,
    0x0c837c08001f0a0002c1be04000f850001e280007853c50000a04f810000c08f020001c1be08001c06f038001f021836c11e24000a023c08001f0a00044378400007022c4be140001836c10001c23e070002e05d0518ccc88001b173870003a0b322f85000784010cf8a,
    0x6c1a60400078a0001c0df020003c28001f140007c1be140005027c080014047810006640001e100003e047119900002808f020002423e08000f8a0001e18d1278a000220df04000904781c0006835423e09f020007c80001320f85000062de15e10,
    0x3e14000b037c08001a06f810003e14000f8a0003e11324f850002c0df02000681be04000f850003e280008817c29e28000f820003e08001f0900038117047890003e08001f090003e0b0247890000a19f160006c23615f04000b039019e14f09,
    0x7c20000b04f810001609f020007c20001411e070002c08b14f840001609f020002c13e04000f840006c24f160000808e39f080007c18001f06000f08800241af817c18001f06000a43781c00078acc93e0c000f910001e0d9099910005c20b17e11,
    0x7c20000b04f810001609f020007c2000300e78b000040471cf840001e200006857c08001f08000f840001d0a602c081e20000f830003e0c001f080004634f02f830003e0c000f12e430000f147817c1800230dc8b000161cf08f830006c27c23f08,
    0x3e100005832c08000b065810003e10001886f0880017069917c20000304f810000609f020007c20003612d080001e25224f840000c08f02000301be08001809f84000130a5837813e0400138b0001e2c000f826c1ce2c001c8b0004e3a71ef84000621b62478b,
    0x05827c08000b04f810000604f120003c13e1000170968400015044047c09e200005827c08000b0278a0006644001e110002a15f039910001604f0c0004411e18000608e430000f0308b3841e18000783000281f90c0006c09429f060007c88000f0cf83000742380de11,
    0x2c13e040005827c08001f060007c18003e11c860000c2df02f830000611f020003c5000070af840003e280003857c21e28000e857c08001b0838c000621a5180001014638f08f810003e0c000f8a0001619e0678a0001e4400138ccc88000f15e11,
    0x38236040005842c08001f060007c18003c220006c09a0f3220000c13e040003023c080014087820007c25c0e0003c09e24b100001811e040003043c10003013f080003e04d0cd823c48001f06000b84b2180007813c4be0c000f910003c08d07991000521a71be11,
    0x0b065810000c04710000141be040006047c18001a15f080004245f02584cc80000c0af810000a0df020003023e0c000c869c6000070a10c2c50604f100007c10001f040003057c2000128b4c83e08000f820003c240008123c48003a199860004e3010ef82000302b611f09,
    0x160cb020001808e200002837c08001208f830003c23c0e000341be11f02000302be040002837c08001208f830000a2be10000341be11f020007c10001f04000f848001108f823c48001f04000f848000b0ef823c4800210dc8b000161e716f820001e2dc21f09,
    0x140df02000281be040007890001217320000f84800271c7813c48001f080001831e28000f840007c200001813c53e100001833c50001f08000f840003122f843c40000f04000f84800070a4897c10003a21986000040f120f82000282be13f08,
    0x1c11f020007c22a04000f830003e0c00030ae43000071f8127c18000304f810000c08f020003c38003c0e0007421228f0e0003c480006087820007c240004887c21e24000f830007c240003812c51e24001f070002e0e51a7870007c23613e07,
    0x0b04f810001609f020002c09e180009023c300016134860000a087099929c58000d0af810001615f020001413e10001b087038001d0af813c48001a0af810000a09f08000e89781c0008821c72c173240003c18001411c860000604e10f83000301f90c0001014e3df06000704dc20717c86,
    0x2c13e04000a013c40001f060007c18001e25c860001a07324f830003e111020007408e280006829c58000715c86000020661f38b3c50001f0a0007c28001f14e070003e0651ef850003e0c000c8ae430002320f857c18000617c86000482df0ae83000362b90c78b,
    0x03027890001604f140002c09e180005843c3000140fc860000e10a039913c50000a027880001615f020001423e14000e079c6800271a7893c40001a0af81000320970a000b84781c0018927c2840671a0002c13e14000a08e4300009023859c59e18000e0df030001f060009c6b02180fc86,
    0x442be040005813c50000b027860001e0c000608e430001b0250a7c180006047810001e240007847c10003e120001c09628f120001811e040005821c38001611e07000240980338e3c50000b047860007c24000d013c31e24000307f030003322f830002c27c23c86,
    0x0f830001815f02000142be04000f83000382b90c0003c29e05f06000302be040006057c08001f060004843e280007857c0be0c000f820003e08000708f0380023225877c10001f0400078480010247890007c35c0c0004023e0e61ef82000701a51bf09,
    0x161cb020002809e200007827c08000f06000b84781c0001811c43e0c00078a0001e09f02000cc88001f140003c48644f140007c28001f0a0007c5000251a7883c50001f0a000a84fc200002013c30c39f0a0007c88000f0cf830003c2390cf8a,
    0x0f830001e28000e857c08001f060007c50000b0cf033c500006047810000c08f020007c1800100de070001e0671af830002808f020002423e08000f8a0002e04b0e78a0000611f040001c5fc24000f811c79e24000f910001215f079910004219f15e11,
    0x2c09e180005857c08001a0af810001e0c000a08e4300003027087c18000f120001811e040005823c30003e120006809e18f120005011e040005847c10003e120002c29604f120002c23e08001708f038001f08f82cc8000030ff060003011a04f830000e37e13c86,
    0x3e0c0002857c08000d0af810003e0c000c8ae43000071100c1c73e0c0006057c08000e0af810003e0c00038be430000b0a70a580be0c000f820003e08000f090002048f120007c10001e1078b000021030ef817c1000040ff06000280c71cf820003218717f09,
    0x0b06f810000a0df020001423e04000b047c18001e15e070002211d0b18e7c18000506f810000a11f020009c7800391e000241ce3271e0007c10001f0400078480010247890003e08001a082c50001708685300be08001f0f0000c0df0538f0000c2390df09,
    0x0f830003a047140007c28001f0600064572180006047c2be0c0003023c080014047810003e0c000f08e430001f0328d7c180014047810000611f04000f84b81c0006811079e28f120007c28002411e070003c08e12f85000041b9200002c33e15f06000704603c715e11,
    0x07037c08000506f810000a11f020007023e0c000c8a643000032530e7819e280002837c08000508f810003811f060003857218000f859c7ce2c000f820003e08001f090003a11f047890003e08001f090001614b04789000021be160004422e0df04000085721891ff09,
    0x340df02000681be04000789000160df0a000f84800271c7853c48000f140004423e04000e037c20001f14000042ae0470878a0002211f02000701be10000f8a0000a0661e2853c50000f04000f848000f08f820003a3f30c000845ce3df040003897218c11f09] = some [] := by
  decide +kernel

-- p = 37, a1 in [5, 5]: 560 prefixes, 46 bad tuples
theorem c37_4 : mainCheck 37 5 1
    [0x4c09e1c0002013c38001f0a0007c2800120fe060004e38b0ef850001a04f0e0002009e200008823c3000200fe060003608b107860003e10000f840001823e0e0001c4ce31f080007c20000314f880000809e0af840002427e0c0003833c15f080002c8181f919a06,
    0x5809e18000b845c08001f0a0007c28000e13e060001e2231cf850001e1c0001827c0800030478a0007c1c00038b3c51e1c0005827c08000504f830007c1c000a041c12a04f0e0007c2800031138a0003c0d308f85000662520c0001469e0cd04f850007035325f07,
    0x13027870002e117020007c28001f0a0003047c1c0011923c3be140001827c08000304f810001e18001e060004e3e7167860004e380002847c18003e1c000740841d20938e0003e14001f0e0000208602e859c70003e0c0004883e14f0c000246501c317e06,
    0x13027870002e117020005422e040007827c2000120fe060002e06016b843c38000904f810001209f020003011e18000607f03000060e0819c79e18000c837c08000a059920000c23e0e0006c24e3e71c0003c2800111138a0000625f02f850004c1b9140000414e31f0a000104fc1c919e06,
    0x442be04000b845c08001508b810001e09f080005843c1c000b023c0ae10f100000c13e040001827c08000f0c000f030001d0738f3c30000b04f810004e30001c8c0003e11f0338c0002c09f060002c4962000138b7c23e0c001f060001e15f087860003623c0fe06,
    0x2215f020005c22e04000a845c08000906f840002023c0c0005c0ca314087880001e1c0005027c08000b047860007c1c000a056c11e1c0001827c08000c06f820007c1c00120c3c41e1c0019900001e40000f02300e640001c900002e08f0d990000624bc0c790,
    0x2215f020005c22e04000a845c08000906f84000401fc0c0007c266427180002813e040005027c08001c0af82000501fc0c0005c0ce3a7160000c13e040006037c10001b10f07000040df04e819c68000c06f820001224f10000145ba0a31c7880002427e0c0009c62009d08786000681f317e06,
    0x442be040007870000609f020001c12e14001f070001214e147870000609f020000c13e040007860007818000b059c79e18000f830003e0c001f070003609b067870003e0c0001889c50000e1070a7c18003e0c0002414c3251a786000664a315f07,
    0x110af81000320df02000641be040008857c18002c1b6060003a159027089c68000a04f810001409f020002c11e18000388f030001f0ac82580e6400003023c08000706f820003c1c0006016811e1c0003837c10001911f0e000260d30af027c08001a0d48a0001e0b32078a000202380df07,
    0x442be04000787000320df02000442be0c001f070001214e147870001409f020002813e04000e057c10001317e060004e31f0338b0000c08f020009c68003e0e0005c0c634f0e0001c1be08000908cc58000c06b82780ce3c000f8d0000a25f0538d0005033e0fe0d,
    0x442be040001827c08000304f810000609f0a0000c57c1c0004818460e3cf0e0000c13e040001827c0800190938b0001823e0e0003c54e2cf0e0007c18001f060004c47c1c0006843c3be0c000f830001223e1c0002c51e21f060007830000f067860000423e0fe06,
    0x13027870000609f020000c13e040007860007818000f813c49e180004827c08001f0a0007c28000c0f38a0001e20b14f850004e3c00138c00072300006019c7ce30000f850003e3c000a816c2ce3c001f060003816618786000363c919a06,
    0x08857c08001b06981000360d3020003c30003c0c000040b6145167860001e1c0005027c080009059900007c1c000a056c11e1c00138e000260df04000f838000702f033c38001306f820007c38000f835c0ce38001f060006641706786000381f61de06,
    0x442be04000d834c08001b069810001e18001e060002c1671c7860001409f020002813e04000e057c10000c12f070002e0a71f38d0000c08f020004c1be08000988f838001806d02640ce3c00138b000662c000f83542ce2c001f0600066427167860000c3f317e06,
    0x0e06f810001a0df020007c28001f0a00064478180004819c63e140007870001409f020002c11e18001f070001418b047870002808f02000281be08001f070003e04b107870003e140000887c7800190258a7c2800140dc8a0001e08f0cb850007c1ee1de06,
    0x13027870001a0df020007c28001f0a000303f8180004819c63e140005027c08000a04f81000180a716000a03f818000b819c74e2c00138f000140df040007c78001804f819c78001f0a0007c78000d06f819c7800160dc8a0002608b14f850003a3d919e06,
    0x0b845c08000f0e0002c19604000a047c18003e0e0003c44838f0e0002813e040001827c080006087820003a219180001458e0970938c0000c08f020009c68003e0e0005c0c634f0e0005c1be08000b0f7c40001d06781cc88001f1a000082ae0d50538d000681be0fe0d,
    0x5c22e040006837c08000308f810004e30001c8c0003e1190b38c0001409f020000c13e040006037c1000340fa06000040df04e819c6800271e000281be08000f8f0003009f0338f0000c0df040007c78000806f013044e3c001f0c000264332338c0003a22723c8c,
    0x06813c38001606f81000140df02000482ce300006097838002616b819c68000306f810003e10000f840003e20000a017c21e20000f820003e08000c07f03000221c7867c10001f040007c40000e06f023c40001213f060000a0d708f820001e3e714f88,
    0x07845408001906f81000160cb020004c23e0c001606f068002718a839c78000a04f810000609f020001821e08001606cc90001f02f829c700006047810000e0df040004847834000802740ce3a71a0005c1be08000788f870000d14f82281be04001a063c680012209034816648001f07,
    0x3c22a040006837c0800271e0002c2be10000f8f0000a35f0738f0001409f020000c13e040006037c10001e0e0004c0a608f0e0005011e040005037c10000511c8c000100de04f819c70000606f820003e3c000e027c0ce3c000d06f890001708f02cc90001f1ff07,
    0x05057c08000908f810003e0c000f830005836c0c0005008613322f830001409f020001811e040007847c10001e0e000300b408f0e0009c70000c047860007c380003857414e38000f830007c380003057c1ce38000909f8300021219917c18002715f07,
    0x0f0e0006423e04000f830003e0c001f070002805f067870001409f020001811e040007847c10003e0e0001022409f027870002808f020002c23e0800078f7030001b085857813e04000f830000e3df10000680be15f060003c680011083829c68001017e0d,
    0x320df020001423e040002837c0800060c7830003c1c0005043c19e1c0002847c08000506f810004e34001e0d0003c0671938d0003e08000f820001818f12000100cc3cb0cf820003e08000b0e3c48000a0658a7c0be08000f8d0002042616f837c1000361df07,
    0x0d834c08000f08f810001c0df02000182be0c000a88f030000208e837c2be040007870004e380009837c10003e0e0001c0bc0cf0e0005011e040001847c10003e0e0007c09620f0e0002c19608001f0e0003a1732338e000502be0c000142b20cf0538c0002e22723f07,
    0x0d834c08000f0e0009c70000512f830007c1c0003817819e1c0002847c08000506f810001e18001e060003a10f027860003e08000f820007c1c00060a7c23e08000f820007c380002847c14e38001f060003e104187860000823e0fe06,
    0x360d3020003c23e04000f850003e14000208f838000e08f817c28000a04f810002808f020009c68003c1a0005c0ae0a71a0009c78000308f820003e3c000c027c0ce3c000f850003e3c000b037c0be14000f8d0000609f06f850006818b1fe0d,
    0x341be04000787000340df02000641ce30001f070001e19f027870002c0df020009c78000306f850003e3c000f057c0ce3c000f820003e08001f07000664231af820003e08000f8f000220970338f000581b3120009c60e35f040003030438f13f07,
    0x0f850001004f100007c20001f080006c47818000202782be100001827c08000b04f810003e14001e07f030000f0718d7c28000b04f810002c09f060007c468180002033851c04f100007c20000c11f070003c08f0ef840000e1ae140001413e15f08000f03e049f11e06,
    0x1419f020001c33a04000f840003e10001707a8700007022029c5be100004827c08001906f810001e14001e0ef030001e026077c28000f10000cc80001f100003453a04f100007c20001f100006c0be0cf100007c80000f14f85000642df10790,
    0x0f850001004f100007c20001f080006c478180006067c2be100005027c08000304f810003e140003073c48001f027897c28000304f81000180df040007845818000681cc8020a7160007c2000180ef88000063cf12f840000a1b9120003453e15f08000347be23919e06,
    0x7c28000304f810001609f020007c28000c11f070006249f08f850000609f020002c13e04000f850003823c0c0007c09e25f0a0007c18001f06000883ce28000e022c3be0c000f830002623e0e0002013c04e12f83000381b9120007413615f06000507e81e715e06,
    0x1508b810000609f020002c13e040002827c18003c0fe06000180dd086813c38000904f810000611f020003c28001f1f50e0003804c0cf85000160df020003c500027140006413e04f140000c13e0c000308f838001604e04780ce38001f0a000280d608f850003e21d1f38a,
    0x1508b810001209f02000641be040004827c1800160ef880000a1df08d831c08000904f810000611f020001833e100014079c500007086073431e280007037c08001304f830000a227140001c13e05a0678a0004c35f06000c83be3c000f81741ce3c000786f850001f0a000c03bc20b12790,
    0x5422e040006837c08001906f810001e140014079c50001c026067c28000a04f810000609f020005021e080003073c480033247823c4800271e000281be08000f8f0001a0df0338f000120df040007c780017049929c78001c0df0a0001819e04f850005c39d1f38a,
    0x1e0ab810001604b0e0007c20001f080006c47818000c83142a605f080002813e040001827c08000c06f820003c22c0c0005010a05f0a7880004e3c00138b000662c000f011c78e2c000f840003e3c000d84343c63c000f8b0002e15f04f840003c1cc1f98b,
    0x1c23e040001827c08000f0e0002c2be10001f070001c166167870000609f020009c78000f04f840003e3c000786780ce3c000f830003e0c00118af030000e1070a7c18001f06000f838000e027839c78002214e860003c12716f830004e2871ff07,
    0x1c23e04000f850003e111020007c28000c0fe060001818f0ef850001409f020000c13e0400138b000662c000f82cc94e2c000a023c08001f0a000e034e28000d817c13e140003037c10000f1e0004013e0671e0007c58001e0ad829c58001f1e98b,
    0x0f840001609f020002c13e04000f840001823e0e000142bc05f080009c70000b04f810003e10001f0e0002215f0938e0003e0c000f830007c3800030f6c1ce38000f830004e44000781341e644001c910002009f08f83000462fe1d391,
    0x2c2be04000a057c08000a06f81000060df0a000a03fc380007077428e38f120000c1be040007880001e10000f880003e15f080007c10001f040008839e2400138e380be08000f820003e200007037811e200017099c30001f04f840004a29f1ef88,
    0x138e0000611f020007c18001f06000f87000090ec017823e0c0001847c08001b0238f000120b322000f8700027171919c70000604f810001e140019077c78000804f817c28001f060007879818000f011c63e0c001309e488000f14f850004e47317f0e,
    0x0f840001609f020003c38001f08000f8380017089813c38000b04f810004e3c000f840003e3c000f013843e10000f830003e0c000108e460001d0ab817c18001f06000f838000e027839c78003a199860003a15708f830003019f1ff07,
    0x0102787000140df020009c78000d0738b0003e3c0004037809a1e31e0003c40000306f810001e10000f880001a0ce02f840003e08000f820003e200007037811e20000f820003e3c0002857c14e3c001106e458001f04f840007019e1ef88,
    0x1e1c00138f0001e25f020003c13e10001f070001c0471e7870001615f020004c2be040002827c20003e0e0002829608b107870000a04f100001413e10000f8f0001e2061d38f0001e0c000f0870300006025887c1800121398d000340940af830005019f1ff07,
    0x07047c0800271e0007c18001f060007c78000e027839c78000304f810000c08f020005021e08000f070000209f027870000c08f020001821e08000f8f000380590538f0003e0c0001883c4800070af817c1800380d9890003a1030c7897c1800361df07,
    0x0b04f810000604b0e0007c18001f060000c47c1c000e023c43e0c000f844408000f04f810000a0a7180003c78001404e819c78001f0a0007c28000b11f070001620b0e5850003e0c000708f030001202f057c1800190c78c0001619f0af830000827a0ef8f] = some [] := by
  decide +kernel

-- p = 37, a1 in [6, 6]: 455 prefixes, 62 bad tuples
theorem c37_5 : mainCheck 37 6 1
    [0x1f0a0003009e18000c839c60001f0a0001c45c180004093c09619f0a0004811e180019920003e14001f120000619f0b9920000e08f0e000480e640000707e83000071a6012c39e180007840007c480002839c63e10000f90e448000f10f840001c19f0ff12,
    0x3e14000901cc80001f080007c2000180ec900001621f0af840001e180009017c18001f0a000f830001604f853c30002718000180be0c001f060004c34b0e7860003e10001f0c0002009f025849c60002211c89000060550af840000c1fa19f06,
    0x3c09e180006013c30001f080007c200007117060003a08f0cf840001808f0c000240e648000785000181fe0c000304e649f0a0009c60000d0278a0007c30000702300a4427180007c20003e180000879c23322f840002c2b3100003c53e14000212404a61ec0df0c,
    0x0f850001804f0c0007c20001f080001c45c18000706782be100008819c5800010ef820003e14001106cc48000f1528b7c28000c06f82000180df04000503fc18000f011c43e0a7180007c20000b0f989000020df049927c20001311c890002e05f0af840005c4bc0d989,
    0x0702f84000200a71a0002413e0c0004827c180033129060002204908787cc80000c0478600012073240002c4be10000607f8300018028842c51e18000f015c18001e02b83000261fe0c0009c61e28f0c000480be0c000487f86000100938f7c1e64800078bf850001f0a000083963b619f06,
    0x0e1f324000580ce30000481cc90000f0a00048666240001019c63e140007860003e10000f840007c18000a026c21e180001837c10000f14000f830000b0278a3c30001f0800048666240005887c13e10001f0a0001805e04f85000682fe0dc8a,
    0x1804f0c0004c0be14000f840003e10000388b83000030738c7c20001202786000180df04000cc800039200005c11e1b3200003c38000c06f820003e1c00118d3c31e1c000f840003e1c00138c2821e1c000f900002605f09990000144be0cf87,
    0x1c0be100001827c280027180003c13e10001f0c0003e10d0f38c0002a06716000340e6440007827c20003815e0b0001a15224f84cc80001f060007c18001e0c0003c19e18000f830007c30000c027c1ce30000b8b6448001a059905c18003c17f06,
    0x1c0be100007860004e300003017c18003e0c000380bc10f0c0005c09e1c0003043c10003320000e480003324604cc80000c02f830001805f06000f830001d0a5873c30000502f820007c30000e82741ce30000f900003c0c311990000061fe0dc90,
    0x0702f840001e18000c017c18001802f830007c18000e847829e18000e057c100006087820002810f04000303fc300005829c6b212718000180be0c00138b0007c18000f019c59e180002817c10001d0ff0c0003e043069829c68001f160005c0920950b38b0002627a0de0b,
    0x1c0be10000f850004e30000f850007c3000138f5c24e300009013c30000c06f820006640001c900002e08f0d990000140df040007c2800170f7060003604f0cf850000a05f04000f860001704b849c60001f20000240e644a14e850007c19115c90,
    0x1c0be100009013c30001102f840006640001c900000e0cf0d990000120df0a000440be10000a017c28000511f060004c30c0ae843c30001f040007c1000040ff060003a14716f820003e08001388743800071e3897c10001f200002819e25f04000183e419c17c90,
    0x160338c0002a06716000640ce30000c821c58001e0c000480ce2cf0c0007c2800020338c0003e14000487f86000061338c7c2800100538d0003e14000587f058001d099107c28000f06000243fc30000401946be0c000f8bcc40000a029857c18003619f06,
    0x121df0a000540ce2c000f830003e0c000b07f05800081338e9c5ae0c0006847c10000a0538c0001205f08000443f2280009813c49a15f08000740be080004817c2000050ec8a0002c0b32110b3c50001f06000a064e200005012c20e35f06000e8566200007053853e0c001f06,
    0x1e18000f850003e0c000f830007c18000f835829e180007847c10001d02f820004e2c001f060003c067167860004e34000f850003e34000f05c884e34000f830003e340005823c43e0c000f8b0002405f0af83000161cf1bf06,
    0x0e0af830001e25f0a000180be0c00138b000782c00130e6c1ce2c0007057c20001d02f840001205f080007830000a02d843c30001f040007c10000a0ef8d000081671a68a7c10001f04000283be340000887c19c1df040007c58001f02a829c58003619f06,
    0x101ce340000843c30001e02b830001e14001288f83000030330c7c280012027860000c0df04000cc800039200007c1c24b3200000c23e080004847c1000170f7060001408f1438c3c30000302f830004225f0e0007423e0e7180007c80001320f850001c33e0dc90,
    0x1f0a0005c09e1c000c839c60001f0a000844be1c00138b3c3be140007860000a127180007c28003e0c000340ae14f0c0007c10001f04000f830000d0e6823c30001f04000c84be1c000b842c43e08001f0a0003e0940878a0003a1fc0dc8a,
    0x1e05f0a000cc9000050338c0001e10001f120000c3a718f840002405f06000180be0c0004817c1800280df0c0001e04712c853c18000f0e000240be0c000f870001608b0a7870000e0f3220007c3800332228d3c38002613c910002245b0af840006627a24f87,
    0x0b0678900066480003823c38000f08000f8900012071927c20001f0a0009c60001f0a000f860000302f859c6000150238f0003e14001f120003c152059920002407322000f860000b143879c6000141058f0001a1421cf840004e21e25f0c,
    0x07817c280033240005c19e1c0004837c28003e240008489e1f324000301be080006037c1000110af820004c1a7100001c0aa16718786000180df040004c2be08001f12000161cb0d9920001608f10000243fc18000a033c39a20f0c0001457820000f840002e1fe0df12,
    0x7c20001202f830000c05f060007c2000280cf870000e05f06f840002015f040001433e08000f84000241b312000102980b224f840004e340002817c10001f1a000541e64a71a000140be08000f8d00034043069829c68003e12e080003e0cf12f84000722be24f8d,
    0x3e100002833c30001802f830003e10000607f830001c04501cc83e10000f850004e30000f840007c300007877c29e10000f015c18001f0a000303fc18000f829c73e140019910007c30000207cc8ce30001c910004439b099910005819e19e11,
    0x0f840003e1400138c0003e10001f0c0001e1df0a7840000a19f04000301be08000f84000241b312000041be09324f84000140df040007c2800240d9890003e04e0cf850000a05f04000f86000271e8919c60003612e080001809f0af840004223e19989,
    0x481e6480001817c2800060238c000060df0a0002c3e6240000817c2e647324000040be140009033c30000f08000143fc18000a838863e10000f820003e08000887f830001f0a7867c10001f04000e8346200005883c53e08000a09f040001f04f84000163be25f06,
    0x7c20000b047890001e1c000f840003e1c000d841c31e1c000f850001608f0c0007c20003e240001c43e15f080007c18001f060007c6800150af839c68001f060007c38001202f833c38000f1fe080000604f08f83000181be24f87,
    0x3e100004827c18001802f830003e10001f120000e35f099920002a06718000580ce30000f840007c48000f845816648000f015c18000f0a000a037c300003819863e140003827c1800180cf87000100671b18f9c6000141058f0002a05608f850002e1de19f12,
    0x2805f080007c28001f060007c18000c18f870004431f0af830000c10f04000740be080002817c1000120f9890001605b059922c4800080cf820003e1400038ecc48000f087897428001f060003c680008142829c68000e15f090001e09f0ad830002225b0ef8d,
    0x04813c30000504f840003e0c000f83000061fe0c000283e649f06000240e6480000813c30000a03991000181fe0c0006c08a1e61878600004067180003c2800090ff0c0000e06618f850003e0c000607f83000190538d7c18000c11c910001e29f0a000743d431625f06,
    0x0a047c180009039920003c057060003c2800280df0c0000e06618f850000c10f040009c68000502f820003e340006887c14e340005067c10000502f82000481b3120007c14e3e7180000c0be0c000f8d000220570538d0002820f1e0002409c25f0a000206202f31ef8d,
    0x1f08000180be0c0003017c18001f080003037c300003839c63e10000c857c1000050cf820003e10000d06f890001c0318c7c20000c02f830000a05f040003037c300007884813a0e718000140be080007870001414f047870003c41916000481a407320f840004819c22f87,
    0x1f080009c60000c0cf850003e10001f0c0002014502b849c60000c06f820001e1c000f840003e1c00120e3011c10f0e000281be080002817c10003e180001c12242718000140be08000f870003e07324787000442191e0004809614e04f840005c1ae18f87,
    0x140ce300008819c60000f0e000480e640000f870004e30324787000240cf0c0004409e180007840004c1a710000441ba05f080007c10001f040003834e20000901cc83e08000f820003e1c0007017c11e1c000189f840001f04f840007c1b014f87,
    0x2805f080009c6000090338d0001e09f08000f860001f0a3819c60000b025840003a0470e000cc88003c2200048166433220003c30000b02f840007c18000401985cc30f0c0003c18003e0c0003051c19f060007c88001322f83000141fe0de11,
    0x0a017c20000d027860003e0c000f8300078440006819c63e0c0003043c1000271a000140be08000f8d0003c10e0f38d0000606716000140be08000188f8300015043019c64e2c000f830003e340003829c5be0c000f910003614712f83000301b914f8d,
    0x03017c18001102f840001e1c0005017c18001f0e0005c09e18f0e000440be1000138d0001405f060007c680002023856c1ce34000f820003e08001106cc4800071e3897c10001f040007c38000b06f823c3800091e7890001e25322f820002229f1af87,
    0x1604b080002c09610000f830003e0c001f060003a05f067860003a09f080000c0be140009017c28001e180002c13c16718000540be14001991000784400091234286133220007c18003e0c000702be0cf0c0007c8800170b38e7c18003e0df0c,
    0x2718000340e644000f830003e0c001f0c000161df0738c0003e10000e817c10001f08000f860001902f849c60001d02f820003e100005879c40000a027884c89e10000f830003c180007833c30001917f080001405b08f830004228711f06,
    0x600be0c00138c0003c05706000cc88003e1800028566467180001821e080003017c18000502f82000281fe0c000301360e41c7870002e15d04000140be08001f0c0002e0970938c0001e05f04000303bc1800078a6c19e1c000f910003e1231d991000161f419e11,
    0x600be0c00138c0003c05706000cc88003e18000103e6467180001821e080003017c18000502f82000181fe0c0007419c07320f820001215f04000140be08001f0c0000e2471f38c0001e05f04000c04fc18000f857c19e08000f910003c093039910004427e19e11,
    0x3005f060001808e300003017c18000302f83000061fc16000400a80e71938b0003e100007860003e10001f060001e218087860003e08000f82000261fe18000102be11f040007c10003e0c000102be0ca0ef82000222be10000441ae11f04000103e433c17f06,
    0x9c60001102f840001e1950a000500be10001f0c0003a0dd0938c0002205f080000c0be14000a017c20003e180009c7a2467180007c10001f040002833e1c0003894c83e08000f82000581b312000cc94e35f040004451e24000901141e645f040004037c32611989,
    0x03013c3800060238c0002404f12000140e640000587cc480018023099c60e1c000f840001204f0c0007c20001c0fd060002804f0ef840001e14f0c0007c20003a0d188000162070cf840001e08000906cc48000d061877c10001c107890002007120f820007845f1bf06,
    0x1205f08000140be10000f830003e0c000f8d0001e11f0738d0000c10f04000740be080002817c10000f0e0002c11618f0e000502be080002817c10002c0dc900002005f08e82cc80001f060007c68001e027039c680011133900002a15f04f83000541961af87,
    0x0c05f06000440e6480006017c18000a02f830001e1c000d819069e1c000f840000e28f0c0007c20000511f0600038149067867c20001f040007c10001817f060002215708f820003e080013887830000f107867c10002113c8a0001e21e08f820006019814f87,
    0x0c017c18000f0e000180be0c0001817c18001f0e000847be0cf0e0007c20000f0c0007c20003e0c0009c6be10f0c0007c10001f040007c3800110ab847c10001f04000f830000f147023c30002e163880001a05608f820005228d0ff06,
    0x600be0c000b019c60001f0a0007c28000c0df0c000061271af850001e1c0003037c10000502f820003e1c000b833c21e1c0005897c10000502f820003e1c0007867c21e1c000f85000181be180007c0ce35f0a0005c78e20000781182240df0a000486a41b31ef87,
    0x120b7c28000f0e000641ce300006817c28001f0e000540c6302247870003e100001817c28001f080001847c18000f859c7be10000f820003e08000f870001c09b087870003e08000308f830000b1258a7c1000171e3880004e3d808f820007c1b31ee87,
    0x01019c60001d023870001e18000581cc88003e0c0000c71e1cf0c0009c68000902f850000a11f0a0007c68000f0e68a9c68001604f850000e0570a0007c680003028103c3ce340005827c28003e0c0001c74e30f0c000648ce20000f83000301dd1bf06,
    0x3a0470e000240be14000b053c30000f06000743ac180008813c3be0c000e817c1000030338b000180a7160003c3cc180007842c39e180005847c10000f02f820001e340008841c14e340007817c10002511f060001804e107823c30001f233880002604b0af83000241810ef8d,
    0x3e0c00078700024073200007c18001f0e000302be0cf0e0004408a10f14000280be14000f830001e340000847c1ce34000f820003e08000f870003e08a0c7870003e08000906cc4800261cf857c10002311e100001625f06f820000224f0ef8d,
    0x0f0e0009c680012027890000a04f120007c3800130b38d3c38000d02f840003210f0c0000c23e0c000f870000c04f0c7870003010f0c0000c23e0c000f8d0002e10d0d38d0001e08000906cc4800110aa847c100023114890001e14214f820001637312f87,
    0x3c3000090338d000200a71a0003c18003e0c000200ca35f060009c60001305991000180a71e000f830000b0f30c3c30001f0a0007c28003e18000680ba167180007c2800030ef8d000360601730e7c28001e1ec88000280510af830004e2331ff06,
    0x640ce300004817c2800060f38d0001e0c000487f86000080328d7c18000a0538c0003a05f04000440be08000f060003c10d027860001e105040003c0be08000487f86000271ef857c20000f02f82000302a7100004c23e0a71a000384f220000f817c18003619f06,
    0x7c180016027890001a04f0e0007c1800110f9890004c3e71cf830001412718000740be10000f830003c180007833c30001f040007c10000d0f1890002616718f820003e0800048a7c38000f0a5877c10000f14f090003a11f06f820003e1e015f06,
    0x7c180001027860003e14000f83000502be0c000680be15f060000c09e180005847c10001f060000c3fc180007882c13e0c0001847c10000f02f82000181de0c000cc8c638f0c0007c28002112f870003e0671af8500004279200006c0bc15f06000844901fe0dc90,
    0x0f830000204f0c0007c28001f06000303fc18000d017c2be0c0001819c5800271a0007c18001f1a0002c11e21f060000c23e080007817c10003013f0600006057059919c58001f0a0007c68001f044859c68002e16e080002c0570af830007c1b31ef8d,
    0x7c1800030338b0004e34000f830003e340002897c2be0c0007860001c05f080007c18003e0c0007421e28f0c0007c10001f04000f830001904e843c30001f040007c68001b08a857c10000c126080002a04f06f820006625f1bf06,
    0x1e02b830000c05f06000342ce300001817c18001312f87000360c71a7870001e180001817c28001802b830007c180006053c51e18000f820003e08001f060006241f087860003e080019097c3800100878a7c10000c1198a0002a11b06f820003c1e915f06,
    0x180be0c0003017c18001202789000180e716000743f82c00138f9c74e2c0007860001210f0e000140be0c001f060003e104187860000621f08000140be0c001f060001221d087860001e08000287cc4800190a1877c10001c107890001a0c516f82000382f313f06,
    0x1f0a000180be0c0008849c60001f0a0009833e1c0007865c1be1400138d0000c047180007c28001f1a0002050c05f06f850003e08000f820003e340002813410e1e71a0007c10002c0d9890000e3e518f82000042391e0007408e15f04000483161dc18f8d,
    0x190738c0000605f0a0004809e240005837c2800120f9890000815d0738c3c48000302f85000320df08000140be10000307f830001806e815c29e18000c837c20000502f840000a23e0c000040ae1671878a0001e08000906cc48000d061877c1000061e7880002410b14f820003e37e0d989] = some [] := by
  decide +kernel

-- p = 37, a1 in [7, 18]: 1365 prefixes, 59 bad tuples
theorem c37_6 : mainCheck 37 7 12
    [0x0f850003e14000901cc80000f080003033e400007887c20001f0a000180be0c0004817c1800070d70a0001a09706f850000c05f06000240be0c0005869c380003027877c280009047870002a1aa14000300e44031678a000702330e000c489625f080003851e45817387,
    0x0704786000240b3240001c0ce2c0007840001619f160001c61625f080003c280033200001c13e0c000f900001e29f0a000600be0c0003827c1800140cf8b0001006716f850000a05f060007c80001d02f83cc80003e249870000625702f84000421e324f90,
    0x1f0a0007c280012039900001e100006067c80000f10f840003e140006037c100007047890000a1b912000381be09f0a0009c580002047890003e2c0006857c14e2c000a829c78001f160001c1424490f38b000242730e0003c48809f080003861619620f8b,
    0x0f840003e140008823c50001f08000d854e1c0002827c2be10000f850001804f0c0007c20002210f86000060550af840003e0c000f830000e1df0c0007413615f060007c18000310f860000e2a718f83000542730e000284be11d06000588421cf0dc89,
    0x3e100009017c18000602f830003e100006067c80000f059907420000f0a000580ce30000f840000a18f180002031a11f0a0003c50000b02f830007c28000f03300be140019910007c28000f011c61e28001c910000c09f099910006237e14791,
    0x7c20001f0a000180be0c000f840000e1ae140001c53e15f080007c2800050cd820003e10000286e448001702f857c20000c02f830000a05f040005037c280007812c4be140002817c1000010df0a0000605b078909c680012139870003e0cf12f840001e2df21f0a,
    0x3e10000f850006640000f840003e400007877c26640000f85000162a7160007c20000b0c58b0002e05f0af840003e08000f8200072240003836c2be08000f820003e40000587945be08001f090003c092087890007238e21c89,
    0x0f840001209f06000600be0c000f840002819f16000c490e2df080001431e280004823c50001f080003c37c2800130b1c63e10000f015c18001202f830001e1be140007c28000704f83000181be14000541920671f38b000061cb1e000848ce31f08000e475225f17e0f,
    0x1c12e100007827c20000f027860001e09f080001c3be18000e047c09e28b120003c2800100538d0000a05f080000c3e6340006083c0be14000681cc80000a02f840002421f0c000480ba11f0a0003c18000c0d98d0000a0651af830003c2730e0005c10c11f06000cc4362f614f86,
    0x7c28001f0a0007c18001f06000883f224000681742921df060007c20000f140007c20003e140001c12e15f080003c30001f080007c30000402f857c20001f060007c30000f0478a3c30003919f090001c09e08f830001a33e14f86,
    0x03825c20001302f840003e0c000f83000061f31a000441061e11af830000c19f080003c50001402f840007c2800130bcc89e28000f81cc80000b0278400006433100007c28001f06000f850001f0700d3c5000320ec910001c2271af83000362f31bf0a,
    0x1202f830001e140009817c18000b02f83000481cb220007819805f0a0007c20001d02f820003e100003077c300016046867c200013043860003e100008887c30000c02f027c28000f02f820003c280001113c5000220fc910002c0b322f840002e19011f0a,
    0x0a11f060001833e10000f015c18001202f830001e1be140007c2800140878200066400002817c10001f200003821a0b3200003c33e080002817c1000090df0a0000e19f048043c48000302f830003e4000120d480b60f320000304e61c0005087c0be11506000cc4044670eb90,
    0x3e100003017c18000602f830003e10000a86a85000150ae837c200033200002429e08000f840003e400009817c266400006017c18000502f820003e40000b856c1e6400007870004e1c000e852c11e1c001c8700066497087870002a19d16f90,
    0x7c20001802f830003005f060007c20000310f860001e29f06f840001815f04000282be08000f84000081fc1e000343ce3df08000180be0c0002817c10002110f860001c29f0af830000a05f040003c58001306a829c5800210fc8f000162271ef84000164620ef8b,
    0x1f080007c28001f0a0007c20000b0d9880000405f0af840000a19f040001433e08000f840000619f160009c59e1df080007c28000502f820001e400001817c1e6400002817c100039133870003608316f85000442390e0000c4360cb0ef840001e1831af90,
    0x7c20003320000341be14000f840003e400009817c26640000a017c280027160007c20001f160003834a3df080007c10001f040007c80000a067897c10001f040007c58000306f829c58001811c87000464a71ef840002a19f17387,
    0x0605f080009c58000f0c000240ce3c000f860000c3a7167860003e14000f850000a09f08000103f83c000f84cc81e14000f850000a09f080007c58001104f859c58000f060007c30000a029857c1800320ef8f000100671ef830002221d16f86,
    0x1802f830000205f080003c28000502f84000181be140003c0c43df0a0005021e080019900000a05f040007c80001f04983cc80000f0cf820000a05f040002c34e1c0000819c5be08f140000c0be0c000f900002641f0a0001047c1c0009819c63e10d060008442a19f21387,
    0x0f080005813e140006027c28000904787000702330e000448b615f080002c0be140008023c4800160338c000742670c0008c78639f080007c18001f06000684ce1800058a3c4b60c000f83000142730e0005c09e25f060004c3721c0002822834e31f06000f044e1ba13987,
    0x0f080005813e140006027c28000904787000702330e0000c2e449f080003c0be140005017c2800150338b0003c3a70c0008860639f080007c18001f06000e488001e04603cc88001f060009034e2c00028f7c2be0c000f910001a0ce0d9910004e19f1dc91,
    0x231cf850001205f06000240be0c0009833c38000a139870003406118f853c3800110af820002615f040002c11e20001b128c30001f08000140be080002817c1000260de080003e1471af830000a05f04000784e61c0007815c1a608f0e00078466180001028c5a644f14000d896820b15987,
    0x0387cc90001f0a0007c28001203990000061f3200003c0b60df0a000480be08000881cc90001202f820006c4a30c0007c20001f0a0003c40003c100001c13e14f10000140be080014129c300011042095c1be14001f080001619f067880004c1b321e08,
    0x120df0a0000c1be140008831c48000d0738b000242730e000100ce3970b992000120df0a0000c1be140006833c400036251860003e10000f820003e08000a09f04000020c7837c2be08000f82000702670c0007819e25f04000304721c000f818084c35f040001837824e1ee08,
    0x7c20001f08000140be140001019c60002a139870002814f12f840003e100004817c28003322000e488001f0810acc88000b02f850001804f0c0003044e18000a829c73e10000783000182670c0000c3b015f060007c88000f0cf83000723070dc91,
    0x1f080007c20001f060007c1800070dc8c0001004110b847418001f08000140be080002817c1000310fc910001e14f14f840001e240002817c10003e120009c71e10f120007c18003e120004818a0621a789000401b91e0001850e371227830006243919f09,
    0x1f080007c20001f060007c18001d1d9870002009f08f830003e10000f850001804f140004c38e280002027c2be10000f8500032067180000c362300003897c2be10000f830004a18f140006413815f060003c880027199910004c18c11c91,
    0x7c20001f080007c18001f06000e48800060ce847c18001f08000140be080002817c100012139870001e14f14f840000a05f04000140be08000f0e9c30001f0538e7420001f06000984ce2c000b82384be0c000f910003c08d079910004826717c91,
    0x240be0c000a053c48000502f850001405f06000484e61c000f857c1e6440007840000605f06000240be0c001306f0400011029917c20001f040007c10001413e080003e09f080007c1000240c78a000181470ef82000701f3140001c56645f040008037244f15e08,
    0x0f02f85000060df0a0003c480005039900007c240007819c71e240007840000205f0a0000809e20000907f040000f10f840000a05f0a0002409e2000018af040001806b857c20000f04000f848000102b857c10001e119860002007120f82000481be13e08,
    0x3e10000f840000604f120000c79e1c000509cc3800332538f7420001f080007c28000302787000062b30e0007829e1df080007c2800051138f0003c2670c0002c4be15f080003c180038133860002e08e10f830007c1f90c0004c08e3df060001436642317987,
    0x3e10000f840003e0c000f830003c2670c000104be11f060007c200003027890004e3c00078f0003a05f0938f0001e140009019459a1c001512cc38001502b047c28001f060001c37230000b81581be14000f8f0001e09f0738f0006c4a50c78f,
    0x1f080007c20001f060007c1800050d38b0000a1df08b830003e10000501cc8800020338b0000a18716000480e649f080003c28000d0338f000061cb1e000540ac11f0a0007c18000c11c910001e29f0a000185f2180005826008e2df060009c32441c1d38b,
    0x183be0c0001899c78000f0a000185be0c0001872c780012027897c28000f08000140be080002817c1000230de080001005b06f840000a05f04000140be080011063c5000110238a7c20001802b83000441bc100001811a0df0a0006437228000801641ae08f100006474e18f1fe08,
    0x07827c20000f04f840001a04f0c0001c39e180006099c30000e025049c71e18000f850003e140002879c68001e139870003a1271ef850003e140001019c6800200fe0d0003e1261cf850001608f0c000304ce18000b849c73e14000e0df030001f06000b848a3a30fe0d,
    0x0b0c5840003e14000f850001e0c001090cc38000b08c857c18000502f820001e240008029c78003e120006c24a2cf120007c2800271a000f06800070ae829c68000f02f820007c240007863c29e24001f0d0000621e04f830007c24a15e0d,
    0x0f04f840000a05f08000280be10000783000401fc1a000400ce39f06000500be100005812c20003322000e488001324f84cc88000f0a0004414e340009073c50001c04e047c2800170538b0003c39c100006c10c11f0a0007c88000f0cf83000583720fc91,
    0x1f06000280e6440007850003e0c000608e488000f14f850004e380002817c10001f060007c70001f063879c70000502f820001e05f040007c70001f059116024e380003815c10000c139870002405704f85000041b9200001c6e641f060000897233320f8e,
    0x3e14000f850001e240002019c78003e12000985b614f120007c20001f080001c09e280002863c5000050ef857c20001f080001c09e280011063c50000702f857c20000f04000f8480004067097c10001d1f9860000818f14f820002e38f1fd09,
    0x0f840003e100001019c6000050a38f000182390e0006809a1e718f840003e100019910000204f0e0007c88000c0af84cc88000c027860002408f0c0004846618000f829c5be100007830003e440007867c1800140fc860003006616f83000323d723986,
    0x3e10000f840003e0c000f83000743330c000742ae11f060007c20000502f820001e1c001c8700066497087870000a05f04000140be080019063c4800021d38c7c20001f060008431e240003883c4be0c001f070002e0e51a7870006219e21c87,
    0x0f840003e10000f830003e0c000f910001e0d9099910003e100002817c10000f0e000e438003324b843c38000502f820000a05f04000883722c000b819c5be10000f830003e440001857c1e644001f070001205e06787000722f215c87,
    0x1f080007c20001f060007c18001f220003c1b2133220007c20000502f820000a05f04000304721c000a810469e1df08000140be0800138b000722c0005889c7be10000f830003e44000d851c4be0c001f0b0001425f0738b000723e61dc8b,
    0x0383cc880012039900001405f060003c3800390e0004819a263207870001e100004817c18000902f830003c2330c0002019e29f080007c10001f040000c4fc20000f827c20001f04000b846618000703cc8be08001f07000080df047870000e36315c87,
    0x0f840003e100019910003205f0a0007c88001b0828ccc88001f08000140be0800138b000722c0011927c24e2c0002817c1000271e000e4780016027849c78000f02f820003e44000f024c0e644001f0b000220671f38b000221f91fc8b,
    0x480e6440006878c78000302f830004e2c001c8b0001e0d32338b0001e100001817c18000302f83000242330c0000c18645f080007c10001f04000304721c000f827c20001f04000d04661800078a7c1be08001f0b0001815f06f820007c20f13c8b,
    0x0a05f0a0004409e1c0019900000605f06000f880000f03992cc80000f080003c40000302f830007c20000601781be10000f820003e08001086e438001f04f840003e08001f080002c0db04788000581f90c0005819e25f040000834629221f08,
    0x4409e1c0006839c580005039900002404f120000c4f21c00118fcc84a2c0007840000404f100002409e1c001108e438000f10f840001204f100006c2ce2c00108af84000110b38f7c20000f040007846618000801c483e08000f07e43000271af82000661ba11c8f,
    0x05817c20000b02f840002408f0c0000c71e18000a07e430001b025049c7ce2c000c815c20000504f840001421f0a0002847c1c0008013c21a2671a0001413e100003815c28002114f070004641f099910001609f0a000884f218000481682ce2cd0c000706f818000f830007c4be0f98d,
    0x05817c20001902b840000c15f080003c18000d1198d000260471ef830001e1c0002817c100018047890007c1c0001067021624f0e000140be080007817c10003e0e0005c0a640f0e0003c0be08001c06cc48001b0538f3c48003e1b3880000621e04f830000622721f07,
    0x0f830001e1c000b013c48001f06000f83800170728d3c38001f080007c20001f060002447218000a857c23e0c000f820003e08001f070003011f047870003e08000889e430000d02b047c10000711e060003e04e14f830002c1f915c86,
    0x1a02f850001e1c0006817c28000e0af830007c1c000081142ba0cf0e0007c20001f080003c500039140009063e10f140007c10001f04000f838000406f823c38001f040005c78e2000138f6023e08001f0a0002805b0478a000721b923f07,
    0x2408f0c0001413e100002827c20000f06000603f218000e023c23e0c00138f00004067160003011e18000f8f00012043167049c78001f0a0007c28001f1e0000848a2a718f850003e14000607f85800322138b7c28001811f060001e19f06000803f245d1fc86,
    0x01019c58000c0ef850000c05f0a0003c18000c0ff0b000100671ef830003e10000f840001e18001c860002209e087860003e100007817c1000140e7880001a25d04f840001e05f04000303fc2c000581243ba09f08000f830001f02f830005c49915c86,
    0x0f830004e3c000f850003e0c000f8f0001619f0af830000a05f04000140be08000f83000181f90c0003c33809f06000140be080007817c10001f1e0007813e0671e0007c28000411f070001c0480e3047c28000c0df0c0000e05f0af830003e3cf19989,
    0x7c1800020338b0003e14000f830000c2f90c0003453e15f06000140be080002817c10001f06000d83f2180007869473e0c0002817c10000f02f820004c1f90c0007c13e127160007c28000411f070001c0480e3047c2800020dc900003605e0af830007c4be0fe0e,
    0x3e0c000501cc88001f0a0007c1800190dc910001a29f0af830004e2c0002817c10001f06000f858001f04b039c5800271e0003c0be08001f0b000220671f38b0003e14000f8f0003008502f859c78000c1198d0002c0570af83000702b90df0b,
    0x0f850000605f060006008e3c000f850000627e0e0001c3ba0df0a0007c20001f080007c2800190dc8a0003c0dd02f840003e08000f8200070187100005819e25f040007c10003e0fc860004e3d808f820002c20f0c0005c2ba05f04000e434642814788,
    0x06817c2800271e0004809e240005837c28001f1e000301961671738f0003e10000f840000605f0a000f83f21800118c3c53e10000f840000a05f0a0007c78000b02e849c78000f04000783f21800138d7c1000220dc890002a14d14f820005219e16f8f] = some [] := by
  decide +kernel

theorem sorted37 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 37 / 2 → Q 37 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 18 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c37_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol37 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 37 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 37 ≤ s * x i % (7 * 37) ∧ s * x i % (7 * 37) ≤ 6 * 37 :=
  solve_of_sorted 37 (by norm_num) (by norm_num) sorted37

-- p = 41, a1 in [1, 5]: 5795 prefixes, 49 bad tuples
theorem c41_0 : mainCheck 41 1 5
    [0x0e2df04000582be080006023c480009167890000a233120007c08000308f820006650000c839c68003e28000101b80a71b994000060df040006c24e34000386e468002324b849483e080009033c48003e280001c21e27328000a86e61c000386947161cf1200080a4a1a91b989,
    0x0f020000c23e080005847c1000060838c0000e1b9180001c2cc31f020005c19e080001837c1000050af830000e1f91c000582ac09f02000541be080002847c1800070dc8c000060dc059129c60002722000f088001706f829c88000f220003c4be0e7220001044e19e25e11,
    0x1e040008859c78000907993000021671e0008c3f83c0006832c4be04000f820003e080001853c4000211b3880002814310f810003e08000f840004a19c1e000c89be11f040007c2000050d3880000e13326f82000221b9100009c81e21f08000246461f627388,
    0x3e04000f810001c0df0a0003c23e14000186e468001d0b30d7c08001f020007c1000190738c0004a1b918000cca3e09f020007c10000908f85000441f91a0003c42e09f02000281be14000f12000020dc059920003c3330c000281be1471338c0004e1c20df12,
    0x0f810003e04001992000320e718000f890000616f81cc90001f020001c21e180009033c300020153860001e19908f810001e080004857c200012159890003e05f04000641be10001f120002012224f82000261f30c000382ce367187860007c49119386,
    0x3e04000f81000120f324000344ce34000307f07800140738f0493e04000f81000260f324000242be10001b128c30000f108927c08000f06f840001215f080001c3783c0001069c7aa107020001c1ae10001e129c38001f04000d86f220000d852c4121df08000c894a1a919e0f,
    0x078100066500005847c10001d0a78b0007c500009947c08001d06a820003a0d5040003c480033120005810c25f02000501be080006057c18003e28000741be0b3280001423e0c0002879c300011087839c69e18001f090002e0cb0c789000422be29989,
    0x3e04000f810000a15f080001443e10000f14000280df099940003e04000f820001418f160008c3262c00078b7013e04000f82000060df080008c4262c0008823c5be040004837c2000070dc8d0001421508f820001e2fc100000429a19f0878b000623640df14,
    0x1f020007c08000b04786000080e7220001444e18000787cc93e04000f8100066500001847c28003e28000382961da04b810001e11f040000c23e14000388f0880013091916413e040007037c28003e280004018a173259940003043c0c0001c1ca466203860004a23c29e11,
    0x7c08001f020005023e0c0004847c18001e253860000211e066897c08001f020007c1000030878b00042233160002c5b409f020007c10000d0af83000662650e000182ae09f02000183be0c00090acc58000c079923433e08000791000200c5153910000c1b117e11,
    0x0f810003e04000f830003e0c00088acc4800050af837c08001f020007c10002722000f08800060ab827c08001f040001424e3c001206cc48001008f827c08001f06000903f83c0008847c1be08000f91000240ce13391000462f313e11,
    0x1411f020006423e04000f830003e0c000386e460001c0a7817c18001f040007c1000070e391000462bc220009473e05f040007c1000040cf840000e1b9180009c60805f040007c1800240fe0f0003005f06f82000521f91e0006c2ce35f06000843344fc1fc8c,
    0x0a11f020001c63e040005813c30000f0a7860000a1e70c0000c1161e51a7860001a09f02000cc9800130938e0007c4c0005824c0c43b3260003413e04000c859c7000250fc8e0001808d127889c700017087860007c4c00020478136073260001c77818000f830005c4f819c8e,
    0x0f020001414e300003829c60001106789000641b912000201ce45f020004c14e3c0005077c20000a06f840002a3f30e0003c13e040009829c60000f16000f0580001043069c61e2c0002827c20003a199860001a09f0930f9c60001f160001030a10f1078b0006828b23e0b,
    0x3c0800090678b0000c0e71e0004419e24001906e4480031243867c08000a08f850003608f0a0006413e14000987e448001b066057c080027180005013e14001f0c0000209d0710f9c60002722000f8600008053919c600039220001c4060c7173910007c31911c89,
    0x1e040001857c1800120af830000611f06000a86e6180007050c43e040005057c10000b0af820001e24001c890002008e12f81000280db04000281be08000f0d4c30001508f831c39e080013900001e40000a836814e40001f090003c0e3207890003c37c17c89,
    0x3e04000f810004e30000382cca0003e18000085120cf0338c0003e040003039c78000f16000f058000f12d013c58001f080007c20000f1f9870001009f08f810003e10001f0c000204db083879c60001f160001410e14d0878b000241be19e0b,
    0x1f020007c08001d04f840002408f16000e04782c0005086010e2df020007c08000a06f850002809f0a000403782c0004866c2be040005037c28000306f85000421e3280003c28e25f02000441ce44000f0c0004434f0938c0003a2f90c0001c43e1602078b000441b129f0c,
    0x3e04000f810002615f060003c58003c160009873e04f160007c08000308f820000611f04000c033224000d04cc93e04000f035c100003047890003a3b30e0003038e21f02000181be0800018ef86000060ae037014e38000f8b0003e08f1078b0007c3151de0b,
    0x3e04000f810003e0c000f830000e3b30e0001078c31f06f810003e040003077c28000f14000f050001004f813c5000271a0001813e14001f0d000403010cf819c68001f06000f868000f073919c68003e140002814c40b0678a0007c3430fe0a,
    0x7c08001f020009c68001308f830007c3400078a3c0ce34000f810000c0c7180004823e0c0018869c98000e0f094cc9be04000f850003e14000f0ce440000d0ef857c08001f0a000f868001b0a7839c6800310de130003e0cb12f85000601a727f0d,
    0x0f810003e040005837c28001906b85000222730e0001c19e1df020007c08001d0af840003a0df080008c378280000862c29629f020007c10001f0400064478280009031c53e087020007c1000120d9870003e0dd0af820000c2790e0003c33615f04000e86401b912987,
    0x3e04000f810003208f0e0001413e10001086cc3800271938e7c08001f020009c68001406f850007c340006037c0ce340001057c2000190a38400052279100009c83c15f020001413e10001f0d0003a1271d38d0003423c0e0003011417328f84000722571df0d,
    0x0f810003e0400138e0001811f060007c70001804f819c70001f020009c68000308f850007c3400028a7c0ce340004857c18000f10000e440000c067813c40001304f830007c340008029c74e34001f080003e0cd0e788000401ba1bc88,
    0x3e04000f810000c09f0a0005813e14001e0ce440001f0a3907c08001f020004c14e300002827c2000310de0b000360cf16f810004e3c0002827c20001f1e0007c09e1671e0003c13e10000f8f000360ca1538f000381a7160000c23c1450c78b0002418f22f8f,
    0x0f810003e04000c031c78000c053900002c3f30c0003c34e3df020007c080027180009c88003e180004013e067220007c28001f0a0008839e40000a033c2be04000f850007c3000040a7c2ce30000f910003e14e0f391000261da18791,
    0x0c847c08001908f810003e0c000f830001e380008831c0ce380005027c080006047810001e1c0019870000a25f027870002808f020002c23e0800060dcc30001f045893833e04000f830005c33c14000780bc09f060007c3800080af833c38001f1d987,
    0x742be040005037c08000f06f810003411f0600078726180007056c0be0c71e0002813e040005027c08000c053900007c339120007c2be0a7180005011e040003037c10002819e0b0003e0d704f81000160cb04000307e61c0003016c22e0a71c0002c91e1c0002047c12e0cf160008c32c32524790,
    0x0f810003e040002833c30000407391000282390c000c891e25f020007c080007047870000a09f08000b04721c0005855813811f020003c58000504f840003e2c000d045c09e2c0009023c30001f160001839e18f16000b03f818000e836413212722000e439430f17c86,
    0x0610f0c000cca000150ab810003c09d0a000f8a000222278acca0000904f810001e2c0005823c30001f160002c49e18f160002413e040005823c18003e28000305240f3280002c11e0c000f8b0001628f1278b0003a3860c000107ba09f0738e0003e2f629c86,
    0x1419e1800199400016067180004411e18001f140000e0cf0d9940000e08f0e0003c580012047860003e2c0003073c31e2c000f840003e10001f140001809f099940003e10000f8b0001a10b0278b0003c1da0c000041be08e0cf840003849f17c86,
    0x66500004827c08000f140000814e34001f0a000160471a78a0001209f020002413e040001833c38003e280007411e073280001813e04000c023c3800090dc870000809f029939c68000f0a000f850001c06b017c2800260cf870000c08f0ef85000721871bf0a,
    0x1611f020000c13e040005827c08000f04f84000221f90c0004413815f08f810001209f020004423e040002827c20000f160003829604f160007c18001f06000184f218000f013c53e0c000f83000784c000f026c0be0c0007930001e11b07993000121f80cf8b,
    0x0d834c0800060ef810000a0df020003823e0c001b09e430001b039923c48000a0af810000a0df020003823e0c00078b000044cf160007c10001f04000584f218000f01cc93e08000f82000342790e0002c2b010712f82000261be220000428e18606f82000421ac24f8b,
    0x0d08f810000604f120002c09e18000783000121f90c0002421c05f060003c50000b0af810001a11f0a000f850000808e821c69e280005857c08000508f850007c28000c843c49e280001843c30001613486000340810938d3c4800070fe060002411f0af830005c26e15c86,
    0x3e0c0007890000c11f020007c18003e120000c2ac10e067890000c11f020003c58001f060007c58000702e833c58001f040007c10003e120003853e08f120007c10001f16000188be08f160001833e3c000086482be0df04000e03321c117f09,
    0x101ce440008857c0800110af81000120b32800060878180001819c8cc40f0c0003c22a040007845408001204786000581fc0c0003011611f0278b0000e11f020003c13e10000908f038000102f04302e6500007827c2000281138b0002e05b0878b000241fe0c000641224d10b38f0007842717e07,
    0x05899c8800110af810002215f020002416650000691f038001f0a5883c4e6500001827c08000304f810001e18001e060001a2e3221813c300027200001413e0c001f10000140c508e819c80000504f830007c400001857c0ce40001f060004e3e71a7860007035e21e06,
    0x0c89e180008857c0800110af81000120b32800060878180001819c8cc40f0c0002413e040004827c0800030478b0003c20c0e000600880e7227860001209f020002c11e0c000d08f038002620b819c70000b047830000c27e100000c10e3df067880001c1b9160006810e1722938e0003e47e11c8e,
    0x1c0df02000581be040003019c800009059940003043c0c0000c0e6512253900001209f020009c88000c047860003e440009849c64e44000f850003e14000908f038001d029937c28001f0a0007c88000f0ad819c8800150ff06000644e718f85000264732998c,
    0x08857c08000f08a810001e115020004811e1800120bf030000c045847c09e2c0001827c080027220001419e18000f91000100810cb839c88000b04f810001e1c001e070001e11f067870002c09f060007c88001e08f829c88001f0e0007419e2cf0e000a04423bc0de07,
    0x101ce440007845408000f08a810002408f0c000b03f8180006022c23e04f160002413e040004827c080009147860002823c0c000580822b3247860001615f020001413e1000188df038001604f050c69e1c0002827c20001913f080003a14b167880007435e0c0009c6a414f0e000308d81f91be06,
    0x080e7220005809e1c0001812c5800070a78b0001e27c0e000581cc4510278b0001409f020002813e04000786000781800078a3c11e18000f840003e10000189f03800061af827c20001f08000644fc200013915c13e10001f060002209e08786000162bc0fe06,
    0x090cf810001e18f020007c20001f08000c03781c000106640c651f080002413e04000788000220e71a000f840000204a810c69e200005857c08000904f85000681991a0005813c1431a7870003e10001f08000140d5026843c40001114f87000220e71af840006633329f08,
    0x3c22a040001827c08000b04f810000a09f06000503f8180000841c63e0df020002413e040005857c08000504f840006237c0e0005813c1431a7870001c0df020002413e0c000208f030001f066853c48000504f840003e24610000240be10406789000181de0c000542ce3cf0c0004c63e25611e06,
    0x07845408000904f810002804f100001413e10001a066468000e04e841c33e040004827c08001f088810001e1c001e070003e0f3267870003e14000f85000682340c0005c09e21f0a0007c28000915f080002c098027883c28001f0e0008c63e14f0e000b036235211e07,
    0x0609f020002413e04000f830003e0c000c0ef030000a053917c18000904f810003a047120000c13e14001607f030000408d813c49e180007880002c0a71a000f840000f0af813c40001f06000f840001f027857c1800060ff06000320a71af83000581fe11e06,
    0x341be040006837c08001f0a0007c28003411a060001c11f02f850001409f020005011e0400138d000723400018e5009e2271a0009c88000a06f820003e44000c027c0ce44000f850003e44000f03780be14001f0d0003614c0f38d0001819f23c8d,
    0x442be040013910000609f020001c12e14000f9100014163184819c88000304f810004e400001827c28003e200000c2be067200007c18001f060007c88001602b839c88001f06000f880001f0478a7c18000b0dc8a0003c14f14f830002647e21e06] = some [] := by
  decide +kernel

-- p = 41, a1 in [6, 20]: 3060 prefixes, 41 bad tuples
theorem c41_1 : mainCheck 41 6 15
    [0x0482cca0000f027860003e14000f850000827e0c000148645090cf850000608f160002c11e0c0005823c18000e0dc8b0001e28d163833c3000271c0002413e0c000f8e000360e7221049c70001f0a0007c70001308f059c700016173880001e21708f850000c19d1dc8b,
    0x0482cca0000f0c0000c13e140001827c28003e0c0004c0ce3cf0c0000c11e2c0008819c70000f04f850000a239160006810e1722938e0003e0c000f830007c180002011c71c08f0c0007c1800110e78f000061f328f830003c31e16000440822a61ef830002e3871ff06,
    0x242665000058b3c30001a08f830003411f06000383722c000583182e45271c0004809e18000b813c380011033900000a27e0c0000811e173289920000c0df04000181be08000b87c830001f0438e3c30000b065820001821f0e0005c16650f0e0004494e20000a017c12c0cf16000b86be1f115390,
    0x1610f0c0002841e180002817c20000502f840007435e0c000040bc1661a7860002404f0c0003c38000c06f820003e1c0007863c59e1c0005037c10003324000e490000d07994cc90000502f820003e1c000f017c29e1c000f920002c05b09992000361fe0dc92,
    0x00813c580012039920001e1c000901cc90001f0e0005c0e448f0e0003c30001f080007c20003e0c0001443c10f0c0007c10001f04000f8300006147823c30001f040007c3800110ab847c10002e173880002215708f820002c1f817f06,
    0x128e3c5800110338c0003e0c000f830003c180007833c30000f099920004e340004817c28003e1a0007c2e64a71a000240be140004817c2800110fe0c0002e09f0a38fcc90001f06000f868000308f839c68001e19388000060b324f830000c1ce1bf06,
    0x0a0671a000440ce30000f830003e0c000987f86800271a3917c1800060ef820001a05f08000340be1000090dcc50000b039927c24e34000e817c1000050338c000341fc180001c0ce3871f38c0003e0c000387f868000b024849c6ae0c000a8c9c40001a022882423e0c001f06,
    0x03817c20000b047830004e380009817c20001f1c000141aa04c0d38e0000e04f0e0003009e1c0007850003419f0e0003c53e14000f015c18001202f830005819f0e0003c1a64cf0e000480be0c000f8e0001e1df0738e0006223926000581b405f0a0005030c23826f8e,
    0x3411f060007c28001e02b830003e14001106f09800100938e7c280011039940000c0df040002c19608000e069c80000403390cca4e380007870003e14000f87000300a7207870000605f060007c38001f06b823c38001d219880002e0a720e85000182071ef87,
    0x442e6500005017c2800070d9940001e10001506f8a000122928c7c2000271c000180be0c0004817c18001f1c000241120570738e0001e1c0004817c18001f0e0002c11614f0e000440be0c000f870003a083261863c38000e15e08000380d40af84000301971cf87,
    0x1f08000180be0c0003017c18001f080009033e38000586cca3e10000c857c1000050cf820003e10000606f8a0001b0b8947c20000c02f830000a05f04000c033e380009056c1b40b328000140be080007870001414f047870003c23e200007c09a0c504f840005037e0cf87,
    0x0502f840001a073260007c28001f0a000a037c34000081701c63df0a000301be080005037c10000502f820007c34710000cc91c0de0538d000140df04000140be080007870001809a087870003e14000c0664900014025837c13e14000588f090002618b847c28000f1cf87,
    0x345be14000d833c58000f127850001a05f0a0003c38001b067813c38001f080000c0be14000f84000122fe0c000140ae0de0af840003e08000f820004627e0c000204ae11f040007c10000911f060001a052247867c10000926788000664db08b820002c51e0cf87,
    0x7409e1800138e0000420f0c0003c18001f1c0004408c39f060003c380003027860000604f120007c38000c127863c38000b08f820001e05f040007c38000c100817811e1c0007817c10000b11f060002206520f023c30002211c890002011e04f830004e2561cf87,
    0x7c18000902f850001205f0a0007c18003e0c0006021005f0af830003a05f04000500ce3c000f830007c18000d033c11e180005847c10000f02f820003c34000585540ce340007817c1000221278f0001a1c710e829c78003111e0f0002411f04f83000102360df0d,
    0x3e14000901cc90000f0e0007c28001f0e0001c4be14f0e0009c68000d033910003e14001f0d0002405b0a4889c68001f040007c10003e1a0003443c0821538d0003e08000f87000180cc02f823c38001810c910003a0470af820000227e1af87,
    0x0f0e0000c0be140005899c68000b06f850003e1c0008838c63c14f0e0000c0be14000c837c20000502f840003e1c000d813c31e1c000c837c20000502f840000a23e0c000301bc14b167860001e08001389f830001106a847c10000a233880004e44402f82000722fe0cf87,
    0x07029c80000a0738f0003e10000f84000121be160008879e2df080004409e280019920001e14000f920002649f0a0000c0962c0008813c5000090df0b000162251838f3c58001f080007c9000060ef04cc90001e153870000c05c08f85000663df25c8a,
    0x0e05f080004409e280019920002605f080007c90001f09894cc90000d0338c0000a0e722000481be10000686f88800090c5842c5ce300006829c60001a0278a0000a1b9140002809608f1078a0001604f080007c90000e021848c8e64800130a9c38001f0a0006830a1e422f92,
    0x1211f0a0003c42a14000f830003e0c00150b5c300013299937c18000f08f820002404f0c0009c80003c200003c4be067200002c23e080008057c10000b247870003409602788cc90001f060001c3be18000912c89be0c000f900003a11f07390000164cf1be10,
    0x1a08f830003e14000f015c18001f0a0001c34e20000d833c43e140008819c80000606f82000160cb040002859e1c000a017c12c0cf16000cc90001f0a0007c90000602a829863e140001817c18001f240000c0be0f324000c854e1c0001017c1c839f0a0001072419f25388,
    0x0d047c180011033900000c05f060004c1ce400005923c380006086885c1e6480004847c28000f160002c2960c001f0b000443820af833c58001f040007c10000c0d98f000142580b3107c10001f04000f858000f06f823c5800161f3870003616420f820001e1fa23f0b,
    0x0e067180002c0962c0000813c58000f080003c33e30000983540be10000f850001204f100007c28001f24000342c6333240000c0962c000f850003e48000f833c5be140005833c40000b0d3880000405d0478b3c4000310fe08000200930af840001631f25388,
    0x2805f08000500be100007829c88001a02f84000141fc20000180a251d093900004e300002859c88000f04f840003e30000f847c0ce300007860001e09f080007c30000f023903c30000f060007c30000d043117c18002e21c870002610202f830002233c20f86,
    0x5408e400009817c20001f060007c1800020de0e0003e04b0920e7c18000f0a000340ce40000a017c20000b20786000444261ef850001e20f0e0002c09e10001609f070000e102027c28001f06000e498000304f83cc98000f260000c38e25f060001030c3e70fc93,
    0x1e140007839c7800190338f0002206722000e87f824000b018c73e14000f840000a0cf140007c20002e147860000805608f850003e08000f82000182b310000947ba11f040007c10000c153870004a3ce14f820000e1bc22000340bc11f04000787a623e14786,
    0x04813c3800271e0007c18001f06000f878001a08f839c78001f0a0007c28001902b840007c280002017c29e28000f850000a09f08000f878001b0a3849c78001f06000f850000b027833c5000260fc860000e39f08f83000303be1ff0a,
    0x4c0ce3c0008819c70000b0338f0001e0c001f0f3c30000f1230f7c18001f0a0007c28000b087860007c280003027c29e28000f85000141cf10000f850000f0a38e3c50001604788000181b3100006013e10c12f85000481a7100000c69e1df06000245c237e15988,
    0x0f830003e14000f850003e0c001c930002005f0af830004e4000058a7c10001f060007c80001d08f839c80001f0a0003c0be08000f900003609f0b3900000808f0e000145ce1c000f843c3be14000f930002404f079930004e1cd21c93,
    0x1f060002409e280006013c40001f06000303662000070a9c7be0c0005029c78000a039930003e0c00070f9c38001d0938f7c18000f0a0003c0ce30000c0a9c38000d14f047c28000508788000142b310000441664df0a00048378200004011859e21f06000185ca1d61f988,
    0x7c18001402f8500022127200007c18002211e0900004133273907c1800271e0003043e14000f830007c3c0003817c1ce3c000f820003e08001f0f0004640f0ef820003e08000c909c38001b0b2107c100016133870002804f06f820001a1a70ff0f,
    0x0f080005813e140006027c28000904787000702330e000400ce39f080002c0be14000902cc9800090d9930004a1b3200003c43e10000f830003e0c000d8e9c30000b14c02384be0c000f830001a2b30e0005c0cc39f060004c3721c000b81085141df060008046640f27887,
    0x120df0a0000c1be14000c013c5800110278b00042427160001c3b60e318f85000120df0a0000c1be140006833c4000050de080003e10000f820003e08001109f040001d0b2907c10001f04000506ce2c0008811829e2d704000304721c0002815019e2df04000304ac38f15e08,
    0x0f840003e10000f830003e0c000d8e9c30000b023847c18001f08000140be080002817c1000071d9870001e14f14f840000a05f04000140be08001106cc800002283029c83e10000f83000041bc220003459215b04f830006018b220009c68645f060007c7523020d990,
    0x0f850001a0f3280007c2800060238c000401f9180001c64645f0a0003c20001f0a0002409e20000386f040000106d857c20001f040007c10002213e080003e09f080007c1000070de110002c04b0af820005c3330c000141ce31f04000945942bc23c8c,
    0x3e10000f840003e0c000f83000021b9260004c2be11f060007c20000502f820001e1c001c870001e081023043c38002720000140be08001f100000605f093900003e0c001f100001a15d061889c80003e0e0000c7ba0cf0e0004836440f1bc87,
    0x3e10000f840003e0c000f83000743330c0007c2463df060007c20001402f850003405f0a000a04721c000b022c53e100006017c28000a0b38f0003c3330c0002c59e25f080007c18003e119860002e08f10f830004c1f90c0009c79e1df060004067c2211f98a,
    0x7c180007027870004e40000f830007c400003835824e4000028a9c8800140338d0003e0c0018062c8800271a1917c18001f040007c10003411c870004e44f0ef820003e08001f100003e08611390000081bc1a0002c1961df04000c435820f22710,
    0x07827c20000502f840001405f080003c18003c19c870001e19f06000140be100005017c20000c0cf85000641a3140001c2be10f140003c40000702b850007c200005842c51e200005862c28003e10000681423560a7880000a1df1c0004009e29f060000491c45215f08,
    0x3e0c0005017c20000f100007c18003e100000c13e0cf100009c60000b027840003e0c001f0c0001005f0738c0003e14000f850007c300011140c83e167180007c28003e100006c0b614f100001c3664c000509205bc15f06000403642be19b08,
    0x0605f060000c0be0c000c059c80001d0af83000501f916000140be0c31c78b0003e10000f840000a05f06000f840000502f837c20001f08000140be0c001f080000a05f06f840001e08000f10e43800100b3907c10000c17987000101cf0cf82000702cf1bf08] = some [] := by
  decide +kernel

theorem sorted41 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 41 / 2 → Q 41 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 20 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c41_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c41_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol41 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 41 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 41 ≤ s * x i % (7 * 41) ∧ s * x i % (7 * 41) ≤ 6 * 41 :=
  solve_of_sorted 41 (by norm_num) (by norm_num) sorted41

-- p = 53, a1 in [1, 3]: 8801 prefixes, 37 bad tuples
theorem c53_0 : mainCheck 53 1 3
    [0x7c10001f040003019e300002863c6000031d98c000361120f9977c10001f04000ccd00019093910007c6800139174126680001847c1800160878a0000c22714000ccc4651f040004821e30001f1a0001e3232b99a00042233140000c24e5a629391000463ae3538a,
    0x0f020007c1000170c78a0001a18f14000184ce280004846413e04000f820003e0c0005849c80000711c900002e09f020007c18001f0a000f8c0000a08b837c10001f0a000f8c0000708f857c1800211198a0004452720f850000e23e31e13,
    0x3e04000f810001815f0e000182be18000389e49000120ef06582be04000f810001821f0e0009c880039220003413a067220006c23e180006847c30000713c920001a2df04f810000a15f0e00038bce20000f830007c440000847c30e2e722000984cc23025c91,
    0x7c08001f020007c18000c0a789000042e712000282be0df020007c08001f060007c3000051198c0003419506f8100018133300002c24e50001b188c40001f040007c300025113890001431f0cf8300022233120003c6121df0c000f0ac22f319389,
    0x7c08001f020002819e340008059ca000211398d0001816728f810003e04000a063c1800090ef860006c623100003c5e2617020007c20001f080001c4784c0013934422e04000f840000a2731a0000429e38e06f840002623c1a0007c29e2df08000984c423c2798d,
    0x3011e3000199a0001608f140004821e30001f1a0003e04000f830003e0c0005843c60003e320003419a1b3320007c18000908f860007c6400018d7c33e0c0004847c300022113890003e18a10f83000222391200084a361a7207890004c23a35f19,
    0x6c1be08000d837c10000b047880001210f140001454e20000f810002e0df04000ccd0000508f860007c680003127c36668000f870003e1c00038bf0a0001f093947c38001f0e000f8d0001f06f87ccd0001a15e080004e50b14f87000304e517f1a,
    0x07810001211f040002833e0800078a0004e2800078a2423e04000f830003e0c0009863c400003193880001a21204f810003e0c000f850007c600002827c2be0c000f850007c60000d827c2be0c001f0a0001e2e72a78a0000e2261338a,
    0x07810001415f060002c19e240004857c38002211389000100c710f810003a115060005023e0c0002867c2000061738a0000e49f020003c1000272a000f0a8001f06f820001215f080001844e240007847c10003e2a0000c29e10e153950003c6a711e15,
    0x3e04000f810001a0b32e0002423e180003099c5800030878a6c13a04000f810003e0c0002847c3000261038b0001e09706f810003e0c000f8500046227140003813e0df020007c28001e300007c1e660001f0a7040000f1658c7c28003c27f18,
    0x1f020007c08001f060003c400027100007c0920d3320007c08001f040007c20001e3198c0001815f08f810003e0800139100072440007877c13e04000f840007c640002847c1be08001f0800036123227880000c25e33388,
    0x33340000c13e040001827c08000f0c000f8d0000f18f860001209f020002413e040001847c38003e340005c11e3b3340003c18000a08f87000482331c0002c13c05f060002c23e140013889c58000b04f017c18000611c8b000281070af860004623a3538b,
    0x0601ccb8001f060007c18001f0a000b8be63c000c819c93015f060007c10001f040000831e2400118a9c480006025893c33e08000f820001e11f0c0004c6ce2c0007013c1be08000f8500022367120001c09e0df040000c46624000f873c33e14001f18,
    0x240e65c000a077c08001f0c0007c30000515389000361e726f860001a09f02000ccc800050af870007c64000684ccbe6640006827c0800050af870000e239220005c11e35e0e5810003e18001f190003e0870d9990003046710000402ce40310f860007c66715c91,
    0x050e3940001e255040003011e28000b873c5000211198a0003e040001847c10000308f820001e30001c8c0001c0850d3103c60002722000141be18001f110001c3a7253910000a0df0c000f88800130d3969c88003e180001c23c0df0c78c0003847311c8c,
    0x1431e30000d047c38000105390000240df0e000e886620000f81000160df040002c1be080005047c2800211398a0000e14f1c78c000060df040003c78003c1e0006c2e460f1e000601be140019088c50000804a037c2ce4c000f8f0002814f1478f0004620f2de0f,
    0x02863c60001a08f870000e0e720000481be1c001088f078001f020007c10001f040003021e30000f94000220ca1c7829ca0001f040004c1be1c001809f06800133078d7c1000272c0007ca000232c2029ca000392c0001019c1cd1b3960004025f29c8b,
    0x3c08000b06f82000160df040001433e14001089cc50000f06f81000140df04000281be08000e833c20002111c8b0001e09f020009c98000f1e000f078001d081933c78000b0a5840003e4c000f82142ce4c000f8f0002415f0878f0001a53917e0f,
    0x0f02000502be100013940001e30001c8c0001e0df020007c10001f04000142be1c001089f07000120e8027c08001f04000281be10001f10000180df05390000140df08000f880001e0ce829c80003e180000429e20f0878c0004429e21c8c,
    0x1e040002837c20000506f840001410f1e0004c472300007837c08001f040007c1000160a78c0003e500012947c08001f04000242be10000108f06800323438f7c10000f16000e45800090af829ca0003c16000601b210d1c78b0003e52215c8b,
    0x3c08001e0a6830001c15f06000282be0c001908e46000262838f7c08001f040007c10000b087870002627918000483a009f020007c10000d08f830007c40000b037814e400013950007c400003029ca8e40001c950003e1cf1f3950003c43c1bc8c,
    0x0f02000181be1c000c837c38000508f87000262bc1c000501be1df020005418e500002839c90000f0638d0000423c1a0002419631f020003c10001e06b87000022fc1a000082be0df040003c480033120003c23e08001c890003614d1c7890006c43c1b989,
    0x0f020002423e080013900000a0df0c000f880000e070907c08000b06f82000060df040003c78003c1e0000818e3df020007c28001f0a000444e628000f822c73e14000f850007c400006023c53e14000f8f0003e14f1e000c047c42019e0f,
    0x07810001638b0a0009c80000506f860007c40000585541be04000f820003e080009837c38001d299890001c3df020007c10000706f850004627916000481ae19b0af820000a0df0a000f88000010af829c80003415e0b0003a19f0e78f0001457e21e0d,
    0x0f020002c1be080001837c10000f1e000f07800020638f7c08000a06f820003e1c000f8700074433100003c13e040003033c10000f1c000f070001b0ab843c70001f0e0005886620000f829c9be1c000f8e0003a1071e78e0005233917e0e,
    0x1f020007c08000506f85000666800199a0003e0df08f810003e04000f820000e0df0a000804f8340013943813e04000f820000621f0800008478340003823c7be0400078b000722c0008847c11e2c001e0b000120f33478b0006429335c8b,
    0x7c08001f02000402be0c0003847c18002211e0f0001610f1ef810003e04000f820001219f0a0008456624000a043c4be04000f820001a11f06000788e6200007835c13e04000e847c180012119890000e15f06f820001e3800010b3c70001017e0e,
    0x3e04000f810003e0c000f8300024473100005c2be0cf020007c08001f040000c23e1c000f940002419704f810003e080004847c280011113980001427330f810003e0c000f940002c15f06f820003c3400081a3c68000f29e0d,
    0x3e04000f810003e14000f850004423c1e0006429e3df020007c08001f040003c68003c1a000141e661f020007c100012099990003e500011977c13e04000f850003e500003921c14e50001f0d000163cb0a78d0002222731e0d,
    0x7c08001f02000381be1c000f035c3800141b9890001c3ce12f810003e040005037c38000f1c000f070001a0cf813c70001b0cf840001215f0800088472300013913c63e040007837c300012119890003e08000f8e0000a20f1a78e0002c47c1be0e,
    0x0f810003e04000f840003e10000f12cc400007093927c08001f020007c100009073960003e500003027c0ce50000f82000120df0e0007ca0001d0eb819ca0001f08000389783400068f9c9be1000078b000280dd0878b0006428e25c8b,
    0x1f020007c08000708f830003411f060004856620000a846c1be04000f810003e080001857c20001f280001813e067280007c1000272c0007ca0001604f819ca0001d08f8300026273100003c44645f040003c58001508a033c5800062dc8b,
    0x7c08001f02000182be0c0005057c18001f24000201ba067240007c08001f040000c2be10000f9200030118033920003e080008847c180021159880003411e04f810001411f06000446722c000a846c1be0800018af840001e0ec846c19e2c001f11,
    0x0f85000120df020009ca0001f0a0007ca0001b023109ca0001f0c0001821e04000f850006628000d047833e140007820003e1800160ee45800040270b7c10001c06f840003e5000068184a3e08001f0a0001e0cf0cf850001a59f29c8b,
    0x1813e040003027c08001d0ef810001e10000610cc48000f10f840003e140013940003e14000f940002c0dd0b3940002e097020007c28000f24000080ae16724000ccc8001f28000480a40b332000e4c800010ef857c20002732f92,
    0x0e877c08000306f81000060df020003c580039160007c0a61cf16000041be040000837c08000f0800084566200007887c20000f040000c2be18000189cc40002722f820000615f0c000cc51838000785540be08001f0b0003e19f0800060a0626211c8b,
    0x2726000742aa04000f830003e0c001f100003e046073900003e08000f820003e10000f930001e39f08f820003e08000f8400066200009827809e20000f830007c400002017c1be08000f880001410f067880003c4fe20988] = some [] := by
  decide +kernel

-- p = 53, a1 in [4, 4]: 2300 prefixes, 49 bad tuples
theorem c53_1 : mainCheck 53 4 1
    [0x07823c60001904f870000c09f0e0001c13e1c000a0be440001f020001813e140003027c28000f14000f05000072478e3c50000f1e000601be14000f8f0006264f1878f0001211f0a0007c780014047893c78003e140000c81208b0e78a0007220c1fe0a,
    0x1e2cf140003c11e3c0002843c40000f0478a000282b9100007c08000f180002823e140002853c50003e180006828e44f180007c38001f0e000f86000232658f7c38001f0e000687f22000199a3c43e1c000f960002c1a722f870002c6b911c96,
    0x3c08000f180005814e440004843c50003e180004021e31f020001c1e6640001857c1800140ef830002223912000ccd3e04000f860003e18001f0c0003e0ce0878c0003e18000c88e4480027232927c30003411e090000e11d06f86000382ae19c89,
    0x3c08000a08f85000340df0a0003c50003c140002020e29f02000183be080003877c1000170e3820003c33910000583a009f020003c70000c06f820003e3800078c1899e380007890007224000b825c29e24001e090001609b0e78a000182df1dc89,
    0x1e0400078c0000a0f3320003419e28001f0c0001e09f020005c11e3c00199a0002408f14000f8d0000f04f810003e10000f840007c3000068d3c5be10000f8400072200004823c21e20001e08000060cf14f840007024e19c88,
    0x07810002e08f1e000ccd0000b0ef840007c680007827c08000604f850000a09f060001413e0c00150ce448000f18c037c08001a08f830003411f06000706782c000f852c79e300007880007220000182ccd1e20001e080003a1672a7880003c6a813c88,
    0x07810001e300005047c280010073960007c300002050c43e040009823c70000404789000140cf14000444722400060b4013e04000f870003e1c001f0c0003e15c04f870003e1c000488e44800190af827c38001415e090003e16622f87000323fc2ff0c,
    0x0f020003c60001804f860003009f0c000f86000030638c7c08000604f850001e3c000c037c28001f1e0007419011f020006413e14000e837c28003e180002c1162420a78c0003809f0a0007c78001706a063c78001f16608000361db0b3960001221f1ff0c,
    0x07810001e300009827c38001404f870007c300009043863e04000383ccc800120af830004e58001c960004e59f020007c30001f0c000f860001f067043c60001f0c0006c7f22000078f1c83e18000f960001409f0d3960001e42415f0c,
    0x3c08000d06f84000340df08000681be10001e0de440000f04f810001e30000f870003e1c001f0c0003c1d004f810003e14000f850007c3000048b7c29e30000f850000c379100005016669f0e0003cb0001f0f3960005031811c96,
    0x3c08000b04f830001e3c0002827c18001f1e0002c7a00df020002823e14000f870003e1c001c960004e59f020004c13e0c0005822c28001e1800040c1e30000f870003e3c000f872c49e3c000f960003e18e05396000243f011f0c,
    0x0f810003e04000c827c28001d06f85000582fc140009c8be0df020007c08000b059990002408f160007860001004f013c60000b06f84000160df08000204f828000f853c53e040019980007860000b867c266600007980003218d179980005227015f0c,
    0x1f020007c08001e04b860003c0970c000f860000c08f813c60001f020005013e0c000a027c18003e180002c1be04f180007c28001f0a000786f2200001027c2be04000f850007860000f033c69e140007980003e14c179980007023c15e18,
    0x0f810003e04000902ccc000120478b0003c300008183c60001f020007c30001f0c000404f82c0006899cb3e040019990003411f06000f8c8000908f81ccc8001f0c000f8c8001206906ccc8000617e080003c0dd04f860004227911f0c,
    0x1f020007c08000d0478f0001e2c001e0b0002811f0278b0003e04000f860003e18001f0c0001615f0278c0001211f060002423e0c000c8fe440001204d837c08001f0c0006c7f2200002893c7be18000f8b000161940678b000582bc19e0b,
    0x3e04000f810002619f080003c58003c160005023e04f160007c0800140af820002215f04000f860001204f813c60000606f820000c0df04000507f220000a073c7be04001997000785c000d824c3665c000f8b000240f32e78b0007223419e0b,
    0x1f020007c08001f0c0007c30003e180004c23e04f180007c0800030878e0001e2c001e0b000360672278b0003e0c000f830007258000f831486664000f830007c640007863c73e0c000f8b0000a0de0d3960003c65111e0b,
    0x1f020007c08001f0c0007c30003e180004c23e04f180007c08000a04f85000141df0a000f860000d0ef813c60001f060007c180019107900000e09f067810003e0c000488f0c000180b9987c18000317e080001c1cf16f830007c37e19a0b,
    0x1f020007c08000c0af830002e15f06000404f82c0006899cb3e04000f810000611f040000c23e08000f0c0002060f18000101be080002037c1000161dc880003611332f810001e1800030ee440000b08f027c30001815e080001611e04f860007022415f0c,
    0x1e040006033c48001306f87000060cf10000604f220000a833443e04000d037c20000f1e0000c1be1c000f8f0003e1df020007c10001f04000f8680003067823c68001f04000f868000906f823c78000413f080002e11306f820007c3712dc88,
    0x1f020007c08001f0e0007c38001f1c000181be04f1c0007c08000f1a0003c1be18001f0d0000615f0278d0003e08000f8200072240006817811e24000f820007c34000b035c3be08000f890002e1470ef820001e3fe35f0d,
    0x0f810003e04000a057c20000506f840003c68000084300e668000f810003815f040001c2be08001a0ae44800071a3897c08000606f82000260df04000687f220000b84387be0400078b000782c0019999ca1e2c00078b0003e1150478b0005223c34e0b,
    0x3e04000f810002611f060003c50003c14000344be04f140007c08001f0a0007c28003e340001433e157020007c38001f0e0003c8800060e7819c88001f0a000286782c000d872c33e14000f8a0002819d0f391000782cf23e0a,
    0x7c08001f020002c21e1800078a00078280006033c0e668000f810000c09f0e000141be18001f1a0003009d0399a0001409f0e0001414e44000f0ce440001e073917c08000f0a000d0ce82c00038614b3e14000f8a0003e0d40cf850006027e35e0a,
    0x0f810003e0400078e0000a0df0a0007c70001406e813c70001f02000381be140002837c28000817e0a0006660e1ef810003e08000f8200078379100003c5be1df040007c10001f1c0002831e3df040003c48000406f823c48001f1dc89,
    0x1f020007c08001a08f830001e20001c880002a11f06f810003e040005047c10000308f820007c68000b84387be0400078d0000e15d04000f868000b0a5813c68000606f820007c34000f047c19e34001f080001e24b067880007c6a113c88,
    0x1f020007c0800090af840000e0d708000f8d000030f9977c08001f02000242be100003835c20003e340005c21c3df020007c10001f04000e448000d02f023c48001f04000b06f82c000b83385be08000f890000611f047890007435815c89,
    0x7c08001f020005023e0c000b831c80001a1cc880003c17334f810003e04000a047c18000d0cf830007c37910000741ba19f020007c10001f04000f06f22000078b7c3be08000f820007c354160002436665f040003c48000808e823c4800392dc89,
    0x1f020007c08001f0e0007c38003e19c880001811f0ef810003e040005837c28001906b850003c329100007c2a661f020007c10001f04000e448000d02f023c48001f04000d06682c0009837c3be08000f89000361570ef820004c33c15c89,
    0x0f810003e04000f035c38000f12000e448001b0a68e3c48001f02000181be100003835c2000191fc880004e47334b810001e340003835c20003e1a0004023e04f1a0003c10003e1a0002039635f040007c48000f08f82000782b21bc89,
    0x3e04000f810001e380002827c20001f1c0001423e04f1c0007c08001204f830000a09f0a0007c78000e06f813c78000908f830001e1c00060de440001f08f870002611f060007c700018079993c7000131138a0000c10f06f87000782d71ef8e,
    0x1f020007c08000a0cf85000280df0a000244665000139484bbe04000f810000a0f332000381be1000078f000045cf1e0007c10001f04000f868000b0ef823c68001f04000f868001f06f867c10000111c940001a0e72cf82000502381af8f,
    0x3a15f020003c60001d08f810001e09f08000f8600033303053c60000304f810000609f020003c30001013e0b0002c0410af860006664000b027c18003e18000441e664f180009c80000f200007c0e666720000f080001804f860003223e18790,
    0x1f0c0002009e3c00199a0003e18001f1a0000a0570d99a0001409f020002813e04000f8600054339120003c6ba09f0c0000c13e040006037c10002e194880004a45f05997000180df04000f8d00017020835c16668000f0b000360940c78b0001021e35e0b,
    0x3c33a040005037c08001f0a0007c28000c20f8e0003e1df02f850001409f020002813e040005821c48001c15c89000163cb165890001e340003037c10003e1a0007c32a08f1a0007c28003e1a000140be14f1a0003cc0000c17998000143b913e18,
    0x01827c08001f0c000583be04000f860006833c140007c0ce59f0c0002413e0400078d0001209f0a000f86800150f9983c680005033900003e18001f0ce440001b053907c30000f06000f86800030228d7c180014233880001e10510f830007225f1df0d,
    0x1f0c0002413e04000f830003e0c001f0ce4400033305897c18000904f810006664000f860007c640004847c36664000f850003e14000b0ce440002624b817c28001f06000f8c8001602d857c18001113e100001225d0af830007828f1ff19,
    0x0f0ce810001209f020003c70000b047830003e38000c032c59e380004827c08000f1e0003c28003c140002c53e140019990002609f06000f8c8001f0c91accc800030ef830003e380006833479e38001f0a0000e0c50cf850003030b1fe0a,
    0x078e0001209f020007c18001f060007c7000170458d3c18000f1e000ccc800030878a0003e3800078f0851e380003027c08000f0a0007c780010047017c28001f06000f8c8000d04f817c18003213c880000219f06f850003e38f1fc88,
    0x1e0df020007c280033320007c28001f1e0000c53e14f1e0002813e04000a023c08000b065820001e3800010b3c700014047810003e14000f8f000341550278f000220df04000f8c8001d04b87ccc8001e13c88000181d9044837c28001f1ef8e,
    0x1f080002c13e040005827c08001f08000f8d0001404f84ccd0001f0a0005009e20000f840007c68000d867c2be10000f830003e0c000f0d0000438f1a0007c1800071fc880001419004f817c18000c13e080002e1150af830001025911f0d,
    0x3e100005827c08001f0e0007c20000c1bc880001e31d0ef840001609f020002c13e04000f840003c64001390ccc8001f060007c18002e18c890003609f0cf830003e0c000f0de448001302f877c18000c11f100000809f08f830003226819f19,
    0x66640001837c08001d0af810004e5000199400016073333940003e1000078f0003e10000f8f000380533278f0003e08000f820007c340001837c11e34000f820007c34000f837c33e08001f140002a0dd053940007465912f8f,
    0x0f1e000281be04000f850003e14000f8f0001a29f0a78f0000609f020005011e040019970003e3c0007815011e3c000f870003e1c00068ee440000d0cb817c38001f0a0001877224000781743be14000f970001409f0ef85000223b910f8f,
    0x0f870006664000d067c08001f0e000f8c8001d0ef06ccc8001108f810001e34000f870007c340001817c39e34000e867c08000504f840007c64000f013c766640007830007c340007867c18000b119900003008308f83000582f92bf0d,
    0x0e867c08001d0cf810001604f100003c18002813c880001e19f060007433e04000e811c70001408f860003c6400199accc8001f0a0007c28001f1fe0a0000809e0270f7c28001f0a000a05722000038e1443e14001109cc4000072cf830001027911f19,
    0x33320002409e30000f850003e14001f190001205f0b9990001e38000a023c08001106f820003e38000f822851e38000f870003e1c000f8e0003e0d40478e0003e14000c8fe448000f02e877c28000e22789000240970ef850006829b1ef8e,
    0x03013c78000b0ef81000341df020003c28002219c880003e0d20ef850001e34000a023c08001106f820007c34000e81ccc9e34000a023c08003330000f868000a039983c68000c053960003c33912000783e66672c0007cc0000f14f850005021e1be18,
    0x1f0a000501b6040006877c08001f0a000a44786000199798a3e14000a036c08000f1e0007c28001f1e0003073e14f1e0007c10001f04000786800103478d0003e08000f8f0000418516b823c78001e2b389000220cf0af82000122561ff0d] = some [] := by
  decide +kernel

-- p = 53, a1 in [5, 6]: 3795 prefixes, 52 bad tuples
theorem c53_2 : mainCheck 53 5 2
    [0x0f020004813e18000f870003e1c00048bf850002022b877c0800090af840001215f080003c40003c100003c13e040013940000a09f08000f8a0000f046090c54e50000f870007c500002837c3ce50001f080000e2570e7880001827e29e08,
    0x3e04000f810004e500001827c30003e280005c3b8067280007c08000c04f86000666800199a000160cf14f810003e10000f840007820000c843c53e04000f840007c50000f825c3ce50001f080001e10f1c788000584f235e08,
    0x0f810003e04000c027c38000504f840002833c100007c23c19f020007c0800060ce850000a0df0a000f850001804f813c50000606f850000a0df08000f850000306f813c50000304f860003c50000405cccce50000f12384000170d9999c90003e15f14,
    0x1f020007c08001404f830001811f060003c6f820000e8798abe04000f810004e500005069c90003e140006013e04f140007c28001f0a000f850001306f813c50001f0a000f8a000160cf859ca000061198d0002c09d06f85000666ba15e08,
    0x7c08001f020003c2ae100002827c20000413e08000200b330f810003e040009027c18000904f870003c280004037009e280013940001a09f06000f8a0000504f819ca0000708e830007c50000c043c5ce50000b11f840002722f873c48001c13f0a,
    0x1f020007c08000e04f870001209f0e0007850000304e813c50001f020001813e1400078900078240004043873e04f120007c18001f06000d043244000f8698a3e0c000f83000142fe280007434a4df060007c48001f067890001023e15e09,
    0x0f810003e04000a027c180003045880002827c10000ccc0e21f020007c08000a0878f0001808f120007850000f1e78a00014127280004c13e0c000c12f04000030cf82781be04000785000302fe280009c83e14000d8948400003121837c28003629f0a,
    0x1f020007c08001206f87000221c710000104f820000c833c53e04000f810003e10000f840001c2bc10000287b611f020007c10001f04000f8a80003127829ca8001f04000f8a800060cf829ca8000a13f08000321a720f820003a33e2bc91,
    0x3e04000f810003e10000f840003e2c0001873c23e04000f810000c09f0a0003c40003c100007c0a40cf100009ca800030cf830007c540007097c1be04000f840003e2c000d867c21e2c001f0800018273347880003857335e08,
    0x0f810003e0400078b0000c087220007c58001108f813c58001f02000182be100003027c28003e15e090003e10f0cf810003e0c000f830000633e14000302be0df020007c18001f160001c9ae0cf16000784000302e7033c40000221e08,
    0x7c08001f020001811e2c000f870001c2fc100006421e2df0e0007c08000508f830003e1c000f960003009d033960000a11f060006813e0c000f96000220f32ef810001e1800030a7c5800100458b7c300018207890000e1d506f860003821f2de13,
    0x0f810003e04000f850003e1400070af048000f12f847c28001f020005013e0c000a022c40000c14608000340f330f810002809f060002813e1c00079600022117033960003e14000b0af0480007067897c2800341a5880002610f06f850000a2e71eb96,
    0x7c08001f020007c20001f08000185724800048a3c23e04000f810003e14000f850001e58000282780ce58000a823c58000f0e00078618200001034c0be1c000f840003a33c120003819e2df0a0004844e48000f057c38003c12f96,
    0x3e04000f810002809f060001c23e0c00030af040001f067847c08001f020007c28001f0a0007067824000f856c3be04000a821c58001f0e0005057820000f873c59e04000f850001835f180008c88e2df0a0001c4be20000c067c1be14000f96,
    0x1f0c0001c2be040003857c08001f0c000d0578240007876c0be180013940001e30000f860003e300001819ca1e30000e847c08000f04f840007c500007849c9ce500019980003e300002813c51e30001c980000425f0d9980001829e28f8c,
    0x05877c080027280000c09e2c000782ccc0003e28000443b411c033940000609f020000c13e040007860004839f160001812e15f0c0002c13e040002827c18003e28000781bc067280001413e0c00078c0002060f180001847848000f827c30003824f8c,
    0x05877c0800170eb810001e2c000782ccd0001f160002c2625cf160000c13e040001827c08000f0c00014b782400020d6c0be180005827c08002726000f098000e093959c98001604f830003e2c0009013861e2c001f13000665cf06f86000282271cf8b,
    0x06847c08001f0e0002c13e04000f870003c50000882740ce50000f860001e30000f860003e30000f842841e30000f830003e0c001e0af048001b02b877c18001f060007c60000702a033c60003a1b3890002c09e0ef830002033413f14,
    0x0f0ce810003419f020007c28001f0a0003857824000a86680be1400078c0000804f14000ccc0001f180001409e28f180007c20001f080007c60001132f867c20001f080009057820000d81742be10000f980000a25f0af840003c29f19e09,
    0x1f0a0002009e30000f840003e1000058cf040001b02e857c20000f140002c13e04000f850007c28000e812c69e28001394000281df06000f85000060278c3c50001f08000f8a0000702e849ca0002911c8d0003219f0af840006823e15e09,
    0x1f0a0003c1be040013960003e14000f960002e0d90b3960001409f020000c13e04000f8500078240008817c29e24000a023c08000f1c0009c70000f10f813c70000906f820003e58000e827c0ce58001f09000200df0a78e000642a31de09,
    0x3c2ba04000d057c080005033940001e1000060af8a000130f89a7c2000272c000081be040003827c18001f2c0007c13e0e72c0003c58000704f830003e2c000f056c09e2c00078800078200005063c59e20001e080000a1de0af840001e2d72de08,
    0x07857408000906f81000060df02000501be1c000990f04800170af879ca0000906f81000060df020003c20001719e080002a14302f840003e08000f820007c540003067c14e54000f820007c540002817c14e54001d0df040001f04f840003e59e29f15,
    0x3e100013960001e2c000f840003e2c000d842809e2c000f85000121df020007c2000151878d0001e19f0af840003e0c000f830003e58000e015c2be0c000f83000782000068b7819e20001e08000445df0af830006029f17e08,
    0x0b04f810001e2c000b067c08000504f840003e2c0005812c79e2c0008847c0800272a0001413e10001f150003c19f093950003415f020003c40003c100007c09e2cf100003c18003e2a0003c33e0c000f880001010d10f83000163662be08,
    0x1f020007c08001f0c0007c30000315f08000180c62cf067c08001f020001413e10000787000322b91c0001013e05f0e0009c90000504f840003e48000e819c90001f0c0007c9000272278e9c9000301998b0000609d0cf870002e49e1078b,
    0x3e04000f810003e18000f860007c68000e073c53e18000f810000a09f080007c38003e100005422e1df020001413e100013900007c2000070b3c09e20000f860007c68000f843c36668000f900000609f0ef860002227c35f08,
    0x1f020007c08000304f860001209f0c000f840000f0c9813c40001f020001c11e38000787000322b91c0001013e05f0e0007c20001f08000f840001204f847c08001f08000285723800199a3873e1000098bf070000f1cf870003e48d17f08,
    0x3e04000f810000a09f080001413e10000c8ae470000f133927c08001f020005013e14000a027c28002419f080003c0de0af810000a15f08000142be1000018bf840001c0b3917c08000b0af84000062791c0007c29e25f08000485e64c000f870003c21e25996,
    0x3e04000f810000a0f3320007c38003e10000543aa04f100007c08001306f82000260df04000f840000504f813c40001306f820003e1c000d89e478000a053927c08000f080002853e480007830c2be10001a0fd070002726f84000182fc21f08,
    0x0f810003e040005867c1800150e7830003c200004063c09e20000f810003e10000f840001827c200001411611f020009c88000d0ef820007c440002057c0ce44000f840007c440002867c1ce44000990cc58001e04f877c20003c21f08,
    0x0f810003e040006827c18000d04f830000e2fe100002c31e29f020007c0800050af840000a15f080000c5fc200013909cb3e040013910003e15106000f888001906b819c88000f087830007c44000c845033616722000b8b662c000f870007c20f29f11,
    0x1f020007c0800050af840001e1c001c0ef8400015083817c38001f020004c1be080009837c100017139080000e48f16f810001215f040009cb000332c000201be0672c000181be0800080e7c48001b08f859c90003e2c0001c10259f0e0004856020725996,
    0x3c08e440001827c08000304f810002a16726000b841e4c0008813c70a2a7220000c13e040013920002409f0e0007c90001a0b3919c90001f060007c18001f12000500be0cf120007c18001f12000741260e724000789f22c000f860007239f24f89,
    0x140ce48000c837c08001906f810001e18000d087c48001f06f860001409f020009c8800060ef820007c440003019c94e440003023c080027260003c98001e06f819c98000706f820007c44000f841c14e44001f130002014f04f860003e2b21a793,
    0x1f0c0002413e0400078a0003e18000f8a0001a1333478a0003e1c0004827c08001f0c000f8d0001c04f877c30000c033910003e1c000308f888001c028829ca3a1c0007850003e28000a035c0be14001f13f060000f1ef850001227e34f8a,
    0x3c33e04000d834c08000f10000182be0c001f080003618b167880001409f020007c20001f080003053e4800068cccc3e10000a023c08000606f820003c440013929c88001f08000f840000f06f823c40001218f0b0001c19f04f840003c20113f11,
    0x0a845c0800050af81000140df02000643ae10000a0af840000f1c58a3c4000050af81000140df02000ccc0003c300006c09e233300007c10001f040003c48000406f823c48001f04000305fc2000058c7c3be08001f180000a11705998000703ac10f89,
    0x078574080033340003c40000906f850007c200008810c1e668f100009c90000c03999000120df0a0007c90000404385740ce480003027c08001c0ef850003e480008837c0ce480002823c58003e100003c53604f10000e06662c000f840003a4ac35f08,
    0x1e15d02000ccd0000f100003c20003e10000ccd3e100007890000609f020005c3ae08000f890003a094021103c48000304f810000e147040007c4800110319a3c480005053900007c20000b877c11e2000110be480000f18f840001e25835f08,
    0x3c40000c039990000a067240003c20003e10000783be100001827c08000304f81000220e728000f840000f147893c40000304f81000060b3300005c53e24001999783e66000078b0001e2c000e818c91e2c001c8b0004e5040cf840000a27e1078b,
    0x7c2000060cf810000c19f020007c2000111278b0003c06724f840002a14f02000342be04000f840000c27c30000347be15f080007c18001f060003457c440007022c0be0c000f830000e27e220003811605f06000286f22c0009027c23e0c001f08,
    0x070399a000160cb020002c196040009833c58001e100004c0962cf100000c13e040001827c08000f080004851e4c0002066c2be100013910000c0df04000f888000f06d819c88000606f820007c44000f811c54e4400018de458000e0a3877c20003c21f08,
    0x1f08000281be040005037c08001f08000f840001e0eb843c40000a06f81000140df020007c20003e10000480e669f080007c10001f040007c48000206f823c48001f040007c48000f029823c48001419c8b0004c41d083820000829f13f08,
    0x09877c08000f100007c18001f06000f84000150c7897c18001f080001811e04000f840000c25f140003853c1df080005011e04000f840007c200007857c11e20000f830003c44000f839c8800291678d0002809d08f83000202ba11f11,
    0x0f100005429e040007037c08003332000f8400013039993440001f080009c88001f08000f840000b071913c400014047810003e1000118c7c5000170a78a7c20001106f820007c44000f811c14e44000f990003a09a099990001653a11e19,
    0x0f100001433e040002837c0800130af830007c20000b812c49e20000f840004e44000f840007c200005838c89e20000f820003e08000209f08000190d3907c10001f04000f88800070e7029c88000c1998e0001637332f820003e26423f08,
    0x05037c08000a06f810001e240004839c80001f120007c36668f120007c2000070e3810003e1000050af840001f02d077c2000020278d0003e1000018af840001e031917c20000f040007c480004023897c1000301678d000301871cf820007c23c20f89,
    0x05832c08002724000381be04000b845c18001f240004cc8e567240007c38000e06f810003e1c000309f8400007087897c38000c033910003e1c000f920002e19b033920001e14000309f8400002049817c28000b17f150004264c08f850004421f14f92,
    0x3e0c0002857c0800050af810003e0c000908f08000110ec047c0be0c0002857c0800050af810003e0c0007123c58002728f867c18001f040007c10001715e100004644230b817c10001f040001450e5400058f5422a05f040007c86830000d037833e08000f89,
    0x7c1800060278a00016067240007c18003e100001c14e49d060009c88000b0e5810003e0c001f08000161cf0739100020067240002813e1c001f110003a1c6173910001e140002897c900002249817c2800162d38c0002011f06f850003a29c33f08,
    0x3e14000d037c08001f0e0007c28002410f8a0002e05b0ef85000340df02000681be04000f850004821f14000440ce49f0a0007c10001f040007c48000c0cf823c48001f040007c48001f0ea023c48002617e160002819f0af820003e2a518f89] = some [] := by
  decide +kernel

-- p = 53, a1 in [7, 9]: 4010 prefixes, 51 bad tuples
theorem c53_3 : mainCheck 53 7 3
    [0x0f870003e1c0008857c0800030478b00014233160002420408f16f870003e1c0001827c08000b1339300016233260005c14e59f0e0009c80000304f850003e40000b83343ce400001827c28001f200007c0ba0e720000104f22c000f860001e25326f90,
    0x0f860002e157020005c2ae04000f860001423e1e0002429e3df0c0003c38000f08a810003e18000908cc580005033127c38000708f810001e38001e0e0003c05f0e0003c13e10000488cc58001702f843c58001f1c0002813e18f1c0008450623217e0e,
    0x0f870003e1c0001827c08000f0c0002447230000c07741be18000f87000665c000f821428001f2e000346ce51f0e0003c78000904f830007c3c0009817c2be1c0013920007c3c0006819c91e3c001e120000609e0af860002423e1f392,
    0x0f860001a0df02000341be04000f860000623e1e0001809e3df0c0003c38000a04f810003e18000188f070000720f870002808f02000281be08000189f070000f1cf87000140df040003cb8000c04901ccb800171d98a0003c088093927c30002714f97,
    0x0b037c08000f08a810000e11f020003c70003c1c0005c31624f1c0002413e04000f850003e140019930003a0471ef850003e111020003013e18000488f8b0001f0e0007c28000911f160003404b0860f6c28001f1c0004813e16726000306a620327e0e,
    0x3e1c000f860001e3c000f860007c3c000e047c0be1c000f870001209f020003c70003c1c0007824e4cf1c0007c18001f0600060b3e200003905c33e0c000f830007c3c000f033c41e3c000f8e0000e0a726f83000622df11f0f,
    0x03847c08001f0a0003c38001f0a0001443e40000f057c38000a04f810000609f020003c580033160007832a04f160009cb0001f0a000f8b0001c0278f7c28000606f820007c58000a0184b3e1c000f8b0002609b0a78b0001627e2de15,
    0x3e100005827c08000b04f810003e10000488f0680019079977c20001f0a0002c63e04000f840007c58000f812c2be100005837c08001f0a000f8b00007038977c28000d0739100032207220007c38003c1a38a0003a0dd0ab840000e4be2de0d,
    0x7c20001906f810002419f020007c200027240008cbae05f080009cb0000f0e0007c20003e2c0004c20205f0e0001813e040007850007c580002019cb3e14000902ccc8001e1f38a0001e39f0e0007c90001e08f850002c22e2d392,
    0x07860001405f0e0007c28001f0a000d06662800078c7c30001e04b870000c09f0e0003c58003916000302162df0c0003c70000b047830003e38000b839cb1e38000f850003e380005812c29638001f0b0000e0570a78b0003e38111c8b,
    0x1e09f0e000180be1000199a0001e2c001c8b000281db0878b0001c1df060000c13e140001827c28002c193900003e180013930000c05f06000f8980017098979c98000602f830007c4c0009027c1e668001f0b0003815f0678b0001622521c8b,
    0x3c13e1c0009027c38000304f850000609f0a0008c4f848000f860003c0970e0001813e1c00078b000722c000d023c71e2c000f830003e0c000308f060000c053917c18001f060006074e2400038d1c43e0c001f0b0001e0e12478b0005c4dd1dc8b,
    0x1405f0e0003c300027260000451e24001f130001e31f0c0002c0be1c000f850003e14001c980001411f0f9980003e0c000f83000302e7200007c1be18000f830007c4c0004027c1ce4c000f980000605f07998000363be27389,
    0x3e18000f860001e380003819c88001f1c000681162cf1c0007c30001f0a0007c280039300002823e1f3300007c18001f060004059e200009017c3be18000f830003e38000788442be0c000f980000a25f0af830007831f1dc8b,
    0x0f860003e18000d047c18001a08f830001223916000ccc4e45f0c0007c30001f0e0002c11e2400010a9c4800190ae877c30001f0e000181be0800180ce458000a04f877c30000b065820001e380007873c70000c17989000160a7227890004624916d8e,
    0x3e18000f860001e340004827c18003e1a0007421e18f1a0007c30001104f870004e48001e12000022df0d3920003c05706000780ae0c0005942c400009065883c53e180007850007c3400078a7c28001f240003812605f0a000245bc3a115f0d,
    0x140ce4c00048b7c38001f060007c180007213890004e4e728f830002c1df04000340be100006817c2000071d98a0002c0b3346843c70001d0ef820001e30001e0c0001e3c71c78c0003e0c00088e9c48000c10f877c18001f18000781be10f18000e45903e713e0c,
    0x07860001605f0e0007c18001f06000605ce40000f837c3000110339200016067260002824e480013131c48001a031937c30001f0a0007c28000b28588000625e728b850003e0c0007138c48000302f857c18001113e100000605f0af83000344f32f390,
    0x0e0ef83000281cf1a0009c98000c02f830007c4c001390743ce4c0005087c38001902b870001e04f180001c76628000f860003e08000f82000462bc18000340881cf18f820003e08001f130002608f0939300032327100009cb3e11f040008c51e22827191,
    0x1f0c0007c30001e02b830003c0570600030466440012942c5b618000f860003e1c0003037c10001f1c0002813e1df0c0007c3800332e000ccb800110ae877c30000302f830003e380009057c1be1c001f170003e11f079970001c21a1d997,
    0x3e18000f860003e14000f850000e2332e0009093e19f0a0007c30000f1a000ccc0003e1a0001c09e2f3300009ca0000308f820003e500001819c93e18000f850007c34000f835414e50000f980002c05e06f850006444f29f0d,
    0x3e180003019c98001f060007c1800091078f0000216726f830003e1c000f860001e240013890003805f0c7890003e1c0003057c10000f1c0003c39e38000f830000420f2a000283ae19f06000f848001f0ac827c18003c32f8e,
    0x3e1c000f860003e180007827c20001f280004c0bc1df0c0001413e10000f870000a05f080007ca0000802e879ca0001f0c000280be1000160c3c40001b059197c30000f060004456644000f877c180033149080001e25f06000605a031f28788,
    0x1f0e0007c30001f060007c1800171de0c0003005e0ef830000c10f040007c38000502f820007c3400030d9ca0001f0c000140be0800140b9c48000e059987c30001f06000f868001e025877c18003811f0c0000e04f12f83000062a712f94,
    0x1f0c0001413e10000f830003e0c00160c3c400019027887c180027280007c30000c02f850003e50000a825c34e500004817c380033320007ca0001b089999ca0001f060005c70a24000b856c3be0c000f990003204f18f830003a50511e19,
    0x1802f830004e50000f015c180033320007ca00011079999ca0001f0e0007c38000502f820003e38000788781be1c000f870000a05f040007ca0001904e879ca0000302f830003e380009057c1be1c000f990003e113039990001e21b29e19,
    0x2c096180002837c30001302f860001a073320003ca00021259189ca0001f08000280be14000f840000620b1e0003c51e3df080007c10001f04000f868001106f847c10001f04000f868000b0e9823c68000611c8f0003c17332f82000442bc18f94,
    0x04819ca00027260007c28001f0a000f898001202e859c98000c06f82000140df04000ccb800332e0003c51e3f32e0003c38000502f820007c4c0006087413e1c000f85000303a7120003c73e1c000f97000220df08f850005c4de1d997,
    0x0f860003e1c000f86000320a72200044566440009010c5b61df0c0007c38001f0c0001423e14001f0d0000e14b0e78d0001e09f0a0001c0ae14001f0d0000605f0e78d0000a11f0a0000ca9e20000d059c9be180012099c40001f060000c5203bc1a788,
    0x0f860003e180002817c38000f060000ca9e200007087c18001f0c000240be1c000a023c7800171c2890001e0900f2127c30001f0a0007c28000c1b98a0001009f0cf850003e14000a0d3c40000a1478e7c28000725e080000208f1ef830006848b2a788,
    0x0f015c18001e02b830003e14000f8500018233220006c0be0df0a0003c70000308f820000605f060007c70001906f823c70000f0e0000c0be0c000f8e000320db04f870003e14000f1394480003029857c38000e227890004c54f1ef850003e52720f8e,
    0x3c057060007c38001f0e0003c28003e2658f0001e29f0a0003c680027280000c0be0c001f0d0003e0d5053940003e1c0019980007c34000901743e6600005819cb0001f280005c22e19f0e0007cc0000f14f850004429f29f0d,
    0x0f860003e180006013c48000f0a00044566240005826833e14000f8600066600006013c50001f300007430e293300007c20001f080006067c2c0001817c33e10000f840003e6000078d9493e10000988e448000f14f850003e32710f98,
    0x3e14000f860000e05f080007c28000411c8a0002a18b18f850003e180005821c48001f0a000f858000704d853c58000c06f82000180df04000f858000c06f827c30001806f820001e600006014816660000908e44800081a78a7c28002710f98,
    0x3e14000f860003005f0e0007c280039140004c23e19f0a0007c3000090278e0003e14001f0b0000e0570a78b0003e0c000f830007c2c000a049c89e2c000f830007c44000b076c1ce44001f0a0002005f0af830007444711f0b,
    0x1f0a0007c30001a08f830003e14001b119c40000f1f3937c28001f0c000ccc0001f0a0007cc0000f12f863428000606f820000c0df0400078580007029063c58000b065820003e60001196481e660000908e448000f045897c28003c2df0b,
    0x0f860003e18000f840003e10000b929c40002724f867c20001f0c000301be080006037c100014313880001e2b234f86000180df04000301be08000e92cc4800170ec027c30001f0800078bce200000912c76461f0800078d6620000f853c73e10001f0b,
    0x7c30001f0c000600be0c000c017c1800021d3880003c0f32ef860003e180003043c100014087820001e633120004c0ae11f0c000181be080003037c100012239890003605f04f860000a05f04000588ce200001946c1060cf10000486e620000f057816668001f0b,
    0x1f0c0007c30000602f830000c05f0600078580007029063c58001f0c0009c88000602f830007c4400050e7c3266a7220007c10001f040008449e34000f867c10001f04000f888001f092167c1000131198d0003c14e06f820001846711f0b,
    0x0f8500066600003017c30001f0a0007cc00012027897c28000b02f860004e48000f850003e480005863c5be14000b813c30000602f870003e60000f8748166600007840003e480013927c20002a13c88000260c30af840004621e30f92,
    0x1f0a000ccc0001f080007c20001f300003c59c15f080007c30001f0c0007c28003312000040be14f120007c3000110ef830003e300007035836660000f840003e3000050b7c31e30001f090001809f087890007229731989,
    0x0304f860001405f0c0007c20001f080008456624000e869493e100005823c18000904f830001e1400090bcc4800050248d7c28001802f830002809f060003cc0001d06c81ccc0001f080005064e20000e877c33e10001409e440000f14f850004c23212f98,
    0x1f0a000ccc0001f080007c20001f300003c59c15f080003833e080002867c10001f0a000cc480005027853c48000c06f82000300df040007cc0001a0e78eccc0001f0800034678400003833c63e10001f090003a1110a7890007229731989,
    0x7c28003330000180be18000f850003e600009013c4be14000a813c7800140cd820003e14000c0acc48000d053917c28000c06f82000300df040007cc0001b0458fccc0000f08000605be30000f827c20000e13c8d0003814302f840004e39718f98,
    0x1c0be100019980001209f060004c0be10000f980001810c179980002409f0c0009c90000d0ef840003e48000f845434e48000f015c18001202f830003e60001290ccbe6600009017c18001f240005c1ae1a724000f84a220000f850002431f30f92,
    0x3c0be140001817c28001603391000060df0a0001491e3400078b9496260d1a0007c30001f0c000241be14000f8c0001e15b0c78c0003e08000f820002424f1a0000c0be19f040007c10001f180005c31e08f18000486f820000f840003a6071af8c,
    0x7c20001f0a0000c0962c000f840003e480009067c29e100002867c10000c06f820003e10000388cc48000e1a68b7c20000a06f820003e14000f920003e087033920000a05f0400078b8000306f82ccb8001e126080001605f0af840000e20725f17,
    0x3e100019970003e1c000f840007c2c0002827c21e2c000f860003e18000f840007c2c0006027c21e2c000f830003e0c001f170003409b079970003e0c000e11cc48001e027077c180016273890001a09508f83000785e511f0b,
    0x240be10000f860003e0c000f83000382e3100008c99e2df060001821e08000f870003e1c000f170003c052059970003e180002817c100006109890006669f04f860003e0c001c0acc48001102f867c180003113890000c0570ef830006844535f17,
    0x0902f840001e2c000f830003e0c001f0b0003a0ce0278b0000c10f040007c38001f0e00078b8001e02902ccb800140af820000a05f04000f85800080438e1c21e2c000f830007c44000f01701ce440001897c40000902f877c18003c21f17,
    0x09017c28000b0cf840000a067240002c0be10000f170000205b0d9970001e2c0001817c30000b02f840007c2c0007086c09e2c000f820003e08001f0b0001e2560ef820003e08000618cc48000b133147c10000815389000260de0ef820006224617f17] = some [] := by
  decide +kernel

-- p = 53, a1 in [10, 26]: 4845 prefixes, 42 bad tuples
theorem c53_4 : mainCheck 53 10 17
    [0x07850001405f0c0007c20001f080004c47224000e821423e1400078a0002405f060000c3be0c001f0a0000a04f16f850000c05f06000240be0c001f0a0004e4072678a0003e10001088cc68000d0c78d7c20002911c8d0001a3cf18f840006637e15c89,
    0x7c28001f0a0007c30000602f870007c280009067c29e28000f850003405f0e0004408e44001f0a0004e44c1cf850003e180001843c78001311c890003611d0cf850001e0c00060bcc40001a043117c1800071fc88000161c310f830003c2cf23f0a,
    0x2c11e0c00078a0003c05706000480be0c001f0a0003e04b1c78a0003c0970c000780ae0c0019980006660000706341e6600005843c30001e02b870007c280002828489624f14000443be0c001515cc4000062af847034640001f180002e05f0f9980007c57e15998,
    0x1f0a0007c280017027860001e10001f1a0001e31f080007c28001802f830000e09f060003c81e300002011014e41f0a0003c58000704f830003e2c0006837829e2c00078800066200006013c59e20001e080002208f1af840004a48f17988,
    0x3e14000f850004e40000a037c38001f20000781e669f0a0007c28000506f860001e1000090acc68000f10f840003e08000f820007c540003836c2be08000f820003e40000c067414e40001d0df040001f04f840002635f20c89,
    0x2413e0c0005862c20001e02b830002405f060007856620000f837821e280003067c20001e02b830004e58000796000361170f3960000c55f0c000580be1c000c899c90001f0a0001c0ae1c00090acc4000130ce829c89e28001f160001811f07396000523bc32796,
    0x0481ccd00005033960000c05f0e000580be1c000c899c90001f0a0007c20001f0c0007c20003e140001c11e19f080007c30001f08000c041e300007023c33e100003015c38003e140004414e4420c78a0000a25f240001413204718f840007238718f0a,
    0x7c20001f0a0007c28001f0800048ae620000b81602be100006037c10000c06f820003e1000078b000061170278b0003e140002817c100003119980003e07334f850003e1c000715e448001202b877c280013113980001e23330f84000042b330f8b,
    0x7c30000302f840003e0c000f830001a333100006c22669f060005021e08000f860000a05f040001c67224000e823c4be180008057c10000502f820001e2c0001143c58001f06000d057224000b827433e0c000b089c48000f18d847c18003c28f8b,
    0x1f0c0000c09e28000f860001e0c00060bcc4000190218a7c18001f0a0007c28001f0e0006051e300007027c3be14000f850003e1c0007910001809f0b3910002808f18000785e6200005817c33e14000f910001e25f060006048e30516791,
    0x780ae0c000f015c18000f0a0001c0ae1c00090acc40000f1ef850001e2c0004847c10000302f830003e2c000f033c49e2c0004847c1000272c0007c58001e0ee823c58000702b82000382b9120003c53e14001f160003c1dc053960001851b16796,
    0x1e02b830003c057060002c21e18000f017418001e159880003e140013900001211f040000c0be0c000f90000280da0270a9c80001f0e0007c38001f200001c6be1e72a0007c38000d17f0a0000404b152117c38000b11c970003e0e52cf870001a47e2af90,
    0x1e14000e033c58000602f87000160672c000745f22400078f7c28001f0c0007c30000602b870007c28000f867c28001f040007c10003e14000340bc19f040007c10000f17c890001805e0cf820000223c180000c0ce51b08f820006263913f0a,
    0x1f0a0007c2800120278d00010067280004c5f2240003903c7be14000f850003e180009839ca0003e140003c19e19f0a0007c20001f08000f850000302b867c20000f04000185f224000b847c1000091078d0001221908f82000385731bf0a,
    0x0f850003e140009073c4000071799a0005027910000040b60cf10f850003e14000c037c1000070478d0001c2791a0007c38e35f0a0003c7800020478d0003e3c000f050c99e3c0003813c40001f1e000701c64cf1e000706f820000f840006c63424f8f,
    0x0f850003e140005013c70000f08000a84f2200000867c2be10000f850001205f06000240be0c000a8ae440000b127037c28001f0e0007c38000615f09000380df0ef850003e1c000a8ae4400007199187c3800361ae080000831f0ef84000162cf29e12,
    0x3e10000f85000240cf100007c20000b17c88000340df0af840003e140005067c10001f08000f848001d088853c48000f1c000140be08001f09000200df0a78e0000a05f04000f870000a025883c70003217e08000381b332f84000062be1df09,
    0x0504f850004e4c0002817c28000f059970007c4c000e027c24e4c00078f0000a05f0a0002c0be10000f8f0002e15d0e78f0003e18000f860007c240008827c31e240007830007c24000b867c18002616f970001e10a0cf83000322971ff09,
    0x5013e0c00078f0002405f06000140be10000f8f0000a0f32e78f0004e4c0019980000a05f08000f8980018039189c98001e02b870002219f080007c78001f0c1933c7800110ef830007c60000f850001230f100007c0b8133359970006233c2ef8f,
    0x1a3df0a0002873e140006013c5800050478b000462fc100007c20000902f830001205f060001411e20000389f040001b0af839ca0001f0e0007c3800341be0c0001608b0af870003e1c000509cc58001e0b2927c38001015f080001e2a728f870007c3671fe08,
    0x3c20000902f830001205f060002859e2000038af040000f18f840001e05f0a000280be140001023c40000c13e080001e21f080007c38001f0e000886be240006853c4be1c000f870001e5c000705ccd3e1c001c97000321c5219970006821e12797,
    0x241be140001837c2800110638d0002204f1e0004c4fc3400010b9c96668f1e000241be140001837c28000f10000f0400009069013c51e20000f820003e08000a0df06000170b2967c10001f040001c4fc34000f033c6be08001f080000e08f1e7880007c58f15e08,
    0x050e7c28000902f830003e1c000f870001e4bc100004c33e15f0e0006033e14000c011c900016033950000e4b3160007c20000f1a000140be08001f0d0004a4df0678d0003e1c001f0d0000e08d0e78d000385391e0000c0ce45f0e000804262e933f0d,
    0x3c200006053940004e480019990003e480013927c2000060278c0003e1c000f870003823c18000301301df080003c28001e0278c00018233280003c53e14000f870003e480001017c3be14000f99000361da059990006662810f92,
    0x0e05f0e0007c28001f0a000ccc8001f24000240be167240001c11e340008813c6800180cf870007c37c100007c20001f0a000140be08000389f86800232878f7c28000502f820003e48000f82181ce48000f990001c05705999000062a328f92,
    0x5c33e14000901ccc8001f060007c18000d15e080003e14e14f830001e1000078d0000a05f04000f868000a0238d7c20000502f820000a05f0400084cb820000581c0cbe10000f830007c340004853c19e340007910002405f073910005c37932e08,
    0x05867c18001f0a0007c28003332000e4c8000f11394ccc8000f08000140be080002817c10001313f0d0003605806f840003e140002817c10001f2438a0002c08628f840000605f06000e869e28000a863c73e14000f990003604f11999000645071fc99,
    0x0f840003e10000785000162e7260006044e3c000f047c28001f08000140be080019970001e5c000d82742665c000f870003e1c000389f040000d0278c7c20001f0e0000853e240008017c3be14000f970002e05704f870006663a2c797,
    0x3e10000f840002405f060001c13e0c000f920003e1091b3920003e100009017c18001f0e0002c4fc58000903ccc3e100006019cb0001f0e0007c90001f0e58a7c20001e02e830001a27e1a0007c28003c2a788000466672af870003033330f92,
    0x0f830001604f080002c09e10000f830001437c1000008a8c12524f830004e580005813c20001f06000f8b0001b0668d9cb0001602f870000e0570e000f8b0002726b879cb0001c0cf870001a27e1a0007c28000915f080004e42722f830000e2be2de08,
    0x09017c1800272c0003c280005073910007c58000f04440be140002817c10000502f820000605f060007c4d820000f04cccce48000f870003e1c001f160001e0570f3960003e1c00010a7c48001002f877c28000c10f8e0002e05f04f870001e5e71ff16,
    0x0f080001411e20000f870003e1c00080af840001002d877c20001202f8600066640009023c58001f320003c43e10000f830003e0c000189f840000a0d3947c18001f060007cc8002620d877c180026173890002614f12f830005c21f33c97,
    0x0f080000c29e20000f870003e1c00080af840001002d877c20001202788000060b3300003c580039160004c0962df080009ca0000502f820007c500009817c1ce50000f870007c50000e879ca0003e160001c0a41520e78b0001823e2878d,
    0x7c20001f080001413e18000e017c3000061bf0c0001809f0cf840003e100005017c38000a02f870007c2000068d988be10000f015c30001202f860007c2000060c6c21e200007830003430f120003c33e0c00048ef858000f12f83000323fe19f08,
    0x1f080007c20001f060007c1800151150b0001a09508f830003e10000d017c28000f0e0001c47c2c00030d7c23e1c0013930001c05f0c0007c98000d02e849c98001f060007c9800060af839c98003013a110001e39f0e0003844a2591cf93,
    0x7c20001f08000680be14000d017c28000711f0b000123e726f840003e100019970000a05f040007cb8000e1ef84ccb8000502f820000a05f040001447c2c000c059c9be100007817c10001f2e0007c2ce5332e000804f844000f870001a53e16f97,
    0x2c0be10000c815c20000504f840003009f0e0002477c2c000f843c79e2c000c815c20000504f840003219f0a000a056634000e027821a18f1e0003c40000702b850003e200005842c69e200001867c28001f100009499e3cf100005853e44000f83000785b322f88,
    0x0302f840000605f080007c28001f0a0003447228000f839c9be140002817c10000502f820001e05f040003cb8001b06902ccb8000502f820001e1c000488cc88000604b037c38001f0a0000447c3c0007087c23e14000a0af048000f1cf870002a22616f97,
    0x0504f840000a09f080003c40000f060007c400018024887c18000f1e000140be100007817c30003e1e0002c0962cf1e0007c28001f0a000f878001c0d9973c78001f0a0007c40000502e850489e200002897c9000090ee857c18003e1ef88,
    0x140be100002817c200010093930001e1400048c3c40003330f850000a05f04000ccb8000302f830003e5c0009813c7e65c000f870003e1c0011097c400018067887c38001f0e0007cb8001702b827c3800162b3890002c0590ef850004a25f2f995,
    0x1f0a000ccb8001f0e0007c28001f2e0001c0ba1df0a0002c0be100005817c20001f0a0003847c2c000f842c59e14000f820003e08000f970002419f059970003e080001889c48001e067077c10001e159890003c04e0ab820000a21f2fe16,
    0x1f0a000ccb8001f0e0007c28001f2e0001c0ba1df0a0007c20001f080007c28003e1e00048d4e4cf1e0007c10001f04000f878000c10f02ccb8001f040007c98000402b829c98001313e110003a0470af820003e4d323f0f] = some [] := by
  decide +kernel

theorem sorted53 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 53 / 2 → Q 53 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 26 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c53_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol53 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 53 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 53 ≤ s * x i % (7 * 53) ∧ s * x i % (7 * 53) ≤ 6 * 53 :=
  solve_of_sorted 53 (by norm_num) (by norm_num) sorted53

-- p = 73, a1 in [1, 2]: 16206 prefixes, 16 bad tuples
theorem c73_0 : mainCheck 73 1 2
    [0x7c18001f060006c2be100002883c8000051d9900003e08000f83000668c000c869cb8003e46000288ce5df060002c2be10000b063c6800061738d0001636734f830001220f1a000f918001b0b19dcd1800331798d0000618b265903c68003e4738d,
    0x7c18001f060003021e400002883c8000051d9900003e04000f830003e140005877c30003e440005449e45f060007c2800030ef860000e2f92c0009cc962df060000834e70001f220002419f0b9a2000262f9200000839a1a72c7910000e2fe45991,
    0x3e0c000f830001619f0a0000c69e4000028ecc80001f020007c18001f080006833e20001f230006689f08b830003e10000d067c4000271738f0006686736f830001220f26000f918000d08688cd18002119c8f0002a25f1139b0004e3a719f23,
    0x07810003a15f080001c2be100006873c6800061938d0003609f020003c1800090af840000a1cf1c000947ce380005827c08001f0c0007c30003932000782be0c000f86000787c0009087c34e7c000f99000163460d3990005261c3fc99,
    0x7c08001f020005c2be100001877c48000619c960004e6e72af810003e040006107c20002732000e4c8001d08f819cc8000d0af84000061df12000905f2540013959cdbe040007860003c8271a0007c23015f0c0007cc8000f18f86000388b123c99,
    0x7c08001f02000242e6800009879ca8000617c950004e69f060007c08001410785000121df10000945f26800078f6c53e0c000f860003e1800038cf0d80027368865c08001f0c000f104e2c000f8400018573160002c3ce55f0c000a90425b935c95,
    0x7c10001f040002c23e0c0002861cf000231b38b0003417340f820003e080019a40000a19f10000f92000030cd885c23e08000f890003e2400118ef0e000190ac897c10001f12000f920001706f89cd20000e1be0b0000e50716f890004a3be49e1c,
    0x3e04000f810001a11f04000783ce60001f230002e15f039a30003e040006847c10002732000e4c8001d031a19cc8001d0af82000061cf160001864e2c000a890414e61f020003c30002e4138e0003e0c000f99000101cf16f860003c88717c99,
    0x0b847408001f060007c18001f14000f908000c02f83cd08000904f810001209f020006443e18000f220003e14000f83000221dd0c000f908000622f03cd08001f1400044a4e34000f014c13e0c00078ccca0001f0e78d7c50003c3bf22,
    0x2e11d020007c18001f060007c3000011738c0003e04904f830001209f020002413e04000d881ce8001e440007c28001f060007c3000332418c0003e05f04f830000a1df120009868e3c000f014c13e0c00018d7c60001c1478c7c30003c3bf22,
    0x0b847408001f060007c1800071478600048327160007c0b609f060002413e040004827c08000b0ef860003c88000f850003e0c000f880000c327160007c41605f060007c4000061b9900001820f26f83000642fc200000449e1df0cf880004230717f22,
    0x1f080007c20000f060003c580027160003c33e0c000f840003e1400139f000787c0003824424e7c000f850001e20001f230003e11f100003c3be18001f220003e05f06000f858000f16f88000786e22138b,
    0x7423e040019a00003e24000f890007c800003967c23e24000e847c08000d0af81000321e732000945f264000c046c0e68a732000342be040005879cc8003e40000cd16680000f890000a2e718000743be15f120004c5f83c000f860004e3be4138f,
    0x0f86000668c0006827c08001f0c000f918001f060007c28001f0a0007c30003e44000080be173440007c28001f10000f918001e0ef847c28001f10000f910001702e85cd10002321e0b0001634710f860000e37e46f22,
    0x3e0c000f830000a073400007c48e2c00138d9c58001f030987c18001f06000782be04000f880002c8e7160003c83021f060007c30001f0c0008866640000f857043e18000f86000788271a0007c10000318f8b0002e1cf26f860004e3f327990,
    0x3e14000f850003c0df02000504be1c00130bcc8800212b9a23c28001f0a000781be04000f8a0000e2f322000383ac29f0a0007c30001f0c0001474e30000e865853e14000f8600078827160007c10002e1998b0001e1ce22f86000664f325991] = some [] := by
  decide +kernel

-- p = 73, a1 in [3, 3]: 7140 prefixes, 49 bad tuples
theorem c73_1 : mainCheck 73 3 1
    [0x3c10000507397000180cf1a0000c51e3400198bcc6800120b3977c10000b0af830000615f060003c800039200003c23e080013980000a11f10000f8c0001f12d879cc0000508f870007c60000f877c4ce60001f100004278f1a7900005c62319c90,
    0x1e080002839cb8000c0678d0000624f1a000cc5e634000f810001621f060002c43e0c0007900007240000c031883e080013980006690001f180002818f193980000619f08000f8c000140ab087c1ce60001f100001a38f1a7900005c62317c90,
    0x0f04000483be0c000c087c18001208f8900040379200007c0800180af830001415f060006c33e1400098ce480000618f067c1000272c0001433e14001f160003c147233960003411f0a000f8b0000f16d839cb0000621c8b0003e1673f39c0007c5a345c90,
    0x1e080001867c1800030af830000a15f12000e8ae62c000f810001621f060002c43e0c00079000072400009a47c10000b08f830001e50001e140003421e067940000a19f08000e8ae62c000f88541ce58001f100001430f28790000442ec29c90,
    0x3c1000030cf830000619f060004823e2400190be480001f020003c23e0c0002847c28000508f85000443791c0003c1be080013950002811f0a000f8a8000c26f859ca8001a08f850007c54000f879ca8000917e0e0003e14b2678e0003c5be2bc90,
    0x3c10001d0e683000321df060003c800039200007c0800180af830001415f060006c33e14001d16cc58000414f067c10000508f830001e44001c910001a0f3447910000c11f0c00058b662c0003057c1ce64001f100002c133427900004037923c90,
    0x0f040002c2be0c0001857c18000f20000e480001f02000341ce5c000a032c78001308793000423391e00018ba80df040007c40001f100000c5f84c00139b7c40001f10000846723c00038d9cb3e20001f100000e20f267900004631d37c90,
    0x1e040005067c18000a0cf830000e127380008867244000d827c0800120ef830003225f060003c800039200006c13e04000f850003e1400090ccc58001d0c78b1c28001f0a000846662c000c8a1c5be14001f100003e14514790000223be2bc90,
    0x1e040005067c18000a0cf83000181b3440004c5f240000d827c080017087830002e10f06000184be1000140fe470000704f810003e14000f850007c5c000d84782ce5c000f850007c5c000503742ce7000199c0001018f20f850006435e2e79c,
    0x3c0800180af830001415f060006c33e1400190d4488001b04f810001621f060002c43e0c00079000072400003827c08000b08f830000c15f08000485e630000f869cc1e3000139c0001e70000b836c24e70001f10000361a638790000402cf39c90,
    0x1e040008843c88001212f850000e21f0a0008867244000d827c08001f060007c18000f20000e480000b04f810003e0c000f860007c580009097c1ce58000f860007c5800058d6c1ce58001f10000061db0c790000262de2dc90,
    0x0f020004421e4400018a7c28000710f85000262f9200006c13e04000f830003e0c0002877c4800231bc8f0001609f020007c18001f0c000f8b8001808b839cb8001f0c000f8b8000718f867c18001117c8c0003e24e1ef860003c5e14798c,
    0x07810003015f06000282be0c000d867c28002219c910001e0df020002c23e0c0005847c18000f20000e480001f040009cb8003344000f8b80012099a29cb8000b0cf850007c5c000b849ce4e5c001f100003a1d3139a2000423b923c90,
    0x1e04000c057c18000a0af830003619f0a0004c672400007837c08001308f830002611f060000421e3400088ecc68001f040005421e0c0007910007244000683cd11e4400139c0001e700004039cb4e70001f110002410f1f39c000624331bc91,
    0x07810002e14f060000c2be0c0005897c28002117c8f0003609f020002c43e0c0005887c180003127940004437c280001c13e040001057c18003348000cd20000c08794cd20001a0af8400074573160007442e1672a00078800010407900004033317c90,
    0x07810001219f060002433e0c0007900007240000d827c08000f08f830000c11f0e0001823e1c00110de470000b04f810003e14000f850007c540000867c2ce54000f850007c540007055c1ce68001f100001a11f14f850007c57019c90,
    0x07810001e15f060002c1ce7000079000072400003827c08000d07397000280cb1e0000c51e4c00118de478000704f810003e10000f84000242f3180009cdbe20000f84000422f3180003033e21f08000f880001f10f84000443791fc90,
    0x0f020002c43e0c0005887c18000f20000e480000704f810000a0e72c0002c3be0c000d057c3800231bc8f0000e09f020007c20001f08000cd20001a12f84cd20001f0800058b662c000e869cd3e10001f100003e10a0a790000704a349c90,
    0x1e04000c087c20001810f840001e40001c900000e09f020007c18001f06000242e68800110be470000b04f810003e0c00079400078500001116c19e5000139c0001e700004039cfce70001f10000181a738790000242cf39e14,
    0x07810001615f080003024e700001893ca000221be140000e09f020007c18001f060004839e4c00110df098000b04f810003e0c000f880007c6000139b7c40001f10000f8c000272cf880003c400007883c80003c31c90,
    0x1e040005887c18000b10f830001e40001c900001e0df020000c33e0c0005857c1800060a789000223b31a0007c10001108f830001e50001e140002a0f3487940003021f08000445e634000f833c4e684001f100000e20f12794000462fc29c90,
    0x07810001621f060002c43e0c00079000072400007837c0800090cf830001615f060000c31e3400088ecc68001f040007c20001f08000c862244001398cd03e10000f840001e70000c837824e70001f100003e102387900006630739c90,
    0x1e040006049cb0000a0ef84000141df08000e8b662c0003827c08001f060007c1800180af8900064339200002c13e04000f830002415f080007cd0001610f839cd0000f1e000e47800273a78f000783c00119d3c78000f3bc8f,
    0x0f020007c18001f060000429e4000088ee47800052ef067c08000d093960001810f1a0004429e3400088ecc68001f040007c18001f12000e8b662c0003047c4be0c000f890001e74000c047c4be0c001c9d0003e1971339d000463591e79d,
    0x07810000a0e72a0005033e140007867c28003121c8e000182431cf810002611f060004c23e0c0000843c6800211f98d0003e0800139a0000619f080007cd0001a0661198ace6800139c0003e680013954444e6800199c0003c29f0f39c000346b91c79c,
    0x07810000610f200007c40001f10000cd20001f06f810001e080013960000619f0e000f8b0001c04f810002211f060003ca0003c2800038a3e08000f880007c58000f079cc3e20000f940001c10b24f880003c592179a4,
    0x0f810003e04000a857c18000b0cf850003c633180009ccbe08000f810001419f060002c39618000916cc6000160cf827c08001f080007c2000122f98b0003e09f020007c20001e2d98c0001a1632cf840003c480001133c90001027e12,
    0x1f020007c08001f06000502be10000f9b0001805b0739b0003e040005849cb000140a5940004237c280009ccbe08000f830001618f280008c67850000e817c10000f120007cd8001e06f890003c48000e093c90000737e12,
    0x3e04000f810004e5c0006057c48003e2e0000c44e6e72e0007c08000610f870001e44001c910003205c047910003e18000f860000e67316000084c069f0cf810003e18001f170003e0c001f110004e70f0c7910004237e2fc91,
    0x7c08001f020007c28001f0a000f8a8000406f819ca8001f020002823e0c0004867c2000331798d0001e05f040002823e0c0001867c2000281dc910001e05f040007c28003e2a000543ce68000c8be468001f0e7847c2800331af9a,
    0x7c08001f020002c33e0c000f07342800091de120000a17342f810003e0400139a0000619f080007cd0001f033159cd0000e12f830001225f08000648662c000f820001614b080007cd000272aa879cd000191bc8b0003e1334278d0007850c3598d,
    0x0f810003e0400139a0000a1df0a0007cd0001e12f819cd0001f020009ca8000f26000f098001d02f863c98001f080007c20002317c910003e08000f840007c54000f84542ce54000f930001e10b0e7930007241f35f15,
    0x0f810003e040007097c18000a0af8900022473160007c49e457020007c0800060c7830001e48001e120001619f027920003e10000f8400044339200001041e41308b810003e1000088ccc58001f0ae897c20003e24000244be10f240004860c85117e12,
    0x7c08001f020007c18000a0cf840003c5f31a0007c13e04000f810003e14000f850002c573180007c10611f020007c18000c0ef86000366631a0004c11e0df020007c28001e2a98b0002629f0cf830003c380001113c70000239c8e,
    0x3e04000f8100032157060001833e14001517cc60000c0ef867c08001f020007c1000150cf8400024333160002c64e65f020007c1000180af8400022333160005c1be09f020000c2be100018919510000912f847c10000f1a0000911e34000f9a,
    0x1f020007c08000a0438c0003e24001f180000809f12f810003e040005029cf800180af870007c60000e819cc8000f060007c48002317c910003c05f060003c3000131b98c0003819f06000e076630000e897c30003920f99,
    0x3e04000f810003e0c000f860003c5791e0003423e0df020007c08001f040000c23e14000f15cc5800111258b7c08001f040009ce8000f3a000143ae09f020007c3000311a98b0001e0d60cf820007c74000f097c2be18001f16,
    0x070ef810003e0c000f830001e18001e130003e0df0c0007c10001f040004024e78000f9a0000625f0539a0003e080003057c20001f34000140be0e734000182be10000f990003e0e32af820003c340009863c68000c2798d,
    0x0c0278c0004e60000f850003e14001f180001e05e0b3980003e0c000f830001e18001f160003e0df0c0007c18000f26000f098001d033990003e14001f160003c05b073960003e4c00078c7c3000391cf99,
    0x0a067300007c18001f06000644be14001f170001e2df0b3970003e08000f820002c15f0800078b6634000081602ce65f040007c10000d10f84000186731a000700ae0df04000742be10001f170003e055053970003c30000f860007c5a11798c,
    0x13980000609f020003c10a0400078c00066300019a00c69e300013990001e085020003443e10001f180000a067323980001e0c0007860003e64000e067c18000c099a0000185f3160007c4be0c001f0c0002681808f86000422f34998c,
    0x3009f020000c13e040013960003215f08000f8b0001e0431a9cb0000304f810001e085020005c39e1000108ccc58001f02d873c58000f060003c30000f320007033e0c000e057c20003e2c0007c13e0c00060cf05800273af860000849316f99,
    0x0304f810000609f020003c18000f0c000485e634000e067c18000904f810001a09f020004823e1400148fcc6800273d39894b0000d04f810003029f0a000845f85000078f7c0ce78000e047c2800311de140001209a02f830002837c160009ce3e18000f99,
    0x2c21f060007c28000606f810003e14000f15000046a72a0007c10001f040007c48003e2c0001433e0a72c0007c10001f0a0000c6662c000d83782be08000f890007c58000e814c4be0800138c7c58001308f893c2800321bf15,
    0x0f830001209f020007c18001f14000445f240000f014c13e0c0004827c08001f060007c3800182fc8e0003c05304f830000a09f020003c28001e2a000182ce54000f870001e6f318000cd0961df060000c5fc7c0007107c28001d35f15,
    0x3e10000f830003e0c000f840003c5c00011b9cb8001f0a0007c40001f08000247f8480005097c2be10000f830003e14001c0ecc68000504e857c18001f10000445e6340005027c43e0c00120bf068000f0ef857c20003c27f17,
    0x0f042810004e600006097c08000f102840007c60000f889cc0000f042810004e64000a057c20001f320006c0ae227320002c4be040006887c20003e300007c11e1e7300003c30001f320007c18002e21c8b0001415b08f86000222df33c90,
    0x0f88000140df020007c28001f0a000f8a8000d02f059ca8001f040007c10001f08000845e634000b016c42e08000f820003e1000079c0001e09b0939c0003e14001f150002a1e734000f8e0000a0cf857c20003a2af9a,
    0x9cb0000f042810001825f02000503be10001f160004e758093960001e085020009cc8001c0af840007c580007011ccce580005897c0800030ef8400026333160007c4ae11f040003c30001f320007c18002318f8b0001c49a08f860003e67c2de12] = some [] := by
  decide +kernel

-- p = 73, a1 in [4, 5]: 12529 prefixes, 60 bad tuples
theorem c73_2 : mainCheck 73 4 2
    [0x1f040007c10000606f89000120df12000507f22c000f810003e08000d047c30000f1a000e4680021420845c11e340007940000a0df0e0007ca0000a1c7823ca0000506f860003e50000685cd19e50001f0d000360db1278d000185d729c8d,
    0x3e08000f820003c117120005823e24000a0ee458001f020007c10000b065910001e34001c8d0001441f0478d0003e28000f8a0003e500008037c53e08000f8a0003e50000e89cd23e28001f0d000020e72ef8a000322d93dc8d,
    0x07810003e08000f890003e24001f100001e09f020007c10000506f870000c0df0e000f880000f04f810003e10000f84000422fc1e00098b4e797080007c20003e220001c4be2000098ff05800272cf88000185383ff11,
    0x3e04000f81000120f3460003c78003c1e0007c13e04000f81000180f3480002c1be1c001f100003e09f020004c1be1c0003037c38001d28c8c0003e09f020003c28001e49b110000e29f0a0007c78000b14f850006237e21e0f,
    0x1f020007c08003348000281be1c001f100001631f027900003e04000a087c3000180af860007c40000c867c100012067920004e74001c9d0000c0db0ef820001e10001f240001e21f08000f8e8000f10f840007443817c9d,
    0x1f020007c08001e08b830001e3c001e0f000380cc10f810003e04000f870003e1c001f100003e1df040007c48001f12000f880001d02f820003e1c000f120001e24f240007c78001406f873c78003649f12,
    0x3e04000f810001e4c000d057c18001f26000cd19e4c000f810000a11f060001423e0c000f100001e05f040007c38001f0e000f070000f02f820003e1c000f93000668cf26000f870001f065873c70001f27f10,
    0x0f02000282be08000f890003e2400048cf100000f04f81000140df04000281be0800078b000722c0007827c08001f080007c20003e24000cd1e690000f840007c48000f037c21e48001f0b0001c0df12f840003032e49c8b,
    0x07810002815f08000302be10000d037c20001e48000300e690000f820003e080005837c38001919c8b0000c2d804f810003e08000f890007c480003822c59e48000f890007c48000e88143be0800030df858001f0e5847c48003e25f24,
    0x0f02000281be080005037c1000030af870003c900007827c08003346000281be080004867c38003e460003c13e04000f840003e10001c8c0003825f099a30003e1000180ef078002736f880007c30000e847c40003e49c8c,
    0x07810002214f180007c40001f100007920001f10f810003e08000f820000a0df0c0006c9f22c0001136013e04000f820003e10000c8be460000f26f847c10001f0800018878380006037c33e0800130bf86000050ea887c20003e47f24,
    0x0f810003e04000a046c18000a08f830007c90000f84502be04000f810003e080005852c20003e480003858e35f020007c10000f0c2830003037916000141ae09f020003c48001e240007c13e24000d177858002336f890000e5f119f12,
    0x0f810003e04000f860003e18001a11e458000c06f867c08001f020003c98001f140007c98000f147940003e14000f8500030339160001c2ae25f020007c28001f26000309e68800050c7c58001f0c38a7c2800393ef94,
    0x1f020007c08000306f820000c0c73c0003ca00002427940003e04000f870003e1c001f220002a09a0ef810003e14000f8500078479180003c08409f140007c28003e440006c1be1df0a0003c5be5800131e7c50003c42f94,
    0x1f020007c08000506f820003e2400108ce4f8000e0af897c08001f02000181be080005837c3800281bc8b0003e1dd04f810003e10000f840000e539160007013e11f020007c20001e240000899e4800038d7c58000e1af897c20000f27f12,
    0x0f810003e04000a836c10000f140003ca0001f12f8a0003e04000f850003e14000f930002c09f0af810003e1c000f87000344791a000cd0cc55b020007c28001f26000382961cf260001864e38000f857c50001e26f94,
    0x07810003015f12000501964c000f870007c8e9180001c3be04000f820003e08000f870007c44000d877c08001f040007c20003e220002c1be08f220007c20003c1e000281be08f1e000f078001f08f88000503bc23e0f,
    0x0f810003e040002837c10001c0cf850005233c1c0007c41e19f020007c08000606f820003e1c00148bf078001c04f877c08001f080007c20001117e0f0001e11b0ef810003e10000f12000044cf24000f87662c000283743be10001f24,
    0x0f810003e040005067c18001f0e000f920000a147927c08001f020007c10001a0af840007c90000a843c2be04000f820003e1c001f110000c15704f810001e34001c8d0001608b2258d000783400028a9cf000181bc9e,
    0x0f810003e040003851c80001f10000f920002538f877c08001f02000304be18000f880007c900007853c9be040007820001e15f0e000688f22c000f817c10000f08000d88722c000e047c10000c1f98b000080c716f840007847c21f24,
    0x190cf810001e500004827c08000308f860003e500005866c09e50000f870001209f020007c38003e440007839c47344000240e68c000f870003e500009816c39e500007850002893c1e0001c53e14000521e458000714f85000185be44f94,
    0x1f0e000241be040007910003e1c001f110002025f0f9a20003e18000a056c08001f0c0007c98001912d86cd10000f040007c20001f260005c23e08000f840007c440002011c8be08000f9b0001c0df0ef860002e4d917f11,
    0x6433e04000c027c08001f0a0007c28001e2148c0002c19f12f850003009f020006013e04000a077c30002819c8b0002e20f0cb8a1c08001f080007c20001e240000809e48000f84000183f9160007c2bc21f080000c7f82c000f850833e10001f24,
    0x0c867c08000d08f810003e14000f850003c90000605cd20001f040007c1000273e000e4f8000f0c6947c10001f040007c48001e240003c49e48000f850003c43916000380b225f040007cf8001a06f897c2800291bf12,
    0x0c027c08001804f810003e24000f89000423391a000740be15f120006013e040006877c2800160cf850003c480001013c90000710f81000060df0e000245f23400078f7c466880007840001447c1e0003c43e10000d8df058001f064057c20000f27f12,
    0x6013e04000c027c08001f080007c20001e240000809e480001827c08000f042810001815f06000a465838000f837c4ba04000f870003e1c000f116458001f025912c38001f08000e88f22c000f871813e1000110c9c70001706f875c20000f27f12,
    0x3009f020006013e04000f840003e10000f240001804c099a40003e18000f890003e18000318e460000b04f837c30000f042810003e1800148bf078001c021023c3be18000f84000222fc1e0002c2963df08000305e63c0009837833e10001f12,
    0x3009f020006013e04000f840003e10000f2400024273480002413e04000f850003e14001a10e468000f14f827c28001704b81000161cb0c000045f2340002817c14e7c000f840007043916000601b415f080007c6f82c0006836c2be10001f12,
    0x3009f020006013e04000f840003e10000f120000404f240003c98001f0a0007c28001f260007c0bc25f0a0007c38001f0e0007c9800040339a7c38001f08000845c6700006875c29e10000e0b1c70001506f877c28002a49f12,
    0x0a037c0800190ef810001a1df0a0006438e14000f120000404f240007c10001f040007c30001f260009ccbe08000f820003e18000f930004e7df040003c2000141c7970003e09f08000906785c000f067c20000a49f12,
    0x1804f810003e180007821408001f0c0007087234000f827c30000904f810002e097020003c600039180007821a08f180003413e04000f86000103b91a0001829c51f0c0003c21e0c000f230002009f039a30007c30000f067c21e30000f93,
    0x0f860001209f020007c18001f06000988722c000b886833e0c0004827c08000d04f810003e18001c8c0001c0840c78c0003a21f020006423e1c0007930000e40f260007c18001e460000c0ae23346000f86000130ed897c18001f27c8c,
    0x03867c080033440004c09e400007850007c8800078f7c28000f220000c13e04000a063c18003e22000743465cf220003ca000140c7830007c44000b812c19e4400078a0003e50000f012813e2800018cf858001e0cf850007847c1fc8b,
    0x0f850001e440004837c08001f0a000f888000206f853c88001f0c0003c98001f0a0007c98001d02705cd10000f040007c20003e220005c23e08000f840003e4c000b847c10000e17c8f0002e15d0ce840007235627f11,
    0x281be040001857c080015067810004e70000f110000670f220007c300014067810003e18000c93e460001d033977c30000f040007c20003019c8b0002e11f040007c20001726c8d0003e05f04000f8e000060af867c20001339f11,
    0x1f0c0007c28001d10f810003e14000f11e458001f087867c28001f040007c10001f0c000245f230000f815c4b608000f820003e14001f1000018433440007c48003e200003c49e4800140b7c60001e06f894c28003a45f12,
    0x01827c08000304f810003e0c000f830003e50000f015c33e0c000f850003e1c000f850007c439180005c4be280019a20003e14001f220002625f02f850003e0c000f110002088f22000307be2c000f877c50003645f11,
    0x66880007940001e25d02000601be28000f940002e04b127940001e4c000d097c08001606f850003e4c000601cd11e4c0002823c60000906f850003e4c000a023ca1e4c00078400012379180001c43e1000018bcc60001b10f84000722de44f94,
    0x07821408000f042810003e0c000f830003037c1e0007813e18000b825c08000d04f810001a15f080003c980002207930001a09f020003c60003918000780961cf180007c1800091a7950003605b0cf830003e30000f867c18003620f93,
    0x1e085020007c40001f060007c18003e200005c0b621f060005c12e040006827c08000d0af84000603b9180007c33e095020001413e04000f8800070339160003c3aa11f100007c18003e200007c3ce79f060003063c2c000f866043e0c000f93,
    0x33460007c38001f0a0007c28003e46000781be28000f820003e0800139c00066700004817c1668c000f820003e1c000f110002088f220007c28001c29c8c0001e04f1ef850003e70000e857c50003239f11,
    0x05813c6000030279100018073440003c1800281dc8c0003619f060007c10001f040003c48003e24000387be24000f820000c10f16000f8900005147823c90000f0878b0003e500002817c11e50000b0ce458000b0cf830003e5241df12,
    0x2a15b020005419e04000f870003e1c000a0ee460001d0ae867c380015067810000c10f020005823e0c000c13e460001f0c8053ca0000f040003c48001e240007c0be08000f87000522fc1c000182a61df04000786722c000f867c48003c1df12,
    0x15067810002a0cf02000443be040007890003c48000e093c90001506781000221df020007023e0c00140cf078001f02f873c8800050278b0003811f06000246f22c000f833821e440009843c6800281bc8b0003e08000a0ce45800090cd037c48003917f12,
    0xcd18001406d810002815b02000582ba0c001f230001e04c0b9a30000a0db02000502b604000a057c18000f260001c81e4c0007820003e10001c8de458000f08f820003e1000100c9cd0001b0cc847c10000318f8b0003c15f06f840002842916f93,
    0x7c28000f22000344be04000f850007c44000a8a5c29e440003067c08000f260007c28001f26000440be14f260003c10001f08000f8880004023917c10001f080007c98001c06c867c10002e1998b000361e72ad840003235f27f11,
    0x0678f160005c42e08000f890003e2400059ef058001f020003c68000306f820000a0df0c000f86800272a7943c68000306f820000a0df0c000f868001908d883c68001f12000247fc3800139e7c50001419f0b0003c1df14f89000743b32bf0d,
    0x0cf1e34000b885c10001f120007c4800301df0d0003e040001847c10000306f820001e2c001e0b0001e3c71a78b0004e70000d037c28003e380007030690c0539c0003e24001f1c0000210604e8a9ce0003e160000421e0df1278b0000830f23e0b,
    0x0f020003c68001f120007c48003e1a0003c13e040005037c10002738000cd20003e380003c13e04000f840003e10001f0d0000e1cf18f840003e10001f1c0001c45f10000f920001d08f880006435e38e0c,
    0x0f810003e0400078e0000c0df0a000f870001a0af837c08001f02000141be0800139a0003c34000d011811e34000f840003e10000a1cf058001710e847c08001f08000f870000704f843c70001f34000741c058f12f840006032a1df0d,
    0x1f020007c08001106f840004e68000f0d000040de0278d0003e04000f820003e1c001f0e000180df0278e0003e08000f890001a43c160003013c25f020007c38003e1c000704360b3440007cd0000f0e7099cd0002c35f0d,
    0x7c08001f020007c18001f06000d05f25c00131898f3e04000f810002215f04000183be14000e0be4b800110e80598f3e040007900001211f0c0007c800001104057809e40000f830003e400001825839c0e73a000385be640013989cbbe0c001f0d,
    0x1f020007c08000f1e000501be20000f8f0003e0540478f0003e040000837c10001808f870003a41c180006c13621f020003c3ba080002837c40003e380001413e067380003c28001f1e0000c10c7df0a0006121e2c000f8a000582fe38e8f,
    0x273e0009cf0000f1e0000c23e18000f8f0002619e0278f0001209f020002413e040002837c30001f3e000280ce7673e000683be040002847c30001f3c0005c3b60673c0003c28001f1e0002c53e14000a12f860001b14f85000302df3ef8f,
    0x1e34000c027c08000b12f810000a0df0c000f86800233c78d0004e7c0004013c78000506f860007c3400139e3c6800030278f0001e30001e0c000060e73e78c0001e1000018ff058000710f840007c300005887c20001f3df0d,
    0x070cf810003009f020006013e040001837c20000a1fc970003629f0d39d0001209f020002413e040002837c30000c17e0c0004655f0c7930002e09702000141be18000f1c0002a26738000481be10000f0e000340d60278e000302df180007c28000e39f0e,
    0x1e085020005c12e04000f830003e0c00018ff05800170c7047c18001f0a0003413e04000f850003c380001113c70000b0ef810003e14000b10f060001202b827c28001f06000506782c000d813843e0c00131b9c5800100cb857c18000f23f0e,
    0x07821408001704b810001a09f020006423e0c00050ff0d8001e06f82cd10001704b810001a09f020006423e0c000f0e0004070f1c0007c38000f0a000386f830000284480be14000f87000382e7440003c6240df0e000149f230000b877c28000f23f0e,
    0x0f0239c0002604f1a0000c09e3c0007840001437c160001c43e10000f820003e08000f890003e40000d815c49e40000f820003e24000f0e7058001e02f895c10000c0b9a00003e400007837c11e4000098b8d00000710f840007c3bc16f90,
    0x1f080009cf0000206f810003e10000f9e0000e70602f880003e08000f820003e10001f0df06000130af897c20001f040007c48001f3c0007429e25f040004c2be0c0007900002080f20000805f2600013187c40000f40f90] = some [] := by
  decide +kernel

-- p = 73, a1 in [6, 8]: 14911 prefixes, 58 bad tuples
theorem c73_3 : mainCheck 73 6 3
    [0x4c11e2c0007823c58001f100007c40003019f0b0003e040003027c28000604f850001e2800060bcc980011067937c500027300002423e14001f180000819f0b0a09cc0001f10000f8c000030818c1ccce6000190fe488001f14f890007c2df32718,
    0x0f020001813e140003027c28001f12000305e64c000b8a7c0800120478b0003e20000f880007c900007827c080027300003ca0003928000101be14f280007c40003e300003043c13348000f8a0000e12f8a0001c2ee49c94,
    0x07810001e2c0019a40003e28001f0b0002691f020001414e5c000b885c10000f12000286fc5c0007097c08001f0e0007c38003e160003c11e1cf160007c380033240001c12e1f348000f090001e14f890003e34e17992,
    0x1e04000f8a0004e60000f8a0007c600003987c0800120478b000340df080003c480039400003c13e04000f850003e1400190cf85800190cf8a7c28001f0a000f8c00027333980003e800011a07c48001f33f18,
    0x7c08001f020001833e140002837c2800121999f0003618f10f810003e040001847c10000308f820007c2c0003837c09e2c000c047c10001808f820007c2c0005857c09e2c0005037c10000f1a00080d1e3400051f9c70001f0af023ca0003c2af8d,
    0x1f020007c08000c04f860001c09f0e00048672500005923ca3e04000f810000c15f080009cb0003c2c0004042e0672c0007c18001f06000f8c0e3800019c7c1be04000f830005033e30000cd0ca69f060007cb00001086827c1ce58001f0b,
    0x7c480033480007c38001f0e000f920001f020001413e0c0013990003e24001391000300a7327910000a09f060002413e18001f240003e0df0d9a40003e1c000f990004e61f0e000f88800170ef880004833e48f99,
    0x1e040009027c30001f0e0007c38000d1a78e0003e21f020007c50000d0478b0003e20000f2400018073480009cd0001f140007cd0000704b8a9cd0001f0e0007cd0000d1cd879cd000111f98e0000609f14f87000046aa17f24,
    0x1e040005057c20000a0af840001e20000f240001e09f020001413e0c0002827c18000904f860001837e160003c8be040001823c580027380009ce00023307948ce0000604f830005c30e160007c3ce607280007ce0000604f037c40003e31f24,
    0x0f020003033e100006067c20000606f8a0003c900007827c08000604f850000c0a72a0005c11e1400030e7c6800273af810000c0df080004c1be1400130b7c68001f0ab849ce000070a38400044327200007829e40f18000a07ce54000f880004861619f24,
    0x0781000120df140007c38001f0e000f920001f10f81000140df140003c18e2c000f880007c900013957c08001f040007c100033240001c93e24000f820004833e160007819e35f0e000f890000724f890002e36e17f24,
    0x1f020007c08000b08f83000381df060001877c300013987c08001f020002c23e0c00038a7c18001619f0b0002c1a72af810003e08000f820001c5fe160009cca2097020007c10001019f0b0004c60606f820003c48000f890004c2e419992,
    0x0f810003e040005043c60001f12000f8c00017113980003e040000823c58000704b870001e640007819cc8000a0478b0003e24001f180003e1e7300003c1800031bf0b0000e19f06000688fc400005867c1800362ef99,
    0x7c08001f020001423e0c0004847c18003e16f8d000301b346f810003e040001847c10000b08f820000641f1a0007446689f02000501b6080005037c10000a17f170004e61f020001c1be080013907c68000f08f839cb8001e1c0007c3800102a78e,
    0x3e04000f810003e18000f860001837e160006023e19f020007c08000308f820001e1c0001907c68000204f817c380027320002c1be08000f990002a2262ef810003e18000f990000e0930d3990003c38000e073c70003c4478e,
    0x1f020007c0800060cf850003e1c0018923c7000190af077c08001f020000c23e08000f870002c33e160001023e1df020006023e08000f880004833e160009cebe040005037c10000f1a00080d1e3400030ff870000d08f087c38003c2af8d,
    0x0f810003e040002829cc8001f100007920000c1b9a40003e040005037c28001f0e000905be34000882783be040005037c28001f0e000a05f8580003836c3be040005822c50001e180001c69e300004969c88001d085887c38002a31f0c,
    0x3e180005037c08001f0a0007c28003c44000543ae19f0a0002813e0400078b0003e18001f0b0002e08b0c78b0002808f02000281be0800078d0000454f1a0007c28003e160002c09614f160007d10000904f067c28000b34f8d,
    0x742be04000f870006690000f870007c900019a1cd20000f1a0002813e04000e057c10001f1a0003c11e28f1a0007c20001f080007c68001802f073c68001f08000785800134878b0001e3c0005027c3be10000f9a,
    0x3a15f02000241be040004837c08000f06f8600018339280007409e18f28000241be040004837c0800070ab840001e68000a849cd0001f040007c10000f1a000cd09e34000f820003c2c0003810c11e2c00018e7ca0000b127877c10000b1bf0b,
    0x3419f02000281be04000f880003e20001e220003e19802f880001409f020007c20001f080003073c2c000b837c13e10000a023c08000a06f820002433e160003c74e75f020007c20000c19f0b0003005f10f840003e880006827843e10000f8d,
    0x0f87000140df02000281be04000f870002433324000682be05f0e0002813e04000f840003e10001f0b0003a04f0ef840002808f02000281be0800078d0000454f1a0007c20003e160003c91a31f080006070e74000d034c3be10000f9a,
    0x0f870001e340019a30003e1c000f8d0001c1df039a30000609f020009cc0001f0e000f8c0001b0278c3c380009033990001e18000f8d0001c35f0c0003c18003e300007c4be0c000d137c70001c0cf83000282fe31993,
    0x3c68000304f8100004067300005023e1c000f8d0002c0734678d0000609f020009cc8001408f870003e340005818cc9e340001813c58000504f87000602cf1c000742be0510939a0001e0c000f990001e25f0600058dbe38000f860003c5df32f8d,
    0x3e180005852c08000710f810003e1800060ccc98000e079a27c30000a04f810000c08f020007c3000061ff0b0002a10b16f860002808f020003c20a0800079a000121c70b39a000060db040003067c2c000e832024c71f040001470e40000c827843e18000f8d,
    0x140df020002c29604000f880003e20000b0ccc980017065907c40000a04f810001e2c0003037c10003e160002c98608f160005011e040007841410000f1a00008a9e34000f880007c2c000f881409e2c00050e9c80001b067857c40003c2af8d,
    0x0a06f810003e1c000f850003e14001e220003e04f0ef850001409f020005011e040005037c10000f1a00008a9e34000a023c08001f0e000c067c2c0006013c8be1c000f850001c33e160007c09e2cb0a0007d10001104f877c28000b34f8d,
    0x281be040004837c08001d0af810001a0df0e0002866648000e877c09e480004837c08000608f81000180df080003cd000060c3859cd0001f040007c10003e160001c3ae08f160007c10003e160002c29608f160001470e74000f845033e08000f8d,
    0x078b0000c0672e0007c50000f0a000f858001714f850003e180001827c08001f0c000f858000a08f863c580027300007c30003e18000600b61a7300007c50000f1e000481be28f1e000e478001714f85000683341678f,
    0x01827c08000f18000080ce600009027c48003e18000740ce5cf180003c580027320007023e14001f0b0002a0a73278b0000406730000503be14001f0b0001c21f0278b0001e0c000f990001e25f060007d12638000f860001e67c19f0b,
    0x1f0a000241be040008077c08001f0a000a067c2c000301cd0be14000f860000c11f020007c28002819f0b0001811f0c5850003e08000f82000642fc44000300be19f040007c10000f320002819e26732000b8e66380006037c33e08001f17,
    0x078b0004e5c0004019cd0001d0ef850007c2c0003999cb9e2c00078c000380df10000281be14001f0b0002614b2278b000121df100003c30003e180007853e180007820001a39f1a0006c23e08000791cc70000b08f820002032723f0b,
    0x4e680001827c08000b04f810001e09f080007cd0001d12a859cd0000904f810002211f020001413e10000f9a000668f3480007c18001f06000a067c60000e863c63e0c000f830005033e300007c0a619f060004887c3c0006823c7be0c001f0b,
    0x2423e040001847c08001f060007c18002819f180001a13348f830001409f020001811e0400139f000667c000f81744ce7c000a023c0800100af820002c31f1a0007c4ba0672c0007c18002618f8d0003819604f830007c7c000e867c1ce7c001f0b,
    0x0a06f810003e24000e857c08001f12000385be340003037c0be24000f840000a15f020007c2000031be150003c0db0cf840003e08000f820001439f1a000300be25f040007c10001e2e00008cce5c001a152c70001a06f887c10001d33f17,
    0x05827c08000f18000142be040007827c20003e180005c44e600005827c080027320003c13e10000f990004e711053990000604f160003c13e20001f0c000140633078c0001e0c000f990000e19f0600048866380003867c18003e31f0c,
    0x2c13e040005827c080002033980001e09f080002c6fc30000f811cb1e4800078b0004e640007827c20003e16000386cc64f16000080ce600006027c38003e16000784ae04f160003c18001f320001c33e0c000f0f7070001b0cf830000635f33f0b,
    0x1e340005892c080002033980001e15f0e0007c68000d113983c6800070ef810004e640003825c38001f1a000308ca64f1a0000c09e2c0002857c38002e18d0b0003e2a72e68c0001e18000f99000268df0c00058d9e38000f83000604df32f8d,
    0x01019cc0000b0238b0000604f160003c1800031bf0b0000e19f06000cd18000b125810001c09f12000f91800170878dcd18000c0af810001609f0a0003cc800050a2829cc8000b04f85000182cf1e0007413e2a730000889f83c000d867c1800362ef99,
    0x02033980004e640001813c58000f060007cc800070cf83000668c00078c0001609f0e000f860000e039a33c60000c0af810002c11f0a0007cc80004159a39cc800070e3850007c300009853c59e30001c158c7000070cf830003a64e1df0c,
    0x04067300009cc80002033980001e0c000f990000e19f060003c68001f120007c48001f1a000380ae24f1a0003c580003047940007c2c0004903c69e2c000f890007c2c0003813ca1e2c00079d9c70000b0cf830003c6431bf0b,
    0x3e140001887c08001f0e0007c28002a17e220003e29f0a0001823e040003047c08001f0a000f060e74000f8a7c28001f040007c10001e2e00008cce5c000f820006c2fc440007c18c1df04000c472674000f8a7c28002231f17,
    0x3e240009037c38000f160007c48003e16000490be24f1a0009cb800130cf810003e24001f170003604324f890003e10000f840007c5c00020774226067320007c20003e160009cf3e10f1a0006073274000f820003c5db1b30b,
    0x3c08001f140007c38001f0e0000c6b244000b8a7c08001f14000cd00001f100007d00001f120007c30001f0c000086784c000f837c50001f0c0007d00000b0ee86cd00001e2338c0000e35f0ef860001c31f41e13,
    0x0f810003e040002827c28001f0e0002c5ce38000f057c23e1c000f810003e18000f86000142fe280006c1c685f020004c2be0c0002827c20000f400007c48001f0c000345ce380005923ca161800098cf0b8000918f877c30003c24fa0,
    0x1f020007c08001f080007c20001f400007c0be24000f810003e14000f850003e80000f857c4800273e0003c40003e3e0003c83e20000f840007c7c000f053c73e10001f10e468001f08f88000322df40697,
    0x1f080007c48000b04f810003e10000fa00003809f12b840003e14000f870003e1000030c7c58001e026877c28001f140007c28001f40000540ae29f0a0007c38000f2c00018ece5800139d0002209f0939d000222c740f96,
    0x7c20000f280003c58001f080007c580016027043c5800150a7810001a15f020007c20000a1a78c0001e11f10000381be040001827c30003e280008ce3e14f280000c13e14000f8b0000c2e73e0002c6fc300007847c40001717f1f,
    0x1e04000f890001209f0c0003c3800211b98e0002e1cf020007c4800060478f0001a08f1e000245f23c000f880001e4c0002827c20001f2600014b86103367930000a09f080007c9800071519b3c98000717e0e0000219e04f870004e33942f93,
    0x7c08001f020007c50001804f850007c440007917c48001f020007c50000504f870003e4c0002857c51e4c000f840003e10001f110003e20000f840003e4c0004827c21e4c00018bd078000f0b3997c20001e37f11,
    0x7c08001f020001413e100002827c2000051be1a0003e24000f810000a09f080001413e10000f110002620f220007c18001f06000385f8640003134c2be19f060007c18000f3938d000023cd28f847c18001d3338b000361df0cf830000c30f17f11,
    0x7832e040004827c08000904f810001609f0c000145f23c00068e8cd1204f260007c38000904f810003e1c001f1b0000c05d0f39b0003a21f020007c38003e360003813c1e7360003c28000517c8f0003e28000521e458000f1ef850000e33c45f1b,
    0x1f100000c13e04000f880001e09f080003c980007107930003e24000f88000161cb0800078d800071339b0003e0c000f83000244a71a0006c0be18000f83000303e7180003c0b621f060001869e3c000f827c30003e36f93,
    0x0f890003e20000f830003e0c00050bf0d0001f14f830001409f020007c48000f0c0009867868000f097c30001f100003c20a080007930000420f260007c1800071879d0003c05f06000e8d7830000f837c3000322ef93,
    0x0f890003e28000f890000e08f28000788ce3400139e9ce3e28000f8a0003e24000b037c28001f260005013e15f120002c09e300004837c28001f260002c73e28f260003c2000051b38c0003e2000018bcc60000f18f840006843c44593,
    0x3e100007890001609f020007c2000061b38c0001e11f100003c880027380007c20003e220003c23e20000f830003e0c001f110003e0df120007c18001f380007c33e0c00118be4a0001f0cf830003e7262238c,
    0x7c1800050af810000a15f020007c1800131d38c0003621b14f830000a15f02000142be04000f83000303e7180007c43605f060007c10001f0400078900010487920003e08000b11ccb800272d29d7c10003619c8b000340cf18f820000e2c719f12,
    0x05837c08000506f810003e1c000f87000263a7180001809e39f0e000141be040002847c08001608f830001a4cf16000702ba0da0339b0003e08000f820003c48000f890003e08000610cc70001b0ab877c10001e19c8b0000c0d70ef82000344c519f12] = some [] := by
  decide +kernel

-- p = 73, a1 in [9, 11]: 10990 prefixes, 43 bad tuples
theorem c73_4 : mainCheck 73 9 3
    [0x1f020007c08001f120003c70003c1c000640be1c000f810001209f0c0002413e18000a219c58001f10f870003e10000f84000062fc1e0007c23e20000f840004e6c00048b5c4be10001f0e0001614b0878e0006032737e0e,
    0x7c08001f020007c20001f08000c07e6300009027c23e04000f810001e400003067c28003e200003c2ae04f200001813e240003021ca8000517c950001e38f1ef810003e10001f100000e08e127933c80000c1f98b0003e16734f840006653349f10,
    0x3e04000f810000c09f060001813e0c00010c9c58001d04d037c08001f020001813e240003021ca800191bc950003e200009027c18001204f830002843c1c0009cabe1c00139f000787c0004855c4ce7c00079f000361a32d39f0004e2f81de1f,
    0x7c08001f020001813e240003021ca8000517c950003e20000f810000a19f080003c78003c1e0000419c4df0278f0003e14000f85000684341c000404920960ef850003e14000c109c5800040cf844813e14000f8f0004a69f08f85000707cf35e0f,
    0x3e140003077c08000f120007c28001e23c8d0002e14102f890000e1df020001c3be04000f85000482fc1c0007419e39f0a0003c4000100478f000062f41e0006c53e200007840003c473180007043e1000060e3c58002736f84000685cb45e0f,
    0x0b0af810000e1df020003c40000f08000788e630000e087c20000304f810000609f020001414e58000310e468001f120000c13e040003851c10000d2438b0003e15b0d9a10002008f160008064e2c00078d7c4000201938b000380c50af840003a46737c8d,
    0x1e20000f870003e1c0007840004633c1e0007043e10000f890001609f020001c13e0c000f910000e25f100007c38000704f830003e440001817c39e4400078b0004e2c0009035c39e2c00198b0000814f16f840000a8981f38b,
    0x1609f020002c13e04000f830003e0c000f910001c04f067910003e111020001c2be04000c857c20000f420007c38001c0af810001815f0800030cce2c000e867c2ce64000f830003e440005813c2be0c00010be4e00015083947c18003c1cfa1,
    0x0b04f810003e20000f880000a09f08000145b234000a81744be20000f844408000b06f810001e10f060003d08001f0e0007c28001f0a0003cd0001802b889cd0001f0a000c0632340005812c43e14000f9a0001809f0b39a000443383afa1,
    0x7c38001f0e000442be04000482cd0800141dc8c0000a45f0af870003e1c0001827c08000f1a000f0680002205845c39e4c0013960000609f0a0007cb000070339d7c38000304f850003e58000082642ae0e72c000f868001f0c00080ac22cd2de0d,
    0x3e18000c837c08001906f810003e1800010b9c88001708f8a7c30000a04f810001409f020007c300039440007c1261b3440001811e040003837c10001e1c0007c38000706f82000442e7220005c0ba167380007d10000a04f86cd10003243f0e,
    0x1f10000641be04000f880002611f06000747f230000c06cd1be200005027c08001f100001821e080019924c780009279a25c400006047810000e0df040007870001f0e0005c1be08000b15cc58000814f827c40003a27e0c0003e0c929397000187f117f0e,
    0x669000139e0001e3c0005827c30001f1e0004c1e490f1e0007c38001f0e0004c13e18001f240001805f0f9a40003e1c0009027c30001f3c000240bc1e73c0003c28001f1e0002c53e1400088df860001b14f85000642de48f8f,
    0x273c000cd2000170e3810000a0df0c0007cf00015139a49cf000090cf810002e1c702000141be18000f9e0001a0e72b39e0000604f1e0003c600039180000c1e690f180003c20000c1f98b0003e20001f0c000280ce26f84000689281bc8c,
    0x140ce540004013c78000a0a78c0001e1000110be460001f100007c38001f0e0007c48002e1ce0d0002c09b12f870003e1c000f890003c38c1a0001413e25f0e0001416680000b0ee460001f049817c380013171a00001e31f08000805fc38b2fc8c,
    0x7c20000b04f810001609f020007c2000211998b0001e39602f84000021df020002c2be04000f84000343f9180007c40000e06f810000609f0c0003871e40000f067c2be0400139f0001e7c000d87781ce7c001c9f0003e10d1719f000383731679f,
    0x07880003e1c000f87000120df120005877230000f077c40000a06f810001e3c0007840003e3c000e087c20001f040007c100027400001c0ae1df040007c10001f1e0001c0ae1df04000f900001f04f840001a5cf2078f,
    0x0f860003e20000f880001e0c00030fe460000f02f830003e240003023c08001f0c000f8e8001202d897c30001f100007c48001f2c000282be25f100003c58003316000640bc20f16000f058001b04f830003c7601b98b,
    0x3e14000d037c08000f1c0007c28003e1c0007c3800272c000681be04000f850003e58000f8a389be14000f820003e08000f960001805f1339d0003e08001f0e0002481f1278e0005c333160007430e25f0a0000c59858e1dc8c,
    0x120b3420003c13e1c000f850003e14000a0ce458000f1539a7c28000f1a000240e684000c821cc8003e1a0007c30001202f830002405f06000f868001e14e873c68001f0a000808722c000b823ca3e1400060cf0580013053997c28001e45f0d,
    0x0f0278d0001e09f0e0007c28001f0a000506f22c000792349be140009027c38001204f870001e30001e0c0003e1800139a0003411f06000f8d0001b1238e9cd0001f0a000f8d0001f141827c28003e1800084ab21150a78c000202f435e0c,
    0x0482cd08000f1a0000c13e140001827c28003e1a0008cbbe1580e78d0002409f0e0000c13e1400078c000783000139b4c29e30000f830003e0c001f0d0001628b0678d0003e0c00148b9cb0000b173967c18003e18000200ce64c0878c000322e32df0d,
    0x1e04f260004813e1c0009027c38000f18000f060001f0c0003c68001f0a0007c28003e1a0006c43014f1a0009cd0001e02b830007c34000e077c19e34000f850007c680000817c2e688001f0c0003c11e0a78c000202fe1be0c,
    0x7c30001f0c000480e6840000833c7800321b88b0001610f1ef860003e18000f87000060cf18000245f830000d027c3be18000f870000406730000606f8300008845c3be1800078500014879160001c53e1400060ccc78001b14f850000e8be1be0c,
    0x07827c40001f0e0007c3800273e000e4f8000c04f879cf8000f0c000240be100004817c20003e1a0007c13e18000f830003e0c001f0d0003e0df0c0007c18000f46000480bc1df060007cf8001f068829cf8001e1bf13,
    0x1f0c0007c30000602f830000c05f06000e06f22c0009889cd3e18000f860000c10f040003c90003924000247bc18f240003c70000c02f830003e380005022c31e380002817c10001f1c0007c38003e2400090abe28f240000878831f1dc92,
    0x1f0e0003c30001f0e000180be2400080ef060000f18f860001e4c000f870004e60001f130003205e0e7930001206736000180be20001f130001e31f0c0003c18000f46000440861df06000f8c0001912f83000222ce47c98,
    0x383be0c000b019cd0000c02f830001805f060007868000c02f883c68000910f870000605f0e0009cc8001e260007c30001f040007c10001e35c8b000202451739b7c10001f04000b8d722c000a877c23e08000f990002a04b062847c10003a27f0d,
    0x1605f0e0003c68000602f830004e78001f0d0002e2033c78d0001e1800139b0000c05f100007898000f18f860003e08000f820007c34000f827c30001f040007cd8001f08f820007c78000f847c10000f37f13,
    0x7c2800090278d0001605f0e0007c2800041bc8b0001638f1af850002409f0e000480be24000f8500058339160007c50609f0a0007c18001f06000cc8a434000f860003e0c00028ef86800050339a7c18000c19f0b0002c29a0af830003e8b825f0d,
    0x1f0c0007c30001f100007c40001f44000600be21f0c0007c30000f280009ce0001f280007c366840005817c38000f0a0007d10000f14f850003e20000f940002e10b1a7940007c7000078a7c28003e1bf21,
    0x0e05f08000500be18000e011c70001206f840003e389160003ca4e5cf1c0007c38001f0e000481be10000f9b0001609f0f39b0003e1c00078a00014879160004d13e280008019cb8001f360001443e1e736000387ce30000f850000e38f38f9b,
    0x139a0002805f0c000cd08000f1e0003c780033499a10002805f0c0003c38000102f840007c6800139a7c38000a02f860001e14000d94f060000714f850002c0a72c000f908000f1cf870007c3c00058a7c28003e43c8b,
    0x3e18000901cd08001f0c0003c78000f1e000180be25f0c0007c38001f0c0002c0be0c000f9b0002609e0d39b0003e1c00078500014879160001c53e140001019cc0001f36000280be1df0c000f878000b14f850005831b3678f,
    0x4e68000a017c300006027940003c05710000f8d0000e050a13c34e68000f870003e1c0003017c40003e340006439e367340007c38000f14000290f22c0003014c33e280007817c40001f440004c1be21f0e0002c5fc7c000f850006263e1bf1a,
    0x0a017c30001402f860001405f0c0003c28000a43c8b0000e29f0a000500be180005037c10000906f820000e3b9160006c14e5cf1c0003c38000906f820003e880001847c13e1c0007821cb8001f440003c73e1c000c0bf878001b14f850003a51f36fa2,
    0x1402f860003e1c000f870001e1400048e3c78000714f850002805f0c0003ca0000906f820003e500008824d09e50000f87000120df04000306722c0007847c13e1c0005819cb0001f28000346ae19f0e0000c63e2c00038a7c28003e43c8b,
    0x0901cd08001f0e0007c38000f0a000290f22c00078f7c28001f0c0007c30000306f820003e50000d812c23e18000f86000060df04000886f8300002837c3be180007817c40001f280002c0b21df0c0000c5ce30000f8a0003e3bc34f94,
    0x1402f840003e240005817c38001f120007cd8000202b899cd8000f1c000640ae1c0007827c20001f1c000342e688f1c0001413e1c000f890003e380002017c4ce6c0007830005c379160007c3000211f9990002009b08f830001e6f916f8e,
    0x3e100004837c38000b025860003e1000040c3ce0001f10f840003e240006037c10001f08000f868001f10f84000140df040007c48003e1a0003c11c24f1a000140be08000794000201cf280007cb262c000f887c20000a42f94,
    0x1f08000180be0c0007870003e10000a8ee458000f1cf870001e500009017c28001f080007ca000010ad84cd08001f140007c50001f280003c64670f280007c5000151dc8b0001e39f0e000f8e0000302b8a7c20002635f21,
    0x1f0e0002c09618000f870003e2800079c0003e0580f39c0000c10f040007c38000502f820002a3b9160005823e0df0e000502be080002817c10000f280000869e50000f8a0002a3b9160007c12e2970e000f8e000070a38a9ce000361af94,
    0x1205f080007c30001f060007c1800211678f0003a13342f830000c10f040003c70000502f820003e38000f870003e18000f8900072480005813c49e48000f830003e380001087c33e0c001f120003621b12f830007c35e1dc92] = some [] := by
  decide +kernel

-- p = 73, a1 in [12, 13]: 5525 prefixes, 39 bad tuples
theorem c73_5 : mainCheck 73 12 2
    [0x1f0c0007c30001f140003c28000b1bf180000405b0cf850003e1800139f0001e2c001e0b0000c1df0c78b0001e4c0004817c20003e180002813e18f260007c5000331e0001039e4cf1e000f858001714f85000323761998f,
    0x7c30001f0c0007c50000f0a0008877c300001016c33e14000f860001608f060003c58003c160005822e18f160003c98000b047830003e4c0005882831e4c000f8a0003e4c00078a3481e4c001f0b0002205f06f850007033e31e0b,
    0x0f860003e180007920000a09f08000f890000c02e086c4be18000f860001605f120009cb8003c2e000041ae0550d3970001c05f10000380be2000198ff860000202987cd13e180005813c20003e240007c12e20f240007cb8001f0a000189443f417c9c,
    0x048d7c2800061af850003e0c000f83000702f31e0007c2922cd1af890003415f040003c90000b025850007c48000f856851e48000e887c10000b025850000e3bc2e0002443e147053970003e0c001f120003c0df10792000682cf2e0007c2be24001f0c,
    0x644be140002917c28000602f890004e5c001e170001e171453970001821f0a0001c40e0c0005812c28001e180003409420f180007c10001f04000d89382c0013993c9b608000f820001a37e240007c4ce75f040007cb8001f02a829cb8003631f0c,
    0x0608f26000500be180013990001e3c00198f0001a18b2678f0002805f0c0009cc0000b067870007c600005083c64e600005017c30000602f870002237e180003c5ce71f0c000780ae1c001f180000c0a7323980007c3c000f85000063be1998f,
    0x3348000500be180005817c48001206f840007c900006894c1e690000a017c30000c04f86000240df08000f92000170f318cd20000a02f860001e2800088df860001e0321e7c50001e02b870002437e180007c3184672e000387f238000f85000382d733f24,
    0x2605f0a000cd20001f080007c2000331e000302be133480007c30001f0c0003c42e0c00079f0000a05a0d39f0003e18000f874418003e480007c29e1b3480007c2000241df0c0002621f0cf840001e2c00078f3c58001c3fe0b,
    0x240be10000f860003e180006047c1800241df0c000280cb1ef860002e24f040001821e08000a043c1000161af0c0003e25d0af840003e18000e817c1000241cf8d0000e05f12f860000a05f04000686fc30000f027c30000f1600008a1e2c000f9f,
    0x9cf8000c0278d0003e0c000f830003e7c0013957c18001f0a0009cc0001f0a000f8c0000702f859cf8000702b860003e14000f0df058000e1658d7c28001f06000f088001706f870001e44000f8a0002c3173ff18,
    0x139f0002805f0c0004c0be0c0005817c18001f3e000640ba1a73e000500be18000f870003e1c001f180003204f18f870001405f0c0003c2800111bf0c0001e3df0a0007c38003e300006c34a72730000605fc3c000f8a000782cb3ff18,
    0x3e280001827c28000f1a0007c50001f1a0003c0b828f1a0009cf8000504f870003e28000f9f0001a04b16f8a0001e180005097c28001f3200084cbe180007830003e34000e067c1800211cf8b0000604314f830001c35e3fe0b,
    0x2405f06000500be180009817c18000f14000786f82c0013987c50001402f860002605f060002c0be0c000e93705800091ef839ca8000f180003c28003e180009cabe140007870007c300002812c63e1c00018bf8d000160ef85000663db27f0c,
    0x1f0c0007420e3c000f860002405f060007cc8000a1eb869cc8000502f870003e180009017c18001f3e0005c1b21a73e000080ce600007850002237e180006c53e140003815c38001f320009ce3e18000c0e7c58000714f850003045f3fe0b,
    0x500be18000a017c30000a02f860001e2800180bcc78001e0321e7c50001402f860001405f0c0002409e3c00060bcc78001b0d9a39cf8001f0e0007c38003e180006443e1cf180007c38003e180002c9ae1cf18000245fc3c000f850002437e31f0c,
    0x2805f0c000500be180005017c30000f0a000446fc30000d8a7c28001402f860004e640004837c10001f320007c4cc5e7320007c38001f0e000d06682c000601cd03e1c000f870003e64000d03743ce64000c0bf878001b14f850003837e24f99,
    0x020cf1e000140be1c0001019cc0000f0a000c05e63c00078f7c28001f0c0007c30000306f82000182f31e0006c09611f0c0007c30000306f820007c30000f812c23e180003015c38003e180007c11211f0c0004883c3c000f8a000446331ff0c,
    0x0502f860004e600002837c30000602f8a0007c60000e899cf4e600007930000a0df0c000581be14000f93000281db0c7930001e300004837c28003e180001409e4cf180003c20003e180002c43e1000030e7c78001b10f840001a34f33f0c,
    0x3e100013980002a047360007c20003e300000412a0570939800018073420003c98001f080007c9800090c9a33c98001f0a0007c28003e300008513e167300007c28001f260009ca9e14f26000645f26c0008013c43e14001f0c,
    0x04817c2000273e0007c18001f060007cc8001f04f860001e300001817c28003346000f8600002467930002805f0e000640be14001f0c0001e14f1f39f0003e0c000f990000e51f0c0007d1800170eb857c18001c46f93,
    0x1205f08000240be10000f830003e0c00120c7c68000d099a47c18000f240002c33e080002817c10003e240007c09e18f240002c33e080002817c10003e24000144be04f240007c18001818f8d0003c25f06000248f838000f870005833e25e11,
    0x180be0c0005857c20001302f8300066840013a10003e18d079a10001e480006017c18000502f820007c48000e836c09e48000b857410000502f820007c48000d82c921e480007817c10000f1bf0c000160cb1278c0003e84000f87000728aa253a1,
    0x5408e34000a017c38001f060007c18000c19e0b0002a1f348f830003e100007930003e10000f930001231f0939d0004e7c000f840003e7c000f829cf8001f060007c98001f0c000f8e8000902f847c1800173ef99,
    0x07860000c05f10000180be200007830004463c160007033e0c00078c0002805f0e0001c38e14001f0c000341d808f860001e4c0019a30007c300005882c39e300002847c38001f260007c14e60f26000f918001f12f830000e39527f0c,
    0x3c28000d0878b000301cf260007c50001617e100002e29f0a000240be240004817c48001f14000e478001714f850003e0c000f830001833e160003c1be18000f830000639f180003c1be18001f0f0002009f14f830002e3242bc8f,
    0x0f8a0001e2c0005823c18001f14000f858000b0ef8a3c58001204f860006688000f8a0003e88000f850003e20000f880007c2c000e837c41e40000f880003e88000f047c46688000f900000a0df107900001a3333fe10,
    0x3c28001a08f830003411f060007c50000419c8f0002205f06f850001c19f040003833e08000f8a000123391e0003c53e14001396000160cb040007858000d025023c58000b065820007c58000f023ca4e5800190fcc68000b24b897c5000362df0b,
    0x0f850003e14000b017c4800140ef8a0000e35f180001c80e30102f850003e140001823c88000502f8a0007c2c00070d7c29e2c0005817c48000a02f8a0007c2c000f874c53e1400078300018333320007c30000b21f0f0000604320f830003831f23f0b,
    0x0f850003e14000f830003e0c00038db85800052ef057c18001f0a000340be10000f8a0007840000b827053e1400078c0003e28000f8c00006057147850003e0c000f8c0003e18000f900001e05b067900002e3342be10,
    0x1f0a0007c28001f060007c18003e16000580ae15f060007c28000f0c0007c5000061af8c0003e09f0c0007c40001f10000f858001f049853c58001f06000f8b0001f06f860001e400007883c80002727e10,
    0x1f0c0001813e28000f830003e0c000f0b0003c18f160003c28001f0c0009cf800333e0003c53e14000f880003e20001e100001e41f0a0007c18001f440001c62e21f060007c80000314f839cf800362df0b,
    0x0f850003e14000f830003e0c000e0cf080001b10e867c18001f0a0007c3000273e000ccf80003059a27c3000272c0004443e08001f160001405e0b3960003e0c001f16000220970cf830007c7c000c81741ce7c001f0b,
    0x7c28001f0a000180be0c0007900007840000f844829e40000f850004e580006017c40001e160001c62414f160007c10001f040000461e48000f891c32e14000f820007c580007832c33e08000f900000e0df047900002e32821f0b,
    0x1c0be100005823c18000904f830002605f080002467c2c000b8a7c24e6c0019a20000a09f080004c0be10000fa20003e14000f880003e20000fa2000361db119a20003e2000078cf8580007093977c4000361dc8d0001804f20f880003e8861be1b,
    0x03817c200033440001413e100009817c20001f440007813c1b3440007c5000272e0007c50001f2e000581be1a72e000380be20000f8a0003e88000302cd09451d140002c09e10000f97000040db04a819cb800031ff0e0003610f1cf8a0002e5d945c8f,
    0x1c0be100005823c18001802f830004e600007980002e10d273980001e140002827c20001302f840003e8800078a7c28001e02b830002405f060007d10002344f850001e20001e100003e11f100009c80000b20f88000482cb31e10,
    0x1209f060001413e10000f880003e2000078cf8580016059a07c4000272e000780ae0c0009017c18001f2e0007c24e5c000606cd08000b027840003e5c000f850003e2000038cf85800070d9a17c40000c1b9900004e6cf20f880001a31f2fe10,
    0x0902f840006684000f8a0001e1c000f910001e39f0e0007c30001f0c000440e68c001f160001c39f0d3960003e180006013c68003e2c000200be1b3420003c18001f220003853e0c00060ecc6800170e7830001449f19f21,
    0x4e58000a017c38001602f890001605f08000f8b000053af899cb0000f160002c6be140005817c20003e160002c71644f160005043e140005017c38003e16000342361cf160003c18000c199990003e18000f0f7070000f12f830003e3322df0b] = some [] := by
  decide +kernel

-- p = 73, a1 in [14, 17]: 7635 prefixes, 56 bad tuples
theorem c73_6 : mainCheck 73 14 4
    [0x3e28000f8a0003e10000f840002a2ea1e0007410e29f080007c50000b067870001e38001c8e0003e140013950002405f0e0007ca8001c0688a0c6ce68000f840003e540002027c24e54001f0e0004e6df0878e000062e739c8e,
    0x0c817c40001502f830003e24000f890003e5400131a384ce54000785000321df08000343be1000018bf0a0001b14f850001605f060002c0be0c000f0f0001629f0a0007c48001f2a000180be19f120003cf0000602f867c48001c33f0f,
    0x7c28001f0a0004c0be1c0003017c38002319c930001a05f14f850003e14000c037c10001806f8200046339260000472e0a73ef850004e68000c037c10003e340004810241714f850001e1000078b0001e21f08000789e630000486740be10001f0f,
    0x3e14000f850004e7c0009037c48003e3e0007c53e14000f850003e10000f840003c3c0007853c78001f040007c10000d2398d0003e29f0a0007c10000f160000cf9e2c000f138c60000b22f847c10003e1ef8b,
    0x0f1e0003c50000902f830001205f06000f878000f1ef8a0001e1400139a0000205f08000f87800272af850001605f060002c0be0c00028ce470001c14f850001e1c001f1a0001e2df0e000f10800272cf870000c2fe35f0f,
    0x078a0001e14000f870003e1c00028ce470001f0ef850000e0673a0000c0be2400079400078500004019cebe280004847c10000908f820004e31f160003c7be14000f870004e840003013c5be1c000f940003e09e08f87000647721be14,
    0x2c11e2000078f0003c05710000480be20001f0f0001e20b2078f000160cf0e000180be2000139d0006674000f889ce8000602f870003c0570e000f878001f140001c1be1c00058bf8f8001d1058d3439e40001f1d0004e5d70339d0004633e3ff0f,
    0x1e3c0005833c38000602f870003c0570e000f878001f0a000441be080004837c10000f28000f878000f2678b3c78000906f820004e7400199d0003e2171339d000160672c0000c63e2c000981cd09e2c000f940002e0873a7940006063e1fe14,
    0x0f850003e14000f880001e10001f240001e21f080007c28000502f860003e2400090bcc68000f12f8a7c28000f20000240be0c000f90000240b3400007c40001f200001c14e58f20000e0b78340007887c20003a1efa0,
    0x1209f12000cd00001f060007c18001f40000783360f3400003c28001f0e0007c38000f360007c3be14000a017c30001402f840003e80000081c903e14000f83000243f31a0007c3be28001f1b0001205d0739b000222de4079b,
    0xcd00000b165840001605f060002c0be0c000fa0000668f3400002c43e100005817c18000b02f830003e80000c845c3e68000078a0003c0570e000387ce30000f850001405f0c0003c5dc3c00078f7c50000c1cf97000240df0d397000504df41e19,
    0x3e28000a017c28001f060007c18002c1f98d0003605f14d830002810f040007c38001f0e0000464e84000102cd23e1c000a017c28000502f820001e400001093c80001f06000485e634000b025c53e1c001c0c3c6800130cd847c18003c32f90,
    0x3c78000302f840003e0c000f830007c3c0006847433e0c000a043c10001f120007c48003e1e0000869e49f12000740be080002817c10000f1600008a1e2c000f83000423a3240004c31e25f06000946ae30000f867c18002e3ef8b,
    0x01817c20001f100007c18001f06000587ce30000e847443e0c000a043c10001102f860000a05f0400078f800110ac849cf800100af820003e2000030f9c60000f24f027c40001f0600030866340008812412e15f060005067c4c0007067823e0c000f8b,
    0x7c50001f140002c096140007817c3800121f98d0001e3c71af8a0003e280006853c58000704b87000242f31a0009ccaa15f140002c23e140003087c3800161ef8b0004e55f140003c30002318f8b0001e25f0c000f86f230000f830007c7fc3d98d,
    0x0f140002c0be0c0007850000604f180000c5fc68000e0a7c28000302f890001211f040003c0be0800130f7c80001b04f8a0001211f040003c0be0800068be470001f06b823c80000f02f89000062e7180006811a31f0a000c06f230000f87000667672f38c,
    0x4c23e240000823c5800060278b0001e0c00118c7c58000b0cf830003e14000f850001c09f12000f878000802f8a3c78001f0a0009cc8003c320007050e51f0a000300be24001f0f0003e29f0a000f8c8001b0cf830006878719f0f,
    0x2c0be0c0005817c18000f0a000280be1800078bb878000b14f850001e400004847c100027320007c800033407900003e1c000f870003e400002017c3e680000f87000302fe1e0006c53e14001f190000a3272f399000102df41e19,
    0x05817c18000b02f830001e140005819cb0000516fa00002425e06f850003e180004847c10001f0c0007c800009139a37c30000908f820003e18000f90000360960c7900000c0570e0000c5ce30000f8a0000a53c180007c13611f0c000085d239f2138c,
    0x7c30000b08f850003c057100003c1800141f38c0002e19f060007c4800273e0007c30003e3e0002413e25f0c000402be08000f890001c3e3180007811a05f120003c0be0800078b000067cf160002467850000d827c18000f2cf8b,
    0x0f015c40000602f880001e280007817c40000b17f1f0002204e20f8a0004e540004813c78000f02f880003e54000b84387ce54000f870003e1c000f950003e1e33b3950003e1c00018b9c60000f28f8a00028379180004023e21f0e0004c5be5434338c,
    0x0f140002409e3c000f870003e1c000c8e9c60001f0a000241be080004837c10000b033960004235f160000c12e05f14000241be080019a10004e840011a46c0e684000f87000262e7180002c6962df0e0007d0800150d3967c38001f173a1,
    0x7c28001f0a000180be28000f89000543b91a0003c72e24f0a0007c28000c0278f0003e2400060e3c58000c04b897c2800170278a0000a08f18000305e63000098a3c63a14000788000062f318000181ca61f10000885f230000f84000162f33798c,
    0x0602f8a0002c0df0a000241be140007880003c3b318000181ca61f10000581be140004837c28000702f87000145391a000242be1e72c0003c78000702f870003e3c0003822c49e3c0002823c58001f1e0003c29650f1e000506662c000f840002659b1f98c,
    0x0c05f14000703be1400078a1428000f080002ca162c000d887c20001f120009cc0001f12000f8c0001702e899cc0000f1e0007c48001f1e0005c11424f1e0003c600033180003009e3cf18000f060000b10f840006645f1f98c,
    0x0c05f14000280be24000b813c50000f080000c5e63000078c7c20001f0a0007c28001704f890007c880007857c4e688000f850001809f12000f910000b16d8a7c2800050c78c000243b318000340be29f0a000c45f830000f880001e2de1ff22,
    0x180be28000b037c28000906f850001e1000018bcc60001b10f840003e24000c037c10001f12000f910001f02f09cd10001806f820003e24001f2200038253059a20002407340000305e630000b827c29e3800098b8d00000710f840001a2fe4598c,
    0x0c05f14000581be140004837c28000f080007876630000d887c20001f120003ca0001f120007ca0000502f893ca0001806f820003e2400148d1c5800050258b7c4800110278b0003e500007819ce9e5000180ccc58001b10f84000324bc42f94,
    0x441e688000b037c28000906f85000120df120006c7f234000785100c660f1e0007c50001f140007833e08000f940001205f147940003e28000f067c10001e1c48d0001e2df0af8a0001e3000198c0003a0de1478c0007830000f84000708be1d98c,
    0x0f840004e600002827c28001f08000f8c0001e02e849cc0000f280001413e14000f840003e50000b813821e50000f830003e0c000f940003e09f140007c1800191fc8d0003829f0e0007d08001342f870007237230f94,
    0x0f8a0004e60000f830003e0c000f940003011f073980003e14000f850000a05f080007ca0000402d853ca0001f0a0003c400027200002c83e20000f83000224791a0004033e15f06000f880000b20f880005860f17390,
    0x0f8a0003e14000f850003e1c00090ecc6000190878c7c280014087820003e280002817c10000f280003c51e50000f850000a05f040000c5e630000f083c73e14000f870001c2f91a0002819e35f0a0003d08001b06902cd08001e30f94,
    0x0602f870003e14000f850003e20001f1d0003e2110739d000300df04000601be080007840001e2c0009843c78001f0a0007c40001e2718c000240df04f880004e6800139a0001408f2139d0007c2c00030b7c20003e3af8f,
    0x1f120007c48000b14f850001e2000110be460001f080007c48003340000240be0c000fa00002e19f06f890001205f06000240be0c00128b30680005079a37c480011027930003e800019a3cd00000f1b98b000064c502f880004a2e71efa0,
    0x7c48001f12000241be14000788000442f9180003c83e20000f89000140df0a0007833e0800160de4a80027352957c4800272e0007833e08000f970003e247053970002204f260007cb800160af869cb800122b98b0001e4c404f880007c91b38f97,
    0x3e10000f840003e0c000f830001c3be360005c40a39f080007c20000502f820001e34001e0d0004289f093960001e480002817c10003e240007c48001f06000f89000080a2817819e48000f8d000300570d3960004e2fe25e16,
    0x04817c18001f0a0007c28001f10000cc80000802f853c80000f08000140be080002817c10001f3800084e3e10000f850003e20000f9c0000c71f080003c68003c1a000640be14f1a0003c68001604b883c68001f41990,
    0x3e10000f840001604f120007c40001f2e000740ac21f080007c20001802f870003e20001f1b0000a05710f840003e28000f8a0003e5c0008017c53e10000f8a0001a3be240007c28001c16f8c000361cf14d880006288716f97,
    0x1f080007c20001f120003c13e1c001f120000c15f12f840003e100005817c28000502f870000836716000580e681f080007c48000a02f870007c4800058b3473e2400078300018373320002c33e0c00118c7c58001b0cf83000266762538b,
    0x0f890001e09f080007c48000f06000306e6640005867c18001f0a0007c28000b04f8700028379180006c20e25b0a0007c28000502f870003e38000282742ce700005017c38001f1c0001c13c16738000c05b2540003867c18001f38f8e,
    0x1f10000480be0c0005813c20001f10000145e64000038f9ce3e2000139b0001604f080007c40003e3600014d1e41f100007c50001f14000f8d8001714b839cd8001f14000f097230000f850000a2df2c000086a419f0ef880004e77819f1b,
    0x3c40000702f870000e05f0e0003c09e3000090df060001f080001c13e0c0003827c18000502f830005447c180003c63e200003827c1800180cf830000637e22000cd0961cf220003c580033160001c11624f16000e458001f067143c5800333998b,
    0x1e20000483cd08000c0278b0001e0cf16000506662c000f840003e24000f8900024073400000d078300001827c40001f0e0007c38002223e100001e05f12d870003e1c00090dcc58000704f897c3800131dc8b0006680f18f870006840f2598b,
    0x0f08000240be0c0004817c180011027930001e373160001c43e10000f890003e240008817c38001e4598b0000e21f080007c48000f20000f080000b1cb893c80000502f820001658b1a0005809e35f12000f8800033479a00002235341e10,
    0x121df12000240be0c0004817c180011027930001e37316000307e68f340000444be080009897c10000f18000f060001f080007c30001f0c000f080000e12f863c80001f0c000888be340005897c1be18001f0c0001e0cf1478c0001e38f47e0c,
    0x07840001215f06000582be0c00078c00078300005887c2000170eb820002e1d704000440be1c000f22cc58000710f840001e240019a000066800007927c4800272e0009cb800272ef890007c300019a3cd0000331f9a0,
    0x07840000e09f060001c13e0c0008813c5800381998b0003c0c404f840002e09f12000140be140002817c2800141be0c0003e200019a20000c05f0c000f910000d0d39acd1000273e0003cf8000f0f9229cf800393e0001009e40e0739f000383731679f,
    0x3c2000070af830002815f06000140be0c001511f060000b10f840003e24000f890002404f18000186f830000d887c20001f120003ca0003928000142e684f280003c58003316000200be24f16000e458000b025942c5800333998b,
    0x07840000a0672a000140be140002817c28003117e0c0003e20000f890003e24000901cd000013171a00001e31f080007c48000f20000f080000e02f89cd10000502f820007c88000d895c16688001f100001e4a72e790000062fe45e10,
    0x1e100003017c5000030cf850001e30001e0c0001621f080007c48001f12000480e68000098b8d00000710f840003e1c000f870007c880007823c8be1c000f870007c88000b813c3e688001f0c000240df04f870003e59e45e0c,
    0x0784000280df0e000501be1c000901cd00000341e0c0000e21f080004409e5000030d3c5800110278b00060333160006c43e10000f820003e0800078e3468001f04f890003e0800018dcc580012027827c48003019c8b0003e1ce20f82000244734198b,
    0x1e20000f890003e24000901cd000013171a0000020df12f880000a0df0c000141be180008813c9800122b98b0003e10000f820003e0800018ef08000130f3157c48001f040009cb8000e133999cb800392e0007c28e0a72e000850602fc19397,
    0x241be240005037c480018027930002204f2600048ae62c000b83308be2672a000241be240001837c48000f18000f060001f100007c10001f040000c7784000139e3ca3e18000f820000e37e2a0009cabe18001f0c0000e08f2678c000642cf3fe0c,
    0x1f100007c40001f0e0007c38002a2398b0003e20b227870003e200003017c48000d02f860000e5b3160007c2000272a000140be08001f15000083491cf889ca8001f0e000f8a8000c26b879ca8002819f180003615f0cf870007032749f15,
    0x3e20000f880003e1c000f870003e680000817c3e684000f880000c05f12000340be18000396cc58001f080009ca8000502f820007c54000f837844e54000f870007c540004019cd4e54000fa10002e0e73af870006841f35f15,
    0x1f080007c20001f0c0007c30001f34000600ba267340007c20001f100007408e3c000f960003624c0ef840003e2000078b000662c00098a7c43e100007830007c454180005c33e0c000f8b0003004916f830003e6901998b] = some [] := by
  decide +kernel

-- p = 73, a1 in [18, 36]: 7315 prefixes, 21 bad tuples
theorem c73_7 : mainCheck 73 18 19
    [0x0f840003e10000f830003e0c001c8b0003e1130678b0003e100003017c3000273e000e4f8000f1cf849cf8000f20000180be14001f100003e20000f830007c400004067419e40001f0b0003c2473e78b000403f93fc8b,
    0x0f840003e10000f830003e0c001f140001609e087940003e100002827c28000f0e0003d08000c0f9a10004e70000c817c28003e380003459e38f080007c18003e28000442be0cf28000245f244000f037c38003e28fa1,
    0x1f06000140be100007880003e0c001f100001641f100007c50000b027840003e0c001f180001228f0f3980003e14000f850007c700003027c2ce70000f850007c400005011c2be20000fa30000439f0af83000622fc39f18,
    0x1e09f08000cd00001f120007c48003e180000cebe24f180003c13e100007827c4000190f3990005c439160007023e227300002c0be100001019cc8003e400000cc9e433400007c48003e180008cd3e21f120004c5f83c000f830007c60641f0c,
    0x0f20000280be0c0002817c4000070278d0007c400019a3cd00001f0c0000c0be1c000f860007c400004857c34e640007840003e1800140be498001d0cf840001e0800171ccc70001c08f820007c640013977c10001e21f20,
    0x7c30000a02f840001405f080003c18001419c8b0001e19f06000280be100005017c20001f0c0003c6fc30000e823ca3e18000788000241df0a000f880000720f88000240673e000f8800003043987c40001235e0b000362590cf830007033e21c8b,
    0x7c18000a02f840001e20000f830007c40000982541be200007940001604f080007c18003e280003c1b004f280007c28001f0a000f8a00033423853ca0001f0a000f880000a023857c4000091bf0b0003225d0af830007c70621c8b,
    0x07880000605f060000c0be1c0001817c18001e20000782be20000f840003e100001817c18003019c8b0003e11f100007c10001f04000f900001d073987c10001f04000f900001b0f9a27c10000d17e0d0002c1d502f820000655917f10,
    0x0f880003e200019a00000a05f0e000f880000d030987c40001f10000300be180002817c18003e200001c0be0df100003c20000502f830002833916000040ae0df080003c10003e400007023e080003933c58001f0cf820003c83c2188b,
    0x0f8a0004e70000f870001e14001f0c0001e29f0a0003ca0000502f820003e28001f140003a25f087940000a05f040003c0be24001f1400066933420007c38003e1800094d3e24f180008c5f85800078a7c28003916fa1,
    0x7c20001f080007c18001f060000c67c2c000605785143df080007c20000502f820000a05f0400064672380019a03c93e100013970000a05f04000f8b8001b0d39b7c20001f06000f8b80008121857c1ce5c00090de488001f0e0001c6b031943f17,
    0x1f080007c20000502f880001e09f0e000f878000510f843c78001f08000240be200002817c38003e16000206bc10f160002c0be200005017c38003e16000542be10f160003c18000c199990000e19f0600058ee634000d867c18001e37f0b,
    0x1c12e10000b017c30001602f860001e0c000e8bcc6800150808d7c18000302f840000605f080003c500039220007c3800272c000140be14000f96000026a532f859cb0000502f850003e580006849cece58001f110001e19f06000045f474b2d98d,
    0x0f830000605f08000cd08001f060007d08000f18f83cd08000502f820000a05f040007c1800121bc910000a112447927c18000502f820001e38001e0e0003e15f0478e0001e05f040007d0800130b197cd08001f1c0006014e5df06000245a073923e0e,
    0x3e0c0001817c20000302f840003e0c001ca30001208f079a30001e1c0013960003e0c000f960000e59f0e0007c28001f0a000185be3c00078a7c38001f0a0007cb000273b3960003e8c0007857c50003e3af96,
    0x1f0e0007c38000b02f840001e09f12000487e634000d853c7be1c000f870001605f080001c12e2800090bcc6800273319d7c38001302f890001805f120001c7be2c000b8934a3e1c0007860004631f160003893411f0c000f86f230000f830003c5b32998d,
    0x2c0be1000139d0003e24000f890003e3c0002819cb3e240005817c20000a02f87000322a732000886be2c0006870c0ce58f24000280be1c0001019cc8003e3a000542ce5a73a0007c48001f1e0007c1162df1200070cf830000f83000302fe3af8f,
    0x1605f080002c0be100005017c38000f060008c63e2c000d867c18000302f840001e3c0007027c48001f1e0004d0be10f1e000180be140013990007864000b847454e640005827c28001f1e0000c0ca78f1e000f8c8001b0cf830003e3c517e19,
    0x1605f080002c0be100003013c58000f060008c63e2c000d867c18001f0e0007c38001f12000f890001904d897c38001f0e0009cc8003c320003423c1e7320007c48003e240005822e1cf24000f8c8000b0cf83000162f425e19,
    0x0a087c38000502f870001405f0e0003c18002318f8b0001e25f060007c20001f080002c0be24001f1d0002421f0939d0003e100013990007864000f840c5ce64000e097c1000281cf8b0001c30f16f840007c64000f86000583be3be15,
    0x7c30000504f840001e2c0007830003e2c000c01245be0c00139a0000a09f080007c30001f340005c23a167340007c40001f100007cd0000f02f889ce8001f100007c58000d22b883c58000a199900002c2080cf830000e31734f8b] = some [] := by
  decide +kernel

theorem sorted73 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 73 / 2 → Q 73 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 36 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c73_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol73 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 73 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 73 ≤ s * x i % (7 * 73) ∧ s * x i % (7 * 73) ≤ 6 * 73 :=
  solve_of_sorted 73 (by norm_num) (by norm_num) sorted73

-- p = 107, a1 in [1, 2]: 51039 prefixes, 4 bad tuples
theorem c107_0 : mainCheck 107 1 2
    [0x0f840003e10000d877c300005187970000a5732e0007c18001f08000cd980019113a20007ccc0005199d13e100005877c300016107930000c427260003c94e95f080001451e4c001f330000c20b0e594cd980033219930000620b385973c98003e67393,
    0x1f020007c08000b10f870000c21f180009087284000a0d7c63e10000f810003a34f0e0009d180039460007c222067460003c43e1c0009087c60002323ca00001a55f0af810001e24000f2e9c88001f0c000f918000f24f890005cca623ca3,
    0x0f810003e040005073cd8000c1339f00042473360009d33e14000f810002830f0e000245be30001291e530000650e056073e04000f880003e20000390f13800274e8885c08001f10000148e66c000f860002643c360002c5ce7df10000988c443c4f99b,
    0x0e847c08001d08f810003e30000f8c0000a427240007443e11f180007423e040019ae0000a21f1a000f9700033659ae0001a15f020001443e34001290e518001f0a5967c69e04000f8c0007cb80003a07c2be30000590e4a8001f120009c8cc4185ff2e] = some [] := by
  decide +kernel

-- p = 107, a1 in [3, 4]: 45526 prefixes, 7 bad tuples
theorem c107_1 : mainCheck 107 3 2
    [0x0f060003c92a100006043c9800051479300066433260007c10000b0ef84000061df080003cb800392e0003c33e0c0013a20000a19f18000f910001f0f3249d1000050cf8b0007c88000e8a7c24e94001f1700042b0f267970002043e45c97,
    0x3c18001a10f8f0000e1a7400004833e3c001910e4b8001f020007c20001f080004833e34000fa80000c34750f830003e10000f8e0007c7c000b857024e7c000f8e0007c7c0003856424e7c001cac000322473af8e0003263e3fc96,
    0x01933cb8001b0af840003615f08000143be38001910e4b8001f02000502be100013a80001818f2e0007d40001f060007c78001f1e000f8f8000920f8f9cf8001f1e000f8f8000d091a89cf8000923e150001024f2ef8f000705be3fc98,
    0x07830003615f080006c2be100009067c70003221c970003e04000e093c200027500001433e1c000fa80001e6df060009cf8000f3a000f0e800253e5843ce8001a0cf870007c7c0003848544e7c000f9d0003e3d80e79d0006649e3fe1d,
    0x7c08001f020007c48001f12000591e640000c080c13a25f020007c08001916f840001e64001c990001209e027990004e7c000e877c60003e3e0009504ea273e0003c30003e3e0007c23015f0c000f8c8000f18f860004247e3fc99,
    0x1e080005857c1800030af830001e40001c900003e040019b30001e78000a8f5c20001f3c000cd9be08000f880003e200007a20000e0db119b30003e20000f9e000260db1079e0007c400007883c88001f3dc91,
    0x3e04000f810002810f040007c48001e640007c4e6c8000f810003e2c000f8b000504b9220004413e39f020003c18001f0c0007ce0001e02f830003e18000f9c0003e09f060005c8dc40000e057c5ba18001f19] = some [] := by
  decide +kernel

-- p = 107, a1 in [5, 7]: 58849 prefixes, 10 bad tuples
theorem c107_2 : mainCheck 107 5 3
    [0x07820002e317060007c70001f1c000c0a7c4c00038e28bbe080005857c1800030af830001e40001e100001e11f040009d40000508f880007ca0000f83546cea0000f8e0007ca0000b8f5c1cea8001f100003411f1c7900007845e51e10,
    0x0f020007c100027500006023e24000f140002604f280007c1000060af830004e98000f130003c04f260007c30001f0c000c087848000f8c1cd3e18000f860007ca000080c7c34ea0000fa6000282df0f3a60003c50c21f13,
    0x06047c08001f060007c18000d0af840007ca4000c8a7c1cea4000f820003e080005067c200014219b5000300736af820003e080005097c30003e520004031e0e7520003c4aa10000197f080001d06b817c1000125d9910003e1c001f15,
    0x0f020007c10002744000301be20000f110001611904f810003e080003037c4800274000078800013027900003e14000f850001a48f2c0007c50e59f0a0007c28003e440001843e167440007d00001106f869d00003e23f10,
    0x3c880033660003c80000f0a7950007c400006012ca1e440013a200066d40004837c48003e22000385bc04f22000445be040004837c48003e44000543be273660003c60003e2000020cc6d5f1800030b7c54000f840003c45d29f10,
    0x03057c08001f1e0007c48001f12000188fc40000b81785be24000f8a00006073660007c50001823f100000407366f8a0002219f020007c50000a267a70003e0de1ef8a0003e24001211f880001f0400018f7858000e867c79624001f23,
    0x1f0a0009d10000d12f810003e14001f220003e29b1cf850000c19f020009d30001f0a0007d30001814f859d30000f040007c20001e220007811e44000f840001e4c000e036433e08001c18e4a8001f1c3987c38001527f11,
    0x7c58001312f810001e44000f8b0007c44000c8c7c59e440013a30002221f020007c58003e460000d23c25f1a0007c30001f0c000f918000234c864c0ce940007840007c440007887c20001d42c950000a2dc06f840003c8db27311,
    0x3e38000f8e0003e2c000f8b0001643c540007c08001f1c0000c23e0800078d0007264000b82183be3400139f0001a0df0e0007cf8001f1c4829d60001f160007cf8001d173ac0007c64000f8c0001e4536bc99,
    0x0f8e0001209f020007c7000180ef860003ec0000f8730ebe380013a00003e38000c077c30001f40000140be3b3600005843e040002847c40001f400000813e227400002863e20000c919ca0001f1e0001497264000f850003ac1720fa0] = some [] := by
  decide +kernel

-- p = 107, a1 in [8, 10]: 48691 prefixes, 6 bad tuples
theorem c107_3 : mainCheck 107 8 3
    [0x3e04000f810001e680006027c30003e340007c68001f020001813e1c0013a50003c64000f8c0003e10000f840001a40f220007c7be04000f840007c68000a8e7c43e10000fa50004e91f10f840000a42e35f19,
    0x7c60001f1a0007c60000f12000248728c0004087c6be24000f8d0003e30000c047c58003e32000140bc3df1c0007c70001e08b8b0007c64000c027c69e700007827c58001f54000080be3df1c0000c84e44000f83000484db54591,
    0x1e2c000f8c0003e24000f89000444b9260007c08001f18000681be1400079400072500005182ca3e2c0013a30002609f10000f918001f073249d18001f12000f918000f38f890007c50000f8a0002445749c94,
    0x0f810003e04000f830003e0c000310e4a0000404d0bcd7be04000f810001819f0a0009d08003c42000040aa327420009d20001304f880003e900013a29d03e04000f830003c5c000f8d0003e84000f8a0004640e4bf17,
    0x0f810003e04000a057c20001f140008881e680005077c53e04000f810003e18000f860000e41928000741be29f020003813e1c0003027c180017339910003210706f810003e180007a50003a3274a0005ca7240000e847c51618000fb0,
    0x1e28000f8b0003e20000f8800028539220007c08001f16000681be10000793000784c0009077c23e280013a00001215f08000f900000e1d9b17c58001f10000f900001d113a00007c4c000f890004243c41e13] = some [] := by
  decide +kernel

-- p = 107, a1 in [11, 14]: 51255 prefixes, 7 bad tuples
theorem c107_4 : mainCheck 107 11 4
    [0x7c08001f020003cd0000504f840007c68000f890003e040002827c20002744000f1100013050a27c40001f060007c180014207940001a6df0cf830003e0c001f1a0001e11f0679a0003e88000d877c33e0c001f11,
    0x3e04000f810003e0c000f830000e4b94200034aceb5f020007c08000608f8c0001e60001c980002009f027980001e6c0006047c28001f360007c09e6c000f830003e6c000f8a0007c6000030c6c13e1c001f11,
    0x0f890003e240002819d200005047940007c440007027c49e44000f8900066d40009057c58003e22000381be24f220001853e040001827c58001724f930000e08f36f890001e30001f350001e05f1800004a7840000f840007cd7c23e10,
    0x1f06000142be040002857c08001f06000908ce540009848d23e300002857c0800050af810003e0c0013119ca8001c16f8f7c18001f040007c1000072799f00024be756f820003e0800079b00004d4f36000f8a92400001037c63e08000f92,
    0x7c08001f020007c30001f0c0005485458000e841c6be04000f810003409f060003c70003c2a000182be05f1c0009cf8001a04f830003e7c0004933cb3e04000f860003e7c0001827c6ce98001f150001e71f1c0000880245f3fe15,
    0x0f810003e0400098a7c18001314f830003c5b9280007819e61f020007c08001e18f840001e54001e150001249f0279d0003e14000f850001c5a7240002413c3df1a0007c28000f200002031e14f20000f8a8000304f853ca8000f40f90,
    0x7c18000f3c000302be04000f830007c78000b863c19e780006057c0800274e0007c18001f4e0001c2be05f060007c10001f04000f8f0001f0e0007c10000f200005c0a208f20000348e680000609786be08000f97] = some [] := by
  decide +kernel

-- p = 107, a1 in [15, 21]: 59570 prefixes, 21 bad tuples
theorem c107_5 : mainCheck 107 15 7
    [0x0f0e0007c70001f180003c300038299920001e1df0c0007c70000304f810001e34001c9a0000c21c04f870001e7400018a7c18001f3a000381e6c4f3a0007c60001f3a000480bc30f3a000f8d0001f1af860000e41d49c9a,
    0x3e18000f860003e380013a60003e54000b8e7c38001f0c000500be10000a017c20001e340007c68001f060007c18001925e130003e0df0e0007c18001f2a000100be0cf2a0007d30000508f839d30001f2bf1a,
    0x0f860003e180006017c18000c02f830003c680008343cd0001f0c000300be0c000793000784c000a017834e80000f820003e08001521cc88000b16f876c10001f04000b908e40000f8f1d3be08000f930001205b167930006647235e13,
    0x240be10000f860003e0c000f830003ea4000984cd73e0c0003043c10000c02f8a0000a05f040003ca8001f0e0007c30001f120008494e400004857c23e24000f830001e7000050a5c33e0c001e1c0002011f073a30004e40c52f95,
    0x04817c20001f160007c18001f060007d48000f329b57c180006087820001619f04000140be080007950003e1c000a057c10001f1600090866780006857413e2c000f830003ea4000f01381cea40014119d60001f0488b7c18003c32f95,
    0x0f8d0003e340001823cd8000f120003caf24800059a7c48001f1a0007c70001808f8b0001e567200004c0ba39f1a0007c70000702b8b0007c50000a8a9d4be340007827c58003e280003013e38f280000c84e44000f830001257c5bf14,
    0x0f850001205f0c0003c70001f0a00078ae64400079c7c70000f36000240be18000f850003e6c0005922c6166c000f820003e08000f9b0000245f0479b0003e08000c929c80000606f827c70001423c90000140dd12f850003ea582b390,
    0x078c0001e09f0e0007c28001f0a000b8966400007987c60001204f870002409f0e0003c8800392200010e1645f180003cd0001e12f830003e6800071d3891e68000f850003e680001827c29e68001f110002409f0a797000404174dc91,
    0x0e8d7c38000922f870003e0c000f830000e4e72a000543cc88e1af8f0002c1df04000743be080006817c500007359900001229f0e3849cf8001d0ef820001e60001e180003605b107980003e0c000b9acc80001f0ef8f0003e60000f037c51e60001f12,
    0x1d1af870000a65f0e0009cf8000c02f890007c7c000787c594e7c00050e7c3800060eb830003a05f1c0007890001f180007c10001f040008c87860000b0b3cc3e20000f820007c7c0003827444e94000f98e480002754f8a7c10003c49f12,
    0x0f0c0007c60001f140003c28002823c90000025550cf850003e300001887c18000f16000e4b0001716f860001e780005823c18001f3c00018ce6bcf3c0007c50001f3c0004873a28f3c000f8b0001f16f850002241549c96,
    0x3e2c0005027c70001f140003c28001f600009d3be1400078c0002405f120007c58002a23c900003e18000f8f0003e3c001e220003e3df180007c50001f600003009e2b3600007d10001714f850002649b61e22,
    0x7c50001f0a0007c18001f06000f88d240000d875453e0c000f8f0000a05f120007c50000629f11000322591ef8e0003e2c000f850002240f26000580b635f0a0007c18001e46000404be0e7460001cafc4c0003015c53e14000f98,
    0x079100066bc0002823c800005047940007c44000787cd79e440003017c3000336a000241be24001f110002a15f167910000c05f1e000241be24001f2f0001409f1f9af0000e05f16000f9a8001f1800004a7840000f840005c47e6bc90,
    0x7c20000f220002c11628000f840007c44000d82c5a9e440003031d080027480007c20001f480008102e055113a40003e14000f850007c440013a73c39e44000f850001e600008303cc0000927f100000405f0e7840006041822f98,
    0x1f140006843e1800078c0001e14000f980001e0df0a0003cf0000a06f820003e28000f9e0000e5535e79e0003e38000f8e0003e78000f0e4979e780007870003e60000d034c63e1c001d25cc8000170e7850007241e46798,
    0x7c30001f0c0007c78000f14000748e6500007947c50001f0c000180be2000079000078400013ab7c31e400013a20001608f100007d10000804f869d10001f1e0007d1000030412a747ce9c001f100000608b20f8a000364633fe10,
    0x0f8e0002409f0c0009d30001f1c0007d30001706d867c70001204f860002605f060007c70003e600007c7260f360000780ae2000078f00044439320007c28000f02f880003e980008815c3ce980001912d68000f38f8f000444fe60fa6,
    0x7c30000b047880003e18000f8e0007cc0000b027c73e18000481cda8001f0c0007c70003c280004813c1b360000780ae2000078f0005043e400007c28001202f8d0007c940008847c34e94000f9400040a9f1cf8f0000247e61c99,
    0x0f840004e800003017c58001f08000f900000504b849d00000604f860001e58000f840003e58000e0d6c63e1000078a0003c0570e000f9000017065177c50001e02b870003e580007947c50003625c910003e39a1ef890003e5bc4b392,
    0x05823c40000f28000780ae200009017c40003e280007c78000b067870004ea4000f015c38001f520007c64ea40003017c38001e02b870007c500007872cc1e500007817c40001f52000243ba062473a90002ab33220005c09e3151cf88000224b959f14] = some [] := by
  decide +kernel

-- p = 107, a1 in [22, 53]: 52360 prefixes, 11 bad tuples
theorem c107_6 : mainCheck 107 22 32
    [0x1f100002411e5000078f0003e20001190e490000f3cf8f0001e74000f015c38001f10000f8e800052ce8d3ce8001e02b870000e0df0e000f8e8000f025943ce8000706f8c0000e533220007c50001321f120002019f18f880003ab2e3bc92,
    0x7c20001f080007c18001f06000c08e890000a8b7c6be14000f840000a05f040003cd8001e240005c12210f240003cb8000502f820007c5c0009b57c21e5c000f830007c5c0003015c1ce80000f9b0000428504e063cd8003c49f12,
    0x0f8d0003e340005817c280019113a3000184b34c0007c48001f1a0007c7000050ef8b0003eb40009817473e34000f8e0000e05716000189f844000f057c23e340007827c58001f5a00098fb03a75a0000c84e44000f830001e6df5b9a6,
    0x7c40001f100007c38001f0e000c0878740002017c41e1c000f880000c05f120003cc8003c320007c2000274c000140be08000f110000a58a107910003e1c001f260004eb1f1cf870003e64000d837c39e64001f15,
    0x0e05f0e0007c68001f1a0009d00003340000181ba367400003c40002756000340be18000fab0003e10000f8a0003e2800059af080001f14f880003e28001e1d0003e3674e0009ce8001602e8a9d00001f34fa7,
    0x0f180001c0be1c000f8b0003e2c000191f880000f30f8c0000e04f20000340be280006817c50000c2199b0003e2000079d0001a05f0c0007ce8000d0f1a53ce8001f160007ce8000104f8f3ce8002225e1b0001e2673ef8b000504fe21f29,
    0x03817c5800170279d0002a04f36000282be2c000591ccd800170a6177c5ce7c0007900001604b16000242be2c001f100003e30000f820003e08001f100000e08f3a7900003e08001092ccd800273ef8a000186332c0004049604f36f8a0003a47e53f10,
    0x3e10000f840003e14000f850003e60000f047c60001f080009d60000502f820003eb0000e8448466cc0002817c10000f1c0007d20002548f8e0003e14000f980003e21f18000d0af844000f87000684df58f98,
    0x3e380002827c20000f260003c18003e260007c5800273e0001c0ae3c000f8e0003e7c000f8a7c23e38000f850003e14000f9f0000805f0b39f0003e14001f130003e20000a11e48000051ae077c18001b3ff13,
    0x3e38000f8e0003e3400078300024573200000c70c05f060007c70000302f840001e44001e110003e1c00079d0000631f0a0007ce8000302f8e9d38001f1a0007ce8000e3d1a73ce8003e220007c50003353e11,
    0x3e180002827c20000f1c0007c30001f320003c13019f1c0009d00000504f840003e18001f200001005f0d3a00003e20000f880007c80000f8d7c40001f100007cc8001f16000b88e640000f830001a85f56f20] = some [] := by
  decide +kernel

theorem sorted107 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 107 / 2 → Q 107 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 53 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 15 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 22 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c107_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol107 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 107 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 107 ≤ s * x i % (7 * 107) ∧ s * x i % (7 * 107) ≤ 6 * 107 :=
  solve_of_sorted 107 (by norm_num) (by norm_num) sorted107

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol37, LR7.sol41, LR7.sol53, LR7.sol73, LR7.sol107]
