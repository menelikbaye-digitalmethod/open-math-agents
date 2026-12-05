import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {13, 31, 59, 89, 101}

Step H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
`x i` divisible by `p` and one or two `x i` divisible by 7, some `s` has `s * x i % (7 * p)` in
`[p, 6p]` for all `i`, so `s / (7p)` is a lonely time.

Port. The checker (namespace `LR7` up to `solve_of_sorted`) is taken unchanged from the merged
proof of the sibling step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1.H1 by jleguina; see that file for the method (scaling, sign folding
and sorting to residues `(1, a1, ..., a5)` mod `p`, a vectorized search for `s ≤ p / 2`, and a
box-cover certificate for every lift mod 7 otherwise; the sieve is Rosenfeld's, arXiv:2509.14111,
with the setup of Trakulthongchai, arXiv:2511.22427). New here: the certificates for the five
primes of this group, generated independently by a greedy cover search, and checked by the kernel.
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

-- p = 13, a1 in [1, 6]: 1 bad tuples
theorem c13_0 : mainCheck 13 1 6
    [0x13847c09e0c0013857c08001f033850001e0df033840007c1b306000cc33e067087830004e10f040003c13e040007823c1be040019839c10000f053843c1be040019863c13e040013857c08003909e059c10002708782cc34e15f020009c2be04001e05f83660c000782cc34e15f02000e41e6080013853c1ce11f02000cc1fc1bc0b382] = some [] := by
  decide +kernel

theorem sorted13 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 13 / 2 → Q 13 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 6 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c13_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 :=
  solve_of_sorted 13 (by norm_num) (by norm_num) sorted13

-- p = 31, a1 in [1, 2]: 85 bad tuples
theorem c31_0 : mainCheck 31 1 2
    [0x1f020007c10001f08f830001e18f0e0003c31e1c000f847c08001f040007c23e0c0007859c50000f0b38a0003e09f020007c23e0c0007859c68000f0b38d0003e0df08f820001e1a71a0003c34e340007867c24e35f060009c2f22800198e3c34e2a71a000cc71e1a71538d,
    0x7c08001f020007c23e0c0007853c38000f0a7870003e10f10f810003e04000f847c1800271998e0004e3331c0007c0e63df040007c23e0c00138b3c400027167880003e05f040009c6800271a0007c1be10f0b38d00078340007859c54e3271a0003c2ce2a71938d,
    0x7c08001f06f820003e0df040009c6ce2400138d9c48001f08f837c08001f04f830003e09f060009c49e140013893c28001f06f810003e0df040003c2ce300007859c60001f0538a9c63e0c0007870001e1c000f849c61e1c001c870004e30f107870004e30f10787,
    0x7c08001f020007c20000f107860001e20f0c0007c13e11f020007c08001f06f820001e14f0e0003c29e1c0007857c1be04000f840001e20f0a0003c41e14000f837c23e0400138c0004e30000f839c63e1000078c0004e34f0f38c0004e34f0f38c,
    0xf810003e04000f830004e24f0c0009c49e18000f817c18001f020007c23e080007853c40000f0a7880003e10f0af827c08001f08f820001e14f100003c29e20000f823c43e040007853c30000f0a7860003e11f06000e42f818000785cc71e20f0c0003c2e638f10786,
    0x7c1be04000f837c08001f06f810001e140007850003e0df027850003e08000f820001e1b31e0003c3663c000f827c20001f040009c61e2000138c3c40001f02f837c10000f0e7860001e1cf0c0007c0be10001f050004e2cf0c7850004e2cf0c785,
    0x7c13e04000f827c08001f060009c4ce2c0013899c58002712f830003e09f020007c0be0800138a0004e28000f823c3be127140007c0be080007863c28000f0c7850001e15f02f840004e34f100009c69e200007877c0be0c001f0a0001e14f0f38a0001e14f0f38a,
    0x1f060007c13e04000f830001e227140003c44e28000f817c13e0c000f827c08001f060003c3ce300007879c60001f02f827c18001f02f840001e140007850003e05f047850001e1a7180003c34e30000f827c0be0c001f050001e227147850001e22714785,
    0x3e0df020007c1be04000f837c08000f0e7850001e1cf0a0009c4ce2cf0af810003e10000f840001e18f0a0003c31e14000f837c0be10000f820001e1a7160003c34e2c000f847c100027187860004e30f0c0007c0be0df040003c37c1400138c9c59e18f0a0009c64e2cf0c785,
    0x1f080007c13e04000f827c08000f107850001e20f0a0007c0be09f080007c13e04000f827c08000f0a7860001e14f0c0007c13e10000f830001e1731c0003c2e638000f827c0be0c000786cc70000f0d98e0003e09f060007c29e3800138b9c6663f31c0009c5ce3331f98e,
    0x3e04000f820001e19f060003c33e0c001386f870001f04f847c08001f040007c1ce28000f839c5000270bf0f0003e09f020007c1ce34000f839c6800270bf0e0003e1331ef820003e0e71a0009c2f2280007869c53e0e71a0009c2f2280007869c53e0e71a0009c36623c1bf0f,
    0x7c08001f020003c33e100007867c2000270bf0e0001e1731cf810003e040007867c18000f0cf830004e1be1c000cc7be08000f833c40001f067880004e17e1c0007c0be0800138d000783400138a7c1ce34001e0d0004e29f0738d000722be1fe0d,
    0xf810003e0df040007c1be08000f839c4800270dc890004e25f020007c1be08000f837c10002714000e450002714f810003e0df040007c1ce34001386f068001f0798f9c6be08000f839c6800270de0d0003e0f31f38d7c10003e140007c1ce3271738a000722fc1bc8a,
    0x1f020007c1be08000f837c10000f107870004e1b30e0003c41e1df020007c1be0800198f0003e0e714000f87800331ef810003e11f040007c1ce2c001385e45800271338b9c6be080007853c38003e1e0003c2be11f0598f0006615f160009c69e167167870004e1a70bf0f,
    0x7c08001f06f820003e0df040003c41e1c001386cc38000f107877c08001f06f820003e0df040003c2be10001385e448001f04f810003e0df040007c1ce24001385e448000f0cf849c6be08000f837c2000270d9870004e30f0a7883c3be08001985f848000f0af833c3ce367120009c34e17c1bc89,
    0xf810003e0df040007c1be080013893c3800270d9870004e24f0ef810003e0df040007c11e20000f833c4000270b9880001e15f06f810003e0df040007c1ce34001385e450001f067869c6be08000f843c3800270b9870004e31f047870006617c100003c2ce34f107870007c3f30f988,
    0x7c08001f06f820003e0df040007c1ce24001386f878000f0c7887c08001f0598e0003e0b31c0009c49e14001385f87000331ef810003e0df040007c1ce30001385f870001f06f829c66638000787000661c000f84cc79e1c001c870004e30f107870007c3b311987,
    0x3e04000f847c10001f08f820001e15f080009c2fc3c000f827c08001f06f820003e0df040003c33e0c001987f878001f047887c08001f06f820004e24001c890003e0cf0cf829c48001f06f84000661fe1e0003c2e63df06f820007c240007879c69e20f0b3890007c3be1fc89,
    0x3e04000f837c10001f06f820003e0e7120009c37224000f829c4be040007857c10001f047880001e1cf100009c2e620000f823c43e04000f837c10001f08f830004e179120007c19e15f0538a0003e11f060009c2e6200007857c13e0cf10000e43f820000f849c53e0e712000e45ce1b30f988,
    0x1f020007c08001f047860003e0cf0c0009c3661c000f829c63e04000f810003e0df040003c44e28001385e450001f08f827c08001f06f820001e227140009c2f228000f847c13e0400138d0007834000f839c64e3400078d0003e0e71938d000662270de0d,
    0x3e04000f810001e15f040007c1ce2c001385e45800271338b7c08001f020007c1be08000f839c6000270de0c0003e09f08f81000663c0013897c20003e1e0007c24e2df020003c33e10001f0f000663a71998f000721cf180003c34e2e718f840007c3bc19f0f,
    0x3e04000f810003e0b31e0007c1ce2c001386e45800271338b7c08001f020007c1be08000f839c6800270de0d0003e11f04f810003e0df040009c500039140007c14e29f020003c2ce340013869c28001f04785cc7ce34001f0a0001e2271b38a000722e70bc8a,
    0xf810003e04000f83cc78001f0738b0004e179160009c4ce2df020007c08001f040007c19e18001c899c300027127867c08001f040007c1be10001385e450001f04f847c08001f06f840004e1670c000cc7663df04000cc2f218000f839c51e19f080009c34e17915f0f,
    0x1f020007c08001f06f820003e0e7120009c2f22400138b3c2ce25f020007c08001f06f820003e0e718000cc47c3c0007887c14e31f020007c20001f080009c2fc3c000f827c0be10000f840004e17c180007c14e31f08000e437c2400138d7c1ce25f08000cc3f22e70bc89,
    0x1f020007c08001f06f820003e0e7120009c372240013897c23e04000f810003e0df040003c34e28001386e45000331cf827c08001f06f820003e0df08000cc44e140007857c23e0400138d00078340007867c14e3400078d0001e1df0738d0004e17915e0d,
    0x7c08001f020007c1ce34000f839c4800270bc890003e0f31f3897c08001f020007c10001f06786000722a70c0009c51e19f020007c10001f080009c2f224000f837c23e04000f840004e17c1a0003c43e11f04000e437c240007857c1ce25f080009c3783670bc89,
    0x3e04000f810003e0df040007c1ce30001f0ef878001f04f847c08001f020007c1be08000f839c6800270bc8a0006639f04f810003e0df040007c1be10001385cc40001f047887c08001f06f840004e173100003c31e21f04000cc2f820000f839c54e367180009c2f837c19988,
    0x1f020007c08001f06f820003e0df08000cc47c3c000f827c23e04000f810003e0df040007c19e1c001385cc380027147877c08001f06f820003e0df080009c2fc3c0013893c2be0400138c0007830000f82cc74e3000078c0004e34f0f38c0007c3fe1de0c,
    0x3e04000f810003e09f060007c23e0c001386cc3800331cf827c08001f020007c23e080007869c6800270de0d0003e11f04f810003e0df040009c500039140007c14e29f020007c23e0c001385cc3800331ef823c38003e140007c1ce367140009c3722730fc8a,
    0x7c08001f020007c13e0c000f847c1800270dc890003e08f0cf810003e04000f847c10000f0f38d0004e179140007c23e09f020007c1be08000f847c1800270bc890003e0a7153897c08001f08f830004e1bc180007c21e21f06f82000721be140007c24e25f060009c37833c1bc8a,
    0xf810003e04000f827c18000f0cf830004e1b9160009c4ce2df020007c08001f08f820001e1e71a0009c2f228000f847c13e04000f837c10001f08f830004e179140007c21e22714f810003e11f060009c2f8340007887c11e1b31c000e437c28000f843c34e35f060009c2f22e70df0e,
    0x7c08001f020007c1be080007867c1800270df0f0003e11f04f810003e04000f837c10000f0cf830004e1be1e0007c23e09f020007c11e1400138a0007228000f829c53e0400138d0007834000f823c44e34001f0a0003e0e71538d0004e17c1bc8a,
    0xf810003e04000f837c10001f0738d0004e1b9140007c23e09f020007c08001f06f820003e0cf0e0009c3661c000f843c3be04000f823c28000f10785000662270a0007c19e15f04f810003e0cf0e0009c34e14000f829c61e14f0e000e43e614000f833c34e3271a0009c37833915385,
    0xf810003e040007867c20000f0d38a0004e179140007c24e31f06f810003e04000f820003e0e712000cc3f2240007879c4be04000f820003e0e7120009c2f22400138a7c0800271a000f068001f0938d7c10000f1a0007c21e1a71338d0007833915e0d,
    0x1f020007c08001f0738d0003e0e71a0009c2f2280013897c1ce35f020007c08001f040007c19e18001c899c300027127867c08001f040003c2be10001385cc40000f0af827c08001f06f840004e173100003c33e11f04000cc2f820000f839c51e20f0c0009c2f22670d988,
    0xf810003e040007853c38001f067870004e1730e0009c51e1df020007c08001f040007c19e18001c899c300027127867c08001f040007c1be10001385f870000f0af827c08001f06786000661e70c0009c63e11f04000cc2f218000f839c69e1cf0c0009c2fc3fc19386,
    0x3e04000f810003e0cf0a0003c39e140019879c28000f0f98e7c08001f020007c10001f080009c37224000f837c23e04000f820001e1df06000cc3fc38000f833c33e09f020007c2000270d3850003e10f0af82000721f30a0009c49e15f08000cc3f83270bc89,
    0x3e04000f810003e0c000f830004e1be1c0003c33e09f060007c08000f0ef820004e28001c8a0003e0a714f810003e11f040007c24e24001385e448000f10f823c34e25f020007c1800270df0e0003e10f10f827c18003e140003c29e1e714f830004e17e1fc8a,
    0x1f020007c08001f06f820003e11f060009c37224000f829c54e25f020007c08001f06f820003e11f06000cc3f224000f829c4be04000f823c28000f0e785000662270a0007c21e15f04f810003e0cf0a0009c2f830000f837c14e30f0a000e43e614000f847c1ce24f0a000f06e623915c89,
    0x1f020007c08001f06f820003e11f06000cc47228000f843c34e29f020007c0800331c0007c23e0c001f0e0003e05f0598e0003e08f0a0003c39e140019889c28001f087857c13e04000f847c18003e1c0007c11e18f0b98e000721f30a0007c1ce3671738a000662270bf0e,
    0x1f020007c08001f067850001e1cf0a000e454e1400138a3c2be04000f810003e080007867c200039159880001e21f04f810003e08000f837c2000330ff0e0003e0cf0cf827c08001f06f840004e173100003c36639f04000f046614000f849c4ce28f0a0009c3783670b988,
    0x1f020007c08001f0798e0003e0e7120009c2f22400138b9c53e04000f810003e0df080007c1be10001385f870000f0e7857c23e04000f820003e0df080009c37224000f817c10001f06f840004e17e1c0003c43e0df04000cc2fc24000f839c49e15f080009c37c3a70bc89,
    0x1f020007c08000f0cf820001e18f0e000f878001f04f837c0e63c000f810003e0df040007c1be10001386cc38001f067877c08001f06f820001e15f08000f878001f08f81cc78001f06f840004e1a70a0007c14e2cf0b38d000781b90a0007c1ce2671af840004e17c1bf0f,
    0xf810003e04000f847c10000f0a7870007c3c00138d7c0e63c000f810003e09f060003c33e0c0019879c30000f0cf827c08001f04f830001e15f06000f878001f08f827c08001f08f830004e1670c0007c14e26718f830007217e0e0007c21e20f0cf830004e17c19f0f,
    0xf810003e04000f843c2be0c0007853c38003e1e0007c23e0df0398f0003e04000f820003e0cf0e0009c3661c000f829c6be04000f820003e0e716000f878001f0798f7c13e040007859c5800270bc8b0004e2e71af820007217e0e0003c39e1a71b38b000662330ff0f,
    0x1f020007c08000f0cf840003e10f0e0009c2e61c0007863c43e04000f810003e08000f833c3800270d987000663df04f810003e080013893c4000270b9880003e11f04f810004e34001e0d0003e1271af820007234000f837c21e2271a0009c2f22fc19e0d,
    0x1f020007c08001f08f820001e15f08000f878001f08f81cc78001f020007c13e0c0007867c18003e1e0003c3be09f020007c1be08000f837c2000270dc890003e0df04f810003e0df080009c2f2240013893c2be11f06000f83f2140007859c4be0df080009c34e17913f0f,
    0xf810003e04000f827c18000f0cf830007c3c000f847c13e04000f810001e15f040003c39e14001f0f0003e08f0af810003e0df040007c23e0c001386cc40000f0e7887c08001f08f830004e179140009c49e15f06f820007215f100007c1ce34f0a788000661f915f0f,
    0xf810003e04000f847c18000f0af830007c3c000f833c2be11f020007c08001f040007c24e2c001f0f0003e1331ef827c08001f040007c1ce24001386e448001f08f827c08001f073890004e1b9120007c1ce32716f820001e267160003c41e15f073890006623913f0f,
    0x3e04000f810003e0c000f83000661e70c0003c33e05f060007c08001f08f820003e10f100009c2e6200007873c43e04000f847c10000f0a7880004e173100007c1663df020007c1800270bf0e0003e11f04f830007217c0c0009c59e19f060009c2f22fe1d988,
    0xf810003e04000f847c18001f08f830004e173100003c39e21f020007c08001f040007c1ce24001386e448001f08f827c08001f040009c51e20001385cc40001f08f827c08000f0af830004e179120009c63e0df04000e429e24000f833c29e227120009c2e61fe1fc89,
    0x1f027860003e0df020007c1be040007853c3000270b9870003e04f0c7870003e08000f820003e0cf0c0009c3661c000f819c49e1df040007c10002712f830007227e1c0007c0ce2df08f820004e25f06000e44fc38000f819c5be11f040007c68000f1138d000722a70de0d,
    0x7c13e04000f817c10001f02f820001e1671a0009c34e14000f829c5be0671a0007c0be0800198f0001e1e718000f87800331d38ccc78001f080007c2000270de0c0003e0a718f840003e10001f0f0003e0df0998f0007c1bc0a0003c29e19f080009c2ce1bc1bf0f,
    0xf81cc78001f02f820003e05f040007c1be10001386f878001f06f819c5be08000f827c08001f04f810001e1a7140009c37c3c000f81cc73e0b31e0007c13e0400138d00078340007867c14e340007850004e14000f819c51e14001e050003e0cf0b38d000661f915385,
    0xf81cc78001f0738d0003e04f0a0003c2ce34001c899c28000f0b38b7c0ce34000f820003e080007873c3000330f386000663b31ef820003e08000f840004e1bc1a0007c0be11f040007c2000270bf0f0001e15f08f820007c1bc0a0003c39e19f080009c34e17e1fe0d,
    0x3e09f020007c0be0800198f0001e21f08000f878001f0598ecc78001f04f810003e09f020003c2be0c0013859c30001f04f817c18001f04f810004e30001e0c0003e0df0938c0003e11f06000f878001f02f82cc7663c001f0c0001e21f0738c000661fe1fe0c,
    0xf837c08001f02f84000663c0007867c20003e1e000cc74e3331e0007c10001f040003c2ce2c001385e45800271738d7c10001f040003c33e10001386f060001f06f819c6be08000f839c58003e1e0007c1be0731ef820007815f1a0003c34e36716f84000722a70bf0f,
    0xf81cc78001f04f810003e09f020007c23e0c0019879c30001f04f817c18001f04f810003e09f020003c2ce340019879c28001f04f81cc7ce34000f817c10001f08f830004e1bc180007c1be10f0cf810003e11f060009c2f228000f827c19e15f02000f837814000f843c2ce35f06000cc4661e70d385,
    0x1f0398f0003e0df020007c1be040007857c1800270be0c0004e25f02f830003e08000f820001e15f080009c2fc3c00198ecc7be08000f820001e180013860001e1df047860003e11f060009c2fc3c000f837c0be08001f060001e21f08786000661fc19386,
    0x3e0731e0007c1be04000f837c08001f067850004e1a70a0009c51e1731e0007c10001f040003c3ce2c001987e45800271398f7c10001f040009c68003c1a0007c24e35f040007c1ce280019889c28001f0338b7c10001f1a0003c31e2271a0009c2e61f311e0d,
    0x3e0731e0007c1be04000f837c08000f0b38b0004e179160003c2ce2df0338d0003e0df020007c1be04000f837c2000270b3860003e05f08786cc78001f040007c1be10001386f068001f0338d7c10002712f840004e179160007c1e63df04000f02fc18000f833c3be127160009c2f22e70de0d,
    0xf817c10001f04f810003e09f020007c23e0c001c8b9c30001f04f813c33e0c000f827c08001f04f810004e34001e0d0004e29f0538d0003e05f040003c33e0c001386f870000f107867c0e638000f847c180033113850003e11f02f837c10001f1a0007c23e0cf0b38d000722a70be0d,
    0x7c0be10000f837c08001f06f810003e0df08000cc3ce140007857c1be05f080007c10001f040007c1be10001987e448001f0938b7c10001f040003c33e0c001988cc38001f0338b7c10000f0af84000662270a0007c0ce25f040007c6800271338d0004e1730fe0d,
    0x1f02f840003e0df020007c1be04000f837c2000270b9880003e0df0338c7c20001f040007c10000f0cf840004e1bc180007c0ce2df08f820003e0800138d0007834000f817c1ce35f040007c1be10001385cc400027167887c10001f1a0009c64e2e71a0009c2e61fc19e0d,
    0x7c1be04000f847c08001f0398e0003e11f060009c2e61c000f819c56638f0e0007c10001f040003c33e0c001386cc38001f06f817c10001f040009c68003c1a0007c24e35f040007c23e0c001385e450001f0398e7c10001f1a0009c61e1a71a0009c2fc3b30fe0d,
    0xf827c08001f04f810003e0c000f830004e180007869c63e0c000f827c08001f02f820001e1671a000cc3f830000f829c64e35f020007c0be08000f849c6800270be0d0003e0b31ef81cc70001f060009c2fc38000f847c13e0c001f060003e1271af83000722fe1d386,
    0x7c1be04000f847c0800331cf810003e11f060009c37830000f837c21e19f020007c10001f040007c23e0c001386e448001f06f817c10001f040009c68003c1a0007c24e35f040003c2be0c001385e448001f02f837c10001f1a0009c4be0e71a0009c37c3bc19e0d,
    0x3e0df020007c23e04000f81cc70001f08f830004e17e1c0003c29e19f0398e0003e08000f820003e11f060009c3722c000f837c0be08000f820004e34001e0d0003e1271af820003e11f06000e44f22c000f817c1be08000f8d0004e3271738d0007c3fe1de0d,
    0x1f06f810003e0df020007c09e14000f833c4000270d3850003e0cf0cf813c40001f040007c10000f0cf830007c3b30e0007c0ce2df08f820003e080007867c18003e1d9870003e06716f847c10001f06788000662270a0007c23e05f040007c68000f1138d000661f311e0d,
    0x3e0df020007c1be04000f813c28001f067870004e1a70a0007c19e15f027870003e08000f820004e34001e0d0003e1271af820003e08000f843c380039139870004e24f0ef820003e0cf0a000e44ce14000f847c0be08000f8d0004e30f0d38d0007c3a70de0d,
    0x1f06f810003e0df020007c23e040007867c1800270b9870003e0cf1138a7c08001f06f810003e11f020003c33e0c001385cc38001f067889c53e04000f820003e0e7120009c37224000f819c4be08000f839c4800270bc890003e11f040007c68000f1138d000722b913e0d,
    0x3e0df020007c1be0400138a7c0800271a000f068001f06f819c68001f06f810003e11f020007c1be10001385cc40002714f843c33e04000f820003e0df08000cc3ce18000f84cc7be08000f837c2000270b9880003e11f040007c68000f0af837c24e340019879c2fc3f915e0d,
    0x1f0398f0003e0df020007c1be040007850004e14000f839c4be04f0a0007c10001f040007c20003913f0f0001e21f08f820003e080007877c1800330ff0e0003e0f31ef820003e10001386f870001f06f817c10003e0a0003c41e15f080009c36623e1f385,
    0xf827c08001f04f810003e0c000f830004e1be1c000cc7663df060007c13e04000f817c10002714000e450001f027859c50001f02f820003e10f0a000cc44e14000f823c41e15f020007c1800270df0e0003e04f10f827c18003e140003c3be10f0af830004e17e1fc8a,
    0x7c13e04000f827c08001f02f820003e11f06000cc472280007867c1be09f020007c13e04000f817c10001f08f83000661fc180003c3663b31e0007c0e6380007850004e14000f827c09e140007877c1800270de0c0003e05f04f839c60003e0a0003c44e28f0a000cc3f833e1d385,
    0x1f06f810003e0df020003c3be04000f833c2800330f3850004e2731e7857c08001f06f810003e11f020007c1be10001385f870001f06f847c08001f040003c33e10001c8ae458001f067867c10001f06f840007837e1c0007c0be0df040003c37c14000f839c61e15f08000e44fc3f917385,
    0xf840003e09f020007c13e04000f840004e17e1e0003c3e63df080007c13e04000f827c08001f080009c2fc3c000f819c4be09f080007c18001f06000f870001f02f827c18001f06000f87000331f98e000721df0a0003c33e11f060009c37837917f0e,
    0x3e09f020007c13e04000f817c10001f08f830006623c1a0007c23e05f06f820003e09f02000cc70001f08f830007c38000f84cc7e638000f827c08000f0a0009c28000f0ef823c28000f10f830007c38000f81cc7e638000f850004e2a71a785000722be1d385,
    0x2712f810006638000f813c30001f06000f87000331cf830003e05f040007c0be08000f849c5000270bc8a0001e167147887c10001f02f820003e12714000f870001f0398fcc70001f08786000722e70c0007c21e20f0cf820006617c0c0007c24e29f060009c2e62270df0e,
    0xf830003e0731c0003c33e04000f830004e179140003c3ce29f060007c10001f040007c1800270df0e0003e05f04f830003e08000f849c5000270bc8a0003e0731cf820003e127120009c2f224000f849c5be05f04000cc2f2240007857c24e29f06000f87e61f913c8a,
    0xcc70001f06f810001e15f020003c2be0c001f0e0003e0f31f98e0003e0df020007c23e04000f847c18003e1c0003c3be0731c0007c10001f08f83000722f9140007c0be080007857c2000270be0d0001e15f02f820006615f0e0003c33e10f0ef83000661fe1ff0e,
    0x3e0c000f817c10001f02f820003e0c001c8a9c30001f08f827c18001f02f820006638000f830007c3800138b7c13e0c000f813c28000f0e7850004e17c180007c0be0a7187850001e20f0a000f870002716785cc70003e0dc850001e1a718f83000722e70bf0e,
    0x1e19f020007c0ce30000f813c28001f067850004e17c180007c0be0e7187850003e08000f820001e19f06000e457224000f817c1be08000f820003e11f06000cc3f224000f819c4be080007859c6800330f3850003e11f02f820007c1b90a0009c69e167120009c3661e70bc89,
    0x7c1be0400198e0003e04f0a0007c23e0c001f0e0003e0df02785cc70001f040007c10001f08f830004e1b9160007c0be0df040007c10001f08f830007c38000f817c1be080007859c6800330f3850003e11f02f820007817e160003c3ce24f0b38b0004e1bc1bf0e,
    0x7c09e1400138a7c08000f0ef810001e1671a000cc3ce1400138a7c0ce24f0b38d0003e11f020007c23e04000f837c2000270b9880003e04f0f98fcc73e10000f820003e0df08000e456620000f847c10001f06f840007c3fe1c0007c0be0df040009c37c14000f833c41e15f080009c3661e70be0d] = some [] := by
  decide +kernel

-- p = 31, a1 in [3, 3]: 79 bad tuples
theorem c31_1 : mainCheck 31 3 1
    [0x7c08001f053890001e1a71a0003c34e34001c86f848001f087867c08001f05389000663cf0a000cc79e14001985f850001f06f810003e0a7180007c14e30001985f848001f0738a9c48000f0e000e4380027187883c3800390e0009c61e20f0e000cc2f21be13c87,
    0x1f020007c08001f04f840003e09f08000e437c2400138a7c23e04000f810003e0cf0e0007c19e1c001985f848001f0538b7c08001f06f840003e0df08000cc2fc24000f829c5be0400138c0001e3000138d3c3ce3000078c0004e34f0f38c0007219f1678c,
    0x1f020007c14e24000f829c48001f04788000721bc100007c2663df020009c49e140013893c28001f047880007c27c100007c1be04000f829c60001f0938c0006614f180003c2be0df0938c0003e12718000cc29e300007857c1be12718000f83800331c7870006617c11c87,
    0x7c08001f020007c11e18000f823c30003c11c860003e10f0cf810003e040013897c18000f0af830007c2730a0007c21e15f020009c4be0c0007857c18003e139850003e10f0af810004e3000078c0003e0a71b38c0007c1c00138c3c3800390dc87,
    0x3e04000f810001e1a7160007c1663c0019857c58001f0938d9c5be04000f810003e09f060003c3800390e0007c11e20f0ef810004e28000f82cc78003e140007c14e2df020007c13e0c001f0a0004e35f08f827c1ce28001f070004e30f0a7870006617e15c87,
    0xf810003e04000f829c50001f04787000661731e0003c41e1df020007c08001f04f830003e09f06000e43f218000f843c41e1df020009c58001f0598f0003e2c000f839c5be04000f847c18001f160007c11e1a71538b000781be0e0003c29e21f06787000721b31ef8b,
    0xf810003e04000f839c58001f0598f0007219f160007c1ce36716f810003e04000f829c60000f0e000e438001f047889c63e04000f833c28001f047850007c2730a000cc79e15f020007c11e14001c86cc28001f0538d9c64e28001f070004e30f0a7870006614f19c87,
    0x3e04000f810003e0a7120007c13e10001985f848001f0538c9c4be04000f810003e09f060003c3800390e0007c11e20f0ef810003e0df080007c13e10001985f848001f04f849c53e04000f827c1800330bf090003e0a714f837c20003e0e000cc79e20f0e000e437823e13c87,
    0x1f020007c08001f053890003e09f08000cc2fc24000f823c3ce25f020007c08001f04f830003e09f06000e43f218000f82cc74e2df020007c14e24000f827c2000330af8b0004e2731cf810003e11f06000e437c24000f829c6be0e712000f83f818000f823c41e18f0e000cc2f218f1af8b,
    0xf810003e04000f829c48001f04f84000721be120007c14e36712f810003e04000f829c60000f0e000e438001f047889c63e04000f843c28001f06f840007c2730a0009c5ce29f020007c14e34001f0acc28001f04f849c6ce24001f070004e3271a7870006614f19c87,
    0x7c08001f020007c13e10000f827c20003e15e080001e19f08f810003e040013897c18000f0e000e43800331c7877c08001f06f840001e15f08000cc2f820000f837c23e0400138c0001e30000f829c59e16718000f838001f0938c000782331fc87,
    0x3e04000f810003e09f060003c3800390e0009c4be08f0ef810003e04000f829c68001f087880006617c100003c34e35f020009c50001f08f830007c28000f833c29e21f020007c13e0c001f0a0003e0e71b38a0007c1c000f847c11e20f0e000e43663cf1bc87,
    0x3e04000f810003e09f060007c13e0c001c86f850000f10f823c33e11f020007c08001f0538c0003e12718000cc29e300007859c63e04000f847c18000f0af830006617e140007c11e1731cf810003e09f06000e437c28000f849c54e31f06000f83800331c7870007c2790dc87,
    0x1f020007c08001f04f830003e09f06000f84f218000f823c41e19f020007c08001f0538d0001e1c001c870006638f0ef810003e11f060007c23e0c001985f848000f10f847c1be0400138c0001e30000f847c1ce30001f070003e10f0f38c000782390dc87,
    0x1f020007c08001f04f830003e09f06000e43f218000f829c4ce2df020007c08001f0538d0003e08f0e000cc2f8200007879c6be04000f827c18001f04f830006617e140007c13e12714f810003e09f06000e437c28000f823c34e35f06000f83f818000f829c69e1df06000cc2f82390fc86,
    0x7c08001f020007c13e0c000f827c18003e13c860003e0a71338b7c08001f020007c14e30000787000721c0007859c63e04000f827c18001f04f83000782271c0009c59e21f020007c13e0c001985e430001f0998e9c5be0c001f070001e19f067870003e2f90dc87,
    0x7c08001f020007c14e34000f843c4000390de080001e1a71af810003e04000f829c60000f0e000e438000f0d3899c63e04000f823c28001f08785000782330a0009c59e21f020007c14e34001f09cc28001f047869c64e34001f070001e20f0a7870006614f19c87,
    0x7c08001f020009c4be0c0007887c18000f1bc860003e09f0938b7c08001f020009c4be0c0007887c18000f1bc860003e09f0938b7c08001f047850003e08f0a000f84e6140007859c4be09f020009c60000f180007c23e0e718000f838002718787000661790dc87,
    0x3e04000f810003e0e7180003c3800390e0003c2ce31f020007c08001f08f820003e11f04000e437c2400138d9c53e04000f829c48000f0af820007823e120009c5ce29f020007c1be08001c86f848001f0738b7c14e24001f07000663a718787000663fe13c87,
    0x3e04000f810003e0e7180003c3800390e0003c2ce31f020007c08001f06f820003e0df04000f047218000f827c23e0df020007c1be08000f827c20003e13e080003e11f06f810003e0df04000cc2f218000f847c11e18001f070001e14f10787000663f90dc87,
    0x7c08001f020007c20001f08000cc2fc240007857c0be10000f810003e0a7120003c2be0c0019857c5800271398e7c08001f04f830003e09f06000e433e2c000f827c1be04000f840006617e120003c2be0a716f840007215f100009c63e0df08000e436617c10f8b,
    0x7c08001f020003c2be10000f827c2000330bf0a0003e09f0938a7c08001f020009c48001f04f840007c2400138c3c2be0a712f810003e0c000f83000782390e0003c44e2cf0ef810003e0c001f090003e0a712f847c18001f11f070003e10f0ef83000782390ff09,
    0x1f020007c080027120007c13e10001f090003e08f0f3897c08001f020007c14e2c000f827c2000330af8b000663f31cf810003e0c000f83000721f90c0003c33e0df020007c18003e120009c69e1a712000f83f8180007877c13e11f06000cc2f21f90df09,
    0x1f020007c080027120007c13e10001f090003e0e7153897c08001f020007c21e140007857c2000390f9850004e2e714f810001e19f060003c3be0c001c86e438001f047879c63e04000f827c18003e120007c23e09f073890007217e0e0007c11e15f08f83000721b90ff09,
    0x3e04000f810003e0a7120007c13e10001c867c58001f067867c13e04000f810003e10f0a0003c2be10001c87cc28001f047889c53e04000f827c18001f04f830007c2b90e0007c1be08f0ef810003e09f06000f84e614000f829c63e0f31c000f83f214000f847c13e0cf0e000f041e31f17985,
    0xf810003e040013893c28001f06785000721f30a0009c5ce29f020007c08001f080007c2000390df090003e0df04f847c08001f06f820003e0cf0e000e43f820000f833c3be04000f840007c2730a0009c49e15f08000e42be20000f837c11e15f080007c5f21fe13985,
    0x3e04000f810003e09f060007c13e0c001c867c58001f04f837c08001f020003c2be10000788000782000138c3c43e04000f827c18001f04f830006617e140009c59e1a714f810003e09f08000cc2fc280013893c33e09f08f830003e20000f823c33e0cf10000cc2fc27e15e08,
    0x3e04000f810003e0c000f830007c2790e0007c23e0e712f810003e0400138a0001e14f0e000f850001f087853c43e04000f829c48001f087880007c27c100009c49e21f020007c18003e140003c2be12714f830007217e0e0009c69e21f06000cc2f21b90ff0a,
    0x3e04000f810003e0c000f83000721f90c0003c33e0df020007c08001f053890003e10f10000e43f8200013893c43e04000f829c50001f047880006617e140007c13e12714f810003e0c001985f8480027167867c1800390be060004e30f0cf830004e3b90df0a,
    0x7c08001f020007c23e0c000f847c18003e13e080004e24f10f810003e04000f847c18001f08f83000721b90e0007c24e31f020007c11e14000f843c2800390f9850004e2cf10f810003e0cf0a000f84e614000f827c1ce24f0a000e42fc1c000f837c11e20f0a000e437c2730a78c,
    0x7c08001f020007c23e0c000f847c1800390dc870003e12718f810003e040013890003e0df04000f848001f073897c08000f0af820001e15f04000cc2f21c000f829c59e1df020007c1be08001f090003e0df0538900072173180009c61e18f0ef830001e35f17f09,
    0xf810003e04000f827c18001f04f83000721be140007c13e12714f810003e04000f827c18001f04f830003e2f90e0007c1be08f0ef810003e08f0a0007c21e14001c87cc28000f0e7853c43e04000f83cc70003e159850003e0a71b38b9c50003c0dc850006639f067870007c29f17985,
    0x1f020007c08001f08f830003e11f06000cc2f21c0007853c3be04000f810004e2c000f837c10001f160009c5ce25f020007c14e240007857c1000330bc870001e15f087877c08001f06f820003e2c000f837c2663a716000e42fc1c000f829c63e0f31c000f85721fe12f8b,
    0x7c08001f020009c49e140007873c2800390f9850003e0e7167857c08001f020007c13e1000078800078200007863c43e04000f837c10001f04f840007c2790e0007c19e1df020007c13e10001f09cc28002712f837c11e14000f880003e10f0e7880007c28f19e08,
    0x3e04000f810003e0e7120007c19e1c001985e438001f067877c08001f020007c1be10000f837c2000390fe080003e0cf0ef810003e08000f820007c27c100007c1ce25f040007c1000330bf090003e0e712f820007217e0e0007c21e21f04000cc2fc27c11c87,
    0x3e04f0c0007c23e04000f847c08001f04786000782390c0007c23e0df027860003e09f020007c13e04000787000721c000f813c31e1c000f847c08001f04f840007c2b30a0007c19e15f08f810003e09f08000f856614000f833c2be11f020007c38000f0f38c0006617e1478c,
    0x1f0338b0003e067180007c0be10000f827c20003c1078c0004e26716f817c20001f04f810004e28000f827c18003e140007c11e1df0738a0003e09f020007c13e0c001c86e438000f0cf819c63e0c000f847c18003e140003c2be0e714000f02be1c000f823c29e1df06000cc29e31f17f0a,
    0x4e25f020007c0ce30000f817c20001f04f84000721cf180007c14e31f02f840003e09f020009c58000f0cf830003e2c00138a7c0ce2c000f827c08001f04f83000721f90c0003c34e31f060007c23e0c000f8b0003e05f0738b0003e1fe0c0007c13e12718f830007c27e14f8b,
    0x7c0ce2c000f847c08001f02f840003e09f08000f04663c000f839c5be05f080007c13e04000f827c08001f06787000721b30a0007c0be0cf0a7870003e11f020009c60000f180009c69e1e7180007c1be10001e08cc28001f0598f3c28003e180003c3be1331f38c0006617e1478c,
    0x3e067160007c13e04000f827c08001f04f83000721b90e0009c4be0e7167870003e09f020007c13e04000f829c6800390d9850003e0a716f819c68001f02f830003e09f06000e43721c000f843c3be05f060007c13e0c001f0a0003e05f0738a0003e1fc0a0007c11e1cf0af83000721cf1bf0a,
    0x7c0ce2c000f837c080027140003c2be0c001f0a0004e2cf0ef839c50001f04f810003e09f020007c13e10001985e430001f027867c23e08000f827c08001f04f84000721f90c0009c4be0df020007c13e0c001f0a0003e05f0538a0007817e0c0007c13e10f0c7870007c25f17f0a,
    0xf847c08001f04f810004e2c000f847c18001f160007c23e067160007c13e0400138a0003e0a71a000f850000f1138d9c50001f02f830003e09f06000e431e34000f813c34e35f060007c13e0c001f0a0003e0a71738a0007817e0c0007c11e1cf0af830007219f17f0a,
    0x13897c08001f06f810004e2c0007877c18001f160009c53e067160007c13e04000f827c08001f04f840007823e140007c0ce26714f820003e09f020003c3000390c0007c1be04f0c0007c13e0c000f8b0003e0671538b0007c18000f82cc7be10f0c000cc2f823e15c86,
    0xf819c58001f04f810004e28000f829c68003e140003c44e367140007c13e04000f827c08001f067870007219f160007c0ce2e7187870003e09f020007c19e1c001c863c60001f027869c64e3400078500066140007887c09e14001e050001e20f0e7850007821f17985,
    0x1f0338b0003e0df020007c1be04000f833c3800390f9850003e05f067853c38001f04f810003e09f020007c13e10001e08e430001f02f839c53e08000f827c08001f06f82000721f90c0007c1be08f0cf810003e0df04000f84e614000f827c1be11f02000f8378140007867c1ce31f04000e43fc2b90d985,
    0x1f033890003e067180007c20001f08000e437c24000f81cc7ce25f080007c13e04000f827c08001f04f830006617e120007c13e05f067870003e09f020007c13e0c001c86e438001f0338a9c63e0c000f840006617e140007c1ce29f08000f02be1c000f823c2ce35f08000e43721fe1478c,
    0x1f033890003e067180007c20001f08000e43fc24000f81cc7ce25f080007c13e04000f827c08000f0cf83000721be120003c2be05f073890003e09f020007c13e0c001c87e430000f0d38c7c18001f08000cc2fc24000f827c1be05f08000f02fc18000f823c43e0df08000cc2f218f1bf09,
    0x3e067120003c33e04000f840003e10001c86f848001f0398f9c4be10000f827c08001f06f810003e0cf0e000e43e6140007863c3ce2400138a7c080027180003c6000331c7879c60001f08000f0466140007857c0be10001f0c0001e1a718f840001e3790e78c,
    0x3c33e040007867c08001f080007c2000390de080001e19f02f840003e09f020003c2be04000f823c3800330bc870003e08f0c7877c08000f0af810003e08f0e000cc2f21c000f823c31e1df020007c2000330be080006639f02f840007c30000f849c6000331e78c,
    0x7c0ce30000f827c08001f04f810003e09f06000e43721c0007867c0ce31f060007c13e04000f847c08001f04f840006617c100007c13e0671b38c0004e28000f827c18003e140007c1ce367140007c13e10001f0a0003e0df0938a0007815f0e0007c11e14f10f840004e38f1bf0a,
    0xf847c08001f04f810003e09f020007c13e0c001e08f850001f04f819c53e0c000f827c08001f08f810004e3000078c0003e09f08f819c60001f02f830001e1c001c870001e19f067870003e0df08000cc2fc28000f837c23e04000f870003e08f0f38c000721a71dc87,
    0xf847c08001f04f810003e09f020007c13e0c001e08e430000f0d3897c18001f04f810003e11f020007c13e10001985e438001f0938a3c3be04000f817c18001f04f83000661790c0009c54e25f060003c2be0c00198ff848001f04f837c23e04001f0c0003e09f0738c0001e37e1278c,
    0xf819c60001f04f810003e09f020007c13e0c001c87e430000f0d38c7c18001f04f810003e11f020007c13e10001985f040001f0338a9c6ce30000f817c18001f04f83000721be140007c09e1a71af830003e09f08000cc2fc28000f837c11e21f02000f02fc18000f827c24e30f0c000e436615f1678d,
    0x3e11f020007c13e04000f827c08001f04f830001e3790c0009c49e19f02f830003e09f020007c23e0400138c0001e3000138d3c3ce30000f817c18001f04f83000661790c0009c51e1df060007c166380019857c58001f04f849c5be04001f0c0001e1df0738c000721e71c78c,
    0xf847c08001f04f810003e11f020007c13e10001c86f040001f06f827c0ce34000f827c08001f08f810004e3000078c0006638f0f38c0003e04f0a0007c19e1c001c87cc28001f027879c54e34000f837c20003c119850003e08f10f813c28003e180003c43e0df0938c0001e37c1078c,
    0x7c23e04000f827c08001f08f810003e09f08000f857c24000f837c11e19f08f810003e09f020007c23e04000f827c20003e15f090003e0df047867c23e04000f813c28000f0e000e438001f0398e3c38001f04785000782330a0007c13e0df027850003e1c0007879c6000271c78c,
    0xf847c08001f06f810003e11f020009c60000f18000cc71e1e7180007c13e04000f827c08001f06f820007c2be120007c0ce2df08f820003e09f020007c1be08001985e438001f0738a9c5be04000f837c1000330bf090003e0df0938b7c08003e180007c23e08f0f38c0004e3be1278c,
    0x4e29f020007c1be040007857c080027180003c6000271a7879c60001f04f810003e10000f84000782390c0007c0be09f080007c13e04000f837c1000330bc860003e0df047867c08001f08000cc2f820000f837c0be10001f0c0003e0df0938c0001e37c1078c,
    0x3e067120007c1be04000f837c08000f0a000cc28001f0738bcc79e14000f827c08001f080007c2000390df090003e06712f840003e09f020007c1be08001c86f850001f0738a7c08001f080003c6fc2400138d7c0be10001f050001e20f0af84000721f31f985,
    0x3e09f020007c13e04000f830003e0c001c87f848001f02f829c5be0c000f827c08001f04f810003e10f0a000f850001f0538d9c50001f033890003e10f0a000e43661400138c9c5be04f0a0007c1800390df090003e10f0d38d9c63e0c001387f82800331e7857c18001f17f0a,
    0x1f04f810004e28000f817c18001f04f830007c280007889c4ce28000f827c08001f02f830003e09f06000e433e2c000f823c3ce25f020007c13e0400078500066140007887c09e14000f827c1800390df090003e11f06f819c48003e0a0007c14e31f06785000721be15985,
    0x4e2c00138a0003e05f060007c13e0c001f0a0003e0a71738a0003e09f020007c0be0c000f827c18001f160007c0be1331d38b0003e09f020003c2800330a0003c43e04f0a0007c1e638001c869c70001f0938c7c0be0c001f050004e35f067850007219f17985,
    0x138a0003e0df020007c1be04000785000661400138c7c09e14000f827c08001f04f810003e0df04000f850001f0538b9c50001f04f810003e0df04000e43be2c000f827c1be11f020007c13e10001c86f040000f0d38d7c13e04001f050004e31f08785000721be15985,
    0x3e0df020009c58001f06f810003e0cf0a0007c58001f0338a9c58001f06f810003e0df020007c1be10001c87cc28000f0af837c23e04000f820003e08000f8b0003e12716f820003e08001c86f848001f073897c10000f0df050003e0df08f82000663f30af8b,
    0x3e10000f827c08001f04f810003e10001985f850000f0f38a7c200027120007c13e04000f840007c24000f823c2be05f080007c18001f06000f848001f02f829c53e0c000f83000721be140007c11e1df02f830003e179180007c11e15f08f830001e33e15f09,
    0x3e10000f827c08001f04f810003e10001985f850000f0f38a7c20001f04f810003e09f020007c2000330bf090004e35f02f840003e0c000f830006617e120003c2e639f060007c1800390df0a0001e1df02f830003e14f1c0003c33e11f06000e43721e71df0a,
    0x138c7c08001f06f810003e0df020003c2be0c001985f85000271738a7c0be0c000f827c08001f04f810003e10001985f040000f0af817c20001f04f810003e0df04000e437c24000f827c1be04000f837c1000390de080001e1df06f810003e17c100003c2be0df08000e43721fe15e08,
    0x3e100013890003e09f020007c20003e120007c13e0df02f840001e15f020003c3be04000f84000721f30a0003c2be05f080007c0be0c000f827c18003e120007c0be09f073890004e3000078c0004e29f0338c0007230000f823c31e15f08000cc7f21cf19f09,
    0x7c20001f04f810003e09f020007c20003e15f090004e35f02f840001e15f020003c3be04000f84000721f30a0003c2be05f080007c0be0c000f827c1800390f9850003e05f04f83cc70001f0538c0001e31f160007c11e22716f810004e19f0a0003c2e639f08000f857219f17985,
    0x3e0df020007c1be040007877c08001f06785000721f30a0009c66639f027850003e09f020007c13e04000f840007c27c100003c33e05f080007c13e04000f837c1000390f9850001e1df04f837c08000f0cf82000721bc100007c11e22718f810003e17c100007c11e15f080007c5e617c11f09,
    0x3e09f020007c13e04000f830003e0c001c863c60001f047877c0be0c000f847c080027140007c13e10001f0a0003e04f0ef849c50001f033890003e09f08000e4378200007869c64e25f020007c18003e140007c09e1e714f830004e15f180003c31e15f08f830004e3b90ff0a,
    0x7c13e04000f827c08001f060007c1800390cf8b0001e1df02f830003e11f020009c50001f04f840007c280013897c24e28000f819c58001f04f840007c27c100007c23e08f10f810003e0c001f0a0003e06714f830004e15f100003c36639f06000cc2ce3bc11f0a,
    0x1f06f810001e15f020009c50002718f830007c280007877c1be067140007c20001f04f810003e10000f8be430001f06f817c20001f04f810003e10001e080004e24f10f840003e0df04000f850001f02f837c14e28000f880001e19f04f84000663fe15e08,
    0x1f04f810003e11f020007c0be0c000f827c2000390de080003e09f073897c08001f08f810003e05f060009c60000f180009c4be067180007c09e140007857c2000390f9850003e08f10f813c28001f06785000721f30a0007c13e067127850003e30000f82cc73e12718000cc29e37c1078c,
    0x3e0df020007c23e04000f817c180027180003c60002714f819c60001f04f810004e24000f837c10003e120007c14e2e7120007c13e04000f847c1000330af8b0001e15f0938b7c08001f06f820007c24000f837c14e24000f8c0001e21f0738c0001e34f19f09,
    0xf827c08001f08f810003e05f060007c13e10001f09f850001f06f823c43e04000f847c08001f02f830003e0a718000f84be2c000f827c24e2df020007c09e140007857c2000390f9850003e08f10f813c28001f0798e000721f30a0007c1be0671738a000661a70a0007c13e11f0738c0007c29f17985,
    0xf837c08001f08f810003e05f060007c1ce30001e083c60000f0af837c23e04000f827c080027160007c1be08000f8b0003e05f0738b0003e09f020007c23e08001985f848000f0b3897c23e04000f837c10001f160007c09e1731d38b0006619f180007c23e0e718f820001e37e12f8b,
    0x13897c08000f0ef810003e04f0a0003c39e14001c87cc28001f0738a7c09e14000f840003e09f020007c20003c100007c19e21f080007c13e04000f840003e2cf180007c1be05f080007c19e14001f09cc28002712f837c11e14000f880003e08f10f840004e38f19e08,
    0x7857c08001f06f810003e0df020007c1ce30001985f848001f0738a9c5be04000f840003e0df020007c2000330be080003e0df02f840003e08000f82000721bc100007c19e21f040007c1000330bf090003e0e712f820004e15f180007c1ce31f04000cc2be2cf19e08] = some [] := by
  decide +kernel

-- p = 31, a1 in [4, 4]: 56 bad tuples
theorem c31_2 : mainCheck 31 4 1
    [0x7c08001f020007c18001f06000f037c1c0007867c1be04000f810003e0a7120007c14e24000f880001e15f027880003e0b31c0007c16638000f880003e08f10f810003e0c001c85f0300027167867c1800390be060004e2cf0cf830007217e0ef88,
    0x7c0e63c000f817c20001f02f840003e09f08000f0372140007869c4e63df080003c38001f04f810003e09f06000f83800331cf823c33e04f0e0007c13e04000f827c18003e0e0007c09e18f107870003e0cf0a0003c4f214000f819c4ce28f0a000f8378140007867c24e2a71a000e42f83b91bf07,
    0xf813c38001f02f840003e05f080007c13e10001f07e428000f10f819c4e63df080007c13e04000f827c08000f0cf83000781be0e000cc73e04f10f833c38001f04f810003e11f06000f83f818000f823c41e18f0e0007c13e10000f88e428000f113897c0be10001989f830002712f82cc74e36716000f033e2390b38b,
    0xf81cc78001f02f840003e05f080007c13e10000f88e468000f0d389cc7be100007870003e09f020009c54e30001f070003e0df0338c3c38001f06f810003e0a71a000f838001f0338d3c38000f0a000e428001f04f837c21e14001e050004e25f08785000781be0fc85,
    0x7c0e63c0007870003e09f020007c14e28001f070003e04f0a7870003e09f020007c13e04000f843c3000390b98c0003e05f08786cc78001f060007c18003e0e0007c11e1df060007c1800390b38a0003e11f0598f7c18003313c8a0004e26714f830007216715f07,
    0x1f0398f0001e1c000f837c08000f0af830007c1c000f813c29e1c000f827c08001f04f810003e0a716000e42ce2c000f843c2be0b31e0007c13e04000f827c18003e0e0007c1be09f027870003e0a714000e42ce280007857c14e29f02000f837228000f849c4be0a71a0007c47217e1ff07,
    0x1f027870003e09f020007c13e04000f829c6000390bf070001e15f08f81cc78001f04f810003e09f020007c24e2c000f88f838001f08788cc79e1c000f830003e0c001e060003e08f0cf830003e0c001c859c58001f0398f7c18003e0c0007c24e28f0cf830007216717e06,
    0xf81cc78001f04f810003e09f020007c13e0c000f88f878001f02f843c3663c0007870003e09f020007c11e14001f070004e2cf0a7870003e05f060009c60003e0e0007c09e1e7180007c13e0c001c85f878001f04f817c1e63c001f0c0004e25f0738c000781b319f07,
    0x3e04f0e0007c1be04000f837c08001f08f83000781be0e0003c29e21f067870003e09f020007c13e04000f829c6800390bf070003e10f0af82cc78001f04f810003e09f06000f83f8180007863c43e09f020009c580027160007c0ce2731f38b000782c0013897c21e1a716000f037217c1d38b,
    0x7c0e63c0007870003e0df020007c19e14001f070004e30f0a7870003e09f020007c13e04000f829c58001f1138b0003e0e712f82cc78001f04f810003e0df04000f83800331d38c3c38001f06f820004e2b90a0007c1663cf0af810007817c160007c21e16716f820007217e1ff07,
    0xf817c20000f0e0007c13e04000f827c20003e0e000cc79e20f0e0007c13e04000f827c08001f047860001e27c0c0003c2be09f08f810003e0c000f830007c1c000f827c09e1df060007c18001f11e0e0003e05f08f830007817e0c0003c2be09f08f830004e2b91bf07,
    0xf817c20000f0e0007c1be04000f847c18003e0e000cc79e20f0e0007c13e04000f827c0800271a000e468001f033899c68001f04f810003e09f06000f838001f06f827c09e1c000f837c1000390a7890003e11f06f827c08001f1a0009c4be0a71a0007c47214f13f07,
    0x1f02f840003e09f020007c13e04000f847c18003e0fe060003e067127863c38001f04f810003e11f020009c6800391a0009c4be0671a0007c0be0c000f827c18003e0fe060003e08f0c7877c18001f04f830003e2390a0007c21e15f06f810003e34000f827c19e1671a000e42f81be0fc8d,
    0x1e1c000f847c08001f02f830003e11f06000f838001f02f833c41e1c000f827c08001f04f810003e09f06000f838001f06f827c09e1c000f827c0800271a000e468001f08f827c0ce34000f837c1000390b38a0003e08f1138a7c18001f1a0009c61e1a71a0007c4781b91bf07,
    0xf837c08001f08f810003e05f060007c23e0c001f070006638f0e0007c13e04000f827c08001f04f83000781b91a0007c21e19f04f810003e09f020007c23e08001e06cc60002716f847c13e04000f837c1000390be0e0003e05f06f82cc70003e0df0c0004e2731cf83000781b90bf07,
    0xf827c08001f04f810003e0c000f830007818000f823c33e0c000f827c08001f027880003e0a71a000e42fc1c0007873c43e04000f827c08001f0538d0007217e0e0007c0be1271a7870003e0c001c857c40001f04f813c43e0c001f060003e1271af830004e2fe0fe06,
    0x7c1be04000f847c08001f02f830003e11f06000f83f81800138a7c21e1df060007c13e04000f827c08001f04f830007c1fc0c0003c33e0df04f810003e09f020009c6800391a0003c3be0671a0007c1be080007897c40001f027859c5be0c000f8d0004e3271738d000781a717c8d,
    0x7c1be040007870003e04f0a0007c19e14001f070003e04f0a7870003e09f020007c13e0400138d000723400138a7c0ce34000f827c08001f06f820007c1c00198e9c61e1c000f837c10001f11c850001e15f02f823c40001f1a0007c1ce31f0538d0003e2390bf07,
    0x7873c2800331e0007c20001f08000f878000f10785cc7be10000f827c08001f04f810003e0a716000f037214000f829c59e15f020007c13e0400138a7c18003e1e0007c0be0e71798f0003e10001f077c40002718f837c20000f0df050004e36712f840007216717f0f,
    0x7c0be10000f827c08001f04f810003e10f0a000f83f214000787cc74e28f0a0007c13e04000f827c08001f04f840007217e1e0003c43e0731ef840003e0c000f830004e2be0e0007c11e1df060007c18001f11f070003e04f0ef830001e1be0a0007c21e15f06000e42f81be1ff07,
    0x1f02f840003e09f020007c13e04000f827c2000390bf0f0001e21f0398f7c20001f04f810003e09f020007c13e10000f88e428000f107877c0be10000f830003e0c001e069c58001f0538b3c33e0c000f830007c1fc0c0007c13e05f08f830001e1be0a0003c33e11f060009c5f818f13c85,
    0x1f02f840003e09f020007c13e04000f827c20000f13f0f0003e05f0798f7c20001f04f810003e11f020003c2800390a0007c09e20f0e7850003e05f060007c13e0c001e06f838001f04f817c1e63c000f827c18003c0df070003e08f0ef847c08003e0a0007c23e0cf0a000f034e2f319c85,
    0x7c0be10000f827c08001f04f810003e09f080007c44e2c0007869c4be05f080007c13e04000f847c08000f0a000e428001f027883c39e14000f817c18001f04f83000781be0e000cc73e0cf0e0007c13e0c001e06f838001f04f817c19e1c001f050004e35f067850007235f11c85,
    0xf81cc78001f06f810003e0df020003c2800390a0007c0e638f0e7850003e09f020007c20001f08000f033e20000f81cc7be10000f827c08001f06f820007819f100003c33e09f06f810003e10001f077c40000f0ef817c20003e0a0007c11e18f0af840007c1cf13c85,
    0x198f0003e0df020007c1be04000f847c18003e1e0007c23e0df0398f0003e09f020007c13e04000f847c10003e1e0007c23e0b31e0007c13e0400138b0004e2c000f833c2ce2c000f837c10003c0cf880003e10f0cf837c08001f160007c11e19f0738b0007c1df1138b,
    0x7c13e04000f827c08001f060007c18002717f070003e08f0ef830003e09f020007c09e1c00138a0004e28000f843c2ce28000f813c40001f087850007215f100003c33e04f0a7880003e0c000f88f83800271a7887c18003e140007c13e10f0af830007217e0f38a,
    0xf0af810003e11f020007c18001f060009c57c1c000f847c09e1df060007c13e04000f827c08001f0538a0007217e0e0007c11e1e714f810003e09f020007c14e240007899c58001f087887c13e04000f830007818f120007c14e31f02f830001e1bc120003c29e1a714f830004e2cf1338a,
    0xf827c08001f04f810003e0c000f83000781a7160007c14e2cf0cf830003e09f020007c09e20000f843c2800390af880001e1df027853c40001f04f810001e16714000f83f214000f823c2be0731e0007c18003e0fe060004e30f0cf830001e1be0a0009c64e29f06000f03723790af88,
    0x1f08f810003e11f020007c18001f06000e42fc3c000f81cc79e19f060007c13e04000f827c08001f053890007214f120007c21e21f04f810003e09f020009c580027160003c3e63e7160007c18003e0fe060003e08f0ef817c18001f160007c19e1a716000f037237e1f38b,
    0xf827c08001f04f810003e05f060007c13e0c001e067c40001f0738a7c09e20000f827c08001f02f830003e09f06000f037c1c000f827c0be0f31e0007c09e1c00078500072140007883c39e14000f827c18003c0df070003e0df04f813c40003e0a0009c5ce28f0a000f839e27319c85,
    0x1f06f810003e11f020007c0be0c000f847c1800390bf070003e11f02f83cc78001f04f810003e09f020007c14e240007899c58001f08f837c13e04000f827c08001f08f820007c1f90a0007c1663cf0af810003e0df04000f036630000f827c09e1df060003c37c140007859c63e0df04000f034e28f13c85,
    0x1f06f810003e11f020007c0be0c000f847c18003c0dc850006639f067870003e09f020007c13e0400138b0004e2c000f819c4e63e7160007c13e04000f847c10003e0fc850003e0b31e7857c08001f06f82000781be0e0007c23e05f0798e0003e2c000f829c6e63a7160009c57c1f90b38b,
    0x7c1be040013897c08001f06f810003e0cf0a000f83f214000f83cc79e15f020007c1be04000f837c08001f06f840007215f100007c23e0cf0af810003e08000f820007819f100007c2663df040007c10003c0df070003e10f10f820001e1be0a0007c1be11f04000f034e2fe0fc85,
    0x3e10000f827c08001f04f810003e10000f88f838001f047859c63e10000f827c08001f04f810003e10001c857c4000271338c7c20001f060007c18003c0df070003e08f0ef830003e0c000f88f838000f0ef817c18001f0a78e0001e19f08f830004e29f11f07,
    0x3e10000f827c08001f04f810003e10001e06f878002718f837c20000f0af810001e20000f840003e20000f813c29e20000f817c18001f04f830007c1f90a0009c59e15f06f810004e2df060007c4000331cf813c4000270cf850004e31f06f840004e2b90af88,
    0x3e09f020007c13e040007887c08001f04f840003e23e0e0009c49e14f0ef840003e09f020007c09e1c000f827c20001f11f070001e1df0398e7c20000f0cf810003e08f0c0007c47818000f827c21e19f020007c18003c0df070003e04f0ef830003e1670c0007c13e11f06000e42f818f13f07,
    0x3e11f020007c23e04000f830003e0c000f88f838001f027877c18001f04f810003e09f020007c23e08001c85f83800271738d7c08001f04f810004e240007890003e05f053890003e0c001e06f838001f0538c7c0be0c000f890004e2e712f83000721791a789,
    0x3e09f020007c13e04000f830003e0c001c8d9c50001f02f847c18001f08f810001e1c0007857c20003e0e0009c61e14f0e0007c13e04000f827c20001f11c850001e19f04f847c08001f06000f838001f027877c18000f1c000cc73e11f06000f037217c1df07,
    0x3e09f020007c13e04000f830003e0c001f07f030001f04f817c23e0c000f847c08001f027880003e09f08000e42be2000138c7c24e24000f827c08001f04f840007c1f90a0007c21e14f10f810003e0c001f07f0300027167867c1800270cf850003e0a71af830001e25f11c85,
    0x3e09f020007c23e04000f817c18001f04f830004e29f100003c31e21f06f810003e11f020007c0be0c000f827c18003c0df070003e09f02f833c38001f027870001e14001c850003e10f0e7850003e0f31c000f037c1c00198e7c19e1c000f850004e2a71a7850007235f11c85,
    0x1f04f810003e09f020007c18001f060003c4f818000f819c63e0c0007880003e09f020007c13e10000f880004e2a7127880003e09f020007c13e10000f880006639f027880003e0c001c85f0300027167867c180027139860003e12718f830007237c0cf88,
    0x7c1be040007880003e05f060009c63e10000f880006639f027880003e09f020007c13e04000f837c10003c0d38b0003e10f0cf837c08001f04f810003e11f040007c40001f02f823c40001f06f82000781a7160007c14e36716f830004e17c160003c33e11f06f820006633e1ef88,
    0x198f7c08001f027870003e11f020007c18003c0df070003e04f0ef830003e04f0e0007c09e20000f849c5000390bf070003e08f0ef813c40001f04f810003e0a714000e42fc1c00198e9c51e1c000f843c3000390be060003e0671a7883c3000330be060003e12714f830007236715f07,
    0x1f060007c09e1c000f813c40001f06000e42fc1c00138a3c43e0c000f827c08001f04f810003e0c001e063c48001f0538c7c0be0c000f827c08000f0af820007217e0e0007c09e1e7147880003e11f04000e429e24000f817c11e22712000cc2f2240007857c23e09f06000f033e22714789,
    0x1f060003c38001f0338c0003e0c001f070001e14f0ef830003e09f020007c13e04000f830007818f120003c33e09f02f830003e09f020007c23e08001f07000663df04f813c38001f08f8200072173180003c43e09f08f8100066179120007c14e25f060007c47214f13f07,
    0x7c18000f0e0007c23e04000f830007c1c000f813c3be0c000f827c08001f04f810003e0c001e069c58001f0538a7c0be0c000f827c08001f08f820007c1c000f829c63e04f0e0007c23e08001c859c58000f10f827c23e04000f8e0001e1731cf830007216717f07,
    0xf0e0007c1be0400138b7c08000f0af830007c1c000f817c19e1c000f837c08001f08f810003e11f06000f838001f08f833c38001f040007c10003c0cf880004e36714f820003e08001c857c40001f087887c1000330af8e0004e2f31cf820007217c1df07,
    0x1f033890003e11f020007c23e04000f8300078180007867c18001f027880003e04f100007c14e24001c853c48001f08f823c44e24000f827c0800271b38a0007215f100009c5ce35f027880004e36714000e42be2000138b9c6be04f10000f830002718f830003e23319e06,
    0x3e11f020007c23e04000f81cc70001f06000f030000f0cf830003e04f100007c13e04000f849c4800390af880001e1e712f813c40001f04f810003e12712000e42be200007879c4be04f100007c14e2c001c859c58001f04f813c46638001f060003e0a716f830003e23c1de06,
    0x1f060007c13e04000f827c08001f06000f83f81800138b3c33e0c000f827c08001f04f810003e0c001f07f0300027167867c18000f100007c11e14000f880003e04f0a7880003e0a7140007c4000271af813c40003e0dc850001e18f0af830007c1f90af88,
    0x3e0c000f813c40001f04f810003e0c000f88f0300027167867c18001f0338c0003e04f0e0007c18003e0fe060003e10f0ef830003e04f0a0009c49e14001c85f838001f04f813c41e1400138bcc70003e0fc850003e04f107853c38003e0dc850001e1a718f830007237e0fe06,
    0xf830003e04f100003c3be04000f830007217c0c0009c61e19f060007c13e04000f827c08001f06000f83f818000f823c3be05f060007c13e04000f847c1000390a7890003e05f047889c48001f08f820007c1df100007c0e63cf1138b0007217e120007c23e09f06000f83f81b91b38b,
    0x7c18000f0af810001e1df020007c18002715f070004e2cf0b3897c18001f04f810003e09f020007c18003c0c0007c0be0c0007880003e11f040007c40000f0ef813c40001f08f820003e200007857c09e20001f060003e11f04f830006631f11e06,
    0xf817c18001f02f830003e04f0a0007c19e14001c85f838001f06f813c41e14000f827c08001f04f810003e0df04000f031e24000f817c11e227120007c13e04000f837c10003c0d98c0003e09f027877c18000f0b38d0007c1f90a0003c2be05f047880007c1b90a0009c69e16712000f033e2390bc8d,
    0xf817c18001f02f830003e04f0a0007c1e638001e06e42800331cf833c38001f04f810003e09f020007c1be08001e067c40001f0538d9c5be0c000f827c08001f06f82000781be0e0007c23e05f0798e0001e1671a000f83f2140007857c0be08f10000f02fc2c000f829c49e16716000f037216717f07,
    0x1f027850003e0df020007c1be040007859c68003e0fc85000663b31e7857c08000f100007c1be04000f837c20001f100007c21e1cf100007c10001f040007c40001f06f823c40001f04000f037c1c000f847c19e1df040009c37c140013899c69e15f04000f03721791af88] = some [] := by
  decide +kernel

-- p = 31, a1 in [5, 6]: 87 bad tuples
theorem c31_3 : mainCheck 31 5 2
    [0xf0b38d0003e0b31e0007c20001f08000f837814000f823c33e10000f817c18001f02f830003e0cf0a000f837814000f813c34e2a71a0007c0be0c000f817c18002710f870003e09f027877c18001f08000f833e1c000f823c34e35f08000cc47c14000f817c19e15f08000f83722be19e05,
    0x3c2ce34000f82cc78001f080007c20001f0fe050001e20f0ef813c2be100007867c18000f0cf830003e0a7160007c3fc18000f81cc74e367160007c0be0c0007887c18001f0ff060003e09f0338c7c18001f080009c47c18000f813c43e0df08000cc47c14000f827c0ce25f08000f029e3be19f06,
    0x271338d0003e0b31e0007c20001f08000f833e34000f823c33e10000f813c38001f027870001e14001e050003e05f067873c280027180007c0e63c001f0c0003e0cf1198f9c60001f08000f860000f0d38c7c20003e0a0007c0be0cf0af840007229f0fe05,
    0x7c0be10000f817c18001f02f830003e05f06000f833e1c000f827c0be0cf0e0007c11e2000138d0001e14001e050003e11f047859c68001f02f830004e28001c8a0001e1df0738a0003e05f060007c68001f04f849c68003e0a0009c53e0cf0a000f833e37915e05,
    0x3c2ce34000f817c18001f02f830003e0cf0a0007c3f814000f833c3ce2a71a0009c63e08000f840003e10001f06f028001f047867c20001f047870003e05f06000f837228000f819c51e18f0e0007c20001f0ff060003e0a71af840007c2be0a0003c43e09f080009c43e37e0de05,
    0x1f02f840001e19f060007c23e0c000f827c20001f0ff060001e1f31cf839c58001f0338a0004e340007850007814000f847c11e1671a0007c0be0c000f817c18001f0ff060003e04f0e7867c18001f02f830003e340007867c1ce34001f050003e05f08785000782fc0af8d,
    0x7859c68000f0ef830004e25f060007c1ce2c001e05f058001f0398e9c6ce2c0007877c10001f080007c20002711e050001e20f0af827c20000f0c0007c0be0c001f06000663a7167860003e10001f060003e05f087860006623e0a0007c13e0df08000f02ce23c17f06,
    0x1f02f840003e067140009c68001f02f840003e34000f827c1ce2a71a0007c09e1c000f813c38001f06f840007c19f0e0007c13e0cf0ef840003e04f0e0007c0ce28000f87e450000f10f839c51e1c000f817c20001f1a0007c09e1a71a000f828000f10f843c28001f1be05,
    0x9c4ce34000f813c38001f027870001e14001e050003e05f067873c28001f06f820003e10000f840006627e0c0007c11e19f080007c1be08000f837c10001f0ff060003e05f0738c7c10001f080007c3fc180007867c13e10001f050001e20f0af840003e37e0de05,
    0xf817c20000f0a7870003e05f080007c0e63c001e057c38001f02f82cc7be10000f813c300027180007c0be10001f0c0003e1331f38c0003e0c000f830007815f0e0009c4ce29f060007c18003e180007c13e06718f830007c17e140007c13e05f060007c3fc1a71ff0c,
    0xf817c20001f02f830003e05f060007c0be0c001e057c38000f0af813c3be0c000f819c58001f08f820003e11f04000f02be34000f813c2be1331e0007c0be0c000f819c50003c0af870003e06712f829c68001f02f820007c1be180003c33e09f0338c7c18003e0bf0a0003e11f027857c1663c000f87f02fc1b914f8d,
    0x3e05f080009c54e2400138c0003e05f08000f860001f0998f9c60001f0338b0003e05f080007c0be10000f87f058001f04785cc7be10000f830003e0c001f060003e09f027867c18001f06000f830001f0338c7c18003e0af8b0004e2a716f830003e1e71ff06,
    0x3e05f080007c0be0c000f817c18001f02f830004e23e0c0007c21e1a712f830003e04f0e0007c0be10000f817c20001f0fe050001e15f047877c20001f02f830003e05f06000f837814000f813c39e15f060003c43e0c001f0c0003e09f0738c0007c17e1e0003c2ce2df0798f000781671ff0c,
    0xf817c20000f0cf830003e05f060007c23e0c000f87f830001f08f819c63e0c000f819c68001f08f820003e11f04000f02be34000f813c2be1331e0007c0be0c00138b000782c0007867c0ce2c000f817c10002711f060001e1a718f830003e2c000f827c0be0e716000f02ce23e0de0b,
    0x1f02f840003e04f0e0009c60001f02f840007c30000f817c2663e7180007c0ce2c000f837c10001f06f820007c19f1a0007c0be0df0998f0003e0df040007c1be08001e057c38000f0c7859c5be08000f817c10003e180007c0be08f0f38c0006623e0a0007c0be1331ef820007c1bc17f0c,
    0x3e10f0e0007c09e18000f830003e0c001f067c38001f033897c18001f0338d0003e08f0e0009c50003914000cc74e367140007c09e18000f813c28003e0de050001e20f0d38d0003e0c000f87f830001f02f849c4be0c001f0a000663cf0af830007815f0fc8a,
    0x1e14f0e0007c0ce30000f830003e0c001e057c3800271338a7c18001f04f840003e05f080007c14e28000f87e450001f04f849c51e1c0007860003e05f08000f830000f10f843c30001f06000f830000f0ef843c30003e0bf0a0004e26714f830007815f0ff06,
    0xf817c18001f027850003e05f060009c500039140003c3be0e7140007c0ce2c000f817c18001f0338b0007c19f0e0007c0be08f0ef830004e340007887c10001f1a0003c43e0a71a0007c0be08000f8d0004e30f0d38d0007c28000f817c13e0e7140007c3f815f1bc8a,
    0x1f02f830003e067160007c0be0c000f819c50003c0af870001e15f0338b9c68000f0af840003e05f080007c0be0c001f06e450001f06f843c31e1c000f820003e08001e05f830001f0938b9c6be08000f820003e1fe0c0007c09e1df04000f82fc28000f817c1be11f04000f02fc19f1bc8a,
    0xf819c60001f0338b0003e0c000f830007c1800198f3c33e0c000f819c68001f0338d0003e04f0a0007c3f814000f813c44e2a71a0007c0ce34000f819c50003c0bc8a0003e04f0a7879c50001f06000f830001f0338d7c18003311f050003e06714f830007817e19f06,
    0x1f0338c0003e067160007c18001f06000f02f82c000f813c3ce31f060007c13e10000f829c60001f02f840007817e180003c4663e718f840003e05f040007c0be10001388f058001f0338bcc7be10000f830007c18000f833c30003e0af8b0003e09f02f830003e1f313f06,
    0x3e05f060007c0ce34000f817c18001f02f830004e23e0c0007c09e1a71af830003e04f0e0009c60001f02f830007c300013897c1ce30000f813c38000f0a000f028000f107873c28001f02f830007c30000f833c34e30001f050001e227147850006627e19e05,
    0xf817c18001f027870004e30000f817c18003e180009c4be0e7180007c13e100007860003e05f06000f830000f10f843c30001f08f820003e11f040007c3f814000f813c39e15f040007c0be08001f060004e24f0e7860006623e0a0007c23e05f04f830004e23c0bf06,
    0x7c23e0c000f813c28001f02f830003e05f06000f02fc18000f843c39e15f060007c23e08000f817c18002716000f058000f0cf819c5800271a0003c43e08000f8d0001e21f0538d0003e05f040007c68001f04f817c1ce34000f8b0003e05f0538b0003e1fc16f8d,
    0xf0ef830003e0671a0007c0be0c00138b000782c00138a7c0ce2c0007857c20000f0c0007c0be0c001f060003e0731ef843c30001f040007c10003c0af8d000663cf0f38d7c10001f04000f830002718f843c30001f160007c0ce2df040007c39e3bc17f06,
    0x3e067140007c09e1c000f813c38000f0a000f028000f107873c28001f0338b0004e34000f837c10001f1a0003c43e0a71a0007c1be08000f837c10003e0cf870003e04f0f38b7c10001f02f820003e340007887c14e34001f050003e067167850004e21f0fe05,
    0x7c09e1c000f819c58000f0f38d0003e04f0a000f02be1c00138c3c39e167160007c1be10000f813c30001f02f840007c1bc0a0007c0e63cf0cf840003e08000f820004e23e0c0007c1ce2e71af820003e08000f87f830001f0338c7c10001f17f050003e0df08f820004e21f1bf06,
    0x1f080007c11e1c000f819c60001f08000f02be1c000f823c2ce35f080007c09e18000f813c30001f08000f02fc1800138d7c0be10000f830003e0c001e05f830000f0af813c33e0c000f830003e1fe0c0007c0ce31f060007c29e38000f823c2be11f060007c3f815f1bf06,
    0xf840003e05f060007c0be0c000f840007815f0e0003c2be05f06f840004e340007867c10001f080007c6800271338d7c20001f02f830003e05f040007c68001f02f829c68001f02f820007c1be180009c5be06718f830007821f120007c0be0df08000f02fc1b312f8d,
    0x1f080003c33e0c000f817c18001f08000f05fc1800138b7c1be1000138d0003e08f100007c20001f1a0009c69e15f080007c0be0c000f817c18001f1a0007c13e0cf0b38d0001e21f060009c47c18000f81cc74e30f0c000f043e14000785cc7be0df08000e45782fe0cf8d,
    0x3e05f060007c0be10000f817c18001f02f840007815f0e0007c1be04f10f840003e11f040007c0be0c000f817c10003e0df0c0004e2df0338c7c1800271a0007c0be08000f8d0003e04f0af829c68001f02f820003e34000f829c59e1a71a0009c2f228000f817c19e21f04000f831e3bc0af8d,
    0x1f02f830004e300007870003e05f080007c38001f067879c60001f08f820003e05f060007c0be08001f067c68002714f817c13e0c0007857c10001f02f820007c30000f847c14e30000f817c10001f0e0007c1ce34f0e0009c2f238000f81cc7be11f04000f02e625f0ff0c,
    0x9c60001f02f840003e0c000f830007c18000f819c63e0c000f817c20001f0338d0003e09f08000f860001f033897c24e30000f819c68001f04f8400078167100007c09e2331ef840003e0c001f060003e0671af830004e15f100007c0e639f08f830007817e19f06,
    0xf817c18001f02f840003e05f060003c43e10001e05f830001f02f849c61e18000f847c10001f02f830003e05f04000cc4fc180007869c63e0c00138d0003e05f040007c68001f027857c14e34000f817c10001f1a0007c0be0a71738d0004e15f100007c21e21f04000f02f22be0cf8d,
    0x1f02f840004e30000f813c38001f02f840007c30000f817c1be127180007c1be0800138d0003e05f040007c68001f06f829c68001f06f820003e05f04000f860001f02f823c3ce30000f817c10001f1a0007c0ce29f0538d0003e2270a0007c1be04f10f840007c31f0ef8d,
    0x1f0338a0003e067140007c1e638000f83cc70003e0a0007c0be0cf0a0007c0ce28000f840003e100007867c58001f06f827c20001f06f820003e0df040003c37c3c000f819c63e0b31e0007c200027187860003e05f067887c200027187860003e05f067887c20003e1ff05,
    0x7c0ce2c000f819c58001f060007c18000f0cf8b0003e05f047867c18000f0a0007c11e20000f823c40003e0a0007c14e367140007c0be10000f817c20003e0a0003c44e24f0a0007c1800270fe090003e06718f827c1800270fe090003e06718f827c18003e0bf0a,
    0x1f0338b0004e28000f817c18001f02f830007c28000f839c5ce28000f81cc78001f02f830003e05f060003c33e2c000f817c23e0f31e0007c0be10000f817c20003e0a0009c59e14000f817c18000f0d38c0001e21f0338c7c18000f0d38c0001e21f0338c7c18003e15f05,
    0x3c280027160009c4be040013897c08003e0a0007c0ce2cf0a0007c0ce28000f817c20001f02f840007c14000f84cc79e14000f820003e08000f8b0003e0e716f820003e08001e093c30001f06f847c10003c127860003e0df08f820001e19f17f05,
    0x1f033890003e0f31c0007c1e638000f819c48003e0a0007c1ce34f0a0007c1be08000f837c10001f080003c378240007887c20001f06f820003e05f040009c61e18000f813c3ce2df040007c0be0800138c3c30001f027879c5be08001c877c48001f033897c2000331bf05,
    0x3e100007873c28001f0398f0003e10001387f828001f0338a3c2be10000f823c28001f0398f0003e10001f05f048000f0af819c4be10000f830003e0c000786f828001f04f813c2be0c000f830001e1be140007c13e05f060009c37230000f827c0be11f060003c37c3e719e09,
    0x7c20000f0e7850003e0731e0007c2000270ff050003e067147857c20001f0538b0003e067160007c20000f0df050004e36712f840003e0c000f830001e1be0a0003c2e639f060007c18000f0df0a000663a714f830004e18f1c0003c33e11f060003c37c3fe15f05,
    0x3e04f0a0007c19e14000f817c18001f02f830004e1fe0a0009c5be067147850001e15f040003c43e08000f840007c173100003c43e10000f817c18001f02f820004e1fe0a0007c14e2e7147850003e05f040003c3662000198e9c5be04f10f830004e1bc100007c0be0df08000f87e637e15988,
    0x7c20001f033890003e05f060007c20000f0de090003e0df033897c20000f0a0007c0e63c000f840007c1400198e7c11e20f0af840003e05f060007c0be0c001f050003e05f067850004e3000138c000663df0738c0007230000f819c6be0df080007c59e1bc13f05,
    0x1f080007c14e2c0007887c18001f080003c33e2c00138d9c4be100007850003e0731e0007c20003e0a0007c14e24f0af840003e05f060007c0be0c001f050001e1df067850003e067180003c33e2c000f839c6663e7160009c37230000f827c1e639f080009c3e622719f05,
    0x3e0f31e0003c28001f0398f0003e06718000f828001f0738a7c0ce2cf0a0007c1be08000f837c10001f080003c366200007887c20001f06f820003e05f04000f828000f0cf823c28001f02f820001e1b3100009c59e22718f820004e1bc100007c1be05f080009c39e1b311f05,
    0x1f04f840003e09f080007c18001f060009c3f824000f827c0ce25f060003c280027140007c0be10001f050004e34f107850003e08f100007c0be10001f050003e067127850003e0c001f0a0004e2e714f830004e19f120007c09e1df04f830003e2fe15f05,
    0x3c39e140013893c28001f060007c1800270ff050004e30f0af830003e10000f829c50001f080009c3fc140007887c13e10000f817c10001f08000f829e18000f823c33e10000f830004e1cf0c0007c0be0a714f83000782270c0007c13e11f060003c37c17e15e09,
    0x1f0338a0001e14000f817c18001f02f830007c14000f839c61e14000f840003e05f060007c20000f0df0a0001e21f04f840001e19f040007c20003e0a0003c41e15f080007c0be08000786e470002714f827c1800270dc870004e3731cf840004e1e719f05,
    0xf827c20001f02f840003e05f060007c0be0c000786f048001f0538a7c2000331cf840003e05f060007c0be0c001387f048000f0d3899c63e0c000f819c50001f02f840007c140007887c21e14000f817c18000f0df0a0001e1df0338a7c1800270cf890004e35f093890001e1bc13f05,
    0x3e067120003c28001f02f830003e05f06000f828001f02f833c28001f080007c0be0c000f840006620f0c0007c11e19f080003c43e08000f840007c140007883c2be10000f817c1000270e7860001e21f02f827c1800390f3860001e19f04f840004e1fc13f05,
    0x3e09f080007c0be10000f817c18001f02f830001e1be140007c0be0a71338a7c20002712f840003e05f060007c0be0c0007867c58001f02f827c1e638000f819c50001f02f840007c140007887c21e14000f81cc70000f0df0a0004e2cf0ef839c5000270df0d0003e04f0cf83cc70003e15f05,
    0x1f0738b0001e14000f817c18001f02f830007c140007877c19e14000f840003e05f060007c200033107860003e09f06f840001e21f040007c20003e0a0003c41e15f080007c0be080013873c30001f02f827c1800390f3860003e0df04f840004e1e719f05,
    0x7c0ce28000f83cc70001f0338a0003e0671a000f828001f067873c28001f080007c1be08000f8400078273100007c14e35f080007c1be08000f840004e30f0c0007c14e25f080007c11e20000786cc40001f027867c11e20001386f040000f113897c2000331bf05,
    0x1f02f830003e05f060007c09e1c000f813c38003e0a0007c1be04f0a0007c20001f06f820003e1000198d3c30001f02f833c43e10000f837c10001f08000cc69e18000f817c19e21f080007c09e1c0013879c60001f0538ccc7000270dc8c0003e0df0398e7c20003e1ff05,
    0x3c28001f033890003e0e7160007c1ce24001f050003e067167850003e10000f837c08001f08000f828000f107857c20001f040007c10000f0de090004e2df040007c1000270ef8b0003e04f0e7867c1000270cf890004e32712f820007c3df17f05,
    0x3c2800271398f0003e0df020007c1be04001f050003e0e7167873c2800271398f0003e0df020007c1be04001f050003e0e7167873c28001f040007c100033107860003e09f080007c1000270e7860003e0731ef82000721e70c0007c13e05f080003c34e1fe15f05,
    0xf81cc78001f02f840003e0c000f830004e1e7180007c13e05f060007c0be1000138a0003e05f08000f850001f087859c50001f027850003e09f08000f82e620000f819c61e21f080007c18003e140007c09e1cf0af830006619f180007c11e21f08f830007c17311f0a,
    0x7c0e63c000f817c20001f060007c18003e0bf0a0003e10f0ef817c18001f08f820003e067140007c0be08001f05f850000f0e7857c1663c000f819c48001f02f820001e1bc120007c0ce31f0538b0003e0c000786f048001f027869c53e0c0019867c60000f0cf827c0be11f060009c39e1bc13f0a,
    0xf81cc78001f02f840003e0c000f830007c17e140007c24e29f060007c23e08000f819c50001f02f820007c17e140003c39e15f0598f0004e2c000f817c10001f160007c13e0731f38b0003e0c000f8b0003e09f0738b0004e2791c0007c13e0731cf830007c17e1ef8b,
    0x1f02f830003e067160007c0ce28000f817c18003e0bf0a0004e30f0b38acc78001f080007c0be0c000f840001e1b3100007c0be0df080007c10001f04000f82e6200013897c23e08000f820007c17e140009c5ce29f04000cc33e20000f817c1be11f04000f82e635f17f0a,
    0x3e05f060007c0be10000f817c18001f04f840001e1b3100009c6ce29f080007c0be10000f817c180027180009c60001f08f839c60000f0a0007c0be10001f050003e10f107850003e05f06000f82800271738a3c28001f180007c0e639f0938c0007c2a719f05,
    0x7c0be0c000f817c20001f02f830004e3000138c0003e11f0738c0003e11f040007c0ce24000f817c10000f0de090003e0731ef829c58000f0af820003e05f04000cc47c14000f817c2663df040007c0be08000786f828001f027857c1be08000f8c0001e21f0738c0007239f1738c,
    0x1f08f830003e05f080007c0be0c000f819c6000270ff050003e05f0798f7c20001f08f820004e2c000f817c10001f160007c13e05f0738b0001e15f040007c0be08001988f828001f0938ccc7be08000f817c10001f160007c14e3731d38b0006619f180007c0be0e718f820007c3e718f8b,
    0xf813c28001f0338b0003e04f0a0007c1ce30001f0af828001f067859c6663c000f840003e04f0a0007c20003e0b9880001e14f10f840003e08000f8200078273100009c4be11f040007c10000f0df050003e04f0c7857c1000330cf8c0003e0e718f820007c3df17f05,
    0x1f027870003e067160007c0ce2c000f830001e1a70e0009c4be0c000f813c28001f027850003e08f0e000f850001f087879c50001f027850001e19f08000cc47c14000f817c14e30f0a0003c33e10001988f828001f02f829c61e14001e067c38000f0f98e7c18001f17f0a,
    0x7c0ce2c000f819c58001f033890003e0c000786f048002712f830004e28000f813c28000f10f840007c280007853c3ce28000f813c28000f10f840007c280007853c3ce28000f813c30003e0a7860003e09f027859c48001f0fe060003e04f10f830004e1fe0bf0a,
    0x7c0e63c000f819c58001f0538b0003e0c0007867c5800331cf830004e28000f813c28000f10f840007c280007853c3ce28000f819c58001f0598e0007c2800138b3c3ce28000f843c30000f0df050003e04f0c7859c58002711e060001e21f04f830007c1791df0a,
    0x7c18001f0398f0003e05f080007c1800270fe09000663a716f830003e0731e0007c0be10000f830004e1fc12000cc74e2df060003c28001f027880007c1400138d9c50001f047880007c14000f813c41e14001e069c40000f1138d7c18003e0bf0a,
    0x7c180027140007c0be10000f830007c2800138b9c53e0c000f813c38001f0338c0003e0c0007869c3800271338c7c18000f0a0007c09e1c001f050003e04f0e7850003e06718000f828000f0cf82cc79e14001c897c38001f0538c7c18002719f05,
    0xf830004e28000f813c28001f06000f85000331e7857c18001f0338b0003e067120007c18000f0de090003e08f0ef830001e21f040007c0be08001f0a0003e11f0538b9c50001f02f820006623e0a0007c0ce2df05389000781b9120007c0be11f04f830004e1fc13f0a,
    0x3e0c00138a0003e04f0a0007c18003e14000cc79e15f060007c0be08000f817c20001f060009c39e18000f827c0be0c000f847c10001f02f820007c2800198e7c24e28000f817c10003e0a7860003e04f0c7857c20002711e060001e21f02f830003e2fe0bf0a,
    0x1f060007c0ce28000f819c48001f06000f85782400198f9c53e0c000f849c50001f02f840003e0c001f053c30001f0338c9c53e0c000f820003e08001f05f850001f0338a7c23e08000f820007c14f0c0003c2ce32716f820004e23c0c0007c13e11f060003c37c17c12f8b,
    0xf817c18001f0338a0003e04f0a0003c3be0c001387f828001f027879c5ce28000f817c18001f02f840003e05f060003c37c14000f84cc74e29f060007c10001f04000f04fc28000f817c1be11f040007c10000f0df050001e21f08f820007819f0e0003c46639f040003c33e2e70ff05,
    0x7c18001f0338a0003e067140007c180033107860003e06712f830003e0731e0007c0e63c000f830004e30000f819c63e0c0007850003e0671a000f828000f1138a3c28001f0338d0007c140007889c51e14001f0c0003e0a718f830006622719f05,
    0x1f060007c0ce28000f819c50001f06000cc41e18000f819c53e0c000f819c60001f0398e0003e0c0013873c30001f0998f7c18000f0a0007c0ce30001f050001e227147850003e0731c000f82800331d38b3c28003911f060001e1a718f830001e19f17f05,
    0x3e05f060007c0be0c00138a0003e08f10000f850001f0738d9c50001f02f830003e05f080007c0be0c0007869c60001f0398f9c63e0c000f817c20001f02f830001e1a7180007c0e63e718f830003e04f10000f828001f04f813c28003e0c78d0003e06712f839c68003e15f05,
    0x7c0be0c000f817c18001f0338a0003e05f060003c37c28000f819c6ce29f060007c0be0c000f819c50001f02f830001e1be140007c0ce36714f830003e04f0e0009c600027180009c5be0e7180007c09e1c001f050006638f0a000f860000f0ef839c60002719f05,
    0x3e05f060007c0be0c0007850003e05f06000f828000f1138a3c28001f033890001e21f040007c0be08000786f048001f0338a9c48001f08f820003e05f040003c33e2c000f819c63e0df040003c44e34001f050003e067167850007c1be120003c33e0df053890007c2bc13f05,
    0xf817c18001f02f830001e14000f817c18003e0a0009c5ce28f0a0007c0be0c000f847c10001f02f820006620f0c0007c23e05f04f830003e11f040007c0be080013873c30001f08f817c13e0c000f817c20003e0a0009c5be10f0a0003c3fc18000f817c14e30f0c0009c39e1be15f05,
    0xf817c18001f033890003e04f0a0009c4be0c001e09f82800271338a3c2be0c000f817c18001f02f840003e05f06000f829e18000f817c24e31f060007c10001f04000cc41e18000f83cc7ce2df040007c1000270ff050001e21f08f820001e1fe0c0007c1ce25f04000cc44e1fe0a786,
    0x3e05f060007c0be0c0007850003e0731c000f828000f0f98e7c19e1400138b0001e21f040007c0be08000f8b0003e05f0538b0003e11f040007c0be08000f8b0003e11f0798e9c58000f1138d0007c140007887c23e08f0a0007c37234000f817c24e2671af820006623e0af8b,
    0x7c0be0c00138b0003e04f0a0007c0be0c000f8b0003e0e71b98e9c58001f02f830003e05f080007c0be0c000786f828001f0338c7c23e0c000f820003e08000f8b0003e06716f820003e08001387f828000f10f847c1000330ef860003e11f06f820001e1be0af8b,
    0xf0a0007c0ce28000f839c5800271338d0007c14000f819c59e14000f817c20001f02f840003e05f08000f828002718f843c28001f040007c10000f0d9880004e28f10f820003e080013877c58001f06f847c1000270cf8d0004e34f10f820007238f0df05,
    0xf0a0007c1ce2c000f839c58001f0398e0007c1400138c9c59e14000f817c20001f02f840003e04f0e000f828001f027873c28001f040007c10003c12f8b0003e0df08f820003e08001e097c58001f06f847c1000330df070003e04f0ef820001e1a70ff05,
    0x7c09e14000f813c280027160007c0ce24000f8b0003e04f0b38b0003e05f080007c0be10000f817c20000f0df050003e0df027857c20001f02f840003e05f080003c37c14000f837c09e15f080007c10001f160009c5be08001986f04800271af820006623e0af8b,
    0x1f027850003e04f0a0007c0ce2c0007879c4be0c001387f828000f0f3897c0ce2cf0a0007c09e14000f819c58000f0f3897c1800270ff050001e1e712f819c59e14000f840003e10001f053c30001f027887c20001f04000cc41e18000f847c10003e0f9860001e21f040009c66623e0a786] = some [] := by
  decide +kernel

-- p = 31, a1 in [7, 15]: 23 bad tuples
theorem c31_4 : mainCheck 31 7 9
    [0x7c20001f027850003e0a7140007c14e28001c877c28001f027877c20001f033890004e30f0c0009c61e180013867c28002718f840003e0c000f83000721df0a0007c13e04f0af830003e0c0013863c7000331cf817c1800270c78e0006639f02f830007231f12f85,
    0x7c200027147850004e28f0a0007c09e20000f85f040000f0f38a7c20000f0a7860001e14f0c0007c0ce30000f85e460002718f840003e0c000f830003e14f1c000cc73e05f060007c18001f0a78e0006639f02f83000781df100007c0e639f060007c2be24f1dc8c,
    0x7c20001f080007c09e1c000f813c38001f0bc870004e28f0ef840003e10000f829c58001f0338c0007821f0a0007c11e19f080007c14e2c000f819c60003c10f850003e08f0cf840003e0c00078e0001e1df06000e470000f0cf83000721cf1478e,
    0x3e10000f840003e0a7120003c44e30000f85e460001f027883c3e63df080007c20001f0398e0003e0731c0007c29e3800138bcc73e10000f813c30001f027860003e1670c0007c0be08f0cf840003e0c000f859c30001f047877c18003c0f9860001e19f060009c79e39f13386,
    0x1f080007c20001f060007c18001f0bc8c0001e21f02f847c18001f080007c0be08000f817c10001f0bf0d0003e0671538d7c200027120007c0be08000f890001e2271af840003e0c000f890004e2e712f830006619f18000cc74e2df060003c54e1b918f89,
    0x3e10000f840004e28f0e0007c0ce30001c877c28001f0598f9c6be10000f840004e28f0e0007c0ce30001c877c28001f0598f9c6be10000f813c30001f027860003e1670c0003c33e09f080007c18000f1c0007c09e1df06000e470000f0cf830004e1b91878e,
    0x3e10000f840003e0c000f830004e18f1c0003c33e11f060007c20001f047850003e08f10000e43be1400138a9c4be10000f813c28001f027880004e19f0a0009c6ce25f080007c1800270cf850003e08f0af830006619f100003c36639f060007c49e2bc10f85,
    0x1f080007c20001f060007c18001f133860001e19f08f830003e10000f813c28001f0338c000721df0a0007c13e04f0ef840003e04f0a0007c0ce300013867c28001f04f819c63e10000f830001e38000f813c3be0c001c8e0001e19f0798e0003e1791878e,
    0x7c20001f080007c18001f060007c29e380007867c23e0c000f840003e05f040007c0be08000f85f868001f0338a9c6be10000f817c10001f02f820003e15f120007c14e2df080007c18001f0af890004e2731cf83000661bc16000cc74e2df060003c54e18f1cf89,
    0x9c51e140007859c58001f060007c18001f0a78e0006639f02f830003e10000f817c10001f02f820003e17c100003c3be05f080007c0be08000f817c10001f0b3860003e09f080007c18001f133860001e19f02f83000781f30c0009c5be09f06000e43f820f1d386,
    0x1f02f830004e2e7120007c0ce34000f817c18001f0bf0d0004e2e71538d7c18001f080007c0be0c000f817c18001f0be080003e05f06f840003e08000f820003e17c100007c13e10000f820003e17e1a0003c3ce2df04000cc33e20000f839c51e21f040007c2fc34f15e08,
    0x7c20001f080007c0be0c0007887c1800270de080003e0a71af837c20001f080007c0be0c000f819c6000270dc8c000663f31cf840001e14000f823c40001f0a0009c61e15f080007c0e638000f850004e2a71a7850006619f100007c11e1df0738c0007233c10f85,
    0x7c0be10000f817c20001f027860003e0c001e07cc30000f0cf830003e05f080007c13e100007879c5000270bc8a0001e1cf0a7887c20001f04f840003e067140009c2be2000198f7c0be08f10f840001e14f0c0007c4661800138c7c11e20f0c000cc2f8180007879c53e0c000f889c2f81f915986,
    0xf830003e05f080003c2be10000f830004e179140003c31e15f08f830003e05f040007c0be08000f830006619f180007c24e2df060007c0be08000f817c1000270bc8a0001e1cf0a7887c10001f02f820004e167120007c21e21f04000cc2f224000f819c5be09f06000cc34e15f11c8a,
    0x7c18001f02f840004e30000f830003e300007887c1ce30000f817c10001f02f820003e0c000f889c48001f0938b7c18001f02f820003e05f040009c2f81c0007883c29e1df040007c0be08000f8c0003e04f0cf829c6000330bc890003e0a712f830004e16712f8c,
    0x3e0c000f817c20000f10f840003e0c0013857c40000f0d98e7c18001f02f820003e05f040007c1800330de0b000663a716f830003e05f040007c0be08001385e450000f0e7853c43e08000f817c1000270af880003e10f10f82000781bc1a0009c53e09f06000f03f82e71af88,
    0xf830003e05f080007c0ce30000f830007238000f847c1e638000f817c10001f02f820003e0c001986f05800271b38b7c18001f02f820003e05f040009c2be300007883c29e1df040007c0be08001986f058001f02f849c63e08000f8e0003e0731cf830004e15f19c8e,
    0x4e29f060007c0be0c0007859c68000f0af830004e179140007c1be0671538d0003e10000f840003e05f060007c40000f1138a7c20001f040007c1000391d9860003e05f06f847c10001f040007c40000f0a7887c1000330bf0a0003e05f06f820004e37914f88,
    0xf819c60001f02f830001e167180003c2be0c0013857c60001f0398f3c3be0c000f840003e10000f817c1800270be070001e1cf10f840003e08000f820006619f100009c53e11f040007c1000270af8c0004e2e718f820006615f0e0009c5e639f04000cc34e1791cf8c,
    0x1f060007c13e10000f827c20001f060007c46618000f823c43e11f060009c60001f0398e0003e0c000f8c0001e19f0738c0003e05f080007c09e14000f8c0001e1cf10f849c60001f0398e000781e70a0007c0be0b31ef840007c1b90a0003c39e18f0af83000661a70af8c,
    0xf837c200027180007c0be10000f813c28001f180007c0e639f0938c0003e05f040007c0be08000f817c10001f113890003e10f10f820003e05f040007c0be08000f8c0003e05f04f839c60000f0b38d000781e70a0003c2be04f10f840007c1b90a0009c69e167120009c2f81e712f8c,
    0x7887c20001f0338c0003e05f080007c0e6380019869c28000f0ef847c1ce30000f817c10001f02f820003e05f04000f05be20000f843c43e08000f817c10001f02f82000661bc160007c0be0e718f820001e1671a000f03ce140007857c09e21f08000f02fc2c000f829c49e167160009c2f239f18f88,
    0x3e04f0a0009c4ce34000f839c60000f0b38d000781e70a0007c0ce2e7187850003e10000f840003e04f0a0007c40001f067887c20001f040007c10001f100007c19e21f040007c1000330cf8c0003e0e718f820004e1be0a0007c09e15f040009c2e61a71af88] = some [] := by
  decide +kernel

theorem sorted31 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 31 / 2 → Q 31 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 15 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c31_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 :=
  solve_of_sorted 31 (by norm_num) (by norm_num) sorted31

-- p = 59, a1 in [1, 3]: 61 bad tuples
theorem c59_0 : mainCheck 59 1 3
    [0xf820003e0df080007c1be1000078f3c6800331f98d0001e40f1af820003e19f06000cce8001f0b3930007c7400199d7c10001f08f830003e14f160009c4ce2c000f83ccd4e54f160007c29e34001f1d0003e18f1b99d00066273160007c2ce60f1b3960006642717f1d,
    0x7c08001f060007c18001f0b3920004e279240007c1ce55f020007c10001f080007c2ce5800138af0b0001f04f810003e0c000f860004e279240007c23e08000f860004e30000f843c63e0c001c8c0003e14f18f86000663bc3138c,
    0x3e04000f877c18001f0af830004e58001e160003e0cf16f810003e10000f840003e15f0c0009c54e30000f857c23e04000f840003e1df0c0009c4fc68000f820003e1df0c0009c4ce30000f833c5be10000f960003e15f0d3960006636717e16,
    0x1f020007c08001f0af840003e167240009c4f248000f873c7ce49f020007c08001f0ef840004e50001c940006672728f810003e18000f860004e279220003c63e05f0c0007c30002717f1a0003e0c000f940004e4e728f860004e2fe39c94,
    0x3e04000f810003e0cf120007c2be1c00198d9c48001f0b3967c08001f020007c20001f0cf870004e2b3200007c2be05f080007c20001f10f860004e2be340009c8be05f080007c2be18001389cc80001f0ef837c200033159890001e31f10f87000663fe35990,
    0xf810003e04000f833c78001f0b3910004e2731e0003c7ce59f020007c08001f0cf830003e1df0c0009c4fc6800078cccd3e04000f840003e1df0c0009c57244000f817c20001f0af880004e2731e0003c73e1df08000cc4f83c000f867c2ce4672c0009c54e27e3598f,
    0x7c10001f040007c23e0c000f853c68003e3a0009cae675f040007c10001f08f830003e15f100009c66640000f84cce3e08000f837c20001f0af880007c74000f84ccebe08000f867c400027173890003e1272af839cc8003c17c890001e40f1af880006636717f1d,
    0x3e08000f820003e11f060007c29e3400138acc68001f020007c10001f08f830003e15f0c000cc6ce30000f849cc3e08000f847c18001f0af860007c74000f837c1667400078b0004e2c00078a7c19e2c001e0b0003e1e73078b0004e26717f1d,
    0x7c08001f040007c21e2c000f853c58003e3a0007c23e04000f820003e0c000f853c48003e380007c13e04000f830003e18001f1c0003e18f18f830003e1800138a9c48001f08f867c18003915c890003e1cf18f860004e27927f1d,
    0x3e09f060007c13e0c000f827c20000f1278b0004e2e7120007c14e55f073990003e09f06000cce8001f0c78b0007c740013967c3e674000f880003e2000198df0b0001f053977c40001f10000f8e8001f0d99d7c40003c13f0b0004e48f16f880004e2fc2df1d,
    0x3e04000f847c10001f08f820004e64001e190003e0a732f810003e0c000f830003e21f0e0009c4f244000f827c1be04000f830004e60001e180003e0a730f830003e19f0a0009c4ce28000f867c13e0c000f980003e167333980004e2792be18,
    0xf810003e0df040007c1be080013990007864000f837c08001f04f870006668000f867c38003e340007c16669f020007c28001f0a0009c54e30000f823c63e14000f850007c68000f82ccd3e14000f990001e2a732f850004e33e35e19,
    0x3e04000f839cb0001f04f830001e25f100009c4f244000f823c6be04000f827c380033340007c33e1c001f1a0003e0b334f810003e14000f850004e30000f823c63e14000f850007c68000f84ccd3e14000f8c0003e1df0a78c0004e2a719f1a,
    0x3e04000f810003e0c0013980007860000f839cc3e04000f810003e080013990007864000f829ccbe04000f820003e1c001389f0b8001f06f827c08001f0e0009c4fc6c000f827c1be1c000f980003e15f0f3990004e2bc33e18,
    0x3e04000f810003e0c00078d0006634000f833c6be04000f810003e08000f859cc8002713e190003e05f080007c10001f10f870004e2fc320007c1be09f020007c43e14001389f8d0001f04f840003e3400078d9cb8002715e17,
    0x3e04000f810003e14000f850004e30000f813c63e14000f810003e080007899cc8003e360007c1be09f020007c10001f0e0009c4f864000f827c3be04000f850007c6c000f867c2be08000f8c0003e20f18f850007246719f1b,
    0x1f020007c08001f060007c3800331d9900003e11f02f830003e04000f820003e19f100009c54e24000f847c13e04000f820003e19f0a0009c5ce24000f847c13e04000f870004e2be380007c23e0df040007c4fc40000f867c2be1c001f1a,
    0x666c000f830003e0c000f860007c6c000f837c30001f040007c10001f0ef850007c6c000f81ccdbe10000f820003e1cf1e0009c6663c000f827c0be0c0013950007254000f827c0be0c0007950003e1672af860004e2fe37c95,
    0x3e1800199d0003e05f060007c30003e3a0003c54e6333a0007c20001f080007c30003e360007c1666df080007c20000f193920007c74000f82ccebe10000f850007c6c00199b7c28003313c8a0001e25f0cf850004e2bc31f1b,
    0x3e05f060007c20001f080007c3be18001389f8e8001f06f827c20001f04f810003e09f020003c500027140007c0be08f140007c20001f0ef860007c6c000f837c1666c000f873c7800271398f0003e08f1ef840007c28000f850004e26715f1b,
    0x3e14000f817c18001f02f830003e14001f1b00066773360007c10001f040007c28002713e170003e05f0af820003e0800078b7c300027159900001e40f18f837c10000f13397000663be380007c20003913f100003e1e72ef850004e2f923f1b,
    0x3e10000f830003e0c000f880004e2731a0007c0e669f080007c13e04000f827c08001f0c7890004e2731a0007c09e25f080007c18001f0a000f8d8003336f850003e2000138ae488001f02f887c18003e13f0d0003e1e722f850004e33923f1b,
    0x7c18001f0cf810003e0c000f850007c6c00199b7c28001f040007c10001f0f3930004e279260007c0be10000f820003e18f1e0009c4e63c000f817c20001f0c78f0004e2f31e0007c14e4df06000f86f8440013927c28003c2df1b,
    0x7c20001f080007c09e28000f870007c6800078e7c38001f08000cce0001f10f860007c70000f827c33e10000f867c08001f10f860007c68000f81ccd3e10000f857c30003e380007c18003313c8a0001e39f0e0009c4ce33c2df1a,
    0xf817c20001f02f840003e04f120007c2be1c00138a9c48001f053937c26668000f817c200033380007c2be1c001f1c0003e1f33599c0003e15f020007c2be1c00138ae4a0001f0278d9ca3e1c000f860007c7000199c7c30003c13c8c0003e15f0ef86000724b929f1c,
    0x3e1400199b0003e1c000f850007c6c000f847c3be14000f837c080033340007c28003e340007c0e669f0a0007c10001f0c7890007c6c000f833c53e08000f870007c6800199a7c10001f15c890001e2df0ef850004e27c2df1a,
    0x1f040007c10001f0678b0003e10f16000cc4e62c000f810003e08000f847c30000f1a000e46800333478d7c100027260007c1be1c001f130003e12728f820003e0df0c000f898001f0ef847c34e4c001f0d0003e1b33a78d000662be27c8d,
    0x1f040007c10001f073910003e0df10000cc4f234000f810003e080013960003e15f0c0007cb0001f0f3967c10001f06f850001e40001e100003e0cf1c7907c10001f06f860003e58000f833c5ce58000f900003e14f167900006628f33e10,
    0x7c10001f040007c1ce48000f837c40003313c8d0003e04000f820004e58000f833c68001f2c0007c1ce61f053960004e44000f837c40003e220007c1be0a7220007c23e20001f110003e1272d391000782fc180007c1be10f18f88000723391bf11,
    0x7c08001f0cf850003e1df0a0007c2be18001c8cf080001f06f810003e08000f839cc0000f1a000e468001f04f810003e0df0a0007c23e18001989f080002726f820001e2c00198b0003e1e72c000f058000f127903c68000f30f96,
    0x1f020007c10001f0af840003e15f08000cc5f238000f827c08001f040007c3be0c000f837c38003315e100003e09f020007c23e0c000f847c18003c1fc8e0003e19f06f820004e5c0007970004e51f073970007c340013973c68001f29c8d,
    0x3e04000f820003e1df080007c3be1000198be470001f04f810003e08000f867c40001f06f88000662df2c0007c13e04000f850003e14001f120003e0e724f820003e14001f120003e1e72ef850007c34000f853c68003e25c8d,
    0x7c08001f08f830003e15f060003c6800391a0007c41e35f020007c10001f093920003e12732000cc4fc48000f827c08001f0e0007c38003c200007c1be08000f870001e5c000f887c3ce5c001f0d0003e0cf20f87000662bc21c8d,
    0xf810003e0df0a0007c1be1400078d00072340013913c6be04000f820003e127320007c23e1c001989f080001f04f810004e48000f867c28003e240007c23e080013970007c48000f859cbce48001f0d0001e30f1b3970006627e25c8d,
    0x3e04000f847c28001f08f850003e0df0a000cc57230000f877c2be04000f820003e0cf160003c6800391a0007c13e04000f867c28000f1e000f078001f0ef857c10001f0678b0003e58000f849c8ce58001f0d0003e14f1e78d0006624f32f96,
    0x1f020007c100027220007c1be20001f110003e09f08f810003e08000f837c28000f20000f080001f04f857c08001f0c0007c3000331598b0003e0df0a78b7c10001f0c000f88800272d3937c34e44000f900003e15f0c7900006627e23e10,
    0x7c08001f040009c90001f06f880007c48000f827c23e04000f820003e0df0a0007c1be20001989f080001f04f810003e11f0c0007c1be1400198ae460001f073947c10001f06f850007c440013929c88003913e0c0003e15f06f867c40003e25f11,
    0x1f020007c08001f08f830003e11f06000cc5f234000f889ca3e04000f810004e48000f84cce8003e240007c33e08000f870003e1c001e100003e05f040007c38003e240007c1ce5df0e0007c8000272ef870006624f2fe10,
    0x1f020007c08001f06f850003e11f0a000cc5f234000f867c2be04000f810003e0df0e0007c1be1c00198bf080001f0cf820003e21f0e0007c3be14001989e468001f02f820004e5c001f120004e5e724000ccb8001f10f859cb8000f2ff12,
    0x3e04000f810003e11f0c0007c23e18001989e468000f1af879ca3e04000f810003e1df0a0003c80003c200007c09e41f040009c98001f08f860007c4c000f867c0be08000f830007c4c0013999c9be0c000f900003e10f20f830006627c21f13,
    0x3e04000f810003e0c000f830007c4c000f817c1be08000f810003e12724000cce00027380007c33e05f040007c28001f0a000cc57234000f817c13e14000f830007c4c000f847c1be14001f1c0003e0f338f880006627e2739c,
    0x1f020007c08001f0af870003e0df0a000cc57840000f859c8be04000f810004e5800078f000783c000f843c7be04000f837c38001f06f8700072373120007c10001f06f850003e5800078a7c2ce58000f8f0003e0df0e78f0007231f2de0f,
    0x1f020007c0800272c0007c29e34000f960001e24f18f810003e040013910003e15f08000f888002728f810003e0df080007c1be10001989e468001f040007c1be10001f110003e0e72d3910003e3c00199d3c78001f2de0f,
    0x3e04000f810003e0df0e0007c1be1c001c8dcc480027267897c08001f020007c1be1c000790000784000078c7c09e40000f847c30001f08f86000662bc1e0003c5ce50f1af810003e0df0c000cc5662400078c7c43e1c000f900003e10f1a790000783df2de10,
    0xf810003e0df0a0007c40001f100007cb0001f10f810003e08000f820003e1c000f960003e11f0ef810003e08000f847c28003e240003c4be0a7240007c38003e240007c13e21f0e000f8b8001f06f879cb8003e24797,
    0x1f020007c08001f0a0007c28003e260007c24e4df020007c08001f040009cc8000f320003c4ce65f020007c10001f0e000e467c48000f877c13e04000f850007c4c000f839c9be08000f990001e2df0ef85000783fe26799,
    0x1f020007c08001f0af830003e0df080007cb0001f093967c08001f020007c10001f0af840007c4800078b9c93e04000f820003e15f06000cc49e5c000f837c13e04000f870007c48000f837c13e1c001e09f8b8000f16f87000662cf31f12,
    0x7c08001f020007c2be18000f837c30001f280007c0be1e7280007c08001f040007c1be18001f130004e567260007c10001f080007ca8001f04f847c08001f08000e464e6c000f837c23e08001f09f0d8001f0cf887c20003e23f13,
    0x3e04000f810003e1c000f870007c4c000f859ca3e04000f810003e19f0a0007c23e14001f130003e12728f810003e080007890006624000f817c10001f0e000e467c48000f837c3be08001f090003e18f12f870006629f2b989,
    0x7c08001f020007c1be14000f88000662df2c0007c33e21f020007c08001f040007c38003313f110003e0df0ef810003e08000f870006629f2c0007c23e09f020007c1be14001f120003e0df053920003e5c000f859cb8000f2ff12,
    0x1f020007c08001f0c0007c30003315f130003e15f0cf810003e04000f820003e15f0e000cc53e54000f877c2be04000f820003e1df06000f07e624000f847c13e04000f86000662b3120007c1be09f0c0009c51e24000f857c1be18000f96,
    0xf810003e040013940003e20000f940003e11f10f810003e04000f820001e3c001e0f0004e58f1ef810003e08000f880003e58000f849cb3e040013980003e50000f839ca3e08000f8f0003e15f113980007c4bc1ef94,
    0xf810003e04000f827c30001f0e0007cb0000f18f817c38001f020007c2be08000f870006629f280007c0be1df100009c98001f10000f898001f0af819cb0001f06000f898001f08f827c180033167900003e11f0ef830006629f2df13,
    0x3e04000f810003e0c000f830007c4c000f877c0be0c000f810003e11f040007c23e18000f960003e1a72cf810003e14000f85000662be240007c0be20000f830007c4c000f847c1be14000789f0e0001f0af88000662be24f96,
    0x7c24e540013910003e0df020007c30003e220007c43e15f0c0007c10001f040007c23e14000f960003e21f053960003e08000f847c18003e220007c0ce627220007c2be0c000f960003e05f053960007c2c00078b7c30003e2398b,
    0x9c880027240007c38001f0e000f888001f033927c38001f0af810003e0df020009cc0003e220007c2ce627220007c10001f08f860007c48000f859c93e08000f87000662b3120007c0be08000f980001e26730f870006624f31f11,
    0x1f02f860003e05f040007c0be08000f837c3000331398a0003e05f053949cb000272a0009c98001f06f860007c4c000f819cace4c000f827c08001f06f840003e54000f81ccdce54000f837c20003e260007c1be067260007c5f238000f85000723a737f13,
    0x1f0a0009ca0001f02f880003e14000f940004e51f0a0007c0be080013920003e14001f120003e08f1ef850003e05f0e0007c1be1c000f940003e05f10f829ca0001f08000f890001f02f877c20003c12f8f0003e0df0af840007234f31f12,
    0x3e140013940003e10000f840003e50000f819ca3e10000f820003e08000f85000662b3120007c0be15f040007c100027300007ca0001f033947c10001f08000cc5e62400078e3c6be10001f180003e0df08f850006624f30f94,
    0xf817c10001f04f810003e09f020007c1be10001c8d7ca0000f1ef837c10001f04f810003e09f020007c33e1000198ae470001f0999c3c73e08000f819ca8001f0ef830007c4c0013949c98001f0cf83000723791c0003c83e05f08000f04fc60000f850006624f2ff13,
    0x7c28001f06f810003e1c000f850007c4c000f869c9be14000f837c08001f08f810003e14001f130003e1a726f850003e08000f833c780033159890003e05f0cf820003e1c00198bcc48001f06f877c10003c13f180003e21f0ef850007232735f13] = some [] := by
  decide +kernel

-- p = 59, a1 in [4, 4]: 64 bad tuples
theorem c59_1 : mainCheck 59 4 1
    [0x78b7c10001f04f880003e09f100007c1be20001e0be448001f020003c68001f06f820003e0df0c000f868001f0d99d3c68001f06f820003e0df0c000f868001f087903c68001f06f870007225f200007c14e48f12f870007c2fc120007c24e5df0f3990003e43c17f0d,
    0x1f0478d0003e09f100007c13e20000f837c40003c19c890003e04000f847c10001f06f820001e2c001e0b0004e61f0878d3c58000f200007c1be18000f900003e21f0a7900003e0df0a0007c80000f147893c80003e160007c1ce58f16000e457225f21e0b,
    0xf867c10001f04f880003e09f100007c1be20001c8af058001f020003c68001f06f820003e0df0a000f868001f04f853c68001f06f820003e0df08000f868001f107903c68000f12000e448001f08f829c91e24001e090004e5f3367890007c3be1bc89,
    0x1f0478d0003e08f1a0007c31e24000f833c58003c17c890003e04000f837c10001f06f820003e0e730000e457260000f823c6be133380007c40001f100007c80001f047907c40001f100007c80000f1399d7c40003e17e090003e10f18f88000782fe3af90,
    0x1f0478d0003e08f1a0007c31e240007899cc8003c19c890003e04000f837c10001f04f830001e2c001e0b0001e3673078b0003e20000f880003e40000f833c83e20000f880003e40000f829c9be20001f0b0003e0cf16f880007225f21e0b,
    0x7c11e34000f827c40001f04f880003e0df10000f05f224000f810003e08f1a0007c23e14000f847c28003c17c8a0003e1733af829cb0001f04f880003e11f10000f86f830000f859cb3e20000f837c28003913c8a0004e50f14790000782bc120009cb4e44f16000e454e51f21e0b,
    0x1f0878d0003e0df100007c1be20000f837c40003915e0b0003e04000f820003e08000f847c38003915f0d0003e15f0ef820003e080013990003e40000f829cc9e40000789000722400078e3c81e24001e090003e14f13399000722b933c89,
    0x3e0400078d0003e0df040007c23e1c001f0d0003e10f1af810003e11f04000cce8000f16000f05800333af810003e18000f860007c34000f827c3be18000f860007c74000f827c3e674001f0b0004e5cf16f860007227e3be0b,
    0x1f020007c1be0800199d0001e2c001e0b0003e09f020007c11e34000f867c28001f0cf8500072279140007c33e15f020003c7800272c0007c78001f0478f9cb0001f06f850003e3c000f877c29e3c001f0b0003e1e72c78b0007831f1fe0b,
    0xf810001e34000f827c40001f08f880007c3400199d7c08001f053960003e08f1e0007c19e2c001c89f058000f1ef810003e14000f850007c34000f827c29e34000f850007228000f823c53e14001e0a0003e0cf16f85000782fe1bc8a,
    0x1f020003c68001f06f820003e0df0e000f868001f0878d7c08001f08f820001e40000f837c40001f200007c1be15f020007c30001f0c000f868001f0e78d7c30001f0c0007c80001f0cf873c80003c12f990003e15f10f860007c3bc17f0d,
    0x3e0400078d0003e11f040007c23e18001f0d0003e10f1af810003e0df040007c1be08000f857c18003c167910003e20f20f810003e1c000f870007c340013967c38001f0e000f870001f1199c7c38003c139910003e16730f87000782fe1df0d,
    0x1f020007c23e080007900003e0df0c0007c80001f0678d7c08001f06f820003e0df040009cc80039320007c19e35f020007c28001f0a000f05f228000f837c16675f0a0007c28001f200003c83e14000f990003e10f14f850001e47c16f90,
    0x1f020007c11e34000f827c40001f08f88000722be1a0003c7be04000f827c38001f04f870003e0df0e000e44fc38000f823c6be04000f850003e14001e0c0003e10f18f850003e14001c897c78001f04f833c7be14000f8c0003e0df0a78c0007224f23e0c,
    0x1f020007c19e34000f837c40001f0af88000782fc180007c19e35f020007c10001f040009cc80039320007c14e5df020007c10001f0878c0003e3c000f853c7be080013910003e3c000f837c14e440019910003e0e7333910007229f1e791,
    0xf810003e04000f847c10001f08f850007c3400199a3c68001f020007c38001f0e000e457c7000199c7c13e04000f837c10001f08f83000722732e0009cbbe09f020007c38003e1c0007c39e38001e09f8b8002726f847c38003e1df0d,
    0xf810003e04000f837c10001f06f860007227e1c0007c23e0df020007c08001f06f820003e19f0a000e457c38000f837c2be09f020007c40001f10000e44f264000f887c23e04000f880007227e1c0007c26671f10000cc8be64000f847c33e20001f0d,
    0xf810003e04000f870003e1c001f0d0003e08f1cf810003e04000f860003e18001f0d0003e11f0cf810003e0c000f830007260000f827c1be04000f830007c38000f873c73e0c000f980001e2df0ef830007c3b931f0d,
    0x1f020007c08000f1c0007c23e0c001f0d0003e0cf1cf810003e04000f820003e11f0c000f868000f1678d7c08001f040007c23e0c001c89ccb8001f06f827c08001f0e000f870001f067907c38003c13f170003e0df0cf870001e4bc19f0d,
    0x1f020007c08001f0c0007c30003e1a0007c1be19f020007c08001f08f820003e1df0a000f868001f0a78d7c08000f1e0003c60003c180003c7be04000f860003e3c000f833c7be18000f8c0003e1e72878c0007227c18f8f,
    0xf810003e04000f857c18001f0af830007c3400199a3c68001f020007c10001f08000e44fc38000f857c23e04000f820003e1df06000f063e3c000f837c13e04000f840007227e1c0007c43e11f04000f8b800272cf849cb800332ff0d,
    0x7c08001f020007c1be08000f839cb0003e1a0007c21e35f020007c08000f1c0007c23e1c001f0d0003e08f1af810003e09f0e0003c60003c180007c11e31f020007c28003e1c0007c11e39f0a0007c60003336f85000722be1de0c,
    0xf810003e04000f870003e1c001f0d0001e41f0ef810003e04000f847c18001f08f830007c34000f857c23e04000f820004e64001c990003e05f040007c38001f200007c1be1df04000f8b8001f0f3970007225f21997,
    0x1f020007c08000f1e0007c24e58000f8f0001e3df020007c08001f06f820003e0e72a000e44fc34000f827c23e19f020007c28001f0a000e457c34000f877c13e04000f850003e3c000f827c29e3c000f8c0003e11f0a78c0007225f1fe0c,
    0xf810003e04000f850003e14001e0c0003e14f18f810003e04000f820003e12732000e44fc340007893c6be04000f820003e1c001c89f868001f04f877c08001f0a000e44fc38000f867c13e14000f8c0003e20f18f850007229f21e0c,
    0x3e18f12000cce8001f04f870003e15f0e000f8e8001f020007c1be080007900003e0df080007c80000f187893c80001f06f820003e0df08000f8e8001f08f833c76674000f880003e400013967c40001f17f090003e0e726f880007227e3af90,
    0x7c0800333a0007c1be08000f837c40003e3a000ccebe04000f837c10000f200007c1be14000f900003e08f20f810003e18000f86000782c00078e7c2e674000f860003e40000f827c31e40000f8b0003e11f0c78b0004e55f21e0b,
    0x3e0400199d0003e0df040007c1be20001f1d0006675f020007c23e14000f827c40001f06f8500072279140003c53e04000f837c10001f06f850007c74000f827c2e6740013910001e44000f837c14e44001e110003e1df11391000782cf23f1d,
    0xf810003e04000f827c38001f10f870007c74000f817c3e674000f810003e09f060009c980027260007c24e4df020007c13e0c000f847c18003e3a0007c16675f020007c30003c19f0e0006671f0c000f898001f06f860007227e3b393,
    0x7c08001f020007c1be1000078b000782c00078bcce8001f020007c10001f06789000722b9120003c51e41f020007c10001f0e000e457224000f827c3be04000f870001e48000f847c3be08000f8b0003e1a724f870007224f25f1d,
    0xf810003e04000f837c38001f0af870007c74000f843c83e04000f810003e11f0c0003c58003c160003c5ce61f020007c10000f12000e448001f02f820003e0df0c000f86be3c000f837c33e08001f090003e1cf16789000722bc17c89,
    0x7c08001f020007c1be08000f837c40003e3a0007c1e675f020007c08000f1e0009ca0001f1e0007c11e3df020007c13e20000f837c40003913f1c0003e1df04f810003e14000f8f0003e08f1af850003e2800078a7c28002729c8a,
    0x1f020007c08001f06f870003e0df0e000f8e8001f10f81cce8001f020007c10001f0739300072267260007c14e51f020007c10001f073930003e3c000f823c5be04000f840003e3c000f827c20003e12f940003e0df0ef84000665be3af8f,
    0x7c08001f020007c1be14000f837c28003914f900003e17336f810003e0400078f0003e11f0a0007c78001f0878f7c08001f040003c480039120007c0be08000f837c28001f1e0003c7be08001f090003e14f14789000722b32cf8f,
    0x1f020007c08001f04f870003e0df10000e44fc3400199c7c43e04000f810003e09f0a0007c1be14000f900003e1df027900003e09f0a0007c1be14000f900003e21f027900003e18001c8af058001f0878e7c30001f12f910003e10f16f860007c3be1af90,
    0x3e04000f810003e18000f860003e40000f867c09e40000f810006674000f849c88003e3a0007c44e49f020007c28001f0a0007c80001f06f857c08001f0a000f8e8001f0799d7c28001f1278a0003e0df0cf85000782fe3af90,
    0x1f020007c08001f06f820004e440007910001e2e722f810003e04000f837c10001f06f860007225f200007c23e09f020007c28001f0a000e44be3c000f827c2be04000f850007830000f873c63e1400138c0003e18f18f850007224f23e0c,
    0x3e04000f810003e0df0a0007c1be14001c89f060001f06f857c08001f020007c10001f0cf840007224f240003c73e11f020007c10001f06f840003e3c0013947c08001f06f850003e3c000f853c7be08000f910003e10f193910007225f1e791,
    0x1f020007c08001f0cf850003e20000f900003e20f200007c08001f040007c1be18001c8a9ca8001f0cf827c08001f040007c200039127910003e09f08f810003e10001c8af8e0000f14f847c10001f12f910003e1a72af840007224f22f90,
    0x7c08001f020007c28001f0a0007c80001f06f817c40001f020007c10001f100007c80001f047907c08001f040009c88001f1e0009ca3e04000f850003e3c000f827c29e3c000f910003e11f10f85000782cf22f8f,
    0x7c08001f020007c29e34000f837c40003913f0d0003e14f12f810003e04000f857c200027220003c88002728f810003e08000f837c20003e1bc890003e05f040007c1be10000f8f0001e3df040007c8800272d3999c88003e3af8f,
    0x7c0be1c000f817c28001f02f850003e18001c8af058001f02f860001e3400199d0003e0df0e000f868001f02f87cce8001f02f820003e15f08000f868001f027903c68001f0af840007c74000f857c16674001389e488002722f860007229f21f0d,
    0x7c0be1c000f817c28001f02f850003e11f0e000e45782c00078e3c83e1c000f827c08001f04f810003e1e726000e44fc38000f823c63e0cf1c0007c13e04000f837c28003915f0d0003e05f053967c38001f06f850007227c160007c13e0672c0009c4f22c000f860007c37e1de0b,
    0x1f0278e0003e05f0a0007c0be14000f86000722bc160007c0be18000f820003e08000f870007227e1c0007c0e675f0e0007c10001f0e0007c80000f12f827c38001f08f850003e40000f817c11e40000f9b0003e12724f860007227c36f90,
    0x1f0c0003c6800333a0007c30003e1a0007c0be1f33a0007c13e04000f827c08001f0c000f063e3c00078e7c0be18000f827c08001f06f870007c34000f887c29e340013910001e44000f82ccece44001c910003e12722f860007227e3bf0d,
    0x1f0399d0003e1c000f827c08001f0e000f87000272278e7c38001f04f810003e09f020007c300039133930003e09f02f860003e0c000f830007c3800078d3c73e0c000f830007c70000f843c63e0c00198af060001f06f86000782fe39f0e,
    0x7c0be14000f837c08001f06f810003e18001c89f870001f0ef817c30001f040007c10001f0af840007c3be1a0009cbce4df040007c10001f08f830003e3c000f817c11e3c0013950003e3c000f843c7be080007950003e1272af86000722a72af8f,
    0xf860006674000f850003e14001f1d0003e0f33af850003e08000f820003e18001e0b0003e0df04f860003e080013980003e3c000f819cc1e3c000f850003e3c000f813c7be08001f0b0003e18f16f850007263c16f8f,
    0x3e05f0a0007c13e040007900003e11f0a0007c80001f0478b3c80001f04f810003e09f020007c30003913e0b0003e05f0c0007c18001f06000e44f830000f84ccebe0c000f830003e40000f873c83e0c001989e450001f06f86000722bc18f90,
    0x6674000f827c08001f04f810004e440007910003e0b33b3910003e09f020007c13e04000f837c30003e3a0007c1be0b33a0007c28001f0a000f060001f0e78c7c28001f0a000e44fc34000f847c43e14000f8c0003e0df0b3910007227c19f1d,
    0x7c30001f04f810003e05f040007c30003912f8f0003e08f1ef860003e09f02000cce0001f0c000f8e0001f0599c7c30001f0a0007c28003914f8f0003e09f02f850003e14001f1c0003e04f1d99c0003e30000f863c60003e39e0c,
    0x3e0df020007c1be04000f850003e14001e0c0001e38f18f850003e08000f820003e0df0c000e44be3c000f81ccdbe08000f820003e1c001c89f870001f10f877c10001f0a000e44fc38000f877c13e14000f8c0003e15f0e78c0007c37e1de0c,
    0xf837c08001f06f810003e15f020007c1be14001e0cf058002730f867c08001f06f810003e11f020009c88000f220003c73e127220007c10001f06f840007227c160003c5be08000f837c20001f1e0003c7be08001f110003e0e72d391000722bc18f8f,
    0xf200007c30001f060007c18001f200007c09e41f060007c10001f040007c23e14000f900003e05f047900003e08000f860003e3c0007897c13e18000f830003e3c000f817c13e0c001f150004e45f0cf830007229f20f8f,
    0x7c28000f1a0007c33e04000f850007c340007897c09e34000f840003e19f020007c200039159970003e21f0af840003e08000f840007c3400078d7c10001f073910003e3c00078f7c10003919f090001e31f0af840007c34f22f8f,
    0xf827c08000f1a0007c13e04000f880007c34000f827c0be20000f827c08001f0278f0003e19f06000e44be3c0007897c0be10000f813c50001f0ef840007c34000f817c21e34000f85000782f9140007c13e14000f899c50001f10f850003e43915f0d,
    0x7c40001f06f810001e34000f880007c34000f85cce3e20000f840003e15f020007c20003e380007c2e671f080007c10001f080007c78000f1ef820003e0e72e000f868001f0278d7c10002713e170004e45f0af840004e57e39f0d,
    0x1f06f810003e15f020007c0be18000f837c300039127920003e0df0af817c38001f040007c10001f08000e449e48000f837c23e08000f820003e10001c8a3c880027233967c10001f0af830007227c180007c0be0df04000cc49e30000f839cb3e10000f8f,
    0x3e0df020007c1be04000f857c0800272c000ccb0001f06f81ccd4e58000f840003e15f020007c200039147910003e0e722f840003e08000f840007227e1a0009cc3e08000f839c88003913f0d0003e04f14f820007c5800078b9cb3e10000f8f,
    0xf817c30001f06f810003e15f020007c2be0c001c89f060000f1c7897c30001f06f810003e11f020007c23e0c001c8af060001f093999c8be18000f820003e0df08000f05f224000f817c10001f0af84000722be1a0007c09e29f040009c53e2400078b7c19e30000f8f,
    0xf817c40001f02f880003e04f1c0007c28003915e0c0003e05f0cf850003e08000f82000666c000f900003e05f047900003e08000f870003e40000f817c13e1c000f870007227c180007c0be09f0e0007cd8003336f85000782fc18f90,
    0x7c28000f1a0007c33e04000f850007c34000f867c0e668f1a0007c23e04000f847c08001f0a000f067228000f873c63e05f0a0007c10001f06f840007c34000f847c10001f06f840003e3c00078f7c10003313f0a0003e1272cf850007833914f8f,
    0x1f0a0007c23e04000f870003e14001f0ef060001f0cf877c28000f1e0007c23e04000f850003e3c00078b7c29e3c000f820003e18f120007c78000f1ef820003e1c001e0be448001f06f877c10001f15c890001e2df0ef850007227e38f8f,
    0x7c2be04000f857c08001f02f870003e0df0a000e44fc34000f817c29e34f200007c23e04000f817c38001f06f840007229f200007c0ce5df0e0007c0be10000f837c20001f1e000cce9e3c000f837c38003e1bc890003e08000f8ae44800272cf879c88003e1cf8f] = some [] := by
  decide +kernel

-- p = 59, a1 in [5, 5]: 58 bad tuples
theorem c59_2 : mainCheck 59 5 1
    [0xf823c58001f0478b0003e09f0e0007c13e1c001e09f858001f020007c14e60000f867c20001f06f840007c2fc120007c14e48f133980003e19f080007c1be10001e0af858001f073979cc0001f100007c64e40000f847c4000331ff090003e0a726f880001e3df19f0b,
    0x1f020007c33e0c000f867c18001f04f870007c2fc120007c1be21f020007c23e14000f827c40001f04f850007c2fc120007c2ce59f020007c1be1400078a000782800078f9ca9e280013910006644000f873c64e44000f8a0003e08f153910007c2fc15991,
    0x1f020003c580027320007c13e0c001f0b0003e19f06f810003e11f0a0007c13e20000f827c28003c15e090001e29f020007c1be140013940007c2c00078a7c29e2c0013910006644000f829ccce44001e110003e167293910003e37929f0b,
    0x7c08001f0478b0003e09f100007c11e24001e0af048000f14f810003e08f160007c13e1c000f827c38003c13c930003e1df020007c28001f0a0007c60001f0478b7c28001f0a0007c60001f06f853c60001f15f090003e22728f850007827322f8c,
    0x1f020007c0800272c0007c2be10001f0b0003e09f0278b0003e04000f857c18000f14000f050000f2078a7c08001f0e0007c38003c1399d0003e09f0ef810003e1c001f160003e0df04f857c38001f140007c1666df0e78a0007827c15f0b,
    0xf810003e040013960003e15f08000f8b0001f087897c0ce58000f810003e18000f860007827c140007c44e51f020007c13e1c000f827c18003c12f990003e11f06f810003e18001f160004e49f0c000f84be28000f827c1be18001f0b,
    0x1f020007c08001f080007c20003e160007c23e04000f810004e60000f827c18001f300007c14e61f020007c38001f0e000f858001f04f877c08001f080007cc0001f053987c2000271cf8a0003e09f0ef840007827c2bf0b,
    0x1f020007c08001f080007c20003c13f160003e11f020007c08001f04f880004e50001c940003e19f06f810003e09f0c0007c13e0c001f0b0003e09f0278b0003e10000f8cf8b0001f04f839cc3e10000f940003e1df10f840007827929f0b,
    0x7c08001f020007c38001f0e000f04f828000f827c3be04000f810003e15f080007c2be10001f0b0003e11f0278b0003e0c000f830003e60000f857c0be0c000f830003e600013977c24e6000198f7c50001f08f877c18001f31f0b,
    0x1f020007c08001f06f840003e15f06000f858001f0678b7c08001f020007c23e08000f847c10003e160007c11e2df020007c1be08000f837c10003c15e090003e16732f810003e1c000f8ccc90001f053977c38001f15f090003e09f06f870003e3733bf0b,
    0x1f020007c08001f04f860003e09f0e000f04be64000f867c23e04000f810003e15f080007c2be10001e09e498001f113937c08001f060007c18001f19c930004e4df0af817c18001f060007c6be6400199c9cc3e15f06000f84be5000199a7c33e0c001f0b,
    0x3e04000f810003e0df0c0007c23e0c001f0b0003e0df0278b0003e04000f870003e1c001e0af048001f0f3927c080027320007c1be08000f990001e36732f810003e1c000f990003e0df053987c38001f15f090003e1333af870007825f33f0b,
    0x3e04000f810003e1c000f870003e33c140007c1be1df020007c080027300007c19e28001f0b0003e14f16f810003e08000f820007824000f813c5be08000f820003e60000f857c3be08001f090003e0df0ef820003e37e17e09,
    0x3e04000f810004e64000f837c38001f320009c94e65f020007c08001f08f830003e0df0c000f858001f02f843c58001f040007c10003c120007c41e25f040007c10001f320007c1ce65f04000f848000f207897c10001f33f0b,
    0x3e04000f810003e14000f850007827e160007c09e2df0a0007c08001f100007c40003c13f0b0003e11f10f810001e30000f827c30001f180009ca1e2df020007c28001f180007c1be21f0a0007c50001f0a78a0001e3df19e0a,
    0x1f020007c08001f0a0007c28001f180007c09e2df0a0007c08001f053990003e08f12000f0578240013963c53e04000f870003e1c001e09f858001f04f877c08001f0a0007c60001f1078c7c2800271df090001e41f0ef850006647c12f8c,
    0x3e04000f810003e1c000f870007827e160007c1be1df020007c08001f0678c0004e4c001c930003e0cf16f810003e08000f820007c5c000f827c0ce64000f820007c5c00078e7c14e5c001f130003e11f05395000724fc2bf17,
    0x7c08001f04f860003e09f0c0007c40003e16f8d0003e21f020007c2be0c000f857c18001f10000f04e644000f887c08001f08f830003e09f06000f04be34000f827c34e45f060007c38000f1c0003c73e1c001c8e0003e11f10f870001e3fe2c78e,
    0x3e04000f829c8800272c0007c40003e2c0003c7be04000f82ccd0001f0e0007c38003c1278e0003e21f020007c28001f0a0007c60001f06f853c60001f0a0007c60001f093967c38001f13e0f0003e09f0ef880001e3be2cf8c,
    0x1f020007c08001f04f850003e09f0a0007cc8001f08f819cc8001f020007c38001f0e000f04be340007897c3be040013980003e09f0a0007cc0001f053997c08001f0e0007cc0000f173987c38001f1278a0003e08f14f870007829f32f98,
    0x3e04000f810003e09f0c0007c13e18000f990003e11f033990003e04000f870003e1c00079a0003e0b334f810003e14000f850003e64000f847c2be04000f85000724c000f839c9be140007930003e13334f850003e31f33c93,
    0x3e04000f810003e09f0c000ccd0000f340007c13e073340007c08001f0af830003e09f06000f04be34000f833c73e04000f837c20001f04f83000782be160007c43e0df020007c38003c15f0b0001e2df0e0007cd0003334f870007829f3079a,
    0xf810003e04000f863c58002722000cc880027313917c08001f020007c13e1c000f837c30003e179920003e1f334f810003e14000f850007825f320007c13e15f020007c28001f180009cb9e30000f910004e4a722f850007827322f8c,
    0xf810003e04000f850003e14000f990001e2df0af810003e04000f847c18001f04f830007827e160007c1ce55f020009cc0001f04f870003e60000f829ccbe04000f850007828000f869cc3e1400078a0003e09f0cf850007829f32f98,
    0x7c08001f020007c28001f0a000f04ce40000f877c2be04000f810003e18000f860007c2c000f843c5be04000f827c18001f04f880003e640013919cc8001f0a000f858001f06f867c28001f1278a0003e1df0cf85000782be16f99,
    0x1f020007c08001f04f860003e09f0c0007cc8001f053997c08001f020007c11e2c000f837c30003c12f8c0003e23334f810003e0cf180007c13e1c000f990003e0e732f810003e14001e0af858001f06f867c28000f147930001e41f0a000f04fc2e720f99,
    0x1f020007c08001f0a0007c28001f320007c13e127320007c080027300007c13e1c000f980003e0a732f810003e09f060007c13e10000f8cf048001f08f887c08001f0a0007cc0001f073987c2800391cf890001e39f08f850003e31f32f98,
    0x7c08001f020007c1be10000f827c20001f320007c13e127320007c08001f0678c0003e09f0e0007cc8001f073997c08001f04f870003e0df08000f049e38000f82ccd3e04000f850007829f180009cc3e14000f89e470000f12f850003e37324f99,
    0x7c08001f020007c2be10000f880003e64000f857c43e04000f810003e09f060007c13e14000f990003e0a732f810003e0df080007c40003c12f8c0003e0df10f810003e11f060007cc0001f04f839cc0001f1278a000666a722f880007825f32f98,
    0x1f020007c080027300007c40001f300007c0be227300007c08001f0a0007c28001f320007c3be15f020003c60001f100007c60000f16f887c08001f0a0007c60001f0478c7c28001f133940003e0df10f850007825f30f8c,
    0xf810003e04000f847c38001f04f870003e64000f829ccbe04000f810003e14000f850003e64000f847c2be04000f830003e0c000f8cf858001f0ef887c18001f060007cc0001f04f839cc0001f13f100003e21f06f850007826720f98,
    0x3e04000f810004e60000f827c38001f300007c14e65f020007c08001f0a0007c28001f320007c14e65f020007c1be1c0013910006644000f887c0ce44000f850007828000f829cc3e1400078a0003e10f14f850004e41f33e0a,
    0xf810003e040013980003e0df0a0007cc0001f0b3987c08001f020007c23e08000f867c10001f320007c13e067320007c38001f0e0007c678240007897c3be04000f870003e60000f839cc3e1c00078a7c48000f12f857c38002720f99,
    0x3e04000f810004e60000f880003e60000f837c43e04000f810003e10f180007c13e1c000f990003e12732f810003e08f160007c40003c12f8c0001e2df10f810003e14001c930004e4df0a0003c98001f10f850007825f31c93,
    0x3e04000f810003e0a72c0007c1be20000f990003e0a732f810003e04000f829cc0001f04f870003e64000f839ccbe0400078c0003e09f100007c60001f0ef813c60001f0a0007c60001f0478c7c28000f15e0f0003e09f0cf850007c2df32f8c,
    0x3e04000f810003e14000f850007829f180007c23e15f020007c08001f06f820003e0df040007cc8001f04f819cc8001f0e0007c38003c133900003e09f0ef810003e14001e0a7c60001f04f877c2800391c7930003e0df0ef850007c2df18f99,
    0x3e04000f810003e08f1a0007c400033220007c34e45f020007c08001f0478d0003e20000f990001e25f10f810003e14000f850003e30000f857c09e30000f850003e30000f873c63e14000f910003e11f10f850007827322f8c,
    0x1f020007c0800272c0007c43e10001f160003e2272cf810003e04000f870003e1c00079a0003e0b334f810003e14000f850003e30000f857c09e30000f850003e30000f839cb3e1c000f9a0003e15f0f99a0001e3be2cf8c,
    0x7c08001f020007c23e0c00078e0001e38000f833c73e04000f810003e11f040007c23e08001f170001e37336f810003e0df040007c1be08001f170003e0a72ef810003e09f06000f04ce6c000f86cce4e65f06000f870001f0e000f057824f1df17,
    0xf810003e04000f850003e14000f8c0003e0df0278c0003e04000f829cc8001f04f880007c580013969cbbe04000f837c10001f0e000f8b8001f04f817c38001f0a0007c60000f1278c7c28001f1ff0e0003e09f0af870007827e2df17,
    0xf817c28001f06f810004e60000f857c18001f300007c2be067300007c13e040013990003e09f0c0007cc8001f08f819cc8001f04f810003e1c001e09f8b8000f1af870003e09f0a0007cc0001f04f819cc8001f1d98a0003e09f0af870007825f32f98,
    0x3e05f0c0007c1be04000f837c08001f08f83000782be160009cb1e2df0c0007c13e04000f827c08001f08f820007827e160003c64e5df040007c13e04000f827c18003c13f170001e39f06f810003e0df04000f04e6480007899c93e040013897cd8001f0e000f049e68f1df17,
    0x4e6000078c0003e14000f850003e30000f813c63e140013970004e64000f827c30003e2e0007c34e5e7320007c38001f0e0007c60001f033977c38001f0a0007cc8001f02f877c280033127930003e09f0af870007825f30f8c,
    0x3e0df020007c1be04000f850003e14000f8c0003e05f0a78c0004e5c000f827c08001f06f820007c5c000f829cc4e5c000f870003e1c001f170003e0672ef870003e14001e097cc8001f02f877c28003313f110003e19f0ef850007827e16f8c,
    0x7c0be10000f827c08001f04f810003e09f08000f8b00033373960003e09f020007c13e04000f827c20003e16000ccd1e2c000f830003e0c000f990006671f0c0007c18001f320007c13e06732000e449e700013927c30003e2df0b,
    0x3e140013980003e09f020007c28001f300007c0ce61f0a0007c13e0400078d0003e14000f8d0003e05f08f850003e0c000f830007828000f873c53e0c000f830003e340013973c6be0c000f8a0003e09f0af870007827c14f8d,
    0xf817c20001f0a0007c1be04000f850003e35f180007c21e31f0a0007c13e04000f827c08001f08f820003e64000f827c0ce64000f870003e14001e0a7c60001f02f877c28001f0e000f04be30000f813c63e1c001e09f898001f06f877c28003c2af99,
    0x7c0be100013980003e0df020007c23e0c000f980003e0e72d3980004e64000f827c08001f08f820003e64000f847c0ce64000f827c08001f04f850003e60000f827c0ce64000f8700078273240003c5be1c000f8ae490000f14f870007827324f98,
    0x4e60000f857c08001f060007c18003c140003c59e29f060009cc8001f04f810003e09f0a0007cc0001f04f819cc800272e0007c13e14001f170003e067333970003e0c001f170001e35f0e0007c50001f06f870007c2fe2fe0a,
    0x27300007c28001f0399c0003e14001e0a0003e04f14f850004e64000f870003e1c000f980003e09f033990004e5c000f850007c5c000f819cbbe14000f870007c5c000f839cbbe1c000f8a0003e0df0ef850001e3fe2fe0a,
    0x4e60000f850003e04f180007c28001f300007c0ce61f0a0009cc8001f04f810003e08f140007cc0001f04f819cc8001f04f810003e14000f990003e04f18f850003e1c001e097c60001f06f817c38003c12f8a0003e09f0af870007825f32f98,
    0x3e0df020009cc8001f0e0007c38001f320007c2be067320007c23e04000f837c08001f06f850003e60000f817c1ce60000f820003e08000f990003e06732f820003e08001f0bf048001f10f877c10001f15e090003e0df04f870007825f32f98,
    0x7c1be04000f850003e04f160007c28003c15f0b0003e04f18f850003e09f020007c13e04000f827c30001f320007c14e64000f870003e14001e097c60001f02f877c28001f0e000f04fc2c000f86cce3e1c001e09f898001f073947c38000f1cf99,
    0xf837c08001f06f810001e30000f850003e30000f813c63e140013990003e09f020007c1be08000f990003e09f033990003e1c000f870003e64000f829ccbe1c000f870003e30000f813c63e1c000f8f7c50000f1ef850001e3fc14f8c,
    0x3e14000f837c08001f0e0007c28003c12f8c0003e05f0ef850003e0df020007c23e04000f85000724c000f849c9be14000f820003e08001f170004e5e7320007c10003e2e0003c4be0a72e000f898001f0b3937c10003926f99,
    0x1f06f810003e0df020007c28001f0a0007c60001f0278c7c280027320007c13e04000f837c10001f320007c43e0a7320007c38001f0e0007cc8001f113997c38001f0a0007c60001f0278c7c28002714f890003e09f0af870007829f32f8c,
    0xf840004e60000f870003e10000f980003e0a730f840001e300013960003e10000f8c0003e15f0cf840003e0c000f830003e3000199c7c19e30000f830007c58000f819cb3e1c000f9c0003e19f06f84000782a738f8c,
    0x9cb0001f06f810003e14000f850003e30000f863c5be14000f827c08001f04f810003e0df04000f8b000272399b9cb0001f04f810003e1c001e09f858001f0478b7c38001f0a0007c60001f0278c7c28003312f9a0003e0df0af870007c2fe2cf8c] = some [] := by
  decide +kernel

-- p = 59, a1 in [6, 6]: 65 bad tuples
theorem c59_3 : mainCheck 59 6 1
    [0x7c08001f067890003e1c000f870003e2fe120003c7be1df020007c1be10000f837c20001f100007c5fc24000f827c080027280007c13e10000f940003e0cf16f849ca0001f0e0007ca0002730f823c73e1c00198de470000f20f880007c27e3af94,
    0x7c08000f120007c13e14000f837c38003e120007c13e04000f823c80001f04f870003e20000f8be480001f04f810003e10000f840007c240013957c20001f080007c54e38000f869cbbe1000198de470001f08f880007c77c25f09,
    0x1f020003c4800333a0007c1be1c001f090003e09f020007c11e40000f827c38001f04f870003e2f9200007c13e04000f840003e10001f090004e55f080007c20003e3a0007c29e2df080009c67c40000f880003e2be3bf09,
    0x7c08001f0af840003e15f080007c40001f17f090003e09f020007c1e668000f870003e1c001f097c50001f047897c080027280003c800039200007c1ce50f200007c38001f280007c1be11f0e000f880001f0ef880003e29f29c90,
    0x7c08001f06f840003e0df080007c13e1c000f8bf848001f04f810003e09f0a0007c13e14000f839c90001f15f090003e0df020007c1be10000f867c28001f15f090001e2cf20f850003e19f0a0007c5be28000f829ca3e1df0a0009c63e48000f880007c77c39f09,
    0xf810003e0df080007c1be10000f880001e339200007c43e040007890003e09f0e0007c1be08001f090003e08f12f810003e0df040007c1be08001f090003e08f207890003e0df040007c53e2c0013969cc3e1000138cf880000f1ef880003e2be3bf09,
    0x3e04000f810003e14000f850003e2bc240009c93e11f0a0007c080027260009cc8003e260007c14e65f020007c13e0c000f827c20003e120007c13e04f120007c28003e260009ca4e4df0a000f8c8001f06f849cc8003333f09,
    0x1f020007c08001f04f850003e20001f090003e05f107890003e04000f827c28002724000f848001f0ef813c48001f06f870003e20000f8a7c58000f1678a7c08001f080007c53e2c000f837c2be10000f920003e0b334f840003e2bc25f09,
    0x7c08001f020007c20001f08000f84800272af840003e04000f850003e14001f090003e08f12f810004e50000f880003e50000f839ca3e04000f840003e50000f867c23e1400079b0003e09f0af840003e2b921f09,
    0x3e04000f810003e10000f840003e2b9200009cabe10000f810003e0df040007c1be08001f090003e09f027890003e0df040007c40001f14f8b0003e19f10f810003e10000f8a7c58001f053947c2000391d98d0003e0cf20f840004e39f17f09,
    0x1f020007c08001f06f840003e09f08000f848001f0e7897c08001f020007c28001f0a000f848001f047897c08000f140009c88001f140007c13e067220007c28001f140007c23e0cf140007c88001f053917c28003c23f09,
    0x1f020007c08001f08f850003e09f080007c57c4c000f859ccbe04000f810003e11f0a0009c90003c240007c14e49f020007c18001f060007c51e300013997c1be04000f830003e2cf180007c13e11f0af830003e480013977c1ce48001f09,
    0x3e04000f810003e0df0a0007c1be10000f8af090001f0b3997c08001f020007c23e08000f847c10001f1538d0003e13334f810003e0df040007c1be08001c907c58000f213937c08001f06f820001e31f160007c33e11f04000e476634000f869c93e08001f09,
    0x1f020007c08001f0a0007c28001f15e120003e11f0af810003e04000f837c10001f06f820007c24000f827c09e24000f827c38003334000e4d0001f113937c08001f0a0007c54e3400078e3c6be14000f9a0003e15f0999a0001e31f17f09,
    0x1f020007c08001f060007c18001f17f090001e38f1af817c38001f020007c24e540013910007844000f827c0ce440013940003e11f0a0007ca0001f08f853c83e04000f830003e28000f867c19e28000f910003e1a722f830003e2fe12f8a,
    0x7c08001f020007c23e0c000f880003e2fe120003c4be05f100007c08001f08f830004e44001e110003e09f033910003e14000f850001e33e120009cb1e25f0a0007c28001f140007c29e28000f910003e1df10f850007c27c22f8a,
    0x3e04000f810003e1c000f870003e2b9200007c23e1df020007c08001f08f850006668001c9a0003e22726f810003e08000f820007c24000f813c48001f040007c53e2c000f837c13e1c000f9a0003e23334f820003e2a71df09,
    0x1f020007c08001f06f850003e20001f1d0003e0f33af810003e04000f847c10001f0e000f8e8001f04f877c08001f04f850003e1c000f8af848001f10f810004e48001e120003e11f0d3920006648000f859cb8001f15397,
    0x3e04000f810003e08f120007c40001f15f090003e06728f880003e04000f823c48001f0e000f8e8001f03392cce8001f0678b0003e1c000f8a7c58001f06f817c38001f080007c5fc24000f853c5be10001c8c7c78001f10f840003e2be13f1d,
    0x1f020007c08001f080007c20003e3a0007c3be05f080007c08001f06f850003e19f0a000f8e8001f0799d7c08001f06f850003e19f0a0007c5be28000f82cce3e04000f840003e2be120009ca1e25f08000e467834000f880007845f15f1d,
    0x1f020007c080027280007c13e0c000f940003e0a728f810003e04000f857c20001f10000f84be28000f817c40001f04f830003e09f06000f84be280013917c33e0400199c0003e50000789cce4e50001e1c0003e0b338f88000663fc38f94,
    0x7c08001f020007c1be14000f880007c25f140007c0be20000f810003e10000f840007c2731e0007c1be11f020007c13e140013970004e5c000f82ccebe04000f840007c25f140007c19e29f080007cb8001f08f880007c27e27397,
    0x13940003e1c000f81cce8001f0e0007ca0001f033947c380027260007c13e04000f837c10003e260007c0ce527260007c13e04000f870007c4c000f817c3ce4c000f840007c2731e0007c0be10001e0c9c78001f04f840007c2731ef94,
    0xf817c30001f06f810003e11f020007c33e10000f940003e227280007c38001f04f810003e1c001f09e480001f027907c38001f04f810003e1c001f097c50000f147897c38001f06f820007c25f140007c21e29f020007cd8001f06f82ccd8003c36f94,
    0x3e0df020009ca0000f140007c23e0c000f8a0003e0e72678a0003e09f020007c13e04000f870007c2671c0007c0be09f0e0007c13e0400199b0003e50000f81ccdce50000f837c10001f140007c09e24f140007cd8001f0999b7c3800272ef8a,
    0x7c0be14000f837c08001f06f810003e1800138e7c50001f06f860003e09f020007c13e04000f827c28001f15f090001e24f14f850003e09f020007c13e0c00078cf848001f073987c13e04000f827c18001f15f090004e58f14f810003e33e220003c63e18000f8b,
    0x7c0be20000f860004e50000f860003e50000f847c1be18000f827c08001f04f810004e600019980003e09f033980003e09f020007c30001f160007c31e2c000f837c10001f280007c13e127280007cc0001f053987c30003330f8b,
    0xf837c08001f0cf810003e1c000f870003e2bc220007c26675f0e0003c58001f06f810004e60000f8b0003e067233980003e08000f820007c24000f853c4be08000f820007c24000f837c3be08000f980003e0df0ef820003e2b331f09,
    0x1f04f810003e18000f830003e0c000f8b0003e05f0cf830003e09f020003c50001f04f850003e28000f879cb9e28000f817c28001f0c0007c58000f16f860003e0c000f8a0003e06728000f888001f053917c18001f14f94,
    0x1f0c0007c23e04000f830003e0c000f8af088001f0af867c18001f04f810003e09f020007c30001f15f090003e04f12f860003e09f020009cc00033300007c13e167300007c18001f15f090001e41f02f830003e60000f827c2be0c000f8b,
    0x1f0c0007c3be04000f837c08001f0c0003c6784400078e9cbbe18000f857c08001f06f810003e18000f8b0003e18f160007c10001f04000f848001f0a7897c10001f04000f848000f207897c10001f19f110003e0df04f860001e33e12f8b,
    0x3e0df020007c1be04000f870003e1c00138e3c600027233927c38000f160007c1be04000f837c28001f160003c53e04f160007c10001f04000f848001f0c7897c10001f04000f848001f027897c38000f1af8c0001e31f0ef820003e29f17f09,
    0x3c5000272a0007c3be04000f827c28001f140007c0ce54f140003c580027280007c13e14000f8a0003e1cf1678a0003e11f020007c30001f160003c4be18000f830003e50000f889ca3e0c00078cf880001f0cf830003e2df28f8a,
    0x272a0003c58001f060007c18001f160007c1be18000f850003e05f100007c28001f140007c11e29f0a0007c0ce50000f850003e2800078a3c5be14000f830001e33e120007c13e05f060003c61e700013927c30001f2af8a,
    0x3e0df020009ca0001f06f810003e14000f940003e0cf16f850003e09f020007c40001f10000f84fc74000f84ccebe20000f827c08001f06f820003e50000f817c24e50000f880007c24f180007c33e11f10000e46e630000f837c23e14000f8a,
    0x3c48001f02f850003e20000f880007c24000f817c41e24000f817c2800333a0007c1be14001f090003e05f0e7890003e05f0e0007c1be14000f8a7c58001f027903c5be14000f880007c74000f819cb3e2333a000e467c34000f840003e2fe3bf09,
    0x3e05f0a0007c0be14000f880003e1000078c7ca0001f10f840003e09f020007c13e0400078d0007c2400078d3c48001f04f810003e0df0a0007c53e2c00078b9cc3e14000f880001e31f160007c1ce55f10000f868001f0678d7c2000271bf09,
    0x1f02f850003e05f0a0007c0be1c000f840003e2be120007c0be10000f827c080027280007c13e0c000f940003e15f06f819ca0000f160007c13e0c000f8b0003e08f1278b0003e0df0c0007c58001f0d3943c58003e1af8e0003e09f0ef840004e37e12f8b,
    0xf817c28001f02f850003e05f0e0007c1be14000f8af848001f02f883c5be14000f827c08001f04f810003e0df0a0003c67c240013959c9be14000f827c08001f04f870003e2fe120007c14e55f0a78f0003e19f0e0007c5663c000f817c43e0b33a000e464e3c000f840001e5b31ff09,
    0x1f080007c1be040013940003e10000f940003e1a728f840001e24000f827c08001f08000f848000f147897c20000f160007c1be08001f090003e04f1278b0003e0df040007c58001f0478b9ca0003918f8e0003e0df10f840003e29f17f09,
    0x3e05f0a0003c48001f06f810003e0df0a000f848001f02f883c48001f0af810003e0df020007c20000f18f940004e4df080007c10001f04000f848001f0c7897c10001f040007c5663c000f819ca3e08001c8cf868001f04f840003e2fc37f09,
    0x3e0df020003c48000f160007c1be14001f090003e04f1278b0003e10000f860003e1000138e0003e05f0c78e0003e08000f820007c24000f843c4be08000f820003e2c000f863c5be08000f8e0003e0df08f820003e29f17f09,
    0x272a0007c23e04000f870003e1c000f950003e15f0f3950003e11f020007c1be04000f837c20001f2a0007c1be2272a0007c10001f04000f848001f08f823c48001f040007c53e2c000f837c13e1c001e0c7c68001f0af877c10001f2bf09,
    0x7c20001f04f810003e1c000f840007c25f140007c13e1df080007c13e0400078b0003e10000f8b0003e20f16f840003e0c000f830003e50000f817c1ce50000f830003e2c000f817c3be0c00138de4d0001f0cf837c20001f14f94,
    0xf840004e5000078b0003e10000f8b0003e0cf16f840003e20000f857c08001f08000f84be28000f817c3be10000f817c18001f100007ca0001f02f889ca0001f04f850003e2c00078d7c29e2c000f9c0003e17338f840004e39f28f8b,
    0x1f06f810003e11f020007c38001f0e0009c73e28000f847c1be1c000f847c08001f06f810004e600019980003e0df093980003e08000f820007c24000f813c4be08000f820007c24000f837c3be08000f980003e13338f820003e2be13998,
    0xf827c08001f100007c0be0c000f880007870000f827c46670000f847c08001f02f830003e0f3360007ca0001f04f819ca0001f0a0007c28001f140007c0be21f0a0007c28001f140003c51e2df0a0007ce0001f08f88cce0001f14f94,
    0x4e50000f880003e05f060007c40001f280007c0be227280007c13e0400078b0003e0df040007c58001f0478b9ca0001f04f810003e20000f8af848001f0478a7c40001f06f820003e2c000f857c19e2c000f9c0003e0b338f880003e2bc38f8b,
    0x4e50000f847c08001f06f810003e15f060007ca0001f0d99b9ca0001f08f810001e2c000f867c18001f160007c19e2e7280007c10001f04000f848001f027897c10001f04000f848001f0278b7c10001f18f980003e15f0ef820003e29f29f09,
    0x3e0c000f819c880027280007c18001f140007c2be04f140007c13e04000f827c08001f060009c6fc24000f837c38001f04f810003e11f04000f84f844000f827c0ce44000f847c10001f280003c4ce5e728000cc67240000f837c38001f28f8a,
    0x7c18001f0e0007c23e04000f830001e31f140007c0be0df0e0007c23e04000f847c08001f060007c5be28000f857c0be0c000f820003e08000f8a7ca8001f10f877c10001f04000f848001f02f823c48003319f180003e0df0ef820003e2be27f09,
    0xf830003e1c000f847c08001f060007ca8001f02f839ca8001f08f810003e11f020007c18001f2a0007c0ce567300007c10001f040009c6be28000f887c3be08000f820007c24000f867c11e24001f180003e09f06f870003e29f2bf09,
    0x3e05f060007c0be0c000f850003e14000f8a0003e14f140007c38001f04f810003e1c00138df848001f053957c38001f04f810003e1c001f09f088001f067897c38001f0a0007c5fc24000f823c4be1400198cf888001f10f877c28003c24f8a,
    0xf140007c38001f08f810003e1c000f8a0003e10f14f870003e0df020007c23e04000f847c18001f140007c21e2cf140007c10001f04000f848001f06f877c10001f04000f848001f0af823c48003319f110003e0df0ef82000663df15f09,
    0x4e54000f837c08001f08f810003e1c000f950003e0df02f870003e0df020007c23e04000f847c18001f2a0003c59e3a72a0007c10001f04000f848001f027897c10001f04000f848001f0a7897c10003318f8e0003e0df04f870003e29f2bf09,
    0xf870003e0df020003c48001f0e000f848001f067897c38000f140007c0be10000f870003e28000f817c23e1c000f817c20001f08f830003e28000f849cc1e28000f820007c24000f867c10003318f8e0003e11f0ef820003e2df15f09,
    0x1f0ef810003e05f0e0007c30001f060007cabe2c000f867c18000f140007c0be14000f827c28001f140007c09e24f140007c0be14000f827c28001f140007c0ce50000f860003e2fe120009c91e25f0c000f86f230000f867c18001f14f94,
    0x3e0c000f847c08001f08f810003e0c0019990003e073393990003e11f020003c58001f060007c58001f0278b7c30001f040007c10003e120007c0be08f120007c10001f160007c09e2df040007cc8001f06f827c30003333f09,
    0x3e0c000f847c08001f08f810003e0c000f8af0900027287907c0be0c000f847c08000f160007c18001f160007c19e2df0c0007c10001f04000f848000f20f823c48001f040007c58001f0278b7c10001f18f920001e35f06f860003e29f17f09,
    0x7c18001f0399c0003e20000f830003e2c000f813c5be0c0013940003e067260007c18001f160007c09e2df060003c50001f04f860003e2800078d9c89e28000f850003e28000f887c28000f19c9b0003e09f06f850007c25f16f8a,
    0x4e50000f837c08001f08f810003e11f060007ca0001f033999ca0000f160007c23e04000f847c18001f160007c19e3cf160007c10001f04000f848001f0278b7c10001f04000f848001f0af823c48000f18f910003e11f06f820003e51f17f09,
    0x3e05f060007c1be04000f870003e1c000f8a9c70000f18f857c38000f160007c23e04000f847c18001f160007c1be18f160007c10001f04000f848001f0278b7c10001f04000f848001f027897c38000f19f0e0003e0df0ef820007c4fe12f8b,
    0x3e0df020003c58000f120007c1be1c001f090003e04f167890003e18000f817c20001f0c0003c63e28000f817c23e18000f817c20001f0c0007c58001f0678b7c30001f04000f848001f087897c1000391bf0e0003e0df0cf820003e29f17f09,
    0x3e14000f837c08001f0e0007c28000f18f8a0003e05f0ef850003e0df020007c1be04000f850003e2df140007c09e31f0a0007c10001f04000f848000f16f823c48001f04000f848001f027897c3800271bf0c0003e0df04f850001e31f2bf09,
    0x1f0e0007c1be040007890003e1c001f090003e04f12f870004e4c000f817c20001f0e000f898001f093939ca8001f02f840003e0df08000f898000f16f819c98001f04000f848001f027897c10001f19e170003e0df0ef820003e2fe12f95] = some [] := by
  decide +kernel

-- p = 59, a1 in [7, 9]: 71 bad tuples
theorem c59_4 : mainCheck 59 7 3
    [0x1f020007c08001f0c0007c30001f12f920003e11f02f860003e04000f827c18001f0e000e470001f0af817c380027220007c13e0c000f910003e08f1f3917c08001f0c0007c88001f053917c30003e1c0007c1be19f0e0007c4ce51f25c8e,
    0x7c08001f020007c30001f0c0007c4be680013967c3be18000f810003e09f080007c3800331bc8e0003e05f0ef880001e40000f827c20003e200007c0be20000f860007c40000f823c83e18001c9b0003e09f0ef860003e26729f10,
    0xf810003e04000f830003e0c001f100003e11f02f880003e0400199a0003e1c000f9a0006669f0e0007c28001f0a0009c5f238000f817c40001f06000f880001f04f857c18003317c930003e09f06f870007239f12f9a,
    0x3e04000f810003e14000f850004e31f220007c0be1df100007c08001f047890001e3c001e0f0001e2672cf810006668000f870003e68000f87ccd3e04000f850003e68000f827c2e668000f8f0003e15f0e78f0001e2b92de0f,
    0x7c300033340009c90001f0c0007c90001f0af869c90001f04f810004e44000f860003e44000f819c8be18000f827c08001f0e0007cd0003334f870003e09f060007c88001f073919c90003315c8b0003e09f0cf870004e53c30f9a,
    0x1f0c0007c38001f04f810003e18000f89f0c0001f06f877c30001f04f810003e09f020007c30001f1338c0003e07336f860003e05f060007c3800331a78a0004e4df06f870003e09f060007c88001f033929c8800391798a0003e11f0ef860001e2a728f91,
    0x1f0c0007c380027220007c30001f220007c1be1df0c000ccd0001f04f810003e18000f9a0003e17334f860003e09f020007c38001f340007c1be21f0e0009cc0001f220007c0ce62722000e4c0002730f860004e33c30f91,
    0x3e18000f827c080027220007c30001f220003c5ce45f0c0007c38001f04f810003e18000f9a0003e05f0ef860003e14000f850003e68000f827c3be14000f850004e300007893c63e14001e0c0003e0df0cf850004e2df2338c,
    0x7c38001f0c0007c13e04000f86000783df120007c1be19f0e0007c40001f100007c38001f340007c46668000f880003e1800078a7c48001f0278d7c40001f04f840003e48000f817c24e4800198af868001f04f867c38003c2ef92,
    0x9c900027220007c1be04000f827c30001f220007c34e4a7220007c13e04000f837c08001f04f860003e4800199d7c34e48000f817c40000f180009c60001f053913c60001f0a0003c53e24000f817c23e14000f8c0003e08f18f850006635f1338c,
    0x3e20000f827c08001f100007c13e18000f910003e19f033910003e09f020007c40001f04f860006635f120007c1ce65f100007c28001f0a0009c60001f0c78c7c28001f0a0003c53e24000f817c43e14000f8c0003e11f06f850003e26718f91,
    0xf827c080027220007c0be0c000f827c18001f220007c23e0e7220007c13e04000f870003e1c000f9a0003e08f2199a0003e14000f850004e30000f863c63e14000f850003e68000f81ccd3e14000f8c0003e10f18f850003e25f2338c,
    0xf880004e44000f880001e29f0c0007c88001f033927c40001f04f810003e20000f877c30001f240007c33e233340007c13e0400078c0004e30000f829c89e30000f850003e68000f817c43e14000f8c0003e1cf18f850004e31f24f91,
    0x27220007c1be04000f850003e1400138c0003e18f18f850003e09f020007c13e04000f837c10001f220007c33e0a722000ccd0001f06f820003e680007907c0e668000f850003e68000f817c2e668000f8c0003e0cf18f850001e29f1338c,
    0x1f02f860003e04f120007c0ce64000f850004e2df120007c0be19f0a0007c40001f100007c13e18001f100003e04f20f880003e10000f840007c40000f813c83e10000f840004e31f120007c13e21f080007cd8000f14f850003e27e33f10,
    0xf817c40001f02f840003e05f080007c28000f15f100001e41f0a0007c300027320007c30003e320007c0ce65f0c0003c48001f0c0007c48001f06f863c48001f04f840003e24000f837c24e64001f0acc98003336f850001e2be32f89,
    0x7c0be18000f817c20001f02f840003e09f0c0009c5be24000f81ccd9e29f100007c13e04000f827c08001f04f860001e28f26000cce1e29f0c0007c1be04000f837c20002716f890003e067253957c20001f06f840003e2791c0007c16669f080007c5f238000f850003e49f13995,
    0x1f02f860001e40000f827c08000f140003c500027327903c50001f04f810003e09f020007c280027167930003e05f0cf850003e1c000f870007c40000f823c83e1c000f870003e68000f81ccd3e1c001f0a0003e09f06f850004e30f14f9a,
    0x7c0be18000f880003e2000078a0001e28000f817c11e29f100007c13e04000f827c08001f04f860004e2cf260007c14e64f20f860003e20000f847c30001f340007c0e669f100007c23e1c000f9a0003e05f1199a0007c28000f850003e24f14f9a,
    0x3e0df020007c1be04000f837c08001f0a0007c4fc64000f877c0be14000f860003e09f020007c30003e200007c11e41f0c0007c40001f0c000f880001f02f877c40001f06f820004e31f240007c0ce49f10000f850000f14f850004e2fe3278a,
    0x1f02f880003e05f100007c20001f080007c90001f0d3997c20001f04f810003e0df020007c28001f13c8e0001e25f0a0007c38001f0e0007cd0001f0399a7c38001f080007c90001f073927c20001f15e0e0003e0df0ef850003e25f24f9a,
    0x1f02f840003e0df020007c1be04000f850001e2b91c0007c1be21f0a0007c13e040007890003e11f040007c48000f2078d3c480033340007c1be08000f9a0003e21f0399a0003e0df040007c48001f02789ccd0000f17c8d0003e1e726f850001e29f12f9a,
    0x3e140013990003e1c000f850007c64000f817c3be14000f867c080033340007c28001f340007c2be073340007c10001f040007c48001f067897c10001f040007c48001f1199a7c10001f15f180003e0df0ef820006635f13f19,
    0xf840003e20000f827c08001f08000f880001f027907c20001f100007c2be04000f840003e267180007c0be21f080007c0be0c000f827c28003e200003c69e41f100007c38001f34000ccd3e1c00198a7c60000f1cf870006677e20f9a,
    0xf840003e200013920003e10000f920003e11f100007c33e04000f870003e10000f899c60001f04f877c20001f0a0007c280027380007c13e15f100007c28001f240007c0be173340007ce0001f0b99c7c20001f24f9a,
    0x7c13e04000f880003e0c000f830007c40000f817c43e0c000f847c08001f04f810003e1c000f9a0006669f0e0007c28001f0a000e474e2c000f817c2be20000f830007c40000f817c2be0c001c8af858002726f87000785fe20f9a,
    0xf870003e1c000f817c28001f0478b00078373160009c91e39f0e0007c38001f04f810001e267260003c4f23000199a7c1be21f0e0009cb0001f04f850007c58000f833c73e1c000f827c28003e2c0007c0be1672c0009c4f22c000f86000662fe3bf16,
    0x1f0c0003c70001f06f810003e18001f0e0003e05f0af863c70001f04f810004e5c000f860003e5c000f857c13e18000f827c08001f04f830007c38000f870003e09f060007cb8001f053929cb8002713c910003e0a724f860001e25f2ff0e,
    0x1f0e0007c38001f04f810003e09f0a0003c4be3c000f853c7be1c000f870003e09f020007c21e2c001f0e0003e04f1cf870003e0c000f830007c38000f813c73e0c000f830001e273160007c13e15f06000cc5722c000f860001e27c2bf0e,
    0x3e1c000f827c08001f02f880003e08f1a0003c4f834000f847c0be1c00078e0003e05f100009ca0003e1c0007c09e41f0e0007c0be20000f860007c38000f813c7be18000f830001e25f1e0007c2be11f060007ca0001f0cf83000662fe1dc94,
    0x1f0e0007c38001f060007c18003317c940003e1672ef830003e1c000f880003e15f040003c4f230000f817c43e1c000f880003e0a728000f870001f0e78e0003e0c000f8fe460001f02f830004e27c180007c30003c39f0e,
    0x7c0be14000f870003e1c000f827c28001f2e0007c0ce5df0e0007c13e040013960003e18001f160003e0672cf860003e0c000f830003e5c001399ccebe0c000f830007c58000f827c3be0c001989e450001f06f860001e25f2ff16,
    0x7c1be04000f847c08001f02f830003e11f060009c57c38000f883c73e0c000f827c08001f04f810003e09f060007cb8000f153970003e09f020007c23e08000789f870000f1cf867c08001f06f820001e27e1c0007c38003915c900003e11f047907c18003c1af97,
    0x7c0be14000f817c28001f100007c14e50000789e4a0002722f880003e1c000f870003e0df0a0007c7800272d99d0003e1c000f837c28001f1e0007c13e15f0e0007c20000f13f160003e21f08000f04be5000078c7c20003e2df1d,
    0x3e10000f837c08001f06f810003e100007893cc0001f02f837c20001f0ef810003e19f020007c20000f13e0d0001e39f02f840003e14000f850001e25f2e0007c0e675f0a0007c28002714f970001e2df0ef850003e25f1a0007c13e11f0a000cc59e24f30f97,
    0xf837c08001f08f810003e05f060007c23e0c0007897cb8001f100007c23e04000f817c18001f0cf830001e25f1e0007c23e1cf1e0007c09e280007897c20000f13e0d0003e0a72d99d0003e1400198b9c50002724f850003e267140007c1ce65f0a0003c4e66bc1af8f,
    0xf880003e0df020007c1be040007897c28000f13e0d0003e0cf1af880003e100013970003e10000f970003e11f100007c10001f040007c78001f0678f7c10001f040007c78001f0278f9cb800271338d0003e13338f820001e25f1ef97,
    0x7c38001f0e0007c30001f0c0003c4f250000f813c6be19f0e0007c38001f100007c23e140007893c80001f02f877c40001f100007c13e1400138acc58001f0af887c38001f0c0003c4e62c000f817c33e20001e099c58001f060009c57231f2f98b,
    0x3e18000f813c78001f02f870003e0c000789cc58001f02f830003e05f0e0007c0be1c000f860001e27e1c0007c13e05f0c0007c28001f0a0003c4be3c000f857c40001f0a000f06e62c000f857c40001f13e0b0003e09f0af830003e3f32598b,
    0x3e14000f837c08001f0e0007c28003919f0e0003e11f0af870001e3c000f837c08001f0a0007c78001f073963c78001f040007c10001f1e0003c4be08f1e0007c10003317f0e0003e0df04f870003e2b9120007c1be09f0a0009c51e27918f8f,
    0xf827c38001f04f870003e14000f85000722f3140009ca1e3df0a0007c1be1c000f817c38001f0678b0004e279160007c300027260007c0be0c001f130001e3333b3930003e14001f130003e22726f8500066279140007c0be10f14f850004e2672df13,
    0x1f0599b0003e1c000f870001e2c001c8b0003e10f16f870003e067260007c13e14000f827c28002713f130003e18000f870003e05f060009c4f830000f84ccd3e1c0013960004e58000f829cb3e1c001f0b0003e05f0878b0004e2672dc8b,
    0x3e09f0e0007c0ce4c000f827c28001f04f85000662b9160003c74e4cf160007c13e1c000f827c28001f04f850007c379160009cbce6272a0007c18001f06000f060001f10f833c60001f060009c4ce5800078f7c3be0c000f8c0003e11f0678c000662a713e0c,
    0x1f04f870003e067260007c0be1c000f833c58002713c8b0003e18000f817c38001f0a0007c28001f360003c53e173360007c0be0c00078c0007830000f819c89e30000f850004e58000f81ccdbe14000f8c0003e0a72cf850006629f37396,
    0x1f08f870003e067260007c1be14000f837c28003315f130003e18000f81ccd0001f04f850001e2c001c8b0003e14f1a78b0003e05f060007c0be0c001e0c9c48001f10f829cc1e240013960004e58000f827c1ce58001f0b0003e15f0678b0004e2672dc8b,
    0x3e15f0e0007c1be1c000f837c28001f06f850004e279160007c30001f04f870003e09f080007c13e10001f0de458001f093919ca80027260007c0be0c001f130004e5df073930003e05f06000f898001f06f879c98003313f0b0004e55f073910004e2672df13,
    0x1f04f870003e09f0e0007c13e14000f827c28002713e120004e5a7313950003e11f0e0007c23e1c00078b000722c00078a7c39e2c000f830003e0c0013897c70000f1d3917c18001f060009c4be38000f873c73e0c001f0b0003e21f0678b0007831f29c8b,
    0xf847c38001f06f870003e0df0e0007c0ce4400198ae488001f0c0007c0e668000f827c28001f04f850004e27e1a0007c11e29f0b99a0003e05f060007c0be0c001389f868001f07394ccd0001f02f830004e2672c000cce1e35f0e000f858001f02f843c58003321c8b,
    0x3e18000f860003e10000f840004e27e1a0007c0be1df0c0007c30001f04f870004e44001c910003e06722f860004e5000078c0007830000f817c3666c000f840003e50000f847c44e50000f8c0003e04f18f880006643c18f94,
    0x1f0c0007c30001f02f830003e05f06000cc5722c000f887c23e18000f860003e11f040009c90003c240007c23e05f0d3920003e05f060007c0be0c0013897c70001f073987c30001f02f820004e25f360007c38001f240009cace5e7240009c4fc35f37e12,
    0x3e18000f860003e05f060009c880039220007c09e29f0c0007c30001f0e0007c0be0c0013897c70001f06f827c380033360007c23e08000f9b0004e4f336f860003e05f040007cd8001f0999b7c38003e220009cc3e0e7220009c4f833e35c91,
    0x1f0c0007c30001f0e0007c0be0c00198a7c70001f06f867c38001f0c0007c0be0c00139800072600013987c30001f040007c100039173890001e25f04f860003e080013897c70001f02f827c38001f300007c1ce45f04000cc54e27e35c98,
    0x3e1c000f819c98001f0e0007c0ce5c00198a7ca0001f1199a7c38001f033920003e1c000f819c90003315f0d0003e06724f870003e04f120003c60003c180007c30001f06000cc54e24000f817c3be0c000f8c0003e04f18f830004e27e35e0c,
    0x3e1c000f860003e0c000f83000662bc180007c1be18000f857c10001f0e0009cb800332e0009ca4e5df0e0009c98001f0278c0007c4c000f817c13e18000f830007c4c000f817c3be0c001f170003e0a722f830007833923997,
    0xf819c98000f16f870003e0c000f83000784a7120009cbce4df060007c13e1c000f817c38001f02f820006629f1c0007c1666a72678e0003e09f0e0007c0ce4800198a7c70001f0a78f7c43e1c000f830004e25f1c0003c73e1df060007c60001f0678c0006629f1de0c,
    0x1f06f870001e35f0e0009c98001f02f830007c4c0013967c1ce4c000f887c38001f02f870001e30001e0c0003e18000f820003e0800198accb8000f1c78b9cbbe08000f820007c4c000f839c9be08000f8c0004e61f0478c0001e57e27e0c,
    0x3e18000f860003e14000f850007830000f837c33e14000f86000666c000f837c10001f360003c5666df0c0007c38001f06f820004e25f1c0007c19e41f0e0007c28001f36000ccdbe1c000f8c0001e25f0a78c0004e25f37e0c,
    0x7c0be10000f860003e11f060009ca8000f2a0007c1be18000f850003e20000f850007c34000f813c6be20000f817c18001f0a000e45e628000f827c2be18000f880007c34000f873c6be20001f150003e05f10f850006640f2bf0d,
    0x3e20000f82cce8001f02f860003e100013897cd8001f10f840001e340013940003e20001f0d0003e0cf1af880003e1c000f817c18003e1a0003c6be1c000f813c80001f280003c73e1c000f89f080001f10f840004e27e35f0d,
    0xf837c30001f0e0007c38001f080009c4be500007897c3be1000078d0003e05f0c0007c40003e1a0003c83e20000f870003e05f0a000f868001f0278d7c38001f02f850007c68000f827c3e668000f893c90001f10f84000662be35f0d,
    0x1f080007c1be1c000f817c30001f08000cc53e6c000f847c40001f0cf820003e0df040007c200039173890001e26728f840006668000f817c10003e1a000ccd1e34000f817c10003e340007c1ce53334000e45be240013987c40003e35f0d,
    0xf827c18000f1a0007c0be0c000f880007c340007907c40001f04f86000666c000f817c18001f360007c1be1f3360007c0be18000f817c20003e1a0007c26668f1a0007c28001f360003c53e14000f899c50001f10f850006643315f0d,
    0x3e0df0e0007c1be1c00199a0003e0df0a000f86800272878d0003e10000f860003e10001990cc50001f08f880003e08000f82000722e7120007c1be11f040007c10003e340007c1e669f040009c53e24000f827c40003e35f0d,
    0xf840003e05f060007c0be0c000f840006629f1c0003c53e19f10f84000666c000f867c10001f080007cd8001f0a7907c20001f02f830003e05f040007cd8001f04f86ccd8001f02f820004e25f1c0007c38002713c920001e40f18f840003e3b930f9b,
    0x3e05f08000ccd0001f0278a0003e08f14000f8d0001f0e0007c30001f0c0007c0be100013897c70001f10f847c30001f0c0007c0be10001f1a0003e07334f860003e0c001e0ccc5000272ef8300066279140007c21e3df060009c49e55f29f1a,
    0x1f02f840003e18000f830003e0c00198a7c70001f0999a7c18001f08f820003e073360007c0be08001c8b7cd8001f0e0007c30001f02f82000722e7120007c46669f0c0007c18002712f8e0003e21f0cf83000722b3120007c24e65f06000cc54e24f39f13,
    0x1f02f840003e18000f830003e0c001f0d3ca8000f1678f7c18001f08f820003e073360007c0be08001c8b7cd8001f0e0007c30002724000f090001f04f869c90001f06000cc54e24000f817c33e0c001f120003e12724f830007c36713e12,
    0x7c0be0c000f847c28001f02f830003e05f08000e45e628000f833c73e14000f847c10001f02f830003e05f040009c4be38000f87000666c000f817c10001f360007c34e4b3360007c0be08000f9b0001e29f0d99b00066279220007c09e30f14f820007247e34f9b,
    0x7c0be0c00199a0001e38000f817c20001f1c0007c1e668f1c0007c23e08000f817c18001f02f820004e25f360007c3666df060007c2be08000f817c10003e340003c64e4b3340007c0be08000f8e0003e0672678e000722be240007c0be1672af820004e77e34f8e,
    0x1f02f830003e067240007c0be0c000f817c18002712f9b0003e1c000f840003e18000f840003e38000f887c33e10000f820003e08001389cc80001f0af847c10001f040007c70001f10f827c30003313c8a0003e21f08f82000722f314f8e,
    0x7c38001f0478f0003e04f1a0007c0be10001f1a0001e35f0e0007c09e2c0013940003e05f080007ca0000f1af870003e18000f843c78003c19c8b0003e09f0c0007c18001f280007c33e0c001989f858000f12f830004e5b916f94] = some [] := by
  decide +kernel

-- p = 59, a1 in [10, 13]: 89 bad tuples
theorem c59_5 : mainCheck 59 10 4
    [0x1f0c0007c30001f02f840003e05f08000cc4fc2c001395ccdbe18000f860003e0733a0003c500039140003c61e29f0c0009c90001f02f840003e4800199b9c93e18000f817c20001f240007c3be0733b3920007c28000f850004e51f25c8a,
    0x7c30001f0c0007c0be10000f817c20003313c8a0006677336f860003e18000f817c38001f033930007c2f9140009ca4e55f0c0007c0be1c000f837c20003312f8c0004e55f08f860003e0df08000cc4be30000f837c0ce5df0e0009c6f238000f850001e4f914f8c,
    0x1f0c0007c3000333a0007c0be20001f1d0004e62722f860003e18000f817c38001f0a000f85f228000f827c33e14000f827c3800272a000cca8001f0ef847c30001f06f840007c740013999c9e674001f150003e09f0ef850004e39f31995,
    0x1f0a0007c30001f02f830003e14001c8a0003e11f0cf850003e18000f813c78001f0a000f858001f0278b7c28001f02f830003e05f06000f858001f04f817c30001f02f870003e60000f819c8ce60001f0a0003e04f14f85000662732af98,
    0xf850003e18000f847c18001f0a0007c6722800078c7c30001f033960004e60000f850003e600013963c53e14000f817c18001f02f830007c2c00078b7c30001f0478f0003e60000f829ca4e6000138df850001f0678a7c28003c2df0b,
    0x3e18000f860003e05f0e0007c28001f19c8a0003e0df0cf850003e180013980003e04f14000f858001f113980003e0df040007c1be08001f0b0003e04f16f860003e0df040007cc0001f02f829cc0003913f0a0003e09f0ef850003e3331ff0b,
    0x3e18000f860004e44000f837c20003e220007c0ce45f0c0007c30001f04f870004e540019950003e1df08f860001e30000f850003e30000f867c28001f02f870003e30000f823c64e44001f150003e11f06f85000662732af8c,
    0x3e11f0a0007c0ce44000f830003e0c001c8af888001f0c0007c13e14000f813c4800272c000f0b0000f14f859cb0001f033910003e09f0a000f858001f02f843c58001f060003c6e624000f817c44e65f060007cb0001f0b3967c1800271df0b,
    0x7c30001f0a0007c18001f06000e457c44000f837c30001f033960003e067220007c14e58000f8cf888000f18f860004e60000f850003e60000f889cb3e14000f830003e60000f813c73e09f06000e477c40000f817c2be0c001f0b,
    0xf860003e14000f817c18001f0a000e453e30000f847c2be18000f819cb0001f02f830003e05f06000f858000f16f860003e11f040007c28003312f8c0001e29f04f850003e05f04000cc4be30000f883c73e0c001f0af8a8001f02f837c28003c39f0b,
    0x7c30001f0ef850003e05f060007c0be0c001f0b0001e2df0c0007c2be100013910003e05f06000f888001f02f847c30001f040007c1000331398f0003e11f0f3987c10001f04000f888003334f819ccce44001c89f078001f0af837c10003c2df0b,
    0x7c0be10000f817c18001f02f830003e05f060007c67228000f887c0be1df060007c0be14000f847c10001f08f82000662731e0007c43e1333a0007c0be0c000f817c2800391598f0003e0cf1ef850003e05f04000f85fc44000f813c61e2df060007c7be28000f83cce3e14000f98,
    0x3e05f080007c28000f180007c28001f180007c0be14f180007c09e3c000f837c10001f06f820003e60000f849cc0001f06f820003e1400078df858001f0cf827c28001f02f820003e30000f867c11e30001e097c78001f0e78f7c28001f18f98,
    0x7c33e1c000f850003e0c000f830001e4f9140007c33e15f060007c09e3c000f829c88001f02f87000722b31e0007c34e59f0e78f0001e2c000f850007c2c000f813c5be14000f830007c2c000f813c71e2df06000f04be28000f827c1be14000f98,
    0xf817c18001f08f860003e1c000f870007229f240007c1be15f0e0007c0be14000f817c18001f02f850003e60000f869cc0001f040007c10003e179890001e25f0af820003e08001f0bcc48001f02f877c10001f15e090003e0df04f870006627e22f98,
    0x7c23e0c000f847c30001f02f830003e140007930004e4df0a0007c09e3c00078b0003e0df04000f858001f113980003e11f040007c23e08001c8acc78001f08f82ccd1e3c000f817c18003e160007c13e20f16000f898002726f850001e34f26f98,
    0x1f0a0007c1be18000f870003e1400138e7c60001f06f857c380027300007c0be18000f850003e60000f819cc3e14000f820003e08000f980003e12730f820003e08001f0bcc48000f12f877c10003c12f990003e0df0ef82000722b312f98,
    0x9cb8001f02f850003e05f0e0007c13e10001f170003e14f1b3970004e48000f817c38001f04f840003e48000f819cbce48000f860001e240019890001e31f0c0007c18001f180007c33e0c001f090003e09f08f83000722be2f989,
    0xf817c28001f0c0007c18001f06000e456624000f817c33e0c000f840003e05f0e0007c20003e2e0009c94e5c000f860003e10001f0bcc48001f02f847c30001f06000e457c44000f829c8be0c001f09ccc8001f02f837c20003313f17,
    0x3e0df0c0007c1be1800078c0003e14000f8c0003e0cf18f850004e48000f837c100033360007c90001f04789ccd8001f0e0007c38001f240007c0ce5df0e0007c38001f180007c0be1cf18000f8d8003336f850006625f19f17,
    0x1f080009c88001f033980003e10001f110004e59f08f880003e09f0c0007c0ce60000f84000662732a0007c3be19f080007c28001f0a000f888001f04f859c88001f0a0007c60001f02f853c60001f13e140003e0df0af88000722be22f8c,
    0x3e05f060009c88001f02f830003e05f06000f888000f14f849c88001f04f860003e1c000f870007c2cf1a0007c0be19f0e0007c28001f0a0007c60001f04f859c88001f0a0007c60001f0e78c7c28001f1b38a0003e05f0ef85000722be22f8c,
    0x1f100009c88001f02f830003e20001f110003e0a722f880003e09f0c0007c0be0c000f880006624f260007c09e2df100003c60001f02f870003e30000f823c64e44000f850003e30000f813c63e14000f89cc98001f10f850001e37e22f8c,
    0x4e44000f837c30001f0a0007c28001f180007c1be167220007c23e08000f837c10001f02f820007c44000f863c4ce44000f870003e1c00138ecc48001f113977c38001f0a0007c60001f02f873c60002714f890003e09f0af870006627e22f8c,
    0x4e44000f837c38001f0a0007c28003e220007c1be167220007c20001f0c0007c20003e220007c0be09f0c0007c30001f08000cc4e654000f817c13e18000f850003e30000f863c60001f1338a0003e05f10f850006627e22f8c,
    0x1f02f840003e18000f830003e0c000f8c0003e05f0ef830003e11f040007c14e44000f817c10001f300007c43e0a7300007c30001f02f820003e30000f847c13e18000f83000722b3120007c13e19f060007ce0000f1399c7c18003e16f98,
    0xf817c18001f0af860003e05f060007c0be0c000f980003e1a7300007c200027220007c20003e220007c0ce45f080007c10001f04000cc4be30000f857c23e08000f820007c44000f837c14e4400198af078001f0999c7c10001f18f98,
    0x9cc0001f033970003e04f1e0007c09e3c000f980003e14f173980003e18000f860003e20000f8c0003e22730f860003e18000f840003e30000f887c20001f04000cc4fc2c000f859c8be08001389f078001f08f820006625f30f8c,
    0x1f02f830003e11f0a0007c0be0c00199a0004e68000f857c266680013920004e5c000f817c10001f240007c0ce5e7240007c2be08000f817c10001f240009cb3e1a7240007c0be08001f170003e19f0b3970003e68000f870007c2fe3af92,
    0x7c38001f0c0007c30001f06000cc4be60000f877c180027220007c0be14000f870007228000f829c89e28000f860003e05f0a0007c60001f033917c30001f02f850003e30000f819cb3e18001f0a0003e08f14f830003e33e23c8a,
    0x3e18000f817c28001f0c0007c18003e220007c09e29f060007c0be08000f860003e05f0e000f888001f04f869c88001f08f820003e05f040007cc0001f08f829cc0001f02f820007c2c000f857c11e2c001c897c70001f02f857c18001f31f0b,
    0xf830003e04f140007c30001f06000f85f228000f869c8be0c000f870003e18000f830006627e2e0007c33e1df060007c28001f0a000f85f22800078d7c3be14000f850003e30000f863c60003c1399c0003e05f0ef850001e37914f8c,
    0x1f02f830003e05f060007c28001f0a0007c60001f0878c7c2800272e0007c23e08000f817c10003e2e0007c14e5272e0007c23e08000f870007c5c0013977c38001f0a0007c60000f12f853c60003e1af8a0003e09f0af870006625f19f17,
    0x7c0be0c0013970003e05f0c0007c38003e2e0009cbbe1c000f817c18001f02f85000666800139a0003e0df0d99a0003e08000f820007c5c000f839c94e5c000f820007c2f3120003c5ce61f04000f8d0003334f870006626735f17,
    0x3e21f0c0007c43e1800078c0003e14000f8c0001e38f18f850004e48000f837c10001f02f880003e48000f817c13e1a7240007c38001f0e0007c90001f04f879cb8001f0e0007c60001f02f873c60003313f0a0003e05f0ef850007229f25f17,
    0x3e14000f817c30001f0e0007c28001f180007c0be1cf180007c0be18000f817c30001f0a0007c60001f0678c7c28001f040007c100039159890001e28f1ef820003e08001f0bcc48000f12f877c10001f15c890003e05f04f850001e37e16f8c,
    0xf827c30001f04f860003e10000f840007c2b9120007c11e35f0cf840003e09f0c0007c13e18000f837c38001f17c8e0003e140013950003e06726000f8a8001f033999ca8001f08000f8a8003336f887c20003c13c8d0001e3df10f84000722791df15,
    0x1f04f860001e28000f817c18001f02f830007c280007899cc1e28000f827c30001f0cf840003e21f080007c5e64c000f850003e1c000f870007c28000f867c3ce54000f870007238000f823c73e1c001e0e0003e0cf1cf870003e2fe2bc8e,
    0xf817c20001f0c0007c30001f04f840007227e140007c1ce65f0c0007c0ce4c000f887c20001f10f840007c2b3260007c28001f0c0007c0be0c000f8bf850001f073957c30000f1c000e470001f0678e7c30003c1c0007c1ce44f1c000e44fc28f39c8e,
    0xf827c30001f04f860003e05f080007c0be10001c899c68001f06f827c33e20000f827c300033360007c1be10000f9b0006675f0d99b0003e21f0c0007c0be20001f0a0001e31f0c78a0003e05f080007cd8001f10f84ccd8003c12f8f0003e04f1878d7c20001f37f0a,
    0x7c13e1800078a000666c000f837c20003e140003c6e66cf140007c13e18000f837c20001f06f840003e2f91c0007c44e4df0c0007c0be1c000f817c38003e140007c34e58f140007c0be1c000f9b0003e19f0999b00078273180007c09e30f1ef870003e2df37f0a,
    0x1f06f860003e0df0c0007c1be18000f837c38001f17c8e0003e14000f837c10001f080007c20003e15e0f0003e19f04f840004e54001393000664c000f839cace4c000f840007c54000f829cabe10001f130001e3a726f84000722672f993,
    0xf827c30000f140007c40001f10000f850002730f880003e09f0c0009ca8001f06f840007c54000f827c24e5400078c7c30001f02f870007c28000f850003e20001f150001e31f08f88000663391a0007c3be11f10000e44be2fe2bf0a,
    0x7c0ce54000f850003e0cf1a0007c39e34001c89e4c8000f1ef850003e18000f840003e10001c89f8a8001f093957c30001f0c0007c1be08001f0a0001e29f0a0007c2000271bf150003e09f10000f04be64000f827c4000272ff0a,
    0x1f06f860003e140013950003e0df08000f8a8001f08f867c28001f04f860003e11f040009cc80039320007c13e073373990003e1c000f870001e33e140007c13e19f0a0007c38003e2a0007c13e1272a0007cc8001f0799d7c38003933f15,
    0xf850003e14000f870003e1c001f0a0003e14f140007c28001f0c0009cc0003e2a0009c8ce61f0a0007c30001f1078f0001e33c1e0003c83e11f0a0007c18003e2a0007c13e1df06000f8c0001f0ef830007227e2bf0a,
    0xf819ca8001f0c0007c18001f06000e44be58000f817c33e0c000f850003e05f0e0007c0be1c001f0a0001e29f0a0007c30001f053990007227326000ccd3e19f0a0007c18000f380007c0be19f06000e4e0001f0399c7c18003c29f0a,
    0x7c0be1c000f860003e0c000f830007c54000f847c33e0c000f850003e05f0e0007c0be1c001f0a0001e29f0a0007c30001f04f880007227c1e0003c4be19f0a0007c18003e2a0007c0ce55f06000f8c0001f0f3987c18003c1ff0a,
    0xf850003e14000f813c80001f0e78f0007c2800078f3c53e14000f850003e05f0e0009ca0003e140007c0ce51f0a0007c30001f0478f0003e2fc1e0003c63e18000f830007239f160007c33e0c000f940003e22728f83000664fc29f0a,
    0x3e067260007c0ce50000f830003e0c001c990003e0df0c0007c28001f02f880003e09f10000f850000f14f850003e09f100007c0be20001f0a0001e29f0a0007c18000f380009c93e18000f990003e0b338f830003e2cf39f0a,
    0x1f033950003e067280007c18001f060007c5f83c000f837c30001f0a0007c0be20000f827c40003e140003c53e14000f827c40001f02f880007c2800078a7c28001f06000f883e2c0013927c30003318f8f0003e20f1ef830001e47c1ff0a,
    0x1f0a0007c28001f02f860003e05f0e0007cd8001f0d99b7c28001f0a0007c1be08000f819cb8001f360007c0ce5df0a0007c1be08000f817c38003912f8b0003e0df04f850003e21f0e000f853e58000f817c39e41f0c000f84ce3c000f840007c29f16f9b,
    0x1f0278a0003e18000f830003e0c001f0ae448001f02f867c18001f0a0007c28001f0e0009c6fc280013943c6be14000f850003e05f08000f8a8001f10f849ca8001f060007c5fc28000f817c2be0c000f89f060000f18f877c18003c35f15,
    0x7c23e14000f847c28000f140007c38003e140007c0be11f0e0007c30001f0c0007c0be10000f960003e2272cf860003e18000f817c20001f2c0007c14e59f0c0007c18003e140003c53e0c0019897cd0001f0ef830003e2cf39f0a,
    0x1f0a0007c28001f100007c40001f15e090003e09f06f857c40001f0a000cce8001f02f870007c7400078e9c93e14000f817c38001f02f870003e29f1e0007c11e3df0a0007c40003e3a0009cb6675f100009c5fc24000f840003e29f1ff1d,
    0x1f0a0007c28001f100007c20003318f940003e0df0af840003e14000f877c10000f12000f04800272a7897c280027300007c0e66c001f180003e0e730f850003e20001f180003e05f0478f7c40003e120003c71e25f080007c56647e31e09,
    0x1f0a0007c28001f02f880003e10001e097c78001f10f857c20001f0a0009cc0001f02f830007c60000789cce3e14000f870003e1c001e097c50001f0cf877c28001f0e000f8c000272878a7c38003e12f8e0003e09f0ef840003e53337f18,
    0x1f0a0007c28001f02f870003e05f0e000f04fc6000078b9ca3e14000f850003e0df040007c0ce5c00198c7ca0000f1b3977c28000f1e0007c0be1c000f8f0003e09f02f853c78001f0cf870003e3c0013967c0be1cf1e000f84fc48000f840006633e3af8f,
    0x1f080007c28001f02f830003e1000198c7c50001f0ef847c28001f0a0007c43e08000f840001e2fc120007c33e11f0a0007c0be1c000f817c10001f15e090003e0df0ef850003e05f04000f8c0001f02f839cc0003e13f0d0003e1b336f840007825f1ff18,
    0x7c28001f0a0009cc0001f02f880007c60000f839cc3e14000f850003e0df100007c20003318f940003e05f0af840003e08000f820003e3c000f813c7be08000f820003e3c000f839ca3e08001c8cf848001f04f840001e43e30f8f,
    0x3e14000f850003e1c000f870007237924000cce3e1df0a0007c28001f0cf820003e1000078be490001f033947c20000f140003c70001f140007c41e38f140007c38001f140007c09e29f0e0007c70001f0ef840001e57c1cf8a,
    0x3e14000f850004e60000f817c38003e300007c1be1df0a0007c20000f140007c20001f140007c09e29f080007c10001f040003c5f824000f857c23e08000f820003e28000f829cc1e28000f8e0003e0cf1cf820001e2fe30f8a,
    0x7c0be10000f867c20001f02f83000666c00199b0003e08f12f83ccd8001f0cf840004e4c000f817c18003e260007c43e127260007c0be1c000f817c38003c1398c0003e04f1878f7c38001f06f870007c4c000f867c1ce4c001f1b0004e49f0f99b0007237337f13,
    0x7c20001f0a0007c28001f08000f8e8001f0799d7c200027320007c1be08000f840003e64000f887c24e64000f850003e05f040007cc8001f033997c28001f0e0007c57c4c00199a7c38003c18f890003e09f08f870006633e3af99,
    0xf850004e64000f850003e1c000f990003e0df0ef850003e04f1a0007c28001f02f840001e2f91a0007c09e35f0a0007c10001f04000f048001f073997c10001f040007c57c60000f837c3be08000f890003e05f0ef820003e2be3af99,
    0x1f02f830003e14000f850003e20000f8a0003e0df0ef850003e11f040007c0be1c000f817c10003e300007c24e60000f850003e2000078be468001f04f887c28001f02f820003e28000f823c53e14000f9c0003e11f0599c0007825f15f18,
    0x7c0be0c000f817c40001f0e0007c38003318f8a0003e0df0af870003e11f0a0007c0be14000f817c18003e300007c24e60000f820003e0800078bf048000f1ef887c10001f040007c57824000f837c13e1c001389f8d8001f0999c7c10003c13f18,
    0xf817c380027300009c98001f06000f898001f033937c18000f140007c0be1800199c0003e28000f817c36670000f850003e20000f8a0003e11f10f850003e20001f130003e21f0a0007ce0003338f830003e2be31f13,
    0x1f060007c380027320007c18001f320003c83e0df0e0009cc0001f033960003e0c001f180003e19f073980003e08000f820007c60000f857c13e1c000f820007824000f823c4ce64001c890003e1df067890001e43e31e09,
    0x3e0c000f870003e05f0a0007c18001f15c920003e15f0ef830003e05f0a0003c78001f060007c78001f073980003e08000f820003e29f320007c2be09f0e0007c10003c120007c21e24f1e000e448001f04f837c38001f1ff18,
    0x3e14000f870003e14000f870003e28000f817c3be140013980003e14000f847c18001f140007c09e29f0a0007c10001f04000f8c0001f06f827c38001f040007c78001f0a78f7c10003913f110003e0df0ef820003e29f1ff18,
    0xf850003e04f140007c28001f0e000cc63e28000f817c2be1c0013980003e14000f847c18003e300007c19e39f0a0007c10001f04000f8c0000f133987c10001f04000f04be640013937c2be0800078be44800272af870007825f33f18,
    0x3e1c0013980003e05f0a0007c38003e300003c5be15f0e0003c50001f02f850003e1c000f8a0003e0cf14f870003e05f0a0007c23e0c000f8a0003e0e73078a0003e0800078bf048001f0878f7c10003912f8e0003e05f0ef820007235f15f18,
    0x3e09f0e0007c0be1c000f860003e0c001e09f8c0001f0cf830003e14000f850003e05f0e0007c50001f0278a7c28001f0a0007c13e1c000f8a0003e067280007c30001f1e0007c0be19f0a000f86f230000f867c18001f14f94,
    0x3e0c000f817c280027320007c18001f320007c23e0df0c0003c78001f02f850003e0c000f8f0003e0df0c78f0003e08000f820007824000f843c49e3c000f820003e64000f817c14e64000f890003e08f12f860007825f33f18,
    0x1f0a0009cc8001f0a0007c38001f320007c0ce51f0e0007c19e3c000f850003e05f06000cc61e2c000f863c5be14000f820003e08000f990003e05f053990003e08001e09f8c0000f12f877c10000f13f0b0003e05f0ef820007c4fc1cf99,
    0x3e14000f843c50001f0e0007c38003318f8a0003e05f0ef850001e3c000f819cc0001f0278c0003e3c000f813c63e14000f820003e08000f8f0003e0cf1ef820003e08001e09f8c0001f06f877c10003317c890001e38f1af820007825f14f8f,
    0xf850003e14000f813c48001f0e000f04fc60000f817c3be14000f850004e64000f870007c4c000f819c9be1400078f0003e05f080007c78001f073933c78001f040007c78001f0678f7c10003c13f150003e05f0ef820007c4df1ef99,
    0x7c20001f080007c18001f06000e463e5c0013947c1be21f080007c20001f02f820003e05f04000f86800333478d0003e05f040007c0be08001f090003e19f087890003e0c00078af0b0001f033939cbbe0c00138a3cb000272d3997c18003e1bf09,
    0x7c20001f080007c28001f0e000e463e38000f837c2be10000f840003e05f040007c0be08001f090003e05f0878d0003e14000f817c10003e120007c13e15f080007c38003c340007c1e669f0a0003cd0001f06f827c38003e13f0d,
    0x7c20001f080007c0be0c000f880007c34000f847c40001f08000ccd8001f02f830007c6c000f827c0ce45f080007c11e28000f813c50003e1a0003c49e35f080007c0be0c001f1b0003e14001e0c9c50000f20f880007c24f15f0d,
    0x1f080007c200033360007c40003e360007c31e35f080007c20001f02f830003e20001f0df848001f02f887c20001f02f870003e05f0e0003c57c2400078e9c8be10000f837c38003e360007c28002715e0c0001e2cf18f880007847e1bf1b,
    0x3e10000f827c28001f0e0007c38000f14f8e0003e09f0ef840003e05f0a0007c11e24000f817c30002717f090003e05f0af840003e0c000f830001e7000078d7c33e0c000f830001e2be120007c0be1df060007ce000333b99c0007c27c2c79c,
    0x7c43e14000f817c18001f0e0007c38003e12f8e0003e19f0af870003e19f0a0007c09e3c000f817c40003e1338f0003e10000f817c10001f02f820007c25f1c0003c73e0df0a0007c38003e12f8e0003e08f1ef87000662bc1e0009cc3e09f0e000f84ce2fe24f8e,
    0xf887c28001f02f830003e1c000f870001e2be1a0007c33e15f0e0007c33e14000f813c78001f02f880007c2671e0007c2000272e0007c0be08000f970003e05f0678d9cb8001f0e0007cb8001f073977c38003315e0f0003e22728f870007868f14f97,
    0x1f02f870003e14000f850003e20001f120003e0e724f850003e073360007c0be1c000f867c38003e1338f0003e10000f850003e20000f970003e0e72ef850003e05f04000f890001f053979c90001f19e0f0003e1b338f880001e29f2ff12,
    0x1f02f870003e14000f850003e0df0e000f8d8001f0d99b7c28001f033970003e05f0e0007c33e1c001f09f890001f080007c28001f02f820007c6c000f839cbbe1400078f0004e3c000f827c29e3c001e0f0003e0672c78f0007233e3738f,
    0x3e0df0a0007c1be14000f817c38000f1ef870007c2671e0007c2e66df0e0007c40001f06f850003e20001f09e460001f0af867c40001f040007c10003e12f8e0003e0df04f880003e08001f097c70001f0e78f7c10003c1ef8c0004e65f04f880004e63320f8e,
    0xf840003e10000f823c50001f0e000f869e28000f817c23e1c000f840003e05f0a0007c0be1800138bf848001f0af867c20001f02f850003e05f0c000e467c24000f81ccd3e10000f830001e2be120003c6be0c001f0be450001f0ef830003e5cf39f09] = some [] := by
  decide +kernel

-- p = 59, a1 in [14, 29]: 24 bad tuples
theorem c59_6 : mainCheck 59 14 16
    [0x1f100007c40001f0e0007c38001f13c980001e39f10f870003e20000f813c78001f0278f0003e2731e0007c200027220007c0be08000f910001e4272af880003e1c000f910003e0a722f87000662bc1e0007c2be09f0e0003c94e2b930f91,
    0x1f080007c40001f02f830003e04f20000e45be34000f887c20001f100007c13e14000f827c28001f13e0c0003e21f080007c0be0c000f827c28001f13e0c0003e0df0af880003e1c00079a0004e55f0e000e4d0000f1cf870007c57c1879a,
    0x7c20001f100007c09e34000f819c90001f12f8d0003e21f080007c09e30000f870003e1c000f89f060001f02f877c20001f0a0007c280039380003c63e20000f850001e68000f82ccd3e14001c9a0003e0b338f850001e4b93879a,
    0xf817c38001f0b3910003e04f1e0007c2be1c000f89cc78001f033927c3e674000f880003e05f0e0007c0be18000f89f080001f0af837c40001f040007c10001f13e0c0003e09f100007c1000271598f0003e14f1ef820006639f180009cc3e1df04000e45ce2be3398f,
    0x3e10000f840003e14000f850007270000f847c40001f080003c68001f02f820003e340013987c40001f02f820003e05f04000e45be240007899cabe10000f850003e34000f81ccd3e14001c9a0003e0b334f850003e24f34f8d,
    0x3e10000f840003e0c000f830003e25f1a0007c13e21f060007c20001f0478d0003e1c00079a0004e55f0e0007c28001f0a0007c4e64c000f857c43e10000f830004e29f1a0007c43e15f060007cd0002726f870001e5b91679a,
    0x7c18001f02f840003e20000f830003e379380007c19e35f100009c88001f02f840003e0c000f910003e1f336f830003e05f080003c500027140007c24e44f140007c28001f12f8d0003e21f0a000f850001f06f850003e25f2338a,
    0xf817c18001f033970003e05f080007c38002715f150003e05f08f870001e34000f817c200033340007c68002728f853c68001f040007c10001f120007c41e25f040007c10001f120007c29e25f04000f8d0003334f870004e29f12f8d,
    0x7c18001f02f840003e20000f830003e25f1a0007c13e0df100009c88001f02f840003e0c000f910001e3df02f867c18001f02f840003e09f0c0007c88000f14f849c88001f0a0007c4ce28000f887c28003e1798a0001e29f0a000e45fc76736f91,
    0x7c40001f02f830003e05f080007c0be0c000f899c50000f20f880003e05f060007c0be10000f837c38001f12f8d0003e11f100007c0be1c000f837c38003917e0c0003e05f08f839c98001f0278c0003e267140007c21e30f1a000f056630000f850004e2b939e0c,
    0x3e05f060007c0be0c000f873c68001f0a0007c4be34000f839ccbe14000f840003e10000f817c18001f12f8d0003e20000f840003e05f06000e45f830000f837c0be19f080003c500027140007c11e29f08000f050001f02f850004e39f1b38a,
    0x7c40001f100007c0ce44000f850004e2bc180007c43e14000f880003e05f04000ccd80027360007c0e66df100007c38001f0e000e45be240007897c23e20000f870004e29f120003c4ce65f0e0007cd8003336f850003e27e2b39b,
    0x3e14000f817c20001f0e0007c28002715e0c0003e11f0af870003e05f080007c0be10000f850004e2bc180007c33e11f0a0007c10001f040007c48001f06f887c10001f040007c48001f02f877c10001f15f0c0003e05f04f850004e28f34f89,
    0xf840003e10000f827c40001f0e000f05e62800078e7c38001f08000cce0001f02f860003e70000f887c33e10000f817c30001f02f860004e25f18000ccd3e21f080007c18001f380007c33e0c001989e450001f0ef830006629f20f9c,
    0x1f080007c20001f060007c18002712f8c0003e05f06f840003e10000f880003e1c00138dcc50001f04f877c20001f100007c0ce4800138d7c60001f0cf887c20001f060007ce0001f02f85cce0003313c8a0004e59f0ef830004e27314f9c,
    0x3e1c000f857c400027300007c38001f300007c466727300007c20001f02f830003e1c00198a9c88001f0cf877c20001f040007c10003c1e0007c13e10000f820003e60000f85cce3e08000f8f0003e05f0ef820007259f31e0f,
    0x3e067300007c2be1c000f819cc0000f1e000f078001f033963c78001f100007c40001f0af860004e27c160007c1ce59f100007c40001f0af860006639f180007c20001f040009c4be30000f837c43e08000f8f0003e15f0ef820006629f19e0f,
    0x3e1c000f817c20001f02f840003e05f0c000cc4f22800078e7c38001f02f840003e05f080007c0be20001f0be45000272af870003e09f080007c43e14001989f858002726f887c20000f20f850006627e16000ccd4e4df08000e44f240000f830004e43915f0b,
    0x7c38001f02f840003e05f080007c18003312f9a0003e1df060007c0be10000f817c20000f14000e450000f1a78a7c3800272c0007c0be14001f160003e0672599c9cb0001f02f850007c58000f81ccd4e58001f0a0003e19f06000f85e626729c8a,
    0xf853c50001f02f840003e05f080007c18003e17c8a0003e10f1ef830003e05f040007c0be08000f813c50003915f120003e1c000f817c10001f02f860007c2f3120007c13e21f087890003e05f0c000f85e62400078d9ccce48001f0ae448001f02f830007256721989,
    0x3e0c000f817c200033340007c18001f340003c6e669f060007c0be08000f817c10001f06000cc4fc48000f889c93e0c000f817c10001f02f820001e33e240007c0be1672af820003e05f040007cd000272cf82ccd0003913f0a0001e38f20f830001e5f914f9a,
    0x1f0e0007c38001f0c0007c30003915f120001e35f0ef860003e1c000f827c20000f12f850006627e240003c4e669f0e0003c58001f02f850007c2c00078b7c23e1c000f860007c2c0007897c11e2df0c0007c53e50000f830006635f35f0b,
    0x1f0c0007c13e1000078b0003e0c001f0b0003e04f16f830004e48000f827c20001f0c000f890001f0478fccd3e18000f850003e14001f120003e1df053927c40001f0a000f858000f1478b7c28001f12f980003e09f0af83000722be25f0b,
    0x3e14000f817c20001f0e0007c2800391478c0003e05f0af870001e3c00199a0003e14000f8f0003e0df0a78f0003e08000f820003e3c000f833c7be08000f820003e6800199a7c38001f15c890003e05f04f850006627e16f9a] = some [] := by
  decide +kernel

theorem sorted59 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 59 / 2 → Q 59 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 29 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c59_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 :=
  solve_of_sorted 59 (by norm_num) (by norm_num) sorted59

-- p = 89, a1 in [1, 2]: 6 bad tuples
theorem c89_0 : mainCheck 89 1 2
    [0x3e0c000f840003e15f0c0007c51e50001391cca0000f2e7947c18001f08000cd58001f0f39c0007cac0019ab7c18001f0cf850003e1cf200009c6ce4000078f9cfbe10000f873ca0003e560007c3be18f219ab00066373200007c39e5df107940004e36721f2b,
    0x3e04000f810003e173500007c3ce6c00138de4d8000f1b3a07c18001f020007c53e14000f897c5000271bf280003e05f193a07c18001f0c0007c4000271de210003e05f0c0007c4000271bf280001e51f12f860006637e360007c4ce6df100009c84e3a71bc9b,
    0x7c10001f06f840003e0df080007c3ce940013909c68001f0b3a37c10001f06f8400066ac000f877c50003e56000cd63e08000f8b0003e2c001391f1100027453a57c58001f16000f958001f10f8bcd58003c1bf100001e48f20f8b0007883e59f2b,
    0x3e10000f827c08001f080007c4800271d38d0003e09f0cf840003e28000f840003e2400138eccb0001f06f867c20001f039a70003e28001e250003e09f119aa0003e20f2c0009c8ce34000f827c0be10001f250003e2a74af890004e37e4ff2a,
    0x7c380033520007c0be14000f870007ca40013a07c0be1c000f817c200033500007c38003e500007c0be1f3500007c30001f16f890007ca4000f817c30001f12f8c0007ca0000f817c30003c1af9f0003e2a73ef870004e37e57f29,
    0x3e05f080007c0be10000f8c0003e3000138d9c78001f10f847c60001f02f8400066a0000f879ce8003e500007c0e6a73500007c0be14000f889ce800271bc9d0001e34f2a7967c20001f12000f940003350f890003e379240007c43e1df120009c6ce3be53f28] = some [] := by
  decide +kernel

-- p = 89, a1 in [3, 5]: 15 bad tuples
theorem c89_1 : mainCheck 89 3 3
    [0x1f020007c18001f0cf840003e1df0c000cc77254000f827c08001f060007c2be28000f883cc8003321e190003e09f020007c2be10000f863cc800331dc950003e31f14f830004e880007a20003e11f0d3a20007c500013a23ca0001f3dc94,
    0x3e04000f830003e15f080003ca00039280007c1be04000f857c58001f093a30003e1df16000cc6f860000f820004e68000f867c48003e340007c4be0c0013a50007c68000f849d2ce68001f1400066a274a7940007247e35c94,
    0x1f020007c18001f0af840003e15f18000cc7724c0007993c9be04000f830003e1274a0007c33e2c00198de4a0001f040009cd0001f0cf850007c68000f879ce3e0c0013a30007c68000f849d1ce68001ca30003e1cf273a30006643927f1a,
    0x3e04000f830003e19f0e0007c33e2400198ecc80001f0a7947c08001f060007c20001f0c79400066379220007c19e51f020007c20001f0ef890003e80000f847c1ce800013a20003e80000f859d34e800019a20003e25f193a2000785b928fa0,
    0x1f020007c08001f0af8600066a80013aa0003e0f354f810003e04000f840003e18f28000cc7f250000f847c10001f080007c43e1400198f7d00001f02f820001e3400198d0003e16744f84000723400078d3ca8002755c95,
    0xf810003e04000f860003e1800198df8e8001f04f869cebe04000f810003e21f080003cb0003c2c0007c09e65f040009ce0001f0ef890007c70000f897c23e08000f860007c700013a67c34e70001f160003e14f2cf860006637e39e16,
    0xf810003e04000f877c48001f0af87000724bc2c0003cc3e05f060007c08001f080007c3be24000fa00003e11f033a00003e10000f857c5800392998d0003e29f08f830003e15f0e0007d00001f0ef849d0000391bf150003e2cf32798000785fc30fa0,
    0x7c08001f020009d00001f0ef890003e80000f8c7c0ce80000f810003e21f0c0003cb8003c2e0007c31e5df060007c20001f0af88000663792a0007c0be10000f857c30001f400007c43e10000f970003e29f127970006641f41e17,
    0x7c08001f020007c2be2c000f857c5800392b98d0001e65f02f830003e04000f857c40000f2c000f0b0001f14f8b7c18001f080007c33e2000198ee4a0001f02f840003e15f10000cc76634000f873c9be10001f160001e54f1a7960001e91f41e16,
    0xf810003e04000f837c10001f100007cf0001f0539e7c08001f020007c1be08000f870003e78000f829cf3e04000f827c20001f0e000cc6fc68000f827c0be1c000f850001e880013a27c280039440007c3be14001f1d,
    0x3e10000f830003e0c000f867c38001f3e0009cfbe10000f850003e09f020007c2800331b98f0003e31f080007c18001f0a000cc6f244000f817c13e0c000f8a000663b31e0007c33e29f060003c77844000f877c53e14001f1b,
    0x3e08000f837c58001f06f8b0003e11f16000f09723400078f9d2be08000f857c18001f0af830001e40001e100003e11f040003cc0001f08f870003e60000f833c89e60000f847c40001f300009cd9e34f30000f880001f08f8b3c80001f33e10,
    0xf810003e04000f830003e15f0c0007cc0001f0cf837c08001f020007c18001f0af840007c54000f847c1be04000f847c58000f1a000e468001f040007c33e10001f150003e11f067950007c3400078d3c7800391bc8f,
    0xf810003e11f040007c23e08000f8b0007c43e220007c5be040013a50004e88000f8b0007c88000f8b7c08001f0c0007c30001f240007c11e49f0c0007c30001f240007c11e49f0c0007c6f85c000f8c0007835f4bf22,
    0x27460007c0be08000f897c28001f0cf850007c8c000f857c14e8c000f817c10001f12f850003e19f0a0007c90001f027920003e1c000f87000783be220007c0be09f0e0007c20003c1cf930003e21f080003c6f258000f867c20003e22f92] = some [] := by
  decide +kernel

-- p = 89, a1 in [6, 9]: 10 bad tuples
theorem c89_2 : mainCheck 89 6 4
    [0x1f059ab0003e08f1a0007c50001f140007c87c34000f810003e11f040007c23e08000f8c0007c37e1c0007c11e5df180009ce8001f06f860007c740007989cfce74000f8a0007c74000f877c13e28001993e4a8001f18f8b0007c35f3df1d,
    0x3e1c000f817c30001f02f860003e0c000f8ff870001f0ef830003e05f040007c0be08000f870003e3fe1c0007c43e1c0007900003e11f0a0007c80001f04f853c80001f08f850007c34000f847c09e34001f11e4d0001f0939a7c18001f21f0d,
    0x1f0339e0003e04f1c0007c48001f060003c8fc38000f867c18000f1a0007c0be08000f847c40003e1a0007c09e48f1a0007c0be08000f847c28003e1a0007c0ce74000f890001e47e1c0007c23e15f12000f89f248000f867c18003e1bf1d,
    0x1f0a0009ce0001f0cf810003e14001f1c0004e7a74af850003e11f020007c23e04000f850007c38f220007c21e51f140007c10001f06f840007c3400078d7c10001f06f840007c3b32c0007c1be19f040007c97244000f847c2be28000f8f,
    0x3e2c000f837c48000f1a0007c58003e1a0003ca9e3df160009ce8001f02f860003e2c001f1d0003e04f2cf8b0003e10000f840007c7400139f7c20001f08000f868001f0e78f7c20003922f9b0004e89f08f8b0003e3fe1af9f,
    0xf810003e040007980003e09f14000f8c0000f287987c08001f020007c1ce6c000797000785c0007953cbbe04000f840003e10000f8d3c80001f02f8b7c40001f08000f8c0001f047989cdbe10000f970003e08f20f880003e6be31e17,
    0x1f080007c13e040007990003e10001f190003e05f10f840003e14000f877c08001f080007c74e48000f817c4be14000f817c30001f0a0003c7f858000f817c53e14000f827c18003e320009cebe2a74c000e483e48000f857c53e10000f8d,
    0x3e0c000f847c08001f08f810003e0c00078ef900001f02f897c18001f08f810003e11f020007c18000f1c7980004e7a746f830003e08000f820007c580019ac3cb0001f040009c7ce6c0013a59d03e08000f8ee4c0001f10f820001e36737f16,
    0x1f020007c08001f04f850003e09f0a000f898000f26f8a0003e04000f827c28001f04f85000663df3e0007c48001f060007c1800271be120003e30f24f810003e0c00138df8e8001f16f837c3000331af920004e99f18f86000724331ff13,
    0x3e05f080007c48001f120007c1be1400138e7ca8001f067947c48001f06f810003e0df020009ce0003c380007c09e5734e0007c10001f040003cb0001f1339f7c10001f040009c6f8480007943c93e08001f160003e16738f820004e37c25f27] = some [] := by
  decide +kernel

-- p = 89, a1 in [10, 18]: 37 bad tuples
theorem c89_3 : mainCheck 89 10 9
    [0x1f020007c48001f04f860003e1c001f11e470001f0ef810003e24000f823c78001f04f8c000784391e0007c400027360007c13e10000f9b0001e4cf20f890003e09f080007cd8001f1539b9d1800391be0e0003e09f0cf870006635f27f23,
    0x3e067340007c1be04000f837c08001f0a000e478001f06f8b7c28001f100007c40001f04f8b0007843e580007c23e09f100007c40001f06f820003e48000f847c63e200007940003e48000f837c63e20001f0f0003e09f06f850001e5391ef92,
    0x3e04000f810003e18000f86000783f91a0007c1be19f020007c08001f04f840001e38001e0e0001e48f1cf810001e64000f827c20001f320007c43e04f320007c30001f320007c5be31f0c000f87000273c78e7c30001f33e0e,
    0xf810003e04000f827c30001f04f860007c4391a0007c0be20000f8100066a4000f827c30001f520007c38001f0a0007c2800393a0007c0be20000f850001e88000f86cd4be14001f1d0003e0e73af850007235f53c9d,
    0x7c08001f020007c20001f08000f07783c0007997c0be30000f810003e19f0a0007c33e14001e0ee4e8001f0b39d7c08001f04f890003e0a73a000e46f274000f839d13e04000f840007c40000f843c80003c1af8f0003e2df08f8c000783b91bf10,
    0xf837c08001f08f810003e05f060007c23e0c000f8ff0680033547947c18000f1c0003cb8001f04f830007c38000f813c71e5c000f827c08002744000f870001f033a23c70001f06f820003e5c000f827c29e5c001f220003e327493a20007c3b352f97,
    0x7c1be04000f837c08001f0a0007c28003c1b9930003e0673af850003e09f020007c13e040013a200072880019abcd4ce88000f827c08001f06f820007c38000f813cb1e38000f850001e433260003cc1e5df0a000f910001f0cf859d10003353f0e,
    0x3e05f0e0007c0be1c000f813cb8001f08000f06be98000f880003e24000f827c08001f120007cf0000f2539e7c48000f1e0007c48001f1e0007c1be19f120007c60001f1e0009d23e30000f8df080001f18f840007c39f3cf8f,
    0x1f02f870003e05f0e0007c60001f08000f873e78000f880004e98000f867c08001f04f890003e98000f813c6ce9800078f0003e09f0a0007c78001f1478d3c78001f180007c78001f0a7977c60003c20f8d0003e2cf1af840007c39f4cf8f,
    0xf840003e0df020007c1be04000f840003e3fe1c0007c0be0df180007c33e04000f857c08001f080003c80001f027907c60001f02f830003e0a748000f06fc380019ac7c5be1c0019a70001e9c000f827c3e69c001f100003e09f099a70004e44f207a7,
    0xf8a7c08001f0e0007c28001f0a0009c91e40000f817c63e14000f840004e94000f840007c94000f880003e1c000f840007c39f2e0007c3be31f080007c28003e3a0007c2ce74000791f880001f0cf857c20003e4bf1d,
    0x3e0c000f817c28001f02f850003e0c001e0df0a8001f0939e7c18001f04f810001e5c000f830003e5c0007977c18001f04f810003e11f04000f870001f0cf813c70001f08f820003e5c0007997c61e5c001e0d7ca8002734f897c18003c39f0e,
    0xf880003e20000f817c50001f047910007c74000f8a9d2be20000f880003e05f14000cd50003e4a0007c166a9f100007c38001f18000f8e8001f10f870003e30001391f870001f18f870003ea8000f850007c3b955f1d,
    0x3e1c000f870003e05f160007c11e44001390f868001f087977c38001f0e0007c1be24000f8c0001e3f9240003cc3e3000139c0003e09f0a0007ce0002738f870003e09f0a0007ce0001f04f859ce000271fc910003e0734ef8c0004e43e1af9c,
    0xf870003e1c000f827c28001f18000f86be54000f887c63e1c000f870003e05f160007c09e44000f8ef868001f0a7917c38001f060007c18001f1df0d0003e29f06f870003e0c0013907c70000f1cf837c4800392fc910001e41f18f890007885f1d991,
    0x3e1c000f870003e14f2a0007c60003e1a0007c59e65f0e0007c38001f0878e0003e04f26000f868001f1739a7c38001f120007c48001f1df1b0003e15f12f870003e0c00078f7c70001f0539d7c1800332199d0003e04f20f830006647c27f0d,
    0x7c38001f0e0007c18001f060003c7fc34000f857c1be1c000f870003e05f100007c60003e1bc920003e09f180003c70001f02f8a0003e380007937c11e38000f830003e38000f823c73e2400138ff0c0001f04f8c0007c53e36f8e,
    0x1f08f850003e19f080009d10001f02f840007c88000f870003e2c000f817c30001f16000f86f84c000f863cb3e2c000f820003e08001f0d7c70001f06f8b7c10001f04000f910000f227927c10001f1fe120003e10f2cf820001eacf2df29,
    0x3e19f0a0007c0be2c000f817c30001f02f850007ca4000f870003e10000f817c28001f08000f09800274c7937c20001f040007c10001f1df0d0003e25f08f820003e08001f220001e367440007c98001f087937c10003e53f22,
    0x7c1669c000f8c0003e09f0a0007c13e14000f8df0c0001f033a07c60001f08f870003e11f0e0003c880039220007c23e1cf220007c18001f060007c6f860000f837c60001f060007c6be6800078e7c1be24001f110003e10f22f890003e35f35c91,
    0x3e0673e0003c8be1c000f830003e0c000f8d9c7800273539c7c3be24000f827c38001f02f870003e05f14000cc87c7c00078dcd5669df100007c13e1c0007980007860000f817c41e60000f830003e37e3e0007c13e1df120007c90001f067920006640f1de12,
    0x1f060007c0be14000f817c28001f06000f097c7c0013a27c38001f0339f0003e05f160007c1800271ff1f0003e0df0e000cd38001f02f820003e9c000f857c4669c000f817c10001f1a0009cd1e3400138ff948001f0af8b7c18003c30f8d,
    0x1f060007c60001f02f870003e0c00078ecce8001f18f860003e30000f817c38001f060003c74e3c000f837c30000f1a0007c0be08000f8d0003e04f1af8c0004e94000f8d0004e96734000cd28001f053a57c18001f1af9a,
    0x1f02f860003e05f0c0007c60001f0a000f898001f06f850001e64000f837c10001f02f890007c64000f829d01e64000f837c10001f02f890007c64000f8acd39e6400078e9d10003e260007c38001f1fc8e0001e44f1ef850001e84f1df13,
    0x1f06f890003e29f0a0007c0be0c000f817c18003e220007c0be28f220007c43e1400139d0003e0df0a000f8b8001f0c0007c10001f040003c6e6840013a07c43e10000f820007c74000f8c7c1be0800138df908001f0af827c20003e2ff11,
    0x3e10000f817c28001f02f850003e1000078dcca800273cf840003e0df040007c1be08000f840004e3b92c0007c1be19f160009ce8001f02f820007c74000f88cd4ce74000f817c10001f240003ca9e4800198de4a8001f04f8b0001e3792cf92,
    0x1f0a0007c28001f027960003e1df14000f880001f0a7907c58001f0a0007c39e44000f817c50003e200007c3ce81f0a0007c48001f12000cc7723c000f877c53e14000f830004e35f220007c3000331b99d0001e3a740f830007857c41f10,
    0x7c20001f06f850003e0df0a0007c2000331df2c0003e1df0af840003e15f0c0009ce0001f080007ce0001f0af849ce0001f040007c10003e2c0009cd1e58000f820003e70000f83cd3be0800198df090001f04f817c20003935f16,
    0x1f02f830003e11f0a0007c0be0c000f817c1800331df100003e05f133a07c180027380007c0be0c000f817c18001f380007c0be1e7380007c10001f04000f8b0001f139a77c10001f04000f8b0001f0a7967c1000391bc9b0003e13356f820007c41f39f16,
    0x3e04f200007c3be14000f847c28001f060009c6be44000f860003e2c000f8b0003e05f18000f8b0001f027967c58001f160009ce8003e2c0003c8ce75f160007c4800331cf910004e6df120007ce8001f12f83000727cf3bf16,
    0x3e28000f847c30000f220007c50001f220007c23e28f220009ce0001f08f860003e28000f9c0004e85f140007c38001f0e0007ce0001f02f8c9d08001f0e0007c88001f027917c3800331df0f0004e6df14f870004e35f44f91,
    0x3e28000f817c58001f120007c4800331bf0f0001e51f140007c0be2c000f837c38001f06f870003e439260003c73e1df140009cf8001f06f840007c7c000f827c24e7c000f890007c7c0013a47c48003c1de180001e52744f890001eaf931f1f,
    0x3e09f160007c13e2c000f817c48001f02f890006634f4c0007c14e6b350f8b0003e09f160009d28001f04f890003e94000f819cf3e2674a0007c23e2c0007940007c3c0007917c59e3c000f817c48001f4a0007c13e2674a0007ca0001f127973ca0001f4bf0f,
    0x3e2c000f819cf8001f0e0007c3800391cf950001e59f16f870003e14000f8b0003e05f08000f878000f1ef850003e05f060007c0be0c00198dcd10001f140007c38003c520007c23e2df0e0009d48001f099a97c38002759f0f,
    0x1f0339f0003e11f160007c18001f06000e473e40000f817c33e0c000f850003e05f0e0007c0be1c001f0f0003e28000f817c30001f02f860007c3c0013a47c33e14000f830001e98000f8b7c33e0c001ca60003e07352f830003e40f4df0f,
    0x1f033a40003e0673c0007c18001f060007c87c90000f887c58001f0a0007c0ce90000f81cd38003e1e0007c53e14000f843c80001f087940007c3c000f8a7c28001f06000cc6be4000139c7c5800391af940003e22742f830003e40f4df0f,
    0x7c0be24000f8a0003e05f100009d2800334a000cd53e28000f837c3800273a0007c0be1c001f1d0001e55f1339d0003e05f0e0007c0be1c001e0ecc88001f02f837c50001f06f870007c74000f847c44e74001f250001e4b3553a50003e673239a5] = some [] := by
  decide +kernel

-- p = 89, a1 in [19, 44]: 10 bad tuples
theorem c89_4 : mainCheck 89 19 26
    [0xf850003e14000f830003e0c001e0df0d8000f30f8a7c28001f0a0007c13e1c00079200078480007993c93e1400078e0003e05f04000f870000f207977c28001f06000f870001f0678e7c30001f240007c09e49f04f830001e3fc25f0e,
    0x7c48001f120007c0be2000078d00078340007977c49e34000f890004e94000f817c20003e4a0007c0e6a9f120007c50001f0278f0007c38f1e0003ca3e28000f813ca0003e4a0009ce3e28001f0d0001e48f2c78d0001e3fc1bf25,
    0xf890003e24000f8a0003e05f08000f928001f039aa7c48001f120007c0be1c000f817c20003e1de0d0003e2e73af890003e28000f817c38001f27c910003e19f14f890003e0df0e000f928001f033a57c5000271ff0d0001e51f1739d000725bc1bf25,
    0x1f02f8a0003e0df0a0007c60001f08000f06ce40000f887c20001f120007c1be08000f827c58001f4c0003c93e24000f837c10001f04f8b0003e9800139f7c48001f18000f874e40000f823cbbe30000f8dcd40001f10f840003e4fc36fa6,
    0x1f080007c0be24000f827c48001f080009c80000f20f880003e28000f8a0003e10001f0e3c78001f04f8a7c20001f0a0007c09e50001f250003e29f0a0007c0e69c001f250003e29f0a000f880001f08f880001e3fe55390,
    0x7c18001f02f890003e09f120007c18000f1dc900003e0df100007c0be10000f817c20001f060003c77c58000f8b9d33e0c000f850003e19f14000f868001f12f850003e19f14000f868001f027907c28001f1de100003e05f14f880003e4b957f0d,
    0x3e10000f827c18001f04f830003e300019937c88001f04f897c20001f04f890003e05f0a0007c60003c200007c13e15f08000cd50001f053a40007ca8000f869d166a80019a70001e9c000f817c2e69c001f100003e05f199a70003e35f347a7,
    0x3e0df120007c1be24000f813cb8001f027970003e37e320003ccbe0e740f890003e0df120007c1be24000f8c0007840000f837c2be30000f820003e08000792f0a0001f02f873ccbe18000f820003e37e320007c09e65f0c000f880001f04f8c000663cf47e10,
    0x7c1be24000f817c48001f0e0007c38001f1bf150003e24f2af870003e20000f819cd0001f02f86000663df340007c1ce69f100003cc8001f02f860007c640007907c40001f0e000f8c8001f027997c38003e21f200001e4e74af870007842759f19,
    0x7c20001f080007c18001f06000cc7724c0007917c1be30000f840003e0a748000cd3800394e0007c0be1334e0007c0ce80000f817c28003e200007c21e40000f830001e47e300007c5ce91f060007d38001f0f9a77c18003937f10] = some [] := by
  decide +kernel

theorem sorted89 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 89 / 2 → Q 89 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 44 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 19 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c89_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 :=
  solve_of_sorted 89 (by norm_num) (by norm_num) sorted89

-- p = 101, a1 in [1, 1]: 0 bad tuples
theorem c101_0 : mainCheck 101 1 1
    [] = some [] := by
  decide +kernel

-- p = 101, a1 in [2, 2]: 9 bad tuples
theorem c101_1 : mainCheck 101 2 1
    [0x1f060007c20001f0af860003e2cf2c0009ca665800079a3cb3e0c000f8400066c4000f889d00003e62000cd8be0c000f867c28001f107920004e3e7240003c8ce8df080007c49e48001f310003e21f0c793cd8800331f9920003e20f347963c90002725f31,
    0x7c08001f020007c2be1c000f887c6000271fc9e0003e29f18f840003e04000f8d7c28002740000e500001f033a07c20001f120007c4800271fc9d0003e25f020007c48002723f2e0003e18001f200003e21f133a00004e47e5fca0,
    0x1f020007c08001f0a7990003e2e73a0009c7e6640013a47c18001f020007c53e14000f8b7c5000271fca40003e05f193a67c18001f0c0007c40002721e250003e05f0c0007c4000271f9990001e59f12f86000663fc320007c5ce75f100009c84e3fc4b999,
    0x7c08001f020007c30001f140009c84e50000f827c08001f020007c30001f10f8b0004e4272a0007c13e04000f870003e21f180009c7ce48000f827c0be1c000f8a0007cc0000f850003eac0013a09d58003e61e2b,
    0xf810003e04000f860003e2800138f9ca0001f16f8a0003e04000f860003e2c0013939ca8001f04f847c08001f0e0007c63e2400138f9c98001f04f817c38002756000f158001f0a0003d58001f18f897c50003c57f30,
    0x7c30001f04f810003e28000f8a0004e3f32c0007c11e5df0c0007c38001f0e0007c580027213910003e2df0c0007c38001f180009c94e44000f81cd73e1c000f8a00078ac000f817c3e6c0001cab0003e21f18f8a0004e3f32df30,
    0x7c20001f0c0007c20001f140009c7e658000f827c33e10000f860003e10000f8b7c480027273910003e0df0ef840003e1c000f8a00078ac000f889d5be18000f887c480027253910003e05f08f870003eac000f897c64eac001f30,
    0xf870003e1c000f817c28001f14000f960000f34f8d0003e1c0019ae0003e28001f2e0003e25f0af870003e18000f8b7c48003e580007c0be18000f897c60003e5c0007c0be1800198ff8a0000f34f8d0004e3fe5df2c,
    0x1f02f840003e05f080007c60001f180009c84e3c000f887c23e30000f817c2000335c0007c43e34001f2e00066bf35c0007c0be14000f887c68002721ca00003e04f2cf857c68001f12000f97000335cf89000783f9240007c43e29f120009c7ce47e59f2e] = some [] := by
  decide +kernel

-- p = 101, a1 in [3, 3]: 15 bad tuples
theorem c101_2 : mainCheck 101 3 1
    [0xf830003e0c000f843c90001f12792000663f3240007c10001f060007c33e1000079600072580007947c5be0cf2c0009d08001f0af8b0007c840013a27c18001f0af8a0007c84000f897c24e8c001f160004ea4f24796000663f92efa3,
    0x7c18001f060007c2ceac000f857c7000331fc960003e04000f830003e10000f857c48001f4c0009cfbe3274cf830003e10000f8d0007c74000f887c6be0c000f8d0007c74000f849d54e74001caa0003e30f38f8d000664f92ff1d,
    0xf8b3cb0001f10f8d0003e1273c0007c2be3400198fe4b0001f020007c18001f0af840001e5c001c970001e45f12f830004e74000f857c30003e3a0007c4be0c0013ab0007c74000f849d5ce74001f170003e16756797000664392df1d,
    0x1f060007c18001f0939e0003e19f1a000cc7f258000f810003e0c000f857c20001f0af8700066473260007c61e4df060009ce8001f0cf850007c74000f847c1ce740013ab0007c74000f849d5ce74001cab0003e21f1b3ab000664b92ff1d,
    0x7c18001f060007c2ce74000f857c68003321c960003e04000f830003e10000797000725c0007919d33e0c000f840003e15f1a000cc8663c000f843ccbe0c0013aa0003e98000f849d34ea8001f170003e36754797000663f92afa6,
    0xf810003e0c000f857c40001f0af8c00066439280007c1be04000f830004e98000797000725c000f820003e10000f877c40001f480007c2be0df080009d40001f480009d23e10001f170003e167507970006644f50fa4,
    0xf810003e0c000f857c40001f0af8d000664392c0007c1be04000f840003e10000797000725c000f820003e10000f867c2800331fe190004e85f060003ca800392a0007c34ea1f08000f0a8001f1b3a83cb8000f51c95,
    0x7c08001f060007c33e1c000f867c3800392d9920003e0e73af810003e0c000f840001e5c001c970003e10f2ef810003e100007990007864000f857c23e0c000f857c48001f480007c23e2e74c000f8b8001f0e7963cb8001f48fa6,
    0xf810003e0c0013a20003e15f0c0007d10001f0cf810003e08000f840003e15f10000cc7f25c000f827c08001f080007c2be2c00198fe4b8001f08f820001e440019910003e24f22f8400072440007913cc8003323e19,
    0xf810003e04000f840003e21f0c000cc7f86c000f817c18001f020007c200033600009d80001f04f847c08001f0cf850003e19f0a000cc7fc78000f817c18001f180007d20001f08f8c0007c600007987c60002761c98,
    0x1f020007c08001f0af840003e15f12000cc7f258000f887c6ce8df020007c08001f14f840001e64001e190003e08f32f810004e7c000f877c48003e3e0007c4ce9673e0007c30003e3e0007c43e11f0c000f8c8001f18f86000663fc38fa2,
    0x1f020007c08001f0c0007c30003e3e0007c0be1a73e0007c08001f0af8400066c40019b10001e5df08f820003e2c000f8b000664392c0007c0be2df040007c30003e3e0007c24e88001f310003e15f18f8b0006643e3df1f,
    0xf810003e040013a40003e25f0e0007d20001f06f819d30001f020009ce8000f36000f0d8001f0c79b7c18001f080007c2be2000198fe4b8001f02f840003e15f0c000f8e8001f10f840007c640019b23cc8001f4de19,
    0xf810003e0df040007c1be08000f857c50003e420007c13e040013a30003e0df040007c2be24001f210003e09f020007c20001f180007d18000f30f840003e200019900003e21f080009c80000f20f88000663fe43990,
    0xf850003e05f040007c20001f0a000cc9663c000f8c7c20001f060007c18001f0a000cc96644000f839d33e14000f830003e28001993cc78001f04f8a7c18001f0cf8700066433220007c0be0df08000f87fca0000f867c53e14001f1f] = some [] := by
  decide +kernel

-- p = 101, a1 in [4, 5]: 26 bad tuples
theorem c101_3 : mainCheck 101 4 2
    [0x7c21e58000f847c68001f08f8d0003e11f1a000f09f240000f810003e0c000f830001e48001c920003e0f3627920003e0c0013ab00072ac000f879d5be0c00078f000723c000f839d11e3c001e0f0003e18f1f3ab0007247957c8f,
    0xf820001e58000f867c18001f0cf880007c58000f810003e15f060007c2be0c000f897c28003921c920003e25f0cf820003e0df0a0007c3be14001f160003e21f0e7960001e3c001c8f0001e3f364000f078001f0878f9d2000391ff32,
    0x7c08001f0af830003e15f060003c98003c260007c13e04000f847c18001f08f830003e11f10000e47f244000f827c08001f1a0007c68003e320007c21e5df1a0007c68003e320007c23e0f364000f898001f087937c68001f35f32,
    0x3e080019b20003e15f060007c2be2c001f3200066c9f040007c2be0c00079b0003e15f1a0007cd8001f08f820003e24000f89000784c000f8acd8be24000f890003e6c000f8b7c49e6c000f930003e18f26f890007241f39e13,
    0xf810003e04000f837c28000f1e000e478001f0678f7c08001f020007c2be0c0013a30004e8c000f859d4be04000f840003e10001c90e488001f040007c20003e320007c1be10f32000f878001f0878f9d20003e2ff19,
    0x7c08001f020007c2be0c000f877c48003e620003c83e273620007c08000f320007c33e24001f190003e0df040007c2be0c000f857c30003e620007c1be31f040007c20003e320007c43e10001f0ff900001f10f84000723fe63f19,
    0xf810003e0df040003cd0001f120007cd0001f0cf877c08001f140007c1be08000f8900072a4000f897c08001f04f830003e2800079f0003e0df1539f0003e11f0a000f8c8000f347990003e7c000f8c7c53e24001f32,
    0xf810003e04000f8c0003e30001f190003e08f32f810003e04000f827c38001f08f870007c640007973cd0001f060007c4800391fc910003e05f060007c30003c27f170003e19f06000f07be44000f8c7c30003e2ef9a,
    0x7c0e6c0000f8d0001e5c000f8d0007c5c000f813cbbe34000f827c08001f04f810003e18001c8fe490001f18f860003e0c000f8d0003e680019ae7c18001f08f890007c5c000f823c93e0c001990f090001f18f860007c6334bf17,
    0x7c0be38000f817c10001f02f820003e15f08000f8c0001f0a7980003e0c000f830003e18001c91e478001f04f817c18001f060007c30003e620003c93e30000f890007cc4000f817c4be0c001c90cc78001f08f8a7c60000f3bf18,
    0x7c0be38000f830003e0c000f850001e7400079a7c3ce75f060007c10001f040007c4800391ff170003e31f04f890003e08000f8b0007243e2c0007c0be0df040007c2800391ff160003e05f06f820007c74000f877c5be24001f18,
    0xf817c18001f02f830003e05f1c0007c50003921c8f0003e05f1cf8a0001e58000f817c10001f08f860007c58000f813cd1e58000f890003e24001f160001e5b3600007c4800391ff180001e62746f890001e47c1e0007c28001f35f30,
    0xf817c500033620007c30001f0c000f988001f060007c10001f040007c68001f340007c23e34000f820003e1df080007cd0001f08f8c3cd0001f0c0007ce0001f0cf82cd78003e21c8f0003e11f0cf8d000723df38f9a,
    0x3e04000f820004e98000f847c38003e260007c13e11f020007c10001f06f8a0004e90001f120001e49f020007c30001f0c000f07f844000f8d7c33e08000f860007c98000f887c54ea5f0c0007d200033593a07c30003e27f12,
    0xf810003e04000f860003e18001e0ff088001f04f867c08001f020007c1be100013a00007c4c0019b23c98000f2e0007c1be10001f120001e5cf240007c30001f2e0007c23e18f2e000f900001f06f8ccd90003e27f12,
    0xf810003e04000f8a0003e28001e0ff890001f027927c50001f020007c3be180007910007844000f823c8be040013a70003e15f0c000f938001f0af829d50001f06000f8a0001f14f830003e44000f8a7c18001f55f14,
    0x3e04000f810004ea0000f857c48003e500007c3ce81f14f810003e04000f887c38002744000e510001f1d3a27c08001f0c0007c30003c21f120004ea674ef810003e0c001f140001e51f060007c88000f22f830007843e25e11,
    0x1f020007c08001f160007c58003c1ff120003e0df02f8b0003e04000f857c30002742000e508001f0339f9d18001f080007c20001f520007c23e067520007c20001f520009cfbe2c001f210003e0df08f8d0007841f53e23,
    0x3e04000f810003e11f0c0007c68001f560007c13e04000f810003e11f0c0007c68001f540007c13e04000f850003e14000faa0003e09f1cf850003e14001f130003e15f0e0007c7fc70000f857c38001f55f13,
    0xf810003e0df120007c1be1c0007900007840000f833c83e04000f820003e08000f837c30003e4e0007c4be04000f820003e10000fa90003e12752f820003e10001f270003e0df0cf820007c40000f880007843e4efab,
    0xf810003e04000f847c18001f08f830003e540013a63ca8001f020007c10001f08f860003ea4000f82cd83e04000f820003e0df10000f07be5c000f857c13e04000f867c18001f520007c23e0a7520007c7be94000f870007841f2ef95,
    0x1f0e0007c13e04000f830003e0c001e10f898001f06f8d0004e98000f817c10001f0e000f930001f04f8c7c38000f2e0007c23e14000f970003e0a74c7970003e0c001f140003e0df14000cc83e68000f8d7c5000333df14,
    0xf817c48001f06f810003e0df020007c28003c1e0003c7be14000f820003e08000f8e0007c4fe240007c23e09f1c0007c10001f18000f8a0000f2c7940003e30000f960003e0df10f820007c3c000f8a0007843c1ff14,
    0xf817c10001f04f810003e09f020007c23e14001f280003e19f053a80003e09f020007c13e040013a40007890000f829d3ce90000f830003e0c001e0f7cb8001f06f8a0003e0c001e107cb8001f02f837c68001f480007c1be28001f14,
    0xf8a0003e09f020007c18001f06000f8a0001f027947c18001f04f810003e1c000f870007c50000f819cf3e280007950003e14000f950003e04f2af850003e0c000f950003e05f06f8d0007c3fe3c0007c6be14001f28,
    0xf817c48001f1a0007c1be04000f8d0007847e280007c09e71f1a0007c1be04000f837c08001f10000f89fc50000f817c4be20000f820003e34000fa90004ea5f040007c1be18000fa90004ea5f04000f087c64000f840007841f52fab] = some [] := by
  decide +kernel

-- p = 101, a1 in [6, 7]: 13 bad tuples
theorem c101_4 : mainCheck 101 6 2
    [0x1f020007c100027400007c3be18001f100003e09f08f810003e08000f837c4000273c000f878000f1ef810003e14000f850003e45f480007c34eadf040007c28003e400007c34e81f0a0007cf0001f06f877c28003e21f0f,
    0x1f020007c60001f06f820003e30000f917c90003362f810003e0df040003c78001f1c000f878003364f810004e8c000f8c0003e8c000f823c8ce8c000f847c28003e1e0003c7ce90001c94f8c0001f08f8c7c70003e1efa4,
    0x7c08001f08f820003e11f040007c50000f2a0007c53e040013a30001e4c000f887c18001f260009d1be04000f860003e18001f100003e08f20f860003e18001f100004e80f20000f8a8001f12f8a0003e4672c795,
    0x7c08001f020007c28001f0a000f87be4c000f817c53e14000f810003e08000f8a0007c43e1e0007c54eadf020007c10001f180003cabe4c000f877c13e04000f850007c43e1e0007c33e15f04000f0a7c54000f837c53e14001f21,
    0x1f020007c23e08000f847c10001f0e000f878001f0ef810003e0df040007c1be08000f880007c3c000f887c08001f0c0007c30001f440007c14e89f0c0007c30001f440003cabe38001c95e4a0001f10f870007c43e41f0f,
    0xf810001e40000f837c10001f0e000f880001f10f810003e0df040009d20001f0e000f878001f10f810003e14000f850007c40000f833c83e14000f850003e900007957c2ce90001c94e4a8001f06f8a7c40003c3bf0f,
    0x7c08001f020007c4be14000f837c28003e200009d01e40000f810003e08000f860007c3f9360007c13e19f020007c10001f080007c8fc3c000f8c7c40001f080007c8be90000f857c23e08001c947cc0001f0679b7c40003e41f10,
    0x1f020007c08001f08f830001e540007950003e0cf2af810003e04000f820003e11f0c000f887c3c000f829d4be04000f820003e0df10000f887c3c000f857c13e04000f867c18003e20f910003e0df14f820007c54000f870007c43e40795,
    0x1f02f850003e0df020007c58001f0c000f180003360f860003e08000f820003e15f080007d20001f0af829d20001f040007c23e0c000f910001e64f220007c58003e21f0f0003e0df14f8b0003ea80013aa7c30003354f91,
    0x7c0be240019b20003e30000f8c0007c400007973c966c9f180009d100033620007c2be1c000fa20003e09f179b10001e3c000f857c38003e1e0007c0be24f1e0007c60003e1e0007c51e3df18000f0a3e78000f840007c41f45f0f,
    0xf830003e28000f817c28001f060007c88000f1e7910003e08000f820003e0c000fa30003e06746f830003e08000f870007c43e1e0007c23e39f040007c48003e400007c4ce80000f95f0a0001f08f867c18003e40f91,
    0x1f160007c0be2400078f0003e2c001f0f0003e28f1ef8b0004e84000f817c30001f16000f908001f0cf897c68001f02f860003e0df10000f908000f26f85cd64e84000f840007c3c000f887c20001f28f9f0003e15f16f840003e45f47f0f,
    0xf8e0003e34000f8d0003e0df120007c83e78000f877c6be38000f827c08001f1c0007c1be24000f8f0003e05f0478f0003e34000f867c40001f580007c0e6b1f1a0007c33e20000fac0003e19f1cf8d0004e45f3e0007c28003e36f8f] = some [] := by
  decide +kernel

-- p = 101, a1 in [8, 10]: 11 bad tuples
theorem c101_5 : mainCheck 101 8 3
    [0xf810003e04000f837c70001f04f8a0007c600019b03cc0001f020007c13e34000797000785c0013a97c54e8c000f840003e1000078f3c80001f1cf810003e1000078f3c80001f1af829d3be10000f970003e0b35e7970001e3cf21f18,
    0x7980003e18000f827c08001f0c000f8c0001f180007c58001f100007c40003e300007c0be21f1c0007c18001f060003c7be6c000f817c5be0c000f830007cc4000f8ecd8800331fc900003e09f12f830001e3fe31f31,
    0xcd90001f04f810003e34000f827c30003e640009d53e34000f850003e11f020007c2800273c0007c53e14000f817c30001f0a000f118001f04f859d18001f04f830003e980013a67c68003e3c0007c53e14001f19,
    0x7c60001f1a0007c48001f120003c7be6c000f817c43e35f120007c58001f160007c21e70001f190003e04f32f8b0003e2c000f823c88003e320007c74e81f160007c48001f4e0007c13e2df12000f07ce44000f830007c66722fa7,
    0xf8b0003e2c000f8a0003e28001f250003e09f1af8b0003e2c000f817c38003360000f8c0001f039b07c68001f180007c1be1c001f180003e11f180007c50000f1f3910003e09f14f8c0003ec0000f85000664f929f18,
    0x3e04000f810001e5c000f847c18001f2e0007c4be2e7420007c08001f180007c23e0c001991e4e8001f02f8c7c58001f0a0007c2800332338f0003e04f1ef8b0003e14000f970003e14f2ef8c0007c50000f853ca0003351e14,
    0x1f0c000cd60000f300007c30001f300007c13e1b3580007c0be1c0007970003e18000f970003e04f267970003e10000f840007cb0000f84cd63e20000f840003e5c000f823cc1e5c001c91cc80001f047907c40002720fa3,
    0x7c0be2c000f837c08001f06f810003e1400138f0003e07358f850003e09f020007c70001f1c0007cc0001f02f897c70001f180003ca0003c280007c0e6b9f180007c70003e2c0003cb3e30001f0f0003e09f1cf850004e43c2938f,
    0xf840004e88000f827c08001f080007d10001f033a27c38001f100007c2be04000f840007c5800139e3cb0001f060007c18001f440007c0e6c5f100007c18003323f2c0001e71f1c0007c7f264000f877c7000393df16,
    0x7c200027440007c70001f08000f8b0001f0af8e7c20001f04f810003e09f020007c20003e2c0007c0be29f0e0007c13e04000f837c10001f440007c0be2335a0007c70000f320007c53e09f1c000e4c8001f08f870004e3cf32fad,
    0x7c08001f0539d0004ea4000f880007848000f897c08001f140007c13e14000f88000663fe260007c1be04000f8c0003e30001caf00066bdf140007c600039220007c13e15f18000f088001f087927c40000f55c91] = some [] := by
  decide +kernel

-- p = 101, a1 in [11, 14]: 21 bad tuples
theorem c101_6 : mainCheck 101 11 4
    [0x1f020007c08001f04f840003e09f08000f890001f04f813c90001f020007c13e1000079100078440019ad3c8be04000f830003e0c001e10f8d8001f1cf8a7c40001f06000e47fc6c0007987c53e11f060007c88001f0479a7c18003e49f12,
    0x1f020007c08001f060007c18003e240007c09e49f100007c08001f08f820004e84001f120003e31f02000cd70001f08f820003eb8000f88cd73e04000f830003eb8000f8a7c63e18001f210003e0a742f86000723fe49ca1,
    0x7c08001f020007c50000f2a0009ca8001f1a79c7c08001f020007c48001f08f820003e94000f829d2be04000f890003e0df040007ce0001f06f897c08001f04f830007845f4c0007c1be19f14000f8a8001f0e000f08723df4b395,
    0x1f0a0003cd8001f04f810003e14001f1b0003e1735e79b0003e09f020009d20001f0a000f920001f08f819d20001f060007c18003e360007c11e6df060007c18000f28000cd7e6b8001e140003e1df0af83000723cf29f24,
    0xf810003e0a7400007c13e38000f870003e4bc300007c13e04000f837c480027560007c38003c1e0007c13e04000f840003e10001f100003e10f200007c20001f560007c13e13364000f878000f1ef877c6000393ff10,
    0x7c08001f020007c48001f04f870003e49f220007c6ce75f020007c08001f120007c13e1c000fab0004eaf3640007c60001f18000f880001f04f8c7c08001f08000f880001f04f897c20003926f8f0003e08f1ef84000783cf59f32,
    0x1f0c0007c60001f02f830003e18001f10e578001f06f8c7c30001f04f810001e64000f860007c64000f813ccbe18000f827c08001f180007c9783c0007929d4be30000f837c10003e320007c0be28f320003c9e63c000f84cd63e18000f91,
    0xf890003e05f0a0007c48001f04f860007ca8000f829d53e240013ab0003e24000f827c28003e540007c3ce8a7540007c60001f18000f880001f0af813c80001f08000f990001f10000f07fc54000f8c7c20001f57f10,
    0x7c48001f120007c60001f18000f880001f073aa7c48001f120007c0be2c000f857c38001f440007c54e89f120007c0be2c000f857c38001f440007c0be267440007c60003e200007c3be05f18000f0a663c000f84000783fe64fa2,
    0xf890003e240007900003e10001f100003e20000f890003e15f020007c13e28000f910003e06754f890003e15f020007c13e14000f910004ea8f220007c60003e200009cfbe30001993cc78001f18f840003e47e55f10,
    0xf810003e04000f827c20001f04f840003e43e1e0007c1be21f020007c08001f0a0007c28003327f0f0003e05f0e0007c13e0c000f827c18003e1fc950003e21f0e0007c28001f219930003e09f06f850007c70000f8e0003e43e1fc9c,
    0xf810003e0400139f0003e09f08000f8f8001f0a7917c08001f020007c13e140007960007858000f817c40001f060007c18001f21f0f0003e05f100007c18003e3e0007c2ce9df160007cb0001f16f8e0007c3fe3fe16,
    0x1f020007c08001f0a0007c28000f23f0f0004eadf180007c08001f047900004e74001e1d0003e0e73af8100066bc000f8e0003ebc000f843ce3e04000f850003ebc000f849cfbe14000f9d0003e11f1cf850004e4b357e1d,
    0x3e180019af0004e80000f860003e80000f829d03e18000f827c0800273e0007c30003e3e0007c09e69f1a0007c13e04000f8e0003ebc0019af7c70001f04f830007c7c000f819d34e800019917ca8000f38f8e0007c7cf51f26,
    0x1f0e0007c70001f180007c30001f1ff150003e1df0c0007c70001f04f810003e34001c9a0003e35f0e0009ce8001f06f8a0003e74000f8b7c1be38000f8c0003e74000f819cebe30001f1a0003e31f14f8600066bfe2bc9a,
    0x7c0be100007950001e70000f847c18003e2a0007c29e6cf2a0007c13e04000f890003e24000fa50003e06752f890003e09f020007c13e0c001f150003e1c000f890007c70000f819d2be24000fa90003e11f133a90003e3df4bf15,
    0xf860003e1c000f827c08001f0c0007d28000f36f870003e09f020009ce8001f0c0007ce8001f053a47c30001f060007c18001f4a0007c6be1c000f830003e74000f8e9cebe0c001990e488001f06f8d0003e3cf2efa5,
    0x273a0007c13e04000f817c38001f0c0009c88001f12f860003e20000f880003e09f120007ce8001f12f817c40001f100007c58001f1ef960003e2df1c0007c18001f1fe140003e05f06000f888001f0cf830007851f3b391,
    0x1f02f870003e05f0e0007c48001f120007c7fc54000796cd63e24000f8e0003e38000f847c58003e380007c09e71f1c0007c70001f08f8b0007c70000f8a9d03e38000f890004e45f1e0007c0be25f1c0007c84e44000f830004e6274ff1c,
    0x1f060007c600027560007c18003e560007c0be31f060007c13e04000f827c08001f06000cc93e3c000f837c48001f0e0007c60003e480007c63e1c000f847c10001f3a0007c2ceadf0e0009c87844000f837c48003e48f9d,
    0x1f0a0007c1be04000f8e0003e14000f8fe498001f08f857c7000273a0007c1be04000f850003e740007923c9be14000f820003e08000f9d0003e0673af820003e08000f8ff8a8000f38f8e0003e479200009d1be09f180007c79e43926f9d] = some [] := by
  decide +kernel

-- p = 101, a1 in [15, 21]: 26 bad tuples
theorem c101_7 : mainCheck 101 15 7
    [0x7c38001f0e0007c0be38000f8c0004e43c260007c0ce85f1a0007c38001f02f8e0004e80001f1a0003e1df1a0007c48001f12000f8d0001f1279a7c38001f060009c87c50000f817c73e0c000fa00003e06740f830007c87e5ff1a,
    0xf870003e1c000f830003e0c001e137ca8001f12f837c68001f0e0007c70001f180003c7f248000f827c60001f1c0007c0be28001f140003e34f340007c18003e280007c51e51f120009c7f860000f827c60000f63f1a,
    0x3e05f160007c68001f1a0007c13e14000fa90003e0b35ef8d0003e09f0e0009d10001f180007d10000f30f8c0003e0c000f830003ea40013a97c4e6bc000f830003e88000f839d13e3400198ff888001f06f8c0007249f2bf28,
    0x7c0be0c000f867c48001f02f830003e05f060009c83ea4000f870003e100007950003e10000f950003e16748f840003e08000f820007264000f857c23e08000f820003e54000f833cabe08001f190003e15f08f820001e3fe51c99,
    0x7c2be34000f819cf8001f06f850003e0df0a0009c7f244000f860003e1c000f870003e2c000fad0003e15f0f9ad0003e1c000f8900078480007907c4be1c000f890003eb4000f82cd6be1c000f920003e08f22f890007245f5be12,
    0x1f1af870001e45f0e0007c18001f060007c9ce3c000f879d13e35f120007c13e1c000f827c38001f02f8a0006641f340007c53e1273ef870003e09f0e0003cc0003c300007c0be20f300007c1800271ef9a0003e1df120007c90001f067920006640f29e12,
    0xf8c0003e11f0e0009cf8001f02f890007c7c000f860003e09f0e0007c13e1c000f817c4800271fe120003e15f10f8c0003e2c000f8b00066439220007c6be2df1c0007c18003e3e0007c5be0c00198ff888001f16f830004e3f955f1f,
    0xf897c38000f32f870004e7c000f817c48003e3e000cd63e1e73e0007c53e1c000f837c38000f24000f090001f180007c10001f04000cc87860000f853cc3e20000f820007c7c000f829d2be20000f920001e49f040009c7e643c25f1f,
    0x1f1a0007c60001f180007c0be28000f930003e04f26f8c0003e05f0e0007c68001f02f850003e4c000f823c9be34000f8c0003e24001e129c78001f04f890003e0c000fa00003e18000f8f7d38001f12f830001e51f26fa0,
    0x7c60001f1a0007c48001f120007d00001f10f8d7c48001f1a0007c60001f08f8b0007c64000f847c69e64000f827c38001f02f8b0007c64000f813ccbe34000f89000784b9220007c61e69f12000f07ce44000f830006643e32fa0,
    0xf8d0003e34000f890003e0c000fa00003e18000f870003e1c000f813cc0001f260007c3be30000f870003e11f0a0007c98001f087937c38001f12000f097244000f827c2be30001e0f9c88001f12f830004e3df26fa0,
    0x1f0c0007c60001f140007c2800331ff110003e35f0cf850003e30000f837c40001f16000e4b0001f16f860004e78000f827c18001f3c000cd6ce85f180007c50001f3c0003c84e79f14000f8b0001f16f850003ec3e2fc96,
    0x7c30001f0c0007c0be24000f850007c4731e0007c53e14000f860003e30000f817c40001f480007c0ce91f0c0007c60001f02f880003e6000139dcd80001f02f8e0003e60000f887c23e30000f90f078001f14f850001e4f31efb0,
    0xf850003e18000f817c60001f0a0007d50003360f860003e11f100009cf0001f0a0007cf0001f0539e7c28001f060007c18001f540007c1be18000f830003e78000f829d1be0c001c937c80001f06f8b000663fe52fb0,
    0x3e05f060007c28001f1a0007c28001f480007c53e14000f827c20001f0c0003cc8000f320007c13e18000f880003e1400079f0003e29f0a0007c40003920f920003e21f0c000f8c8001f04f8d7c4000392df23,
    0x7c6000273c0007c60001f02f870003e78000f8b9cf3e30000f860003e18000f837c48003e3a0009cebe31f0c0007c30001f02f8d0007c74000f819cf4e74000f857c38003e520007c0e6b5f0c000cc7fc64000f840007243e3af9e,
    0x3e14000f850003e1c000f870003eb4000f817c3be14000f850003e21f080007c0be20001f1600066b0f2c0007c10001f040007c8f840000f837c13e18000f820003eb4000f899d13e08001e0f7c80001f02f877c10001f5bf16,
    0xf860003e18000f833c78001f14000f8b0000f28f8a0003e18000f813cb8002756000e558001f173ab7c30001f180007c0be1c000f910003e19f180007c19e50000f910001e61f180007d58002740f8a000723f355f16,
    0xf827c58001f04f860003e24000f890003e439260007c1be2df120007c13e18000f827c30000f1e000f078001f140003cd8001f06f840003e6c000f813ca1e6c000f890003e6c0007957c71e6c001f0f0003e05f1078f7c48001f37e0f,
    0x7c0be24000f877c30001f12f860003e05f120009c97c54000f850003e2c000f8b0001e3c001e0f0003e0a756f8b0003e2c000f8d0007c68000f877c5be34000f8d0007c68000f817c6be2c001f0f0003e0cf1ef8d000783df41f1a,
    0x1f02f890003e09f0c0009d58001f02f890003eac000f829cf3e1a7560007c13e18000f827c30001f04f890003e43e540003ca9e59f12f8b0003e11f0c0003ca0003c280007c31e58f280007c0be24000fab0003e2e756000f878000f24f893c78001f57e0f,
    0xf840003e28000f8a0003e10000f900003e08f20f840003e05f0e0007c0be1c000f840003e40000f847c60001f0a0007c09e50000fb00003e29f0a0007c09e4c000fab0003e29f0a0003c8f23c000f847c60001f20fab,
    0x7c0be38000f817c48001f100007c40001f480007c5be227480003c78001f180007c60003e1e0007c1be08f1ef8c0003e05f1a0007c0be24001f0f0003e14000f880007c50000f817c63e200007ac0003e05f18f880001e69f49f0f,
    0x1f02f8e0003e05f120007c68001f1a0003c8784c00139f9d23e3400078f0003e05f060007c0be0c001f0f0003e0df0c78f0003e05f100007c0be20001f0f0003e14000f8d00072b0000f81cd63e340007ac0003e10f2cf8d0001e43e1fcac,
    0x7c0be2400078f0003e05f1a0007c0be24001f0f0003e14000f8e0003e20000f880001e433240007c13e21f1c0007c60001f18000f878001f0678f7c60001f10000f8a0001f02f8c7c40003323e120003e05f1cf88000664bc31f0f,
    0x7c28001f033a40003e04f220007c0be24001f0f0001e3df0a0007c70001f180007c60003e280007c50001f040007c10000f21e130003e0df04f8e0003e08001f140003e11f04000f096644000f847c1000274bf0f] = some [] := by
  decide +kernel

-- p = 101, a1 in [22, 50]: 11 bad tuples
theorem c101_8 : mainCheck 101 22 29
    [0xf840003e10000f830003e0c001c913c78001f06f857c60001f080007c0be08000f817c10003320fa50004e8e750f840001e6c000f817c10003e360007c2be08f36f840003e0c001f1b0001e6df060009c7f854000f819d23e30001f12,
    0xf827c200027400007c48001f10f8d0007c80000f813c9be24000f8e0003e38000f877c58001f380007c09e71f1c0007c70001f02f8b0003e70000f819d1be38000f827c58000f1fc910003e11f12000f07ce44000f830001e3df39f20,
    0xf880003e05f060003c90001f10000f890000f32f8d3cb80027400007c0be10000f880007c80000f8b7c40001f02f890003e09f16000f900001f02f837c4ce80000f8a0007c480007917c23e28000f90e478000f28f8a0001e3df39f12,
    0x7c48001f120007c60001f180009c7f240000f837c63e24000f890003e0df0a0007c13e18001f11e4c8001f1739d7c4800273e0007c13e18000f9f0003e09f133a70003e30000f9f0004e8df18000cc7fc64000f880007c47921f27,
    0x7977c68001f02f870003e05f0e0007c11e4c001e10cc98001f080007c48001f120007c60001f23e100003e0df12f8c0003e24000f837c30001f3c0007c34e79f120003c7800331e0007c13e34f1e000e478002748f8c0007841f3d98f,
    0x1f180007c0be1c000f817c38001f18000f08664c000f840003e09f120007c0be14000f8c0003e47c200009d31e65f180009cf0001f02f850003e780013a0cd8ce7800078f000663c000f817c49e3c001c8f0003e05f1878f0007841f3d98f,
    0x1f06f890003e0df120007c19e64000f813cd800331ff190001e55f06f899ce8001f06f890003e0df120007c60003c200007c1be15f180007c10001f04000f8af850000f817c39e65f0c0007c10001f23f190004e75f0c000f880001f04f8c000663cf4fe10,
    0x3e1c000f817c600027480007c38003e480007c4be39f0e0007c40001f02f860003e1c001f10ccb0000f20f880003e08000f820007c4391e0007c13e20000f820001e64000f857c34e90001c990003e08f32f8b000723fe48799,
    0x1f080007c40001f1c0007c38001f21f0f0003e1df080007c40001f04f890003e2c001c960003e05f080009cf8001f02f820007c7c000f897c53e20000f8e0007c7c000f8c7c13e38001f160003e05f16f870007c3fe3fc96,
    0x1f100007c0ce78000f850003e140007947c80001f18f880003e10000f817c10001f16000f898001f10f840001e5c000f817c10003e1e0003c7be10000f850007c5c000f813cc9e5c001e127cf0001f04f857c58003e27f0f,
    0x7c60001f180007c0be20000f890007c7c000f8c7c48001f080007c20001f02f860007c3c000f817c43e10000f840003e34001f0f0003e15f1af840003e08000faf0003e2df04000cc8fc48000f897c10001f57f0f] = some [] := by
  decide +kernel

theorem sorted101 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 101 / 2 → Q 101 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 50 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 15 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 22 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c101_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 :=
  solve_of_sorted 101 (by norm_num) (by norm_num) sorted101

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol13, LR7.sol31, LR7.sol59, LR7.sol89, LR7.sol101]
