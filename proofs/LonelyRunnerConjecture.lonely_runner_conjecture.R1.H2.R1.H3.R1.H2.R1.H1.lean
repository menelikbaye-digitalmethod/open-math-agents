import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib

section RedScope
-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H1`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 47, 61, 73, 101, 107): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 47 ∧ 1 ≤ a 1 ∧ a 1 ≤ 23 ∨ p = 61 ∧ 1 ≤ a 1 ∧ a 1 ≤ 30 ∨ p = 73 ∧ 1 ≤ a 1 ∧ a 1 ≤ 36 ∨ p = 101 ∧ 1 ≤ a 1 ∧ a 1 ≤ 1) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 101 ∧ 2 ≤ a 1 ∧ a 1 ≤ 50 ∨ p = 107 ∧ 1 ≤ a 1 ∧ a 1 ≤ 2) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 107 ∧ 3 ≤ a 1 ∧ a 1 ≤ 39) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact h1 _ a (Or.inr (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩)))) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact h2 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h3 _ a (⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
end RedScope

namespace ChildH1
/-!
# Eight lonely runners: the prime sieve on 47 (a1 1..23), 61 (a1 1..30), 73 (a1 1..36), 101 (a1 1..1)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
range above and every lift `y` of `a` with one to five even entries and an entry divisible by 8,
some `s` has `s * y i % (8 * p)` in `[p, 7p]` for all `i`, so `s / (8p)` is a lonely time.

Proof. For each tuple the kernel (`mainCheck`, `mainCheck2`, by `decide +kernel`) either finds
`s ≤ p / 2` putting the seven residues in `[p/8, 7p/8]` mod `p`, so that `8s` works mod `8p`
(bitmask rows, vectorized over `a 6` with guard bits), or checks a certificate for every lift: with
`s = Lα + pβ` at level `L ∈ {2, 4, 8}`, the boxes `(α, β)` cover the lifts mod `L` (`liftCheck`;
what level 2 leaves goes to level 4, what level 4 leaves goes to level 8; `okL_sound`).
The sieve is that of Rosenfeld (arXiv:2509.14111), whose theorem the eight-runner case is, with the
setup of Trakulthongchai (arXiv:2511.22427).
-/

namespace LR8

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

/-- Run `f` over the entries of a list on a state, stopping at the first `none`. -/
def forL {σ : Type} (f : ℕ → σ → Option σ) : List ℕ → σ → Option σ :=
  List.rec (motive := fun _ => σ → Option σ) (fun s => some s)
    (fun d _ ih s => match f d s with
      | none => none
      | some s' => ih s')

theorem forL_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ l s s', forL f l s = some s' → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons d l ih =>
    intro s s' h a ha
    have e : forL f (d :: l) s = (match f d s with
      | none => none
      | some s'' => forL f l s'') := rfl
    rw [e] at h
    rcases hfd : f d s with _ | s1
    · rw [hfd] at h; exact absurd h (by simp)
    · rw [hfd] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf _ _ _ hfd
      · exact ih s1 s' h a ha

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

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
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
def zeroBits (T R O G m : ℕ) : ℕ := Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul m R) T) O) G) G

theorem zeroBits_eq (T R O G m : ℕ) : zeroBits T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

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
  rw [zeroBits_eq, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a sorted residue tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one to five even entries and an entry divisible
by 8 has a lonely time `s / (8p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 7, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _ _
  refine ⟨8 * s, fun i => ?_⟩
  have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts: levels `2p`, `4p`, `8p` -/

/-- At level `L`, for `y ≡ t (mod p)` and `y ≡ c (mod L)`, the residue of `(Lα + pβ) y` mod `Lp`
lies in `[Lp/8, 7Lp/8]`. -/
def okL (p L α β t c : ℕ) : Bool :=
  Nat.ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    Nat.ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem okL_sound (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : okL p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyt, ← Nat.mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact Nat.le_of_mul_le_mul_left this hL

/-- The lift bits `b ∈ {0, 1}` (lift `c = u + (L/2) b`) allowed in one slot by the box `(α, β)`. -/
def allow (p L α β t u : ℕ) : ℕ :=
  (bif okL p L α β t u then 1 else 0) + (bif okL p L α β t (u + L / 2) then 2 else 0)

theorem testBit_allow (p L α β t u b : ℕ) (hb : b < 2) :
    (allow p L α β t u).testBit b = okL p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : okL p L α β t u <;> cases h1 : okL p L α β t (u + L / 2) <;>
    simp [allow, h0, h1] <;> decide

/-- The box `∏ₖ A_k` over `{0,1}^n` (bit `b` of slot `k` at stride `2^k`), times `acc`. -/
def goB : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    goB As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def boxB (As : List ℕ) : ℕ := goB As 1 1

def idxB : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * idxB bs

def allB : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && allB As bs
  | _, _ => true

theorem step_lt (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [Nat.shiftLeft_eq, show 2 * st = st + st by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact Nat.or_lt_two_pow h1 h2

theorem step_bit (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [Nat.testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [Nat.mul_zero, Nat.add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft]

theorem goB_spec : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (goB As st acc).testBit (r + st * idxB bs) = (acc.testBit r && allB As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [goB, idxB, allB]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * idxB (b :: bs) = (r + st * b) + 2 * st * idxB bs := by
        simp only [idxB]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goB, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (step_lt A acc st hacc) hr', step_bit A acc st r b hacc hr hb]
      simp only [allB]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem testBit_boxB (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (boxB As).testBit (idxB bs) = allB As bs := by
  have := goB_spec As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at this
  rw [boxB, this]
  simp

theorem allB_range (A b : ℕ → ℕ) (h : allB ((List.range 7).map A) ((List.range 7).map b) = true) :
    ∀ i < 7, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, allB, Bool.and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem idxB_range_lt (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) : idxB ((List.range 7).map b) < 128 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  omega

theorem idxB_range_bit (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) :
    (idxB ((List.range 7).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  interval_cases i <;> simp <;> omega

/-- The boxes listed in `ds`; entry `d` stands for `α = (d - 1) % 128`, `β = (d - 1) / 128`. -/
def masks (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 7).map (fun i => allow p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i))

def orB (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => boxB (masks p L t u d) ||| ih) ds

theorem testBit_orB {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (orB p L t u ds).testBit g = true →
      ∃ d, (boxB (masks p L t u d)).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [orB] at h
  | cons d ds ih =>
    intro h
    have h' : (boxB (masks p L t u d) ||| orB p L t u ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

/-- A box containing the lift bits `b` makes its time lonely for those lifts in every slot. -/
theorem box_ok {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 7, b i < 2)
    (h : (boxB (masks p L t u d)).testBit (idxB ((List.range 7).map b)) = true) :
    ∀ i < 7, okL p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i + L / 2 * b i) = true := by
  rw [masks, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
  intro i hi
  rw [← testBit_allow _ _ _ _ _ _ _ (hb i hi)]
  exact allB_range _ _ h i hi

def maskOf (ds : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => (1 <<< (d - 1)) ||| ih) ds

theorem mem_of_maskOf {g : ℕ} : ∀ ds : List ℕ, (maskOf ds).testBit g = true → ∃ d ∈ ds, d - 1 = g := by
  intro ds
  induction ds with
  | nil => intro h; simp [maskOf] at h
  | cons d ds ih =>
    intro h
    have h' : ((1 <<< (d - 1)) ||| maskOf ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · refine ⟨d, by simp, ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      exact of_decide_eq_true h'
    · obtain ⟨d', hd', he⟩ := ih h'
      exact ⟨d', by simp [hd'], he⟩

/-- The lift bits with some slot `u + (L/2) b = 0` (`u i = 0` and `b i = 0`). -/
def zmask (u : ℕ → ℕ) : ℕ :=
  (2 ^ 128 - 1) ^^^ boxB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))

theorem testBit_zmask {u b : ℕ → ℕ} (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) (hu : u i = 0)
    (hbi : b i = 0) : (zmask u).testBit (idxB ((List.range 7).map b)) = true := by
  have hlt := idxB_range_lt b hb
  rw [zmask, Nat.testBit_xor, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 128 - 1).testBit (idxB ((List.range 7).map b)) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  have h2 : allB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))
      ((List.range 7).map b) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := allB_range _ _ hc i hi
    rw [hu, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

/-- Parity vectors (bit `i` = parity of slot `i`) with one to five even entries. -/
def T2 : ℕ := 170141183460469231713240559637879521000

theorem testBit_T2 : ∀ g < 128,
    1 ≤ (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card →
    (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card ≤ 5 → T2.testBit g = true := by
  decide +kernel

/-- Read 12-bit digits until a zero digit. -/
def readL : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 4096) 0 then ([], n / 4096) else
      (n % 4096 :: (readL k (n / 4096)).1, (readL k (n / 4096)).2)

/-- Level `8p` for the class `v` mod 4: the boxes cover every lift with a slot `≡ 0 (mod 8)`. -/
def check8 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  bif Nat.beq (zmask v &&& orB p 8 t v (readL 128 n).1) (zmask v) then some (readL 128 n).2
  else none

/-- Level `4p` for the parity class `g`; the classes left go to level `8p`. -/
def check4 (p : ℕ) (t : List ℕ) (g n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g >>> i) % 2
  let b4 := readL 128 n
  let U := zmask u ^^^ (zmask u &&& orB p 4 t u b4.1)
  let vs := readL 130 b4.2
  bif Nat.beq (maskOf vs.1) U then
    forL (fun d m => check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) m) vs.1 vs.2
  else none

/-- Level `2p`; the parity classes left go to level `4p`. -/
def liftCheck (p : ℕ) (t : List ℕ) (n : ℕ) : Bool :=
  let b2 := readL 128 n
  let U := T2 ^^^ (T2 &&& orB p 2 t (fun _ => 0) b2.1)
  let us := readL 130 b2.2
  Nat.beq (maskOf us.1) U && (forL (fun d m => check4 p t (d - 1) m) us.1 us.2).isSome

theorem uncovered {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, hT, hO]; rfl

theorem Q_of_lift {p : ℕ} {t : List ℕ} {n : ℕ} (hl : liftCheck p t n = true) :
    Q p t := by
  intro y hy h2lo h2hi h8
  let yf : ℕ → ℕ := fun i => if h : i < 7 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 7, yf i = y i := fun i => by simp [yf, i.isLt]
  -- a lonely time from a box at level L
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      (∀ i < 7, okL p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok
    refine ⟨K * (L * α + p * β), fun i => ?_⟩
    have := hok i i.isLt
    rw [hyf i] at this
    exact okL_sound p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
      (by rw [← hy i, Nat.mod_mod]) (by rw [Nat.mod_mod]) this
  simp only [liftCheck, Bool.and_eq_true] at hl
  obtain ⟨hU2, hfor2⟩ := hl
  have hU2' := Nat.eq_of_beq_eq_true hU2
  rw [Option.isSome_iff_exists] at hfor2
  obtain ⟨n', hn'⟩ := hfor2
  -- level 2
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 7, b2 i < 2 := fun i _ => Nat.mod_lt _ (by norm_num)
  set g2 := idxB ((List.range 7).map b2) with hg2
  have hbit2 : ∀ i < 7, (g2 >>> i) % 2 = yf i % 2 := fun i hi => idxB_range_bit b2 hb2 i hi
  have hT2 : T2.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 7 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact testBit_T2 g2 (idxB_range_lt b2 hb2) (by omega) (by omega)
  by_cases hc2 : (orB p 2 t (fun _ => 0) (readL 128 n).1).testBit g2 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc2
    have := box_ok hb2 hd
    exact fin 2 4 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num)
      (fun i hi => by simpa [b2] using this i hi)
  rw [Bool.not_eq_true] at hc2
  have hin2 := uncovered hT2 hc2
  rw [← hU2'] at hin2
  obtain ⟨du, hdu, hdu'⟩ := mem_of_maskOf _ hin2
  -- level 4 for the parity class g2
  have h4 := forL_sound (P := fun d => ∃ m m', check4 p t (d - 1) m = some m') (fun a s s' hs => ⟨s, s', hs⟩)
    _ _ _ hn' du hdu
  obtain ⟨m, m', hm⟩ := h4
  rw [hdu'] at hm
  simp only [check4] at hm
  set u : ℕ → ℕ := fun i => (g2 >>> i) % 2 with hu
  have hu' : ∀ i < 7, u i = yf i % 2 := fun i hi => hbit2 i hi
  let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
  have hb4 : ∀ i < 7, b4 i < 2 := fun i _ => by simp only [b4]; omega
  set g4 := idxB ((List.range 7).map b4) with hg4
  obtain ⟨j8, hj8⟩ := h8
  have h8j : yf j8 % 8 = 0 := by rw [hyf j8]; exact Nat.mod_eq_zero_of_dvd hj8
  have hT4 : (zmask u).testBit g4 = true :=
    testBit_zmask hb4 j8 j8.isLt (by rw [hu' j8 j8.isLt]; omega) (by simp only [b4]; omega)
  cases hcb : Nat.beq (maskOf (readL 130 (readL 128 m).2).1)
      (zmask u ^^^ (zmask u &&& orB p 4 t u (readL 128 m).1))
  · rw [hcb, cond_false] at hm; simp at hm
  rw [hcb, cond_true] at hm
  have hU4' := Nat.eq_of_beq_eq_true hcb
  by_cases hc4 : (orB p 4 t u (readL 128 m).1).testBit g4 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc4
    have := box_ok hb4 hd
    refine fin 4 2 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
    have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
    rw [← e]; exact this i hi
  rw [Bool.not_eq_true] at hc4
  have hin4 := uncovered hT4 hc4
  rw [← hU4'] at hin4
  obtain ⟨dv, hdv, hdv'⟩ := mem_of_maskOf _ hin4
  -- level 8 for the class v = u + 2 b4
  have h8' := forL_sound (P := fun d => ∃ k k',
      check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) k = some k')
    (fun a s s' hs => ⟨s, s', hs⟩) _ _ _ hm dv hdv
  obtain ⟨k, k', hk⟩ := h8'
  rw [hdv'] at hk
  have hbit4 : ∀ i < 7, (g4 >>> i) % 2 = b4 i := fun i hi => idxB_range_bit b4 hb4 i hi
  set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2) with hv
  have hv' : ∀ i < 7, v i = yf i % 4 := fun i hi => by
    simp only [hv, hbit4 i hi, hu' i hi, b4]; omega
  let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
  have hb8 : ∀ i < 7, b8 i < 2 := fun i _ => by simp only [b8]; omega
  have hT8 : (zmask v).testBit (idxB ((List.range 7).map b8)) = true :=
    testBit_zmask hb8 j8 j8.isLt (by rw [hv' j8 j8.isLt]; omega) (by simp only [b8]; omega)
  simp only [check8] at hk
  cases hcb8 : Nat.beq (zmask v &&& orB p 8 t v (readL 128 k).1) (zmask v)
  · rw [hcb8, cond_false] at hk; simp at hk
  have hsub := Nat.eq_of_beq_eq_true hcb8
  have hc8 : (orB p 8 t v (readL 128 k).1).testBit (idxB ((List.range 7).map b8)) = true := by
    have := congrArg (fun z => z.testBit (idxB ((List.range 7).map b8))) hsub
    simp only [Nat.testBit_and, hT8, Bool.true_and] at this
    exact this
  obtain ⟨d, hd⟩ := testBit_orB _ hc8
  have := box_ok hb8 hd
  refine fin 8 1 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
  have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
  rw [← e]; exact this i hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftCheck p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a6)`, `lo ≤ a1 < lo + n`, `a6 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := Nat.land (Nat.shiftRight T (Nat.mul B 1)) M
  forUp (fun a1 s =>
    let m1 := Nat.land m0 (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
    forUp (fun a2 s =>
      let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
      forUp (fun a3 s =>
        let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
        forUp (fun a4 s =>
          let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
          forUp (fun a5 s =>
            let K := Nat.shiftRight
              (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif Nat.beq K 0 then some s else
            forUp (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                liftStep p [1, a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 &&&
      row p (p / 2 + 1) a6 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5, b6]) ?_ n lo cs cs' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q p [1, b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) b1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, b1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- `mainCheck` for one value `a1` and `lo2 ≤ a2 < lo2 + n2` (`a1 ≤ lo2`). -/
def mainCheck2 (p a1 lo2 n2 : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m1 := Nat.land (Nat.land (Nat.shiftRight T (Nat.mul B 1)) M)
    (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
  forUp (fun a2 s =>
    let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
    forUp (fun a3 s =>
      let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
      forUp (fun a4 s =>
        let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
        forUp (fun a5 s =>
          let K := Nat.shiftRight
            (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
            (Nat.mul B a5)
          bif Nat.beq K 0 then some s else
          forUp (fun a6 s =>
            bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5, a6] s
            else some s) (h + 1 - a5) a5 s)
        (h + 1 - a4) a4 s)
      (h + 1 - a3) a3 s)
    (h + 1 - a2) a2 s)
  n2 lo2 cs

theorem mainCheck2_sound {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a2 a3 a4 a5 a6, lo2 ≤ a2 → a2 < lo2 + n2 → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck2] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun c2 => a1 ≤ c2 → ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 →
      c5 ≤ c6 → c6 ≤ p / 2 → Q p [1, a1, c2, c3, c4, c5, c6]) ?_ n2 lo2 cs cs' h a2 hlo hhi h12
      a3 a4 a5 a6 h23 h34 h45 h56 h6
  intro c2 s2 s2' hs2 h12' c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, a1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have ha1h : a1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra a1 ha1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) a1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, a1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, a1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, a1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- The leaf statement for the sorted tuples with `a 1 = a1` and `lo2 ≤ a 2 < lo2 + n2`. -/
theorem leaf2 {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a : Fin 7 → ℕ, a 1 = a1 → lo2 ≤ a 2 → a 2 < lo2 + n2 → a 0 = 1 → Monotone a →
      a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a ha1 hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck2_sound h (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (by rw [← ha1]; exact m 1 2 (by decide))
    (m 2 3 (by decide)) (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  · simp [ha1]
  all_goals rfl

/-- The leaf statement for the sorted tuples with `lo ≤ a 1 < lo + n`. -/
theorem leaf {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a : Fin 7 → ℕ, lo ≤ a 1 → a 1 < lo + n → a 0 = 1 → Monotone a → a 6 ≤ p / 2 →
      ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck_sound h (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  all_goals rfl

-- p = 47, a1 in [1, 5], 190 certified tuples
theorem c0 : mainCheck 47 1 5
    [0x19509518c08c19409418808818508500000018808800000018508500038918908728308300028908918738318300006703400018708718308318608618f08f18508500007e07d07605600008f08709308608b09008c089096083,
    0x18f08f00000018508500038918919228308300028908909238318300002701400018608609818f08f18508519009018408400007807603600008908309409008808c096084,
    0x18508500028b08b00038b18b00006705400018708718608618408418f08f18508500007603600008a09608608909109508d083,
    0x18508500038918919200028908909200006705400018708718608618408418f08f18508500007603600008408f08709708909109508c083,
    0x18508500000018208209800000018f08f00038f18f00028f08f00002701400018808818608618408418508509818f08f00028e08e00038e18e00003a01300018308318208219509519309318d08d18e08e00007603c03803602c00008308209608808d084095091090089,
    0x18608600000018e08e08209800000019609600000019609600007c01c01400c00008c08b08608509608a089084095087091,
    0x08b09308e08d097084085091,
    0x19209218708708f00000018708700038818818c00028808808c00007e06100018408418c08c18208219109118608618508500007703701e00009808a08608908809509108d09408c083,
    0x18308300000018608600000018208218f08f18508519409419009018808809800006c02c01e00008d08909608608208c084094090088,
    0x18d08d18908918608618508518f08f18408409800001e00009608d08c082087089090094084,
    0x18808800000018308300000018e08e18a08a18608609800005702c01e00009609508d08209708a09008908308809208c094086,
    0x18f08f18a08a08b00000018f08f18508518408409800006b01e00009509108d08308209809308c094090088084,
    0x18f08f18508509800001e00008b08808609608908d09209508c083,
    0x18808808f00000018c08c18a08a18608618408418508509800007701e00009308a08609609709409509108d08c083,
    0x18208200000018508518408400006005c00008309708d087090094085093086,
    0x18b08b18708718508518308318d08d18408408200005400008308d08708b097085093084091,
    0x38a18a00008c08500018c18500028a08a00006606501e01d00019409419309318508518908900000018608618508508200007a05c00008808508b08309308d098087084091,
    0x19709718f08f18a08a18808818908900000018908900038818808c28508500028808818c38518500005602e00018d08d18b08b18408419409418908900000018f08f00007f07d07903f00008d08708c094090097091086085,
    0x08609208a08709708c083089,
    0x08b08700019308300009318300018b18700007307101c01a00018b08b18a08a18308318508500000019609618308318208218e08e00006c06800008708208a08608309708d095084089,
    0x19809800000019709718308300007806800008208c08408e08309608a091087,
    0x18608618408418308318208219609618708709800002800008209208408309608c087089,
    0x19609618308318208209800001800008209208408309608c087089,
    0x19209208d00000018808800000018308300038818800028808800004d02700018b08b18a08a18908918308308d18808800038a18a00028a08a00007302500018208218908918e08e18b08b18708708d00007706f06c06b05700009808208c09509709108708b089085,
    0x19609600000018a08a09808d00000018e08e00000018e08e00007803702701700009609408608308c08709708508b084089,
    0x09008f08308608209708a088092087,
    0x18308300005400008a08608209608c094084092087089,
    0x08409609708e09208a091087083,
    0x18608608500001600009408b08308208c088091087097086,
    0x08608209708c089084091092088,
    0x08b096084092087089,
    0x09709608208809208908708a086,
    0x18208200000018f08f18b08b00007807700008309709108c092090084088,
    0x09308e08c08808508908b08a087097082,
    0x19509500000018f08f18e08e00007c03c00008809209608f084091087093086,
    0x18508518408418308308200005400008309408d085087092093084091,
    0x19409400000018908900038818808e28508500028808818e38518500005202a00018408419409408218908919209218708700007e07d07900009108508a09208f097087086,
    0x09808409709108608a085090088,
    0x18c08c08b00001b00009809609109408608c089085090088087,
    0x18208208300000019709718608618a08a18908918708708b00007402f00009108508908709208409009808a088086,
    0x08508309208408908a098086088,
    0x18b08b00000018a08a08308200000018608600000018608600006005405204400009509308b08508908809808708d086090,
    0x18308300000018608618308300006005c00008608f091089088094085087,
    0x19109118a08a18708708e00000018308318208209700005702c00009208808608409608e08309809108f087085,
    0x18908900039119108c00029109118c00005602e00018d08d18a08a18708719409418908900007d07900008709208d084097091090088085,
    0x09508c088098087084089090,
    0x18908900000019409400029409400039419400005202a00018e08e18908918808818408408219409400000018308308200038c18c00028c08c00005a01300018508518e08e19809818808818608608200007d07a07905c04c00008e08308f09108a092087085098086,
    0x19609618c08c18e08e18d08d18b08b00000019609600000018d08d00028e08e28608618500038e18e38618608500005001b00018808818308318208218d08d18608600007806805805600009308a08808608209808c091087,
    0x18908900039119108c00029109118c00005602e00018d08d18708718408419409418908900007d07900009308b086098091090088085,
    0x18b08b18808818508518408400009300019300006a05300018f08f18b08b19109118308318608609800007c03c00009708a09209508609408308d,
    0x18508500019300009300007304a00018408418f08f18a08a18708718508500007c03c00008a08608909109508308d,
    0x18508500009300019300006a05300018b08b18808818308318608618508500007c03c00009408409508709008b09608c083,
    0x09508b08809009408d096083,
    0x08c09608a089091095083,
    0x09408f08a09709109509608c083,
    0x09108b08f09008d08909408c095083,
    0x18308309708909100003100009008b08e09209108c08a085096083,
    0x18b08b09008f08a00000b00009808409708f08808c09109608b083,
    0x09608a09708909109309509208d084083,
    0x19209218c08c18b08b18a08a08900007300009409308d08f08808e08b08a090085,
    0x18b08b09108808f00000b00009408409709308f08a08c090089083,
    0x08d08a08908708508e09008b,
    0x18508500006a00009809308e08908a08308f09108b,
    0x18b08b08900007100008a09508508309708f09008d08b084,
    0x18408418c08c18608618b08b18508518308309700000018708700000019009000006a03f03b00009708c09109008408f08a09608b083,
    0x09308608809808708f09108e085,
    0x09009608b08608409308e08d085,
    0x09208808a09809308c09508f083,
    0x18408400005a00009308b08309708708608e08d091,
    0x09408508b08309209308e08d084,
    0x19609618408418308309500000018f08f19009009800006a01f00009308f08b08208809509009208909608c083,
    0x18808800000018808819009000007f03f00008f09309708e09608c09208a083,
    0x18c08c09708900004300008a08508e08208809009408308c08d,
    0x08208a08608909109508308d,
    0x09108909008d08e09408308c,
    0x09809109008d08e09408c083,
    0x09509108e09309608d08c083,
    0x19809800000018708708f08800000018d08d00000018d08d00006005b05905300009809008b08208e08d08a08609308308c,
    0x18908908709200000b00008e08809509208608c09608b08d084,
    0x19709719309318508518408400009800019800007e00200018408419309318e08e18b08b18a08a09000007e07d00008308d08808c08a08e087091,
    0x09208908d08408e09408309108c,
    0x08e09408308408709108c,
    0x19709700018600008600004203c00018908918c08c18708718508519709700007c07b00008408f08d08e08c094088083,
    0x19709700038418408600028408418600007c04200019709718d08d18808818708708a19209200003c03b00008808f08d09508b08c091087084,
    0x09408308808709108c,
    0x18d08d09400002600008909808f08809208e08d086093083,
    0x18208209709008900004300008808609608908508e08c08d094082,
    0x09308b08408d08a08708908c090,
    0x18808800000019609619409418b08b18408400007e06e00008f08708609009408e08d08c08b,
    0x09008609308708208b08c08e,
    0x08d08a09408708208e08c08b,
    0x08d08409408708208e08c08b,
    0x08d09408508e08b08c,
    0x08d08708408308b08c09408208e,
    0x19609600009800019800007e00200018408419609618d08d18808818708709000007e07d00008d08e08a08c08b086091,
    0x19609600038418400028408400007e04200018608618508518308318408419609600003e03d00008d09408a09108e08c08b086,
    0x19309318408418b08b18a08a18908918f08f09000003700009509408f08908a09108b08d08e083,
    0x08a08b08d08c08809108508e,
    0x19609618a08a18708700005700009709308d09508f08708e08809108b083,
    0x18a08a00000019109100028f08f09628808800038f18f19638818800007d04100018708718a08a08319109118e08e18d08d00007f03f03d00009008909308e09408d08b084,
    0x18908918708718408418508508300004e00008509608d089094087084090,
    0x18f08f09809400000600009509008408e08308b08708f08c,
    0x18408409809408300000600009609009809108d08908f08c08b084,
    0x19609618d08d18a08a18808818608600018800008800004e01700018608619209218708719009018208209700006005c00009409009508708e08508c,
    0x28708708b00018718300008708300038718718b00007904e03900e00018a08a18608618308308500007600008b08a08f09608708408d089,
    0x19809818708718408400007200009308e08809108f08508d08909708a083,
    0x19109118408418208218e08e18d08d09818808800001f00009009608e08708609108d09708a083,
    0x09309208f08308a08d089,
    0x08a09208c091097083,
    0x08708309209608e08f08509108a,
    0x09708608c08909008d08708a,
    0x09608708c08409708f08308a089,
    0x18608600008200018200003501000018808818708718408418208218608600004003c00008d08909709108c08808a096083,
    0x19509518408418c08c18908918808808700007300008a08708408d09708c088089083,
    0x18708709408200000700008309208908508f08209508d091087,
    0x09708609108c08408309009608508a,
    0x19009018908919509518a08a18308309600000018d08d09800006a03f00008209308308c08709108e08a08508b089,
    0x09308c08e08708508f08208b089,
    0x09808308209108f08708c08908b,
    0x18d08d00000018d08d19409400006005e00009808509109308c08908a08308b,
    0x08e08d09308c08a08308509108b,
    0x19109118a08a18808818d08d08700003b00008d08a09808b08c09208f089083,
    0x09208e08d09308f08c08509709108b083,
    0x08309708f08708508e09008b,
    0x09808508c08a08908b08708208f,
    0x09708908f08509108b08a,
    0x18408400018b00008b00005600f00018f08f18e08e18608618208218408400006005c00008609708909008d08708a,
    0x19009018d08d18908918808818608618708709200003700008d08e08b08809109008908a083,
    0x18d08d18608618308309700000018708718808809200006a01f00008e08c08708208409708808f08b08a096083,
    0x19509518208208700000019409418f08f09600007304e00009808a08608508d08709408808c08b089084,
    0x18d08d19509518208218b08b18908918808808700000019409400000018e08e00007305004f00008309208e08a08d08c08b089088084,
    0x19509500000018208200028308339519509100038318329509519100006700d00018808819509508718208218c08c18908900007006c06b00008b08c08809809208a089083,
    0x18b08b00000019009018f08f18808808700000019809800005d03b02800008f08d08b08908708608a09809208309709108e088084,
    0x18b08b18308318a08a18908918508509700000019609600000018708700006a05603b00009609208409808309708f08e08709308c09008b085,
    0x08c08309108808f08508709008b08e08a,
    0x38818800019608200009618200028808800003a03901000f00019809818508518208208600003800009809108708908509008b,
    0x19109118708719709718308318a08a18908908c00003d00009708309408408a08908808d,
    0x08208a08908f09108b,
    0x18c08c09308308500000a00008909609008e08508f09109208c08a,
    0x18608600000018d08d00028e08e28608618500038e18e38618608500004e01900018508509718608618d08d18a08a18308300006005805600009308b08708f09108a098083,
    0x18c08c18a08a18608618508518308309700003600009108f08c08409309808a08b083,
    0x29409400039419400007f00700019609619409418308319009018a08a18908900000018e08e18d08d18c08c18608618408409400000018d08d00007903002c00009308b08208f08408809009809708a085,
    0x08608509008a08f092087097082,
    0x19109118708718b08b18208218308318608608400006a00009108c08509008609208a08308d088097082,
    0x09509009208a087083086097082,
    0x09108d08608a09208c088097083,
    0x09408409608f08208d089,
    0x09509108d08b088097086082,
    0x18708709609208d00005100008a08809509209008b08708908c083,
    0x18808819209218408418c08c18908918308309500000018f08f00000018708700006605f05d00008b08a08d08708809209608908c083,
    0x18708709208d00005100008e09708908809408c091087083,
    0x09608d08809108e08a093097083,
    0x09209008f08408b08608708d089096082,
    0x09609309108908809708d08a086082,
    0x09309508c09208f08208d089,
    0x19109118908918408409500000018f08f00000018308300006604f03a00009108e08808408308709208a08f08208609708b08d089,
    0x08809009609709308d089086082,
    0x08d08808709108e09609308609708a083,
    0x18508500000019409400038218209738518500028208219728508500004e01900018308309518508519409419609618c08c00006005805600008a08f08908c083096092087,
    0x19409418408418c08c18908918508509500003600009208808a08908c08609608b087,
    0x19709718308318808809500005a00008809709608f08709208308a,
    0x09008709609708608a,
    0x08e08b09508808d097091086082,
    0x18208208608300002200009208d08b08a08c08708e082091,
    0x08f09408908808d08a08e083,
    0x08a08309708b08609508408d091,
    0x38a18a08708300028a08a18718300004e02c00019309318908918708718e08e18808819009000000018608618208209300000018208200006705c05400008f08808508d08a09408e08708c091083,
    0x09408508e08308b08c091087,
    0x08d09108909708e094088087083,
    0x09408e08b084095083091087,
    0x18808809000004700008f08c08909108608808d08708a08e082,
    0x18d08d000037000097089088098095087086082092,
    0x08809708608208d087091092,
    0x18208209508608300001200009708a09408609609108709208f082,
    0x09309008708a08308e08b09108d088,
    0x08f09409809308d089083092,
    0x19309300000018a08a19809818608619209218d08d18708709400000018208200006c05d04c00009408f08308208a095092091087086,
    0x09308508e08308b08c091087,
    0x09809208c08609708e08508b08a088087,
    0x08408c09008a092088,
    0x09208a09109008808d08908c082,
    0x09009708609108308808f08a08d,
    0x09008508d08809208908c08a087,
    0x18a08a18908918408418208218608609600007900008608908d08b09009408c083088,
    0x18508500000018508518408400007805800008b08f09409109008a08908808d,
    0x09608f08e08508c08a087,
    0x19709718708718a08a18608619209218c08c09600003d00008a08609009208908b08c083088,
    0x09808909608b09108608a09208c,
    0x08e08709108608a09208808c,
    0x09308a08808b08709208f082089] = some [] := by
  decide +kernel

-- p = 47, a1 in [6, 23], 160 certified tuples
theorem c1 : mainCheck 47 6 18
    [0x09409608908b08a087097082,
    0x28508500018d08c00008d18c00038518500003602c01600c00018f08f18d08d18808809800003f00009308a08808e08c08b089097082,
    0x09508809308b08a087097082,
    0x19309318308318208209600000018b08b00000018d08d00006a05603b00009308e08609108c08308808708b08d08a089097082,
    0x08f08908d08b088097082,
    0x18c08c18908908400028508500008f18d00018f08d00038518500005604c01600c00018a08a18b08b18808819809800007b05f00009208d08b08708808c09709308a082,
    0x18408419309318908900005b00009108f08609808b08309708808d08a082,
    0x08f08508c08d08809108e086097083,
    0x19409418508518208209500006400009809208308708b08f08a09708d082,
    0x19109118508518308300005600009408c08809308e086089096087092082,
    0x18408409500028408400038418400004702400018f08f18808818b08b18708718208218408400000019409400000018508500038518500028508500004801500019409418c08c18908918208209518508500006806605c05805400008f08808708309608c08b08a093082,
    0x19409400038518500028508500005001d00018908918608618208218508519409400005c05400009108d08708a09308b08f082,
    0x38518500028508500007b02a00018808818408418208219309318908919409400000019709718608618308308500000018608600005403e03600009509209108208f08b08309308a08d089,
    0x18308308500000019409418508518408419109118d08d09500005e03400009209008909108408e08708a09308208f08b,
    0x08d08708e09708409108908f093086,
    0x19409400038a18a09000028a08a19000006802d00018908918308318208219409418508500006c04c00009108508308e08a09309208f082,
    0x18c08c18208218b08b18908918308300000019409400000018308300028308338218200038318328208200006804d00018d08d18c08c18308319409418508500007c06c05c02c00009008608d08209808c08b08a08f087,
    0x19709718608618408400009818600009008f00019018f00019808600007807404504100019109118708718508519409400003e03800008f09108d08808608e08b09608208a,
    0x18f08f18d08d18808818208218708718608609500002e00008808609609208d08708f09108208a,
    0x08509709108609208e08f08a,
    0x18e08e00005600009108d08809609208709708608a,
    0x28808818900038818808900007402700018308318908918608618f08f18208219509500000019209218a08a18408418308309800000018a08a00005603f03d00009609308308d08808708f08e08908b082,
    0x19509500038418400028408400005001b00018808818708718208219809819509500005805600008309708c08808f08e08b087,
    0x18e08e18308319309318a08a18708709600003600008d08908409308c08e08b08808a087,
    0x09709109308c08308a09208b088,
    0x09709408808f08e08608a087,
    0x08708e09708908b082,
    0x09608708f08e09308208b089,
    0x09008c09108b08f08708e082,
    0x18908909108800000b00008c08608309708708208b08908e,
    0x08608309708808f08b08708e,
    0x08308c09008f08b087,
    0x08908c08308808f08708b,
    0x08c09108a08208e087,
    0x18c08c18808818508518408400018500008500004801b00019809818408418b08b19709718f08f09600006005e00009108308a08709708b08208e,
    0x19509500008500018500004b02800019809818a08a18308318208219509500007006e00008309708808f08b08708e,
    0x19409419009018e08e18308318508500009000019000004c01d00018508519809819309318f08f18d08d09500006005800008e08d09109708f08208b,
    0x19209208e08a00001900008709108808d08908208f09208b,
    0x09408f09809108c08b08708e082,
    0x08309208e08d08b08c08a082091,
    0x18908918808818608618208218308308400000018808800028408408200038418418200003401000019209218508518208218b08b18708719609600007407303d00009008d08a09708308c08b09108708e082,
    0x09709109408f08808d09808308e,
    0x08d08c09108b09709208a083,
    0x08f08308a09408d08e088089086,
    0x08208f08e08d08c085097091086,
    0x19309319009018f08f18e08e09618d08d00002e00009409309208c09708f08e09108b083,
    0x08d09408c08908a087085088097086,
    0x08308c08e09008b08708208a08d088,
    0x09209708908708508808b08a,
    0x08b08509509708808f08e086087,
    0x18a08a00000018508508300028608600038618600007202500018908919209218f08f18b08b18208208300000019109100028a08a00038a18a00007d04100019109118f08f18e08e18708708318a08a00007d07605603f03d00008808509409309008e08d08908b082,
    0x08b08709609308f082,
    0x09208208b08d08f089,
    0x19509519109118c08c18508500009600019600006a03300019009018508519309318408418308309400007c05c00008b08309308e08908d08808f,
    0x09708308c08208908f08b087,
    0x09808c09108b08f08208e087,
    0x19509500000018608608508300000018b08b00000018b08b00007c05a05904a00009809508c08808209108f08d09008b092,
    0x19409400009000019000006800d00018908918208218608618508519409400007006c00009108f08a09308d08208b,
    0x08908b08708a09308208f,
    0x09108908508708e09308208b08f,
    0x08f09108808a09308d08208b,
    0x09509308c08b08409208908f,
    0x08708409008b08209308909208f,
    0x18308300000018308318c08c00007003000008908509008408209708e08708f,
    0x19309318608618508518408409518308300004c00008c08e08408308d08209308f09108b08a,
    0x08708209308b08308e08d088,
    0x08408f08308e08d09108609308b,
    0x18608609708b00001900008a08e08408309208909308608f,
    0x08c08608708e08d091,
    0x08b08309709108408709008e08f,
    0x09708308c08208908b08708f,
    0x19409400019000009000005503400018c08c18508518308318208219409400007806800008a08908c08609608f08b087,
    0x09308a08c08b08408908f092,
    0x19409418908918708708200000018508518c08c09500007901800009809008808508308c08209708a09208f087,
    0x18d08d00029809818500039819808500005001b00018808818308318208218d08d18608600005805600008a09308309409808f08708e082,
    0x19509518608618208200003a00009408408308209308d09108e08b08a08f087,
    0x38918900018f08600008f18600028908900007c06103c02100019109118e08e18d08d09400005c00009108908608709608508b08a,
    0x18d08d00008800018800004b02800018808818308318608618208218d08d00007006e00008a09108708b09308c098092083,
    0x09808609709109208308b08f08e087,
    0x09608908708508808b08a,
    0x19609619309318e08e18a08a08200000018508500000018f08f00007905402e00009808408309309209108208808508f09708e08b08a,
    0x18308308208600001200008b08a09408808608709509808f083,
    0x18608609708b08700000d00009108309708208c08f09208a098086,
    0x19809819409418e08e18a08a18708708200007900008a08309109208d098097087086,
    0x18308319409418908919209218e08e18a08a08200000018508500000018608600007905805600009808208b08608309708708f09208a,
    0x18e08e18408419009018a08a18208209600005600008e08c089086092088094090082,
    0x18a08a00003d00009208808709409309008908c082,
    0x18508500000018c08c00000018608619309318908919409418a08a18208209600006c06a05600008e08809708c08608909008d094082,
    0x09208908509808c08808308b08a087097082,
    0x19809800000019509500038718718a38418400028708708a28408400004e01900018208219809809619509519409419009000006005805600008d09008208b08c089094088,
    0x18508518308308400000019309319009018d08d09600004c03600008f08e08b08708609608508209409008d089,
    0x09409208d08a08508308b089086088097082,
    0x19309318b08b18908918708718c08c18a08a08400006d00008908709308c09408d08a088082,
    0x08b08908808c09408a08d082,
    0x18408400000018d08d18a08a18908900007e07d00008709408c09308d08308b090088082,
    0x19609618508519409419509518608600000018608600000019809800028608628208200038618638218200006602c00018f08f18508518308319809818b08b00006005c05004f00008c09308f08b08309409008d082,
    0x19209209800000f00009508e08d08708609408308c09208a082,
    0x08308d08b08709208a08808c089082,
    0x18e08e18d08d18a08a18908918308309319209200006d00009809009208308908d08a088097086,
    0x08808909408308a08d,
    0x08909809408a08409709208e08808c086,
    0x08c08208909009809108b083088,
    0x09308d08a08708908c082090,
    0x08b08808a08e09008209308408f089,
    0x18808809208a00000d00009308d09708c09008a08908f088084,
    0x18308319609618d08d00001f00009408f08609209108a08c089087090082,
    0x19509500038818818500028808808500005801d00018808818708718208219809819509500005c04c00008d09408309108808f08908b087,
    0x09008209508e08508c08a087,
    0x18608609600028508500038518500004602400018b08b18608618e08e18708718208219309300000019509500000019809800029809800039819800004800d00019509518a08a18708718208209619809800006806705c05004c00008b08608c08d09009408e08808f087,
    0x19009018708718908918d08d18208200000019509500000018d08d00038718718538418400028708708528408400006804d00018b08b18a08a18508519809819509500007c06c05c02c00009209008509808f08908c08b088,
    0x18b08b00003700008309708608c08909008208a092088,
    0x19709700000018e08e00000018f08f18d08d18808818708709000007204f03b00009209109008c08d08309508608e09708808a087082,
    0x08f08b09808609709108309208a088,
    0x09708a08309209108908b088,
    0x19709709500001400008208d08608408b09208f089097091088,
    0x19409418208218308300009409100009718b00019708b00019419100005c05400f00700018e08e18608618508518408400007a05e00009708e08c08908609408f08a088087,
    0x09108f09809408508808c08e08a087082,
    0x28208209100009718b00019708b00038218219100005c05400f00700018808818908918608608400005e00008808608508f09408e08208a087,
    0x19609600000019109118b08b18a08a00007f03f00008608909209008f09808b08c083,
    0x19309318f08f18208200005a00009208b08908308d08408a087088086097085,
    0x18b08b18708718608618208219309300008b08500028208200038218200018b18500006506103803400018b08b18408418308319509500005f05800009208608309708b09108e090087088,
    0x08808708f08e09308208b089,
    0x19509500018500008500005c01500018408418d08d18708718508519509500006005000009008c08b08209208e088094084,
    0x09808e08c08809408408208908708b,
    0x18808808e08c08a00001500008308d08a08709408b089088092084,
    0x19609618408409000003700009709308a09408609108808c08e082,
    0x09709509808309408a092091086,
    0x09809008209708908c08608e088,
    0x18a08a18308319709708c00003d00009708808a08409408908b08208d,
    0x19009000000018808808409700000019109100000019109100007f07907103900009509309009209108c08d08a09808e082,
    0x18408400000019509519009000007c06c00008408f09808808309408208e,
    0x19709708400000019309318208218d08d18a08a18808809000007a02f00009808d08a08708909408309108c08808e082,
    0x09709108908f08b09409808e08d08a083,
    0x28208200008b08500018b18500038218200006506103803400018b08b18508518308309500005800008309809008c09208408e088,
    0x09808a08209708908c08608e088,
    0x18408409700038818800028808800007d00500018708718208218e08e18c08c18808818908900000018608600000018d08d00028608600038618600004e01900018d08d18808818308318208209718608600007d07905e05805600008708409109608a08308c09808e082,
    0x08208a09809108b08308e088,
    0x19409418908918808808200007900009709508f08b08609809108e088085,
    0x19109100019700009700007f04100018d08d18708718a08a19109118c08c08300007f03f00008c09509009208f089082,
    0x19718900038e18e18800028e08e08800009708900007f06105f04100019509518c08c18908909100003f00009808c08a08d087082090,
    0x18a08a18808819209218508518208218608608300005600008e08609808b09508709208908c090082,
    0x09808800009708900019718900019818800007f06103f02100018c08c18908918808819109100000018b08b18908918508518608618408408300005f05000009508908a08508c09808d087082090,
    0x08e08208908c09108808f087,
    0x18a08a18908918608618d08d18208209700000019609608600006a05800008809508909109408b08f08e08c087082,
    0x09208b08609109408208e08c087,
    0x19709700000018208208609600000018c08c00000018c08c00007c06406304400009709508409308c08309209008808708f,
    0x19409418d08d18a08a18808800019700009700007f04100018a08a18808818908919509519209208300007f03f00008709508c09608f089082,
    0x19109100019700009700007f04100019209218f08f18e08e18a08a19109100007f03f00008409408e09308d08908b082,
    0x08708309008808409208f089,
    0x19109100028808800038818800007f06100019009018d08d18708718a08a19109100003f01f00008c09508b09009208f089082,
    0x19109100039019009600029009019600007f06100019209219109118e08e18d08d08318a08a00003f01f00009408c08a08709009208f089084,
    0x19009018208219309318f08f19109100000019109100000019409400028f08f09628808800038f18f19638818800007f06100019509518e08e18708719109118a08a00004003f03801f00009708c09508f08808e09008208b089,
    0x08409509009808708e08208c,
    0x18a08a18908918508518408419809818708708300004800008509608d089098087084090,
    0x18308300000018908918708700007805800008508409808d09208a08908c08b,
    0x18d08d00018800008800004c01700018b08b18a08a18608618508518d08d00006005e00009509009808708e08208c,
    0x38618600028608600006800f00018908918608618408418b08b18208218d08d00000019309318508508600000018508500006a05805600009709308f09508e08c08908b087098082,
    0x18d08d00028608600038618600005001b00018b08b18a08a18208218608618d08d00005805600009509109009808c08708e082,
    0x18d08d18608618508509700003600009609208f09108909808c08708e085,
    0x19709718e08e18b08b18708718908908200000018f08f09400007903000008a09308b08608809808408e08c097085] = some [] := by
  decide +kernel

-- p = 61, a1 in [1, 2], 91 certified tuples
theorem c2 : mainCheck 61 1 2
    [0x08408c08b089095091,
    0x08308e08b09409308d,
    0x08208d09108a09308b,
    0x18208208509f00000018208208509f00000700600008209208f08e08a,
    0x08208d08f08b08c089,
    0x08208c08d094089090,
    0x38618608828408400028608618838418400006703400018908918808818308318d08d18608600000018908918d08d19409419009000005600f00009d09708908708509b09a09008b095084,
    0x38618619728408400028608609738418400002701400018908918308318608618508508218d08d00000019409409e00000019109100003601f00f00009d09809308709609c08409108c09508b085,
    0x28408400038418400006705400018908918708718508519309318608600000018f08f00000019109100003602c00f00009d09a09608708309008c09508b09b085,
    0x18f08f00002c00009d09008908508c08b095,
    0x09e08909108408c08b095,
    0x08709d09008408c08b095,
    0x08809d09008408c08b095,
    0x09c08508a08c09609108409b09508b,
    0x18708700000018408400007c06c00008209009608908f08c08608509c095,
    0x18908900000019709700000019809800007703702c00009d08c08308208808409909608a09109508b,
    0x19809800001c00009d09008c08608a08b096,
    0x09908d08809c09809609209a090084,
    0x09609909b09a08808c095098091087,
    0x09a08a08f08408b089096,
    0x08808c08209c09408a098086,
    0x38a18a08f28608600028a08a18f38618600005602e00019109118808818508519909918b08b00000018608618508508400007902400009209108408d08908c09e08a095096087,
    0x09b08f08909e09a08608b,
    0x18408400000019e09e00007805800009f08e08808c08509d09a08908309208b,
    0x09a08309b08f08c08909e08e08b086,
    0x18508500000018c08c00000019409400006e06d05700009f09d08f08209c09a08d08c09b08908b086,
    0x19209200003700009d09a08f08909b086095,
    0x08908608808308209f09d09509108a085,
    0x19909908600000018708718e08e08208600005601600009e09308509a08409708908b,
    0x18e08e08218608600000019909908600005601600009208509e09909108308b,
    0x08c08b08509509708a,
    0x08c08509709608b08a,
    0x08c08509709608b08a,
    0x09808b09708509508a,
    0x08509e09809608a09108308b,
    0x08c09d08908f08308b08a,
    0x08c08508909608b08a,
    0x09908d08209f08f08909608b08708c08a,
    0x08308c08a08b089096,
    0x09e09d09b09908309408908c08b08508a,
    0x09b09808509709508a,
    0x18e08e18208218808808500002a00009b09809208a08609408b08e08909e083,
    0x08e08209608d09e08b086089,
    0x08e08708309c08609a08508b089,
    0x09d08708509908409b08f08608b089,
    0x08500018500006601400019d09d18d08d18e08e18c08c18a08a09000007700009a08209c09909e08c08e08908b086,
    0x08f09e09a09808608b,
    0x08f08b08508309609308209508609e092089,
    0x19409409c00000018d08d09d00006301b00009908c08709809a09408909609708d084,
    0x09809b09309208709e08a088089,
    0x38a18a09228608600028a08a19238618600005202a00019109118508518b08b18808808319909900000019809808400000019e09e00007903402400009809208408d08e08808709e097096095089,
    0x09808b09908709608a,
    0x19409400007b00009e08908d09609508c08b08809b083,
    0x08309809608a08b09508808c,
    0x09608b09508a09808808c,
    0x09708908509308709509409e088,
    0x09a08a09308208909608b,
    0x09209a08b08909608e08f08709d082,
    0x09b09a09208609509808e08208a,
    0x08b08c08908709608a,
    0x09b09008b08909a09809508a08d082,
    0x18f08f08400000018808819009008409a09b00004404200008b08209908609508908a,
    0x28708700038718700005602e00019109118808818608619a09a18b08b00000019d09d00000019e09e00007904c02400009709208d08209108509e08c09609508a089,
    0x09009300000700009808508908c08b,
    0x09a09808b08c085089,
    0x08409c09308908509708b,
    0x08a09f08e08409509608c,
    0x09509608a09908c087097,
    0x08a08f09c09e08b08d082096,
    0x08e09708809409c08b08c087,
    0x08d08209e08a087097095096,
    0x09608a08b08c087089,
    0x19509509000006900009308709808509f09709508a08e082,
    0x08c08709708b089096,
    0x08c08709709608b089,
    0x08209509608c09808a086,
    0x19b09b18808818608618308318208200000018e08e00007802f00008b08209f09508e08608c08a096089,
    0x09508a08c08509e08b091084096098086,
    0x18308300000019e09e18308300007006c00008b09709509808e08c08808a,
    0x18408400000018708700006005000008508308909708b09109f09d094088,
    0x18d08d00002700009909509f09008808a08609608c,
    0x08f09e086087097095096,
    0x09909008608209608a09708409f08f089,
    0x08509f09108209709508a,
    0x08f08c08609f09509608508a,
    0x38818808628208200028808818638218200006703400018908918708718308319009018808800000019909918608618508500005602a00009909808d09308609208f08e08a09f082,
    0x19509518a08a18908909e09000000018208200007504c00008a08608209609109f097095087,
    0x18308300000019909918508518208218308300007006c00009208808508209f08e08908a,
    0x08a09809508709608c,
    0x08d09e086087097095096,
    0x19d09d00004c00009c08d089086097095096] = some [] := by
  decide +kernel

-- p = 61, a1 in [3, 3], 227 certified tuples
theorem c3 : mainCheck 61 3 1
    [0x19509509408b00000019509509408b00004504300009509b09a091084,
    0x08f09b08c08b095084,
    0x08c08b089095091084,
    0x19c09c18808818408409f08600000019109100006a05700008409709408808e09c09008b083,
    0x09509008b09408e09c084,
    0x08b09d09408e09c084,
    0x18e08e08600002a00008709d09109408b08408e09c083,
    0x09e09b08c09709c09d091095084,
    0x19609600000018c08c18b08b18a08a18908919609600007f05f00009b09409509309809108b084,
    0x19609600000019f09f08200007f05f00008e08b09c09d093099091084,
    0x08908c08b095091084,
    0x19509508900000018408408800003302a00009309208709608909508409109a08b083,
    0x09d09708709b08609508d09a089083091,
    0x08f08908509208c08b095,
    0x18608600007c00008f08c08309608708e09508409108b09c085,
    0x18608600007c00008c09609108908708308e09509008b09b085,
    0x18608600007c00009b08c08908309c09709508b088098085090,
    0x08d08708c09609508409109b08b083,
    0x09709609408c08708508409b09908b083090,
    0x08800018800007304a00018508518d08d18908918708718608600003c00009108408c08808309609b09509008b,
    0x09409108f08e09c09508b084,
    0x09508b00000018608600006103c00009509108e08a08609408c09609c090084,
    0x19509508b00006100009408709808d08308a095091,
    0x09809308908b09c09608708c084095091,
    0x18e08e18908918308318808818608600007c00009308a08509509409908b084091,
    0x38418400028408400006a05300018c08c19309318a08a18808818608600003c00009408309309a08908508b095090084,
    0x08c08508908b095090,
    0x08f09c08c08b095084,
    0x08c08b089095090084,
    0x08a09008c08408b095,
    0x09608b09509b09a091084,
    0x19309300003c00009d08508309809609108f09408a08e09c090084,
    0x09d09308c09408508308a095098084090,
    0x09d09609509108909b09409009a084,
    0x19509508b00006100008a09409a090084,
    0x09d09509c08908508309108b09409a084,
    0x09d08d09b095091084,
    0x08b09108f08d09609009b084,
    0x09d09808309408708e08a095091,
    0x08b08308708c09609b084091,
    0x09508b09608509308a083098084091,
    0x09208c08608709d09008d08a091095,
    0x08d08608508a09208709109d08c084095,
    0x09609308c08b09409508509208f08a09008309a084,
    0x09609308a08509508909408409a08b083091,
    0x09d09609308f08609c09a08409108909509008c083,
    0x08d09d08a08b084095091,
    0x19809818408419009009609308b00006100008f09c08e08a09108b084095,
    0x08e08d08908708409d08b08a095091,
    0x08c08b09708f09009b084,
    0x08b08c089095091084,
    0x08b09f09b09a095084,
    0x09608b09509b09a091084,
    0x18508509c00000018308309c18e08e09408b00007106100008a08909e09008c095084,
    0x09d08708408c089095091,
    0x09209008709608c09508f08b08309b084,
    0x09b08508b09a084089095091,
    0x08a09109508b09409a084,
    0x08a08309409809508b084091,
    0x08f09308e08508b09c095084,
    0x09518e19408b00019508e09418b00007104100018a08a09f18d08d18408408b09500003100008e09208609c08c096090084,
    0x09019618e29309328b08b00019009608e29309328b08b00007104100018a08a09309a09b09008400003100009208e08709b08d09709c08f085,
    0x09209008f08a08609b08508d09d084095,
    0x08c09108f08909609008608e09c084,
    0x08f08909109c09409a084,
    0x08b08909509b091084,
    0x09c09808d08508408309509408b09608908e091,
    0x29109108d19408608700029109118d09418618700000d00600019009009f09a08209808600000a00008909408b09809508509109c084,
    0x08808408a08509c09008f09608c,
    0x09d09709508c09408509808a096084090,
    0x08a09608809c08e084090,
    0x08d08b08909709b091084,
    0x19b09b18508509708b00000018308300000018708708800006305403e00009809409208908309608509509008a08609c08f08e,
    0x09d08709008a08508f08d095,
    0x09408509508e08a08909008f09c083,
    0x19b09b18308318f08f08900007100009c08c08a09308b09509b098091085084,
    0x09408509b08f08909508e09208c083,
    0x18908908a09700000019609618708709f19909900003701e00009609108409908808f08e08c09b08b083,
    0x09908f08809208b08c095,
    0x19e09e00007800009009608d09209a08f09508b08709b084,
    0x09908d08808509208b08c095,
    0x08d08908509208b08c095,
    0x08d09c09809409009a084,
    0x09809908808700000600008a09209109809408809009a084,
    0x09b09909209008609808d08f08b085095,
    0x18a08a09f09d00001c00008b08508208c08609b09508d084,
    0x09008708409909709309508808e08c09b08f086,
    0x09608f09108e09a09c086084,
    0x08709009a08b08409508e,
    0x09008d08608c09c08908509508e,
    0x09209108a00000d00008b09a08508409508e,
    0x19b09b08318b08b00000018e08e08b00007907100009a08908409e08c085095,
    0x09509209a09808e090086084,
    0x18908919709708200006700008e08908309a09209609508c084,
    0x09408708608d09808e08c09008f09c083,
    0x18a08a18408408808700000e00009008c08508f08909f09408a08e095086,
    0x18e08e08b00000018408419a09a08308b00007907100009a08908408c087092091095,
    0x08709909309208e08f08a083,
    0x08a08708c08b095090,
    0x08a08c08b095084090,
    0x09908209208b08909608f09b091090084,
    0x09809208209108d09509008f08a087,
    0x08508308409a09209509008f08a,
    0x09909208509109509008f08e08a083,
    0x09509309208409909008f08a083,
    0x09608c08209e094092085099091084090,
    0x09809609408708508208a09c08309108908f084090,
    0x09709108f09c084090,
    0x18a08a00004f00009d09808c096092099084090,
    0x09208509908308f08a095091,
    0x18208200006000009008308208f09209908a085091,
    0x09808b08509c08308f08a095091,
    0x18208200006000009a09809208f09008b084091,
    0x09109b09208e08509008f,
    0x09308b09509109208409008e08f,
    0x09b08c09108909608708e08f,
    0x08709208c08909608f,
    0x08b09a09508509008f,
    0x09208408e09b08309008f,
    0x09508309308b09109209a08f090084,
    0x19e09e00003000009a08a09209109509008f08e089085,
    0x18e08e09900000600009308508b09109509209008e08f,
    0x09308b09509109208409008e08f,
    0x08608e08b08a09608f,
    0x18a08a00002700009508509808208a08e09308908f,
    0x18908900007b00009c09409009309909209108e08f08a083,
    0x09209508e08a08309008f,
    0x09209508e08a08309008f,
    0x08a09508409008e08f,
    0x19c09c08500005a00009a09b08408f09008d097091,
    0x09108909409c08e084090,
    0x09709c09b08509108f,
    0x19709708c00000700009109c08409008f,
    0x09209109c08e09008508f,
    0x09208d09508909709108f,
    0x08209c09609508d08609108f,
    0x09809a08600000600008a09508909709108f,
    0x09f09409008d096092084,
    0x09809408208f09308a08709208e,
    0x09709309609508e08b09408c09c090084,
    0x09f08c08b09909808f09609208d094084,
    0x18208200000018308300006005000009609409009309208e08c08b09c08f084,
    0x09109a08e09908f08b096087092,
    0x09509808f08608e092,
    0x08f09408d096084092090,
    0x08d08809108709a084090096092,
    0x08f09909808608e092,
    0x08a08908f09408409008b09a087099083,
    0x19209208600000019809808400002601a00009708d086088084099091092094098087,
    0x19109100002b00008b08a08609409108f08e092087,
    0x19409400007b00009a08d08c09108e08908709909608b08309b088,
    0x19c09c00007e00009b09808d08709a09008c08b08a08f088095,
    0x08f08c09e08908b090087095,
    0x08708408d08c09409609a08e088092,
    0x19c09c00007e00008b08909209808a08f088095,
    0x19a09a18608618508518408409c00003e00008608408908b08508f092098095088,
    0x08409a08d09508f090087092,
    0x38518500028508500005c02200019d09d18b08b19109118e08e18d08d08a00007b00009a09909809409708f08b09b087084,
    0x18908900000019209200028708718500038718708500007c04200019e09e18e08e18d08d18c08c08a19409400005704d03b00009808a09a08d08f09209009508c087084,
    0x08608c09108d095092,
    0x08f09909209109408809808c083,
    0x08b08708d08c096092,
    0x08709808c09409209508f08a084091,
    0x08a09409809109a084,
    0x09108509308908209208f08e,
    0x09508709009908b08308f08e,
    0x08c08709508e09908f09109208a085,
    0x09208b08209509008e09a089084,
    0x08908408308b08709a09509008f08e,
    0x08d08a08509509a084090,
    0x19409408d00002f00009808c08a08509408909608608f099092087,
    0x09a08a09508709209008f08e,
    0x19109108d00002f00009308609109508a08709208f08e,
    0x09608808709209a08408f08e,
    0x18908900001700009509108908408509a08808f08e,
    0x09208609908408d08f08a08b089096,
    0x08d08208909408f09a08e090084,
    0x18608618208218f08f09f08509900001200009408908408209008f09908608e,
    0x09a09508a08508708e08908609608f09109308b,
    0x09509408b08808609009908708f08e,
    0x08709309208b08a09409008e08f,
    0x19109108d00002700008b08709208f09908a094091086,
    0x09808609a09309209908f08a08208e,
    0x19509508d00002f00009a08f09208a09409108608e,
    0x09308e08708609209908309008f,
    0x08a08809309908f08e087092,
    0x19109100003700009509609208a08708608f08e,
    0x18d08d00000018b08b00000018408409b00007f07b05600009809608609a08709908f08e09309208a085,
    0x09408709808a08809209c08d082090,
    0x18808800006e00009108f08e08a08709209009a089096084,
    0x09d09909708509b09209808609308f08d09008e082,
    0x09b09709308909209509108d08208f,
    0x08909508809a09208f08508e,
    0x09509008e08709308909208509b08208f,
    0x08d08909b09508808f,
    0x19709700005700009009509208909b08808f,
    0x09509009209108c08e08f093089085,
    0x19709719109108d00000018208209d09600006d03700009c09309108a09208c08809508f08e089085,
    0x09508609209809108d08208f,
    0x18408409c00003600008708509a09108609209808208f,
    0x08c09309c08508e090,
    0x09109408908709a09208f08e090085,
    0x09509309708d08709009109208508f,
    0x09509308e09c08708b09109708409008f,
    0x09408d08a09308909708e08f084090,
    0x09708519c08c00019718509c18c00003101300018e08e19009018a08a18208208c09700002300009909a08708e09009208f085,
    0x19a09a00000009708c00007601300009709509309108c08509208f09008e09c087,
    0x19e09e00003800009509408b09309208a08409c09108e09008f085,
    0x09008408608a09609408f08d082,
    0x09508709208c09c08a08209108f,
    0x18708700006a00009308808709209908309008f,
    0x09709b09509108d08f084,
    0x19509500007f00008909409209908609809608d08409108f082,
    0x09409600000019509500004303f00009408609a09508409009209808f08d082,
    0x19509518c08c18b08b18a08a00007f00009108c08b09409009b09608d084,
    0x19409409600004300009008a09908f08e08909a094084,
    0x19009008700000018408400039319319c38a18a00029309309c28a08a00007d04100018908919509519209218f08f08518e08e00005605203d00009b09908708c09809608d08f094092091084,
    0x09408a19019600019418a09009600006304100018f08f18d08d18a08a18208209609400002300008809509208f08d09808a082,
    0x28f08f19518a08d18b00028f08f09508a18d08b00006102300018f08f08c09709308d08200004300009008f09908808e08a094084,
    0x18e08e00005600008f08b08a08608c09b084089096,
    0x08a08909409008e09a084,
    0x09008c09f08d096084,
    0x08d09008a09408808e09a084,
    0x09509208d08209908608a09109b08809408f,
    0x08809a09808a08d08409308f091,
    0x08909408f09009b084,
    0x18208209e00000018708700000018a08a18308308509900007b05602600009909309208808508909b08e09a09008d094091084] = some [] := by
  decide +kernel

-- p = 61, a1 in [4, 4], 215 certified tuples
theorem c4 : mainCheck 61 4 1
    [0x08f08909709309a08409008b,
    0x09009d09309a08b083,
    0x08409d09400006100009e08e09b08b083,
    0x09b09a08f09809c09408e095083,
    0x28708700038718700004e03900019c09c18a08a18308318808808600007600009708708408e09c08309008b,
    0x19c09c18e08e18c08c18908918608600000019a09a08700007606c00009308c08409b08d08809009509d083,
    0x19c09c18e08e18908918408408600007600009408708509808409509d09008b083,
    0x09d08f09a09309809108b083,
    0x19209209f18908919c09c18d08d08600003600009d08408808d09b08309008b,
    0x09109409309a08b084,
    0x18d08d08600003600009108309408e09c090084095,
    0x09408e089090095084,
    0x09e09a097089084090095,
    0x09409309809108b084,
    0x18e08e00003600009d085083094099084091095,
    0x18e08e08600003600009808409c08d09409d083091095,
    0x09308909809509108b09d083,
    0x18d08d00001600008708409409108d09c095083,
    0x08909509008c09409a08b083,
    0x08e08909109509d084083,
    0x19709719009018908900000018d08d00007f03600009d09009808d08608f09308e08b083,
    0x08a09e09409308d084,
    0x08d084097089091095,
    0x08309c09400005100009009708508f09508d,
    0x18b08b18f08f09d08900007100009f08a09709109509409309208e08d083,
    0x09208e08c08a09109d08308b,
    0x09009d09309a08308b,
    0x18608600007e00008d08908709d09508b083090,
    0x08c08b084095089090,
    0x09409009d08d08a083091095,
    0x09508909009409a083,
    0x18d08d00004f00009c09608e08d09e09809308c08308b,
    0x08f08c09d08709108408d09c08308b,
    0x09609e09a09308c08308b,
    0x09608c08908708d09b08309008b,
    0x09409309809108408b,
    0x08308d09509408508c08a091,
    0x09508b08308709c09409108d08a,
    0x18d08d00006f00009e09108e08d09c09909509408c08b083,
    0x08c09509608508a091,
    0x09308c09709608308a09108b,
    0x09508a09009409a084,
    0x09509408808e08a090,
    0x09508d09d08408308b08508c08a091,
    0x09209008f08308709d08b09409108e08a,
    0x09609409e08a09109a08c08b084083,
    0x08c09509608508a091,
    0x18b08b00007100009008f08d09b09d09508c08b083,
    0x08709209c09609108e08f08b08a085,
    0x09109d09309a08308b,
    0x09008609609308e08f08b08a085,
    0x08308a09308909108d,
    0x09718208509f00019708218519f00000f00900019509518908918e08e18a08a09f08200000700009708b09009d09508a091083,
    0x08a08608409f09708509508d,
    0x09109308e08309c08b085,
    0x09808308509709508a091,
    0x08e08d09709408b09208a09108c085,
    0x18f08f18508518a08a09808208700000400009509108309009409c08708f08d,
    0x09009d09c08e08309409a085,
    0x09108a09009c09409a085083,
    0x09e09108f08d08908b08c09408a09009a084,
    0x19009000000008209f00006c00700009408209c09008e08309509108a09d085,
    0x19c09c00006a00009d09809408b08908508c08a091,
    0x09d08e08908d08609f08409408b08a09108c085,
    0x09608a08909909d09e09a08b083,
    0x08908e08c09e08d09b08b083,
    0x08f08d09409c08e08409308b,
    0x09409008408e08909e085093095,
    0x09e09609a08e09108c08409208d089083,
    0x09408909109808d092095083,
    0x08f08e09b09a095083,
    0x08409408e09108d089092083095,
    0x08e08b08d09c084094,
    0x09008b08808e09309d08408c094,
    0x09909208e08908508609a09009308709109408c08b,
    0x09008b08e09d093083,
    0x19f09f00000009118908900006005f00008909309a09209608c08608e,
    0x18408400002a00008709409809e09208608b093,
    0x09d095089086096092093,
    0x08a08909209c08d083,
    0x09709108808208e08608b09c08408d,
    0x09809208508208f09509d08808d,
    0x08c08609b08f08208e08509509d088093,
    0x08f08e08b09c084093,
    0x08909108409d08e085095093,
    0x08b09d08e09c09308d084,
    0x08f08a08208609508e09c08408d,
    0x19a09a18c08c18b08b09000007700009c09208a08e09509108908408d,
    0x18e08e18b08b18c08c18908909000007700009c09b08c09809108b084093,
    0x08b09c09b09408c08208d09d08a08e093095086,
    0x09808309008e08509708f09508d,
    0x09b08908d09108e094086095,
    0x08908508308809108d09b086095,
    0x08908c08309108609509d084093,
    0x08d09809008c08e084,
    0x08c08e08408d094093,
    0x08b08d09409c08408e,
    0x08408e089092094093,
    0x08e08b09409308d084,
    0x08e08b09409308d084,
    0x09808708f08c08e08d,
    0x09309d086088096092094,
    0x19a09a08b08300007900009008b08508c08d09309408e084,
    0x18808818708718608618308308200005800008f08b08809c09408408d08e,
    0x09909109508608a092094093,
    0x08609509208d08e094,
    0x18a08a18508509e09200000b000090099096086095092094093,
    0x09e09809909108508408a08908d09308c092083,
    0x08709e09708409608b08c09108a,
    0x09609e08b08e08d09b083,
    0x09109408b08c095083,
    0x09108409408b08c095,
    0x08409608d094089090,
    0x09008b09a095083094,
    0x09a09308c083095091094,
    0x08d08c08b08a09d098088090,
    0x09b08409809509408809008c,
    0x18e08e00006d00008809609308b08c087091094,
    0x09409e09308408b08c,
    0x09308d08408b08a09109408c,
    0x09709409509608508a091,
    0x09e08508409309508b08a08d09208c,
    0x08509308d08a08408b09108c,
    0x09208508a09e08409408b08c,
    0x09208409308608509d09109408b08a08c,
    0x18f08f08900003700009108308209208e08c09008d08a,
    0x09308c08e08f08209208d08a08b09d090088,
    0x09209808809509408b08309108c,
    0x19a09a18408408808700000400008209b09809509408809008c,
    0x09208809c08d09d08b09408408c,
    0x09308b08e08a084090095094,
    0x18808800005400009e09708b086093095094,
    0x08509309608a08308b09108c,
    0x18508500004800008609a08508a09109408b08c,
    0x08b08709909209108e09608608a09e085,
    0x09608e08d08a09108609308b,
    0x09808908809f09508309309d08a08208e,
    0x08b09e08e096086092093,
    0x08409c08608b09b096090083093,
    0x09e09508308b08c09c08a08d094082,
    0x08309208608c09c08a08208d,
    0x09d09109008509409309708d08c08b082095,
    0x08909108409d08c085095093,
    0x08b08409608909108d,
    0x08508b09608909108d,
    0x08b09b08f08a08c08e093089082,
    0x08e08508809709009d08a08208d,
    0x08e08909b09108c09508d083,
    0x09308909209b08c08e09508d083,
    0x08909509409809309209c08d086083,
    0x08508309509709108d094,
    0x08409609108d094093,
    0x097095089091094093,
    0x19719008a29209200009709018a29209200000d00700019509508808f09209108a00000b00008509509308b09a08e097082,
    0x09e08608508d08409509409309a083,
    0x08c089092095094093,
    0x08508a09308908f08c,
    0x08f08e08c08b09b083,
    0x18308319a09a18e08e00003d00009f08308d08c08b08a091093086,
    0x09108508908f09308b08c,
    0x08308b08c08a091093,
    0x08309008d08b08c08e,
    0x19809818308318408418208209e00005c00009608e09509b08b08309308c,
    0x09308909c08d08c08e09b08f083,
    0x09208e09009708308c09409308b,
    0x19b09b00006c00009f08b08a08808209c08609408e09509908d091085,
    0x09608a08f08c08e08d,
    0x08f09508b08d09a08408c,
    0x18d18609509d00008d08619519d00001a01100018e08e09818408418208209d08600000a00008d08609e08c09308b09c097082,
    0x18f08f00000008609d00006f00a00008d08608f08e09509308b094097091085,
    0x09e09608908708e08d09008c08408b094,
    0x09308809108608e09a096082094,
    0x09709308809508209f08a09108e086094,
    0x08b08a08708f08d08c,
    0x08e09208b09708d091094,
    0x18608609d00002200008e09509408a091,
    0x08908809508d097091,
    0x09508b08809408308609908508a091,
    0x09608709e09200000b00008709609508d08c09208a091085,
    0x08b08d08c08709409c08208e,
    0x18608609118d08d18c08c18b08b09800005d00009408d09508c08b084089090,
    0x18208209f00000700009308509a08c08709c08208e,
    0x09108908d09508709409c08208e,
    0x18d08d00004f00009609509e09108a08509308c,
    0x19809800000008518308300007807600008308a08f08b08c09b08408d,
    0x19709709900000019809818f08f18a08a19509500006c03f00009208d09d09308e08c08209408b089,
    0x18a08a00001f00008e09b09008908b08d084094,
    0x08b09808608408a091093,
    0x08908508409d09809308e09508608a091,
    0x08d08c09f08b09808f086084093,
    0x18408400007c00008708209409c08d08c08b08e,
    0x09808708409608c08a09308d089091,
    0x09408809708d09f09508a082,
    0x09309c08508208909109408b08a08e,
    0x09c09208408509609508d08f08a08c,
    0x08a08709008c08e08d,
    0x08b08708c08e08f08d09008a,
    0x09309108d08208a08b09508409408e,
    0x08e09208309609f09508d08608c,
    0x08909609209a08408c,
    0x19209218a08a18708718608618308308200005c00009308b08f09f09608408d08c,
    0x09a08508409509408a08f08d08e,
    0x19009000000019109100000019209200005403002c00009708508308208f08709e09309609509408c,
    0x09408e08509709509f08a082,
    0x08e09408609508a091,
    0x09609208908409f08609509d085093,
    0x18b08b00002d00008d08a09908409f08b08c083,
    0x18508509b00028208238818808600038218228808818600006503200019009018d08d18c08c18308308419a09a00000018e08e00006a05602a00009809308908508309f08a09508e08d09d082,
    0x19009000007800008709d09409308308a08209f08e09508d,
    0x19709719009018808800007800009808808308508209f08c08a08e,
    0x09d08409b08d08508e08b08c08a083091,
    0x18408400006000009c08f08908b09409108a08e,
    0x09608509f08a08309209308c,
    0x08b08a08609f08508e09609108c,
    0x08c086089096092093] = some [] := by
  decide +kernel

-- p = 61, a1 in [5, 5], 184 certified tuples
theorem c5 : mainCheck 61 5 1
    [0x08d09b09d08409008b,
    0x19209200002c00009208708509a09708908308409d09509008b,
    0x18808800000019109100000018208208600007807602c00009308d08509609c09008408b08909d083,
    0x08e08f09c08409008b,
    0x18508509b00003600009608b09d09a08409e08f09508e089083,
    0x18808800007c00009109008f08409209908308b,
    0x18208208600002c00009b09709608508e09209908409108b09d083,
    0x09709a09209908409109d08b083,
    0x08b09e09d092099083,
    0x08f09909309a09108b083,
    0x09f09d09309e099083,
    0x19f09f08600000018e08e18a08a18908918208218708700005c03e00009c08209409109008b093099097084,
    0x18808800005c00009509008309909409209709108d08a,
    0x08509d09108f089084090095,
    0x09109c08f08b097089095090084,
    0x09908f08909d090083091095,
    0x18908909600000018208200000018708700006d06005800009b09908409d09008b097095091098094083,
    0x09609308409908b09d095091083,
    0x09909709008d089083091095,
    0x19209200000c00009808908d09008709d083091095,
    0x19a09a18708718608600000018808800007802c00009008508d08908808309d09509108a,
    0x09809409009709308c09d09108b084083,
    0x09208e09309908a08908f08b083,
    0x09a08d08a08508c09309108409908309208f096089,
    0x09108f096089084093092099083,
    0x18908900007900009c09408909009d09208a099083,
    0x08f09508b09d09209a08a089083,
    0x09c09008408909608b08a08f08e083,
    0x09d08400001200008f09609409708d,
    0x18508509a19109118908918408408700002e00008608b09c08409709308d,
    0x09009608f09f08908409708d,
    0x18a18400008a08400004c01700018308318908918a08a18408408700005e00009708a08609d08908309308d,
    0x19009018e08e18908918208208700005e00009d09408b08a09109909308d097084,
    0x18808800000019d09d18a08a18908909a08700006401e00009c09908309109308d097096089,
    0x09d09308c09209c08f08d097096089084,
    0x18208200007000009908b09008c08909a08509408e08a083,
    0x08d08c09309108b09609209a08a089084,
    0x09109f09909708f08a084,
    0x18808800006c00008d08708309809408908209c08509709509108a,
    0x19c09c18208208618508500000019409409e09900005604c00009f09909809708509308d09508a091089,
    0x08a09d09c09909408e083,
    0x09008908309209108d095,
    0x09f09a088000004000090089091097095,
    0x09308c08909008a09a09409908b083,
    0x09909008a08b09708c09f09b089083,
    0x08d08a08208709d09508b083090,
    0x08509308c08b095090,
    0x08a08c08b084095090,
    0x09508308b08609408f08d09008a,
    0x08309409708d09008f08a,
    0x08f08a09d08409a095091083,
    0x09d09509008308b08f08a,
    0x08f09109e09a08a083,
    0x18c08c00000f00008a09708908c09308f08308b,
    0x18808800007000008209708409609209908308b,
    0x08e09508509708f08a,
    0x09e09509209009908f08a08b083,
    0x09709308f08c08a09108308b,
    0x09708e09509108308b08f08a,
    0x08f09308708c09008b,
    0x08309d08409109509009608b08a,
    0x18708700007c00008609e09609008409a08308a,
    0x19f09f18608618508518208200006000008a08508f09308c09009d08308b,
    0x19809800001c00009f08e08709908509008b08f08a,
    0x18408400003c00009f09809508709d09008c08f08a08b083,
    0x09009308f08c08a09108308b,
    0x09f08708308b08e08f08a,
    0x08c09d09509008f08a08b083,
    0x09e09508f08c09009209909d083,
    0x09509309008f08b08a099083,
    0x09e08a09509108c090096092099083,
    0x09409d08d08a083091090,
    0x08309009709108d08a,
    0x08309709608d089091,
    0x08a09509809109408c08b083,
    0x08f08e09c09809709308408c08b,
    0x09108a08c09208509e08409908308b,
    0x08c08308208f08709d08d08908b,
    0x08e09609008f09208c09108a085,
    0x09308a09209609009e09908b083,
    0x09d09e09309808308b,
    0x08f08509e09908a09108b083,
    0x08d09108f09c08408b,
    0x18208200005800009809408508208e08309709c08b08c087,
    0x09c08c09708a08f089084090,
    0x09c09209009808409109408b08c087,
    0x19d09d09b18908900000018f08f08900004e04d00009009308709708f08c08a091,
    0x08f09309809108408b,
    0x09e08e08309409909008f08508a,
    0x08709408f08d08a091,
    0x09c09609708309508a091,
    0x09608c08d08309c09109008f08a087,
    0x08309609508f08508c09108a,
    0x09409008f08708d08a,
    0x08e09709008f08508a,
    0x08c09509609108508a,
    0x08308d09509408508c08a091,
    0x09409108208d08e08308f09c08b08c087,
    0x08d09708908a09909009408c08b083,
    0x09008d09408b08c08508a091,
    0x08b08909708c09409908a08f090084,
    0x19909918608608400003a00008908808708f08b08308a09d082,
    0x09609308709e08f08508d090,
    0x28308308700038318318700007d00600018b08b18708718608618308318508500007a00009b08408b09509308a09108d089,
    0x08f09109e09a08a083,
    0x08f09d08a09308308d089,
    0x19f09f08819409400000019009009b00002802600009d08409508b08908f08a,
    0x09308309208c08908f,
    0x08c08b09508908f083,
    0x08c09609c09108f08a097085,
    0x08e08909509108308b08f08a,
    0x09909008508908b08f08a,
    0x09308208c08508f08a09608908b,
    0x08908c09300006100008c08e08909608509708b08709d082,
    0x08309208c08f09609d089093082,
    0x08c09d09608508a08909c09008f083,
    0x09a08a09308208909608b,
    0x19c09c18508518808818608618208200007000009408f08909108509209a08308a,
    0x18708700004000008b09909209608f09008408a,
    0x09308a09a09d08508308f09709608b,
    0x08b09308a08c092082089096,
    0x19a09a00000018e08e18508518608618308319a09a00006005f00008b08a09309008908c08e087096,
    0x09309608508409209908908f083,
    0x09508508309809108e09208208f08a,
    0x08509908e09709208208f08a,
    0x09008c08e08908b08708208f08a,
    0x08e08c09609509108908f08a08b083,
    0x09709609308e08f08a09108308b,
    0x08b08e08508908f08a,
    0x09308309208c089096,
    0x09309208708509108c08908a08f,
    0x08209309008b08a08708e08f,
    0x08b08e08508908f08a,
    0x09309208f08b08a09f099083,
    0x19409400007f00008d09a09509209608f089083,
    0x09c08e08509509008f,
    0x08f09009409308309708d089,
    0x08c084095090097089,
    0x09008908a09c08609a094082,
    0x09a08408208f090097091089,
    0x08308a09308909108d,
    0x08408f08a09308d091,
    0x09d09808d08908a09c086082091,
    0x08308a09308909108d,
    0x08d08909108308408f090097,
    0x08608c097096089091,
    0x08f09709a08308a09308d091,
    0x08708300018718300007d01200019009018708718408418308308500006e00009b09009409308708b08a08d089,
    0x09709208d09b08709008908c08308b08f,
    0x08d08a09308f08c095085089,
    0x28208239a19a19500038218229a09a09500006700d00018c08c18b08b18908918208208d19709700000019109109300000018a08a00006b03d01d00009309209108c08b08909408a09a085083,
    0x09809908d09508708e09f08508f08a082,
    0x08d09608f084097090,
    0x08809608b099094082097,
    0x19509508900006d00009209308e08b08a08408d097090096085,
    0x09008709708d09608f,
    0x09c18218e28808828308300019c08208e28808828308300000e00900018f08f09d08608809a08400000600009109409608c09c08a097085,
    0x08c09d097089084090,
    0x19009018408418f08f09e08d08c00001300008e08a08508409109408c090097,
    0x09309108f08909008708c097,
    0x09108c09708409008f,
    0x09109008708c09708f,
    0x18508508300000600009108c09709209908f08508a,
    0x09408e09209909008f08508a,
    0x08e08908409508f08a,
    0x08909e08a08f09f08708d,
    0x18208209f00000700009c09108508f08a,
    0x09909208e09508508f08a,
    0x09209008f08708d08a,
    0x09909409509708f08a09108b083,
    0x08709309609008f08d,
    0x09409c08d08708e09008f,
    0x09409908909508508f08a,
    0x18d08d08700001200009408e09008f08a,
    0x09108c09708409008f,
    0x19809800002000008c09109709409908409508f08a085,
    0x19c08519108300009c18509118300000d00600018f08f18608618e08e18408408308500000a00009c09608209409a08b089084,
    0x08f08c08909009708b,
    0x08708b09c09308c097084089,
    0x18208200000008508300006c00600009008508f08a08209108b08909409a084,
    0x18b08b00007900008b08909409309109209a084,
    0x09d09808808d08508708908a09c082091,
    0x08f09309a08308509108b,
    0x09708d08f09809308c08a084091] = some [] := by
  decide +kernel

-- p = 61, a1 in [6, 7], 347 certified tuples
theorem c6 : mainCheck 61 6 2
    [0x08b08e09409308d084,
    0x19a09a18708709f00000019209200003c02600009f09008508408309d08909a09708709808c08e09208b,
    0x09c09a08409e09008708b,
    0x09d09a08e08c08808409909708d08308b092,
    0x08c08d09808308e092,
    0x08c09808e08f08308b092,
    0x08c08e09c094098083,
    0x08d09209e09808b083,
    0x09809109709408708f09209908b083,
    0x08809e08e08708b09609008d092,
    0x19809818808818208218708708500005c00008c08808609808d08308e092,
    0x09809009208708f09908309308b,
    0x09a09108c08808708309708f08508b086099096092,
    0x08c092099094098083,
    0x18d08d00003e00009309208f08c08708409e09808b083,
    0x08409209e09008f09308308b,
    0x09009c09e08d09709b09908b088083,
    0x18b08b18c08c09709000004900009908f08408909e090087095,
    0x08409c09709000004900009809208c08409009509e094088,
    0x09408d08408909809208f088095,
    0x18f08f00006700008e08d08b092088084098099091095094083,
    0x09708309109508d092,
    0x09609709c094098083,
    0x18b08b18c08c18908900002700009108e08509208c094097089084095090,
    0x08909709c08b08c090083094,
    0x08d084090096092094,
    0x18908909600000018708700000019d09d18508508609f00007702c00e00008d08b08908509708209c09108309409908709508e,
    0x08c08d08e09c083094,
    0x08f08909a090095084,
    0x08f08909a084090095,
    0x09908b08d09209e094084,
    0x09709d086088096092094,
    0x19e09e19c09c08500005600008b08908408209708d092098088,
    0x18a08a09600000019309308918e08e00006706500009709308e08d092099088084094,
    0x08e08a09e09008409d088094,
    0x09409808809708d092,
    0x09308b09d099083094,
    0x09209a095099083094,
    0x19e09e08509a00002c00009208b09809009d093084095099094083,
    0x08b084088097092099083094,
    0x18708718308309a08500004400009809008e08b08c08909509e08708a09d088,
    0x18808800001600008e08208908b08409c097088094,
    0x18a08a09a18308308218608600002400009f09408b09108409e08d08609209308c,
    0x08c092099094098083,
    0x09209009d08b08708c09e088,
    0x19909908409c00005600009c08908508309609208e09009309e082,
    0x08a09c08909d093083,
    0x08f09108a09309e083,
    0x19909900006a00009b08e09208309108a093,
    0x08d08308f09508e089,
    0x09208f08508c08908e,
    0x08d08f08509508908e,
    0x08d08f08509508e089,
    0x09608f09e09508909908308e,
    0x09908909609308b08f08e083,
    0x08a08d09808309208e,
    0x19b09b00007000009808d09308a08f08e083092,
    0x09208c09808e08f08308b093,
    0x08f09509809208308e,
    0x09808809409308a08f08e083092,
    0x09408908808a09308f08209208e,
    0x09609208a09308e08f08b083,
    0x09b08c091089096099093092083,
    0x09b08509108a093092,
    0x09009908609208f08e08b093,
    0x19809800000019009000004003f00008608b09608f08e08a09a08708c092089,
    0x08e09308d094084089,
    0x19109100007000008c08608309e09308908408e,
    0x18708718208208600000018e08e00005c03300009f08c08a08609d09a08b08709908208f09208e089,
    0x08208e093092094089,
    0x08d08f08508909509309708e,
    0x09408a08608809e09308908408e,
    0x08b08809409909808609208909308d082,
    0x09909209808e08d08408308b09108a093,
    0x08709e09208608f08b093,
    0x09709d09309408a08d090082092,
    0x19709718408409d09900000a00008708509f09d096094090082092,
    0x19b09b00007000009808f08308209108d08709e09308a092,
    0x09909108409408e09209808308b093,
    0x08e08d08509108c08f089096083093092,
    0x09409108608a093092,
    0x09808908808408a09209908b093083,
    0x08309409108a093092,
    0x09808309209308f09d08709908208e,
    0x18708718608618508509b00003800009808209608908d09309208e08f08a,
    0x18708709b00002800009608208709808c08e08f08b093,
    0x18808809b00002800009e09a09608408208a09008c09f08b08f08e083,
    0x09a09009609308708a08e08f08b,
    0x18408400005600009908209408909e08609309608f08e09208a,
    0x08409008f08a09708d,
    0x08e09e08908309d09008208d,
    0x09509d08309708d089,
    0x09608309709409308d,
    0x08e08608a093094089,
    0x09009808508e09309508f09708d082,
    0x08f08808608b08409d08909708208d,
    0x18b08b00007300009609008b08a08408908f08209708d,
    0x18708700006000009b09708209608608e09d09908d092089088,
    0x09208a08f09708808e09808208d,
    0x08a08e09309e085082092098088,
    0x08e09208f09809509708d088,
    0x09b08b084098097088093,
    0x19600009600004b02800018908918d08d18408418208219a09a00006e00009008709408509b08b08d09708f08c089,
    0x09409008b09308809509708d08f082,
    0x08f08b09c097084093,
    0x09208a09308808f08b08e089,
    0x08d08909b08808f095,
    0x08209d09709208508a093089,
    0x09308f092090094085095089,
    0x09809508f08c08b08709708d09e084094092089082,
    0x08509508809209808f08208d,
    0x18408409c00003600009609308a08708508809e08608408209809208d,
    0x18f08f00000019209218c08c18a08a18308318208208500006305c00009909509208b08908608508309308a08408808e09808f08d,
    0x08e08f08b098084093,
    0x09109408309808908808c092,
    0x08a08d09208508e09808f082,
    0x09009909b08808f095,
    0x08e09008808f08a08d,
    0x19309300003d00009008308908e09f08a09808509208f095088,
    0x18e08e18908909600000019309300007b02d00009609209008c08509509408e08a08b08908409308f083,
    0x09608508a08308e09708d092,
    0x083094098089091087095092,
    0x09309108708509b089088095092,
    0x09e09308b08c09208909b09f083,
    0x08b08408608e09808209308d,
    0x08409009f08f08209708d,
    0x18708700006000008608209809708e09909309009609409208d088,
    0x08b09708208609d08309408d099088,
    0x18708700007000009909108d09708b084098083093,
    0x09100019100006602b00018b08b18608618408418308318708700005000009309709108209d08308908d099088,
    0x18708700007000009809709408208908309908d09209108a093,
    0x09909808e08308209109609408d097093,
    0x09508c08b08609908d097084093,
    0x19509518708700002e00008a08609708d09e08408c098083,
    0x09508709108b08e09009409208c084,
    0x09508908209009608708c097094,
    0x09f09309008208509609108c083097094,
    0x09309108f08909008708c097,
    0x08e09008f08708c097,
    0x08f08709609209408d,
    0x18808800005600009308f08709a08309108c092,
    0x19609600000018d08d00000018808800007b07905600009b09308b08609a08709409109709208c083,
    0x09908b09509c08e09e093089084,
    0x08e08d08f095089093097084,
    0x09008908f08b08309409c08c084097,
    0x08b09808708208e093089,
    0x08208e093092094089,
    0x09109609809e08408e,
    0x09a09f08709d090082097,
    0x08e08709008d08f095,
    0x09108d09008f08e085095,
    0x083095093092094089,
    0x09808908709308509709c08208e,
    0x09a08d08908709f08a08509509908309708e,
    0x09909108509008708d09408908e095,
    0x09309109e08d08f08508409508e,
    0x08d08909308f09e09009508e084,
    0x08909308409e08e085095,
    0x08e08b09409308d084,
    0x08d09a096092094084,
    0x19409409009600000019409409009600002301300009409709308d084,
    0x08f09208b09408d084,
    0x09908609608409809208d093089082,
    0x09808608409308b09408f08209708d,
    0x08e08809908b08609309208d082094,
    0x09609209c08608209308d,
    0x19109108f00000018908908f18a08a09009600006304300008f08b08708209209408d,
    0x09e08a09908e09308d096094084,
    0x09809609409309708d084,
    0x08e08b09a09608d094084,
    0x08b08909909209809308d084,
    0x09809609409309708d084,
    0x09309d086088096092094,
    0x09c08c08308e09708f08b08409408d,
    0x09a08708408d096092094,
    0x08d09108b098093084,
    0x09509909208d08308e094,
    0x08e08f08b098093084,
    0x08c09708d09e098084,
    0x18408409a09c00000019909919809819309318208218f08f08300006a05600009809608409b08d09d08608a093092089,
    0x09f09b09900000600008f08809f09008209d09708d084,
    0x09308409d08e088096092094,
    0x09009308609209409d08a088,
    0x08e08708a094093092089,
    0x09f09d08708e096094090089084092,
    0x09108a09a09808c092084,
    0x08f08409f09008a088094089,
    0x09808c08d08b08708a08809e08e089,
    0x09309408308e09708d092,
    0x08308909409808808a08e092,
    0x08f08e08808309108a098084092,
    0x09f09408d09808e08a09a09208c084,
    0x08e09b09108d08b08808309e09a08908c092084,
    0x09209009b09f099084,
    0x28608600038618600004b02800019209218908918808818308319009000006e00008708f08d08809908609f091082,
    0x09709008408d08e094091086095,
    0x09708e09008f09f084,
    0x18e08e18908918708718308309c00000018408400007d05200009c09909609208d08308e08608909e09409709309f084,
    0x08309408809009f089084097,
    0x09209008909b09f084,
    0x28208208600038218218600006703400019009018d08d18908918308308418808800000019409400000018e08e00005603d02a00008f08a09808708309308e09208d09d082,
    0x19009000007800009d08209909309108309f08708a09708e09208d,
    0x09808208308d08809c08708908a08e,
    0x09109308708d09208a08e089,
    0x09308508a08308e09708d092,
    0x09109308a08e09708d092,
    0x19909908600001800009708b08808d08409f091092083,
    0x09909008808408909808d08e09f094083,
    0x090089091087095092,
    0x09908d08209409309708809a08f08e08409f083,
    0x18e08e18608618508509d00007d00009b08f08e09809909209109f083,
    0x09408f08209808908708a08d08e,
    0x18e08e18d08d18908918608609d00007d00009b09108d09709809008f09f084,
    0x09209008909b09f084083,
    0x19409400000018508509a00000018d08d18e08e08209b09c00007905802a00009b09809409008609208a08808f08b08709e09308c,
    0x19509500003d00008f08a09809d08e08b08d09309008309e082,
    0x09b09909008e09309e083,
    0x18608608500000019109100000019b09b18908909f08400006c03601d00009908409708e08209a08709b09609408b089083,
    0x19d09d18308319109119009018808808400000019509500007601d00009e09809308d08409008e09d08b09a091083092095082,
    0x18208218608609e08b00006100009709109309e09908e08a09a083,
    0x19e09e18708718208209c00006c00008d08b08709508409a083094090,
    0x09708409608908209509a08709409008b,
    0x18408408800003600008609b09409009a08e08a083,
    0x08c08708a09a08d082094090,
    0x09709108d09409009a08608e08a,
    0x38218209e38518500028208219e28508500004e01900019b09b19009018708718308308819809800000018c08c09500000018b08b00005603d03900008e08309a09108c09008708b09609308a,
    0x09c09109909208f09808c08b083,
    0x09b08908209408f09808c08b083,
    0x08f08c09809308308b,
    0x08309309708b08c09108f08a,
    0x09809708a08708f09908309308b,
    0x09e08b099087096092,
    0x09a09908709e09608509108a,
    0x09108709e083099086096092,
    0x09809909708f08a09108c08b083,
    0x18408400006e00009d09708c08309f08f09e08a091094087,
    0x19109100001600008f08308c08609e09108508a,
    0x09708608508f08a08709a09409109308b,
    0x08e08c09c09608808609809409009a082,
    0x18208200004c00009c09609508308c094090,
    0x08d08809509108c09a08409009608b092,
    0x09d08208c08b08a08708d092090,
    0x18308300001e00008e09108709a084090096092,
    0x08b08a08809109e08909509609209008c087,
    0x09809609208a08609a08e082,
    0x18208200000018408400000018808800004c03e02e00009308e08908509908608a08808c094098087,
    0x09108f08d08808c09409808e08608a,
    0x19809818208218308308500006e00009809908f08c09608608e08a,
    0x19b09b00007000008f09109909409a09609308b08a09d087,
    0x19309308a00002300009408c09809008f08309308b,
    0x19b09b00000009308a00005002300009909309b08b08308c09109a092096087,
    0x08e08b08c09f09308a096087,
    0x09408808309609508f09808a08709d08e082,
    0x09108c08e08d08b09609808708f08a,
    0x09408a08f09308709808c08b083,
    0x19609618f08f18e08e18608609f00003f00009408908b09109308309e09008d082,
    0x08409d09509709309b09008d082,
    0x18a08a18908919209218208218608600000019409400007c03d00009908b08808c08e09408d09b090083,
    0x08408908c09608209008d09b083,
    0x18708709f00001f00009c09308b08408909209709508209b09008d083,
    0x19209209f00001f00009309109608c08909008d09b083,
    0x09709008e08d09e08b09b083,
    0x19509500001d00009809108e09708c09509008d09b083,
    0x09809409209008c08209e089085095,
    0x18d08d18308309d09900001a00009e09208608208408e08309009a08a094088,
    0x08609209809108d082095,
    0x08c08309108d092095,
    0x19409418e08e18608618308309900007a00008c08b08609109f085092095,
    0x09308908e08b09409109508c083,
    0x18a08a19609600003d00008e08608209109408c08b095089083,
    0x19209200000019d09d08600007006c00008c08508e09309e094083090,
    0x08808400000a00009709108f08d09408a,
    0x09309808508208e08908c08b,
    0x08d09608900004300009e09908b09808c083,
    0x18208200005400009208e08508209e08309808708b08c,
    0x09209e09808408708b08c,
    0x08509208f08a09909408709509108c,
    0x19709709309600003700009008809908d08509509209e08f08a087,
    0x09108d09209908709809008b08308c,
    0x08508309809408b09209108708c,
    0x09309e09808808b08c,
    0x09e09309108f08208909808708b08c,
    0x09109c09409808808c,
    0x18908909600006700009a09908808608308508a09f09308709509108c,
    0x09909408309809509108708c,
    0x19309300000018a08a00007f03f00008b08409408309909d09008e08d095082,
    0x18408400000018e08e18408400007e07a00009d09109f08c08f095085092,
    0x09608d09c09209908b09808c083,
    0x08e09c09408409008c,
    0x18c08c18a08a09609300006300009d09108c08a08d09e09c08e09908b085082,
    0x19409418708718f08f18908900000018208200007804c00009308f08b08809a08a08208c09e085,
    0x08909708309408e08c09308b,
    0x19209200000019109118c08c18708719209200007805800008e08909c09708c094083090,
    0x09609809308408c08b,
    0x08309609409709009308c08b,
    0x08d08409908309009409308c08b,
    0x18808818408418308300000019b09b00006002c00009508308209b09608b097093094091,
    0x18e08e00007c00009309008f08a09908b08308c,
    0x09509208508409408308a08709009e08b09609308c,
    0x19a09a08618508500000018308309a00001c01a00009909509809408308b08c,
    0x08f09309808408308c08b,
    0x08409708f09808709009309408c08b,
    0x08e09c08809409008c,
    0x09e08d09208709109408c,
    0x09e09509208c09c09708709908a09108f08b090084,
    0x09208c097089094084090,
    0x08d09908509c091094097082,
    0x09609d09309009a08208c094091085,
    0x09908d09809508509209408c09108a087,
    0x08f09a08c09e09208a085,
    0x08508c09c08d082091094,
    0x09708209309008b08c087091094,
    0x19609618908918508518208200007800009209108e09c09708c090083094,
    0x09e08708309409308b08c,
    0x09008c08d092091094,
    0x09708c09209509e09108b088090094,
    0x09109809308408b08c,
    0x085097095092091094,
    0x08409c09e08b08d082094,
    0x09309708d08408b08c08a091,
    0x19309308918e08e00000018a08a09600006706300009e08f08d08a087091094,
    0x09008209109e08d08708a08c094,
    0x08e09008f08708d08a,
    0x09108409e08609609208c,
    0x08e09c09408809008c,
    0x08308d08c09509608509108a,
    0x09208308a09508d082094091,
    0x18608600007800008d08b08608a087099095083094,
    0x08509709508d08a091,
    0x08409508d092094091,
    0x09708709108b09008f08a099084,
    0x18408400006600009d08308c08d08709f08508a091,
    0x18408400000019a09a18508518708718408400007e07a00009109e08c08d08709f085092,
    0x09508708d09208c091,
    0x09a08608d09e08c09108508a,
    0x08b08c09c08d082091094,
    0x18e08e00007000008608d09009209908b08308c,
    0x19d09d18708718808818508518208200004000009509108a09e08708f09308b08c,
    0x08509e08708a09109208d08c,
    0x08b08708d09209108c,
    0x18608600004000008408b08808f08d08a099087094,
    0x08808a09809108308b08c,
    0x09c09708a087095091094,
    0x08b08708d09209108c,
    0x08a09109808708808b08c,
    0x08a09408b09109a084,
    0x08a09e08d08908b094084] = some [] := by
  decide +kernel

-- p = 61, a1 in [8, 11], 315 certified tuples
theorem c7 : mainCheck 61 8 4
    [0x08909608a08609308b,
    0x09809208f08e08a082,
    0x08f18e00018f08e00002c01600019609618c08c18908918808809f00003f00008d08909609208f08e08b09e082,
    0x08c09c09009309e082,
    0x09209809609309e082,
    0x09b09608909109e08309308f08e08b082,
    0x08a08909d096093082,
    0x19709709f00000018a08a18f08f00001f01d00008f09208a08909d09308b08e082,
    0x08c09608b08e09009309e082,
    0x18408400000019b09b00000018708709f00007c06c01f00009308e08c09608509808f09008d08309e082,
    0x18c08c09f00001f00009e09b08d089092096093083,
    0x09b09008b09308e09e083,
    0x08909e082083092096093,
    0x09308c09e085095089,
    0x09208b08409608d089,
    0x09d08d09609809309e09208f082,
    0x09309608b00006100009008f09309e08a094089086082,
    0x08b08f08c08e08a093089082,
    0x09e09309209509908e08a089083,
    0x18608600006a00009608409e08209308e08d090,
    0x08c09608909008d094097082,
    0x08e09308208d094089,
    0x08e09009708d094082089093,
    0x08e08308b08209609108a093,
    0x08f08e08508a09a08208d094090,
    0x09909508408f09308a09408d082089,
    0x19709700000018608600000019e09e00006703e03600009608f08e08809108d09a08308b09308a089,
    0x19e09e18708718308318208209c00007600009b08309209509308d094089,
    0x19d09d19109118208200003400008c08808309e09308509508a089,
    0x09408d09008a09a082,
    0x09508308b08209609108a093,
    0x19909900029309318d00039319308d00006802d00019b09b18e08e18308318208208818508500000018b08b00005604c01d00009a09108e08508f08308b08909308a09d082,
    0x08e08308b08209609108a093,
    0x28308338218200038318328208200006804d00018d08d18708718308319b09b18508500000018f08f18e08e18c08c18b08b00002c01d00009e08e08609d08d08908b08209609308a,
    0x18d08d09500000018e08e18708708c08509f00000f00700009509109208e09d08a082,
    0x19009009b00000019509518508500005401400009d09508508909609e08608a,
    0x09608209209008f08b08c08a089093,
    0x08e08a08d09e09808908608208f08b,
    0x08a08209609308b08f,
    0x09208d09f08f08a09908e082,
    0x08b08a08209609308f,
    0x08c09108a093086092,
    0x08b09b09309209009908f083,
    0x08c08509108a093092,
    0x18808800000019409400000018308309a00007006f05a00009c08208a09609208e09008f08c09308b,
    0x09008e08209609308b,
    0x18708718608618308318208219409400000019c09c09b00007603c00008808b08c08509009e09608e09208a,
    0x08f09908d08b09f09d082,
    0x09809308a09d09908e082,
    0x18908909400000019f09f18708718608618908900007d03800009108f08c08d09308b08209608e08a098085,
    0x18708700002800008f09808d08208e09608b093,
    0x09e09409308d08c08a09608409008e09708f08b087,
    0x18b08b00000018308309b00000019509509818708708d08c00007505003300009908d08809609508b09709209108f08e08a085,
    0x09009308a09e08908b082096,
    0x09f09e09208f08a082,
    0x08f08c08509109208a,
    0x09f09908709609208a,
    0x09009d08e09a08b082,
    0x09408209808d08a09108609308b,
    0x09a08c09608d08b09f09d082,
    0x18600008600006800d00018908918208218608618508519b09b00006c00009608f09108d08b09a09309208a082,
    0x09108b08c09d08909308e082,
    0x09f09809409608608e08a08309308b,
    0x09308e08609d08f08b08a08c089096087,
    0x08309609209108a093,
    0x08f08208e08a09909b08c08b084090,
    0x09a09809c09f08a08e082,
    0x08a08d09108609308b,
    0x09209908a09a08b089082096,
    0x19209208319009018f08f18b08b18a08a09500003d00009908a09e08b089082096,
    0x08908808608209908b09609008a09a084,
    0x18a08a00001d00008c08a08f09608d08209408b089,
    0x08d09908608409108a093,
    0x19309308c08a00000019309308c08a00001500d00009308908209608b,
    0x08b08209609108a093,
    0x08908d09109a09609308b08a08f082,
    0x08a09a09408209108f08609308b,
    0x08a09c089082096093,
    0x09208409a08d09108909309908f08a096082,
    0x08e09408309808a08609308b,
    0x09a08c08b08309208e082093084089096,
    0x18908908d00000019309308600006302a00008d08508209a08309609308b08a08f089,
    0x08d09108a08609308b,
    0x09e09509108b08708908e082093096,
    0x09508709609108a093,
    0x09108508208609e08709608a08908f08b,
    0x19d09d08700000018f08f19f09f08708c08a00004604500008a08308208b096091093,
    0x09209409809308b09d09108f08a082,
    0x08c09609408b09f09d082,
    0x18608609e09800006a00008908508408e08809a08a092082,
    0x08b08a08f08708d090,
    0x08c09809208e08a082,
    0x08c09808209208e08a,
    0x08f09908209208e08a,
    0x08908208e09609208a,
    0x09409509f08f08a082,
    0x09608e08c00001500009509f08208f08a,
    0x08909f08c08e08209308f,
    0x09409908d08b09f09d082,
    0x18e08e09c08600000019309318308309e18c08c00005603d00009f08e08c08309409608a09709208709d082,
    0x19b09b00007800009409108f08b08308509a09309208a09d082,
    0x09e09a09108c08308d09f08a08208f092,
    0x18b08b00000019609618d08d18708709c09b00005d03400008609e08c08d09f09208a08f087,
    0x08e09708f09408c09f08309308b,
    0x18508500006800009b08f08e08908709908c08309209a08209109608b,
    0x28208208600038218218600005503400018d08d18508518308318208219809800006800008f08c08508909d08609309208a,
    0x19609618208218b08b09a08508a00003100009d09908408908308b08a096093,
    0x19309308a00003100008308c089096092,
    0x09409108a086093092,
    0x18708709b00002400008d08e08b08c08a09609f08f087,
    0x08a08e08c09f087096,
    0x09309208a08c09f087096,
    0x08b08409d08c09209909008f083,
    0x08309409108a093092,
    0x09209808f08e08a082,
    0x08e09809208f08a082,
    0x08a09f09a09908e082,
    0x09b09309208e08a09f09d082,
    0x08c09809208e08a082,
    0x18a08a09600000018208208600007104600009308b08808309908a08708f09f08e082,
    0x09d09309a08708a08309209f08e082,
    0x09f08308209208f08e08a,
    0x09108e09408309808208f09208a,
    0x08d08809909508308208a09f08f08708e,
    0x09f08309d08208e09208a,
    0x09f08308209208f08e08a,
    0x08b08a09109308309409f09208709d082,
    0x18408409c18d08d18e08e18708709b00002c00008e08608d09808208f09208a,
    0x08608500018618500006103c00018708718d08d18c08c18308309b00005c00008f08209f08e08609d08509208a,
    0x09908408208f09408e08a08c09f08b083,
    0x09308d08c09f083092,
    0x08c089096086092093,
    0x18708700002400008609408c08b09809308f087,
    0x19809809b00005400008b08f08c09f092087096093,
    0x08c08609e08508909609208a,
    0x19d09d09c08200007900009a08209908d08e08709e09609f093086,
    0x18e08e18b08b18708718508518408400000018408409f00005803f00009008709b08908f09709308b09e082,
    0x18908918208219609619009018c08c09f00001f00009408c08e09008d09e082,
    0x08a09208909d09609008d082,
    0x09309008900005100008a09209c08d082,
    0x19d09d09a00000019609619109118e08e18608619d09d00007605f00008608b09e09c08d08309309008f08c082,
    0x18308300000019609619309319209219109108409f00007201f00008e08b08309409e09209608d082,
    0x19409400007f00009808f09709309e09008d082,
    0x09608f09709008a09108d082,
    0x09108309e08a08609309009b08d082,
    0x18808808500000018708700000019a09a00005404003e00009c09709309e09008208b09108d08909b083,
    0x18c08c00000f00008f08c09609e09308d090082,
    0x08e08909109b093082,
    0x19a09a08719209200000019709709f00001f00f00008f09908908a09b09708d082,
    0x08e08a09d09008d082,
    0x08e08208a09709008d,
    0x08909108309b09608209008d,
    0x08b08e09b08309309008d082,
    0x18408400000018608618208218308318508500007c07a00009008f08908309109b082093,
    0x18e08e18b08b18908900028808828308300038818838318300005c01600019109118608618508519f09f18c08c00007104f00009d08c08908e09008b09c09b093083082,
    0x09d09c09209109008908d083,
    0x19209200002f00009708d08c08909009309b083,
    0x19209209f00000f00009408c08d09108909008209309b083,
    0x09008a089092096093,
    0x09e09009a09809708d08f082,
    0x08309e08809309208a09408e089,
    0x08b08609409b09a08908209208a085095,
    0x08c08209008509508a093089,
    0x08c09208a094085095089,
    0x09a09d09808f08a08d082,
    0x09e09009509408a09a08f089086082,
    0x19409400004700009b08609309409608b082089,
    0x08909509108a08d082,
    0x08309209608909108d,
    0x18c08c00003f00009508f09809a08609309108a08d082,
    0x18a08a09d00002e00009508209e09109009308f08309708d089,
    0x08f08209009708d089,
    0x08309209608909108d,
    0x19809800004c00008c08b08209509409309b09709108d089083,
    0x18808808500000018c08c08e18b08b08500002c02b00008b08a08c084095097094093089,
    0x09509209009908e08d09f08a08f089086082,
    0x08208c09608a093089,
    0x09b08e08209009309208f083089,
    0x19009018d08d08718408400002600008908408209b08308a09f08c09508f086,
    0x19709719109109619209200004700009c09509109f08308908e09208d08a082,
    0x08d09808e09e090082,
    0x09309008208d094097,
    0x18508500004c00009308208b09c083090094097,
    0x08a08309609308f08b082094097,
    0x18a08a09200000018608600000019f09f00007507005000009008908c09409308f08d09708309c08b,
    0x09208b09608d094082,
    0x093082097094089090,
    0x09908909508c08f09108208a097,
    0x09308208d094089090,
    0x08c08909508209109408d08a,
    0x09208b09609408d082,
    0x08f09009708209408d,
    0x08609a08e09208209408a,
    0x09909609708208d09408a,
    0x09509708a082091094,
    0x096094082090097089,
    0x09018a19a09b00019008a09a19b00000a00600018508518f08f18208218608609b08a00000d00009008a09609e08909308d08f084,
    0x09809309109c08d09409a082,
    0x09c09809209008d09d09608a093089082,
    0x19409409600004300009a09009708d082,
    0x09408b09608209009708d,
    0x18f08f18d08d18208209808c09600004300009108308f08408a09a08208d094,
    0x09908b08208d092096094,
    0x09a08308409009708f08d,
    0x19018e08f28408400009008e18f28408400000a00600018208208308509f09709500000d00009a09009609f09409108d08f084,
    0x08f09408209009708d,
    0x09008a08b08d08709709a089096084,
    0x08f08209008709409708b096089,
    0x09409308708408e08a08609209a09008209708d,
    0x09a09009408708b09709608d089084,
    0x09a08a09308309708d091,
    0x08d08f08b08c085089,
    0x18e08e18b08b18508518308309a00006c00009709008909b09308e08f08c08b082,
    0x18408409d19609618e08e18208209a00004c00009309009b08208908b08f08c,
    0x19409400000019009018e08e18508518308309d09a00005702c00009009708d09b08f08c08b08e085,
    0x09318800019308800006800d00018e08e18b08b18308318208209a00006c00009e08d09008b08e08508f08c,
    0x09508609809108a08b08508908c093,
    0x19b09b18308318608618408400000018c08c00007e01f00009008a09109f08c09809208f08d082,
    0x18508500000008718408400007e05e00008209809709209609008f093,
    0x19809818908909008e00006900008808409b08b09508f09208908d08c083,
    0x19a09a00007800009709b08c08b09309108208f,
    0x19a09a00007800009108b08908708e08d09708c09b09508808f,
    0x08709b08209709209009408c08b089,
    0x08a09b09409308209008e08b08708c,
    0x08208909f09209108708f08c,
    0x19a09a00007800008b08a08709f08d08509709009409508e08c,
    0x19a09a00007800008709209109409f08b09708f08c089085,
    0x09e09f09209809508a08208f,
    0x09c09308209108b09408f,
    0x08609f08a08c08b09309108208f,
    0x08708b08608a09f09309608208c,
    0x08508e09008f08a08d,
    0x09508609c09808709909209409008308f,
    0x08508d08a09f08e09008708c,
    0x08a09308b08c085089,
    0x08c09b08209109308f,
    0x08209b08a08b08c085093089,
    0x09608d08609209309808b08208908c,
    0x09108908a09c08209a08b08508e,
    0x08f09f08b095089090094088,
    0x09609a08609309208a08c09e085,
    0x09a08808f08b08e089,
    0x09108208f09708b09508e08a089093,
    0x09b09708509f09508308908f,
    0x09b08f08d08308a08b09408c095085089,
    0x08b09308f08c085089,
    0x09a09809709308a09909f09c08908e082,
    0x09408c08709009109f09508f08e089085,
    0x18b08b09000000018908908a00005903500009008f08609108a08c08e08b093089085,
    0x08d09208f08208c089,
    0x09108d08608308209808c08b09308a08e095089087,
    0x18908909e08500000018908909e08500002201200008909308f08b08c,
    0x19b09b09800000018e08e09818808809e08500002602200009808209a08709508c089,
    0x08d09b08a094095085089,
    0x09108508908f09308b08c,
    0x09508509f09608708f08c,
    0x08c09208a093085089,
    0x08508d08f08b08c089,
    0x08608408209709809108509508c089093,
    0x08b09f090094085095089,
    0x09609108509a08809209808f082,
    0x18708700000018d08d00007006c00008509809e09209508608209109408f,
    0x18908900000019709709d00000018608618208209c09600007905003300009f09109008809e09408a08209a09808608e08908f084,
    0x08a09e09308b09808208f,
    0x09508a08209109308f,
    0x08c08a08209109308f,
    0x19309300001b00009f08b09109508909209808208f,
    0x09508309708c09b08d08208b089,
    0x19809800000019509518d08d18708718608618308309900004603000009b09908d097083093095094092087091082098089,
    0x09109a09808609208c,
    0x18808818508518408408700003000008909409609808f08208c092,
    0x09509108f08a09f082,
    0x18608618408418308309e00005e00009c09608609b09108209308f,
    0x08b09008808f08a08d,
    0x09008309f08e08509508f,
    0x09308b08609b09508809f09008308f,
    0x18808819909909508a00001900009e09708509f09508308908f,
    0x09f09508308c092089,
    0x09609808e08a09d09f082,
    0x09600019600005402700018d08d18808818608618508519009000007600009d08709709608a08309209f08e082,
    0x09208708508908a09f08208e,
    0x18908900000019909900000018608600007905805600009809708708409608a08c08309c09f08e082,
    0x09008808709f08309209609308c,
    0x08308a08f08c096093092089,
    0x09309208208908f08c,
    0x09d08d09c09508308e08a09f092082,
    0x18908900003d00009808e09d09008c09c09f083,
    0x09c09b08c09209008909f083,
    0x08c08709c09608609508909008809209f08f083,
    0x08809509609008d08c,
    0x19609608d08200007900009b09f08208c09208908f083,
    0x08d09808e08409008c,
    0x08b08e00003100009508f08d08a097082,
    0x18508509a00005600009008808e08209c09308b094097,
    0x09808d08908209408e093084097090,
    0x18208200004600009b09009c09409708b08e082,
    0x18508509a00002600009b09309409c08c09008b08e085,
    0x18208209a00006600009408b09c08f08508e090097,
    0x19609618d08d00028908908828508500038918918838518500006703400018b08b18708718308319a09a18208200006905600009b09308209608d08908f08409009708c,
    0x08d08f08c09708508e090,
    0x08a09608d09e08409008f08c,
    0x09408d09609309008f097,
    0x09308e08f08408b094097,
    0x18408409808300000018e08e18608609a18908900005601f00009d08808309508d09e091096094097082,
    0x19b09b00007600009909c08f09708b08e08d094091082,
    0x18308309a00002e00009509208d08908509908309009408c09308b,
    0x19909900002600009608808209f08f09308b094097,
    0x19909900005600009e08908a08409608d09709008b09308f08c,
    0x08209808a09608409008f097,
    0x08208909309008f08c,
    0x18308309a00000018508508618408400004e00e00009e09809508409008d09608c,
    0x08508a08e09008f08c,
    0x09408a08408f08709e09009608d08c,
    0x09d09408a09909b091093082,
    0x08209908d08408a091093] = some [] := by
  decide +kernel

-- p = 61, a1 in [12, 30], 134 certified tuples
theorem c8 : mainCheck 61 12 19
    [0x09009108c087097094,
    0x08a08c097089084090,
    0x09d08c08b09409109908f08d097082,
    0x09c08f09308209108b094097,
    0x09b09309a08d08908209608408b094,
    0x09708c092089094084090,
    0x09108b08408209008c09c09609208e085094,
    0x09a08908f08a09608409909008708c097,
    0x09309f09108f08a082097,
    0x09908a08709f09308f082091094097,
    0x18a08a00003700009509309108f08708c097,
    0x09509608708c09708f,
    0x08c08d094089084090,
    0x09909008f09b09208a08c08b089097087,
    0x19509508e00000018b08b08e18508508309c08c00003901900008e08909808f087097090,
    0x08209309009108c087097094,
    0x08f08a08c08d094084089090,
    0x09e09308809f08e08d08c090087097094,
    0x08908c097094084090,
    0x09809109408909008c087097,
    0x19709709c08c00000019709709c08c00004902900008d094089084090,
    0x19709708d00000018408409b00007104400009e09b08908d09109709009408c08b084,
    0x08a08e08c097084090,
    0x08c08b09f087092089090094,
    0x08c08708d08a08f089090,
    0x09309b082087096097094,
    0x18a08a18908918208218e08e08808309f00000700009408d09508e09709c09108a082,
    0x08c08b08d09109409c08e082,
    0x09908a08908b09f09308c09c094091085,
    0x08519a09028908900018509a19028908900003900900018e08e09e08408909008f00003100008d09909f08e09508a085097082,
    0x19709708c00001900009f09c08308208b091097094,
    0x09308b08809f09c085091097094,
    0x19c09c09800000019409400028908908d28508500038918918d38518500006303200019a09a18d08d18708718308308618208200006606505400009c09308309b08d08e09409008c097087,
    0x09408d08a08508e08c090097087,
    0x19409400029009008d00039019018d00007305a00018908918708718308319e09e19a09a00000018a08a00003502c01f00009308d09f08408b08f08c095089097087,
    0x38918918800028908908800006a05300018508519109118908918308318208200003c00008b08909c08409f09609708f08c085,
    0x08b099092096094082,
    0x08f08b08d082096094,
    0x28d08d00038d18d00007f04100019309319209218e08e18c08c18b08b08300003f00009008909708c09609409e09908a08f08d082,
    0x08b08209408709008a08f08d,
    0x19e08b00009e18b00007f04100018f08f19009018e08e18b08b09500003f00008b09908d08a08f089082096,
    0x18e08e09500001f00008408909008a08f08208d094,
    0x09008709709608f08d,
    0x08a09109309009709408b084,
    0x08b09408f08d082091,
    0x08b09c08d08208f08a091,
    0x08b08708c09708d091,
    0x08409508c09708d091,
    0x09509e08708c09708f,
    0x08909008f08708d08a08c096,
    0x08e09008f08708d08a,
    0x08708d08a08e09008c,
    0x09f09909108f08a082,
    0x09809b08f08a082091,
    0x08e09508308b08a091097094,
    0x08708309f08208e08b09409108f08a,
    0x08c08608408209909709108f08a,
    0x09c09108d08808608709f09408e08a09008f,
    0x08e09f08708c09708f,
    0x08908709609508f09909208508a,
    0x09608908608408a09409008309909208c,
    0x09309808e08a09d09f082,
    0x09d09308608308208d08a09209f08c087091,
    0x09208e09f08208508f08a,
    0x08b08808508a08209109409c08c087,
    0x08c08808208e08b08a091097094,
    0x18208200007400009508808608509708e08b09409c08c087,
    0x08508d08a08e09008f,
    0x18708700001a00008b08808608a09609e08d08708c,
    0x09908e08b08f08809009409c08c087,
    0x08d08e08909509408a,
    0x08908b09c08708f08c,
    0x19509500007f00009708a09909609408b089082,
    0x09a08208d09608b089084094,
    0x08409508309009a08209408e,
    0x08208909009709408b,
    0x09d09008b09309809109a09c08e082,
    0x09708b08908708d09109409c08e082,
    0x19509500007f00009a09309208909c08f09609409d09f091082,
    0x09d00019d00007f04100019509518f08f19009018c08c18b08b08300003f00009208d08908a09d08409808f094096082,
    0x19509500007f00009209a09808409908909308a094096082,
    0x18408400000019b09b18f08f18d08d18a08a08309500006a03700008d09c09009d08a08f089096082,
    0x09208c08b09109008909a09409708d082,
    0x09408b09e09108908409709608d09008f082,
    0x18c08c00003f00009108b08909809708608409a09008a08f08d082,
    0x08b08709008a08f08d,
    0x09809108809408609a08c09009208b08909708d082,
    0x09208808609908b08208e09a084094,
    0x18608600005600009109908b082092096094,
    0x08b08909009709409608d084,
    0x09e08e08d09908a09a09608b094084,
    0x09a08b08208d092096094,
    0x09408b09809108c09a08909f08d084,
    0x18308300000019209218c08c18708718208219809800007c06c00008b09009408c09b09608408d,
    0x08b09f08909909008a09a094084,
    0x18a08a09500001700009909008b08909608a08f08d094084,
    0x18608600000018408400028d08d00038d18d00007f06100019509519209219109118b08b08318c08c00005604a01f00009808d09708b089099094092093091084,
    0x18b08b18908908718208200039319319c38a18a00029309309c28a08a00007f06100019209218f08f18908919509518c08c00004a01f00009e09c08709909109709308209609408d,
    0x09c09409108b09009208d09a09808a082,
    0x08d09e09209a098086084,
    0x08b09a09908208608e094,
    0x18908919609618f08f00007100009a08f08209608c09f09409308d091084,
    0x09209108909a08d09609808f084,
    0x09709108e08909608d09009e09808f08a084,
    0x19009018f08f18d08d18a08a09500003f00009909009109708d09608908b094082,
    0x08b08309208c097084089096,
    0x08b08609b08c097084096089,
    0x08d08b00003100008708a093096089,
    0x18a08a09500001f00009308d08f08e09008b089084094,
    0x08d08b08909809409109209a084,
    0x08c09b09408409608f08b089,
    0x09009109708909a096084,
    0x09008c09708409608d,
    0x09709308b08a09f090084094089,
    0x08908f00001900009c09908208609408e,
    0x08208d08b09509409308309109209a084,
    0x18c08c18208209e08b00003900009a08309c08409409008c08808a08e089,
    0x19709718d08d18208209c18708700000018608608309e00005603d00009a09608b09008a09909108f09f08d082,
    0x08b08209808d08408a091093,
    0x08909908209109309f08d084,
    0x08908d09909f091082,
    0x08609f09109809508208a08f,
    0x09509309d09f082091,
    0x09509f08908209308f,
    0x08b08609f08c09708409308f,
    0x09a09008209508909108609f08408f,
    0x09709009408d00004900008309608b09708d09108c09f084,
    0x19409400003d00009308b09808d09d09f082,
    0x19009000007800009d09909208709508d09608908609f082091,
    0x08a08808309d09408708509c08b08f08d09f082,
    0x09608208909308d08c092091,
    0x08d08209c08708a09109408f08b,
    0x18908918b08b09408d00004500008808209709308d08c092091,
    0x08c086089096092093] = some [] := by
  decide +kernel

-- p = 73, a1 in [1, 1], 6 certified tuples
theorem c9 : mainCheck 73 1 1
    [0x09b09008609608b08f09308d,
    0x18e08e18d08d18408418308319e09e08800000018e08e18d08d18408418308319e09e0880000570560000a208908309309108d08b08f,
    0x1820820a10000001820820a100004304200009008d09208b09c09308f08c082,
    0x09108d08609608b09a08e08c,
    0x19509500000019509500002f02e00009d08408209008f08c09208e,
    0x08e08b09509308d08c09208209a] = some [] := by
  decide +kernel

-- p = 73, a1 in [2, 2], 251 certified tuples
theorem c10 : mainCheck 73 2 1
    [0x19109100038718708928408400028708718938418400006703400018b08b18508518408419009018708700000018508500005c05604c00009d09608408b0920a208609908d,
    0x08f08d08b09c0a1095085,
    0x08608c08b09c0a1095085,
    0x38718708928408400028708718938418400002701400018408419009008218708718e08e18608600000018508500003602c00009d0880840920a209908e09808d086,
    0x1a00a000038218218e00028208208e00003a0130001850850821880881a20a219209218608600003602c00009908e08d08409e09808c0920a2086,
    0x19509500002c0000a209208b08608e08d099,
    0x19709700000019f09f00000018508500003803602c00008e08209d08d09809908b0940a2086,
    0x18508500002c0000a209208b08608e08d099,
    0x18508500002c0000a209308c08708e08d099,
    0x18508500002c0000a309208b08708e08d099,
    0x19509500002c0000a209208c08608e08d099,
    0x08f09c08d09a0860a1092085,
    0x09208f0870a208e08608d09a,
    0x09708708e0950a109f08d099086,
    0x0860920a108f08508d09a,
    0x08e08d08c09c0a2092085,
    0x0940870a108f08508d09a,
    0x0a208e0a108b09b09a09908d09f092085,
    0x19409400000c00008c0880920a108e08608d09a,
    0x0990980820a109f09509c08e087,
    0x08f0a20990a309c08909f095085,
    0x0a20870a008d08f08508e09a,
    0x19d09d0000001940940a500002c00c00008c08608b0880940a2087098,
    0x1850850a400001c0000870860a109a08b08e08d0880850a0098091,
    0x18908900002c0000a409d09008e08708c08d099,
    0x18a08a00000019109109600000018908900006c06b02c0000990a409e0a208309809508e09209b08b088,
    0x0820a40950920a109b09908e088,
    0x0a208d08209509e09808b086,
    0x09c09908d0a408508209509b0a109209e08e089,
    0x19709718708708200001e0000a109b0960a50820a208a08609e08509209908c,
    0x19009018708718608608200001e0000a209309208208b08c08d09809e086,
    0x0a40a308d0830a109509b09908e089,
    0x09508e0830820a40a209209e09909808b086,
    0x08b09b08c09909a08d09f094086,
    0x08508e09b08d09a08b09209908c,
    0x08f08c09c0940a1092085,
    0x09c09308b08908e09e08209b0980a209208d086,
    0x18b08b00006700009a08d08209c09909209808b08c08909e086,
    0x08d09c0990860a108c09b092085,
    0x08d08809a0a208b09b09309f091085,
    0x08d09b09c09408e0a208909a09f086,
    0x09609108808e0a208508b09a,
    0x1960960820a500000c0000910870840a109208d09a09b08c09908b,
    0x18308300000019d09d18908918708719809800005803e0000a00960820a508709d0a209b09a09408b086,
    0x18508500005c00008a0870a509a08e08d08609509908c08b09e098094,
    0x09c09a08e08308a0860a209409b08d,
    0x0a008d09e09d08a089098,
    0x09d0990950940a2089088,
    0x09e09d08e08a08d098,
    0x0910920a40880a209a095085,
    0x08608d0a108e08c09c09a092085,
    0x08609d09f09b08c08a0a108e098091087,
    0x09808c08a0890910840a409d08709f09e09b088092086,
    0x08d09d0880a209408509a,
    0x08d09e0a009d08a08709a,
    0x08c0a109a08509d08a09f094087,
    0x18508500006400008809d09f09b08509e09c09908c094087,
    0x08808608c08d09e08e089098,
    0x08b0890850a209108708c098,
    0x19409400001c0000880a509608a09e09f08c08709a,
    0x09d08a0860960880940a208c087098,
    0x08d09f08608b08e09a,
    0x08b0970950940a208a089,
    0x1890890000001850851a40a40840000001920920840850a400007a02400400009e09d08f08a0900850950860a408b099,
    0x38c18c09128708700028c08c19138718700005602e00019409418908918608619e09e18c08c0000001a10a100000018908900007905c04c00009e0900870950a308b09a099088,
    0x18508500000019609619009000000019d09d0a408309300006c00f00700009608f0880a209d08308b0a109308608d,
    0x18f08f00000018b08b09300002f0270000a309f0860a208b09508408d,
    0x08b08a0940a108f08509a,
    0x0a30a10890a208b0950a008f08409a,
    0x08708b0940a108f084099,
    0x1950950000670000a20a109508b09609f090084099,
    0x18b08b0000570000a00a309b09209f08708d,
    0x18b08b0000170000a108b09109f0900a3087099,
    0x1830830000580000a30840a109f09308b08708e0a008609909c09008d,
    0x09008f0a109f08709a,
    0x0a30a209c0940a008f09f09008509a,
    0x0a109909a08708e098,
    0x08f09f0a108709808d0a309708e086,
    0x0a208708d09909a08e,
    0x0a209108408d09909a08e,
    0x08808f0a209c08b09e09208408d,
    0x0830910840950a308809b08b099,
    0x0900960000430000a109e09c08608b09b08d,
    0x0a20910830a008609c08b09b09a,
    0x0920a209e08609c09a,
    0x0840a109508609c08c09b,
    0x18b08b0930000530000a209408b08709e09008309b08d,
    0x0860a109108309c09b08d,
    0x0a20a109e08609c09b09a,
    0x09d09108309c09b08d08b,
    0x09d09108309b09c09a08b,
    0x0a209108b09f09c09408509a09b,
    0x08f0850830a109408608d08b,
    0x08e08609c08d09908c,
    0x09808708e08d09908b,
    0x08708b0940930a308f084,
    0x09d08f08308d09b09908c,
    0x0900a408609508b09b08c09e08308d,
    0x09e09809108509909b08c,
    0x09d09008309c09b08d08b,
    0x09e09108409c09b09908b,
    0x0a309908209d09b08f09808d08b086,
    0x09d09b08609c08d08b,
    0x08f09b0840950a308608c099,
    0x08c0920a20890a308f083099,
    0x0a208609b09c09808d08808e08b,
    0x09d09b08609a08d08b,
    0x0a209b09908609a08b,
    0x19109108808209e0000060000a109208308b09c08d,
    0x09e09008308b09c09a08c,
    0x09d08f09808e08509c09909b,
    0x09d09b09c09a08608b,
    0x0960a309d09a08608b,
    0x09d08609c08d08c08b,
    0x08308e09b08c09908b,
    0x08d09908908e09b09a,
    0x08808d08b08f0a309b09c094085,
    0x08d09908908e09b09a,
    0x0a408d09208409a08e08c,
    0x0a008608b09909c08c,
    0x08908b0a108e08c09208409a,
    0x0840990930820890950a508b08c09f086,
    0x09908709a08e09c08c,
    0x09d08c08609a08d08b,
    0x09d08609a08c08d08b,
    0x09e08c09908609a08b,
    0x19709708500001c00009c09408e09708a0a109e08709a08b08d09d089,
    0x18d08d0990000001a10a108500005503c0000a208f08a09e09c08608b09d08d089,
    0x09d09909409808b0a208a089,
    0x18408400000019009000007807700008e08c0850a30a009508d08709c,
    0x0a209c09d09b09f08708d,
    0x09e08908809d0850a209c09508709b09a,
    0x09408f0a108609e08b08709a,
    0x09d09f09e08e08909b,
    0x09d08808d09b09c08b,
    0x08e08a0970a108908b09d08d087,
    0x0a309b09f09d08709a,
    0x18f08f08300002c0000850840a109209c09e08b08609a,
    0x09c08208e0970a108b09a087,
    0x0a308b09d09e0820a509f09708e087,
    0x09108208e08608b08709708d0960a1089,
    0x0a309f09c09e09d08709a,
    0x38c18c09128708700028c08c19138718700005202a00018608619e09e08318c08c19b09b18b08b00000018908900007904c00009b09c0900870950a308809a09908b,
    0x09d09a09b08e09908709c08c,
    0x09d09a09908c09b08b08f083098,
    0x0870a508f08309909808c,
    0x0a008c08d09b08808b099098,
    0x08b0a209d088089099098,
    0x19b09b0910000270000a209a0960840a308e08909308d09d09908a,
    0x0a308a0a209408d09808908e,
    0x0a009909808d09e08908a08e,
    0x0a008d09d088089099098,
    0x0a208608409e08708b08d08e,
    0x0990920a208a08e098,
    0x18808800004400008f08c0a209b08808b099098,
    0x18908900006a0000950860840820a309309908e08809d08d,
    0x0a109a09508c08a09e09308309d098088,
    0x09909a08e08709c08c,
    0x08b08909d09909808e08a,
    0x0850820840980920930a308e089,
    0x09b08809508a09609a0990980a308e089,
    0x09908b09d08909808e08d083,
    0x09b0990970940a2089088,
    0x08e08d09b0960a209909a08b08a,
    0x08c08f0a308609c099,
    0x19109118e08e18c08c18308309309000006b00008d08808608309f0a408e08f09908c09c087,
    0x09908708b08c09c09b,
    0x09d09a09f08709c08c,
    0x08309d09c08608b09809908c,
    0x08d0880a009a09008509b09c09908c08b,
    0x18c08c00028308309b00038318319b00005a01300019509518908908318f08f18b08b18808800007904c00009b09c09909008709a0970a308b088,
    0x09e08a09808b09c08d,
    0x08709c08a08909909e09809b08e08b,
    0x09a08a08708608c09b09e09108308b,
    0x09f19b09b19a09a18f08f00004d0000a509c09a09e09d09908608b,
    0x09a0910a508c0890a309909508708d08a09d086,
    0x08909809609a08e08c0a4082,
    0x09208f08e0890970a109608208d,
    0x09d09908b0890a109008e09209a09c08d08c082,
    0x09708d08908e08308c09908f0980a108b088,
    0x0980890920930910900a108508e09b08d,
    0x08a09c09209b0930910850a4088,
    0x08308209208e0890900a108b08808d,
    0x09d08d08409609808b08909a08e08c,
    0x09d08809c08d08e09b,
    0x08d0880a109108208e08b,
    0x08d0880a109108208e08b,
    0x08808d0820a409209b08e09c087,
    0x09d09808d08908e09b,
    0x09509108508f0880920a4087,
    0x08c09808208b08808f0a208a08d,
    0x19709709400005700009908508c08209308e0a109c09a08f09b088,
    0x1a20a200000019409400007807700009a08409d09c08209909808e08f08809b,
    0x09009508a0940a108f085,
    0x08608208f0a109c08d08e08c088,
    0x09d09909a09e08908e09b,
    0x09d09b09a09e08b0980a009c09908c08f085,
    0x19909909600007b00009b0a209208e08b08a08d,
    0x18508508400000019509509619309308400005c05b0000a40910a308908c09c09b08e08d08f088,
    0x0a408d09b09808808b,
    0x09109e08e0970870a108f082,
    0x09d09008d0890a408f08209e09a08608b,
    0x19e09e00000018c08c00000018908900007a07904c00009b08309909209c09a0950a408b088,
    0x18908918808818408418208208300006c0000850820a409809909a09b08f08d08e08c,
    0x08e0a508f08309809908b,
    0x09a08808d09b09809c,
    0x0990920a008708d09f09408509a,
    0x0a208f08209e08708e08b08d,
    0x18a08a00000018808808200004c04400008e08b0a208f0a008808d09a,
    0x08e08b08208f0a208809a08d,
    0x0880a209008208c09808e,
    0x08208d09909b09a098,
    0x0a109e09809109908709f08c08e08d086,
    0x0a108208709909b09a098,
    0x0a209608208b0a008d08c09b09a098086,
    0x19309309209000005700009a0820a209809408c08d08608e,
    0x0860a209e09809408d08909a08e,
    0x08d08209d09908c08909b098,
    0x0a209a08a0a009d09808b088,
    0x0910a509d08808b098,
    0x0a208d09e0a008909a08e,
    0x09708d09208b0870a008609d08509a,
    0x09e0980860850920a509609c09909a08e087,
    0x18908900004c0000910a008d08809b09909a,
    0x29309308708300039319318718300003701c00018c08c18408418308319509509f00002e00008408209d09a09808d09908b08e,
    0x19109100003f00009209b09908e08c08d08b08209a,
    0x08e08b08c09b08f08409a09c,
    0x09a09909c09809408608b0a008e089,
    0x0a008f08d09908209a08e08c,
    0x18b08b09900001d0000a209508d0860a508e08c08b08909a,
    0x18d08d00001d0000a109e09c0870a008809409b08e08d09808c08a,
    0x18a08a00004c00008f0a008b08609b09909a,
    0x18708700005600009d08d09a08f08a09508c0970a3082,
    0x09909a08e08709c08c,
    0x1890890000360000a008b08908308e0990950840930a508d08c,
    0x09e08809f08c09c09a099086,
    0x08d08409b09908f0a508e08a,
    0x19e09e00005600009f09509009c08c08909a09408b0a3082,
    0x18e08e00003d00008a08708508b09c08208e08f0a509b09a,
    0x18908908400005400009408b08909109b08a0870a108f08d09909c08c,
    0x18808800006e00008a09f08d08f08b0860a5094082,
    0x08d08608e0970a5094082,
    0x08409809108f0a508b08609e087,
    0x18908900004c0000a209108d08609b09909a,
    0x19a09a00038a18a08928208200028a08a18938218200006703400018c08c18508518308319209218808800000018d08d00007d05603d00008c08808a09f09109b0900a5082,
    0x19209200028a08a18900038a18a08900005402700018d08d1880881860861850851920920000780760000a009f08a09b08209008c0830a509108b,
    0x08608b08c0990a5091085,
    0x08609008b0970a5091085,
    0x0a009f08909808e08d0a5083,
    0x18908900004c00008f0a008b08609b09909a,
    0x18a08a00004c00008f0a008b08609b09909a] = some [] := by
  decide +kernel

-- p = 73, a1 = 3, a2 in [3, 20], 325 certified tuples
theorem c11 : mainCheck2 73 3 3 18
    [0x18708700028408408a00038418418a00007301a00019009018b08b18508518408418708700007c06c00009a09608f08b08409d0830860890a209909308d,
    0x19709700006c00008b08409e08d09309908f0a2096085,
    0x0a30850a109f09b08909609908f084094,
    0x18708700028908928408400038918938418400003300a00019009018408418708718208218e08e18508500007c03c00009d09908408c09509a0890a209208d0a1086,
    0x18708700019d00009d00007304a00019009018e08e18508518408418708700007c03c00008d08409a09609e08c086094,
    0x18708700000019f09f00007c03c00008d09b09709d09908c086093,
    0x18708700000019f09f00000019709700007c03c01c00009708e09908b0a208909d086094,
    0x18708700000019f09f00007c03c00008d0890a209908c086093,
    0x18708700000019f09f00007c03c00008c08508408e08d09a0a1089094,
    0x18708700000019f09f00007c03c00009708609a0a209009908c09e08a093,
    0x18708700000019f09f00007c03c00009a08808908c0860a209908d094,
    0x18708719709700000008b09b00005c00700009108409b08e09609209908d0a1085,
    0x1a00a000003c00008409e09609b08e08809909308d,
    0x08608e08b08d099093,
    0x19709700000019f09f00003c01c0000a109e08808d09209908b0940a2085,
    0x08e08508b08d099093,
    0x08509609308e08d099,
    0x08e08d08508b099093,
    0x09409208609608e08d099,
    0x09a08e0a10840a208508c099093,
    0x09008508d09809e08b084093,
    0x08908f09a0a108d084094,
    0x0a309608a08f099094,
    0x08c09308909e08409208e09909808d,
    0x0a208708809009208b09308f099,
    0x08909208e09b0a109308d084,
    0x08c08b09208f08a09308e08d099,
    0x08c08908a0a308809309208f099,
    0x09909808509708c09e09209308d084,
    0x09d08b09c0a109b08a08f08509a094,
    0x0820a408a00000a00008708e08d08c09a094,
    0x08909208f09c08c09a0a1095085,
    0x08708e08b09c0940920a1085,
    0x08d09909309609f085,
    0x08e08c08b09c0a1093085,
    0x09609008c09c093085,
    0x08c09508d09709f085,
    0x0910a10a309a0a2085,
    0x08b0950a0096090099085,
    0x1a30a300005400009008b09308608a0a109c09109609209908d,
    0x09008e09b091085096,
    0x09008e09b089091096,
    0x09709e0890a208e093098096085,
    0x09b09609d09808d094089,
    0x08c09709608f0910a1090084,
    0x18b08b09b00000018c08c19c09c18f08f00007703700009c0a209809008a09d094096086,
    0x18f08f09b00000019c09c18b08b09b00007703700009808e08d09c08309d0900930a009208a,
    0x09008b08709508e08d098,
    0x09d08608a09308b09208e08f098,
    0x09208d09008e09a096,
    0x09a0a009e09d08a093,
    0x08f08d09a086096094,
    0x09409008209d09208e08609a0960a108909309808d,
    0x09d09808d09c096089093,
    0x08d0900990a2086096,
    0x09908e09b09408909308d09a096,
    0x08d09009a096089094,
    0x1a00a000003c00009008b09c09508809108e08a0a20a108709209808f,
    0x08e09008d09e08c08a098093,
    0x08d09009a0a2087085096,
    0x09308508a0920900a009a09608e,
    0x09b0970a208909e08e093098096085,
    0x08b08e09d09808a093,
    0x09d08809509308509209108c08e08f098,
    0x09a0890880a008b08509e09d09808a093,
    0x08b0890a209308e085096098,
    0x09e08709508b09308909208d098,
    0x1870870a009600005900009109008e08409f09209b08809809709308f086,
    0x08709509008c09308f099,
    0x09308e0a309208b08708f098,
    0x09909f08909708e09d0880940a2086,
    0x18c08c18a08a18708700001e00009f09208f09008e09408b099098091,
    0x08708f09009208c093098,
    0x0910890a208808f09208e08d096098,
    0x09108f08709509008b094098,
    0x0a308d0960950900850a008e08a094099,
    0x08708f08b091090099,
    0x0a309809708909609408f09009a085,
    0x0a008c08808b098094,
    0x09709508209e09a08e09208a0a0086,
    0x09d08509408a09a0960a0092086,
    0x0990940960a009808e086,
    0x08d08509908709408e09a0960a0086,
    0x18c08c00000019c09c0000001a30a300006f06705400009e09b09a08d09809909708e0a30a2087096091086,
    0x08f09d0a40a3087086099,
    0x08e0970a1089093096,
    0x08d09f0a2099089085095096,
    0x08d0a109a09608a094,
    0x09809309f0a2086096,
    0x08d09009a089094096,
    0x08d09009a08a096094,
    0x0870a208b08a097096094,
    0x08d08c08b0a4098085,
    0x0970a10a009f095096099085,
    0x08d09c09309f096085,
    0x09809a09709108d09f096085,
    0x1940940a500000e00008b0880940a2090085099096,
    0x09d0a409a0a2087085096,
    0x08f0980930a009f085,
    0x08708c0a209c08609909508f09f085,
    0x18c08c00000019c09c00006f06700009e09b0900a108709f09708f085,
    0x08b09c0940880a10870860980950a2085,
    0x09508f0990a009f085,
    0x0900930910880960a008609a,
    0x0990910a008709f096085,
    0x09609709e09309f085,
    0x08f09f0960a209a085,
    0x08d09208509e09f08a091090098,
    0x08e08b09f087085096091090098,
    0x08b0a009808c0960970a4099085,
    0x09d08909509f08f08d09008609609a,
    0x0900840a109f09a08f086,
    0x0960a008909108d0980a2086,
    0x0850a10870a208f08609609509a,
    0x08f08709008d08e098,
    0x08a0a009f095096085099,
    0x08d09f09a089094096,
    0x08c08a08808b098096094,
    0x09809e0a1094096085,
    0x09e0870860a508b093099098090085,
    0x09808d0970940890a1085095096,
    0x09809e0950940a009f085,
    0x0910a308f09009a085,
    0x18c08c00000018f08f00000019a09a08b00007707306700008e0820a109609b08709709008f09108609f085,
    0x08f0a509008b087094099,
    0x08b0a108a085097096094,
    0x0a008908d09709608f091098090,
    0x0a509708f09809e09509408a09f085,
    0x08c08709208e08b085096091090098,
    0x0a108508808b094095097096,
    0x08708b09508f090099,
    0x09f0a000000a00009608808c09508b094098,
    0x09508808b0860940a2090087099,
    0x18508500002a00009f08908509c09709608c092091084,
    0x0a30a008f090099085,
    0x09109509309909208d083,
    0x0920a409b0850a109108b083,
    0x0970950960a209d089091085,
    0x09508709809409309c08c08509109b08b,
    0x09f18708708600006a00008709608509c0a1090083095,
    0x09909408c09c095096091085,
    0x09108a09409b08609c08c0a1095085,
    0x08c08808e08d099093,
    0x08d099085095093092,
    0x0a209d0a318308309f08a0850000220000980a109108c083093092,
    0x0a309708e08c08208909e08609c092095093,
    0x0a308f08c08b09b0820a1091088093,
    0x09c08209808c09e085095092093,
    0x08e09b085095093092,
    0x08f09c085095093092,
    0x09c08909608e09e08b083093092,
    0x0880a109b09608e083093092,
    0x0980860a109108c083093092,
    0x0860a109b09608e083093092,
    0x0980890a109108c083093092,
    0x08708e08b08d099093,
    0x08808e0a209c08609a09209309508c,
    0x08d099095086093092,
    0x08d09809e085093092,
    0x08d090099085093092,
    0x08909009208b09c09509b09308c,
    0x09609e0930a1085095,
    0x08e08c08b09c0a1093085,
    0x0a108d08308c098091092094085095,
    0x09b0940920a1095085,
    0x08c0830a1091096085094095,
    0x095089096091093092,
    0x08f09909609d093086095094,
    0x09408a09608e08c09a,
    0x0a509908b08708209409309209e097090,
    0x097089096091093092,
    0x09d08608509b09009209a08f096095094,
    0x19009018b08b1830831a10a100000018e08e00006c03f00008f08809908d0830900a208c09b093096091,
    0x09008e09b091085096,
    0x08809008e09b091096,
    0x09609309209808d094089,
    0x09209809108f0850a208a09609d089,
    0x08508b09b096095091,
    0x19209200000018b08b00000019809800006f06b0570000990950900a109609b09308c089085,
    0x09509608c09308b098085091,
    0x09809408808c097085095096091,
    0x09708509409108c0960a208b098087,
    0x08708509c08c09709608b083091,
    0x0980950a209d089096,
    0x09408c09a0a208a096091,
    0x09408c09b091096085,
    0x09008c09b089091096,
    0x08e08408c09c0a1093085095,
    0x09008f09c08c097095096091089,
    0x09b0920850a209608f098090083091,
    0x18c08c00004f00009709609208d0a2089091,
    0x09c08809908d083091095092,
    0x09e08809908608d0a009d09108b083,
    0x09409e09109908a09809509208d,
    0x0a109108509e09608e08a098093,
    0x08a09008d08b098092,
    0x09c09008809d09108f087095094093092,
    0x0890a009b09608e083093092,
    0x08d098086096094092,
    0x09008d08b099092091,
    0x085093096095091092,
    0x18618300008608300005001a00019e09e19309318d08d18c08c08e08b0000570000a108d08608209809a09308c092095,
    0x09708f09e08d083093092095096,
    0x098085093096092095,
    0x0a109408f08809908509309f087096,
    0x08f08e09e09b09708d09409f091087,
    0x09308b08a08609f08709508d08c09209a,
    0x09b09f09009409809608c083091,
    0x0a1088085097096094095,
    0x18808808500006600008908708a0a009509409008b098,
    0x18d08d18408418308300005400008b09f09e0860960950930a1089,
    0x18308300000018b08b00000018f08f00007807703700008209b09d090092091085093,
    0x18f08f00000018b08b0000770370000a40a209509708c09309f089085,
    0x08e08b08808c098091,
    0x09509109d09409209308c09c088,
    0x08809409009c09808c0960a2087,
    0x0920890850a408b086099095,
    0x09408309b09e09509808d08a,
    0x08d09f09609b09208b082091,
    0x08908608d09b09e08b082091,
    0x09909608d082095092091,
    0x09408608508f0a109209109f09c087095,
    0x08c09b08b08609209e082091,
    0x08808d08b098092091,
    0x09908508d09208e098096087095,
    0x18808818708718608618508508900003e00009f09608c09508d08b099091,
    0x09e08608209109209b09608e09509808d,
    0x18a08a08900000019909909a00006e01700009d09009309408808b099095092091,
    0x08f0970860a008a09d094092096095091087,
    0x09f08f08509108d09d08709c095,
    0x19e09e08900001e00009b0870a5086097094095082091,
    0x08d09909109d086095,
    0x0a10890a509808d09608c09109908a095,
    0x19c09c18f08f18e08e18d08d09700005700009b09908e08c09708509d09609409009209808d08a,
    0x08e08609408a09009208d098,
    0x09709308c08709f09b08608809c09009d095092091085,
    0x09e08d09809208609908b08a0a0082091,
    0x09609408308b08d09509b09e09108a,
    0x08809808b0a009c09208d083091,
    0x08609609208e08d098,
    0x09409209008b09508a08d098,
    0x18a08a08900006600009b09408e09e09309009908d09508a098092091,
    0x1880880000001990990a300005603f00008809d09109308c0950850a1082,
    0x0910a109f092085095,
    0x0970860890960940a1092095082,
    0x19709700003b00009808d096093091092085095,
    0x09a08609c09e09409208e0a108c082,
    0x09809309009108909209509e082,
    0x19d09d08a00006a00009a09109308909f09509e096086,
    0x0930a309208709a096094,
    0x18a08a09f00006200009309109d09908a096095094,
    0x09008d09a094086096,
    0x0a109609509f09d093091085,
    0x09508809808b082096093091,
    0x0980960a109e093085,
    0x08b09b09609f091085,
    0x09509d09f096085093091,
    0x09209e096093091085,
    0x08808b09b096093091,
    0x08e08d096088094098091092095085,
    0x09808a09608509f08d0a108b082092,
    0x09108f09c09f095085,
    0x09e09b0970940920910a108508f082,
    0x0980900a509e09b093091085092,
    0x09b0a409c093091085092,
    0x1a40a418408418208208300006c0000a409908609e09609b09209108c093085,
    0x0a108a09d08508d098090092095093082,
    0x08c09b09109d093085,
    0x09208c09b09109f09509d093085,
    0x08d08b08508c098091,
    0x08d09109208b098085,
    0x18c08c09000005b00009608d08a09909808b092091085,
    0x08e09c09a08808b08609509e082,
    0x0a009e08e08709609209809508c,
    0x08e08b08808c098091,
    0x09b09d09109608709f085095,
    0x09a09909408208f09109608709e095085,
    0x0960a109f09008709108b08909509e082,
    0x09b0a108608709609f09e095085,
    0x18c08c08d00005700009909309c09509109d09f08e085,
    0x09108d09b09609e08609c092093095085,
    0x0a109b09909408b09809309609f095085,
    0x09308b08808c098091,
    0x09b096093092089091,
    0x18708700002800009f09409708b08508e09b092089091,
    0x0a1088085097096094095,
    0x09008b08508709a08a0910a2082096,
    0x09408808b08a09a08c098093091,
    0x09f09408b083092093091,
    0x09709509c08d09309608a08509d094087,
    0x09809509309f089096,
    0x08c0890950880970a209408e09609a085,
    0x0a10950880940a208e089098096,
    0x08c08208f09009409509309b092,
    0x0950910a209f087094,
    0x09d09709208c09c09909609408f093095091085,
    0x18d08d18b08b09b00005700009209c09609309508f09109908c085,
    0x08d09908c09c09309609f085,
    0x08808f099096094095,
    0x0930910a10940870a2095088,
    0x1970971900900000000a20a000007d02200009f08d08a08509a08f09808c096093091082,
    0x0910a20960a008708c08e09308909a,
    0x08709a09809108c082094096,
    0x08e0a2087089098094096,
    0x09008c09a0a208a096,
    0x08808708b08e08c098091,
    0x08808708b09108c098096,
    0x19509508500002e00009809009b0950840910870a109609208e,
    0x1990990002a10a138c18c0003a11a128c08c00007d00100018c08c18b08b19909918508519209219109100007f07d00009f09d08d09e09c08809808609a08f08c095093082,
    0x1880880002960960a138c18c0003961961a128c08c00007d04100018b08b18e08e08519709719509519409400006a03d00009f09d08d08f09a098093095096094086,
    0x09a0a409209c095093091086,
    0x09308708e08609c09a08509008b09509e082,
    0x0950880890a108e08b09e08609209a,
    0x18608609d00006a00009f09308a08b0890980860a008c09109209e084,
    0x0a009f0910870a208b08208e09a0a1092093089,
    0x08c09709e087094091,
    0x09009309709b08808c098091,
    0x0950900980960940920a1087,
    0x09008d09609208e09808809c08c,
    0x19209200005b0000a409908709609409709308809509808c,
    0x09608808c094090098,
    0x08b0830a209408809109c09809208e,
    0x08809308b08c098091,
    0x09b0920930840a208808c098091,
    0x08708f08b09108c098] = some [] := by
  decide +kernel

-- p = 73, a1 = 3, a2 in [21, 36], 0 certified tuples
theorem c12 : mainCheck2 73 3 21 16
    [] = some [] := by
  decide +kernel

-- p = 73, a1 = 4, a2 in [4, 13], 398 certified tuples
theorem c13 : mainCheck2 73 4 4 10
    [0x0a209009f08609309608408f08d,
    0x18508500000018508500006a06600009008f0880a109b08409308d,
    0x18d08d09300000018d08d09300001300b00008d08f0840a20890900a1083,
    0x08b0a209d08808408f09308d,
    0x18508500007600009e08f08b0900880920840a308308d,
    0x09209b08f09f09909709008d0840a3083,
    0x38818808400028808818400007902e00018e08e18b08b18908918508508700005600009008f08a09208b0860a308308d,
    0x1a10a118c08c18e08e1890890871850850000001a10a118c08c18e08e18908908718508500005603600009b08f08409d09608609308d,
    0x09e09b0980850a209308b09008908f08d0a1083,
    0x18a18400008a08400004e03900018b08b18908918508518408408700007600009b08f0850a108809008b09308d,
    0x09b08b0900840a108a08f09408d,
    0x18508508700003600009d09b09a09509008408b08f0890a209909308d,
    0x29a09a19d08400039a19a09d18400003900e00018508518208219009018e08e18408408700003600008f09d09709b08409408d,
    0x09e0a208b08808408f09308d,
    0x18508508700000018c08c00007601f00009d09a08b08f08a09609009408d0a2084,
    0x09a08d09d09b09309909708f084,
    0x09b08609d09608408f09408d,
    0x18508508700003600009c09508f08d08909309a0900a1084,
    0x1920920880000001960960a000006c0160000a208509e08409b09608f09909408d,
    0x1a10a118908918508518408408700007600008f0a308b09008a09308d,
    0x1a10a11890891850851840840870000760000900a108f08609a09408b08908d0a2083,
    0x0840a108b08f0920900890990a2083,
    0x19c08400009c18400007904e00018e08e18908918408418508508700003600009b08f08b08409e09708609408d,
    0x09d09c08608b09308f08a09a0a1083,
    0x09308f0880980a208c09c0840900a1083,
    0x18508508700007600009008f0880a109b08409308d,
    0x09b09408f08409a0890900a1083,
    0x18508509f00003600009b08f08c09309908a0a30840a009709008d083,
    0x09d09c09608408f09408d,
    0x0990a308809d09a09709308d08f084,
    0x1a10a118a08a18508518408409f00007600008f08c08608309008b0890a209909408d,
    0x0a209008b08908f09308d,
    0x1a10a118a08a1840841850850a509f00003600009908f08b08508e08409b09d09a09609408d,
    0x09b09409a09608f084,
    0x09b0900960930920a108f099084,
    0x0a108b09308d0990900a3084,
    0x08409509b09408509a09708f,
    0x08b0a20950a109809708f084,
    0x08c08b0950a108f084,
    0x09b093098097090084,
    0x18f08f08700005600009d08509c09609709309008d,
    0x09308608d096097090,
    0x18208209d08700001600008409709f0830960900a108508d,
    0x09b0910900940970a00860a208d084,
    0x0950a10970a008d084,
    0x0930a2099097090084,
    0x0920a109a096090084,
    0x09b09308b098095096097090085,
    0x09c099095096090085,
    0x09f08c09c09609508f084,
    0x08b0950a0096090099085,
    0x08d09908409b08c093,
    0x08909809c09008c093,
    0x09a08b09809308f084,
    0x0950a309909808f084,
    0x0930a308509609908f,
    0x09b08508e0a408b0880900a108308d,
    0x0860830a209d09b09209708408e08d,
    0x0a109809209009a08d0820970a309308c086,
    0x1830830880000540000a109e0900a308309909209b09608508f09408c,
    0x09309009a0a208609208f08d08c083,
    0x0a109c0910920a409d08609608408e08d,
    0x0950900880850830860a208c09208e08d,
    0x08e09a08608c09408d,
    0x09a08a09008c09308d,
    0x08e09a08608c09408d,
    0x0950830a208609a08c09208e08d,
    0x08f09808e08d09908508c093,
    0x08b08909809408f08d,
    0x09909809a08508d08f09708e094084,
    0x18d08d0a300007100009909309209a08f09708e08d084,
    0x0850a408b08308d099090,
    0x08c08608b09209a08d,
    0x08608209a09408e09509f09708f09b09908d,
    0x18208209d00001e00009909408b08209f09709a085,
    0x08709208e0a409409b08d090099085,
    0x09a09208c09b09908d09308b084,
    0x09808d085096099090,
    0x095093097096085099090,
    0x08e08d09908409b094,
    0x09509a09c08709409708f,
    0x09509a09808c08709409708f,
    0x09808c08709709408f,
    0x0a108709c09209b09509a09908508f,
    0x09808c08709709408f,
    0x18608619109108900001c0000950850a408408d08c09a09709408f,
    0x0a50a109808b08409408f,
    0x09808f08c09509909408b,
    0x08309709608e0900a108508d,
    0x09e1820821880880830000140000a40840a209a08809208e09008d,
    0x0950a209f0a108d085,
    0x09a09409709f08d085,
    0x08f09608e08d09908508c093,
    0x09909c08908c093090,
    0x09a09209b08e0a108c09309c083,
    0x09e09409909108e09709a08b085,
    0x08609a09709408f08d,
    0x09208f08d0a209a085,
    0x0990a408e0a208408609a,
    0x0940920860960a208e08509a,
    0x08e09308d09909608f09208c,
    0x18508508208a0a40a008900000600009a0a308d09908508c093,
    0x08508f08b08d09c093,
    0x0930a308f0a108409a,
    0x09609c09509709f084,
    0x0a509208b08609709f08409a,
    0x09408d09609f09a084,
    0x09808d08608b0a309708f09c085094,
    0x09209809f09708f08608d,
    0x0a208e08c08408b09a094,
    0x09609d08608b09a094,
    0x09909a09709608e08f085084,
    0x1a30a308700004a00008409d08609609208a0a308308d,
    0x0a208409309b08308d090096,
    0x0910840870a308309009608d,
    0x09b0920a308709a096,
    0x18408400002a0000a409a08c09b08b09509109f098096090084,
    0x0910900870a309608408d,
    0x1a30a308700006a0000a008b08609d08a09309009608308d,
    0x09d0830980a209409009608d08a,
    0x18b08b18608618508500006a00008a0a109c08409908e09309709008d,
    0x0a109d09409009708a08308d,
    0x18b08b08708500006a00009108f08a09309008409c0890a008308d,
    0x09b0930980a30900a008d08a083,
    0x09108b09008608d0960940830980a308a,
    0x09b0910920900a008a083099,
    0x08509b09308d090096,
    0x0a309108f08609c08309009608d,
    0x1890890000540000a209109309c08409a090096,
    0x09709e09a09609d09808e093089,
    0x09109008e09f0940830980a2089,
    0x09808f09d09308909108e096,
    0x08f08309709e0a208e09809308a,
    0x0920910900850870a208609a096,
    0x09c09408609a090096,
    0x0920990890940900a108d08f084,
    0x09009609d08909408d,
    0x18f08f00005300009c08409009208f08609608d,
    0x0a30910890830a009808e09009708f084,
    0x08f09d09408609a096,
    0x09209908508f090096,
    0x09309908508f090096,
    0x09808c08809108408f0900a1083,
    0x09809108409709609008f,
    0x09209908408f090096,
    0x09909109709609008f084,
    0x08f0900a008909308d,
    0x09409908408f090096,
    0x09909108409709609008f,
    0x09709609309008d0a2089,
    0x09c08709409008b08409208d,
    0x09208e0a109008a08509508f,
    0x0950960a009308b08e0a2090084,
    0x09109b0a308a09708e09309808f084,
    0x09508f0a309308b08e0a2097085,
    0x09709e08f0830a208e09308a,
    0x09b09509208908d0a209009f08e08f084,
    0x09008f08d0a009308e0a209108a,
    0x09008b09d08909408d,
    0x09609409908f0a2084,
    0x18a08a09e0880000280000a209f08909b08e08609409608d08f,
    0x0910900a109908f084,
    0x09209009f09908f084,
    0x09408e0900a108f084,
    0x09008b09d09808d094089,
    0x19e09e08800005800009108908e0a208d08609608f,
    0x08609408e09009608f,
    0x18908900000c0000900830910a108909308f08d,
    0x09208e0900a108f084,
    0x0890960a309709808f09008b083,
    0x09209f08909608e08f090097083,
    0x0920a008f09008e096084,
    0x0a309f08f08408b09009508a094099,
    0x08c09508b0910a3084090,
    0x0a408d08b08e08409c09309a090,
    0x09109809708f084090,
    0x09b09509209009d09a09409708d08a,
    0x09c09d08a09409a097,
    0x0940a009a0870a108408e090,
    0x0950a109309c08409a090,
    0x09208e09908d08709c0a1085095090,
    0x09209a0a109c085095090,
    0x09408d0990a00870a108408e097,
    0x09c0930a108508709a097,
    0x09708809508f08b09209409c09008708d,
    0x08f0920a00870a2099090084,
    0x0940a208f0900a3087086099,
    0x09d08909409a097096,
    0x09d08909409a097096,
    0x09d08909409a096097,
    0x0a109408609a097096,
    0x08709309a097096090,
    0x09308608d096097090,
    0x08409b09608a09808f0a1083090,
    0x09109709608408f090,
    0x08b09509f08f090099085,
    0x0960910a1084087099090,
    0x09809409709108d096090085,
    0x09108d0a308f097085090,
    0x08e0a209608f084090097,
    0x09009a0950a2097085,
    0x08f09f0960a209a085,
    0x1930930000280000a409209b08409609708f0900a2085,
    0x19309308c19509500001b00009c09408b0970950900a308d08f084,
    0x08d08c09609108f0a2084,
    0x09208c08b09108f09008d097084,
    0x08b09208d0960a1084,
    0x0920a308d0960a108f084090,
    0x09109709608f090084,
    0x09b09909108f090084,
    0x08708f090095096085099097,
    0x09509f08608e09708f,
    0x09709f08909409a096,
    0x0980910a1097096085,
    0x09408e0a108f085090,
    0x094091085084090098097096,
    0x09909809509108f097090085,
    0x0910a309a08f090085,
    0x08f09808a091097090,
    0x09808b09508f084090,
    0x0a30a009908f090085,
    0x1880880a500001c0000830820890a309a08e09208c08d,
    0x08909808f09008c093,
    0x0a409408508c09909609008f,
    0x08f09a09709308e099098,
    0x08f08d08408e099094,
    0x09508e0a209808f084,
    0x08309708e09909808f,
    0x09508e09909808f084,
    0x08b0a408a08309808e08d,
    0x08608b09209808e08d,
    0x09008b08a09208e08d,
    0x08d09909109608909309808e,
    0x08609108e09009608d,
    0x09a09509008f08c09208e08d089083,
    0x09b08c0a409008e08f099096086,
    0x09008c08909208e08d,
    0x09908b08409208f09808e08d0a4089,
    0x09f09809108608208509408b09208e08d,
    0x09809008b08a09208f08d,
    0x08d08409009809608e,
    0x08608d08c09308409909808e,
    0x19009000003d00008f08209a09f09008e08d09308a,
    0x08a09a09809b08c093,
    0x08709f08209a0980a2093089,
    0x09e08e08d09008c089093,
    0x09209908f09809008e08d09308c,
    0x08e08d09008c08a093,
    0x09a09008c09208e08d09308a,
    0x09809609408408f08d,
    0x08a09008b09208f08d,
    0x08c08909009808b09309208d08e,
    0x08508408f09208e08d090096,
    0x08a09008c09208e08d,
    0x0900950860980970990a209408a,
    0x08409a08e09008c093,
    0x09a08d08608b09009809709208909308e,
    0x09909c09008c089093,
    0x09109809009f0a2089083,
    0x0980900a208f0a50970a108e08d089083,
    0x09108609709808e08d,
    0x09808c08909208e08d,
    0x09808609008509308b09208f08e08d,
    0x09809208d09008b0860a2097094089,
    0x18d08d00007100009a08d0990a208f086096093,
    0x09009709208408d08e,
    0x08708b09208e09808f,
    0x08809408f09808d08e,
    0x08909408b09209009908e08d098,
    0x08709a08c08e098093,
    0x08409008e0a208c08a098093,
    0x08b08e09d09808a093,
    0x09509208b09a0a208f08408e098,
    0x08709a09609308e098,
    0x09008d0a209208f08e0930a009108a,
    0x08b08e09d09808a093,
    0x09208e0a2084099098,
    0x08d08e0a208408c09909808a093,
    0x0a208a084092097099098,
    0x09009709208d08e084,
    0x08809809709208d08e,
    0x09008308208908f08e08d0a009108b,
    0x09a08e09c0a50a1084,
    0x0a208d0870980a308908e097094,
    0x0a40940a10840890980830a309908f08e,
    0x0a209e09d08508409909008f08909708e094,
    0x19709700005600009408408308908208e0980a309908f0a2086,
    0x09a09308509d09109909708e08f084,
    0x18c08c09500004f00008508309409909208e08f09008b,
    0x0890a309209d09309809908e08f084,
    0x08c0830820a408b085096099,
    0x0960a409008f08b09208408d,
    0x19b09b00039119118d09000029109108d19000007302500018c08c18208209318e08e18f08f18b08b00006b05700009008e08c09409609208f08b087084,
    0x09808d08508e099090,
    0x08e09a0970a3087098,
    0x08e0870a3098086095099,
    0x09c08408f08c09b093,
    0x09a09909809609408708f093084097090,
    0x08f09d0a2087097094,
    0x0a008508409c09309009709a08f,
    0x09808c08709709408f,
    0x09809b08709709408f,
    0x09309009f08709708f,
    0x0a509a08b08709709308f098,
    0x0a508b09508709609a098,
    0x0980940a0097084090,
    0x09908b09408f084090,
    0x09309f09a09808f084,
    0x09008c09b09308f084,
    0x0a508609909b09309009708f,
    0x09808f08e09a084090097,
    0x08e087096099098097,
    0x09808709c09b09408f,
    0x0990890a008b08f087097094,
    0x09808c096094099087097,
    0x0890a309809c09408408f090,
    0x09809408f09f087097,
    0x09109c0980a308409408f090,
    0x09308d09809908b09408f090,
    0x18f08f00005d00009908709c0900a008c09508f0a408e098086,
    0x08408e08c09409708d,
    0x09808e0820a009a08a09208f08d,
    0x0860a209709809108c08e08d090082,
    0x09809c0940960a008a082,
    0x09509309109c09209908e08d08c082090,
    0x0950910a308509609908e,
    0x0910a30a1085096099,
    0x08809809509208e08b08208d,
    0x08709a09609108e098,
    0x09e0910a408709808e0860990a3082,
    0x0990850a209a098087094097,
    0x19109100007300008c08e08d09a0990870a209608f082,
    0x09609308f08b09208e09809c083,
    0x19c09c19209218b08b1890890a500003f00009c09008708e08c09f09708f0850a1082,
    0x09208e09009a0a1089082,
    0x09208e09009a0a1089082,
    0x08e09f09a09009908508d0960a108f086,
    0x09709008208e08609909a09608f0a1089,
    0x08208f09708d096090,
    0x08d09608908c093090,
    0x08209009709a08f08d,
    0x08b09a0910980a2089082,
    0x08609a0940a109208908d097,
    0x09608f08c09208d08e090,
    0x08609108e09708d096,
    0x08709e09709c085093090,
    0x08d09608908c093090,
    0x08709a08c097094096,
    0x08f08909309709a090,
    0x09909509009a0850a109c08c09209608f097093086,
    0x08209d0a409808f08608d097,
    0x0a108209108f09709008d08e08b,
    0x09808808209108d08e09b0a4085,
    0x08809c08d0a408b08208e,
    0x08409708d0a408b08208e,
    0x09809608d08b09108e085,
    0x09608d08808b09108e,
    0x08f08409709008d08e,
    0x09809509709108d09609908e085,
    0x0980860820a409108d08b09308508e,
    0x095091097096090099085,
    0x09509809709a0990960a408e08b,
    0x0840820a409b09209808d08e090087,
    0x09808708b08e0a409b091085,
    0x09f09008209208c09708f08d08e086098,
    0x09c09b0a009209809108f08808b08e0860a4085,
    0x0950900a309809a08d08f089082,
    0x09309c09100002300009109009609808408d,
    0x0920a008b08609008c09108f08e08d084,
    0x19b09b00007700009408e08c09a09009508b0a1087084,
    0x19e09e00008800018800005402600018e08e19409419009018208219e09e00007807700009609409208c08e08d084098,
    0x1a20a209f00000019609619a09a00006e06d00009708c09109808b09208e099084,
    0x091098097084090099,
    0x08208e096098097099,
    0x09e09809709408f0a1085,
    0x090098097096099085,
    0x09c09508f090099085,
    0x09809e08e09609508f09f085,
    0x09208b0a309808409a08f090099085,
    0x09d08d08b08809009b093,
    0x0a208409908209f09108c08608f08e08d,
    0x1a40a400003400009809709608f08d09908508b0a108809009108e,
    0x08b0970860a209a08509108e,
    0x08f08409709008d08e,
    0x18308300004c0000a109108f08b09708d08e,
    0x08609c08b09909308d09608e,
    0x08a08708608f0a308d08809309008e,
    0x19609608f00001d00009808d09609a0930a3090085,
    0x09108d08f0a308b09309708508e,
    0x08608d09909c093090,
    0x19409400000019609608f00001f01d00008d08709809608509a09708e,
    0x08409809108d09608e,
    0x0a209809108d09608e085,
    0x0a508900000600009809109608d09908508e,
    0x09709c08d08b093090,
    0x09b08909909a09509809709608e,
    0x0a308e0870840a109708c08f08509009f082,
    0x0980940870a208509a09709108d08e] = some [] := by
  decide +kernel

-- p = 73, a1 = 4, a2 in [14, 36], 94 certified tuples
theorem c14 : mainCheck2 73 4 14 23
    [0x1a10a10860a300004a00009d08809008f08e09809609109b09308d,
    0x09908c08a08e0a008209a08f08d,
    0x08d09a09608e0a008a094,
    0x09008d09f08f0a1085,
    0x08e08c09709408f085,
    0x09e0900850a509c09308608f,
    0x08b09209a09708708f,
    0x08808e08b08c08909b091098,
    0x09808d097092099090084,
    0x1850850a309900001d00009008d08b0a40a008408609a,
    0x0a109908709a096098,
    0x09d0990900920880a40840a208609a,
    0x18908900002c00008e08d08a08408609f09709809608f,
    0x19009000003d00009008c09708b09d08a093,
    0x1a10a100000018f08f00007807700009709609508b09209308a098,
    0x1a40a400002c00009c09208c09b0840a408509809709909a08f,
    0x09509209008c09c0a309809309a085,
    0x08f09f0960a209a085,
    0x19309300002c00009209f0910880a309708609a,
    0x08b09b09608908c093,
    0x08409b0880930920960a2099085,
    0x09008d08709809709f08408f08e085,
    0x18a08a18908900002400009709209b0a508408e09909a,
    0x08909b0920840a008c0980970a4099085,
    0x19109100005400009f08209209b08d09709909a,
    0x09009609808d0a0084,
    0x08b08f08608809109808d0a0084,
    0x08b09208d096098084,
    0x0920a308f099090084,
    0x08f08d08908e097094,
    0x18208209e00000019609600006c03d0000960a208c09208e08d09408b098084,
    0x0910980a009708408e,
    0x08809009908b09109809708e084,
    0x0910820a208f09008409708e,
    0x29c09c0a308d00039c19c1a318d00007d04100019109118508519609618e08e18d08d09900003d00009209f0900a008f08d08409a,
    0x08709308f09008e08d,
    0x09308d0860a108f0840a3082,
    0x0a209f09a08d08f084,
    0x0860a309a09009b08f084093,
    0x09f08e08d09a09509c09108f084,
    0x08d08b0a509f08908209a,
    0x09009f08609a08d08f,
    0x09009f09808d08f084,
    0x09509f08609008e08f08409a,
    0x08f08e09008d09609c093,
    0x08409209809709009308b,
    0x19309318808818608608400005a00009b0880a409808409c09009708d08f0860a2082,
    0x0a009109808e08d0890820a2086,
    0x0870990960930a208f086,
    0x0a209e08409809609a09708e086094,
    0x08808c0970820a209608f08e08d,
    0x09108d09f08608409708f,
    0x08908708d08f09f086099095097,
    0x1a20a20a000007600009f0860990a308e084095097,
    0x09f08408d0990a3087090097,
    0x0a009608e09809908408c095097,
    0x09108d08f09f087085097,
    0x0a109209d09009908f09709308a,
    0x09509008a08208d09f09a08408f0a1085,
    0x08d0a008908209a08e097,
    0x08c08709f08d08409408f,
    0x08d0a008908209a08e097,
    0x08d09f08909a094096,
    0x09308d08f08e08409009a,
    0x19309318808800000009f08600006e01200009a08e08508a08f0a508d08b0970a3082,
    0x09808e0840a109708f0960a308609f082,
    0x08f08d08608e097094,
    0x0860a309609a098087097094,
    0x0980a008c0a10a50a3085,
    0x09808f09608c0a5087097,
    0x09408509a098097096,
    0x09808c097094096085,
    0x09808409008e0a308c09108f0a1097085,
    0x08b0a509f09a097085,
    0x08c0930a308f085090,
    0x08d0980a308409a0a5085090096,
    0x09509808d09608408e,
    0x0980a009308d08409608e,
    0x09a09808f0a509f097085,
    0x09a09808d0a50a0084085090,
    0x0970a508f09009a085,
    0x0910a308409a08f090,
    0x28208219938a18a00038218209928a08a00006503200018608618808808419209219009018508500000018d08d00005603d00009608c08a09709b0900a50850a3082,
    0x19209200029909928a08a38518518900039919938a18a28508508900005202500018808819209218608618408418d08d1850850000780760000a509608a08308e08209b0970a208f08b091098090,
    0x0940a108408e09f09008f085,
    0x19209218808818608618508508400002e00009b08208e08409f0a20a509008f085,
    0x0900850a209a098087097094,
    0x0850a309609a098087094097,
    0x09a09d0a509f097085,
    0x0a009f08909808e08d0a5083,
    0x09a0990890820a308409008f08d09b08e0850a5086,
    0x0990850a308b08d09209f098084097,
    0x08608b098096094097,
    0x08b0a1092098084096097] = some [] := by
  decide +kernel

-- p = 73, a1 = 5, a2 in [5, 14], 460 certified tuples
theorem c15 : mainCheck2 73 5 5 10
    [0x09e08c0920a409008b0a3083,
    0x0a109809c08f08b0a3084,
    0x09809709c08f08b0a3083,
    0x09b09609e09308d083,
    0x09e0a209208808408f09308d,
    0x08f0880a109a09309008c0840a3083,
    0x09e09309509b0920990a3083,
    0x09b09709e09408d083,
    0x09b08c0a40900a109408d083,
    0x09e0950860920840990a309408d083,
    0x09508808f09409208d,
    0x0950840a208f08309209308d,
    0x09608f09408409208d,
    0x09508f093092099083,
    0x09209b0a109008b099083,
    0x09609e093092099083,
    0x0a519709708700002c00008809b0850950a3093083099,
    0x0a108f09409208d084,
    0x09809608508309c09508f0930a308d084,
    0x0900a109309208d084,
    0x0930a40950a209108b084,
    0x09508f0930990a3084,
    0x19009000002c0000880a109b08309409208d,
    0x09309a09608f09d0a3084,
    0x09b0a108308408f094099,
    0x09609e0990930a309208d083,
    0x0950a2093092099083,
    0x09108d08b0950980900a109b09308c083,
    0x09909c0970a308f084,
    0x09309809c08f08b083,
    0x09909b08409c08f08b,
    0x0920a409109b0a1083,
    0x0a20930a409108908f08b083,
    0x0a409c08b09009a09308f0890a1083,
    0x09208d09808509508b09109b0a1083,
    0x09809009708b09d0a209408d083,
    0x19c09c08d08608c09200004500009409009909b0a1083,
    0x09809109b08409009c09409a08b095083,
    0x09c09209909b0a108908f,
    0x09c0950a209909208e09308c09b08b083,
    0x09308409209909008b,
    0x18908908700000019a09a18608600003c03a00009308c09c09209909b0a1084,
    0x1a50a508700003c00009108809c0a1094083093099,
    0x18808800009100019100007700400018d08d1830831850851840841880880000780760000a209d09a09c08d09308308b,
    0x09308908f09208d08b,
    0x09809b09309909108b083,
    0x08d09b09009c08b083,
    0x09308809909c09008b,
    0x0930920940a109a09608f084,
    0x09a09109c0a208b084,
    0x0a309808e09208b09008a0a2083,
    0x095094093092099084,
    0x0930a50a10a308f084,
    0x09309208609a08f08b,
    0x09309208908f08d08b,
    0x08308509c0a209808409108b,
    0x08e08309b09408b08d0a3084,
    0x09409909b0a108f084,
    0x09b0a108308409409908f,
    0x0940820930a309809d08b09b083,
    0x19a09a00000019e09e08800006d05800009a09c08908609208d08f08b0a2083,
    0x08309109308b09208d,
    0x09308709209a09608f,
    0x09408d0a109a09809309209908f08b084,
    0x0980a20a30a108908f,
    0x09808509b0a109c08308b08f,
    0x09409b08c08a09309909c08b08f,
    0x09909108b0a30a2083,
    0x08e09b0950930940a30990a208b083,
    0x09c090095094099083,
    0x09108e0940a509c09609508f084,
    0x08409309c095094099,
    0x09109708c09008b0a3083,
    0x0a109e08d09309109709008408c08b09b083,
    0x0a208708308f09308c09b,
    0x09608f0950a209c084,
    0x0a108708f09408c09b,
    0x0a209408b08c09008309b,
    0x0a10a009308c09b084,
    0x0a20a409c09009b084,
    0x09809709c09b090084,
    0x09109208609908b095,
    0x0a209208609e08409509308d,
    0x09409608609e09308409509a,
    0x09008309209509308d,
    0x09309009a09209108d08b084095,
    0x09309609e08409508d,
    0x09109009208609a08b095,
    0x09309a09208c084095090,
    0x08e0a20830a109b08509c,
    0x0950830a209108809009b08d09c,
    0x08c0a108308509c096090,
    0x08c0a108308509c096090,
    0x0a108609108f08409409909b,
    0x0a10a009408b09208d084,
    0x0a209509309909009b084,
    0x08f0a109409209a084,
    0x09609e0860a209a08409c,
    0x09609108f08d0a209c084,
    0x09409208d09a0950a208b091084,
    0x09509c09009209a084,
    0x09008309b09308d095,
    0x08c08309608f09c095,
    0x09608f08609c08d095,
    0x09009308609409109b09a095,
    0x09109509308309208d,
    0x08409009208d08b095,
    0x08c08309608f09c095,
    0x08409909608f09c095,
    0x09608f09c09508d084,
    0x0a10830940a309908409b095,
    0x09608f09c08d095084,
    0x0900a308609a08b095,
    0x08b09a095096090084,
    0x09408d09b090083095,
    0x09708b09509b090083,
    0x08f0a108508609908b095,
    0x09108c09c09b08408b,
    0x09108c08309b09c08b,
    0x09108e08d09309c08309a09b08408b,
    0x08d0a109308409c09208c08b,
    0x09109c09408c08308b09b,
    0x09308c0a108b085095,
    0x09b08308209109509308d08b0a2089,
    0x09208d09108408b09c09509609308c,
    0x08d09508b09c089097090,
    0x0940930a408308a097090,
    0x08b0950960a1089090,
    0x19409419609619009000001700009a08209809209008408b095,
    0x09109a08308c09509308d08b,
    0x08d08c0910890970900950a308b083,
    0x09309808308b095090,
    0x09008b0a509308d09d085095,
    0x09209308d08c08b097090085095,
    0x09408d09c09709d0950a308b083,
    0x09308c0a109009508b083,
    0x08c09409a09608b095090083,
    0x09309808b095090083,
    0x09408d08b09108408f0a1095096090083,
    0x09709f08409509408d08c,
    0x09c08909409008d09b08b,
    0x08c09c09408408d09b08b,
    0x09308d09609009409508c08b085083,
    0x19709700002c00008709c09909408308e0a208509b,
    0x09208809109308d08b,
    0x09c08409208d09b08b,
    0x08c09108309c09b08b,
    0x08e09609009c09b08b0a2085,
    0x09609109f09a0a208b085,
    0x08309309909709008b,
    0x09109308409209908b,
    0x09309d09208d08408b,
    0x08409109909408c09c08b09b,
    0x08709109308d09908408b09b,
    0x09709109c0a208408b,
    0x09309908708d08b0a208409009b,
    0x09808e09209409a0a109b08b084,
    0x09309808b0970a008308e09508509b,
    0x09d0960910830a208509a08b,
    0x0a108c08508e0910890a208409209a08b,
    0x09609109d08b0a209a085,
    0x08f08d09c09509609f08c085,
    0x08309308b09409909b,
    0x09509108c0a109b084,
    0x09008309b09308d08b,
    0x08608309b09909108d09409a09708f08b,
    0x08309709c09109308d08b,
    0x09608909109308d08b,
    0x09108309309208d08b,
    0x09608c08309309109c09208d08408b,
    0x09709309109c09208d08b084,
    0x08309109309208d08b,
    0x0a10920a409408b099090084,
    0x08509408d09b09008b,
    0x0a10850a0097090084094099,
    0x08f09609500001900008c09808909b097090,
    0x0920990950a109b084,
    0x09b093092099090084,
    0x09308608c09709508f,
    0x09308c09708f095084,
    0x0930a509d0a308308508b,
    0x08308d09509c09608f,
    0x09308608d09509c08f,
    0x09808c09309108d0a308308508b,
    0x08508f08b09308d09c,
    0x09208908f08b09308d,
    0x0a108d09108f09209a096090084,
    0x08c08f08b0a109a094084,
    0x18208219d09d00000009b09500006f0190000a509c09109609209a0a208b090085083,
    0x08d09408c08b095096090084,
    0x09609308f08b09508d09c09408c084,
    0x09309c09a09b099083095094084,
    0x08c09709d08308509b095,
    0x08608d09509709608f,
    0x08d0970a309d08308b,
    0x08c0960a109d08308b,
    0x08d0a109b090083095,
    0x09408a0a308d09b08309008b,
    0x09108c09c09609508f085,
    0x08d08f0a109b095083,
    0x08409309808b095090,
    0x09108508d09608c0a1095094097090083,
    0x08f09f08d09b09309c09708c084,
    0x09709409109009b09309c0a509508f084,
    0x08d09908409b09308c,
    0x0920a309309008c083,
    0x08c08e08d099093083,
    0x08e08509a09b09308c,
    0x0950a209808f093084,
    0x0950a208809808f093,
    0x09d08d09b09908c084,
    0x08e08d0990930a3083,
    0x09809c09909008c083,
    0x09409b090095099083,
    0x0840a309208308f09c08c,
    0x09b090099095092083,
    0x09308d0a409e08c084,
    0x0a309d08309c095099,
    0x09809109008409b09308c,
    0x09209c09009308c083,
    0x08e09a08309408c093,
    0x09208b09809308808f,
    0x09209b09808808f08c,
    0x09409509b08c09208f083,
    0x09b0950a209408808f,
    0x0a509209a08709709408f,
    0x09108309409b08c093,
    0x09109408c0a3093084,
    0x08f09b09908b094084,
    0x0a509d08e0a209408c084,
    0x0980860a109108409509b08c093,
    0x0920850a108409c09509008c093,
    0x09b0960a409e08d083,
    0x09e09c08b0950a409008c093083,
    0x09b0a409609e093083,
    0x09209109b0a108d083,
    0x09b09e0970840a408d09208e089,
    0x1850851a00a009000006700008c0a209108b0a408808408f093,
    0x0900a208c09208908f093,
    0x0a409208e0880a309b08409009308c,
    0x09808a09909109b08c,
    0x0980920820890910a109b08c08d083,
    0x18c08c09c08d09200006100009109009209508409b0a1094083,
    0x19a09a09600002700009809108b09d09a0940820970a309308c086,
    0x1840840a200007900009408e08709209309c09e09b08508c,
    0x09209c08909009308c,
    0x08d0870a409e09c09308508e08c,
    0x0920a308909009308c,
    0x09009508d0a108c09b092083,
    0x09009409c09309209b08508f08c,
    0x08809e09c08a09b0940a108f092083,
    0x08d08309209109b08c,
    0x09608d08b09409e0920a209308c083,
    0x09c09409009b09509308c09208f083,
    0x08b09e09b0940820960920860a208c093083,
    0x09a08209c0a108d09208f088,
    0x09c08a0a109a08308b08f092,
    0x08509e0a409008b084099092,
    0x0a308c08308209b09509809108b084093,
    0x09008309b09c09308b,
    0x0920820830980840a109109b08d08b,
    0x09209c09509b08f08c093,
    0x09808809b09509108408c099,
    0x09508f0850830a408b09b09108408c093,
    0x08c08209109b0950a3088099,
    0x08c09509b00006100008508409a08f09208b,
    0x1910910000670000960a409c08b08f0a2092093083,
    0x09c09609308f092083,
    0x09b0950a208f092099083,
    0x08b0a409308908f092,
    0x09809409c08f09309208e08b083,
    0x0a409e09309208b083,
    0x0a409e09a08509209c08e09308308b,
    0x09809e0a209208408d,
    0x09309208608b09808f,
    0x09908609808c09709b09509308808f,
    0x09209109808f095084093,
    0x0a209109809508f084093,
    0x08c0a40a309308808f,
    0x08c08509408309809609c09209308b08f,
    0x09808809108c09208d,
    0x0a109108209b08f09808b09208d086,
    0x09c08c08409909b0a109208908f,
    0x09808a09b09908f08c,
    0x18208200000018e08e0000580570000a108209208b09308c091098083,
    0x09c09709b09008c09209508f084099,
    0x08c09409809208908f,
    0x09209b08509609908f,
    0x0930a109c09809408308b08f,
    0x08e09b09308c092083,
    0x09809009308c092083,
    0x0960a208908309309208f,
    0x08b08808f09409208d,
    0x09808d09208309909709e093084,
    0x09308d0a409709e084,
    0x08d09908309308b092,
    0x0880820a209908b086092094,
    0x08e08b08d0990a3083,
    0x09a0a009b09308c083,
    0x08d08609909308c09b,
    0x09808c09b08f093084,
    0x09108e08d0880850a209509209308c09b083,
    0x09808c0a308808408f093,
    0x08b08d09b09908c084,
    0x08808d09609909008c,
    0x09109208b09b08d083,
    0x08409c09009908c092,
    0x09308309b09a09208d,
    0x08808f09409a09208d,
    0x0900a408c08e09b085093,
    0x08f09608e08d09508509308c,
    0x09809008309b08b08d,
    0x09008c08309b09308d,
    0x18f08f09700007d00009b09509809608d08b088090,
    0x0830950a4096084092090,
    0x08409309509609008c,
    0x09009b0a109c08408c,
    0x09b09909a09308d08408c,
    0x08d09608509509308c090,
    0x08d09908509509308c,
    0x09609a08b0a309b08d09f083,
    0x08b09b09609108c08d083,
    0x0a309a0a208809909b09108b08d083,
    0x09009308d08c083092,
    0x09409209a09508c084,
    0x08609409908d09609009508c,
    0x0a40960a309b08d09408609f083,
    0x09b0830990a309309a087090,
    0x08d09609f08509c08c,
    0x09308d0a409f08c084,
    0x0a508809a08409109b0990a3083,
    0x19f09f08800004c00009408209608608308d09209f09108c09808b,
    0x08b08409c09009308c,
    0x08b08308c09509308609a094,
    0x08c08309709308f08b,
    0x09109408c08309308b,
    0x19f09f00000c00009d08b08308709409a09c08f09308c,
    0x09909509708309209308b08708f094,
    0x09209308b08c09c08808f,
    0x09608b09a08709409708f,
    0x09e09508b08209d08d09409608e083,
    0x09b08f096082099095092,
    0x09809708708e09208d08b,
    0x09609d08d08609509c,
    0x18e08e00006b00009309808f08208e08308d08509e09708c08b,
    0x09208b08808509c0a108208d,
    0x09209c08509308b09508308c0a1082,
    0x09b0a409708908c09309e082,
    0x09508a09609009a08c,
    0x08b08509508c097090093,
    0x09609508909009308c,
    0x08b0a109e08509508c,
    0x0910a108b09c09308c095085,
    0x09e09308308c092095,
    0x08f09208a08d09508508c0a1082,
    0x0a109308c092085095,
    0x08d08b09508c0a1089082,
    0x0960a108909709a09009308c,
    0x0910a108309209508c,
    0x0a108d08b08409a09508c,
    0x09b09608909009308c,
    0x0a408708f0a108b08d08509c09308c,
    0x0a208b09d09508c0850880a108208d,
    0x09908f08b08309f09508d08508c09c082094,
    0x09009a08509508d094,
    0x0950820a108a08c09709a09308e08b,
    0x19209200002600008608b0a30890a108209a08c,
    0x09c08e08409b09208d,
    0x08e09c09309b0a1088082,
    0x08208b09509c09a092,
    0x09c09009b09608e0950a208c093085,
    0x09c08f09b09608e09508509308c,
    0x08c08309c09b08d08b,
    0x08f08409209b09908b,
    0x08e09b08409909208b,
    0x09b09508f09c08c099085,
    0x0890a509609309508508f08c,
    0x09b08f09509c08c093083,
    0x09409809609909108e08508b,
    0x08408f09509c09308c,
    0x09608808d09b0910a109908508b,
    0x09508308c09c09208d,
    0x09509808908e09b092,
    0x08d08f0a109b095085,
    0x0960940a109508f085,
    0x08f09509308308c092,
    0x0940a109509208f085,
    0x09709609408f085095,
    0x09409808e09b09208b089082,
    0x08c0a109208408d08b,
    0x09108b09509c09a093084,
    0x09c08309309709a08609e08208b,
    0x09808f09109c0a208b08409b08d,
    0x09808c0840a108709e08209208b,
    0x08d09c08b08c084093092,
    0x18808800004c0000a109e09808c08409408d09208b,
    0x09808e09b08d08b092089082,
    0x19809809619709700004f0000a508b08509c08c08d09009b099084,
    0x09609a09808c08609209e082,
    0x09709308f08c09b086095,
    0x09709308808f08c09b095,
    0x0a109609708308a09e08209308b,
    0x09609309508c08609208f,
    0x1a30a300000019909900007e07d0000a408d09608c09508b08608f,
    0x18c08c00006b00009b0a109608f09a08608b,
    0x08f09509308c083092,
    0x09c09609909309208909508f,
    0x08c09508709809209c08b09308f086,
    0x09608808f08d08c09208b,
    0x08f09c0a109a095085,
    0x08b09009a0a1095085,
    0x09308f08c0a108308b,
    0x0960900a20a50a308f099085,
    0x09c09609009908c092083,
    0x09208509609909508f,
    0x09609009308c092085,
    0x09609308908c09208f,
    0x0960a50910a108f08b08e089,
    0x0990910870960a408209509308c09f085,
    0x09f0a309a09209308d08b085,
    0x08e08309309208b08d,
    0x0a109308809208b09a09508e08c09c,
    0x08e09509309208b08d088082,
    0x3a41a408b1960002a40a418b09600006d02300019109118208219209218e08e18c08c09800004f00008609a09708e08b08d09c,
    0x08f09909409b0a30a108d08b085,
    0x09409809e08309b08d,
    0x08f09408509509208d,
    0x09509708d08f09209c09a09d085,
    0x08e08309309208d08b,
    0x09509608e08d08909008c093,
    0x08b08909609108c093,
    0x0990940a40a0084092,
    0x18b08b0000710000950850a508d08b084097090,
    0x08e09908d08b08408c093,
    0x08508e09409209908b,
    0x08d09908309309208b,
    0x08e08b0a109c08408c,
    0x08609009c08909208e0930a108d08b,
    0x08309308f09208b08d,
    0x08b09508409c09008c,
    0x0a108b095092096094098088090,
    0x0930880a408909409609c08c08b091083,
    0x08409008c09309909c,
    0x09208209608b08d08808e09c,
    0x08e08b0a108409c08c,
    0x19509500007900009509409308d08908e09b,
    0x09308c09609108e09709d0a2094085,
    0x09308408e09408c08d095085,
    0x19f09f00000018508500004003e0000a109309a09409b08e092,
    0x09508c09909b0850a309408d08b082,
    0x08a08809f0a1096082092094,
    0x08209b09209a09c095,
    0x09f08b08d09c093096082092,
    0x08f08309808a09b08d0a2082094,
    0x08309508f08c09c094,
    0x09209d0a50a208f09c094085,
    0x09508f08c09c094085,
    0x09608d09508509408f,
    0x0a208408308c09509208f09608e09a09408d,
    0x0940a208709209a08f] = some [] := by
  decide +kernel

-- p = 73, a1 = 5, a2 in [15, 36], 41 certified tuples
theorem c16 : mainCheck2 73 5 15 22
    [0x0930830a009a08c08b08e09808209b,
    0x08209a09308d09208b,
    0x09508b0860840a408909a08e08c,
    0x0820930a209408b08d084092,
    0x08209708c09209108b08d084093,
    0x08708c0a508209709e08d08b084,
    0x09808f08d08e09409708208b,
    0x08b08d08c083093092,
    0x08209609408e09c09a09308d084,
    0x08d08c08309309208b,
    0x0980960910820860a109a08d09409309208b,
    0x09b08e0860950a50a108f08409f09908d097082,
    0x09809708e09009208d08b084,
    0x09808908d08b092097090,
    0x08309908c0a5093084097090,
    0x09809208d08b084097090,
    0x08d0a509f0a409008c093084,
    0x08c0a508f08a08e0a209309208b083,
    0x09809409008b08508c09209b0840a1083,
    0x08e09b08c083093092,
    0x09109a09309c08c09208d084,
    0x08b0950a308d08c09208409a,
    0x08308c09208f08b08d,
    0x09808709608d08f08609509c,
    0x09208f08b09308d09c,
    0x0a308508409f08609609509c0930a109a09408c082,
    0x09608e09c09508c084,
    0x0a309b08f0a109a094084,
    0x08609209408b0a508909008e08c,
    0x09008d09408609209a,
    0x08e08b09508409c08c,
    0x08c0a309f0a108409a,
    0x0a309508409c08e08c,
    0x18308309f09d0000480000a10a009308f08c08409508e098090092,
    0x19f09f0870000580000a108408f09509608e08c092,
    0x08308e09308b09208d,
    0x1a10a100000e00008e08a0840930a108209a092,
    0x09508409608e08c092,
    0x08b0a108409c09008c,
    0x1a10a10000560000a109309608d08309009509408c08b,
    0x08c09e09d08509209a08f09608e084] = some [] := by
  decide +kernel

-- p = 73, a1 = 6, a2 in [6, 12], 378 certified tuples
theorem c17 : mainCheck2 73 6 6 7
    [0x08d0910830a209008908b08f,
    0x0940830a208e08b09308d08908f,
    0x09609d0920a40a3083,
    0x0a009809c08b08f0840a3083,
    0x0900950920a40a3083,
    0x0a519e09e0a100005600009b09608f0a40a009308c090083,
    0x0880a408c0920a3096090083,
    0x18808800004c00009509308c08a0960920940830a409b08f,
    0x09009b08b0a00890a409308f084,
    0x19409400002c00008908c0920a409b09609408f084,
    0x09c09109f09009b08c09308f083,
    0x09308e0a009209d09108c08b09008f083,
    0x19e09e19509518508500003600009509108f0a409f09308c090083,
    0x19e09e0a100000018808800007602c00009309208f0840a40870970890a309809109b096,
    0x09f0910840a409708b0a3090083,
    0x09c08309109509208d,
    0x09208f0a409408d096090083,
    0x1950950000560000850a208f08309309909609108d,
    0x08409209909109b096,
    0x19a09a00004f00009208e09d09c0850970a309109608f08a,
    0x0860830a209608809409208d,
    0x19709708b00005d00008e08a09609d0930a408309709008809208d,
    0x09209609909408f095090083,
    0x09e09809d08909408f0a308d084,
    0x09c08309208d0a3091090096084,
    0x09209909f09008d0960a3084,
    0x0a109108b09e08308809208d,
    0x19e09e0880000540000a50a208909e09d09108708f09609208d083,
    0x09e08609608f09408d,
    0x08f0990830840a309b09609408d,
    0x09008408f09409a096,
    0x09c0a00940a4097090083,
    0x09109c09b09709008b084,
    0x1940940880000140000840940a408509b09708b0a2089,
    0x09008e09d08509709108b083,
    0x08d0a309d09708508b0a2089,
    0x09108309408b09808a09b09708f,
    0x0910900970a308f084,
    0x08e09108b09408309808f,
    0x0910900970a308f084,
    0x28508500038518500007b02a00019009018408418308319e09e0880000540000a50a209808909c09409008308b08f,
    0x08308d09109008b08f,
    0x09f0930980a308f084,
    0x08e09108f09008b083,
    0x0960a309909808e09f08f09008b083,
    0x1880880000001a40a400007c07400008d08609a09308f09d08308b,
    0x08d09b09009108b083,
    0x18e08e18d08d1860861830830a00a40000540000a50a209e08908409109208608d08b09d083,
    0x08c08708d09109c09409508f099083,
    0x09c09009409109e0a008a083099,
    0x09b0a409009308508e096,
    0x09208409809009109b096,
    0x08f09409d08309308d,
    0x1880880000001a40a400007c07400009a09308f09d090083096,
    0x0940900a209d09a08c093089,
    0x09409c0840930900980960a208a09d089,
    0x0900930a409609d08a089,
    0x09009109b09609d08a089,
    0x08f0930a409d08908a096,
    0x09309d08a08909409a096,
    0x08709a09509408409308d09d089,
    0x0940920870960830a109309a09709d089,
    0x09609309d08909408d,
    0x09008b08f08309d08d094089,
    0x0a20a508e08909609409009d097083,
    0x08f09d09408609a096,
    0x1a40a400003c0000a309408d08f09809308a08b09509d083,
    0x08609809108b09d08f083,
    0x08f09d0970940a408a089,
    0x09d0970940a40a208a089,
    0x09108e09209009a08509508f,
    0x0a50a209e09108609808908b08f,
    0x19709700002e00009208a0870a009408809308b08e09d09b08d,
    0x19709700002e0000a109308d09f08b09108e08809408209d085,
    0x08b09408808f09208d,
    0x09608208b09308e09b0880a109c08d,
    0x1880880000001a40a400007c06c00008a08708509d09109a09308e096,
    0x08d09b0a109009108b083,
    0x08909409209008d08b,
    0x1880880000001a40a400007c06c00009a09408809d08408e08f09208d08b,
    0x18908908700000018608619a09a08700005e01e0000910860a109709909b09608409d08f,
    0x19a09a0a000003e00009209008409f09b088093099,
    0x09709508508309408f09d088093099,
    0x18808800028d08d38718728908938418408600038d18d28708738918928408418600005b00200018d08d18808818c08c18508519e09e18408400007c05c0000a209d09109a0900820920a108f08308d09308e08b,
    0x18808800028d08d08600038d18d18600007b02200018e08e19409418608618408418808800007c05c0000a50a209108908209208e09309009d08f08b083,
    0x1880880000001a40a400000019809800007c03c03b00008e09a09d08f09109309008308b,
    0x1880880000001a40a400007c03c00008e08709408608309c09b09a09d08f096,
    0x09309108a0820a108708409208d08e09009608f0a308b,
    0x09a09509409109b09008309609c0880a209908b,
    0x09208f0950a108a08c094099097090084,
    0x18a08a08800002400009b09108e0820880a208a08b09408d08f,
    0x19e09e00005c0000890a408809408d0a208a08b08f,
    0x09009f08a08809408f08d,
    0x1830830a000001e00008b08209008a09209a0a108408f,
    0x19009008c00001f00009c09409209f09908508a09509d09a09009708f083,
    0x09c09908309009508f,
    0x0910a409c08509508f,
    0x09109609008509909c09409a09508f08a,
    0x09d09208409409a096,
    0x09f09508508209409208a0a208f09809308e09d089,
    0x09208f08a0910a208709609d098089,
    0x09308f09d08709a096,
    0x1890890a200007100009c09209109e09508d08509d09f08e08f084,
    0x09c09109e0a109a09508909b09608a,
    0x08609409008b09208d,
    0x09408708e0a208b09208d089,
    0x09f09709108e0860a109509a09308d08408f,
    0x0860a209109308d08908b08f,
    0x09308709209a08f08b,
    0x0a10a308808f0840980a2089,
    0x1a50a518808818308300002c00009b09208608e0a2096094098084,
    0x19e09e08800005400008409408908209009609208e0a208a,
    0x0a109209008b09408e0a208f089,
    0x09309108f08d08b09809208e0a1090096084,
    0x1820820003a21a22980980002a20a239819800006700900019d09d18c08c18d08d18208219a09a18b08b00007006f0000a509208508f0960980890a009009408e083,
    0x08e0a209408d0a308f084,
    0x09f08e09308408f09408d08b09d09b08a,
    0x28508500038518500007b02a00018d08d18608618408419e09e08800005400009108909b0a50a109308a09708f,
    0x18a08a0880000540000a509309b08e08609609408d08f,
    0x08b08309d09409908a09b09708f,
    0x09e09109c0a509508f084,
    0x09608309e09c09109409508408f099,
    0x0900940860a508d08908b08f,
    0x09409309809d0a3089084,
    0x09c0950930870a508b08309409008e09708f089,
    0x0970930870910830a20a109808408f,
    0x09308209709409008309a0a108408f,
    0x0930a509508608e09409708d08408f,
    0x09309f08409408d08f,
    0x18e08e18d08d18408418308308800005c00008909b09408a0a508709608f,
    0x0980900a509408908b09d083,
    0x19109118e08e1860861840840a400005c0000930840920820a509408909008b09d083,
    0x09608f09809408d090083,
    0x09108a09008b09208d,
    0x09509d0920a509309808b090083,
    0x08b0a208909b09008e09409d097083,
    0x09c0930830a509008909608f,
    0x18f08f08b00000018f08f08b0000250150000a208909008e09408d08f097083,
    0x19e09e00000019e09e00004c02c0000910890850a509308308b08f,
    0x29209209119400039219219109400003b01200018e08e18208219409418408418308308800002c0000890a509409008308b08f,
    0x0910960a508909308e09208d097083,
    0x0830a509408e09008909608f,
    0x18e08e18d08d18908918608608800006c00009108e08909309208b0a509008f097083,
    0x09418600019408600005203b00018e08e19009018908918308308800006c0000890a509e09c08d08609608f,
    0x19e09e00000019009009518b08b00000019109109509708b00006c06504500009108d08e0850890970a508309308b08f,
    0x09409108e08609208f08b0a2098089,
    0x0910830a509308d08908b08f,
    0x19e09e0a400002c00009108909b0840830a208e09409809209608f,
    0x09f08a08909309408f08d,
    0x09008b08a08208809909d0840940980a2089,
    0x08b08209308309209a0a108408f,
    0x09f09c09308e08c09e08b0a50a108f084,
    0x0930920a30900960a50a108908f084,
    0x08e08b09009c0a108f083,
    0x09908e0930950920a509d09008b083,
    0x09f09c09909409209309008f08e09d08b083,
    0x09408d0a309f09108909609008f08e097083,
    0x09509209108e09f09b0840a3098094099097083,
    0x08e0910a108f0a2083,
    0x18c08c19209219009000005900009209008709809d0910a508f08308b,
    0x19a09a1880880a200007900009c09009509e0930920a508e096084,
    0x08e09109c0a109b096084083,
    0x1990990a00830900000610000a509609008d0a3085098099095094084,
    0x09309208e08f0830900000610000a308a085095094099,
    0x09d0940890a308f0900a408b08a,
    0x1850850a200007d0000930900a30a009508b0a4083,
    0x09d08c08508b0a309209b0a4090083,
    0x09b0860960930910a308c090083,
    0x09b0a008408709308c090,
    0x09408d09109b090083,
    0x0a10a009408c090083,
    0x08c09d09108409b090,
    0x0a308d08209f09809c0950910a4087,
    0x09809709c0a309b090083,
    0x09609809c083095091,
    0x09608608b09508d091,
    0x08f08608d08b095091,
    0x0910a009408c084090,
    0x08b09508d09109b090083,
    0x09308c090083095091,
    0x08b09509109b090083,
    0x08e08b095091090083,
    0x08b09509b091090083,
    0x08509009b09708b095091083,
    0x08c08f09c095091083,
    0x09808b095091084090,
    0x09308c08309b095091,
    0x08708d09309a09709109509c08f,
    0x09308c09b084095091,
    0x08f0a008c09309a09609b090084,
    0x09d08d08309009b091,
    0x09609809c084095091,
    0x08c09c08409009b091,
    0x0860950970910900a309808b084,
    0x09e08509908b09209a09708a095,
    0x0a009109208709308409508c090,
    0x08b0830a209408d08609b09108c08a090,
    0x09309a09208c084095090,
    0x0a109d09008c09108d084096095,
    0x09209109b09008d083,
    0x0a109109508609e09409008308d,
    0x08309b09508e09009208d09c,
    0x08c09b08b083091090,
    0x09108f09c08708d095,
    0x09209a08408f09c091,
    0x08f08608d08b095091,
    0x08f08608d08b095091,
    0x0a10860a309408208b09809609208d,
    0x09b08708c08f09c091,
    0x08b0a309b083091090,
    0x09b09109008608708b09208d,
    0x0a10920a309409f08708d,
    0x09308c090083095091,
    0x09408708c090095091,
    0x08b09509b091090083,
    0x08508b09509b090091,
    0x0a109409908709a096095,
    0x09308309009a09209108d095,
    0x08309509709409a096,
    0x092085094099096095,
    0x0a109309608409409109509208709a,
    0x08509609108b095090,
    0x09e0890870820830a409f093085099096,
    0x0930a309f08709a096,
    0x19a09a08e00006700009c09309809208d0a308508a09b,
    0x09309f09109209508709a,
    0x08f09d0920a409b090084,
    0x08309508f09409909b,
    0x0a109309908e09d09208d08409b,
    0x0a019c09c08e00005700008909a09909609509709408d087,
    0x1970970000650000970940930a309909109009a087,
    0x09208408f09309a091,
    0x08d08c08309c09009b091,
    0x08c09c08409009b091,
    0x09009f08508a09608c091,
    0x08f09c09509e09a084,
    0x09408b08309209a091090096084,
    0x08609509b09109008b09208d,
    0x09e08f08609f09409608408d,
    0x0a1086087094099096095,
    0x08308c09509709408d084096,
    0x09709409f08d096084,
    0x0a50970880910830920a308c084090,
    0x0a308d09008709a096095,
    0x09208d09b091090083,
    0x09f088085094099096095,
    0x09d09a08708309e0850a30970960950a4090084,
    0x19a09a0a50000001960961840840a200003f03d00009e09809308f08c09109c09508b083,
    0x08f09108d09b08c0970a00a4083,
    0x09308c08408f095091,
    0x09309809c08f08b083,
    0x08309309108c08f08b,
    0x08d08309009308b09508c0a1089,
    0x0a509408e0a108b08308f097,
    0x08f09809308c09709b090083,
    0x09408e0a108309b08f,
    0x09a09008e09709f08c08b08508909b,
    0x09e09508e0a109b083,
    0x09a09709b09c08308b,
    0x09809c08309708b08f,
    0x0a008c09709c09009b08b084,
    0x0980a008d09109c08409009b,
    0x0a00880a308509008c09509c09109708b089,
    0x09f09008d08f08609d09708308b08e091,
    0x0a30a009808c09f08e09309609a087,
    0x09f09a0870960890970a309b091085,
    0x09108c09708f08309009b,
    0x0a209409c08709709b09808b,
    0x08c08308f09709b08b,
    0x0a309409808e09108b08308f097,
    0x08308d09109008b08f,
    0x08b0a10a008608309309108f09008d089,
    0x09108c09c08f090083,
    0x09e08508909209808b095,
    0x09808e08709c0910a409309e08609208c090095082,
    0x08c09e08609508f0a409408b09c091082,
    0x0a109b09809208d08b08508e0a0091090095083,
    0x09e09809108308b095,
    0x1a00a000000018a08a0000780760000a408609e08d0a109108b097085095,
    0x09e09208609808b095,
    0x08b09c08509109009309709509608c,
    0x0930840890870a409408209609d08a,
    0x08309d08d08b095093082090,
    0x08c08b0a10840870a209d093082097,
    0x09d09308c084097095,
    0x08608b094099097095,
    0x09108308b08d09309509009d082,
    0x09808308d08b09109309509009d082,
    0x08c09108308b095090,
    0x09e09108609608d09d085097095,
    0x09e09208209109d08408309809008b095,
    0x08409a08b09c08509509308c097,
    0x19d09d00003a00009d09409508409308c097,
    0x08509508b09609109c09309709008c,
    0x0a109e09b09008d09d08a083,
    0x19009000003d00009208d0890a108f08409409609809508b,
    0x19d09d18208208d00007300009f09008a08d09b08f08e092091083,
    0x09c09308f0830950a009108a0a408709d082,
    0x19809808c00003b00009208b08e0830a209108a097,
    0x0870a008e09c08409109809b097,
    0x08c09b08408f095091,
    0x0980a309b0900a109609508f084,
    0x08b08709408c08f091,
    0x18208200004c00009b08608509d08309008b09509c,
    0x08309308c08f08b091,
    0x09508c09408b099084090,
    0x08509509b08c097091,
    0x08608309909109d085097095,
    0x09b08a0990a3085097095,
    0x09609108b09509b090083,
    0x1870870860820000240000a308608209109d08f08308b,
    0x08c09208d08f0910a3095083,
    0x09c09408d09509709109b08e090083,
    0x09b08709609209409809908f08308b,
    0x18d08d00000018b08b00007b07900009408d09009b09109c09508f084,
    0x19c09c18f08f18b08b1890890840a300003d00008e08c08509909309708608b08f0900830a1082,
    0x09708f0a109009a09408a,
    0x09308c0950980860a108f08b089,
    0x09709409909108b0a1085095,
    0x0930a109108909b0920950a408f085,
    0x09c0a009609309108809e0860a4082,
    0x09608909a09708c090093082,
    0x09809008e09408c08608b08f0890a1082,
    0x0970a109a09009408e089083,
    0x08d08308c09309009508b0890a1082,
    0x19d09d08a00006a00009a08d09308b08309e08609609508c0a1089,
    0x09c08d0960a1090083,
    0x09d09709409a089096,
    0x08d09109d09508a097,
    0x08f09408908d09d09609708a,
    0x09509409a08a097096,
    0x08b0950940a408a097,
    0x09309008d08a0a108f08b089,
    0x09d08908309409808b095,
    0x08b0830a209a09109c09008a09608c,
    0x18c08c09400001b00009e09c08b08c09709509a093089,
    0x1a50a508800000018c08c00005003b0000a409e08309d09709309009608f08d091089,
    0x18708700000019a09a00003803700009709308d08b08309509109d09608a,
    0x09408608b09a0840a108709d082097,
    0x08609a08f09108d08b095093082,
    0x0850a108e09708f09809308d09508b083,
    0x09509009408609a096,
    0x19609600005200009e09b0850980840870a308a0900960a1082,
    0x0a508f08c08709c08d08b0830a109d093082,
    0x0820870930950840a109608d097089,
    0x0900940980a308b095097089,
    0x09409a0970a1086082096,
    0x0a509408e0860820a1083097096,
    0x09509409a08a097096,
    0x08e08508408f09709308c0a1083090,
    0x08609809108b095090,
    0x08e09709c09208808409608c0a1083,
    0x1870870000380000a309108d08b0900950a509409608a,
    0x09e08f09809409108d09b090083,
    0x08d09608f0a1090083,
    0x09109c0000001860861870870000450200000a308c0880a108d09809609408b095083,
    0x08209609108b095090,
    0x08609409809008b095,
    0x09009409a09708a096,
    0x0a109c09008909a096097,
    0x19e09e18c08c08300007900009e08a08808308209308b0a308909a097096090,
    0x18f08f19509519209208400002a00009308708909209e08508e09b,
    0x09508808f0820830920a408509b,
    0x09c09d09409708d08b092082,
    0x09e09d08309809709308d09208908e09b,
    0x0950a109208e08909b,
    0x19d09d18208208d00007300009f09d09509409808d08709108e09209a09008f085,
    0x09909608d08b0870a009009209108e09b085,
    0x09c0920a50a109509b085,
    0x0970950a509609f08e08f085,
    0x19e09e00000019209200000019c09c0a200003803703600009f09609409909309209008b09109508f08c084,
    0x08e09008909408f0a109a084,
    0x09308708d0890960a109409209808b084,
    0x3a01a038b18b0980002a00a028b08b19800006700d00018c08c19d09d08d18208218e08e18b08b00000019409400006b0570000a509208c0900a008e09108b085083,
    0x09308d09609b08e092091083,
    0x09f08709908309409609509808b085,
    0x09c0920990a109509b083,
    0x09f08d08509e09709509108e09b083] = some [] := by
  decide +kernel

-- p = 73, a1 = 6, a2 in [13, 36], 177 certified tuples
theorem c18 : mainCheck2 73 6 13 24
    [0x1970970000560000910870950930a408809c08b0a2082,
    0x08e08409e08709c09409909708209b,
    0x09509408a0890a109609308e08b08709d082,
    0x19d09d00005600009e08708909f08309308e09b,
    0x09c0a108e0820870940890a40a2096085,
    0x09109f09409a0a2085,
    0x08409d08f08709308e096,
    0x09e09708408309409308f09209008e08d08b,
    0x09e09108409509d08209209a08f09708b,
    0x18b08b08208709d09909400006100009309108f08908b09208d,
    0x0960a109108a08309309708e08b,
    0x08708609c08f09d08209b091,
    0x09009a08308508b0910a2082096,
    0x09c0960a109d08308b,
    0x08d08b08708509c08308f0a2082096,
    0x08d09d08f09c09708b085091096,
    0x09f09a08a09709608b,
    0x08509409208d09b08b,
    0x09108709e08308f09708e08b,
    0x09c09a08a09708e0940900860a1082096,
    0x19509500002e00009809a0940960830950a208a09709109008b,
    0x19e09e18d08d18b08b08300007900009a0860a208309509709909c09008b,
    0x09e09908e08b08f0a209c091089,
    0x18708700000019d09d00000018908900006c06a05600009909509408308f09c09108d0930a40890a209708b,
    0x08509c09408a09708f09d09a087,
    0x18f08f00007900009509409309208e08909b,
    0x08b09c08f0a208709d09a085,
    0x08d09a08709108509d08f09708a,
    0x09d09109208709709409a,
    0x09308f09d08709a096,
    0x09709f09409a089096,
    0x0920a309708a0a40960a208b089,
    0x08f09309109d09a085,
    0x09309708f08409508e096,
    0x0a209108f08908b09208d,
    0x09d0920930a409009708b084,
    0x09908f09d08409b097,
    0x09408e08b09d087082097,
    0x08408f0a1094099091085097,
    0x09308f08e09d09208d08908409b,
    0x0990a108b09d087082097,
    0x19f09f00000018508500004003e00009309008309d08f09608e097,
    0x09908e08f08509109d0a109b084090097,
    0x0a208d09109208e08f090089,
    0x08e08a0850970a109409a096092082,
    0x08d0910a109508a097,
    0x0990a20830a109309d08b092082,
    0x08d0830a209c09308209608f,
    0x09408708e09709608f,
    0x09908e09509408b09a08a097,
    0x09408d08c0a508a08e0920a208f08b089,
    0x0a108d08509c09708f,
    0x08c0a109709508f085,
    0x09908f0a108a08309b095,
    0x08d08509c09609708f,
    0x09008e08509d09508f09108408c097,
    0x1850850a300003d0000980a208509c09109b090084,
    0x19709708608308f0a100000d00009c09408e0a209d087082,
    0x19009000000019b09b00007d07900009c08e09d0930860980a208409108f082,
    0x09208808f09309a091,
    0x09c08408f09508908c09b091,
    0x09d08c09709508408f091,
    0x09509408a0870850910840a208609a096,
    0x09109908f09c09408c08a096,
    0x0920960860880940a208509a,
    0x09909108f09408c09c08a084090096,
    0x19209208d00004700009f09c0920910a209508909a08709d093082,
    0x19e09e19909908d00006700009f0a10870950910a2093082096,
    0x09509308e0a209f08208709a096,
    0x09f0950940a208709a096,
    0x09209a08a09709608b,
    0x08d08b0a209109d085,
    0x18c08c00004f00009408c09109c08f0a108508309009b,
    0x08909208b0a209609708609a,
    0x08d08b0a209109d085,
    0x0940a009108808609d08509a,
    0x18a08a08200003400009208408f08e08b0a209609a087,
    0x09108c09708f084095096,
    0x19b09b00000018808800000019309300007903002c00009c08a0880a10920860890a309109009708f0a4085,
    0x09908608208508a0a209609b091,
    0x08c0920830a109108d09b08f08408b,
    0x0a508c09309108308d08f08409009b,
    0x18c08c09308e08d00002300009708309609108f08b,
    0x19309308c08e08d00004300008208308f09109009c09b084,
    0x18608609a08f0a100002500009408b09208708e097,
    0x0830880970a308c0a109c084090,
    0x08309208c09c09709b,
    0x1990820000991820000390100001960961870871850851820820860000380000a509109608f09408d09008b,
    0x08509409208d09b090,
    0x0910820a109208d08f08409b090,
    0x08809709208f09109909b09409808b,
    0x08c09709008409609d08b08f083,
    0x19909900000019b09b00000019009000007f07d03d00009009e09a0980a30a109508f084,
    0x19009000000019109100000019709700007d06a03d00009a08509f0960940980a209508f084,
    0x09509208f08409109a09c,
    0x08808709509c08609209e08409a,
    0x19309319209219109118d08d18c08c09900003f00009308e0850920a209509c09008b09a084,
    0x08d09b09509108f084,
    0x08408c09609c08f095,
    0x08609c09a09409b08b098095,
    0x09609109b09009508b089,
    0x08209108b0950a3090085,
    0x09108d08f09508409c,
    0x09608b0a008909108d,
    0x0940960870a208608b09709a,
    0x0a209b08508308209c0900a308809a09508b,
    0x0950a208e08609a092094096090082,
    0x08e09c0830a209508b0a1090084,
    0x09508a09009409a096,
    0x08c0a109009408e08609709a084096,
    0x08809208209608b08f0910a209008a,
    0x0860a109708c09609208e090089,
    0x09108f08d09408c09c096090084,
    0x08d09409808b095096084090,
    0x08209c09509109708f,
    0x08d09108f095097084,
    0x08909909509109708f,
    0x19f09f08600006c00008c0820870a108f083090095,
    0x08509308f0a108c084095,
    0x09a08609009c08409b0a3096085095,
    0x09c08a09b09908f091,
    0x08309009508f08c091,
    0x08509108c09709508f,
    0x08409c09909709108f,
    0x08b08f09508309c08c09b091,
    0x09608808b094099095,
    0x09009b09108c097084,
    0x19d09d0a219109108600006a00008d08709a09b08308f0a1095085,
    0x08308d09509c09708f,
    0x08408d08e09709409108c08f,
    0x09f09509108608b09208909e0870a5082,
    0x08d09509b0960a1089084,
    0x09509008309608f09f0970870a5082,
    0x09609509f08708e097,
    0x09208f09408a0a508b095089097,
    0x08309509c08e097096,
    0x09408609708d09c0930950850a508408f,
    0x09308b09c08f0940900a108d096084,
    0x19509500006e00009008a08f0a308b0860a5094082,
    0x09408408d08f0a308b09008a,
    0x08208b09109709608f,
    0x0930a309f0910890a5097083,
    0x09108a09308b09208d,
    0x18508500000019509500007e07d00009209609409709108908d,
    0x08b0860990970950940980a2089,
    0x19f09f0860000001890891a20a208600005805600009509708909c08c09109008b0a3085,
    0x09508e0880a008409108f09c0970a508b083,
    0x09808e08708509008409c08f0a108b083,
    0x08d09b0830a108f084090,
    0x0a109708508e09209309108c090,
    0x0a209d0890830980970a109c09508b0a509a087,
    0x0a10890850820a509408609a096097,
    0x08f09009308c097084,
    0x18808800000019309300003002c00008808609c08408f0900a3095085,
    0x1950950002840841831a30003841840830a300007d04100018d08d08418b08b19b09b19109119009000005603d00009008f08a09609b0910850a50830a3082,
    0x19209200018c00008c00005402700018b08b18d08d18908918508519209200007807600009b08a0a209008f08b083091,
    0x08f08c09109008308b,
    0x08f09008b097091085,
    0x08b09b0930a30920900a5083,
    0x0840a109c0000190000930a00a50a2091083,
    0x0920a209e0900910a5083,
    0x08f0940a509b090083,
    0x08809909c08f091090,
    0x0910920a00a5090083,
    0x09908f0a108a08309b095,
    0x08c08909b090091097,
    0x09f0840850950940a509008a097,
    0x09f08a085095094098097,
    0x0a308408208309409808a0a209b091090,
    0x08609808309209d09c09609909508b,
    0x09009c0910970950960a5084,
    0x0990840830a209c09509008b,
    0x09609c08f0900910970a5084,
    0x09d09c09f09508f0900940970a5085,
    0x09f09b09508b0a0084094097090085099,
    0x0840830a20a308a09609b09008f,
    0x1880880000001900900000001a10a10a000005805601800008a0a208808508408b09c0900a309609508f] = some [] := by
  decide +kernel

-- p = 73, a1 in [7, 7], 197 certified tuples
theorem c19 : mainCheck 73 7 1
    [0x09b09e08c0880a309908d083,
    0x09609d08d0920a3083,
    0x09d09508d0990a3088084,
    0x08e09c09509908d092083,
    0x09808f09d084088095099,
    0x09809c090095099083,
    0x08d09208f09309008c083,
    0x08609809109b09308c,
    0x09a0a409308309008c,
    0x0920980a308309f09409308f084,
    0x09208f09308309008c,
    0x09d09a09108f09308309008c,
    0x09e09b08d0990a309708c090083,
    0x08c0a409908408f093,
    0x08309108f09309008c,
    0x08b08d0920a309008c083,
    0x09e09209009f0a3083,
    0x09208f09309008c083,
    0x08409008f0960990a3093083,
    0x08e0a209808408f093,
    0x0910a008809808f093,
    0x09d08708409009b09108c,
    0x09708608c09309b0950a4099088,
    0x08e09c08509409109b08c,
    0x1a50a508600003c0000a009108e08f083098093,
    0x09109809c08309008c,
    0x09b08808c08d08309208f093,
    0x09d09709b09208f08809009809308c,
    0x09008c08f09d099084,
    0x09d09a0a309008c084,
    0x09d09808e09309109f08809b09908c090083,
    0x09d09e09109008c084,
    0x09d08308408d09b095099,
    0x09008409608f09408d0990a3083,
    0x0950830900a408509608e098093,
    0x19c09c0a100007400008f08d0950a0090083098093,
    0x1870870a100000019f09f19c09c08600006c02c00009708d0830990950a309309209109b08c,
    0x1870870a10000001a50a518408408618708700006c02c0000830a408c08509208d09e09808a,
    0x09808d09209e09c09909108708c,
    0x08308f09d08b08d093088099,
    0x09308f09d08b099084088098,
    0x09c09109909708c0830a309808f084,
    0x08e08c09108b08f083098,
    0x09d08c09108f08b083098,
    0x08e09d09108b083098,
    0x08f09d09908708b098,
    0x09008609508a0a309908e09408f,
    0x09208f09009308c083,
    0x08909b08b09008c09409808f083,
    0x08309108f09009308c,
    0x0a108608209209d08f08e08409a08c094,
    0x09309109d0a208408809008c,
    0x09709308c08f09b08808b098,
    0x08d08e09108c083098,
    0x08e08309809108f08c,
    0x08e09108b09808808f,
    0x08e08309809108f08c,
    0x08708409409d08b08d088093099,
    0x09b08e0870a208308c09408f,
    0x09b08e08b0a209408808f,
    0x0a509109708709309c08408c08f,
    0x08708409108b09409709b093,
    0x08e08d09209008308b093,
    0x0940a408709309608e0980a2089,
    0x18408408300001a00009d0840a208e08709109808c,
    0x08b09d08e0a2094084,
    0x0a20920a309709309008c08f084,
    0x08709d0a209b08b084094,
    0x09409209008f09d09109708c093084,
    0x09709008c09309d099084,
    0x08f09d09908708b094,
    0x08b08f08408e099094,
    0x08809809508f09008b099094,
    0x09508a0880830820a209a08e08f09008b094,
    0x09409109008c098084,
    0x09d09909109309a08e09008c084,
    0x09b09700000b00009d08c08e0a2088084094,
    0x0930a508f09109008c084,
    0x19309300000018408408300006a04a00009b09508c09d08408f099094,
    0x0950a409e09d08d083,
    0x09008d09108b08e083,
    0x1a00a000000018a08a0000001830830000780760660000960a409808508909e08c08e,
    0x09509409e09d08d083,
    0x18308300000018a08a00007606600009109908608d09d08408e09c09708c,
    0x18908900000018308300000019d09d00007605603a0000930880910900840a408e08d09708c,
    0x09709808a0890930920a408e08d,
    0x09008d09108308e08b,
    0x09008d09108e08b083,
    0x08809808d09108e08b,
    0x08f0a408508809509208d,
    0x08508f09809108d08b,
    0x0880a509b08309208d08b,
    0x09b08e0950a508b08d0a3083,
    0x08f09809909108b083,
    0x08f09209909108b083,
    0x0a508809109908e09808d08308b,
    0x0830a208609e08708e08f09308b,
    0x08709809408208e09308d09909e09208a,
    0x08d0870860920980a408b08a,
    0x1990990a300003d00008b08508c08609408e09009208f0830a4082,
    0x0960a408309d090082093,
    0x09008509109609308e,
    0x08f0a409e08309d09008208d,
    0x09008b08908609a09208e09e082,
    0x09808c0830a209009408d09208f082,
    0x09809208808e09008d0a408c089,
    0x0980960920830a209009408d082,
    0x08c08208f09d0960860940a4089,
    0x08d0a409e08508e08c,
    0x0a109709a09008c09208e09408a,
    0x0960900a20940820a408c086,
    0x1860861850851820820a000006c00008d08808608409a08c0a409808e09e089,
    0x19209200004d00008e08a08808509b08b0890a3098092095093083,
    0x19d09d08419909900006d00009b08c08a0a208d0920a408b088,
    0x09509b0860a408e09609309208f083,
    0x08d09d0960940a408f08c086,
    0x08f08c08209d0860960940a4089,
    0x08508f09208d08e08b0880a4089,
    0x08218608619e09e08b0000710000a409e09009109608c08d08908308e,
    0x09c0960a408309308d,
    0x09b09209009308808609609e09d08c09a09708d089,
    0x18908900005a00009008f08b09409208908809a09708a0a408d,
    0x09208409009a08e08c,
    0x09109608309309208e,
    0x09609208e09e086082094,
    0x09e0990830960a209108a08e08c094,
    0x09209a09608408e094,
    0x09409008c08a08d09208e093089,
    0x09e08809c08d08f092086096094,
    0x09609209d08d09a08c09308908e,
    0x08f0a409809108209308e,
    0x08d08f0a409809108208e,
    0x09808509109609308e,
    0x08909208e09008d08b,
    0x09009508309d08808f098099,
    0x19709700004f0000970a109108e0a408808f,
    0x08e09b0a108a09408f,
    0x09e0960a409208f08e09308a,
    0x1a10a100000019709700000019a09a00005004f0370000a109008d0890830960910820980a409a08f08e08a,
    0x08608e09008b09208d,
    0x08c08e08f0a4088089098,
    0x08e08309b08b092098,
    0x09d09308d0970900a508509209b09508f098083,
    0x18308308800005a0000a108509408608e09e08208f,
    0x08e08a09008b09208d,
    0x09309008f0a409f08d09409d085082,
    0x08309e09608e08d090082093,
    0x08c08e08d09008308b093,
    0x08a09208e09008b08d,
    0x08f08909409208d08b,
    0x08508e09e09b08d08b092090082,
    0x08509409209b09008b,
    0x09908f0950a208309809108c09409008e088,
    0x09608c08b09d08909409709108e,
    0x08e08809d08f0910a109c08c084,
    0x1a30a300002800009f0820a509308709c08d09508f,
    0x0a408208b09308409409709109d08f088,
    0x09808d08a09209309008c,
    0x08709a09108c09808e,
    0x0a009b09008209e09208909108d08b093,
    0x09409a08c0910a008e089098,
    0x08709a09109609808e,
    0x09408b08d09209008e08c093,
    0x09709409308209109908d09209e08a,
    0x09408c08e08d0a008b090083098,
    0x09409108c08209308b0920830900a008a,
    0x09708209909108d09009208b098,
    0x08709b09409a096098,
    0x08609409009208b08d,
    0x09008c08809308e08d,
    0x08d0990a2083093092,
    0x09c09a08b09d08309409308d08408e,
    0x08608e09008b09208d,
    0x089090096098094092,
    0x08c09809409d08d092089084,
    0x09808909408b09208d,
    0x09108a0980920900a0083,
    0x09408309d09808409208e,
    0x09c08b09a09409609308d08408e,
    0x09908f09d08e09e086082098,
    0x08e0a109a09309d08908d09208f098084,
    0x09008c08e09308408d098,
    0x09608f09d08808408608e09e082094,
    0x09908808e09e082092098,
    0x09909208a08808e0a2084094,
    0x19709700005f00009e08e0a409d09608f08a0a5093099088092094084,
    0x09508f0a50820a2086096092094,
    0x09109208e09c08c084,
    0x08b08309908f09608a08e09108c094,
    0x0990a208809208e098,
    0x08b09208309e099084098,
    0x0970a409309908f09d088084,
    0x0a10900a208e09208f094084,
    0x08209308f08d098094,
    0x08e08a09008b09208d,
    0x08d08a09209008e08c,
    0x08b09808809208d08e] = some [] := by
  decide +kernel

-- p = 73, a1 in [8, 9], 298 certified tuples
theorem c20 : mainCheck 73 8 2
    [0x1a10a108518e08e00001f00008f08b0a309609009b09108d083,
    0x18708700000018e08e0a500005603f00009009f0960990830a308208d09708c,
    0x09d08d0920a309008c083,
    0x18708700003600009008f08708b0820970910830a308d08c,
    0x18e08e0850a500001f0000a308c09009e09709b09108d083,
    0x19409400000019b09b1840841a50a500006c05f00009c09b0960930900980a408b0820a308d09708c083,
    0x09709d0830960840a308709b09109008c,
    0x18708700003600008209008d08708b0a309909509309708c,
    0x0a20a409308c090083,
    0x09a08609209b09308c090,
    0x08c09b085099093090,
    0x09608809508d09f09108c0a3098087,
    0x08e08508b08809c08c0900a4091087,
    0x08e08608b09508d091,
    0x08f08608b08d095091,
    0x09008c09208e09c09509809108d083,
    0x08e0860a409108408f09c,
    0x08e09008b08d09b088095091,
    0x08e08b0820950880a50940990a3098087,
    0x09808f09d084088095091,
    0x09809509108e09c08c0960870990a3083,
    0x09108b0a309b090083,
    0x09809c09908c090083,
    0x09308608c09408309109b090,
    0x08b0a40950910960870990a3083,
    0x08609809c09908c090,
    0x08509409b095099090,
    0x0910850920a308408c08f09c,
    0x09b08509a09809609208f09308c,
    0x08c0820a409a09509f09308f084,
    0x0970a409108408f093,
    0x08408f08c09b093091,
    0x08d09e09109008c083,
    0x08f09f08408309709c09b,
    0x08c09b085093091090,
    0x09809709b08c09308f088,
    0x08b09b09808809f08f09308c,
    0x19a09a00006700009b09409809508808209f09009c08f08d,
    0x08f09309f08c09c097087,
    0x08d08c09509f09109308f084,
    0x08609809308c09b091,
    0x09808808c09708f093,
    0x08c09b08408f093091,
    0x09308d09b08c091095088,
    0x0a11a00a008500005400009508609b08e09f09109809308c,
    0x08e0910a408808408f093,
    0x08f09d09909009b084,
    0x0a109508609008b08c08d09108809f084,
    0x08d09509108f093084,
    0x09708d09908609509109b09308c,
    0x08e08b09808d093088095091,
    0x08b09909509a08309009b,
    0x09d09e08709009b091,
    0x1a10a109d00006c00009e09508b08e08c08808d091,
    0x09809508f093091084,
    0x09d08708408d09509909b,
    0x18b08b0000001a00a008500006705c00009909508809109809609408209f09008f08d,
    0x19209218c08c18508500000018708700005c03e0000950880840a409308c09b08609109009f083,
    0x1a50a50a11a00a008500002c0000a309509808e09308c09109b083,
    0x18b08b0000370000a309609208908809f093091098095090,
    0x08d08309609a09f090084,
    0x09108c099096094097087,
    0x09309208d09109f08c084,
    0x09108b09b09008d083,
    0x19109100001b00009b09108e09309008c09e08d086082,
    0x08e0940a408608208c090,
    0x09d0a108c09509609308e09209e083,
    0x0910a508e08408d08c096087095,
    0x08309f09b0880a408209208d,
    0x08e09808b099083091090,
    0x09009208e09c083091,
    0x08e08b09b09608c099090092082,
    0x09b086093099092090,
    0x09208f0860a308509f08709c095,
    0x08d08c0880870a4091090084,
    0x08b0850a508f09b08c0a3099083096092082,
    0x09b085093090099092,
    0x09c09308e08509209109508308c0a4082,
    0x09e09908308c092095,
    0x0a409908308c092095,
    0x09109608d09208409a09508c,
    0x0840920a308508d08c0a408b088,
    0x08308d09609409008c,
    0x09508209908e08d09409a096,
    0x09709e085095093090,
    0x08c097085094096095,
    0x0820920990880a308c09609109b090,
    0x0a409208d09e08508209b,
    0x08d08309508c09b091,
    0x08d09b08309508c091,
    0x09308309509b08c091,
    0x09d08d09209e08508209b,
    0x09108f08509f09c087095,
    0x09e08509c09109908809b092,
    0x08d0820a409109608709508c,
    0x0900a309609f09508c087084,
    0x08308b09209109008d,
    0x19d09d18308308200005400008d0850a308409909b09a096087095,
    0x08808f08c09b093091,
    0x08d08409508c09b091,
    0x09408f08209a09609108c,
    0x09408409209b099090,
    0x09908e09c09008408c,
    0x09a0860980930a408d088090,
    0x09c09408c09b083091090,
    0x09409e09109008408c,
    0x08309909a09809c096,
    0x08f093084092091090,
    0x08c08e09e085093090,
    0x08d08309608f09509309208c,
    0x08d08709108f09b08509e09209a08c082,
    0x19a09a0a208e00007300009c09309808f08d0870920850a308209b,
    0x18f08f19c09c18e08e0000730000920a00970a309d09f091085082,
    0x08c09a0a308d090092095085082,
    0x19a09a08e00003300009f08e08d09909209a09508508a09b,
    0x09308d09209e08c09108a085,
    0x2840840003841840000680160001970971870871820821a20a208e00007300008708309809c09909209a09509b,
    0x08509108d08f09c095,
    0x08d08309909a090095,
    0x08208d09909009a095,
    0x09e0990910a409709309009c087092,
    0x08c08d09609509309a098082,
    0x09a08208d09508c09f08f084,
    0x08c09b08808f093091,
    0x08d08409908c09b091,
    0x0a408f0a208d08309109b090085093,
    0x0a408408209109509008d09209308f09608c,
    0x0930920960a509509109b09808a,
    0x08509c09909608c091,
    0x08209209909608c091,
    0x09309e099090092084,
    0x18608600000018308309f0000001820820000580560480000840a30980930860a008d09e09209008b088,
    0x0a50a208b08709008409d09909b09208e083,
    0x08f09409109009e09f09a08d086082,
    0x09309a08709009b091,
    0x08e09c09509e09a084,
    0x0a409f08d08c09208409a,
    0x19809808b00006300008f09c09209009609a08d086082,
    0x09308309909009609208c,
    0x09008e09308c08809208d,
    0x0860a409a08d08f084095093,
    0x08d08f0a509f095084,
    0x0a20a108f0a5096092086082,
    0x08f08b08e08509008209f09c09508409a,
    0x09f09e08408f08d08e09508c092093,
    0x09908f0a20a5096092083,
    0x08608408509209409609a08e08709e082,
    0x08d08608e09409608c,
    0x08e0a2098086094096,
    0x09609e09c08409009a,
    0x0a508d08f08709c09508c,
    0x0880940850990a308709f084095,
    0x0a50a10a308408309a09609b095090,
    0x09608f0900820a509509a09f08c087,
    0x08209108d09609508c,
    0x08c08709f08d084094096,
    0x09909a08d08709609f08408c,
    0x08608d095097094096,
    0x18808800000019209200006e06a00009808f08b09709609109b08d0a3082,
    0x09708908709f08209608f0a5090083,
    0x08208d09609a090095,
    0x08c097085094096095,
    0x08e0850a508309209e082090,
    0x0960920970850900890a509508709a,
    0x08209009108d09608c,
    0x08d08509f094087096095,
    0x08d08e085094096095,
    0x0a108d08f0a509f08c084,
    0x09009a085094096095,
    0x0940970880980a509a0900a408c084,
    0x08509b098094096095,
    0x18808800000019209200000018d08d00007605603d00008d08c08409609b0910850a50830a3082,
    0x1930930000001920920000001880880000780760360000820900a208c0880a5083091,
    0x0a009f09808e08d0a5083,
    0x08f09009f0a20860820a5083,
    0x1860860a200002c00008409a09208a0a5097096087,
    0x1840840a500000018508519f09f19a09a00003f01f0000910a408d0900a109808b08e082,
    0x1840840a500003f00009708f09b09109e08c0a4083,
    0x19909900000f00008408209008f08d09b09608c09909c097093,
    0x19409400005600009d08b0860a108409f09508c0970a3082,
    0x18f08f00004f00009108f0a108e08b09808309c09708c,
    0x09d08209108c08309b094097,
    0x08608b09509a094097,
    0x0a508808708e09209108308b098,
    0x09708e09c08309508b098091,
    0x09708b08709c09b08f0a3082,
    0x08f09d08308b09c091,
    0x09708e08b08309c091,
    0x09309109909508f08408c08809c,
    0x08e0990950a208b09c08f094087,
    0x19f09f08509a00006700008b09309209508f08308c08809c,
    0x09309108408b09b095097099098087,
    0x09709309108c09609208b087098,
    0x18e08e08d00007300009d08508e08a08609a0a309309809708b,
    0x08b09d08e087098091,
    0x1930930000670000920a509108c08b087098,
    0x09f09c09109909509708c098087,
    0x09b08a08609a0970a3087098,
    0x09109308408f08b098,
    0x19509509a00002700009908c08609b09708b082095091098,
    0x18208200004c00008608509a0a008309009809c,
    0x09309108f08b09c0870940970a3082,
    0x09108c08f08708b098,
    0x08f0a509108b09c08c090087,
    0x09508b09108c08f0a308709c,
    0x09608b08709c08c08f091,
    0x08508c0a3097086095099,
    0x08b0a308709408c097,
    0x08c09708e083098091,
    0x09b09509208e09108b08f094090083,
    0x1a10a10000380000a309a09609b097099095083098,
    0x09909509a08709b094097,
    0x09308c08f08b09c098083,
    0x09309508f08b08309c091,
    0x0970a309908708b098,
    0x08b09c09308408c097,
    0x19209208608e09d08200004300009009c0a008c08f08308b,
    0x09308f08b09809c083,
    0x08509709308b08f08308c0a4082,
    0x0a108409c09009308c,
    0x08308f09008d08b08e08c0a1082,
    0x09309008d08b08e0a108c083,
    0x08309108f09009308c,
    0x09c09a0a309808c08f08e09009408b082,
    0x1940940a000005a00009d08b08609f0840a109508208c,
    0x09b08b08f08209009308c,
    0x1940940a000002a00008b0870840830a009609408e0a108208c,
    0x18408408a09d00006a00009f09c09609a08308b0a109508208c,
    0x28508508200038518518200007301c00018b08b18408418208219d09d0a000006a00009a09108b0a409c08409408f08c,
    0x08308d08b0a108e08908c,
    0x08d08b0a108e0890a008308c,
    0x08509108f09009308c,
    0x09a08e08409108209608d0830a109c097,
    0x08308b09509a097094,
    0x0a308708209408c093090,
    0x08408f08c09b093091,
    0x09b09808809c09308b,
    0x08d09b09108808f08c,
    0x08d0a408e0a108308b,
    0x08f09909708d08209b08b,
    0x09809709309b08808f,
    0x08209808c09709408f,
    0x09309009709808d09208b08f088,
    0x08308b08c08e098091,
    0x09308e08c09709a08808b098,
    0x08408b09809309108c,
    0x09109309b09808808b,
    0x09609108c08409208d08208f08b,
    0x09409c08b08c08409309b,
    0x08e09108308c08f08b,
    0x1a30a309f00006e0000a408f08c08d08409209b,
    0x09809509308609108f,
    0x08309008b09409108809b08f,
    0x08b08808c08e08d091,
    0x08709b09809108f08c,
    0x08b08508309009f09108809b08f,
    0x09f09208c08509308b09009508409908f,
    0x08409109c09b09408f,
    0x0a509909109709408f08c085,
    0x09a0a308809309b09c,
    0x08409508c09b091093,
    0x09a0a009408c08809009108e09809c08b,
    0x08409408f09709b099,
    0x09108f08b09008409709b,
    0x09e09c08d08309309908b,
    0x08708e09b091093090,
    0x09e1840840a000005600009809108a09c08f09f097094087,
    0x09f0940a408309308d09208409b,
    0x09008e09f09c09308b08d08208f,
    0x09709308b09c08808f,
    0x08c0910890a108d08809709c,
    0x09109f09708709408f,
    0x08b08f09f097087094,
    0x0a508b09a09c09708708f,
    0x09809109d0a208d08709308c09008209b,
    0x09d0840a209b08709509108c09809708b,
    0x19309300004a00009d09308c08309b09008e0980a2082,
    0x08c0980a408b0a0094090097087,
    0x08409709609009208b08c093,
    0x08708408b09609108c093,
    0x09508408608c09609a098,
    0x09108f08c09708b0a0093084,
    0x08b09008c0a3093084,
    0x09509309a08708f08b08409009b,
    0x08d08c09b091093084,
    0x08d08b0a0091093084,
    0x09409509108f08c08b098084,
    0x09108f08b09009709b084,
    0x09108c09809408b084,
    0x091098087094097090,
    0x0920a409309b09408408c09008b08f083,
    0x09408c0a5099090084,
    0x09c08e09b099090084,
    0x09109c0940a4097084,
    0x19909900000019b09b00007f07d00009e09809509f09a09c08c084,
    0x18808800006a00009509d08b08409609a098,
    0x18408400004a00009d08e09608408f09509a09c,
    0x19409419309319109118c08c18b08b08309b00003d0000a209609209108d09f0a009c08c08b098084] = some [] := by
  decide +kernel

-- p = 73, a1 in [10, 10], 222 certified tuples
theorem c21 : mainCheck 73 10 1
    [0x09e08b09509d08d082,
    0x28808800038818800002c01600019909918508518f08f1890890a500003f00009909008c09209508e08b0a4082,
    0x09509309608d08c09e0a4082,
    0x0a109a08c09e08e082,
    0x09e09208b08309108e,
    0x09508c0a109309e082,
    0x18a08a00019800009800007301a00019009018d08d18b08b18308318a08a00007c06c00009009608d0850a409108208e,
    0x09108d08b09b09e082,
    0x09209109c08b08e08d083,
    0x18f08f0840a500001f00008f09908b0a409b09008d083,
    0x09409208b09b09e083082,
    0x18f08f00005f00009909309c09209508e08b0a4083082,
    0x09208208b09108e08d,
    0x08c0a109708d0a4082,
    0x09908b0820a4092098086095,
    0x09f09809008c09108d092095082,
    0x1a00a000000018a08a00007c06c00008c08509708d0a4082095,
    0x1900900a500001f00009909408e0a408b09c09209508d082,
    0x09908b0a4082092095,
    0x08c0a109e08b08e082,
    0x08e0a10a008c09e082,
    0x09909208608b098095,
    0x18a08a00028208208b00038218218b00007301a00018b08b18608618908918408418a08a00007c06c00009a08d0840860960a409809e08e08c082,
    0x0a50910a109208e08c09e082,
    0x1a00a000000018a08a00007c05c0000970850a408c09e09108208e,
    0x1a00a000000018a08a00007c05c00009d08b08509609308308c09e08208e,
    0x18a08a00028408428208200038418438218200003300a00018208218a08a18808818408419d09d19009000007c03c00009709609109208508709e08208d09c08c0a4086,
    0x1a00a000000018a08a00007c03c00008c0a50890980a4097085095,
    0x08b08c09109b09e082,
    0x19b09b00004f00009909608d08c0a408309508b082,
    0x18f08f00004f0000a509408f0a20a10a00a408e08309608b082,
    0x19009000004f00009909309c09208e0910a4098095083082,
    0x09909208608b098095,
    0x08208b09209108e08d,
    0x09209c09808c09608d08e0a4086,
    0x09e08b09509d08d082,
    0x09708c08b08a0a408e091082,
    0x18308300007400009909608a09f08c095097093082,
    0x09509108c09c09e08d08b08e082,
    0x09508c08b09c0a109309e08d082,
    0x18308300038818819300028808809300007604100018608618308308818208218e08e18d08d0000540360000970a008d09608408e08309309e09008c,
    0x09909308408c097095,
    0x1870870000360000840a408d08209308c097,
    0x08b09108e0a409d08a082,
    0x0950820930960a408c097086,
    0x0990a208308609e08d09d09309608c082,
    0x19a09a00003700009308d08909509408309b09d098096082,
    0x09009909d08b09208308a08e,
    0x09208e08208d094097,
    0x19109108700004e0000950900a109c09309609d09a091097094082,
    0x08d09808c09208e09009a082,
    0x09209a09e08c08609608e,
    0x0930a50a308d09d082,
    0x18908900006c00009608409108c09509709a08d09d082,
    0x09908e09c08209308c097,
    0x09d09508209308c097,
    0x1830831890890000000840a500003c0070000a309609108809308d08209708c09d086,
    0x09909308408c097095,
    0x0930a508d0920a3082,
    0x1a30a300028308308428208200038318318438218200007b02a00018b08b1860861840841890891830830000001860860000760540360000910820960840a408e08d09708c,
    0x09408b08209a09708e,
    0x09209508308c09e097096093082,
    0x18608600002e0000850a408d08209308c097,
    0x09408c0860830a508b08209709a09608e,
    0x18608600002e0000850a008d08209308c097,
    0x08c08509408208b09509c09a097,
    0x28308308428208200038318318438218200003b0120001840841890890881830831a40a419009000000018608600002c01e0000960910840a409c08d09709309008c,
    0x18608600001e0000840a008d08209308c097,
    0x1a00a00830820000520000a108d0830a308a09c09909809709609a095,
    0x09b08b09c09e0960940970a0082,
    0x18d08d00007900009908d09a0930920a209709e083082,
    0x09808608208d0940a508308e,
    0x09808e08608d094097,
    0x09608d09108208e08b,
    0x1870870a509700000f00009309008b09e0910a108f092082,
    0x18f08f00004f0000a509b09608d0a408208308b,
    0x09608d09108208e08b,
    0x09508309109c09208d,
    0x18f08f00004f0000a50a30a40860830a009a09609108e082,
    0x08c0a109e08e08208b,
    0x09109c08409708d08e,
    0x18a08a0850870a50970a108300001900009c09809a08c08e09e082,
    0x19609600004f0000a509009a0a308d0a408608b,
    0x09809c09508c0a5083092,
    0x08209109808c08f08b08308e,
    0x08d0a009d08c08f09109208608e082,
    0x09109808c08f082095092,
    0x09109608c0a50a4086095,
    0x08c09708509109908f08e098095,
    0x0a509409008208d0a40a308a099083095,
    0x0a509a09c09908c09b09e08e08f082,
    0x09d0a109a0980970a509108308e082,
    0x0930910a50a108208609d09908f08308b,
    0x0910a509c08308f0a109a09609509908a,
    0x09d09308508d09e08c08308209808f09108b,
    0x09d09b09a0960a508e0910a409508b086,
    0x0960a008208b09108e,
    0x09408209808b09108f08608e,
    0x09c09408508f09508e,
    0x08508f08b09108d08e,
    0x09309f08e0a009d082,
    0x08f09208e08b08d082,
    0x09c09509208e08b08d082,
    0x09d09908f08e0a40a308d08b082,
    0x09209b09f08e09108d082,
    0x08e0a008209509208d,
    0x0a408b08e08d08609509c09108309d082,
    0x09d08e08b0a4082091,
    0x0900a509309508d08b09d082,
    0x09609d08309c099091,
    0x09208208e09c099091,
    0x08908a0970820850a409909108e,
    0x0a009809c09108308b,
    0x09808e09609b08d09909108b083,
    0x09208e08b08309c091,
    0x09508209a08c09008e,
    0x0980a108508b08309908e090,
    0x08b08308d09c09208e,
    0x08f08a09208b08d08e,
    0x08f09d09909108308b,
    0x08f09809909108b083,
    0x09209608d09309009c083,
    0x0870940a50830910a209509708208e08b,
    0x08e08c09d08f09508208a09c,
    0x18e08e09808b00005500009a08e08b08f08d09508208a09c,
    0x09908209308c097095,
    0x09109f09d08709c095,
    0x0a509e08d08b08e09c0a00a3091082,
    0x18b08b00006d0000980820940a108d08c09208a097,
    0x09f08b08c083090091098,
    0x0930a50a309809d082,
    0x0930a508b09d098082,
    0x0930a508209208b098,
    0x18708700004a00009408f08b08509308909509608d08709809d086,
    0x08609c0a309909709108c087,
    0x08d09808409909509709609108c,
    0x08709b09909a096098,
    0x08d08409f09108c09709908a,
    0x08908809708509c09908709109d086,
    0x09308f08e09c09108d08b082,
    0x09808e08208d08b092090,
    0x09308f08808709b09708d09c0910a4090084,
    0x19109100007500008c08b09d09b09709e099092082,
    0x18f08f09c08c0000350000a009308209408e09b09108a097,
    0x1a10a118f08f18c08c18408408500003000008409909808309d08209208e,
    0x09108c09e08b09d082086092098,
    0x09c0a309d09a09008d09208b098082,
    0x09f08b09308209108408f09c095,
    0x08d09d08208e09c09509308f086,
    0x09e08d08b0a0091082,
    0x08d08209308f09509c,
    0x09c0930970a108c08b0910a30a5098082,
    0x0910860a508e09609c08f08c082,
    0x19909909708c00003300009308f08e08a08808408609d0a309808d092082,
    0x09608b08709c08c08f091,
    0x0a30910840a509c08c097095086,
    0x08b09208e083098091,
    0x08409209608b09108c088098,
    0x09309109909709508408c09c09608e098086,
    0x08d08209008c08e09209808b,
    0x09a08d09808f09d094096092082,
    0x08b0a108409c08c090,
    0x18708700005600009e0860830a409d09309109009509c08b082,
    0x0a109b09e09d09709409809009108608e082,
    0x1a10a11a00a01830831820820000260000960860a008d08309009809c,
    0x09809309d08608f09608d09508708e09c,
    0x1820820000660000860a109309209008c08f09108e08a,
    0x09808a08b09208d08e,
    0x0920840a30a508b09108c088098,
    0x08f08e09708c09c0870a3082,
    0x0990a10930a50a3082,
    0x09509b0a509d0860a308f084,
    0x09908209308c097095,
    0x0a308609d08209309108b090095,
    0x09208808608209309f08709c095,
    0x0a509109d08709c095,
    0x09909308408c097095,
    0x09c08d08708808608209309909109f08c097084,
    0x09408808509f09c0870a3099086095,
    0x08e09d08b09108c087094097,
    0x19d09d19309318d08d18b08b00006900009808a09b09509308508c097,
    0x09b08d0860910a109509908a097,
    0x08b0820a009d09108e094086097,
    0x09708e08c0a508709109909808b,
    0x09b09808b09c08509508208e09308c086097,
    0x1a10a118408418608600000019309300006c05800009a09909708f08c0a108d0850a50950a3082,
    0x0940a508d08b0a3082,
    0x18b08b18d08d00007100008c08b0a30940a10920a5082,
    0x18f08f09409809108d08b00001500008209e09309708709509c,
    0x18b08b00006d00009b0980a009308e08508c097,
    0x18908918308308800002800009f0860820a208808d08b0a409c09d091097085,
    0x08d0820a309208e08709509c,
    0x0920880860850900a308709509c,
    0x09f09209308608f09509c,
    0x09b09408c08f0860920930a5087,
    0x18b08b0000001a30a308200000019109100007d07903d00008708309b09308f08d09c09909108e0a5090084,
    0x18a08a18908908800001800008e08d0870880840850a409109008c,
    0x18d08d00003d00009909b09308b0a50a3082,
    0x19309300000019209200007807600009308f0a209d08c08b0830a5082091,
    0x09e0990830a009808a091,
    0x09908a0920940a508308b0a3082,
    0x08608f09909d09108308b,
    0x0910930a509d08308b,
    0x1990990000790000a108c0930a30910a20a5082,
    0x09b08c09e18208209209c08d0000490000830a209a098087094097,
    0x09908d0a309308c08708e0a20830a5082,
    0x09b09a09809508d09c08c08708e0830a5082,
    0x19109100007900009a09909508c08b09b0910870a20830a5082,
    0x09308708e0820900a108f08309509c,
    0x09a09109808d08209409b08e08c08a097,
    0x08509b09a098094097,
    0x09b09308d08b0980a508c08f087,
    0x18b08b00007500009809009d0850a309909209108f087,
    0x08b0a009808e08d0a5083,
    0x09908e09809308c0a20a5083,
    0x19109100005d00009908f08d08b09a0930920910870a20830a5086,
    0x08c09208e0a10a5083,
    0x09308e08809808c0a509509c083,
    0x18408408500001800009508c0820a10a509208308e,
    0x18d08d00000018b08b00000019309300007d07902c00009b09a09408d0840a508709c08509909309208f08e,
    0x08b09509909a0a5087086,
    0x09608d09509c09d087086] = some [] := by
  decide +kernel

-- p = 73, a1 in [11, 11], 191 certified tuples
theorem c22 : mainCheck 73 11 1
    [0x08e09709009409308c0a1082,
    0x0a108d0a008309608209a08e08c,
    0x09309208b08f08e08c0a1082,
    0x18608618508518208219d09d18308300000018608618508518208219d09d18308300006a06600009a08d0840a409108208e08c,
    0x19909900000019909900003702f00009208f08c09309008e08b0a1082,
    0x19c09c18f08f18b08b1860860a519909900000019c09c18f08f18b08b1860860a519909900002f01f00008e08c08b09409709208f0a1082,
    0x08f08d08b09d09b09308c0a4082,
    0x09d09309609a08e08c0a4082,
    0x19c09c18508518f08f1860860a300003f00008c09409209008e08b0a4082,
    0x1990990a300003f00009208c09c09308f08b0a4082,
    0x09209009408e08c0a4082,
    0x09709109308f08c0a1082,
    0x08b08f0a109d08d082,
    0x28508500038518500003602c00019909918f08f18b08b1860860840a300001f00009208e08c09309d08f08b0a1082,
    0x09309209009a08e08c0a1082,
    0x09308e09909709108f08c0a1082,
    0x19909900003f00009e08c08b0930a309509209008d082,
    0x09c08808d09e08c09508b0830a1082,
    0x09d09308c09e09f08f0830a109008d082,
    0x0a009c08c08509b09e08d0900830a4082,
    0x08e09d09e08208309008d,
    0x18d08d1a10a108a00000019709708a08d0a100000019909900006906103f00009709409c08f08c08d08e0900a109f082,
    0x09209009f09c0a109308f08c082,
    0x28508500038518500005604c00018f08f18e08e1860861990990a500001f00009208c09409f09e08e09008d082,
    0x28508519709200038518509719200001600c00019909918708719309318f08f1860860a500001f00009309008c09208f08e08b0a1082,
    0x19e09e0a000000018f08f0a200007600f00009209009d09308b08f08c0830a1082,
    0x09008d08f09709109309508c0830a1082,
    0x19c09c19209218b08b1860860a300005f00009308608d08c09208e0940900830a1082,
    0x09508509708b09308f08c0830a4082,
    0x09709108e08509f08f08c0830a4082,
    0x1990990a300001f00009c09308f08508c08e09209a0900830a4082,
    0x1990990a300001f00009709508b08509309208e08c0940960830a4082,
    0x09208e08509308b08f08c0830a1082,
    0x1a30a300039219209100029209219100004c01600019909918f08f18b08b1860861a30a300006005f00009308e08c08f09708509f0940960830a1082,
    0x08c0960a409e093082,
    0x09609009a08e08c082,
    0x09608c0a1090093082,
    0x09609f09e08508e08c,
    0x08c09609109b09308b08e082,
    0x09608f08d08b0a408308c0a1090093082,
    0x09608c0a4083090093,
    0x09608c0a1082083090093,
    0x09808b0a108e09e082,
    0x09c08b0940a408308e09108808c,
    0x08309308b09108e08c,
    0x19209200002f00008f09c08d08b0a109e082,
    0x19d09d08a00000018508500006e05400008609a09109f08509608d08e09e082,
    0x08c08d09109309b09008b08e083,
    0x08f09008d09308c0a1083,
    0x09109b09e08208309008d,
    0x39219208e28308300029209218e38318300005c0160001940941860861850851a20a218f08f00000019809800000019909900004f03f03700009708f09308e09f09e096083082,
    0x08f0a009008d0890a108308c,
    0x08b08909108e08d08c,
    0x08b09509709a0a1082,
    0x08e08508c09a0a1094097082,
    0x0a508509b0a40930a109a097082,
    0x18a08a00003e00009a0900820a108c08e09209b089,
    0x08c09209c09a0a4082,
    0x18c08c00005900008d09e09109308c092095082,
    0x18e08e0a309900001f00009809408c0a409309209109a0a208d082,
    0x09808309308f08c092095082,
    0x09808309309508c09208f082,
    0x09209a08608908b0a4085095,
    0x08c09709a09408a08f0a1082,
    0x09409808c09508f092082,
    0x09108308d09709a08908f0860a1082,
    0x09109d08a09409709a085095,
    0x09d09209608508809709a0a4086,
    0x08b09509709a0a1082,
    0x09d09e09108c08409609f09509709a082,
    0x0970a109609208f09408d082,
    0x0980a10890a208d096094095092082,
    0x09808c09409008d092095082,
    0x09208f08708a08809c08509308c0a1082,
    0x0920a109009f085095,
    0x09e08309a0a109209c09308c082,
    0x09d08c09709f085095,
    0x09108709e08d0a409c09a08c08f085,
    0x1900900a500000f00009308e08b09209509e09409008d082,
    0x0960930a408b08d092085095,
    0x08f09709e09008a08d,
    0x19d09d08409c00006700009508c08a0a208d0920a408b088,
    0x08e08c0980920830a108d09409008f082,
    0x19809818e08e00004f00009408e0910930900860830a409208f082,
    0x09809309508f09208c083,
    0x09809309508f09208c083,
    0x09e08d0960940a4092085095,
    0x09d08609708909509009a0a408f085,
    0x09f08909808e09708d08c,
    0x09f09109608209a08e08c,
    0x0a309408609c09b0910a409608209308c,
    0x09609109009308c08e098082,
    0x0920a208e08b09308c08a0a4089,
    0x09809409208e09e082,
    0x09c09809508f08d08b08e09e082,
    0x0910a108b08e09e082,
    0x1a10a118508518608608a00006e00009a09808509708c0a408408d08e09e082,
    0x08b09a0950a109e089082,
    0x09108d0880860a408409509e09a082,
    0x09108409c08c09608d,
    0x08f09008c083096093,
    0x09209a08608b098095,
    0x08208c0920910a408f086,
    0x0a409c09408e09f08f0a108c082,
    0x08f0900930a108208c,
    0x09408f08b09a08e0a108c082,
    0x19a09a00004700009c09409808f09209508c082,
    0x08d09209809608209a08e08c,
    0x08209809109208e08c,
    0x09d09f09508c0a1082,
    0x28508500038518500007101e00018b08b1860861850851890890a000006e00009a08409d09f09108209508c,
    0x0910830a3092082095090093,
    0x09009308409f09b0820a108608f08c,
    0x18c08c08e00000018c08c08e00001300b00008f08b0a108d08608c09609a082,
    0x08b0a109f08408209a08e08c,
    0x08d08b0950a508f0a109e082,
    0x19d09d00007600009a0a008a0960940a108208e08c,
    0x091098092095090093082,
    0x19d09d08a00005600009608409d09a0970a508c09809509e082,
    0x09c08e09008308f08d08b08c0a1082,
    0x18208208300000019c09c09900005203f00009d08d08c09609109f08e09709a082,
    0x08e09709609a0a1082,
    0x19d09d08a00007600009a09808309609f08209508c,
    0x09509709609a0a1089082,
    0x19e09e1860861820820a208a00005600009a09108409d09308c09609f08608e09e082,
    0x0910a508608e09e09609a082,
    0x18608618508518208208a00007600009a0a108b09408409508c,
    0x39e19e19819600029e09e09809600005900e00018708718608618c08c18d08d1890890a000005600009a0a109208d08408e08c,
    0x0a108609f08409e08e08c09609a089,
    0x19d09d00000018b08b09b18e08e00000019809809b08f08e00007606302300009a08b08209108f08d0840860a408e08c,
    0x19d09d00000019d09d00005603600009a0910820a408d08408e08c,
    0x0a509d09109008e08d0840a109209a08c08f086,
    0x09809408208b09e09508c09a096086,
    0x19808200009818200007904e00018b08b18508518908919d09d08a00003600009a09608d0840a409108908e08c,
    0x09e09909808909a09609409709508c,
    0x18f08f08e00007300009408809d0a309008a0a008f08d08b09e082,
    0x08b09e0900a5085095,
    0x1a10a10000360000a108808a08e08c09e09809309009508b089,
    0x18f08f09900001f0000a109008609408f09109c0a508209d09a08e085,
    0x0a408f09209108d09c09608909308c,
    0x08c0970960a5085095,
    0x09c0900a108609e08c0880890940a4095085,
    0x18508500003400009e08609109009909708f08c09408309508b,
    0x1a00a000003600009b09709e09509408f0a108d08c08b08a,
    0x08c09709e08a09008d,
    0x0a409709609509209e08a0a108d08c08b088,
    0x19d09d09c0000001a00a000007702e0000a409e08c08a0a508f09109409009508b089,
    0x19209218e08e18d08d19c09c00000018508500007706c00008c08d0830980820a409608809e09209508b,
    0x18a08a0a000002600009108a08509308e08b08f0a1089,
    0x09208e09e082093096,
    0x08d0850a109908308e096,
    0x08d09408209a09608c,
    0x09a08f0900930a108408808c,
    0x09708c08e08d096094098088090,
    0x09709409a08308d08c096,
    0x09108409c09409008c,
    0x08d0a008408809409008c,
    0x38618608900028608618900005202a0001880881820820861a10a119409418d08d00000018a08a00007903600009b09a09409309008d08a08e0a0096089,
    0x08d09f09408908509a08e096,
    0x09808e09008208d094,
    0x18508500008700018700002b01800018c08c18a08a18908918308318508500004003e0000960900940930a109a082097,
    0x09209c09e096094082,
    0x08309909809c08c094,
    0x08209209a08e096094,
    0x08e0a109309609208f082,
    0x09009409d08209a097,
    0x18d08d0a10000790000a309909809008308d0a20a5085095094082,
    0x18d08d00007100009909208d0890a209709408b088,
    0x08e08208a09609d08708d094,
    0x08609e09d00001200009d08409309708e096,
    0x09008e08408508f09a08208c09d08a097,
    0x098097096085095094,
    0x08b09e095093082090,
    0x09409308d0890a0082097090,
    0x08209008c09309708e,
    0x09808209709009408e,
    0x19309300000019509508500005603000009309608208c08409409009708e0a1083,
    0x09a0a10a009609308d086082,
    0x19109109900003f00009208e09308d0a008c08209a,
    0x0a009f0a108e08409c08c,
    0x08e0a10960a008a08c,
    0x09809c0940a009e082,
    0x0a10920940a008209a08e08c,
    0x08e09708d094086096,
    0x08b08e0930a108209a,
    0x08409808d09208e08c,
    0x18b08b09909100001f0000a508b08608e08d0820a40a109708909a,
    0x09209c08209608c094,
    0x08308b09209308e08c08d,
    0x19309309508b00000f00009d09a09208f08808509709608c09408a0a0082,
    0x09809c08209608c094] = some [] := by
  decide +kernel

-- p = 73, a1 in [12, 13], 348 certified tuples
theorem c23 : mainCheck 73 12 2
    [0x09208d09e08e09b082,
    0x0a109509d09309b082,
    0x09e09309108508e0a409b082,
    0x09209500005100009609d09109f08e08b082,
    0x09608d09f0a109e09208e08b082,
    0x09809209e09f08e09b085,
    0x09608f0930a208d08b0a4085082,
    0x09a08709e09608d09b0a408b08e082,
    0x09d09508f08209709909b,
    0x09808508808d09b0a409008e082,
    0x18c08c0a300001f0000990970910950a408f092082,
    0x0a108d09e08808509b092,
    0x09009f08209508f092,
    0x09008e08408809109a08f092,
    0x09209109b08e08d09c088,
    0x09c08d08908e09b092,
    0x08f09809e08e08309b,
    0x09209e08208308e09008d,
    0x0a109d09b08d08b082,
    0x08d0910a108e08b082,
    0x0a109208d08209b08b,
    0x09308e08209b09208b,
    0x0910a109208208e08b,
    0x08f08c09b093091082,
    0x08c0930a109e08e082,
    0x08f08c09b093091082,
    0x08d08f08c09b082091,
    0x09b09c09808d09108b082,
    0x09109d09608e09308b082,
    0x09c08f0a108c08d09108308208b09b,
    0x09209c09108d08808b,
    0x09c08f0a2096093082,
    0x08d0a408b08309808209308f08c08e,
    0x09a0980830a408208e08b,
    0x09f09b08808f09108c,
    0x09009a0980a408208e,
    0x08d09b08808f08c091,
    0x09009b08a09308c091,
    0x08d08209b09108f08c,
    0x18e08e0a400007100009608e09b09d09208d08b082,
    0x0960a108a08809208d08b,
    0x09809109609308208e,
    0x18c08c00000018e08e0a400007507100008c09009608e08b09b093082,
    0x09308d0a509c08c09108308b,
    0x09c08c09609f09108b085,
    0x09808d09609f09108e08b085,
    0x09608e0a1082083092090093,
    0x09f08d09609308c0a108308b,
    0x09b09609109309208308b,
    0x09208c0a109f09108b08509b,
    0x0960a508c09108808b,
    0x09209009f08e09b085,
    0x09608a09308c09108b,
    0x0a509608d08c0a408808b,
    0x09809608d09108208e08b,
    0x09209109808b0a108f08c09309608e082,
    0x09f08d09808b0830820a108f08508c08e,
    0x0930980880a109108308b,
    0x0960a50850a409809108308b,
    0x09608d08809108e08b,
    0x09c09009408b08408d09208e,
    0x0a109208d08209b08b,
    0x09108f09208208e08b,
    0x09109c08409708d08e,
    0x1a50a50a309f00002c0000a109509109c09909208b09b,
    0x09408209b08f09508c,
    0x08c09808f0a408b0a109b091088,
    0x09909f0900a109108b08208e,
    0x0940930840860910880a408209e08508e,
    0x08209c0930a409108808e,
    0x08908609e0a109c09308e08b085,
    0x08e08c09109b096099085082,
    0x09309e08c08b08e09b083,
    0x09308908f08c09108b,
    0x09208e09108809c09b099085,
    0x09909e09b0830a40910a108b088,
    0x09e08609c08d08f0910890a4082,
    0x09409808508c0a409b08e082,
    0x1880880000001840840a000006a05800009d08d08a0970a408f09208c09a098095082,
    0x1880880a100004a00009d0880820a209608a0a409a085,
    0x09d08c08f08409808208b09208d,
    0x0a508609b0930a408d09c08f095082,
    0x09309508b08f08908c09c08d092,
    0x08d09e09509109808b08f088,
    0x09809100000018a08a1a50a500004503000008f08c0880900820950a108e08d09b089,
    0x0990930840910860a408f088092,
    0x0a208c08f08908b09208d,
    0x09d09809f09508209709908f09b,
    0x09709808b09208d082,
    0x08c0a109a09508f094097082,
    0x09808708d0a409209b09008e082,
    0x19509500004b00009d08e0a509908b09c09408409508f090087,
    0x09209b08408e0a109009a08f095085,
    0x0840a509108e08808209c08d0a4095085,
    0x09a09708d0a108908e09b,
    0x09808d09e08808509b092,
    0x09509808908e09b092,
    0x0a508709408309109008e0820a4085092,
    0x08d09b08e0820a408b097087092,
    0x09808d08908e09b092,
    0x1a50a500003000009008c0980a109508209b09208e,
    0x09a09808908e09b092,
    0x18a08a00000018508500002001e0000a408f09109708d08e09b089,
    0x09909809209b08e0950a408809108f082,
    0x08c0850a108f09409c082,
    0x09c09809309008b09d0a109208d082,
    0x09309108708a0a109a08b095097094082,
    0x09108408709c08609f08509508f,
    0x09c09709208809809308209509b,
    0x09e08208309c09309109b08508f,
    0x09308808709b09108e0860a408508f,
    0x08e09909109809209b08f0a4088095086,
    0x09708209808b09208d,
    0x08d09b08f0a1095085,
    0x0900940a109508f085,
    0x08c09709509408f085,
    0x08f0a109709a095085,
    0x09109f08e08f09c0a509709a085,
    0x09c09009f09508f085,
    0x0a10940850950820a509c09a08e08608f,
    0x09109c09409508f085,
    0x08c08408208e09109c08d09508508f,
    0x09d09809408509e08f08308e09b,
    0x09909708309e08b0900a108509208d082,
    0x0a009d09009e09809408c08f0a109b092085,
    0x08e0960940a108508f,
    0x09009a0a109508f085,
    0x08b09c0a108809208d,
    0x09709808a09308b092,
    0x09c0930900a50a4088092,
    0x18d08d00007b00009c0930a50a30900a408e0860a209f08309108f082,
    0x09e0900850a509c09308608f,
    0x0a20a509c09909b08508f,
    0x08a08208e0860930910a408508f,
    0x09009f09509208f085,
    0x09c0960870850a509708208d0a408e08608f,
    0x08d08309e0820a108c08b09808908e,
    0x08d0840980a408309309208b,
    0x09508e09b09809208b082,
    0x08d08308b08c091098,
    0x08d08208809109809208b,
    0x09108c09609a098082,
    0x08c09b09308808f091,
    0x09809609a08c08e09e082,
    0x08309008e09109808c09609a08b082,
    0x08308208b09808c096093,
    0x09e08308b09808c09208208f093,
    0x1830830850a408608200002200008f08d08208b09808c08e,
    0x18e08e0a108808608200002200008208d08c09209809108b,
    0x09b0a509809d095093082,
    0x08b09808a09308c091,
    0x08809309109208b098,
    0x09508e09b09208b098082,
    0x08f09f08e09b082098,
    0x09708209808d09208b,
    0x0970a509608d08909208b,
    0x0881a40a419109108400003500009c09b09108f08309209008208c093,
    0x09409008f09909709609b0910a508b085,
    0x09009309809108c09b082,
    0x0a00820a408c08f09809109b085,
    0x09608a09308b08c091,
    0x08b09308909109b098,
    0x09608a09309109208b,
    0x09c08809308e08c09808f09109b085,
    0x0850a208a09309209108e08b,
    0x0980940a408e09e082,
    0x08b08309108c098092,
    0x08709908609e0980880a4084092,
    0x09e09809208d08208b,
    0x09109e09208f08208b,
    0x08c08f09d08e09708408d,
    0x09e08209609508d08c08b092089098,
    0x09e09808b08c08408f091090088093092,
    0x09c08f08d09008c08208b093089092,
    0x08d09e08809108f08b,
    0x09509809e08c08f08308b0a108908e,
    0x09e09a08f09008809c091093092,
    0x08d08808c08f08e08b,
    0x09108608c08f0a408e08d084,
    0x0990860a40930a008809c09809109b,
    0x09e08d09008b09209808c08e082,
    0x09608309c08d0a409708708e09e082,
    0x09808d08b09208e09e082,
    0x0a309009809609f08d08e09e08f087084,
    0x19e09e0820000520000a309008409809e08e0880890940a4095085,
    0x18508508600003600009709108909e08209909009408b,
    0x09908b08c091083098,
    0x09208e09e08c09408809808b,
    0x08708300018718300003701a00018f08f19009018708718408409f00003000008409809508c0a108209208e,
    0x19909900000019b09b00007f07d00008e09e09808f09508c082,
    0x18808800006a00009109d08b08209609a098,
    0x0a40a109209109309c08e08c082,
    0x09908c0920a409108f086,
    0x08d0a209308e0890a109208b098082,
    0x09308b09108808c08e,
    0x08b0900a3082095093,
    0x08d09b09509108608f,
    0x09209a08608b098095,
    0x0910a508e09f09908609508f09c09a085,
    0x09808f08209509c093,
    0x08c09b09808909108d,
    0x09109e0a50a2093092086082,
    0x08f09009308c083092,
    0x09809308209c08b08c09509208f,
    0x09109c08f0950a508908308e,
    0x08b08909108c08e08d,
    0x0a00a108f09b088089095098,
    0x08e08309808f09508c,
    0x08209b09808f0a109108808c,
    0x19e09e0000001a40a400005c01c0000a009f09109309209008f099084,
    0x19e09e00000018b08b0000001a40a400005c03d01c0000a009f09709109409609309009508f08b08c09908a,
    0x09909b08509c09408f0a1082,
    0x08209809109208e08c,
    0x09509008f09408a09e09609a08e085,
    0x18a08a00001c00009e09a09609c09809908f08c092085,
    0x08d09508209108f08c,
    0x09c08b0900a10a30a5082,
    0x09509b0a30a508608f,
    0x09909508209108f08c,
    0x08208b0860900a5091088095,
    0x0a109c09f08608f08c,
    0x08d08209b09108f08c,
    0x0a108708409c09b08209108f09f08508c,
    0x08f0900860a30960870a5085095,
    0x09808209b09908c091,
    0x09c09908209108f08c,
    0x09308b09808808c091,
    0x0900990a108308509509b,
    0x0a109009909108b08509509b,
    0x09609908808b098095,
    0x09a09008b0870a108409f08509508f,
    0x0a219109108600006a00009a08d08508309509b08f0a1082,
    0x08308f08509c09a08e0970a5082,
    0x09108608e0a509708708f,
    0x08e08508308609b0a108409408f,
    0x08909108d08f08e08c,
    0x08e09008d09208b098082,
    0x0900870840a308f09709108209d0a508e085,
    0x19f09f08c08509c0000150000a108e0970a508608f,
    0x09e08c0a108409b09408e08508f,
    0x0a109008908409808e08d08c08f,
    0x09709109008b0a30a5082,
    0x08b08308f09b09109008d098082,
    0x18f08f0000710000a109108f09009808308b0a5085,
    0x08309c08e0a509708708f,
    0x09708209808b09208d,
    0x08b09408f09b0a509008e089,
    0x08e08208b09509b098,
    0x0a409e0900a5095085,
    0x0910a508c09709408908f0a1085,
    0x08c0970960a5095085,
    0x08509b09709609a095,
    0x09808f08c09c0a5085,
    0x09108708608f09c0a508e085,
    0x0a309009109d0970a5085,
    0x09008b0a30970a5085,
    0x18f08f08d08c09c0000490000910a10860960870970a5085,
    0x09709408f08509508e,
    0x09c0900a10960a5095085,
    0x09c0900890880a30860a50a4095085,
    0x18e08e00003d00009609b09008b0a30a5082,
    0x1930930000001920920000780760000880830a20900a509b082091,
    0x08c09008f08309b0910890a308b0a508a,
    0x09109e09809008b0a5085,
    0x0910a108a0970a5096099085,
    0x18e08e00001d00009608e0980a30920900a5083,
    0x09b08e098082083090093092,
    0x09309808b08808c091,
    0x09608a09308b08c091,
    0x09508909108d09b098,
    0x0a30960830890a20850900a509b091086,
    0x18608609f08700001400009109008208d08c0970a508308e,
    0x09b08908609c09a09609709109208c0850a5084,
    0x18608608700001800009109708c0860a5096095085,
    0x09b0820980970880950960a508e089,
    0x08d08f09d09f093091082,
    0x09d09f0930a408d08b082,
    0x08d09908e08509b09309f091082,
    0x09908209308e0a4096085,
    0x0940a009308e09d09f091082,
    0x0930a009f09a09d082,
    0x09509609108909809308b08e09b08d082,
    0x0a20930970a309f08d09a09d08b085,
    0x09908709d09a096093082,
    0x09809609309b09108e09709a085,
    0x08d0860a209409008e082,
    0x08809109c09b09a093092,
    0x09308608309009c08f0a2082,
    0x0a10970860a509309209d08f09c085,
    0x08d09208809609509d08509c,
    0x09008c09b091093082,
    0x09d08d09909b093091082,
    0x09c09808f08c08409909208d08209008e,
    0x08408b09009409c08c09109809b,
    0x09508c08e0a4093091082,
    0x08f09c09009a08209309108c,
    0x09c09909009209a08b09d09608e082,
    0x18c08c09200001700009408c09a09708208b09108e,
    0x0900a409a0a208208e,
    0x0830a100000d00008f09108209a09808c08e,
    0x08d0a409009808209a08c08e,
    0x08d0a409209008a08c08e,
    0x18408400000018c08c09200004804700009109908409408c09c09008e,
    0x09a08f08808b09108e08c,
    0x09408b0a109009109208e09c08c084,
    0x0940870a208808d0a408209c08e,
    0x09409209b09908208e090,
    0x0820a409408b08d08409208e,
    0x08208c094092083093099090,
    0x08308f09208b08d08e,
    0x09b093099084092090,
    0x09208209c09108d09b09908b,
    0x08c08e09e093082090,
    0x09409d08209b09008b,
    0x09409208d09b09908208e08b,
    0x08d09409708208e08b,
    0x09f09908208b08d09c096092093083,
    0x19509500003000008d0840910900850a108309908b08e,
    0x09208209e08d08309309908b,
    0x0820a408409008d09b09909708e08b,
    0x08309b090091093092,
    0x09a08c08e0a4093091088,
    0x19109109900003d00009c08809208d09308e0a108b09809a082,
    0x09508209a08c09008e,
    0x09909a08e09c08408c,
    0x09408f09708209b091,
    0x08f09f08808409709b091,
    0x08f09f09309108408c,
    0x08308c09a09708809109609c,
    0x09809409b08509308b0990960a4088,
    0x09b09108508f0870a30940a1096082,
    0x08d09c09608e09e082,
    0x1a20a219509518f08f00001f0000a509909c09308209608d09008e08b,
    0x0940820990980960a409309108808e,
    0x0920a108209009c08e,
    0x09908209c09008e08c,
    0x09709909309108809c090,
    0x0880a408d09308209c08e,
    0x18908900005800009308d09b09909808b0820a209a0970950a409c08e,
    0x09709408c09308b083091,
    0x08b08e09b092093091,
    0x08f08b09a09708d08309108e,
    0x09808f08c08208309008d08e,
    0x08f08d08b08509608e092093090091083,
    0x08308208d09a09809c096,
    0x08f08c09208e096083099090,
    0x08308e08f09109008c,
    0x08f08b0970a109b08809109c] = some [] := by
  decide +kernel

-- p = 73, a1 in [14, 17], 319 certified tuples
theorem c24 : mainCheck 73 14 4
    [0x09408e08609c0a009809a082,
    0x18808818408418208208600004c0000a30a109408308f08609d08e09b09509309108d082,
    0x18708700000019d09d0000760560000990940a009e0a409308b08d082,
    0x18508518308318208208600004c00009409208d08609809308e0a009a082,
    0x08e09e09608c08609c09108f08d0890a2082,
    0x18f08f00028908919828308300038918909838318300002d00800018208208618308318508519a09a18908900006d02c0000a009a08209d09009408e08d09b089,
    0x1870870000001820820000001880880a10000760660560000850a209e09c09408b09a0820a009309108d,
    0x09c08b08908609e0a008209409b09a09808d,
    0x09308d09209e0a0082,
    0x09309909408508d0a009e09209b082,
    0x18f08f00006d00009a09409308d08908e09b,
    0x19509500006d00009909509308d08908e09b,
    0x09c08709408208d09909208b0a4085,
    0x18808800000018f08f00028908928208200038918938218200003d01800018c08c18908918708718508518308300006e06d02c0000a108209009809a09408d09b08e,
    0x18f08f00003d00009a09409308d08908e09b,
    0x1950950000001a50a500000018508500003d02001c0000950860820a209408d0a009b08e096089,
    0x08d08409508f09709308c,
    0x08d08409508f09709308c,
    0x18d08d00003700009608608309108c09509209c08f0930a209a082,
    0x09d09208c08308908609a0820950a009409108e08d,
    0x08c08409508d0a408209a09708f,
    0x08e08c0960a408409109508f08d,
    0x09309d0a209a08e0a0082,
    0x1880880000560000880940a509b08f09a09808a09d082,
    0x08f08d0a208a09109709408709f082,
    0x1870871850851840841820821a00a000000018b08b00006c03f0000a108a0860a309d08709409109a097098096,
    0x18e08e18908918408400004c00009108908a08f08d09d097094087,
    0x1880880000360000890a408d08c09809d09709a08f08a,
    0x09108d09708f09d087085,
    0x08d0860a30820920950a2096089,
    0x09008c09c09109f0970a30a0082,
    0x08c09709408f09a09f085,
    0x09b09409609308e09d09f091082,
    0x19509500006e00009f09d0a309608909a08e09c09b0980930970a0082,
    0x09408e09e09709f0980930a0085,
    0x0930a009d0a2097094085,
    0x18f08f00003500009d08d08f08908509a08e096,
    0x09408909308f09109b09608e08d095085,
    0x09809308309508f09c08c,
    0x09808409508f09c08e08c,
    0x09f09108909c08f08e09b09a085,
    0x09308d08f08409508e096,
    0x08f09409208b08d082,
    0x08308f0a4099084090092,
    0x09a08c09308808f08b09208d,
    0x0a208c08f08908b09208d,
    0x09909308f0860830a209a08208c08d09c092,
    0x18508500039819828308300029809838318300002501400018c08c1860861850851830831950951840840000400380000a209008209b09309c0a109609409a08f08e08d,
    0x09e08308809908c09c094,
    0x08308209208f0a009909608a094,
    0x0830950980a008e082090092,
    0x09108d0870a408208e09009c092,
    0x08d09f0a109d082097,
    0x09a08f0830a20990a109009509c097082,
    0x08509a08b08209409708c0a108909008e,
    0x09b0950a009308e08209009208d,
    0x08f08e09b082097094,
    0x19f09f00000018508500004003800009b09309a08e0960a1082097,
    0x0930a009008909b08e09d08209208d,
    0x19f09f0000001850850000400380000a509108c08309309b08e09d082092,
    0x08b09208d094082097,
    0x08d09f0820a209009c097087092,
    0x08f09008d0a2094097092087,
    0x08809909308b097092,
    0x09209008208d094097,
    0x18508500028308308700038318318700003501c00018f08f18c08c18408418308318508500004003000009808c08b08409a08209009d08f09609208e,
    0x19f09f00000018508500006002000008e09109b0a509309a087092,
    0x19f09f00000018508500000018a08a00006002001800009b08e0a50940930a109a087097,
    0x09508e09409109f0a208f08d082,
    0x08c09f08f09d08d09208209a,
    0x09508f08b08e0930a009708808d09c,
    0x09b08209a08d09508f,
    0x08b08d09c0a208f082,
    0x18b08b0840a400003900009a09709509308408f0850a50830a208609f082,
    0x09d09808d08309c08c092093091,
    0x0a109208208f09509c,
    0x09009c08709209a08f,
    0x08e09e09a096092094082,
    0x08e0a208a08809609a094,
    0x09808f09608d092094082,
    0x08208e09009c09209a,
    0x09208a08f099096094,
    0x09608709708d08f0a509408e086,
    0x09109509708709408f,
    0x19e09e0830000580000a509909408709f082095097,
    0x08b08d09f0a109d082,
    0x08208e08b09a097094,
    0x08f09808e0940a508a097,
    0x08c08709709b09d082093090095,
    0x08c08709709509408f,
    0x09109f08709409708f,
    0x08f09108209308c0a1088095,
    0x0940820a509308609708f,
    0x08f09b09109f08409609c097,
    0x09108d08f09f087085095,
    0x09908b08809a094097,
    0x0940820a509308609708f,
    0x08c09a09f08d09508508f0a1082,
    0x09b08f08d09f094082,
    0x0970940a109608f082,
    0x09a09509c09708708f,
    0x09908e0a10930a5092082,
    0x0930830880940a108b08708f,
    0x09408d0000490000820830990a509308608f,
    0x0980830970870990a208f096092082,
    0x1a00a008600000018908919f09f08600005805600009708e08c08908709d09509c0940a5082,
    0x09a09f09308e0a30a5085,
    0x1a20a20a400007600009c0870850a108f083090095,
    0x09d09309e0a5095085,
    0x09b09d08208509c09a095,
    0x09a08d09508509408f,
    0x08f09309f08c097085,
    0x08a08c08d09509408f,
    0x08d08f08e0a5085095,
    0x08d09409d08209a097,
    0x09a08d09508509c08f,
    0x0a208d09408709709a08f,
    0x08b09a09408d09f08708f097,
    0x08d09d08208509c09a097,
    0x18d08d00003d00009908e09e0930a30a5082,
    0x19309300000019209200007807600008808608309b09d09c08f0a2082094,
    0x09d08d0a508509f08f08a094,
    0x09e09909408f08a0850a30a5097082,
    0x08d0a209708f08a0850a30a5094082,
    0x09108f08409708c0a309008308b0980990940a5085,
    0x08f09a08e09e0990940a0085,
    0x08e09008b09709c09408709809308f0a508a,
    0x08d08e09608509408f,
    0x08e0a50a108709708f,
    0x08b0a109c09708708f,
    0x0a309b09f09808609709208d0830a5082,
    0x0a50a20a108809208d,
    0x09a08d08608309f0a208708f0a5097082,
    0x0a108508f08d094097,
    0x0a208509309009c08f,
    0x09e0930a508509c08f,
    0x08b08a08808208d0a209008509c09208f,
    0x08e0a508d09408709708f,
    0x0980a509408d09f08708f097,
    0x0820a509808608d094097,
    0x0900a408709209a08f,
    0x08209d08d09208b09a085094097,
    0x09d092085098096094097,
    0x09609508509c08808409a09809b0920900a0082,
    0x08308208b09108c09808e,
    0x09908508709009b0910980a0084,
    0x0a008808209509b091093,
    0x08309f08b08c08209b091098,
    0x08809509208b08c09b091093,
    0x09b09008408b0a508608d09309109709e082,
    0x08808209008c08e091098,
    0x08c09c09908409009109309b,
    0x0990910880a508c0820900a009708b09b08a,
    0x08d08309008c09109208b093,
    0x1a50a50a300002400009e08d0960820a509109308c09009708b085,
    0x0980a009709e08209b,
    0x08e08b08309309209909108509b,
    0x0990950a508808b0a009d09a085,
    0x08c08609609109309209e09b082,
    0x08b08909608c091098,
    0x18408418608608800003400009508c08b08d0820970a2083091090098,
    0x09609208e08c08908809d09108309808b,
    0x18b08b08308a0a00000220000a00880930900910920990a4085,
    0x18f08f09c00001f00008e08f09009209309109b087,
    0x1a10a118308300000018708709e08b0920000001950950000440430300000a108409d09409808b08208f09a09208e,
    0x09508c09609a098082,
    0x0910a209609a098082,
    0x08209a09108c096098,
    0x19709700003f00009508d09b0a009608c09a098082,
    0x19009000003f00008f08d0a209f09108c09a098082,
    0x0990960a209a0a4086084,
    0x0a308d0001a318d00007f04100019209219109119009018b08b09900003f0000920910a20a009308e08c08209a,
    0x18708718a08a08318208200004a00009008708209409609c0a209208609a,
    0x08e0a008f09108a08c,
    0x18b08b00001f00009108d0a209308e0a408209609808c08a,
    0x0910a008209a08e08c,
    0x18b08b09900001f0000a50910a20a009308208e08c08909a,
    0x18708700005600009009508c09a09108b09209309d08e096082,
    0x08f09408209d09008409208e,
    0x09108f09708b0a00a108c09809208d084,
    0x09009308c0a509b09209109c084,
    0x08e09808d0a009e082,
    0x08e0890970a009009208d08b09809a082,
    0x08308d09e093099084090092,
    0x08f08209409008e08d,
    0x09409209e0880a2098084,
    0x19509518a08a08300004c00009108d08808708209a09e09c090084092,
    0x08c093099090092084,
    0x0870a008d08c08409c090092,
    0x09309c08c09709108408f08d08b082,
    0x08b0900a3082095093,
    0x09e08d09d09009b09f09309508f084,
    0x18d08d09400003d00009f08408d09709208c095082093,
    0x0a008d08b09b08f09d091088097093084,
    0x18b08b0a400007900009c08209908d08309709309109008b08f09b084,
    0x0a009d09b088091093,
    0x08e08b08d088091093,
    0x09408e0a209a08f08b082,
    0x0a508e09e08f09a08b082,
    0x19e09e00000018608600000018908900006605c05400009408f0860830850a308809b08b09e09309a090082,
    0x09f08e09e08208c092095089093,
    0x08f08c08808d09e08209a0a109008408e,
    0x18608600000018908900006c04c00008f08609808d08b0a0092093088,
    0x08f08d0870830a009709408208e08b,
    0x0a008d08609d08808f09109308e08b,
    0x08f08d08909408308e09e0860a2082,
    0x09e08d08408c0860960920830a208f08b,
    0x09e0840820a4099091090083093092,
    0x09a08b0940910820900a508d08908e,
    0x09e09509108209809409208308e0a208f08b084,
    0x08e08809908309209e09808408b,
    0x0a009108808308c09709609809c08b,
    0x09e0930910880920830990a508e09a09008f09b084,
    0x09e088083090091093092,
    0x1960960a100002400009e08808208709b0910860a509909a093092,
    0x08308f08b09009908c098094,
    0x09608f09008b099094,
    0x09608808c098094090,
    0x08c08b095096094090088098,
    0x088097093099092090,
    0x0980940820a209008409208e,
    0x08c093099092090084,
    0x0a21890890a000005600008f09d08d0870950820a5084097,
    0x0880850a30990940870a5084097,
    0x18d08d0a400000018f08f08a00007d02400009408308e09008208c0a109709b084,
    0x19109108600000018e08e00006c03d00009a09508a09b0a008909f09408b0900a5082,
    0x09a08f08e0960940870a5084097,
    0x18e08e09900001d00009409208d09608e0900a5089084,
    0x08c08d09f0a5094082,
    0x08f08d08e097094082,
    0x08d08b0830920a509108a097,
    0x09809408208b09208d,
    0x08f08208d08e090094,
    0x0960a2095090087098094,
    0x08c08208f08609a0980920960a1084,
    0x09608909a0900a5095085,
    0x08c0a508e09e082090,
    0x0a008c0a30950840a508e089,
    0x08909a0850950a5099084090,
    0x08c0820a109008409708e,
    0x09509109609309708e,
    0x0a308d09609f0a5097084,
    0x09a0a50960870940a4085097,
    0x18d08d00003d00009609b09008b0a30a5082,
    0x19309300000019209200007807600008f08b0a209009b082094,
    0x08f08308509d08909909408b,
    0x19409418f08f18c08c1870870a308500002c00009808408209508909008c0a109608f09708e,
    0x0a008e08d08b09b0a5092090082,
    0x0990a00910890a208e08d098083,
    0x08c08809809909408b,
    0x08b0890950990a509a085,
    0x19509508500002c00009108908409209d09b09909008a08e08b0a5083,
    0x09008700019018700003701e00019009018408418308319509508500002c0000980910900840a509a08209708e,
    0x19509508500002c00008c08409c0890a209209609008f083,
    0x39619608708300029609618718300003301a00018f08f18608619009018908918308309f00002c0000840a509109008209708e,
    0x088097090091093092,
    0x1890891860860881870870000260000960820a508309108e0a208a097,
    0x18f08f18c08c18408418308319509509f08500000018f08f18c08c18408418308319509509f08500002c02800009008c0840a109a08209208e,
    0x18e08e09200000018e08e09200005104900008e09008409409d08b08f083,
    0x09008c0830a109808409208e,
    0x0940830a109a09208f09008408e,
    0x08208f09608e09208c0900840a5083,
    0x09808c09008308f09d08409708e,
    0x08c08b08309d09609208e08f090084,
    0x18f08f18c08c18408418308309f00005800008308f08409a0960970a209808e09408b,
    0x1950950850000580000840830a109008f08c09208e,
    0x18f08f18c08c18408418308308500005800008908408309b09809a0940a109609708e,
    0x08309b090091093092,
    0x09409509009909a08f08e08b,
    0x19109100000019109100003d03b00009208e08c09309508d08b08209a,
    0x08d0a008e0a208c09208209a,
    0x19909900000019b09b00007f03f00008b0a00900a309809e095093082,
    0x19909900000019b09b00007f03f00009509009c08f08e0a509f09e09a098082,
    0x19909900000019b09b00007f03f00009909e08d08e09309a09c08c084,
    0x1990990000a30001a300007f04100019409419109118e08e18d08d19909900007f03f00009408d08f09e09f09508c084,
    0x19909900038c18c0a300028c08c1a300007f04100019209219109118e08e18b08b19909900007f03f0000a209f09c09208d0930890950a108f09809a082,
    0x09c08b09308d08f09109e098082,
    0x18808800005600009509d08b08209609a098,
    0x09a08b08c0820860a5092096084098,
    0x08b09f09409a08d0980960a508f086082,
    0x1910910000560000910a108b08209609a098,
    0x08b09108c092098084,
    0x1880880000560000910a108f08209a096098,
    0x38518509600028508519600005400700019509518808808518c08c18f08f18408400000019709700005601f00009a09809608d09f09409e09508f084,
    0x18a08a0000001880880002960960a138c18c0003961961a128c08c00007f06100019409419109118b08b19709718e08e00005805601f00009f08c08d0a209508209a09808f,
    0x0850870a500000700009909209e09a09c084,
    0x08209308b09c08f091,
    0x0920990960a009a098095093088,
    0x08e08f0a2088084098091,
    0x09c09609509e08f09009309a09809b091086,
    0x08c09208f08409109a09c,
    0x08e09909608408f09509a09c,
    0x09a08c0920a409108f088,
    0x08c09f08b09d08d09208209a,
    0x19309319209218c08c18b08b09919109100000019309319209218c08c18b08b09919109100002f01f00009208d08b09509308e08c08209a,
    0x19109109900001f0000a009c09308809208d0a208e0a108f09809a082,
    0x09a0890a309008d0a509208b098082,
    0x19309319209219109118d08d18c08c09900003f0000920a508e0a208b08209a,
    0x09f0950890a20920a508f09809a082,
    0x19109109b00001f00009609208f0890a50a208b09a09008e098082,
    0x09509c08e09e08209a,
    0x08b0a208e0930a109208209a,
    0x19309319209219109118e08e18d08d09b00003f00009608d09c0880a208e0920a108b098084,
    0x08e0930a008d09c08c092098084,
    0x0a318c0001a308c00007f06100019209219109118f08f18e08e08309900001f0000a209208d08b09509f09008e08409a,
    0x18608609d00000018c08c09700007600f00008e08908d09f08c0a509208b098084,
    0x19e09e00000019109109900004c03f00009e09709509c09208f08d08e08c09a084,
    0x0a208d0a40a309109009208409a,
    0x29c09c18c00039c19c08c00007f06100019209218c08c18b08b19109109900001f00009208e0a50a209508608b08909a,
    0x19a09a08200000019a09a0820000420220000a009208d09308e08c09a08b089,
    0x1910910000001890890871820820000001a30a308708908200005f04404200009f09d09308c0920890a208b09508209a,
    0x09809609a09408e09e082,
    0x0a009308c08209208b08409808d,
    0x18f08f09900001f0000930860a409008809108e08409a,
    0x09308608208b0a008309108e,
    0x08e08f0a2088084098091,
    0x08708b09308c08e08d,
    0x18808800005a0000a208f09308808c09708e08d098,
    0x09008c09209308409109c] = some [] := by
  decide +kernel

-- p = 73, a1 in [18, 36], 62 certified tuples
theorem c25 : mainCheck 73 18 19
    [0x09c0a309f0970a5082,
    0x09108609608e09c08c,
    0x1920920a000000019e09e18d08d08300007605600009c08c08809f0890a308e0860970a5082,
    0x09109208e09c08c084,
    0x1920920a000000018d08d18708718608618408408319209200007605600009f08f09408e0a50a309508c084,
    0x09a08e0970a5094082,
    0x08b0a108208f09608709108c094,
    0x0a008f08808408609f08a0970a5094082,
    0x09f08c08a09709608f0a5094082,
    0x08e08208a08609c08f0a508408c,
    0x09209108808308e08c0820970a5096084098,
    0x08b0930a109c08c084,
    0x09708808f0900960860a30a508c084,
    0x09809909709108c0a509b082,
    0x08c08b08609608f0a508a08e094,
    0x09408209709b08f091,
    0x09f08209a08609c08f0a508408c,
    0x08b0a509208808c08e098,
    0x08c08309109709808809b0a5084,
    0x08809209809709b091,
    0x09308f0860950a509708c084,
    0x18e08e00003d00009b08e08509f09a09c0940920900a5082,
    0x09109609a08e09e082,
    0x08908e09709608f0a5094082,
    0x08e09e09a082098094096,
    0x08e08908608208f0a108409c08c,
    0x0860840940970890a108f09a08e08c,
    0x1a10a100002c00008f08d0860a408209c08e08c,
    0x08d09c08e08609e09609a082,
    0x09408208b0a308e0970870a5089,
    0x08608809509409009808f0a5084,
    0x09409208a09008e08c0a108b,
    0x09408e0970a508609209a,
    0x08e0a2098094086096,
    0x08409808d09208e08c,
    0x09309208e08a09a08908c0840a509408b,
    0x09708f08e08409008b0a508909a,
    0x09308f0a509408409608e08c,
    0x0900a309f0a5094082,
    0x08b08a0a30900980a5094082,
    0x09a08e0970a5094082,
    0x09008a08909f09608f0a5094082,
    0x08f0a5082086090098094,
    0x09a08f08e0a508609e098094082,
    0x09309208d08a08b09608f0a5094082,
    0x0a00a109a08808608f09709608d08e08c,
    0x08e08a09308b09208d,
    0x09309208d08b08c08e0880a5084098,
    0x08708b0a509308d08e088092,
    0x0a008208e0890970a5086098,
    0x09408508f0a509c08609608e09a,
    0x08f0a108409c09008c,
    0x09308f0a508409c090,
    0x08f0930850a509708c084,
    0x0a30880860a509a0a409008409c08c,
    0x18e08e00003d00009609b09008b0a30a5082,
    0x19309300000019209200007807600009e08608808c0900a2082094,
    0x0930860a308e0980a5092090082,
    0x0920880a508c08208e098090,
    0x08f0a509408a09008e,
    0x09c09308808f091090,
    0x09309c09608c0970a5084] = some [] := by
  decide +kernel

-- p = 101, a1 = 1, a2 in [1, 13], 0 certified tuples
theorem c26 : mainCheck2 101 1 1 13
    [] = some [] := by
  decide +kernel

-- p = 101, a1 = 1, a2 in [14, 50], 0 certified tuples
theorem c27 : mainCheck2 101 1 14 37
    [] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c1 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · exact LR8.leaf LR8.c3 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact LR8.leaf LR8.c4 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c5 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c6 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c7 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c8 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c9 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c10 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 21 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 13 with hd | hd
      · exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 18 with hc | hc
    · exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c25 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · have ha1 : a 1 = 1 := by omega
    rcases Nat.lt_or_ge (a 2) 14 with hd | hd
    · exact LR8.leaf2 LR8.c26 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf2 LR8.c27 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH1

namespace ChildH2
/-!
# Eight lonely runners: the prime sieve on 101 (a1 2..50), 107 (a1 1..2)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
range above and every lift `y` of `a` with one to five even entries and an entry divisible by 8,
some `s` has `s * y i % (8 * p)` in `[p, 7p]` for all `i`, so `s / (8p)` is a lonely time.

Proof. For each tuple the kernel (`mainCheck`, `mainCheck2`, by `decide +kernel`) either finds
`s ≤ p / 2` putting the seven residues in `[p/8, 7p/8]` mod `p`, so that `8s` works mod `8p`
(bitmask rows, vectorized over `a 6` with guard bits), or checks a certificate for every lift: with
`s = Lα + pβ` at level `L ∈ {2, 4, 8}`, the boxes `(α, β)` cover the lifts mod `L` (`liftCheck`;
what level 2 leaves goes to level 4, what level 4 leaves goes to level 8; `okL_sound`).
The sieve is that of Rosenfeld (arXiv:2509.14111), whose theorem the eight-runner case is, with the
setup of Trakulthongchai (arXiv:2511.22427).
-/

namespace LR8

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

/-- Run `f` over the entries of a list on a state, stopping at the first `none`. -/
def forL {σ : Type} (f : ℕ → σ → Option σ) : List ℕ → σ → Option σ :=
  List.rec (motive := fun _ => σ → Option σ) (fun s => some s)
    (fun d _ ih s => match f d s with
      | none => none
      | some s' => ih s')

theorem forL_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ l s s', forL f l s = some s' → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons d l ih =>
    intro s s' h a ha
    have e : forL f (d :: l) s = (match f d s with
      | none => none
      | some s'' => forL f l s'') := rfl
    rw [e] at h
    rcases hfd : f d s with _ | s1
    · rw [hfd] at h; exact absurd h (by simp)
    · rw [hfd] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf _ _ _ hfd
      · exact ih s1 s' h a ha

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

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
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
def zeroBits (T R O G m : ℕ) : ℕ := Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul m R) T) O) G) G

theorem zeroBits_eq (T R O G m : ℕ) : zeroBits T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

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
  rw [zeroBits_eq, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a sorted residue tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one to five even entries and an entry divisible
by 8 has a lonely time `s / (8p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 7, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _ _
  refine ⟨8 * s, fun i => ?_⟩
  have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts: levels `2p`, `4p`, `8p` -/

/-- At level `L`, for `y ≡ t (mod p)` and `y ≡ c (mod L)`, the residue of `(Lα + pβ) y` mod `Lp`
lies in `[Lp/8, 7Lp/8]`. -/
def okL (p L α β t c : ℕ) : Bool :=
  Nat.ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    Nat.ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem okL_sound (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : okL p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyt, ← Nat.mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact Nat.le_of_mul_le_mul_left this hL

/-- The lift bits `b ∈ {0, 1}` (lift `c = u + (L/2) b`) allowed in one slot by the box `(α, β)`. -/
def allow (p L α β t u : ℕ) : ℕ :=
  (bif okL p L α β t u then 1 else 0) + (bif okL p L α β t (u + L / 2) then 2 else 0)

theorem testBit_allow (p L α β t u b : ℕ) (hb : b < 2) :
    (allow p L α β t u).testBit b = okL p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : okL p L α β t u <;> cases h1 : okL p L α β t (u + L / 2) <;>
    simp [allow, h0, h1] <;> decide

/-- The box `∏ₖ A_k` over `{0,1}^n` (bit `b` of slot `k` at stride `2^k`), times `acc`. -/
def goB : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    goB As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def boxB (As : List ℕ) : ℕ := goB As 1 1

def idxB : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * idxB bs

def allB : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && allB As bs
  | _, _ => true

theorem step_lt (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [Nat.shiftLeft_eq, show 2 * st = st + st by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact Nat.or_lt_two_pow h1 h2

theorem step_bit (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [Nat.testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [Nat.mul_zero, Nat.add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft]

theorem goB_spec : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (goB As st acc).testBit (r + st * idxB bs) = (acc.testBit r && allB As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [goB, idxB, allB]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * idxB (b :: bs) = (r + st * b) + 2 * st * idxB bs := by
        simp only [idxB]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goB, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (step_lt A acc st hacc) hr', step_bit A acc st r b hacc hr hb]
      simp only [allB]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem testBit_boxB (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (boxB As).testBit (idxB bs) = allB As bs := by
  have := goB_spec As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at this
  rw [boxB, this]
  simp

theorem allB_range (A b : ℕ → ℕ) (h : allB ((List.range 7).map A) ((List.range 7).map b) = true) :
    ∀ i < 7, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, allB, Bool.and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem idxB_range_lt (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) : idxB ((List.range 7).map b) < 128 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  omega

theorem idxB_range_bit (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) :
    (idxB ((List.range 7).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  interval_cases i <;> simp <;> omega

/-- The boxes listed in `ds`; entry `d` stands for `α = (d - 1) % 128`, `β = (d - 1) / 128`. -/
def masks (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 7).map (fun i => allow p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i))

def orB (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => boxB (masks p L t u d) ||| ih) ds

theorem testBit_orB {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (orB p L t u ds).testBit g = true →
      ∃ d, (boxB (masks p L t u d)).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [orB] at h
  | cons d ds ih =>
    intro h
    have h' : (boxB (masks p L t u d) ||| orB p L t u ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

/-- A box containing the lift bits `b` makes its time lonely for those lifts in every slot. -/
theorem box_ok {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 7, b i < 2)
    (h : (boxB (masks p L t u d)).testBit (idxB ((List.range 7).map b)) = true) :
    ∀ i < 7, okL p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i + L / 2 * b i) = true := by
  rw [masks, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
  intro i hi
  rw [← testBit_allow _ _ _ _ _ _ _ (hb i hi)]
  exact allB_range _ _ h i hi

def maskOf (ds : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => (1 <<< (d - 1)) ||| ih) ds

theorem mem_of_maskOf {g : ℕ} : ∀ ds : List ℕ, (maskOf ds).testBit g = true → ∃ d ∈ ds, d - 1 = g := by
  intro ds
  induction ds with
  | nil => intro h; simp [maskOf] at h
  | cons d ds ih =>
    intro h
    have h' : ((1 <<< (d - 1)) ||| maskOf ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · refine ⟨d, by simp, ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      exact of_decide_eq_true h'
    · obtain ⟨d', hd', he⟩ := ih h'
      exact ⟨d', by simp [hd'], he⟩

/-- The lift bits with some slot `u + (L/2) b = 0` (`u i = 0` and `b i = 0`). -/
def zmask (u : ℕ → ℕ) : ℕ :=
  (2 ^ 128 - 1) ^^^ boxB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))

theorem testBit_zmask {u b : ℕ → ℕ} (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) (hu : u i = 0)
    (hbi : b i = 0) : (zmask u).testBit (idxB ((List.range 7).map b)) = true := by
  have hlt := idxB_range_lt b hb
  rw [zmask, Nat.testBit_xor, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 128 - 1).testBit (idxB ((List.range 7).map b)) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  have h2 : allB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))
      ((List.range 7).map b) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := allB_range _ _ hc i hi
    rw [hu, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

/-- Parity vectors (bit `i` = parity of slot `i`) with one to five even entries. -/
def T2 : ℕ := 170141183460469231713240559637879521000

theorem testBit_T2 : ∀ g < 128,
    1 ≤ (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card →
    (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card ≤ 5 → T2.testBit g = true := by
  decide +kernel

/-- Read 12-bit digits until a zero digit. -/
def readL : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 4096) 0 then ([], n / 4096) else
      (n % 4096 :: (readL k (n / 4096)).1, (readL k (n / 4096)).2)

/-- Level `8p` for the class `v` mod 4: the boxes cover every lift with a slot `≡ 0 (mod 8)`. -/
def check8 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  bif Nat.beq (zmask v &&& orB p 8 t v (readL 128 n).1) (zmask v) then some (readL 128 n).2
  else none

/-- Level `4p` for the parity class `g`; the classes left go to level `8p`. -/
def check4 (p : ℕ) (t : List ℕ) (g n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g >>> i) % 2
  let b4 := readL 128 n
  let U := zmask u ^^^ (zmask u &&& orB p 4 t u b4.1)
  let vs := readL 130 b4.2
  bif Nat.beq (maskOf vs.1) U then
    forL (fun d m => check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) m) vs.1 vs.2
  else none

/-- Level `2p`; the parity classes left go to level `4p`. -/
def liftCheck (p : ℕ) (t : List ℕ) (n : ℕ) : Bool :=
  let b2 := readL 128 n
  let U := T2 ^^^ (T2 &&& orB p 2 t (fun _ => 0) b2.1)
  let us := readL 130 b2.2
  Nat.beq (maskOf us.1) U && (forL (fun d m => check4 p t (d - 1) m) us.1 us.2).isSome

theorem uncovered {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, hT, hO]; rfl

theorem Q_of_lift {p : ℕ} {t : List ℕ} {n : ℕ} (hl : liftCheck p t n = true) :
    Q p t := by
  intro y hy h2lo h2hi h8
  let yf : ℕ → ℕ := fun i => if h : i < 7 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 7, yf i = y i := fun i => by simp [yf, i.isLt]
  -- a lonely time from a box at level L
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      (∀ i < 7, okL p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok
    refine ⟨K * (L * α + p * β), fun i => ?_⟩
    have := hok i i.isLt
    rw [hyf i] at this
    exact okL_sound p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
      (by rw [← hy i, Nat.mod_mod]) (by rw [Nat.mod_mod]) this
  simp only [liftCheck, Bool.and_eq_true] at hl
  obtain ⟨hU2, hfor2⟩ := hl
  have hU2' := Nat.eq_of_beq_eq_true hU2
  rw [Option.isSome_iff_exists] at hfor2
  obtain ⟨n', hn'⟩ := hfor2
  -- level 2
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 7, b2 i < 2 := fun i _ => Nat.mod_lt _ (by norm_num)
  set g2 := idxB ((List.range 7).map b2) with hg2
  have hbit2 : ∀ i < 7, (g2 >>> i) % 2 = yf i % 2 := fun i hi => idxB_range_bit b2 hb2 i hi
  have hT2 : T2.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 7 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact testBit_T2 g2 (idxB_range_lt b2 hb2) (by omega) (by omega)
  by_cases hc2 : (orB p 2 t (fun _ => 0) (readL 128 n).1).testBit g2 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc2
    have := box_ok hb2 hd
    exact fin 2 4 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num)
      (fun i hi => by simpa [b2] using this i hi)
  rw [Bool.not_eq_true] at hc2
  have hin2 := uncovered hT2 hc2
  rw [← hU2'] at hin2
  obtain ⟨du, hdu, hdu'⟩ := mem_of_maskOf _ hin2
  -- level 4 for the parity class g2
  have h4 := forL_sound (P := fun d => ∃ m m', check4 p t (d - 1) m = some m') (fun a s s' hs => ⟨s, s', hs⟩)
    _ _ _ hn' du hdu
  obtain ⟨m, m', hm⟩ := h4
  rw [hdu'] at hm
  simp only [check4] at hm
  set u : ℕ → ℕ := fun i => (g2 >>> i) % 2 with hu
  have hu' : ∀ i < 7, u i = yf i % 2 := fun i hi => hbit2 i hi
  let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
  have hb4 : ∀ i < 7, b4 i < 2 := fun i _ => by simp only [b4]; omega
  set g4 := idxB ((List.range 7).map b4) with hg4
  obtain ⟨j8, hj8⟩ := h8
  have h8j : yf j8 % 8 = 0 := by rw [hyf j8]; exact Nat.mod_eq_zero_of_dvd hj8
  have hT4 : (zmask u).testBit g4 = true :=
    testBit_zmask hb4 j8 j8.isLt (by rw [hu' j8 j8.isLt]; omega) (by simp only [b4]; omega)
  cases hcb : Nat.beq (maskOf (readL 130 (readL 128 m).2).1)
      (zmask u ^^^ (zmask u &&& orB p 4 t u (readL 128 m).1))
  · rw [hcb, cond_false] at hm; simp at hm
  rw [hcb, cond_true] at hm
  have hU4' := Nat.eq_of_beq_eq_true hcb
  by_cases hc4 : (orB p 4 t u (readL 128 m).1).testBit g4 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc4
    have := box_ok hb4 hd
    refine fin 4 2 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
    have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
    rw [← e]; exact this i hi
  rw [Bool.not_eq_true] at hc4
  have hin4 := uncovered hT4 hc4
  rw [← hU4'] at hin4
  obtain ⟨dv, hdv, hdv'⟩ := mem_of_maskOf _ hin4
  -- level 8 for the class v = u + 2 b4
  have h8' := forL_sound (P := fun d => ∃ k k',
      check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) k = some k')
    (fun a s s' hs => ⟨s, s', hs⟩) _ _ _ hm dv hdv
  obtain ⟨k, k', hk⟩ := h8'
  rw [hdv'] at hk
  have hbit4 : ∀ i < 7, (g4 >>> i) % 2 = b4 i := fun i hi => idxB_range_bit b4 hb4 i hi
  set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2) with hv
  have hv' : ∀ i < 7, v i = yf i % 4 := fun i hi => by
    simp only [hv, hbit4 i hi, hu' i hi, b4]; omega
  let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
  have hb8 : ∀ i < 7, b8 i < 2 := fun i _ => by simp only [b8]; omega
  have hT8 : (zmask v).testBit (idxB ((List.range 7).map b8)) = true :=
    testBit_zmask hb8 j8 j8.isLt (by rw [hv' j8 j8.isLt]; omega) (by simp only [b8]; omega)
  simp only [check8] at hk
  cases hcb8 : Nat.beq (zmask v &&& orB p 8 t v (readL 128 k).1) (zmask v)
  · rw [hcb8, cond_false] at hk; simp at hk
  have hsub := Nat.eq_of_beq_eq_true hcb8
  have hc8 : (orB p 8 t v (readL 128 k).1).testBit (idxB ((List.range 7).map b8)) = true := by
    have := congrArg (fun z => z.testBit (idxB ((List.range 7).map b8))) hsub
    simp only [Nat.testBit_and, hT8, Bool.true_and] at this
    exact this
  obtain ⟨d, hd⟩ := testBit_orB _ hc8
  have := box_ok hb8 hd
  refine fin 8 1 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
  have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
  rw [← e]; exact this i hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftCheck p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a6)`, `lo ≤ a1 < lo + n`, `a6 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := Nat.land (Nat.shiftRight T (Nat.mul B 1)) M
  forUp (fun a1 s =>
    let m1 := Nat.land m0 (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
    forUp (fun a2 s =>
      let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
      forUp (fun a3 s =>
        let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
        forUp (fun a4 s =>
          let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
          forUp (fun a5 s =>
            let K := Nat.shiftRight
              (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif Nat.beq K 0 then some s else
            forUp (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                liftStep p [1, a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 &&&
      row p (p / 2 + 1) a6 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5, b6]) ?_ n lo cs cs' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q p [1, b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) b1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, b1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- `mainCheck` for one value `a1` and `lo2 ≤ a2 < lo2 + n2` (`a1 ≤ lo2`). -/
def mainCheck2 (p a1 lo2 n2 : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m1 := Nat.land (Nat.land (Nat.shiftRight T (Nat.mul B 1)) M)
    (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
  forUp (fun a2 s =>
    let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
    forUp (fun a3 s =>
      let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
      forUp (fun a4 s =>
        let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
        forUp (fun a5 s =>
          let K := Nat.shiftRight
            (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
            (Nat.mul B a5)
          bif Nat.beq K 0 then some s else
          forUp (fun a6 s =>
            bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5, a6] s
            else some s) (h + 1 - a5) a5 s)
        (h + 1 - a4) a4 s)
      (h + 1 - a3) a3 s)
    (h + 1 - a2) a2 s)
  n2 lo2 cs

theorem mainCheck2_sound {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a2 a3 a4 a5 a6, lo2 ≤ a2 → a2 < lo2 + n2 → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck2] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun c2 => a1 ≤ c2 → ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 →
      c5 ≤ c6 → c6 ≤ p / 2 → Q p [1, a1, c2, c3, c4, c5, c6]) ?_ n2 lo2 cs cs' h a2 hlo hhi h12
      a3 a4 a5 a6 h23 h34 h45 h56 h6
  intro c2 s2 s2' hs2 h12' c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, a1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have ha1h : a1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra a1 ha1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) a1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, a1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, a1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, a1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- The leaf statement for the sorted tuples with `a 1 = a1` and `lo2 ≤ a 2 < lo2 + n2`. -/
theorem leaf2 {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a : Fin 7 → ℕ, a 1 = a1 → lo2 ≤ a 2 → a 2 < lo2 + n2 → a 0 = 1 → Monotone a →
      a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a ha1 hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck2_sound h (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (by rw [← ha1]; exact m 1 2 (by decide))
    (m 2 3 (by decide)) (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  · simp [ha1]
  all_goals rfl

/-- The leaf statement for the sorted tuples with `lo ≤ a 1 < lo + n`. -/
theorem leaf {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a : Fin 7 → ℕ, lo ≤ a 1 → a 1 < lo + n → a 0 = 1 → Monotone a → a 6 ≤ p / 2 →
      ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck_sound h (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  all_goals rfl

-- p = 101, a1 = 2, a2 in [2, 14], 20 certified tuples
theorem c0 : mainCheck2 101 2 2 13
    [0x38918908c28508500028908918c38518500006703400018e08e1870871850851950951890890000560000a709e08e0880990920a20af086,
    0x38918908c28508500028908918c3851850000270140001850850b219509518908919309318808800003600009708b0af0990860a20930a10920ad088,
    0x28608600038618600006705400018e08e1870871850851960961890890000360000a20850a70990af0a1091088,
    0x0b00930920880910a2,
    0x0af0890930910920a3,
    0x0af0890930920910a2,
    0x0b00930880910920a3,
    0x0af0930880920910a2,
    0x0af0930880910920a3,
    0x0af0890930920910a2,
    0x0af0930880910920a2,
    0x0af0930880910920a2,
    0x39019009728908900029009019738918900005602e00019b09b18c08c1880881a90a919109100007900009b09409508f08e0b00a30a208b08a,
    0x39019009728908900029009019738918900005202a0001880881a90a90841910911a50a518e08e00007900009b0940950b008a08b0a30a208f08e,
    0x0900930920a308d0a1,
    0x28b08b00038b18b00005602e00019b09b18c08c1890891aa0aa1910910000790000a60940890b00a20a108f08a,
    0x0a50a308808f0a10a4,
    0x08e0940ae0a708a093,
    0x08e0960ae0a608a093,
    0x0a309108e08a0a50a2] = some [] := by
  decide +kernel

-- p = 101, a1 = 2, a2 in [15, 50], 17 certified tuples
theorem c1 : mainCheck2 101 2 15 36
    [0x08f0900930a50890a1,
    0x09208f0900a408d0a1,
    0x0910a70900a408b0a3,
    0x0820910a50a30a10a4,
    0x18a08a08900005600008f0870a50a20aa08a09208e090091,
    0x0a508808f0a30a10a4,
    0x09208f0a20a9089091,
    0x08f09008e0a5089091,
    0x0820910a50a30a10a2,
    0x0a508808f0a10a30a2,
    0x0a508808f0a10a30a2,
    0x1a40a419309318c08c18808818608619a09a00005e0000ad08809009308f08e0b3098082,
    0x0a508a08f0a10a30a2,
    0x28c08c18b38318300038c18c08b28308300005001b00018e08e18608618508519909918c08c00005600008e0ad08f0880a60950900b3082,
    0x0ac0950820a60a40a3090,
    0x0a508808f0a10a30a2,
    0x0820910a50a10a30a2] = some [] := by
  decide +kernel

-- p = 101, a1 = 3, a2 in [3, 15], 72 certified tuples
theorem c2 : mainCheck2 101 3 3 13
    [0x19709718708719509518e08e18508518a08a00006c0000940a70a309a09209e0870af086,
    0x09a0920a20af0970ae086,
    0x0af08a0940a00aa08e085099,
    0x0af0a108608509408909e0aa08808e0a3099,
    0x19709718a08a1850851ae0ae19309300003c00009809008b0af09709c0860a30920ad087,
    0x19709718e08e18b08b18a08a18508508200003c0000850af09e0a70880900a309b,
    0x18a08a00003c0000a409208609f0a80880910a309b,
    0x0930920870900a309a,
    0x18a08a00003c0000850af09e0a70870910a309b,
    0x0930880920900a309a,
    0x18a08a00003c0000a409208509e0a90870900a309b,
    0x0930870910920a309a,
    0x0930870920900a309b,
    0x0930870910920a309a,
    0x0930920870900a309b,
    0x09c0af0970ad0a2092086,
    0x0a60001a600006a05300019609619009018808818508518908900003c0000920880850a20930a509e0a908609b,
    0x09309208f0a209b086,
    0x1ab0ab00007c00008e08b0870af0a309208609a,
    0x09309208708e0a209b,
    0x0920a60ad0a909a086,
    0x09309208e0a209b086,
    0x0a30af0870a908e0a208609a,
    0x09308709208f0a209b,
    0x09308f0920a209a086,
    0x09309208708e0a209b,
    0x0af0a40ae0a809b086,
    0x0a20ae0af0a709a086,
    0x0980920a00970ac086,
    0x09309208f0a309a086,
    0x0920a20870af08f085099,
    0x09408709208f0a3099,
    0x09309208708e0a2099,
    0x0860870a30af08b0970a208e099,
    0x0900a10a90af099086,
    0x0930870900920a2099,
    0x09208a09308f0a2099,
    0x19f09f00005c0000b00860a60ae08d0930a309b,
    0x0a10af0880a808f0a2086099,
    0x0920a00970ac099086,
    0x0b009708f0a2099086,
    0x0af0930900a3099086,
    0x18a08a00007c0000920850930a40ad08c0aa086099,
    0x09409208708f0a2099,
    0x0af08808709408e0a2099,
    0x0880a00920a708f0860a3099,
    0x0a008c0930af0aa08e08509b,
    0x09e0a30af0870a709108509b,
    0x19609600007c0000920860a10a90a208f088099,
    0x0b008d09909008609a0930a3,
    0x0a10af0880a808e0a2086099,
    0x09208909308f0a3099,
    0x08f0920a00a7099086,
    0x0b009608f0a3099086,
    0x0af08809909808609e0930a3,
    0x09208708509e0930a30af09b086,
    0x0910a209a0ad0ae086,
    0x0950910970920a1087,
    0x09809d0aa08609c09b,
    0x09108c0930a309b09c,
    0x0950900a40ad09a087,
    0x08c09709909809c09a,
    0x0a70840ad09d0a209508b09b,
    0x09709809d08d09a099,
    0x08c0930920a109a09c,
    0x1a20a200003f00009c0a309709a09508608b09d,
    0x0a609c0890a709708d0a8083098,
    0x09a08f09b0990920a009709809c087,
    0x08e0aa0920a308709c,
    0x09c09809a087099097,
    0x0930900ab09f087099,
    0x19609600005f0000980920970a309b08f08708d09c] = some [] := by
  decide +kernel

-- p = 101, a1 = 3, a2 in [16, 50], 17 certified tuples
theorem c3 : mainCheck2 101 3 16 35
    [0x09408c0a909508909f098,
    0x1b30b30000500000ab08c09d09b09509f098099,
    0x09109d0950a308c097,
    0x18808800007e00009708909d0950ad0910870a1,
    0x09709e09d08a09809a,
    0x0860ac09f09e091082099097,
    0x09b0ac08909208709c0900970a1,
    0x09e09a08709c099097,
    0x08709308f0a309a09c,
    0x09d09a09e09c08c097,
    0x09d09a08709e09c097,
    0x0870910900a1099097,
    0x09e0980af09908c097,
    0x0a609008d0860ad09908c0970960a808209b,
    0x08809308e0a20a0097095082,
    0x18f08f18e08e1a30a318708719809819709700007d00009a08e0900930860a20a409508809b099082,
    0x29e09e0ad39019000039e19e1ad29009000007d04100018f08f1920920871a10a119c09c19b09b00003d00009008e0930950a20a009e09c09d09b086] = some [] := by
  decide +kernel

-- p = 101, a1 = 4, a2 in [4, 19], 44 certified tuples
theorem c4 : mainCheck2 101 4 4 16
    [0x1970970ab00005600009809408e09708d0b00880ac084092,
    0x18d18500008d08500004e03900018e08e18708718c08c1850850ab00007600009609408b0ad0a508609a092,
    0x1ae0ae0ab0000360000a509409c08c0950ac08509a092,
    0x0a70a509f08609409a092,
    0x19709708a00003600009509408c0ad0a508609b0a3,
    0x1ae0ae08a00007600009509408b0ac0a508509a0a3,
    0x0b00870a90a509b0a209e094086,
    0x08f0af09508e08c09409a0a3,
    0x19709708a0000360000a50870940ad08b0a708509b0a3,
    0x0a70a609e08509409b092,
    0x0af09508e08c09409a092,
    0x09e09308f09a0980870af0920a6084,
    0x08f0850a00a1099094,
    0x0a50a109b09309208f0840a3,
    0x0980a009e094086092,
    0x1a70a70000700000a40a10920ab09409e0850a3,
    0x0980a0094092091087,
    0x08509609f098097094,
    0x08e0af0a609d087095094,
    0x08f0940850a009b093,
    0x0970890910a30a1094,
    0x0a109509e093086094,
    0x08909508e099093094,
    0x0920a108509309e095,
    0x0930a308d09e09009b,
    0x0910a009c088094093,
    0x09f0960910870a1094,
    0x09209f095091086093,
    0x08e0820920900a30b1095089093,
    0x09509109208709f09e,
    0x09008b09e08f09a093,
    0x09108e0a50b1087096,
    0x08a08f099094096092,
    0x0920ac0ad093085091,
    0x08508f09d095093091,
    0x18f08f00007b00009d0940a1097090085089093,
    0x097092094093085091,
    0x18e08e00007b0000920910960a009009d089093,
    0x095093085092094091,
    0x0a10980af088094093,
    0x09208f09d095085091,
    0x0920a6098097088094,
    0x0940910850a10a009009d08909f,
    0x0940930960a209f087] = some [] := by
  decide +kernel

-- p = 101, a1 = 4, a2 in [20, 50], 10 certified tuples
theorem c5 : mainCheck2 101 4 20 31
    [0x08f0a609009b094087,
    0x1970970a300003d00009a0880a109f0940920930910820a2,
    0x0940ab095091086093,
    0x0960a308b09c095093,
    0x0960a308b0a409c09e,
    0x08809909f09109e093,
    0x08609609408f09309708e09a,
    0x19a09a18d08d1a40a41880881a30a318608600005e0000ad09f09e0850a00900950b3082,
    0x38318319128c08c00028308309138c18c00004e0190001850850af18c08c19909919609618608600005600008f08e0850a60950900b30860b0082,
    0x0950a60a40a00b3090083] = some [] := by
  decide +kernel

-- p = 101, a1 = 5, a2 in [5, 21], 73 certified tuples
theorem c6 : mainCheck2 101 5 5 17
    [0x09808708e09b09a092,
    0x09b09709a0a208708f,
    0x0a809c09b099092085,
    0x09d0a909b09c091084,
    0x08f08e0a609f08c096,
    0x09008e0ae09f08c095,
    0x0990ae0a208f08c09f0850a5095,
    0x1a90a918908919709719609609300007700009e09509109009a08f08e0840870a6,
    0x08f08e0a609a091087,
    0x09e0ad09a089096091,
    0x09008e0ae08709f096,
    0x08f08e0a608709a091,
    0x09109e08e09d08c095,
    0x08f09c09b0a3096084,
    0x08509b08e0a309c0960a4084,
    0x08f08e09e09d095084,
    0x08e0a20a5098095085,
    0x09409a0a60a208e087,
    0x0a208e09b09008409809e095,
    0x09109809e0ae095085,
    0x09a0b309709c08c09308e,
    0x09508e0990a208508f,
    0x0a20a008f09d096085,
    0x0a60930ac09409c0b209608e085,
    0x09909609109c0a3084,
    0x09a09309809908f084,
    0x09409908509209808f,
    0x08709309209808f099,
    0x09a08909309809908f,
    0x0a109508e0a309c084,
    0x0840a409a09409808f,
    0x0ac0980950b009a09c08b090094099084,
    0x0920a009009908b094,
    0x09a09908b09409808f,
    0x09308e08609a09c099,
    0x09509208708f09c099,
    0x0940a408e0a309c084,
    0x08b09409809a09908f,
    0x08f0910840900a50a3,
    0x09508f0910a3084090,
    0x09b0840900910a409c,
    0x08409e0950a309c08e,
    0x08509109c0a109409a,
    0x0a60850a3091098090,
    0x08f08908e0a0095090,
    0x0840900980940a409c,
    0x09e0a008b09a09509108808f,
    0x09109d084090099094,
    0x0b209508e08b09409108f,
    0x09809e08e09108f0a0094099084,
    0x09e09309108808f0a00a9084,
    0x08f0a009009908b094,
    0x0910890980830a00a908f084090,
    0x0920af0930850a509c,
    0x09b09208e09c08209a0a5,
    0x09309209a0840a509c,
    0x0930ad0910860a409c,
    0x09e09f08d0940a409c,
    0x0930900a60860a409c,
    0x0b20930900910a40840a50a3,
    0x09b0ae09a08c0930a5,
    0x0900980940860a40a3,
    0x0900a70a408609c091,
    0x0960870a30a409109c,
    0x0910b009409208c096090,
    0x08509809a0990a3094,
    0x0a708908408209e08e0930a509109d095090,
    0x0990a209009a0a4086,
    0x0900a10890930a509c,
    0x0820ad08f099091088092090,
    0x0aa08b08309209f0950a30a408e,
    0x1860860000700000a709109e08e0a209508b090,
    0x08709909b09609109c] = some [] := by
  decide +kernel

-- p = 101, a1 = 5, a2 in [22, 50], 9 certified tuples
theorem c7 : mainCheck2 101 5 22 29
    [0x0a409809e09b08b095,
    0x09f0910b30a008b095,
    0x0820a20910a10a909208409b,
    0x09109809509e0a70900a2084,
    0x0820a209109d0a9092084090,
    0x0920910b308b095090,
    0x0b00990930a208509009208e,
    0x0820a30a608e09b090,
    0x08f0ad0a009a093091084] = some [] := by
  decide +kernel

-- p = 101, a1 = 6, a2 in [6, 25], 81 certified tuples
theorem c8 : mainCheck2 101 6 6 20
    [0x0a708c09609d0af09409b083,
    0x09508f09908d09809b09709f092,
    0x0940880a309609509e,
    0x18e08e0a400005700008f08209d09b0960940920850a0,
    0x0840980af09d09a08c0a1094,
    0x08a0920a009509e094,
    0x08f0a909a0a20a0084,
    0x09609b0b309c0a408d08f,
    0x09009508e0a5096085,
    0x09009508e0a5096085,
    0x09408e0a90a308c097,
    0x09b0aa08a0b0092085097,
    0x0a20950850a60b008c097,
    0x08a09709c09b096091,
    0x19409400007d00009508f0b00970b109e0a4084,
    0x09208f08e0b008709f,
    0x09a0a10980850a6095,
    0x09309708f08609508e,
    0x09009808f097085095,
    0x0900970ab08e0a5094092084,
    0x09908e0ac09409a089091,
    0x09409508f09a0970a5096091089,
    0x09108808408f08c0a709409708d,
    0x09209109e09c0a309508e0a5084,
    0x09c08e0a508f08909409a091,
    0x1aa0000aa00004203c0001890891950951900901850851ac0ac00007b00009e09708408d0960aa09208e08c0a6,
    0x38418418500028408408500007c0420001a90a919109119009018e08e09319b09b00003b00009208e09e09409509a090087084,
    0x09b0ac09f091096087,
    0x09208e09d09a09108409509e,
    0x09809c08909a0a3096,
    0x09208e09d08709f09e,
    0x0a009c0b209e09f087,
    0x09409509b091096084,
    0x08e09409a09108d096,
    0x09509709c096091084,
    0x0a608d08709f09509608f0b0083,
    0x0850840af09b09a0970a609608c091,
    0x08e09b0930b109e086,
    0x09b08509809f09208f,
    0x08e0a609d08d0950a0,
    0x09a0970a408809308d09808f08e,
    0x0990a80930850a5095,
    0x0a009a09308409e095,
    0x0940a709a09308c09e,
    0x09f0a00910870a6094,
    0x08f09808e09f095086,
    0x0a508e08509809609e0940860af082,
    0x18d08d0a700006a0000a10900a00a80940840950a5,
    0x0970b309a09309508408e0a5,
    0x0a80b109709e0a0093095086,
    0x08e08908409c09309e0a709708d,
    0x08e09b08809009f09d,
    0x0a509508609408e0af08308f,
    0x08509909b09009f09d,
    0x1ae0ae00006e00009708709f0ad09a0880910a109e,
    0x08409808e09b099091,
    0x0a109808f097095085,
    0x09009808f097095085,
    0x09d0ae0850b00a0084095094,
    0x0910ae09608c0a6094,
    0x0af0a608509d0a508409509e,
    0x09a09b0910870a6094,
    0x09d0a909609108c0a6,
    0x09609a09108c0a609e,
    0x09d09109f0960870a6094,
    0x08f08e08409a0a309e,
    0x09808e08a09f093095,
    0x0a50ac09a0a1095085,
    0x0910960a00b109d087,
    0x0af0930980880a409e09d,
    0x08f0a008e097095084,
    0x09109508c08e094096,
    0x08e09409609c0a3084,
    0x08e09409c0a3096084,
    0x08e0aa09c0a3096084,
    0x1a50a500007d0000a909a0a809b0950a20a4084,
    0x09c08e097093095084,
    0x08f09808e097095086,
    0x08f0a50a609e0a0084,
    0x09808e09b093095084,
    0x08709d0a60a209e0a0] = some [] := by
  decide +kernel

-- p = 101, a1 = 6, a2 in [26, 50], 16 certified tuples
theorem c9 : mainCheck2 101 6 26 25
    [0x0a708f08909109c09709308e,
    0x09909f0870940960af0a1095085,
    0x08f09508d0960a00b0090094087,
    0x0890940ae0930a5097095085,
    0x09b0a108f097095085,
    0x08608509709409509308c09608e,
    0x1a40a419a09a19609618508518c08c18608608400005e00008d0a608c08e0960ae082098,
    0x38318318b00028308308b00005001b00019909918e08e18608618508508418c08c00005600008e08d0950a60960b10860b0082,
    0x08b00018b00004b02800018e08e18c08c18608618508519909900006e0000a608d0a009f0a70880a8083098,
    0x0970a80a3095096085,
    0x0850af09509009708709608f,
    0x09c084085098096097091,
    0x09c0890a309e08f09d,
    0x0960a809709f09b09e0b3084,
    0x0a50a609e09609709f0b2085,
    0x0a60940aa09c09608e0b2086085] = some [] := by
  decide +kernel

-- p = 101, a1 in [7, 7], 69 certified tuples
theorem c10 : mainCheck 101 7 1
    [0x0990a909d0920a3083,
    0x09309409b097089090,
    0x09209c097096090084,
    0x0990910af0a908508b092,
    0x0930890910920a309a,
    0x09c0a10930aa09a092097083,
    0x0820af08909e0b109a0a109c08b,
    0x0910a10a70920a309c084,
    0x0a30860b20a00b009409b090089,
    0x09209509b089097090,
    0x09309409b097089090,
    0x0940910a10a708b08409c,
    0x09a0af0890b10900a008d09c,
    0x0930900af0a109b09209108409c,
    0x0b209309d09409b08b09c,
    0x0830950910a2099094,
    0x09508f0850930a2099,
    0x0a209b0a108309a094,
    0x09309809a0aa08f084,
    0x09208f0940a8093083,
    0x0920980930b209d083,
    0x18708700007000009208b0820ad09609908d093,
    0x0950920a40a8088090,
    0x0950a50a30a109e09c085,
    0x0950920a4096088090,
    0x08e0940a708609a093,
    0x09708e0a909a093083,
    0x09c0a80840880a909308308f,
    0x0910a90a008c0a1094,
    0x0920a008b099094090,
    0x09509d0a809a093083,
    0x08f0a109b09a093086,
    0x09c0a80a908309a093,
    0x0860a109609e09209b,
    0x08309a09609209b08f,
    0x09609f0aa09208d099,
    0x1a00a00b000003d00009108e0aa09c0940920af083,
    0x0950930af08a0850a409208f094,
    0x0980a309d094093083,
    0x0a80940920840a109c093,
    0x09709d09308309a094,
    0x0900a80840a309a0a1,
    0x09209708509509009b,
    0x09209709b08b095090,
    0x09c08509109d0990970900830a3093,
    0x0860850af0930830a6091094,
    0x08f09c0960850930910940a2,
    0x0a40a308409c09309a08e08c0af08b,
    0x09609008e0a009709d084093,
    0x0910a109409a084099,
    0x18308300007a0000af08509509609409009f092,
    0x0a40850960910a1099,
    0x0a70920a409608b09b0880a1090,
    0x08d09a0830930aa09109c0a3084,
    0x0a20aa09409b09109908c0a1,
    0x0960a109d08309a099,
    0x0a20a409609108c0a1,
    0x09109209308309a099,
    0x18208200007800009509108c0920930aa09a084094,
    0x09109209308d09a094,
    0x09208708f09b099094,
    0x09208f08509b099094,
    0x08e09b0a008d099093,
    0x09b0930a708b099092,
    0x0960a60ae0930aa084,
    0x19609600007f0000ad08e0990aa0a0095093086,
    0x09a09208308208f08a0990b009308d,
    0x1890890870000580000af0a30a2095090093099,
    0x09709f09a093099084] = some [] := by
  decide +kernel

-- p = 101, a1 in [8, 8], 48 certified tuples
theorem c11 : mainCheck 101 8 1
    [0x0a709109508409e0880a6092097,
    0x0910840a909e08909d097,
    0x0a70920910850980b0090096089,
    0x0a80830840920b0085096097,
    0x08f09d0a40900aa084,
    0x09d0920a3083096090,
    0x0940a708a0a509d097,
    0x3aa1aa38f18f0a00002aa0aa28f08f1a000004f01900018e08e1a70a709318208219209218f08f00005700008f0ae09208e0b00900aa085083,
    0x0840ad09008f09f08e09d098083,
    0x08f0a40aa084096090,
    0x0960b00a80980aa089083,
    0x1a80a818e08e1930931820821a40a418f08f00006f0000aa08f0a0092098097091090096085083,
    0x1aa0aa00007000009a0a70a109d09c098089097,
    0x0a609c0b00ab098083,
    0x09b0910a40a308c09e,
    0x08409209509709409a,
    0x0930a309e09b090083,
    0x09809209608a0a5097,
    0x0900960a508609a097,
    0x09709309a0920960890a5,
    0x09a08b0910a309d097,
    0x08409209509709409a,
    0x0860990a30900a5097,
    0x08609109c0a109409a,
    0x08f0900890a509409a0b108a,
    0x08b0950a40a109409a,
    0x0900980a709509a0890a5097,
    0x08409209509409a097,
    0x19900009900006605300018f08f1890891870871830831840840000380000b20a30990a109e08909409a0a4,
    0x0a909709e09d090083,
    0x0910a009508f092085,
    0x084090094099096092,
    0x09209309f099096085,
    0x08408200018418200007101c00018f08f18b08b1880881820820ac00006c0000880af0a5091084092090,
    0x1a30a309400005d00008c08b09e0a20920900a009a,
    0x0a609008508308c0910960ab08209e,
    0x09609709109809e084,
    0x0900970890a3096098,
    0x18c08c00005e0000a908308b0a30a50b0082098,
    0x08f0b10aa08608209e0a4,
    0x09d0860940a6098090,
    0x09e0a60890a409d090,
    0x09009709108609608e,
    0x19c09c00005e0000a608508308c0910960b1082098,
    0x0980a90960b10b0083,
    0x0a60a3097098090083,
    0x09d09f0ad0b3098083,
    0x0a90a408b09e09d090] = some [] := by
  decide +kernel

-- p = 101, a1 in [9, 9], 23 certified tuples
theorem c12 : mainCheck 101 9 1
    [0x09708508409908f09508e,
    0x0960a80930a308408e,
    0x19309309100004f0000a008809e08d0930a409409b09f0a1,
    0x09208208e0870a30ac0850a5095,
    0x0a90830ae0a10840a0094,
    0x0950910a20aa08508a0a5094,
    0x09109308709809008f,
    0x0a309509208f0a20a008e,
    0x09809909509408508f,
    0x08509f09209808f094,
    0x08e08a09b0a108f0aa083098,
    0x08f087094095091098,
    0x08f09409008909b097,
    0x09d09009408408f08e083098099,
    0x09809009d08e09b097084099,
    0x0a20a608e08409a094,
    0x09c0930a30a1084090,
    0x08f0a008e09b095084,
    0x09a0830930a5092097,
    0x0960830910a6092097,
    0x1a50a500007d00009a0930950ab0990900a20a4084,
    0x08309d0a609e0a20a0,
    0x08e0b209a09009908f0a0084] = some [] := by
  decide +kernel

-- p = 101, a1 in [10, 10], 32 certified tuples
theorem c13 : mainCheck 101 10 1
    [0x0860a20a909809d0a4096089,
    0x09108c0850a908e0830a3098093,
    0x09809608c0a40900a9089093,
    0x08e0860a609009f09e,
    0x0ab09f08e085096098093,
    0x0a60960930a70a809e083,
    0x0950870840a30930b208f08b09d,
    0x09e08308e09d0ac09308409c,
    0x09109f0a209709208e,
    0x09d08309308709908e08f09209f,
    0x18c08c00004000008f08e08b0ad09f09008d0a2,
    0x18a08a0000780000910820a50940b209e08409c,
    0x0920a108409c09309e,
    0x09808b0a30b209308609409d,
    0x0890960860930b209108b08e,
    0x0850a20a409109508e,
    0x09309708f09d086095,
    0x0900a20a409a086095,
    0x0850a209909609308f09408e,
    0x0970950a309109408608b08e,
    0x09e09709108609508e,
    0x0920990a40a90850820a1,
    0x08508f097090098095,
    0x0830960930a60a8097090082098,
    0x0960b30890ab08e09008209e,
    0x08e08d0830a60930ab082098,
    0x19c09c00005e0000830a608f08e0930b1082098,
    0x0950a609c0b10b0083,
    0x0a60970930a8098083,
    0x0a608e0930a8098083,
    0x0a608e0930ab09e083,
    0x08f08e0b30900820ad083098] = some [] := by
  decide +kernel

-- p = 101, a1 in [11, 11], 31 certified tuples
theorem c14 : mainCheck 101 11 1
    [0x09009e0b20a909a083,
    0x0900980aa0940830a4,
    0x09a09508f09d0a40ad0940a1087,
    0x0860970910a108f09c,
    0x09709808608f09c09a,
    0x0950860b109408709609a,
    0x08409708f09c09509a,
    0x09c0950a4083092091,
    0x1a70a70000760000ac09e09308909f0b208c0a5095,
    0x18908900007600009e09b0ad08d09209a0a5095,
    0x0930920ac09a09e08d0a40a3,
    0x0a009a09308409e095,
    0x09709f09408d0a4095,
    0x0980930ad0830a40a3,
    0x0930a709a08409e095,
    0x09b0a709a09308c09e,
    0x0900980860940a4095,
    0x09808d08e09b09e09c,
    0x09a0920a809f0a9089083,
    0x0930b108608209009a0a4,
    0x0920830ad09508709e091,
    0x1af0af0000600000a80a20930a309a0910900a4,
    0x08609c09109e096090,
    0x08e09308909f0b2091087,
    0x0970900960930a409109b,
    0x0a609008508308c0910960a808209b,
    0x0a709608c0a408f0b0090083,
    0x08f0ad0a009a093091084,
    0x08f0960a409d09b084,
    0x0820b20a009609b093095084091,
    0x09d0980840b2095096094086] = some [] := by
  decide +kernel

-- p = 101, a1 in [12, 12], 56 certified tuples
theorem c15 : mainCheck 101 12 1
    [0x0980a909208f0ae0b1086082,
    0x0a109a0930a50ae086082,
    0x09208709409809308f,
    0x09209408409809308f,
    0x09409c09a08409808f,
    0x09808e0ae09e08609a,
    0x0850a00b309808f08e082093,
    0x09409c09a08409808f,
    0x09709c09a08409808f,
    0x09c0980930870a508f,
    0x09009709a0a908f087,
    0x09508e0ac0a008708f,
    0x18508500007000009a09109509c0b20a00a4083094,
    0x1a20a20b000003f00008e0a409409c09808f0b2083,
    0x09b08309d090099094,
    0x09108309d090099094,
    0x08e09b0b20a408808f,
    0x19009009b00003700008b08209109c09308e09408f,
    0x09109c09909408808f,
    0x09109009308809d094,
    0x09f0850960910a1099,
    0x0970960ab0a1094087,
    0x0940960950ab08c0870a1,
    0x09d08e0ab0a909508309a0a00870a1094,
    0x0ab0a409d0a00a608409a094,
    0x09d0940a409108f0ad0870a1,
    0x09a09509d0a90a10870ad083094,
    0x09d0a409609108c0a1,
    0x0a109f09d0a00a608309a099,
    0x0ab0a409d0a50a608809a094,
    0x09b08309d099094090,
    0x0940960a308309d090,
    0x08209409d0930900a1,
    0x08f0a808709e0a30a1,
    0x09509208708f0a0099,
    0x09509309109d094087,
    0x09509008e09709a09808f084,
    0x0ae08b0a509f0a40a20950a009108408f,
    0x09a0990900a008f084,
    0x08b09609509208e0a509108708f,
    0x09708f0950a20a0084,
    0x08208f0a0099094090,
    0x09a08309309809408f,
    0x09409c08609109808f,
    0x08e0ac0a10aa09c084,
    0x09008309309809408f,
    0x08e0940960a309c084,
    0x0990960a60a20a4084,
    0x08309d0a609e0a20a0,
    0x08608e0940a409c09a,
    0x0900a90980ad093084,
    0x09009809408309d093,
    0x0aa0830a809b09c08e0a00a10a3085,
    0x19c09c00005e0000a908508308c0940930ae082098,
    0x0950a60960b30b1083,
    0x0a908f094098090083] = some [] := by
  decide +kernel

-- p = 101, a1 in [13, 13], 25 certified tuples
theorem c16 : mainCheck 101 13 1
    [0x0a108f09309d09108e0b2082,
    0x09e0940920a909108e097082,
    0x09409208e0b20a40a008f09a082,
    0x0ac0a209309108f0ae082,
    0x0a109309a0b20a50ae082,
    0x0910a20920b109f08f09a082,
    0x09608909308e0a60aa09209108d,
    0x08f09509409108e082,
    0x08f09509809f08308e,
    0x09a09609e09208e0b2082,
    0x0920960a509709a086,
    0x09809608a0a509709a,
    0x1b10b108a00006a0000a109b0960830aa08b09509f0b208208e093,
    0x0970a00950910ad08209308608f,
    0x0aa0870a60a50a209f09e096082,
    0x18b08b08300006a00009108408808f08a0ad08209209f,
    0x08309309b09009f092,
    0x1ae0ae00006e00009208709f0ad09a0830910a109e,
    0x08f08a09a092093091,
    0x09509008709a09708f,
    0x09d0a409608c0910a6,
    0x09109209e08a09309a,
    0x09309208e08709b09e,
    0x09608f08e08709e09b,
    0x08f0ae08e09b0ad09a0820a2] = some [] := by
  decide +kernel

-- p = 101, a1 in [14, 14], 52 certified tuples
theorem c17 : mainCheck 101 14 1
    [0x1b10b118a08a18308318508518908908800006c00009d0910820940b20850a5095,
    0x0920a80930850a5095,
    0x0940ab08c0930a509c,
    0x1b10b118d08d18908918408418a08a00006c0000a10a40910a50950930940ab082,
    0x0920a80930850a509c,
    0x1a70a700005c00009d0940930820980ab0850a5095,
    0x1a70a700005c00009108209e0940ab08c0a5095,
    0x1b10b118a08a1a90a918408419009018d08d00003c00009d0940930820980a50850a308e0ab086,
    0x0920a808c0930a509c,
    0x1ad0000ad00006b01a00019209218208218508518308318a08a0000740000ad08209d09409a0a009108b09e095,
    0x29309308400039319318400007b02a00019109118a08a18508518308308818908900005400009e09d09109708e09408c0b2083,
    0x0900820a00910a3094,
    0x0a408e09d0b20940a509a082,
    0x0a50830940ab09108c09d095,
    0x0a009a09308409e095,
    0x0940a709a08c09309e,
    0x0990a10930840a50a3,
    0x0a70930820ad09a09e0860a409c,
    0x0a40940a50ae09e0a10980820a3,
    0x09409509208e08209a0a5,
    0x0a409d0970940a10920820b20910840a509c,
    0x0940a709a08c0930a5,
    0x0920ac08b0940a109e08d0a409c,
    0x0930ab09e09408409d095,
    0x09308e09e0b109408d0a4,
    0x18a08a00007c00009e0a509408b0ab09108209c,
    0x0a009a09308b09e095,
    0x0a409a09308409e095,
    0x09108e09409e0930a4086,
    0x0a009a08409309e09c,
    0x28308308428208200038318318438218200007b02a00019209218d08d18408418a08a1890890000540000840b109209408e0830a409e093,
    0x0a40a109308b09e095,
    0x0940a709a08c0930a5,
    0x0940a709a09308c09e,
    0x0940b309909a08309d095,
    0x0940a70840b30a108309d095,
    0x0940a709a09308c09e,
    0x0940920a00a30a108c09e,
    0x28308308428208200038318318438218200003b0120001840840a918908918a08a19709718608600002c00008409e0940910a409709308e0b2086,
    0x0940a709a08c09309e,
    0x0900910a709c099082,
    0x09308209a09709108e,
    0x09809009c0a40a0083,
    0x08309309b09009f092,
    0x09908209a0a509508e,
    0x09a09308f0a4095082,
    0x09908209509309708e,
    0x09809d0a308d0a409c,
    0x0940910830a409508e,
    0x0a60990a70ae098082,
    0x0a60990b00b30b1082,
    0x0a609c0a40ab098083] = some [] := by
  decide +kernel

-- p = 101, a1 in [15, 16], 72 certified tuples
theorem c18 : mainCheck 101 15 2
    [0x38918900028908900002c0160001a00a018608619409418b08b0b300003f00009609108e09a09709208f0af082,
    0x09609409e09208e0b2082,
    0x09b09509909708e0af082,
    0x1a20a20b300001f00009108e09709408f0ae0990a9082,
    0x1a00a00b300001f00009008e0a80a009d0ab098096093082,
    0x1a00a00b000001f00008e09f09b09708f0af083,
    0x09809208f09b0a509d08e0b2083,
    0x1a20a21a00a019409418f08f1880881b00b000005f00008f08e09f0a509d09b0af083082,
    0x09209709a086098095,
    0x0930920b2098095086,
    0x0980a208a0a4097094,
    0x0940920a80a5095086,
    0x0980840a309309d094,
    0x09408b0840910ab0820a109c0a5,
    0x0ad09109d0820a1095093,
    0x18c18900008c0890000680150001920921860861830831820820aa0000740000ae08609509809008f097094,
    0x09408b00019418b00007101e00019209219009018408418d08d08a00006e0000a10940840ab098082095093,
    0x18d08d08a0000760000a109408b0ab09f08209c0a5,
    0x09808b09b0ab09509e0a1082,
    0x0af09b0920840a109c093,
    0x18d08d08a0000560000a10940900990a808309d08e093,
    0x1b10b108a0000360000a109408b0a80990860950a5,
    0x09309109508309409d,
    0x0a008f08b08e0900b109a0890af082,
    0x09809009908b095094,
    0x09c0b10a709009a0a0093095082,
    0x18a08a08900005600009708709a0af09308209e0a1,
    0x09209c0a70a40820a1,
    0x0920a108509c09e093,
    0x09109c0a408309e093,
    0x09108d09d09009a095,
    0x09709308309d09a094,
    0x09609d08909009b097,
    0x09608309d09009b097,
    0x0920840900970a109c,
    0x0a50a409b09e0930890ab082,
    0x0990a409009e0a0093095082,
    0x0950a509e0a009d08e090,
    0x0a40830b108e09e08909d090,
    0x0920a708308b0ae0a1085095,
    0x09109808209e095090,
    0x0960900890a50a1097,
    0x09609e08209a0a1097,
    0x09b0a6099097085095,
    0x09d0a909409b090082,
    0x09c09509108f0a10ae0a709d09009a0a4082,
    0x09309109809c09a082,
    0x09209c0910960ae0820860a4,
    0x0990920a60a20a4082,
    0x19209200007f00009108e0900ae0a409d093082,
    0x08f0a10ae09e0a4082,
    0x09909109009a0a4093095086082,
    0x0a10950930a40a009a090086,
    0x08309d0a60a209e0a4,
    0x08209909c0ab09f088097093,
    0x08f0820900a309709309d0a6088,
    0x09209308e0ac0af082,
    0x0a90820830a00a209c09f,
    0x28c08c28208200038c18c38218200006602c00019b09b1880881860861b00b019409400004f00009b09d08f08e0a909c09f083082,
    0x0950900a90a7093086,
    0x09a09609c0a509708e082,
    0x08e09c0950a50a8082,
    0x09b0a509809f0b2085,
    0x1a90a908300006a0000880ab09309508209209f,
    0x09409808309309f099,
    0x0820970b309809208509508f,
    0x09709109e0ad093086,
    0x08e0860970950960910850b3084,
    0x09009709108609608e,
    0x08e0a60930ae098082,
    0x0a60960b10b00b3082,
    0x0940a60930a8098083] = some [] := by
  decide +kernel

-- p = 101, a1 in [17, 18], 54 certified tuples
theorem c19 : mainCheck 101 17 2
    [0x1980980890000560000920870af0a309508e082099091,
    0x09808e0af0b10a109e0b2095097082,
    0x09509409d09108508e,
    0x0a609809709508f082,
    0x08f08e083095094091,
    0x09009c0b009608209908f,
    0x0930910890a90a009e09009d088,
    0x09d08f0990a609a0a0086,
    0x19809808900006c0000970870950af08e0820990a1,
    0x09a09509208e0930820aa0870990a1,
    0x09d0820aa0a0087099091,
    0x18a08a0ae00004c0000970870b309509308209e0a1,
    0x19809819209218a08a18708718208218908900006c00009208709f0ad09a0830a1099091,
    0x18d18500008d08500006800d00019509518a08a18708718208208900006c0000870ad09209a083099091,
    0x0970830aa08e09a087099091,
    0x09208e0930a1090082,
    0x1a90a918a08a1850851830830000760000ad09b08f09109908209009f092,
    0x09209308e0a1090085,
    0x18b08b08300006e0000880ab09309508209d09f,
    0x08309309b09009f09d,
    0x0ad0ab08208f09909108809d09f,
    0x18b08b0ac0000560000880b10930950820a8087090,
    0x0820ab09309609508809d090,
    0x1a90a918b08b1850851840841830830000760000880af08f09f0920900910a4082,
    0x0930ab08d0920aa0a4091088,
    0x1a90a90ac0000560000a20960880840b30ab09208f099091087090,
    0x08f0890b10a409c08809d090,
    0x08209909b09009f09d,
    0x18308300006e0000a409b0aa09508209009f092,
    0x18308300005e0000aa09b08f09109908209009f092,
    0x08309309b09009f09d,
    0x1a90a918d08d18308318b08b18508500003e0000ad0910a608f09909508209009f0a8087,
    0x1ae0ae0000680000aa09209608e09f09a0830910a109e,
    0x09f0820960910a1099,
    0x09f0820960910a1099,
    0x09f0820960910a109e,
    0x19509518a08a18908918208219809818708700006800009208709f0ad09a0830940a30a1091,
    0x18c08c18a08a1890891850851840840860000380000950920960ad0a40830910a109e,
    0x09f0820960910a109e,
    0x08f09c084097093090,
    0x1a30a300007f0000910ac0a209509b09008e082,
    0x09408509f0910a6092,
    0x08f0ad0840990a7097093083,
    0x09508f08d0aa09309d084,
    0x09e08309b09109609c,
    0x08209909b09109609c,
    0x0990960a60a20a4082,
    0x0830a10a60a209e0a4,
    0x1970970a300003f00009a0ac09109b0960900820a4,
    0x08e09b0830a00a3090,
    0x0940a40a308b09c08e,
    0x08e0930b10b309b082,
    0x0a60960b10b00b3082,
    0x09d0ad0a909b090083] = some [] := by
  decide +kernel

-- p = 101, a1 in [19, 21], 46 certified tuples
theorem c20 : mainCheck 101 19 3
    [0x28c08c28308300038c18c38318300006703400019209218c08c1880881890891820820000560000870aa08a09d09408e09a0a1091,
    0x0990910a109d08a09809a,
    0x09008709409e099091,
    0x09d09f09208a0970a0,
    0x09608f0ad098095082,
    0x0a609609509809008f0ad082,
    0x0910900820a209809a,
    0x09909f09e093084091,
    0x09208209509d09f0a0,
    0x09008709409a0990a6,
    0x08209809009a0950a2,
    0x09208309909309809a,
    0x1b20b20000740000a209a0920980aa08c0a109e,
    0x09208f09d08a08e09a,
    0x0a20a409609108c0a6,
    0x09109209e08a09809a,
    0x09f09b0870910a6094,
    0x09109208a08e09a094,
    0x09d0a909609108c0a1,
    0x18908900007c0000950ad09709109a084099,
    0x09d0a409608c0910a1,
    0x0930830910a609a099,
    0x09d0a909608c0910a1,
    0x09f0a008c0910a609e,
    0x28c08c08828508500038c18c1883851850000630320001830830ac18208218908919309318c08c00005400009b09d09209409309a0ab0910a108c,
    0x0a308a09d09309109a0a608c,
    0x29109108800039119118800007305a00018e08e18c08c18908918308308618508500002c0000aa08309509409d0960a408e0a108c,
    0x09d0a409608c0910a1,
    0x19200009200006a05300018e08e18c08c18808818508518208200003c0000a409c09509d08c0920ad08309a09e,
    0x09609a08c0910a609e,
    0x0a60990b00ab09b082,
    0x08f08209708e0a50b309d095091087,
    0x0a609c0ad0ab09e082,
    0x08f0a609009b094087,
    0x0930ad0a40a008f096082,
    0x08f0a609b090094087,
    0x08e0930b10b309b082,
    0x0a60960b10b30b0082,
    0x0a609308b0b008f09408309009b,
    0x0830b30930900a80a608209e,
    0x19a09a0000700000940860830ab0960a608209b,
    0x0950900830a609608f0ad09e082,
    0x0930b209009708709608f,
    0x0870910930a908e09b09e089,
    0x0960a008809d09b09e,
    0x09708f0a4093095082] = some [] := by
  decide +kernel

-- p = 101, a1 in [22, 28], 64 certified tuples
theorem c21 : mainCheck 101 22 7
    [0x0a90950a509009b08f0b0082,
    0x08f0b00a709b095082,
    0x09709a08f0a0095082,
    0x08f0a909e0a20a0084,
    0x0950900a209e0a0084,
    0x1b00000b000007f04100019d09d19c09c19209219109119609600003f00009109b09d0a809e090093095084,
    0x0830820a008e097093095,
    0x0a009308209b097095,
    0x1b00910000b019100007f04100019709719609618f08f18e08e0a300003f00009a0ac09509b0920900820a2,
    0x0a50960a409d09b084,
    0x0820ab0900920880a609709b,
    0x0a60a008e09e090082,
    0x0930840920a008e09b,
    0x0a80a70a108809d08e090,
    0x0a70870890b108e08809d090,
    0x0960a309c09509e084,
    0x09608b08e09e09d09b,
    0x0830ae0940a009308e097095082,
    0x0a80a609409b090082,
    0x0890940ae0930a5097095082,
    0x0a90900970820950a008e,
    0x0900830960a509c097,
    0x0a60990a70ae09b082,
    0x0830930a009009b097,
    0x0890960930a5097092,
    0x0a90960b10b30b0082,
    0x0a608b0a009409b090,
    0x19c09c0000700000a20a70930a60830ae08209e,
    0x0a90a008908e09b090,
    0x08f08209e09b094090,
    0x0900a20ac0ad09f09a093091084,
    0x09109008f09f0920a60840a4,
    0x09d0920a60a20a4082,
    0x0990920a60a20a4082,
    0x0990920a60a20a4084,
    0x1a50a500003f00009a0930950af0990900a20a4084,
    0x1a30a318e08e19b09b19c09c19209219109108500003f0000930910a60ab09d0900a20a4084,
    0x19809819709719209218f08f18e08e1a30a300003f00009a0930950ab0990900a40a2082,
    0x0a008e097093095082,
    0x0990ae0a209a0a0086,
    0x09308f0b009b095082,
    0x08e0970ad09e0930950a4086,
    0x09808e09b093095086,
    0x08309d0a60a209e0a4,
    0x08309d0a609e0a20a0,
    0x0ac0950a209709a093091084,
    0x0830a10a609e0a20a0,
    0x0950900a209a0a0084,
    0x0830a10a60a209e0a0,
    0x29509500039519500007f0610001a10a119c09c19b09b19109108519209200001f0000a00910a709c0a609d093084,
    0x29e09e0ad39019000039e19e1ad29009000007f06100019c09c19709718f08f1a10a119209200001f00009b09809a09008e0a20820a0095093,
    0x0ac0a709509409a0820a2,
    0x09509108f0a709909009a0820a4,
    0x0b00a709109009a0840a2,
    0x18e08e0a500001f00009a09b0920a90930910840a4,
    0x18e08e0a300001f00009a0ab09409d0950930840a4,
    0x18e08e0a300001f00009b09a08f08d0b208a0820af09d0900880a2,
    0x09008a09809409a099,
    0x08f09408b0960a409d,
    0x0a60910930ae09b082,
    0x0a60990b10b30b0082,
    0x19a09a0000700000940880860b30900a608209b,
    0x09d0970830920a0091,
    0x09808709509409a099] = some [] := by
  decide +kernel

-- p = 101, a1 in [29, 50], 0 certified tuples
theorem c22 : mainCheck 101 29 22
    [] = some [] := by
  decide +kernel

-- p = 107, a1 = 1, a2 in [1, 9], 0 certified tuples
theorem c23 : mainCheck2 107 1 1 9
    [] = some [] := by
  decide +kernel

-- p = 107, a1 = 1, a2 in [10, 53], 0 certified tuples
theorem c24 : mainCheck2 107 1 10 44
    [] = some [] := by
  decide +kernel

-- p = 107, a1 = 2, a2 in [2, 10], 22 certified tuples
theorem c25 : mainCheck2 107 2 2 9
    [0x38918908d28508500028908918d38518500006703400018f08f18708718508519709718a08a0000560000aa0880a409308f0a209809e0b1086,
    0x38918908d28508500028908918d3851850000270140001850850b519709718a08a19409418808800003600009808c0b109a0860a40940a30930af088,
    0x39319308d00029309318d00006705400018f08f18708718508519709718a08a0000360000a00ac08808f0a40b209a086,
    0x0b10940930890920a4,
    0x0b20940890920930a5,
    0x0b10940930890920a4,
    0x0b10940880920930a5,
    0x0b10940930880920a4,
    0x0b10940880920930a5,
    0x0b10940930880920a4,
    0x0b20940890920930a4,
    0x0b10940930880920a4,
    0x0b10940880920930a4,
    0x0930840890860b209b0a40920ab08b,
    0x08b0b20970860920930a5,
    0x0b109308309e0ab0a3090088,
    0x09e0930b409a0830a60af0a509408d,
    0x39119109828908900029109119838918900005602e00019c09c18d08d1880881ac0ac19209200007900009d09609509008f0b30a50a408b08a,
    0x0990b20ae0ad08a093,
    0x39119109828908900029109119838918900005202a0001880881ac0ac0841920921a70a718f08f00007900009d0960970b308a08b0a50a409008f,
    0x0930a509108b095090,
    0x39219209800029209219800005602e00019c09c18d08d1890891ad0ad1920920000790000a809608f09d0a40b308b08a] = some [] := by
  decide +kernel

-- p = 107, a1 = 2, a2 in [11, 53], 16 certified tuples
theorem c26 : mainCheck2 107 2 11 43
    [0x0930950af09409f0830a6,
    0x0a70a50880910a30a6,
    0x0a50940a709208f08a0a6,
    0x09108c0a80a5095094,
    0x0a70a508a0910a30a6,
    0x09309508808f092091,
    0x0a70a508808f0a30a6,
    0x0a70a508808f0a30a4,
    0x0920910880a6095093,
    0x0a70880a508f0a30a4,
    0x0a708808f0a30a50a4,
    0x0a708a0910a30a50a4,
    0x0a708808f0a30a50a4,
    0x28c08c18b38318300038c18c08b28308300005001b00019109118608618508519a09a18c08c0000560000910ad08f0880a60980900b6082,
    0x0a708808f0a30a50a4,
    0x0a70880910a30a50a4] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 16 with hd | hd
      · exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 22 with hd | hd
      · exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 26 with hd | hd
      · exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c10 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · exact LR8.leaf LR8.c11 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c12 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c13 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c14 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c16 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 15 with hc | hc
    · exact LR8.leaf LR8.c17 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 17 with hc | hc
    · exact LR8.leaf LR8.c18 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 19 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 22 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 29 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · have ha1 : a 1 = 1 := by omega
      rcases Nat.lt_or_ge (a 2) 10 with hd | hd
      · exact LR8.leaf2 LR8.c23 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c24 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    have ha1 : a 1 = 2 := by omega
    rcases Nat.lt_or_ge (a 2) 11 with hd | hd
    · exact LR8.leaf2 LR8.c25 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf2 LR8.c26 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH2

namespace ChildH3
/-!
# Eight lonely runners: the prime sieve on 107 (a1 3..39)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
range above and every lift `y` of `a` with one to five even entries and an entry divisible by 8,
some `s` has `s * y i % (8 * p)` in `[p, 7p]` for all `i`, so `s / (8p)` is a lonely time.

Proof. For each tuple the kernel (`mainCheck`, `mainCheck2`, by `decide +kernel`) either finds
`s ≤ p / 2` putting the seven residues in `[p/8, 7p/8]` mod `p`, so that `8s` works mod `8p`
(bitmask rows, vectorized over `a 6` with guard bits), or checks a certificate for every lift: with
`s = Lα + pβ` at level `L ∈ {2, 4, 8}`, the boxes `(α, β)` cover the lifts mod `L` (`liftCheck`;
what level 2 leaves goes to level 4, what level 4 leaves goes to level 8; `okL_sound`).
The sieve is that of Rosenfeld (arXiv:2509.14111), whose theorem the eight-runner case is, with the
setup of Trakulthongchai (arXiv:2511.22427).
-/

namespace LR8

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

/-- Run `f` over the entries of a list on a state, stopping at the first `none`. -/
def forL {σ : Type} (f : ℕ → σ → Option σ) : List ℕ → σ → Option σ :=
  List.rec (motive := fun _ => σ → Option σ) (fun s => some s)
    (fun d _ ih s => match f d s with
      | none => none
      | some s' => ih s')

theorem forL_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ l s s', forL f l s = some s' → ∀ a ∈ l, P a := by
  intro l
  induction l with
  | nil => intro s s' _ a ha; simp at ha
  | cons d l ih =>
    intro s s' h a ha
    have e : forL f (d :: l) s = (match f d s with
      | none => none
      | some s'' => forL f l s'') := rfl
    rw [e] at h
    rcases hfd : f d s with _ | s1
    · rw [hfd] at h; exact absurd h (by simp)
    · rw [hfd] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf _ _ _ hfd
      · exact ih s1 s' h a ha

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

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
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
def zeroBits (T R O G m : ℕ) : ℕ := Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul m R) T) O) G) G

theorem zeroBits_eq (T R O G m : ℕ) : zeroBits T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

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
  rw [zeroBits_eq, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a sorted residue tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one to five even entries and an entry divisible
by 8 has a lonely time `s / (8p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 7 → ℕ, (∀ i : Fin 7, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 7, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _ _
  refine ⟨8 * s, fun i => ?_⟩
  have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts: levels `2p`, `4p`, `8p` -/

/-- At level `L`, for `y ≡ t (mod p)` and `y ≡ c (mod L)`, the residue of `(Lα + pβ) y` mod `Lp`
lies in `[Lp/8, 7Lp/8]`. -/
def okL (p L α β t c : ℕ) : Bool :=
  Nat.ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    Nat.ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem okL_sound (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : okL p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [okL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyt, ← Nat.mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact Nat.le_of_mul_le_mul_left this hL

/-- The lift bits `b ∈ {0, 1}` (lift `c = u + (L/2) b`) allowed in one slot by the box `(α, β)`. -/
def allow (p L α β t u : ℕ) : ℕ :=
  (bif okL p L α β t u then 1 else 0) + (bif okL p L α β t (u + L / 2) then 2 else 0)

theorem testBit_allow (p L α β t u b : ℕ) (hb : b < 2) :
    (allow p L α β t u).testBit b = okL p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : okL p L α β t u <;> cases h1 : okL p L α β t (u + L / 2) <;>
    simp [allow, h0, h1] <;> decide

/-- The box `∏ₖ A_k` over `{0,1}^n` (bit `b` of slot `k` at stride `2^k`), times `acc`. -/
def goB : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    goB As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def boxB (As : List ℕ) : ℕ := goB As 1 1

def idxB : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * idxB bs

def allB : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && allB As bs
  | _, _ => true

theorem step_lt (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [Nat.shiftLeft_eq, show 2 * st = st + st by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact Nat.or_lt_two_pow h1 h2

theorem step_bit (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [Nat.testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [Nat.mul_zero, Nat.add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft]

theorem goB_spec : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (goB As st acc).testBit (r + st * idxB bs) = (acc.testBit r && allB As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [goB, idxB, allB]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * idxB (b :: bs) = (r + st * b) + 2 * st * idxB bs := by
        simp only [idxB]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goB, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (step_lt A acc st hacc) hr', step_bit A acc st r b hacc hr hb]
      simp only [allB]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem testBit_boxB (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (boxB As).testBit (idxB bs) = allB As bs := by
  have := goB_spec As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at this
  rw [boxB, this]
  simp

theorem allB_range (A b : ℕ → ℕ) (h : allB ((List.range 7).map A) ((List.range 7).map b) = true) :
    ∀ i < 7, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, allB, Bool.and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem idxB_range_lt (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) : idxB ((List.range 7).map b) < 128 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  omega

theorem idxB_range_bit (b : ℕ → ℕ) (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) :
    (idxB ((List.range 7).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, idxB, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  have := hb 6 (by norm_num)
  interval_cases i <;> simp <;> omega

/-- The boxes listed in `ds`; entry `d` stands for `α = (d - 1) % 128`, `β = (d - 1) / 128`. -/
def masks (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 7).map (fun i => allow p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i))

def orB (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => boxB (masks p L t u d) ||| ih) ds

theorem testBit_orB {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (orB p L t u ds).testBit g = true →
      ∃ d, (boxB (masks p L t u d)).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [orB] at h
  | cons d ds ih =>
    intro h
    have h' : (boxB (masks p L t u d) ||| orB p L t u ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

/-- A box containing the lift bits `b` makes its time lonely for those lifts in every slot. -/
theorem box_ok {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 7, b i < 2)
    (h : (boxB (masks p L t u d)).testBit (idxB ((List.range 7).map b)) = true) :
    ∀ i < 7, okL p L ((d - 1) % 128) ((d - 1) / 128) (t.getD i 0) (u i + L / 2 * b i) = true := by
  rw [masks, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
  intro i hi
  rw [← testBit_allow _ _ _ _ _ _ _ (hb i hi)]
  exact allB_range _ _ h i hi

def maskOf (ds : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => (1 <<< (d - 1)) ||| ih) ds

theorem mem_of_maskOf {g : ℕ} : ∀ ds : List ℕ, (maskOf ds).testBit g = true → ∃ d ∈ ds, d - 1 = g := by
  intro ds
  induction ds with
  | nil => intro h; simp [maskOf] at h
  | cons d ds ih =>
    intro h
    have h' : ((1 <<< (d - 1)) ||| maskOf ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · refine ⟨d, by simp, ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h'
      exact of_decide_eq_true h'
    · obtain ⟨d', hd', he⟩ := ih h'
      exact ⟨d', by simp [hd'], he⟩

/-- The lift bits with some slot `u + (L/2) b = 0` (`u i = 0` and `b i = 0`). -/
def zmask (u : ℕ → ℕ) : ℕ :=
  (2 ^ 128 - 1) ^^^ boxB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))

theorem testBit_zmask {u b : ℕ → ℕ} (hb : ∀ i < 7, b i < 2) (i : ℕ) (hi : i < 7) (hu : u i = 0)
    (hbi : b i = 0) : (zmask u).testBit (idxB ((List.range 7).map b)) = true := by
  have hlt := idxB_range_lt b hb
  rw [zmask, Nat.testBit_xor, testBit_boxB _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 128 - 1).testBit (idxB ((List.range 7).map b)) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  have h2 : allB ((List.range 7).map (fun i => bif Nat.beq (u i) 0 then 2 else 3))
      ((List.range 7).map b) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := allB_range _ _ hc i hi
    rw [hu, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

/-- Parity vectors (bit `i` = parity of slot `i`) with one to five even entries. -/
def T2 : ℕ := 170141183460469231713240559637879521000

theorem testBit_T2 : ∀ g < 128,
    1 ≤ (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card →
    (Finset.univ.filter (fun i : Fin 7 => g.testBit i = false)).card ≤ 5 → T2.testBit g = true := by
  decide +kernel

/-- Read 12-bit digits until a zero digit. -/
def readL : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 4096) 0 then ([], n / 4096) else
      (n % 4096 :: (readL k (n / 4096)).1, (readL k (n / 4096)).2)

/-- Level `8p` for the class `v` mod 4: the boxes cover every lift with a slot `≡ 0 (mod 8)`. -/
def check8 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  bif Nat.beq (zmask v &&& orB p 8 t v (readL 128 n).1) (zmask v) then some (readL 128 n).2
  else none

/-- Level `4p` for the parity class `g`; the classes left go to level `8p`. -/
def check4 (p : ℕ) (t : List ℕ) (g n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g >>> i) % 2
  let b4 := readL 128 n
  let U := zmask u ^^^ (zmask u &&& orB p 4 t u b4.1)
  let vs := readL 130 b4.2
  bif Nat.beq (maskOf vs.1) U then
    forL (fun d m => check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) m) vs.1 vs.2
  else none

/-- Level `2p`; the parity classes left go to level `4p`. -/
def liftCheck (p : ℕ) (t : List ℕ) (n : ℕ) : Bool :=
  let b2 := readL 128 n
  let U := T2 ^^^ (T2 &&& orB p 2 t (fun _ => 0) b2.1)
  let us := readL 130 b2.2
  Nat.beq (maskOf us.1) U && (forL (fun d m => check4 p t (d - 1) m) us.1 us.2).isSome

theorem uncovered {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, hT, hO]; rfl

theorem Q_of_lift {p : ℕ} {t : List ℕ} {n : ℕ} (hl : liftCheck p t n = true) :
    Q p t := by
  intro y hy h2lo h2hi h8
  let yf : ℕ → ℕ := fun i => if h : i < 7 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 7, yf i = y i := fun i => by simp [yf, i.isLt]
  -- a lonely time from a box at level L
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      (∀ i < 7, okL p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok
    refine ⟨K * (L * α + p * β), fun i => ?_⟩
    have := hok i i.isLt
    rw [hyf i] at this
    exact okL_sound p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
      (by rw [← hy i, Nat.mod_mod]) (by rw [Nat.mod_mod]) this
  simp only [liftCheck, Bool.and_eq_true] at hl
  obtain ⟨hU2, hfor2⟩ := hl
  have hU2' := Nat.eq_of_beq_eq_true hU2
  rw [Option.isSome_iff_exists] at hfor2
  obtain ⟨n', hn'⟩ := hfor2
  -- level 2
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 7, b2 i < 2 := fun i _ => Nat.mod_lt _ (by norm_num)
  set g2 := idxB ((List.range 7).map b2) with hg2
  have hbit2 : ∀ i < 7, (g2 >>> i) % 2 = yf i % 2 := fun i hi => idxB_range_bit b2 hb2 i hi
  have hT2 : T2.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 7 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact testBit_T2 g2 (idxB_range_lt b2 hb2) (by omega) (by omega)
  by_cases hc2 : (orB p 2 t (fun _ => 0) (readL 128 n).1).testBit g2 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc2
    have := box_ok hb2 hd
    exact fin 2 4 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num)
      (fun i hi => by simpa [b2] using this i hi)
  rw [Bool.not_eq_true] at hc2
  have hin2 := uncovered hT2 hc2
  rw [← hU2'] at hin2
  obtain ⟨du, hdu, hdu'⟩ := mem_of_maskOf _ hin2
  -- level 4 for the parity class g2
  have h4 := forL_sound (P := fun d => ∃ m m', check4 p t (d - 1) m = some m') (fun a s s' hs => ⟨s, s', hs⟩)
    _ _ _ hn' du hdu
  obtain ⟨m, m', hm⟩ := h4
  rw [hdu'] at hm
  simp only [check4] at hm
  set u : ℕ → ℕ := fun i => (g2 >>> i) % 2 with hu
  have hu' : ∀ i < 7, u i = yf i % 2 := fun i hi => hbit2 i hi
  let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
  have hb4 : ∀ i < 7, b4 i < 2 := fun i _ => by simp only [b4]; omega
  set g4 := idxB ((List.range 7).map b4) with hg4
  obtain ⟨j8, hj8⟩ := h8
  have h8j : yf j8 % 8 = 0 := by rw [hyf j8]; exact Nat.mod_eq_zero_of_dvd hj8
  have hT4 : (zmask u).testBit g4 = true :=
    testBit_zmask hb4 j8 j8.isLt (by rw [hu' j8 j8.isLt]; omega) (by simp only [b4]; omega)
  cases hcb : Nat.beq (maskOf (readL 130 (readL 128 m).2).1)
      (zmask u ^^^ (zmask u &&& orB p 4 t u (readL 128 m).1))
  · rw [hcb, cond_false] at hm; simp at hm
  rw [hcb, cond_true] at hm
  have hU4' := Nat.eq_of_beq_eq_true hcb
  by_cases hc4 : (orB p 4 t u (readL 128 m).1).testBit g4 = true
  · obtain ⟨d, hd⟩ := testBit_orB _ hc4
    have := box_ok hb4 hd
    refine fin 4 2 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
    have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
    rw [← e]; exact this i hi
  rw [Bool.not_eq_true] at hc4
  have hin4 := uncovered hT4 hc4
  rw [← hU4'] at hin4
  obtain ⟨dv, hdv, hdv'⟩ := mem_of_maskOf _ hin4
  -- level 8 for the class v = u + 2 b4
  have h8' := forL_sound (P := fun d => ∃ k k',
      check8 p t (fun i => u i + 2 * (((d - 1) >>> i) % 2)) k = some k')
    (fun a s s' hs => ⟨s, s', hs⟩) _ _ _ hm dv hdv
  obtain ⟨k, k', hk⟩ := h8'
  rw [hdv'] at hk
  have hbit4 : ∀ i < 7, (g4 >>> i) % 2 = b4 i := fun i hi => idxB_range_bit b4 hb4 i hi
  set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2) with hv
  have hv' : ∀ i < 7, v i = yf i % 4 := fun i hi => by
    simp only [hv, hbit4 i hi, hu' i hi, b4]; omega
  let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
  have hb8 : ∀ i < 7, b8 i < 2 := fun i _ => by simp only [b8]; omega
  have hT8 : (zmask v).testBit (idxB ((List.range 7).map b8)) = true :=
    testBit_zmask hb8 j8 j8.isLt (by rw [hv' j8 j8.isLt]; omega) (by simp only [b8]; omega)
  simp only [check8] at hk
  cases hcb8 : Nat.beq (zmask v &&& orB p 8 t v (readL 128 k).1) (zmask v)
  · rw [hcb8, cond_false] at hk; simp at hk
  have hsub := Nat.eq_of_beq_eq_true hcb8
  have hc8 : (orB p 8 t v (readL 128 k).1).testBit (idxB ((List.range 7).map b8)) = true := by
    have := congrArg (fun z => z.testBit (idxB ((List.range 7).map b8))) hsub
    simp only [Nat.testBit_and, hT8, Bool.true_and] at this
    exact this
  obtain ⟨d, hd⟩ := testBit_orB _ hc8
  have := box_ok hb8 hd
  refine fin 8 1 ((d - 1) % 128) ((d - 1) / 128) (by norm_num) (by norm_num) (fun i hi => ?_)
  have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
  rw [← e]; exact this i hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftCheck p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a6)`, `lo ≤ a1 < lo + n`, `a6 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := Nat.land (Nat.shiftRight T (Nat.mul B 1)) M
  forUp (fun a1 s =>
    let m1 := Nat.land m0 (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
    forUp (fun a2 s =>
      let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
      forUp (fun a3 s =>
        let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
        forUp (fun a4 s =>
          let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
          forUp (fun a5 s =>
            let K := Nat.shiftRight
              (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif Nat.beq K 0 then some s else
            forUp (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                liftStep p [1, a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 &&&
      row p (p / 2 + 1) a6 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5, b6]) ?_ n lo cs cs' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q p [1, b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) b1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, b1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- `mainCheck` for one value `a1` and `lo2 ≤ a2 < lo2 + n2` (`a1 ≤ lo2`). -/
def mainCheck2 (p a1 lo2 n2 : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m1 := Nat.land (Nat.land (Nat.shiftRight T (Nat.mul B 1)) M)
    (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
  forUp (fun a2 s =>
    let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
    forUp (fun a3 s =>
      let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
      forUp (fun a4 s =>
        let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
        forUp (fun a5 s =>
          let K := Nat.shiftRight
            (zeroBits T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
            (Nat.mul B a5)
          bif Nat.beq K 0 then some s else
          forUp (fun a6 s =>
            bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5, a6] s
            else some s) (h + 1 - a5) a5 s)
        (h + 1 - a4) a4 s)
      (h + 1 - a3) a3 s)
    (h + 1 - a2) a2 s)
  n2 lo2 cs

theorem mainCheck2_sound {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a2 a3 a4 a5 a6, lo2 ≤ a2 → a2 < lo2 + n2 → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5, a6] := by
  simp only [mainCheck2] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine forUp_sound (P := fun c2 => a1 ≤ c2 → ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 →
      c5 ≤ c6 → c6 ≤ p / 2 → Q p [1, a1, c2, c3, c4, c5, c6]) ?_ n2 lo2 cs cs' h a2 hlo hhi h12
      a3 a4 a5 a6 h23 h34 h45 h56 h6
  intro c2 s2 s2' hs2 h12' c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine forUp_sound (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q p [1, a1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine forUp_sound (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine forUp_sound (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q p [1, a1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have ha1h : a1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra a1 ha1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (row p (p / 2 + 1) 1)
    (row p (p / 2 + 1) a1)) (row p (p / 2 + 1) c2)) (row p (p / 2 + 1) d3))
    (row p (p / 2 + 1) e4)) (row p (p / 2 + 1) f5) with hm5
  set K := Nat.shiftRight (zeroBits (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
    with hKdef
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& row p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((zeroBits (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q p [1, a1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine forUp_sound (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q p [1, a1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      unfold liftStep at hs6
      split at hs6
      · simp at hs6
      · rename_i c cs
        cases hl : liftCheck p [1, a1, c2, d3, e4, f5, g6] c
        · rw [hl] at hs6; simp at hs6
        · exact Q_of_lift hl
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

/-- The leaf statement for the sorted tuples with `a 1 = a1` and `lo2 ≤ a 2 < lo2 + n2`. -/
theorem leaf2 {p a1 lo2 n2 : ℕ} {cs cs' : List ℕ} (h : mainCheck2 p a1 lo2 n2 cs = some cs') :
    ∀ a : Fin 7 → ℕ, a 1 = a1 → lo2 ≤ a 2 → a 2 < lo2 + n2 → a 0 = 1 → Monotone a →
      a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a ha1 hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck2_sound h (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (by rw [← ha1]; exact m 1 2 (by decide))
    (m 2 3 (by decide)) (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  · simp [ha1]
  all_goals rfl

/-- The leaf statement for the sorted tuples with `lo ≤ a 1 < lo + n`. -/
theorem leaf {p lo n : ℕ} {cs cs' : List ℕ} (h : mainCheck p lo n cs = some cs') :
    ∀ a : Fin 7 → ℕ, lo ≤ a 1 → a 1 < lo + n → a 0 = 1 → Monotone a → a 6 ≤ p / 2 →
      ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
  intro a hlo hhi h0 hmono h6 y hy
  have m : ∀ i j : Fin 7, i ≤ j → a i ≤ a j := fun i j hij => hmono hij
  have hQ := mainCheck_sound h (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) hlo hhi
    (by have := m 0 1 (by decide); omega) (m 1 2 (by decide)) (m 2 3 (by decide))
    (m 3 4 (by decide)) (m 4 5 (by decide)) (m 5 6 (by decide)) h6
  apply hQ y
  intro i
  rw [hy i]
  fin_cases i
  · simp [h0]
  all_goals rfl

-- p = 107, a1 = 3, a2 in [3, 12], 41 certified tuples
theorem c0 : mainCheck2 107 3 3 10
    [0x0860850b20ab0a20890900a409b,
    0x0b108908a0a70af0950a408f08509c,
    0x1ad0ad00003c0000860b20a00ab0890920a509b,
    0x0940890920930a509c,
    0x0aa0001aa00006a05300019709719109118a08a18908918508508200003c0000930850a30ac08808f0a409b,
    0x09409308708f0a509c,
    0x09409308708f0a409c,
    0x08f08c0960930a409d,
    0x09309408708f0a409d,
    0x1a10a100001c0000930a30870900a40aa08609d,
    0x0950900930a509d086,
    0x0b109408708f0a409c,
    0x0930b00940a509c086,
    0x0930a80a00ab09c086,
    0x0950930a60b009c086,
    0x0940a709b0b10af086,
    0x0930b50970af0a4086,
    0x09009b0b30950a4086,
    0x0930900a30a20a00ab09a09b086,
    0x08e0ae09b0af0b00a0098093085,
    0x09b0870af0980a00880b0086,
    0x0920860960940930a5,
    0x0870920960940930a4,
    0x0940a60980a008d09b,
    0x0940a60a00aa08d09c,
    0x0a20b209808d0ae09c086,
    0x0960950890930940a4,
    0x0910990ad0950920880a3,
    0x09109508a0900a909b,
    0x0930a20b009908b0a0,
    0x18f08f0a700005f00009c0900a60a10990960880a0,
    0x0910930a90a008d09b,
    0x0a20990af09b09a086,
    0x0950920a409b09a086,
    0x0a10a00ad0b00a908f088,
    0x0900930a609d08609b,
    0x0910a209f09e087099,
    0x0900a109e09808d099,
    0x0920910a509d08b09e,
    0x09c09d09b0ac08a09f,
    0x09008d0a90940890990ae083098] = some [] := by
  decide +kernel

-- p = 107, a1 = 3, a2 in [13, 53], 9 certified tuples
theorem c1 : mainCheck2 107 3 13 41
    [0x0940a108d0a00a509d09c090087,
    0x0a30980a009b09a09d09c087,
    0x0900a10a70890b1098092083,
    0x09308b0ad0aa0a2091099088,
    0x08809a08f0a208a09b09c0990ae087,
    0x0a60880a20ad0a0090082098,
    0x0980a809709a0960990a5095087,
    0x0870990900a309c09e,
    0x3a01a01af3911910002a00a00af29109100007d04100018f08f1940940871a30a319d09d19c09c00003d0000920900930950a40a209f09d09e09c086] = some [] := by
  decide +kernel

-- p = 107, a1 = 4, a2 in [4, 14], 37 certified tuples
theorem c2 : mainCheck2 107 4 4 11
    [0x19718e00009708e00004e03900018f08f18d08d18708718508508a00007600009709608b0b108f08809b093,
    0x0a70af08c09c0a5096,
    0x1b00b018d08d18608618708708a0000760000960aa0a00a808509c093,
    0x09b0880a10a0097093,
    0x0980920960b10a10940b0087,
    0x0a309109c0850a2096,
    0x08f09a08b0a2095093,
    0x0ae0aa08e09c0a5096,
    0x0990b108d0840980a0096,
    0x0980ad0960a208b093,
    0x0a109e094097096086,
    0x0a809909708a095098,
    0x0990980a1092097087,
    0x09808f09c096085095,
    0x09108d09c093096094,
    0x0970a00a308e09c095,
    0x08f0a209b0a3086095,
    0x0920950a3093096094086,
    0x0a20a309c096086094,
    0x0a30b10a20a80830a0096,
    0x0970a00aa09c086094,
    0x085099092093096094,
    0x0930a509c086095096,
    0x09c0950980870a00a2,
    0x08b0a109d095097096,
    0x09209809709608b095,
    0x0940890a508f09d096093098085,
    0x08508f0900a209f094,
    0x0840950930a1098096,
    0x08f08d09d092097094,
    0x0a00930a109a096086,
    0x0a209a094098096086,
    0x0a20940a70b4096087,
    0x09308f08d09c094098,
    0x0960950a20a3098086,
    0x0a908f09409e09209708b087,
    0x0950a709e0a5087096] = some [] := by
  decide +kernel

-- p = 107, a1 = 4, a2 in [15, 53], 15 certified tuples
theorem c3 : mainCheck2 107 4 15 39
    [0x08f09c0870950940a2,
    0x0910a108c09009f0a3,
    0x09a08a093092096095,
    0x0870ad08b0a50a00b209508a,
    0x0930a008909109d098,
    0x08f0a70a808d0a009509d,
    0x09209709609808b095,
    0x0a109009908b0a0097,
    0x0b20980af0950870a00a50b30850ae082,
    0x09109009a094098096,
    0x0a80a20b60940a709a086,
    0x08a0a209f0960a0097,
    0x0950ad08a08b0a30a50a4,
    0x38318328c08c18b00028308338c18c08b00004e0190001850850b218c08c19a09a19609618608600005600009108f0850a60980900b60860b0082,
    0x0870830820b60a60a50b0095085] = some [] := by
  decide +kernel

-- p = 107, a1 = 5, a2 in [5, 16], 50 certified tuples
theorem c4 : mainCheck2 107 5 5 12
    [0x09a0b109b08c096093,
    0x09d0840af0a009808909b093,
    0x09e0a00ae08909c092,
    0x0a109c08c0930a0097,
    0x08f08609d0a1096093,
    0x0a00840980b509e09b0930960a7086,
    0x09a09909208508f0a8,
    0x09a09f09b096089093,
    0x0a00990860a809b093,
    0x09008f08609e0a1096,
    0x08f0900860a80a0096,
    0x0a109809208f0a709e086,
    0x08408f0900a80a0096,
    0x09d0a109809c089093,
    0x08f0900b40860a8096,
    0x0a20a109009e08d097,
    0x0900a108f09e08d097,
    0x09c09b09108d0a1097,
    0x09b09909108f08509e,
    0x09b0980a10910960b0084,
    0x0990b109209008f0a7084,
    0x0b60a809808f0900a7087,
    0x0970910a809e090087,
    0x09609108709e08f090,
    0x0a309609c0850a7091,
    0x0a30a209b097091084,
    0x09b0970920b30a5084,
    0x0840930b208f09d08509c,
    0x0950840a90a7093090,
    0x09c0970890900a4093,
    0x0a409b0a30a108b096,
    0x0890a40b10a309808f084,
    0x08909d0a30a109b096,
    0x0a00960b208c0830a8093,
    0x0a00a20ac08408809308f,
    0x0960840940910a008309c0a5,
    0x0920840ac0a00830a508f,
    0x08f0920a0097084093,
    0x0960920a009409109b084093,
    0x09f09d0a0097085091,
    0x09a08c09509b093092,
    0x09909c08509b09108f,
    0x09a09c08d09f09608f,
    0x0a109409c092090086,
    0x0940850910a509e08f,
    0x08f0a409c091092086,
    0x0900a609b08d0940a7,
    0x09108508f09d09709a,
    0x0b10b00b409e09a096086,
    0x09c0970900890a4093] = some [] := by
  decide +kernel

-- p = 107, a1 = 5, a2 in [17, 53], 5 certified tuples
theorem c5 : mainCheck2 107 5 17 37
    [0x0920900a409108808f,
    0x09408508f0910a509b,
    0x09409c0930a8088092,
    0x0880920a209e0a709d08d0ad083,
    0x08709009b09809109a] = some [] := by
  decide +kernel

-- p = 107, a1 = 6, a2 in [6, 18], 56 certified tuples
theorem c6 : mainCheck2 107 6 6 13
    [0x0ae0960a809508f0b3085,
    0x0b50a708409f0b209609b083,
    0x09909809f0ac08b093,
    0x0980970a009a08b093,
    0x0a50990980840970a0,
    0x0960a009b09a08b093,
    0x08409809309a0aa08f0a9085,
    0x09d09409608d0a2090,
    0x09608d09a0a8093090,
    0x09309b0a50b00a80900a2085,
    0x09809e0a209c08b093,
    0x0960b20980830b009308b,
    0x0980940a70850a2090,
    0x09808d09909c093090,
    0x0960880950a2098090,
    0x09a09b08b0a5098090,
    0x0990a809c088093090,
    0x09d0a40b00a70900850a2,
    0x0900960a209c08b093,
    0x09709008a0a10960ab09308e,
    0x08f0aa0a90ab0a20a70a1085,
    0x09a0940840900930a90b40a10a208d,
    0x0840970a10950a909f,
    0x0900990970ab08a0a5,
    0x08f0ac0a50970ab086085,
    0x08a0950a70a20a108f,
    0x09b0ad0a308f0850a8,
    0x0980aa0a308f08509e,
    0x09709f09409e099085,
    0x0970930980b40a8085,
    0x0970a909e09408f085,
    0x09b0a108509a09408f,
    0x0980930b408908309f08f,
    0x0960b30910a10840a0097,
    0x09b089092097096098,
    0x08b09b09809709c092,
    0x38418408300028408418300004e0280001ac0ac1920921910911900900931a10a100006b00009a09f09008f09b097092087084,
    0x09b0a30a109808f087,
    0x09409709e0a208708f,
    0x0910a009f08409808f,
    0x09808709c0a508f090,
    0x09909b08609a0940a0,
    0x09b09709d09a0b5086,
    0x0a20a108d09709e096,
    0x0a90aa0960b00920a108f097084,
    0x09008f0990920a1086,
    0x09209609b0860980a20b1082,
    0x0900ad09b09408d0a0,
    0x0a208c0b40880a10b30a6087,
    0x09208f0b10980a2086,
    0x09609e08a09208f097,
    0x0840a109c08f099092,
    0x0a50860850b20a809f09608f,
    0x0850ac09f0a709409e09008e,
    0x08c00018c0000560240001aa0aa18f08f19209219509519009009300007700009209d09609b09108f0840870a9,
    0x0ab0870a609a09d08f0900a5097085] = some [] := by
  decide +kernel

-- p = 107, a1 = 6, a2 in [19, 53], 38 certified tuples
theorem c7 : mainCheck2 107 6 19 35
    [0x0a70930a00b30b0085,
    0x08f09709608b091090,
    0x0b30860820850b20a709e099090,
    0x09008409a0a00a70990920b3085,
    0x09b0a909709208d0a8,
    0x09a0950a00b20850a90a10a8098,
    0x18708700006e00008f0880a90b109a0850920a3098,
    0x08d09b09009d0a8092,
    0x09008509c09208f097,
    0x08f0a70960ab08d0a1,
    0x09009c08a09208f097,
    0x0910a10870990ab097085,
    0x0900a20870a00b109608f084,
    0x09609808b095090099,
    0x18a08a0af00003000009108f08c0b30a708409e090,
    0x19609600003d0000a20ab0960a8099093097095086,
    0x08709d0a80a40a00a2,
    0x09609e09c0880a40a2,
    0x0990970ab08a0a5090,
    0x09808808f09d095099,
    0x0950990900980a1084,
    0x0990980900960b60a9084,
    0x09f0990aa0890a5096,
    0x0910970b208908309609f,
    0x09809c0b6089083096090,
    0x09808c0b409308d09008f,
    0x08f0910970ab084085090,
    0x0a209108709e0a0090,
    0x38318318b00028308308b00005001b0001910911860861850851aa0aa19a09a00005600008508d0980a90a009f0b0082,
    0x09100019100004b02800018f08f19109118d08d18c08c18508508400006e0000a608d0860970960ab08209e,
    0x09708a095099096090,
    0x0970860a909e091090,
    0x0970a108a095099096,
    0x09009b0890a4097096,
    0x0960a90a80a10a7084,
    0x08f09d08c0a4097096,
    0x09708a09509608f090,
    0x0a80850860b40990a90a0090] = some [] := by
  decide +kernel

-- p = 107, a1 = 7, a2 in [7, 22], 41 certified tuples
theorem c8 : mainCheck2 107 7 7 16
    [0x09b0930990970ae084,
    0x09809608309509b091,
    0x0960940880a8097091,
    0x0a309709408809c091,
    0x09a0850ac0960aa0920980a5083,
    0x0a909a0970920ab084,
    0x0940980ae0850a3095,
    0x09c0a309b087098091,
    0x0980b40900960b308b095,
    0x0990a20970ae096083,
    0x0980970ae096095083,
    0x1b40b400003e0000ac09c0980950940850910a10a4,
    0x0ac08e09d09c09909b097095091,
    0x08f08509d09b09609a,
    0x09809208509d095094,
    0x0a309f09a09808209b096,
    0x09609c0a30a208709f,
    0x09c09508a09b0a709f,
    0x0a309f09509b09a09609c086,
    0x09c09909b098087091,
    0x0950b208b0880a009d094,
    0x09308b0990a20a0094,
    0x1b00b018a08a1890890ad0000500000a909d09c0840aa08309a094,
    0x18b08b00005600009d0900990950ab0830a0093,
    0x09408b09209a0950930970820a4,
    0x08409709f09509409d,
    0x09009309a09509d083,
    0x08d0b308a09309408f08c0b208b,
    0x09008208d09c0b108b0940a3,
    0x1a50a500007d00009609d09509a09b09408608b0a0,
    0x09109d09b09a086095,
    0x0920960aa09a094083,
    0x08e0a40a70a00920930a2,
    0x0950970880900a40a2,
    0x09b0a409709208d0a3,
    0x08f09608509309b09a,
    0x09d0840a4096092094,
    0x0980840950970a10a4,
    0x0920a308e0a409b09a,
    0x09809f09a0910960a40b1089,
    0x09c09308f0a409d09609b095092089] = some [] := by
  decide +kernel

-- p = 107, a1 = 7, a2 in [23, 53], 3 certified tuples
theorem c9 : mainCheck2 107 7 23 31
    [0x08809c0a40ac090096098082,
    0x0940aa0a3095093084,
    0x08f0a40aa08608409d095] = some [] := by
  decide +kernel

-- p = 107, a1 = 8, a2 in [8, 30], 16 certified tuples
theorem c10 : mainCheck2 107 8 8 23
    [0x0970950910a10b5085,
    0x093092098091086097,
    0x09609a0a809f09709b094083,
    0x0880a009f09b097098,
    0x09e09209309f08c097,
    0x09208c09609b099098,
    0x08300018300006503400019709718708718408418308318b08b0000580000ab09908f09409108609509c092,
    0x08609e09409209509c,
    0x09509c099092097085,
    0x09209009f0a709909a083,
    0x0a90a60930ab098083,
    0x09309a097091092085,
    0x0970930ae08b099098,
    0x09909308509709509c,
    0x0980a609e0ac091092086,
    0x09c09109a099084092] = some [] := by
  decide +kernel

-- p = 107, a1 = 8, a2 in [31, 53], 4 certified tuples
theorem c11 : mainCheck2 107 8 31 23
    [0x0910ad08609f0b40a5097085,
    0x0980a60a009f0b3083,
    0x18c08c00002e0000a60820860910930ae083098,
    0x09309a099091092086] = some [] := by
  decide +kernel

-- p = 107, a1 = 9, a2 in [9, 40], 27 certified tuples
theorem c12 : mainCheck2 107 9 9 32
    [0x09708f09d0850a209a0a9,
    0x08a09008f09d0a30a1,
    0x08909908f0a809b091,
    0x09408909109608b0b009208d09b,
    0x08f0af0900a9089091,
    0x0950a80a109608f0830a2,
    0x0b60960b409909b098086,
    0x0990890850aa0a609b09c091083,
    0x0a70ac098085096095,
    0x09808509c0a7096090,
    0x08509e0990910a90a1,
    0x09709309908b095090,
    0x0920970ab09808b095,
    0x08a09e0980910a9090,
    0x09908f0ae09708a096,
    0x08b0920a5097096095,
    0x097099085096095090,
    0x09109309908b0a90a1,
    0x08509308f097098096091095090,
    0x0850b20af08f092082091,
    0x09f09c0990900870910920a608f085,
    0x092098097095085091,
    0x3ad1ad28f08f1a00002ad0ad38f18f0a000006700d0001910911ad0ad09318208219209218f08f00006b0000920b409108f0aa0900b0085083,
    0x093090088094099091,
    0x08f0910b509d0a3083,
    0x09909708b09b09008f,
    0x08309d0a80a409c0a2] = some [] := by
  decide +kernel

-- p = 107, a1 = 9, a2 in [41, 53], 0 certified tuples
theorem c13 : mainCheck2 107 9 41 13
    [] = some [] := by
  decide +kernel

-- p = 107, a1 in [10, 10], 18 certified tuples
theorem c14 : mainCheck 107 10 1
    [0x0910830b50980840970a5,
    0x0960980a50830a309a,
    0x08508f0920910a1099,
    0x09c0990920910860a1,
    0x09609508509809a099,
    0x092096099098085095,
    0x09c09609e0b5094083,
    0x0970940ae0890a4093,
    0x09b09709508409308f,
    0x0830910970a909408f,
    0x09309a083091097094,
    0x0920a10aa09a094083,
    0x0a509d08509c09a097,
    0x09309b09a08709709f,
    0x19a09a00005e0000830a908f0940990b408209e,
    0x0990b60900a90980830b4082,
    0x09609808509a0a4095,
    0x09808f0a909f0b3083] = some [] := by
  decide +kernel

-- p = 107, a1 in [11, 11], 26 certified tuples
theorem c15 : mainCheck 107 11 1
    [0x09009509108309809c,
    0x09009a08709e0960a6,
    0x09909a09709c087095,
    0x09608c08f0a20a90a5,
    0x08f09a09509709c084,
    0x09a09f0890910ab09909509308e,
    0x08f097085093090095,
    0x09009609a0830a0094,
    0x09408309b0b50980840a0,
    0x19109100005d0000930830af09909c08f084094,
    0x1b40b418608618408418308308e00006e0000aa09609009308c0a809b,
    0x0940af0ae09209b084,
    0x0a409d09709c0920b40830a0093,
    0x09108f09d09208e0a6,
    0x08f09d0a1083092096,
    0x0a508609909f09809c,
    0x0900a609b09408d0a0,
    0x0960af0a40940ae0a609708c,
    0x08f09f0a009108e09b,
    0x08f08709509809c0a6,
    0x18e08e00006e0000940840a00970b408d0a70a1,
    0x0940ab0830a0092091,
    0x09e09208309b098091,
    0x0a509a08f09508e0a6,
    0x0940a60930ab098083,
    0x0990870950910a0092] = some [] := by
  decide +kernel

-- p = 107, a1 in [12, 12], 33 certified tuples
theorem c16 : mainCheck 107 12 1
    [0x08f0840970a50a3090,
    0x0940900a309e09a084,
    0x0950910960940990870a8,
    0x09208309909d09609a,
    0x0930b00950a808709d09e,
    0x09409909509009a087,
    0x09009309d0ac08309e,
    0x090099083091095094,
    0x0a40830940a209f095,
    0x0960ab0920830a80a2,
    0x0980a008409a0970920a3,
    0x0a00a90970920880a3,
    0x09909108509a098093,
    0x09908e09109a098093,
    0x09f0a109208d0a309d,
    0x09b09f0a60880a809d,
    0x0920af0840a309109a,
    0x09209f0a60830a80a2,
    0x09b0920ab0a609409108309509d,
    0x0a90970920830a309d,
    0x08f08509809b09109a,
    0x08308f09809b09109a,
    0x0920990a208709109a,
    0x09c08c09a09e095090,
    0x08508209608f0910ae09408409e,
    0x0ae0a508e0b30990a409d087095,
    0x0a409a09e0970920ab086082095,
    0x08309d0a80a00a40a2,
    0x08309009a08f094093099,
    0x09509208c090096094,
    0x0a60a30a209a096095083,
    0x0ab09e0a609f0b0083,
    0x09309e0950a6094084] = some [] := by
  decide +kernel

-- p = 107, a1 in [13, 13], 23 certified tuples
theorem c17 : mainCheck 107 13 1
    [0x0990a909808f0b40b1086082,
    0x09909c0aa0940a009309e082,
    0x0a50a30a00b50b4086082,
    0x0a409c0a309b098087,
    0x09509b0ae0860a108f,
    0x09409509909b098087,
    0x0920930a50a908708f,
    0x0820a60a90ae0aa09c0a5087,
    0x0930a509c09408c090,
    0x0970a50830a909e0a60a2,
    0x0980850920a9097094,
    0x09509a0840a409c098,
    0x08409009f0a909a094,
    0x0960950a10a4090097,
    0x09809009408d09c0b0082,
    0x09e09709409108b08f,
    0x0900a60a10b1094083,
    0x09b0a40970920880a3,
    0x0920a009c088098090,
    0x0a008309d09509909c,
    0x09009d08d0a209309b,
    0x09709d0950920a8083,
    0x09009608d09a09c08f] = some [] := by
  decide +kernel

-- p = 107, a1 in [14, 14], 37 certified tuples
theorem c18 : mainCheck 107 14 1
    [0x0a209a0960b10b5082,
    0x1840840b600003f00009809009b0ac0a20930b1082,
    0x0a509409f0a20b1082,
    0x09808f0990a50a20b5093082,
    0x09a0920990a2096082,
    0x09d09a0980920960990a6087,
    0x09e09809909208f0a2086,
    0x0990b309a09e09f0a6086,
    0x0960870950980990a6,
    0x0960950980b5099086,
    0x09c0ab09d09709a082,
    0x0920a409508c09709a,
    0x09209609908c0980a9,
    0x09b0970aa09609308309a,
    0x09409009108a0b10a208209d093,
    0x09509009309a09d082,
    0x09108f09d09608a099,
    0x08b0930860ac0a608f09609d082,
    0x1a80a80ae00005000009308c0aa09608f08209d092,
    0x09509209b09808609a,
    0x09409c09209008209a,
    0x0850900a50990a1092,
    0x18808808d00003c00008f0880840ac09208209a099,
    0x09108309a0920990a2,
    0x08308f09909009209a,
    0x09309009a099087092,
    0x09409c0ae0aa08e09e,
    0x0910ad0a508e09e08f,
    0x0910960920a209e087,
    0x09c0910a1099092087,
    0x0850900aa09208a09e09d,
    0x09209e0a208709d099,
    0x09808f09d099096087,
    0x0980a60960b40b0082,
    0x09309108f0a1099087,
    0x09109309a099092086,
    0x08f0a409c0910a1087] = some [] := by
  decide +kernel

-- p = 107, a1 in [15, 15], 54 certified tuples
theorem c19 : mainCheck 107 15 1
    [0x09109c0900aa094082,
    0x0920970a0098095082,
    0x0900a609f098095082,
    0x0910a20aa09d094082,
    0x0910920a90ac09a08f082,
    0x0920910a9097094082,
    0x09209008a09f095094,
    0x092096099086098095,
    0x0930920a90a00b209d094082,
    0x2870872840840830003871873841841830000470240001830830ac18b08b1870871990991820820000660000950830a00900a40990940930b2082,
    0x0970a609f098095082,
    0x0940930a508f08c0ae09b098082,
    0x09009408f08c0b2095099083,
    0x0970a609b08d0940a0,
    0x09b0970930a408d0940a7,
    0x0900ad09b08d0940a0,
    0x28708708300038718718300004f02c0001910911860861820821b00b01870870000660000a00860b60910970930a4082,
    0x0900a609b09408d0a0,
    0x0900a609b09408d0a0,
    0x0900a609b08d0940a7,
    0x28708728408408300038718738418418300006703400019109118908918308318b08b1870870000560000a009309c0940830920b608c0a4090,
    0x0970a609b08d0940a7,
    0x0900a609b09408d0a0,
    0x09208f09509c082098,
    0x09a0820930a5099095,
    0x0910950b4082083090099,
    0x0970940a009108e09b,
    0x0a209b093097095082,
    0x19a09a19309318b08b1850850890000380000ad090092095082099091,
    0x09109409209e09c082,
    0x09208f0a209f08a0a3,
    0x09a0930900a30b1082,
    0x09009b0950a0098082,
    0x0900aa0a709509c082,
    0x09209a08409e09509c,
    0x09a0930b1092097095082,
    0x0a10920a40980a6082,
    0x08f09509c0820980a6,
    0x09b08f09109c082098,
    0x09308f0b50820a6098,
    0x08309009f0910950a0,
    0x08f0950ad0ae09f098091082,
    0x0990920a40a00a2082,
    0x0930970b109c0a2082,
    0x09308f0aa09b095082,
    0x09809308408f0a2095,
    0x0a609b093084097095,
    0x0a209b093097095086,
    0x0950920a40980a2086,
    0x0830a10a80a409c0a2,
    0x0a80a409c0860980a2,
    0x09409f0a308f0870a2,
    0x08b09309809c08f0a2,
    0x0920a10a509508e0a7] = some [] := by
  decide +kernel

-- p = 107, a1 in [16, 16], 29 certified tuples
theorem c20 : mainCheck 107 16 1
    [0x19a09800009a19800002c0160001a50a519709718f08f18e08e0b600003f0000a509609409d0950920b2082,
    0x1a80a819a09a18f08f18b08b0b600003f0000990960940970950920b5082,
    0x0970960aa0b5094083,
    0x096093098092085095,
    0x08608300018618300006701400019e09e18608618308318208208b0000760000b1098093094091089092095,
    0x09109009909808b095,
    0x0a009009909808b0a9,
    0x09c0970900820a4093,
    0x09009809b08a0a0093,
    0x08f09e0940a1090082,
    0x0b60b20aa0a0090082,
    0x0a709a0970900820a4,
    0x0a709a08c0970a80a4,
    0x0910a908d0940a709a,
    0x09009809b08a0a0093,
    0x0940ac0b00820a40a0,
    0x09f09b09408a0a009a,
    0x0910840a90940a0093,
    0x08209709e0a40a20a0,
    0x09309708d0a80a70a4,
    0x09809c09a08209e090,
    0x09509a0b409e09009608a,
    0x1a30000a300004703600019109118408418608618208218708700007400009d0900990950b208a0a00a1,
    0x09008209f0a909a0a7,
    0x08a08400018a18400006703200019109118908918608618b08b0ad0000580000a90950840b209008309a094,
    0x09e09d0a108209a097,
    0x0a609b09408a0a709a,
    0x0980a60b60960b4082,
    0x0910980b60b4082083090] = some [] := by
  decide +kernel

-- p = 107, a1 in [17, 18], 45 certified tuples
theorem c21 : mainCheck 107 17 2
    [0x28c08c28208200038c18c38218200006602c00019e09e1880881860861b30b319709700004f0000a109409109208f0ac09c09f083082,
    0x09309b0a9098092083,
    0x18b08b08800006c0000920850830ad0a308209608f,
    0x09309a0a9094091082,
    0x08f0a00b30a4091082,
    0x0930a609b0b5092082,
    0x0a20a10ab095092082,
    0x09e08f0ac095092082,
    0x0900a8099094091082,
    0x0920900ad09c0b0082,
    0x08f0a10b00830a0092,
    0x09009908508f092091,
    0x0a80a60990910830b5095092082,
    0x09308f09109509d082,
    0x0960b50aa0900a4097091088082,
    0x09b09808e0910ac09009e082,
    0x09b09208f0970940a709e082,
    0x09309b0b5098092083,
    0x0a909809a09408c092,
    0x18f08f00005d0000850a909709509109608e09f,
    0x0850a209009f09d091,
    0x0970920900ab091085,
    0x09e0b209a097089094092,
    0x0970900b108208b0a3098,
    0x0910830b50a008b094092,
    0x09009909208808f097,
    0x09909108c0a909d092,
    0x0970820a0090099095,
    0x09109009909808b095,
    0x09b0a90a1093083094092,
    0x09009b093097095082,
    0x08309d0a80a40a00a6,
    0x09909509009f09b09d092084,
    0x09309a09b0a908c092,
    0x0970950a609a08e0a0,
    0x0a509a08e098094092,
    0x09508609108f092097,
    0x09509209709808609a,
    0x08f0840940a70a4097,
    0x0930a908909d094092,
    0x0a60960b40b30b6082,
    0x09209609a0a70b6083,
    0x09109a0a20b6092083,
    0x09309709508e0a6094,
    0x09209609908509a0a70b6083] = some [] := by
  decide +kernel

-- p = 107, a1 in [19, 20], 44 certified tuples
theorem c22 : mainCheck 107 19 2
    [0x0930920aa08b0a709409108d0b0082,
    0x09b09208b0a70ad0a10a4082,
    0x0930aa0a9088094091,
    0x1a00a008900006c00009b0930850af0a2088094091,
    0x38c18c18538418400028c08c08528408400004e0190001820820af18408418708719109118808800005600009c08209b09309a0ad0920a40910a3088,
    0x0910920930a20aa08b083,
    0x09c09009a0820a009d,
    0x08309f0a009509d091,
    0x08d08500018d18500003501000019309319809818708718508508900003c0000b009d09208f093082099091,
    0x0a309409e0ac090082,
    0x09109509d0900aa083,
    0x09008808f0990a1092,
    0x09109a0840920990a2,
    0x38c18c18500028c08c08500005801d00018f08f18808818708718208208618408400004c0000890950930a00910b30a3088,
    0x09b0a409708d0920a3,
    0x09b0a409708d0920a3,
    0x0a00a909709208d0a3,
    0x09b0a409709208d0a8,
    0x38c18c18538418400028c08c08528408400006804d00018f08f18808818508518708718408400002c0000830ab08909b09309109a0a3092,
    0x09b0a40970920880a8,
    0x09b0a40970920880a3,
    0x08309d09409c098090,
    0x0970920a80aa0940910a3085,
    0x09f0a809c0990a90910a308a,
    0x18a00008a00005c01500019109118c08c1820821880881840840860000500000a409508209208f0b108d0a3098,
    0x09f0a609208d0a309d,
    0x0a30920a80a009108209309808709a,
    0x1870870000480000920ad09f0970a808209a0a2,
    0x09709809308b095090,
    0x0940a60a3098090082,
    0x2820820003821820000610380001960961950951830831850850ae0000580000a10910840b50a5083098092,
    0x0940a60a0098090082,
    0x0a60a00a20ad09b082,
    0x09d0910a809b0ad082,
    0x0a90990980940900b40b6082,
    0x0940880a009e0a1090,
    0x0820b60990860a8095092,
    0x1990991960961840840ae0000580000b108f0950a508309d092,
    0x0a90a009f0b60b0082,
    0x0940a60930ab09b082,
    0x0a60a30a20ad098083,
    0x0a90ac0850a3098090,
    0x09408809e0a60a0090,
    0x0a609d0a80980ad083] = some [] := by
  decide +kernel

-- p = 107, a1 in [21, 23], 26 certified tuples
theorem c23 : mainCheck 107 21 3
    [0x0ae0ab08709708f0a90a709f082,
    0x0940a709809a0a4085,
    0x0910a0090096098082,
    0x0900910a9096098082,
    0x092091098095093082,
    0x09d0900a70a009a093082,
    0x0930ad0870960a60a408f084,
    0x09b09e08209109a0a9,
    0x09308f09108209a098,
    0x0970ad0ab08708509d0a9,
    0x08f0a008209d0a409b,
    0x09a08d0a909b0940a7,
    0x0920970a308709109a,
    0x0910960a009e09b082,
    0x09008209109a0a90a7,
    0x09609208d0940a909b,
    0x09209909b08709809a,
    0x09308d0a909b0940a0,
    0x0930970920850910ab090084,
    0x0980a90a009f0b0082,
    0x0930970b609109209909a085,
    0x09c0940aa090092084,
    0x0830b109308d094090092,
    0x09c0a4082096098090,
    0x0900930a00a708f0960a3082,
    0x0920a00890a309f08f] = some [] := by
  decide +kernel

-- p = 107, a1 in [24, 29], 27 certified tuples
theorem c24 : mainCheck 107 24 6
    [0x1a70a700003f00009c0930a109509b0920900a40a6084,
    0x1b30920000b319200007f04100019a09a1990991960961910910a500003f0000b00920900ad09808f0820a4,
    0x09308f0ad0820a6098,
    0x19b09b19a09a1990991930931900900a500003f00009d09209809108f0820a4,
    0x08f09d0a4092096087,
    0x09808f0a609f0b3082,
    0x0a608b08f094098090,
    0x0a809508f0820a30a70b60a608d,
    0x09009d0920a1094084,
    0x0950910930af09a0a10b00a2084,
    0x0990920a40a00a6082,
    0x1b30000b300007f04100019f09f19c09c19609619409419109108500003f0000910ab09309d0920a00a2084,
    0x0830a10a80a40a00a6,
    0x08309d0a80a409c0a6,
    0x08309d0a80a00a40a2,
    0x08309d0a80a409c0a2,
    0x0830a10a80a40a00a2,
    0x29609600039619600007f0610001a30a319d09d19c09c19109108519409400001f0000ab09d09209c0a2095093084,
    0x3a01a01af3911910002a00a00af29109100007f06100019c09c19909918f08f1a30a319409400001f0000a20980a90af0a409a09008a095093,
    0x08f0980b60b1092084,
    0x09009809c0940b6084,
    0x0930a50af0820860950a1,
    0x08d0960a50990af095091087,
    0x0960990a8086091095092,
    0x0990a80aa0860840a9092,
    0x0ab09b0a909f0b3082,
    0x0a60970930ab09b082] = some [] := by
  decide +kernel

-- p = 107, a1 in [30, 39], 0 certified tuples
theorem c25 : mainCheck 107 30 10
    [] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 13 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 19 with hd | hd
      · exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · have ha1 : a 1 = 7 := by omega
      rcases Nat.lt_or_ge (a 2) 23 with hd | hd
      · exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · have ha1 : a 1 = 8 := by omega
      rcases Nat.lt_or_ge (a 2) 31 with hd | hd
      · exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · have ha1 : a 1 = 9 := by omega
      rcases Nat.lt_or_ge (a 2) 41 with hd | hd
      · exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c14 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact LR8.leaf LR8.c16 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c17 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 15 with hc | hc
    · exact LR8.leaf LR8.c18 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 16 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 17 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 19 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 21 with hc | hc
    · exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 24 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 30 with hc | hc
    · exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c25 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH3

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
