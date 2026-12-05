import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1
import Mathlib

section RedScope
-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H4.R1.H1`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 31, 43, 53, 83, 127): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 31 ∧ 1 ≤ a 1 ∧ a 1 ≤ 15 ∨ p = 43 ∧ 1 ≤ a 1 ∧ a 1 ≤ 21 ∨ p = 53 ∧ 1 ≤ a 1 ∧ a 1 ≤ 26 ∨ p = 83 ∧ 1 ≤ a 1 ∧ a 1 ≤ 5) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 83 ∧ 6 ≤ a 1 ∧ a 1 ≤ 41 ∨ p = 127 ∧ 1 ≤ a 1 ∧ a 1 ≤ 4) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 127 ∧ 5 ≤ a 1 ∧ a 1 ≤ 12) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
  · exact h1 _ a (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact h1 _ a (Or.inr (Or.inr (Or.inr (⟨rfl, by omega, by omega⟩)))) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact h2 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h3 _ a (⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1
end RedScope

namespace ChildH1
/-!
# Eight lonely runners: the prime sieve on 31 (a1 1..15), 43 (a1 1..21), 53 (a1 1..26), 83 (a1 1..5)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 31, a1 in [1, 4], 96 certified tuples
theorem c0 : mainCheck 31 1 4
    [0x08208c08a089087086,
    0x08208a086088087085,
    0x18b08b18908918308318e08e18408400000018c08c18508509000000018e08e00000018d08d18408409000038b18b08708300038418400028b08b38a18a08500028408400038b18b28a08a18500028b08b18718300007906906703e03402e00018d08d18a08a18508518b08b18e08e00000018808800007e07d07605c05604c00008c08a08808d08508308b08908208f086,
    0x18408418308318508518e08e18a08a18208200000018e08e00009000038418400019000028408400007f04c02101600019009018c08c18208218608618f08f18908918708700000018708718308318808818c08c18408409000000018c08c00000018d08d18408409000038b18b08708300028b08b18d38a18a00038b18b08d28a08a00028b08b18718300003902701400e00018a08a18408409018e08e18b08b18308300000018808800007807605f03e03d03c03602c00008e08808a08208908708508f08d08b086083,
    0x18500008500005202700018a08a18408418308318e08e18708718208200000018e08e00008e18400018e08400002801d00018f08f18e08e18a08a18408409000028c08c08308700028e08e18d00038e18e08d00038c18c18318700007906705404e00018a08a18408418b08b18308318e08e00029009008b00039019018b00003a01300018808818208218f08f18908918308309000007807603c03602c00008e08c08d08208608b08508908f083,
    0x28308300038318300007900400018d08d18708718a08a19009018808800000018808800000018f08f18a08a18908918408419009000000018408408908f00038218208e18400028208218e08400003802d00018a08a18f08f18808818208218308309000007c07b03c02301c00008908808708d09008e08a08608508308b,
    0x18808800028508500038518500005800d00018908918f08f18308318208219009000000018f08f18a08a18908909000000018908900007c05c01c00c00008d08408508308f08908608b,
    0x18908900000018e08e18c08c18d08d18908918508518208200000018708700000018908918f08f00000018808818c08c18608608a00000018708718908918508500000018d08d00007c06003f03c02301f01c00008d08208609008b08508c08408808e083,
    0x18708718a08a18c08c18808818508500000018708700000019009018a08a18b08b18908918608618208208700000019009000000018e08e00000018c08c00000018508500000018f08f00000018908900028c08c08918800038c18c18908800007e06100018e08e18508518b08b18a08a18408409000000018a08a09000007707006706005e05d03702c02b01e01c00009008808708d08508208b08e08c08308f089086084,
    0x18a08a00000018808808a00000018f08f00038d18d08c08300028d08d18c18300004e02800018f08f18b08b18708718908918808808a00000019009000000018508500000019009018808818d08d18b08b18308300000018b08b00000018d08d00000018a08a18908918808818c08c18708718408409000000018c08c00007c07306c06b06005703e03d02c01e01700009008a08308e08b08208708f08d08608508c089084,
    0x19009000000019009018808818708718d08d18c08c00000019009000000018a08a00000018908908a00000018908900000018a08a18908918808818b08b18408418308309000000018b08b00006005e04003c03302b01e01d00009008408208e08c08f08608d08508b089083,
    0x18b08b18508518a08a18908918608608700000018c08c18608608700000018a08a00000018808818608618308319009018d08d18208200000018208200038518518b08800028e08e28508518c00028508508b18800038e18e38518508c00007304f02501900019009018608608718208218808818508500028608608400038618618400008700018700007d04202b01800018908918608618e08e18308318708718b08b18408400000018908900007706f06b06005805703e03700008a08209008d08f08408b08e08c088085083,
    0x18708700000018b08b18a08a18708718208218c08c18908900000018708700000019009018408418808818608618508508700000019009000000018508500000018408400000018408409000007f07704003703001700e00c00008d08708608908208e08308c08f088085084,
    0x18808800038318300028308300005800900018d08d18808818f08f19009018208200000018208200000018908908700000018b08b00000018408408f08900000018d08d18708718208218a08a18408418308308f00000018808818208209000000018d08d08e08300006b06005803703503101400c00a00008c08a08808508308209008908e08608d08b084,
    0x18208200000018208218708700000018808800000018c08c18408418e08e08208808600000019009018e08e18708718508518308318208200000018f08f00000018208219009018308300007807406c06106005404c00009008508c08a08308f08e08d08b089084,
    0x18a08a18f08f18e08e00002c00008908708609008e08508308d08408b,
    0x19009018508518408418308318e08e18708718808800000018f08f18908918a08a18408418308300007c05c00008f08e09008908508308d08408b,
    0x18d08d18308308f00000018e08e18908918808818608618208218a08a08f00000018708700000018c08c08700000018808800005c05403f02701400008d08b08308a09008608808508e08c084,
    0x18208200000018808818608619009018308318d08d18208200000018208219009018408418308308f00000018908918508518b08b08700007005002c01f00008a08908608d08508c08b09008408e088083,
    0x18d08d00000018a08a08f00000018908918408418308318b08b08f09000002401400400009008908808608508e08408d08308b,
    0x19009018c08c18708718508518608600000018608600038718700028c08c08500038618608828408400028608618838418400038c18c18500028708700007706705602e01f00f00018308318e08e18808818c08c18608600000018808818708718608608200000018f08f00000018a08a18908908200007f07d07905c04c03f00008a08f08e08908808508c09008308b084,
    0x18c08c08800000018708700000018508518f08f18208218608608808900002700f00700008e08d08a08408508908f087082086,
    0x18908918808818308318208218408418d08d18a08a00000018c08c18508518808818208200007006800008808a08908308208f087085086,
    0x18d08d00028308300038318300005703200018508518808818f08f18208218908900000018c08c18808818508508900000018508500007006806702700008708f08308e08208c088085086,
    0x19009018a08a18908918408418308318208200000018408400000019009018408400000018808800000018d08d00000019009018908918208200000018f08f18a08a18b08b08e00007806005004803002800a00008908308b08c08208a08808708f086085,
    0x08e08808608f08708208c085,
    0x18e08e18708718208200002800008b08408308708208f08808c086085,
    0x18a08a00000018808800000018a08a00000019009018a08a18308318d08d18208200000018c08c18808818308318908918708718608608a00000018c08c08800000018c08c00000018708700007f07b06005805703902b01700008e08a08908f08d08508408208b08c087086,
    0x08f18900018f08900006701d00018508518f08f18908918808808a00038a18a18700028a08a08700005302b00018d08d18308318c08c18608618508508a00008b00018b00003a00700018908918808818608619009018f08f18e08e00000018f08f00028d08d00038d18d00038f18f08200028f08f18200007804203a01000018808818208218708718608618f08f00007b07904003803700008f08d08e08208b08c086085087084,
    0x18f08f00008b00018b00003a00f00018808818e08e18d08d18208218f08f00000018408409008700004003800700008f08708e08209008808608508408c,
    0x18f08f18708718608618408418b08b18a08a18208200000019009018408418e08e18608618808800007803800008e08208708f08808c086084085,
    0x28508500038518500004701a00018808818408418e08e18f08f18208200000018708718508518308318408418208200028208208608700038218218618700007702600018e08e18f08f18408418308318508508200000018f08f00000018708709008e08400006005805402000600009008f08d08808e08208608b08908508c,
    0x18708718508518908918e08e18608618308300000018608600000018d08d18508518f08f18a08a18708708200038a18a08d08500038618608828408400028608618838418400028a08a18d18500006305202a01b00018e08e18708708218608618c08c18508500000018808818708708200000018f08f00000018a08a00038718700028708700008200018200007804103901000018a08a18908918408418308318208219009018d08d00007e07d07b07905c04c03b03800008f08608e08309008d08908808408c08b085,
    0x18a08a18608618508508f00000018808818208218a08a18708718908900000018908900038518508628208200028208208700038818800028508518638218200028808800038218218700006705b05003401b01000018608618508518308318208218908900000018d08d18308318208208f00000018b08b00007d06005805605003d00008308b08508d08608708208808409008c,
    0x08b18800038818828208200028808838218200018b08800003a03901801700018e08e18d08d18208208f00003000008808208709008608b08508e08c084,
    0x18f08f00028208200038218200007702200019009018508518408418308318208200000019009018e08e18408408200000018408400006005805404400008808908709008b08508e08408c,
    0x08900018900005602900018e08e18708718508518d08d18608618308300000018608600038a18a00038618608800028608618800028a08a00006705602e01f00018e08e18708718c08c18508518608600008708600018718600006b03200018e08e18408418708718608608200008c28208200018c38218200005a01300018f08f18308319009018508518408408200007e07d07905c04c00008a08608b08308808c089090085084,
    0x18308300000018f08f08300000018c08c18508518408409000000018e08e18908918708718508518408409000000018908900007605203f01f01700008c08808508408608d08908a08f087082,
    0x08918800038818828708728308328208200028808838718738318338218200018908800002c02a01801600018608618b08b18508509000003f00008b08308808d08a08708f089086082,
    0x38518500028508500006c01100018308318208218508518e08e18a08a00000018308318e08e18608608a00000018208208f08600000018e08e00000019009018708718208218908918808818608608500000018308300000018c08c09000000018708700000018908908508c00007c07106105c05303601f00f00700008e08b08808608308d08a08c08f084082089087,
    0x38518500028508500004a03300018a08a18608618208218e08e18d08d00000018708718608618208218d08d00028808808318b00038818818308b00004f02800018208218e08e18808818608618f08f08d00000018e08e00000018b08b08708208600007c06c06a05c04300008e08c08708a08d08308208508f084089,
    0x18e08e00000018708718a08a18908918808818608608500000018408418308318a08a18608618208218e08e00000018c08c18b08b18708709000007c07305c01f00008c08808408b08208f08d08908708a086083,
    0x18e08e00018500008500006a03300018a08a18d08d18608618208218e08e00000018608608b08700007c05c00b00008e08b08708608208d08508f08a083089,
    0x28308300038318300004e03100018e08e18308318608618d08d18808800000018808800000018c08c18a08a18808818b08b18208218f08f08600000018708708c00000018e08e18308308d00000018208200000018908900000018b08b08608700000018a08a08f08300007e07d07106705204c02702301200009008f08e08408208808d08708508308a08b089,
    0x18208218608618308300007200008c08708508d08308f08408a08b089,
    0x18708718608618508508c00000018e08e00000018b08b18908918808818608618408418508508c00000018b08b00000018308308e00007706c03703302a00008708608208508f09008b08d08908a083,
    0x08608f08b08408d08308a089,
    0x38518500028508500005002100018608618408418d08d18908918508500000018908900000018308308f00000018e08e00000018708700000018808808d08300000018708718908908500000018f08f18908918408418b08b18808819009008d00000018408409008c00007006e05a05203b01200f00e00700009008b08908708208608508c08a08308408e088,
    0x18508500000018f08f00000018c08c00000018608600038618608708300028608618718300005603400018e08e18a08a18c08c18b08b18808808500000018f08f18b08b18708718608618208200000018b08b18508518e08e18a08a18908918308308f00000018208200000018b08b08500000018d08d00000018308300007f07e07707306705c05a04c02f02e02a00008f08708508908408208e09008c08608d08a088083,
    0x18b08b00000018d08d18908918c08c18608618508518b08b00000018e08e18a08a18808808300000018808818608618208218c08c18408409000007f07b05a01f00008e08d08408a08508c08708f086089088082,
    0x18f08f18508518e08e18b08b18a08a18608600000018308300000018e08e18a08a18608600000018e08e00000018e08e19009000000018508500000018d08d18908918f08f08e08308400007f07a07906005c05b00a00008b08a08d08f08608808508208908c087,
    0x19009018708718608600004f00008e08308d08608708c08a085082088,
    0x18508500000018408409000000018408418708718508518808809008600001b00f00b00008e08d08308908708608208508c088,
    0x28608600038618600007700900018908918508519009018b08b18608600000018408400000018908918708708600000018508508c08700000018b08b00000018e08e08300000018808800000018808818508518308318408418208218c08c09000000018208209008e00007f05604704303f02e02a00f00a00008f08c08a08908408b08608e08d087085088082,
    0x18d08d18908918c08c18b08b18608618508500000018f08f18908918508518608618408408300028408408200008300018300038418418200007104d02801c00018e08e18c08c18608618508518308318808818208200000018408400000018b08b00000018908918808818408418e08e18d08d08300038a18a18f28608600028a08a08f38618600038a18a18808900028a08a08818900007d04102a01600018d08d18608608318b08b18a08a18908900000018e08e00007f07606c05603f03e03d02e00008b08409008508608208808f08708c08a089,
    0x28208200038218200004902800018508518308318408418908918608600000018908900000019009018e08e18408418208218608600038618608708200028608618718200007201800018408419009018b08b18908918c08c08600000018208208e08409000007006e06806700600008e08908308508708608408d08c08a088,
    0x08808f08a087086082,
    0x08708508f089086082,
    0x08608808f08a087082,
    0x08508f089087086082,
    0x08f08c08d08a087089086082,
    0x08a08508b08908608f087082,
    0x18308300008400018400006b01a00018208218a08a18508518808818308300000018508508c08900007c07404300008c08908508308808a08408608f082087,
    0x18608600000018508508c00000018508508418908918608618208208c08f00006906306100009008f08b08808d08908a086087082,
    0x08c08a089087086082,
    0x18808808500000018208200000018808818f08f18208218708708508a00007105205100008808408308f08c08a089082086087,
    0x28508528208200028408400038418400038518538218200007904e03900e00018208218d08d18c08c08e00007600008d08b08a08708308508f089086082,
    0x08908808308f08208a087086,
    0x08f08c00028608628308300038618638318300018f18c00006804d02800d00018608618208218308308400006c00008d08c08308b08908608f08a087082,
    0x38918938718738318300038318300028308300028908928708728308300007407202702500018508518908918408408d00005800008b08908708508a08e08608808c082,
    0x18f08f18a08a18708718508518e08e18b08b18908900000018c08c18808818708718508500007f07700008c08908f08808d08708a086082,
    0x18d08d00008e00018e00005202800018708718908918508518408418d08d00000018808808f08500007807703100008f08d08c08908508808708a082086,
    0x18308300000018b08b18a08a18508518808818208218308300000018308318208218708718508508400000019009018908918c08c08d00007c07404c02800009008e08b08908808c08a08708608208f085,
    0x18f08f18d08d18308319009018e08e00000018608618508518208218308308400000019009000028308308d00028e08e00038918908828308300038e18e00038318318d00028908918838318300006e06605c02c02401600018b08b18908918508518308319009000000018e08e18b08b18908908400000018c08c00007006c05004f03f03700008508c08908b08808d08308f08708a082,
    0x18808818508508400000019009018b08b18608618208218308318e08e08400000018f08f00000018d08d00000018a08a08d00005c05a05203802600008e08c08508808208b08f08908a087086,
    0x18808818508500007900009008c08408a08f08b086082089087,
    0x18e08e00028408408300038418418300004703400018708718308318608618808818d08d00000018708718608618208208d00000018608600007e07605605500008a08b08408708508f086082089,
    0x28208200038218200007300a00018208218508518808818a08a18308300000018c08c18808818508518a08a00028a08a08f18900038a18a18f08900006701f00018808818508518e08e18308318608608a00000018308300000018908908c08808500007c07b07905c00b00009008c08308208f08a08808b086084087,
    0x08400018400007300a00018f08f18b08b18208218c08c18808818308300018b08300008b18300006701400018608618b08b18308318208208d00000018308300028308318a00028308308c00038318308a00038318318c00007b05002a01d00018408418208218f08f18908918308300028d08d08900038d18d18900007604100018e08e18808818208218f08f18708718608608d00007c07605c05403600009008308a08808408f087086089085,
    0x19009018408408d00000018c08c18708718408418308318b08b08d00000018f08f00000018608608f00000018708700005004f03e03900f00009008e08b08408508a08708208c088086,
    0x18b08b18a08a18308318208208d00000018f08f18708718908918b08b18308300000018308300028308308428208200038718700038918908f00038318318438218200028908918f00028708700007b05d05002a01d01000018408418a08a18208218908918308300000019009018408408d00000018e08e00007606005c05405003600009008e08208a08408f089088087086085,
    0x28208200038218200006901400018a08a18608618408418308318208200000018308300000018f08f18308308200000018808808608500000018d08d18808818308318e08e18708718508508400000019009008d00000018c08c00000018e08e00000018708708409000007c06c05205104402802701e00700008f08e08a08908508308209008b08608808c087,
    0x18f08f18b08b18608618408418308318208200008d00028b08b08700038b18b18700018d00006604f03901400019009018d08d18808818508518608618c08c18708700000018308300000018b08b18a08a18208208d00000018c08c18908918e08e19009018a08a08d00028308318a28208200038918908c08f00038318308a38218200028908918c18f00003b02801200d00018408418208208d18308318f08f18908900000019009000000018e08e00007c07706c03e03002c02801e00008e08308808208c08708408a08608f089085,
    0x18508518c08c18908900007300009008e08808f08908d08708608a082,
    0x18408400028308300038318300005001900018908918208218708718508518308300000018708718608618208208300000018208200007805805605200008f09008d08c08908608708208a,
    0x18408400000019009018308318f08f18708718608618408400000018208218f08f18a08a18708718508508c00000018808818d08d18208208e00007807607306a00009008808508d08608908708308f08b08a082,
    0x18408400008c00018c00005402700018f08f18608618308318208218408400000018708708d08200007807602200008d08408608308208f08b08908708a,
    0x18f08f00000018f08f00000018508500000018808800000018e08e18b08b18f08f18908918608618308300000018808818508518a08a18708718208208f00000018208200000018808808500007e07c07b06305e05a04a02b00008f08a08408908309008c08608d088087082,
    0x18808800000018808818c08c00000018308318208218d08d18c08c18808818408400000018608600000018e08e00000018e08e18808818d08d00000019009018b08b18308308808e08500007f07d07c07906e06a02500008d08409008f08308708608a08b089082,
    0x18c08c00000018608600000018708700000018d08d00000018208208d00000018308300029009008e18700039019018e08700005e01700018908918508518b08b18308318208208d00000019009000000018c08c18208219009018e08e18408400000018d08d18208218908918808818708718508508c00000018408400007f07907107006a05004c04803803703400008e08d08c08a08808408909008308f08608b087085,
    0x18d08d18708718608618208218c08c18e08e18308300000018708718608618208200007e07a00008608308d08f08408b08a087089,
    0x18d08d00000018208200000018708700000018708708200000018d08d00000018e08e18c08c18d08d18308319009018a08a00000018f08f18708718308318208218b08b18908908d00000018908900007c07a07105204003002c02400008d08b08809008308608508a08408f089087,
    0x18a08a18608618508508f00000018a08a18708718d08d18908918508518408400008f00028a08a18800038a18a08800018f00006805a03300d00018f08f18408418308319009018c08c18e08e18808800000018e08e18208218b08b18608618308308f00000018908900028208208638518500028308300038218218628508500038318300006505903200e00018508518308308f18908918708718208200000018308300000018b08b00007d07806c05e05805604e03d00008b08908508408e08808d08c086087090082,
    0x18908900000018908918508518808819009018b08b08d00000018a08a18608619009018508518408418908900000018308318208218e08e08f00007804803802e00008b08a08308408209008c08608508e088087,
    0x18608618508518408418308318208200000018308300000018f08f00000018508518308318208200000018308318d08d00000018408400000018708718608618a08a08b00007807005e05605004800d00008908208a08e08508608408809008c087,
    0x18208200000018608600028a08a08f00038a18a18f00007f00700018508518b08b18e08e18708718608608200000018d08d00000018e08e08200000018408400000018a08a00000018d08d18e08e18f08f18a08a18908900000018908900000018e08e18208218c08c18b08b18408418308308d00000019009000007e07d07907805a05403d03002c02801400008f08d08208908808308c08a08608508409008b087] = some [] := by
  decide +kernel

-- p = 31, a1 in [5, 15], 35 certified tuples
theorem c1 : mainCheck 31 5 11
    [0x08708208c086088085,
    0x08608208a088087085,
    0x18b08b00009000019000007f00300018608618f08f18808818508518b08b00000018c08c08a08800007f07d02900008b08a08f08508808c087089086082,
    0x28408428208200008408200018418200038418438218200007907101e01600018c08c18808818a08a08300006e00008a08908408f08808608708508c082,
    0x18c08c18808808e00000018d08d18308318408418208219009008e00000018a08a00000018b08b00000018908908b00006c04c04b03f01700009008808508c08708308a08f089086082,
    0x18a08a18808818608618508519009018f08f18308300000018c08c18808818608618508500007e07d00008508f08a08c08b086089082087,
    0x18308300028a08a00038a18a00006301f00018c08c18508518908918608618a08a00000018c08c18808818508508a00000018508500007e07d07906900008208b08908c086088085084087,
    0x18d08d18a08a19009018b08b18408400000018c08c18808808e00000018408400038918928408408300028a08a00038d18d08218b00028908938418418300028d08d18208b00038a18a00006705c05b03401000f00018608618f08f18308318d08d18408400000019009018308308e00000018508500006005c05805603e03d00008808f08508c08308b08d08a086089087,
    0x08508e08208c086088,
    0x08809008208c087085,
    0x18b08b00038818808900028808818900005402a00018808818c08c18708718408418f08f00000018c08c18808818508508f00000018808800007f07b07907100008608d08a08809008708c085082,
    0x09008c08208a086087088085,
    0x09008600028f08f28508500038f18f38518500019018600007f06105f04100018508518f08f18e08e08b00003f00008f08308608808909008708508c082,
    0x08408708508908208608c088,
    0x18c08c00000019009008e00000018408418608618808818508508e08700006302402300008b08a08408308208c086087088085,
    0x08a084086088087085,
    0x18808800000018e08e08400000019009018708718508518c08c08408200005204604200009008f08908b08608808708208508c,
    0x18f08f18908918e08e18d08d18708718408400000018408400000018408418e08e00000018c08c00000018b08b00000018408418f08f18708700000018a08a18908918308309000007c07807707303f03b00700008f08d08308708508c08908608a088082,
    0x18d08d00000018908918308318808818c08c18708718d08d00000018d08d18708718608618808808e00000018408418f08f18508508b00007c07b03401f00009008408308f08c08808208908708a086085,
    0x18408418308318208200005600009008d08b08208608908508808708c,
    0x28608600038618600005f02100018608618c08c18508518f08f18b08b00000018c08c18808818508518308318f08f00038418408918a00028408418908a00005602e00018508518c08c18b08b18408418708708f00000018b08b00000018a08a08808508c00007f07d07905f04500008e08b08808608f08908509008d087082,
    0x18908900000018708708900000018e08e18608618908918208218d08d08300000018c08c18b08b18a08a18808818208218d08d08300000018208200006c06905805604600009008e08408d08c08f086088087085082,
    0x09000019000007f00100018d08d18908918608618b08b18808818508500008d08b00018d18b00005800d00018708718d08d18b08b18608608300008a38318300018a28308300005a01300018508518408418908918708718208208300000018b08b00028b08b18f00038b18b08f00028b08b08918800038b18b18908800007f06103602c00018d08d18608618a08a18908918b08b00007f05c04c03f01f00008e08b08f08508c08a090089087082,
    0x18f08f18d08d18908918608618408408300000018408400000018a08a18208218d08d18908918b08b00000018b08b00000018e08e18c08c18808818a08a08300038a18a18f28608600028a08a08f38618600028208200038a18a18808900028a08a08818900038218200007f06103c03602c02600018508518f08f18608618a08a18b08b00005c04c04003f03801f00008e08608409008f08908a08508208c087,
    0x38718700028708700006a01300018308318608618c08c18f08f18408400000018408400000018e08e18608618208218a08a18508518708708c00000018808808e00000018208200000018a08a08c08800000018b08b18408408f00000018508500000018608608908700007c07407106604604503902f01900008d08b08708508408308f09008908808608a082,
    0x28908900038918900005202b00018f08f18708718608618408418308300000018408400000018708718608618208218308300000018d08d08608208700028308308b08d00038318318b18d00006802d00018708718608618408418508518208218908908300007c07406c06104c00008808408208f08b08308608c09008908a,
    0x19009018b08b18708718f08f18608618408400028208208a00008e00018e00038218218a00006c05603900700018e08e18808818608618708718908918a08a18208200000018408400000018b08b18208218508518808818308308e00000018808800028408438918908300028808800038418428908918300038818800006305503200800018f08f18308308e18408418d08d18b08b00000019009018308308e00000018508500007c06e05c05805605403803700008508408f08608c08a08208908308b08d087,
    0x08c00018c00005a02300019009018f08f18b08b18608618408418208200000018408400028408408300028408408200038418418300038418418200007306d05a04800018f08f18308318d08d18b08b18408400009018400019008400004002100018908919009018f08f18408408e00028e08e18d00038e18e08d00001600c00018608618508518b08b18a08a18908908e00007c06c02c02001f00008808408608308c08b08a08908d087,
    0x08a18900018a08900005602a00018c08c18a08a18908918508508f00018d00008d00004503400018a08a18708718508518e08e18908918408400000018908900038918908600028308300028908918600038318300006705b03401000018608618508518708718208218908900038f18f08200028f08f18200007d04100018b08b18308318208218c08c18808818708708f00007d07805805603d00008908308608408d08808c087090082,
    0x18908900018d00008d00006505400018508518608618408418308318908900000019009008e08200007803802200009008e08908208408d08608c087085088,
    0x18908918508518408418208218d08d18f08f18608600000019009018e08e18708718508518408400006005800008408608209008908508808708c,
    0x18e08e00000018c08c00000018808800000018e08e18508518d08d18b08b18308300000018d08d00000018f08f18508519009018808818408418208208e00000018f08f00000018508508f00000018908900028308308b18800038318318b08800006404f00018d08d18208218a08a18908918508508f00000018308300007c07907105805605404003d03002e02800008f08e08b08d08608408208908708308c09008a088,
    0x18208200000018f08f18d08d18608618208218a08a18808800000018208200000019009018e08e18c08c18708718508508200000018e08e00000018c08c00000019009000000019009008e00007e07d07c07905c03901400c00008708308208a08608b08408808909008c085,
    0x18e08e00000018e08e18508518208218808818308300000018e08e00000018f08f18408418508519009018d08d18b08b08e00000018d08d00000018f08f00000018a08a08f00000018a08a00007c06c04002c02a02001d01600009008e08608808408908708308c08d08b08a,
    0x18208218f08f18c08c18808818508500000018208200000018f08f18e08e18d08d18908918708718608608200000018e08e00000018408400000018808800000018c08c00000018908900000018a08a00038818818500028808808500007206700018b08b18708719009018f08f18408408e00000018f08f08e00007d07c07906005805603d02c02a01801000008e08508208c08608308d08b08408808909008a087] = some [] := by
  decide +kernel

-- p = 43, a1 in [1, 1], 40 certified tuples
theorem c2 : mainCheck 43 1 1
    [0x08308908808708f08c,
    0x19309318408409218e08e18808800000019309318408409218e08e18808800006306200009408808709008c08d08308a,
    0x08908e08708f08608d08c08a,
    0x08308d08908f08c08b,
    0x08308f08c08d08b08a,
    0x08308e08c08d08a08b,
    0x08308a08d08908f08b,
    0x19409418608618308309300028408400038418400007201c00019409418d08d18708718908918508518a08a09300028408400038418400007301c00019409418d08d18708718908918508518a08a09300006c06b06a00009208309108e08a08708c088,
    0x18d08d19109100000018d08d19109100005305200009409108708608c08a08e088,
    0x18f08f08509500000018f08f08509500002302200008608d08708e08c08a089,
    0x28808828208200028808828208200038818838218200038818838218200006f06e02302200018d08d18708718508518308309200000019109118808818208218e08e18708709200000019109118808818208218e08e18708709200005004f04e00009508508e08d08b08708908a,
    0x18a08a00000018a08a00001701600009208d08309108b08f08a087,
    0x18d08d00000018d08d00001701600009208d08a08308c08b088,
    0x08308c08b08f08a087,
    0x08308a08b088091087,
    0x08308f08e08708d08a,
    0x18a08a09208200000018a08a09208200000700600008308c08b08f087,
    0x08d09108908708308b088,
    0x08308f08909008808b091,
    0x28408400038418400004e02800018b08b18a08a18208218308319209200028408400038418400004f02800018b08b18a08a18208218308319209200000018208208509500000018208208509500028508500038518500002a01800019009018c08c18908918508518608609600028508500038518500002b01800019009018c08c18908918508518608609600000018f08f18808819009018a08a18908909600006b06a04304203f03e03d00009308b08708a08d09008c089082,
    0x08208b08f09108a08d,
    0x08208c08a08d08b088,
    0x18308319409418d08d00000018308319409418d08d00003b03a00009409108d08208808c08a089087,
    0x19109118708709518208209200000019109118708709518208209200002302200009008c08908e08a087082,
    0x19009018508509400000019009018508509400005b05a00009208c08d08a08708208b08f,
    0x08208a08b08809108e087,
    0x18608618508518208208400029009000039019000004f01900018508519309318908918d08d19009018c08c08400029009000039019000004e01900018508519309318908918d08d19009018c08c08400005805705600009208208c08f08b08908a087,
    0x08208b09108c089088087,
    0x08208a08b08909108d,
    0x08208908e08708d08a,
    0x08208b08809108708e,
    0x08208b08809108e087,
    0x08a08708e08208b089088,
    0x08208a08d08b088089,
    0x29109100039119100007f04100018b08b18908918708719409419309318f08f00029109100039119100007e04100018b08b18908918708719409419309318f08f00000018c08c18b08b18808818708708f00003f03e03d00008808b08a08d089087082090,
    0x18608619609618f08f00000018608619609618f08f00001f01e00009508b08d08908708208808a090,
    0x08208808b08909008e,
    0x18c08c00000018c08c00000018208209600000018208209600006f06e00700600009308d08f08a08908708208b,
    0x08208808908708e08b,
    0x29009000029009000039019000039019000003703601b01a00018a08a18708718308318208208500000018208219309319209218b08b18a08a08500000018208219309319209218b08b18a08a08500003002f02e00009308208b08a08708d089] = some [] := by
  decide +kernel

-- p = 43, a1 = 2, a2 in [2, 11], 233 certified tuples
theorem c3 : mainCheck2 43 2 2 10
    [0x28f08f08628308300038f18f18638318300006703400018708718308318608619309318e08e00000019509518b08b18a08a09618d08d08200000018708719009018b08b00005601f00f00009208408e09508709109408b08808f083,
    0x09600000018c08c00000018708700007f06f04f00009308508e09509109408d08808a083,
    0x18e08e18908918a08a08209608608500001200008409108f08b08808e08a094083,
    0x18b08b09518408408808700004500008709008608d09408a083,
    0x08d08909108708c08808308409408f,
    0x28f08f08728308300038f18f18738318300002701400019309318908918708718408409618e08e00000018d08d09608200000018b08b00003601f00f00009509208e08609009408308b08908f088084,
    0x09608c09408508908808f,
    0x08b09508508908808f,
    0x08b09508508908808f,
    0x18c08c00000018208209600000018708700006f03f02f00009308509508309408708b090088084,
    0x18e08e00000019109118708718e08e00000018708700007f06f02f00009609408708c09308309108f08808a085,
    0x18e08e00000018708700000019109100007f06f02f00009308808b09008f09508508a083,
    0x19109100000018208209600000018208209600000018708700006f03f03c02f00009308908208509508708f08c090088084,
    0x08908709009108f08308808b094084,
    0x08c08a08708208d08508308b090089094084,
    0x08d08908808a08508c08308709008b094084,
    0x09108d08908308808f08a094085,
    0x08209108808708f08508408c08309408a,
    0x18608600000018d08d08209600000019409400000018c08c00007c01c01400c00008a08608508309408c08808708f,
    0x19009000002f00008f08909608709409308809108b083,
    0x19009018708700006f00008d08709308508909008b09408808f084,
    0x18f08f08800000019009000006100f00009608d08c09509008b08409308509408f08a083,
    0x19009018708718b08b00004f00009508f08308209308908508709408809008c084,
    0x19409418e08e19309318408418f08f08800006100008a08b08808509508408908f,
    0x08908808508309508c08708408f,
    0x18708719009018c08c00000019509508200004f00f00008508309509108209308b08f088086,
    0x19609618b08b00005f00009509208f08508408908808708209008309309408d086,
    0x18208200000018708700000018e08e09600006005f01f00008309509408808d09108f089084,
    0x08708d08309508509308908408f,
    0x18b08b00000019509518908918708718b08b00000018608608209600007f05f00c00008608508309508209309408c08808909008a084,
    0x18608618508518308319609618b08b00000018c08c18d08d08209600001c00f00009609008e08209509408d08308c08508908f093086,
    0x19609608200000018c08c09600003000c00008f08808708208508608309408408909309008c,
    0x18308319309318a08a08800007100008908808708c08d09508408508f,
    0x08200000019609600000018c08c00004003002c00008f08809208d08c086094084093085,
    0x19109118708708e00000018708700007703700009609408708909108308c08f088092085,
    0x18b08b00000019109100000018208209618e08e00000018708708e00006305701e01700009508c08808608308908508209408d09209008b087084,
    0x19509518e08e00000019209218908918408418d08d18708709600005801e00008209408d08509608908408309209108b08f087,
    0x19509500018500008500007400600018b08b18808818f08f18e08e19509500000019009000000018e08e09600007807705701e00009409109008d09608308f08b092087084,
    0x18e08e09600000018d08d09600000019209200001e01c01a00008d08209609008908508609408808308409208f08b,
    0x08a09608409208308c08808708f,
    0x18208200000019509519009008e00007006700009609009408309208908808c08f087085,
    0x18608600007c00008509508b088087084090,
    0x18f08f18708718408418308318208218e08e00029609608719000039619618709000004f01900018908918408418a08a18c08c18808808e00000018d08d18a08a18508518308318208219609600005805703c00009108d08909609408208308f08c09208508a090088,
    0x08c08908209608d09408a08309308f091088085,
    0x09609409208d08408309508908708809108f08a085,
    0x09508909008708f08809108b083,
    0x18608618e08e09600000018c08c09400001c01400008c08408309508b088090,
    0x19109100002700008808608309008c08209408508908709309108b084,
    0x18b08b08300005400008508909408d092087084090,
    0x19309318308300000018b08b08300002c02400008808309008908509408b08f091087,
    0x18208200000019109118808818508518308309500038c18c18e08b00028c08c08e18b00007302500018a08a18308318b08b18708718808818f08f00000018908900006005805703d00009509208d09409008308908708f08b091088084,
    0x18e08e08209600000018d08d18308308609309200000c00a00008a08908708609008508308808f09108409408b,
    0x09609508508309309208d094087084089090,
    0x19309318608618508518308300000018308300000018e08e00000018908919009018e08e00000018408409208608500005c05403f03700a00008508209408c08808309209009108b08f087,
    0x18208200006000008308808c09008909108708b094085,
    0x18708718508518408409408c00000018608618308308209600000018e08e18a08a18608618f08f08209518408408300003100c00400008a09309609208308808b08408708f,
    0x18d08d18308308219609600000018408408300002c02400008908508c08408309508809008f08b,
    0x18f08f18b08b18a08a18d08d18208200028508500038518500001600c00018408418f08f18e08e18908918708709600006701f00009408308209508d08a08e08f092090091093089085,
    0x09009409308508308808e092091087086,
    0x18308318208218e08e18708718508518408400006e00009008c08b08309509109309208f089085,
    0x19609600006000008309409208d09108808608f089,
    0x19409400000018b08b00007c06300008908b08408709208808608f,
    0x19309319109118f08f19209208308208b08800005100008709008c09508f092093086085,
    0x19609618208218308309400000009418c08c18408409600002c00c00009308608c08408d095085090,
    0x18608608300002c00008608309408b088087089090,
    0x18308318c08c19209208600003900009508a094093092084089090,
    0x18508508300000018208200000019409400006c05004c00009409108f08d08808b087089090092084,
    0x18d08d18c08c18708718508518408418308300006c00009409008a08509608708608808f08908409309108b,
    0x08a09509308809108f089084,
    0x09109509008f08708d09308509408c086,
    0x19109118e08e18908918608618508518408418208200038c18c00028c08c00003b01200018808818308318208219409419309309500006602c00008f08708409208b08808508208908308608c09408d,
    0x19309318608608300000018508508308209409600000c00400009308c08a08608808508308409108f09609008b,
    0x18308318208200003000009008a08908708209108f08d08308e08508808609408b,
    0x08c08908308509608d087084090,
    0x18708700000018908918d08d18a08a18708700004f00f00009309208509008908f08a09609108b083,
    0x19509509218708708408f08c00002900008d08e08b094093086085,
    0x18b08b18a08a18608618408418808800028708700038718700006501d00018608618c08c19409418a08a19109108800000018a08a08300000018b08b08318608618e08e09600007a07902400400009208508608308a08908d08409608708f,
    0x38818808b28508500028808818b38518500005602e00018c08c18608618408419209218808800000019509518c08c18a08a18408419209208208300000018d08d18c08c18b08b18508508318408400007903402400009208d08c08908408708a08609508f090085,
    0x18208219209218a08a09300002a00009208508a08709508b083088,
    0x18708718608619409418a08a18308319309300028408400038418400007101a00019409418708718d08d18608618908909300000019209208200000019209208d18708719009008c00006c06a00f00700008e08308209508509208709408c084088,
    0x19609618c08c18a08a18208208d00000019409419009008d08c00004f04700008a09409509108708b08308f,
    0x08a08508208309508c08708408f,
    0x08a08508308209508b091084088,
    0x18c08c09600000018708708c00003f02700009609408808408309308208d09508508a08f087,
    0x08408708208b08309508a085088,
    0x19409409600001800008e08208408309508b089087088,
    0x18208218d08d18c08c18408400005800008309509408508c08f089088087,
    0x19009018d08d18a08a19509518808809300001200008a08609508b083093085088,
    0x18408418908909308d09100000018e08e18a08a08c00000019009018708719209218808819109108d08b08200005102700700009208a08e08c082093095086084088,
    0x18d08d19009008c00000019109108d00006704700009509108209308b08608f,
    0x08c08b08308208e08a08708d08409508508f,
    0x18d08d18a08a08200000019009008d08c00004700700009108a08709409308308208f09508808c089086,
    0x18208209418a08a18708700007100009208d08e08b08a09508508f,
    0x08d08a08708c095089088085,
    0x08708508908409509308209108d088,
    0x19409400000018708709608c00000018d08d00000018d08d00007803702701700009409208308209308d091084088,
    0x08708309209308208408908608509508d088,
    0x18c08c00000018408400000018f08f08c00006005e05d00008208d08b08a087089095088085,
    0x19009008c00000018708708c00000018e08e00003b03703300009608709508c08508308908d09408209308e088086,
    0x18d08d09608c00000018708718208209408a08e00001701300009409208508408f08308209308808909508d086,
    0x18608608200004800008e08308708d09508509308408f,
    0x28708700038718700007302500018708719609618208218d08d18a08a08b00000019009018b08b18908918508518408418308300005701c00009508808409308e08608309608508209409108d087,
    0x18c08c00006000008208d08e094093089087088085,
    0x18d08d18708718608618408418308318208200005800008f08d08708309408c08409308808509508a089086,
    0x18308308200000018c08c00000018d08d00003803002800008908808d08608508409508f08e087,
    0x18208200000018d08d00000018c08c00004003002800008f08809009508e089084093085,
    0x18e08e08a00004b00009208d09108b08608209609408e089084088,
    0x18e08e08a00000018b08b08d00002b02700009408a08709609509108209308608b084089088,
    0x18d08d00007000008308b08208908a094086088,
    0x18e08e18708718608618408418308318208200000018c08c08200005804800009508b08408308208c09009608f08a089088086,
    0x09208608308209608b088089087,
    0x18308308200000018308308200000018c08c00000018d08d00005803803002800009108808308d08908409009608f08e087,
    0x28808800038818800006f02200018708719509518d08d18308318208200000018408419009018708718608609200000018708700000019409400005004e04d03800008b08309609008a08508f089093086,
    0x18208200000018d08d18c08c18408419209200000018c08c00004003002800008d08209408809008c08508f086093089,
    0x18208218a08a19209209300001600009208f08508208b08308908e084095091090087,
    0x19209200001600009508a09408b08209208509108f087,
    0x19209200001600009408508409509108709208b083088,
    0x19209209300000019509509400001601400008d08608408c08209508308b08708f092091088,
    0x08609200000600008a082095085090091087,
    0x09509208208a08509108f087,
    0x09508a09208b083088091087,
    0x19209209300001600009408a09508c08b08308208609209108708f,
    0x08d08308a085082094092084090088091087,
    0x18a08a08209208500000600008d08208f08508a08b083094088091,
    0x09309508d09408308a08408f091,
    0x18208200000018d08d00000018e08e08200007803802800008508608409009408c091088087,
    0x18a08a08209208600000600009508b08209208509108f087,
    0x09408d09508909108709208b083088,
    0x08908808f084090087,
    0x19409418d08d18308300001c00009509409209108608d090084087089088,
    0x08c08a08b083096090092088084087,
    0x08909108f090084087,
    0x08209408b08909008f088085091,
    0x08808f089084091090,
    0x18b08b08300002400009609208408308c08208509408b089091090088087,
    0x19509518e08e00005c00009208d08a08908209409609308408308708c08f090088,
    0x18e08e08209308500000600009208308809108f087,
    0x18208200007000009508c08f088089085087,
    0x19409400000009308508618408408209200002400600008f08508308b08209008c094088091087,
    0x08d094085089088091087084090,
    0x18308300007c00008408c08d08208609408a090088087,
    0x18b08b08300000009318e08e08608508209200001400600009508309208208b09108f087,
    0x19309318e08e18b08b08300001400008608209408b08909108f087,
    0x18e08e18a08a09208508208600000600009308309008809108f087,
    0x18e08e18708709600007d00008708408609108d08908b088095082,
    0x19209200028a08a18e00038a18a08e00002c01600019009018c08c18308318a08a09600000018f08f18808819009018908909600000008d08a00006a03f03d02300008808608508409108a09508d08709309008c089082,
    0x19409418e08e18708700007d00008608308d08b087095091089085,
    0x08c08609308a087089095088085,
    0x09508509408408709208f09108d082,
    0x18a08a09400006c00009408608309508d08408708209209108b088,
    0x08408b08508308208909509108d088,
    0x08f08509308a08808609509108e087089082,
    0x18208219209208300000018708700000018608609408a00005303901300009209008f08d08308208908c08a085095087088086,
    0x18808818b08b00000018608609200000018a08a09600000008309408d08a00007302201f01300009508809209108c09309008e08a089087082,
    0x18808818208218e08e18708718408400006a00009409008908608809508b08309208508f091087,
    0x38918909000028908919000004503700018908918808818c08c18a08a18308308d00007300009208308c08509109508a088089086087,
    0x08c089091085090095086087,
    0x09509108708609208b08208f,
    0x09508e08808508209108709208f086,
    0x19409400007c00009508509108309309208b08608f,
    0x19209208200009509200019519200005001900018508518c08c18b08b18208218408400000019309319209218608618508508400006305805600009108809208a09509008f085087,
    0x19209208300006300009209108c095085089088086087,
    0x09108d08e08c09008508f095087086,
    0x09509409308d08a082086087092084091088,
    0x18208209400000018d08d08a00005403300009409208b08308208e093084091088,
    0x19509508308a00001300009509408b093092084089091,
    0x18a08a00019200009200003900800019509518e08e18c08c18608618408400006304000009309108a09209009508d08708f085,
    0x18308309509408200002400008a08409409109208309308b085087088,
    0x08308508909108e095086087,
    0x18508508300000018508508300000019609600000018208200007406c05004c00008f08508409409108708e08209209008d,
    0x18708708a00001b00009208708508d082093086088091,
    0x18d08d00007b00009409308308208509208e091087086088,
    0x09209108809308909608508d08e095087086,
    0x19109100000018b08b18308318208219609618e08e00006505000009609308e09508c09108808609208f085087,
    0x09308208e083088091092086087,
    0x18e08e00006300009509108c092093085089088086087,
    0x09308d08808309508908509409108e087086,
    0x38818808d28508500028808818d38518500005202a00018c08c18408418808818608608219209200000019209208208300000019509500007903402400009208c08208b08a08608509509109008f087,
    0x18e08e18808808d08a08b00000b00008808f084090087089,
    0x19209218408418208208300008408200018418200007201c00019209218908918b08b18c08c18808808300000018908918608618408419309318b08b00006c06b03d00008c08209508f09008a089088087085,
    0x09408608208f09008b088087089,
    0x19309319109118a08a00003d00008c08a08f088089084095090087085,
    0x09508f08808b082090089087,
    0x18308300038b18b28908938818828708718a00028b08b38918928908928808838718708a00005102b00018708718308318c08c18b08b18908918808800000019509500007c07b07400009008f08c09509208a091089085087,
    0x18c08c08d00000018408400000018708700000018a08a08d00007707607505f00009408309009508808b087091089085,
    0x09508b08608f088087090085089,
    0x08708808b095085089,
    0x38b38718c18b08b38918928708718a00028b28708c18b08b28908938718708a00004103b00018d08d18208218c08c18b08b18908918808800007b00008309608f08c085091090089086087,
    0x18e08e00002800009109008208d08608808f08c095085,
    0x09008e084082087092086089088,
    0x09008d08a082087092086088089,
    0x18e08e18d08d18c08c00003000009208d08908809108e09508608f090087,
    0x09408808609309608b08708a08f082,
    0x18d08d00000018d08d09418208208a00000018408409608e08d00005702700700009308b09008308508709608c08808908f086,
    0x09409108c08508f090093089086,
    0x19409418b08b18a08a18f08f00038d18d00028d08d00007f04300018b08b19009018808818708708f00003f03d00008509408b088091089087082090,
    0x18708708f00001d00008d08908f08a088084095087085090,
    0x09008a082086089087092084091088,
    0x28f08f00038f18f00005c03100018d08d19209218408418208218308300000019009018d08d18808818b08b08a00000018608600000018d08d00006c06b05802b00009208508e08209308909009108b088,
    0x18b08b18908918508518308318208200000018c08c18e08e08308200005402400008e08408309408608209308509208909109008b088,
    0x18a08a00000018c08c08a00000018e08e09400007f04f00f00009409108808b09609308909008e082,
    0x18c08c18d08d08a00002f00009608908809508708e09109308b082,
    0x18c08c00000018d08d18c08c18b08b18708708a00003f01f00009609509108808208908e087093086,
    0x19609618508518608618208208300000019509518a08a08f00005803d00009208408309008b08608209409108e088089087,
    0x09408808b082090087089,
    0x19309318b08b18808808f00001d00008f091088094087084089090,
    0x18e08e08200000018708708f00004401d00009308d08908209609408609109009508f08e088087085,
    0x09409308d08209508a088086087091089084090,
    0x19209218808818608618708719009008f00000d00008809508f089084087091090,
    0x08308208e095086093085089087,
    0x08309108e095085089093086087,
    0x18e08e00000019009008f00002400d00008409608c082094087088089090086093085,
    0x09508408909108f090,
    0x19209200005600009308a09408608f08d08b089096087091088082,
    0x18e08e09408208b00004300008e08708608209608b084091088,
    0x18308300000019609618c08c18708718408418208218a08a00000018208200007806804800009408308f08e08609608909008b091088,
    0x09009608e082086087092088084089,
    0x18308300000018208200000019609600007806804800009108f09008e088087092089084,
    0x08300000018208200000019409400007806804800009108f09008a09608b087086089088,
    0x18508500006e00009509308608d09108f08709608b082,
    0x09508608209608e088089087,
    0x18e08e18d08d18708718508518208218308300000018208208300005804800009508708508408309608e09008209309108f08b,
    0x19009018d08d18708718408400005800008608508408208909609009108f08d,
    0x18b08b18a08a18308318208218508500038c18c08708300028c08c18718300003701c00019209219309318a08a18f08f18408408500000018308300003002e02800009609208e08608209309008f088089,
    0x18508518308318b08b00000019209208400005605200009009208608e08708c08d094082,
    0x18208200005400008408e08908608808208f08508b096091090,
    0x18308300000018e08e18c08c18b08b18208208300000018208200000018208200007805805404c00008f08d08b09008c08208908e091085086094088087,
    0x18d08d00005800008908308208709108e096086088,
    0x18208208300000019409408200006c04400009109008f08508308b08d08908708609408e088,
    0x09108908808509608d087084090,
    0x19509500000018e08e08318208200006004c00008b08208808d08708508408c08a096086,
    0x18308300000018c08c00007004400008408208908808708d08c096086,
    0x18b08b00000018a08a08308200000018608600000018608600006005405204400009308b08908508f08d096086090] = some [] := by
  decide +kernel

-- p = 43, a1 = 2, a2 in [12, 21], 11 certified tuples
theorem c4 : mainCheck2 43 2 12 10
    [0x18b08b18908918608609518508508400038718708628208200028708718638218200006703400018708718908918308318c08c18508500000019309318608600006a05602a00008a09309208508908608f08b087096082,
    0x18c08c00039119118600029109108600005402700018908918f08f18308318508518c08c00000018808818908918f08f18708708c00018500008500005001500019609618608619209218e08e18208200000018208200007807607505c04c00008508608209009608b09108f087,
    0x18308300000019609619409418c08c18208218308300000018208208300007006c04c00009208608508209608b089087,
    0x09508e083082092086088089087,
    0x18b08b08308200000018c08c00000019409418608618408418208218c08c00004404003800009308b08a08508308408908808f08609608e087,
    0x18e08e18d08d18c08c00002800009008d08508308409108908808f08609608e087,
    0x09408408909108f090,
    0x09500000018b08b00000018608600007805805600009608c09308509208608f088091087,
    0x19409418808818508508409509008c00002900008a08509108208f08e087096086,
    0x08308f08d08c090089087094085093086,
    0x09408208608909108f090] = some [] := by
  decide +kernel

-- p = 43, a1 = 3, a2 in [3, 6], 250 certified tuples
theorem c5 : mainCheck2 43 3 3 4
    [0x19309300000019309300000018f08f08800000018f08f08800007607404504300008708509408409208308f08c,
    0x18b08b08708808f00000018b08b08708808f00002502300009008c09408a083,
    0x08e09409208d08608c08a,
    0x08f08d09208c08308b,
    0x08f08c08d08b08508a,
    0x08e08c08d08a08b083,
    0x08f08d08c09208608b,
    0x08c09408908308808f,
    0x09508e08f08c09408a083,
    0x18408418508500000018408418508500001a01600008609508508d08e08908f08a,
    0x08908308808708f08c,
    0x08908709008c094083,
    0x19309300028a08a08600038a18a18600007301a00019409418e08e18908918708719309300000018808818608619409418a08a18308309300008e00018e00007402500019109119509518808818f08f18b08b00000018b08b00007c06c06a05805700008d09108f08608c08808a094083,
    0x18e08e00006c00009609108708508808f08c08a094083,
    0x18b08b08718408418308308809500000018c08c09000004301700009008809508f08c08a094083,
    0x19009000000018f08f18808818908919009000000018b08b09000007f05f05700008709108f08e09208c088083,
    0x18b08b00000019109118708700000018208209508e08700000019209218b08b18608600000018908900007605f04303601f00008f08e09308d08809009508609408c08a083,
    0x18b08b08f08e08700002300008709008d09408a083,
    0x18408408f09509100002300009609508f08e08c09408a083,
    0x08708908308808f08c,
    0x18e08e00000018908908e00000018f08f08700007c07303300008d08708508909109208c08f088083,
    0x18e08e00000018908918808818d08d18208218f08f18c08c08e08700005c01300009508e08408309208a09108508708f08c,
    0x18508508a09400003100009608d08308508908808f,
    0x19309300028a08a28708728408408600038a18a38718738418418600003300a00019309318408418708718208218e08e18908900000018b08b00007c03c02700009508f08d08a08608208c08308908e09008b088094084,
    0x19309300008600018600007304a00018408418e08e18708718508519309300007c03c00008908308509409108f08808c,
    0x19309300000019109108700008600018600007304a00018a08a18908918308318508519309300000018908900007c06703c03b00009508e08709008909408f08508a08c088083,
    0x19309300000018908900038918938518528408428208208600028908928508538418438218218600003300a00019309318208218f08f19509518e08e18508500007c07b03c00009408908708e09008609208f08808408c,
    0x18e08e00000018b08b09008700005c00700009108e08c08808708a08508408908309408f08b,
    0x08f08800000018b08b00000019309300006104703c00009508b08708408f08a08508909009408c083,
    0x19309300000018808809109008700007c00700008708a09409008e09208b08f088083,
    0x08808508a08708f08c,
    0x19100009100005302a00018a08a18608618e08e18908918408400000018c08c00007c04700009608b08909108508a09408f088083,
    0x19309300003c00009509108808408708508a09408308f08c,
    0x19409418308309018b08b18f08f08408800006100009308d08508408c08a08708308b08f,
    0x19309300000018f08f00007c05300008708e09109208f08808308c,
    0x09608a09408408908708c08308808f,
    0x08908309508a08408708f08c,
    0x18e08e00000018808800007c06300009008308908c08f08809408a085,
    0x18308308600000019409409300006a01a00009508a08608508309208808708f08c,
    0x09308e09409009508b08908f083,
    0x28f08f08700038f18f18700003302a00018a08a18708718408418e08e18608609600001c00009409308e08809009508608908f08308c,
    0x19309318e08e18708700007300009309208e08c08709008908808f08b083,
    0x38518538418428208208600028508528408438218218600003300a00018a08a18208218f08f19509518e08e18508500003c00009309208e08808409008f08708308c,
    0x19009000004f00009208e08d08708409308309409108808c08a085,
    0x08e08c08d09508b09008808308508a,
    0x18f08f08e00003300009008409408d08c08509108708f08308b08a,
    0x18f08f08708c09400005100008c09508d09108f08b08508a,
    0x08f08c08808b09509008d08a083,
    0x08d09108c09508f08809008a08b083,
    0x18708700000018908900004f00f00008708608208508b08d08909008c094084,
    0x18908900000018308308600006f03a00008908209308d08308a08809108c094085,
    0x18408409508e08800006300009208309408808508409109008708a08c,
    0x18408408509300000a00008609508a08408709108c,
    0x18708700000018e08e18708708200006f04f00008d08809408508409509008c08a083,
    0x08309400005100008a08808908508709008c,
    0x08508808409109508b08f08a083,
    0x18208200000018308309508908f00006003100008f09609108908e08c08a085094083,
    0x09508308509008c09408408a,
    0x08709508908508309008c094084,
    0x19509518508500000018308300000018608600005c05203e00009308e08908a08408808d09008708f08b094083,
    0x18808809108700002700009508a08708508408b08909008c094083,
    0x18508500000018308300005a05200009309008408d08e08808f08a09408b083,
    0x18f08f09008700000018308308609300002701a00009609508808708c08508a09409108b083,
    0x18308300005200008509408308e08708f08d08c08a,
    0x08e08408308709408508f08c08d08a,
    0x09409308808608408308b08d08a08708c08f,
    0x19309308600007a00008d08b08608508408308709408c08a08f,
    0x18f08f08700003700009608f08709008c08b093094083,
    0x09608e08d08908708f08a08809108b083,
    0x08709008c09408a083,
    0x09008e08c08709509408b08f08a083,
    0x18308309400000019509518508500000018608609200000009308209608600006102c01e00a00009509408609008908b08e08a08d08708f08c083,
    0x19609619009018f08f18808818708700007f00008f08b08809508a08d09009408c089083,
    0x08809009508b08f08a083,
    0x08808508b08409508a08d09008908c08f083,
    0x08b09509008f08c08508409408308a,
    0x08d08908808708409008c09408a083,
    0x19209218d08d08200003f00008d08708b09509409108c084083,
    0x18b08b18808800000018908909000004f00f00009008d08e09208608c08909408a083,
    0x18908900004f00009209108f08d08b08209408e08c08a088086,
    0x19509500005400009108708908409408509208c08808308f08d08a,
    0x08e08709118208208809500000018908900004300f00009409008e08c08f08609308908d08a083,
    0x19009000000018d08d18c08c18b08b18708709000000018f08f00000018b08b00007006f05b04f00009408c09309108508f08b08609208a08d088083,
    0x18708709018908918808800000f00009209108f08c08908a094083,
    0x18c08c09000000f00009008808209309208708e08f08c08908a08608d083,
    0x09208a08509008d09408408e089,
    0x18b08b00007f00009008d09308609208e08c08908a083,
    0x09309208208808508909008409408708e08d08a,
    0x18a08a00000018c08c18908919009018208218b08b18808800007106f00009609208d08808709409108b08908e08a083,
    0x08e08c08909208209408d08608a,
    0x18408408f09508e00001300008f08e08209408508408c09008908d08a,
    0x19109108700000018e08e08700000018c08c00006704f04700009008d08b08608808708e09409208a08508308f08c089084,
    0x18708719109100000019309300000018908900007706c02700008f08c08a08209008609209408e08908b088084,
    0x19309300000019209209600006c01e00009308509409209108d08608c08a08908f088,
    0x18d08d19109108700000019509500000018908909100000018408400006702c02b01a00009409309208309008b08608d08e08c08a08908f088084,
    0x18908909100000019009008700006b03700009409209008a08b08608e08c08908f088084,
    0x18408400000018a08a19309309018608618b08b18f08f08408800007a06100008508408309208708d08a08808908b08f,
    0x18508508608408300006200009208708c08a08608509508908808d08f,
    0x38218229409408f00028208239419418f00004f01900018b08b18908918808818208208719109100000019009008708d00000018a08a00005703d03900008f08c08709108b08908e08a094085083,
    0x18b08b18a08a18908918808809100007b00009509008908809308e09208a08608c,
    0x19309318708700000018b08b18808819009018f08f18c08c08700007b03700008d08a08608e08b08709409009508508808f08c084,
    0x18908900000019009009118908908700000018308309508f08900003b01701300008d08908e08b09208a08609408f08808c085,
    0x18f08f09508808900000018608609200002301600009508e08b08909308a08d08608f08c083,
    0x19309308308a08900006100009308309008908e09508508608f08c,
    0x09208e08c08708608408d09509008b08508a,
    0x18f08f18808808900000018808818708719009018a08a18508509408408c00000018308318b08b18608608408500002b02901200009008f08908e08c08409208d08608b08a,
    0x18e08e09108700000018a08a08608300004702a00009608d08808308a09208c09408908e084,
    0x09508608708808908a08409008c,
    0x18708709100000018608600006703e00009208208708509008408d09308a08e089,
    0x08a00018a00004d02400019209218708718408418608618208200000019309300007001a00009408c08808a08d09009308408e089,
    0x18608609200001e00009509208b08409308509008908308f08d08708e08c08a,
    0x08809408608508409308709008c,
    0x18208219209218d08d00003f00008b08f08a09508d09108e089084,
    0x18808809500000018308308500005403a00008708209008808e09408f08309308a08d089,
    0x09409208a08e08f08908c09308d086,
    0x08a08b08809308d09108f089084,
    0x18208200000018a08a00000008508300005003901200009608f08808708a08508608b08908e094084,
    0x18208200029609628f08f00039619638f18f00006700900018808818908918708718208219109118b08b00000018a08a00007006f03900009609209008d08708508409408b09108908a08e088083,
    0x19109100000018a08a08908f00006f01900009509108608b08808f08309608a08509408e084,
    0x18608609200001600009608b08908f08e09208d08608c08a,
    0x08908608b08509008c09408408a,
    0x18a08a08800000018408408600007105200009608f08b08709508508308a09408d09008c084,
    0x18408409518508500000018608600000018308308500000018b08b00005a02e02a02700009509409008709208d08508408f08e08908b08a093083,
    0x18308300006a00009409309008508408c08708f08908e08d08a,
    0x18508508400002a00008509408608e08708f08d08c08a,
    0x18a08a00007100008908708608408c08d09508a08508f,
    0x18608600001600009508908708409008f08d08209408b086093083,
    0x19009018808818508518408419409400007900009109008f08808708909208e08a08b083,
    0x18a08a00028608600038618600007704200018e08e18508519309319209208200000019009018f08f19109118e08e08200000009409300007903803701200008f08d08908708c08b09309408409609108808e083,
    0x08709009408d08608c08a,
    0x18408418508500000018408418508500002e01e00008d08709608e08908608b08f08a,
    0x08a09208909308608f08e08708d08c083,
    0x18408418508500000e00009409008d08709508e08608b08908f08a,
    0x19009018208209418a08a08900000019009018208209418a08a08900005103100008e08708f08a08d08c086,
    0x18e08e18808818708718208200000018708700028208200038218200006f02400018708718d08d18408418608618308309200005004f04e00008f09509008c08408d09408b08608a,
    0x09208509308908308608708e08f08d08c08a,
    0x18a08a00007100009308608409508308909008d08c08a,
    0x18308319309318a08a08800007100008808308909508708f09008d08c084,
    0x08909408f08c08308b,
    0x18c08c00000018c08c00005905500008d09408708a09008308b,
    0x08708f08809108a08b083,
    0x09609108f08808d09208b083,
    0x09008f08b08809108d092083,
    0x18b08b08400000018c08c08500004a02a00008a08909609108808f08c08308208d09208b087,
    0x09509109008f08808d09208c083,
    0x18808818508508400006a00009208d08809608c08a08708f08b083,
    0x19409418508518608618308318408400000018808809000006c06b00009609008e08c08608208808b08308f08509408a087,
    0x09008f08b09609108708e092083,
    0x18808809008f00000019309300000018a08a18508518208219309300004b04003f00009008e08c08408208d09209409108808b087083,
    0x18308300000018808818508518408418308300006a02a00009508d08708609209408408808c09008a,
    0x18308308400002a00009508f08408308e08709108d08a,
    0x08e08709008b08d08a095091083,
    0x18408408500000018908908500000018208200000018308300007a05e05805600009008908609608d08c08309208e08a,
    0x18508500000019309318508518308308400005e05a00008e09208d08a08808f08709408b083,
    0x09008b08a09608e092087091083,
    0x08d08908f08c08308b,
    0x08c09008d09208308b,
    0x18b08b09509008800004300009408d08808f09208208908508b08c,
    0x19409409600003e00009609108908208f08c08509308a08d08308b,
    0x18308309500006300009008908308208509408a08f08808c,
    0x09008508908f08d09208308c08b,
    0x09108808f08408d09208308c08b,
    0x19609618408409300000019609618408409300004e02e00008309408a08508808f08c,
    0x09609008f08d08a08c09308308b,
    0x19309300006e00009508d08408a09408308b08f08c,
    0x09409008f08d08c09208308b,
    0x09008d09208808f08308b08c,
    0x09609008908d08f08c09208308b,
    0x09308a08d08908308b08808f08c,
    0x09109008908709408208d08c08509308a08308b,
    0x18d08d09300000e00008a08d09208308808b08f08c,
    0x09108d08908808f08c09208b083,
    0x09309008d08908808f08b08308c,
    0x09609409208c08608508209108d08908f08b,
    0x09409208408209108d08908308808f08b,
    0x18c08c09400000018a08a09600005901e00009609208d08308a08708608908f08b,
    0x19609600000018708708e09000000018c08c00000018c08c00006005b05905300009609208d08a08c08f08908608b,
    0x08709008d08b08508a,
    0x18808808e08909100000018808808e08909100001300b00008c08d08a08b083,
    0x18608618d08d18e08e18408418208218908900002e00008d08a08608809509408708408c090,
    0x18b08b18508509608609209400001200008e08a08508308908d09209409008408c,
    0x08508b09508408c08808a090,
    0x18d08d08a08b08800005100008b09309509008408c,
    0x19009008900006700009208e08a08908d08c09408708308209308809108b085,
    0x18c08c09400000019009008900005902700009408e08808d08b09208708408309009509108a085,
    0x08608c08408808b09508308a090,
    0x18c08c00000019109108900005900700009409208d08908f09008708508809108a08b083,
    0x18d08d00004d00009609108f08908708509008d08308a08b,
    0x09608708808508f09108d08308a08b,
    0x19109118908918208218508518308309500000018408409518308308500005405200009008409408308b08d08c08a,
    0x09609508e08308c08d09008b08508a,
    0x18808808e08700004b00008f08e08b09508d08408a09008c088083,
    0x18608600007e00008908508409508c08b088090,
    0x19209218408418708718c08c18508508600005e00008509208d08908708309008b,
    0x18a08a18508518908918e08e18208200006000009108908808f08a08409208c08d08308b,
    0x08b08f08c08d08508a,
    0x08708f00000b00009108708c09408d09308308b,
    0x09209009309609409108a08308b,
    0x09508b08408308508f08c08d08a,
    0x09609409109008f08c08d08308b08a,
    0x09208e08908409008c08d08a08b083,
    0x08d09609008b08508a,
    0x19609619209208600002e00009509208e08908c08d09008b08a085,
    0x09409109608d09008b08508a,
    0x08908409208308f08c08d08b08a,
    0x08e08d08c08708f08809108a08b083,
    0x08f08809508908c08d08a090083,
    0x08b08409508908c08d08a083090,
    0x18808809108f08700000b00009609409108f08c08d08a08b083,
    0x19009018a08a18908900000019009018a08a18908900002701700008a08e08909208d08708809108b083,
    0x09608f09108d08a08b083,
    0x18e08e00000019209218308318508518408408600003002e00009509208a08909008808f08d08c08b083,
    0x18708708e00006b00009409108e08d08c08808508a08b,
    0x08908808f09508a08409208d08c090083,
    0x18208209609208500000e00008908709608f08d08a08609308309108b,
    0x18f08f00000019209200000019009018908918808809600029309318b08c00039319308b18c00002a01600019009018408418c08c18a08a18608619409400007f06a03f03d00008808708509008908609208309408c08d08a082,
    0x18808808908f08c00001500008f09108308808b08208a08d,
    0x18508500006800009209008f08308a08b08809108d,
    0x18908918708709618408409000000018b08b08908800000f00700009308708409109008e08d08208a09408808c086,
    0x09208308608a09409008d08c089082,
    0x19309318508518308318208218408400006800008e08908609108808308d08209409208a087085,
    0x18a08a00001d00009109008809308f08608908e09208308708c08a082,
    0x18908908f08800000018908908818508509108709500002702300009209108e08409008308208a09408d08c089086,
    0x19009018f08f00003f00009208408309408b08209008a08608e08d09108908c087,
    0x18b08b08400004600009508509108f08c08a08808908b09208208d,
    0x18508500007800009008f08c09209108908408d,
    0x18408400000019309308400000018b08b08800007e06606500008d08a08908c08808708f08b086092082,
    0x18408400000018908918808818608618308318208218408400000018808800007006806700009008c08d08a08909409208f08808b086,
    0x18908918808809000000019609618408409400006f03a00009109008b08808208f08908c08a08d086092083,
    0x18f08f09000000018808808f00006f04700009409008e08b08a08308509108c09208d088086,
    0x18608618508518308318208200005800008e08b08208f09208808608a094085,
    0x19109100009518900019508900005001900018508518e08e18908918208218408400000018308319209218608618508508400000018508500006f05805601600009508c08b08f08e08609208d08a087085,
    0x18b08b18508519309300002f00009008e08608208d08a09208509409108b088083,
    0x19209218608618c08c18908918f08f18408400000018808818908909008f00004801700009208f08b09109008209508908e08a08d08c087086,
    0x08608e08908709109509008d08b08a083,
    0x18508500003e00009008f08908708e09508b08a08309108d,
    0x18f08f08900000018508508400001f01600009509008c08908f08b08708208d08a,
    0x18a08a00003500009608b08a09508708e09109208d083,
    0x18408409608f08900000f00008408209508a09008908c08e08708308d,
    0x18608600002e00009208308908809008c08608708d094082,
    0x18608618308300003e00008508308e08709208608c08908d094082,
    0x19209218b08b08f18408408809108700002300008209408a08c08d08b084090089,
    0x19609609518308308208608500002200008508b08c08909108e087,
    0x18b08b08f00000018308309400004702a00009609208f08708608509108d08908a09408808b08e083,
    0x18608609300000018308309300000018b08b00005601e01600009008e08809609309108d08908f08708308508209408b08a,
    0x19309300007000008f08509208708908e08d08b083,
    0x18f08f00007f00008d09609308e09208a083,
    0x08d08e09208a08b096091083,
    0x18b08b00000018608609400002701200008f08d08e08808208908609109208a08b087083,
    0x09008708608509609208e08908b08a091083] = some [] := by
  decide +kernel

-- p = 43, a1 = 3, a2 in [7, 21], 74 certified tuples
theorem c6 : mainCheck2 43 3 7 15
    [0x08709208908f08608b,
    0x18708700007f00009408e09009508c09208308b085,
    0x18808809508900000018a08a09609400006301600009008908608308f08a08d08c092088082,
    0x09008f08308c08508909308609208208b,
    0x08408309208508f08c08a08b08d,
    0x19209208308b08a00006100009508408308a08909008d08c,
    0x18f08f00000018408400000008e09000007b01600700009408d08808308e08409108c09208b089082,
    0x18408400000018b08b08808900007602300008a08808409308508908f08608d09208c08b082,
    0x08a08d08908f08608b,
    0x18a08a00000018c08c00002e02a00009509408509108408608b08d08c092082,
    0x18408409609400000e00009408908808309108208c09208b08d084,
    0x09408808508209108908608c09208408d08b,
    0x18800008800006e01100018d08d19309318508518408418308300000018b08b00007e03300009008f08408d08b08808608c092082,
    0x09309109208d08c08a08b088086,
    0x19209218c08c18408409518208218b08b08508600001200009409108608508f09208d08908208b,
    0x18c08c00001a00008608c09208408909108f08b08d,
    0x18708718508518408418308319209218208200000018c08c00006c01b00008f08c08208809208b08408a09008908d,
    0x09409108a08808f09208d08908208b,
    0x08508909108c09208408b08d,
    0x19409400000019409400000018b08b08600000018b08b08600006e05e02201200008609208c08d08a08708b08f,
    0x18a08a08d08c00006100009109008908f08a09308608b,
    0x18408400000018608600007e03200009509309208308f08908b08d08c08a082,
    0x08908709208f08608b,
    0x18408400003e00009008908808a08d08c09208608f08b,
    0x09308a08d08308508908f08b,
    0x19409400009600019600007e00200018508518608618408418308319409400007e07d00009308908d08a08c08808b08608f,
    0x09008f08c08a09308608b,
    0x19409400003e00008808608508308908a09208d08c08b08f,
    0x08e08908808608508f09208a08d08c08b,
    0x18308319209218d08d08e08708a00000d00008308508808908f08b,
    0x18208219309318b08b18708718a08a00008d18800018d08800007e02100018c08c18608618408418308309400000019009018808818d08d18c08c18a08a00006b05e05d00009609109008509308a08908d08c08808b08f086,
    0x18f08f00029409428808800039419438818800007d00100018b08b18708718f08f18308318c08c18a08a00000018408400007f07d01600009508e08608508408308c08a09209008808908d08b082,
    0x19409419609600000018708700000018408400005803f01600008e08808509008209209509308b08a08d08c084,
    0x08b08808708409308308d08a08908c090,
    0x18808818708718f08f18608618d08d18c08c00000018408400007d01600009508d08808508308908b09208c08a084090,
    0x18408400038d18d00028d08d00007d04300018b08b18e08e18808818708708f00000018608619409418b08b18a08a08f00000008908700005603f03d00700009409208c08309308508708d08908b08208809008a,
    0x09409308d08b08808908a08409008c,
    0x08e08608508309509208b08809008a08c084,
    0x18408400002600008808708409608308b08a095085090,
    0x18c08c08400000019409419609618208200000018708708f00000008e09108908700004202801f00700009408708409308209508d08e08808b08c08a085,
    0x19009008f18808808908700000700008e08c09309208b08a083,
    0x18e08e18c08c18708700006d00009108f08b08608508409509008a08908e08d08c,
    0x18808800000018508500000009108900004703e01300009008f08e08309109508d08c08b08a088084,
    0x18d08d08c00000008e18808808708908f00005500700009108908f08c08d08308a08b,
    0x39119118e00029109108e00001b00800019609618c08c18a08a18408418508509400001e00009608508a08909308f08c08409108b08d,
    0x18c08c18408409318508518a08a08609200002200009508e08608c09209008b08508a,
    0x18208200000018f08f19509500000018a08a00006c03e03900009608d08508408909208c08e09108b08a088083,
    0x18e08e00000018408400002802600009308e08609508809208a09008d08c084,
    0x18a08a08800007100009308609609508508408308b08a08c08d090,
    0x09008908608f08c09208508b08a,
    0x09308409508a08508f08c08d,
    0x18808809109608e00000700008e08c09208a08b083,
    0x18b08b08a00000019309308200000018f08f19509518408400000008508609409300004903401e01200008f08708408c08a08809309208e09108d083,
    0x08409308308a08909008c08d,
    0x18808800000018208219309318808800000018e08e18708718408400000018408400000018608609608f08700007b07903002e00700009609109208508908c08f09308d08a08b083,
    0x08b08a00006100009308308908408e08c08d,
    0x18a08a00000018408409209400007d00a00009609108a08d08c09409008408908e08808b082,
    0x18f08f00000018208209609209400007f00a00008808709208e08b08d08409009308a08c089082,
    0x18608608308500000018408400038e18e09428808800028e08e19438818800007d04100018708718f08f18c08c18b08b08318a08a00006a04a03d00009409308308a09208b09008908e08c084,
    0x08f08c08609108808908209409208408d08b,
    0x08c08809209608e08909008d08b084,
    0x18308300000019409400000018a08a08300007e07606600008908708f08b09608e08d08c086,
    0x18508500000019209218c08c18808818408418208218b08b08508600006e00a00009208a08508708909108d08609308208b,
    0x18a08a08500000e00008a08c09608408909108f08b08d,
    0x18e08e09609208300000600008f09608808409408e08908d08208b,
    0x28208200038218200006103800019009018908918408418308318708700000018808818a08a18b08b18908908700000018a08a08300005805700e00008f08c08a09308408e09008908d,
    0x09609108c08908e08408b08d,
    0x18308300002e00008908809308508c08a08f08709208608d09108b,
    0x18308300000018708709000006e03700009408408c08808709109608f08d08b086,
    0x18e08e18808809509008908f00000b00009408d08708509108808908f08308a08b,
    0x18308309400005600009409308908509108b08f08808708409608c08d08e086,
    0x18808800019308300009318300003501c00018a08a18f08f18708718208218508500000018b08b18a08a18408418308308500007b03002e00009208409108f09308d08908b08a083,
    0x18d08d00000018308318a08a08500000018b08b08609300003901601200009409008e08a08508309109609308908408d08f08b,
    0x28808800038818800007404100019009018e08e18908918408419109118d08d08200000019309318c08c19209219009018a08a18408418308300003402e00008608508309409308409209008a08e08c088091089] = some [] := by
  decide +kernel

-- p = 43, a1 = 4, a2 in [4, 11], 211 certified tuples
theorem c7 : mainCheck2 43 4 4 8
    [0x38518500028508500007101e00019409418908918308318708718608619309300038518500028508500007101c00019409418908918308318708718608619309300000019409418a08a18908918308309300006e06c06a00009508508a09408308c088,
    0x18d08d19109100000018d08d19109100005605400008609308c08a08309508408e088,
    0x19609618708718408400000019609618708718408400003603400008608c08508408a08e095089083,
    0x18d08d18708718608609200028208200038218200006f02400018708718508518408418308318208218e08e09200028208200038218200006f02600018708718508518408418308318208218e08e09200005004e04c00008b08608e09508f08508908a,
    0x28408400028408400038418400038418400007907501a01600019409418308318908918608609300000018a08a18e08e18808818508519409418308309300000018a08a18e08e18808818508519409418308309300006e06a06600008a08509409108308c088,
    0x28a08a08600038a18a18600006901e00019409419009018608618a08a18308318908909300028a08a08600038a18a18600007101e00019409419009018608618a08a18308318908909300000018d08d18608619409418a08a18308309300028c08c18500038c18c08500007a02b00018608619109118f08f18308318b08b00028c08c18500038c18c08500007a03300018608619109118f08f18308318b08b00000018808809008c00000018808809008c00007606e06605404c01300b00008408d08209508608808a094083,
    0x19409418a08a18708709300038518500028508500006900e00019409419609618608618908918308318508500038518500028508500005900e00019409419609618608618908918308318508500007606605600008708409508509208308c088,
    0x19409418908918708718608619309300028408400038418400007902e00019409418808818a08a18308309300007605600008b08708209308a08509508308c088,
    0x18608618e08e09300000019109118708718608609600005603f00009608f08d09108c08508709408a08b088083,
    0x18d08d08718a08a08e08409400003100008a09308b088095083,
    0x08a08709409208c095088083,
    0x19409418608618308319309300000018b08b00028408400038418400005900e00019409418208219509518e08e18908909300007606c05600008a08608908e08708409508f08c088,
    0x19409418a08a18708718308318508500038518500028508500007902e00019409418d08d18608619509518908909300000018a08a00007605603600008e09208d08708208608b095084088,
    0x28608628308300038618638318300028608628308300038618638318300005904e03902e00019409418608618708718308309300000019609619009018508519409418a08a09300000019609619009018508519409418a08a09300007605603600009108309208e08408c088,
    0x28408400038418400007900e00019409418a08a18608618308309300000008309500000018d08d18708719409418e08e09300000018b08b00007606103602c00009608908708609209508c08308208a09408408e088,
    0x18a18600008a08600004e03900019409418908918608618308309300000018d08d18708719409418a08a18508500000018408418308318f08f18c08c18208218508500007603602c00008d08608409608908708509108309408a08c088,
    0x28408400038418400007900e00019409418a08a18908918708719309300000019109108700000019409418808818e08e18308309300007606303600008b08209108c08a085094083088,
    0x38418400028408400004e03900019409419209218e08e18708718508500000018b08b00000019409418a08a18908918308309300007606c03600008d08908f09508608c08808a094083,
    0x18a08a18608619409419109118908918508500000018f08f18b08b18808818408418508500038518508608a00028508518618a00003900e00019409418208218f08f18a08a18308309300007606c03600009608908209308f08509509108c09408e08a088083,
    0x19409419009018a08a18608609300038518500028508500007904e00019409418808818508518e08e18308309300007603600009208e09108308c088,
    0x18d08d00000019409418e08e18708718608609300028408400038418400003900e00019409418208218a08a18908918308318508500000018b08b00007807603602c00009008908709408e08208f08b08508a088095083,
    0x19409418a08a18908918308309300019108a00009118a00007904e00019409418f08f19509518e08e18508500000018f08f18808818408418308318b08b18508500007603602c00008a08608908708409508f08e08c088,
    0x28508500038518500004e03900019409418f08f18e08e18308319309300000019509519409418a08a18908909300007603600008209508708508b08609408a08c088,
    0x28408400038418400007900e00019409418708718608618308318508500000018b08b00000018d08d19009019409418e08e09300000018e08e00007606c03601600008408909208309108e09508f08c088,
    0x09308d08509108c08a08708308b08f,
    0x18308319509508608208500000600009208409108708c08f,
    0x18b08b18708718308308508408809500006100009609309108c08b09508808a09408f083,
    0x18d08d18608600000018c08c00000018308308208600001600c00600009609409308a08708408f08e08608808908c095083,
    0x18708708d00001700009208a09608e08c08909108b088087083,
    0x19009018208218508500002c00008d08a08608908408708c08f095083,
    0x18608600000018f08f18908918c08c09600000018c08c00000018c08c00007c03c03b01f00009409308d08908408c08f08808508309508a087,
    0x18408400007c00009609408c08d08708e08308a,
    0x18408400003c00009608c08309508508f09108d08a,
    0x18708700000018808818c08c18708700007307100008d08b08608408809509408e08f08a083,
    0x18208209308600001600009309209108708d08b09408f08a08e083,
    0x08408708d09408308e08f08a,
    0x09308608308b08e08d08a08708c08f,
    0x18408418b08b19309318908919609600002c00008f08b08408e09508d08609408308a,
    0x18708709600001f00009608d08a087089095083088,
    0x08808f09008408708c,
    0x19209218d08d18a08a18708718908918408400000018b08b00005e01400008b08408909608a08e082091094083088,
    0x09609408a09509208b08408e083089088,
    0x18508518408418f08f18c08c18b08b18308300005400008e08d08408709508a09408608b089088,
    0x18808808509500000018708709608d00007100f00009609108a08409208f08b08e089088083,
    0x18d08d00004f00009609008a08308808d08909508c087084,
    0x28808800038818800007704100018808818708718408418f08f18c08c09200000018d08d18608618508518408400003701e00009308a08409608d08908508208708b09409008f08808c083,
    0x08f08e09008808708908308c,
    0x08e08308b09508608c08f089088,
    0x18708700005b00008f08d08c08a08308b093082094091088085,
    0x18b08b18208208619409400000019009008b00005405300008809008d08f09508908408c087,
    0x09218b08b08d08208c09000000018708700004301b00009308d08b08208c09408908708808a085,
    0x18608618708718408400001c00009008d08708608508408b08809508308a,
    0x18708708d00000019609609200005704c00009308409608308508f08208709108c094088,
    0x18908900000019209218d08d00000018708700007706c02b00009408c08509108a09608809308308208e08f087,
    0x18a08a09218d08d00000019009000000018708708d00000018508500006b03702701600009208e08909308308d08a09408208808f08c087085,
    0x18208218608619409408b00002b00009108b08e09508408a08808508908c087,
    0x18c08c18608618d08d18708700007c00009508b08309408508c08409609008808a,
    0x18c08c00000018e08e00000008209600006c01600700009309209108a08e08208d09408308f08b087,
    0x19209200029509538e18e28b08b28308308500039519528e08e38b18b38318318500005300a00018408418708719209218608618f08f18308300000019409400006005c02a00009409308d08c08608408308f08e08a08809608908b087,
    0x09309108408208e08d08708a08f088094083,
    0x18608600006000009509308a08d09108808c087083,
    0x19009018808818408418b08b18308300000019409400005c02400009408c08b09108f08e08308509608708a,
    0x09108e08c08808708609509408b08f08308a,
    0x28208200038218200006b02600018708718d08d18608618508509200000018408419509518f08f18708709200000019409400000009608600005004c03400600009509108c08509008308609608908e08f08b08a087,
    0x18d08d18708718608618508518408409200005c00008c08808309609008f08508a089,
    0x19209218208208c18808808b00000019209218208208c18808808b00000b00700009408a08e088095086082,
    0x18d08d09008c00000018d08d09008c00000b00700008908a08608208e095083,
    0x08709208b095086082088,
    0x18308309408a00000018308309408a00005104900008e08608809508c089083,
    0x19309318208218308319409419209200000019009018c08c18b08b18608609600008c18b00018c08b00002c01800019009018308318a08a18908919409400006a03f03d00008c08909308608808e08a083095082,
    0x19509509300004a00008708309208e08408b086095082088,
    0x19509509300000018f08f08c00004a01700009208c08808408308d09108708508609308f08a095082,
    0x18708718e08e18508500006a00008908509308a08308b086088095082,
    0x08e08c08708408a08609508d09208508308b088,
    0x09408b08708d09508a093088083,
    0x19509500000018f08f18e08e18908900000018d08d08708e00002a01d01900009609309008b08808408d08908a08608e082095083,
    0x19509509300000018e08e08709008c00004a02300008c08a08708b08408f08e088086095082,
    0x19509500000019009000006a04f00008608508409609409208308c08708e08a089082,
    0x18e08e08d08700000018e08e19009008709208208c00004b04300009609409208608b08f08809508508308e08a089,
    0x08f08c08609308308708508209508e08a088,
    0x09208808c08309508708e08a089082,
    0x08708408808a08608309508e08c089,
    0x08a09308b095086082088,
    0x09109408c08a08e086082088,
    0x18708719109118c08c00000019509509300000008f08508309500000018908908b00007306a06100700008c08709208b09508408a09408608e088082,
    0x19509509300006a00009309108d08709208408f08c08908e09408608a088082,
    0x19109108d00006300009108b09508a09408e086082088,
    0x08809308c09508f08e09408a089086082,
    0x09108c08f08b08909508809408a08e086082,
    0x18d08d19109118408418308300002a00009409208b08608a08709508c08408e088,
    0x19509500002a00009409208308d08908408e08608f08b08209508a088,
    0x08b08708808a08e08c08208f095086,
    0x08a08c08509308209508b086088,
    0x19509519109118908918608618408418308300000018208218608608508300006a05200009209108a08708b08608508308408908c08f09508e088,
    0x18208209508608300002200008c09108608e09308b08708a08208f,
    0x18a08a18208209609008708c00001300009309208a08408d09108709508c08508f,
    0x18b08b18708718308308508408809500006100008c08809508a093089086082,
    0x09308b08308e08208c08a08808909508d086,
    0x09208d08608c09108708a08b08808908e083,
    0x18308318208209609008708c00001300008c08a08708e09508408d089088,
    0x09208808f08c08908a094086082,
    0x08f08b08909509408508a08e088083,
    0x09508a08609408b085088,
    0x09608208709508f08908e08a08c086,
    0x18d08d18708700000018a08a09400006b06900009208308508b08908408609508f08e08a,
    0x18c08c00000019409400004802c00009609008b08908509308f08a08e08208c088095086,
    0x19509518308308800000018908908809308308a00007105100009509208208508f08808408c08e08708a08d089,
    0x18a08a00000019509518508508400000018f08f08808900004d01601500009609309208508408208f08608c08e08908708d08a,
    0x18a08a09400000009219109108208708c00006902300009208708d08c08a09508508f,
    0x19109100009518900019508900005001900018908918508518608618208218408400000019509518f08f18e08e18508508400006f05805600008e08308d08c08908a08709508f085,
    0x09208808d08c08708909508e08a094083,
    0x18f08f18c08c08700000018508508408f09500003303100008c08b08809009608d08708a08608209508e083,
    0x18408419309318808800000018408419309318808800006d05d00008809409308d09508608a08c089083,
    0x09609208908708c09508608208a08e08f083,
    0x09108d08608808409508a08708e08c089083,
    0x18a08a09400006900009408b08808708608208d08408e08a085095089083,
    0x19309319609618208200000019309319609618208200004802800008209009608a09508e08f08c086,
    0x09308808208e08d08c08a089095086,
    0x19509508500005200008708508209609108808908309508608e08f08c,
    0x18e08e00000008218808809208608708c00006902300009208808608508d08a08408e095089083,
    0x08508608a09508408d08c089088087,
    0x18608600000018f08f09618c08c00006001f00009408c08a09508408208b08908d09108e088,
    0x18608600004000008c08808e08408b08d08309508a089087,
    0x19609618b08b18808818908918c08c00000018908908c00006f02f00009609408d08c08608b08909109308808e08a083,
    0x19609600000018908900004000f00008c08b08d08908409108809508a083,
    0x18408400003e00009609208c08708209009508f08508d08a,
    0x18508500000019309318308318208218b08b00028808800038818800006d02300018a08a18208218f08f18d08d18908908b00007605004f00008f08308608c09108409508e08d089,
    0x08508f09108908a08d08e08c087,
    0x08b08308208808c08508d08a08909508e087,
    0x18808808518308309500000018308300000018208209308608300005203a01200008409408f08e08308808d08709308a089082,
    0x18f08f18b08b18808818908909000007700008d08909409308808708308e,
    0x09208808408c08708609308d08908e08a083,
    0x18908900000018708700006703b00008808308209209108f08e08708c08908a08d086,
    0x18908908b00000018d08d08c08708e00004702900008c08608d08509108b08409508308a089,
    0x19509519309318408418208219009000028c08c18f08200038c18c08f18200003a01000019509518e08e18f08f18d08d09000003803700008908708609008f08c09108d08308e,
    0x19109100000018408400000008d08700006303e01300009609508c08209108d09008e09408a08f085,
    0x08608d09408e08708208a,
    0x38d18d08200028d08d18200002b00800018908918208218608618508518408409300002e00008608408508709408e08908c08f08d08a,
    0x09208609108408c08d09508a08508f,
    0x19409418d08d18908918508518408400004000009609408608209108a08b08908808708e,
    0x28208200038218200006b02600018608618708718f08f18508519209200000018e08e18708718608618308309200005004c00008c09508209408708d08e08608908a,
    0x18d08d18708718508518308318408409200005c00009508608708c08409408508908a,
    0x19409418208209108d09008700000700009608f08e08208308409008808708b089,
    0x09308308208908709408a08808c085,
    0x09008b08609608309408908f08a08e088085,
    0x18a08a09400006d00008c08609008e08808b08f083089,
    0x09308309408608208c08a08708808b089,
    0x19409418208209108d09008700000700008209008808f08708c095085,
    0x19509508400000019109109000007203700009208b09609108209308c09508a087089085,
    0x09008e08608808b09508f083089,
    0x18908900005300009008b08908a09408e086082088,
    0x09409208a08708408308e08b089088,
    0x18408408e09408a00000d00008709208608b089088,
    0x08d08609508a08308e08b088089,
    0x19509500007e00008708f089090096088086094082,
    0x09608f08d08209409008608b08a08908e088,
    0x08209408608b08908a08e088,
    0x19409400000019009018d08d18a08a18708700002802700009508608408d09008708b08a08e089088,
    0x18408400000019309300000018308309500007e05e05a00008709208f08c08808608a094082,
    0x18d08d08700000018408400000018f08f00003f03e03d00008608209308808f08e09408a089083,
    0x18b08b18808818a08a18908918708700007d00008f08d08309509309009608a08209408808c086,
    0x38718700028708700004c01700018808818408418208218308319109100000018b08b18a08a18908918808809100005e05d00009508e08a08709008f08908808608c,
    0x09008e08d08a08708b09508f08908808c086,
    0x18508509500000018508509500000018908900007905a05900008508409509408d08309008f09608708a08e089082,
    0x09408d08509109608708309308e08f08a082,
    0x18e08e08700005d00008d09408f08809308a089083,
    0x18508508409500000018808818708709008c08900003902900009409309109008d08a08708608209608f08e083,
    0x18708718408400005c00009409309108a08508208708608308d09609008f08e08c,
    0x18808800000018608600007902c00008d08b08808209309108609609508f08e089083,
    0x19609618d08d18708719209200028208200038218200006b02200018708718408418f08f18608618308309200000019409400005004c03800008e08508309508f08b09308a089086,
    0x08308609509109008f08e08908c,
    0x09609108308209408808509009308608f08c089,
    0x18e08e18708718508518408418208219109100000018a08a18808818c08c18b08b18708718f08f00029109119508800039119109518800007d04100018b08b18308318e08e18908918808808f00005803f03d00008e08c08509108f08308709608208b09008908a088,
    0x09608408c08208e08708b08808a095085,
    0x18508500000019209218608618408418308318508500000018908908c09100007e03e02700009608e08d08c08308609208208a08708b089088,
    0x19009008c00000019009018d08d18708718608619209200028208200038218200006b02200018708718d08d18508518408418308309200000018608619509508418808808900005505004c01500009608f08c08709008209508608b08908a,
    0x18b08b18908909218208218e08e08d09000004300008f08d08608809408909008208e,
    0x18b08b00000018b08b18908918808809218a08a18408418e08e08d08c00007702300009108d08909309408609008808c08408e,
    0x08f09008408708c08e,
    0x09108f08609608908408809408208e,
    0x18a08a08600001600008808309608c08a09308208e087089,
    0x18508518308318208208600000018708719209208608200005404400008808b09608709408408908e,
    0x09509208a09008408e08908708c,
    0x18508509508908700001900008209609508509408a08f08908808408e,
    0x09508708608209609408808409008c08a089,
    0x18608619209208200000019609608600005404400009608708508f09508408e,
    0x19209200018d00008d00005700e00018e08e18608618508518208219209200006005c00008309508508a09308208e087089,
    0x18608600000019209200000018208208600006005804800009509309008908a08d08e08c087,
    0x08409108e08d09008f08c095085,
    0x18e08500008e18500006f02200018708718d08d18608618308309200000018408418508518e08e18708718208200000018608618308319309318c08c18908918208200005004c03400008d08b08409509108308208509608a08908e087,
    0x09408a08708608508209108f08d08409008c093089,
    0x18208200006000008909508f08d08708408e,
    0x09509008f08d08b08908408608809408208e,
    0x18f08f00000018908900003b02b00009208f08d08608a09008e08808b089084,
    0x19209219009019109118d08d18808818b08b00007300009609209008e08f08309308a088084089,
    0x18508500000018208208608309300006e01200009609408d08608508908a09308b09108708f08e082,
    0x19409418908918808818308318508509500000019209218508500005a03e00008e08d08409408f09508b08808708a089086093082,
    0x08d08309408208808908708b08e,
    0x19309318608618308308500005e00008f08e08a08609208808708d089,
    0x19209200000018308300028408428308328208218d00038418438318338218208d00005300a00019209218408419309318f08f18608618208200006005e05c00009508b09308d08308708f08a088089,
    0x18d08d09000003300009108609309408808708408d08908e,
    0x18608618408418308318508500005e00009609308409208808609108e08c08708a08d089,
    0x18c08c18708700000018e08e08700003d01d00009608708d09408308f08e082093086,
    0x08708300018718300003501c00018a08a18b08b18708718208218508500000018f08f18a08a18408418308308500003002e00008609508f08e08809308a08308d089,
    0x09108c09508609308308f08e08d089,
    0x18e08e18708718508518308309200018e08500008e18500006f02600018708719309318f08f18608618208200000019309318608618508519409418208200005004c03400008e08408b08309508a08d089093086,
    0x18c08c00000019309318608600000018e08e00006c05805200009108b08209608408309008f08908509408e08a,
    0x09508f08908408a08608809408208e,
    0x18308309508f00001d00009609208f08708608408e08b08908a088,
    0x18d08d18708718508518308319209200028b08b08500038b18b18500006f02600018708718a08a18e08e18608609200005004c00008c09508708e08209608608908a,
    0x18e08e18708718608618308318408409200005c00009408608c09008f08b08908a] = some [] := by
  decide +kernel

-- p = 43, a1 = 4, a2 in [12, 21], 19 certified tuples
theorem c8 : mainCheck2 43 4 12 10
    [0x18508509508400028208219338718700038218209328708700006503200018c08c18a08a18908918308309518508500000018e08e00006a05602a00009209008908508309608708f08e08a094082,
    0x18c08c00029309339119128a08a38518518600039319329109138a18a28508508600005202500018c08c18a08a18408418308319409418508500000018e08e00007807604a00009209008e08808408209408509109608308708b08f08a,
    0x18c08c00000018208208608309300007800a00009209108f08308208e08509608908b087,
    0x19209200018d00008d00005b00e00018e08e18508518308318208219209200000018308300000018508509500006005805602e00008f08e08609508308708508208b09308a089,
    0x08609608208808908708b08e,
    0x19209200038e18e08500028e08e18500006b02600018708718f08f18508518308319209200000018508518308319609618e08e18708709200018f00008f00003901000018a08a18208218508519309318608600000019309300007005004c03803600008409308508d08a08909608e087,
    0x18408409500000018608600000019309300007605805600008d08c09208a09308f08709608e083,
    0x09409108308608708209608e08f08a,
    0x09109008908308e08d08c087,
    0x18e08500008e18500006b02600018708718e08e18608618308319209200000019109118508518f08f18708709200000018508509500005004c01600009408c08508908e08209608708a,
    0x18408400000019609618608618d08d18708709200028208200038218200006b02200018c08c18708718e08e18608618308318208200000019409400006005004c03400009208e08908508708209608a08f08309408b093086,
    0x18e08e18708718508509200028208200038218200006b02200018708719109118d08d18608618308318208200028208200038218200006702200018708719109118d08d18608618308318208200005004c04800008708509009608d08608908a,
    0x28208200038218200007702200018f08f18708718308318d08d18508519209200028208200038218200006f02200018f08f18708718308318d08d18508519209200000018e08e18708718608618308309200005805004800008e09608708f08b08608908a,
    0x28208200038218200007702200018708718f08f18608618508518208200000019609618e08e18708718308309200000019409400005804803c00008408309308608d08a08909608e087,
    0x18d08d18708718608609200028208200038218200007703200018708718308318208219609618f08f09200005804800009609008f08508908a,
    0x28808800038818800005703200018e08e18808818708718d08d18508518308309200028808800038818800006703200018e08e18808818708718d08d18508518308309200000018408418d08d18708718608609200028908908200038918918200003d01800018a08a18508519309318608619409400000018a08a08808900028908908200038918918200003d02800018a08a18508519309318608619409400000018a08a08808900006805804802c02901c01900008208c08408a08d08e087096086,
    0x28b08b00038b18b00028b08b00038b18b00005705203703200018708718508518d08d18308309200000018e08e18f08f18a08a18208218708718608609200000018e08e18f08f18a08a18208218708718608609200006804802800008e08209608708508908a,
    0x18e08e18d08d18708718508518308318208200000019409419309318808818508518308318208200028208218d18e00038218208d08e00003701200018708718408419309319609618e08e09200006805c02800009308c08309209108208608908508709608f08e08a,
    0x18d08d18c08c18608618408409200000018c08c00003002c00008d08608209108c08509609008f08a089] = some [] := by
  decide +kernel

-- p = 43, a1 in [5, 5], 210 certified tuples
theorem c9 : mainCheck 43 5 1
    [0x08a09409108f08708b088083,
    0x08a09408c08b088083,
    0x08a08c08308b08f087,
    0x08a08b088091087083,
    0x08a09408308b08f091,
    0x09208c08308b08f087,
    0x08909409108708b083088,
    0x08908308f09008808b091,
    0x18308300000018308300004a04600008409508308f09109208d082,
    0x08809509108d092083,
    0x18308300000018308300002a02600008509508308f09108a087,
    0x088095092091087083,
    0x08f08308e08708d08a,
    0x08f08309208e082091087,
    0x18c08c00000018c08c00003502d00009008f08c08d08b083088092082,
    0x08d09208c08b088083,
    0x08709208c08308b08f,
    0x18508519409409000000018508519409409000007506d00009108c08f08b088087092083,
    0x08c09008b08308809208d082,
    0x08c08d09208b088083,
    0x09208f08608b08708409008e08c088095082,
    0x08a08808309409208d08508f091087095082,
    0x19209218608618308319409400028508500038518500002c01600019009018508518908918608609600000018408418808819009018c08c19409400006a03f03d00009308f08908408e08608808c09008b083095082,
    0x09409209008b08a08208f08408e089091087095083,
    0x09308508709208b08f09108d082,
    0x09408708409209108d08208b088,
    0x09508f08708508b08309008d08c088092082,
    0x18d08d18908918a08a18208209300006c00009508208408e09208308c088,
    0x18a08a18808818308318208218508500000018208208500006c06400009508908708508408d08208309208e09008c088,
    0x18b08b00004600009508c08509108809008b09208d082,
    0x09108c09008508208d09208b088083,
    0x08b08508f09109208d082,
    0x19109100001d00009008c08a09208709409108308b088082,
    0x18b08b18808818308318608618508508400000018e08e18908909600007601f00008f08408309409508b08809008c09208d082,
    0x09409008809108308b08f087092082,
    0x09108209008b08408d09208c088083,
    0x09309208d08709108f08b083,
    0x19209218208209300000018908918608608400006c03600009308d08309209008a08209508508b09108f087,
    0x08c08508209009108f09408308b08808a087,
    0x08408b08308209208d09108f08c,
    0x09108a08709408c08b088083,
    0x09609408f08b09508d08c088092083,
    0x18908900005f00008b08808409408c09008d082095083,
    0x18808809000006500008f08b08809108e087092083,
    0x08b08d09208c088083,
    0x18708708e08d08a00000b00009209108f08d08708a088095083,
    0x18d08d08a00000018c08c08400004b01600009608a08909208808d08209008b08c08f087095083,
    0x08c08208509408a08708308b088,
    0x19409418208209300002c00009108f08209508408d09208c088083,
    0x08b09109409208c09008e082,
    0x09608908308508b09509108f09209008c08e082,
    0x09008f08508a08608208c088095087,
    0x08f08a088085090095082091087,
    0x18a08a09600001f00009609308f08809108b09508308608909008e08c087082,
    0x08509208f08b08a083090091087,
    0x18708709400005900008d09108709208608208b08f,
    0x08508209208708e09108b088083,
    0x18508519509518b08b08400004600009608408809109008c08708d092082,
    0x18608618208209300005c00009008908209208308d09108c088087,
    0x18508518608618208200005c00008908709108308209208e09008c,
    0x09509409108b08808508d09608f08c08608e092082,
    0x08908508409009108208c08808609408a087,
    0x18608618208209300000018208200005c05400009508608509608c08208809108e092083,
    0x18508500000018608618208219309300000018208200006005c05400009508608508309109008209208e08f08c,
    0x18608618208209300003c00009509408b08209108d08708408c088,
    0x18608618208218508500005c00008e08908608d08b08208f08709009109408c088,
    0x18b08b00002600009508508308c09108b08f092082087,
    0x18508518308318b08b08400002600009508608409208209108c08f087,
    0x19509508500007600008f08908508c08808209608b092083087,
    0x19409418608618908918308318c08c18708708400000600008b08909108c08f084090087,
    0x08b08508c08f08a087,
    0x09209008c08a08808309108b08f087082,
    0x18308309500000018a08a09600003200f00009509308e08b09108809408308d08a08f08c087082,
    0x08c08308b08f08a087,
    0x09008508208b092083088091087,
    0x09408d09108709208308b08f,
    0x09508208508a08c08f087,
    0x19409418608618508518308308400007600008f08c08809608b08608a087,
    0x18208208608309500001200008308d08b08209208708c08f,
    0x18608618508518208218408400038c18c09518900028c08c19508900005001b00018508518708719509518c08c08400005805600008808508208409509008f08c08a087,
    0x08a08e09208b088091087083,
    0x18708708e08d08a00000b00009508e08b09209608908808c087083,
    0x18a08a00004f00009308808b08609409009509108d08208c08f083,
    0x08c08b096092087083,
    0x08b092088091087083,
    0x19009000007d00009408d08b08f095091087092083,
    0x09609008b08a08209108908609508f08c083087,
    0x08c08909608a08b088091083087,
    0x19309300000019609609300000019209208200004002c02400008f08c08609508208809108e092083,
    0x18c08c08400004600009608f08a08609508408908c088087,
    0x19309319609608400000019309319609608400003602e00008e09009508b08308708d08a,
    0x18c08c00000019209209618408418308309400000018908908e08c08700003d02a02900008608308a08409309108e09008b088095082,
    0x18b08b18508509608609209400001200008509209409008e087091082,
    0x18208200000018b08b00006403600009208c08408308f08608208e08508a088095087,
    0x18a08a18d08d08900006300009308f08808309208509009408e082091,
    0x09409208f08408308e08808208509509008a091,
    0x09408d08508308a08b08f091,
    0x09408e08d08908a08308f095084088091,
    0x18408419309308500000018308309500005605200009408309108e08d08708a,
    0x19109109408c08700004900008508708308809108e08b09008d08a,
    0x19209218208208600000018208200005c05400009308508209008e09208b08f08a08d087,
    0x08b08508f08708d08a,
    0x09608d08809409108a08e09208308b087082,
    0x09209008e08d08308b08f08a091,
    0x09508408308e08f09108708d08a,
    0x09408308b08708f08d09108a,
    0x18508509300003800009509309208809008b08e08d08a083091,
    0x08d08b08508f09108a,
    0x18608600000018e08e08600000018d08d08200004002c02400009008e08208509208b08f08a08d087,
    0x18708708c00006900009408e08f08808708d09009508508a,
    0x09309208408308d08a08b08f091,
    0x18708708e08c00000018b08b09308500006901600009408f08e08908708408808a095091083,
    0x28308300038318300006901c00019109118508518408418208218d08d00000019109118e08e18a08a18708708d00000019609600007407305000008a08908608208c09408808e091087,
    0x09408d08808608209509108c09008a087,
    0x08a08408808f08209008c091087,
    0x09308b08508309208f08e082091087,
    0x08500000018308300000018208200006005c05400009008409308d08209508b09108f08e,
    0x09208508a08708b08f08d082091,
    0x09208a08708508d08208b088091,
    0x08d09609208a08609408e082,
    0x18408400007e00008409408d08708e08608a,
    0x18508500000018308300000018208200006005c04c00009008f08609208d09108e08a087,
    0x18208200000018908908500000018608600006c05004c00009008f08c09508609208d09108e08a087,
    0x18208200007c00008508609408c08f08b09109008a,
    0x09108508c08308f09208e082087,
    0x08b09208508208c08f087,
    0x18a08a18f08f00000018a08a18f08f00002701700008f09609308b08808308708e082091,
    0x18308300000018208209600002a00700009508d08c08b08809208a08f08e083087094082,
    0x08c09208308b08f087,
    0x09608508208b092083088091087,
    0x09208708d08308b08f08a091,
    0x18208209300004c00009308308209508508c08f087,
    0x18c08c18808818908918508500007000009608e08609208208809408308f08b087,
    0x08e09208308208b08d08a08f087091,
    0x08409408308e08708d09108f08a,
    0x09208e08708308d08a08b09108f,
    0x08208e09208b088091083087,
    0x18c08c09108408700000018c08c09108408700001901500008d09208b083088,
    0x09108d09208b083088,
    0x08f08409108c08e090089087,
    0x09408d08f08708c09009308808b085082,
    0x18a08a19609609400000018d08d08a00005605500008d09008308b08f08908808c,
    0x19209218a08a08e08409109000004500009009408b08809108708908c082095085,
    0x19409400000018d08d00000018708700006005f05d00008e08508909108f08c08808b083,
    0x18a08a00007800009508f08808908e08408c,
    0x09208708408909108d08208b088,
    0x18708718408418d08d18a08a18208218608600006000008b08908409108708209008d092083088,
    0x18c08c18308300000018c08c18308300002a01a00008309608408809208d08208b,
    0x18c08c08709409100000d00008c08709408308509208d09008208b,
    0x08c08908409108508209008d08b083092088087,
    0x18c08c18f08f18a08a08600001b00009608d08308209409108509008908708b,
    0x18908908709108e00000d00009208a08709409108b083088,
    0x18408409608e00000f00009608b08a08f08c08909008d092088083,
    0x09108f08c08808308e08709208208b,
    0x08b09108d092083088,
    0x09208d08709108f08908c08308808b,
    0x18d08d00000018708708400004700a00009509209108408208a08c08308d089088090087,
    0x09609108e08d08a08908708308b088,
    0x19409400000019609618e08e18d08d18208209300003002800008408208f08c08309109208d08b088,
    0x19509508400000018808809500007a07100009609408708408308a09309008f08d08c088082,
    0x19309300007800009008409508d08908f08808308c,
    0x18408400000019509518608618308308400000018308300000019509500007807607203a00009609009308f08609508308209408d08c08a088,
    0x09608d08b09208f08908c088095083,
    0x09308808f09008d08908308c,
    0x08209208e09108708408d08b089088,
    0x18708709609208300000a00009208e09108708208f08b,
    0x18a08a00000019209200000018e08e00007005004f00009508f08b09108808908d087084,
    0x18408418308309419109108f00000018408418308309419109108f00001901500008c09309008808b085082,
    0x18a08a18d08d18908900000018a08a18d08d18908900007306b00008808909509008e094085082091,
    0x18d08d08a00005900008d08f09008509308808b082091,
    0x08808f095089084091,
    0x09608800019618800007f04100018b08b18e08e18a08a18908918f08f00000018c08c18b08b18808818708708f00003f03d000089085084091094088087082090,
    0x08f08908508c09408b090088091082,
    0x08f08909508b08508209408809008408c,
    0x08f08c08908b08209409108509008a088087,
    0x09508b08708409108808a090,
    0x08a08808208f085095087084090,
    0x19009008900000018208209209609400006300a00009208f08508e08908c09108809008b087082,
    0x18a08a18d08d08900000018a08a18d08d08900006305300009009208d088094085082091,
    0x08d093088094085082091,
    0x19009018d08d18708718508519509518908900000018508518308308409500007305200009508d08508309208f08408b08708809409008c082,
    0x19009008900000019209218d08d00000008c08409509000000018708708f00007306a06100d00009409209008f08308e08808c08509308b087082,
    0x18b08b18308309400000019209219609608a09418308308b00000018e08e18708708908a08d00004a04902300008308208509408909008b088091,
    0x19009008900003300009508f08e08208508908809008b091,
    0x19009000003300009309208b08308a08e08208809008f08c087085,
    0x09109408909008c08209308808b087085,
    0x19309319209218308318208218408400028408400038418400006801600019309318a08a18808819009018708708900000018208200007407305400008a08808b08309208208f09008e091,
    0x19609618a08a18508519009019109108900001300008308809008f095089084091,
    0x18408418308318208200005400008f08708208908809109009508a085,
    0x39319328708728508528308308200029309338718738518538318318200003100800018608618308319509519309318708718508500003800008d08b08608908708508409509108a090,
    0x18c08c00006d00009108409408e08a08508b089088087,
    0x19609618c08c18a08a00001f00009608e08d08508208708908409108808b,
    0x18708708e00000018508500019300009300002b01800018308319509518708718408418508500000018408400005704003e01e00009608f08708408e08a09509108d089088083,
    0x28208219300038218209300004b02400018908918c08c18a08a18508518308309500006a00008f08c08509609009408309208708208b,
    0x19209218208208600005000009608509209108c08f08309008b,
    0x19209218208208600005000008808f08a09008b08908409208d087,
    0x19609618508518208208600009408200019418200003a01800019609618d08d18c08c18a08a18708708600003002f00008508a08d08908709008b,
    0x09609408a08e08409108308908708808b,
    0x19309318308318608600002e00009208a08408c08d09408708f09609308308b082,
    0x18608600000019109118f08f18b08b18808818608600000018b08b08409500007006e03900009109008908708409208d08c09608f08a08b083,
    0x08f08509508409008b08c08d08a083,
    0x18408400000018b08b18808818608618308318408400000018308308400007e07a05a00009508b08f08709008d09608508a,
    0x18b08b08f08409100000018608600004904000009408509608409508a08d08b087089088083,
    0x18608600000019509500006000e00009109508708f08d08b08a090,
    0x18a08a00000018e08e00007f04b00009208908808b09108c09008e082,
    0x18708700002d00008d08f08708509308808b082091,
    0x18c08c00006e00009609208a08609308d09108f08708208b,
    0x18c08c00003f00009208a08809108f08708e08208b,
    0x08409609308608a08d09108708f08b082,
    0x18808800000018508500000018f08f18b08b18a08a18208208500029009008708300039019018718300003501a00018a08a18608618408419509518b08b18308308500007907003002e00008708608509608a08409108809508f08b089083] = some [] := by
  decide +kernel

-- p = 43, a1 = 6, a2 in [6, 7], 205 certified tuples
theorem c10 : mainCheck2 43 6 6 2
    [0x19009018908918808809600029409400039419400002a01600019009018e08e18408418a08a18608619409400029409400039419400002a01400019009018e08e18408418a08a18608619409400003f03d03b00008b08809108e08d08a095082,
    0x08909509108a08d082,
    0x19409419009008500000019409419009008500006606400008409508309208208809108d,
    0x18f08f18508518308300000018f08f18508518308300006606400008509208808308709508a08e082,
    0x08809109208e08a087082,
    0x08f095091087092082,
    0x088095091087092086082,
    0x18c08c18908918508508400038c18c18900028c08c08900005001b00019009018908918508518208218308318608608400038c18c18900028c08c08900005001d00019009018908918508518208218308318608608400005805605400008908509508609208208a087,
    0x18308319209208400000018308319209208400004604400008509208208909508a086087,
    0x08909508308e09108d,
    0x08908e08708208d08a,
    0x08809509108708308e,
    0x08809508208609108e087,
    0x19009018e08e18a08a09600028a08a18e00038a18a08e00002e01800019009019309318608618808818f08f18908909600028a08a18e00038a18a08e00002e01c00019009019309318608618808818f08f18908909600003f03b03700008d08a08c08908b088095082,
    0x18f08f00000018f08f00001b01700009008c08908d095092082,
    0x08d08c09208208b088,
    0x18d08d19009018f08f00000018d08d19009018f08f00005b05700008a08b08f08708609508808c082,
    0x18f08f18b08b18a08a00000018f08f18b08b18a08a00001b01700008a08b08808e09508c089082,
    0x08708c09208b08f082,
    0x08c08b088089087092086082,
    0x38a18a09008600028a08a19018600004e02800018708719209218d08d18c08c19109100038a18a09008600028a08a19018600004e02c00018708719209218d08d18c08c19109100038c18c18900028c08c08900004801d00018c08c18b08b18608618508518208218e08e08400038c18c18900028c08c08900004c01d00018c08c18b08b18608618508518208218e08e08400000018308318208218608618508508400000018708709408a00000018708709408a00006b06705c05805402902500008a08908808c08608709508f085,
    0x19209218308309118708708a00000019209218308309118708708a00002902500008c089085088087095086,
    0x29309300029309300039319300039319300003602e01400c00019009018508518908918608609600000018c08c19409418208218908919009018a08a09600000018c08c19409418208218908919009018a08a09600003f03702f00008c08909308a088095082,
    0x08c09009508a08d082,
    0x08c08a08d08208b088,
    0x39419438518538218200029409428508528208200039419438518538218200029409428508528208200002c02601c01600019009018908918808818608609600000018408419409418508519009018908909600000018408419409418508519009018908909600003f02f01f00008a08808e09008c089095082,
    0x18e08e18708718408409600003f00009008a08709208f08b088095082,
    0x18c08c18308318a08a18708709600003f00008d08a087093091089095082,
    0x19009018c08c18308318a08a09600028508500038518500003602c00019009018808818f08f18d08d18908909600003f01f00009108d08908b088095082,
    0x18e08e18708718408409600000018708700003f03d00009408e08a08408708b08d089091088095082,
    0x08c18b00018c08b00003600c00019009018d08d18508518908919609600000019009018c08c18a08a18608609600003f01f00008d08709209408808c08a095082,
    0x18c08c18708718608618408419409400005f00009008e08908609208f08708308b08508808a095082,
    0x08508309408c08e08708a088095082,
    0x18b08b08800038518500028508500002c01600019009018c08c18808818608619609600000019009018208218d08d18908909600007103f01f00009309208708c09508b09008d089082,
    0x19009018908918808818608619609600028a08a08c18b00038a18a18c08b00003602c00019009018208218c08c18a08a09600003f01f00008708809008c09408d08a095082,
    0x18c08c18708718608619409400000018708709400005f05d00009409308f08808608a08708d091089085095082,
    0x09108e08309309208808a089087085095082,
    0x19109108700000018a08a08f18808818508509500000018308318208219009018a08a18908919609600029309300039319300001600c00019009018e08e18f08f18808818608609600006906103f01f00008d08909008709409108808a095093082,
    0x38a18a08b00028a08a18b00004c01600019009018908918608618e08e18808819609600038a18a08b00028a08a18b00002c01600019009018908918608618e08e18808819609600000019009018a08a18908918608609600005f03f01f00008a09308d09008c089095082,
    0x19009018908918808819409400000018908900028508500038518500005604c00019009018f08f18e08e18a08a18608609600005f04f01f00008f08e09108708808909309208a082,
    0x19209218308318608618508519409400000018c08c18908919009018a08a18608619409400029409418e08c00039419408e18c00001600c00019009018408418308318d08d18908909600007605f01f00008708608409609408308a09508b09008d08c089082,
    0x19209200038518500028508500004c01600019009018c08c18808818608619409400000019009018308318a08a18908909600000018908900007605f01f00f00008c08609108d08b08908a083095082,
    0x19209200028508500038518500005600c00019009018a08a18908918808819409400000019009018d08d18c08c18608609600007605f01f00008f08608d09008c08e08a083095082,
    0x19209200000019009018208218d08d18c08c19609600029309300039319300001600c00019009018408418a08a18908918608609600007605f01f00008c08508608909308808a083095082,
    0x08900018900006701400019209218b08b18a08a18208218308300000018308300000019609600038c18c08b00028c08c18b00004c01600019009018908918808818608619609600000018308318208219009018d08d18c08c09600007607206005f01f00008908d08b08e09008c083095082,
    0x19409400000018e08e18708718408419609600000018708700006005f05d00009408e08a08d08b085087091089095083,
    0x08d08608409409208a08b083085095091089087,
    0x08a08b08f09108d082,
    0x08a09108d08208b088,
    0x09508d08709009408c088092082,
    0x09508608408c09208208b08d088,
    0x18208208508300000018408400000018b08b18708718608618308318408400006206005c00009508c08908808508709108f09008b08d092082,
    0x08c09508809008b09208d082,
    0x08c09208909108208b08808d,
    0x08b08f09108a08d082,
    0x19109100000f00009008c08908a09209108d08b088082,
    0x08c08809009508a08d082,
    0x09309008809108b08f087092082,
    0x18208208500005200008b08308209208408908809108d,
    0x19009018708709600001f00008708408309308f09109508a08d082,
    0x09008408309208f09109508208a08d,
    0x09209109008c08708608509308908808b08d08308a095082,
    0x08508309208208b08f09108d,
    0x08c08a09209108d08208b088,
    0x18808808f00002b00008c08a08408908609508308b09208808208d,
    0x18408400000018608618208218308318508500000018308308500007c07a07200008808b08908309109508208d,
    0x09409108708909208808b082,
    0x08b09208409108d088,
    0x19609600000018408409600000019109108700004001f01d00008e08709108208908d08b08a088095083,
    0x18808808f08c08900000b00008a09208909108608408209508808d,
    0x09409108c09208308d08508b088,
    0x08508309208408b08808909108d,
    0x18e08e19009018c08c09600000f00009108c08908b08809208a08d082,
    0x18a08a09000000019109109600002700f00009108e08909308709508d09208808308b08a082,
    0x18708718c08c19109109600000f00009108709409309208a08308b088082,
    0x18f08f18c08c08908809000001300008b09609208208a08d,
    0x18608600003c00009309208209008708d08a09508f085,
    0x18c08c18e08e18d08d18a08a18808819009000009518900019508900004801d00018508518c08c18908918608608400000018308318208219509518508508400006705c05400009608608309308e08908209208f08a087095085,
    0x19509518408418708708f00000018a08a08f18508509500007907100008c09008b08a08809208d083,
    0x19209218c08c18b08b18a08a18908908408700000018b08b18808808718a08a00038c18c08828308300028c08c18838318300005c01600018e08e18608618508519609618908900007907104f00009108c08908a08808b09009208d083082,
    0x19109109600000f00009008c09509208d08a08708e09108b088083,
    0x08e09100000d00009408709208a08508b088,
    0x19209218808809409308208a00006100009609508b08409208a08208c09008308d,
    0x19209208b08808208a00000019509508500006105200008508209508308a08c09008d,
    0x18c08c00002c00009608209209008e08508b08a08908708d095083,
    0x18c08c08400004c00009608408308209208d08e08a08b086089085095088087,
    0x18908908b08800000018908908b08800001300b00008a09509008708908c082,
    0x08a09509008c08908e087082,
    0x38e18e09400028e08e19400007d00500018808818e08e18d08d18708718a08a08300007900008f08b08a09009509208c08708e089082,
    0x18b08b08908c08800004300008f08909208c08a08709109508e082,
    0x18208209200005200009309209008a08708508f08e08c08b088086095082,
    0x08a08809308b09108709208f082,
    0x18f08f18b08b00000f00009209109008e08c08808a095093089082,
    0x18208200005200008f08308a08808609509108e087082,
    0x18e08e09108700000018e08e09108700002501500009508609408a08808c082,
    0x08e08a09209009408c089082,
    0x19509518a08a18d08d18c08c18b08b18808818308300028408400038418400004702400018308318d08d18608618e08e18208209300007906600008f08d08808c08a08608508309408409208e09008b089082,
    0x18208200000018808808f18b08b18a08a00000018908908509500005203903100009408f08d08b08808309509008708c08a08908e082,
    0x09408d09009508908808a08708c082,
    0x18908918c08c00000018e08e09008c00000018808800007106104b00009108f08d08708508308609508c09408a08808e082,
    0x08909508c09608709208e08a082,
    0x09609508609008d09408808708a08908c082,
    0x19309318d08d00007600009608f08b09108808509509408908608309208e08a082,
    0x18708709100003500009609409108c08808508908309509208708a08e082,
    0x18808808b00002b00009409008b08d08409508a08608808208c089087,
    0x18e08e18208209400000018a08a08d08e08700002602500009008408209209408608308809508508708a089,
    0x08f08908508a08409008208808c087095086,
    0x18608609208200000018608609208200004202200008c08a085087095088086,
    0x18608618308318208208500000018808808508308608200004404200009609308808b08f08908508e09008708209508c,
    0x18b08b08f00003900008b09208a08c09008908e087082,
    0x09508308a08c09008e087082,
    0x18a08a09600000f00009308d09608c08909208e08a087082,
    0x18408400000019209218e08e18d08d18808818408400000018708709408d00007807604d00009509408608808b08509108f08309208708a082,
    0x19309318508518208218308308400007400008c08508809108309208208a087,
    0x29009000039019000004801d00018508518f08f18b08b18608618408400000018308318908918c08c18508508400005c05400008809008c08209108909508508a087,
    0x18908918708708409500000018908918808818508508418208209218a08a08700000019309318d08d18a08a08f08b00007103100b00009508c09608f09109208a08708e082,
    0x18f08f18b08b00000018f08f18b08b00002f01f00008e09009308d08a09508c089082,
    0x08c09609208e08a087082,
    0x09508b09208608308a09008c08908e087082,
    0x18e08e18c08c09408d00000018b08b18a08a18608619309318d08d00006504f00009409108d09208e08808b08c08609508308a089082,
    0x09008909508c09608308a08e087082,
    0x18908908808509500000018a08a09600003100f00009208808c08909309608308e08a087082,
    0x18308300005a00008709209108b08f08309008909508e08c082,
    0x18508500000018a08a00003402f00009308e08b08508408308a08d08808c089095086,
    0x18d08d09400000018708708d00005e04d00009509408a08908608509008f08b092091087083,
    0x18308308609508200002200009508609209108308808b08a089087,
    0x08b09008a08408809108c089087,
    0x08a09109308b08f082,
    0x18d08d00000018d08d00003502d00008709108d09208b088089086082,
    0x08908b00004300009108809008c094092082,
    0x09008b08409108708d08c088086092082,
    0x18808818708718608618208218408400004c00009408e08908508709108c08f09008b08d092082,
    0x09009508b09108d08f094092082,
    0x09309109008f08508d08b09409208608908c08a088082,
    0x18808800006300009508f08d08908c088087092086082,
    0x18308308500000018208208300005c05200009508e08c08908509009409108d08b08f092082,
    0x18d08d08e08a08700000d00009108e08b08a08d08209208c086088,
    0x18408418308300006c00009309108e08d08808709008c08509208908f08b095086,
    0x09508c09108b08f087092082,
    0x19309318a08a18808808300000018508519209208308a00007905900009508509208c08209108f08d,
    0x09008c08708608809208d08908b082,
    0x18308319409408a00000019209208300007905900009208c08b08809108908408d,
    0x08b08c08709208f082,
    0x18c08c09000006f00009008e08d08a08808709309108f08b082,
    0x09509409309108809208e08908c08d08a08f082,
    0x08c08709208b08f082,
    0x09008b088086091087092082,
    0x09408d09109309208208608b08f,
    0x18208208300005200009509308e08608d08c09208a08708208f,
    0x18908918808818608618208218308308400000018808800007407300009008c08909308809208f08608b08a087082,
    0x19409400006e00009108508308d08c09208208b08f,
    0x19109118d08d18e08e18c08c18a08a19009000000018b08b18608618708718c08c18508518408400029009018909500039019008919500004801500018508518308318d08d18f08f18608608400006f05c05400009308e08809008d08408c09208a08508f087095086,
    0x08c08a08908708b08809108e086082,
    0x08f08e08a09508b08808c09208d089086082,
    0x18408400000019609619209218808818308308500000018308300000018308300007e07a05a04c00009609509409109008e08308a09208c08908b08f08d082,
    0x18b08b00000018b08b00006305300008808f08b091087092086082,
    0x18308300000018308300004a02a00008209208b08808709108e083,
    0x18e08e18708718408409400000019309319609608500005e02c00009409209109508d08708e08a08808b089083,
    0x08b08908308a09208209509108708e08f086,
    0x18708700001d00008d08c08308e08a08708208b088089086,
    0x18608618208208500000018408419309309000006c03700009208b08708508208308609508c08f08e09108d,
    0x09208408e08d08a08c087085089088095086,
    0x09108e09608c08808608a094082,
    0x19109100000018f08f18908918508518408400029009000039019000004801500018508518308318e08e18c08c18608608400006f05c05400009508908e08209608c08d08a087086,
    0x38618608500028608618500005202a00019509518a08a18d08d18c08c18b08b08f00007900009508d09109408c08b08a08208e086088,
    0x19109118c08c18b08b18a08a18908918708718308300029409400039419400004801500018f08f18508518308318808818608608400007905400009008d08708f08c08a08908309108508b096094086,
    0x18c08c08400000018608608209408a00004403100009508209109608408d08708908c088086,
    0x18608608308200000018508519409408208b08808a00005205100009309108d08b08e08908508f09008c087095086,
    0x09209008808f09608c08a08208d,
    0x19209218b08b18a08a09318308308800000019209218208208818c08c18a08a00038f18f28408408200028f08f38418418200003d01000018908918508518208218608618408400007906903400009508608209208c08908b08508a08f08d087,
    0x19209218208218608618508518408400029009000039019000004801500018508518908918308318208218e08e08400000018b08b08800000018508508318208219409408a00005c05403902900008f08608809008c08b08208509608a087,
    0x09108209508f08808608a08908c09008d,
    0x18808808518308318208200005200009108b08309508608c09008d,
    0x18808818208209318a08a00000018c08c08800007906900008908c09209108f08409008d087,
    0x19609618d08d08408309200000018808818b08b08a00000018208219409408a18b08b09108308800004203902900008b08609508a08408c088089087,
    0x29609600029609600039619600039619600005805001500d00018508518208218908918608608400000018b08b18908918308318c08c18508508400000018b08b18908918308318c08c18508508400005c05404c00008b08609608c08208a087,
    0x18f08f18508518c08c18a08a18208209600000700008b08809108d09208a094082,
    0x08c09209408d08708308b08f08a082,
    0x18608618508518208218308308400006c00009308e08808f08b08309208a087082,
    0x19109100038c18c18900028c08c08900005800d00018d08d18508518c08c18908908400000008f08c00000018308318208218608618508508400006705c05104c00009308e08908208b08808c09608609508a08f087085,
    0x19409418808818908900006700008908309608c08d09208e08708a082,
    0x19209218d08d18c08c18a08a19109119009000000018f08f18b08b18508508400009509200019519200005801d00018508518208218308318c08c18608608400006705c04c00009508908e08209608d08c08a087086,
    0x19309300000018e08e18708718d08d18408419409400000018d08d09400007e07d07500009208708d08608b08a08c08508f,
    0x18c08c18908918508508400009518900019508900005801d00018508518208218308318f08f18608608400005c04c00008f08b08609208208a087,
    0x18608618508518208218408400029009000039019000005801d00018508518908918308318d08d18c08c08400000018508500005c04c01c00008908808b08209108609608c08a087,
    0x08600018600004603400019009018708719209218d08d18c08c00000018d08d00000018408400029509518900039519508900004801d00018908918508518608618208218408400000018308318908918f08f18508508400007707506005c04c00008309208d08908a08709508f085,
    0x29009000039019000004802d00018c08c18608618508518908918208218408400029009000039019000004801d00018c08c18608618508518908918208218408400000018c08c18708718608618508508400006c05c04c00008c09009508f08508a087,
    0x38f18f28208200028f08f38218200038f18f28208200028f08f38218200004d04802d02800018608618508518c08c18208208400000019309319409419009018608618508508400000019309319409419009018608618508508400006c04c02c00008c08209508908508a087,
    0x18308300000018608618508518208208400000019109100029009000039019000002800d00018808818508518d08d19009019509518c08c08400007c06c03702c00009209108e08808408d08508609009508f08c087,
    0x18f08f18508509500000018b08b08f00007905900008b08a08709609208e083,
    0x18808818508508419509500000018a08a08700007905900008e08a08b09208d096094083082,
    0x19009000007f00009408d08a09208e09608b083,
    0x09609409109208208a08908b088087083,
    0x18208219209218a08a00000018c08c08400000008d09008f08c00000018e08e09100007904c04902500009308a08209108b09608c089085088087086,
    0x18f08f18808809409308208a00006100008a09508208608c09608e087083,
    0x08908808b18708708208a00000018608600006104a00009008908509508308e09608f08d08c086,
    0x09108209508d08a08808c089087086,
    0x18308318208200000018608608500005a04a00008f08508e09109008908d08c095086,
    0x19309300000019109118308318a08a18208209400000018d08d00000018d08d00007f07d06d02e00008a08509209008408d09108909508b08f087083,
    0x18308319209218f08f08400004400009108b08908509508208c09608a086087,
    0x08b09108408c089088087,
    0x18d08d00007500009108b09208d08408308808508608a095089087,
    0x18308319209218408400000018308319209218408400006405400008908c09608f08508a095086087,
    0x08c08508909508a086087,
    0x18c08c00002400008b08509608e08308d08908809108f08609508c087] = some [] := by
  decide +kernel

-- p = 43, a1 = 6, a2 in [8, 21], 123 certified tuples
theorem c11 : mainCheck2 43 6 8 14
    [0x18508500000018508500000019109108900000019109108900003c03800b00700008909508a09008b08209108d,
    0x08709009508208d08a,
    0x18f08f00029109138a18a38518538218219500039119128a08a28508528208209500007d00100018f08f18208218d08d18e08e18a08a18708700000018c08c00007f07d05f00009408a08c09509208b09008e08d082,
    0x19409418f08f00000019009018408419209218e08e18208209400005f05600008609509208a09408b09008408709108e088082,
    0x19209209400000018c08c09600005601f00008b08509309208808408a08c09008e095082,
    0x08d09409008308908b08808208e091,
    0x09408d08a095084089091,
    0x18e08e18808818708718208219109118408400000018c08c18b08b18908918808808f00009608800019618800007f04300018b08b19409418608618a08a18708708f00005603f03d00008608d09008c09408809508708e082,
    0x18508518b08b00000018808808b00002c02b00008b08909508408c08a08809108e087,
    0x08f08409008808a08208509508e087,
    0x18808800000018c08c19409408600007f05d00009409308509008e08b08f08708a08d082,
    0x19309300000018208208609400000018a08a00000018a08a00007c06a06902a00009509308308b08a08d08e089091,
    0x18608600000018708700004002d00009408f08e08a08d087095090085,
    0x19609600000018408419609618c08c00000019309318508500000018a08a00000019009009508508200005004f03c03b02200009508608d08a08908b08208c09108808e087,
    0x09208b08408309508a091089087,
    0x08a08b08408909108d,
    0x18d08d09500000018808809000007106300008e08309408408709108908d08b088086092082,
    0x18808808c08708e00000019609600004503000009609008d08e08709508908408308b08a091088,
    0x09509609308b08f08a08708208d,
    0x18508500000019109100004001d00008e09609108708908b08208d,
    0x18b08b09300000018a08a08500003402a00009509308f08308b08208908e09108d,
    0x18f08f18508518a08a09408700000d00009608408309508f08708208a08d,
    0x19509518908909000007300009208309408d08908e09108808b082,
    0x18b08b18a08a18808808c08900001300009209008908508d08308e08b088091,
    0x18508500019300009300002b01800018308319509518f08f18708718508500004003e00009508b08408308a09308709108908208d,
    0x19609600003000009408e08709508909108d08b08a083,
    0x08b08e08408909108d,
    0x08d08a08b084089091,
    0x18508500000019209218908918408419109118d08d09608700002000d00009608f08908b08208309508708e09108d,
    0x18d08d00008700018700005b00600018308319009018c08c18508518408400006506000009509408408309108908708a08b088,
    0x08b08408f09008308e09108d,
    0x18408400000018e08e18708718308318d08d18a08a08608200003802200008c08708609208f09508b09008208d08a,
    0x18e08e18908918408418608618308318208209300000018c08c18608600005405000009109008808a08509308f08e08309209608b08d082,
    0x09308308509008e08708d,
    0x08b08f08708208d08a,
    0x09309008b08a08908508809208308e08d091,
    0x18a08a09208200000018608600006103000009609008609208e08708209509108d08f08a085,
    0x09508e08b09608f08708208d08a,
    0x18408400000018d08d00004003200008608b08f08709208d08208a,
    0x19009009508500001200009309008a08908308e08708d,
    0x18408400000018d08d08700000018408400000018d08d08700003002502001500008209009508f08508d08a,
    0x08a08508f08e08708d,
    0x18408400018900008900004801d00018b08b18508518608618208218408400006005c00008e09208208708d09009508508a,
    0x09309508508209008e08a08708d,
    0x18508500000019509518508509000003c03b00008a08909209108e08208b088087083,
    0x18508500000018a08a00001c01b00008e08c08509209608908a08b088091083,
    0x18408400000018508509300005802c00008608409208508b08308909508a08d087,
    0x08c08908708d08809408e082,
    0x39119138a18a38418428208219400029109128a08a28408438218209400004103d00018808818308319109118e08e18a08a18708700007d00009308f08808d08a08709209408e089082,
    0x08208709108c09008e,
    0x08f08608309508209108708e,
    0x09008e08708d094082,
    0x18608618708709508509308309100001900008708d09609408208e,
    0x19209219109118408400006a00009208808608d08c09408908708e082,
    0x09108808508909408d08708208e,
    0x18808808b00000019009009508518308308608200002702200008f08b08808608208709108e,
    0x18808818508509208309408200002200009308f08d08809609408208709108608e,
    0x18a08a00000019009008509518308308608200002702200009509108e08b08608d08808a08c089087,
    0x18808818508509208309408200002200008208809408a08708d08c090086,
    0x18508519409408b18808800001700009308a08608808408208709108e,
    0x08f08408908808508a09508208709108e,
    0x18308319609618d08d18a08a18f08f00006700009608608309508908c08209108e087,
    0x18508500000019409418308318208200003403200008d08c08908309408209109508e087086,
    0x18308308609308200002200008f08808609508209108e087,
    0x19609608609508500001200008208b08909108e087,
    0x19409418d08d18908918c08c08200000018e08e00000018708708e08d08c00007105a05100008309509108c08609409008d08508a089087,
    0x08e08d08208b088091,
    0x09108c08808909408d08708208e,
    0x18808818708718408418608618208200006800009408609108f08c09208408b09008e08d,
    0x18808800006300009508f08b08d08808709108208608e,
    0x18908918f08f18808809000006300009408808908c08d08708e092086082,
    0x18908918b08b18808809000003300008f08c08808208608d08709108e,
    0x09408909108f08c08d08708608e,
    0x09509108b08f08a09309409608708e082,
    0x09508c08308808208b08908708e,
    0x18208209308b08f00004300008b08609208208808d091,
    0x18208209308300000018708709008c00004a03500009609509309208609408e08f08d091082,
    0x08708b08809108308e,
    0x09508f08a08908808709209409108d093096086082,
    0x18b08b00000018b08b00006305300008808f08b09108708308e,
    0x08b08809108708308e,
    0x09509208508708d08308e08b088091,
    0x09108909508608f08c08308708e,
    0x08c08a08908208308b08809108708e086,
    0x08f08609508808308d09108e,
    0x18808818408419109118d08d18208219509500008708300018718300003701a00018a08a19309318b08b18408408500000019209218708718a08a18308308500007903002e00009509209009409308e08408708b08d08908a083,
    0x18f08f18b08b18308308608209500001200008209008708e08d091,
    0x19209200000018808809318608600000018208208600000018a08a00006a05404a02d00008c08708f08908308b08809008509108e08a094082,
    0x08d09408e09208208a,
    0x09508b08d08709109608208608e,
    0x18d08d00000008609400000019609600007d02201400009608508308208708609208a08b09108e088,
    0x19509508500004e00008a08909409109608d08708608e,
    0x19209208200000018608608200000018a08a00007905a05900009208309108908708208b08608509008f09508e08a,
    0x09608e09208d094082,
    0x18c08c00009000019000005402700019109118708718d08d18608618c08c00000019409400000018608609300007807606604c00009409108509309208f08d08308a08b096082,
    0x18c08c18508518308300004800009208c08b08908508309609408208e087,
    0x18308309308800000019109100028408438f18f08200038418428f08f18200002d00800018908918508518408418208209318608600006d06502c00008c08609208e08908b08509108f08d087,
    0x08308c09008e08708d,
    0x08a08c09008e08708d,
    0x09509408608808208b08908e087,
    0x18508500000018b08b00000018608600007805805600008d08c09109208708e083096082,
    0x18308300005600009409309508f08708e08308c09608a082,
    0x09608b08508809208e08308708d091,
    0x09608b08608208809208309108e087,
    0x18708709208200000018408400006104000008209508609408508b09108d08f087,
    0x09509308508c09108b09608f08608e087,
    0x19109100000018408400029509538218200039519528208200004401500018508518408418808818208218e08e18608600007106005800009508d08c08908808308a08f08e086094091087096085,
    0x39019028a08a28508538318308200029009038a18a38518528308318200003500400018408418308319009018d08d18c08c18608600003800008b08908408e08708609408d08208f08a,
    0x18408400000018e08e00029009028508528308318900039019038518538318308900004401500018408418308319009018d08d18c08c18608600006005e05800009608608208e08908509408d08708a,
    0x18608618508518208200005a00008b08a08608408209208e08708d09108f,
    0x19209208200000018408400018900008900006404d00019509519009018d08d18c08c18408400000018e08e00007907003002e00008e08609208c08208509009508d08a087,
    0x08708208b08809108e,
    0x09209408a093082086096083,
    0x09108b09608208608e087,
    0x18308308208600000018308308208600002201200008b08809108e087,
    0x18608609308500001400008c08708508209208808a08b096091083,
    0x08b08908508209509108f08608e087,
    0x18308319109100000018308319109100004a02a00009408908808508208b08e096086087,
    0x18608608500005400009508608508f08b08808d09108e,
    0x18208219209200000018e08e00000018408400007d07105800009508a08609408c08d08508908b083096091087,
    0x19409408200000018e08e09200007905600008808509408b09509108608e08a08908d087,
    0x19309319109118808819209218d08d18a08a08200000018408418208200007906e00008309508908609108209408508c08709008d08a,
    0x18308319209208200000018c08c00000018d08d09200000019509500007902c02a00800009609108b08508208908408309208608a09508e08d087] = some [] := by
  decide +kernel

-- p = 43, a1 in [7, 9], 166 certified tuples
theorem c12 : mainCheck 43 7 3
    [0x08709208208b089088,
    0x08709208208b088089,
    0x18408400019508800009518800007d04300018b08b18e08e18a08a18708718f08f00000018c08c18b08b18908918808808f00005803f03d00008c08608908b08809508708e090082,
    0x19209200000018708700004c01f00009509209108d08e08308709408908a08808c082,
    0x18708700000018f08f00000018908908700007f03f03700009409308e08509009508b088082,
    0x18708700000018608609400000018e08e00005f05004f00009508508f09008e08a08b08908c088,
    0x08c09308208308809508b085,
    0x08b08a08208808f08e090087095085,
    0x19509500000018908919109108409000000018508509508908800007203303100008e08809308c09608b08908509208a087082,
    0x18d08d00000018e08e19009018d08d18208200002c02400008e08a08908809109009308208c095085,
    0x09400000018d08d00000018708700006005f04f00008e08509608f08709208a08908b083,
    0x18708700000018608609400000018608609400000018d08d00006f03c03002f00008608508f08e08409508d09108c089,
    0x08708409109009208208b08d088,
    0x09108c08808908709208208b,
    0x08509208c08408909108808b08d,
    0x09308708d08c09408a092088082,
    0x18508518708719609619009018608618408400003400009308309208b08a08208f08809008d08c,
    0x18c08c18608618208218908908708409408e00000700008808908c08309209008d08b082,
    0x09408d08c08709308b09208a082,
    0x08400000019509500000018808800007e07a07900009608808908a08b09008f08d08c082,
    0x08f08608b08809508208d093090083,
    0x19209219309308a08908208800006100008808508e08f09008d08c,
    0x18808800000019309318a08a18908918808800007907100009309208f08e08208a09008908d08c083,
    0x19209208308908800006100008808508f09008d08c,
    0x18b08b18808818608618508500000018708708a08908800000018508500000019209200000019109118e08e18d08d19209208400005e05104e03c02c00008f08309608908208508a08e09509008d08c,
    0x18f08f00007d00009609008d08709409108908b08808e082,
    0x09208a08f08408708e08808208b089,
    0x18208209200000009609418408408e08700004a00b00009208708e08308208808b089,
    0x18408419009000000018208209200004c04a00009208609509308b08a08908808c082,
    0x19409418408409218208200004a00009609308e08c08208808b089,
    0x18c08c00000009408a09618408408e08700004a00b00009208b08a08208e09508f08c089088086,
    0x18208200004a00009208e08a08708308f08d08808208b089,
    0x09609008f08c08a08708e08809109308b082,
    0x18f08f08a00000018208208500004d04a00009308d09008908808b08608f09208e091087082,
    0x18408418308300000019309319109118908918708718408409000007a03b00008e09108c08a09309009208508808b089087082,
    0x18608618308318208208500002a00008209508308e08f08808b089,
    0x18608618308318208208500002a00008608209509008909108b08808f08408e087,
    0x18d08d08708e00000018d08d08708e00000b00700009208208b089088,
    0x08a08d08208b088089,
    0x18d08d18b08b00000018d08d18b08b00005304b000087094090089092082086088,
    0x08808709208208b089,
    0x18c08c09008a08700004700009308909108b09008d096094092088082,
    0x18a08a00000019409418a08a18308318208208500005805600008408709108d08608b08908c092082,
    0x18408400000019509518808818d08d18908918208218408408300000019609619209218c08c18a08a00000018c08c00000018508509408a08700006c06a05805600700008e08a08f08c08609208709508b089088082,
    0x08d08a08909408b09108e082086088,
    0x08509609409008e09108d08808908b082,
    0x18f08f18608619309318a08a00007800009008e08408808708608c09208b082089,
    0x09008c08d08708609208808908b082,
    0x09208708408308e08b089088,
    0x18e08e09400004800009409208e08a08308208f08b089,
    0x09108909009608708e08808d084,
    0x18408408e09608700000700008708e08a08308208b089088,
    0x19209200000018e08e09000004602300009008708608208309208d08f08408e08b089088,
    0x18d08d08718408408e09400000700009409209508608b089088,
    0x18408400007800009208609309508f08908808a08c082,
    0x08809208d08208b089,
    0x18f08f08c00000018708709000006906700009209109008d08708909609308b082,
    0x18a08a18308308500004e00009108708609008f09208d08908b082,
    0x08f09008d08508609208708208908b,
    0x18808808c00003900009108808908709608e08208b,
    0x19209218208218608618308308500005e00008f08609009608b08208d089,
    0x08908709208f08208b,
    0x19209200000019209200004602600008209208308b08d088089,
    0x08e08308a08208d08f08b089,
    0x08c08a08808608308209109008f08b09608408e087,
    0x08d08708e08a08308208b088089,
    0x19209208300000018d08d09000004603300009409108e08808308b08c08608208409009208f08d089,
    0x18308300007e00008509608c09108908408d,
    0x19009000000018808808409500000018f08f00000018b08b00007f07907103900009109008d08709609308f08b082,
    0x18608618408418308318508500000018608609500005e05a00009509209008e08408f08608c09608b08d089082,
    0x18e08e00000019209218308300006005a00009509009208c09308f08608708a08b089082,
    0x19309318a08a18708718408418508500028b08b08308700038b18b18318700003701c00018a08a18908918b08b18308308500003002e00008e08808608509508f08b08308d089,
    0x09308a08209008e08809608c08d08908f086,
    0x18308300007e00008508f09608e09108d08c095089086,
    0x29409428808800029409428808800039419438818800039419438818800007d07b04504300018b08b18808818c08c18708708f00000018308319209219109118b08b18808808f00000018308319209219109118b08b18808808f00003f03d03b00008908708d08b08a088082090,
    0x08b08808208a087095085090,
    0x19209218b08b18808808f00029109100039119100007b04100018b08b18a08a18308319109118c08c18808818708708f00029109100039119100007704100018b08b18a08a18308319109118c08c18808818708708f00003f03b03700008a088093091089087082090,
    0x08b093084095087085090,
    0x18f08f00019500009500007f04100018b08b18e08e18a08a18708718f08f00007f03f00008c09608909008e09108b088082,
    0x18f08f00000019609609400019500009500007f04100018808819109118c08c18708718f08f00000018c08c00007f04c03f02f00008c08a09208709408b09108808e090082,
    0x18f08f00018a00008a00005001500019009019609618e08e18708718408400000018408400028808819500038818809500007f04100018b08b18c08c18a08a18708718f08f00000018e08e18c08c18b08b18908918808808f00007f05c04c03f03700008609608909508b08808e090082,
    0x18a08a09400000019609609400000018208200004e04c04a00009208609509409008409308a08b09108908c088082,
    0x18b08b08300000018708700005603f00008f08a09608b09308609509008e088082,
    0x19209209408600000018808800028508518e28308300038518508e38318300002d00800018708718508518408418208209419609600004804702c00009608f08209308708a08908b088091084,
    0x18808800000018608619609609400000018708700000018c08c09600005502c01f00f00008f08d08909308b09208608a08209508e08808c084,
    0x18408400004c00009609308e08608408508b08a082095090088,
    0x18808818308309419209218f08f18208208600000018e08e18708700028508508728308300038518518738318300003d01800018708718408418208219609618508500004804702c00008309608f08e08708208a08808b091089,
    0x08808f095084089091,
    0x19309318b08b18708708f00038d18d00028d08d00007f04900018d08d18b08b18908919409418608618808808f00038d18d00028d08d00007f05100018d08d18b08b18908919409418608618808808f00003f03702f00008908709609408a088082090,
    0x19609618d08d18908918708700000019609618d08d18908918708700001700f00008709609409508808208a090,
    0x38d18d00028d08d00038d18d00028d08d00006f06105f05100018b08b18708718c08c18808808f00000019309319509518608618b08b18708708f00000019309319509518608618b08b18708708f00003f02f01f00008a08808b08d089087082090,
    0x18408400000018e08e18b08b18908918808818f08f00038d18d00028d08d00005f04100018b08b18308318c08c18a08a18708708f00006c03f01f00009208c08809408d08a08708e090082,
    0x18408418908918e08e18508518208219109100019508800009518800007f04100018b08b18c08c18a08a18708708f00000018608619409418b08b18808808f00004c03f01f00008d08a08608308c09609409509008b08808e082,
    0x18e08e18b08b18808818708708f00019508800009518800007f06100018b08b19309318608618a08a18908908f00003f01f00009608a093089082090,
    0x18408400009518800019508800006105f00018b08b18c08c18908918808818f08f00000018e08e18b08b18a08a18708708f00000018a08a00006c03f01f01d00008808c09308909009608a08708e082,
    0x18408400000018608600000019409418b08b18a08a08f00038d18d09608800028d08d19618800005f04100018b08b18308318c08c19109118808818708708f00004c04003f01f00009208f08c08b08a08509008409108e088089087,
    0x09608800019618800007f04100018b08b18c08c18808818708718f08f00000019609609400000019009018b08b18a08a18908908f00003f02401f00008508409108809608b089082090,
    0x19209218b08b18908918808818f08f00000018808800029109108800039119118800007f06100018b08b19509518608618c08c18708708f00003f03d01f00009508509309408a08408d087082090,
    0x29209200039219200006103f00018b08b18a08a18808818908918708718c08c08f00028308300038318300006802d00019009019609618e08e18708718408400000019009009208200029209200039219200006105f00018b08b18a08a18808818908918708718c08c08f00028308300038318300006804d00019009019609618e08e18708718408400000019009009208200000018608619309318b08b18808818708708f00005f04c04203f02c02201f00008209508509008b08a088089087,
    0x18e08e18c08c18b08b18808818708718f08f00000019309308500000018708719409408619209208200038d18d00028d08d00003f02100018b08b19209219309318608618c08c08f00005f05204201f00008a08908b08509309109408708d082090,
    0x18808808b00007500009508409208a08e09008208c,
    0x09208408209508308d08b08e08c08809008a,
    0x18a08a08609400000019209218a08a09308508200002602200009509308408308e08c08b08909109008a088087,
    0x18a08a09409208200000018708708f00002200f00009408808d08208e09009508a087085,
    0x18708708f00001f00009409308708608f08d08e08208c08a09508b088090085,
    0x18308319609618d08d18908900000f00009509308b08409408808708d08208a090,
    0x18b08b18808809108900000019609618c08c18808818708718d08d18908900003901f00009609308b08809108908408508c09508208a08e087,
    0x08408308c08709108b08909008a088,
    0x18708700000f00008b08908209308609508a08d08c08408e087,
    0x19609608600001400009608408708808b08a095085090,
    0x08808f084095087085090,
    0x19309318508508419009008200000019309318508508419009008200004202200008e08b08808a095087085,
    0x18a08a18508508308200000018b08b19209208619309308208500000018d08d18908918708708609600005204200700009308808f08508209508a08708d090,
    0x09208409008e09108b08908d08a087,
    0x09508408b09008f08d08e089091,
    0x19609618408408618308309409308500001200008e09209108308b08a088089087,
    0x18e08e18c08c18908918808818708700007700009208e09508508408c08808a090091089,
    0x08f08709108c08909208d08b082,
    0x18908908708e00000018508500004304000008e08308a08c09608208909108b088084,
    0x18808800000018508500038e18e28308300028e08e38318300002501400018a08a18708718608618508519609618408400005304003800009309209108f08608308d08b08409608c09008a089088,
    0x09408709209108a09308b082,
    0x09108c08809408708e09608208b,
    0x18c08c00000018908918808818508518408418c08c00000018808808c00006005c05b00008e08709609108908d08208b,
    0x39519528608628408418e00029509538618638418408e00001d00400018608618308319609619509519109118f08f00002000009008508209608908408c09108e08b08d,
    0x09600019600007f00500018908918708719109118f08f18808800000018808800000018508500028308308700038318318700003501c00018a08a19609618708718408418508500000018408418208218b08b18a08a18308308500007b05b04003002e00009209108709308d08908b08a083,
    0x18508500000018408400039519528608628408419300029509538618638418409300001500c00018608618508519609619509519109118f08f00006005002000009609008e08409308a09108c08908d,
    0x18308309300000019409408600005604c00009208509108f08308e08b08909008808a096082,
    0x08809208d094096082,
    0x18c08c00038d18d38418428208228408438218209000028d08d38218238418428408428208219000005202500018c08c18408418208219209218d08d18508500000019409400007807606800009308a08509409008f08309608208b,
    0x38d18d38418428208228408438218209000028d08d38218238418428408428208219000005202500018c08c18408418208219209218d08d18508500007600009108c08909208a08508309308208708b,
    0x18308318208209300000019409400000018708709409208200002a02802200009208808e08508908d08209608f09109008b,
    0x08c08808309409608208e08708b,
    0x18408409500000018408409500000018608600000018b08b00007d07605805600008c08409309409208d08b083096082,
    0x19309318308300005800009308508d08c09408308e08f09608a082,
    0x09308708208509608f08a08d090,
    0x08b08c08909008e082,
    0x18f08f00000018f08f00000018e08e09000000018e08e09000007b07704904500009008909108b08808e082,
    0x08909408c09008e082,
    0x08808b08909008e082,
    0x18a08a00000018c08c18708718608618508508318e08e18208208a09400005f00700009608a08708d08908809309109408e082,
    0x08709108809408e082,
    0x18f08f00000018e08e00007f04700009408a09609308e090089082,
    0x18908909500000018b08b08f00007901b00009509108808708909309009408e082,
    0x08d08308208b08809408c09008908408e,
    0x09600019600007f00100018808818d08d18c08c18a08a18708700000018208200007f04600008e08308a08808409609008b089082,
    0x19109108808b00004300008308909108608c09008e,
    0x18a08a00003f00009609408309108808b08909008e082,
    0x08308208b09108c09008e,
    0x19209218b08b18a08a00006700009308f08a08708209209008c08e084089,
    0x18308300000018708718608618a08a18c08c18408419209200000018408409200007807606600008709608e08a093090082089,
    0x08208709109008c08e,
    0x18808818708718208218608608308500000019209218608608518708718208200038e18e09428808800028e08e19438818800007f06100018c08c18b08b18708718f08f18a08a00005604601f00009609408a08708d09308b08209008e089,
    0x18408409508d08900003900009408f09508209108809008c08708608e,
    0x18708700001f00009609408d08c09108b09308209008908e088086,
    0x18308300000019409418608618408418208209200000018e08e00000018408400007e07605705600008b08209609108f08e09508409308808c089086,
    0x18a08a18508508318208200000018708708500005604600009508709608408908f09108e08c,
    0x18c08c18708718508518208218b08b08309600000700008c08a08808709609109308b082,
    0x09109508a08709608b089093082,
    0x08f08308808208b08908708e,
    0x18208208500004600008a08308f08d08b08808609308208708e091,
    0x18c08c00000018708700003701700008c08a08308808509608f08708e091082,
    0x18508500000019409418508518308300000019009018c08c18708700000018a08a08d08c08900000018708700007605603f02901f00009608408d08b09508708908308e086093082,
    0x18f08f18708718208218608618308309200000018a08a09218708708d00004c04b00008308a08f08708e08808b091,
    0x09308200002200009508608f08808c08708e,
    0x18208208600000018b08b09208618a08a18c08c08d00000018e08e18708718a08a18308318508500029009000039019000003501a00018a08a18708719209218208218408408500004404303002e00009609508e08609308f08b08208a09008d089,
    0x09508608308b09008f08e08d091] = some [] := by
  decide +kernel

-- p = 43, a1 in [10, 21], 56 certified tuples
theorem c13 : mainCheck 43 10 12
    [0x09208d09109308b082,
    0x19509518a08a08c00000019509518a08a08c00003d03b00008708d09108908808e08208b,
    0x18a08a18708718308308500039519500029509500003501a00018a08a18608618408419509518208218308318b08b08500039519500029509500003301a00018a08a18608618408419509518208218308318b08b08500003002e02c00008a08308f09308b08208d089,
    0x18d08d09108f00000d00009508708d088094096082,
    0x18c08c00000018908909500006c03d00008c08508f08608908809009108b096082,
    0x18f08f09500007d00009509108408d08908609408808b08208e,
    0x19509500000018608608508300000018b08b00000018208200007e04e04d04600009509108808909009408b08208e,
    0x18e08e09409200000018908909508f00004401d00009409008708308209108809608b089084,
    0x09608c08608909008e08809108b,
    0x19309318608618308308500005c00008408b08908708d08c086096082,
    0x09408a08308f08808209009608b084089,
    0x18a08a18808818208218b08b18d08d18e08e09000003100008608408809108708d08c08e,
    0x08c08609609409008d08908208e08b,
    0x19209200006400008e08c08309408b08f090096089084,
    0x18c08c18a08a18608608508309508f00000d00008d09608e08409008a08808b089,
    0x18508519309318608600005c00008e08408b08708608d08c096082,
    0x18808800029009000039019000003701a00018b08b18a08a18708718308308500000019209218e08e19609618a08a08500000008b08f00007903002c00d00009408e08708608408208f09609008b08d08308a089,
    0x08808708a08208d08c096086,
    0x19209218c08c18208219009018408400000018808800005c03900009008609408309608408b08708a088089,
    0x08f08908709608b082,
    0x08808908708e08208b,
    0x08b09108f087096082,
    0x08709609109308b082,
    0x09508808f08d094096082,
    0x08908709609308b082,
    0x18508500000019409408500000018208208600007804804600009309108d08f08608908709608b082,
    0x18c08c00009000019000005402700018908918a08a18608618508518c08c00007807600009408708d08f08609608208b,
    0x18600008600005402500019209219109118a08a18508518308300000018208200007804a00009508e08b08608d09108f087096082,
    0x18c08c00000018208200007804600008508908709608609308208b,
    0x18508500000018208200007804400008708309108f08d09409608b082,
    0x08708809408e08208b,
    0x19309318608618308308500000018608600005805600009509308f09408d08608908709608b082,
    0x18408400000019209208518308300007c05400009508308f09408d08908709609308b082,
    0x08908f08708e08208b,
    0x08b08308808908708e,
    0x18708709200004400008309408d08708408808909608208b,
    0x09509108208808308b08c08708e,
    0x08308809608908708208e08b,
    0x09409308608308f08408d08b08808c09108708e,
    0x18c08c18a08a18308308500019308300009318300003701e00019209218208218a08a19609618b08b08500003002c00009608708b08208d089,
    0x19309318c08c18808800003d00009208c09008f09108708408e08d089,
    0x09008c08408708e08d,
    0x18508500000019309318608618308318508500000018608600007805805600009509308f09108d08c08708b086096082,
    0x09408808709108f08d086096082,
    0x18808800019308300009318300003301e00018a08a18b08b18408418308318508500000019209218208218f08f18a08a08500000018a08a00007d03002c02400008308408b08208709608f09108d089,
    0x19109118808818708718408419509500000019309318208218a08a18708718408418508500039519519308300029509509318300003301a00018a08a18608619109118b08b18308308500007d03002c00009408608409509108508f08d08708a08b089096083,
    0x09408b08409508808f09108708c08d082096086,
    0x18408400006000008709609408308e08d08f08b093086,
    0x28708728308300028708728308300038718738318300038718738318300003b03701a01600018a08a18208218708718408408500000019209218b08b18908918608618708718a08a18308308500000019209218b08b18908918608618708718a08a18308308500003002c02800008b08709609008208d089,
    0x39419400029409400007f00b00018908918708719109118b08b18808800039419400029409400007f01300018908918708719109118b08b18808800000018908908c08d00000018908908c08d00038c18c00028c08c00003b00e00019309318a08a18708718b08b18208218408408500038c18c00028c08c00003b01600019309318a08a18708718b08b18208218408408500000019209218708718a08a18308308500007506d05104903803002800008d09208608f09308908b08a083,
    0x18b08b18a08a18208208500029009000039019000003b01e00018a08a19009018408418708719209218308308500029009000039019000003b02e00018a08a19009018408418708719209218308308500003802801800008b08208709608e08308d089,
    0x38318318700028308308700004e01b00018b08b18a08a18308318708718208218508500038318318700028308308700002e01b00018b08b18a08a18308318708718208218508500000018b08b18a08a18408418308308500005803801800008f09508b08a08308d089,
    0x18808800000018b08b18a08a18308318208218508500029009000039019000001b00e00018a08a18608619609618f08f18408408500007d05801800008708408309609008e08f09108d089,
    0x18708708e00008708300018718300005b00e00018a08a18c08c18308318208218508500000019409419309318b08b18a08a08500006505801800008608708d08308b09508a088089,
    0x18a08a18708718308318208208500000019109118b08b18708719509518808800008708300018718300005b04e00019209218e08e18a08a19609618f08f08500005803d01800009208309008408e09309108f08d089,
    0x18308300000018508518408400007802800008e08208608509108a08f09609008d089] = some [] := by
  decide +kernel

-- p = 53, a1 in [1, 2], 195 certified tuples
theorem c14 : mainCheck 53 1 2
    [0x08408908809209008e,
    0x08309408c09008808b08e08a,
    0x08309409008f08b08a,
    0x08308908d09009108c,
    0x08308a09308808e08b,
    0x08309208908f08b08a,
    0x08309208908f08b08a,
    0x08308e09009309108b,
    0x08408908808d08b08c,
    0x08308a08d09108b08e,
    0x08308d08a08f08b089,
    0x08308b08f08d08a089,
    0x08d08a08308f08c09209008b,
    0x08609008d08808c08a,
    0x08308a08b08c08d091,
    0x18c08c00000018c08c00005305200009708d08908c092084090091,
    0x38318300028308300007402600018a08a18208218508518708708419709700038318300028308300007402700018a08a18208218508518708708419709700005705600009708f08908a08d08b088082,
    0x08208d08908b08a08f,
    0x08208d08a08f08908b,
    0x08208d08a08f08b089,
    0x08208a09008d08b088,
    0x18708719509518a08a00000018708719509518a08a00005705600009708508208d09008e089091088,
    0x08209208808e08b089,
    0x08208e08908f08d08b,
    0x08208d08b08a09008f,
    0x08208908809408c08e,
    0x08b08a09108f08c08908e082092,
    0x08209208a08f08b089,
    0x08209208808e08b089,
    0x08209008908808c08a,
    0x08208e08908f08d08b,
    0x08208d08a08f08b089,
    0x19009000000019009000002f02e00009708408208c08b08a08d089,
    0x19709718508500000018908900000018508500000019509518608618508518408409b00038518508728308300028508518738318300006703400018808818408418308318c08c18508500000018408400007e07d07605c05604c00009409008b08809308409508609208e08309908a,
    0x18c08c00000018508500000019509518608618408418208209b00038518508728308300028508518738318300002701400018308318208218c08c18508519809819209200000018408400007807603c03602c00009709408b09308308809908409608f09208a,
    0x19709700000018208209b00000018508500000018d08d00000019609600000019909900007603c03602c01c01400008b09608509008808309908e09308a,
    0x19709700000018208209b00000018508500000019a09a18408418308319909919809818f08f09b00000018608600000019909900007603c03602c01c01400009409308b08509508808309908f09208a,
    0x19709700000018208209b00000018508500000018408400007603c03602c00009509008b08908408609808309908e09308a,
    0x19709700000018208209b00000019109100000018508500000018408400007603c03803602c00009609508b08308208408809908f09309208a,
    0x08509808a09908d08808b084093,
    0x18408409b00000018208209b18408400003c01c00009609a08f08808508a092,
    0x18808809100000019709700000018c08c18408409b18808800000019509500000009b18c08c18508500000018608600007705e03702c01e00c00009a08b09409308a09208208f089096086,
    0x18f08f00000018608600000018608600001700e00c00009208b08e08208809608a094093089086,
    0x18308309b00000c00009b08c08509809508408808909409308f,
    0x18f08f09900001400008509608908208f08a092095086,
    0x19509518208218b08b18e08e18508508400002c00008b08a088096085089095087092,
    0x08908808409908f086095087092,
    0x18d08d18c08c18908918408400000018208200000018408400007c06005c00008909908f087092096085095086,
    0x09408a09209008708809a086096095093085,
    0x09908c088089084096086095085093,
    0x09809708709608b084089092,
    0x09508609708808e084089092,
    0x09508a08609b08908e084088092,
    0x18908900006f00009709508609909609a08d09309208808e084,
    0x09508609108508709008409908f,
    0x18c08c18708718808818b08b18408408200000018408400007405400008f08708b09b085095086093,
    0x18708718508518608600000018b08b08200007c07400009808a090085084097089088092,
    0x19109100000019909900000018b08b18308308400000018f08f00007706c02c02400009208509b09308808f089098094087,
    0x099089092096095086085,
    0x18b08b18a08a18608618708700000018708700000018b08b08200000018708700007c07a06c05c00009709508f08c08908d08409008509b088093,
    0x18a08a18908900000018908900038918908d28508500028908918d38518500005602e00018f08f18708718508519609618908900000018b08b18808818608618708708200000018708700000019109100007f07d07905c04c03f00009509008f08e08709809209a085093086,
    0x19009018d08d18608618408400000018408400000018408400000009b18608600007006c06805000009508c08b08808508709a09408309808e08a,
    0x19b09b00000019609618708718508500000019a09a00007807006800008508d08409108309908b093088,
    0x08509308d09009908b083,
    0x09508509a09009808f09908b08308a,
    0x19909918808818d08d18c08c18608609b00000018d08d00003002800008508b08408309908e08808a,
    0x19609618708718608600000009b18608600007003000009508e09a09408309808c085093,
    0x08509a09809908d08808b084093,
    0x09508b09408308408909a08d088,
    0x19109100000018808800000018b08b00001f01700f00009b09509308808e08a09908b083,
    0x09508709a08f09909809208b08308a,
    0x18d08d00001800008208f08308409909208b08808a,
    0x09508909a08e09909809208b08308a,
    0x19a09a18208209b00000019909900000019909909a00001800c00800008608208b08309908e08808a,
    0x18e08e18d08d18b08b18c08c18908919009000006f00009008f08e08909b08509708a08808b084093,
    0x09408b09509808c09a085093,
    0x09908809a09409008b09608f08308a,
    0x08b09a08d08408a094088,
    0x18708700002800008508309a08c08809408a,
    0x09b08509609109308b08909a08e083,
    0x08709a08c08309408a089,
    0x08e09a08c08309408a089,
    0x08209a08c08609408a089,
    0x08709a08c08308a093094089,
    0x09609508708608500000600008608409a08e09408908a093088,
    0x09a09208208d08c08708309509408a089,
    0x09a09608709509308a09208b084089,
    0x09a08b09508f08309408a089,
    0x08b08809a09308308f09408a089,
    0x18c08c00000018408409b09008b00006000700008709208b09a09908408f08a089,
    0x08b09a08e08308a094093,
    0x09508c083089088094093,
    0x08209a08b08608a088093094,
    0x28408418318d00038418408308d00007006b00018b08b18808808509709508600000600009b08408309209708208e08a093088094,
    0x09b08609708b083094093088,
    0x09b09008e08c08b09a086095089084093088,
    0x09508b084093094089088,
    0x08a08608b09a08d084094,
    0x09a09809708809208a08908f09508d09309408b084,
    0x18708708200000018308318708708200005805400008c08409a08d089088093094,
    0x08c08d08b08509609b09508908f083,
    0x18b08b09000000018c08c09b00004f00400008608508209a09209808308c093089088,
    0x18308308400002c00009509408709008509708608309608f08a,
    0x18408400000018c08c00006c05c00009408b08a083097093089088096090085095092087,
    0x18308300005800008a08908408809408c09a093085,
    0x18308300006000009308d08608409a08c094088,
    0x18208200000018308300000009008e08b08409a00007005001300009909008c096092088094095093085,
    0x18208200000018b08b08d08c09a00006001300009a09008a096092088094095093085,
    0x09a08c096084086088094095085093,
    0x09a09909509708408c08808609408a,
    0x18408400005400008309a08f087085094095086093,
    0x09508709608b08808c09708d09b091083,
    0x19109100000018b08b18708718408408218608609a00006301b00009608c08509209a08808709709409009b091084,
    0x19609600000018908900038918908d28508500028908918d38518500005202a00018508518308319609618908919409418808800000018b08b18808818708718408418308308200000018708700007e07d07905c04c00009509208508f08609008709a094093088,
    0x18708709800000018b08b09900005603b00009709509308f08909608b09a09208d08a088082,
    0x09508b08708209408609608908a,
    0x09508b08f08209408609608908a,
    0x08b08208f09609409a08908608a,
    0x09309108d08908c08b08208e08a08708f09a088085,
    0x18308300007800009408808609908b09208a09a08e089085,
    0x19409418c08c18b08b18908908d00000018b08b00000019409400000019109109a08608500007707305d02200009b09908409a09608e08209808608a09308f088087,
    0x08d08308b08908808608e09a085,
    0x08d08408708508b08e09a088086,
    0x19909900000018f08f00000019809809000000018c08c00006c06b05f05700009a09509209309108a08208809709408b086,
    0x09008d09709509308708a08908509609908b082,
    0x09b093098089096095087092,
    0x09b09008308f08b00000b00008f094086096092087095089085,
    0x19609608308200002400009508209608809308e09908908a092086,
    0x08909508a096087092,
    0x09509b08709608b084092089,
    0x18c08c00007000008909509008b08209208a096085,
    0x09508908b09608a08f082092,
    0x08608b08a09908f082092,
    0x19909918208200000019809800000019109100007006005000009309608709208f08a089095085,
    0x08c08909809b097096095087092,
    0x19809800006000008b08408309b09709308e089087092,
    0x19709719409419109118408419809800003000009b09008409809608a08208f095087092,
    0x08908808408209908f086095087092,
    0x09a08808509508908209908e08609208a,
    0x18908908c00005300009808b08a09a08908608809708d082,
    0x19409408c00003300009809609208a08908509709308b082088,
    0x18908908c00003300009608b08a089084098086097092085088,
    0x18b08b00000018e08e18b08b18908918208208d00007707300009708908609108408a094090088093,
    0x19409408c00006b00009809608309208f08b08609709508208d08a089,
    0x09608e08a08909208609809508d082,
    0x08b08a08909b084098086097092085088,
    0x18408419b09b19009000001f00008e09b08b084089086097092085088,
    0x08a08808e09409a09208b082089,
    0x19409418c08c18608618408418208208300000019009000006c04f00009909409208208b09a08a08708908e088085,
    0x08908608408809408c09a093085,
    0x09a08e089096084094088086095085093,
    0x18308300000018e08e18c08c18b08b18a08a18308308d00000018b08b00000018b08b00000019609619409419209218b08b00007c07b06b04f04d00009a09909208b08608309409709509308808e089085,
    0x18308300000018b08b00000019409418c08c18908918208218b08b08d00000018b08b08d00007c07b06b05f00009909708c08608308908a094093088091085,
    0x18e08e00000019909908d00000019409400000018308300000018b08b00007b06f06d05c05b00009a09909708608309408a093088091089085,
    0x19409418e08e18b08b18908900000018b08b00007b05b00009708308609508908c094088085093,
    0x08c089096084086088094095085093,
    0x19909900008300018300004e02400019909918b08b18d08d18a08a18808809000007006f00009709508d08809a08409609208b086094,
    0x09508908e08409209b08b088093094086,
    0x28f08f08219908400008429309308d08700038f18f18209918400018439319318d18700007707505805600018808809809709508600002200009008309909108209b08b093088085,
    0x18408400000018f08f00007807700009a09909508d08809308209708a08e086094,
    0x08e08b08f08409b092094086097093088085,
    0x09a08e085086089097084093088,
    0x18608600000018408418308308200000018608608400006205404400008f08309a08b085094095086093,
    0x09509209708909408b083088,
    0x18a08a00000018908900000018308308200000018b08b00000018608600000018708718408418508518608608200007d07905c05405204c00009508909008f09208808b09308509a086,
    0x08808e08b08408d09a098094086,
    0x09308b09b089087095092085,
    0x09208d08809108909b08508a09508f082,
    0x09308e08409a08c08808708908a094,
    0x18408409a00006c00008c08208809208a089098094087,
    0x18d08d00003f00009a09108709708e09808808f08a089082092,
    0x09809708709608b084092089,
    0x09808808709708b084092089,
    0x09a09808908808c08209408a,
    0x19609600000018f08f00004c04b00008609b09508908308f09609208409309408b,
    0x18908900004b00009609208708808908f09508d09b08b084,
    0x18b08b08f00000b00009508709708b084092089,
    0x09918208200000019709708500000008b08f00006802e00b00009b09308408c08b08309808808a092089,
    0x18a08a00000019609600000018908900000018308308200000018708700007d07a07905c04c00009508a08808508308f09409209308b08709a086,
    0x18708700000018a08a00002e02d00008708509b09908e09009308908209208a088,
    0x18d08d18b08b18a08a18c08c18208208300003000009108209a09808c08908708a088092,
    0x19109100004f00008b08a09509b09308908e084092,
    0x09508a08609b08908e084092088,
    0x09509708908808c08209408a,
    0x19909900000018e08e00000018a08a18908918608618508518308318e08e00006c06005e00009809608509509409308708808608209b08f,
    0x19909900006c00008f08808c08708508e08a08208d09b094095086,
    0x08a08509109b08b083093088,
    0x08a08509108f09b090084,
    0x18a08a00000018908900000018308308200000018708700007d07905c04c00009509408a09108708b08808508609b093092,
    0x19009018808809a00000018a08a00000018e08e18d08d18b08b00000019909900000018d08d00038d18d28708718500028d08d38718708500005001b00018808818308318208218d08d18608600007d07907806805805600009508509608a08808908208c08709b094,
    0x18d08d00000018608600000019909918408418308309a00000018308300007006e03802800009608b09b08708208f09809408a089,
    0x18408409a00003800009708c08808208a089098094087,
    0x09708b09008c08809208a095083089,
    0x19609600000019509500000018f08f00003402401400008f08908208c092096093086095085,
    0x18a08a00000018908900000018308308200000018c08c00000018608600000019909900007d07905c05405204c00009508c08909608f09209308509b086] = some [] := by
  decide +kernel

-- p = 53, a1 in [3, 3], 248 certified tuples
theorem c15 : mainCheck 53 3 1
    [0x09208d09609008e084,
    0x19809800000018908900000019209209b18908908200000018e08e00007603f01f01700009408d08a09508708e09009908b083,
    0x19709700000019009018808818408418308319709700000018908900007c06c03f00009408808408b09908708309509109308e08a,
    0x18508500000019109100000018908918208209b00000018c08c00007c06c03f03b00008809608a08309308e08b099090084,
    0x18208209b00003f00009208f09508d08409909008b083,
    0x18208209b00003f00008409509309008b09908f08a083,
    0x18908900005f00009508f08e08309409708409308509908c09108a,
    0x09508d08509809008a09408e09308c084,
    0x08a09509008f08b093099084,
    0x09509408b08a09108909309709008d084,
    0x19509518308318808818c08c18508500000018308309909009308a00000018508500000008c09108800000018408400007c06105c05303600009008d08909609809408f09908608308e08b,
    0x09409008509608b09908808308e,
    0x18708700000018408400000008b09108809308a00007e07604300009109008e09508508c08908f099083,
    0x19008c18500009018c08500007c01c00018308318408409909208a00006100009109008809509909809408608b08308e,
    0x19209208b08308a00000019009018808818708718508518408409b00000018408400000018508500004303c03601c00009608209509409108d08c08b08308808f08609908e,
    0x19709700000018508500000019709719009018308318b08b18408400000018708700000019809800007c05c03c01e01600009508808408e09408b08308d08709309808f08a,
    0x19709700000019109119009018808818508518308309b00007c03c00008508c08309608909109308a08e,
    0x19709700000019009018c08c18508518408418308319709700007c03c00009508f09408c08908608309809308e08a,
    0x19709700008800018800007304a00018808818508518408418308319709700007c03c00009209009108c08608309508909308a08e,
    0x19709700000019009018808818608618508518408409b00000018508500000018508500000019509519609618508518408400007c03c01e01c01600008e08d08508209508b08308408909808f09109308a,
    0x18508500000018708700000018508519109100000018c08c00007c05e05c03c00009008308208d08809608f09208a098084,
    0x18508500000018308309908a00000018c08c00007c06103c00008309408b08709808408f,
    0x18c08c00000018508500007c03c00009308a08709808309209608908408f,
    0x19709700000018508500000018308300007c03c02c00009308c08509909008408309608808e,
    0x19109100000018508500007c03c00009408509908f08c08408808309609208e08a,
    0x19109100000018508500007c03c00009708908608b09808309509409008a08408e,
    0x19709700000018508509b00000018508500000019009018808818608618408418508509b00007c03e03c01c00009709608308208a09308808f099090084,
    0x09508a08609708f08409909309008b083,
    0x08e08509608b09009308909908f08a083,
    0x09408909308a08808609908c09808308f,
    0x09308509808b09208a09508908308f,
    0x28508508419708c00009138b18b08c18600038518518409718c00019128b08b18c08600005c04c03c02c00018308308209909208a00006100008609708a08409009809308e08b083,
    0x18508500000019109118508518408409b00003c01c00009809508309309009908808408f,
    0x09409309108409008f09509908e08b08a083,
    0x19309319109118408418508500000018508500003c01c00009609508309308908a09909008408f,
    0x09509108e08909008609709408808f08b09308d084,
    0x09509309208608b09808908a08409408e,
    0x08e08908609908d08509808a08408b093,
    0x09008608408909808508e08c093,
    0x18508508700006a00008608e08d09808908c08b08509a08a093,
    0x09409208a09309108909509708f084,
    0x09209108a09009808b09509308d084,
    0x19109100005c00009608809308408208509409908f08c09208a,
    0x09909308609008c09409808e084,
    0x09509109008b09408908809309608e084,
    0x09308609908b09808908808409408e,
    0x18708718c08c00005c00008a08608309008b09309908f084,
    0x18308300001c00009408b09308808309909108909508408f,
    0x08908809b08b093084,
    0x09809509108809b09908b09308d084,
    0x09008909509309908f084,
    0x08908808409309808709408c08f,
    0x09208409709308e08608509909009808c083,
    0x08908809b08c093084,
    0x08d08609408508e09309008b083098084,
    0x09609508708508f08a09208d090,
    0x08809709208d08b08c091090084,
    0x19609600000018708700007e01e00009909608e08c08b09508f08809a092090085,
    0x18608618408400000018508500001e00e00009509609309a08808f08a092090085,
    0x08d08408c09008a092,
    0x19a09a18608608909400005700008d08708209609408e08c09208a085090,
    0x19909918308309b00003e00009808508b08e08c08808a092,
    0x19709700006c00008d08309609408f08608509808c09208e09008a,
    0x09608408d08b08508a092090,
    0x18a08a00007300009608c09909209008708f,
    0x09209609508509008f,
    0x18508518408418308319a09a19609600000018508500002e00e00009808809a09508708e099092090085,
    0x18508500000018708700002e00e00009b09108e08b08a08208408309008c09709809308f087,
    0x18708700000018508500002e00e00008609a09209008809308709108b09508e085,
    0x18508500000018708700004e00e00009008a08509809308808b09108d09209908e087,
    0x08808a09209908708f,
    0x09209608b09708c08709308f090084,
    0x09509908408709309008f,
    0x09908808408f08c093090,
    0x09208709508808409109008f,
    0x09409208c08809308509808409508608e,
    0x08d08b08509209809109308c090084,
    0x09508808708e09b08a09708b091093090084,
    0x09508808608e09b08408c08a08b085093,
    0x18508509600002600009b09508408f08709209009808c091085,
    0x09b09808408b08c093,
    0x08f08609609508409009a08c085093,
    0x09608d08c08b08908e092084,
    0x09208508c08709409908609708408f,
    0x08c092099090097084,
    0x08509709908809208409008e,
    0x08f097099092090084,
    0x08b08609708d08508409009808708f09109208a,
    0x09009708909808a09508609408408e,
    0x09b09909108d08809309008e084,
    0x09508600006600009508a08608509208708308409708f09109008b,
    0x09209809908709709008408f,
    0x08d08c09108909308508e097084090,
    0x08f092099097090084,
    0x18a08a00000018908918808818708718608618208200000018608600000009508600000018708708908209b09400007306005e04600700009908f08608b08709209109008508309808c,
    0x09808608809108c09209908708f,
    0x08809408709809708f090084,
    0x18208200006000009809708b08c09209909008f087,
    0x09709108b09508909409308808d08e08c083,
    0x09209609708f090084,
    0x08809b08b08c093084,
    0x19409418808818b08b18a08a18908908200004f00009609508c09009408408808308d,
    0x08e08c09009608409308808308d,
    0x09009608409308e08908308d,
    0x19509518708708400006a00009408608509609009908b08308e,
    0x08908b09308209609008d08a08e,
    0x09308b08d09009608f08a083,
    0x09009508208b08708309908f08908e,
    0x09008b09509808f08d08908308e,
    0x09809408b08908208f09909008408e,
    0x09408b08908808208f08d09808608e,
    0x19b09b00006000009709009509208308e08d08908408f,
    0x19b09b00000019409408800006005b00008b08609009608308e08d08908f,
    0x19409408c00002700009608f08409709108e08b08209008808d,
    0x09809008f09208308809608408e08d,
    0x08409008b08809308d,
    0x08c08a09008b08409308e08d,
    0x18208200005800008f08608208a09008c08d08309209608e089,
    0x09808c09308408e08d,
    0x19509508b00007700009008a09909a08e08d093088084,
    0x18508508700003e00009708e08b09008a08909308d,
    0x18f08f00000018f08f09800004b04200008e09808c09408809309708d089083,
    0x19809800006c00009508808708209309409908f08e08908d084,
    0x18c08c00000018a08a00000018908909208b00007f07b00700008909808e09908f08d084,
    0x09408809809209008d09608e084,
    0x19409408b00002700009008b09809409608e08d084,
    0x09508e09808d08f084,
    0x08b09508209108a08909308f08d,
    0x19209208a00002700009408f08a08c08509508208e09008b099087,
    0x08f08808508c08a09209008e099087,
    0x19609608600000018f08f08a00005600700009309109b09208b08408d08f090095087,
    0x18e08e00000019109100000019109100004d02b02700009608909509208e084088087099091090085,
    0x19309308a00000019a09a00000019409400000019b09b18208219209218908908a00000018808800000018908900007706c06b05703702700009908f08709409008809208e08908d084,
    0x19509509800000018208209818f08f08a00000018908900000019a09a00000019309318f08f00000018808800006e06d05703c03b01700008f08a09908709009208d08e091088084,
    0x08d08508908809108c094087,
    0x18c08c08900004700009408809209008e09108c08d084,
    0x08d08809609b08909008e092084,
    0x19b09b19309308a00000018908900000018908909b00002f01700f00009109309208e09008d096089084,
    0x08f08a08e088092099090084,
    0x18808800000018a08a00000018a08a00003702701700009308f08c09109408a08e08d087,
    0x08c09608e093099091090088084,
    0x08f09309109b08e099090084,
    0x19309300000018a08a00000009808608209b00007f07700600008908608f08808d09509908c094087,
    0x18408400000019009000000019209209300000018f08f00000019109100000018908900007a07905f05705304f00008c09008f08e08b09409108a08d087,
    0x18808809209300000f00009509308808708409708909108c09008d083,
    0x08b09308e08809909b090091084,
    0x18708709800000019109109b00005603f00009408908608a09808809709608b08e09008d082,
    0x08609309608f08a08208d090,
    0x08509309608f08a08208d090,
    0x08e08a08609209908c095089082,
    0x18e08e00000018e08e08b00005901300009708f08b09909508709a092090085,
    0x18a08a00000018e08e00005b05900009609208808209a09509108709009808d08f08e086,
    0x08d08509a09709109408708f08909208b082,
    0x08c09509108708f09008b08408909208e,
    0x19b09b00007e00008c08908508d08409008a09a087092,
    0x08e08909608808608f08d09808a082,
    0x08d08a09a087085092090,
    0x18a08a09400004b00009609508908a08708d09a09009208e086,
    0x19209218e08e09b08308b00000b00008d09508509008f,
    0x09608d09508509008f,
    0x09409208c08608908409608709009508208e,
    0x18408400005600008c08b08808608509508408a08909608708e092,
    0x08d08708c08b08908408809208e,
    0x18608600007200008509608408d08909008e08b092,
    0x19709718208219209208c08a00000b00009708609508e09008b08a08709208f,
    0x09509008208d09109608e092089084,
    0x09708608e08a09608808209008d,
    0x09709108d08908408f08c090093088,
    0x08c08a08e08408609709209008f08d,
    0x08608a09309608808209008d,
    0x08c08a09309608808209008d,
    0x18308300000018908900000018e08e09608400006005f00a00008e08d08a08f092088090,
    0x09108b09708f08a08209008d,
    0x09208a08909408c08309808d08608e,
    0x19709700000018708700007a06e00009809509208608f08b08208c09108a08909408e08d,
    0x09408808209708708d09609008e084,
    0x09408c08408d09608209008e,
    0x09608a08709408c08f08208909208408e090,
    0x09809408a09209308b08c08308e08d,
    0x18308300000019b09b18308308b00005004f00009209908e08c094093088084090,
    0x09208b08709109008808c09308d08e084,
    0x29309308819108300008228d08d08908408500039319318809118300018238d18d18918418500006f06d03002e00018e08e09509709608400004200008709609108809309208c08d08e086,
    0x08f08708608409608d08b088093090,
    0x18a08a00000018a08a18908918608618308318208209a00000018608600000018308309808709b00007305c05a00600008b08409509808808608509208f09608709009408c,
    0x18b08b00000019309300007f03b00009509408f08b09808808c09609708d089083,
    0x19b09b00000018f08f00002802700009608b08609708808308d09209108f08909308c,
    0x08d09609708408f090,
    0x18d08d00006a00008908509708409308f090,
    0x19309300003f00009309109209008408808608d08f087097085,
    0x19209200004f00009909408709609108809209008b08908208e,
    0x09108709608b09008908808409208e,
    0x08609108708f09908909708b082,
    0x19809800000019409400007807700009909108f08e08908209509208809708d084,
    0x19209218908918808808a00007b00009408e09509708f08b08408d,
    0x19a09a00000019a09a18608618b08b19009018f08f18d08d08a00007807700008609908f09008809109208b087097084,
    0x18308300000018208200000009609809508708400007c06c00600009808609708809408f09009208e089,
    0x09308d08c09008e09608a082,
    0x09508f09208e08c09708a099082096085,
    0x18c08c00000019109118c08c00000018a08a00000019909900007f07d07b05e00008908808509709a08b08409209008f08d082,
    0x19909900007e00008509608908708b09708d088084092,
    0x09708708609808b09208f08408d,
    0x08608d08a088092090,
    0x08708d08a088092090,
    0x09408e08609008908808c09208509608f09808a082,
    0x18a08a00007700008709808609108e08c08f09208d090088084,
    0x08e09208b08a08409109008f,
    0x08308d09508708809109008f,
    0x09518908d00019508918d00005e05c00018708718208208309b09400000700009608908608809409109008509808708f,
    0x19b09b18908919409418a08a18808800000018a08a00000008a08c00000018608600000018908908809409208b00007f07b06305600700009208808609708f09808409508b08908e082,
    0x18408400005600008c08a08409209409808908708e096082,
    0x09409208709108908209608409008e,
    0x18308300007800009609208f09808c08609509008408e,
    0x09208908809408c08309808d08608e,
    0x19009018d08d18708708318b08b08400000019609600002601a00009208c08909408f08d08409008a098082096087,
    0x18308300000019009009909708400007000600009809608409408f09009208e089,
    0x08a08f08b089092084,
    0x08908809209008e084,
    0x19309300000019309318908918808818e08e18d08d00000018a08a00000019709700000018f08f00007f07d03f02e02a00009609009208908609808e09708d08409908f082,
    0x18a08a00000018c08c00007f03f00009909409208f08909009709608d084,
    0x18a08a00000018a08a18808818708718608618508508300000018608600000019109100039119119828908900029109109838918900007d04100018908918508518a08a19109119009018f08f00007f06e06a03f03d00009408a08909608b09808d09209008f084,
    0x09809709609409209008f08b09308d084,
    0x08808909209008e084,
    0x18508509500002a00009608b08a08c08608e08409808f089092,
    0x19809818608600005600009909708c09808608708e096089084092,
    0x18408409500000018a08a09100006a01f00009708d08409b09808f08c08209908909208e087,
    0x09408409608d08808209008e,
    0x08e09009b08f08b084089092,
    0x09808d08709608c08208909209008408e,
    0x18808809300001d00009a08908809408d09709609209008e084,
    0x08b08908809208e084,
    0x09209109709008e08d096084,
    0x09809408908d08b09209609508e084,
    0x09909009b08908808e092084,
    0x18608609a00003300009909809508f08708d08809208409008e,
    0x09709008e08708b096084089092,
    0x09809308208a09108f08808d08c09408e086,
    0x09209809009408808c08308e08d,
    0x19409400007300008f08b09109609208c08d08e084,
    0x08708908208b09109708d08408f,
    0x09108d08f095097084,
    0x18b08b19609608a08308900000b00008909508f08b09308d084,
    0x18808819309308a00006700009008508d08b08909809408708f,
    0x18208209a00000018808809100006c03700009908c08509b09609109808e08b08f092089084,
    0x08d08909108f090097084,
    0x18208200007800009909208b08f087090097084,
    0x185085000058000093091087090097096092089084,
    0x08508608d09808b09609408708f,
    0x09709608608509408b08308f09309809108d089084] = some [] := by
  decide +kernel

-- p = 53, a1 = 4, a2 in [4, 8], 379 certified tuples
theorem c16 : mainCheck2 53 4 4 5
    [0x09908c09708508e09108308b08a,
    0x08e09909008b08a083,
    0x08d09208309009108c,
    0x08e08a09309108b083,
    0x08f09209008b08308a,
    0x08e09209108b08a083,
    0x08e09008409309108b,
    0x08d09209108408b08c,
    0x18408400000018408400006a06600008c08b08609809408308e08a,
    0x08b09809908f08a083,
    0x08c08808309408e093,
    0x08b08a09308808e083,
    0x08b09408908f08308a,
    0x08b09408908f08a083,
    0x18e08e00000018e08e00002b02700009008e08908808f08b084093,
    0x28f08f18600038f18f08600007a02b00018808809b19509519a09a18308308600028f08f18600038f18f08600007a03300018808809b19509519a09a18308308600005404c00008508a09509409a09108b083,
    0x08a09a09909008b083,
    0x08908d08309009108c,
    0x08809909508608308b08e08a,
    0x09009908f08b08a083,
    0x18408400007600008808509a09609409008b08308e08a,
    0x09408d09509008b08f08a083,
    0x08a09308508c08809409a09108b083,
    0x09208f09b08309408408d09108b,
    0x09b08e08a09909108b083,
    0x08f08e09308a09909108b083,
    0x08d08808708e08a09909108308b,
    0x08309900000019009009700000009b19609600006105603800009108b08809408d08c08708309808f08a,
    0x18308309900006100009509008508308b08808f08a,
    0x19009018408400000019009018408400005603600009408b08309808c08708e08a,
    0x18c08c08500000018208208600005602c00009608f08409509409809108e08708309a08b08a,
    0x18c18800008c08800004e03900018808818708718408418308309700007600009408b08409808608c08808e08a,
    0x18908900000018708700005f05800009708d08608209908c08508e08808409309108b08a,
    0x09a09909508209208c08309008808708b09308e08a,
    0x18408419009009700003600008f08b08808309709908509108c08e08a,
    0x18208219609618908900001f00009609408a08508808e09309108b083,
    0x18408409700000018208208600007602c00009408d08809a08b08608f09809108c08a099083,
    0x18408409700007600008c08b08609809408308e08a,
    0x18908900005f00009108c08509409a08e08809309008b083,
    0x18308309900000018408409700006103600009a08808609409608b09109308e08a083,
    0x09509908e08d09708509108308b08a,
    0x09308908509109509409008a09a08b083,
    0x19009018808818708718408418308309700000018708700007601800008208e09308c08508809a08b08409909108a,
    0x09908c08808708b08e08a,
    0x19009009700003600008808508409409a09508b09308e08309909108a,
    0x18d08d08800007100009a09808d08608709409008f08308a08b,
    0x18508500007800008f09308e08a09008b099088084,
    0x08b08508209409208c08a08e088099083,
    0x18708700000019109108500007803600008808f09908409609008e08308a,
    0x09408608c08808e08a,
    0x08a08409908f09308309008b,
    0x08f09309908409108b,
    0x08e08a09309908409008b,
    0x08409609409108308b08f08a,
    0x08d09909309008b083,
    0x08e09309909008b083,
    0x09a09009509108f08b08a099083,
    0x09408d09509108b08f08a083,
    0x09308f08a09909008b083,
    0x09109a08f08808408a09908308b,
    0x18e08e18a08a18308318b08b08709900006100009208e09308d09608f09108a08b083,
    0x09409008f08b08a083,
    0x09409309109908f09008a08b083,
    0x08a09509a08409909008b083,
    0x09008708e08609908f08308b08a,
    0x19009009700001600009508809308409008b09908f08a083,
    0x08808309a09408508e09308c,
    0x09008b09908f09308d088084,
    0x09108808f09709008308c093,
    0x09408309a09008509309108c,
    0x09a09209008309408408d09108b,
    0x08d08609308409409a09108308b,
    0x09008308409408d08f09808508c08a,
    0x09208308e09309808509409008d08c08a,
    0x09508f09309909108b084,
    0x09508e09308d08808c091083,
    0x09008e08509309108c,
    0x09708909809109008508809309409a08b084,
    0x09408308f08708e09108c08a,
    0x08809209408409008e08a08c,
    0x08608e09509008d09108408b093,
    0x18a08a08f08800007100009108808d08509509008a08e09308b084,
    0x08f09808508a09108c,
    0x19a09a18b08b18908918308318208208600003c00009008e08709909208509108c,
    0x09708809009108308b08e093,
    0x18f08f18208208600001c00008d08909209809909108509308c,
    0x19709718608600003c00009a09809208c09308a08e094083,
    0x09008309809408508e09308c,
    0x08508309008e09309108c,
    0x09308909508d08c09009108b083,
    0x08809408e08509308c,
    0x09008809108408b09a08508c093,
    0x09808609208809009308708e08a08c,
    0x08409508d08309008b09108c093,
    0x08e09209008b099084,
    0x19109109700001600009b08608308d08808f09008a08c099084,
    0x09508f08e08c08a09008b099084,
    0x08f09308d09909008809a08c084,
    0x08f09109008808e08c08a,
    0x08e08f08b08d08a09008c088084,
    0x09309908808409008e08a08c,
    0x08f09209909008b084,
    0x09b08b08a08309909408808f093084,
    0x08d08a09109008b084,
    0x08e09008808f09308b084,
    0x09309909009108b084,
    0x18608600007c00008e08509809109008f08a09908708c,
    0x18d08d08800007100009a09809509008f08c09108a09908b083,
    0x08809108f08c08a09909008b083,
    0x09909809008809b08408308b,
    0x09309409008c08d09108b083,
    0x09308908809808d09008a08408308b,
    0x08808a09908e08b083,
    0x08909208f08b08308a,
    0x08909208f08b08a083,
    0x08c08a09309108808b08e083,
    0x08d08c09409008b08908f08308a,
    0x09208c09409108b08908f08a083,
    0x09209408808e08b083,
    0x18a08a00007100009208f08d09308a08808508e09108b083,
    0x18f08f00003400009108c08f08a09309409a08308b08e089,
    0x08508a08809309108308b08e,
    0x18408400007c00009409809308a08e08c089083,
    0x09809308a08908608308b08e,
    0x19709700007e00009908408308508209a08808b09109308a,
    0x19b09b00007c00009808a09109408d08909208f08608b,
    0x18a08a00007900008908709a08a08609409209108308e08b,
    0x09a09308f08908708e09108308a09208b,
    0x09309108d08a08f08309a08909208608e08b,
    0x09208608c09408808e,
    0x09408509b08f08409309108b,
    0x18708700000018808809408e08a00007c06100009108b08a08508c08908f099083,
    0x18d08d18c08c18908918408419b09b00003c00009409b09909008e08908408309309108b,
    0x09408908e08308a00006100009709508e08b08409109308f088,
    0x18308309819209208c08a00006100008a08509908308808e08b,
    0x08908f08508a09909108b083,
    0x08a09308808e08b083,
    0x08c08808e08908f08b08a099083,
    0x09709209108b08c08a08909408808e083,
    0x09409208f09a09308808e08b083,
    0x18b08b19209208a00006100009609308808e083,
    0x08f09308a09909108b083,
    0x09008a09909308808e08b083,
    0x09a08c08a08508808e09309108b083,
    0x09908a09308308808e08b,
    0x08609b08c09009408b08809908e083,
    0x08e08808f09309808b08a099083,
    0x18d08d00003c00008208909308608e08b08a099083,
    0x09b09409309008d08a08909208e09108b083,
    0x08f09709308509908a09108b083,
    0x09309408908808608e08b,
    0x09a09209108d08a09008508f08c08609908b08e088,
    0x09009509208708308b08808f08a,
    0x09209509108508308b08808f08a,
    0x18208208600001400009909008c08d08b08908f09409808308a,
    0x19409418d08d18c08c00004f00008709a09408d09508f09108308b08a,
    0x18f08f00005400009409109008c08208f08608408309a08908b08a,
    0x08c08309408908e08a,
    0x19509508200004700009509209908e09708509108308b08a,
    0x09408608508c08908e08a,
    0x08a09208408908f08b,
    0x18708700007000008f08c08209a08909908b08409008308a,
    0x19509500007000009108f08308208409a09208c08808a,
    0x09309409108408a08908608f08b,
    0x09308f08908409008708e09208b,
    0x08408909409108308b08f08a,
    0x09a09209908509008908f08308a08b,
    0x08a08509609208b08408908f,
    0x08d08c09409008b08908f08308a,
    0x09309409008a08408908f08b,
    0x09909309408308e09809208f08708b,
    0x09409a09308e08f08909208b08a083,
    0x09208908f08b08308a,
    0x09408e08d08908409109a09208308a08b,
    0x09209009508b08309908408908a08f,
    0x08409a09208908f08308b08a,
    0x19009009700000e00009509309008408708b08809408a08908f,
    0x19b09b00000018208200006005800009408c08509908b08909609208e08308a,
    0x09208608c08808e08a,
    0x09308a08b08508409909508308908f,
    0x09308e09908509008b,
    0x08e09308508408b08a09908908f083,
    0x18a08a00000019109118808809800000018a08a09100007105a05900009308908808f08408a09208e08308b,
    0x19709700005e00009508809309908f08a08b090084,
    0x08508909409108308b08f08a,
    0x09108c08e08908f08b08a099083,
    0x08a09209508908f083,
    0x09908c09409108b08908f08a083,
    0x08809309908b08a08908f083,
    0x09208908808609908a08c09808f083,
    0x19409400007f00008e08d09809308b09609208f089083,
    0x09208908f08b08a083,
    0x19109119009000001f00009409008e09108909308f09908b08a083,
    0x09108a08508b08409509309908908308f,
    0x08608e09208908f08308b08a,
    0x19009009700000e00009409309108c08808909209508a08308f,
    0x08e08f08809709109008a08308c093,
    0x18e08e00000018e08e00003302b00009008e08909308308509108b,
    0x19309300000018408418308318208208600003901400009a09209708609009308408f08b08d088,
    0x08308908809408e08c,
    0x09b08808609008e08c09108408b093,
    0x08808309a09408508e09308c,
    0x09108409508b08508e08309a09408a093,
    0x09008a08809b09308f08609408408d08b,
    0x09b09500001e00009909509108f09209008908e08c08d088093084,
    0x18e08e18808808700000019009000000019509500000018208200038318339819819100028308329809809100004f01900018808818d08d19509518208218c08c18908900006f06d06005805700008f08509909808b09209108c08a089083,
    0x09208908808608e08c,
    0x08909b08409309108b,
    0x08f08408309909008809109308e08508b,
    0x09909708409b09208a08508e08c08309409309108b,
    0x08e08309009309108b,
    0x18e08e18808808a00000018b08b00007102700009508909908a09b09108b09308508c083,
    0x09009200006d00009b09709208409509008e08c09108b08d094083,
    0x08908809b08409308b,
    0x09b08809008e08c09108b084093,
    0x09b09309009908308509108b,
    0x08809409b08409308b,
    0x08e09008b09708808f084093,
    0x09208508408909b08e08808608d08b,
    0x08808309a08c09009108408b093,
    0x19009000005d00008d09908a09208b09808f089083,
    0x09408409a08808e09308308b,
    0x18e08e08600004400008608309a08908d09109408e08c08b,
    0x19309300007900009808509108908a08808408b08f,
    0x18708700007e00009508308c09109008b08908a08808f,
    0x09509a08808d08f09409808a084,
    0x08408f09109208c08a,
    0x09108f08808c08d08b09209808a089084,
    0x08e08808b08908308d08c08a09a094084,
    0x19309309900006900009408a09308808908f08b084,
    0x09209008a09409109308d08b084,
    0x19a09a00000018208200000019109100000018208218508500007407006f06c00009b09208e08408909008709809408f08c08a,
    0x09b09409209309008908f08b084,
    0x08909908308e09808d09408408b,
    0x18c08c00000019209218c08c19509518508518208200000018208200000019909909809608508300000009b09500007506005001200e00009509008308e08c09108a09808809908f084,
    0x09008708b08a08908808e,
    0x18608600000018208200000019909909808300006005001200009909408f09108c08a,
    0x08808f09109208c08a,
    0x19409400000018208200000018208219509500000019b09b00007707006f05000009909608d09709008e09208c08a089083,
    0x18208200000019609618808818d08d19509518208219209218908900000018e08e00000018c08c00000018608600007006f03703503000009b09108b08408e09909009408508c08a083,
    0x09309908408809208608e08a08c,
    0x09209308809108909b08b084,
    0x09509008508309908a09308b08908808408f,
    0x18a08a00007900009b09508a09108408f09908509308b083,
    0x09a09108509409308a08809008408e08b,
    0x09808908509108409908c09408a08308f,
    0x19a09a00007c00008e08608808708309208f09908a08c,
    0x19a09a00007f00009508d09b08a09709209808f089083,
    0x18a08a00007900009609509108e08d08a08809209909308b08f083,
    0x18e08e18408418308309509b00000400008f08808e08609209909809308308c,
    0x18a08a08800000019509508600007901800009208e08a09a09109508c08409409909308f083,
    0x08908808d08408b08c,
    0x19609618608618508518408400003c00009908708509109408e09708308c09008a,
    0x08e08b09508608308c08d09008a,
    0x19a09a00000018c08c00004c04a00009409a08708208b08909708308e09008c08a,
    0x19409418408400001c00009708409109408808e08c09008a,
    0x09709008309508e08c09108708f08a,
    0x18b08b09900006200009909508708309309009208e09108c08a,
    0x18708700000c00008309309108b09509208509008a09a087,
    0x08f08c09309108608e09508409008d08b08a088,
    0x09609408e09208508b08308d08c08a090,
    0x08f09a08d09508308b08509008a,
    0x08409108b09408808e08c09008a,
    0x09608808709508509008b08f08a,
    0x09608809a08d08509509109008f08a08b083,
    0x09309209508408f08b08508a090,
    0x08408309109409208809008e08c08a,
    0x18808819a09a19609600002c00008309008c08509708208e092099087,
    0x09108c08308808209908708e09208b,
    0x19a09a00002c00008a09a08c08808409108b08e092099087,
    0x18708709a00000018708700002300c00009808309709308409009209108c08b087,
    0x19a09a00000c00009509308708309a08409009209108c08b,
    0x18208218508518408400004c00009808c08809209108d08b08e08a099087,
    0x08f08a09908c08309008b,
    0x19309318c08c18808808900001f00008209308a08f08c08808409108b,
    0x09908a08c08509209008b,
    0x18908900001f00008d08a08908808408208709609108c08f08309208b,
    0x08d08808b08309408508e09308c,
    0x09008f08708d08809409a08509308c,
    0x09a08908708408d09108b08c,
    0x09408509609208408209908d09808f08c08a087,
    0x19609618208218508508618308300003600008e08908209709209908508a091,
    0x09509008f09408d08708e09108a,
    0x09808708209709209908508a091,
    0x09408d09509208808b09a08c093085,
    0x39519518a08518300029509508a18508300009b38418418318200019b28408408308200004003a03002a00018b08b08609608f08900000700009309008508909708a09108d08b084,
    0x08e093099084091090,
    0x08e093099083091090,
    0x09a08a09009708908d083091,
    0x08e093099084091090,
    0x08b09a08509309108c,
    0x19009000000018c08c00000018b08b00007907105900009709608808509a09308c08b084,
    0x09308508d08b08908309109008e08a08c,
    0x08908809a09008408b09108c,
    0x08e08d08b086097084099085093091,
    0x08e08809a09209009108c08b084,
    0x09009808508a09108c,
    0x09508e08708209b08508309008b09108c,
    0x09808509209008b09108c,
    0x19309308618408409a00001300008509209008b09108c,
    0x09708d08e085093090091,
    0x08d09009209809108b08509308c,
    0x08508308b08e09309108c,
    0x18408400001c00009408209a08e08909308d08709008c091,
    0x18708719109108218508509a00001300009809308408b08c,
    0x09908d08508408b09309108c,
    0x09308d09708c092084090091,
    0x08809308d08408b08c,
    0x08c09a092084090091,
    0x08908708808d08b08c,
    0x08d097084085092090091,
    0x09608d09108709408308f08c09308b,
    0x09909308a09208e08809108c084090,
    0x09519409408608208700000400009109008808e08c08a,
    0x08f09808509309008b09109208c,
    0x08a08d09108309008b,
    0x08309708409008d08b08a08c091,
    0x08309b08808f092090084091,
    0x08a08309709308808d09108c08408b,
    0x08d08a09109008b08c,
    0x08708d09109008b08c,
    0x09409508a08b08c08d091083,
    0x09309708b08c08908d091083,
    0x09b08808f08a091090084,
    0x09308c099090091084,
    0x19209200000019309319109118e08e18908918808809b00007903f00008709a09009908e08308c09308808b08a082,
    0x08f08b09508608308c08d09008a,
    0x18508500001e00009708c08609209508308b08f08a,
    0x08e08c08708b09908208909208a09a091085,
    0x18f08f18908919309300007900009008c09408e08508b08a09209a088082,
    0x19809800007000009509108208c08a09908b08509208f088,
    0x18a08a00005900008d08308808509108f08709909208a08b082,
    0x19209208a00000019209200006103900008d08a09308c08808508e09108b083,
    0x18a08a00007900008209308e08c08a08b09a092090088085,
    0x09709308f08c08908308209108708a08b09a092090085,
    0x09109008e08c08209309208b08a08509a088,
    0x09008708209908809508e09208b09a091085,
    0x18d08d00000019009000006005d00009b08808708209a08409308a09209108c08b,
    0x09909308908308209508608e09208c08b09a091085,
    0x18508500004800009908808708508209a09209108c08b08a,
    0x08a08608209309708308c09108b,
    0x09308908208e09708308c09108b,
    0x09608908708309b08509009908208b,
    0x09608a08509908308808e08b,
    0x09a08208509309008c09109208b08a,
    0x18908918808818608618508518408400000018808800004804700009b09309108508209208e08b08c088,
    0x18b08b00000018b08b00000019a09a00007105202400009508609a08308f09308c09009209108b,
    0x09a08408c09209008a,
    0x08408c09a08808209208a,
    0x09009508709208f08a,
    0x09109a09308708908e08f08308a08b092,
    0x08909508b08a08709208f,
    0x09108e08b08908508308c09808209208a,
    0x09b19809809508509900001200008c09a08808209208a,
    0x09508b08a08f092085090,
    0x18508509800001600009508309108508b09208f08a,
    0x08909308e09008a09108c083092,
    0x08309608909108509508709208f,
    0x08909008209108c09208b08a09a087,
    0x19209200000019209200000019109100003902b01700009409309108f09208b08909508208e087,
    0x09a09108f08909508e08208709308b08a092090085,
    0x09108809a09508209909208b08e087,
    0x09008e08d08b09808708508c08209108609909208a,
    0x09309008a08908f08708209208b,
    0x09309108f08908e08708209208b,
    0x08a09309908509008b,
    0x09509108708f08908c08b08a082092,
    0x19409418d08d18c08c09800000019109100006e04e00008c09209608f08a08509008308b,
    0x09508208c09008b08a08708f092,
    0x19409400006000008f08a08808709608908508e09908308b,
    0x09b09508f08a09008e08908c083092,
    0x19109100004e00008808908f09608408a09208e08308b,
    0x09709008c08908709508f09108408b08e092,
    0x09509b084085093092090,
    0x09008709208a08f08b08908d088086097082,
    0x08308f08d09709009308b088082,
    0x19509500006000009008d09708408f093091088,
    0x18508500002800009108209b08808409009308c,
    0x18308300003e00009508d08608908708808408f08b09709008a] = some [] := by
  decide +kernel

-- p = 53, a1 = 4, a2 in [9, 26], 96 certified tuples
theorem c17 : mainCheck2 53 4 9 18
    [0x08409908f08a085092094091097082,
    0x09008a08808f09908408b097092085,
    0x08309908508f097093088082091,
    0x09008308809908f092085091,
    0x08d09308f088083097085091,
    0x18608600004c00009209008608808f08409708b093091085,
    0x09608409108c08e09208b089082,
    0x09909709008908309108808b08508e,
    0x19009000004d00008608909a08e08409108b09209008c085,
    0x08308908809408e08c,
    0x09308409209408809a08b08508c,
    0x09b09508608408e08c08b085093091,
    0x19409418f08f08d00000018b08b00004f04d00008809b08409208a09308b08c091085,
    0x09b08f09309208b08509108c,
    0x19409408d00000019809819409408d00006f06d00009b09209308b08a085091,
    0x08809b08409308b08c,
    0x09a097084085090093091,
    0x09608d08a08609109408308f08c09308b,
    0x09309108c08a09708209408f08608d08b,
    0x08c08a08809708309308f09408408d08b,
    0x09408b08309108808e,
    0x19309318f08f18908900005b00008808208509309008b09109208c,
    0x08a08309009309108b,
    0x09708309009309108b,
    0x09008708408d08308b097094082091,
    0x08b08309308c08808f092085091,
    0x09008209308408308b097092085091,
    0x08c08409708209309108b,
    0x09b08509309708b08308c091,
    0x09b08b097084093091,
    0x08309708b084090093091,
    0x08d08c09709108808508e08b,
    0x28308300038318300007702200018f08f18608618308318508509600005800009908f09209309008908b08c,
    0x09308f09208509708b083091,
    0x18a08a00000019709708218908900000018608600000018b08b00000018f08f09600000019709718708718f08f08200007d07905405203002c00009508209209009309408309a09108c08b,
    0x18c08c00007d00009a08808f08509408d09808a09108b084,
    0x08d08909808808209208c08a,
    0x19509500000018308300000018b08b08f08900004003e01300008b09808a08c084092,
    0x18b08b09300001d00008908608308d08b08809a08409208c08a,
    0x09508909208509708409109408a08b08f,
    0x09a08d08a08509109008809708f08b084,
    0x09209008a08908508809709108b08408f,
    0x18208209500000019609600000018208200000019209218d08d18a08a18208209500007407006c06b00009b09608e08908c09709009809208f087,
    0x18608609900005e00008c08508709008809708f08b084,
    0x19509500000019709718c08c18a08a18408418308309900002001e00008a09108b08709709309008f092,
    0x08209508b08a08708f092090,
    0x09608808309109008709509208508f,
    0x09809209008d08708308b08208909109408e08c08a,
    0x18508500006c00009709008f08908e08c08a093091082098087,
    0x09409508508709308908a08c08e,
    0x09008d08308a08b09508e09308508c,
    0x18608600000018e08e00000018708709b09400006005c00700008709809309108508c,
    0x19609600005800009b08408909809308d08209409109208b08c08a,
    0x18d08d18808808309300003d00009a08e08408909309108b08c08a082092,
    0x09309108c08b08908e092084,
    0x09308d08c08b08908e084092,
    0x18708718608618508518208209500005c00009808208b09109008808c08a,
    0x08909a08608209808c08a084092,
    0x09208d09709109308709408f08b,
    0x08c08609608a08309409308908f08b,
    0x18508500000018208200007006800009608f08a08309b09909408708d09308c08b,
    0x09208a08209409008609109308d08b,
    0x08908809708f08b084,
    0x09208c08a09409109308d08b084,
    0x19609600000018208200000019909900007006802800008f09b09109008908209709208c08708b,
    0x09209108908f09708b084,
    0x08309909708c08e08909208408b,
    0x18508500000018208200007806800009308209108f09b09008908b08c08a098087,
    0x18e08e18308309500000018208200000018a08a00000018508500007d07807505800009008909b08c09708b09909208f087,
    0x18e08e00005800008e08d09b09108409809208f08a08b089083,
    0x09208c08908809008f08b097084,
    0x18308318f08f18708700002e00008409109308508209909008b08c08a,
    0x09308908b08208a08c099084092,
    0x19809818608618a08a08f00000018c08c00007d03d00008b08309708409209108808e,
    0x09909708c08509608a08e092084090,
    0x08309108b08908a09008808e,
    0x19109108f00000f00009108f08908a08c092090084,
    0x09a09909708809b09108c084092,
    0x09b08508308209908608808e08c08a,
    0x08f08808409908609808209208c,
    0x18b08b00000019109100000018e08e00000018e08e18708718908918508518a08a18308300000018608600007907106005e05c00008809908f09508508709209308209b09108c,
    0x08208a09109309008b,
    0x08e08208c09109008a08b08f092099087,
    0x09208b09108409708c09b093083,
    0x08509109208908308f09708408b,
    0x09b08508209908708909309208a08808e08b,
    0x08808909b097090084,
    0x18508518408418308309600000018608609619709718408408200005004c00009908c08309708909208809b090084,
    0x19009018808818408409a00000018a08a00000018608600000018d08d00038d18d28708718500028d08d38718708500004e01900018508518408418608618d08d19109118308300007d07906005805600009508e08508708209609408a08b08c09b083,
    0x19309300000018608600000018d08d18608600000019509500007d07006e03000008908708409609208b08c09108a09b083,
    0x19509500000018608600007003000009b09308209108708309908b08a08c,
    0x09909809608c08409209009108508f,
    0x19a09a00000018508508200006005400009809008608709909208f08b08c,
    0x09208a09508909b083,
    0x09909008c08208b08909309209108409b083,
    0x08209608c09509309209108409b085] = some [] := by
  decide +kernel

-- p = 53, a1 in [5, 5], 219 certified tuples
theorem c18 : mainCheck 53 5 1
    [0x08b08908a09908e083,
    0x08b08d08a08f084089,
    0x08b08f08d08308a089,
    0x09b08c09108d08b08809a083,
    0x19109118d08d18908918408409700000019509509719309318d08d18308308500006c02c00009309908c08208b09009a08808d083,
    0x18608600000019309318e08e18208218608600007807600009b08d09908a08409309009508f08b089083,
    0x08e09308908d09009608a083,
    0x09709109a09008d09608f08a083,
    0x09108808e09009309608d089083,
    0x18d08d08800005900008d08a08609a08e09009208f08408908b,
    0x18d08d08800005900008808609a08e08d08908b08f08a083,
    0x18208208600000018808809300005803d00009b09708409109309208908708309908b08f08a,
    0x09408f09b08409008b,
    0x19609600006000009b08f08309909508b090084,
    0x08509609409108308b08f08a,
    0x08c09b09009408908b08f08a083,
    0x09908709a08409508908d08a08b09108f083,
    0x08508f09a08a09008308c08d,
    0x09408309009109308e08908c,
    0x09209008e08b08a09909408d088084,
    0x08a08309008b08d088,
    0x09708e08a08309408d,
    0x09009709308d084088,
    0x09009609308308d088,
    0x08d08a08e08b08409409008c088089083,
    0x08a09a08408308d08c088,
    0x08e09308b09409008c088083,
    0x09108e09308c08d083,
    0x08a09a09408d08709008308e08908b088,
    0x09008408d09108b088,
    0x08408d09109408b088,
    0x18308300000018808800007e06d00009a09908508308708d09409209008e08c08a,
    0x19809818408408618308300000018808800002e02d00009608308f08d09309108c094088,
    0x08c08308d09408e08a,
    0x19809808600000018b08b19809808600006e06d00008a08309008e09308808709108c,
    0x09308e08708b08809409008c089083,
    0x18c08c00000019109118c08c18a08a18808808300007b07900008f09b08909409a08b08d088084,
    0x09108e08c09309a08d084,
    0x19109100000019909900002c02a00009208c08b08309008d08208808a09308f094099084,
    0x09b08d08b08a099094088084,
    0x18e08e00005700009708a09008b099088084,
    0x08f08308d08e08a094,
    0x19909900000019909908700001a00400008909408709a08d09008e08c08a088,
    0x18c08c19909909508608208700000400008f09408d08e08a,
    0x08f09208309009409508b099088084,
    0x09108f09b09008b084,
    0x08f09209508709909008b084,
    0x19709718b08b18c08c09200000018208219709709200007703700009b08409008c08a09108f08b094083,
    0x09108e09308b08a090097089088084,
    0x18d08d09a00003900008e09b08b09409108d08c084083,
    0x19409418d08d18808808a00007900009609408f08b08d099088093083,
    0x09709109b09808f09308c08808e08d089083,
    0x09809008b09408e08d09b08c088083,
    0x08f09509009a09908e08d093088084,
    0x08908a09908b08e083,
    0x08909208308a08f08b,
    0x08909908b08f08308a,
    0x08e08d08c08909a083,
    0x08d09409108b08e083,
    0x08a08508b08908f09108308d08809a082,
    0x09708508b08908a09309108208e,
    0x19b09b18408400007600008a09608508e08308d08909a082,
    0x09209108c08b08508908309a08208e,
    0x08508308f09408e08b09108d088082,
    0x18a08a18908918708718608609800007600009a08908509009908308b08e,
    0x09a09608509108d08908309908a08e082,
    0x08a08d09108b08e083,
    0x19309318d08d19009000000019809808400007f07d00008f08e09908c08d08a09a089083,
    0x08c09108d08b08909a08e083,
    0x09209a08f09109409308b088083,
    0x09a09909608d09108b08e083,
    0x09108f08808e08b09a08d08a089083,
    0x08d08909109a08b08e083,
    0x18208209708c00004700009908c09408908f09109308808209a083,
    0x09908908a08d09108308b08e,
    0x09808f08409609108208909309a08e083,
    0x08c08309408e08a089,
    0x09509309208d08308b08a08408f089,
    0x09a09009309608d08908a083,
    0x09509a08d08308a089,
    0x09a08c08309308d089,
    0x18608600000019a09a00007c07a00009b09308a09909608f08508d09008e08b089083,
    0x09608e08509409309208408b08a08308f089,
    0x18808809800000018d08d00000018a08a00000019609619109118f08f18a08a18908918308309800000018608600000019a09a00007607507105603c03a00009b09509209a08d08408f08a08e08b089083,
    0x18c08c00000019609600000009108708509508b00007805800b00008708209008d09a09908408f08a089,
    0x08809a09909b08908a096083,
    0x08c08e09408a089083,
    0x09309209b096089083,
    0x08f08d08408709409a08208e089,
    0x09909408608c08308909a09108208e,
    0x08c08d08309408e089,
    0x08609a09408308c08e089,
    0x19a09a00006a00009909309409208f08608e08908b,
    0x09a09409108b08f08e08d089086082,
    0x09a09209008f08708409908308808e08b,
    0x09a08a08708e08308f09208508b089,
    0x19a09a08300006200009a08408309908708e08b089,
    0x08c08b08908d08809a08308e,
    0x08d08908809a08308e08b,
    0x08b09a08308e094089,
    0x08208f09408a08d089,
    0x08708908d09008308b08a08f,
    0x09009508708208d08808f08a,
    0x08508209008d08908b08a08f,
    0x08c08908d08709409808208a,
    0x08e08d08709409209608a08f08408b089,
    0x09a08709408e09609108f08d08308b08a089,
    0x09908d08f08308609508e08a082089,
    0x08d08708209409508308f08a089,
    0x08409508209108d09408a089,
    0x19409418608609900000018f08f09400000018f08f00007906902a00009a08608e08d08b09608f084089,
    0x08a08d08f08b084089,
    0x08a08708b08f08d089,
    0x08d08809a09408a098086082,
    0x09a09608a09009508e09208b089084,
    0x08d08c08608908409909208b08808e,
    0x08c08b09109808309a08d08808208e,
    0x18208218d08d18908918a08a08708300001200008808409a08209608f09408308908a,
    0x08b09a08808f08308d08908a,
    0x09b09108d08408a08908608f08b,
    0x18a08a08300001200009309108d08a08908608b08f,
    0x08f08e09208b084089,
    0x08408909409108308b08a08f,
    0x19809800000018808800007e07d00009b09a09908a08408f08d09008e08908b,
    0x08509508a09208b08408f089,
    0x18208208600005200009909508709b08508d08a08f08b084089,
    0x08e09409008a08408908f08b,
    0x09a09208e08d08f08b084089,
    0x08d08a08f08b084089,
    0x08e08d09209108a08408908f08b,
    0x09008d09508b08309908408908a08f,
    0x09a08a08f08708e08409208b089,
    0x18708718208200002800009b09508708209008b09408a08908f,
    0x08708909409108308b08f08a,
    0x19209208c00007700008c09a08b09108e08d08908a083,
    0x19a09a19409418e08e19309318408400000019309300003e03d00009008808a09a08908f08d08e08308b,
    0x09509408d08508b08308a08f089,
    0x08f09508d08308a089,
    0x08808e09408308a08908b08f,
    0x09a08b08c08308e08d089,
    0x08d08b08f08308a089,
    0x08f09109508e08d08908a083,
    0x09908509008d09508b08308908a08f,
    0x09a08408b08c08308d08a089,
    0x09509309008708208b08809408a08908f,
    0x18808800007d00009a08609108b08f08908d08e083,
    0x09408908608b08a09008208d088,
    0x08609a08c08a09309108208e,
    0x09609108b08309008c08a08e093,
    0x09608608d08c08a094093091082088,
    0x08f08c08308d09409308a089088082,
    0x08b08409a08a09308908308d088,
    0x09409209308308908b08a08d088,
    0x18908908a00007100009a08d08808409309408b08e089,
    0x08309008d09108b088,
    0x09108e08908309408b08808d,
    0x09708e08a08309408d,
    0x08c08a09108b08e08908408808d,
    0x09608a08c090094089088093083,
    0x08909409008b093088083,
    0x08409909008d09108308b088,
    0x08809a08308a09408d,
    0x18708700007000009b09208808608409009309608a083089,
    0x09308c08409208a08b08808e089,
    0x09008c08309308d089,
    0x09809608f08c09a09309408e08a089086082,
    0x18d08d18a08a18608618308309600007200009008509408409a08908a08c08e,
    0x09009209b096083089,
    0x08609b09208809308308c089,
    0x18a08a00000018d08d00000018508508700000019909919609618908918408409818508500000018608600000018808819909918608600007907105004e03803600009209109b09508b08e08809308d089084,
    0x18d08d18808818708718208219709718b08b00000018d08d00007307100009108b09708809308f09408d089083,
    0x09209009709b08c08d089083,
    0x18308318f08f08709a08609800002200009208808d08c089,
    0x18a08a00007d00009008509b09208608e08b08908f08d088082,
    0x19809818508518708718308300000009618308300000018708700000019509500006005c05805000009909008a08908508e08b08409709108d088,
    0x09808f08408709409a08208e089,
    0x08f08a08408708d08509409a082089,
    0x09509308f08d08b08609408808e089082,
    0x09208608808e08b089,
    0x09108e09309b08d08808708408908b,
    0x09109208908809b09308d08408b,
    0x09008809b08608408d08b,
    0x08f09508308e09408d,
    0x09b08808e08908f08b08408d,
    0x08d08808508409409a08708b089,
    0x08b08509108408a09808208d08f,
    0x08b08709008508a09808208f08d,
    0x19509518408418608618308318208200000009618308300007005000009008908a09909508b09108408f,
    0x08c08908709809108209408a,
    0x08c09808308d09408e,
    0x18808800006d00008609208e09008b09608f084089,
    0x08209a08808408e08d094,
    0x19b09b18c08c18a08a18808818308309900000018808800006e06d00008c09009308d08b08f084089,
    0x38818809318a00008c28e08e18a00028808819308a00018c38e18e08a00007d05d03f01f00018908908509009208b00004300009509309208d08808f09408e089082,
    0x09809609409a09209508a08f08b089084,
    0x18508508300007600008309b09408908e08b08d088084,
    0x09508d08808f09108208a094,
    0x09008209309509108b08f08809408a089084,
    0x08809a08308e09408d,
    0x19609600005800008c08a08409809a08708208f09408808e089,
    0x09009408e09208f08b089084,
    0x09409808408308808e089,
    0x09409008708608d08b08908808e,
    0x08c08908808f09108209408a,
    0x08409008808e08b08d,
    0x19209200007300009b09708e08609208808f09808308b08a084089,
    0x08209a08808409408e08d,
    0x09b09108908809208b09a09409608e08d084,
    0x08409208c08808e08d,
    0x09109009b08f08b084,
    0x09209108908f09b08b084,
    0x08309009109308d08b,
    0x09b09008609109308d08908b08f,
    0x09509309108e08908f08b08408d,
    0x09108908f08b09308d084,
    0x08a09009b08d08f08b089084,
    0x08f08309809308408d089,
    0x09b09809109308d08908f08b084,
    0x09b09709609509408808309309208d09a08f089084] = some [] := by
  decide +kernel

-- p = 53, a1 in [6, 6], 291 certified tuples
theorem c19 : mainCheck 53 6 1
    [0x19609618208208600000019609618208208600005605400009208a08509908c08309008b,
    0x08a09008708d08808c,
    0x08a08b08c08d091083,
    0x08908c099090091084,
    0x09908a09a08308f08709209008b,
    0x19509518708718208218308318608608400006a00009809508908c08d08308b08809a082,
    0x19309319609618d08d00000018c08c00005604600009409108d08a08508308909a08b08e082,
    0x09308b08708308c09a08208d090,
    0x18608600000018708718308318608618508518208209800007c06c00009309908f08d08408709508b08a090,
    0x09308708508308c09a08208d090,
    0x09508708509708c09108308d09008f08a,
    0x09108f09a09708c08d09008a083,
    0x19a09a18608619109118308300000018c08c00006604600009408408309108b08509008a09a08e082,
    0x19a09a00000018c08c00006602600009809008b09608e08709208308609908c095082,
    0x18608600000019609618508518208209800000018708700000018c08c00000019409418c08c18308300007c06c06a06602600009209108c08808f08a08609608408308709508b089,
    0x18c08c00000019a09a00006602600008b09108e08508209a09408c087092095090,
    0x18608600000018408400000019609618508518208218608600007c06e05c00009b09608509209408c08709508f09008b08a,
    0x18608600000018708700000018f08f18608618208219609618e08e00000018c08c00000018308300007c07a05c05601600009b08d09909008408a08f09708c09508b089083,
    0x18608600018500008500007a04300018d08d18308318708718508518608600007c03c00008e08209908f08c08709408409508b090,
    0x18c08c00002600008f08b09509208709409a09108c08e082,
    0x09909008c09208a08808408e08b09109a087,
    0x18a08a18908918708718308319609600003e00009a08a08508709b09008f08609908208b,
    0x19b09b19609618d08d00001e00009608708309b08509009908208b,
    0x09818d08d00000018208208600000008f08a00005e05400b00009208708509b09908f09708c08308908b,
    0x08f08608a09008c08909908708b,
    0x09209109008c08609a09908e08a087,
    0x18808818d08d18408400006600008d08b08a09a08509009508f092087,
    0x09308f08b087095085092090,
    0x08d08808709508509008b08f08a,
    0x08b08a08508309a09208f09008d095087,
    0x09008c08908808708409409109208b09a08e082,
    0x19109100003600008b09909609108508709209008c08a08e082,
    0x18e08e00000018e08e00000018708700005304701600009b09508908408e08a09408809008c087,
    0x08c08808208a08509409009208e09109a087,
    0x19209200000018908919309319209200000018208200000018a08a00000018408409700000019309318608618c08c18b08b18708708518408400006f06705405303e03600009308509008809409808908c08e08a087,
    0x18c08c09100000018c08c00004501600008f09109608509208e099087095082,
    0x19609618508518208208600000018c08c00005c05600008809908b09a09109609208509008a095087,
    0x19109100001600008f08608c09609109208e099082095087,
    0x19709700000018208200006004c00009808c08808509109609908e09208b095087,
    0x18608600007c00009608f08a09a08809108509208b095087,
    0x08f08c08a08808608409108209608e099092090095087,
    0x09008d08a09a09708608709208f08908b,
    0x19b09b19709700004e00009708d08c09b08e09109208f08408908b,
    0x19109100000019909900002e02a00009108809409208f08e08c08609008b099082,
    0x09608c08709b08508b09909008e082,
    0x09609108808209408f08e09208508c09509008b08a,
    0x18508519109118d08d00001e00008209a08808609008e08c08a099087,
    0x09109609a08608e08a,
    0x19609600005c00009a08509b09108d08209208f09008b,
    0x08c09b09908208509209008b,
    0x28308300038318300003601c00018a08a18508518408418808809818908900028308300038318300003602c00018a08a18508518408418808809818908900002f01f00008908b09b09409108f092087,
    0x38418400028408400005a03300018a08a18408418708718208208600006c00009609208a09308509908309008b,
    0x18408400007600009008708409b09908908309508209208f08b,
    0x18208208600004c00009608908509b09409109208b09008f08a095087,
    0x18208208600006c00009409208f09b08c08309008b,
    0x18708709a00000018808809300006a01f00009608d08909b09408708309008c08f09109208b,
    0x19609600000019609600004c02c00009208d08209b08f08309008b,
    0x19709718508518608618208200000009819309300000018208200000019609600007006f06c05000009a09909208d08508c09109b08f09008308b,
    0x09909008b09508509b09108f092087,
    0x19609618208208600002c00009208509008f08a08609a09908708908b,
    0x09108e09b08709408209508f09209008b,
    0x18808809300000f00009408a08209709208408909b08f08308b,
    0x18908900004f00009908908708b09509b09108f092090084,
    0x08309508b08409308f092090,
    0x09409008409b09108a08f08b083,
    0x18408400003e00009209008c09709108908709408f08a09508b083,
    0x18408400000018808800000018c08c00007e07d07500009a09108e09008c09408608f08b08708a,
    0x18208218608609900007900008c08809608a08f09b095091083,
    0x18d08d18c08c18a08a08900000018408400004701600008e08708f08909b09908409509108b083,
    0x09809008808708908e08508c09a082,
    0x19409418b08b18608609b00000018f08f09b08418b08b00003f03d00008c09008308608809109408d09a082,
    0x08a08309008d08b088,
    0x08a08308609409109508208d,
    0x08908309408b09008808d082,
    0x08a08309109008d088,
    0x08a08408209008d08b088,
    0x08808408309009a08e08608a08d,
    0x08d09108808309408c,
    0x08a09508d08309408c,
    0x18508500000019509500004003e00009a08e08509008b08a08408709708c08908d,
    0x08a08309008b08d088,
    0x09708308b08c08608a09408f08808208d,
    0x18c08c08400002a00009608308c08a08209008d088,
    0x08f08709508b08309a08209008d,
    0x09708a08908f08409008709109508208d,
    0x08908708509708308a08c08209008d,
    0x09608e08708509a08a09008308c08d,
    0x09b09708908f08a084087091088090,
    0x08809308308d09408c,
    0x09109009608609508309409308c,
    0x08b08e09308d08c094083,
    0x09108e09308c08d094,
    0x09909308a08809609b08408d08c08e082090,
    0x08d08b09108608809408c08a,
    0x08308a08b08d08808c,
    0x08209408b08d08c088,
    0x08409608d091088083093090,
    0x19909900003800009608d08808409b08f08208e09a093091083094,
    0x08e08a09709409008c08d089083,
    0x08b08e09308c08d083,
    0x09708a08809108f093094083090,
    0x09908700002e00009b09609208709708f08c08809109009308d083,
    0x08e08a08809208409908709008209109a085,
    0x08a08909508d099088094085082091,
    0x09208808308a08d08e082094091,
    0x09018900019008900007202700018908918708718508518208209800005800008a08508309009908d084091088,
    0x09208808308a08d08e082094091,
    0x18408419509519409400006d00009208a08b084099091090087088,
    0x19009018f08f00003700009008f08608e09408d08808c08a087,
    0x08a08309209109a08909408c08e082,
    0x19209200004f00008509208b08a08208e09a087091090088,
    0x18b08b18308319709719209200000018b08b00004f04d00009708a09208408c08b091088090087,
    0x09909509208709008808308e08b08c08909109a085,
    0x08d08308809409108c,
    0x18e08e09300001700009508e08908508209409108c,
    0x08b08308208c09a090085093091,
    0x09508c08409409308309008e08909a087091,
    0x09408408d08508b08909108c,
    0x08e08809b09408408d08b,
    0x09308608209109408808c,
    0x09a08309009108d08b,
    0x09709208708a08f08d088082094091,
    0x09208b08309b08d08e082094091,
    0x09b09908409a08d08308b08c088,
    0x08a08d09108b083088,
    0x08208d09109408808c,
    0x08209109408d08b08c,
    0x08508209b09408e09308b083088,
    0x09309509408b08c08d091083,
    0x08d09b09208509708c08b089083091,
    0x08508d08b08908c088,
    0x18608609900000018808800000018508500000019509500007a07903803600009a08508309609008e08a08b08f08d091089,
    0x18808800002b00009609508c08708d08b08a08e090088091082,
    0x09608d09408709108e08c08a,
    0x18708709a00007100009a09508d08809608a09109908c085082,
    0x19809818408418308318208208600005c00009408e08808209709009508908508a091,
    0x18a08a08900000008618308300000009509a00007305c02200009208708209709508508f088093094091,
    0x08908309008f08e08d09408a091087095082,
    0x09008d08408309508508f09108a,
    0x19509509a00002200008e08d09508a087094091,
    0x08e08a08909308f088084090091,
    0x19309300000018c08c00000019409418d08d18a08a18808818c08c08300000019109108300007f07d07905e00009308f08a08908509409a08408b08d088082,
    0x09108c09b09009708708d08908f09208b084,
    0x18508500019300009300002b01800018a08a18b08b18408418308318508500004003e00009608f08a08309a08b08e09108908708d,
    0x19718508300009708518300005e02000018b08b19009009608f08900004300009b09708908708f08a09a08c08408b08d,
    0x09708e091084086092090088,
    0x08608e08c09008d08a08f088094091082,
    0x09409008708e08d08808c08a,
    0x08d09a084095091087088090,
    0x08808708308908509508208f08a094091,
    0x09a08f08908708d090095088084091,
    0x08a09b09309908f084091087088090,
    0x08909008209509408509108f08a,
    0x19509509800002c00009708908e08808d08409508a083091,
    0x18408400000019009018b08b18808818408409300007e07d00009009a09409808f08808d08708a,
    0x09508808508a09708908c09008d091083,
    0x09809008808408f08a08d095089083091,
    0x09808509b08e09709208808709308d090091084,
    0x19409418d08d18c08c18808808300000018c08c00000018d08d00000019009008e08909200007d07905602300009a09708a08509b09808c08608909208e09508408b082,
    0x19309300007f00008d08b09108508709a09208e09408c082,
    0x09309109209408b08c08e089084,
    0x09808f08908209200004300008209b08e08c08d09409a08b084,
    0x08808e08309309a08408d094,
    0x18308300000019909900007002e00009708b08a08208e09b09a087091088090084,
    0x09908808508709a08b09b09108c09008e082,
    0x09609509409308b08908508808709109008a08c08e082,
    0x09908a08208e08b08509609209008c091087,
    0x09409308a08509608e08909208708809108c090084,
    0x18f08f00004000009b08c08509208a08e08b09109a090084,
    0x09308d08309108809408c,
    0x09509b08308e08208d08809408c,
    0x09108309008d08608e08c08a,
    0x08e09308d08b09108409a08c090088,
    0x09308e08908d08308809408c,
    0x19509500004c00009508809009a08408d09308e09109408c,
    0x08609a09408408909309108c,
    0x19b09b00000019909918508518408418208209700000019009000000018708709109a00004803803701900009808a09609109008d08809308308c08b089095085,
    0x09408d08c09a00001900008c09609109009b08509508b084,
    0x09508f09208408509a093091090,
    0x09908508209b09609009509409108708c,
    0x09009608908a09108209508508c,
    0x09008d08408309508508f08a091,
    0x08808c08d09508a087094091,
    0x18e08e00002c00008c08508408d089095087094091,
    0x08e08208d09508c087094091,
    0x19409400000019409409718708708a00000018c08c00000018608600007d07905905000008d08309a09608208c099091093085,
    0x09b08409709509308d083090091,
    0x09508409a08e085093090091,
    0x18308300000019609618508518f08f18808818408400000018808800000008809008b00000019309309908409a08500004804003f01d01200009409008309808609508d08908509309108c,
    0x19918f08b08800009908f18b18800003f03000019309318408408709a08500001200009909008b09608608508d08909109308c,
    0x19809818208200000019a09a09900007006e00008d08509408c08b08a095083091,
    0x19709700006000009a09409008d086083089095087091,
    0x08c09a08e093084094095087091,
    0x09408a09308f08c088084090091,
    0x18d08d18808818408418308319709700005800008d09709209908508c089084090091,
    0x09908408309709408d08508c090093091,
    0x19309300000019109118c08c18808808300000018c08c00000019109100000019109118f08f18d08d18708700007f07d03d02e02a00009309108e08d08908508609608f08408c09209408b082,
    0x19409418d08d18808818c08c00000018c08c00007d03d00009308f08909408e09208b08d088084,
    0x18c08c00000018508508300000018d08d00000019309300000019109100007d06e06a03f03d00009308f08e08908509409609209008d08b084,
    0x08e08809309408b08d084,
    0x18e08e18d08d18a08a18908918808809300000019909900003f01e00009208508208d08b08a09109a08908e09408c087,
    0x19309300003f00009a09309408b08d08808e092084,
    0x09008c08808e08d09b09409608b089084,
    0x08309b08908b08d08808e092084,
    0x08f08608808d08e08a08c082094,
    0x09709108f08c09308d08b084,
    0x08e08c08809b09408f08908b084,
    0x09909709108c08808e08908f08d09b08b084,
    0x09108e09b08709408c09708408b08d089083,
    0x08a09108e08909a08b08408d,
    0x18c08c18808818608618708719909900007d00008c09909708f08d09008e08b09109b084,
    0x08d09008608808c08a,
    0x19109118d08d18c08c18908918f08f18708700000019109100005601600009608f08709b08809109008b099082,
    0x19909900000019109100005601600009209a09008808709909408c08e09b091082,
    0x18d08d19509508300000019109100005601600008b09708609b08f099092090084,
    0x08b09709b091088084,
    0x18d08d08300000018508518d08d08300007605600009709108708f099084092090,
    0x09609908209308e08b08308c09408d088,
    0x09508409b08f08d08808a087091094,
    0x09508f08b09208308208d08e08a094,
    0x09a09309008608e08d08a08c088,
    0x09308b08e09208d08c088084,
    0x19009000000019009000000018c08c00007105202a00009808309608408c09008b09b085099082,
    0x09908508408209608c09b08708e092091090088,
    0x18708700002e00009209a08a08708508c08209909108b090088,
    0x18708700000e00009909409308908d08809008e08c08a087,
    0x18708700000e00008a08209408e08c09b091090088099087,
    0x09b08d083091094090088,
    0x08e08a092094083091090088,
    0x09709608908c09b091088090084,
    0x08709109b08d08e092084090088,
    0x08808709109408c08a,
    0x08209a08709008e08d08a08c088,
    0x18708700001e00009808509608708209409908608808a08c,
    0x08c09408d08608e08a,
    0x09308d08709109008808c,
    0x08a08609009308308d08808c,
    0x08608e09008f08b09108c09408a,
    0x09508b08608a08e08208d08809408c,
    0x08f09b09008808c08a094091087,
    0x09008d08608808c08a,
    0x08b08809b08f08a087091094,
    0x09908e09308d08c084090088,
    0x08509708a09b09409008c08d091083,
    0x09709308909908b09209109008c088084,
    0x09208708b08d08c088,
    0x09508f092099084087090,
    0x09308309009108d08b,
    0x18e08e00000018a08a18908918708718308318e08e00006005e00008809909508509008f08208709b09108c,
    0x08309008c08b08f08a094091,
    0x08b08809b08f08a087094091,
    0x09009708409b08308c08b094091,
    0x08508209709b08b08408d091,
    0x08d08b09709b091084,
    0x18e08e00000019509518e08e18d08d00000019609608600000018a08a09a19509508600000018808800000018b08b00006c06a05805603d03900009709508508209b08408309908c09008b,
    0x18808809400001d00008d08b09908408c09b090088083,
    0x09109708c08308809b08408b,
    0x08209708709408f08d088091093090,
    0x09108e08708809708b08409b083,
    0x09709108f09b090084,
    0x09909709108f08b09509b084,
    0x18408409a00000019709718a08a18708719409419109118c08c09a00000018e08e00000018d08d00000018808800000019409400007d07905805603d01d00009508508208d09608808709408c09b083,
    0x18608600000018d08d00007006e00008d08509509408c08a09608708b08f09b083,
    0x08d08209809108a09409908808708c,
    0x18608600003000009608909108208a08408508d09408c095083,
    0x08d08708b08809708409b083091,
    0x08d09008f08b08c08a091094087,
    0x08b08809b08f08a087091094,
    0x08d08709408b09708409b083091,
    0x09609108909508408308d08b08c09408a,
    0x08208b09408309709b090084091,
    0x08c08b09709b08d091083,
    0x08e08409909308d083090091,
    0x19409418708718608618508509a00007d00009108d08f09509608c09b083,
    0x09609008c08509908908f08d08b09509108409b083,
    0x08c08a09508d091083,
    0x08e08b08809709b083,
    0x08b09308c08d091083,
    0x08808f08a095091083,
    0x09709408b08c08d09109b083,
    0x09808808209709008409b08d083091,
    0x18508519909900007d00008e08209409b08b08c08d091083,
    0x08f08209b090084094095083091,
    0x09a09908b09708409b08d095089083091,
    0x09408f09708b08c08809b084,
    0x08b08d09709b091084,
    0x08d09709b090091084,
    0x18c08c00000018c08c00006905900009708d08c08b09509109b084,
    0x08c093099090091084,
    0x09709600005400009609509008909908508c08808b08309b084,
    0x08d097084085093092090091] = some [] := by
  decide +kernel

-- p = 53, a1 in [7, 7], 197 certified tuples
theorem c20 : mainCheck 53 7 1
    [0x19109119309300000019109119309300003d03b00008c08908809208f08e08b09a082,
    0x08908209208b08a08f,
    0x08909208308a08f08b,
    0x08909208308a08f08b,
    0x19309300000019309300003b03700008e08b08808d09008c08909a082,
    0x08d08e08908c08b08809a082,
    0x08b09008f09208d08809a082,
    0x38618600028608600002c01600019109118308318b08b18808809b00003f00009308f08808e09108c08909a082,
    0x19109109b00003f00008808f08d08b08909a082,
    0x09008e09208c08809a082,
    0x09208f08a09408909b09708d08b088082,
    0x19309319109118b08b18908918508508409b00001f00008c08a08908808d09a09509908e08b097082,
    0x19509508400000008d09000000019109109b00007d02301f00008c08b08808909409208e08d096097082,
    0x09008e09909609a08d08b088082,
    0x19409418d08d18808819109100000019309300000019809808400000019109100007f07b06f05f00009908f08e08c08809208a08908d09a096082,
    0x19309300005f00009908c09508a08909108808d09a082,
    0x19209200000018608600007d07600009609409208709708e08909a08c09308308b088082,
    0x18608600007600009a09108608e08909709608308b08d088082,
    0x19109109b00001f00009a08c08809308909708d08f08308b08a082,
    0x18d08d09000000019309309b00004301f00009808a08608909508d08808b08309a082,
    0x09108f08a08708e08d08509008c09208808309a082,
    0x08e08a08c08908d08808b08309a082,
    0x18608600000019b09b00000019309319109118b08b18908918508519b09b00007606005f00008e08c08908809009208d08f08b08309a082,
    0x08a08d09409a089082,
    0x09608d09308909708b08e082,
    0x18b08b00005d00009908d08e08a08c089082,
    0x19609609800000019609618808819109100006c06400008d08909108508309a08208b08e,
    0x18d08d00000018c08c00007c06400009909008d08a09209408908509109a08e082,
    0x08d08909108b09a08308608e,
    0x09208d08b08809108e08908c083,
    0x08a09608d09308909708b08e082,
    0x08a09609908208b08e,
    0x18608600007600009608f09708d08909b09308309909008e08b082,
    0x08209209109408a08d08908c08809a086,
    0x08b09a09809508a082,
    0x09508d09a09008a08f092082,
    0x09a08908b08f08a09008d082,
    0x09509a09208208d09008f08a,
    0x18508500000019509500004003e00009509109008c08a08808309308b08209608d089,
    0x18608600000018708700000018f08f00007e07607500009509909308a08f08509608d082090,
    0x09308b08308609608f08a089095092082,
    0x18808809800000018d08d00000018a08a00000019709700000018608600000019a09a00007407307105403e03600009209a08d08408209508f08b09008a,
    0x09b08209a09208d08a08508f090,
    0x18608600005e00008e08908809408b09709208f08a083096082,
    0x09208c09109408609608908208f08a,
    0x18508500003000009309109008609508f08c09208a089096083,
    0x18808818c08c18e08e18208218708700000018708700007606600008608308f09508408b08a096082089,
    0x18608600000018708700000018c08c09800000019609618508518208218708709800007e07607405600008f08808608308b09508508908a096082,
    0x09409608a08c095089082,
    0x18708700000019609618508518208209800007605600008309408f08a096085095082089,
    0x08308b08e08a08c089,
    0x18708700000018808809800000019609600000018608600000019a09a00007607405403e03600009208f08808608309508b08e08509608a089,
    0x19609618508518708718208209800000019609600000018708700000018e08e09208f08b00007605403600d00009909708809608d09509408709209008f08509308a089,
    0x08e08309809509409308a08c089082,
    0x08b08509309108c08908e08a082,
    0x08308b08e08c08a089,
    0x18408409800006800008b09508909409608a08f092082,
    0x19909900000018608600007e07600009508c08b08308f08e08d096084089,
    0x09b09509608709008a08b09408209208f089,
    0x18608600000018708700000018808818408409800000018e08e00007e06e05805600008508d08f08b09509009208a096082,
    0x18808809800005800008e08309409709608a08f092082,
    0x18d08d18c08c18608618208209800000019609600000019a09a18608618408400000018608600000018408400038b18b38a18a18500028b08b28a08a08500007e05100018a08a18c08c18408418708718608600006c04c04003e03802e00009209509408209609b08508e08f08908b08a,
    0x18308300000018408400000018e08e09818408408800000019009000005c03803701700009b09708b09408c09008209208f08a,
    0x18608600000019909900000018608618708700000018c08c00007e06e05e05c00009008f08808208d08508a08e08b089096083,
    0x18608600000019a09a00007e03e00009608608409309208f08a08308209b08b090,
    0x18708700000018608600000018f08f08b08a00007e06e03100008f09b09208c083089,
    0x28208208408308600028808838f18f08a08c00038218218418318600028808828f08f18a18c00006e06d03e03d00018f08f08808e08b08a00005100008a08508609608309508209208f089,
    0x18708700000019909918808818208209800000019609600000018608600038b18b18c38a18a00028b08b08c28a08a00006e04100018408418808818708718608618e08e18308300007e06c04c03e02e00009509208f08a08409b09608e08b089083,
    0x19609618308318508518608618208200000018f08f08209508b08a00000018308300000018608600000009908708500007e05104c03e01600009008408208d08f09708309b09308e092089,
    0x18608600000018808809800000019609600000019a09a00005e03c02c01e00009208708608209608408308f08a09009508b,
    0x09908208600019918218600007e01e00019509518f08f08908e08b08a00006100008708508209408a08309b09309208f090,
    0x18508500000018608618308300000018708700000018208200000018408409b00000019009018308309919309300006c06a05605203f03d00009408309108c08e09608609208909a082,
    0x18b08b00005d00009408f08808b08a08909208509109a08e082,
    0x18908919309300006d00009308b08a08908c09a08e091082,
    0x09308d08b08908c08509a09108e082,
    0x19509518a08a18908918d08d18b08b00000018a08a00005d04d00009308d08b08908e09108709a08a082,
    0x19a09a00000019a09a00000019209200003202a01d00008f08409308608d08909108208c09a08e088,
    0x18e08e00000019509518708718508518408409800005d05800008c09509008b08a09908509108f092088082,
    0x19809800000019909918708718208218308309600000018a08a00000018a08a00000018908918c08c18b08b18a08a00007807607505d04d00009708c08b08908508309109509308d08609208f088082,
    0x09008a08d08f09a09209708e08b082,
    0x18908918c08c18a08a00006d00009009a09209b09908b08509108808e082,
    0x18b08b00004d00009108f08908e08b09508709a092090085,
    0x18b08b00002d00009108809208f08508908e08b08a09a087,
    0x19209218f08f18e08e18b08b08400007d00009909708c08b08908d08a08e091082,
    0x18808809000004700009008f08d09208508c09108309a08e08b082,
    0x18a08a00000018e08e00005d04d00008a08708908c08808509b08d09a09108e082,
    0x08d08e08b08c08709209009a088085,
    0x18e08e00000018a08a00006d04d00008309a09908b08708f08e09208508909108a,
    0x18308319509519409400000018a08a00006d02d00008209409b08908d08809a08e086,
    0x09409208b08909a08e082,
    0x09109a09408a09609208908b082,
    0x09408d08308208b08c08e089,
    0x09909508908808608f08409208b08709109a08e082,
    0x09308c08a09408f09208908b082,
    0x09309408f09908e08908208b,
    0x19609618708718308318508500000009018a08a00006005f00009409208e08908808d08f08208b,
    0x09708f09209108a08d08909a08b082,
    0x18f08f08a00000d00009a09408208f09208508908b,
    0x08d08c08508209409a08708908b,
    0x09109609908e08208b,
    0x08c09408e08208f09208508b089,
    0x08308d08c08e08b089,
    0x18908918808818608618208218308308400000019709709318808808400007407300009109208f08d08c08e08b089094082,
    0x08308b08c08e08d089,
    0x08b08d08509008a08f,
    0x08b09a09809508a082,
    0x18608609900000019409418808818308318b08b18f08f18a08a09900000018208200000018508500000019509500000018f08f00007a07906a03803602a00009108c08309508208e08f08b09208a096089,
    0x09109908b09a087095092090085,
    0x08909609a09508a082,
    0x09309508508909109608e09208f08a082,
    0x09308b09508f08d08a098082,
    0x09509008a09a082092,
    0x08b09508a09a082092,
    0x08d08e08809a09609208a082,
    0x08b09408608f09509008209208a,
    0x08b09a08908708d09808608a,
    0x09009508209208a08f,
    0x09509108a08408f08e08908208b092,
    0x08909508b08a08709208f,
    0x09408809508d08209008b08f08a,
    0x18508500000019709718a08a18908918b08b18308318508500004003e00009208c08308e08209a08b08a09108d089,
    0x08608309508d08908709008b08a08f,
    0x19809800000018808800000009b09409309108900007c07b00700009b09708d08209508308e09208f08b,
    0x18f08f19509508308b00000d00008a09a087085092090,
    0x08d08c08409809a08208a088092,
    0x08d08209209508508b08a09008f,
    0x08f08b095092085090,
    0x09308808b09908508e09009608a092082,
    0x09109508209208a08f,
    0x08c08209209008f08a095085,
    0x09809008b08209208a08f,
    0x09308e09909b085090,
    0x09b09108508309808209508709208f,
    0x09909808f09b085095090092087,
    0x08e08708609b09908a08b08409008f,
    0x18b08b00005600009308c09108b08408f09b08e087090092,
    0x08d08408908b08a08f,
    0x18708700000019009000000018508500003403302400009809208d08a08b09508f090085,
    0x08a09b09208509008f,
    0x08408909a08b08a08f092087,
    0x08b08209508a08509209008f,
    0x09608808909509108508208b08f08a,
    0x09108d08308209609509008808508a08f,
    0x09408809808b09a09508e082,
    0x18608600007600009508509408a09608908b092082,
    0x09508809408209208b08c08708908e,
    0x18208209500005200009608a08c08908709409808e082,
    0x09108d08808b08309a08209508608e,
    0x09508d08909608308208c09808608a,
    0x09109408f08a09608908b092082,
    0x08e08209408d08f08a09608408b089,
    0x08908609a09508a08f08b092087,
    0x08a08208d08f08908b,
    0x08a08d08f08b084089,
    0x09508b09108a096082092,
    0x08b09a08a08f09908e082092,
    0x09508209608b08408908e092,
    0x08d08208c08b08908408809208e,
    0x18708718508508300000018b08b00000018b08b08700005a04d04a00009508508a08909608b082092,
    0x18c08c18808818a08a18708718608608300000018608600005e05a00009108a08d08909a08b082092,
    0x09509008f08c08908809408209208a,
    0x09208f09609808d08708c08908608e,
    0x08b08a09a08908d087094098086,
    0x09b09108d08a08908208608f08b,
    0x09b08d09108a08408908f08b,
    0x09308e08d08209208408908f08b,
    0x08c09b08209208908b,
    0x08c08e09208b084089,
    0x08b08209209108a08f,
    0x18c08c00000018708708600007006a00008908508d09008a09609208208b,
    0x09508908b08a08209208f,
    0x18208208600004a00009608a08309508508f09b08908b092082,
    0x09b09008709408308a08908f08b,
    0x19709708500002600009b09309108c08308a09608908208b092,
    0x08d08308a08f08908b,
    0x09308d09108208309208a08908f08b,
    0x09508909108b08a08709208f,
    0x08609608a08f08709208908b,
    0x09b09108908a08b08208709208f,
    0x18c08c00006000008d08908809108408a09609208208b,
    0x08209509b08f08b084092089,
    0x18208208600004a00009609508308208c09208509b08b084089,
    0x09208e09408308a08408908f08b,
    0x08b08c08e092084089,
    0x08d08a08f08b084089,
    0x08e08d09209108a08408908f08b,
    0x09509108b09008f08408908e092,
    0x08c08a08f08708e08409208b089,
    0x09b08c08208708409008f08b08e089092,
    0x09b09809709508408b08208a09008709208f,
    0x09009309408308a08908b08f,
    0x09a08309508e09209108208f08909408b08a,
    0x09808c08d09208f08b08908708a,
    0x18208209a00000019009008500007903000008c08808709409a08409b09208a08f08b089083,
    0x18808800007f00008c08b08a09108908d08e083,
    0x08308b08c08e08d089,
    0x19809800000018e08e08c08d08900007f04300009b08908309508e09208f08b084] = some [] := by
  decide +kernel

-- p = 53, a1 in [8, 9], 249 certified tuples
theorem c21 : mainCheck 53 8 2
    [0x08809608a09008d082,
    0x08d08909708b088082,
    0x08b08a09008d088082,
    0x09308e08908c09a082,
    0x19209200000018b08b09900007f01f00009708c08f09a090093091088082,
    0x19209200007f00009708309a08c091093090088082,
    0x18608618308318208218508508400000019909900000018b08b00000018508500006c06005f04c00009508309109308d08c09008908509a082,
    0x09209508d08908b088097082,
    0x09008908f08b08809708d082,
    0x09b09708b08809108a08908f08d082,
    0x08e08909108408608809708208d,
    0x09108a09309008b08d088082,
    0x19109118b08b18e08e18a08a08400000018a08a00006f06d00008909308c09a08d090088082,
    0x08c08b08308a09709208209008d088,
    0x09208c09a08308209008b08a08d088,
    0x08909708d08b088082,
    0x09209508d08908b088097082,
    0x18608608300000018708709800006a05800009b08908408b08508309208608d090088097082,
    0x18d08d09000003100009908f09108d088097082,
    0x08a09008d08b088082,
    0x09608908f09708a08b09008808d082,
    0x09008908f09108809708d082,
    0x09708309009308b088,
    0x08309708908409108d088,
    0x18b08b09b00000f00008f08e08d08c08508308909708b088082,
    0x18c08c19709718208218d08d08909000005100009509408508309a09008b08208808d,
    0x08a082083090093091088,
    0x09708a08308209008d08b088,
    0x18608608400006c00009308f08309108809709008d082,
    0x09008c08b08a08908809709508d082,
    0x09708c08b08209508a09408608d,
    0x19809800000019809818708719009018a08a18208218308309600007807600008908608409009308308d09708f091088082,
    0x089097084093091088,
    0x19109118e08e18a08a00000018408400000018a08a00007f07e07d00008d08909408c08b093090088082,
    0x19609618508519709719509518608600000018608600000019909900038d18d08928208200028d08d18938218200006602c00018f08f18508518308319909918b08b00000019209218f08f08400000019309300006005c05004f03f03d00008808f08909308c09108309708d090082,
    0x08d09108208908c09708308b088,
    0x09708d08408909409308308b088,
    0x18708708400005c00009608308f09409309109008d088,
    0x18608600000018608618508508408700000019a09a00000019609600005c05405203e00009408908209208f09a09109008d088,
    0x18e08e19009008f09808709200000700009709409a089082,
    0x08a08d09409a082089,
    0x08c08a08d094082089,
    0x09708c09108b08909a08e082,
    0x19009000000019009009200004d00700008609209408a09a09108908e08c082,
    0x09308a08d08308509408e08c,
    0x09708f08a08e082091088090093,
    0x08b09708809408c08e091082093,
    0x09408809a09308c08908e091082,
    0x18b08b09b00000f00009408d08409308309008c09708e08b089082,
    0x18b08b00000019009000004f04d00009108e08d08708509408609a09708309008208c089,
    0x09109008808308c097093094089082,
    0x08a085091088090093,
    0x08809408a09308c082089,
    0x09109b08309409308c,
    0x09108808309a09008209308c089,
    0x09108209508a09a09308c083094,
    0x08f08408808209009308908c,
    0x19b09b18808818e08e18308308500000018708719b09b08500005c04c00008e08408609108209709409308b088,
    0x09b09508a08208908408808e08b09408608d,
    0x19809800007e00009a09909408409309609108908b08208e,
    0x08209408b08908c088,
    0x09008f08b08308c097093088091082,
    0x09408e08b08309b08c09708d088091082,
    0x08b08a09708208d09108308e094,
    0x09408d08209108b088,
    0x08b08209b091088083090093,
    0x09409008309b09108208b08808d,
    0x08f08c08908208a08308609b08b094093,
    0x09708209508909108e09408608d,
    0x08b09509309a086083094,
    0x08b097084093091088,
    0x09708908808308208c09109b086093,
    0x09008409308d08208909708b088083,
    0x08c08b09709b09108d08e083,
    0x08a085090093091088,
    0x18c08c18908918508518308318208208700005400009508f08e09108909a08608d094,
    0x08209009409308b088097089083,
    0x08508d08b08908c088,
    0x09a09108a098095082,
    0x09b09309208808a09808f08d082,
    0x19809800000018508500000018308300000018508519b09b00006c04003e03000009708b08609308808209209008a096089,
    0x08208e08408609a09208a08808d,
    0x09509209708908b08f08d082,
    0x08909a09008b08f09708208d,
    0x09b09108909508a09808f08208d,
    0x18508500000019509500000018408400004003002800008c09508308f09308b09009708208d,
    0x18e08e18608618308309900000018508500000019b09b00000018308300005e04003001e00009709108a09009308b08f08c09608d089,
    0x18508500000019509509900000019509500000019709718408418208218308319509509900006003c02001e00009709108b08608508209309209008f096089,
    0x09109009208808a09508f09808d082,
    0x08409209508b08809708d082090,
    0x18608618c08c08300005600009b08409a08d08209208a08f090,
    0x09608908508308a08f09709008b08808d082,
    0x19309300000018d08d00007507100009009709608908308d09308808609808f082,
    0x09209808a08608308909109508d082,
    0x09208808e08308c08208a08d094,
    0x09209108e08808c08208a08d094,
    0x09409608509308908208a08c08e,
    0x08a08e08509308308909608608c,
    0x18d08d00000019309300007507100009b09a08f08a08608309809108e095093089082,
    0x18d08d08b00003500009a08a08808c08309308909108d086095082,
    0x18608618308300000018808800000019609600007e07c07a00008209a08d09408c09309108e089,
    0x18608600000018d08d18608618208209a00005e05a00009108808709408a09608908208c,
    0x19809800004800009409508b08308209308c089,
    0x09109b08309409308c,
    0x18408400007e00009108e09809508309409308c089,
    0x08308209b08a08b09409308808608d,
    0x18d08d09300000018908908b00003d02300009609508709809708e08908c094092082,
    0x19809800007800008608f08e094082097090096084089,
    0x18608618808818e08e18908909808b00002300009409309008608308209208c08b08e089,
    0x09108908808209408c08a,
    0x08308e09808808c08a086089,
    0x09309408c08908808a09a086,
    0x18608618208208500007600008309608609708209108d09308f094,
    0x09508609608309309108d09009708f084,
    0x09509608308c09308d,
    0x19809800000019b09b08500007002800009309208208d08f090097084089,
    0x08708300018718300003701a00019009018b08b18708718408408500003000008409009709308c08208d089,
    0x19509500007800009209108d08909709309008f084,
    0x09a08a08909308509908b08e090082,
    0x18e08e08b00001700008b09b09908909408809209008208c08a,
    0x18c08c00003d00009a09608d09708409209008208e,
    0x09b09208408308808908a096082090,
    0x19609600005a00009a09909308d08508309608c08b08a08408909008e,
    0x08209408809208c08f08a089084090,
    0x09708b09108708609b08c08908408e092088,
    0x09108908808209408c08a,
    0x08608809609308308c089,
    0x08709208809309608608908c,
    0x18d08d00000018808818b08b18d08d18a08a00000018e08e00000018a08a18908918208218608618308309a00000018608600007907106005e05a00009208e08d08409808808708a09909108c08609b082,
    0x19009018a08a00000018d08d00007903900008809308209708b08c09b08d089083,
    0x18d08d00000019309300007903900008d08908209b09109809208608309409308f,
    0x08d092084088089097093083090,
    0x09208208d08308909708408f090,
    0x18408409a00000018a08a00000018608600000018e08e00000018d08d00007d07905e05805600009808b08808708408a09609408c08309b082,
    0x18d08d09a00000018e08e00000018608600000018a08a18908918308318208218608609a00007d07006e02e00008e08b08908708408209608c09408a09b083,
    0x18a08a18908918608618308318208200000018608600006e02e00009b09808209608708b08809408a08908c,
    0x18a08a09a00000018408409a18a08a00007d03d00008c08b09709309108d08909b083,
    0x09008b09208c08d09b089083,
    0x08308b08808d08c089,
    0x09809009208e08d08a09309108908c086095083,
    0x18f08f08500001400009908b08809008f09709309209b089083,
    0x08508b08808d08908c,
    0x08d08908209708e085091088,
    0x09208808e08b089082,
    0x08d08808308e09408b,
    0x09008208d08a091097092085088,
    0x09109008a09809a082,
    0x19609618d08d18b08b00004f00009209008708a09808c09109a08e082,
    0x09308b08808908c09a08e091082,
    0x09a09708c08709508b08908509908e08f091088082,
    0x09709408a08f08d088099091082,
    0x18b08b00000019009000004f04b00009408c08a09a09208b08908e091090088085,
    0x09209909508908c08e08209109a085,
    0x09a09808f09408c08309708b09008809308e091082,
    0x093095089098097094082085091,
    0x19309300000018c08c00000018908900007f07d03d00009409108a08b09a08908d097088082,
    0x09108e08b08509809008a09a092082,
    0x09409208c08f099091088097082,
    0x09108408809709208908b082,
    0x18708709800005400009909008608408b08908509709108f092088082,
    0x09b09208f08e08808a08d08b094091097082,
    0x18508519809808a00007900008e08c09508209708f08408b08d,
    0x19509518708709800005400009908b08508209709109408a092090086088,
    0x09809708209109009208e086088,
    0x19509500000019509500005404c00008908508308d084097082091088,
    0x28608608300038618618300005703400018708709618908918b08b18208208300028608608300038618618300006703400018708709618908918b08b18208208300006605600008608808408909208b085097082,
    0x09509208c08f099091088097082,
    0x18a08a19409419309300001f00009408808a09909108f092085097082,
    0x08209909008d08e085091088,
    0x18e08e00000019309300006f03f00009b08d08c08609008309109909508508f092088082,
    0x19809800000019509518708718508518408419809800000019309300007c06c03f00009909008408509708909208e08f091088082,
    0x19509500006c00009908a08408208908708508308d097090091088,
    0x18708709800006c00008908508309708d084091088,
    0x09308f08a09208908408708808b097085,
    0x19009008a00000018608608300006b05600009509408608908409208d09108e09708b088085,
    0x08a090084099092085091088,
    0x09619409400000009708200000018708709800006f04202c00009909208508409709009b08e08d086088,
    0x19709708200000019509509800004202c00008b08908308409409708509208f091088,
    0x09808a08f08808d08e094091082,
    0x09508c09909408a08f08b09109708d088082,
    0x18d08d09300003700009b09908909209509808d09108f082,
    0x09708b08a09b08d08e094091082,
    0x19809800000019809818308318708718508509600007c06c00008309709409009309208f088082091,
    0x18608600005600009509208c08708208608309009709308b085088,
    0x19809800009900019900006a03300018a08a18708718508518408418308309600007c05c00009a08209709009309208e08908f088091,
    0x19809800000018a08a00000019809819709718708718308319509518508500000018e08e00000018d08d00007c07b05c04f04700009309008908409108508209709b08e08f08d088086,
    0x18c08c08300004600009308908209b09208508608409708d088,
    0x08d08908209109708308b088,
    0x19409418308318208219509500007700008a08609909208409708b090087088,
    0x18508508200005200008b08208e08909708708f091092090088,
    0x18c08c18808818208218508518408418308308600001e00008d08708208908c09708308b088,
    0x08b09808c08e089082,
    0x08a09609208b089082,
    0x08909209408c08e082,
    0x09809a09109708808e08b089082,
    0x08809208e08b089082,
    0x09109a09209408c08908e082,
    0x08f18908909808709200004300008809108b08909a08e082,
    0x09309008c09808a09609208b089082,
    0x09208809408b08c08e089082,
    0x09008a08308809808e09a08b089082,
    0x09409208308208b08c08e089,
    0x08c08808409708209208b089,
    0x09809108408308d09408c08e,
    0x19209200004700009008908308609209408c09109a08e082,
    0x09208208308808e08b089,
    0x18c08c00000018208200000018208200006a06204a00009708a08308b09209409a089082,
    0x08908208809408c08e,
    0x09909b08208409408d08b09108e089,
    0x09209a09409108e08c09708b089082,
    0x09308f09709408c08409208208b089,
    0x19009000000018b08b00004f04700008509209108c08a08b09008408e09a089087,
    0x09808d08808e08a08c089087094,
    0x08e08908f08408d08b,
    0x19309300000019109118c08c18908918808808300007f07d00009109708a08909608c09409208b082,
    0x09409709108808e08908b082,
    0x18508508300000018608600000019709700000018b08b00000019309300000019109100006e06a04e04d03f03d00008a09709109608809409208908b082,
    0x19909918a08a00007d00009508208908808e09408b08d084,
    0x19709718508508300005600009608b09109709408c08908e092082,
    0x09408b08309108808e,
    0x08c08e09408f08209208b089,
    0x08209408808e08b089,
    0x09109408608808e08b089,
    0x09309708808c08908e082094,
    0x08909708f08408d08b,
    0x09208d08c09908708f08609708208908b,
    0x18f08f09600005400009b08609a08c09409308f08d08208b,
    0x08d09108e08809708208908b,
    0x09209108909308809b08408d08208b,
    0x08a08209109b08609408d08b,
    0x09608608209709309209108b08f087094,
    0x09509208b09b08208d09108608e094,
    0x09208a08908209b08608e09109408d08b,
    0x09408808209b08f08408d08b,
    0x09409508e09b08808208b08f08908d086,
    0x09b09508909108e09408b08408d,
    0x09908808208f08d08308e09408b,
    0x08b08908809b08408d,
    0x09708209108908f09308408d08b,
    0x08808e09408408d08b,
    0x09508909208c09b09308808d084,
    0x08309b08808e08409408d08b,
    0x18608608508300004600008f08308c08409209b09109308609408b,
    0x08d08c08508209409a08708908b,
    0x09208f08d09709108808208e08b,
    0x08c09408208809708508b089,
    0x09b09208508209709408808708b089,
    0x08208d09808908b08f087094,
    0x19009000003000009509308f08408208c09708a08b08308d089] = some [] := by
  decide +kernel

-- p = 53, a1 in [10, 26], 263 certified tuples
theorem c22 : mainCheck 53 10 17
    [0x08b08208d08a09008f,
    0x08d09009a09808a082,
    0x08309b00001f00009b08c08309508b08808609408d09a08a082,
    0x19809818208209900000018808800000018308300000018508500028908908c28308300038918918c38318300002d00800018208218608618308318508519609618a08a00006e06d04003c02c00009108308b08f08e09008c09208a096089,
    0x18608609900000018808800000018208200000018508500000019509500000018f08f00006e06d06603c02c02600008308209509708e08f08b08d08a091089,
    0x08a08909609a098087082,
    0x19509518508518208200000019809818208209900000018808800000018e08e00000018508500028908928208200038918938218200003d01800018908918b08b18708718508518308300007c06e06d05c03c02c00008308c09309008709709108d08b08f089,
    0x18508500000018608609900000019009000000019b09b00000019509500005c03e03d02001c00008b08608508409008e08f09208a096091089,
    0x08909609a09808a082,
    0x18808808609900002600009908a09b08408908708809108f095085,
    0x09008a08909108d08f095082,
    0x28908918e18600038918908e08600028408438718709418b00028408428708719408b00005e05c01e01c00018708708408309b09400000700008f09608e08a09108908c087098082,
    0x08a08909609208f085095082,
    0x18c08c00000019109100007f03f00009609308c08e08b08908f09808809208d082,
    0x18c08c00000019109100007f03f00009809108d08b08a08608409a089097090092082,
    0x19109100000019609618508508300000018a08a00000018c08c00007f07607503f00009a09409708908808d08b090092082,
    0x09b09309008809508f08d08a098082,
    0x08309509408a09808b08f08d082,
    0x09708c08309208e08b08f09408608d,
    0x19a18a00009a08a00007f04100018d08d18c08c18908918808809300003f00008e08d08b09a09508f08a082092,
    0x18308300000018508500004003000009809108908a08b09608e090082092,
    0x19909900000018c08c09100004001f00009a08409708b08e08d088082092,
    0x19109100004000008409408209208809a08e08d08b,
    0x09008209809208708d08808c08a,
    0x08209008808e08b08d,
    0x18208200000018a08a00000018508500000019709718b08b18608618508518308319009018408400000018308300006606504003803000008e08d08c08308208b08809809109208a089,
    0x08808408b09a09409808e08608d,
    0x18808800000018b08b18908918708718508518308300000018b08b09709108f08900000018308300000008309b09300007506004902000f00009708908208809209a08a08c08b08d084,
    0x09708408208a09208808e08b08d,
    0x09009508409708208d08b08f,
    0x09108209509708d08f08b084,
    0x08709008509208909709108b08408f,
    0x09b09008909809408a08808208d08b08f,
    0x18508500000019709718a08a18b08b18308318508518408409900004003800009508b08308e09b09108908208d,
    0x18a08a08e00006d00009109b09308d08709008508a08b08808f,
    0x08c09709508209308f08408b08d,
    0x18608609900005800008909108d08709009708f08b084,
    0x19b09b19009019509519109100000019509500002001800009108b08708408209709008f089092,
    0x18e08e00000018508500000019709719009018b08b18408418308318508500005804003000009308c08408308f09808b08709b09108d089,
    0x18508500000019509500000019509519409419009018a08a00000019709719009018c08c18408418508509900000019509500006003603502001800009509008708608b08508408808e09208a09b091089,
    0x18a08a00000018e08e00000019609618208208600000018d08d00007d03002c02b00008c08808909808708d09708f08b084,
    0x19609608b08408900000019009000000019709719109119009009900000019509500004303d03001000009308608308208709b08c08808b08908409a09208f08d,
    0x19309300003f00008908609709809508409108f08a090092088082,
    0x18b08b18908908300005800009108708409a08a082092090,
    0x09708709509b08408d08a090086088,
    0x09809209008a09409109b08d08f095082,
    0x08d08908c09809a09208a088090082,
    0x19809818d08d00002e00008d08c08709809a08208a088092,
    0x09609108e08c08908f08a087085092090,
    0x09708209808e08608a084091092088,
    0x09708209509408c08609a08b08408d08a090088,
    0x08909709109809409609208a082,
    0x09608908608e08b08209408f09108a,
    0x09108909608e08608209408808c08a,
    0x08908d09508409108f,
    0x08f08b095087092090,
    0x19709718708718408408600000019409418708708600006c06a00009208808409508d08509108f097082,
    0x09809508d09908a09008409108f,
    0x09308f08709908308d09b08208e091088090,
    0x08309108908709b09509208508f,
    0x08b08908308d08708808409509109008f,
    0x09909708b08a08409109008f,
    0x19809818308300005c00009308d08b09008f097088091084,
    0x08d08408b08a09008f,
    0x09808d08a08709208908f08509508b084,
    0x08a09208409109008f,
    0x09509a08d09108708408f08a08b090088,
    0x09508408709209109008f,
    0x18e08e00009600019600004c01700018a08a18708718608618508518e08e00006005e00008908309508709908609308809b08208f,
    0x08908808308209009509108a08508f,
    0x09608609008309108708d08809508508f,
    0x08d08708c084089091097085088090,
    0x08d08909708508a08409108f090,
    0x09708408509209108f090,
    0x18408409a00000018a08a00000018e08e00000018d08d00007d07905805600009908808309808a09009108709408f09b082,
    0x18608600000018d08d00007006e00009909808608e09108a08708808909b08508f,
    0x08508208a08608f09409b08808908c098087,
    0x08209409009509108a08508f,
    0x18e08e00005800009208708d08b08c09008509109508f08909b083,
    0x18208200000018208200004604400008309608909408209108c08e,
    0x18208200000018208200004a04600008309208208e09808408d094,
    0x08908208809408c08e,
    0x19118818a00009108808a00007d03f00018d08d18908908409009208b00004300009208c08809b08f08b09809508e089082,
    0x18308300000018608600000008e08c09409200007006c05100008c08809109708a08409609208b089082,
    0x19609600000018f08f00000019609619009008318208208500000018208200007606c05605200009808609209b09908808e08b089082,
    0x09708c08b09509308808409808609a08e09408d082,
    0x08f09609409209508908e082,
    0x18308300007c00009808908f08a094096092082,
    0x08a08709a09808908e08c094092082,
    0x09609408609808808308b08208c08e089,
    0x19b09b18208218708718608618308300005c00009808d08308b08809508209408c08e,
    0x08e08209409208f08a09608408b089,
    0x09408409208708b08c08e089,
    0x19909900000019609609808209200007c06100008c08e09209108a09608908b084,
    0x08b08408908309808d08608c08e,
    0x08809b08e08c08a089087098082094,
    0x09509208308e08d08808c08208a094,
    0x08309808908808209408c08a,
    0x08d08908808b09a08308c09408209108e,
    0x08809000003700009209008d08809308308a08e08c089086098082,
    0x08c09808308d09408e,
    0x09208c08809308908308d08e098084094,
    0x08809408308b08909108c08e,
    0x19609618f08f18c08c09200000018e08e00007102600009b08c08809208b09a08308209409108a089,
    0x08808308d09408c08e,
    0x19409400000019809818208209500006304a00009008309509308d09408808e08409a086,
    0x08b08309808908808608c08e,
    0x18c08c18a08a18608618208218808800007600008208809309208309808c08e08d094,
    0x09108c08809708f08b084,
    0x19b09b00000018d08d00000018408400002802702400009908209109308d08908f08b084,
    0x08a08809108c09408408f09709208b089087,
    0x08c08209409708a09208f08408b089,
    0x09209008808e08c08a094087098089082,
    0x18e08e00006e00009108c08309b08409208809808a089094087,
    0x19609600003600009308d08e09b091082098087094,
    0x18808800007e00009508708508209b08a09209108d094,
    0x19009018c08c18808818508500000018808800000019a09a09900000019009000007006f06c03000009509308408308209809408c08b08d08a089,
    0x08708209809500001200009809008b09408c08d09108e089,
    0x19709700000018708708209809500007e02200009508f08d09008408608709a093091,
    0x19909900000019809818208200000019409400007f07807700008c08809309009109b08b08f084,
    0x18d08d00000018d08d00003d03b00008e08a08808f09808b089082092,
    0x08a09208f08b089084,
    0x08a08f09208708b089,
    0x08a08f089098082094,
    0x08e08908f08d08b084,
    0x08a08d08f08b089084,
    0x08a08f08209808b08408d089,
    0x08909808a09a08c08e082092,
    0x08909008c08e092084,
    0x08909808409208808e,
    0x08909008608808c08a,
    0x19309300019a00009a00007f04100018808818e08e18d08d18a08a18908908300007f03f00009109008a08808c08909b096094092082,
    0x19309300000019309318808818f08f19009018a08a18908908300007f03f00009708409809608a09508908f094092082,
    0x19309300000019609600000018e08e18d08d18a08a18908918808819309300007f05c03f00009a09808e08a08b09908909b08c094092082,
    0x09809408d08c08808409b09208b08e089082,
    0x18508508300000018608600000019309300000019109100005805603f01f00009609308808e08d09508f08908b094092082,
    0x09709609509408f08e09208b089084,
    0x18508508300005c00008d09b09408e08808b089092084,
    0x18508508300000018708718608618908918b08b18408408300000019509500000018b08b00000019309300000019109100005805604804703f01f00009809408a09109709609009208908b084,
    0x18d08d18808818608608300000018608600000019309319109100000019109100000019609600039119119828908900029109109838918900007f06100019009018d08d18908919109118a08a00005805604003f03c01f00009a09808808e09408d09b09509008908209208b,
    0x19109109900006700009609208808608a08e09108f082094,
    0x09508e08d08308b08f09209108208a094,
    0x09309108308f08809209808d08a094082,
    0x08f08309b09a08c08e09408b08408d,
    0x08f08808708308e08b09a08608d094,
    0x18908900004f00009809509409709108e08908f08b08d084,
    0x08309308808e08409408b08d,
    0x08c09708b09508908e082092,
    0x08c08e09208b089084,
    0x08809208e08708b089,
    0x18808818d08d00000018808818d08d00002f01f00008e08b08909108f08c08a082092,
    0x09008f08808508a08908708e09a09908b094092082,
    0x08a089098096082092,
    0x18808809300003f00008e08a08c09808f089082092,
    0x09008709808c09b08809408908e092082,
    0x18808809300001f00009a08a08409809208e08208909b09408c087,
    0x19709708500002400009709308b09109008208e096089084092,
    0x09708b08209108609308c08e089084092,
    0x18408409500000018808809300005603f00009809608608709508e08408f08c09208a08b089,
    0x19609600000019909900006c03000009508f08a08709108508d08208609a08e09408c08b,
    0x08908b00000019709708300000018808809300003103001f00009a08e08c09808a08909908608f084092,
    0x28308300038318300006e03900018808818908918708718508508318408400028308300038318300006e05900018808818908918708718508508318408400005603600008209209b09808c08e089087,
    0x18d08d18808818608600000018808800000018608600000019509508300006005f05e05800009a09709108e08a09908709808908f082092,
    0x19209200000019309318c08c08f00000019209208c00007103d03900009409a08d08808409209008208e,
    0x08209409108d09208e09608b089084,
    0x09408208308b08d08808e,
    0x08209009b08f08b084092089,
    0x09808c08209b08f08b084092089,
    0x18c08c18808818308300004c00009809408c08808209209b08b084089,
    0x09208608409808308808c08e089,
    0x18808809300000f00009a08e08a09809408c08f09208b089084,
    0x18808809300000f00009a08f09408d08808e08b089092084,
    0x08b08c08e092089084,
    0x08b08409208808e089,
    0x09208a08f08b089084,
    0x08d09209108e09408b089096084,
    0x09108c09b09008908e092084,
    0x08c08a08f08708e08409208b089,
    0x09709008e08708b096084089092,
    0x08409408b08d08c08e,
    0x18908908b00003100009109b08908808e084092,
    0x09208808e08708b089,
    0x09709108f08808708e08b084089092,
    0x18308300000018a08a18808818208218708700000018708700007e06005e00009108409a08d09408c08908e08b,
    0x08809108209408c08a,
    0x18608608409a00003900009a09108609b08808c08d08e094082,
    0x19309318308300005e00009008f08708a094089098092082,
    0x08c09809108209408a,
    0x09b08808a08908e08c086098082094,
    0x09008309b08608a08808c08e089,
    0x18408418508508300004e00009608609008f08b09108c09408a,
    0x09709508608e08d08808c08208a094,
    0x09108f09008909808208808c09408a086,
    0x09008908608808c08a,
    0x18d08d18908918808818408400000019509508300006005000009308a09109a089087098082094,
    0x08b09a09408c08808308e08d,
    0x18208209a00000018308309500007902800009209008208c08709b08a08d09808b094089084,
    0x19209200007900009b08309208909108c09408b08e08d084,
    0x18608609a00003900009708f08308e08808409208c08b08a089,
    0x08308b08808c08e08d,
    0x08e08f08709a08b09808608d094,
    0x19909900007f00009b08908e08c08a08809a096092084,
    0x08f08c08609409a08d08e088092084,
    0x08909308f08d08b084,
    0x08708609709108208d08908f08b,
    0x08a08509b09108209208d08908f08b,
    0x08d09109708f08b084,
    0x09209108908f09b08b084,
    0x09008209109308d08b,
    0x18e08e00000018d08d18908918708718208218608609a00006005e00008d09508709908b08609b08208f,
    0x09608608209109308d08908b08f,
    0x08e08b08808609b08209608709408f,
    0x08909309109508409b08208f08d08b,
    0x08309908b08c09309109b08d084,
    0x18408419609609408c08a08900000d00008209109308d08b,
    0x08209209509b08908f08b084,
    0x18608618208200005400009508908208c09308d09109b08b084,
    0x09509308909109b08b08408d,
    0x09908d08909708f08b084,
    0x08b09108c09308d084,
    0x08d09708908f08b084,
    0x08f08c09308d08b084,
    0x09508c09909209009109b084,
    0x09608e08508308c09b08408d08b,
    0x09408708d08909509b08f08b084,
    0x08c09709208b089084,
    0x09909b08209808409208b08908f,
    0x08a08209609808f09208908b087,
    0x19709708500002400009308808309108208b08c097092089084,
    0x08d09a08a08f08709208908b,
    0x19109100003800008908608e08b08209209108f09408c09b087,
    0x18808819709718408418b08b08c08f00000d00009608209108808d08f09b08908408b,
    0x08209009b08f08b084092089,
    0x09308c08208d08f08b084092089,
    0x09508308208c08809208509b08b084089,
    0x08909709408f08b084,
    0x08b08c097092089084,
    0x08d08a08f08b089084,
    0x09208d09108908f09b08b084,
    0x09209108f09009b084,
    0x08c08808709b08409208b089,
    0x09108b08708f090097092089084,
    0x09308609409808d08f08808b08408e092089,
    0x09208509509108f08b09b089084,
    0x18408409a00000019209200000018e08e00000018d08d00000018b08b00000019409400007d07905805603d01d00009508d08b09608908709408f09b082,
    0x18e08e00000018608600000018708700007006e04e00008209508d09409608708a08b08908f,
    0x08208b08d08909808f094087,
    0x19709708500002c00009309208308c09408708409108d08b09b08f089,
    0x08e08d08c08a08908b08f094087,
    0x08e08209109309808708f094,
    0x19009008500000018b08b08f00002c00d00009a09408c08208b08409309108d08909b083,
    0x19009019709708500002c00009309208408b08509508f09b08308d089,
    0x19009019709708500000019009019709708500002c02800008c08b08408a08309808208d089,
    0x38a18a00028a08a00007f00b00019309318e08e18b08b18608609919209200038a18a00028a08a00007f01300019309318e08e18b08b18608609919209200007506d00008d08908708c09408b08409b083,
    0x08b08c08309709308408d089,
    0x08f08309709508d08a08b084089,
    0x08909108d09308c09408b08409b083,
    0x19809800000018e08e00007406c00009808908508309208c08609008d08809309109b084,
    0x19009008500005800008409b08c08b08708d089,
    0x19709719009018b08b18408418308308500000019809800005803400008608309509108d09309408409009b08f089,
    0x18508500007000009008f08b09508609409308409b091089,
    0x09208f09909008b08c08809b084,
    0x08d08c08308a08b08900006100008b08708509009309209109b084] = some [] := by
  decide +kernel

-- p = 83, a1 in [1, 1], 24 certified tuples
theorem c23 : mainCheck 83 1 1
    [0x08509008f08c09c095,
    0x08509008f08c09d096,
    0x09f09208609908c09109508f,
    0x09809409108d08509508f,
    0x08409809208c09d08d,
    0x08309208f0a008c091,
    0x08309608c09308f091,
    0x1890891a10a10870000001890891a10a108700003b03a0000a208b08309509209009308d,
    0x08309009209609108d,
    0x08308e09109708f095,
    0x0830a009d08e09208d,
    0x08309208c09d094090,
    0x09309009908f08e08309e,
    0x09208c08409608e09e094090,
    0x08f09b09f09009309108e082,
    0x08209a08c09308f091,
    0x08209509709009808d,
    0x09708e0920a009308f08c082,
    0x08208d08f09509208e,
    0x08209009309108f08e,
    0x08208e091094095092,
    0x0820a009a09409208d,
    0x08f09509f08e08d09408209c,
    0x19409400000019409400002f02e0000a208408209008f08c09208e] = some [] := by
  decide +kernel

-- p = 83, a1 in [2, 2], 133 certified tuples
theorem c24 : mainCheck 83 2 1
    [0x38718708a28408400028708718a38418400006703400018c08c1860861840841920921880880000560000a109908c08709508f09c0a7085,
    0x38718708a28408400028708718a3841840000270140001840841920920821880881900901870870000360000930890a709708509c09009b08f0a5087,
    0x0a709008f08708e09c,
    0x0a709008708e08f09d,
    0x0a809008f08708e09c,
    0x0a708809008e08f09d,
    0x0a709008f08708e09c,
    0x0a809008708e08f09d,
    0x0a709008708f08e09c,
    0x0a708809008e08f09c,
    0x08d0a20960a10990a808808709c,
    0x18508500002c00008f0840870a709509c08e0a2089,
    0x18508500002c0000890a809508708e08f09d,
    0x19209218808808200001e0000970820a80a00a509d09008a,
    0x08f0a209009b08d09e08b088,
    0x19a09a0000001850850000001860860a600007706c02c00009b0860aa09c08e09508c0a40a008a,
    0x18a08a00000018a08a00007a05c0000a10970880850930920870860a908d08c09c,
    0x38d18d09328708700028d08d19338718700005602e00019609618a08a1870871a20a218e08e00007900009709009108d08c0a809d09c089088,
    0x09109f0980870a709508d0a308408f,
    0x19309300000019409400006c0680000a808c0830a309108a0a70840950a508708f,
    0x0940a70a40a308808f,
    0x0a70a308709f09e08d,
    0x0a70a508909108708d0a208509f08c08f,
    0x0980890a709108509f08c08f,
    0x18a08a08800005600008d0a508909e09509208e0a7084,
    0x0880a80910840a008f08d,
    0x0870a80920850a009d08d,
    0x09909108d0870a70960830a208a08f,
    0x0a70890a809108d0a309608409d,
    0x0920a70a008709f09d08d,
    0x08d0890a609208508f08c,
    0x0a70890a509108508e08c,
    0x08d0890a609208508c08f,
    0x0a108708d09f09e09d,
    0x1900900890a30a20000060000a208409f09e08f08e,
    0x09b08909009f08c09d,
    0x08e09b08a09008c09d09f,
    0x0a108709f09c09e08d,
    0x09c09008708d09f09e,
    0x09008709f08c09d08d,
    0x08a09008d09f09e08c,
    0x08708d0910a009008c0a8083,
    0x08d0890870a70980a209008c0a008f084,
    0x09f08d08b08f0a008c0a109b08a,
    0x0a60880a90a309008d09108308c,
    0x0a60930a20880a509208308f08c,
    0x0a70940850a20890a408708f08c,
    0x0a90a60940840900870a308d08309208f0a0,
    0x0a60a20a40a008808f,
    0x0a708d0a30a008809d,
    0x0940a60930a30a008c09208308f,
    0x0a70870a30880a409108309d08c,
    0x0a80a408d0a308809d08c,
    0x0a708708a08d0a308908c08e,
    0x1940940a609200001b0000a20a108c0960a008d09f08f091084,
    0x0a208c0a408f08b08d,
    0x38d18d09328708700028d08d19338718700005202a0001870871a20a208318e08e19f09f18c08c0000790000970920910a808808909d09c08d08c,
    0x0a00830a309d09008b09e08d,
    0x09d08b08f08e09b09e08c08a090,
    0x08309e09d09009b08d,
    0x08d09008908f09d09b,
    0x08308d09008f09d09b,
    0x0a408909f08e08509c09b08f,
    0x09f09d09c08e08909b,
    0x09b08f09f09c08708d,
    0x0830a409d09e08e08f089090,
    0x19809800006b0000890a908309109008d0a008f,
    0x08309b0a009e09d08d,
    0x09d09008808d09b09e,
    0x0a208c08b09d09b090,
    0x0a208b09b08c09008f,
    0x19f09f0890a30a20000060000a208409b08c09008f,
    0x19f09f0990000570000a90a40920a108309408f08d0a0088,
    0x0a208b08a0880a009d0a1083090,
    0x09c09b0a208b08d08c0a008708f,
    0x09609a09009e09208e0a9082,
    0x08f09b0900a108709e,
    0x0a108a0a508e08709e09b090,
    0x0a80a008d09009e08b09d,
    0x09b09008f08a0a008b09f09d08d0a4092082,
    0x08909208e09908f09709008d0a6082,
    0x09e09c09b08f0a608908d09108c09f09008e082,
    0x19709709900004b0000a20890a50a109d09f09709b08d095082,
    0x08c0920a709c08a08d,
    0x09e08209f08f0900a609109b08d089,
    0x0a109108208c0a009c09e,
    0x0a809f09e08b08f08d,
    0x0a609009f08c08b09d08d,
    0x08209d09008d09b09e,
    0x0a109e09208e0a009d08d08f08c082,
    0x09009f08f08e08908c,
    0x0a209108209e09d08f09c08e090,
    0x08809009908f09208b0a908208e,
    0x08d0a308908f08c08e,
    0x08d0a909408208f08e08c,
    0x08209209508f0a909c09e08b08e,
    0x0a008f09008d08908c,
    0x19109100005b00008608209209b08f08e09c08d,
    0x0a909009108209f08f08e,
    0x1a10a100006c0000a908209409008f08d08c08e,
    0x09d09008808d09b09e,
    0x09f09d08e0890a009c,
    0x0960a60a708f08d09408209f,
    0x0a309208209e09d0a008d,
    0x09f0870830a908209e0980a408b08d08e08c,
    0x08208d0a509008909f08e,
    0x19309300003f00009409d09b09008e08f08d08209c,
    0x08f0a909b09508409c090,
    0x1880880a400002e00008d0840a208808c08f09009c08e,
    0x09008808d09d09b09c,
    0x08e09f09c08f08b08d,
    0x08c0930a60a808f09108209c,
    0x08e09f09c08b08f08d,
    0x08e09f09c08b08f08d,
    0x08b0aa0a408f09108409e,
    0x08e0a309c08f08b08d,
    0x0880a40a608e09408208f08d09c,
    0x09008c09c09b09e08b08d,
    0x09b08b08f09f09c08d,
    0x0a309508209e09d0a008d,
    0x0a308209c09109008e08f08d,
    0x08f08209b09e09d09c088090,
    0x08208f09f09b09d09c,
    0x0970960820940aa09f09b087,
    0x19e09e19009018908918808818608619609600005e0000a408808d09008e08c0aa095082,
    0x08209008d09b09d09c,
    0x0a00910820aa09508d09b08c,
    0x28a08a18838318300038a18a08828308300005001b00018e08e18608618508519609618908900005600008e0a408c0880a009208d0aa082,
    0x0a60920820a009e09d08d,
    0x08d0880a408c09108a0aa092083,
    0x08e08809b09d0a008d,
    0x08208f09f09b09d09c,
    0x09008808d09b09d09c] = some [] := by
  decide +kernel

-- p = 83, a1 = 3, a2 in [3, 16], 285 certified tuples
theorem c25 : mainCheck2 83 3 3 14
    [0x09b0a70a60a1095085,
    0x09c0a70a50a3096085,
    0x09409008f08e09c085,
    0x09509008e08f09d085,
    0x09008f08c09c095085,
    0x09008f08c09d096085,
    0x1a50a500000019e09e0000001830830a900007603f01f00009409b08f0a108a0950990a7091084,
    0x19309318608619209218c08c18408418808800006c0000910a109d09508f0990860a7085,
    0x09508f09c0a70930a6085,
    0x09f0850a609308d09c09508f084,
    0x09b0940a70930a6085,
    0x09508f09b0930a60a7085,
    0x09808b0a00860940850a70a6091084,
    0x0a809509c0930a60a7085,
    0x08f09f0940a60a7085,
    0x08c09008f09c095085,
    0x08c09008f09d096085,
    0x18e08e09a08c0000330000a109e08908509c0950a709308e084,
    0x08908509509208e08f09d,
    0x09c08f00000018808800000018608600006105c03600009c0840a10970a708d09509b090087,
    0x09b0990a20890a7090084095,
    0x09c08f00006100009009b0a108709d08d084096,
    0x0a709f09a0870a308c084095,
    0x0a709b08508409a0a108909008608c09d096,
    0x0a709f0850840990a308708d09c095,
    0x0a709c09a08909b0900a308c084096,
    0x1850850a708f00006100008708809209b0a308c084095,
    0x0a708809008708408d09b08c0850a309c096,
    0x09008f08708c09c097,
    0x09008708f08c09d097,
    0x1930931840841880881820821a60a619009000003c0000940900890a709309708509d08f0a5086,
    0x19309319009018908918408418808800003c0000840a70990a208708e09d095,
    0x09008608e08f09d096,
    0x19309318c08c1890891880881840840aa00003c00009e08f08409a0a108708e09d095,
    0x09008608e08f09d096,
    0x08b00018b00007304a00019209218c08c18908918408418808800003c00008f08a09c0a708608e09d095,
    0x09008708e08f09d096,
    0x09008f08608e09d095,
    0x09008608e08f09d096,
    0x0970a70930a509c08f085,
    0x09b08f0990840a208608d09c097,
    0x08f09f0890a609008509c097,
    0x09c08f00006100009b09308a0a709009d0a5095085,
    0x0850a708f00006100009b0890a109108408d09c097,
    0x08f09e0890a509008509d097,
    0x09d09c0990a109f08f085097,
    0x09008c08f09c095085,
    0x08f0860a209f09909009c085096,
    0x09008f08c09c095085,
    0x18808800007c00008c0890860a709d08f085096,
    0x08d09008508f09c095,
    0x08f09f0a50a3096085,
    0x09008f08c09c095085,
    0x09008608c08f09c096,
    0x09e08f09d0a60a3095085,
    0x09108f08c09d097085,
    0x09709b0a70a60a3085,
    0x09c0a60a70a3096085,
    0x09008d08f09c095085,
    0x08c0a109c0a7097085,
    0x09409b0930a50a7085,
    0x09008f08c09d096085,
    0x08509108d08f09c095,
    0x08f09008e09c095085,
    0x0a70a509b0a2095085,
    0x0a708909208e09c097,
    0x08f09e0a50a3097085,
    0x08f0a00990a2097085,
    0x09708d09508509108f09c,
    0x08708c09e0850a50a308f084096,
    0x09b0870850a50a709308c084095,
    0x08509108f08c09d097,
    0x09d08f0000610000a808708509008e09c,
    0x1850850a709309b08f00006100009a09b08a0a309009d08c084096,
    0x09408b09f09d0910a609508f084,
    0x09008608d08f09c095,
    0x08f08409d0a709c08d086097,
    0x09008f08608d09c095,
    0x08c08b0a709d09c09108f084097,
    0x09008f08608d09c095,
    0x09008e08608c08f09c097,
    0x08f09809f0940890960a6090084,
    0x09c08f0000610000870a808d09508509009d,
    0x0850a708f00006100008909208d09d096,
    0x08f08d08c08909009d096,
    0x08f09f0990870a108d084096,
    0x08f09008c09c095085,
    0x09108f08c09c097085,
    0x09c09b08d08c0a709a0a3095085,
    0x0a709108e09c097085,
    0x08c09b0a70a1095085,
    0x0a108f08409b09c08909308c09d097,
    0x08f09108708e09c095,
    0x0a70870a609308e08509c097,
    0x09b09a0a70870a108c084095,
    0x0a708909108c09c097,
    0x08f09f0930a6095085,
    0x09a08f09b08c09d0a3097085,
    0x08f09308c09c095085,
    0x09d09a08f08c09c0990a1097085,
    0x19d09d0a709b08f00006100008f08c09009c095085,
    0x0900a708708c09c097,
    0x09c08c0840a70890930a6085095,
    0x08d08809008f0a108c08509c097,
    0x08f09e0a50a3096085,
    0x09608a0a708d08509509009d,
    0x0a708708609b0a308d08509d095,
    0x0a70aa0a509009d085,
    0x1840840990870a708f00006100009208d09d095085,
    0x0a709308a0960970a509008509d,
    0x0a709109f0a5096085,
    0x09009e0950a70a5085,
    0x0a708909308c09d096,
    0x08f08909008c09d096,
    0x08d0840a709d08f085096,
    0x08f0a708708609108e09c,
    0x09c08708609508c0a709d0a3097085,
    0x0990a109609d09c08f085,
    0x09c09a08708c09b08f0840a3085096,
    0x0a708909708c08509609009d,
    0x0a708909108c09d096,
    0x1850850990870a708f0000610000aa08508609208e09c,
    0x0a708608909209108c08d09c096,
    0x09508f09f0930940a5085,
    0x08f09008c09d096085,
    0x08f08c0a90a309d085,
    0x08f08c09a09f0990a3096085,
    0x19c09c0a709b08f00006100008d08c0a909009d085,
    0x0a708709008f08508c09d096,
    0x08909009e09608f09d0a5097085,
    0x0a509008f0860a308c08509d096,
    0x08f09c08e09b0950a3085,
    0x08f09d08e09c0860990a1085096,
    0x09408d08709709608c09e08809509d090084,
    0x09909108d0880a609009e09709609c087,
    0x08f08d09f0960a6086085,
    0x08d09909209c095086,
    0x08f09a0a30a6095085,
    0x08d08c0a909109d085,
    0x09908d08c09209f095094085,
    0x19109109908f09d00003100008708509809008e09c,
    0x08d08609608e08508c09e09c094090084,
    0x09908d08c0870860aa08509009d,
    0x09908d08c08909e09509409109d085,
    0x08d08c0aa08708809009d,
    0x09908d08c09009f096097085,
    0x08d08708608c0a909009108509d,
    0x08d0990a109f096097086085,
    0x0a00970a709b09208b0a1095099087,
    0x09109008f09c08b097,
    0x08708c08f09009b097,
    0x09c0960a3088093099,
    0x0900890a108808e09109709b,
    0x0910880a108c08909b096,
    0x08c0910a308a08909d096,
    0x09008708d08c09e096,
    0x19309308e00007900009909009108d08c09a0a809609b088087,
    0x09c0a70a209609908b094093,
    0x08f08e09c0a7099086,
    0x09d0a108708609508f09a099,
    0x08f0a108608709a096099,
    0x08d0a308608909c096099,
    0x09c09908b0a60860950a3085,
    0x09809209908e09b093,
    0x0930a209209e08b097,
    0x09008609608d09809a099,
    0x0910880a10860990a809008709c,
    0x19009000000018908900000008d0a000007305e00700009508208e08a09b0850a509a0930920a4086,
    0x0a208d0990a10850a809308809d,
    0x08c0910a108808909609709c,
    0x09908d0860a109109008c08909609709d,
    0x09008608d09a096099,
    0x0990940a209d0a708f095085,
    0x0a209d09409909009c085096,
    0x0900890830a709d08f085096,
    0x0970900820940860990a2085096,
    0x09108f09d086097094,
    0x08508c0980920a009c08e,
    0x09809009e086096094,
    0x09e0980860a208c084094,
    0x0a009908b0a2098093086095094,
    0x08909809008c09d094,
    0x1980980a909209109000000700008a09109508c09709f087096094,
    0x09808a093096097094,
    0x093096097085095094,
    0x1860860a90a108b08900000600009c095097096094,
    0x09208f08c09c095094,
    0x093095087094096097,
    0x08b0aa09c0830930950910a00990a1085,
    0x09c0a60a109409309109a086,
    0x08c0a70990a008609309408d083098,
    0x0950830860940a208b093099,
    0x09309009e087099095,
    0x08d0a109009b089097,
    0x09f0930a1083096091089097098,
    0x09f0860a1098091083097096,
    0x09208509609308709e0a709908b,
    0x096094099097085095,
    0x08e0850970900a208f08a09b,
    0x08f09208e09b085095,
    0x0a608808609909709609c08e093095094,
    0x08609108e08d08c09d,
    0x0a409009608909a0a108a094,
    0x0a00880890930a209408d083098,
    0x0970940990a7089098,
    0x08a08d08c09009e096,
    0x08a09209609008d09e,
    0x08e09308909009f095,
    0x08f09308909009a095,
    0x08d09a099085095094,
    0x09308a08608f0a208b09d0a1098087,
    0x1960960a308600002600008a0990a209709609409d0980a1087,
    0x19f09f09100005700008908209509c09808c097094,
    0x09609508d09209c093,
    0x09908808708f0a908609209c094,
    0x09d0960a209408b093,
    0x09008d08a0940a009c08c0880a4083098,
    0x09309209b09e08b0a608e082,
    0x08509409209008e09e,
    0x0930980a20950a108a086,
    0x18b08b0a300003a00009e0980850a109908a0870a50a4094089,
    0x08c09708f09a086095,
    0x1a60a600007e00008e0880930980a208f08a09d,
    0x09708e09d0950a108a086,
    0x09208a08e09d095099,
    0x1a10a10a400000019a09a0aa00005603f00008e0850a20930960980940860a6082,
    0x09008e09b0a5089097,
    0x09b0880850960980a6094097082,
    0x08a09909208e09009e,
    0x18708700006c0000a209a09009909b08c096098,
    0x09c0a20a109709409109e086,
    0x0a20a809109e094086,
    0x09f09000004300008e0a209d094097089098,
    0x1820820aa0a000000700009e0960930860a209408d082098,
    0x0970a108509208f0960990a6082,
    0x19e09e0a800001f0000a309e0850a109709409609309508c082,
    0x096099085097095094,
    0x09609109f097085095094,
    0x09309009c099085095,
    0x09708e08d09f0a3089096,
    0x099093096095097089086094,
    0x093099089096095097094,
    0x0930a50a20a1085095,
    0x09c09609308b099095094,
    0x0930980a1096097094095085,
    0x082098095099097096094093,
    0x09c08a0990a609609409708d082,
    0x18f08f09f00006f00009909409509b09708e098088,
    0x0820a609509709609308b0a3085,
    0x08f0900aa09a089097,
    0x09a08c0a409609d0a1085092095093082,
    0x09308e09408d09a096089098097088,
    0x08c09c08a099095094,
    0x0a209808509709009209508c08e09309d,
    0x0a609809609c09408c0a0095093085,
    0x19209219009018f08f18c08c18308308d00007b00009c09509409709608e085089093,
    0x08300018300004e0240001a80a819309318f08f18e08e18d08d09000006f00009609a09509708f08608b094,
    0x08709709d09109c095093094086,
    0x08f0950860970a609d08b094,
    0x09708f09108509a093095,
    0x08f09c0a4086095094,
    0x08608f09a093095094,
    0x09109c093086095094,
    0x08e09c095094093086,
    0x08609108e08d08c09d,
    0x0a00960a109308a0a50a208608d094082095,
    0x1a20a218208209009f00005700008e09309109c097098094086,
    0x08609109208d08c09d,
    0x09a0a60960930a20920850950a108d082,
    0x08e08d08c09e096098,
    0x0970990a4096088098,
    0x08c09e0990a7088098,
    0x08e09b097096088098,
    0x09f09909508d083097096098,
    0x0900a709c089096095094097,
    0x09a094099097095085,
    0x09c0a5099094085095,
    0x08908e09a098096094,
    0x0860a108900001200009f08d0900990a109a09809609408a,
    0x0a108709408d08909e097096,
    0x0950890a409008a09a094,
    0x0a70a10890000420000a409508508c09209a094,
    0x09a099098097089096,
    0x0a10a00960890930860a209408d082095,
    0x19109118f08f18d08d09b00005700009f09308b0a109409609d09508d08a] = some [] := by
  decide +kernel

-- p = 83, a1 = 3, a2 in [17, 41], 21 certified tuples
theorem c26 : mainCheck2 83 3 17 25
    [0x08a0880850870a509209908e09309b,
    0x09809009209f08e09c093095087085,
    0x09d0870a209808d082095093,
    0x0960850a209809109308c08a09b,
    0x0900960a709d08a093,
    0x08a08e08d09b095093,
    0x0980a60a709508a093,
    0x1870870a600003e0000a309808e09609008d09d093,
    0x18d08d18c08c19d09d18508519409419309300007d00009408c08e08f08809c09e091086097095082,
    0x0a60a109f0930a208908209c08e0a409409508b,
    0x08709108e08c09c098,
    0x0a008d08a08e0890990a70850a2082095,
    0x1880880a400002e00009a09908c0840a609508709b09708e,
    0x18808800000009108f00000019009000005604303f00009a0a308d09f0860a408f099096094082,
    0x08608f08c09c09a093091082,
    0x09108f00004300008d0aa0930a109409a086,
    0x09e09a08e0a60a309c091086,
    0x08d09c08f00004300009608c0a508f09809e097091084,
    0x0a90a209c09308d09409a086,
    0x2990991a538d18d0003991990a528d08d00007d04100018d08d19009008519b09b19709719609600003d00008e08c08f09109c09a099097098096086,
    0x08d0a00000070000a108a08e0860930a5082095] = some [] := by
  decide +kernel

-- p = 83, a1 in [4, 4], 269 certified tuples
theorem c27 : mainCheck 83 4 1
    [0x0940a70860a309908409108f,
    0x1a60a60000001a60a600006a0660000920910890a509f08409508f,
    0x08f09f0a10860a8099091084,
    0x08c0a70a108908409109508f,
    0x0950990a308f0a7084,
    0x1a60a60000760000910a30880990920a708409508f,
    0x09408c09f0990a308509508f,
    0x09208d0a80a708f084,
    0x09e09308d0a80a7084,
    0x0a80a008d0850950a308409d,
    0x0940990a30a709d084,
    0x08c0a80a70a309d084,
    0x0940a70990a308f084,
    0x09f09d09208608c08709e0a809a091084,
    0x19309308800005600009409108b0930a00a508409708f,
    0x1a60a61930930880000001a60a619309308800005603600009f0910840a109908609508f,
    0x0a50a109f08909e09508309908f09108d0a8086,
    0x28908900038918900004e03900018c08c18608618a08a1840840880000760000920910890a509f08509508f,
    0x0a30a009a08509109508f,
    0x19309308800003600009f09209108d08a08f09d09608e0a7085,
    0x1a60a60880000360000910a109909f08509508f,
    0x09f0930890a508509109608f,
    0x19309308800000019709708900007602c00009b0910a508f08b09509208e0a7084,
    0x0a109f09a08409109608f,
    0x0a109f09908409109508f,
    0x1a60a60880000360000a008309109e0a209a09208e0860a8084,
    0x0a20a009908409109508f,
    0x1930930880000760000910a109909f08409609d,
    0x08708f0860a109f0a809a091084,
    0x0a10a009908509109608f,
    0x19309308800003600009209108a0a50a008509509d,
    0x0a209f09c0860a8099091085,
    0x19309300007600009f09109a0990860a108509508f,
    0x1a60a60880000760000920910890a708c08609609d,
    0x09209108a09c08d0a709508e086,
    0x19309300003600009f0910850840a209a08609608f,
    0x0a00870a109908409109509d,
    0x09f0920890a508409109609d,
    0x1a70a718b08b1860861880880000760000920910890a509f08409508f,
    0x09f0920890a508409109609d,
    0x19309300003600009f09108609a0a208409509d,
    0x0a109f09908409109608f,
    0x09f09a0990a108908409109509d,
    0x1930930000760000920910890a708c08609609d,
    0x0a709208c08a09109508f,
    0x1a60a60000360000910840850a109f09909609d,
    0x09f09509408f09a091085,
    0x09f08c09709d091085,
    0x09108709f08d09508f,
    0x09f08809208d09709c,
    0x0960a709a09108f084,
    0x09f08d09609c091084,
    0x09f09509c09a091084,
    0x09f09709c086099091,
    0x09509d0a7099091084,
    0x09f08d08c09c09708f091084,
    0x0a008d08b09509108f,
    0x09f08c09709c091085,
    0x09309e08c0a80a7085,
    0x09f08c09709c091084,
    0x09f09308c09509c084,
    0x09109f08708c09709c,
    0x09f08c09c09608f091085,
    0x09f0a508908409609c091,
    0x09c09208c0a80a7085,
    0x0940a70a609d091084,
    0x09f08c09609d091084,
    0x08c09c09508b0a80850a708408e091,
    0x09f09708c0960a309d084,
    0x09108409f08c09609d,
    0x09508e08609a099092,
    0x09a09909509208e086,
    0x09608e08609a099092,
    0x09609a09909208e086,
    0x09508e08609a099092,
    0x09508708e09a099092,
    0x09a09508e099092086,
    0x09a09508708e099092,
    0x09708d09608c09409d092084,
    0x09508d08e08c094085084092,
    0x09508e08f08509d091,
    0x09e08c09d089097091,
    0x0a80870850a708409a09108f,
    0x09309508e08f09d085,
    0x09c08d08b09509108f,
    0x08c09109c09508f084,
    0x09c08d09709108f084,
    0x08409c08d09509108f,
    0x09c08d08b09509108f,
    0x09b09408e09508f09608d09d09a092087084,
    0x08d0880a90a009608709a091,
    0x1980981890891830831a90a900007700009509009a09208e08c08408709d,
    0x09b08d08808c095091,
    0x08609608d09508f09d09b092084,
    0x09c08709b09108c096,
    0x1830830a900000018e08e09700005803b0000a808d09508c09108f09b09009d084,
    0x08e09c08708d08c096,
    0x09809a08709909209d,
    0x0a30a60a508608f08e,
    0x09008709e09508f08e,
    0x09809a09b09208409d,
    0x09d09108e09c0a5086085,
    0x0980a309d09c08e085,
    0x08d08909409108f08e,
    0x0a409f09808409009e09609d,
    0x08e09e08608509f0a809d084,
    0x08d0910a009008c0a8084,
    0x0940a40a70a308f084,
    0x0a009309208b0a509b097090084,
    0x0920a008f09608509b099091,
    0x08c0910a308a08909609d,
    0x0980850950840a708e09308c083092,
    0x09408508b0a70880a408309208f,
    0x0940930a608609208f,
    0x08508c09409109208e,
    0x09b09a099091092086,
    0x0a009508709d09a099,
    0x09408409109a099092,
    0x09408f0920a6093085,
    0x09409a09308f091084,
    0x08d09508808f093091,
    0x08809d098092093091,
    0x18908900003c00009508b0920a3091084093099,
    0x09209a09509b084090,
    0x09b08c089096091090,
    0x09508808e09109008f,
    0x0a908b00000400009c09208c09309508e08f090,
    0x09309208e09b084090,
    0x08d08f09b095084090,
    0x09909108709209609c09008e08f,
    0x0a309d09008409308f08a0a0099095,
    0x08309908f09009b091,
    0x09a0890950a308f08509d,
    0x09508808f09208e090,
    0x09a09d09b08b096090,
    0x0910a308e09b090085,
    0x09a09608f084091090,
    0x09509309208e08409b,
    0x09108f09209c087099,
    0x0830a409109208e08f085090,
    0x08c09608f091084090,
    0x0aa08809d0930a808e08d083092,
    0x09708f08e08d08309d092090,
    0x09309609b092084090,
    0x09a0a4095091087092,
    0x08809a08d095091092,
    0x08e08c09709c08709a,
    0x09209e08709b096091,
    0x09209a08709b08c096,
    0x08c09508608f093091,
    0x08f09d08c0950920a3093088091,
    0x09009a08e086093091,
    0x0930910a308709a09b,
    0x08909509109a09b090,
    0x09109a08709b096092,
    0x08a08909808d09609d091092,
    0x09b08709708d096093088091092,
    0x18908900005400009d09b08709f09e0a8091088,
    0x09309208409d09b090,
    0x09408509209309008f,
    0x0a308409b09309008f,
    0x0940920860a409009c08708f,
    0x08f09e09b095085092,
    0x1840840a908b00000400008808509009b0a509108408f,
    0x08d09409c08e08609a,
    0x08e08509209d094093,
    0x09208909b0a309908f0860a6082,
    0x09308209009a08e09908f086,
    0x18b08b00003c00009e0920870a508e08409b090,
    0x08f08708d09b094090,
    0x09109a08709909209d,
    0x09c09009908f08e092082,
    0x09308509109208f08e,
    0x08609009909508f08e,
    0x09408509109208f08e,
    0x09308509109208f08e,
    0x09409d08409208e093090,
    0x0a609c09f08309908f08e,
    0x09009908709208f08e,
    0x09609d099092084090,
    0x08f0a009508709208e,
    0x08609409008f09908e,
    0x08609009a09909508e,
    0x09e08809908e0870950a408608f,
    0x08609509009908f08e,
    0x0a408a09c09909609209a09008f08e,
    0x09409109009209908f08e087086,
    0x09409009108709a08f08e,
    0x09009908709208f08e,
    0x08c09d094092084090,
    0x09209508e093084090,
    0x08d08409209009409108609a099,
    0x09309009d099087092,
    0x09009a08a09909508e,
    0x08d0a000000700008a08b09a0990a4082092,
    0x09008809908f08e087095092,
    0x09009908709208f08e,
    0x08708d09009a099095,
    0x09209308509008f08e,
    0x08508209f09c09009509a099,
    0x09f09009b09108f09308e0860a6082,
    0x1850850870a708800000a00009408209009909208f,
    0x0880a70a100000a0000a908c08209909208f,
    0x0940840a908c09308e09208f091082,
    0x1820820a60a40a70a10000220000940a109508809308e09208f08209b,
    0x09009a09308f091086,
    0x09308209b08e09009a08f086091,
    0x08209b0a509009a08f086091,
    0x08709008d09709b091,
    0x09109308409209d09b,
    0x09c08e09208f0900990a6082,
    0x08f09209009908e085,
    0x08208e08f092090099,
    0x08f09009309108e085,
    0x08f08908c096090093,
    0x0a308f0a008209909108e,
    0x09308e08f0920a3085,
    0x08f0a309c09308e085,
    0x0850a009a09c096099,
    0x0a009709b08c09608f092,
    0x08608f09009f099096,
    0x09908d08b0a608509509208e,
    0x09b0840990930a908e08809d,
    0x09408f08509a09208e,
    0x09009308509108f08e,
    0x0820a308609a09009309909108e,
    0x08f08b09e0980960840a3091,
    0x09808c09a08a09709b099,
    0x08d0960a408409d090,
    0x0a709108e08f099084090092,
    0x19f09f09400006b00008509e09509c09308e0a709b088,
    0x09009c08708d099097,
    0x0aa0850990a409a08d082092,
    0x09509109308e08709b,
    0x09209a09c09009808e093085,
    0x19309309d00003d0000940a609109b09008e08409c,
    0x08e09008b09e095099,
    0x08709009c09709208e,
    0x09a08c09308e09b097,
    0x08c0960a608709b092,
    0x0910820a708f09008409208e,
    0x0870a709508809309108f092,
    0x08d09509309108f086,
    0x08f09f09809c08709a,
    0x08f09d0900a408609a,
    0x0950900a60a408409a,
    0x08808e08f09a08d096,
    0x09308d09908e08f08709f096,
    0x19609618908918608608400006a0000a309e0920aa08d0930910860a5082,
    0x0830aa0a000000700009e08609c08b0aa0920a709a08d082,
    0x09009a09308608f091,
    0x09008d09508f093091,
    0x08808f0a008d095091,
    0x0aa09c08708209e08e08f09309109508c,
    0x09008d09d09709108e,
    0x08c09709b0a708709a,
    0x09b0840a708808c09108d095,
    0x09009a09309108e086,
    0x08809d09809209108e,
    0x09b08208809d08c0aa08e084090,
    0x08e09b08d08b08f0a6082099,
    0x09b09109309009909f096,
    0x0910930a209f08b096,
    0x19e09e19609618808818408419d09d18608600005e0000a409b09908509a08d0920aa082,
    0x1890890000540000910a808d08609b09d09c,
    0x38318328a08a18800028308338a18a08800004e01900018508518908908419609619309318608600005600008e08c0850a009208d0aa0860a7082,
    0x0920a009e09a0aa08d083,
    0x09f0850aa09d08a0a4083092,
    0x08e08d0830820aa08c0a4088092] = some [] := by
  decide +kernel

-- p = 83, a1 in [5, 5], 322 certified tuples
theorem c28 : mainCheck 83 5 1
    [0x0910940a508509508f,
    0x09009f08c08409d08d,
    0x08f0910840a608c09f094099083,
    0x0980a70a208509508f,
    0x0950940990a208908308f,
    0x0a508f08909108509c09f08c0a8083,
    0x0a70a308808309609e08d,
    0x09809308508a09109608f0a7084,
    0x09109608f09408d084,
    0x08f08609f09409208d,
    0x09109509e09408d084,
    0x09109508f0a70a8084,
    0x09e0a809409208d084,
    0x0910950a50850890970a808308f,
    0x0a70860a209908309508f,
    0x0a80890a508509109608f,
    0x09808c09409e09109909708908f0a8083,
    0x0940990a208509508f,
    0x0940a60a308509508f,
    0x19709708700007600009108c08f0a608509609e0a7099083,
    0x0940990a208509508f,
    0x0940a50a208509608f,
    0x09f09c0a509208c08f0950850a7084,
    0x0940a50890830a308509608f,
    0x0a70860830990a308509508f,
    0x09a0910830850a60a009c08c094084,
    0x0940860830990a208509508f,
    0x0980a209609d09408d084,
    0x08f09809109f08c0850a8084,
    0x0940990a308509608f,
    0x0980a008d0a208509509d0a8083,
    0x09d08d08408c0a209c09f094099083,
    0x0a70a50a208509508f,
    0x0980910a309408d09608909d0a7083,
    0x19a09a19009018e08e0aa08200001f00008d08408c0a309c09f094099083,
    0x0940a60850890a208309608f,
    0x09508408d0a209d094099083,
    0x0a70920a50890a009c08c083,
    0x0940930a508509508f,
    0x0940a50a309c08f08509f08c083,
    0x09809509d08d0a208409c09408c083,
    0x0a70990a208509608f,
    0x0910850a608e09509d08d094084,
    0x0980910a308d0860840a70850a009f09c08c,
    0x09408d0840890920a508509508f,
    0x1980980a400002c00008408e0a209408509d0a709209909608f,
    0x0960a708809e09308d,
    0x08f0a80a708a09308d,
    0x0a309e09509308e0a80a708a083,
    0x0a708609909709108409508f,
    0x09409809109f08c0850a7084,
    0x0a00a809308d08509509d,
    0x0a709808909109609d,
    0x09409809108509609d,
    0x0a709809108509608f,
    0x09109609408f08d084,
    0x09208609608f09408d,
    0x09109509d0a80a7084,
    0x08f0a008a09209408d,
    0x09109509d09408d084,
    0x0940930a609508f084,
    0x09509d09409308d084,
    0x08f09f09408a09208d,
    0x09308608309509d09408d,
    0x0980a209509d0a808a083,
    0x08509509d09409208d,
    0x09e09109509208e0a80a708a083,
    0x0980910950a709d084,
    0x0950990a409d0940a808f084,
    0x0a808d09408c0a309d084,
    0x09e08c09108609909508f0a8083,
    0x0920a709608508f08d0a809108a,
    0x08d08409709609508f,
    0x08c08409709609508f,
    0x08f09308c09f0980a8091085,
    0x08c08509709609508f,
    0x08c08409709609509d,
    0x08c08409709609509d,
    0x08c08409709609508f,
    0x09609e09409108608d,
    0x09209408f09808d09108c0a0085,
    0x08309609409509d08d,
    0x0a508f08908509d09a09208c,
    0x09b08408d09a09108c,
    0x08409508e09409208d,
    0x09a09908609509208f,
    0x09a08609608f099092,
    0x0910a709408d08a09808609209508e,
    0x09808a0a809208609608e,
    0x08c08e08d09808a092,
    0x09409c0850a0099092,
    0x09a0990a308f08608c,
    0x09108509608c09d093099083094,
    0x0910a609d09408608c,
    0x09809d09409208508c,
    0x09909508909d094092,
    0x09408708609c0a0099092,
    0x0980a409e09408608c,
    0x09909809409208608c,
    0x08409508e08d098092,
    0x08c09d09809208d084,
    0x08e0980930a808a08308d,
    0x08409809509208e08d,
    0x09509e0a808a08308d09f,
    0x08509f09609209508f,
    0x08a09a09608f099092,
    0x1930930820a309000000700009208f0a808c08509f,
    0x09a09609209508f086,
    0x08c08509709209508f,
    0x08d08408c09709508f,
    0x09809508c08e0a009f09409208a,
    0x08e08c08d09408509f,
    0x09f08c09708709209508f,
    0x08c08d08509f09508f,
    0x0940a409d08c08509f,
    0x08408f09409508d09d08c08509f,
    0x09408c09f08709609d,
    0x08308d08c09f09508e,
    0x09408c09f08709608e,
    0x18308308800003c00008709d08d0860a809209808c,
    0x08509e09509b0a708c098092086,
    0x09408c0850a009608f,
    0x09508409708c09d08709009f08d,
    0x09e09508c08e08309f08d,
    0x09109709509c094085,
    0x08609d09809109408c,
    0x08f09a09809108c085,
    0x0950870a009609d08c,
    0x09308e0a009f08508c,
    0x0a009c0a609109709408f08d084,
    0x09e09f09908a09108c,
    0x09508e09409208c084,
    0x08a09508e09409208c,
    0x08309609509c09408c,
    0x08309609509d08d08c,
    0x09509208e08d08c084,
    0x09a09509208e08c09f08d084,
    0x0840950a009709609d,
    0x09109509c09408508c,
    0x08309509409609e08c,
    0x0aa09509e08a09308d08c,
    0x08509509208e08d08c,
    0x08409809209508e08d,
    0x09208c09509c0a009f,
    0x08f09d09b089090096,
    0x09008e08508f09d096,
    0x09109608f09408d084,
    0x09009509e09408d084,
    0x09409a0900960a8089083,
    0x08f0a208209809f0a8096090089,
    0x08409d09b099090096,
    0x18908900003c00008b0a709609c08409e08d,
    0x08409d09b098090096,
    0x08f09409d08a09308d,
    0x09d09908f0960a80940a4084,
    0x09c0930940a5085096097083,
    0x0840940a208209f092099090096,
    0x0940a008209308c0a708a096,
    0x09f09b098096089091,
    0x09109e09608709408d,
    0x0830a808c08509f09109808f09408d,
    0x0a708309208409d09f09b09609108d,
    0x09109e09d08709408d,
    0x18808818508518408418708700003e0000a608409609409908f091097,
    0x09008d0a809b09208c08409d,
    0x0a009708a08408c0a209008509b09509408d,
    0x09408c09608a091097,
    0x08b0970920a009d08d,
    0x09b08c096089091097,
    0x08a09009508f097096,
    0x08f09f0a5084097096,
    0x08e09609708f085095,
    0x08c08f09509708409c,
    0x08c0970a008f08e095084,
    0x08d0a60950a9089092,
    0x09d09a09e09008d08908308c,
    0x08309a08f09d08d08909008c,
    0x09508e08f09408408d,
    0x08c0a80a209408408d,
    0x09c09e08709b09108c,
    0x09c0a5091086097094,
    0x09009e09d086097094,
    0x08c09809208409d08d,
    0x0960860a609e09d08e08f08c083,
    0x08409e09709208f08e,
    0x0980900a009e08408e,
    0x09609809209e08408e,
    0x08f09908409e09208e,
    0x09508e0a9099089092,
    0x08e08609e09508d08f099092,
    0x08409209e09608f08e,
    0x09808a09008c09e094,
    0x09909809a090086096,
    0x09d09e08a09409008c,
    0x09809c0aa0a408408e,
    0x08c0990980a208408e,
    0x09d08409c09208e08c,
    0x09808e08609909708d08f09008c,
    0x0920860a009d09408d,
    0x19009000004f0000a908a08309a09d09108c08e094,
    0x0970a108409609408d,
    0x09509709b09409008d,
    0x09509e09008709f08d,
    0x09008d09508508f094,
    0x09608408d09509108c,
    0x08709509208e09408c,
    0x08d08809208e09408c,
    0x08608d09509409108c,
    0x08609509409008d08c,
    0x09409509108408d08c,
    0x09509a09609008408d,
    0x09809509208f08e09608c08d09d,
    0x08608d09509409108c,
    0x08609509409008d08c,
    0x09409508809108d08c,
    0x08a09b09009f09608c,
    0x09508709b09609108c,
    0x09208c0980840900a809d087,
    0x0900a808c08409d094,
    0x09208608c09d0890940a6082,
    0x08c09709a09208f086,
    0x0a208608d09408208c09f096,
    0x08608c09f099092096,
    0x08d09208c0a0096086,
    0x09208409509e08c0960870a808209f,
    0x0990950a809e09b0890a2082,
    0x08508d09f099092096,
    0x08708c09f099092096,
    0x08c09208409d09409f,
    0x08d0990a209f08f086,
    0x09209808d09008a08309e096,
    0x09709a08f0a90a208a082,
    0x08c08508f08d09409f,
    0x0840a508f08d08a0980a208209e,
    0x08c0840a009609208e09e,
    0x0a808d08708409408c09f096,
    0x09208d08409f09e096,
    0x09308c0a708f08e08709e,
    0x0920960a808708d09f,
    0x0a109808d09008b08309e09d,
    0x0920840a508e08709e09409f,
    0x09908d0980a908b09209d,
    0x08e09709008709f08d,
    0x09f08e08508c09609e0940860a6082,
    0x09609f091086097094,
    0x09609f097091094086,
    0x09609f097091094086,
    0x18e08e00003d00009908d09709508c08909009f,
    0x09d08e08d0a508909009f,
    0x08d09708e094091086,
    0x09808b09208c09d094,
    0x09f08509708e094091,
    0x09508a09009e097094,
    0x08508308e09e0a608b09009608d,
    0x09009509708709f08d,
    0x09708d0a209908209609f,
    0x09708d09908e09f091,
    0x0900870a009f08c09d,
    0x09408e09809709f09208d09d084,
    0x0910a009c09409e086,
    0x09209c09e08709f08d,
    0x0920a709f08c08409d,
    0x08e09e09b09708a091,
    0x08e09e0a6090084096094,
    0x0900960a608409509709f08d,
    0x08c09809208409d08d,
    0x0990aa09708909009f,
    0x09809208a09c09709108c087096094,
    0x09709808b09209d08d,
    0x09008408208e09709f094,
    0x0940aa09008b08709209f08d09d08c,
    0x09008a0840a808308c09d08d,
    0x09209e08e09708709f08d,
    0x0920840a208e09b08309709f,
    0x0900a608c08409d08d,
    0x09809208c08409d08d,
    0x08e0a508909009f094,
    0x08d09809208c08409d,
    0x09809208c08409d08d,
    0x08e09709008709f08d,
    0x08c09f09208409d094,
    0x0a808b08409208c09d08d,
    0x09808b09e09609209d08e08c08d,
    0x1980980920910900000430000820870a009709f09d,
    0x19109118808818608618508508408700005600009308708908e0a009708509408c0a6082,
    0x09009f08e08509508c,
    0x08909009e09509408c,
    0x08209f0a008e08f08c,
    0x09e08b09109509408c,
    0x08208c09708f095094,
    0x08d08f08509509708e,
    0x1a30a30a70a50a108a0000060000a309a08208e08f08c,
    0x08f08c0a708a09008d,
    0x09c09509408209f08f08e,
    0x18c08c00007900009e09609709509409008d087084,
    0x09508a09008c09408d,
    0x0960a108a08209508f097,
    0x08a09008e09409608c,
    0x0a308a0000120000a109d08209809109408c096,
    0x08808e09809309008d09608c,
    0x08d08309c0820a60a309909f09108a,
    0x0a308a00002200009009509409e08c,
    0x08a09008e08f097096,
    0x08a08209009508e08f09409608c,
    0x0980940930a008a09009608c,
    0x08e0a009c094085095,
    0x09a08f08c09409208d,
    0x08209d0a009509408d,
    0x0a609f08e08d09408409c,
    0x08c09108e09d09c0890920a5084,
    0x0a20890820a109808c09709508e08d08f084,
    0x0890880860a109809108d08f0a508e084,
    0x08208e08d0a109809508c09d084,
    0x1850850a300002c00009408d08508e08209b09509e0980a2084,
    0x08d08a09f09c09709009e08e09408c,
    0x08c0820a708f09508409708e,
    0x09108c09e094095084,
    0x08b08709009b09109f09e08c,
    0x0940a308a08309f096097,
    0x08c09909009e09709108a08f09f,
    0x087099098096097091,
    0x0960a70a908a09108c] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c1 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 7 with hd | hd
      · exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c9 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 8 with hd | hd
      · exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c12 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c13 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c14 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 9 with hd | hd
      · exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c18 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c25 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c26 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact LR8.leaf LR8.c27 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c28 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH1

namespace ChildH2
/-!
# Eight lonely runners: the prime sieve on 83 (a1 6..41), 127 (a1 1..4)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 83, a1 = 6, a2 in [6, 24], 366 certified tuples
theorem c0 : mainCheck2 83 6 6 19
    [0x08f0920850a008c091,
    0x08f09a08c093091084,
    0x08c09508f0a808308b091,
    0x0a40950a30a90a8083,
    0x09308d0a30a90a8083,
    0x19409400005600008d08708509b0a009108c0a8083,
    0x09408d0a30a90a8084,
    0x09308d0a30a90a8083,
    0x0940920a40a90a8083,
    0x0a00930a40a90a8083,
    0x09308d0a30a90a8083,
    0x0930920a309e08d083,
    0x0850a109109609e08a0980a7083,
    0x0950a208809e09308d,
    0x09009f0a80990a7083,
    0x09209609e09308d083,
    0x0940920a309e08d083,
    0x09609508f0920a40a909308d083,
    0x0910a309608809e08d,
    0x0930a60950a308f083,
    0x0980a90850a709509209908f083,
    0x0930a50830850a309608908f,
    0x09d08d0890920930980a808f083,
    0x0930a50950a208f083,
    0x0940a608f0a209309008c083,
    0x09809308d0850890960a208308f,
    0x1980980a400002600009909108408808c09c0a00980a8083,
    0x09208409409309808f,
    0x09408d0a20a808f084,
    0x0a208f094083093098,
    0x0a109d093094098084,
    0x08d09109708f0a8084,
    0x08f094092093098083,
    0x09d092093094098083,
    0x09408f092093099083,
    0x08e08b0a10910840a709308d083,
    0x09108509608f09d093098,
    0x0950a208809e093099,
    0x0940a208809e09308d,
    0x0a00830a809409108b09308d,
    0x08d09e09508808f0a8093098083,
    0x0940a208809e09308d,
    0x0940a808f09108b09308d,
    0x0940a208809e093099,
    0x08f09409209308d083,
    0x0940920a309e098083,
    0x08f0860940a809b08b0a708a08d,
    0x09308809909109509d,
    0x09b08f08b0880a809208d094098083,
    0x0a309109b0980a809f099084083,
    0x0970a608f09409a09509b08a085,
    0x09f08e0a609309a09208d091083,
    0x0900830920a008c091,
    0x09208f0a008c0a108b083,
    0x09509d092093098083,
    0x0990950a90a80a108a083,
    0x0a109e08309509408f0a0099,
    0x08c0a10840950a709b09108a,
    0x0910a109508709e099,
    0x09208f0a80990a108b083,
    0x09709508f0a80a108b083,
    0x09209709608709e099,
    0x08409208c09709609d,
    0x08309f09608c08f0a808a091,
    0x08f0a808308a09f09108d,
    0x09608709e09f08d091,
    0x0a909509708409c09408d091,
    0x09b08f08808b08d09f0a8083098091,
    0x09b08f0870850a00910a1083099,
    0x0900930980910a1083,
    0x08508f0a00a109108c095083,
    0x09208f0850a008c091,
    0x09d0840970a908b0a708a0a108508d,
    0x09109e08409208d0930a7098083,
    0x09709509309e08b0a6091084,
    0x08f0930840a1091085098,
    0x0a008409709309f09609c098,
    0x09008f09209609b0990a108b083,
    0x0900a109209308d083,
    0x09009209308d0a1083,
    0x0a70930840a109108308d,
    0x09b0920a708508409609109008d,
    0x08f0940a80a708b08a08d,
    0x0850a709408e09209909509b084,
    0x09f09708909609c08d,
    0x1a20a20a90000540000a808d08408f0950830a00990a1085,
    0x1970970a30a20a908700000400009508f09308409109f08d,
    0x0950930a509d08909b091,
    0x0970a30890a909d0a708c085091,
    0x09508f0850a008c091,
    0x19f09f08600006e00009808f0910920a00990a709509b085,
    0x08c0a209708f091084,
    0x0970960a708f08b091,
    0x08608d09509709c091,
    0x09509c09309108d084,
    0x0950920850aa08308f0a009808d08b091,
    0x09609d09209308b09108d,
    0x09509d09309a09408d083,
    0x0930870a709e08b08d091,
    0x0a709708909609c08d,
    0x09308f09508a09b08c091,
    0x09008309209308c091,
    0x09009209a09809108c0a008a,
    0x1a20a218e08e18d08d18208219e09e18f08f00006f00009608f08e0910920a4090085083,
    0x08509508f0a0099091,
    0x0a009a0840920940a608a09009508f,
    0x0920850aa09609009809408d08b,
    0x08d0a309708909609d,
    0x09b0830950aa0850a008c091,
    0x09008309209308c091,
    0x08709f09609709c098,
    0x09208f0850a008c091,
    0x09009208d0980910a808b083,
    0x09f09c0a808308b099091,
    0x09208f0a808c0a108b083,
    0x09508b0aa08a0a008c0a1083,
    0x08f09208a0a0099091,
    0x09809308d0a20aa0a80a609108b083,
    0x0930950aa08308b08c091,
    0x0900830920a008c091,
    0x0930840990a109108f09b095083,
    0x0920960aa08308b08c091,
    0x1880881870871840840a408e00001f00009308e0a70950aa08c09108b083,
    0x09508f0850a0099091,
    0x09009208d0980850a008c091,
    0x09209c09609109408d09809b08a,
    0x0860830920a809008b08c091,
    0x09509a08508409c0a108a0a0099091,
    0x09009109209308d083,
    0x09009208c09309108d083,
    0x0920960910a108809d08d,
    0x09d09208e0880990910840a109709f09809b083,
    0x0900910920930a6083,
    0x08c0a20a108f0a3091090084,
    0x0900a00930a409f09a09b084083,
    0x08d08f0a609208c083,
    0x0a609608d0a30a9083,
    0x08309409809b08509309108c,
    0x0910a108409808f094,
    0x08c08e09408d092083,
    0x09409008d09108c083,
    0x08d09a0a008f094083,
    0x08e09408d09208c083,
    0x08d09a0a009108c0a9083,
    0x09509108c08308e093092,
    0x0a60a509509208f083,
    0x0a70830860a208a0930a008c09808f,
    0x08d0a90a60850a0092,
    0x0a60a308408809308f08c,
    0x09709108c09d094093083,
    0x09209409009308c083,
    0x08f09409309208c083,
    0x08c09d084094093092,
    0x09508e092094084093,
    0x08f08c09408d092083,
    0x09308e09409208c083,
    0x09a0a209609308a09808e,
    0x09a09708a09309209109508e,
    0x0960a40830a809208a09908f,
    0x0a90a80a708a099092,
    0x09808309a09509d099,
    0x08f0a30920a90a7093083,
    0x0920a009008c0a7093083,
    0x09508209708e0a7091084093,
    0x0910a00a209d08a093,
    0x0a709509108e08c084093,
    0x09a09909109508809d,
    0x09409a09508f08e08a093,
    0x09a0a009409208d083,
    0x09a09108409208d08c,
    0x09108c09809208e084,
    0x0a20910a109309408f08d084,
    0x08d08809109708f093,
    0x09a0a009409208d083,
    0x09b09a09109208d08c,
    0x08509508e09308c09f,
    0x08e09409a08308c092,
    0x09c0a009f09a091084,
    0x0a609209f08409a08d,
    0x08708e09809309a091,
    0x09709509a08c0920a608f08a,
    0x09508808e09308c092,
    0x18608608500005600009609209c0900a408708f08c0980a1083,
    0x18608608500001600009508c0a208708f0990860980a1083,
    0x0a908f0840a109108509a09f09909008c,
    0x18408400003a0000840a409508309609e09a,
    0x0a108408309709609e09a,
    0x0a3097087090098094,
    0x09008c0a009809a08d084,
    0x08609009809109408c,
    0x09908e09a08d0920930840a0,
    0x09c09808c09408d09a,
    0x0a509c08b09909208d0a008c091084098,
    0x09c09a0a008c09308d08f091084,
    0x08f09308d09a094084,
    0x09408c0970a9098084,
    0x09509c0920a0094084,
    0x09508e08d09208c084,
    0x08f08d09a09408b093,
    0x09208b08c097090098,
    0x09309f0a009809208c0a9084,
    0x08d08c0a30a90a6083,
    0x09b0910a10a808d098086,
    0x09309808608a09509d0a109a083,
    0x18b08b00003a00009e09609d0a109308309409f,
    0x09b0a809408d098086,
    0x09a09e08e09308309508f0a0099,
    0x09108609a09e09509408f0a0099,
    0x0930910950a109d09a083,
    0x0950a20960a408308b08e,
    0x09708309508c09109208608e,
    0x08209409a08d08c098,
    0x09409a0880a209809308a09d,
    0x09409608e08a09309f,
    0x0940860870a208509f09309109d08a,
    0x09508f08709608c0a708e08a,
    0x09409309f08709608e,
    0x1960960970000370000a209608a08709108f08c0a8092086,
    0x08c0920940a008509f093091,
    0x09808f0990a809a086,
    0x09f08f0990a808609a,
    0x09d09508c0a709809908e08a08609a,
    0x08b0a808f09a08309509e099,
    0x0a009509d0a108309a,
    0x09d0930980a109608e092083,
    0x09308f08e08b08309809a099,
    0x08609509d09809a099,
    0x08609f09a09509908e,
    0x08e08c08608d099098,
    0x0a00990a10a8092083,
    0x0930a20aa0a7092083,
    0x08609b08d08c098092,
    0x08e08d0a609909a083,
    0x09f09209509909a08e,
    0x19a09a00003d00009608f09108e09809408c0a6083,
    0x08c0a408908709009808d,
    0x09a09709609308f09f091086,
    0x0a309209c0a509e08708209808d,
    0x08c0a309209c08708209108d,
    0x09409508309d09209709008d09f,
    0x0920a3097089090098,
    0x0950920910aa09709608208708309d08c098094,
    0x09509708909f09009808d,
    0x0920a408909009f094,
    0x0a308c09d09708208709009808d,
    0x09c0a008c0a10960830990a6082,
    0x09609508909009308c,
    0x0990a60a009408c083,
    0x09509408909009308c,
    0x09c099083091094092,
    0x09c093091094085092,
    0x1890890000400000940900880a1098093085099,
    0x082093098099091094,
    0x09d09109409f085092,
    0x08d08309908c0a009f,
    0x09909308c0a008f09109a086,
    0x08609009809109408c,
    0x09108c0940900920850a0,
    0x0a60900850910940920a008c,
    0x08609509e09109408c,
    0x08509a09f09c0a0099,
    0x09108509209308d08c,
    0x1a20a218f08f18c08c0830000790000a808308609609c09f09308c,
    0x0930a00970a308e085,
    0x09609509308e08c085,
    0x0960a40a30a908c085,
    0x18f08f1890891850851830830a808600003a0000900860960840a108d09208e098083,
    0x09508c0a709008a08d,
    0x09308309a09d0a0092095082,
    0x09309508908e0a0092,
    0x09009a09409208a08d,
    0x08f08409a09309108c,
    0x08f09a09308c091085,
    0x09509309108e08508c,
    0x08e0a80a0093085091,
    0x09209a09309108c085,
    0x09a08c09708f091086,
    0x08e09409a09108408d,
    0x09008b09a09908c091,
    0x08e09409109208308c,
    0x09108509509009309a,
    0x0900830a709409608209309a,
    0x09509008c09408d083,
    0x09008c09109208a08d,
    0x08e09409109208c083,
    0x08e09a08d08408c098,
    0x08e09a08d08c083098,
    0x08e09a08d08c083098,
    0x09c08a0a60a108809809308d082,
    0x09009809308d08c083,
    0x09909f09308908e0a0,
    0x09409208309a0a708c08509f,
    0x09509808e0840a0092,
    0x09509708e09b08509a0a60a0084,
    0x0940a708309909808509509b092,
    0x08700018700002b01800018c08c1850851840841830831a40a400003e00008c08409a0a609508708e09b092,
    0x09909509008509f0a609808c0840a0092,
    0x08e09f0930840a0092,
    0x0970a108408609c09409a,
    0x0a008509a09409208d,
    0x08609608c09308f091,
    0x08d0a30a90a7084086091,
    0x0a309008e08c09308d09408408b098,
    0x0900a408c08e08708208d094091,
    0x09308208d08b0a30a908c085091,
    0x09508f08a09308c091,
    0x09208409509108e08c,
    0x08d0a309208908409009108c,
    0x09509108e09308508c,
    0x08608409308e08d09a0a0098,
    0x19409419309319209218d08d18c08c08300007d0000a10940a209709109c09e084,
    0x09c09508b09f08d0a609209409a084,
    0x08709f09309709509c,
    0x08308d09609c08c098,
    0x09f09408609709509c099,
    0x09f09b08c08d099098,
    0x0a60840a009809909a092093083,
    0x09309409a08f091084,
    0x09608c09308f091084,
    0x0910a009c09409a084,
    0x08c09a09308f091084,
    0x0a608f0920a809f0a109a09408d084,
    0x08f09a08c093091084,
    0x08409608c09708f091,
    0x09e09c08f0000430000990910880820a009809a,
    0x09c09409a093091086,
    0x08d08f0a209309a0a109809e086,
    0x08f0a10a009409a086,
    0x09e09709208f09a08e09f091086,
    0x09d08c0a009309808f09109a086,
    0x19e09e09609c08f00004300008f09309409a091084,
    0x09c0a608c093091084,
    0x08f0990a009409a084,
    0x09a09709608e09208f09f091084,
    0x0910a409c09409a084,
    0x08c09a09708f091084,
    0x0a209c09e09f093091084,
    0x0990a809c09809a086,
    0x09608c08809308f091,
    0x0830990a009c09809a,
    0x09509708d09108f086,
    0x0a609a09409308b091,
    0x08f08609a08c09308d,
    0x09c09a09209408d086,
    0x08f09a08c09308d084,
    0x08f09a08c09308b08d,
    0x0a608708409c094093091,
    0x09008e0920a108b08409a08d,
    0x0a009a09808609408d,
    0x0900a108309309a08d,
    0x18c08c08e09c09e00002300009909108a0a009809a,
    0x09c09209f093091084,
    0x0a70980aa09b09509108c09308a,
    0x18d18500008d08500003a0170001900901870871850851820820890000300000aa0a008f09508d08c091,
    0x09908609209809c09309a,
    0x0990a308909809009108408c,
    0x09109d09308b09208d,
    0x0940970aa09f08b092,
    0x09108e09208d08308c,
    0x083090091093094092,
    0x0a009d09108c092084,
    0x09c09108409208d08c,
    0x19e09e19409418a08a18608619609600005e0000830a00890910930a8082098,
    0x09208b09a09f09409809308c0a7082,
    0x08e08c08608d099098,
    0x08e08c08608d099098] = some [] := by
  decide +kernel

-- p = 83, a1 = 6, a2 in [25, 41], 10 certified tuples
theorem c1 : mainCheck2 83 6 25 17
    [0x18d08d00003d0000960aa08a0930a00920830a8082,
    0x0920a00930a80a7083,
    0x0a009808c09408d083,
    0x08d08c0a40aa092083,
    0x0a008b08c09109208d,
    0x08e0a009109f092083,
    0x08f08d09409a093083,
    0x09009808c092093083,
    0x09f09a09409209308e,
    0x0a00910a309a08c08d0aa084] = some [] := by
  decide +kernel

-- p = 83, a1 in [7, 7], 269 certified tuples
theorem c2 : mainCheck 83 7 1
    [0x08d09508b0a208f09009d084,
    0x08c09009b096089091,
    0x08e09109708f085095,
    0x18908900000018908900003a03600009508b0860a209408309308d,
    0x0850960a208e08908f09d,
    0x09209308d083090096,
    0x18908908700003600008b0a809509008309e08d,
    0x0a80a008b0930a409009d084,
    0x0840830900950860a208b09e099,
    0x19d09d19009018208218908918408418708700003e00009508b0940a209008309e08d,
    0x0940a209709609d09b09208308d,
    0x08409209809b090096,
    0x1a10a108700003e00008b0a2095090083093099,
    0x08f089092099090096,
    0x08609b093099090096,
    0x0890860970950830930a309009d08f08d08b,
    0x08e0a708909d08f09709009308d083,
    0x09308e09108f0970a3083,
    0x0910960830a309008b09308d,
    0x1a10a108700002e00009508b09c08f08a0940a208808d,
    0x18908908700002e00008b0a20a009b08a09909308d,
    0x08f084092098090096,
    0x08509b09308d090096,
    0x0950840a309209008b09e099,
    0x0840a309609409108b09e08d,
    0x18908908700003e00009508b09d0a3091084093099,
    0x18808808600000018908908700004c03e00008f08b09409c09609809e08d0a2084,
    0x0900950840a209108b09308d,
    0x08f0840a20aa09209008b08d,
    0x18908908700001e00009008308b09509109909308d0a8084,
    0x1a10a108700001e00009508b0910a809408a09e099,
    0x0950830a309209008b09308d,
    0x0960830a209409108b093099,
    0x09d08d08809508308f0a209b08b,
    0x18a18400008a08400004c01700019109118308318908918408408700005e00008b0a80a009008309308d,
    0x18908900000018908900007a05e0000a309709508f08b0a209108409309409208d,
    0x0870aa08d09908308f0a209b08b,
    0x0950830a709d09008b09e08d,
    0x18908900001e0000a30a208b0920a009b08309308d,
    0x18908900001e00008b0a20a8095090083093099,
    0x0960a308b09e0a409009d084,
    0x0950830a309209b08b09308d,
    0x18908900005e00008b09f0870960900a208409308d,
    0x1a10a118908918308318208218708700005e00008b0a809509909308d09009d084,
    0x0960830a709d09b08b09e08d,
    0x0950830a709209008b09308d,
    0x1a10a100001e00008b0830a209c09f09b09609e099,
    0x0a009d09008f09709308d,
    0x08f089092098090096,
    0x08709309b098090096,
    0x19e09e08c0aa08200000700009308d08f0a80a7083,
    0x08e08f091090085096,
    0x08609b09309009608d,
    0x09308d09609208e08f09509b084,
    0x0900aa0a20920a4089083,
    0x0820aa0a000000700009309809208d0a80a7083,
    0x0a309c09109a09b090096097083,
    0x09308c090083096095,
    0x09e0830850930a509f08e08a095,
    0x0970a108608e09d095,
    0x09a09d0a90850a808f08a09b,
    0x08f0980940a609f08d08309b,
    0x09009209608909108d,
    0x08f0a70a3089090095,
    0x1a00a00a509908e00000700008e09d0a308409b095,
    0x08e09408f0a60a808908409b,
    0x09f09809d09208d08409b,
    0x08f09309a089090095,
    0x0a608e09d08409709108509c095,
    0x19409409300001700008e09c09109509709a09408508f08a,
    0x0830940a409008f08a095,
    0x08f09d0a90900a309509b08a085,
    0x09008f08509409a095,
    0x0830a30a909d08409e09a09509b,
    0x08f08e09509709c09d09209608d090083,
    0x08d0940a608309c09b08f08a095,
    0x09f08f08d09c09709d0910a409209b090083,
    0x08e09d0a308309b095,
    0x08f09209a09d0a309508408309b,
    0x08c0a208409d09b090,
    0x08f09409008309b098,
    0x08f09b094098090083,
    0x0990a909d08409b097,
    0x08c08f09009708409c,
    0x08c09708f09b090084,
    0x0a80890850940a409d083090,
    0x0a009308c0910a108309909208208f,
    0x083093092099096090,
    0x0920840a109909d09b09f082,
    0x083093090092099096,
    0x09e0a10850a009908f,
    0x09709e0a50a108608208f,
    0x08b0830a809f08a08f0a509e082,
    0x0900920a10890a509609109b083,
    0x09208d0a90a708b08f,
    0x09b08209009a0950a109e083,
    0x1a40a418308318b08b18208218c08c00003c00009e08c0840960a108309b090,
    0x09209908f0a808b0a1095083,
    0x08a0a808b00000a00009309909c095090,
    0x09308b0a708e09b09009e082,
    0x09308b0a908e09b09e08d08a090,
    0x09709b08309009909508f,
    0x09108709209908f095,
    0x08b09b09308e0960a908c08a0a7089,
    0x0930920840a509e08d08b08f0a7089,
    0x09008509c09d09e09f08a08e095,
    0x09b083094099090095,
    0x0960910a109e087099,
    0x18208208600006c0000a509e09b08f08c090095,
    0x0a908b0000220000940a709c09108a08e095,
    0x0930990a208b095090,
    0x09c08b08309308e095090,
    0x09109d0a208e08b095,
    0x09109d08709e099095,
    0x08f09009b08909108d,
    0x19c09c00003d00008e09309909b09108f0a9083,
    0x09509108a0970a6094082,
    0x09f0a10890a509609109b083,
    0x09b09208d08f0a9089091,
    0x09f0a609d083097091,
    0x09609e09008309b08d,
    0x09309b09808b096090,
    0x09c09e09b09008d083,
    0x09808f08e0a208909b097,
    0x0860850a809909b09f0a108f094082,
    0x1910910a308408908300000a0000970900a108309209c09108d,
    0x18a08a0a900005200009d09808f08409508308d0a20a109b08a,
    0x08709f093098096091,
    0x08609f08c09b08f091,
    0x090093098096089091,
    0x08709f093098096091,
    0x09008c09d09b089091,
    0x09f08c08f08a09b091,
    0x08f0890a509e08209009b,
    0x09209f09608909108d,
    0x08c0a209708408f091,
    0x0900a208608209709108f,
    0x08909f08c09d09b091,
    0x09e09009f08308d09d097091,
    0x09a0a80a708b08f091,
    0x089097094090092096091098,
    0x09f08608b0990a80a008208f091,
    0x09008908609309c09108d,
    0x09009308d09108b08f,
    0x08f08909409009b08d,
    0x0870900a108d08409b096,
    0x09009309c098089091,
    0x0930860a509f082096091,
    0x09f08308b08f0a509e08209b,
    0x1a10a108408908300001200008309f08c09b096091,
    0x09f08308b09609e08d09809b,
    0x09109d09008309b08d,
    0x0900830820930a508b096091,
    0x08f0a20a108309b098,
    0x0900a109309608309708d,
    0x09f08309209c09108d,
    0x08d08c0910a30a208309b,
    0x09309009209609c08909108d,
    0x09009209608909108d,
    0x08f0940a509008309b,
    0x090092098096089091,
    0x0910a209d08309b08d,
    0x0830a009f09609108d,
    0x08c0a80a909c089091,
    0x09408609009108309d09b08d,
    0x09208f0a908909108d,
    0x09f08409109008309d09b098,
    0x09408f09f0a608309b,
    0x08309009709608d091,
    0x08808309709009209608d091,
    0x08309208c09d09b091,
    0x0a509709108c0a80940a4083089090,
    0x0960830a209008b08d095091,
    0x08c0900a808b09d09b,
    0x0850a809c089098091090,
    0x0900a208308b09c099096091,
    0x09208c0850a108f09e08209b,
    0x08309208c09c09b091,
    0x09208c09c09708a09b,
    0x09309d09409008d083,
    0x09408f09108d09b090083,
    0x08b09209c09709b08d,
    0x09609308c0aa0a60900a109b083,
    0x08f09009109709b083,
    0x08c09608a090091097,
    0x19d09d0a800003d0000930860a10970a00990900830a9082,
    0x09c09909009508f085,
    0x09609209908f085095,
    0x1900900a800001d00009f08e09409208d09009d085095097082,
    0x08d0890a308f09109509d083,
    0x0840970a009109009e0880a6082,
    0x08f0900aa09a089097,
    0x08e09109708f085095,
    0x1a10a118208208d00007300009008d09f0a909209a08f085,
    0x08d08f097095085091,
    0x2a40a438c18c19a0003a41a428c08c09a00006700d00018e08e1a10a108d18208218f08f18c08c00006b00009108f08e09208c0aa0900a4085083,
    0x1950950000560000890a709e08309308e09b,
    0x0a209509208309308e09b,
    0x09e08409609c0940a40880a2082,
    0x0930a108909d09608d,
    0x09209c0840a909f08709608d,
    0x09a0900930a308d0850a208309b08a0a1082,
    0x09408909e09709608d,
    0x0a709909e08409809708509009b,
    0x08d08f09508409709b,
    0x08f08b09509208e090,
    0x08308d09509708f09c09008b,
    0x0a608e09509709e08d08a090,
    0x09e08808d09508f09709c08b,
    0x08f08409209b099090,
    0x09409208d09809708509b090,
    0x09808408f08e09709e08d08a090,
    0x09d09e08509b099090,
    0x09208509b09e099090,
    0x0920a608a09b08d09e08e090,
    0x09109909708f085095,
    0x09e09f09308e08909b,
    0x08f09b099097085095,
    0x08e0910a708f09508409b09c,
    0x08e08409109708f095,
    0x0a60820a209409608e08409009c,
    0x08509909109709508f,
    0x09908409109708f095,
    0x0990a209209d08e09708409b,
    0x0a60a7097090095085,
    0x09b08e09108f097085095,
    0x09a09d0a3090095085,
    0x09a08f09509d08e08908409b097,
    0x09909d0900a9097085,
    0x09509909109708f085,
    0x08e09d0a309b085095,
    0x09109f09409309908e090095085097,
    0x0990a809b08f085095,
    0x1950950a509f09908e0000130000940990a708509d09b089090097,
    0x091094087092099095,
    0x09f08309308e09b097,
    0x09e09209b088094099095,
    0x09509308e08409b097,
    0x09209b09908f085095,
    0x0aa0990a50a909b09d085084090097,
    0x08f09208e09b085095,
    0x08e0a209108f084090097,
    0x09409108f09909c085095,
    0x08e0a709d08909b097,
    0x08e09c09109708508f095,
    0x0990a208408309d09b097,
    0x0890830000060000950a209a0aa08a0920a408f085,
    0x18d08d0a908700000a00009d09109809609709208d09c,
    0x0930960a209f08708d,
    0x09209c087099096097,
    0x1820820aa08c0930a000000700008308609c0940a108a0a2082095,
    0x08709409c099096097,
    0x08709409e09609708d,
    0x09308d0870990a308a096097,
    0x1990990a30a20a908700001200009209c09609708d,
    0x18c08c00003f00009408c0a109709509108f08409c,
    0x08c09d09c09509b084,
    0x08308f09509208e090,
    0x0a40aa0830000060000a908e09209b0a5097085090,
    0x08c0980a009c09408e090084,
    0x08f09708509b090095,
    0x09108d09d08f09708509b090,
    0x08c0820a208f09008409709b,
    0x08c09d09c09b095084,
    0x08c08409109d09709b,
    0x09109309208e09b084,
    0x18208200000019209200000008508300006c0370060000850940a50880900aa09709508f08c084,
    0x09609f088099091097,
    0x08d08a09b09d095091] = some [] := by
  decide +kernel

-- p = 83, a1 in [8, 9], 220 certified tuples
theorem c3 : mainCheck 83 8 2
    [0x0a009d08e09208d083,
    0x08709508f09909d092,
    0x08409c09e09b091096,
    0x08509909709509b08e08c093,
    0x0930910a008809209e,
    0x08309e0a408c08509208d0a309808a,
    0x09209e08709b091096,
    0x09c09b0920910a009e,
    0x0a409008c08309e09809d,
    0x08d0880a40920890a009e09d,
    0x0950920a308f08408e093,
    0x09a0910a009208d083,
    0x09509808e093092084,
    0x09f08709d0930980a809208f083,
    0x0900a5091097094083,
    0x08d08509908f0900a0,
    0x08b08509909e0910970a908f084,
    0x0a009809208c09e095099090093084,
    0x0a00930a80a4098083,
    0x0970a809908309208f,
    0x09208e08309e08d098,
    0x08e0a108708209e08d098,
    0x09309809908f08e08309e,
    0x09d0930920a409409809e083,
    0x09009609908e0a9083,
    0x09509908309208f08e,
    0x09008709609d099092,
    0x09009509908f08308e,
    0x0950a909e08a08f08e,
    0x09509909208f08a08e,
    0x0a009909e0a2092083,
    0x09509909208f08e083,
    0x09109609409809208e0a9083,
    0x08f0a90a808608209409e,
    0x0990a40a808408809409e,
    0x09709308f08e09808309409e,
    0x08c09209d08909808d,
    0x0aa0a209809408d083,
    0x09608f0860940a20900830990a9082,
    0x08e0a6083090096093,
    0x08f0a30a208508209908e,
    0x08e0a60a008c096083090082093,
    0x08f089092090096099,
    0x09108f08c0a308508209308e,
    0x0920a7090096093083,
    0x08f0920a309908e083,
    0x09308e08f0920a3083,
    0x08f0a30a209308e083,
    0x0a308408309a09c096099,
    0x09e09609008e09309208f08c083,
    0x08e0a3090096093083,
    0x08e08608909c0990a9096093083,
    0x08209209808d099093,
    0x0a709008809e09708f08e099,
    0x09008c09809208408e,
    0x09e0950a908d08908f092,
    0x08e08509809c08f08d090096,
    0x09208a08709b0900a2085099096,
    0x08e0a00930a2092083,
    0x09b0900a009d08a093,
    0x09808d0840a908308f09509208e,
    0x1a10a118708718c08c18308318908918208200005c0000a908608208e0940a808d099088,
    0x0940900a009d08d083,
    0x09108e08809b09608d,
    0x0a10850a309108209308f08e,
    0x0a00960a709d0a208e08d092083,
    0x08209d09808d099093,
    0x1a10a11860861820821870870000580000a409809009208408d09909e,
    0x08209209808d099093,
    0x1a10a11860861830831820820a50000500000a808209109408e08d09909e,
    0x08709609808d099093,
    0x19500009500006602b0001900901840841860861830831870870000500000980920a409108408d09909e,
    0x09608409209808d099,
    0x0aa08909409d09808d,
    0x1820820860aa0a00000070000a009d08e09808d083,
    0x0960900840990a9088094095092,
    0x0950840a908309609f09108e094,
    0x09d0850a009a08209409208d,
    0x09308709b09709209e,
    0x0a909209308d08e0840900a0,
    0x0a008508a08908e0930a2082098,
    0x08f0990a308e08d09408409e,
    0x09f08d09e08c0990900aa08e084,
    0x08e08709009e095099,
    0x08709009c09709208e,
    0x09008c09809208e084,
    0x09009609809208e084,
    0x0a008e08a08608309909e0a2082092,
    0x0990830a209808409208e,
    0x09508d08809909308f,
    0x09609408809308f08d,
    0x08209e09409308f08d,
    0x0830aa09108209009608e094,
    0x09a08c0a008608209809408d,
    0x09008d09109708f093,
    0x08e08309809508d099,
    0x0aa09908809209808d09d08a0a7082,
    0x08e09309d092094084,
    0x08e0aa08308d08609e0a2082092,
    0x09808609e09a0a008d,
    0x0aa08508209d09409208d,
    0x09009a0aa09109508d088093,
    0x19e09e19309318a08a1890891880880a900005e0000a008508308908e0930a8082098,
    0x08b09a08409508808d0a709408f08e,
    0x18308308908800004600009908e08d0850aa08309208a09e0a8082,
    0x08e0a009d09208d083,
    0x0a30aa0930a80a7083,
    0x08d0aa09e0a2092083,
    0x0920a009d09408d083,
    0x09a0a008e09208d083,
    0x0aa08e0930a2092083,
    0x0a009d09809408d083,
    0x0a009d08e09208d083,
    0x0a509b08f08d0aa0a4083,
    0x08d0a50aa0a4092083,
    0x0aa09d08e09208d083,
    0x09a0860a008e09808d,
    0x0860a00930a809408d083092,
    0x0aa09e08809d09808d,
    0x0a009a08608208c08308e09208d,
    0x0a008a09a08209909e0a2083098,
    0x0a209208f0830a908409d09b090,
    0x09808c08709708f094,
    0x08e0910970a509b090083,
    0x08409608d09209008c,
    0x08309308d09209008c,
    0x08e09308309b08d092,
    0x1990990000370000950a909308f08c09c097087,
    0x09a08909f08c0a0085091093,
    0x08509409e09608d09a,
    0x0910970a508308409b0a0,
    0x08509509409a09f09208c0a9084,
    0x08c0a308309e09b09f,
    0x08c0a309b09f08709e,
    0x0950a909b09009108309e,
    0x0a808c09608309e09b090,
    0x08f08708d09b094090,
    0x09a09609b09309109509e090083,
    0x08f08c09f0930900a9083096,
    0x08d08609308c09f095,
    0x09509108f08c0a70a80a4086082096,
    0x0a80a109508c0a708309a,
    0x08609a08e09309f095,
    0x09109a08e08609d095,
    0x1a50a50000380000a70820a409b09809d09908309a,
    0x19c09c0aa00003f00009609308e09a09109508c0a9083,
    0x09a08e0a609b08d091083,
    0x09008309209608d091,
    0x0860a608e08209e09008d,
    0x0990930a408909f09b,
    0x09c0a808709f09e091,
    0x08e0a508709f08d091,
    0x0a60a808608209f09e08d,
    0x08209509109f09b09e,
    0x08c09d0a9095093086091,
    0x0830930910a4092088090,
    0x0a408a09209c09b09a09509308f09108d,
    0x0a409109209008c08709608d,
    0x09408e09c09e08d0a008308c0a9082,
    0x08e0830a009c09f092,
    0x08e09c08909009f092,
    0x08d08f093089090095,
    0x08c0a608409b09e09509208e083,
    0x09609509008d08908c,
    0x08e09409508d08c083,
    0x0930a008809a095092,
    0x08309009909508f094,
    0x09009909508508f094,
    0x0830950920960a908d09709c087,
    0x09409008809a09208d,
    0x09c09209508309609a08d,
    0x08409c09509109208d,
    0x08209f09209a09108c,
    0x08209b09f092095091,
    0x09709c09a09108408d,
    0x09609109009e08808c,
    0x08809509309009a08c,
    0x09709308c08509c09a09f,
    0x09308d0920a308c09108a085,
    0x18f08f08e00007300009908709208f09709d09f09e09b,
    0x19b09b0a509908e00004300008e0930a0087095092,
    0x08308f09309009a095,
    0x09008e09308d08c09f095,
    0x09d0a309a08909009f,
    0x0940a308309a09f09b,
    0x08708d09508f099094,
    0x09908509309009a095,
    0x09a08e0a608908409c09708c,
    0x08d08f093089090095,
    0x09909308309b09a09f,
    0x08f08708d099095094,
    0x0a608f0a409709409c09f09a08408308d09208c,
    0x0940a008809a09208d,
    0x1830830a608e09b00004900008e0950a10930890a0,
    0x08e0aa085094095092,
    0x08d08409509108c09b,
    0x09d08308d09508c09b,
    0x0a90950a008508e093091,
    0x0950900a009c09e084,
    0x18c08c00003d0000a60940950920a308d08409e,
    0x08f08c0a60870a909008409209b,
    0x19109109c08f00004300009909d0900960a409f08d084,
    0x09708f09c09a091084,
    0x19109109808e09908f00004300009109508608208c0a009a,
    0x0a608f09c09208608209f091,
    0x18d08d09408e09908f0000430000a409f09e091084,
    0x09108c0a409c09a084,
    0x0830990a009809c09a,
    0x0a90970950a709108f09308608209a,
    0x09d0840a00a908709f09a,
    0x08e09f08f0a708608209e,
    0x09d09008c097083093096,
    0x09008c0820970a709f087096,
    0x0930860a909f09108e09409a08c084,
    0x0aa0840a90850950930a008c091,
    0x08c0900a80aa086093,
    0x09008608d09208408e093091,
    0x0860940920a9095084091,
    0x09509d08c0a009409a09709309f,
    0x09309009108d08c084] = some [] := by
  decide +kernel

-- p = 83, a1 in [10, 10], 158 certified tuples
theorem c4 : mainCheck 83 10 1
    [0x09208c08409d094090,
    0x09009e0a108b0870a2096082,
    0x0950830a209e082094090,
    0x08d08308c0a2096082090,
    0x1840840aa00003f00008509209f09d0940900830a9082,
    0x08d08c0a609208f083,
    0x0920830a409309608209b090,
    0x08c08608509508f08d0a209f082,
    0x08609b08c09f0a2096082,
    0x0840950a209e08209b090,
    0x09209c0840a50870980a1096082,
    0x08c0840a109909d09b09f082,
    0x08c0840a2096082094090,
    0x0960a208608209408c09c090,
    0x09509008709e08d0a608608f0a2082,
    0x08c09208409d094090,
    0x0a209208409e09c08c09d0870a1082090,
    0x09208509c0840900980870a50a1096082,
    0x09309208b09d09b090,
    0x08d08309309f0a2096082,
    0x1910911840841830830a70880000360000950870a208c08f0830980a1082,
    0x09208308c09d094090,
    0x09608f09308c0830a40900a209409f082,
    0x09408309309f0a2096082,
    0x09908c08409d094090,
    0x09209b09008709d08c0980a1083,
    0x0920a409308308f094090,
    0x0920870a108308c09d094090,
    0x09208c08b09d09f0940900a2083,
    0x08c0830820960a208408f0a1087090,
    0x08c09208409d094090,
    0x09208c08b09d0a8098087,
    0x09209d08c09c08b08f094090,
    0x0a108309e09f09909d09b090,
    0x09408c0850a009908f,
    0x08d09308509f0820960a2083,
    0x08408209d0a50a9094083090,
    0x0940930860a209f09208308f,
    0x09d09b08c0890870a908609208f0970a1083,
    0x0970a109e09a08b08f,
    0x09409109009d0a109e09a08f083,
    0x09b08209009a09d0a109e083,
    0x0a508b08708409d0a108309409009908f,
    0x08708300018718300002d01800018e08e18b08b18a08a1820820a300003c00009e0920870a4093083094090,
    0x09008d0980a909208b09d,
    0x0910a609a08f09b0900a1083,
    0x0960a208409208e08208c090,
    0x08c0960aa0a1084087090,
    0x0a208408208c0a109708708f,
    0x0960aa08508209309a09708e,
    0x0840990a309409608208c090,
    0x08c08409708208e0a208308f,
    0x0a209a0960920870a108409708e08f09008c,
    0x18408400002e00009e0990960a60a209409d087,
    0x0a00930920900a80a4083,
    0x19a09a0aa00003f00008e09b09309708f08c0a9083,
    0x09009f091083097094,
    0x09009f097091094083,
    0x09009f097086091094,
    0x08409108f09d09209f098090094,
    0x08d0830930960a209f082,
    0x08309f096091097094,
    0x09f0830a209709808b09d094,
    0x09308e091097083094,
    0x09509908e0000070000a908309809b097,
    0x1a30a300006000008c08a09f0920a4098087094,
    0x09c09b083097090098,
    0x0930a109a09409e08f091086082,
    0x09108f09d0a8093083097094,
    0x0880a809709c0a208b09d094,
    0x09308d09209809009d084,
    0x09309508d0a2098090083,
    0x09d0910970a5083094,
    0x08409308e09f091097,
    0x09a09309d0a1083090,
    0x09009c0a809709808b09d094,
    0x09d083097094090098,
    0x09c097087094090098,
    0x09c08709b097090098,
    0x09409c0930a008308c0a9082,
    0x0990a90830930a009c,
    0x08409c08e08c08f092090,
    0x09309709c09508e092,
    0x09208f0a908b09409c,
    0x0980940830a009008c,
    0x08608409908e09209009c093,
    0x09d09808509a0900960a208b094093,
    0x09f08509209d094093,
    0x09409708c08309a09d09008d082,
    0x0990a408f0a009709b08c090098083,
    0x09b09309608e09809a08c,
    0x08408209409109709008f08c093,
    0x09d09a08c09908509809b0a108d082,
    0x0990a90a108409709b,
    0x09809e08508e099090,
    0x09a09409d098090083,
    0x09509908e00001300009008c08f0a908409b09c,
    0x0a208e09909408c08f087097,
    0x09a08e0a20a808308808f09409b,
    0x09a0990a908309809308409b097,
    0x1950950a609f09908e00001300008e09a08d09208309309b,
    0x09809209308c09a09508d099094090084,
    0x0990a90930840a009c,
    0x0990a908809809b097,
    0x08e09308309b095092,
    0x18c08c09e00007500008808309409008f08e08d09a,
    0x08f09409508d08509a,
    0x08f0930900830a20a009209408d082,
    0x09d08409008c0a0098,
    0x09208c0860820a908709c09609a09108e,
    0x08e08509209d094093,
    0x08d09108c0a1097084,
    0x08f08c0a50a409408409c,
    0x0a508b00001200009c08e0a409009e09a084098,
    0x09109c08308c09b098,
    0x08b08309e09c08e09a0910900a509b084098,
    0x09608b09c09909b09e09108708f,
    0x18908900000018d08d00000018c08c09d00005803f03d0000860900a90a808308f0a209709c08b,
    0x08e08d09a09408b09c,
    0x18e08e0000001820820000000a508b00007b0480220000840a409c09b0a109a08b09e09709008f,
    0x0a509c08b09209e0a209a09609708708f,
    0x09908b09008e08309b0a5091084098,
    0x08c0a908f0900970a0084,
    0x08d09209b08308c098,
    0x08c08d099094090084,
    0x08e0850a909208409409c,
    0x09008c08309809c0a0,
    0x08c0820a908f09008409709b,
    0x08d08f08e099090084,
    0x08c09c0a0094090084,
    0x0830a109308208f08d09a094,
    0x08f09508e09a094084,
    0x08c09708f08d09a084,
    0x08f09d0a408409c094,
    0x08c09708d08609a098,
    0x08c09708f08d08609a,
    0x09308b08e09508509808d09a,
    0x0a00930900860a509408d082098,
    0x0940a709608e08609a,
    0x09408b08c0970a9098084,
    0x08c09709608d08609a,
    0x08809509a097093090,
    0x08e09b08d09a08b093,
    0x08e08609209d094093,
    0x08209c09b0a0093090,
    0x18e00008e00004c01700019009018a08a18908918808819609600005e00009108c0830a00900a8082098,
    0x096091098097093090,
    0x0920a00940930a8083,
    0x08f08d08609a094093,
    0x09609408b09508d09a,
    0x0980940a509608e08d0aa08b083,
    0x09b08509209d094093,
    0x08c09408d0aa098083,
    0x0a009008c0a4098083,
    0x08d08e0aa09508209008c0a4083,
    0x08e08509209d094093,
    0x18608600002c0000930a50a409808509208c0a9084,
    0x08f08b09b09d09409c] = some [] := by
  decide +kernel

-- p = 83, a1 in [11, 11], 250 certified tuples
theorem c5 : mainCheck 83 11 1
    [0x0900a50950a108309e,
    0x09009209a0a409909609e083,
    0x08f09b0900a108309e,
    0x08e0a50a108308209e094090,
    0x09308c0a30a90a6082,
    0x08d0920a30a90a6082,
    0x09909408c0a30a6082,
    0x09a09609e09208e0a9082,
    0x0a209e09009908e0a9082,
    0x0940930920a30a6082,
    0x08d08c0a30a90a6083,
    0x09009a09909208f082,
    0x0900990920950a9082,
    0x0930a00a909208f082,
    0x09208c0a009908f082,
    0x0920a308c08f0940a6082,
    0x09208c0a30940a6082,
    0x08c09709a09208f082,
    0x09208c0850a009908f,
    0x09c0880a608f08a09e0a00940910830a9082,
    0x0900a40a209909108e092095082,
    0x08c09d09409009f0a9086,
    0x08d09f092099096082,
    0x099094092096090082,
    0x092082093099096090,
    0x09c09209e0930960a1090082,
    0x0950a209e0980a1082,
    0x08d090099092096082,
    0x093082099092096090,
    0x09509209c08308d09e08209b090,
    0x09308d085090099096,
    0x09908c09d09b09f082,
    0x0970a1092099096082,
    0x09208c0850a009908f,
    0x08d08308c090092096,
    0x09209c08609e09409f,
    0x08c0a40940900a2082,
    0x08c08f0a90900a2086,
    0x0a50920a208c09d0a109f082,
    0x08c0a40980a20a1082,
    0x09c08c08f0a209b09f082,
    0x0830a109209d08209b08c09609f,
    0x0990a109209d08209b09f,
    0x0a308f0930950910900a10a2086082,
    0x08d09309f09908f086,
    0x08d08c090092096082,
    0x09208208c0a0099096,
    0x09208c0aa0a60a1082,
    0x08c0920aa0a10a809f082,
    0x19509508500005600009509108d08c0830a50920960a1090082,
    0x0a20a108309e09208d08208c096090,
    0x09509209e08409d0a1087090,
    0x09e09609208308c0aa0870a8082090,
    0x0900a40a209e0a1082,
    0x08d090099092096082,
    0x08d08308c090092096,
    0x09109d08709509e0a1099082,
    0x08d09208308c096090,
    0x08309309209d094090,
    0x18b08b00003e00009e0920a30960850a5083094090,
    0x09909d08409509e094090,
    0x08c0a6082099092096,
    0x09109209d0870a809e086,
    0x0920a308c09c0870910a1082,
    0x0a20820860a109c08709209608c09a09108e,
    0x09208c0850a009908f,
    0x08d0a20850a009908f,
    0x08c0850a1091087099096,
    0x1a20a20000560000aa09009208f08709e0a109f086,
    0x08d08509208c096090,
    0x09209d09e0a1090086,
    0x0940a009909208e095082,
    0x0970a50a909a08f082,
    0x08f08d0940a609208e082,
    0x09509408d0a90a609208e086082,
    0x08c0a609a09208b08f,
    0x09309009808c09109a08f08e086082,
    0x08d08e09a0950940890a6083,
    0x18b08b0a30000360000a109209e08e09d09a09f094090083,
    0x09f09008d0a009d09a08e092095082,
    0x09109d09208d09609e094097082,
    0x09009609e0a80a908d097086,
    0x09208d09e098096082,
    0x09c09b08308d09e098,
    0x09208e09e08209b090,
    0x09d09b0900a108309e,
    0x0900990a40a209e082,
    0x09a094084092096090,
    0x08c0960a108208d090,
    0x09409f09e09208b096,
    0x0920830a908e08209e09b090,
    0x09009308d0980a409209609e083,
    0x09209e08d09808b096,
    0x09b09409f09a08f082,
    0x09b08e0a708709a0950a1082,
    0x18b08b0a300003e00009e08c08a0a409208209409f,
    0x09209c08d094098082,
    0x08c08409f09209c08709109e,
    0x1a60a618608618208208508900005400008c08608f0980910930a208e082,
    0x1a90a90000360000a809e08a0930a408209b09f,
    0x08f08208d09b09409f,
    0x0a809b08a08c098096,
    0x09008409c09809409609208909e,
    0x09c08f0a509909708e08709e,
    0x0a509208e08209e09b090,
    0x09608208d09b094090,
    0x08f0a10940900a809e082,
    0x0a509409f0980a108e09e082,
    0x08f08d0a109b09f082,
    0x0a50990940920a309f082,
    0x08f0a50980a108709e,
    0x0930a109f09a08f086,
    0x09d09b0980a909e086,
    0x08f08d0a60a808209e,
    0x08d08c084090092096,
    0x09209c09408d098082,
    0x08d0940a609208e08209e,
    0x0920960a108208d098,
    0x09409f09e09208b096,
    0x09309208409609c08209e09409f,
    0x0a40860a108e0a209d09209e09608b,
    0x09209a08d09808b096,
    0x08e0a508208d09409f,
    0x08d0970a50950a1086082,
    0x0900990a40a808208609e,
    0x0a509508c0a708f0900a108e08208609e,
    0x0900a80a109409509108208609e,
    0x0a208709009a08609d0a109b082,
    0x1a90a90a300003600009e0a508e0840a108209b09f,
    0x0940900910a908b09209d,
    0x0930900950870a109a08e082,
    0x09708f0a50a108709e,
    0x1930930a000006700009a0990950940a90860910900a209b082,
    0x09d0930a709409708e0a2086082,
    0x0930980950a108309e,
    0x09309d0900a108309e,
    0x0a50a108f0a708d09f09908e086082,
    0x08c0930a708f08e08309e,
    0x0930950900a108309e,
    0x18b08b0a400005e00009109b09809a09d0a109e083,
    0x09309009908f08e09a083,
    0x09b0a109d09409009108309e,
    0x0990910980900930a909e08f08e09a083,
    0x09308309009a08e09908f086,
    0x0930950900a108709e,
    0x09d08f09109b0980a108709e,
    0x08309a08608c0a708f09309108e08a,
    0x08f08608209b0980a108309e,
    0x08c09609208e08209e094090,
    0x0950840a809a09408f0830820a409909e090,
    0x0910a909209508709e094090,
    0x18b08b00000018b08b00003602e00009e08c0830a4092082094090,
    0x18b08b00000018b08b00007603e00009909609e08f08e08c0920820940aa084090,
    0x38518518738318300028508508728308300005c01700018e08e18b08b18208218a08a18508500004e0000820a908e09208d08409d098090,
    0x08c09409009f0820a109909609e08a,
    0x1a60a600000018f08f0a000000018408400006c06b0380000a209109009a08e09408309e096092,
    0x18b08b0a300002e00009e0930830aa09208209b090,
    0x08f08208d09b094090,
    0x1a90a90a300003e0000a809e08b08e0a508209409f,
    0x08c0820920a409b09809e083,
    0x09208c0830a408209e094090,
    0x09109a0a208b09209d,
    0x18b08b00003e00009e08c0830a409208209409f,
    0x0920960a808708d098,
    0x08c09609208e08209e09b09f,
    0x08f08208d09b09409f,
    0x0a108c09d08309e094090,
    0x0a108c09d08708d098,
    0x18c08c09c00000018b08b0a300006703e00009e09108409609208e09009b0890a5083,
    0x1a40a41890891830830a71850850000001a40a41890891830830a718508500002e01e00009e0920820a4093083094090,
    0x0920a308c09608309e094090,
    0x1a90a918b08b18a08a1820821a30a300005e00009e09d08c09f0940900920a4083,
    0x1a90a90a300001e00009e08c08e0990a108409608d090,
    0x0a909209508709e094090,
    0x0a409909a0a808a09609e09009b089,
    0x18b08b00001e00009e0920870820a409308a094090,
    0x0a108408309a09c09609e09b09f,
    0x0940980990a809d08609e087,
    0x09109a0a209208b09d,
    0x18d08d0a708c0930a00000070000a908d09009e0a8082,
    0x09a09508d0940a6083,
    0x08c0920aa09b0a6083,
    0x08d09008909308a0950940a6083,
    0x08409709109208e09b0890a5083,
    0x09708e0960990a9082,
    0x09009609908e0a9082,
    0x09e09009909109508e08c0a6082,
    0x09e09d09608e09908f092082,
    0x08e09509009908c0a6083,
    0x0960a409d08e0a9083,
    0x08c0900a408e0a9083082,
    0x0a40960a208e099092082,
    0x09308b08c09108e092,
    0x0a209908209309108e,
    0x0a30860970a109609008c082,
    0x09908f08209509208e,
    0x09609908e09509d082,
    0x09908e0a908208309a09d,
    0x1a00a000004f0000990a509008c09508e092083082,
    0x09909608909709e08e0a908d08a,
    0x0980a909a08f08208e,
    0x08d08c09708309208e,
    0x09109609e09209a08e082,
    0x0a108c0900a00990a20a4092082,
    0x09d08d0a009909a08208308e092,
    0x09609108c0a708e099095092086,
    0x09109209609e09a083,
    0x08a08d09109508e09209a086,
    0x09d0930900a108309e,
    0x09a08208e09509d099,
    0x09108f099087095092,
    0x0a00990a10a2092082,
    0x09508c09f08f08208e,
    0x09409f09608f08e082,
    0x09508c09f08f08208e,
    0x0950a909f08f08208e,
    0x18c08c00003f0000940900a408f09508e08209e,
    0x09709508f09909208208e,
    0x08409009a08f09508e,
    0x09008309a09d095099,
    0x09509408f08c0930a708b08709e,
    0x08209509c09709208e,
    0x08308d09909708f08e,
    0x09009208208e095099,
    0x08709509409209008e,
    0x0a009909e0a2092082,
    0x1880880000300000910840a208f09a09508209208e,
    0x09109d08709e099095,
    0x09f0a809d08e08f0a1096082,
    0x08d09908e0a30a7082,
    0x18c08c09c0000730000920a808c08709f09d09909a08e082,
    0x09709508f0a109a08208e,
    0x09309d08c0a70900a108208609a,
    0x08f0950a409208208e,
    0x09b09708e0a709108c09d08309e,
    0x08f0950a408208a09208e,
    0x0a709c09309709d08308e09809909a,
    0x0930900950870a109a08e082,
    0x0820a109508c09708e08709a,
    0x08f08209508c09708e,
    0x08c08709a09708f08e,
    0x0820950a109708e08709a,
    0x09008309e09d095099,
    0x08d0a00000070000990a10a5095082,
    0x09d0940930a708309a,
    0x08208e09509d09a099,
    0x08e0950940aa0a7086082,
    0x08f09c09509108309208e,
    0x09208209509908f08e,
    0x09709208208e095099] = some [] := by
  decide +kernel

-- p = 83, a1 in [12, 13], 321 certified tuples
theorem c6 : mainCheck 83 12 2
    [0x19c09c0aa19a09a00000019c09c0aa19a09a00003d03b00008f08e08c09809b0940910a6082,
    0x08f09009e097091082,
    0x09509709008709808d,
    0x19c09c00000019c09c00003b03700009409108e09309608f08c0a6082,
    0x09309408f09108c08e0a6082,
    0x08c09b09609809308e0a6082,
    0x38918900028908900002c01600019a09a19109118c08c18b08b0aa00003f00009909608e09409709208f0a6082,
    0x0a109f09709008d0a6082,
    0x09409309609808c08e0a9082,
    0x09908f09709409e09208e0a9082,
    0x19a09a00001f00008e0990930a109108f0a9082,
    0x09a08f09109f08c08e0a9082,
    0x09609409808c08e0a6082,
    0x19f09f19409418e08e18c08c1a70a700003f00009408e0a209309108f0a6082,
    0x19a09a00003f00008e0980960940920a6082,
    0x08f09109a09808c08e0a6082,
    0x19c09c0aa00001f00009809608e09409108f08c0a6082,
    0x19a09a0aa00001f00009408e0980900950a20930a3082,
    0x09009609f0a709309108e082,
    0x19c09c00000019a09a00007b05f00009b09308e09808d08f09008c0a60a50a2082,
    0x19c09c00005f00008e0aa0a70970940960930a6082,
    0x0a709509909108e0a6082,
    0x09a09609e09208e0a6082,
    0x19a09a0aa00001f00009508e0a209809408c0a6083,
    0x09a09309609808c08e0a6083,
    0x09108f09709b0a409308e0a6083,
    0x19a09a00005f00009408e09109f09608c0a9083,
    0x0970940960930a408c08e0a9083,
    0x0a108f09909108e0a9083082,
    0x19c09c0aa00001f00009609308e0950920940910a9083082,
    0x19a09a0aa00001f00009308f08e09409809608c0a9083082,
    0x09408f0910a508c08e0a6083082,
    0x19c09c19a09a19109118c08c1880881aa0aa00005f00009108f08e09b0990980960a6083082,
    0x0950910970a109f082,
    0x09208f082097091094,
    0x09e0910a6097094082,
    0x09d0910a9082097094,
    0x09309d08909009f094,
    0x08508f0a109708709009f,
    0x0a20a109409308d09108f082,
    0x09f097099096094082,
    0x18e08e00001f00009009609709c09208d098089,
    0x09309009f099096082,
    0x18908908a0870000260000a60950860a90840a209209008c096089,
    0x09608d0890a60a0082095097,
    0x0a108d0860a309b0980910890a9082,
    0x09409709b08d090098083,
    0x08e09b0900a5089097,
    0x09309408c0a30a9083,
    0x09108b08908d0a6082095097,
    0x09a08e0910890a60a0082095097,
    0x08c09c0a609408d082,
    0x08f08209709009f091,
    0x08f08209709009f091,
    0x08d08b0950910820a6089097,
    0x09a08c09708f091082,
    0x09809a09709108f082,
    0x09a0a508208609d097091,
    0x08c08409c09709108d,
    0x0a009a09c09f091082,
    0x19309300004f0000a609209c08d0a9089091,
    0x0900960a5083097091,
    0x09008d0910a6083097,
    0x09009408d0a90a609208e083,
    0x09008309209609f09d09709e086091,
    0x08d09109208c08b09d,
    0x09509f0900980a808d094082,
    0x09009609f0920a409808208d,
    0x08c0a408208d090098,
    0x09908209e09208e090,
    0x0aa09909208d08e0a208308a09e090,
    0x08e09e08209b098090,
    0x08c09608208d098090,
    0x08c09608208d098090,
    0x08308e08d098097090,
    0x09c09308e0a109809e082,
    0x0930a408308e09908809009e,
    0x09708f09308e09408309009109e,
    0x0930990960940a2082,
    0x09909309609f0a2082,
    0x0910900960830930a408209808d,
    0x08e09608509b0a609009e09808d083,
    0x08e09e08209b090098,
    0x09809309608209008d,
    0x08e09e08209009808d,
    0x09c09e08209009808d,
    0x09808409209308e08d,
    0x09909f09308e08909b,
    0x0960910a209c08408209409209008e,
    0x09a0910840a608e082090097,
    0x0a008e00001300009f09e09809209508909b,
    0x09a08309308e09b097,
    0x0a008e0000430000a509f08209809b089090097,
    0x08e0a10a909108d097094090089,
    0x0970a109a09408f08d082,
    0x09008d09909708f082,
    0x09209c0a908209f08d,
    0x09209509408208d09709f,
    0x0910a909708a0a608d087094,
    0x0920a309708909009f,
    0x09d09609208a0850a109c09708209f094,
    0x09809608c08a0a409209f08208d,
    0x0920a408909009f094,
    0x09609109008b09809c0a908709f08d,
    0x0aa0a20a609408d082,
    0x09a08c09308f091082,
    0x08c09308409c09e091,
    0x19d09d0830aa09209000000d00009008e08d0940a5089098,
    0x1960960830aa09209000000d00008209108c09d09b,
    0x0920aa097090089098,
    0x19809809209000001500009008e0a509108c08209609b,
    0x09109009808d09408908a08c09d,
    0x0920a409008909f09b,
    0x09008c09d09b089098,
    0x0990900a009c09e082,
    0x09008f0a109708d09408209e,
    0x08c09208409608d098,
    0x08c09708409608d098,
    0x0990820a009208e090,
    0x09609208b09c0a908709809b,
    0x1880880a40000300000840a609109008209709b,
    0x09309409a08f091082,
    0x09a08c09308f091082,
    0x0910a009c09409e082,
    0x08c09a09308f091082,
    0x09208f0960a809f0a109e09408d082,
    0x08f0a609f097091082,
    0x09e08c09708f091082,
    0x19109109c08e09908f00004300008e08c09308f0a509e09808d082,
    0x09c0a209f097091082,
    0x09308f0a109809e082,
    0x08f0970a109409e082,
    0x09708f0920a608e09f091082,
    0x08c0930a509808f09109e082,
    0x19a09a09609c08f00004300008f0a808709409e091,
    0x09c0980a6082086097091,
    0x08c0930a109408f09109e086082,
    0x08f08309009e097091,
    0x0930a909e08f09c09a09408d086,
    0x08c09a09708f091086,
    0x09309c09409e091086,
    0x0990a809c09809e086,
    0x08308209a08c09308f091,
    0x0830990a009c09809e,
    0x08e0a508d0a109f082,
    0x08e0a509808d091082,
    0x08f0a508709808d091,
    0x09009708d09108f086,
    0x09d09909809c09e097086,
    0x09209c09108609e094,
    0x0a60a209308808b08e094091,
    0x08f09708209e09408d,
    0x09a08209c09208f08b08e09408d,
    0x0a60a808609e094091,
    0x09d09209000000d00009c09109e09a09608209808d,
    0x09d09209000001500009c0a508209f094,
    0x09208e09c09408d09e089098,
    0x09209c0a508909808d,
    0x09209c09e08709808d,
    0x1830830a408c0930a00000070000a509809408d082,
    0x09c08709009709108d,
    0x09908f0880860a809d0840900a2082,
    0x09709508309e0a80910860900a2082,
    0x0a008f08e0940a6082086091,
    0x0930a409908e0900a6088084,
    0x0970a808709009e091,
    0x18608618408418208208800005400008d0a90990880a409b0aa093091082,
    0x0a109d09609509308d0870970910a209b082,
    0x09809000000d0000910a909509209709f09b09d084,
    0x1930930a000006300009b09008c08f0860a2091095093082,
    0x0a008309809508d091,
    0x09a09108209b09708e09308f,
    0x08d082097093095091,
    0x09809000001500008e09b09909d08208609709f,
    0x0920aa09009108c09d08209f09b,
    0x09209108c08409d09b,
    0x09809108308209208a08c09d09b,
    0x0950a208208609e090098,
    0x38518519538318300028508509528308300005a01300018208218a08a08818508519109118408400004c00009308209809209d09109008d0aa084,
    0x18508500000018408400000009809000005003401500009809409309609208c0820840aa09709108d,
    0x09f0900920960980910930a408208d,
    0x1a90a91a30a318808818208219109118b08b00005c0000970930830a209209d09009f08d0a4084,
    0x0900960a808b09c09709808d,
    0x08c09d09008709808d,
    0x0920aa09708909009f,
    0x0920a3097090089098,
    0x0920a3097090089098,
    0x0990aa097090089098,
    0x09809000001900009c09109309709f082096094,
    0x0a109d09609208308c0aa08209809b,
    0x08309209c09109708c09609b,
    0x0920a808a0aa08c08709609b,
    0x09309d08209009808d,
    0x0900a80830aa093082096094,
    0x0920a408909009f094,
    0x0900a809c09b08d09709608b,
    0x0960a209f09d0920890a408c083,
    0x18700008700004e01b00018c08c18a08a1850851820821a30a300005800008c0830980920a408909f09b,
    0x0900aa09e09b089098,
    0x09109208308c09d08d,
    0x09f09008a08209808308c09d08d,
    0x08c0920aa08709808d,
    0x09108a0930aa09208709609b,
    0x08c09d09008709808d,
    0x1a90a919109118c08c18b08b1a30a300005800008c0830980920aa08909f09b,
    0x09009c09708909808d,
    0x1a90a918b08b18a08a1870870a70000300000a609609008a09a0aa08909f09b,
    0x08d09d097090089098,
    0x09109208c08b09d08d,
    0x09509709008709808d,
    0x0990910a908409209d,
    0x09009c09708709808d,
    0x0840920aa08c09d08909808d,
    0x19f09f09209109000006100009008709c09b097098,
    0x0aa0910900a8098082,
    0x0a00940930aa0a8082,
    0x0aa0a209809408d083,
    0x0aa0910900a5098083,
    0x0aa0a50a608208309408d,
    0x08c0970930aa0a6083,
    0x0940a20970a609b083,
    0x09309208d0910a509a08e09b083,
    0x08e09c0900990a6082,
    0x0930970a008e08c0a6082,
    0x09708e0900990a6082,
    0x09009409c0990a6082,
    0x09d0930a008e08c0a9082,
    0x09708e0900990a9082,
    0x08e09c0990a409608d0a9082,
    0x0960970a10990a9082,
    0x09c09e0a008e08c0a6082,
    0x09009a09c0990a6082,
    0x0970a10900990a6082,
    0x09709009f08e08c0a6082,
    0x08e09c0960990a6082,
    0x08e0a60a20990a40a309008d082,
    0x09708e08f0920960990a6082,
    0x0a308208309a09c096099,
    0x09c0970900a008e0a109909208f08c082,
    0x08f0970a10a009308c082,
    0x0a009409c0990a6082,
    0x09f08d09708e0960990a6082,
    0x09d0860950a10830900990a6082,
    0x09709308e0a008c0830a6082,
    0x09708f08e0830900990a6082,
    0x09008d0a708e09709f0a008c0830a9082,
    0x09908f09f09c09609309408c0830a9082,
    0x09708f08e0830900990a9082,
    0x09309108e0860a009c08d0990900830a9082,
    0x1a20a20a500007600008609409c0830960990a9082,
    0x09c0940a408e0a008c0830a6082,
    0x09a09708f09c0830960990a6082,
    0x09009609309108e082,
    0x09b09609009308c082,
    0x0900a209609308e085,
    0x09009f08f0820a008c,
    0x09009308e08f08908c,
    0x08408209d08e09209909508c0a6083,
    0x09309108e0960a509208f08c082,
    0x08f08c090096093082,
    0x08208f0a009c096099,
    0x08f09508c0a608e082,
    0x0990950930900aa08c0a608308508e,
    0x0970a1096090093082,
    0x09c0990a6096090093082,
    0x0920a1082096090093,
    0x09509408f08c0a3082,
    0x08e09508c090093082,
    0x09008309609309108e,
    0x08f09009f09108e085,
    0x09809c09a09608c0930a3085082,
    0x0a009008e09309508c082,
    0x09409609009308908c,
    0x08f0900aa09a08908c,
    0x09509408f08c0a3085,
    0x0a009108f08e08c0a3096093082,
    0x39319308f28208200029309318f38218200006602c0001980981880881860861a80a819109100004f00009b08e09108f08c0a3096099083082,
    0x0950a609909408c090093083,
    0x09408c090096093083,
    0x08e08f08908c090093,
    0x0a608208309a09c096099,
    0x09009709609308e083,
    0x09309208f08c0a308e085,
    0x09f09508608209309c0980990960a308e083,
    0x18908900000018808808a0000001a20a200005c05403e0000a008b08209b0980a609709609308e,
    0x09e09409009909508c083,
    0x0940900a509508f08c083,
    0x08e0900a508f08908c,
    0x09f09008d0a60a008c083,
    0x08909509009e09a08c,
    0x08e08f09009308908c,
    0x0960aa09008d0a908908c,
    0x08f0a309409508c083,
    0x09a09009909508f085,
    0x08e08c08f082095092,
    0x0a409c09409908c092082,
    0x08e0a009c09f092082,
    0x08c09c08a099095094,
    0x09309708e0a30820830a0,
    0x09c0a4082083091094092,
    0x0a90a609008f08c085089093,
    0x1950950000560000860890990930920a009608e0a9082,
    0x09009a0a20950920a408d082,
    0x1a70a708a0000540000a109609808f08d08309209909009308c,
    0x09909f09308e0890a0,
    0x09509808408e0a0092,
    0x08d099093090095085,
    0x08e0a509c099085095,
    0x08d09009508509908f,
    0x08d099093090095085,
    0x09908c08f082095092,
    0x1890891880881850851830831a40a400003e00008c08409f0a609508208e09b092,
    0x08e0a50a9099089085090092,
    0x09608f099085095092,
    0x08d09309f099096082,
    0x09308e0900a008d0a2092082,
    0x18c08c00003d00009409108d09f09209508f08209c,
    0x08209608c093095090,
    0x1820820a90000001880880a400007903000008e08409008f0a00990a2092093083,
    0x08f09009f099096082,
    0x0920a309909f093086] = some [] := by
  decide +kernel

-- p = 83, a1 in [14, 16], 319 certified tuples
theorem c7 : mainCheck 83 14 3
    [0x08d08f08209509208e,
    0x08d09509108f08208e,
    0x08c09008d0a608208b08e,
    0x09d0a009308c0a90a70a4082,
    0x08709b09409509208e08d0a6088,
    0x08e08b08909b0990a9088097,
    0x09d09609908c0a40a90a108d082,
    0x08f09409d09008d082,
    0x09a09c0a60a708d082,
    0x0960a109a09d08209008d,
    0x09c0a60a709008a08d,
    0x09409a08909709608d,
    0x09508409c08e09b08d,
    0x09908f0840a908308209509d08c09808e,
    0x09608d09408309508c08e,
    0x09109609009808208e,
    0x08f08c0a1090093082,
    0x09b0960aa09a08908c,
    0x0910a309609308208e,
    0x08f0a40a90a308c085,
    0x0a10a008d08309a09d,
    0x08f08c0a709008a093,
    0x0a108d09408309508e08c,
    0x08f09908209509208e,
    0x09d0840950910a10820a908e09e08b,
    0x08d08f08209509708e,
    0x09a08d08b0a608209509208e,
    0x08d09509c0a00910a609e082,
    0x09009309109b08e08208d08b0a6088,
    0x09008208d0a609209b09908b,
    0x0990a608209509708e,
    0x1a10a108a00004c00009909009508e09a09d08b0820a60a008c,
    0x09408209209b08d090098083,
    0x09008f08d0950a608208b09708e,
    0x08c08f09e09509209b098083,
    0x0aa09008d08b09509408c0a009d083,
    0x08d09408209509208e,
    0x09909a0a608208b09208e,
    0x08e08c09409d08d090098083,
    0x0a108d08408309809509208e,
    0x08d09d08c0a608509509208e,
    0x09508f08d08408e0a009d08c090098083,
    0x08d09408509509208e,
    0x08d0a908f08b08509509708e,
    0x08e09e09409109509d088,
    0x09509408409009708d09b098088,
    0x08d08808f09509208e,
    0x09808d08509a0830840a609b09909509708e,
    0x09408f09a08409c08d,
    0x09008908c09b09608d,
    0x09308f0a30820a908e08808c,
    0x0a009008208e09809a08c,
    0x08f08b0830820a909e0a308a09908c,
    0x08c0900960a7093082,
    0x0930a70a008e0820990830a908908c,
    0x0940840990960930a908e08808c,
    0x09c08a08608308e09408c0a608d08b,
    0x08e0950a808a09008d,
    0x0a10a70890a809a08a08c08d,
    0x09209009408e08c08b0a608808d,
    0x08c0980990a609a09d08d090082,
    0x08f08c0a1082090093,
    0x09b09309a09008c0a709808e082,
    0x0940960aa09a08908c,
    0x08f0900aa09a08908c,
    0x0a60a108909509c08e09808c088,
    0x08f08c0a7082083090093,
    0x09a08c09508e09209008d083082,
    0x09609409d09008d083,
    0x08f0940a808a09008d,
    0x08f08c0a709008a08d,
    0x09409509209b08d083,
    0x09409a09708e0a6083,
    0x09408a09a09608d08c,
    0x08e09b09608d08908c,
    0x0960900aa0a908908c,
    0x08808f09709609008d,
    0x09408f09a09208e083,
    0x0a90940900960aa08c083,
    0x09608409409a08d08c,
    0x08f09308408d0a308b0a908308c,
    0x09409708209008f08e08509109f,
    0x09c08809908f08e0950a0089,
    0x09a09d08908e0a0097,
    0x08f08e0a0082095092,
    0x09208e09b099088094095,
    0x08e091094085095092,
    0x1a40a40000600000950a909909b09d088097,
    0x0a10a009a0900a209408d092082,
    0x09609009908d09409a092082,
    0x09009a08a099095094,
    0x0950a108208309009a08d,
    0x08c09c09409208a08d,
    0x08209c08e096099097,
    0x0820a709408a09609708d,
    0x09009309108f08208e,
    0x0930a90920a308208e,
    0x08d09508f08c08e082,
    0x09a08309d08f08e09008509f091,
    0x09509309108f08208e,
    0x09c0920a809808208c,
    0x0910aa09209a08208e,
    0x0a509c0930850a009a08e,
    0x08409009808f09108e,
    0x09c09009308f09108c,
    0x08f082097095093091,
    0x0a108c08209a09109b09209008909f,
    0x08f09009309108208e,
    0x09809009509308e0a0085091,
    0x09108309a09209008c08208e093,
    0x09009609309108208e,
    0x19109109409000003500009c09b08f08e08309109309209508c082,
    0x0a108209408c096097090089093,
    0x08d09209509108208e,
    0x09109a09308f08208e,
    0x0890850820000220000a608d08309d095091,
    0x1890890a908508200002200008209009609309108e,
    0x09c08508409a09308f08e,
    0x09709009f09d085091,
    0x08509c09209a09308e,
    0x09009808509108f08e,
    0x08e092090093085091,
    0x08509e0aa09c09b09d09a08c087,
    0x08509009309108f08e,
    0x08209709509a08509608e09109f,
    0x09209009309d0820a0,
    0x0910a309408e09508f09a082,
    0x09d08408308209508c0a609208e09e08b,
    0x08c08300018c18300003701a0001900901880881870871840840a40000300000840a608c09508209208e,
    0x08e0a108f08d08209a094,
    0x09a08f08b09508e094,
    0x08f0a308209a09108e,
    0x08d09d08209a08c097,
    0x0a009c09a0a709509209408d082,
    0x08f09d09409a08308e,
    0x08f09508309209108e,
    0x08209c08d08e094091,
    0x08c08209c09109508d,
    0x0900910a608208609e09a,
    0x08e0900a80aa095082,
    0x09b0940a0085090093,
    0x08709b0960aa08e082097,
    0x18808808608508900001200008e08309e09d095091,
    0x08509408f09a09308e,
    0x0a00960a80a70aa082,
    0x0920900a80aa082083094,
    0x08e0900a20aa095083,
    0x0910a80900a20aa092083,
    0x09008c0a70aa082083092,
    0x09008808c08e09208d,
    0x09509008c0a708a08d,
    0x09708d09108e0a6083,
    0x0a509d09308f08c0a4082,
    0x1840840aa09100000f0000a709209108f08808d09909308e090085,
    0x0a509d09308f08c0a1082,
    0x08808a09409c0aa09e092090099082,
    0x09a0a20a60a108d082,
    0x1830830860aa0a000000700009a0a20a60a408d082,
    0x09d08f08c0820a109a08809208d,
    0x0a209a08c0a409508809208d,
    0x0990a708f08408209508c09d08e,
    0x09908d08408209008c09808e,
    0x0a609808408309909708b0a708208e,
    0x09908d08308209509b08c098,
    0x0840a40a108309909209808509008e,
    0x09908509f09608c098,
    0x08309909f08c091096098,
    0x0a909908f08409508e08c,
    0x0950900a009c09e082,
    0x18c08c09d00003f0000940a608e0a308d08209e,
    0x08f0a709909509c08409208e,
    0x0950820a109a093090089097,
    0x09e09909508409708e,
    0x09e08c09808209509209b,
    0x09e0a708f09508409708e,
    0x09e0990a90a509d08c084,
    0x09309e09909509d091084,
    0x09509308408e09b097,
    0x08f08b09509208e090,
    0x08f08b09509208e090,
    0x08c08209608d098090,
    0x09209b08d088098090,
    0x09808209e09909008e,
    0x08309708d09809008e,
    0x08d08809409209008e,
    0x09a08308809209b08d098,
    0x08c08209608d098090,
    0x09809e09908509008e,
    0x09509209b08d083098,
    0x08c09e08d083098090,
    0x09e08c09809509208509009b,
    0x08309a09108e08d098,
    0x08c08f09e09509209b098088,
    0x1940940000300000990840a409008a0a608309208e,
    0x09809e08508e099090,
    0x09108809809e099090,
    0x08c08508e08d098090,
    0x09208208e09909e090,
    0x08f08d0a90a509709808c089,
    0x09108f00004300009609308e0a30a109e09808d082,
    0x09c0a10a609809a093091082,
    0x09108f0000430000a10900a409e082,
    0x09c0a60990a308e09808d082,
    0x09a09c09508f0000430000a90820880a408a09809e,
    0x0860a909a0a209408409c09308d082,
    0x0830990a009c09809e,
    0x18a08a00005600008f08a09009e09809609708c0a1082,
    0x09f09809709a09308c0a1082,
    0x08f0830a40a308c08a098096,
    0x08e09c0a708b098096,
    0x08f09c0930a609508c08e082,
    0x08d09908f097082093,
    0x08809509d09809e099,
    0x09109809309608d090082,
    0x09409e08a09b09908c,
    0x09308e0900880aa09808908c,
    0x08f08209309009a08c,
    0x08f08209309009a097,
    0x09309f09909809a097,
    0x0aa08c0880a109509d093082,
    0x09008d0830a108209a097093,
    0x0990a70980a108408308d08c08e,
    0x0940900980aa08408c,
    0x091099094085095092,
    0x0a009a09409208d082,
    0x1a40a418308318208208600004c00009c08809e08609a09209f0980a5082,
    0x28a08a08728308300038a18a18738318300002d00800018208208618308318a08a18f08f18908900002c00009809908c09c08f0950a508e09b089,
    0x09709a0930a008e09b08f085,
    0x09908f0a70a209b082,
    0x0920a409909308f08e09b085,
    0x0990a409308908e09b,
    0x09909f09308908e09b,
    0x28a08a28208200038a18a38218200003d01800018c08c18908918708718a08a18308300002c0000840a609f09909208509509b08e,
    0x09e09f09308e0890a0,
    0x0990a409308e08909b,
    0x0a009a09b09f09808c0a4082,
    0x08f0a0099085095092,
    0x0a609f09208d09408209c,
    0x0a208c09408e0900840a009c,
    0x0940a009b08f09108e09508209c,
    0x0a008e0000190000a50880a709909208f09509b089,
    0x18c08c1880881860861a40a418308319409418408400003800008408d0a208309608f09509c09b08e,
    0x18d08d00000009b08e00000018308300007504902000009b09008209c09909809f0920a5084,
    0x08e0910a90940950840a009c,
    0x09309b099082097095,
    0x08d0a508808f099095,
    0x09d09a09308908e0a009c,
    0x09508809808e0a0092,
    0x0a208c0a009208e094090084,
    0x09509808e0840a0092,
    0x09509008e0a909909b09808809c,
    0x09108d08808f099095,
    0x08d08909f09b094099,
    0x09f09609d099094084090092,
    0x08c08208d094099095,
    0x09a08e09008908c0a6082095097,
    0x09709a093089090095,
    0x0930a008e09b092085095,
    0x08c08708d094099095,
    0x09108f09409909c085095,
    0x09b09909008e095087097,
    0x0820a60930a409908f09508909209b,
    0x09a08309308e09b097,
    0x0a409909f0900830980a509d09508509b097,
    0x0a408f09509308e0890840a009c,
    0x0a00990a70a2092082,
    0x1900900a609f09908e00001900009809b082095092,
    0x09a08309308e09b092,
    0x19509509908e00004900008e0a20830a5098085090092,
    0x08e0930a0085095092,
    0x08c09a09409308509508e0a009c,
    0x09208e09b088094099095,
    0x09608c09408f099085095092,
    0x08f0a709909809509208909b,
    0x09b08e00004900008d09508e0920930890a0,
    0x08e091094087095092,
    0x19409418c08c1880881840841830831a40a400003000008c08409a0a609508209b09208e,
    0x1880881850851840840a80000200000a709109308f09a09508208e09b092,
    0x08209a09308e09b097,
    0x18f08f0000001960960000001890890a300007d03002c00008d0a508e0a20870920a6099090084,
    0x09108d099088094095,
    0x09509308e0840a0092,
    0x08d0a0099094085095,
    0x09908c0aa09f0a009d085084090092,
    0x0990950900aa08709808c0a908909b097,
    0x09108e08c094085095092,
    0x0a909208d09308e0840a0,
    0x08e091094085095092,
    0x0900990a00940960a908909b09c,
    0x08e091088094095092,
    0x08509909f09d0a009c,
    0x09708209a09408f08d,
    0x08209a09209408f08d,
    0x0a00a909a09408d082,
    0x0aa09a08c0990a7095082,
    0x09a0870a2095088092094,
    0x0a009c0a40a2092082,
    0x0940a009a09508d082,
    0x0aa0a209409208d082,
    0x08e0930a80aa095082,
    0x18d08d00003d0000990a30930920a80aa082,
    0x09908d09209e0a80aa082,
    0x09408209308e096097,
    0x08e0a009a09208d082,
    0x0a30930a80aa0a7082,
    0x08d0aa0a10a2092082,
    0x0920a009a09408d082,
    0x09a0a009409208d082,
    0x0aa09f0a70a2092082,
    0x0a008809a09509408d,
    0x09a08e0830a009208d,
    0x0930a208508d09a0aa09408a095,
    0x09d08c0830a009f0820a408a092,
    0x0aa08509a09409208d,
    0x08e0850980a009a08d,
    0x08a0940860930850a80830aa082092,
    0x0aa0850a708209209a08d,
    0x0a009a08908808c09409208d,
    0x0990830aa0980a00a409a08d082] = some [] := by
  decide +kernel

-- p = 83, a1 in [17, 41], 166 certified tuples
theorem c8 : mainCheck 83 17 25
    [0x18c08c09d00003d0000a608f09d0940910a708e09e09c082,
    0x09a09109809c09008e08c082,
    0x18d08d00000018808800006f03000009808b08409e0820a209909009209f08f08e,
    0x09a08208f09d08c08e,
    0x08d09509309108f082,
    0x0820a908c08409909108e,
    0x08e08309808d095091,
    0x09a09d08209309108e,
    0x19309309d18c08c00000019309309d18c08c00003d03b00009408f08d09509709008e08209c,
    0x08f0990820a209008409208e,
    0x08e09f08f0a108d09408209c,
    0x08f0950a009c09e082,
    0x0950900a009c09e082,
    0x1a70000a700007f04100018c08c19b09b19409419309319009008300003f00009408f0910a709508e09c09e084,
    0x19609619309319009018d08d18c08c19d09d00003f00009408f0910a309908e09c09e084,
    0x19409419309319009018d08d18c08c19d09d00003f00009408f0910a309508e09e09c082,
    0x0a308608f0960900a90a709908e084,
    0x08309009708d09108f,
    0x08309909709508e09809e0a7084,
    0x08d0860a708809909d08c097,
    0x0950aa09008d086099097,
    0x08d0a608c0a408e09408209c,
    0x19309300000019309300002f01f00009408e08c09709508f08d08209c,
    0x0a609f09208d09409e09c082,
    0x0a808e0001a818e00007f04100019309319209218d08d18c08c09d00003f0000940a609109709008e08209c,
    0x08f08c0a109709109408209c,
    0x19309309d00001f0000940aa0920a308d09e09c09a082,
    0x0aa09f09108e09408209c,
    0x19309309d00003f00009408c0920a409508f08209e,
    0x08f08c0a109708d09408209e,
    0x0a609f08e08d09408209c,
    0x19309300001f00009408d0910a60a308e08209e,
    0x0a608f08e0a70a108d09408409e,
    0x19509519309318f08f18e08e18c08c19d09d00003f00009408c08e0a609708d08409c,
    0x0900a409408e09508f09a084,
    0x18c08c09d00001f0000940aa09109709209008409e,
    0x0aa0a308e08d09408409c,
    0x1860860a100000018c08c09d00004c03f00009509408d0970a00900a908f09a084,
    0x0aa09f09209109408409c,
    0x18c08c09d00001f00009408c0a90880aa09708d08609c,
    0x09608f0a709508e09408d08b,
    0x18c08c00000018808800005f0500000a409408f0890a50a308d08b09909708209c,
    0x08c09709608d098084,
    0x08f0840900a909709608609808d,
    0x09d0a009c0950920a7082,
    0x0a708f09209108708b0a609809e09a08e084,
    0x08209009c09709209b,
    0x08209009c09709209b,
    0x08f08b0920a309508408e,
    0x08209009c09709208e,
    0x08c0820a708f09508409708e,
    0x08e09d0870910a109e095084,
    0x08308f09509208e090,
    0x08f0990a209c0a0084,
    0x08708f09509208e090,
    0x09209b099094090084,
    0x09109809c09008e084,
    0x09008808c09809208e,
    0x08c0820a609008409208e,
    0x09708f09909008e084,
    0x09108c09e094090084,
    0x09108809409209008e,
    0x0910820a009a0a609e095084,
    0x09709d09009208209b,
    0x09108c0820a609008409209b,
    0x08e0900a80aa095082,
    0x08c0820a609008409708e,
    0x08f0870a00990a709b082095,
    0x19409400002c00008409009508c0a608209709b,
    0x0a00960a80aa0a7082,
    0x19609600007000009108b0860aa08d0a0082095,
    0x08e08a0830a50900a0082092,
    0x08e08a0aa08d0a0082092,
    0x18808800002c00009108409a0aa09008209209b,
    0x09109d0920850a0090,
    0x18808800002c0000950910900840aa09a08209708e,
    0x1880880a400002c0000840aa08c09508209209b,
    0x1940940a400002c00008c0840a708e09b09409d09a097093083,
    0x1940940a400002c0000840a609109508209208e,
    0x1940940a41880880000001940940a418808800002c02800009008c0840a609a08209208e,
    0x08e08c08709a09e0900840a6083,
    0x09008c0830a609808409208e,
    0x0990830a609a09208f09008408e,
    0x08e09b09209808c09e0900840aa083,
    0x08c0850aa09508409208e,
    0x08c0830a208f09008409708e,
    0x09a09208e0910870aa09e090084,
    0x1940940a400005800008c0840980aa09a08709709b,
    0x19a09a18c08c1880881840841830831850850000580000840830a609008f08c09208e,
    0x1880880000580000840830a209a09909809709b,
    0x09209108d08e094095084,
    0x08c08409109d09c0a0,
    0x09c09108d09b09208f0a20a109809e082,
    0x0960a50a109408f08d09808e09109f09a082,
    0x0a609108f08d0a409f09908e09409a084,
    0x09608e09f0a109808f08d084,
    0x1970970000001a20a200000018908908700006c05805600008809609c0a70a508e09408f08d082,
    0x19d09d00007f0000910a809e08f0a108c082,
    0x09508e09809c09a082,
    0x09308f09109c09a084,
    0x08c09a09708f091084,
    0x08308209a08c09308f091,
    0x08f0a108c0a409e082,
    0x09408d09e09c09108f082,
    0x0930820a508f09108409809e,
    0x09e09508f08d09a0a408c086,
    0x08309d0a009c09809e,
    0x09508e09008f0a10a009409a082,
    0x09908f0950880840a009409a,
    0x08f0a10900a009a086,
    0x09508d08a08308c0930a909108f09409a082,
    0x08d09c0a009509e08f091082,
    0x09108f09f09e09508e09409a086082,
    0x09608e09f08f091086,
    0x0900a608809308f091,
    0x0a009c09d08e08f09109808409e,
    0x0a009508e09809c09a086,
    0x08309d0a009809c09a,
    0x08c0a509409309c08f09109e084,
    0x08f09508e09409a084,
    0x0830990a009809c09a,
    0x08c09a09708f091084,
    0x08308209608c09308f091,
    0x09108e09409c09a084,
    0x0910a308e09408f08d09c09a084,
    0x0870990a009c09809a,
    0x2990991a538d18d0003991990a528d08d00007f06100019609619309318d08d19b09b19009000001f00009909709408e08c09c08209a09108f,
    0x0a508c0980930a1082086096,
    0x09109409c098096086,
    0x0a009409c09809a086,
    0x09009708d09108608f,
    0x0950a009e09108f082,
    0x0a108d09309109608e08f0a7082,
    0x09508308e09808d091,
    0x08e09808d09108f086,
    0x0830a009a09c09608208f09f,
    0x09009809e08709608c097,
    0x08f08209009a08c097,
    0x0830a80900a00000070000930a30a509808d0a7082,
    0x09009909f09a08e086,
    0x08309009a099097091,
    0x08d09108e0a30a7086082,
    0x08f08e08809409d0900990930860a2082,
    0x08c09708f093095084,
    0x08f08e0a70950910a6086082,
    0x08f0820a008d095091,
    0x09009a097093091086,
    0x18f08f0000790000930a409508e0aa0a7086082,
    0x08e08309809508d091,
    0x08e08709809508d091,
    0x08e0980a6082086095099,
    0x08e0900a80aa095082,
    0x0820a709b08c09108308d095,
    0x0950830920880a009708d08e091,
    0x0a00930a80aa0a7082,
    0x08c0970980aa08b0830a3085,
    0x09b08609409209d093,
    0x0aa0900880a708c09108308d095,
    0x0920900a508a0910860980aa082,
    0x0aa0930880a708c08e08a095,
    0x09d09409a09308e086,
    0x0930920860a50850a3084097091,
    0x09109409c0aa0a9086,
    0x09409209109d09e0a709308c08d083,
    0x08f09509c08309208e,
    0x08f08a09508d09108e] = some [] := by
  decide +kernel

-- p = 127, a1 = 1, a2 in [1, 5], 0 certified tuples
theorem c9 : mainCheck2 127 1 1 5
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 1, a2 in [6, 11], 0 certified tuples
theorem c10 : mainCheck2 127 1 6 6
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 1, a2 in [12, 21], 0 certified tuples
theorem c11 : mainCheck2 127 1 12 10
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 1, a2 in [22, 63], 0 certified tuples
theorem c12 : mainCheck2 127 1 22 42
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 2, a2 in [2, 6], 5 certified tuples
theorem c13 : mainCheck2 127 2 2 5
    [0x38b18b08f28608600028b08b18f38618600006703400019109118808818508519a09a18b08b0000560000b10a509108909f0960ab0ba087,
    0x38b18b08f28608600028b08b18f38618600002701400019109118508518b08b18808808319a09a00003600009c08d0ba09f0870ab0980a90960b8089,
    0x38b18b08f00028b08b18f00006705400019109118808818608619b09b18b08b0000360000a60b10890910ab0bb09f087,
    0x39419409d28b08b00029409419d38b18b00005602e0001a10a118f08f1890891b30b31950950000790000a10980990920910bc0ab0aa08d08c,
    0x39419409d28b08b00029409419d38b18b00005202a0001a10a118908919509518f08f0841b30b30000790000a109a0990bc08c08d0ab0aa092091] = some [] := by
  decide +kernel

-- p = 127, a1 = 2, a2 in [7, 13], 1 certified tuples
theorem c14 : mainCheck2 127 2 7 7
    [0x39519509d00029509519d00005602e0001a10a118f08f18a08a1b50b51950950000790000ae0980910a10aa0bc08d08c] = some [] := by
  decide +kernel

-- p = 127, a1 = 2, a2 in [14, 26], 3 certified tuples
theorem c15 : mainCheck2 127 2 14 13
    [0x0940960b30ae08b095,
    0x09309509108c097094,
    0x0930aa089091097095] = some [] := by
  decide +kernel

-- p = 127, a1 = 2, a2 in [27, 63], 2 certified tuples
theorem c16 : mainCheck2 127 2 27 37
    [0x38e18e08c28208200028e08e18c38218200006703400019209218608618508519f09f18e08e0000560000920b80910890ad09a0930be082,
    0x0b809308909909109208d0c009d082] = some [] := by
  decide +kernel

-- p = 127, a1 = 3, a2 in [3, 7], 20 certified tuples
theorem c17 : mainCheck2 127 3 3 5
    [0x0ae0990870890a60b10ab0a0096085,
    0x0ad09e0940a308709c0850ab0960b8089,
    0x0a60bb0850b10890940ab0a2,
    0x09709608a0950ac0a0,
    0x09709608a0950ac0a0,
    0x0970960890950ac0a0,
    0x0970960890950ab0a1,
    0x0970960890940ac0a0,
    0x0970960890950ab0a1,
    0x09708a0960940ab0a0,
    0x09708a0960940ab0a1,
    0x0970890950960ab0a0,
    0x0970890960940ab0a1,
    0x0970890950960ab0a0,
    0x0970960890940ab0a1,
    0x19200009200006a05300019b09b19409418b08b18a08a18608608200003c0000ab0910960aa0890a60b509f087,
    0x0960970920ac09f087,
    0x0bc09c0910ab09f087,
    0x0960970930ab09f087,
    0x0960ba08708809b0950ab] = some [] := by
  decide +kernel

-- p = 127, a1 = 3, a2 in [8, 14], 2 certified tuples
theorem c18 : mainCheck2 127 3 8 7
    [0x0a30a50a40a108809d,
    0x0900930910aa0a109d] = some [] := by
  decide +kernel

-- p = 127, a1 = 3, a2 in [15, 28], 0 certified tuples
theorem c19 : mainCheck2 127 3 15 14
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 3, a2 in [29, 63], 2 certified tuples
theorem c20 : mainCheck2 127 3 29 35
    [0x0970880b40910940ac0aa09908a0a109f082,
    0x3a61a60b82940940002a60a61b839419400007d0410001910911a90a91a20a219d09d08719c09c00003d0000940920970990aa0a80a40a20a30a1088] = some [] := by
  decide +kernel

-- p = 127, a1 = 4, a2 in [4, 8], 15 certified tuples
theorem c21 : mainCheck2 127 4 4 5
    [0x09e0bc09c0b7096085,
    0x19018600009008600004e03900019109118f08f1880881860860b60000760000af09108e09b0b80850a0096,
    0x0ae0990860890a60b20850a2096,
    0x0ae0a60b10a1096085,
    0x0ae0a70b10a0096085,
    0x0ae0990860890a70b20850a1096,
    0x0ae0a70b30a00ac085,
    0x0ae0a60b10a10ac085,
    0x0ae0a60b10a00ac085,
    0x0b30ae0a60870990a10ab,
    0x0af0a60b10a00ab085,
    0x0af0b80b10a10ab085,
    0x0ae0a60b10a1096085,
    0x0ae09908608e09a0b70850a0096,
    0x09509c0a50a70a6088] = some [] := by
  decide +kernel

-- p = 127, a1 = 4, a2 in [9, 16], 1 certified tuples
theorem c22 : mainCheck2 127 4 9 8
    [0x0be0930830970aa09908c0a8098] = some [] := by
  decide +kernel

-- p = 127, a1 = 4, a2 in [17, 35], 4 certified tuples
theorem c23 : mainCheck2 127 4 17 19
    [0x09109d09b09a086095,
    0x09409308e0a609d097,
    0x0a00980960a10b80970910860aa,
    0x0a50990850960980940870920a1] = some [] := by
  decide +kernel

-- p = 127, a1 = 4, a2 in [36, 63], 2 certified tuples
theorem c24 : mainCheck2 127 4 36 28
    [0x38e18e28508508c00028e08e38518518c00006503200019f09f1950951860861850850871b50b50000560000920910860ad09a0930be0850bb082,
    0x0b80860850a509a0930af0a708d0c0082] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 25 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c3 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c4 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c5 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c6 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 17 with hc | hc
    · exact LR8.leaf LR8.c7 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c8 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · have ha1 : a 1 = 1 := by omega
      rcases Nat.lt_or_ge (a 2) 6 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 22 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 7 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 27 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 8 with hd | hd
      · exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 29 with hd | hd
      · exact LR8.leaf2 LR8.c19 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c20 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    have ha1 : a 1 = 4 := by omega
    rcases Nat.lt_or_ge (a 2) 9 with hd | hd
    · exact LR8.leaf2 LR8.c21 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 2) 17 with hd | hd
    · exact LR8.leaf2 LR8.c22 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 2) 36 with hd | hd
    · exact LR8.leaf2 LR8.c23 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf2 LR8.c24 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH2

namespace ChildH3
/-!
# Eight lonely runners: the prime sieve on 127 (a1 5..12)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 127, a1 = 5, a2 in [5, 10], 3 certified tuples
theorem c0 : mainCheck2 127 5 5 6
    [0x09e09d0a0089096093,
    0x0850990a109209709f,
    0x0930a40a109b085095] = some [] := by
  decide +kernel

-- p = 127, a1 = 5, a2 in [11, 19], 5 certified tuples
theorem c1 : mainCheck2 127 5 11 9
    [0x0930af0960940890ad,
    0x0850a60950af0a809a,
    0x0960a308d0980af093,
    0x097085094093092091,
    0x097092095093085091] = some [] := by
  decide +kernel

-- p = 127, a1 = 5, a2 in [20, 63], 0 certified tuples
theorem c2 : mainCheck2 127 5 20 44
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 6, a2 in [6, 11], 4 certified tuples
theorem c3 : mainCheck2 127 6 6 6
    [0x0960990850a809c093,
    0x0910a20860a80a0096,
    0x09b0a50990b5098097085,
    0x0940930910a409b09a] = some [] := by
  decide +kernel

-- p = 127, a1 = 6, a2 in [12, 21], 4 certified tuples
theorem c4 : mainCheck2 127 6 12 10
    [0x09d0a308d0980a4093,
    0x0940a70900a809309d,
    0x0b109c0950870b00a6,
    0x09509e0ae09c099085] = some [] := by
  decide +kernel

-- p = 127, a1 = 6, a2 in [22, 63], 9 certified tuples
theorem c5 : mainCheck2 127 6 22 42
    [0x08409c0970920a809d,
    0x0940a70990a80ae084,
    0x0ae09f09709b099084,
    0x1b40000b400004b02800019109119209218e08e18808818608608400006e0000b109909309b0850be0a0082,
    0x28208208c00038218218c0000670340001920921860861850851b20b219f09f0000560000990920860910b009a0930bb082,
    0x0850b008d0920990ba08209d,
    0x0a209309e08f09d096,
    0x0940af09109d0a7085,
    0x0910ae0a50980af086] = some [] := by
  decide +kernel

-- p = 127, a1 = 7, a2 in [7, 13], 1 certified tuples
theorem c6 : mainCheck2 127 7 7 7
    [0x09b0aa09209709009f] = some [] := by
  decide +kernel

-- p = 127, a1 = 7, a2 in [14, 25], 9 certified tuples
theorem c7 : mainCheck2 127 7 14 12
    [0x28708708300038718718300004e0280001b60b61960961920921910910931a90a900006b00009609b09709109d098094087084,
    0x0b50990ab0860aa0980a9,
    0x0ab09c0950870a9098,
    0x0980a00a2096099085,
    0x1b50000b50000660140001b20b219709719609619409419109109300007700009909609509709409b0920b3087084,
    0x09d09109b0970960b80840870aa,
    0x0ab0a909f0820a20ac099,
    0x09a09709e08d099093,
    0x08b0970980a3093099] = some [] := by
  decide +kernel

-- p = 127, a1 = 7, a2 in [26, 63], 1 certified tuples
theorem c8 : mainCheck2 127 7 26 38
    [0x09709a0ae09808a093] = some [] := by
  decide +kernel

-- p = 127, a1 = 8, a2 in [8, 14], 3 certified tuples
theorem c9 : mainCheck2 127 8 8 7
    [0x0990860830aa0920b609408d09d,
    0x0950940840ad0930a4,
    0x0950970980a5089091] = some [] := by
  decide +kernel

-- p = 127, a1 = 8, a2 in [15, 28], 4 certified tuples
theorem c10 : mainCheck2 127 8 15 14
    [0x0ae09f09c0970a20a309b,
    0x0930ae0a50a308e09b,
    0x0ad0a40a309e093083,
    0x09508a0910a509d09b] = some [] := by
  decide +kernel

-- p = 127, a1 = 8, a2 in [29, 63], 3 certified tuples
theorem c11 : mainCheck2 127 8 29 35
    [0x0a70970980a50a3091,
    0x0c008708409c0980930920950a6,
    0x0ad09509c0bd09d083] = some [] := by
  decide +kernel

-- p = 127, a1 = 9, a2 in [9, 16], 0 certified tuples
theorem c12 : mainCheck2 127 9 9 8
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 9, a2 in [17, 35], 2 certified tuples
theorem c13 : mainCheck2 127 9 17 19
    [0x09409f0990a80ae084,
    0x09e09408c09f093091] = some [] := by
  decide +kernel

-- p = 127, a1 = 9, a2 in [36, 63], 0 certified tuples
theorem c14 : mainCheck2 127 9 36 28
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 10, a2 in [10, 17], 3 certified tuples
theorem c15 : mainCheck2 127 10 10 8
    [0x3b51b52910910a70002b50b53911911a700004f0190001940941920921910911820820931af0af0000570000980920950970910b20960b8085083,
    0x09a0b2085084091092098,
    0x09509209b0ba09a0b109609c085083] = some [] := by
  decide +kernel

-- p = 127, a1 = 10, a2 in [18, 41], 4 certified tuples
theorem c16 : mainCheck2 127 10 18 24
    [0x0a20001a200006605300019c09c1870871860861830831840840000380000b20940970a70ae0aa09c098089,
    0x09909d09809108c097,
    0x08309709309a091098,
    0x0b009209c0bd09d083] = some [] := by
  decide +kernel

-- p = 127, a1 = 10, a2 in [42, 63], 0 certified tuples
theorem c17 : mainCheck2 127 10 42 22
    [] = some [] := by
  decide +kernel

-- p = 127, a1 = 11, a2 in [11, 19], 13 certified tuples
theorem c18 : mainCheck2 127 11 11 9
    [0x0ad08b0b80a009b083093098,
    0x0ab0830be09b08b0930af,
    0x0950940890ad09e098,
    0x09b09509a08f0ad098,
    0x0840b209609409108b0a9098,
    0x08b0860960b20840ad09e098,
    0x09f0950840ad093098,
    0x08309b0950ad093098,
    0x18a18400008a08400004c01700019509519009018b08b1840840b500005e0000b20ad0a109109408309e098,
    0x09b0950840ad0a90a4,
    0x0940950a90af0840ad,
    0x0b208b0ac0940910a40930980ad084,
    0x0960940890ad0930a4] = some [] := by
  decide +kernel

-- p = 127, a1 = 11, a2 in [20, 63], 6 certified tuples
theorem c19 : mainCheck2 127 11 20 44
    [0x0a00930a409209808409c0ad,
    0x08309c0920970ad0a2,
    0x0920990a10850a2095,
    0x09409109d087098095,
    0x0930a10880a2092098,
    0x0980ad0a008309b095] = some [] := by
  decide +kernel

-- p = 127, a1 = 12, a2 in [12, 21], 4 certified tuples
theorem c20 : mainCheck2 127 12 12 10
    [0x0960a308d0980af093,
    0x0960a309308d0980a4,
    0x0b109c09508e0a9098,
    0x0950980ae0a8099083] = some [] := by
  decide +kernel

-- p = 127, a1 = 12, a2 in [22, 63], 18 certified tuples
theorem c21 : mainCheck2 127 12 22 42
    [0x09509409d0ae0840ad0980a40b4088,
    0x0910990850a30a109e,
    0x0960a308d0980af093,
    0x0960a309e09808d0a4,
    0x09b09509d0a30840ad0980a4093,
    0x0960a308d0980af09e,
    0x0960a309309808d0a4,
    0x0960a309808d0a4093,
    0x0960a309e09808d0a4,
    0x09d0a309808d0a4093,
    0x09d0a309808d0a4093,
    0x08309c0920970a809d,
    0x0a70a40910a10a90a8,
    0x09409f0990a80aa084,
    0x09f0970930aa099084,
    0x09d09408e09209a096,
    0x09109509d08409a093,
    0x0ad0980990bd09d083] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 11 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 22 with hd | hd
      · exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · have ha1 : a 1 = 7 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 26 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · have ha1 : a 1 = 8 := by omega
      rcases Nat.lt_or_ge (a 2) 15 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 29 with hd | hd
      · exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · have ha1 : a 1 = 9 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 36 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · have ha1 : a 1 = 10 := by omega
      rcases Nat.lt_or_ge (a 2) 18 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 42 with hd | hd
      · exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · have ha1 : a 1 = 11 := by omega
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c19 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    have ha1 : a 1 = 12 := by omega
    rcases Nat.lt_or_ge (a 2) 22 with hd | hd
    · exact LR8.leaf2 LR8.c20 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf2 LR8.c21 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH3

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
