import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1
import Mathlib

section RedScope
-- Credit: @jleguina

/-!
# Eight lonely runners: case split of the prime sieve

Reduction of step
`LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1`
(the sieve of Rosenfeld, arXiv:2509.14111, with the setup of Trakulthongchai, arXiv:2511.22427,
for the primes 79, 89, 97, 103): each hypothesis is the same lonely-time statement for
sorted residue tuples `a` (with `a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) on a range of the prime `p`
and of `a 1`; the ranges cover the step, so `main` is a case split.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 79 ∧ 1 ≤ a 1 ∧ a 1 ≤ 39 ∨ p = 89 ∧ 1 ≤ a 1 ∧ a 1 ≤ 12) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H2 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 89 ∧ 13 ≤ a 1 ∧ a 1 ≤ 44 ∨ p = 97 ∧ 1 ≤ a 1 ∧ a 1 ≤ 16) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

def H3 : Prop :=
  ∀ p : ℕ, ∀ a : Fin 7 → ℕ, (p = 97 ∧ 17 ≤ a 1 ∧ a 1 ≤ 48 ∨ p = 103 ∧ 1 ≤ a 1 ∧ a 1 ≤ 20) →
    a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 p a hreg h0 hmono h6 y hy he1 he2 h8
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact h1 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact h1 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h2 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 17 with hc | hc
    · exact h2 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8
    exact h3 _ a (Or.inl ⟨rfl, by omega, by omega⟩) h0 hmono h6 y hy he1 he2 h8
  · exact h3 _ a (Or.inr (⟨rfl, by omega, by omega⟩)) h0 hmono h6 y hy he1 he2 h8

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
end RedScope

namespace ChildH1
/-!
# Eight lonely runners: the prime sieve on 79 (a1 1..39), 89 (a1 1..12)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 79, a1 in [1, 1], 0 certified tuples
theorem c0 : mainCheck 79 1 1
    [] = some [] := by
  decide +kernel

-- p = 79, a1 in [2, 2], 29 certified tuples
theorem c1 : mainCheck 79 2 1
    [0x38718708a28408400028708718a38418400006703400018b08b18a08a18408419109118708700005600009f09808b08609408e09b0a5085,
    0x38718708a28408400028708718a38418400002701400018408419109108218708718f08f1860860000360000920890a509608509b08f09a08e0a3086,
    0x18708700038218218f00028208208f00003a0130001850850821890891a50a519409418608600003602c0000a509b08909408408f09c09a08e0a3086,
    0x1870870000360000a609b08a08f08e09c0a3094085,
    0x0890a509508508f08e09b,
    0x08a0a509408508f08e09b,
    0x0890a509408508f08e09b,
    0x0890a509408508f08e09b,
    0x0890a509508508f08e09b,
    0x19109118808818608608200001e0000a509609408208b08e09a0a0086,
    0x08d0a008a08808e08c09a,
    0x38d18d09228708700028d08d19238718700005602e00019509518a08a1860861a10a118d08d00007900009509009108c08b0a609b09c089088,
    0x0880a509108309d08e08b,
    0x09a08f08b08a0a10860a309e08d08308e,
    0x38d18d09228708700028d08d19238718700005202a0001860861a10a108318d08d19d09d18b08b0000790000950900910a608808909c09b08c08b,
    0x18d08d00028308309d00038318319d00005a01300019509518908908319109118b08b18808800007904c00009d09e08909008709c0950a608b088,
    0x09208b0a409008209c08d,
    0x09a08e08c08f08708d,
    0x09d09c08c08f09f08708d,
    0x18d08d00007900009c08209309d0a709b09a08c089,
    0x08d08e08c08b0a408808f,
    0x08d08808f08e08c08b,
    0x08d0a208808909d09b09c,
    0x08b0a208608909d09b09c,
    0x08b0a208608909d09b09c,
    0x0a409108209e09d09b08d,
    0x38a18a08928208200028a08a18938218200006703400018c08c1850851830831a00a019309300005600008c0a308b08609e09108d0a8082,
    0x0910a608608909d09b09c,
    0x08b0a208608909d09b09c] = some [] := by
  decide +kernel

-- p = 79, a1 in [3, 3], 62 certified tuples
theorem c2 : mainCheck 79 3 1
    [0x09408e09b0a50920a4085,
    0x0990980870900a50a108b084094,
    0x1a20a200000018808800007c03c00008908609208d08a0a509b08e094,
    0x0960a50920a409b08e085,
    0x18708700003c00009b08408b0a50860980a1085094,
    0x08e09e0a40a1094085,
    0x08f08e08b09b095085,
    0x08f08508e08b09b094,
    0x08f08508e08c09b095,
    0x08f08b08e09b094085,
    0x08f08e08b09b095085,
    0x0960a509c0920a4085,
    0x09308e0990920a3085,
    0x18808800001c00008409309d08f08a0a50a3094085,
    0x08f08509c09808e0a008c084094,
    0x0a508709008b09b094,
    0x18808800005c0000a508f08708609a0a108508d09b094,
    0x19109100005c00009a09908e0860a108508c09b094,
    0x18708700005c00008408f08a08e09e0a3085094,
    0x0a608c0990a1094085,
    0x0a509508608508e08b09408f09b,
    0x08b08509b0a509508e084,
    0x08b09d00006700009e09a08b0a60940a408609c098092085,
    0x08c09b08e09009a09f09208a097087,
    0x08f09c09209808a095,
    0x08f09208b0a709b085,
    0x08f0a108608509b098095,
    0x09b09209808a0a5095085,
    0x08f09109009a086098,
    0x08f09009b0a5086098,
    0x08f0a108b0a709b085,
    0x09309108e09b086092,
    0x09308b09009c0990a2097087092,
    0x09008c09e09808a094,
    0x09108c09e08a094098,
    0x08d08a0a209408609a092,
    0x0960930980a1085095,
    0x08809308f08b08d09c,
    0x0960920a309c08f097095086,
    0x19609618c08c09b00003b0000a40a008d09e09a097092090088,
    0x09608d08709a098097092,
    0x09709609f0850a1095089,
    0x084094098097093092,
    0x1a60a600000019c09c00004003f0000840a50a40950a209b08b086092,
    0x18b08b00006f0000920860a109709609008c09d089093,
    0x08509009e097093092,
    0x18c08c00007700009808509208b09e09c091095089093,
    0x18c08c00007700008809509609209b090085093,
    0x09409108e09e086092,
    0x18b08b00005700008d09609509109b093092089085,
    0x18b08b00003700009609f0950a809b093092089085,
    0x09509409809608a093,
    0x09e0850880930a309208a09f082097,
    0x09b098097087092095,
    0x09208808409d0a308f0890a2086093,
    0x09709809209509609908c085,
    0x1a70a70000200000a208a09c08b09709b08c095092096,
    0x0a508700005600009709408508a0a20a10960a309308d083,
    0x0980920970940960a308a093,
    0x08c08609509309108e09808b08909c,
    0x08608f08c09c09a093091082,
    0x3981981a338d18d0002980980a328d08d00007d04100018b08b19009008519909919609619509500003d00008e08c08f09109c09a098096097095086] = some [] := by
  decide +kernel

-- p = 79, a1 in [4, 5], 95 certified tuples
theorem c3 : mainCheck 79 4 2
    [0x09818b00019808b00004e0390001a40a419009018a08a1840840a20000760000910900890a409e08509408e,
    0x09109408a09909008409c0a4083,
    0x08b09508e099090084,
    0x0920930a30a508e084,
    0x09909409c098090084,
    0x0950980a508908309b090,
    0x0930990900910a309b084,
    0x08c0970990900a4084,
    0x09608f0890850990910a408308e,
    0x09709a08f0a508408e,
    0x0910930920a208a08309b,
    0x0910900a508809b098,
    0x0910a209508f090085,
    0x0910980a508f084090,
    0x09d0930a209a099084,
    0x0950900a609a099085,
    0x0930a209c085099092,
    0x08e08c097092090085,
    0x0950980850a508f084090091,
    0x08c0940a209b092084,
    0x08d08a09409008e08f,
    0x09608b09209109909809509009a,
    0x09708d08409309809209b,
    0x08c09408e08709a08f09b091,
    0x19e09e00007b00009a09509009108f08b08408709b,
    0x28b08b19000038b18b09000007502300018b08b18308309318f08f19109118c08c00000019e09e00005703b00009009a08e09909609209108c087084,
    0x09108b09b08a09608f,
    0x0960a209c08509908f,
    0x09308609809b09c09008e08f,
    0x08708c08d09709008f,
    0x08c08d08a09709008f,
    0x0930a208f09108a094090,
    0x09708f09009108509b099,
    0x19f09f0000580000900a809209d09108e08609909a,
    0x09c09609908508f098,
    0x0980910950a808d09a09b084,
    0x09308809008e08f091,
    0x18d08d00005700009508509609e08e09c0a308f084,
    0x08b0820a20920900a608e0a8091085,
    0x09109e09d09b0a808d082,
    0x08609a08b09208d094,
    0x28208208f38a18a00038218218f28a08a0000650320001860861a00a008419309319009018508500005600008c08b08609e09108d0a80850a6082,
    0x09008408f08808d0a80980830a308a,
    0x18f08f18e08e18608618508508400002e00009e08209108409f0a809008f085,
    0x0990910a409408e083,
    0x0960990a109409b083,
    0x09d09909409108e0a4083,
    0x09d09a09709f0a5083,
    0x08e09709309008b083,
    0x09008e0a409308b083,
    0x09909409b092093084,
    0x09908309508e098091,
    0x08b09509c093090084,
    0x09108c09409d09b084,
    0x09e0910970a608b08f08608d095,
    0x0960820a60890850910a408308e,
    0x09108b0960a6095083,
    0x09208c0960a6095083,
    0x0960990910a408e083,
    0x0990a70910a4095083,
    0x0840a709908609109508c,
    0x09509009609308c083,
    0x0900960a509b08c083,
    0x09a09408909609309109508308c,
    0x08e093097099089090,
    0x09d08e0840a009408609608c,
    0x09d0910a3096084095,
    0x09d09808e09509a089090,
    0x08c0a6099090096094084,
    0x09309208409b08d096,
    0x09309f08409509608c,
    0x08b08309608f09508e,
    0x09008508b08d096093,
    0x09109e09d08309b08d,
    0x09908509409b092093,
    0x09609108408e09308c,
    0x08c09e09c08608d0a4082,
    0x09608a09909409108e,
    0x08f09508308e09408d,
    0x08d08308b09d08e094,
    0x08509d09308b09508308c0a4082,
    0x09609508909009308c,
    0x08509e08f08b09b08c,
    0x08b08708409b0a308f08608d08c,
    0x08c09408809008d08b,
    0x09109308b0a60a3088082,
    0x08f08c09409308308b,
    0x09408f09d083096095,
    0x09709409608d09508a08f09d,
    0x09408809308f08b08d,
    0x08208e08d09c09608b,
    0x09d09a08e09408f08d084,
    0x08c08809308f08b08d,
    0x08c08d08b0a30a8089091,
    0x08c09709a08909108d] = some [] := by
  decide +kernel

-- p = 79, a1 in [6, 7], 153 certified tuples
theorem c4 : mainCheck 79 6 2
    [0x0a20940a10a70a6083,
    0x09109509c09308809b092098,
    0x0960930a108809b098,
    0x09009b09909409208e098083,
    0x08409909609308508b0a108309b,
    0x08509509c09d092097,
    0x09d09809009408908e0a0083,
    0x09508709a08c09108b084090,
    0x09108c0a109a099083,
    0x1a30a318208208d00006700009f09008a08d0a7094098091083,
    0x08409309e091092098,
    0x0940a809309e098083,
    0x09a08509209609509009908f08308c,
    0x09308509109409b08c,
    0x08e0900930a409408f083,
    0x0a80a200001e0000a609e09608f08b09509309108e08c084,
    0x09309409208f09108608e08c,
    0x3a31a328b08b1980002a30a338b18b09800004f01900018c08c1a30a308d18208218e08e18b08b00005700008b0a20920a609008e0a0085083,
    0x08e08509e0940a509c09b08808c,
    0x09308808f09109208c,
    0x09a0a509109409c08509908c,
    0x08509509109409b098,
    0x09e09309f08809d09908f083098,
    0x09108b08c0a008508909409b,
    0x08e09d08c09209309409b08b083,
    0x09f09d0a5091097090085,
    0x0840a009709909608a09a090,
    0x0840910a508a0980990a0085090,
    0x09009f083084092091097,
    0x08c08409009609b099,
    0x19d09d00007d00009908b09509109f0960900a009a084,
    0x08b09609209008608f09f08c08a0a5084,
    0x0a009608409409c098,
    0x0a509108708c09709409c08b,
    0x0a309009309209f0940a708b084,
    0x0900a60a209a0a0085083,
    0x09009609a08c0a0084,
    0x08e08309309d097090,
    0x0930a008709b097090,
    0x08c09b09009f099084,
    0x0920a209009a0a009d08b083,
    0x0930a008508409e097090,
    0x09f0a009008d09d0a309a099083,
    0x08c09008e09f099084,
    0x0a209509f08408309a099,
    0x09008b08309608e093,
    0x08509709909109208b,
    0x08b0a209b084093092,
    0x19009000007d00008d08b0a50980a6093091084,
    0x08608f09009808c097,
    0x08e09f09308409e091,
    0x09708409e093091090,
    0x08209809308b097092,
    0x08c09008409d09408d099,
    0x1820820000740000a808f09509309208a09d091,
    0x0980870a408d084097091092,
    0x09809408d083099093,
    0x09409c08409308c08b,
    0x08e08b09e08a09d093,
    0x09708409e093091092,
    0x09109808c090084093,
    0x08e0a309d08c09708f084093,
    0x2830830003831830000770220001940941830831850851860860a30000580000a609a09409009108508b08c,
    0x08e09809308c08b083,
    0x09109408809b08b08c,
    0x1a10a118e08e18b08b08300007900009508609c0a608909b09809209108c08b,
    0x08e0a509f085097099083090091,
    0x08408200018418200007101c00018b08b18f08f1880881820820a100006c00008d08808a0a408b084092090,
    0x09308708b0a408d099091085090,
    0x08709309109409c08b,
    0x09208408f08c09408b09c090091083,
    0x09f0a009a0a30a809909108b083,
    0x0820930a5091098092090085,
    0x1880880000001a40a400007c07a00009f09008509508f0980a5084091,
    0x0920a809709508f09108509d,
    0x09209508f08a09d091,
    0x09409709109508f08a09d,
    0x09709f09e08509d091,
    0x09809308408b097090,
    0x1900900000790000a40860a209c09a098092084097091082,
    0x08708f09009808c097,
    0x08809109009509c097,
    0x08708d08b097092090,
    0x09308d09208409008b097,
    0x0920a30a8097084091,
    0x09e0a608708d097092,
    0x09309608708d097092,
    0x09308408a08608d0990a0085092,
    0x0850820a408709c09709308b090,
    0x09609008409a0980a508508b097,
    0x09108408609e0a008d097085090,
    0x082092091098093090,
    0x08609608c09308f091,
    0x09408e08a09e09d099,
    0x08209309709d09208b,
    0x09008709109309409b,
    0x09f09008e08d098099093084,
    0x08b0a608c093091084,
    0x09208c08809708f091,
    0x08b09208c097091084,
    0x19009000007d0000a109c09e09309109809a084,
    0x19909900003d00009a08b0a509809e097091084,
    0x08209209908c09708b,
    0x08209109008c09708b,
    0x08209109008b08c097,
    0x1820820000680000a809609209008f08708c09708b,
    0x08c08b09709109408709c,
    0x08e092090091093084,
    0x0a10990a30a20a8084,
    0x09408e08309e09d099,
    0x09509c09109309d090084,
    0x19309300006e00008a09e08b09209009f082097,
    0x1930930002840841831a60003841840830a600007d04100018d08d08418b08b19e09e19109119009000005603d00009e09008a0910990a80980830a6082,
    0x09509f0940a20a8083,
    0x0a10a808509308c08b083099,
    0x09208509609b08b097,
    0x0960850a008b08c08409209b,
    0x0900a309d0930990a8084,
    0x0a20a300002c00008809f09e09d0a608409809309008c,
    0x09d09508409309008b08c09609908509b,
    0x08b0a008e09609b083,
    0x09108d08f085090095,
    0x09108d08f090085095,
    0x08f08e09309008708c,
    0x08f09309109d08708c,
    0x0a408509808308f09f09108208e,
    0x08b08409f09b09008e08309609a,
    0x08e08709b09309708f,
    0x09e083092091098095,
    0x09e08309209109808e,
    0x0a109e09308f08e0a308d083,
    0x0960a7099091083098095,
    0x09309008409d09408d099,
    0x08309b09209808f094,
    0x08b08309a08f09508e,
    0x09b09308f0850a109508908c,
    0x09b08c09009908f083,
    0x09509009609908608c,
    0x08409109809509a090,
    0x09109009809308c08a085094099,
    0x09109f08609909508c,
    0x18708700000019f09f00007006e00009609109409d08d0a009508409a,
    0x08e08309309d097090,
    0x09f08909a0a009709609b084,
    0x1a20a20000580000890a408d08b09d08e08309909a,
    0x09b0930840950970a009a089090,
    0x09109b08d09909008309609a,
    0x09d09408309308d099,
    0x0900a609b08a09a099,
    0x09a099097090089096,
    0x08409b09308f09008c,
    0x08b08f0a108608209a094,
    0x0940a309b0960a108a083] = some [] := by
  decide +kernel

-- p = 79, a1 in [8, 10], 70 certified tuples
theorem c5 : mainCheck 79 8 3
    [0x09f09608f08309e09709b,
    0x09c09b0840a109108309908b,
    0x0910950a308d08b08308809d,
    0x09f08600001e00008c0890850a108d09b09709008b09d083,
    0x1a00a000006e00009e08809308d09b0a60830a2082097,
    0x09608908808b08c09708f0840a208308d,
    0x08c0a108e08909d093,
    0x08d0a109808508b09b,
    0x0950820a709608d08608c0a1083,
    0x18708700003800009808a0860890a708d08f08b092,
    0x09608c09c083098093,
    0x09709a08f09208608b,
    0x09008f0a80890880a208408d,
    0x08f09b0920a709a08608b,
    0x09708f0a80a208408d,
    0x09008f0a80a2084093,
    0x09308408308e0a409408508d09208c,
    0x09608508a09709908d08c08f08b092,
    0x09c09509909609308608c092,
    0x0a109808809209708d,
    0x08d08909609109d09809c08c08408e,
    0x09b08f09c08909708b,
    0x09209c0910a80a6085082,
    0x19609600006e00009e09d09309008d0920850a5082097,
    0x08b08809709609208d,
    0x19609600006a00009e09109c08609809708d0a6082,
    0x09e08909b09209708d,
    0x08808d08309c08908f09f084098,
    0x1930930000560000a109c08309809708d0a6082,
    0x09709e09d08309808d,
    0x1930930000760000a108a09608d0980a60890a5088097,
    0x08308e09209408d091,
    0x09c09508709408d091,
    0x08608c09409809e09b,
    0x09008e09b0a709108c09a087,
    0x08f08309408b08c0a109708209e,
    0x08b0a309408709e091,
    0x09408b08309a095091,
    0x0a308409e09109508d,
    0x09c0a708d083095091,
    0x08f08509209e08c08b,
    0x08209008b09a09508c,
    0x08c0a708508208d09d090,
    0x08f0970a7085092090,
    0x08d0a709108309d08b,
    0x08b08c09b0a7094093085,
    0x09608509b08c09908b,
    0x09309408b09a091084,
    0x08e08b08409109809c09a,
    0x0840a800001f00009009b09209409e08c0a709108e082,
    0x08e0a809409108609309e,
    0x09508c09108f08e082,
    0x09108208b09a09308f,
    0x09e09908d09109f08e0a3082,
    0x09508f08c090093082,
    0x09408d0a109b08209e,
    0x0a108e08209208f08b,
    0x09f09508b09109a08e082,
    0x0940960a509108f082,
    0x1a30a300007a00009f09209b09d09608f09508c099,
    0x09e0930a309f097082,
    0x08209c08d09908f097,
    0x09209309708608e08f,
    0x09e0960a609f097082,
    0x09309e08b08d0a80a6082,
    0x19509500000019609600007807600008809d0a508309c0a809e082097,
    0x09e0960830a308b08f08a097,
    0x08c09408a0a808d09e082,
    0x09009308208f09b09709e,
    0x09008e08709e09708f] = some [] := by
  decide +kernel

-- p = 79, a1 in [11, 15], 97 certified tuples
theorem c6 : mainCheck 79 11 5
    [0x08e0a30a109008d082,
    0x28808800038818800002c01600019c09c19709718b08b1890890a800003f00009008f08c09209509108e0a4082,
    0x09508f0a40a308d083,
    0x0a108208309809c096099,
    0x1a70a718508518208208800006600009909409008c09d08d0a7098082,
    0x08e08b0a309d09808209508d,
    0x09208c0830a408e08208f0a308608d,
    0x2870872840840830003871873841841830000470240001830831a20a208818708719209218208200006600008309909008e09d09208d08c0a4082,
    0x1820820000720000a308c08f09309108d09509d08a,
    0x0860a408d08709408e0a0098082,
    0x09008c08408209d09408d099,
    0x1a60a600038818819400028808809400004801500018908908818408419009018c08c18208200006605400009f09909009809608c09209408d0a0082,
    0x19f09f00005600009909709109408d0a009a09d082,
    0x09008308c08209d09408d099,
    0x2870872840840830003871873841841830000670340001910911890891830831a20a21870870000560000830a809109008c08209d09908d,
    0x09008c08408209d09408d099,
    0x09408f09208208e091,
    0x08c09e08209c09408d,
    0x08b08f0920a408d082,
    0x1a40a400007a0000970950a20830a308e08209409d091,
    0x09e0930000750000a509c09808e09309909209f091097095087,
    0x08f08e092083095091,
    0x19f09f00005a00009d09c0a309109508d09808a,
    0x08e08c09708708d095,
    0x18208200007a00009508f0900a308d08e08a091,
    0x09909a08e09408f08d086082,
    0x08b09908d0a309308408f,
    0x09b09009308208f08c,
    0x08c09408209009608d,
    0x39219208e28308300029209218e38318300005c0160001970971860861850851a50a519209200004f00009709508c08b0a1096099083082,
    0x09509009a09608d08c083,
    0x09008f08c0920a2093083,
    0x08e08c08209709308f,
    0x08c09409108308b0a208908f08d,
    0x08b09e0a209308908f,
    0x08e08308c09709308f,
    0x09e0a209709308d08908f,
    0x08c08b0a208908f08d,
    0x08c08708b0970890960a008d090082,
    0x08e08c09009908d09d089,
    0x08e0960a309008a08d,
    0x08c09a0900a209809408d083,
    0x08e09308c0a108f083,
    0x09408f08a09308d08c,
    0x19f09f00005400009608c0a709409109009a09d082,
    0x09a09708209009608d,
    0x08e09308208d090096,
    0x08b09308e08c082099096,
    0x09308b09109c09a082,
    0x0a008b08209109809c09a,
    0x1a20a200005800009d08d0960a309409108209a,
    0x09809408d08a099093,
    0x1a60a600007400009609008408e0a408a09909a,
    0x08a08400018a18400006703200018308318908919109119009008700005800009b09108908b0a208309308d,
    0x08c09708909308f08d,
    0x08c0970a009008209d,
    0x09708b08e08209d09a,
    0x08d0a308e08909d09a,
    0x08c0940a009008909d,
    0x09809408d083099093,
    0x08d08c0990a809008909d,
    0x09809a08409408d099,
    0x09b0a30a109708d082,
    0x09009e08b08d0a60a8082,
    0x08208b09a08e09908f,
    0x09608308f08c090093,
    0x08f09209008d09408b082,
    0x08c09708208b09e09308f,
    0x08d09209509808508c,
    0x09b08d08209108f08b,
    0x0a409a08209108f08b,
    0x09209408e0a308b08d08208608f,
    0x09908309b09408f08b,
    0x09208b0890a208d08809109f097082,
    0x08b08f0920a408d082,
    0x1a10a100000018308300007e06e00008a09e09b08909509009f08209d,
    0x0910a109e09008b085,
    0x0910a108209e09008b,
    0x08f08a09209408b08d,
    0x09209f09e09408d082,
    0x09009e08b08d0a60a8082,
    0x19708900009718900007900e00019209219009018508518408408800007600008e0850a809509208209108f,
    0x09209c0a309708b09d085,
    0x08c08d08f097090085,
    0x09108f098097087092095,
    0x28808808428208200038818818438218200006903e00018e08e18a08a1840841880881820820000560000850a308709709108d09509d08f,
    0x0a309b0820a709209508a08f,
    0x09209508a08f09d096,
    0x09709409108d09508a08f09d,
    0x09408308f09d095091,
    0x09709409108d09508a08f09d,
    0x19f09f00007600009809008a09709a0a5083095091,
    0x38618608a00028608618a00004602400018c08c0861a50a519709719109118d08d00000019f09f00006705600009d09a0970a80900910a208f08d09808a,
    0x09b08709709208f09509d08a,
    0x08808f09d097096095,
    0x28808808428208200038818818438218200003101e00018308308618208218808818d08d18a08a00002e00009408309b0970950a208f09a08d09d08a,
    0x09409709609508a08f09d] = some [] := by
  decide +kernel

-- p = 79, a1 in [16, 39], 47 certified tuples
theorem c7 : mainCheck 79 16 24
    [0x09608f09908c08e082,
    0x09708209209108f08b,
    0x08308208f0a709308409208b,
    0x09b08f09c08909708b,
    0x09809209309008c085,
    0x09a09908c08e09108f082,
    0x08309408e08b08f091,
    0x08e0820940a009c09a09e08a096,
    0x08e0a108209609208b,
    0x08e0860a709b09508b09208208f,
    0x08e08b0830a50a109a09908a08f,
    0x08309909b09c09608b,
    0x18808818208208600002c00009b09709108609e08f0a209a084,
    0x09e09609d0a2094082,
    0x08e0a809109b08c08209608b099,
    0x09909e09108d0a60a8082,
    0x09209c08f0960a80a2085,
    0x09308c092083095096,
    0x09008f08c0a00a7085,
    0x19b09b00000019d09d00007f03f00009908d0940910a309c09e08e084,
    0x0a608e0001a618e00007f0410001930931a30a319409418d08d09b00003f00009409308e0a609108b08209c,
    0x09909f09e08d08e09408f09a084,
    0x0920a409909f08e09408f08d084,
    0x08e09408b09a091082,
    0x09309c09a08f091082,
    0x09109c08e09809a084,
    0x19909900003f00009a08d09809509708e08c08f091084,
    0x08308209a08c09308f091,
    0x08e08b08209109809c09a,
    0x09908f09d0880a808e08409409a,
    0x08e08b08209109809c09a,
    0x08b0990a809409a084,
    0x08e08f08209109c09809a,
    0x38518509800028508519800005a01300019509518808808518e08e18f08f18408400000019909900004c01f00009a09809108d09f0960a009508f084,
    0x3981981a338d18d0002980980a328d08d00007f06100019609619309318b08b19909919009000001f00009709209408e08c09c08209a09108f,
    0x08f09809f08709a091,
    0x08f09809f08709a091,
    0x08e0a50a10a308f084,
    0x09008809308b08f08d,
    0x09209f08808409709a08d,
    0x08609408f09d09a08e,
    0x08209609408b092091,
    0x08308e08b08f08d094,
    0x08b0a508c09708d09408609a,
    0x0a108b09209408d082,
    0x09009e08b08d0a60a8082,
    0x0830970a709508e08d08408f] = some [] := by
  decide +kernel

-- p = 89, a1 in [1, 1], 18 certified tuples
theorem c8 : mainCheck 89 1 1
    [0x19409400000019409400000019409419a09a1990990a808600000019409419a09a1990990a80860000001a40a40830000001a40a40830000000840aa0000000840aa00002f02e02702600f00e0070060000870a90990840920a108d090,
    0x1a60a608418f08f0000001a60a608418f08f0000730720000a308608509209108e08d09809909e,
    0x08509c094097096095,
    0x0a109309b08d092084097090,
    0x08609b095091093092,
    0x08509e09d09709408e,
    0x0850930910a208f08e,
    0x08309509a093094090,
    0x08309209309508f08e09909c,
    0x08209b09f095092090096091,
    0x08209a09508e094090,
    0x08209008e096092091,
    0x08209d09a093098099,
    0x082094092096090093,
    0x1820820a70a40000001820820a70a400000b00a00009109008e09308f092082,
    0x08208e09608d09008f,
    0x08209f0a009c09109008f,
    0x08209808e09708f08d] = some [] := by
  decide +kernel

-- p = 89, a1 = 2, a2 in [2, 13], 208 certified tuples
theorem c9 : mainCheck2 89 2 2 12
    [0x0ac1940941880880000000ac19409418808800002e02c0000a90920830a70890a40870a108d090,
    0x38818808b28508500028808818b38518500006703400018d08d1860861840841930931880880000560000a309b08d08709609009e0a9085,
    0x0920870a209e09608f09c0940a8085,
    0x38818808b28508500028808818b38518500002701400018d08d18408418808818608608219c09c00003600008a0a30850960a909e09109d090087,
    0x0aa09109008708f09e,
    0x0a909108708f09009f,
    0x0a909108709008f09e,
    0x0aa08809108f09009f,
    0x0a908809109008f09e,
    0x0a909108708f09009f,
    0x0a909108709008f09e,
    0x0a909108708f09009e,
    0x0aa09108708f09009e,
    0x0a209e09108f09c0a50870a8096086,
    0x0a808f0a708708809109f,
    0x19a09a0ad0000001a80a800001c01400009208d0880a70990a809008709f,
    0x0ab0a30990910a70aa08808709e,
    0x09309c0000670000a10aa0a908709909609009f0a4085,
    0x19209209309c0000370000aa09d0940990850a009009f08e0a408a,
    0x1a20a20000370000aa0a008709f0900a508e09e096085,
    0x18c08c00002c0000880aa09608709008e09f,
    0x09309c00000018b08b00003702c0000ab09f0820870a009009609e08f0a5089,
    0x0880aa09408509008e09f,
    0x1a10a10000370000aa0a009109f0900a408f09e098085,
    0x0880ab09408508f09009f,
    0x0880aa09408509008e09f,
    0x0880ab09408508f09009f,
    0x18b08b00002c0000880aa09708709008e09f,
    0x18508500000018a08a00006c02c00009908a0ab0830960870a509d08e,
    0x0820ab0990960a80a109e09108a,
    0x0a909909608208d09009d0a4087,
    0x0960820ac0a80990a009e09108b,
    0x0a90900820990a409d08e087,
    0x19b09b18808808200001e0000a80860a108f09d0910ab08509e0960a408b,
    0x0a908e08d08309009d0a4099087,
    0x0960830ac0a80990a009f09108a,
    0x0900830820ab0990a40a509d08e087,
    0x09708b09a0960a8095086,
    0x08609108d08f08e0a0,
    0x0a408708d09008e0a0,
    0x09a09709908b0a8095086,
    0x08f0820a10960a80a009108b,
    0x08509108d09f08e08f0a70a0087,
    0x0a60a20a40a309d08e088,
    0x0a408e0910a308c08909d,
    0x0a408e08b0890a309108a09d,
    0x0a30990980aa09d09e08a089,
    0x0910850a108708d0a60a20a40890a508a,
    0x0a40a508a09108f09d,
    0x09108a08d0a60a008b0a3088,
    0x09608d08309808a0940880970a9089,
    0x0950a90a40a309d08f088,
    0x0980880ac0a609a08608f0a0,
    0x0a309909208d0950860980ac08e08709e,
    0x38e18e09528808800028e08e19538818800005602e00019809818b08b1870871a40a418f08f00007900009909209108e08d0ab09f09e08a089,
    0x09909408d0890920960aa084090,
    0x0a309208d08708b0ab0a10a7097084090,
    0x09609b0890a809208508f,
    0x08d0960860850a809208908f,
    0x1920920970000001950950000370270000a40aa09508d0880a6094084090,
    0x09508d0ab0930a70920aa08809e,
    0x0a408a0840ac08309609108d090,
    0x0920870990aa096084090,
    0x1900900a50890000001900900a508900001200a0000a909a0920900a108d0a4084,
    0x0990890920aa096084090,
    0x0960880940aa099084090,
    0x08809d09b0a109208d0aa084,
    0x0920870990ab096084090,
    0x1a40a40880000160000a408709b0920ab097084090,
    0x0990920ab0960830a408a0a008e,
    0x1a40a408800005600009a0870920a90830a50890a108d090,
    0x0aa09208d0a20870a90990a5096085090,
    0x18d08d0a80860000330000a30990a10a90890920aa0970a008e085,
    0x0870930990aa096085090,
    0x09a08a0920aa097085090,
    0x09608a0a009909408e0aa085,
    0x0990890920aa097084090,
    0x09b0890920aa096084090,
    0x0880930aa0990a209e08d0a4084,
    0x09908a0920aa096084090,
    0x0880930990ab09708409f,
    0x1a40a40880000560000a70930920890a109e08d0ab084,
    0x0990890920ab097084090,
    0x1a40a40a60000160000a40990870890920ab09608509f,
    0x08709e09c0a109208d0ab085,
    0x09a08a0920ab098085090,
    0x0870930990aa09608509f,
    0x0870980920aa09e09b0a108f0a4085,
    0x0930aa0990830a40890a108d090,
    0x09208a0830aa0990870a208d09f,
    0x0990960920aa0830a508a09e0a108e,
    0x0930870990aa098084090,
    0x09a0ab0890aa0920a409608409f,
    0x0880930aa0ab0990a409808409f,
    0x0ac1940941a40a40880000160000870a70890920ab0aa096084090,
    0x0880920aa0ab0990a509808409f,
    0x18308319a09a0880000560000920ab09c0870aa0a409608409f,
    0x0aa0870ab0990a4098084090,
    0x0990890920ab09608509f,
    0x0920840830870990980aa08908d09f,
    0x09a0840830960920aa08908d090,
    0x0930920870990850840aa09809f,
    0x0990890a90930850a209f,
    0x0990aa0890a80a109508508f,
    0x0870990a90920860a208f,
    0x08f09c08b0a80920860a1,
    0x08e08d0a208c0a80930840a1,
    0x0850910a109009f08e,
    0x0850910a10a009f08e,
    0x0850910a109009f08e,
    0x08e0ac0960a808c0a509208509f,
    0x0a40930840a20a108d090,
    0x09d08709a0aa092085090,
    0x0a30a20a008708d09f,
    0x09a08a0a40aa09d09208509f,
    0x0a008a09108d08f08e,
    0x08409109008f09e08e,
    0x0960a809308608d0a2090,
    0x0a308708d0a10a009f,
    0x1a80a80850000140000a80960840910a20a1090,
    0x08509d0910a209e0a1,
    0x09508b0910aa09608509e0a1,
    0x09908b0a809208509e0a1,
    0x08c09808e0960a8092086,
    0x0aa09d08a0910a109f,
    0x09708b09108e0a8096086,
    0x08c0aa08e09e0a20a108f095086,
    0x09708e08209608c0860a809208f,
    0x09609808b0a80920860a1,
    0x08509d0910a209e0a1,
    0x08a0aa0a209e08f0920860a1,
    0x0aa0920840a008d09008e,
    0x09009e0890910a008f,
    0x09109e09008e09f09508508f,
    0x08409109009e08e08f,
    0x08c0890000060000a409d09108509e0a1090,
    0x09708b09a0a8092085090,
    0x08509e09108e09008f,
    0x09109809708d0aa0a0099086,
    0x09e08b09108e09008f,
    0x08d0860a10980830a809208b,
    0x1a40a419409408618c08c08700002a0000a609908809d0a209208d0ab083,
    0x0970910a40aa0920ab08e08c08b,
    0x0a109e09809d0a409208d0aa08c08b,
    0x09008d0950aa0a50870a209e08c,
    0x0a80a40880a70a209e08d094084,
    0x0a70880a50940a609308309e0a2,
    0x0a70a50a60a308908f,
    0x0870880ab08309b09e08e0890a408d,
    0x0a60a50a20a00940a108d08f0a308c08b,
    0x0890a80950840a208f08d,
    0x0a60a509e0a109508c0890a30a208d09108b,
    0x0a808e0a20890a30a008b08d,
    0x0a60a508b0830a20a309f0a40910a109a08c,
    0x0a60a20a309d08a08e08d,
    0x0aa0a20a70a60a309d08e08d08c08b,
    0x38e18e09528808800028e08e19538818800005202a00019809818708718f08f18b08b0831a40a40000790000a20990930920890ab08a09f09e08d,
    0x0830a109e0a009d08e,
    0x0a709e09d090089091,
    0x0910900980ac08808e,
    0x0910a20a109e08708e,
    0x0a208d0a509f09e08e087,
    0x1ab0ab00006c0000ac08309209108e0a2090,
    0x09e0910870a208f08e,
    0x0a109f08808d09d0a0,
    0x0a508c09d08d0a2090,
    0x0a508d08c09f09d091,
    0x0ab08c09d08d091090,
    0x09209508c0ab08f08909108d,
    0x0890880ab0a709508c0a3083090,
    0x0970a009c09309208f0ac083,
    0x0820a809309109d08b08d0a1090,
    0x0a508b09d08d0a2090,
    0x0980a80870a509008b09d0a1,
    0x0a80a008b09d0a1090,
    0x0a309e08709d0910a0,
    0x0a20a309d08f08e0a108c0880a0,
    0x09009e09108b0a008f,
    0x0910a008c09009f08f,
    0x08308e0900a008d08f091,
    0x09008d08b0a009108f,
    0x0a708b09f08408e08f09008d091,
    0x09b09509009909108e0ac082,
    0x08208e0a70a208f08d089091,
    0x0870ab0970820a209e08d08f091,
    0x0a209508609f08e0a509008b09d091,
    0x0a309e0a408b0910a0,
    0x0aa08e09d0940a80a208b08a091090,
    0x0aa09f09d0a008a08e,
    0x09008e0a20a009d08c09f091,
    0x09f0a008a0910a109d,
    0x0a108a08d09f09d0a0,
    0x0890920960900a9093082,
    0x1940940ab00003b00008e08f08d0a50910a1090093082,
    0x08c09b0960900a9093083,
    0x0900860ac0930a1091089,
    0x0a90900a108909108d08f,
    0x0a609e0860820ac09109409008f08d089,
    0x0a70890820a209108f08d,
    0x0900a008d08f0a9089091,
    0x0a708e0900890a109e,
    0x0a70a208b09108f08d,
    0x08d0a709d0a2089091,
    0x0ad08a08b09f08e09008f09108d,
    0x0a70a208b0a109e08f,
    0x0900960a908909108d,
    0x1a10a10a708a0890000420000ad09208409009108f,
    0x08e09b0ab0910890a108d] = some [] := by
  decide +kernel

-- p = 89, a1 = 2, a2 in [14, 44], 46 certified tuples
theorem c10 : mainCheck2 89 2 14 31
    [0x09009e08f08909d08e,
    0x08908d0a408e09308c0a309008f082,
    0x08c08808b08e0960ac0a6093083,
    0x0910a008c0a909508308f,
    0x09f0910a60a009508308f,
    0x0a609109508409e08e08f,
    0x09108f0a508b09e08e,
    0x19209200006b00009209109008e08d08808f,
    0x08e0a00900a408808f,
    0x0820a608609009e08e09509109f08f,
    0x0820a00900a308d08908f,
    0x0a00a109f08809d08e,
    0x0a008c0a109f09d08e,
    0x0900ad08809f08f09d08b08e,
    0x0870a00910a909508308f,
    0x0a00900a408808f08e,
    0x0a008c09008d08f08e,
    0x08208e0a209e08f091,
    0x0900a309f08908e09d,
    0x0a00a108a09f08e09d,
    0x0a408a09109f0a809a08f08e09d093083,
    0x0a608308209f0a009809008e08f,
    0x08208f0a109f09d0a0,
    0x08e0a108708d09008f,
    0x09e0820ac09c09108e09008f088,
    0x09f0870a00a109109008f,
    0x0a108808d09f09d09e,
    0x08d09d0a50a308c0a1,
    0x09d08e08d08c08f0a109e,
    0x1a60a608c08800004a0000a50880870a90960830a108f,
    0x0900a309e08f08b08d,
    0x0990aa0a809009608208f08d09e,
    0x08b0ad09308408e09e08f,
    0x0a108808d09d09f09e,
    0x0a408f0a108a0900a008e08c,
    0x19209208200000018a08a0000540520000a309008f08e0aa09f08a08d09e,
    0x0a108a08d09d09f09e,
    0x08a0990910a209308e0ab082,
    0x0930a408b09d09208d0ab082,
    0x0a009d09f09108c0a1,
    0x0a709908809309a08d08e08a0ad095082,
    0x0a40890000560000880a30a009309509209108d0ad082,
    0x0a108a08d09d09f09e,
    0x28c08c18838318300038c18c08828308300005001b00018e08e1860861850851960961890890000560000a709909a0880a009508d0ad082,
    0x08208f0a109d09f09e,
    0x0a108808d09d09f09e] = some [] := by
  decide +kernel

-- p = 89, a1 = 3, a2 in [3, 9], 311 certified tuples
theorem c11 : mainCheck2 89 3 3 7
    [0x19e09e09209100000019e09e09209100004504300009c0a40a3098099087086,
    0x09c09409708a096095,
    0x09808f0a70aa08608709e,
    0x0a10920890870a70850a309f097090084,
    0x0a009c0890930a90a508d084098,
    0x09d09b0880920a90a508d084097,
    0x0a709d0aa0a308909208509e097,
    0x09909608a0910a908509408409f0900a8087,
    0x0a00900a708409408708f09f098,
    0x09108708f09009f097,
    0x0a008709c0900a308f084098,
    0x08809308f09009f097,
    0x08d00018d00007304a0001a60a619209218908918808818608608200003c0000a009b0940900890a408508f09f098,
    0x09108708f09009f097,
    0x09108709008f09f098,
    0x09108708f09009f097,
    0x09108708f09009f098,
    0x08709108d09009e098,
    0x1a60a600007c00008a0a909e08e0a80860a5085097,
    0x09109008608d09e098,
    0x0a709408e09e0970a9085,
    0x0a709408e09e0a9097085,
    0x0a00910a808408608e09e0a9097085,
    0x09008608509108f09e096,
    0x0aa0a109d0a60a9096085,
    0x08d09009d0a5098085,
    0x0840a90a00a709e08c09109f096,
    0x0910900a20a7096085,
    0x0aa09408e09e096085,
    0x08f0aa09109e096085,
    0x09d08709f0900a308d084096,
    0x09209008708d09f096,
    0x09208708d09009f096,
    0x09108608e09009e096,
    0x08708f0a00850a80a4090084096,
    0x08d08a09209009e096,
    0x08f08408e09e0a90860a5085096,
    0x19309300001c00009009f09c0a308608d09e096,
    0x0a90a008b0a7091084098,
    0x09f09c0a90860a308f084098,
    0x0910a908608d09e098,
    0x0a909108e09f096085,
    0x0910a908708e09f098,
    0x09e09d09009f0970960940a8085,
    0x08709309009f08d09e085098,
    0x0900a808508b09109f096,
    0x0910900a20a8096085,
    0x0aa09408e09f096085,
    0x08d0aa09109f096085,
    0x0870850860840a909f08d0a3089096,
    0x09208608d09f09008509e096,
    0x0a909008c0a808909609109f,
    0x09108f09f0850a9090084,
    0x08d0a909709208909109009f,
    0x08609f09109e08f0840a9097085,
    0x1840840a909d0900000610000a80a709009609109f085,
    0x0950900860aa08f08509e,
    0x08f09f09009e0a3096097085,
    0x08f0a90890aa09108509e,
    0x0a00990890880a80a7092084,
    0x08e09909808809208d0960a0097,
    0x19009008d09f09708500003100009208e0a0096086,
    0x09008f09e00003100009c0a50a8096086,
    0x0a009a0950a90a70a8086,
    0x09909009b09409e08f085,
    0x08e0a10990960a80a9086,
    0x08e09e0a80970a9086,
    0x09008f08e0a2096085,
    0x0a909d0900a00a3096086,
    0x09a08f0a809209f085,
    0x09908e08d08609f0a8098085,
    0x08f0a70930a0098085,
    0x09208f0a70860a508e0850a0098,
    0x08f0a708c0990910a0098085,
    0x08a09408f08e0990a70a0096087,
    0x19e19409d08f00009e09419d18f00007104100018e08e18508509909108f09f00003100008608509a09209009e,
    0x1900901960960a008f00003100009c0a50a8097085,
    0x09609109f0a70a8085,
    0x0900a70a908708909109309f,
    0x08d0a00980a70a8086,
    0x08709f0890970a90a8094090084,
    0x08f0a908708508e0a2096,
    0x08e08709a08d0a00960a8094086,
    0x0a708e08709d0a30990900a1097086,
    0x08d08708808409309f0990a7085,
    0x09108f08d0a70a1086097,
    0x08d08a0a709908609109f,
    0x09d09b08d09f08b0990970860940a8085,
    0x0a209108508e09f0a8087097,
    0x08808608d0870a00990a7092084,
    0x08f0870980a108e0a9096085,
    0x0a909108e09f096085,
    0x19409409b08f0000710000a808f08e0ad09109f085,
    0x18d08d0a10000370000a008e09b09f0900980870960940860a8085,
    0x09108d0a00980a8085,
    0x08908d0aa09908609109f,
    0x08d08a0a709908609109f,
    0x19409409c0900000710000a808f08e0920a1097096086,
    0x09008f08609f08d0870990980a8084,
    0x09109708f0a708508609f,
    0x08d09a0a808508609109f,
    0x1940941890890a90000710000a808f08e09f0910a0098099085,
    0x1840840a908f0000710000a808e08d0ac09109209f086,
    0x1a70a718408419609608d0000710000a808f08e0a30a2098099086085,
    0x09208d0980aa08608709e,
    0x09d0a80a409508b08609a0a9085,
    0x09b09c0930000130000a60910a0095094086,
    0x09e08e09309409c09509209b086,
    0x09209308508d09c0aa09b09a086,
    0x18b08b00001e00008f0ab08d08709109009f,
    0x08f08509209109009d,
    0x08f09109f09e09209d090085,
    0x0a609508f08909109009d,
    0x09509409908d09108c09609d,
    0x0a008f0a309b0980a409008b0a909d097088,
    0x09e0a60a40a508a089098,
    0x0910ab09408d08909809e,
    0x08e0910a508a08909e098,
    0x09d0a409508b0a60890970a9085,
    0x09309108808f09209d,
    0x09b09709109e08e09d09408c09a086,
    0x09308f08909109209d,
    0x0a209109e0a609708b0a909a086,
    0x0910870950a908f09208909d,
    0x0960a30ac0aa09208608f08509d,
    0x09108c0a908609a0aa09208909d,
    0x09208509109008f09d,
    0x09009108f09d096085,
    0x08a09609209009109d,
    0x0950920900870aa08f08509d,
    0x09309008d09d08b098,
    0x0910a309809009609708e08609d,
    0x08709909308d08909709009d,
    0x09f0a80a40a508b098,
    0x08f0a409009d08b098,
    0x0960940910950920a009808d09b09a088,
    0x0970910890860a50870ab08d09808509d,
    0x0a00a60a408b08a0a3085098,
    0x08d0a40a308a08b09d098,
    0x09d09f08909708d09109b0a909a087,
    0x0910a508609708e09609e,
    0x09e08f09c09908a0a50890aa09d098087,
    0x0970890a508608f0ac0a709108509f,
    0x08e0970920a308909609108509e,
    0x08d09609d0a408a0a7097094089,
    0x0a309908608d08a0980aa09208909e,
    0x08d0a509a0aa08808909f,
    0x09208d09c0aa09809b089088,
    0x08509208d0a2099094,
    0x09208808c08d09f099094,
    0x0a40910a30ab08808709e,
    0x0860920900a809c088094,
    0x0a40930a30ab08808709f,
    0x09809008709409508e08f09208609d,
    0x09509408509108f09d,
    0x08f09a09c09209109d09508b,
    0x19409408f0000790000a30a509108e0a009a099087086,
    0x08808d0a20a8097086094,
    0x08d0a20a8097094086,
    0x19409409000007100009008e08d0910a30ab08608909e,
    0x08e0930a30ac08608909f,
    0x09108509209009309d,
    0x08a0a00a608808e0a909509409c087,
    0x09b08f09f0950a6086094,
    0x09108f09008c0aa09a08609d,
    0x08e0a00910ac0a309a09d089086,
    0x0a809009f0990870a60880a7085,
    0x0a009909409209d09b090085,
    0x0920930850aa08d08809809909e,
    0x0a30880950850910a909008709d,
    0x09208d09a0aa08808709f,
    0x09208b0a909d09109509c08f085,
    0x08f0a50880860980aa09408709e,
    0x08f0a308808609a0aa09208709e,
    0x08f0ad08d09908609f094,
    0x08808d0860980aa09208709f,
    0x09209b08b0a60860970a8088,
    0x09208708508d0ac0aa09108609909e,
    0x09a08d0970910a808608809e094,
    0x0a309208d0890870980aa08609e,
    0x08e0870850ab0a309108609909f,
    0x09108f0a50a008b098,
    0x0a60910a30ab08608909e,
    0x09908b0870860a409a08a0a60a209509309209409d085,
    0x0a209909409209b08909709d090,
    0x08509208d0a2099094,
    0x08f08908d0a2099094,
    0x09b09d08b09509009c0940a8085,
    0x09209b08d09d0a808b097099094088,
    0x1840841a60a608f0000790000a30a408d0860880ab09208709e,
    0x1a60a608419409409008f00007100008d08e0910a30860880ab08709f,
    0x08e0910860a30880ab09208709e,
    0x18d08d00000019109100003f03b00009c0920a608709b0930940860a8085,
    0x0a308f08d08609c099094,
    0x18e08e0a100005f00009409209608d0a009b09109a088,
    0x09308f0a609c086094,
    0x09308f08408609109b0a609a085,
    0x08d08f0860850a60a009b091099094,
    0x08e0ab0850a30a009309b098088,
    0x08f08e09b0870a90a5096097094086,
    0x0a50850aa09108609a09909f,
    0x08d0a50980aa08608909e,
    0x0a40930a30a009a099089086,
    0x09208d0980aa08608709f,
    0x08f0a509a0aa08608709e,
    0x0a40a309009108a0a009809909409f086,
    0x08f0a50aa0a0098099088087,
    0x08e0910a30ad08808709f,
    0x08e0930a30ad08808909e,
    0x18a08a08b0000160000a809809609108a0a30860ad09c09b089,
    0x0a40a309108e0940ac09f086,
    0x19409408f0000790000a408d0a309208509108609809909f,
    0x19409408f00007100008e08d0a40a30ac08608709e,
    0x08e0910a20a3098099087086,
    0x08e0910a30ab08608709e,
    0x09208d0980aa08608709e,
    0x0a50a400002e00009808a08d0860ab0aa09f09e094089,
    0x1a60a600000018608608500000018708708b1860860000000870860000001a60a600000018608608500000018708708b18608600000008708600005a05204a04203a03202a02200008d0a40860870a309809909e,
    0x09808d09d09a0940a9086085,
    0x09808d0a00a909a095094086,
    0x09909a09b09808f09c0a4085,
    0x09e0a70940990a9097085,
    0x0a908609709a09108509009609f,
    0x0a909709f0850a4099090084,
    0x0a00860a309a091084097096,
    0x0a00a80a3085097096,
    0x095099085098097096,
    0x094087099098097096,
    0x094087099098097096,
    0x094087099098097096,
    0x095087099098097096,
    0x0990880a809409008709709f,
    0x09d09a0870a50980990a008e085,
    0x09108f0a0099086097,
    0x08f09908a09408e0a0,
    0x09109a0860940a009808f084099,
    0x08b09308e08d0a2097,
    0x08709609708d0a0098,
    0x08d09b095086099097,
    0x08509708e09d095099,
    0x09c094085097096099,
    0x0a808b0a408f09c095099087,
    0x095097096085099098,
    0x08908e09509d099094097096087,
    0x0910a2098087099096,
    0x0950a2098087099096,
    0x09c099094097096086,
    0x09809a08b0920a0099,
    0x09909609a08a094098,
    0x09209009808f08e0a0,
    0x0a408909909d08d095096087097,
    0x0990a208f09509008d09d097094087,
    0x0990a709a0940980a008d087,
    0x08508f09b094099098,
    0x08d0990a908e09f087098096097095,
    0x08508f09f08d09b094087098,
    0x09008709609708d0a0,
    0x08f09408e08708d0a0,
    0x0940980960a909708d084,
    0x0960940970a209908e084,
    0x08509408708c0a80a0096095098,
    0x08f09c087099094098,
    0x09209608708f09f099098,
    0x0940ab09f087099098,
    0x0a00a40850a308b09a0a9092083,
    0x09b09509708c0860a408e0a309d089,
    0x09d0a40950a308609a,
    0x09d0a40950a308608b09a,
    0x08f09c0a409a086095,
    0x19409400006d00009809408f09a09509708d0a008b086,
    0x1a10a119609619409418d08d18a08a09f00003b0000a708f0950860a00a408e0940a208d088,
    0x0960a60a209809d08e089,
    0x09b0970a709809d08e088,
    0x09709608a09908e09d09a,
    0x08e08c09709609408f09c095,
    0x0a80980a009a09d0a908e088,
    0x08309a0a909609909708f0a0086,
    0x09408f09c08e09609808d0a008c09a,
    0x09b09809708e09d08c095094,
    0x09b09908e09d0950a308c086,
    0x09708208908e0a20a408b094,
    0x09c0a40950a309a086,
    0x09b08e09808d0a008c095094,
    0x09d0a80a408c095094,
    0x09b0a80a408c095094,
    0x09b0980990880910a008c095094,
    0x08e0a10a409408b095,
    0x09909109809408f09d096085,
    0x0a008809b09508e0830a5089097,
    0x0a008509c0a509408e083097,
    0x0a009a0960a5089097,
    0x18718300008708300007c0420001a40a419409419109119009008e09200003b00009708a09409d09009508c09a096,
    0x09a0980a509d08a096,
    0x09e0950a608908b0a9097085,
    0x0940a00a309a09709609808c089,
    0x09908a09209e098096,
    0x0a00890a509a085098097096,
    0x09709508c09c08d0820960a409809a088,
    0x19309309c0000570000a808d09b095088099094,
    0x0a109b08a0a608e083099095,
    0x08e0a609308a08d0a009a,
    0x08509c08e0a10880a508f084095,
    0x09c09b09609809a08a088099094,
    0x0a00850890990a409408a0a5083095,
    0x0a00a409509909308309609a,
    0x0ac08a0850a709509409b09a08e0a2086,
    0x0850001850000660140001ab0ab19609619409419109118d08d09000007700009509409a0a509b08e08608b097,
    0x09909708a08509209109608f09509d,
    0x08508d09109d08f09c095,
    0x0830a409908809a094098,
    0x09609508e09209008a09309d] = some [] := by
  decide +kernel

-- p = 89, a1 = 3, a2 in [10, 44], 146 certified tuples
theorem c12 : mainCheck2 89 3 10 35
    [0x0a609d087099096095,
    0x0a509508609a094097,
    0x0990a30880870940980a808b,
    0x09509309a0970a8094090083,
    0x0910a00a409c08f094087,
    0x18e08e09e00004f00009a0960970a308f0950990a408c088,
    0x1860860000000a30a700005603a00009c0890850a809a09608c0a00980a4087,
    0x09408f09008609d095099,
    0x09409008f0860a50a008b099,
    0x09709508a0960990a8094087,
    0x09e0880a808c09509a094097,
    0x0940a3088095099097,
    0x08f09c09908a096095,
    0x09a0a509b09809909d09108a,
    0x09b0a609508b0960a509a086,
    0x09f09b0890850970a40870a509a086,
    0x09708a09a096099095,
    0x08508f09c099096095,
    0x19c09c09008408d0000570000960870a009b09109709509908e082,
    0x08d08509108f09d095,
    0x0a209e09c00000b0000940a3097095086,
    0x09809009409509a09909c08e086,
    0x09c0a4085098099096,
    0x08e08709408f09d096,
    0x09108709408f09c095,
    0x09408709d08d083097096095,
    0x09509d09809908a096,
    0x08e09408709209108f09c095,
    0x0a408709408f09d096,
    0x08509108f09c099095,
    0x09c087094097096095,
    0x08c09709109b098096095099,
    0x09a0980920940a709c09508a096,
    0x09708a08e09d099095,
    0x08a08509a0a508f09c08b096,
    0x08f0a408e09d087099,
    0x09709208f09d08a096095,
    0x09c09a09709509908a096,
    0x09709209608a09109d095,
    0x09c08509709a099096,
    0x08d09108509608f0a1095,
    0x09d09709a09908a096,
    0x08e09c098087099095,
    0x09c09709a0a508a096,
    0x08e09c098087099095,
    0x09408709d08d083097096095,
    0x09508a08e09d098099,
    0x08d09c09708a096095,
    0x0a109a09509608c098099,
    0x09c094085097096095,
    0x08e09c0a4098087099,
    0x09d09409708a096095,
    0x09a08e09d098087099,
    0x09c09409708a096095,
    0x0910a408c08709d098099,
    0x0a308c08a09309b097095,
    0x18f08f0a00930910820000430000960a4097095086,
    0x09308b08d0900920a0,
    0x0a80970950a4096086,
    0x09a09409709608b095,
    0x09709909a095087096,
    0x09109c085097095096,
    0x09a09409709608b095,
    0x09d0850a809a093083098099,
    0x08d09d08f09c09608b095,
    0x19f09f0ad00003f0000990a80940980850a9096093082,
    0x09b0a509609808909709a,
    0x09008e0a208a098094,
    0x0a909508d08209a094097,
    0x09209008209508509809608a0a509e09a097,
    0x08c09008e08d09e094,
    0x08b08d0a009609409809509a,
    0x08209909609a0980940a908a,
    0x09b08a0860a508409608c09a0a8088,
    0x08a09108e0a209a098,
    0x09909609a08a094098,
    0x08608e08d09e098094,
    0x0a40850940860950a3096099082,
    0x08e09c0890860a6082096099,
    0x09908b0950970a309a086,
    0x08909d0900a909408f083099,
    0x19809800003d00009808d09609108e08f08509f095,
    0x09f09508d0970900a1096,
    0x08a09109c099094095,
    0x0830a80990a509f08f095085,
    0x0940a7099088095097,
    0x0a908809d08608f0990970a009608d082,
    0x08f09609709009c09b09a086099,
    0x0920850a00950a309908e0880a9083,
    0x08f08a08d09d09709a,
    0x08f09a09709008a0930a0,
    0x08509509908e09209009309d,
    0x09008a08f09d099094,
    0x09d0980960a70a5092085095082,
    0x1850850ac00007200009908a0a608c09409809009309d,
    0x08d0910850920a009a,
    0x09708e09208a08d09d09a,
    0x08808e08f09608d09d,
    0x1860860000520000ac0a309409109a08b08d0a0,
    0x09c0970a9099098096085,
    0x08808d09409208e09e,
    0x09e08709a0970880a4083099098,
    0x08b09f09a0a809508c096,
    0x0a209208a08d0840a10860a7098088099,
    0x09a0860a309908e0a708d082098,
    0x1890890870000560000a309708a0910890a608b0960990a7083,
    0x09e0970890a308f09d096094095085,
    0x1990990000750000870a90a508f09809108a09d,
    0x09d09909208509809609a08a0a7082,
    0x0a209409808d083096097095,
    0x09409009208e0a308a09d097096095,
    0x0870980910a909508a09d,
    0x0a109f0a0088095097090098096094087,
    0x08c08808e09009b0a2096099097095,
    0x08d09808509a0a509608f09c08b,
    0x09d08f09c0960990890a8097095085,
    0x09309b0980a5095085,
    0x09408909708809b0930a508509d095,
    0x08e08d08709409108f09c095,
    0x19709708209209a00007100009f08e0890a509708509c09609509d08f,
    0x09709a09909109b0980a5085,
    0x0880a009a09709009109609809909c095,
    0x09b0990980970a508c08709a,
    0x08c09109d09609809709a099,
    0x08c0940900a209b09608f,
    0x09a09909608c094098,
    0x09a09e09909408a098,
    0x0a00890860960a709408a0a5082098,
    0x1870870ac00007a0000970880aa09909308a09009d,
    0x0a308e09c09a09608c098099,
    0x08e08b08d0a009809a,
    0x0a60a10940a3088086097095,
    0x09708709508e08f09d098,
    0x0a009a0910a608b08709d08e09809f08f,
    0x0a509608608809309109e08e0a008d099097082,
    0x39b19b1a838e18e00029b09b0a828e08e00007d04100018d08d19d09d19809819509508519409400003d0000a50a309309109e09c09709909a098086,
    0x0ac09c09209e0940a3099097095086,
    0x18e08e09d00001f0000960950a70a90a808209709e08d08b,
    0x0990a208608a0960a6088098,
    0x0860a80880a209808f08d09d094,
    0x09a0a3099094088098,
    0x0a009508708e09f09908609609a,
    0x08e0970a30ad08a0860a0,
    0x09d09608f08609b0950940a008e08a,
    0x18c08c00002a0000870970a3083099094098,
    0x09509f0a509e09a09208c0980a4084] = some [] := by
  decide +kernel

-- p = 89, a1 = 4, a2 in [4, 11], 330 certified tuples
theorem c13 : mainCheck2 89 4 4 8
    [0x0960a90930a7090084,
    0x09509b091093092086,
    0x0930a10a7097090084,
    0x0900ab0a90930a8084,
    0x08d0a90a3097090084,
    0x08d0a40ab0aa090084,
    0x09d09308d0ab0aa084,
    0x0a20ab0940a7090084,
    0x0a109b0a3097090084,
    0x1930930880000560000a40a10860a008b0ab0920970a8090084,
    0x18c18500008c08500004e03900018d08d18b08b1860861850850a60000760000a108908d0870930a8084097090,
    0x0a90a308909609c085092090,
    0x09208d0890870a90850a309009709f084,
    0x0a109208508709b0a4084098090,
    0x0a40a209c085092097090,
    0x1860860a600007600009b0870a508509e0aa098090084,
    0x0a109c0a3097090084,
    0x0a109b0a3098090084,
    0x09609e0aa0930a8084,
    0x0a109c0a4098090084,
    0x0a109b0a309709f084,
    0x09308d09609e0a9084,
    0x0a109b0a4097090084,
    0x09408d00019418d00007904e00018e08e18b08b1860861850850820a600003600009c09b0a10850a408409809f,
    0x0a109208508709c0a309f097090084,
    0x0a108809208509b0a3084098090,
    0x0a209208508b0930a808409709f,
    0x1890890a500002c00009308809e09b0a10ab0850920a8084,
    0x1860860000360000890a70a10850a3084097090,
    0x1860860a60000360000a208508709b0a308409809f,
    0x09209b0870a50850a909f097090084,
    0x0a109c0a4098090084,
    0x0a209b0a309709f084,
    0x0a10a70a309809f084,
    0x0a109b0a3097090084,
    0x0a10930a709809f084,
    0x0a109c0a409709f084,
    0x0a209b0a3098090084,
    0x0a109c09b0a308908509209709f,
    0x09409208908708d0aa08409809f,
    0x0a909308d08b092097090,
    0x1860860000760000a108508709b0a308409809f,
    0x09b0a30a909609e084,
    0x09609f0a90a8092084,
    0x0930a108608d09809e,
    0x0a109809009d0a8092085,
    0x08d0ab0870aa09b08409209f,
    0x0a10970960920930a709f084,
    0x09708f09c08409b093,
    0x08f09c09b0930a9086,
    0x08e09a0a808608409b093,
    0x09a0a109c0970900920860850a9084,
    0x0960a80a70a609f085,
    0x09208d0980aa09e086,
    0x0960a80a70a609e08f086,
    0x09609408f09009f085,
    0x08809308f09009f097,
    0x0ad08f09009f089092,
    0x09f09d08808d097092,
    0x19609600001400009909609108b0aa0850930a808409f,
    0x08809408f09009f097,
    0x09108e09e096090084,
    0x09e08e098092090084,
    0x09e08e08a096092090,
    0x08b0830890000060000a108e09809e090,
    0x09609008d09e09308f09d0910ab085,
    0x19009000007100009e09009f0910ab0a8085,
    0x0920a909f0aa0a8085,
    0x08d08f08e0ab08509f,
    0x08d0ac08409b09409f,
    0x09e0980a709c089093,
    0x09009309408f09209b09e086,
    0x09e09909308d08308f0900a8092089,
    0x09a0a609d0a709008f08909108709f,
    0x08609f0a709c08409b093,
    0x09a09c08409b09309f,
    0x18e08e00006b00009a0900a009608908509109f,
    0x09c09b0920a808409f,
    0x0a109c08e08a096092,
    0x09008409a08e0920a809d091086,
    0x0970a708909209008f,
    0x09009d0910a709f086,
    0x09d09b0970a70920a809f08f090086,
    0x09108608e0a809f0970a009d092085,
    0x09208409b09008f0910a0098,
    0x09f0a709909e08509b093,
    0x09f08e09d098093085,
    0x09808908408f0a709009b085093,
    0x09909e0a808608409b093,
    0x08708d08e0900a0098,
    0x09408e09008f0a1098,
    0x08d09909f0a7086084093,
    0x09d09909e08a09a09b0a8092085,
    0x09908609e09b0a8092085,
    0x09009f08e08609709b093,
    0x09c09808608f09b092,
    0x08f09b095093092086,
    0x0a008208b09509409d08909b0aa085,
    0x0a80a309308c09409808709b09f,
    0x0930a30860ab08d09808909e,
    0x09509a0930a308709708d09608909f,
    0x0930950940a609f084,
    0x08d0980a409b09409109709d09208b,
    0x0930a109809e08609b,
    0x0930870970a909109408609b,
    0x09a09709509b0aa08b0910a9085,
    0x09d09c0aa09508b09a092,
    0x09b09708d09309108b0a909a086,
    0x1890890900840aa0000310000a608c097091092,
    0x0a209b0950890aa08608f092,
    0x09b0a4097089091092,
    0x09708e08d18b08b0a309500002300009308b0a6084098091092,
    0x09c0aa097089091092,
    0x09308d08b098092090,
    0x0950940aa09e08709d09b,
    0x0950930a908809f09b,
    0x0a508308a0900970a9091085092,
    0x09108b09509309b092,
    0x0840a009509309b092,
    0x08d0980aa08909e092,
    0x0a30950940a608508409f,
    0x09708709e09309b092,
    0x0ab0930a8091084092,
    0x08d0a4097089091092,
    0x09308d097089091092,
    0x0960aa09409309f0a7092091084,
    0x0ab0930a50a609209808408509f,
    0x09e09609709409d09c0950920aa08c,
    0x0930a208809f095094,
    0x09308d09808f08409b094,
    0x08d0920a10880ab08f08509b,
    0x09e08f08b08609509b093092,
    0x09508e08809c0860a609409209a09f084,
    0x0a30870860a209608f093,
    0x08d09a0940a8085093,
    0x08d09609e09c094084,
    0x08d09609f08509c094,
    0x0950a90900940a8092093084,
    0x0a109c09209b08609e08d0ab084,
    0x09b0a20a10920ab08809e,
    0x0a20a109809909409309208708809f,
    0x09708808f09409c09b,
    0x0940a60910a108609a092,
    0x08f09c0a4095092086,
    0x09408d09809e09b086,
    0x08909e095094093092,
    0x08f0a8095093092086,
    0x0a309509609309409f08609c,
    0x09509b0930910a9086,
    0x0a40a2091093095092086,
    0x0930a608b09508f094,
    0x0a2095093089091092,
    0x09209808809e09c09b,
    0x0950930a908809f09b,
    0x0a1097087090094092,
    0x0920880860a90950a1093085,
    0x0940920930a609f085,
    0x09b08808f09d0860a2095092,
    0x0930a508908609809e09b,
    0x0860a509308509809e09b,
    0x08e09b095094091086093092,
    0x0a608909e095093092,
    0x09809309208d09908609d09b,
    0x08d09808908f09b092,
    0x0980a6087088091093092,
    0x09509409209e09c09b086,
    0x08d0980a809e092086,
    0x09208708d09909d09b,
    0x08e0930a10ab09b086,
    0x09308408f0ab0a109a08609c,
    0x0840930a909109209c08609b,
    0x0970930a709e09c086,
    0x09308f09209c09b086,
    0x0870a109d09a09c09b,
    0x0910930a10ab09b086,
    0x08d0990930a708809f09b,
    0x0950930a908809f09b,
    0x0920a6086084098091093,
    0x09b0930a10ab09e086,
    0x09709409c0a2086099091093,
    0x0a209509409008a09b099091086092093,
    0x0920a208a09809f093,
    0x095094091086093092,
    0x095089094091093092,
    0x08d0ab08909e09b092,
    0x0a40890910a10ab093085,
    0x08608809c0a809708709e092,
    0x09108b09b095093092,
    0x09709109409c0aa086,
    0x08d08f09b095092086,
    0x0920a008d0ab0aa086,
    0x09509109409c09b086,
    0x09708f09b093092086,
    0x08f09408c09c0aa095092086,
    0x08609108d09b095092,
    0x08d0a609809b09309208809e,
    0x0950890a908f08509c09b,
    0x0980a6091093092086,
    0x09b08d0a70950920aa09e086,
    0x09309808f09b092086,
    0x09b095091093092086,
    0x09209e09a09c09b086,
    0x0a4095089091093092,
    0x0890a109e09a09c09b,
    0x18b08b00002400008a0950a708809d09b09c,
    0x08d0990850930a708609f,
    0x1ab0ab1870870a400004c00008f0ab08e0a70930940ac08d09c086,
    0x18c08c0a50a400002c00008a0840a709e08909f0aa09c09b093092,
    0x09308f09b08309109009f,
    0x0a90a009209308e09108b097,
    0x08f09209d09f096091,
    0x09208c09009f096091,
    0x0900aa0a80a508508b0ab083,
    0x09009f08c09d097091,
    0x09d09409b097091090,
    0x09408509208f09009f,
    0x0a909009d09109f09b088,
    0x09308e0920a308b097,
    0x09009308608e097091,
    0x09f09609009308f09d085091,
    0x09409209009e0a809f09d09108b083,
    0x09408f0a309308e09108b097,
    0x09408f09d097085091,
    0x0900940a809f085091,
    0x09709109408809c09f,
    0x09408509d09b096091,
    0x08309409309b092090,
    0x09c08409009d092091,
    0x18308308b08508400000a00009409b097091090,
    0x09409308f0920a9085,
    0x09409308f0920a9085,
    0x0a20860ac08208c0930a60910890a9085,
    0x09508808f09009f09d,
    0x0ac08f09009f08909d,
    0x09808f0900930970820a908e088,
    0x0950a908809b09f09d,
    0x0950a60a909f08909d,
    0x09b09508f0900920aa0a9091085,
    0x0ac0940880920a909c09f091085,
    0x09e09508f0a908909d,
    0x0950930a508809009808f092091085,
    0x09509308f0a9092091089,
    0x08d08909109d097092,
    0x08d09d097089091092,
    0x08e09708909d091092,
    0x0a009008a08c09e09609308f091,
    0x08a09709308f091092,
    0x08409308d098092090,
    0x09309408409d09b090,
    0x09309408f09d096085,
    0x09308d08b098092090,
    0x09409b08b098092090,
    0x09509408f08509d091,
    0x09609209009109d085,
    0x0a108e09c0a408c09809e,
    0x0900870a009b096091,
    0x0a008509d09b096091,
    0x09408509d09b096091,
    0x09709209009d091085,
    0x18b08b08a08300000c0000a90a008309409b090092,
    0x09409b09d098090092,
    0x0920900a90a7091084,
    0x0980840a909d09208509f0aa083,
    0x0910930a50ad0a8085,
    0x09208408b09809d09f0aa085,
    0x09f0920a10ad0a7085,
    0x0960870aa09f09e09d08909b,
    0x0930ad08709b091092,
    0x08709308d097091092,
    0x08309109309208d09809b,
    0x09308d0960880850940aa08f090089,
    0x1a30a30000380000930820ad0a209108508f09b,
    0x09509008c08f0a808809d08e097093,
    0x08e08c0990880910a80a0083093,
    0x08509209c09d091094088093,
    0x08508f09e09709309b,
    0x0970940930880aa09209b089,
    0x09208e08d09808909b,
    0x09c09308909b08d097,
    0x08e08909b08d097092,
    0x09c08509909708409109f09d,
    0x0890ab09d0930a1085095092,
    0x09a08509309109f092,
    0x09708d09809109008609e092,
    0x0970a2095087091094093089092,
    0x19809800002c00009e08f0a708e08609f09c0aa092089,
    0x09409308409f09d091,
    0x09908408c0940a8083093090,
    0x08d0990a809208509309f,
    0x0a809e09c08d09a085088096091093090083,
    0x0920a30ac09f08709d,
    0x08409d08d096093090,
    0x19e09e08e00004b00009609108d0a6085092090,
    0x08f08609209f0930a00990a6084,
    0x0970a608509209009d,
    0x0ac08809f09109d093,
    0x09d0960990aa0a8085093,
    0x08908d09609109d090,
    0x08d09f099085093091,
    0x09909808509008f093091,
    0x09a09609208f0930870a609d090084,
    0x0ab08f09e08609309c09109a08d,
    0x08d09909f08609c091,
    0x09f08f09208d099094,
    0x0a209e09d09208d0830ab088,
    0x08508f09c08d099091,
    0x19609618c08c18608618908918808808400006a00009d0900ab0880860aa0a608d09b09f091083,
    0x095086091094093090,
    0x09a08409c093094090,
    0x09909409f0830a809309808b,
    0x09809c0920a809408f087,
    0x0920a809c09409008f084,
    0x0920a809c09408409f,
    0x0930920910aa09d08f08408809c,
    0x09208e0a109509909b08f08709c,
    0x09408509208f090093,
    0x0a90a3095090092085089093,
    0x09b09409f08f090097093084,
    0x0910940a3095090092085089093,
    0x09c08508408e095093091,
    0x0900860a0096093091,
    0x09208908509a0a0095091090088093,
    0x08a08609708f09008e092096091093,
    0x08d08f09d095085091,
    0x0940a70a6093085091,
    0x08609209c09d09109408809f,
    0x09509e0a908f08709c,
    0x09b08b09808f090094,
    0x19009000000008e09a0000790370000a108d09d09209509309109b08f089085,
    0x0880a60aa09308f0a0083094] = some [] := by
  decide +kernel

-- p = 89, a1 = 4, a2 in [12, 44], 165 certified tuples
theorem c14 : mainCheck2 89 4 12 33
    [0x09c19018809b00019c09008819b00001a01100018d08d1820820870aa0850a600000a00009508209109b093090,
    0x09b08409f09c09209009d086091,
    0x0950a908b08209408f092,
    0x08408d095093092090,
    0x18d08d0a608b08200004200009409309f096092,
    0x08d0a609a09308b098092,
    0x09508d09108409c0960a109f092,
    0x09108f09208709c09d,
    0x09109009c09508709d,
    0x08e09f0910a209e086095092,
    0x09309009409209109c08f084,
    0x0ac09209109309f08709d,
    0x0820ac09c09209a0a109008609d,
    0x09209109c08709409f,
    0x0ac0920a808409f09d,
    0x09208409009109c09d,
    0x0920aa09e09c08709d,
    0x08d08b0860a609a08a093098092091,
    0x09309d08409c094090,
    0x08f0a108709c09909d,
    0x08209109309009d092,
    0x09a09309109209008e09908709d,
    0x09f09508608d0a6087096092091,
    0x19109100005300008e09a09109009c08709d,
    0x0990a708a08309109c09d,
    0x18a08a0000000a50a400005402c00009e08308208d0ab09f0a009d09c092091,
    0x08f08909109b090093,
    0x08a09b09e0a009909f08609c,
    0x0a209b08208d0ac0850a9088,
    0x08d08b09709108f094,
    0x09e08409208e098090,
    0x0a209f09709408f089090091,
    0x08b09709e09f09809b0940900aa088,
    0x08f08a0a20930a1098,
    0x09208e09b098091086,
    0x0840a109a09108f08d0980a9086,
    0x09108b0a10ab0a009a08609c,
    0x08d08a0830ad0850910840a908909c,
    0x0a709209009108408f,
    0x0a708a08909809f09e09c,
    0x08b08f08d097091094,
    0x08b09b0900970a809409f0880aa086,
    0x09908d08208b0980a808f0940900aa089,
    0x08409d0a1096090093,
    0x09c09108e096093085,
    0x1a10a10ab00001f0000aa0a709409108e09009308508f092082,
    0x08f0a308908c096090093,
    0x08909108f0860a70850a6083093,
    0x0a70850900a809309f0890a608308f,
    0x0910a708509c09f08f,
    0x08509609409009308f,
    0x0950870840920a60910940860930a8082,
    0x09c08f0900aa08909d,
    0x09a09d08809b090093,
    0x08409d09609508e0a909f091085,
    0x09009d0a7084093091,
    0x090094093092091085,
    0x0a808409e09f0a909208908f,
    0x09709b0840aa09008709d,
    0x082090093091094092,
    0x08d0950910a908809d,
    0x09f0950900910a909c08709d,
    0x09f0a80920930a9088094,
    0x19a09a00003700009f09009109208e0a908808f,
    0x08b09509009c0aa08f092089,
    0x09608709309d0860a009a09409108f,
    0x0900860a0096093091,
    0x090094093086092091,
    0x08f0a00a309d08c097,
    0x0960a6093092091085,
    0x0a708a0830840910a609f08909d,
    0x08e095094092091085,
    0x08d08b09509108f094,
    0x0a00850ad09208e08409808f,
    0x0900aa08908e09409509208f08b,
    0x19a09a00002c0000a109e08209a09f09d0a00ac092089,
    0x08908509e0a009a09d090,
    0x09509008f0a7092085,
    0x09109008d08b098093,
    0x0840a009209008d098,
    0x0ad0ab08300000b00008909409d09b090,
    0x1a30a309a08e09808d0820000430000a709d08509b090,
    0x09309b08709209008f,
    0x08d0a309909109b08a08209d,
    0x0930a60900aa08709d,
    0x09509408f08509d091,
    0x0900850a708f08e08a09809b,
    0x09f08f09d08809208d097,
    0x08709008d09a09309109c08f,
    0x09608e09f0940930a109508f085,
    0x0950870a909d09208509c0aa082,
    0x08509d08e08d09809b,
    0x09109c08f0a70aa089086,
    0x0ac0930850910900aa09d087,
    0x0aa0a908509c09108409008f,
    0x08209109209009d093,
    0x08909f09e09d098093,
    0x0a009e09909409d09b09309109608c,
    0x09d08a08e0940a0098,
    0x08f0a708808909f09b09e,
    0x08f0a108b09a09e09c,
    0x18f08f00003d00009008e09208d0a108c097,
    0x09b08b09508f09009c,
    0x09b098090088091093092,
    0x09a0960930920910ad09b08d082,
    0x09108f0a10a008b098,
    0x08509408d09809b092,
    0x08808f08d09909c094,
    0x0a90920a0097095093091088084,
    0x0960920900990aa08f08d08409e,
    0x0990a709109c08f084,
    0x09f09e09109c08f084,
    0x0a108509408e08f0ac08d09c086,
    0x19509500005400008f0ac08d08609f09b09e,
    0x09808a0a70a108208609f0930a9084,
    0x09308e0ad0ab09d0900a0082,
    0x08709309d0900a0098,
    0x08608b09e0920820850a609d093,
    0x0870a20960a109a09e08f,
    0x08a09f0930a10a0098,
    0x0ac0a609508709f0a1098088094092093091,
    0x08c08209808a0930a909109008f,
    0x08e08709f096093091,
    0x08d0980a808609e092,
    0x1a80a808300004c0000a609708f08e0a109509309e092085,
    0x0a109d09b09909f08609c,
    0x08d08609f0910990ad0a1084,
    0x08e0920a308d08c097,
    0x08d0ab09d08809f09b,
    0x09d09f08609c091093,
    0x09208a09f098091093,
    0x08a09f0a109809a0910930a9084,
    0x08e09f09809d09c094093,
    0x08c08d0910a10a0098,
    0x0a00920930a509b08609108d0ad082,
    0x09209f08e0860990aa0a908f09808b,
    0x08f0a708608909d09f09e,
    0x08609c08e0930a20910850ab082,
    0x09b09208f08d099094,
    0x08609309108f0900940a2097,
    0x0930a408b09d09208d0ab082,
    0x0860850a908409409109208d093097,
    0x19b09b18a08a08900006a0000960a109b0860ad0a609c091085,
    0x09f0a408f08e0ad0a6085,
    0x09f09908e09a0870a109309809408f,
    0x0a709c0860930920a008d0a109d08a0ad082,
    0x0a009f09e09209809d093085,
    0x09e0a408f0ad0a109809d087,
    0x1880880a40890000560000a309308609b09109208d0ad0850a8082,
    0x0940930870a608f08e086096,
    0x08e09909108509c08f,
    0x0a108508f08609f09c08d0ad08c,
    0x08f0a708608909d09f09e,
    0x38318328c08c18800028308338c18c08800004e01900019609619009018608618508508418908900005600009c08e0850a009b08d0ad0860aa082,
    0x0840a609209b09d08809c0aa083,
    0x0980920840a60860910930a8083,
    0x08d0aa08708308209309f0a00ad092085,
    0x0890a109809e09c09b,
    0x0890a109e09c09809b,
    0x08f0a708608909f09b09e,
    0x0940850840a708909d09108f08d096,
    0x0a508508e09e0840ad0a108308f,
    0x09b0a10ad09f092091085,
    0x08f0a6093091092086,
    0x18a08a00005400008f0ab08d08609f09b09e] = some [] := by
  decide +kernel

-- p = 89, a1 = 5, a2 in [5, 12], 370 certified tuples
theorem c15 : mainCheck2 89 5 5 8
    [0x09109009f09708e085,
    0x09b0920970a008908e0aa083,
    0x0920a708508909f0970900ab083,
    0x0a90870a409c085092097090,
    0x0aa0930a8097090084,
    0x0aa0970a009b0a4084,
    0x0a40a50870aa09b08309809f,
    0x0a909c0a4098090084,
    0x0a90a70a409809f084,
    0x0a90930a709809f084,
    0x0a909b0a4098090084,
    0x0a50860900ab0a109a083,
    0x1a40a408800002c0000a908308609a0a5084098090,
    0x0a70a009609408e0aa085,
    0x0990a908909609209009809f084,
    0x08b08609209a0960830900850aa084,
    0x0a10900a809609408e0aa085,
    0x0a70920860900aa0970a009a083,
    0x09608f0a90a30980a109a09209f085,
    0x0a90980970ac09a0920a308e085,
    0x0a60990860a90840960970a008e0aa085,
    0x0a009909508e0aa0ab084,
    0x0a109a0a40aa0ab084,
    0x0a50aa0a909809f085,
    0x09d0a90a209a0a4085,
    0x09a0920980900ab085,
    0x0ab09a092098090085,
    0x0a909709609a0a509f084,
    0x0a909f0980ab09009a0a4084,
    0x0a609209808f0990a10a9090084,
    0x0920a80a9096097090084,
    0x1830830890900aa0000610000a70970960a509f084,
    0x0990920970ab09f085,
    0x19009008b0890830aa00006100009c0960970ac08e0a4084,
    0x09909209609f0ab085,
    0x0880a00a20aa09c084092,
    0x0940a00a10a208d084,
    0x09d0a40a209c085092097090,
    0x0a209308f0a80a0097084,
    0x0a10980a009c0a408b083,
    0x0a10930980a00a808b083,
    0x0a10980a009a08b092,
    0x08e09109d0920aa09709609f084,
    0x0a609509e0a208409708e09308b08d0a9085,
    0x0a80930840850830a009709109a0a908d086,
    0x0a10980a009a092085,
    0x09809009e09708e0a308508b0a9083,
    0x0990970a10a909809e08d085,
    0x09709608709f09208d,
    0x09d0970900840930a108d,
    0x09f0a90850a209a092,
    0x09308409608d09809e,
    0x0980ac0a109a092085,
    0x0980820a909308b08d0ab0840aa085,
    0x09209809709609f084,
    0x09e08609a0900ab09209809f084,
    0x0920970a10a909809e08d084,
    0x0a10a90a209b092084,
    0x09f0a90a10a8092085,
    0x0850a30ab0980a009a083,
    0x0a10850980a009a092,
    0x0ab09709109d09e09f09809208d085,
    0x0970900ab0a808b092,
    0x0a209b0ad09808f0a4085,
    0x0940ab09808709f08d,
    0x0920a208609909809f,
    0x0940a109909809f084,
    0x0ab08808409409809f08d,
    0x0a90860850980ad0a409a092084,
    0x0920a209909809f084,
    0x0ac09208f0a909909e09f0980a4084,
    0x0840970a209909809f,
    0x09b09c0a408708f098090084,
    0x0870a50aa09709b08308f,
    0x09b0940aa0a90a2085,
    0x09b0ac0870940aa09808e085,
    0x0a009b0990a109309809f085,
    0x09c08d09209609f09409b084,
    0x09309708d09908609808508e0ab084,
    0x0930900ab0860a009908d,
    0x09a0a608609909809f,
    0x08d09909a0a609f085,
    0x08d09909a0a508e08f085084,
    0x0920a709908f08e0850860a2,
    0x0930a708708608d09909f,
    0x0a80960950ac09b0840940ab085,
    0x09c0850a709b09a09408d08f095084,
    0x09b0970a908608409f0990a109c095,
    0x09609d08b09c0950a1,
    0x09508e0ab0a80860a1,
    0x09809d09c08b0950a1,
    0x1830830a600003c00009a09008e09509209908409f0970ab09b09308d,
    0x09809609408609209009708f0a409b084,
    0x09908f09c09b093084,
    0x09d0860a109509908f0980900ab084,
    0x08e09a0a808c08409b093,
    0x09b0a509909808f090084,
    0x09a09609008e09909809f09b093084,
    0x0aa08608409f0a20980910a1,
    0x09909508e08b0ab0860920a1,
    0x08e09c0ab0920a1086,
    0x0970a00960ac0920a1086,
    0x0980990870960a00a1,
    0x09b09709a09c0a508f085,
    0x09709908e0a90a1085,
    0x09208408509908e0a90860a1,
    0x09a09709c0a408f085,
    0x18d08d0a200003900009909708d0ac0920a1084,
    0x09908e08d0a20920a8084,
    0x0980ac0a80850a1093,
    0x09c0a609808709609f,
    0x09e09708e09b08b0920a1,
    0x0a109609c09e09308d084,
    0x09208d0aa096084098090,
    0x09f09a08d0a80a4084,
    0x09a09909808a09f093,
    0x0970a708e09f0a90860840a1,
    0x09909b0a509808f086,
    0x09209709e0a90a1086,
    0x0a70ad0950ab09a093085,
    0x09508d08609909809f,
    0x08509708d09909809f,
    0x09b0950990ad09808e0a4085,
    0x0860970a209909809f,
    0x0970a409c09209808f085,
    0x0a30860a10970830980a008d,
    0x0a70ad09b0920a8085,
    0x0970ad08b09b09a093092085,
    0x08d09a0860a80a1085092,
    0x09808d0a70ad0a4086,
    0x09b0a408508609909808f,
    0x09f09b09308e0990ad09209808f085,
    0x18d08d0a90000790000980970920ad0a20a1095085,
    0x09709508e0a708d09f086,
    0x09308509708f0a708e08d084,
    0x09b09909a0a508e08f086,
    0x09208609709e0a20a1,
    0x08d0870860980a809908409609209f,
    0x08e09e09d091097085,
    0x09609009f09408e085,
    0x09e0880920a009708e,
    0x09f08809c09d092097,
    0x09009f0a009b0a5084,
    0x08809a09109609009f,
    0x08809408f09009f097,
    0x0960ab0850880950a008e,
    0x08709108e0960a0099090084,
    0x09508e0aa09d09109009608a083,
    0x09e0a908609a091097,
    0x09609508f09009f085,
    0x09e09d09709408e085,
    0x0910960900aa08e085,
    0x09108f09009f097085,
    0x0960aa0a009408e085,
    0x0920900aa09708e085,
    0x09608909408f09009f,
    0x09609408f09008409f,
    0x0a008e08609f08f09d085091097,
    0x0960aa0920970880950a008e,
    0x0960aa0a008809408e,
    0x09f09d09108609708e,
    0x18d08d09c00006f00009b0950960a90a008e08409f,
    0x08309a0890910960ab0a008e085,
    0x09e08909d09709408e,
    0x09d09109609f08e085,
    0x09e08f0a9091097085,
    0x09709508f08e0900ab085,
    0x09009f09709408e085,
    0x0ad09509408f08e0900aa085,
    0x09009208e0860aa0a009a083097,
    0x0860a20a009f09408e,
    0x09e0920a908609708e,
    0x09609409908808f0900aa083,
    0x09009f08809a091097,
    0x0900a209f08809408e,
    0x09e08f09d091097085,
    0x09d09a09709108e09609f085,
    0x09e09d09709408e085,
    0x0940ab09009f09109708e085,
    0x09a09008e09f091097085,
    0x0960880940950850a009f08e,
    0x09e0a908608509709408e,
    0x0910880940a80970a008e08509f,
    0x0a009609a09109709f084,
    0x09308e09e097090085,
    0x08e09d0990910980a008f085,
    0x08509108e0960a008f090084,
    0x09d0990910980a009008f085,
    0x08308f09e0980ab090085,
    0x0a009f09e08409c091097,
    0x09009f0a009b0a4084,
    0x0830850a00990860aa0980a508f084,
    0x09608e0900860ab0980a508f084,
    0x0900960a009a0a5084,
    0x09f0990910980a009008f084,
    0x0940a909f0970850a508f090084,
    0x09009f0910960ab085,
    0x0a009609008e0ab08609808509b0a4084,
    0x19009000007100009e09d09209f0970910a109008f085,
    0x0a909709f0850a508f090084,
    0x09608f09009e09709f085,
    0x0840a009d08d097092,
    0x08d0970a00990900890a308309f,
    0x09808f0ad09008d0a308908309f,
    0x0900a00960880970a208409b092,
    0x0a008509009f09708d,
    0x09609d08809709208d,
    0x0a00a109f09808d084,
    0x0960a009c098092084,
    0x0930a80820ab09c0a2085097,
    0x0a20930a009a08708d092097,
    0x0a20850830820a008b0930a8084097,
    0x0a008e0990a30ab08409f,
    0x08d0a50aa0970ab08b083,
    0x0a10a00930a808b08309f,
    0x0a10930980a00a808b083,
    0x0a00a808c09f096092,
    0x0a009c0a3085090096,
    0x09e09d09209509908708e096,
    0x08d08409f09d096092,
    0x09e0ac08408809a096092,
    0x1900901920920a308900004b00009309809d0830aa08508e097096,
    0x0940840a80a209a083097096,
    0x0840a309d08308d097096,
    0x09d0840a009f09a092,
    0x0a00960970ac08709a092,
    0x0930a90a008708d09f,
    0x0a008e0a409109c09809209d096090085,
    0x0970850840aa0950a109e08e08b,
    0x0910a00a8084090096,
    0x09708e0920ab0a009909108a,
    0x0a108e09d0a508409f,
    0x0980870a109d09109608e,
    0x0900960a009908708e092,
    0x0990a10a809d091096090084,
    0x0a10980a009a0a508b083,
    0x09d0930980a00a808a083,
    0x0aa0a509708608e096,
    0x0980910960a009908e087,
    0x09e0960910a10a808a083,
    0x0a108e09209c091084097096,
    0x0a109d08e0a009909009609108a,
    0x08e0a10970a009609209008f084,
    0x0a0093086099090096,
    0x09e0a80ad0a908f09008908c092,
    0x09408f09009f097085,
    0x0950840a90970a109f08608e,
    0x09e0a008b09409708e,
    0x0950a00aa09609f09708508e,
    0x09e08909508f0a9097085,
    0x09f09d08809a097092,
    0x08f09e09d097089092,
    0x09a09109708409609f,
    0x09d09809309609008d,
    0x09a09109f09e0980a008d090085,
    0x0960a90a409d09708f092090085,
    0x1a90a908b0890000140000a408908308e098096090,
    0x09e09309d09909608a091098,
    0x08709108e0960a0099090084,
    0x09109609e087099098,
    0x09e0960aa0880950a008d,
    0x09608d0a209e09009a0a4084,
    0x09708f0a9096098084,
    0x08509a09609e098092,
    0x08d08509a09409f08e,
    0x19209209c0000670000910840940ac09508e08f085099,
    0x09508e08f0a0084099,
    0x08d09a09409908508e,
    0x0a508708d09b09f09408e0a0,
    0x08809108f08d0990a0,
    0x08f0a0099093086097,
    0x09b0910a109f099084,
    0x08609809409f09008e099,
    0x08e09e0930860970a0,
    0x08f0990860a0093097,
    0x09208f08609808e0900ab085,
    0x09c0920860a208f08e,
    0x09109e0860a208f08e,
    0x09b0a00ac09709609208a,
    0x09009708e08609909f,
    0x09109708f09f098084,
    0x08d08f0900a8089092,
    0x09d0970840a109c093,
    0x0880960a209c09708e093,
    0x08b0980970a109c093,
    0x09109008208909208f0a80a208d084,
    0x08d0a30900a80890830a2,
    0x08909108d0990a209f,
    0x08309708d08f0a209f,
    0x0830a509b09709608509c0920a2,
    0x09e0990a008d09709509c09209809b083,
    0x0990960970a609b0830a2,
    0x09708d09c0a00960930a108e,
    0x08b09408d09f096099,
    0x09b09609409008408d,
    0x19e09e00006d00009108d08f09b09a09908e092087084,
    0x09108d09e09008f08e09b092084,
    0x09a0910a709f08708d,
    0x0990a509c08608408e0a209b094097,
    0x09508708308d0ab0970860a1,
    0x08e0ab0a80a50860a1,
    0x0940970a808b0a509909c083,
    0x0950870a808d09b0830a1090,
    0x0960a809309f086099,
    0x19709709409208a0910950000130000a708b08308d09008e099,
    0x09d0950870a90840a0097,
    0x09208c08e09909c0ab087094097,
    0x09c08409709508e0a1,
    0x08e0960a80a108409f,
    0x0a808d0980870960990a0,
    0x09609909c09009408f087,
    0x09609509308e08f0a0086099,
    0x09a09c08409b093097,
    0x0aa09d09508f08e0870990a0,
    0x09708e0960840a808609f099,
    0x09509a08e0920ab08b0830a0,
    0x0a508309c09408409708e099,
    0x08f08709c09508e099,
    0x18d08d09e00006d00009108e0970950a908f0870a0,
    0x08e09d0a508b0830a0099,
    0x0970960950a10870a0,
    0x08e09a0960910a008409f,
    0x0960860a10a009309f,
    0x0a008d0860a209c09509f0a10ab098087,
    0x0aa09c0a50970990a808b083,
    0x09c0920940a00a809708e09908b083,
    0x08b09408d09f08e099,
    0x08e09909c09008f09408b,
    0x09108b08809709b08c09f0980a7083,
    0x08808f08d099097093,
    0x0990a708c08709b098093,
    0x08e0a209808a0910a1,
    0x09c09809909009d08a0910a1,
    0x0a209c09508e08409f0990900960860a1,
    0x09009d0910a1099086,
    0x09d0a109309f086099,
    0x09d0a108c09309f099,
    0x0a90a109309f099086,
    0x0930850a209f09008e086096099,
    0x09c0a509708e096086,
    0x0990970a1096092086,
    0x09009908e09d08b092,
    0x09808d0850a808f08e0960920950a0087,
    0x08509208d09708e096,
    0x09209d09108e08d0840980a1,
    0x09c08e0a409008409d09808b0920a1,
    0x09809a08b0990a0092,
    0x0920a109e08e087096,
    0x09c08e0920840900a1096,
    0x0930a109e0960a0086,
    0x0980ab09109608e0a1086099,
    0x0990ac08408809a092096,
    0x0920a10840a2096090,
    0x09f09a08b0920a0099,
    0x08d0a109308409f099,
    0x0920a00990a109f086,
    0x08e0ab08a0910a1099,
    0x09608e0a508209a08d0980a10a0,
    0x09408e09d0830980a1099,
    0x08d09f0a80910870960a0,
    0x09b09f0910860a10a0,
    0x0990980a00a10ab08e087092,
    0x09f0a108b0990a0092,
    0x0900990a108e087096,
    0x09909a09508e087096,
    0x09a09f08e09708509c0a5086,
    0x0880a009108e0ab096086,
    0x08d08509a09309f099,
    0x0a20a80a1084098099,
    0x08e0a009608a0910a1] = some [] := by
  decide +kernel

-- p = 89, a1 = 5, a2 in [13, 44], 75 certified tuples
theorem c16 : mainCheck2 89 5 13 32
    [0x18c08c0a40840a70000560000900a109708f09908e0860a9082,
    0x09908f09809b0a5086,
    0x09a09208f0900860a2,
    0x0910a008f0900a10a809808d086,
    0x08208f08d09e090098,
    0x0950a90970960850a1099,
    0x0a408608909708e0a9090099082,
    0x09208f0a80840a109f,
    0x09d08f09008d0a9089092,
    0x09a09809008e09f0a30a9086,
    0x0860a809809709d09a0a0092085,
    0x0a909709d0910a7099086,
    0x09208c0820a808f0850a7086099,
    0x08f0ac0a10910a7099086,
    0x0920a809709d0840910a1099,
    0x0a809008408e0a2099,
    0x0a90970910a208e099086,
    0x0aa0a20a30900a009908f086,
    0x0990970a90910840a1,
    0x09e0860ab0990a108b09b0a8092085,
    0x18f08f09c00000019909900007907100009d0970860a809908e08a09b093,
    0x0910990aa0980a7086,
    0x09d09908909009708409b092,
    0x08609f09609709b092,
    0x09a09509008d0850aa0a00a80890a1098099082,
    0x09709108a0850860900a80a009808d082,
    0x09e0970860990aa0a008d083,
    0x0910a108909f0980aa0860a7083,
    0x0950970990aa0a7086,
    0x0910980ad0aa0a009f095086,
    0x0910850ab0a009e0a1096086,
    0x09d0970ad0a20a308f090086,
    0x0990a309f08509809b09508f086,
    0x09b09709208f09008d,
    0x0850a808409409b09009208d,
    0x09508208e09d09909a08f0910a0,
    0x09208e09809008d08f089082,
    0x08f09009e097089092,
    0x0900910a009608408d,
    0x08909b09709609208d,
    0x09208408209709609008d,
    0x09909109d08f0900a40840870a0,
    0x09b08409f09a0a0092,
    0x09909608d09d097089092,
    0x0a809b0a208b09a0840920990a0,
    0x09009a09109b08f0940a008e08d,
    0x09a09509709608409f,
    0x08c08b09b08e08f09709308d,
    0x08e09608708d09008f,
    0x0a509308809208d09a09509709009d082,
    0x08209009a0960950970a009908e,
    0x09b0990a80a109a085093,
    0x09f0a00a109608409008f,
    0x09d09b09109a08e09909309208a098,
    0x08e09d09a09808a093,
    0x0910990a508609209e09b093098,
    0x09009908e09b08a093,
    0x08f09809108a0930990a7085,
    0x0960a10ad0a008a093,
    0x0a009d09a093098085,
    0x08e09d09a09808a093,
    0x08d09a0a50a0085098,
    0x08e0ac08d0a70ad08a093,
    0x09c09109309208a08409008f0a7085,
    0x09708f0860a00a709909f084,
    0x09909c0a30a1090084,
    0x09408908209e0970900a1,
    0x1820820ac00006c00009209d08f08308d09b0a40a0084,
    0x09e0a309a0820a009808d,
    0x09a09309c08f0a309808708d,
    0x0880a309a0820a009808d,
    0x0930a109e0960a0086,
    0x09b0ad09a0a60860840a0,
    0x08209808e09708f08d,
    0x09608c09409008f099098] = some [] := by
  decide +kernel

-- p = 89, a1 = 6, a2 in [6, 13], 376 certified tuples
theorem c17 : mainCheck2 89 6 6 8
    [0x0a208e0a609009409b0ab083,
    0x09709009409b0ab083,
    0x0940920a109b0aa083,
    0x0850aa09b0a0097092083,
    0x0850950a608908e0a10ab092083,
    0x09c09208e0970a009b0aa083,
    0x0970a009409b0aa083,
    0x09b0970aa0920a309408e083,
    0x0970900950ab09b0aa083,
    0x0a109509408e0890a009b0aa083,
    0x0a509509009409a083,
    0x0a90a50910a309a084,
    0x09609409508809a090,
    0x09909509a0920a3090084,
    0x0970890a009509409a,
    0x0940840980950a009a09b0aa083,
    0x0930a50890830a209b090,
    0x0aa0ab0a208609809009a,
    0x09909409109a0920a3083,
    0x0a10920ab0970a90a309408f085,
    0x09908e08909509408c0a009b0aa085,
    0x0970a009408509509a,
    0x09a0920960a40900aa085083,
    0x0970880a009509409a,
    0x09c0a50a908c08909d0a3083,
    0x0a90930a30890a009a,
    0x0a009908609509409b09a09108c0ab085,
    0x0a30a009409509a083,
    0x0910920a10aa09a083,
    0x09c09a0a50a909d0a3083,
    0x0970920960950a40a009a083,
    0x0950920960aa0890a009a,
    0x08d09b0990920910a309409a083,
    0x09809b09a0a009909509408908e083,
    0x09309a0920910a3085,
    0x0980920860a308b0ac09508509a,
    0x0a90950a10aa0880890a009a,
    0x09a0910a108f09808509b0950aa090083,
    0x0930a50910a209b085,
    0x09109309b08b0850920a3083,
    0x0940910a109509b084,
    0x08609809f09409509b,
    0x0920a309509b090085,
    0x0a409f09208409809009508509a,
    0x0910850840930920a209b,
    0x09a0980ac0a40a509009b084,
    0x0910a909a0aa0a109b084083,
    0x09a0a40920910a3085,
    0x09b0a4096092097084085090,
    0x0a209509a09408809b08409f0ab085,
    0x09408d0970ac09b0ab092083,
    0x0900a609308f0a9092083,
    0x0900a408509c09408d092,
    0x09c0a008409809408e092,
    0x09a0900a40830850a908b092,
    0x09009509b0ab092083,
    0x09a09008e0a40a30a9083,
    0x0930850970ac09409c08d092083,
    0x08d0890a10970a009d08b09b0aa083,
    0x0970a108d0a009c0ab09d089,
    0x0980850ad09509409c08d092083,
    0x0a408608509709209109408d,
    0x0930950a308809f08d,
    0x0a20950870a309f08c09a,
    0x0930950940a709f084,
    0x08f0a20980900a50a6092091084,
    0x0830a50980a209508409909a09f,
    0x0a809309209b08d0a309a094083,
    0x0970900ab0920a3083,
    0x0a109b083098097090,
    0x0950a20a80a408c08b0a3083,
    0x0950a209b0a40a308c08b,
    0x0970a009b0a40a308c08b,
    0x0920980880ab09f08c09b,
    0x09509408d0920a308b083,
    0x0a409408d0aa0ab08c08b,
    0x09b0ab08c097091092,
    0x0840950a209b09308d0a9083,
    0x0970930910a908609a,
    0x0980910920a30a9083,
    0x09208209e0930a80900890a3084,
    0x0820a809309209e0aa090089,
    0x0a30870980910830a10930920ac08609a,
    0x0880930a109809e09a,
    0x0ab09109409a08609809e08d,
    0x09d09509209008a09409809108308d,
    0x09808509709f09509c09408d083,
    0x09508909e0a909308308d,
    0x0980940830870970a309209108609a,
    0x09809408909109008a0ab08d,
    0x0820a20960980a009d08b09b0aa085,
    0x09308309509409a092,
    0x0a208d09609508c0ac08509c0aa08b,
    0x0a009709509109309c08d08b0a9085,
    0x0970890960a009d09a08c0aa083,
    0x09a09009809308e0a30a9083,
    0x09b0950a009c0a208908e08c0a408b0a9083,
    0x0a909709308b09208408609b0ac09808e085,
    0x0a208809b0a00a409a08c0a908b,
    0x0a209609a0a009c09809e08b,
    0x0960850a30a909208b098091083,
    0x0a80950aa08408309709309d0a308e089,
    0x09d0aa08b09509a092,
    0x09d0aa0950a308c08b09a,
    0x09508909b0ac08d09709d08b092,
    0x0910aa0860a209c09209809a09e084,
    0x09e0960900a80990930850a9091092083,
    0x0a20960980a008609a,
    0x09c0980970910860a309a08b,
    0x0970930a30a008609a,
    0x09409b0a209a09809e0a309d089,
    0x0970980910a308609a,
    0x0890a20a10980a009a,
    0x0a309509a0840a9098091092083,
    0x09509b0860970910ab09a08b092,
    0x09508609c08d08b0970850910a308c,
    0x09b09809108e0950a309d09708d09208c,
    0x0980a608908b097091092,
    0x0a209c0ab0970850910a308c,
    0x0920960a309909409309109a083,
    0x0ad0960a809d0a209208b09b09809e083,
    0x0a209509b0a408b08c092,
    0x0a20950a109b0aa08c08b,
    0x19509508e0880a60a00000070000aa0920a30a9083,
    0x0930870a809109508408d0a3083,
    0x09809a089097091092,
    0x0980950a30880890a009a,
    0x09e09a09909408e0960a40850a309d092083,
    0x0a20950a80a90a308409e09809d09a083,
    0x0a80910a709508d09309408e089,
    0x0a209a084098091092,
    0x0890a20a10980a009a,
    0x09a0aa089097091092,
    0x0a00950a80aa0a908c08b,
    0x0950960a009a084092,
    0x09209809e09c0a408c084,
    0x0950940920a109c08d085,
    0x0a50950a70850a409208a09f,
    0x0950940980870a009b,
    0x09209909508e09409b09809108c085,
    0x09e09508409d09909409809f08d08c,
    0x0950870860850a309809209108c09b,
    0x09d0aa08b09309a092,
    0x0a30840a009809d0aa09208b09a,
    0x0a209d09a0910890aa08409709e092,
    0x0a109a08c0980aa09208909e,
    0x0950860a909008b09409208d,
    0x08c09d0970a309209609f084,
    0x0a509609209809f084,
    0x0900950a80a408c084092,
    0x08708609708d0a209309c098091092,
    0x09b09809f09508d09c094084,
    0x09909209809e0a4084,
    0x09309c09a0980910860a3084,
    0x09309b0830970a308909f,
    0x0980920850950880910a308609b,
    0x08a0aa09109208d08c0ab08b,
    0x0980a509709e0a4084,
    0x0870910940aa08d08b0ab08c,
    0x09f08408b09208c0a108d0a3083,
    0x0ac18708708600003600008908709508309208d0ab09d08b,
    0x0870860a208f09309a098091092,
    0x0920a309509c09408d08c085,
    0x0990a308509709e09408d084,
    0x0a208d087099097091092,
    0x0840a00950a309308308d,
    0x09f09109809d08409509a092,
    0x0a208f08b09309b098091092,
    0x09d0980940900a40990860a309209f08d083,
    0x08409509409909809f,
    0x0990900a4098092091085084,
    0x0840950a209909809f,
    0x09e0950930a408d0840a9083,
    0x18e08e0a60a50870000040000a40950840a209a092,
    0x0a409409209908a09809f,
    0x08d0a40970a308909f,
    0x0930910a909508c09208d,
    0x0a4099098091084092,
    0x18c08c0890000520000a40870840a109809f09a,
    0x08d0a4089097091092,
    0x09808d089097091092,
    0x09208e09e0a40940900a70a309d084,
    0x0a209409208c08609909809f,
    0x09e08c09509309408d,
    0x09509c0a50a4092091084,
    0x0900a20950a70a109c09d085084,
    0x0a30aa09b09809709208a09109008b,
    0x09c0980ac0a409209a085084,
    0x0a20a508608b09909809f,
    0x0840ac08e09809708b0a30910940a409208d08c,
    0x08d0aa089097091092,
    0x0a80970a009b0ab084,
    0x08d09909009a095084,
    0x0990930880910a2095,
    0x0a70a608308408e0930a2,
    0x09f0a90a20a508f0a608e083,
    0x09409309208d08409b,
    0x0950aa08708c0a009b094,
    0x09309108d08309a094,
    0x08509209609f094095,
    0x09609208d0ac083095094,
    0x09309108d0ab08409a,
    0x19e09e09700004f00009208e09609108d0830ab094084095,
    0x08e08c08509208d0ab084095,
    0x0a70a209208d0940ac084095,
    0x0910a10ab09b094084095,
    0x08e09c08d084095094,
    0x0920960ac084083095094,
    0x09609009a095094084,
    0x08909009a08d094095,
    0x09009a08d094095084,
    0x08d09908809f095094,
    0x08f0940930a308409b,
    0x0920aa093097089090,
    0x0950a208a09909408f,
    0x08e09c0930a3083085095,
    0x0930920a308909f094,
    0x09c0910a10890ab08e08509a,
    0x09408e09b0aa08309a,
    0x0aa0a109c09308309709408808e095,
    0x09408e09b0aa08309a,
    0x09408e09b0aa09a083,
    0x09409208609708e08f09a,
    0x09b09909508808f094,
    0x09b08d0990880a0095094,
    0x09008509709208d09408f09a,
    0x0930920a308909f094,
    0x0930920a308909f094,
    0x08508f08d09b0920a1094,
    0x09308d0a408909f094,
    0x0930990980a0088090094,
    0x08809f09a09b094095,
    0x08b09509908e09b09a,
    0x0950900a40990830a009a,
    0x0a50930970990890a408e094084,
    0x0870910950930a2094,
    0x0a009008d0ab0aa095083,
    0x0a509508f09408d09b0ab09e088,
    0x08e08d0a409b09a083,
    0x08608d09408e0aa09b083,
    0x0910930860a209a09b,
    0x0980990880a0095094,
    0x0a109c09808909409508f,
    0x0a508d09209b0950a308809f,
    0x0a50a409908909f0910930850920a2,
    0x08d0a408908809f095094,
    0x0a509809f0a009909a08e088,
    0x0a508808709a09809909f,
    0x0960a408f09b085094095,
    0x1960960a70000300000860890aa08a08f0940ab08809a08e,
    0x08e08408d0a20a109c,
    0x08e0a108309b09c093,
    0x09508e0ab0830a1092,
    0x0a90a209b09c093083,
    0x09a08908f095093092,
    0x0950830a20a109c093,
    0x08d0980a308f0840a909309208e094083,
    0x0960a009b09c08408d,
    0x0960830890a009b09c08d,
    0x0a70a009c0a2084093,
    0x0960a009208d0ab0a208e089,
    0x09608908e0a20a1093,
    0x0a009b0ab0890a109308e09c08d,
    0x09608908e09b09c08d,
    0x09208908e09b09c08d,
    0x09309808e0a908909d0a209208d,
    0x0a708908e0a20a1093,
    0x09408909d09b09c08d,
    0x09d09208d0a30a9083,
    0x0a709c0980a20a0084092093083,
    0x08a0920930a109d0a2,
    0x0aa09c08409808d09b083090095,
    0x09c09d0990960950ac09a083,
    0x0940900840950a109c,
    0x09708f0940a3093084,
    0x0930a308d09908809f,
    0x0950960a008609209a,
    0x09309009a08308d094,
    0x08e09b0a309a0a208308d,
    0x0840960a009c08d09a,
    0x08d0ab0a1085092095,
    0x0980ac0a109a085093,
    0x0990850900920a109a09c094084095,
    0x08f08e08d0990ac0920a8093084,
    0x0a90990ac09209a084,
    0x0ac09208d0840950a209a,
    0x08c08d09909e09c09a,
    0x0a30950a20970a009e09a09308d084,
    0x09409608f09c08d084,
    0x09209609508c094090,
    0x09a08309909809f093,
    0x08d0860a709209b08f09c09a084,
    0x0930870950a708d08409f,
    0x0a409d08c09509408d,
    0x0a708709408d09509a09909309e0a2083,
    0x0a208808709108309a0a60920850ac084,
    0x09108f08809c08b0970900ab093083,
    0x09708d0900a80a109c083,
    0x09e08309c09609d0a809208b,
    0x08f0920ab0950830a109c,
    0x0930950830a10980a009c,
    0x09609d0830950a109c,
    0x08f08609a09b094093,
    0x08708408e09a09409309b,
    0x0a309c09809408f083,
    0x0a009c0a40a3083094,
    0x09b09c09808f094083,
    0x0920a309809408f083,
    0x09b09c09808808f094,
    0x08409b0950a2093094,
    0x08f08708e08409209c09309b,
    0x09908708f09409309b,
    0x09208f09c09308409b,
    0x08e0a209c08409309b,
    0x09608709409509f09a09c09b093,
    0x08409609509409a09709c09f,
    0x0ab09d09608408f09708e08609a09c,
    0x0950a309209b08708f09c,
    0x09609209a09708708f09c,
    0x0a308708e09a09c09b,
    0x0a308808709d09a09c09b,
    0x08809609209d09009a09708f09c,
    0x0940ac0920a808c093,
    0x09f08b09908d08809109b093,
    0x0920a809808c094090,
    0x0a308e08609a09c09b,
    0x0a308e08609a09c09b,
    0x0a708d0990a309f093083094084,
    0x08f0a308609a09c09b,
    0x09209709b08409c08f,
    0x08808d09909f09b09c,
    0x08509c08d09909809f,
    0x0950a209808a09109a,
    0x18d08d00006d00008d0ab0950920910830a1,
    0x09009608f0ab09208b09b0950860a1,
    0x0a70960990ac09a092083,
    0x0a708a09609909209109a083,
    0x0a70920a80a009909509d083,
    0x0a70890a50960990910a009a092083,
    0x08509709d09c092095,
    0x0a509409808709609d09908e,
    0x09508e0a408609a092,
    0x09508e0a408609209a,
    0x08f0920a809c08b095,
    0x09608709d0a809908f09209808e0a4084,
    0x08d0a608a0910a1092,
    0x0950a409909108309209a,
    0x0a50960950870850a408309a09d09908e,
    0x09b09809108609a092,
    0x08209509f0a209809209109a,
    0x09f0960900860950ab0850920a1,
    0x19809808f0000650000a408209909809408d08809b09e0ab086,
    0x09f0980a009909d0a80a1083,
    0x0870a40960950a008e09909d08b0a8083,
    0x0900940a209c093083,
    0x0920a1096090093083,
    0x0960830980a1093090,
    0x08d0830890a20930920a3082,
    0x09409309008509209c,
    0x09e0a109a0930ab0a308d083,
    0x08209209c09b08d09a,
    0x09209c09b08609a08d,
    0x0a009c09b09a08d086,
    0x09209c09b09a08d086,
    0x0970a209408d090098083093,
    0x0a509b0a10840a009c094,
    0x0a40910890a808d083090094,
    0x09f09b0980a209c09709e09a,
    0x09008608e09209509309708209408d,
    0x09509808d09e083094093,
    0x09a09209009309709f09409508d086,
    0x09209c09b09308d086,
    0x09c08309409309a08d,
    0x0970980a50ad08409c,
    0x0a309409b09a08d083,
    0x08e09409b09a08d086] = some [] := by
  decide +kernel

-- p = 89, a1 = 6, a2 in [14, 44], 301 certified tuples
theorem c18 : mainCheck2 89 6 14 31
    [0x0a40940a309c093095092083,
    0x08e0950a90a8093083,
    0x0820a209b09c0a9093083,
    0x0850830950980a209409308f,
    0x0a309208508309508e0a2093,
    0x0990ac0a30950a9083,
    0x0990a80ac0a40940850a308f092083,
    0x08408200018418200007101c0001990991860861840841820820a500006c0000a808309009509708f094092,
    0x0990ac0a808c0a409c094084,
    0x08909709b0a2090092,
    0x0a109c09209609508f,
    0x0990950930a308909f,
    0x09908e0ac0850950a80a2083,
    0x09909f0860a2093092,
    0x0a208f08708608d0850940920a9082,
    0x0a308808e09b09c08d,
    0x0940ac0a80850a1093,
    0x08e0830850a109a0820a809b08b093,
    0x19d09d08c0860ad08900000a00009608e09b09c08d,
    0x09408308e0a909a097082,
    0x0a308e0a90850a1093,
    0x09608c0a009d08309b09c08d,
    0x0910860820a109b09c08d,
    0x08e09b09a0a8093083,
    0x08808e0a309709b09a09d08308d,
    0x0ac09709608e09b09a08c08d,
    0x0a708e09b0a1093083,
    0x09d09b08809c08f08c0a408b0a9083,
    0x0930a00950a30a9083,
    0x0a309b0980ac08509a092083,
    0x09808c09709b0a309a0a208e0a9093083,
    0x0950850820a30a209409909c08d08e088,
    0x09108d0a9092085095094,
    0x0a10850aa0a209208d08209a,
    0x09c09308d0a908c08309508e094,
    0x0a308509209b08409a08e094093,
    0x0a808409f09609809d09b08d08b,
    0x0a30a90880a408400000a00009609c09508a0a209308f,
    0x0850a809c08c08409508e0a2093,
    0x09c09508e08c0ab0890920a309b0930a0086,
    0x08e08a0960910920980a20930a9082,
    0x08309b0ab09c09808e08c09a,
    0x0ad09609508409a08f09209b09809e086,
    0x09408d08908e09309209b09e09a,
    0x08a09b09609809c0a009a08d,
    0x09b09909709609308909a08f08e09408d08b,
    0x0950a708a08e0a2093,
    0x09a0a208a09908f094,
    0x09d09c0a10940a809508509209a093082,
    0x0860820920a308a08e0a2094093,
    0x0950a708a08e0a2093,
    0x0a30960a508c09209109a083,
    0x0a309b09809109a092085,
    0x0a309809c0940a20a009309209a08c,
    0x0a009308309208408d0a308b094,
    0x0a80a40a009208808e094,
    0x08e0a40950a9083094,
    0x0a70980900ac08d08c0a3095094083,
    0x0ac0aa0a308c0a9095094083,
    0x0a20a008e08208b0a409808308708f0920a3084,
    0x0a80940ac0950a30aa09a08e08c08b,
    0x0940a50ac0850a8092093084,
    0x0950820a20850930a309a08e089,
    0x08f08d0a909a09c093091086,
    0x08e0950a20a8084093,
    0x0900a809e0a20990a009208d084,
    0x0a308a0990910a209508d083,
    0x0a20a80840a009909508f083,
    0x0990a20a00930a809508d084,
    0x0a30830850910950a2093,
    0x0860a008e09409c09808209a,
    0x09b0950970830890ad08e08c0930a3086,
    0x0940a709108c0a1093,
    0x09b09909708809d08e08d0950860a308c,
    0x09a0a80a709908e09d08c086,
    0x0900a908d0a308908209a,
    0x09708609c09809109a,
    0x09a0890a20a908e09b08b08d,
    0x0a308a08e09b09c08d,
    0x0a20a309c08409808f,
    0x09b08408308f0880a909c0980a008b,
    0x0a209209b09918e08e0880000290000840ad09608e08c09c08d,
    0x0950a20930890a30a0086,
    0x0a70930970a209909d08909209408e,
    0x09708909d0a209408d,
    0x0a70a209d08e08909a09b0920990a008b,
    0x0a308a09509f0a209808e083,
    0x0a30a009f09808e08b08c0950a9083,
    0x0840990a709308e08f094095085,
    0x0a30960910850a1093,
    0x09b08a09109c09408d,
    0x09709508a09109408d,
    0x09b08c09c09908f094,
    0x0a808c09708f09408d,
    0x09908f08d0870860a808a093091095094,
    0x0a709d09a0900a809408d085095,
    0x09609008d09309408b095,
    0x0940980a00a8092093083,
    0x0a50940a00a80850a308d092083,
    0x09408e09c09b0aa086,
    0x0ad0a709509e08d09b08809c09409808f083,
    0x0ad09608508d0aa08f09209b09508809409e086,
    0x0830a709509c0860ad08c08d,
    0x0a308409c0940980a208e08d083,
    0x0a808d1920920a30850000190000ac0a60aa09208e0a9083,
    0x0a70960a508909a08509409308e08f092083,
    0x0980a30a00950a9083,
    0x09b0a40a008c0a9095083,
    0x08208e0ac0980840920a30a9094083,
    0x0a30a80940a008409a08e09809d083,
    0x0a80aa08c09508f094,
    0x0980a309c0aa09509208e08c08b,
    0x08e09c0aa0950a908c08b,
    0x0a50960a00a808c0a308d092083,
    0x09b0990930920a00950a309f088,
    0x0940a70a609909808f08e084,
    0x0a80a20a709809908f09a09408e08d08c086,
    0x0890a30950940a20850930920a0086,
    0x0a2089091095093094,
    0x09908d0a6089095091092,
    0x1a60a618f08f0830000790000a208b09d0a00860890a108c0ab09a095092,
    0x0aa08609309208f09608e08d09c,
    0x18b08b08c08618508508400000600009309909b09c090,
    0x08d0960aa088098090,
    0x08c0920850980a009a0a808d083,
    0x08f09509308d08409a092,
    0x09508f08409c09208d09309b,
    0x0970900920910a00a4099083093,
    0x09a0940a309b08d083,
    0x0a508e0a00950a90a8083,
    0x1a90a908300003d00009608f0840aa0930900a1092095085,
    0x08a08e0930a109c09a,
    0x08900018900005302c00018e08e18208218808818508518308308600007a00009308508d0a309508408f09d09b,
    0x09d0850950a209209a08a0aa082,
    0x0970a409408a08f0a2,
    0x0a808b0a900000a00009309909b0a208f,
    0x0a50ac0aa08509509408d084,
    0x0a109908708809609c09208d08e091095,
    0x0a50a70850a40950a208a09f,
    0x0950900a209209a085,
    0x0860920950a209f09a,
    0x09d09a09408509508d,
    0x0a50a00870aa08509f09209a09408d,
    0x0840a109c09409508f,
    0x08409c09608d09508f,
    0x09b0890880850aa09f0a209208d,
    0x09609309209a08709b09809e,
    0x09f09809409b08509c0aa09308f095084,
    0x09908a0980960920a009a084,
    0x08f09308609408d08b0a8092085,
    0x08a0a008509a0830a20aa08209b,
    0x18f08f00004b00009409309709109d09c08d09b083095,
    0x19309300007900009d09c08509309408f0a209b095083,
    0x18c08c18508518308308600002e0000a50860a109608f09509208a0930910a8083,
    0x08209b0930a1094092,
    0x09709008d09408b0920a1,
    0x0940a50ac0920a8084,
    0x08d0a20aa09208c0a809c084,
    0x0a40960920880a0093095094,
    0x0940a50ac0920a8084,
    0x0980a409508d08e0a2084093,
    0x08e09b0950a209108609a092,
    0x0860a408b08e09b0920950a209a,
    0x0a308408309709f094093,
    0x0990a308e08d094092093084,
    0x09909e08d0940850a8092093084,
    0x0a50950aa09309208909e,
    0x0850a509508e08d094093084,
    0x0990980000070000aa0a90a20a80a1084,
    0x0a709e08e0a90a20920a8084,
    0x0a50a208509309c09408e08d084,
    0x0a409308a0880a20a308909e,
    0x0ab08508408c0aa09a0a1093092,
    0x0a40a109b0920aa09308d084,
    0x09a08309909809f093,
    0x09c0970a408b09008909f08d0920a1,
    0x09c09709609008909f08d0920a1,
    0x0a708318d08d09e09900000d0000960890a608d08409809f,
    0x09f09708e08d09408b0920a1,
    0x0a50850a709808e09e09409209308d084,
    0x0990a209c09e09308d084,
    0x19209200003d0000940a70950aa0a009e09c086,
    0x09308f0950aa09c084,
    0x08f0a909c09a09308d084,
    0x0930a509609e09c084,
    0x09508f0910a209a09c084,
    0x0840930a109e09a09c,
    0x08e09b09c09308b08d,
    0x09609308f08d09c086,
    0x09308f0950aa08409c,
    0x09409608b09308f08d,
    0x09409009209308b095,
    0x0990a809e09c0a4084,
    0x09a0970a008b09b08d,
    0x0a30880860970a009508d,
    0x09908e09e0950a20a8084,
    0x09f0850830aa0840940920a209e09b08d,
    0x09f0920a30a90a4084,
    0x0a709008408208f09a0a909309508c,
    0x0a50a409f09c0ad0960a008608409a,
    0x09509209608e08b0aa08d08609c,
    0x09408a090092093095,
    0x0990920860850950980a408e094084,
    0x08f08d0a808c09c094,
    0x08d09209609408a093095090,
    0x08209209b09c095094,
    0x0980950a00920880a808d083,
    0x08f08d0880a809808c090094,
    0x0970920a808b095090,
    0x08f09409609009509c0aa08d08b,
    0x0940a50a008608c0920a8084,
    0x0920880a80980a00840950a4083,
    0x0930a50ad08508f09608e09209a084,
    0x0980a00920a80a4084,
    0x09609209b09409508409c090,
    0x0a50a00920a80a4084,
    0x08d0a40960a00920a209e088,
    0x09909209808e0a4084,
    0x0870920990a409808e094084,
    0x0990930950ac0860a2092,
    0x0930860a30a10a908e09b084,
    0x08309909809e08e08d0ab09b086,
    0x0a209909808a09f093,
    0x0a50a008809e08d0ab09b086,
    0x0990950930a308809f,
    0x08d0890a808a0940a209209c08e0ab086,
    0x1940940000560000890a60920860980910a1,
    0x09c0ad08b0ab0980860a0093,
    0x0870820a60ad08d0920850a1,
    0x0a508f08709008509709109908e09309208d,
    0x0a30950ad08b0ab083092093,
    0x0830930ad0970820a009908d,
    0x08d0ad08209909509808e08a09d093,
    0x0950900a409909108609209a,
    0x08d0ad0860830990a009809d09a,
    0x08509a0980990830930ad08d084,
    0x0930870a70970a408e08d084,
    0x09909809108a08e08d092093,
    0x09b09a08908609109808e08d093092,
    0x09a08908d08c09908e098094091093092,
    0x09d09208d08c0ab0a1083,
    0x0a70a508709709408e08d084,
    0x18608600007e0000a20960870940a909c084090,
    0x0930980ad0a908c0a1,
    0x09909309808609509608d0920ad0a1085,
    0x0a009a08a0850890a10830930ab082095,
    0x09508d0a009a09909308c0ad086,
    0x09508d09908a09809f,
    0x08709508d09909809f,
    0x0990850830ad0980a10a909508c,
    0x0850a80a70950a20830ad084,
    0x19409409209108509609500004900008908d09909809f,
    0x18b08b0000560000a30930850ad08309509408d0a8082,
    0x08f08d0aa0a1092095086,
    0x08d0a80940960ab08908809e,
    0x0930a508709709e09408d,
    0x09809408a08d09909e,
    0x0950a30930ab0aa083,
    0x0a30a009c0aa095083,
    0x09d0a308609409508d,
    0x0940a008b09b09a08d,
    0x09708d0a808b095090,
    0x09808d0a808b095090,
    0x0850a70ad0950a20840a8083,
    0x08d0960920990930a308809f,
    0x09908d0830a20940ab08e09a086,
    0x09408e0a209b0aa086,
    0x0980a009a08d0aa086,
    0x0980890a00aa08d08c0ab086,
    0x0980a009509209b08d0ad09e088,
    0x0a40a70990980ad08c086,
    0x0a109209809608c0a409408d08609e,
    0x09108608d0aa09409f0ab09e089,
    0x08f09b0920a1095085,
    0x1830830a900007d0000a30990aa0980950920ad086,
    0x08d0890a80910860a2095092,
    0x0940930a50a60ad086,
    0x08708f0950a509a09909308e0a2083,
    0x09f0860830aa0a209b09408d,
    0x08b0850a80840a70970ad0a2083,
    0x0920820980990850930a708d08c0ad086,
    0x0a50ad0950a90a8083,
    0x0a10830a908409809409508f,
    0x0950940890a808d08c08f0a908b,
    0x08409c09609409508f,
    0x0a708b08a08f09908409009b09c,
    0x08b0a109909d09b09c,
    0x0ab08408308c0aa09c0a1095094,
    0x0a50ad0950a90a8084,
    0x0830a309509b08d09f089,
    0x0960a308d09909309208908809f,
    0x08d0990a20a308808909f,
    0x0a20990a80a70ad084,
    0x0a80a208308b0980a708d09c0850ad084,
    0x09208d0850a309909309408609f,
    0x0ab0aa08409e08309909f0a209408d,
    0x0a109c0960a70ad085084,
    0x1890890a700002c0000ab09608b0a808a0a309c08e089095092091,
    0x0a80870860a2093091092,
    0x0aa0ab0840830a808c09a0a1093092,
    0x1890890000001930930000580560000aa0930840850ab08d09b0a2092] = some [] := by
  decide +kernel

-- p = 89, a1 = 7, a2 in [7, 18], 333 certified tuples
theorem c19 : mainCheck2 89 7 7 12
    [0x0970a408809a09009f,
    0x09009409c0ab097083,
    0x0920a10aa0ac08808e,
    0x0920a10ac0aa08e083,
    0x0a20900910a10850a508409508e,
    0x09c09d0970ab0a50aa084083,
    0x09608d09a09008e09509109f084,
    0x0870970a509009109608309a,
    0x0920990870a209a096091090,
    0x09008409f09d091097,
    0x0aa0980880a209009a09509109408e09f084,
    0x0990920890aa08508f0a00a4096091083,
    0x0910a109f09a0a508a083,
    0x08f0910980a5083090,
    0x0930910a10860a20a508a09a,
    0x08b0aa0960910950830ac08508e,
    0x09308f09809109609008e0aa085,
    0x0910960aa0ac08808e,
    0x09f09d09a095097093099090083,
    0x09f0950910a30ac08808e,
    0x08a09909309809609109408f085,
    0x1a20a20a800004c0000a40a00830a609009309909709508e084,
    0x0960900a008a09f09508e,
    0x1a20a20a800006c0000a50960880a409009509309d09709a0a008e08a,
    0x09709f08309509408e,
    0x0a50a209f09509408808e,
    0x1a40a400000019409400006c06b00009609409309009909209709508e084,
    0x0950920960aa0a008808e,
    0x09308d0960980a009108f084,
    0x1980980a70a100003d00009609308f09109709509008e0aa085083,
    0x0970950a009408808e,
    0x3831832a70a719d0002830833a71a709d00004f01900019109118f08f18e08e18208208d1a10a100005700009508f09409208e0a40900aa085083,
    0x0910a50970960920a4090089083,
    0x09608d0900a409d08f09408e089083,
    0x09909608d09009309a08e095092097085,
    0x1ad0ad18608608d00003700009808409d0830950aa09f08f0900a008e089,
    0x09f0940950a009a083,
    0x09d09509608f09009f09408e083,
    0x0920910a909309a097083,
    0x0980900a009309709408e083,
    0x09209109f09909609409709d09a083,
    0x0970910000610000ad0880890a009f09a,
    0x09109c0980aa083090,
    0x0910980ac09b090085,
    0x09509d08f091097090085,
    0x09008809f09a092097,
    0x0a109d09708e0a5084090,
    0x09309709508e0a5085,
    0x09708f09509b0ab0840a5090085,
    0x09109c0980aa084090,
    0x09209108f0a208e0a5084090,
    0x09709609d09509408f090083,
    0x0910980aa09508f090083,
    0x08409909709109609f09408f085,
    0x09d08a0910980a009b,
    0x09609d0980a509508f090083,
    0x09d0990910980a008f090083,
    0x09509d09709408f090096091085,
    0x0970910960a609f0a5085,
    0x08e09d0910980a508a085,
    0x09609409009208f0a40aa0a80980a5085083,
    0x0a40900840960830910980a50860a209b08e,
    0x09f09a08b0a5098091084,
    0x09208f090097091096083,
    0x1a70a708600001800009d09208e0910a009f09b0840980a5083,
    0x19209200000e0000980950850870a40900a509f08309b,
    0x19409408d00003700008f08509e0980920a208e09f08a,
    0x09209009709109608309b,
    0x09809309108309709f0880a508709a,
    0x09208f090097096091085,
    0x09009e0880ad09a08e09f08a,
    0x0a40970940920ac08808d,
    0x08d0960980a509709209d083,
    0x09109608d0970a5084,
    0x09109409c0ab097083,
    0x0a10ab0a009b083098097,
    0x09009409c0ab097083,
    0x08f0940900a80ab083097,
    0x09109509c08409709d,
    0x0a109509009f08809708d,
    0x08e0900a508c0890a30850a9083,
    0x0920900aa09609308e083,
    0x08f0900960a5092083,
    0x09508f0850a50ac09b08e08809f097,
    0x0900aa09409c08509f097,
    0x09308b0830820a009a0a908808d092,
    0x0950aa0920ac08808e,
    0x0910900960aa08808e,
    0x0930a90830880a009708e,
    0x09009908209509b0a508808e09d,
    0x0940a109d09308808e,
    0x18c08c0ad0a708400000a0000a00a109308509509708e,
    0x0960aa0a009d08808e,
    0x0930890a009409708e,
    0x0940900960a509209d09308e083,
    0x0900940a209308e083,
    0x0ac0a508509409708e,
    0x0970a10ac0aa08808e,
    0x1980980aa0000690000a009309008f0a909d083,
    0x09809009509b08e0aa0a908909d,
    0x0900a00a408509e09109809608d,
    0x0a50a409a08808d09f097,
    0x18e08e08608c0840000120000a10880a408f08509f097,
    0x0a009009509208808d,
    0x1980980ab0000720000a10a40a00a909a083096092,
    0x0930830a009a09f092,
    0x0840a40a008d08509009f092,
    0x0a008808509009509208d,
    0x18908918508508700001e0000a90a50a209008409509309708e,
    0x0a30920870830990a009809109f08d,
    0x1830830ab00000019209200005a0520000850a408d0a009209f08f08a09d,
    0x0940830a009809208d,
    0x0910830920a008a09d09008d,
    0x09809308309609008d,
    0x09509909e09609108508a09d,
    0x09d08309709309a096,
    0x09009f09709609408d092085,
    0x09609809309908c091,
    0x0900830a2099096091,
    0x09509a0a3088099090092091,
    0x0980a40a20a309a09d096090084,
    0x09f09208e08d08b0ad0970990880ab083,
    0x09008309f099096091,
    0x0950960910a90ad08709a,
    0x09b0a508c09d097091,
    0x0ab09b0a509d097091083,
    0x09b0a509d0a9090083,
    0x0a008709509408309b091090,
    0x08f0910830ab0a409209d090084,
    0x08e09e0a9090083098097,
    0x09009f08c09d091097,
    0x08f0970830980960900840a908c,
    0x0a308a09809e09f0830a009b092090,
    0x09409708e092084090,
    0x19909908e00005700008a09108d09709308309f098,
    0x09f09609d08308b0aa08c098,
    0x09709409309008f098085091,
    0x0910940a008709b098,
    0x09d0960a209e08f0910a4084,
    0x0970930a508f0a9098084,
    0x09e0960840940970ac09109208709a,
    0x0950ab09c0a509008b096091,
    0x09408b0a009b092090,
    0x0a309209508f08a09d091,
    0x09409e09909109608a09d,
    0x09c0850aa09208a09709d,
    0x0900870a508e09208b096091,
    0x0a309008408e08b09a0a1092097096,
    0x0a009309b084097091,
    0x0a108c0900a408e08a096092,
    0x08e097096083092091,
    0x0a00a109c09a096098092091083,
    0x09d0a409208a096090,
    0x0a308409709509c096,
    0x0820a109109a0a009e09909d,
    0x08e085097096092091,
    0x08e085097096092091,
    0x08809d09509a091092,
    0x19109109b09408f09500000b0000990920850840a3083097096,
    0x09809508709a091092,
    0x0a009809c09509909109009d083,
    0x09109c0950890840a508e09708309d,
    0x19709708900005600008f08e08b0a4090084092091,
    0x0840900a109509c09d,
    0x0870a10980a009c09d,
    0x09a09308e0920960a50910a9083,
    0x09809008408e08609e0940880970a9082,
    0x09508a0910a109b09e09808e,
    0x09809409609208d09009309a091083,
    0x0ac0840920880960930980a909a091083,
    0x09b09809e09508f0890a9091083,
    0x0980920a3083097091,
    0x08909309a091090098,
    0x0890a109209d09008d,
    0x18b08b08518308308800000e0000a50a008309609209509709109308d,
    0x09309008909809408d,
    0x0a60a008d08909d090098,
    0x09208f0880910a10a909e09308d089,
    0x09308609a091098090,
    0x08609a097091090098,
    0x08f08a08608e09e0940850920a9082,
    0x0ad0890ac09309508c0a60820a9085,
    0x08e09308d0a50a90a30a4090092083,
    0x0a30a209308e0a609f08c0ac09008909d099083,
    0x0a00950a80a308c08909f,
    0x0a008d09f0960a5098099095083,
    0x0940830a6095082090092,
    0x0820980ad0870970a209109a092,
    0x09b0a508e0880950a909408209d,
    0x0a20a008708608f0940850920a9082,
    0x0ab09509408f09d085,
    0x08f09009f0970a9088082,
    0x0960900a909f095082097,
    0x09009f08809d08f0a9092085,
    0x09309a0890a009d0970a9082,
    0x0890a009508f0a9097085,
    0x0900aa0890a009a09d,
    0x08a09609e09409d08e,
    0x09608a09e0a009d08e,
    0x09b08d0ab09408f08308b0a908509d,
    0x08b09d0960980a009108508e,
    0x08a0990960980a008f08509d,
    0x0aa0a60890ac09608d09d08b,
    0x0a008e08f0900aa08909d,
    0x09809009609e0ac0970a908e088082,
    0x08409e0860940970a908808e,
    0x0ac09609e08e090092098088082,
    0x09609f0900930970820a908e088,
    0x09908809509b0ac09f0920840a908e09808c,
    0x09109609e0ac08808e,
    0x0950940a60920ac09a091085083,
    0x0a00a20960aa08808e,
    0x09b0a909e090098092085083,
    0x0ac09c09809008e09e08909d08b,
    0x09609308308e0a90a0082097,
    0x0a508b09d0950940a909108808e,
    0x09c0850a409508909e09108a08e0a908c,
    0x08809b08e0830950a10ab09a08909d,
    0x09d0910840930850a108e0a9098083,
    0x0950a909f09d08808e,
    0x0a909f09e0910920ac08808e,
    0x08b0a10a009b09f09d,
    0x1a50a508a09f00003d0000a40910940a008d09208e09009e08b,
    0x0840910900ac09808808e,
    0x0930890a60950820a9091085,
    0x0900ab0a009a08909d,
    0x0ac0a008809609a09e0a908e091085,
    0x09e08909508f0a9091085,
    0x0940890880a00ac09a09208e091085,
    0x09309508f08c0890910a908b,
    0x0890a00960aa09a097083,
    0x09008e09609409a0ad0a8093099083,
    0x0ac08c09509b1980980900000310000980ad09309409d08808e,
    0x19f09f0970820930960000610000ad0980ac08808e,
    0x0910a10ac09c0880aa08e08b,
    0x09f09c08f09509009a0aa0a908909d,
    0x0a30940840a009d09709b08809009808e,
    0x09508e08f0970900aa08c089,
    0x09709e09008a08b0980ac08608e,
    0x09009f0a009a09109208e088,
    0x0a709309008e09e0a30a9083,
    0x09e09508f0a908909d,
    0x0980aa0900890950a908f0a3091085,
    0x09509b09808a09e0a908909d,
    0x0980920a309d091085,
    0x0870ac08409709d0980a6082092,
    0x0a009c09d0880a409a097089092,
    0x0890a10a009b09f09d,
    0x09c08f0980a3086082097091,
    0x19c09c00004700009c09608f09308e09708b091,
    0x0930a009708f08b091,
    0x0910960a009e09c09809a08e086,
    0x08609a0a608e09109609e0a0082,
    0x0910960980a008609a,
    0x09008908d0a908f0a0098084,
    0x09708f09109809609e08b089,
    0x09808408709708f091092,
    0x0a309609409a09f083091,
    0x09b1900900a100003d0000860a809009f09409a092091083,
    0x09808809a097091092,
    0x0930a00a90a409208d090085,
    0x0aa0a70a408509709e083090096,
    0x09309408f09d096085,
    0x09708d0a308708209808a0880a108f08e0840a9091090,
    0x09408509509a09d090,
    0x09e09309a097083096,
    0x18b08b0ab00007a00009008a0830a909f08809a092,
    0x09308e09e084097090,
    0x08b09309408f09d096,
    0x09509408f09d085096,
    0x09f09109609e099098,
    0x09009308e09e096085,
    0x09909208b0aa0a1082096098,
    0x09b0a109308e0900960a9091084,
    0x08f09109608b09e098,
    0x09609508909309208e090,
    0x08509e0a409008409b092,
    0x0920a50ad0960aa0980a608b083,
    0x09e09a090098092085,
    0x18a08a0890ac19909908700001200008609a093099091090098,
    0x09908909f09109609e,
    0x0830a509309e09f0880ad08709b,
    0x0880ad09f08609609e08e,
    0x08209109d097092090,
    0x09d09c097092090085,
    0x09e0a10a909c09008509d,
    0x09f08709408f09d096,
    0x0a80a508209209d09a08809508d,
    0x08a09408d09308909a09e098096,
    0x09008a08509709d09808f0a3084091,
    0x08d09509209a09609108509d,
    0x0920a30a008d09a08a09d,
    0x0920a30a008d09f09109808a,
    0x09109209f08d0a408a09d,
    0x0970a309209508f09108509d,
    0x09f09e0a008d09a08a09d,
    0x0900970a208d0980a308a09d091,
    0x09709f09408f08a09d,
    0x0a309808509208f084090091,
    0x0960920970a908a08509d,
    0x0940820a509e09809109209a087,
    0x09509c0a4088082090092,
    0x09a09f09209b09109308209d,
    0x09609d089097092090,
    0x09108409309008709e09b09d,
    0x09109309b0980a5085,
    0x0970960910a508309d090,
    0x09f0a50a109c08509108309009d,
    0x0870a109f09e09b09d,
    0x0920880950910a009b,
    0x0a509109308209009d098,
    0x0a708c09f097090098096,
    0x0910a009209f08708f096098,
    0x0920840a3097090091085096,
    0x09d08309509b096091,
    0x08708f09109609e098,
    0x09309208309509b098,
    0x08e08709709008209e096091,
    0x08809809a0a009d09409008d08a,
    0x09709509a0a509608509109d,
    0x09a0980850a5083090096091,
    0x09f0a50910850a009b098,
    0x08e0900980a509d085,
    0x0830aa0980a20970a709508f085,
    0x09d0a60850840a009f099091,
    0x0950980910a508709b,
    0x0a109108708309509408f09d,
    0x0910940a0087099098,
    0x09108f0ac09609e08e087,
    0x0870a109f09e099098,
    0x08409f09308e09e09d,
    0x0900a208e08f0a5091085,
    0x08209709f09809e09d] = some [] := by
  decide +kernel

-- p = 89, a1 = 7, a2 in [19, 44], 44 certified tuples
theorem c20 : mainCheck2 89 7 19 26
    [0x09709109d09f0930980870a8082092,
    0x0880a00a6094082090092,
    0x0a20830a509709609109308b0a8082,
    0x19a09a0880830000160000a008b0900950ad08709208d,
    0x18b08b0830000560000ac08609809509b09008d091097092,
    0x0960910880950a008d,
    0x18b08b0850a50000460000a90a00830980a409f08408d,
    0x19a09a0850a50880000060000940950a008409b090092,
    0x0900920880950a009b,
    0x08e08a0830920890900a309f084096,
    0x08709309009d09808d,
    0x0870a609308209d098092,
    0x08e0ad09109f09d08f096092087,
    0x09109709f0980920850a408c,
    0x0a00a108f0840980a4083,
    0x0970980a408709b092,
    0x09909309208f0aa0a009c091084,
    0x09308f0980a3091084,
    0x0a00a809509309b0a50920a4088082,
    0x09308c0a508d09b0a0092084,
    0x09009f09b097091084,
    0x09609108f0a909209708d08409e,
    0x0a80a4084083097096091,
    0x08c08e0a60820a0097098096091,
    0x0a009809009c09609709109a088,
    0x08309c0970950a8090096084,
    0x0950880a409c084090092,
    0x09508f09708c09408d090092,
    0x08d08808209e0a4090084092,
    0x0970a4098092091084,
    0x08409f0a109a096098,
    0x08e08609708a0a10a409a09d096090084,
    0x0a309908a08f08809d0820aa096084098,
    0x09708f0a909e098084,
    0x0a00a70970a30a9084,
    0x0920aa08a08809a09e098,
    0x09109609e08609a098,
    0x08608e09609e092098,
    0x08d0a409208a096090,
    0x09d09809208a096090,
    0x09009809e09c096084,
    0x08709d0a009a098092,
    0x19c09c0a60000240000a408608209f097091092,
    0x09108808409e0a209a092] = some [] := by
  decide +kernel

-- p = 89, a1 in [8, 8], 168 certified tuples
theorem c21 : mainCheck 89 8 1
    [0x0950850ac0a209408a08f08e,
    0x08f09409308309b097,
    0x19009018f08f18d08d00002700009a09208d08f09508508a0a009b08e,
    0x09a0900870940920a2,
    0x0aa08f08e09108d08809a095,
    0x09209908d09408e08309b,
    0x19609600006700008f0ac09208d08308e09b,
    0x0880870a109209308f08d09409b,
    0x0850ab08d0890900940a0,
    0x08809c0930920a208e,
    0x08e0830a00ab09b099084095,
    0x08d08e0a509908309409a,
    0x0a60940830970a00a209d09b084090,
    0x18f08f0a90a808b09c0000070000ac0910960a6094084090,
    0x09108f08e0920870a2,
    0x0920a60950910870a2,
    0x09509a09b094090083,
    0x0aa09508f08e0990840880a0,
    0x0910ac09c09808408f090,
    0x08509308e09108f094097,
    0x08e09509a0830a0097,
    0x0a10830a00ac094084090,
    0x0960940a90830a109508f090084,
    0x09709608309b09a0ac08f090084,
    0x09e09709409209808408f09b,
    0x1a30a30a700003400009308b0980ac0870a208f09b,
    0x09209108f09a0a109b094090083,
    0x08209908f09f09b09a0950a5083,
    0x0920a108f09d09609509409f08a,
    0x09a09508a08e094090,
    0x09109d08e0900960a509909a09f085,
    0x0860ac09509109608a09a08e,
    0x09809508e0a4099083,
    0x09709109609b0a409908e0ac083,
    0x08e08909109a097094,
    0x09209d09a09709408f08309009b,
    0x09709909b09008508f,
    0x0930a508409c0a1090,
    0x08509b09809009408f,
    0x0a608409b09a09609009109709c09908f083,
    0x08309809908e09b09a,
    0x0ab09009a0a508408f,
    0x0980950900a5094083,
    0x0930910860a209a09b,
    0x09a08b0ad09308f09009408e08a,
    0x08e0a6096083090099,
    0x0970a408e0a6090099083,
    0x09d0a7096090099083,
    0x09608f0990900930a308e095086082,
    0x09d0a20900830a408f08908e,
    0x09309108e09709a0a608f083,
    0x09109709409f085095,
    0x0a60980990860a208e09b08f,
    0x0a30a00900a5095083,
    0x0970950930990aa09609a083,
    0x08e09f0930920860a2,
    0x09709008e08809b099,
    0x08d09508509408f08e,
    0x0a009f09a08309408e,
    0x0a10aa0a608608209a0a0,
    0x09a0a008a09908e095,
    0x0ab0880a50990ad09d0950a0083,
    0x09909109709408e095,
    0x0aa0a009a09408308e,
    0x09009f0a0089094095,
    0x08509309108e092097,
    0x18818700008808700007804100019109119309318a08a1870870a70000380000ac08d0950940a209108508f08e,
    0x19e09e08d00003300009c09408209508409208f0a208e,
    0x0ac09509308a09409208509c08f0a208e,
    0x08e0aa08409b09008f,
    0x1870870a718f08f09700003300009209108f0980850a009d08d088095,
    0x08d09d08f0a2091089096095,
    0x08e0a008309109209709a,
    0x08a09009f09a092097,
    0x08609a090094092097,
    0x0a008a08509a09f0aa082095,
    0x09508608a0900a408309609a,
    0x08509009f09209a097,
    0x0a409a09d094092093086097,
    0x09508509908e09b09a,
    0x0950900ac0920870a2,
    0x0940830a50990ac0930aa092082090,
    0x0900910ac08709409608f08e,
    0x0920a109b08409008f,
    0x09108f09c0a1084095,
    0x08d0940a009009908708208e,
    0x0920830a10950900a009408f08e085,
    0x09108309d09c0a1095,
    0x0920a109b08309508f,
    0x18408408800005600009708b09a0a509008309b08f,
    0x09f09c0a10a009b08309008f,
    0x09708e0aa08408309008f,
    0x09c0a209a09909408e085,
    0x08709709a09409908e,
    0x08f09d0850910a1095,
    0x0930910870a208f08e,
    0x08609209009308e095097,
    0x1850850820a800003200009108d08608f0900aa09c08c08e,
    0x1a30a30000340000820950ac0870a209a08e,
    0x08d0900ab0880950a0,
    0x0a80880910a109309609b08f,
    0x09809f0ac08408f09b,
    0x09108d08809308f09e08e0990ad09a0860aa082,
    0x08209509908e09b08f,
    0x08908d0990a009f094,
    0x09a08a0830a009f0aa08209b,
    0x09a0830a008d09f09b,
    0x09308f09e0940a009609a0830aa08a,
    0x09009408809e0960930a1089,
    0x0a209308a0980ac09608708f09b,
    0x08f0990aa08808409a0a0,
    0x0860a50970990880a60a408e084,
    0x19509509f00003d0000a508e0aa08f08d0840a0,
    0x08209509908e09b08f,
    0x0920910860a208f09b,
    0x0930910860a208f09b,
    0x09f09808e09909508f084,
    0x09808e0ac09508f084,
    0x08f08e08d09b0910960840a0,
    0x09d0a40a209a08a08e,
    0x09509c0860a209a08e,
    0x0930860ad08e08a0a5082095,
    0x0970a009908a08e09b,
    0x0930860820ad0a509f08a08e,
    0x18800008800006c00d0001a70a718d08d18708718508518208208c0000680000a60990910a009608608e09b08f,
    0x08209509908e09b09a,
    0x08508209c0a00990a208e09b08f,
    0x08209509908e09b09a,
    0x0ac08a0a009609109b08f08e0a2086,
    0x0920910870a209a08e,
    0x0820a009908e09b09a,
    0x0910ad08608209b09a09709208e,
    0x09409e0920870a208e,
    0x0910870920a208f08e,
    0x0870920910a208f09b,
    0x0910ad09209809f08a09a08e,
    0x0ad09009f08308e094099,
    0x0850890930ad08e08a0ab082095,
    0x0950a408a09309609a,
    0x0930910870a209a08e,
    0x0a408900000018e08e00005603d0000a609908a0930910850ad0950830ab082,
    0x1820820a900004c0000ad08509e09408a08f0a60a2087,
    0x0950a009a0990aa083,
    0x09d09c0a70ad095083,
    0x1a40a400002e0000a008608208e0900a508309b,
    0x0a008a08e0860900ab0820aa083095,
    0x0860850930910820ad08a09a09b,
    0x0a009909309609a083,
    0x0930910860a209a08e,
    0x19318700009308700007804500019109119509518508518308308c0a70000340000ac09c0a10950860a208f09b,
    0x08e0a00910ad09b083,
    0x0a008509908e09b09a,
    0x0910a909a08a0ad08e09b083,
    0x0950ac08a09309608e09a09b0a2086,
    0x08f0950910860a208e,
    0x0910930860a208f08e,
    0x1a30a30a700003c0000ad09c0950960a608f08e0a2087,
    0x0ad08a0960950910870a209a09b,
    0x0860940930a208f08e,
    0x0950850910a208f09b,
    0x09308a0820980ac09b09a08e0a2086,
    0x0a208a0ad09e09408508f08e,
    0x0930910860a208f08e,
    0x08e0930920910860a2,
    0x09e0850ac09809f08a09a08e,
    0x0820850930ad09408a08f08e,
    0x08509e09c0a209a09b,
    0x09e09a09008e0990ad08f083] = some [] := by
  decide +kernel

-- p = 89, a1 in [9, 9], 86 certified tuples
theorem c22 : mainCheck 89 9 1
    [0x08308e0a20a009709c,
    0x0910940980a009c083,
    0x1a00a00a418b08b0861830830000160000a708f0830a10950930970920ac084,
    0x09d0980900a80830a2097093,
    0x08e09b08d09109f083,
    0x08408c0970950900a109c0ac083,
    0x08d0960830a209708e093,
    0x09a0960a009d08e093,
    0x0900850960a208e093,
    0x08509608e0a009b09d,
    0x0920a309608d09d084,
    0x08f09209a08e09c0960940ac084,
    0x08d088099097095093,
    0x09508d0880a2097093,
    0x08409209a08d09d095,
    0x0960830880a208e09d09208d,
    0x09508409208d0a509308e0a2083,
    0x09508d0830a208e093,
    0x08e08509209a09d09508d,
    0x08608309d09508d0a208e093,
    0x09f09108d09609009509d084,
    0x18c08c0000540000a609608f08309309d0a2,
    0x0a308309609509109a09f08d0840a2,
    0x09c09a0830910940a2,
    0x09b09a08d09909f09d,
    0x0a10930980a009c083,
    0x0940920a00ac098093083,
    0x09709d0920ab08e0a108408809c,
    0x0a60920950a10ab08309c,
    0x09708d09b09d0a1084,
    0x0960830980ac092084093,
    0x1840840a619809808300004a0000ab09508f0870920ac088094093,
    0x0a008508309108d0a309b09309208409f,
    0x08308d0990a009f098,
    0x19709708900002600008909b0a608b09c09209d0a1,
    0x08309c09909509d08e,
    0x08f0960a509208e083,
    0x08409009109509c09d,
    0x09709609209b08f08b09d09c,
    0x0a509509309008208e09d092,
    0x0820a109709208e09d,
    0x18618500008608500007804300018708718e08e18d08d18308308808900003600008d0820a608608e0960920a1,
    0x09808e0a009c09d083,
    0x0940a60a209c093083,
    0x0a409208f08d0a80830890a2,
    0x09409308309b09708d,
    0x09409308309b09708d,
    0x08309408f09108d09e09209c098,
    0x09009508409709308e,
    0x09c0830950900820970a1093,
    0x09808f0a908909d08e,
    0x09c09108509609308e,
    0x0a509009709608e0a60a1093092083,
    0x09c0960a609d0a7093083,
    0x09108509009508d092,
    0x08609009309709508e,
    0x0820920a209808d09c,
    0x08d0960a509c0a2083,
    0x0930a508909d0a709c0a2083,
    0x09709208d0a00910850a908208e,
    0x0960a108909d09308e,
    0x09008909a09709608d,
    0x0a709708f08a09309d08e,
    0x09809508409709308e,
    0x08f09e09c09709308e,
    0x08d084099095097093,
    0x0940930a50840a0092,
    0x0950a50840ac09209808808e,
    0x0a809109e09b0a10a7083,
    0x19a09a00006c00009508e09f0aa09008409b09d,
    0x09b09408d09c09a09f09d,
    0x09909208d08509508f08209809b,
    0x09109c09708e0a209409d09208d,
    0x08509f09c0950900a008e08309d,
    0x08409a09608d09d097,
    0x08f0900890a1095097,
    0x0870a20990ad09108509f,
    0x0820920980ac0a608e08d084,
    0x09908e0a209e0a0084,
    0x08408f0a109a09e09c,
    0x08209808e09709308d,
    0x0970870910940a20a0,
    0x0a808908308d0a008a0a6084098,
    0x0830ad0970890a00920940880a2,
    0x0890880a009808409109a0a8083,
    0x08f0990940aa0880840a0] = some [] := by
  decide +kernel

-- p = 89, a1 in [10, 10], 100 certified tuples
theorem c23 : mainCheck 89 10 1
    [0x0a60930900830ac08c09f095091,
    0x09b08308c09f09509a094090,
    0x09408409e0a109509a093090,
    0x09309009e0ac08409f095091,
    0x09b08308d09f095091,
    0x09f09509a0ab094090083,
    0x0880ab09109d09f094083,
    0x08d09308409f09509d091,
    0x09f08309d0ab08609b090091,
    0x09b08d0a7095091083,
    0x09509a0ab094090083,
    0x18d08d19e09e19309300000f00009e09308f0ab0950910ac088084,
    0x09f09a0ab095099094090088084,
    0x09a0a809c094084090,
    0x09b09c0860ac09608409e090091,
    0x08808f08d099097093,
    0x09d09909108f0930900a3084,
    0x09d08309f09508d099,
    0x0940850970a508e08209a,
    0x09b08409f095099090096091,
    0x09009a092096083095,
    0x0a20830a109c090096,
    0x09c09909d083095091,
    0x09c099083095096091,
    0x0930a009e09c0ab086082091,
    0x18e08e19e09e09809300004700009e09708e0a40a009b09f084088091,
    0x09a09609508c094090,
    0x090099095087096091,
    0x082099090095096091,
    0x09f09109509d099083,
    0x09908f08e0a20940910960930ac083,
    0x0830a208d09809709a09008e093,
    0x08d0830a209709a093,
    0x09708d0a209309e08309d090,
    0x0a7099096084095090091,
    0x0a40940950a3090099083,
    0x08408609a0a20a6082090099,
    0x08409708d090096093,
    0x08d09909708e085092090,
    0x08d096083099095090,
    0x09209a083099096090,
    0x19509509200001b00009209f08f08209908d090096,
    0x08209d09109409f095,
    0x08209a09509109408d,
    0x09c08309a096099091,
    0x0ac09009109f0950a3083094,
    0x0830a209c096099094,
    0x09809608308e08f09709308d,
    0x08e08f09709309009608d,
    0x09309608708d09d090,
    0x09109208d08809d095,
    0x0910920a208d09408508209a,
    0x09609309108508208d09d090,
    0x09c0a208d083095091,
    0x08c08309c09909a09409109d,
    0x09009a09f09c08708d,
    0x08d088099097095093,
    0x0870950a00990970a8085093,
    0x08509708d09308f09e09c084095,
    0x0950960a008e09b09d,
    0x08d0ab08c0a50a1082095,
    0x08e0a00a508809d095,
    0x08d0830990a80a109a085093,
    0x08d09f08c08e09b09d,
    0x09409209609508d09009309908e082,
    0x08508e09b08d09d090,
    0x08d0ab0aa0a80a5085082,
    0x09609208e08d099083094093095090,
    0x08d0980910a609a085093,
    0x09209908d09e08809d09a,
    0x08d08f09b0ab0a1082085092095,
    0x18b08b0a908f09c00001300009608d09108309d090,
    0x09909709609109d090092093085,
    0x09008c08e0a009b09d,
    0x18b08b1a50a50a40000480000850ac0a109f09c09108309009d,
    0x08608f098099093091,
    0x099096091085098093,
    0x0930990a708309009d,
    0x0860ac08e09d08c09808f091093,
    0x0a0099093092083090096091,
    0x18508500000018208200006c04c0000a70820970930a40a109009d08d08c,
    0x0900a3088086097093095,
    0x08d088099097095093,
    0x09109d0880990840900a3082095,
    0x0920910a60ac095084,
    0x08808d09409708e09c,
    0x09909409f08f0820a50a309a09e084,
    0x09509609409208d099097082,
    0x08509208d08f09109c09408709e,
    0x0980900a508f08e08d09209a084095,
    0x09109e0a009609308d086082,
    0x0930900a708409e08d,
    0x09909109509d0a7084,
    0x0820ab08d0830a209109a,
    0x09008309f09e094099,
    0x18b00008b00004c01700019709719109119009018c08c18808808400005e0000a10990a00ad0830ab082095,
    0x1880880000560000a309e0850ad08309509108d0ab082,
    0x09508f099085092091,
    0x0a00960aa0ad0ab083,
    0x09708808708308f09a0a6091092086] = some [] := by
  decide +kernel

-- p = 89, a1 in [11, 11], 239 certified tuples
theorem c24 : mainCheck 89 11 1
    [0x09a09c093094090083,
    0x19309300000019309300000018e08e09100000018e08e0910000001970971930930a908d18f08f0000001970971930930a908d18f08f00000009909500000009909500005d05b05505301d01b01501300009209509309908f08408809c,
    0x0900a80a10a009c083,
    0x08f0920ab09508309909c,
    0x09509a093094090083,
    0x0a60a50a309208f0ac086082,
    0x1840840ad00003f00009108e0a009d08b0ab0940900830ac082,
    0x0a508608509d0a2094090,
    0x09408308609209c093090,
    0x0910840880930970a009c0a8082,
    0x09d09708409c08f0a00930830ab094090082,
    0x08409109d0a2083093094090,
    0x1840840ad00001f00009108e08d0a009e0a308f099090093083,
    0x18d08d00000019409400005f05d00009408b09c08f0a00ab090093083,
    0x0950840960860930a209b090,
    0x1880880a700007600009f09409008b0a508309909c,
    0x09f09909c0ac0a8083,
    0x08d0a20a809c090083,
    0x0a508308609509a094097,
    0x0a009b08e0970a5086091,
    0x0ab08b08308e094097091,
    0x08e08609109b093097,
    0x0a60a509a0a0095091097094083,
    0x0a608e0960a80a5086091,
    0x094093097095086091,
    0x09e0ab09009a09509709109408f083,
    0x093094085097095091,
    0x08d0a109c09b090083,
    0x09a09008f09b0930a109409f09d082,
    0x0a208309309b094097,
    0x09a08f08509f0970930860a80ab095082,
    0x09e09908f0a50a908b0950830970a1087094090,
    0x09a08309409309b097,
    0x0a50a208609508409b09a087094097,
    0x08f09f09409709308e09b09a090,
    0x09f09d09409a09309009b097,
    0x09c08309309b094090,
    0x1a90a918508508800006600008808409c09109d0a00980870ac092094090,
    0x09b0a908308b09c094090,
    0x0830a80a009809b00005100009b09a08408c09c094097,
    0x0850950980a009a09c093094090083,
    0x0930a50a108409c090,
    0x0ab08b0a508409009d0a1,
    0x0840ab09509b0830980a50860a1,
    0x0920a308f0870940980a808b,
    0x08409d0a109b094090,
    0x09a0970a80a008b09c,
    0x1a50a50a900001600009a0860840a50970ab0950830a1094090,
    0x09a0a808409c094090,
    0x09d0a20970ab08b087094090,
    0x08e0a008b0880860ab097093091,
    0x09808d08b0860ab09708c09d0950a1,
    0x09009709d09f09b0ab08608e091,
    0x09e0a50a109a095091098094083,
    0x0a60840a509b0830900950a1,
    0x09f08709c0ab0a009a08b09d0a109b098,
    0x09a0930980a008b09c,
    0x38218219438518500028208209428508500004e01900018d08d18908918708718308308818c08c0000560000a50830900a008e09d09a098093091,
    0x08e09108808b0ab097093083,
    0x08409d0a209b094090,
    0x1870870a608c00003a0000950870a709d08b0a809109b0900a1083,
    0x0a508b08f0a009108e09a09809b090,
    0x09f09d08708208f09809408e0910a808b,
    0x0940930a00ad08308b0950a1,
    0x08d0970a808308b0a109c,
    0x0950ac09a09409b090083,
    0x09a0940970a809c083,
    0x0940980a009908b09c,
    0x0930980a50950a1083,
    0x0930a009d0a1090083,
    0x09a09b0980a009c083,
    0x09c0930a609708e0a50a1083,
    0x0930a109c094090083,
    0x09508d0a90970a8083,
    0x0950a20a709408f0a8083,
    0x08d0a109c09b090083,
    0x09d0930980a50a1083,
    0x09b0930ad0940900a108b08309c,
    0x0a00a208409c09b090,
    0x0900ab08b0830a00950a1,
    0x09a09b0980a008b09c,
    0x09a0950a1083093094090,
    0x08309a09b0980a009c,
    0x0920a708f09b09c08b0a8083,
    0x08e0980850900ab0870ac086091,
    0x09209308f09508309909c,
    0x1820820000540000820aa0950830a009009c,
    0x0a309508f09109208e08c0880a0,
    0x0a308408709e09c0960a1,
    0x0a30830930900960a1,
    0x18d08d1970970a200004f00008f0950aa0a709d08308e09908809c,
    0x19109109a0a009500002900008409708f08709609c099,
    0x09909b09409309709f0a0087,
    0x0960990910aa08f08709509208809c,
    0x1820820000540000820aa0950830a009009c,
    0x09508e08c09208709f09d098093091,
    0x0a809e08709d0990a0,
    0x09809c0920a809408f087,
    0x08e0ac0960920830a00a808b,
    0x08b0830ac0900870960990a0,
    0x09a0930980ac09b08f087,
    0x0980950870960910a0,
    0x09e08309c0960a80a108b,
    0x09a09308f09d0870990a0,
    0x08f08309c09508e099,
    0x18e08e09e00004700008e09209308f0950870a109c,
    0x09609d0950a108709c,
    0x09209b09409d08f0a1090084,
    0x18408400003600009c09b08d0840a00900a40960a1087,
    0x0950830940a609c09d08b0a1,
    0x0950920a809c09408f087,
    0x09509009d0990830a0,
    0x08309709309f0950990a00a1096,
    0x09209309508f09908408809c,
    0x09609308d097095091,
    0x19109119309300000019109119309300005704f00009509108f0a60aa09208e08408809c,
    0x19c09c09609200000019c09c0960920000230130000970950ab09c08e099088084,
    0x09a0880840a509309508f09608b0a109c,
    0x08f0920ab09d0870990a0,
    0x0920870a40ab09f09508e0a109808c,
    0x0920a309d09508f09608709909c,
    0x0970830990910ab0930950920880a0,
    0x09a09509d0970ab08308e09908809c,
    0x09209b09508f0a10a408c088,
    0x0920970ab09d0830990a0,
    0x18e08e0a200004700009f09208e09b08f09508309909c,
    0x0a30a700002e0000840a50aa09508f0830a009c0a108e,
    0x08e0aa09508f09908408809c,
    0x18e08e09e00006700009708f09b0960910950920840880a0,
    0x09209309d08f08e0990a4088084,
    0x09209b08f0950830a109c,
    0x19309308d0a218e08e00002700008e09209308f09509d0830990a0,
    0x09b09a0930a109909508f08409c,
    0x09209b0a508f08e09908408809c,
    0x0970920ab0870950a10880a0,
    0x09f09d09a0ab08e09908c08809c,
    0x09309509109209408f08e09008c,
    0x08f08408809a0ab08309d09909c,
    0x18c08c00002e00009c09308508c0a00980a408e0a1087,
    0x0930950830a10980a009c,
    0x0930950830a10a009009c,
    0x09b09d0870a10a009009c,
    0x18c08c0a30a700001e0000a509308d08f0a10a009c09409009208e08b,
    0x0a10a809c08c094090,
    0x0a508b08709709609c099,
    0x09609d08309c095099,
    0x0a90840970960920910950a009c087,
    0x09e08808709c09d0a508c099,
    0x08f08709c09d0950a1,
    0x09f09d0910a50990a808f09708c,
    0x09708309c08e095099,
    0x08509f09d09508e099,
    0x08f08709c09508e099,
    0x08809d09c08e095099,
    0x09609c08e08a0a10ab091086,
    0x09809008d08b0830a008e0960a10910ab087,
    0x19c09c00005900009308d09808509509d0a60870960a1,
    0x1850850a90000280000ac0a409f09c09709408e092091096087,
    0x08d0830a908b0970a10a808f08709c,
    0x09008609d0ac0a80990a008b,
    0x0920a309c09409708f08c,
    0x0990a409c0940a70a8083,
    0x09a0930a00900840a409408f083,
    0x08f09709b090093083,
    0x0900910a70a3086082093,
    0x0a609d0840920910a309b083090093,
    0x0840a009d08e09e09008d0a9082,
    0x08409e0a909d082097094,
    0x090093097091094083,
    0x1ab0ab0a700006a0000a509008d09309809409908c08f,
    0x09109008309809408f,
    0x0960950930910870850ac09209008f,
    0x0910940900a809809b083,
    0x09e0a309208f083097094,
    0x09f09908f09409309b,
    0x08e08d09109b097090,
    0x09608b08808d09109b093,
    0x09309209b08408f098,
    0x0a509609e08609a098,
    0x09509208209d08e0a908f083,
    0x0a409408f0a3090093083,
    0x0980a908f09d082097094,
    0x0a609009609908c093,
    0x09d09809309109008f094,
    0x0900a50aa0830860980a7082,
    0x0880a209009608f099093,
    0x09f0a308c09c09908f,
    0x09109c0a40940a309b09808b,
    0x09a09c08809b097093,
    0x09108c09909b08d0820a30830a0,
    0x09b09109608f0ab08d0a309d0890a0,
    0x1a10a10860ad00000f0000a30920830a40980a009d082090,
    0x08408f09709e0a109c,
    0x0a909c0a10a00950a808f09709008b,
    0x09b08309608d099093,
    0x08b09508d099097093,
    0x08209808f09c09f09308d0a808c,
    0x08509008d099093098,
    0x09208309b09709008f,
    0x0a109709f09409b08f090084,
    0x0960820aa09009c09f09b087094,
    0x0a709309b08e08c09608f0aa082,
    0x0960910ac0a708c093,
    0x09209709b08409008f,
    0x08f0930ac0a10a808b084,
    0x08f09508e0aa0a0094087,
    0x08509209009e09108709b08f,
    0x09f0a009c09b08309008f,
    0x19609608708508a08c0000120000a808d08b09e08f099093,
    0x09f09609109808c093,
    0x0960990a708308b098093,
    0x0a10a808308b0a709808c093,
    0x0950960990a708c0a0,
    0x0a709c08c090094091093098,
    0x08d09908c0a009f098,
    0x09208c0900a708709308f,
    0x0840a809209f0a00a708f09308c,
    0x09508f09808709409109309b,
    0x08409209009b098093,
    0x09c08509009909309808f,
    0x08509309008e09108f,
    0x08409508e09b0a0091,
    0x09909509708b08f0a70a009f083,
    0x1a40a40830000360000880a108b0900a3095082093,
    0x0950870970a308f0900840a1,
    0x0970930a508f0a109c084,
    0x08f08808609d0960aa0840a4082,
    0x09f09d09608809508d099093,
    0x09108309309708209409f09b,
    0x09608d09108809b097,
    0x0900a709d09f084099093,
    0x0900820a10a3088095099093,
    0x08809009609108f09b097,
    0x0960950820830940840ac09f099093,
    0x09408f0a60960aa097093083,
    0x0a50a208e0a608f0990a4088084,
    0x18c08c08300000019309300004e04d00009a08e09d09b08809e0930990a0,
    0x19509500003f0000a109209709108f08d0840a0,
    0x08f09508c09a0ad0930a1084098] = some [] := by
  decide +kernel

-- p = 89, a1 in [12, 12], 291 certified tuples
theorem c25 : mainCheck 89 12 1
    [0x0900ab08e08b0820960a5086091,
    0x08f09a09209608b095,
    0x09008e082096092091,
    0x09809508e09d099083,
    0x18f08f18408400000018f08f18408400002c02800008f08e08b0900ab09b0820a5086091,
    0x0a109509909108e0ac082,
    0x0a10a409009909108e0ac082,
    0x09908409c09109b090,
    0x0900910a00960a8086082,
    0x09d0980a50910a1083,
    0x0a209509f0820960a80860a5083,
    0x0a90a608e08b08209d0ac086091,
    0x08e0a909808a0910a1,
    0x18d08d00006700009909509809b0900910830a1,
    0x09b0a609909c08b0960a1,
    0x08e09e09108a0940a20a709b08f082,
    0x08d0900990a209a097083095091,
    0x08e0a209809108a09a,
    0x0860ab09e08d09d092082,
    0x1ac0ac0000360000a80980950a109109009d09209a08a,
    0x09b09a08509209f09509d0ac08a,
    0x18f08f18508500002400008209b0a708b09c095099096091,
    0x0ab09409208508409c0950a1097,
    0x0a209f0a609d0960a509508b0a1,
    0x09b09f09509c0ac09008b0960a1,
    0x0a608b09f09508f09b0820ac086091,
    0x08e0a209809108a09a,
    0x18e08e0000000a608c0000670360000a109c0880980a20900a809109209a08a,
    0x09a09308c0a908a08e094090,
    0x19709708900002c00008b0a60a208e0820960ac09a086,
    0x09b08e09f08209d0a5086091,
    0x09b0a709c08b0820960a5086091,
    0x1a30a30a70890000440000820ab0840900a508609c091,
    0x0950a209809108a09a,
    0x08e0a209809108a09a,
    0x0950a209808a0910a1,
    0x28308338218200038318328208200006804d00018d08d18708718308318908918508500002c0000860ad08d08209209109a09d08e,
    0x08e0a209808a09109a,
    0x1a50a500002e0000a50980950a109109009d09209a083,
    0x09809509209009d0910830a1,
    0x09809509209009d0910830a1,
    0x0a608c00001e0000a50950ab08e09209008b09d0a1091,
    0x09c09809209009d08a0910a1,
    0x0a609f09008608509c0a5092082096091,
    0x09209f0860a20ad08b095096091,
    0x1970970a900002400009b0850820a608b09c092096091,
    0x09f09b08508209709209c091,
    0x09b0a609a09508b09d0a5083,
    0x0a208e09f0820960a5086091,
    0x0a608b09f09508f09b0820a50860a1,
    0x1870871840840a900002c00009c08409508b0ab0820990900960860a1,
    0x08209608f09909f09b095086091,
    0x09b0a608e08b0820960a50860a1,
    0x09d0980a50910a1083,
    0x09b0a609909508b09d0a1,
    0x08d09709b0830950a909009108a,
    0x09b08409f095092096091,
    0x1860860870a40000160000a50a209e08e08409f09509909d0a8083,
    0x09209b0a709508b096091,
    0x18408400000019509508f0000001a70a718408400000009609500000018408400000019509508f0000001a70a718408400000009609500002802702602501801701601500009b09f08e09608b0a5086091,
    0x19109109b09000000019109109b09000005103100008409f08e0960910a5086,
    0x1970970890000540000a608409f09008f09b08e0a5086091,
    0x09b08509f0950960ac086091,
    0x09b09f08e08b09d0ac09a086,
    0x0a20a709209508b096091,
    0x08509b09f09c09909d0a1,
    0x0a409109608e099095092082,
    0x18f08f0a708819a09a08d0000070000ac083096092095,
    0x18e08e09409e00004700009709308f0920a8082086095,
    0x0a80a20a608e086082096092,
    0x09a08c092096095090,
    0x09308209509e09b09f09d09a099,
    0x09d0a508a0910a1099,
    0x0930a608609c095096,
    0x0950a209f0a8099083,
    0x08408e0a209f0a8099083,
    0x09008a09909a09109208e,
    0x08f0ac0a508209a08e,
    0x0990a00820a309109709508609d,
    0x09609308f0a0091082,
    0x09f0900a219e09e0a40840000450000940a3097091082,
    0x0930a60920a0091086,
    0x09a08e09408f08b095,
    0x0a009508a08e09d099,
    0x0a609008e09a0a009d08f094083,
    0x09f09608e0860a6094082092091,
    0x08f0a009a0a8099083,
    0x0980a009109509d083,
    0x08e08209408f09d096,
    0x09508a09d09808e099,
    0x18608608c00003000008e0850a00a80990820960a1,
    0x0aa0a608208309509d09c08e,
    0x09208b0a109c096090,
    0x09a09508a08e096092,
    0x0980a70880a109509309108208e,
    0x08d0a608a0910a1099,
    0x09108509e09c08e096,
    0x09d0a1093098099083,
    0x0a009508d09609a0990a70a8083,
    0x09508e0850a308209209009609d,
    0x0a308209408f09d096,
    0x19109100001d00008e09509c0830900ac09108a09d,
    0x09709909508208e091,
    0x08d09d084097095091,
    0x09709c08a09d095091,
    0x09408f0a20000430000ac08309209a091,
    0x09308f098083096091087092095,
    0x18e08e09300003700009808f08e0aa09909709f09b09209a087,
    0x18f08f00005300009308f08e0820830a1092095,
    0x18808800007c0000a708f0a208e09909209a095083096,
    0x09c0a409408f08a09d,
    0x08f08a08e092095091,
    0x09c09308409b097095,
    0x09608408b09c095094090,
    0x18600008600006800d00018d08d18208218608618908918508508800006c0000980a809108209d09708d08a0a1092,
    0x1a20a209b09000007900008e09109009d0ac09209a09f085,
    0x09f08e0a009908a08309109509d,
    0x09f0820a009c09108309509d,
    0x08208e08b0920a809108a096,
    0x08e09808b0920a809108a09d,
    0x09009708609908509108e0ac087096,
    0x09209a08e087096091,
    0x0820940a209b0a109508f,
    0x09d09a09509c0900ac08a096,
    0x0900a509908e08209d,
    0x0900a508e08709d099,
    0x09009908e082096091,
    0x09a0910930980a508b083,
    0x09c09108708309509408f09d,
    0x09509d08a093098099,
    0x0960990a508b0920a1,
    0x09709509a09208208e,
    0x0920a309c08b095090,
    0x08f09209a08709c08e,
    0x1a40a400003800009008509d0a50960820920a1,
    0x09f09d0a00840980a80830990a1,
    0x09b09808f0ab0a109609109c082,
    0x08e0a8094098082096092,
    0x08208e0ac09009a086096,
    0x09d0a408c08a096094090,
    0x0a30a708b08309509c096,
    0x19609609309108e0000450000a30820870980a109d,
    0x08e0a60920a1087096,
    0x0990ac08e0920820a1096,
    0x09508209209109c096,
    0x0900a50a408b0920a1,
    0x09908e0920820a1096,
    0x18f08f0a209109500000d00009c09208b0840900a1096,
    0x08c0a009f0920a1096,
    0x09108209a09208309e08d09408f08e,
    0x08e0840990980830a00a109d,
    0x08e08a0830890ac09f08409509c09d,
    0x0a50900a409209109c08f084,
    0x0840900a109509c09d,
    0x09908e0a209e0a0082,
    0x0950920aa0a009e09109c082,
    0x0a109309a08f09108208609c,
    0x18d08d09809e0930000430000930970820860960a0091,
    0x0930a509e09609c086,
    0x09609308f09c091086,
    0x0820930a109e09a09c,
    0x09c08209309b097091,
    0x09c18e19819e00019c08e09809e00004302300018f08f1910910880a209a0a000006100009509108c09e09609c,
    0x09809309e0a40ab095086,
    0x0930970910950820860960a0,
    0x18d08d09e09300006300009709308f0920960840880a0095,
    0x18e08e09009e00006300009709308f0830920a0091,
    0x09c08209b093097091,
    0x0990930920910a60ac086,
    0x08f08e09b0970a10910960820a0,
    0x1a60a600005400008e0a108c09e0a408609a0a0,
    0x09208a08208e0830a208f0a8086095,
    0x09209b09c08f08b095,
    0x08e0a40860a109109a099,
    0x1a40a400003400008e08608d0a6082096099091,
    0x08309508d094097096,
    0x09f08308a0950a409108b099,
    0x08e08d0820a409909109508f084,
    0x09509a08e08c094090,
    0x0950aa08e0a609a09108208609c,
    0x09c08f0a509408209309a0a909e098084,
    0x09009409200001900009f0970920a409508a08e,
    0x09f09b0a609208e0830a0095,
    0x0a309f09d08f09909208e0a4088084,
    0x09c08a0aa08f08e09408b090095,
    0x0aa0a70a108209a096,
    0x09408f08b0a109c096,
    0x0940a608a0a8091082096092,
    0x09408e08d09808a09a092,
    0x08209609409809a08e09d0a0,
    0x09b09f08309109a092,
    0x0ab09109a08e086096092,
    0x09d0820a208e094090,
    0x09009208209a08e096,
    0x09c08e08709609a091,
    0x0970a109a09208a08e,
    0x0920a209008f08a096095,
    0x09209a08709508e096,
    0x08f0a109c09208a096,
    0x09208209309d0a0090,
    0x09a0920a808b095090,
    0x09d09509408209009208a09c096,
    0x09c0920a808f08b095,
    0x09509a0aa08a096090,
    0x08209008e09408b08f09c095,
    0x08f0a109a09208a096,
    0x08e09c09508c094090,
    0x09a08c097092096095,
    0x09708f09609509208e08c0880a0,
    0x09c0a70a20840a8098099083,
    0x0950a20890ad08f09408e08a,
    0x09209c09608b095090,
    0x08f0a109a0a809208b09108a,
    0x09a08e08c09408f095,
    0x09509b09209108409c090,
    0x0a209709208a096095,
    0x09209b08f09008b09d09c,
    0x09a09508e08c094090,
    0x0aa08408f09b09008b09d09c,
    0x09008e08c0ab08609f099091,
    0x08e09b09709d08c09f099091,
    0x09809508a08e09d099,
    0x0a509e09c082096091,
    0x0a20840980a00910a1,
    0x0a508e0960820ad09a0ab08a0a1092,
    0x08d0a609108a0a1092,
    0x08d0a608a0910a1099,
    0x09f08e08608d0a10ad092091096087,
    0x0940a608a0910a1099,
    0x09908e09509d08a09a,
    0x0830ad09308909908e09d,
    0x09b09808609109a092,
    0x08e08209509d09809a,
    0x0950830a109009d099,
    0x0a508309a08209008e09d099,
    0x18908900007800009a08c0a20980910a509d087099,
    0x08208e0950a109d099,
    0x08609b09f09209109a,
    0x09409f0860910a10a0,
    0x09a0a708208b08e09d099,
    0x0920a608e082096091,
    0x08e097082096092091,
    0x1a40a408900003c00009d09308d08209509609109208a0a6085,
    0x09009908e082096091,
    0x1a40a408900002c00009008509d0a50820960920a1,
    0x0950970990820a1096,
    0x0a608e08d08609f099091,
    0x09709209a08e087096,
    0x09d0a508a0910a1099,
    0x09f09008509d0a50870960990a1,
    0x090095087096092091,
    0x0a109f08209608609308e08d0ad09908a,
    0x08509009c095096091,
    0x0a60a508608509f096092091,
    0x09109709c08e087096,
    0x08d08500018d18500006103c00018d08d18708718c08c18308308900005c0000960900870a40860a5085092091,
    0x090095087096092091,
    0x09f08e08608d0a10ad099091096087,
    0x08509008e096092091,
    0x09709508208709b09d09f0990a1,
    0x0a00960a10ab095082,
    0x0990ad08a09109509d,
    0x0a309309509108d0ad0a8082,
    0x09708f08509c0ab08b0920a1,
    0x0a109508509c097096,
    0x0a20ad08a0910a1099,
    0x08209d09c0a208e08f0a809908a,
    0x08509008e096092091,
    0x0950a00930ad0ab082,
    0x08e0980a009509d083,
    0x08e0820a80a008309509d,
    0x09d09f09a0a8099083,
    0x0820a209509d0940ad08e099083,
    0x0930a40980a50a1083,
    0x08208e092091096095,
    0x0930ad0a109d099083,
    0x0950a408e09d098099083,
    0x0a20930ad0a50a1083,
    0x08e09509d098099083,
    0x0a00950a90ad0a8083,
    0x09509d093098099083,
    0x0990a709109509d083,
    0x09d09a093098099083,
    0x09f0a508e09908309509d,
    0x09508e0a4084098099,
    0x09d09f0a008a0910a1,
    0x09a08a08e09d098099,
    0x0a008208e0a20a709509d0a8099083,
    0x09108408309c09d098099,
    0x08e0a40a008409f0960920a8083,
    0x0860850a109f0a20910a009509d0ad08a] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c1 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c3 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c4 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c5 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 16 with hc | hc
    · exact LR8.leaf LR8.c6 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c7 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c8 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 10 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 13 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · have ha1 : a 1 = 7 := by omega
      rcases Nat.lt_or_ge (a 2) 19 with hd | hd
      · exact LR8.leaf2 LR8.c19 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c20 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c25 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH1

namespace ChildH2
/-!
# Eight lonely runners: the prime sieve on 89 (a1 13..44), 97 (a1 1..16)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 89, a1 in [13, 13], 120 certified tuples
theorem c0 : mainCheck 89 13 1
    [0x08f09109b090093082,
    0x094092096090093082,
    0x09309408f09209108e0a9082,
    0x09109b096090093082,
    0x38918900028908900002c01600019f09f19109118c08c18b08b0ad00003f00009f09608e09409709208f0a9082,
    0x0900940a2096093082,
    0x0920a1096090093082,
    0x09409209c090093082,
    0x19f09f00001f0000980940920960930ac082,
    0x09a0a60a209c093082,
    0x09609409809208e0ac082,
    0x09509109b0a9093082,
    0x0920a1096090093082,
    0x0910a10a9096093082,
    0x0920a1096090093082,
    0x09109609409e09208e0a9082,
    0x0a609a0a2096093082,
    0x09308e0a109909108f0a9082,
    0x0950a809b090093082,
    0x0900940a2096093082,
    0x09b09409208e09109008f0a90a8093082,
    0x0920a1096090093082,
    0x09c09b0aa0a609909108e082,
    0x0a609a0a2096093082,
    0x28608600038618600005604c00019f09f19409418c08c1880880840ad00001f0000a809809409209c0930a9083,
    0x19f09f0ad00001f00009e09a0920960930a9083,
    0x08f0a90940a2093083,
    0x19f09f00005f00009909309b09108f0a9083,
    0x08f0ac09a0a8093083,
    0x09309208f0a70a509708e0ac083082,
    0x09b08f09909108e0ac083082,
    0x0900940a2085096093,
    0x09209c09b09909808e0ac083082,
    0x094089092096090093,
    0x09109908e09c09809b0930a9083082,
    0x1a10a10ab00001d0000a10a509108e0a9090093082,
    0x0a50a109109008d0a9083,
    0x0a90a7096090093083,
    0x0920a1096082090093,
    0x0a209c0990aa09008d0ac083082,
    0x0a009c0900a50a9086082,
    0x0a50ac0a709709608d086,
    0x0a70a408e0970a10a9090082,
    0x08d0a20900950ac093096085,
    0x0910a709908e0aa09b09808d082,
    0x09109f0940900920a909a0aa08d082,
    0x08409609009109b0a2,
    0x0a508b09d0980a1090,
    0x0a409309a099096082086090,
    0x09d08209e090098094,
    0x09108e09a08d0a109b0980a8090082,
    0x09309909d0a1083090,
    0x1a30a31890890871840840000260000a708409c09f08208f0a5093086,
    0x19709708a1890890a70000460000a708209a0840930a60860a508508f,
    0x0900a50a00a309808d082,
    0x0a109e0920a50aa0a209b082,
    0x0a40a60a10a5099095083,
    0x0980920910900940930a60a509508d086,
    0x0910a00a30a209809b083082,
    0x08d09909609709309a083,
    0x08d09408f0970a9082,
    0x09509a09708209008d,
    0x0a009208e08d09009e082,
    0x08f08b0ac08a09109008e08d,
    0x08f09a08909709008d,
    0x0900930820a008f091,
    0x09209609709008a093,
    0x08e0a8097093091082,
    0x08e0a209809109a082,
    0x08e08d0a908209709e08309009b,
    0x19709708a08900004600009008408209e09808d0a708509c,
    0x08308f09109009e09808d,
    0x08f09e0890a1097090,
    0x08e09e0a108209709a,
    0x0a109208509c097090,
    0x08e08209309e09b0a2,
    0x09f09809408d08f08909009b,
    0x18208200006a0000a708409a09e09d08f0a2091,
    0x09009809909108508f,
    0x09209d09709a08d090082,
    0x0970930a808d08a08309009b,
    0x09a09508f09408a0a2091,
    0x09709f09408f08a0a2,
    0x09a09908508f0a2091,
    0x08209709a09e0a209b,
    0x08509309209109008f,
    0x09409e0930a1090082,
    0x0ac0a00a208209e08e098090,
    0x0a709609008f08209309e,
    0x0930a508508909c0a1090,
    0x1840840880000480000850a908d0820980940910a109008f,
    0x0a708209909b09108f,
    0x08e094082093091098,
    0x08e082094093091098,
    0x1970970830890000460000a708408209909b09108f,
    0x0a009708f09108209808d09b083090,
    0x0820ac00000018908900007902e0000a109d08608a0940910a209808f0a9083,
    0x09719118a08900019709108a18900000a00600018e08e1820820860a90a209100000d00008f08e0ac0900890a1,
    0x09409e0970900820a1,
    0x09809a08e08209e090,
    0x1890890a709b09108f08d00000d00009009a09e08409c,
    0x0850830a91890890a509a00000d0000a80a608408f08d,
    0x0920900910ad08408f,
    0x0a00a309409808d082,
    0x0ac0a109a09708d093091086082,
    0x08e0a809b093091086,
    0x08e08209e09709308d,
    0x0a90890a100000d0000a80a609e08409c,
    0x09609309a098091086,
    0x09308408f09109a098,
    0x09108209809309a0a90a209408a,
    0x09108e09808609a090,
    0x09309009a086098091,
    0x08e09009a091098086,
    0x0990920a409009a086,
    0x0980a00a308309b091,
    0x08309c09b09a098091,
    0x0960860a808a09409a09309708d,
    0x0a80980940a70ad08409c,
    0x18a08a0000160000820930a5088098090094] = some [] := by
  decide +kernel

-- p = 89, a1 in [14, 15], 281 certified tuples
theorem c1 : mainCheck 89 14 2
    [0x08e0a50a309009308f092082,
    0x19709700000019309309f19009000000019709700000019309309f19009000000019009008d00000009309000000019009008d00000009309000003b03903703502b0290270250000a409109009308e08f092082,
    0x0910a408e0a6090093082,
    0x18a08a0ab00001f00009008d0a109f09708e0a9082,
    0x1a10a10ab00001f0000a109109408e08d0a409008f092082,
    0x0a709f08f09d08d090082,
    0x09008a08f09d09908e,
    0x09808f0890a909208b08e,
    0x0a409108e0ac096093082,
    0x0a509709008e093095092082,
    0x09b09808f09d08d090082,
    0x09408d0a40a309008f092082,
    0x0a208e08909f0ac09d08d090082,
    0x0a108e09509c09709b093082,
    0x18d08d19709700000f0000a40a109409108e0900960a6093082,
    0x0a208e0a90860a308f09c090082093,
    0x09109608209009e08e,
    0x09109308d0a608e0a4090092082,
    0x0950a3096090099082,
    0x0960a50900950a30a1093082,
    0x0920a1096083090099,
    0x1820820a409e08d0900000510000a90a609009d08a0860a1093,
    0x09509708e09b082096090086099,
    0x08e0860840900a30850a90830a1093,
    0x0a509a08f0a3096093082,
    0x08f0a90890840a209908e,
    0x0a40970a908e090099092082,
    0x09b0a3096082090099,
    0x0a808f0900a90850a7083092099,
    0x08f0840a209009908e,
    0x08f0a908909d09908e,
    0x0a409108e0a6096093082,
    0x0ab08308e0a609d08d099096082,
    0x0a50940a309609908f092082,
    0x08e0a809c08f085092099,
    0x0a409a0a3090093095092082,
    0x0a608e0920aa09a0a3096093082,
    0x28c08c28208200038c18c38218200006602c0001980981880881860861ab0ab19109100004f00009b09209108f08e0a609c099083082,
    0x09608f0a608e0940a8093083,
    0x18d08d19709700000018d08d19709700002f01f00009008e08d0a80a50a40a108f092082,
    0x08f0a409a0a3090093082,
    0x0a509209008e09c0950a3099082,
    0x0a409709608e09308f092082,
    0x1a10a10ad00000f0000a10a509d08e0a6090099083,
    0x08e0a408d0a50a3096095092083,
    0x0a409608e0900a708f0a3093083,
    0x0a508e0940990930900a308f083,
    0x18a08a1970970ab00004f00008e0900a50960910a60a1093092083,
    0x0910a608d08e0a409608f083082,
    0x0a409109008e09908f092083082,
    0x0a40940a3096093095092083082,
    0x19c09c09f0000390000a509b08f09d09c08e0900ac099083082,
    0x0a409109008e09308f092083082,
    0x09409100007900008f09c0a50900a60a30a1099083082,
    0x09108d0aa08e0a6096099083082,
    0x09d0a7096090099083,
    0x18d08d0aa0820900000610000a308f09009d0a7093083,
    0x0a608609c09b0a908f09d08e083099,
    0x0910900aa08e0ac08c089,
    0x09108e0960a6093083,
    0x08e09f0950a30a9083,
    0x08e0ac0950a30a9083,
    0x19209209500003900009209109008a09308e08f,
    0x09f09a08309d08e0850a309508c,
    0x0a50950940a908e09d08f083,
    0x09009f0a909d0940a308f083,
    0x08909709a0a308f09d0a0083,
    0x09f08e0900930a308f0a9082,
    0x09709109f0990aa09c08e082,
    0x0a00900a308c0a90840a1099,
    0x09109509d0a708c08609f,
    0x0a80840a90a009008308f099,
    0x0a809d09709e09408409f08f08e,
    0x0ac0a308c09c09908f,
    0x0900990860a308509708e08f,
    0x09208e0950a309c099083082,
    0x0a009c0a20a8099083,
    0x08209708e0a80a208309f,
    0x09709109c094099095083,
    0x09709109c08e09f095086,
    0x0940a209f0a90a3083,
    0x0a309009d0ad099083,
    0x0a009009d0890940a308f099083,
    0x0910ad0a50a608f083,
    0x09108208309e09708e08f,
    0x0980910a00950a9083,
    0x09f0ac0a309508f083,
    0x08e09608c0a809208309f,
    0x08e0ac0a308509508f,
    0x18a08a0ab0a000000f0000a30a509d0a7095092090082,
    0x0a40a308e0970a109c085095092090082,
    0x09208d099093083096,
    0x09109808e0ac09c090085,
    0x09808d082090096093,
    0x0990aa0a00a309808d082,
    0x0aa09808d09409c0950a3099083082,
    0x0a509508f09709d0900960a1083,
    0x08e09608209209008f,
    0x08309609708d092095,
    0x19d1871a708f00009d0870a718f00005101300019509518f08f0a009408a09d0000430000940950a508f0850a2,
    0x09109a0900a2092085,
    0x09c08209209609008f,
    0x08d0a6092095093082,
    0x0990a309208209009808e093,
    0x08e0a6093092095085,
    0x09308f0860a109e0a808209b0a20a5085,
    0x09f0a508509c09608309008f,
    0x0aa0a00920930a5095082,
    0x09509d0990aa0860830a7082,
    0x08209909c09609008f,
    0x09108e0a509c08509508f,
    0x08209309909c09009509608f,
    0x1930931ac0ac0a308200001200009609d09e09c08e,
    0x0920860830820001921861831820000310120001930931870870a608c0820a500002200008e08709f0a2093092,
    0x09708f09d0820900a1096,
    0x083095097094092096,
    0x082099097094092096,
    0x1a50a500007e0000a608509d09f09909608f094,
    0x0a308309608508f09f0a40920890a1,
    0x0940910980a50920a109f08f08c086,
    0x08209008d09f092096,
    0x09909609109f09209009e08d08f09c082,
    0x0820a009709b09c093092095,
    0x0910a00930a8095082,
    0x0950a208d09909309709b086082,
    0x08e0820830990a808509508f,
    0x0ac08f09609f09c0860a9093082,
    0x0980a00aa09309a099096090086082,
    0x08e08f0950a608208609c,
    0x0990920aa09a082096,
    0x08d08209c092096090,
    0x0a308309d0980a0090,
    0x09709108e09f095086,
    0x08f0a608a0850980910a1,
    0x09d0950990aa0ad086082,
    0x09f0a50890830a308509c08f,
    0x0940910920960a6095093082,
    0x09309f08e0a6083098094099,
    0x09f0970920870ad091085,
    0x0910930ab0ad095082,
    0x19f09f00007900009e0950a20970930aa0ad082,
    0x19f09f00003d0000a30960950930910ad0a8082,
    0x08209109c09408f099,
    0x09f0a308c09c09908f,
    0x0820ad09108709c08f099,
    0x08e0990a308509c08f,
    0x08f0a30990aa0ad082,
    0x0910a00900a5095083,
    0x0930a40ad0a5082083095,
    0x09d0990aa0980ad083082,
    0x09e0a509608f0aa0ad086,
    0x09709109909409c083095,
    0x0930920a40a50990980a7086,
    0x09709109409f095086,
    0x08508d0ab0910a808e09608c095,
    0x08e09f0a508509508f,
    0x0a30950990aa0ad083,
    0x08f0a30990aa0820860ad083,
    0x09109008509e0890970ad08308f,
    0x0a509c09a08d095097082,
    0x0a70a009d08209008d,
    0x09908e0a00910950920880a9083,
    0x08f0820960990a009d,
    0x08f0970900aa08908c08e,
    0x0950a20aa0a909409708208b08e,
    0x09109009609c08b09b08d,
    0x09308309e08d09208f09809008e082,
    0x09d08e09b08209008d,
    0x0910a708208308e09b08d,
    0x08e09608f09008909d08d,
    0x08808e08f09d09608d,
    0x09108e08c0ac08909709008d,
    0x09809609309a09d0ac09208f08e083,
    0x0a908409a0820a30a109f09608e09208d083,
    0x0910900a608e0ac093099082,
    0x09008e09b099097082,
    0x09609109c09008e09b093082,
    0x09109b08a0a10a7082097093,
    0x09308208309408e095097,
    0x09d09c08e08809b099,
    0x0a00910a70a108e088093,
    0x09108e0a60a109609908d082,
    0x0a00a608f0830a808e088093,
    0x09d09c08f09709609308d083,
    0x08e08b08f09709009608d,
    0x0a00840990930a209509709108f083,
    0x09609509f0820a908e08809a092,
    0x08e09509a0a009d082,
    0x08e09508309a0a0097,
    0x08f0820ac0920950940a909108808e,
    0x0830a90900820a70ad08e088093,
    0x0910820a109908808e0a9083,
    0x08d09a09409708e082,
    0x08f08909709008e08d,
    0x09c09408a08209e08f09208e,
    0x08e0960910980930a1085,
    0x08d0a009a08909d08e,
    0x08d08f0910a908908c08e,
    0x08209e0910a109908808e0a9083,
    0x08e08f08a09709608d,
    0x0910a708a08609c08e08d,
    0x09009108e08f085092099,
    0x09409e08d08a0ad09909a08c0ac08b,
    0x0a108208909409e09b09d09c08e08d,
    0x0940a009a0a8093083,
    0x1a10a119909919a09a0000470000a809d09a09508e09209008d083082,
    0x08e0ad09508c08a09709008d,
    0x08d0a70930a009508f0a309d083,
    0x08e09609a0a8099093083,
    0x0990a00ad08f08c0900aa08b,
    0x08e09508909709608d,
    0x08e09508c0aa08d096097089,
    0x08e0a00950a30a9083,
    0x0960840a009f09a091092083,
    0x09e09509109209908808e0a9083,
    0x0960920900aa09d082,
    0x0970830a90950ac09108508f,
    0x09108d09a0950a909208208f,
    0x09e08209d09509209108f08e,
    0x09508f09408208e091,
    0x0a709708f09308909a091,
    0x08309609708d092095,
    0x09608d0a909408f082,
    0x09509408f0a009108e082,
    0x09908208e09209109509d08f,
    0x09109c08f08209408d,
    0x09f0a009708209509d08e,
    0x09f0a009708209a09408e,
    0x09f09e09c08e0820970a009108309508f,
    0x09109209a0a008209d,
    0x09109208209a09e08e08f,
    0x09209a0a009d08a093,
    0x09c0a308e09d08a093,
    0x09c09a096093091085,
    0x0970a009d09a08a093,
    0x18e08e0ac00000019d09d0000790390000a109609d0920970ad09a093082,
    0x08608209c0a208e0940a808a093,
    0x09209009d0a008a093,
    0x08e0820930920a009108309509d,
    0x09309208909508f091,
    0x0a00820a30a109f08808e09d,
    0x0960820a00a409008d089094,
    0x0a908208b0870840890a30a108d08f,
    0x09608d09d08c0ac09c087,
    0x0a30ad09509008209109f08e08b094,
    0x0a50850ab09008d09708c0920aa0a1082,
    0x0a00820900a308d08909d,
    0x09508c09709608d09d,
    0x09f0a109208209e0960870a908b08f,
    0x08d08f0ac0890870920a3084,
    0x08d0950830850a908b0a308908f,
    0x19f09f00007f00009c09a0940a109e0ac09109708e082,
    0x0a60ac09709508208e,
    0x09f08f09d0970820a909208809408e,
    0x0a40a009a08809408e,
    0x0a409d09009e0980820970a009509408e084,
    0x09d0920a209e0a0082,
    0x0a309108e09a0940a0082,
    0x09209109008b08909809a0a0,
    0x09f09109509608d09708c,
    0x09109508c09709608d,
    0x09909a08e0ac08c08609d,
    0x0ac09108308208e0840aa0870a608b08f,
    0x09108209a09208309e08e08f,
    0x09808909d08f0a30920a0083,
    0x08e0960920a808409f,
    0x09d08e0a209e0a0082,
    0x08e09708f09c093091082,
    0x0a109709109e09a0a0082,
    0x09609308f0a0091082,
    0x09708f0a0093091086,
    0x08208f0a109e09a0a0,
    0x09508e0a20a8099093084,
    0x09d08e0a209e0a0082,
    0x09d09609109709408e08f08d0820a0,
    0x09409c0960ab0a9082,
    0x08e0900a009809a082,
    0x08d09a08208e0940a0,
    0x08e0830970a009109a,
    0x08d09a08208e0940a0,
    0x08a09308f09109408e] = some [] := by
  decide +kernel

-- p = 89, a1 in [16, 18], 257 certified tuples
theorem c2 : mainCheck 89 16 3
    [0x09808209e0a109c090,
    0x09808208e0a109509d,
    0x0a708d09c0a908909508509d096,
    0x09a08f09d08d0900a7082,
    0x09608e0aa0a4095091093082,
    0x1830830890ab00000f0000a309d09a0ac0a408d082,
    0x09409509a09d08d082,
    0x1830830860ad0a000000700009a09d09809b0a708d082,
    0x0980a008209a09d08d,
    0x09a09408509509d08d,
    0x1830831980980a50860a00000470000a809d09a0a708208509509208d,
    0x08d0a909809608509c09009908e,
    0x0a309908209e08e096,
    0x09e0960ac09809108209308e,
    0x1890890000001840840000580180000a80a00a108b09109f0990a7083,
    0x0980aa0a108909e092,
    0x0a00a80a409b08d082,
    0x0a00940a309808d082,
    0x0970861ad0ad0a509508500004500008909409d09808d,
    0x0a509708809909509d0a409608d093082,
    0x0970990a40a109608d093082,
    0x08e09b09c09308b08d,
    0x0820a808c09c08f09209509109308d,
    0x09509708d099093082,
    0x08e095093082099097,
    0x08d082099095097093,
    0x0a109609508d084093091088099,
    0x08b0a109609c095097,
    0x08e0a009308d0a808b09b,
    0x1890890870000580000a009708f09109509308d0840a8083,
    0x08208b09309e08f08509c09d0a7084,
    0x0970a108209c08e090096,
    0x09509c09008a08e096092,
    0x09c09b08b0a508a09008809a095096092,
    0x09909a08a08e096092,
    0x09e0980a109108209309b08e,
    0x0930a508509209c09e08d082097099,
    0x0820950ad0a509209808809b,
    0x0a109809c09e0ad08209308e,
    0x0a00a30990a709b082,
    0x09e08f08b0840910a10a7083,
    0x09a0820830ad08508e09b090,
    0x09008d083099093098,
    0x08209008d099093098,
    0x08e0930ab0ad098082,
    0x0a609309509408d0ab0ad082,
    0x08d0a609309508f0a1085092,
    0x09508b0a50a70980a10910a90840a8083,
    0x0910850a1093098099,
    0x08209c08d093098099,
    0x0a009a0ad0990aa082,
    0x0a00a309c0a709b083,
    0x08e0900a50ad082083098,
    0x09a0950ad0a708208308d,
    0x0a10821860ab0001a11820861ab00006300300019d09d18d08d0920ab0aa08200006100009008d08f0ad0a7083,
    0x0a809e09b0a10a7083,
    0x09808d0a70960a1083,
    0x0a009a0990950a70ad0a9083,
    0x09109708208d09008f,
    0x08e0820aa09009e08509608f,
    0x08f0a1097082092090,
    0x08e09608208d09008f,
    0x09508e0850900a808d08209b08f,
    0x0910a209c082092090,
    0x28308300038318300007902e00019209218e08e1840841820820860880000560000aa08d09508e08409009b09d,
    0x19a09a0000560000a309509308d08409009608f,
    0x09609d097082092090,
    0x08e08d0920890a909508509609d,
    0x0970820a309e08509608f,
    0x08e09b09d082092090,
    0x09508f08d0850830900a20970a8096094082,
    0x0930820a809209508509b08f,
    0x09608208d09d097090,
    0x19a09a08800007600009508f09008d0a209c0a309b094082,
    0x09508900019518900007900e0001920921900901850851840840880000760000a909a09e08e09009208209608f,
    0x09e0830a109c09008f,
    0x09508e0850a309d09608f090092087,
    0x0a308508308209e0a108e09608d09008f,
    0x08d09708409609008f,
    0x1820820a400006600008b09308409f0a109008f0ac085,
    0x08e0830ad08d09508509608f,
    0x08e09b08709209008f,
    0x08e08309d0a908f0900a1092095085,
    0x19a09a08800003600009508e0aa08909009b09d,
    0x08e08909608d09008f,
    0x0a308508309f09e09c09009b09d,
    0x09a09b0930a508f0aa082,
    0x09608e09308f0a1092095085,
    0x08d08709e0a908509109c09008f,
    0x28d08d08928208200038d18d18938218200006903e00018e08e18a08a1840841880881820820000560000850a308709709108d09509d08f,
    0x09f08209408f09d09b,
    0x0a10970900aa08209d,
    0x09f08209408f09d096,
    0x09f08209408f09d096,
    0x09f08e09408708d09008f09d09b,
    0x0a30a009109f08509709508709209009d08f,
    0x09f08209408f09d09b,
    0x08309609708d09209a,
    0x09d09c09a0920900aa082,
    0x1870870aa08f00003900009909208d0ab08209d095,
    0x0970ad08708509908e091,
    0x09309209809b095082,
    0x0a208208d08e088097095091,
    0x08209709f09909d09b,
    0x09a08209e09d08f0a2091,
    0x0ad09d09309709608f09a08d0a7082,
    0x09709f09408a08f09d,
    0x094099093098091085,
    0x1870870a708f00003900009909208209609309108d08809a,
    0x08309b09708d092095,
    0x1900900a709708f00001900009208d08f09108509d095,
    0x0a508308c09708d09209a,
    0x19009009708f00005900009208f08d0a608208509d09a,
    0x08d09c08a0a2095091,
    0x09709f09408f08a09d,
    0x0970ad08f0850a2091,
    0x09409709c0a908a08509d,
    0x18f08f09d08909608d09500006100009a099085098091,
    0x0a009b0a709008f09408d095082,
    0x08f09d09a0930960aa082,
    0x09a08d0950a00a208f0a7082,
    0x09209f0a40a009509008d09d082,
    0x0920a509508a0960a709309d082,
    0x09a09008f0a10a709609309d082,
    0x08e09b08809208d095,
    0x08d08f0a708309b095,
    0x09f08f08209e09d0a209509b,
    0x08208e09609209709a,
    0x09709f09408f08a09d,
    0x09f09e08f08a0a209b,
    0x09c09f09408f08a0a2,
    0x08f08a08e08d095091,
    0x09a09e08a08f0a209b,
    0x28d08d09328208200038d18d19338218200003101e00018e08e18a08a1880881830830861ac0ac00002e0000990870830970910950a708f09d08a,
    0x09c09f09408a08f09d,
    0x09a09408a0a209d09608f,
    0x09508209009f09209d09708d,
    0x08209c09209708f08d,
    0x09d09c08f08a0a408d09a082,
    0x09608e08f0a20aa094095087,
    0x18708700000019009019c09c09a09200000018708700000019009019c09c09a09200000018408408b00000009009c00000018408408b00000009009c00006606506406302602502402300009f0a009709008508e09e08f,
    0x18f08f0a908300000018f08f0a908300000b0070000a509708508e09e08f090084,
    0x09608f0a109c084090,
    0x08e0940ac098096090084,
    0x09708d09b09d084090,
    0x0920990a50a309608f0aa082,
    0x09908c0a109209a093,
    0x09708208d09b09d090,
    0x0a109b09808b0920a8085,
    0x18b08b08800006c0000850a50a709b08c08e09608f0aa0a1082,
    0x09608e0a709108209d0a00ac09308c,
    0x1840840a40000440000aa0a009f0a109608409008f,
    0x0a10ad08d09508509608f,
    0x09f09c0aa08709008d08b09b09d,
    0x09808508e09509608f09308b0ac084,
    0x09f0820a009c09108409508f,
    0x0a408209c0980a008e094090084,
    0x0870980aa0a00990a508e08c,
    0x09008e09b09d093082,
    0x0a10a509b09908208e095,
    0x08309c09709b09d095,
    0x09208809a0a009b09d,
    0x0a108709c09709508e,
    0x1840840880000440000a50a009f0a109108409509d,
    0x09309209809509b08f09e082,
    0x0970a008208d08b0a908409309e08f,
    0x08309209f091098093,
    0x08d0a408208709b0a009d,
    0x0a408209c0a10a009b08409009d,
    0x0940a509a093092095082,
    0x0920850960a109d095,
    0x0a00a90850a109109509d,
    0x09608f0a10920a8085,
    0x08d09008b0910850a909c09e08f,
    0x09308e08f0a50850a109b09d090082,
    0x08d09b08308f0a1095,
    0x09a0910980930a5085,
    0x09d097093092095085,
    0x08e08309a0a509b08f0a108b,
    0x0a408209c0a10a009b08309009d,
    0x08808309b0940a009309708f090,
    0x08d0a209108b0ad08509c09408e,
    0x09f0a50850a109b08309508f,
    0x0a40820a00a109608309009d,
    0x09f0980820a009c09509408e,
    0x18408408800004c0000a508508209708b0a908308e09e08f,
    0x08e0a408709c0a008309008f,
    0x0820ac00007900008e09c09f0970a009108f09d095084,
    0x18b08b18708700000018b08b18708700006405400009708b08508d0a909f08308e09e08f,
    0x08d0a908509c09108309008f,
    0x0a909808b09f0a10990a009009308f084,
    0x09f0a508509c09608409508f,
    0x0a40a508509c09108409008f,
    0x09f0a00850a109109509d08f,
    0x0830ad08b09c0a009f08d08e09e09d,
    0x0a61870870a418408400002400008208d0a90850a109c09109008f,
    0x08309008b09f0a009b0a909c09e09d,
    0x09309d094098096082,
    0x09a09108e098082096,
    0x09409108d08208809a0a0098,
    0x09109209a08c0a0096,
    0x09909608c091098093,
    0x0910a00ac0a708c09808e087096,
    0x0a009d08d09f0aa098082,
    0x09a0990a708308b0a5085098,
    0x0960a109208309a093,
    0x09c0930920890a109009d,
    0x08209609e09909109809d093,
    0x08309409309209008f09108a,
    0x0ac09a0920830900990aa08e087096,
    0x0ac0a709409109608209e,
    0x08408209009308e09e08f,
    0x08f0a109a082096098,
    0x08d09c09a098082096,
    0x08d09c09a098082096,
    0x08d09c09a082098096,
    0x0aa0ab09a0880900a5085098,
    0x09208209309d0a0090,
    0x09f08208e09b0a0091,
    0x0910a60860920a009808a0a8084,
    0x08409f09e08f099098,
    0x09108b0860a809209608e08a,
    0x09309209509b098082,
    0x0a008e0930a509b082,
    0x09309209808209b095,
    0x09d09909109808a093,
    0x09b09909809108a093,
    0x09809108b0ad09209308a,
    0x09c09108708309509408f09d,
    0x0940920a60ad096091082,
    0x09009409908a093098,
    0x08e0930ab0ad098082,
    0x0a109108708309509408f09d,
    0x0a609309809108d0ab0ad082,
    0x08f09108a0a008d0ad098082,
    0x09a0980a00990aa082,
    0x09c0a708508d09d0ad09108a09b,
    0x09308d0a408a0a50990a0082098,
    0x08f08a0ad08d0a00a7098082,
    0x09a08a0930990a00980850a7083,
    0x0930820a809809209509b085,
    0x0970820a009808d09b083095,
    0x09908909c0a709008f09108a,
    0x0910a608b0920a009308a0a8083,
    0x093092089095096091,
    0x0930840a509c0850950a708a09d,
    0x0a508908a09c08408f0a709509d085,
    0x08509309209008f091,
    0x09b0ac08b08909809208f0a809108a,
    0x18908900002c0000a309c09109f08309408f09d,
    0x18e08e00007900009d09c08208e09408f0a2091095083,
    0x09009d0980940910aa08e08a,
    0x0a10860a009109209308a0ad083,
    0x1850850820ac00003d00009d09c0870920950a009808f0ad083,
    0x1a30a30000180000a309c09609f08409408f09d,
    0x0970a009108609e08f0a709f084,
    0x0a008b08608309d0a108409f0a7099098091] = some [] := by
  decide +kernel

-- p = 89, a1 in [19, 30], 183 certified tuples
theorem c3 : mainCheck 89 19 12
    [0x09c08f08e0a20930a1096092090082,
    0x08d08e0a209c096092090084,
    0x09b08f0a80a10a3082,
    0x09d0900a3095093082,
    0x18908908300005c00009a08d0a709d091082095097,
    0x08d0a70a50a30a1084,
    0x0950a50a70970920900820a1,
    0x08f0a70a509209008d08b0840a1,
    0x1850850880000660000a808508c0930ad09509009d08d0a1082,
    0x0960940a20a50920820a1,
    0x08d0a70a508b0920a1,
    0x0a208e09c0940900920890a1,
    0x09409309208c0970900aa0a1089,
    0x0aa0820a908d0840960a108f,
    0x08f0a109a09e09c084,
    0x08f0a109e09a09c084,
    0x08f09c097082093095,
    0x0870910a209009e0ac08e084,
    0x0ab08f0001ab18f00007f04100019609619509519409418f08f09f00003f00009008e0990aa09308d08209e,
    0x09b0a20870a109e092,
    0x08f08e0950820aa09e08409c,
    0x09f0990a209c09309a0a909e098084,
    0x09008d0a009809a082,
    0x09908f08209309a08e095090,
    0x09209608f08b095090,
    0x0a00a40a208209a08e,
    0x0a408209e0880a208e0aa09c090084,
    0x09808f0900a30a109609308d082,
    0x09b0860a108808409709d0960a4082,
    0x0980920aa08f08b08d,
    0x08309409109e0a0096,
    0x0a609409808309f0a10910920a0,
    0x18b08b08300004c0000a609b09809309908d0a1092,
    0x0990910980a008209d09b09208d,
    0x09a0910a009b08d082,
    0x09008d0a10880ab0a009309b082,
    0x08208d0a1099091092093,
    0x09408209809208d09b,
    0x09708b08409009a09f0920aa08c0a4086,
    0x0960950900940840990a109f0ac086,
    0x08e0ac0950970a808f084,
    0x09008209d0ad0990860a1,
    0x0900a70ad0820a1096,
    0x09f09e0ad0820a1096,
    0x09209009109c08f084,
    0x0930aa0870a109d098,
    0x0960a10ab0ad098082,
    0x0900ad08d08209d09f0920a1,
    0x0a309e09509108d0ad0a8082,
    0x0a309a0990ad0aa082,
    0x19709700007000009d08b09909c0a00830aa082098,
    0x0a308508309b09408209809d08d,
    0x0940a008b09d09808d,
    0x09208508309f0900a10ad08209809d08d,
    0x08209009809e09408e09f08d,
    0x09009908209a097096,
    0x09a08608308d0a70ad08f0a1082,
    0x08d0a70a508b0920a1,
    0x0a009f0aa0920a10860a408c,
    0x08b0a70ad0920a108c0a4086,
    0x09f0950a40a70ad08c086,
    0x0a509e0a00840a108f098,
    0x08b09f09209a097096,
    0x08309008708f08e0a109e0ad08409f08d,
    0x0900a109f09e097096,
    0x08209008d0990ad09a086,
    0x1910911820820ac00003d0000a40870910a109f08f0980840ad083,
    0x0830820840a40a109b09f09808f,
    0x08208b09f09e08e0a609808408f,
    0x08609f08b08509809e0ad08408f,
    0x08b09809f09e08e08f,
    0x18408408308a0890a800002200009509f09e08e08f,
    0x08e09c09708f08b08d,
    0x0a808e0aa09009608d08209e,
    0x0990920a209e0a0082,
    0x09908e0a209e0a0082,
    0x0990920a209e0a0084,
    0x1aa0000aa00007f04100019f09f19609619509519009018f08f08300003f0000960930910a909708e09e0a0084,
    0x0a40990a208e09b08d09e0a0084,
    0x0960910a909708e09308d0a009e082,
    0x0a408f09708d0a109a09c093091082,
    0x08e09b08f09c082093091,
    0x0830990a209e09a0a0,
    0x08e0990aa08d09e0a0093082,
    0x09a0930880990aa0840a0,
    0x0970a90930910840960a0,
    0x08f0ad0a009609308d086,
    0x08d0930a409b09c0ad09a0a0086,
    0x0820930a109e09a0a0,
    0x08209108f0950a209e08409c,
    0x08f09808e09b091086,
    0x08e08f0990a60a0084,
    0x08208f0a109a09e09c,
    0x08208f0a109a09e09c,
    0x0a409a09c09b093091084,
    0x08208f0a109e09a09c,
    0x39b19b1a838e18e00029b09b0a828e08e00007f06100019809819509518d08d19d09d19009000001f0000960a109b08e09e08209c093091,
    0x09a09908d0aa0a0093095082,
    0x0970a509308808309509a0a0,
    0x0960970990aa0820860a0,
    0x08f0930ad09609a0a4088084,
    0x09b0970ad09a0a4088084,
    0x09b08c09909709d09a0a0,
    0x09b0ac09f093091086,
    0x0990920860ac09e09408a093091,
    0x0900a309c08f08b08d,
    0x08f09e08e09708b08d,
    0x0aa0ab0930a10910960a009e082,
    0x08209c09209708f08d,
    0x08e09b0a009308b08d,
    0x0960a108e0aa09e08d09309c082,
    0x19509500001f0000a10920aa08f08d08209e,
    0x0920820a009709308d,
    0x08f08e09b0820a008d,
    0x08f0aa08e0970a909608209e,
    0x09609008e0990aa08f08d0840a0,
    0x0930840a009209708d,
    0x0900a308409e08f08d,
    0x1a10a10830a30000560000a80910a309009608d08f09c084,
    0x1aa18e0000aa08e00007f06100019609619509519209219109108309f00001f0000940900990a709109308d0840a0,
    0x08409c08e09708f08d,
    0x19509509f00003f0000a508e09b09109e08d08f09c084,
    0x0a30930a109109408609609e,
    0x0ac08e09b09e08b08d,
    0x09808e09708f08b08d,
    0x0aa0a309608e09008b0a809b08208d09e,
    0x08f0820930880990aa0840a0,
    0x09009608b09308f08d,
    0x0860820a808e08409b0a008d,
    0x09409308b08d090092,
    0x0830960970a0093095,
    0x08209309709b0a0091,
    0x0940950910920a109308609e,
    0x08e09e09c0a20a8084,
    0x0940840900970960910a2,
    0x0a40a309709008409e0a70930980a908e082,
    0x1a90a900004c00008b0aa09208209a09e0a0,
    0x08808f08609508e0a6082091098,
    0x08208f0a909a09e084098,
    0x09c0ab09a08209609f0980860ad084,
    0x0980970a709308a0a908e08c,
    0x09208f08808408e0860950a6082098,
    0x08f0980a708e09b0ad086082,
    0x0950920880830820a309f0ad0960840a0,
    0x08f08309908808e0a6084098,
    0x09908a08808e0aa09a086098,
    0x08f0a40a209809309d08e08a,
    0x08309908f09d0a209e088098,
    0x09a0820aa08708f08d0a90840a009008e,
    0x0ad0aa08f09208d08e0840900a0,
    0x09809408f0a908a08c096,
    0x19509509008d08f00001900009f0ad08209a096,
    0x0900a70a108209a096,
    0x0a40920a208209a096,
    0x09408f0a108209a096,
    0x1840840861980980ab0820000220000920a909f08d08409a096,
    0x0ac09508f0a108a09009c096,
    0x09208209309d0a0090,
    0x09408f0a108209a096,
    0x08b09a09209708d096,
    0x08a09a08f09908e098090,
    0x09208f09908a09608c0aa08d0860a0,
    0x09008609c08f0ad08209809408e,
    0x09208b0a309109f08d0960840a0,
    0x09208a08e09b0a008d,
    0x09008e0a00a209408d092082,
    0x0900830930a2099094,
    0x0a009a08a09309d098,
    0x0a10a908f0860a20960a608e08a,
    0x08f09a09e09408a093099098,
    0x08e0930ab0ad098082,
    0x0a10a908f08209e0a209609a08e,
    0x09408f0a90a208a08e,
    0x18e08e00003d0000a30980960940930ad0a8082,
    0x09c08e09309709609209b08708d,
    0x08709308f09408e08d,
    0x0930870ad08f0850ac0860a6084,
    0x0a00930ab0ad0aa082,
    0x0aa08808209b09d0a0090,
    0x09a09c08e0a50920880980900a4086,
    0x08f0860a20950a00940aa083,
    0x0ab18b08b0a700002c0000aa08b09b0a20a009509409208e,
    0x0920a308a0860a0095094] = some [] := by
  decide +kernel

-- p = 89, a1 in [31, 44], 0 certified tuples
theorem c4 : mainCheck 89 31 14
    [] = some [] := by
  decide +kernel

-- p = 97, a1 = 1, a2 in [1, 16], 0 certified tuples
theorem c5 : mainCheck2 97 1 1 16
    [] = some [] := by
  decide +kernel

-- p = 97, a1 = 1, a2 in [17, 48], 0 certified tuples
theorem c6 : mainCheck2 97 1 17 32
    [] = some [] := by
  decide +kernel

-- p = 97, a1 = 2, a2 in [2, 15], 63 certified tuples
theorem c7 : mainCheck2 97 2 2 14
    [0x38818808c28508500028808818c38518500006703400018e08e1870871850851950951890890000560000a609d08e0880980910a10ad086,
    0x09409008e0a50ac097086,
    0x38818808c28508500028808818c3851850000270140001850850b019509518908919309318808800003600009608b0ad0980860a10930a00910ab088,
    0x38918908c00028908918c0000670540001900901870871850851950951890890000360000a30850980ad0a109208a0ab088,
    0x1aa0aa0000360000ae08a0920a20ab0910a1098086,
    0x0ad0ab08a0920910a1,
    0x1a90a90000360000a609d08f0860990ad0a1091088,
    0x08b0ae0980860920910a1,
    0x1a90a90000360000ab08a09608e0a10ad09a086,
    0x0980ad08a0920910a1,
    0x08b0ae0990860920910a1,
    0x08b0ad0980860920910a1,
    0x0ad0ab08a0920910a1,
    0x18d08d00002c0000950880830ad09b0a30910a10900a808a,
    0x18d08d00002c0000890ae0980880910900a1,
    0x1a60a600002c00008a0ad0980880900910a1,
    0x0ad09b09608e0a10980860a00910a808b,
    0x0b10a40a608708f0a30ab097088,
    0x0a709f09b09a0ad08b08a,
    0x38f18f09628808800028f08f19638818800005602e00019a09a18c08c1880881a80a819009000007900009b09409308f08e0af0a10a208b08a,
    0x0970960ad0a9089091,
    0x19f09f0000570000a90970a70ad0940aa089091,
    0x08a0af09408808f0a80860a408e091,
    0x0880ad0950840a509108f,
    0x0930ac0970870a50a4091,
    0x1a00a00890aa0a90000060000a90840a40a309008e,
    0x0a10a008a09209008e,
    0x0a208909209109008f,
    0x0920ac0970850a10a4090,
    0x08808f0940a509308e0ae084,
    0x0880ad09b0850a808a0a609208d,
    0x0a80a60a70890a108e,
    0x0ac08f0a80a5089091,
    0x0ad08f0a90a5089091,
    0x38f18f09628808800028f08f19638818800005202a0001880881a80a80841900901a40a418e08e00007900009b0940950af08a08b0a20a108f08e,
    0x0a90a608d0890900860910a10a0,
    0x0a40a30a109008a093,
    0x0a209309209108808f,
    0x0a209309109208808f,
    0x0aa08b0a0091093092,
    0x0a209a0b00910920890a108f,
    0x0840940b00930920890a108f,
    0x0a008e0a30a408a093,
    0x39019009600029009019600005602e00019a09a18c08c1880881a90a919009000007900009408908e0a20a30930af08f08a,
    0x0a80a608c0880a50a10a0,
    0x0a109108f0950920840b00a50890a0,
    0x0a80a60ab0a108c0a0,
    0x0ae0a60ab08e08d0a1,
    0x1a90a90ac0850000280000940a708f0880a10a0093,
    0x0a10a009308c0a3090,
    0x0900a00a409409208f0b0083,
    0x0a808b0850900a50920a4,
    0x29a09a19718618300039a19a09708608300007006b00018f08f1960960890aa0a90000060000820b008d0a10a0093090,
    0x0940930950ad08d091,
    0x09009a08c09f0b008e0a108b,
    0x19009000007900009b0840a20930a30a008e08a0af08b,
    0x18e08e0000570000a60920900930a4091098082,
    0x19b09b00002b0000a80910820a50a609b08d0a208f092088,
    0x0910930950980ad08b088,
    0x0b10a40a209f0900a609108f09208e08d08a,
    0x0a209308909109208f,
    0x0a908d0820a409308e090,
    0x19009000007900009d0aa09608b0b008a0a20a108f] = some [] := by
  decide +kernel

-- p = 97, a1 = 2, a2 in [16, 48], 20 certified tuples
theorem c8 : mainCheck2 97 2 16 33
    [0x0890910ae0980820a5092,
    0x1890890a90000560000a608e09c0a00a40ac098083092,
    0x19009000007900008e0930ab09b0a20b008b08a,
    0x09608b0ac0ae08f0950820a0,
    0x0950b008808b0a30a10a2,
    0x0ad0a80950a308a0a609109209008e08c,
    0x09308e0940b10af0a109008a0880a2,
    0x08e0880930a30a10a2,
    0x18508500005800008408f0930820b109708e089,
    0x0910aa08a08b0a30a10a2,
    0x0aa0970820a40a30a1090,
    0x0a608f0930a308908e,
    0x28608628208200038618638218200006703400018f08f18508518308319809818b08b0000560000a809608f0880a40970900b1082,
    0x1a30a319309318b08b1890891850851980980000760000a908909009308f08e0b1097082,
    0x0aa0880930a30a10a2,
    0x0a90a808c0a10940900b1083,
    0x08e08808f0a00a1093,
    0x0950af08808b0a30a10a2,
    0x08e0960910b109f083092,
    0x08e0880930a30a10a2] = some [] := by
  decide +kernel

-- p = 97, a1 = 3, a2 in [3, 13], 170 certified tuples
theorem c9 : mainCheck2 97 3 3 11
    [0x19609618708719509518e08e18508518908900006c0000910a60990a109409d0870ad086,
    0x0990910a00ad0960ac086,
    0x09e09d0a60970ac087,
    0x0ae0a10ad0a709f08808f08509a,
    0x0ae08908809f0a70950a108e085098,
    0x1960961890891850851ac0ac19309300003c00009709008b09609b0ad0860a10910ab087,
    0x19609619209218a08a18908918508508200003c0000850ad09d0a60880900a109a,
    0x19609618e08e18608618a08a18908908200003c0000a209108609e0a60880900a109a,
    0x0920910880900a1099,
    0x1a90a900003c0000a209108509d0a70870900a109a,
    0x0920910880900a1099,
    0x1a90a900003c0000a209008709d0a60860910a109a,
    0x0920910870900a1099,
    0x0920870900910a109a,
    0x0920910870900a1099,
    0x0920880900910a109a,
    0x0970a00960ab0a1091086,
    0x18e00008e00006a05300019509519009018808818508518908900003c0000910880850920a509d0a808609a,
    0x09108e0a00a809a086,
    0x09209108e0a1099086,
    0x09f0960ac0910860a109a,
    0x09208609108e0a1099,
    0x0ab09608e0a10ad09a086,
    0x08f08a0920910a1099,
    0x09209108e0a109a086,
    0x09209108e0a1099086,
    0x09208e0860910a109a,
    0x0ad0900a00a609a086,
    0x0ad0850ac08d0960900a1099,
    0x0920a30ac0ad09a086,
    0x1aa0aa00001c00009f08509708e08a0960ab0ad09a086,
    0x09f0880ab0ad09608e085099,
    0x0a20930ab0860a708e0ad099091085,
    0x08609f09309d0a709108509a,
    0x0910870a709f09608e085098,
    0x09f0960ac0910860a109a,
    0x09209108f0a1098086,
    0x08f0a00a70ad098086,
    0x19609619209218a08a1880880b000005c0000ad09f0880a608608e0a1098,
    0x19e09e00005c00009108508a0920a20ac08609a,
    0x19e09e00001c0000ad09f09e08808e0a10a8086098,
    0x19e09e00001c0000910850920a40ac08a0a6086098,
    0x09108e0a00a8098086,
    0x0ae09f09e0910ac0a10a6098086,
    0x08f0a309e0850a70a1091086098,
    0x0930910a20ab09a086,
    0x0ad08808709308e0a1098,
    0x0ad08c09308e0a109a,
    0x0910a70a40880900990980ac085,
    0x0990ae08609108a0a20ac092085,
    0x18908900007c00008f0a60a20a10990aa09f091086,
    0x0a20910ac0ad08d0a109208509a,
    0x0910a509d0870a708f08509a,
    0x0ad09308808e0a1098,
    0x0920860a309e0910a6090085098,
    0x09108d09608e0a1098,
    0x1860860ad09f09100006100009108e08b0930a1098,
    0x0ae08f09f0a8098086,
    0x09108e09f0a7098086,
    0x08e0ad0990910860920a1,
    0x08b0980920a30ab099091085,
    0x0980ab0ae0920910a1086,
    0x39619608f08718900029609618f18708900005c03c0001850851870870ad09f09100006100008f08e0990980930a1086,
    0x09f0910a008f09e0a7098099086,
    0x08908f08e0a3099098093085,
    0x0ab0890ae0930980a3099088,
    0x09108808209409008a0a509a0ab086,
    0x0900a109909d0a9086,
    0x09e09a09d0ac0a9086,
    0x09e09909d0ac0a9086,
    0x09108f0a409a0ac087,
    0x08f09d0950a1099087,
    0x09109008e0a2098087,
    0x08f0910900a2098086,
    0x09109e0ac0a6086087098,
    0x09109008f0a2098086,
    0x1870870ac09e09100006100008f08e0b00940a2086,
    0x08f08e0b00940a1086,
    0x0990930910ac0a2087,
    0x08f09d0930a4098087,
    0x09d0930910a10000310000980970910940ac0880860a2,
    0x0aa09d0ab08600003100009309608f08708e0a3099,
    0x08f08708808e0b00860950a2,
    0x09d08f08e0b00930a2086,
    0x0ad0a308e0a10a6086088098,
    0x0ad08808709308e0a1098,
    0x08608f09708e0870980930a1,
    0x09d0990ab0ac0950a4097087,
    0x09d08f08e0b10870880950a2,
    0x08f0ae0940a4098087,
    0x09d08f08e0870880b10860930a1,
    0x08f08708808e0b10860930a1,
    0x09d08f08e0a10930a209a09b086,
    0x08f08e0b00930940a1086,
    0x08f09d0a60a509a09b087086,
    0x0a70990920a00ac0ad086,
    0x08c0980940920910a1,
    0x0990860940920910a1,
    0x0a40a70a609d08c099,
    0x0a30aa0a70a608c09a,
    0x0940aa0880950a409a,
    0x0940930890910920a1,
    0x08e0a50970a1093096089,
    0x0930910940a109d087,
    0x0930950870910940a2,
    0x0870900a009a09609d,
    0x08f0a90860870a009a09d,
    0x0ae09f09c09009909608a0940ac09e086,
    0x09b0930950a90a2086,
    0x08f08b0910920a4098,
    0x09b09a0920a40990a609609808a088,
    0x0970960880930950a2,
    0x0970950a20a6096098089087,
    0x09308509408709509e0ac09608a,
    0x09609509409c0ae0880860a2,
    0x09509e0960a809b09908c,
    0x08e0a909009d0aa09c09509e089,
    0x0a008b09c09209e08d09d09a0aa086,
    0x0910aa0920a408d09a,
    0x0930ad0a709d08608b09a09b0a1,
    0x1910910a009300001f00009809f09608e0ac097087,
    0x0a109609b0ad08609a,
    0x0900920910a108609a,
    0x0ad09f0870830910a00ac08609609b099,
    0x09f0880ab0ad096090085099,
    0x0930910a20ab08609a,
    0x09709608809b099098,
    0x0880a608309f09708e099098,
    0x09709608809b099098,
    0x09608809b09a099098,
    0x0970820ab0a209408b099,
    0x09608809b09a099098,
    0x09608809b09a099098,
    0x0920900a1099097098,
    0x08e0ad0a209908609809b,
    0x0870910900a1099097,
    0x08908f09f09609b09a,
    0x09909f09609b09a087,
    0x09609a088098099097,
    0x09908809c09609a098,
    0x09208708f0a209b09a,
    0x0ad0910950830a609909f09608f,
    0x19509500006f0000820a60a00a409109a09d087,
    0x0950910a408709609d,
    0x0860950920a309d09a,
    0x09f09708d09609c098,
    0x09f0900a409400000b00009708d0a00a609b092084,
    0x0980930920a009f09408b,
    0x0ad0930880920a109708f09f09609c09a086,
    0x09508e09f08c09a098,
    0x0a20a009c08709b09909809a,
    0x18e08e09309f09500001300008308d09609c09a098,
    0x0920a60a209708b096,
    0x08b0a809d09c0a90890a309009809608a,
    0x08c09109d0900a1097,
    0x19009000005f00009f0990970a709b08f08708d09c,
    0x08709908f0950a0096,
    0x0930890a009c09108e0a109809b,
    0x09e09b0960a6089097,
    0x0a70820a40920960880ab08d097,
    0x08309909809609b09a,
    0x09708d09809609b099,
    0x0930a209809908c09609b09d,
    0x1860860aa0000560000a008a0960a908b0a40980970a8087,
    0x08d09e09909c09809b,
    0x0a109608e08709f08c0ac0a308f09a09b08b,
    0x0a109109d08e0a509b097086,
    0x0a909709208209609d099,
    0x1a00a000006b0000990a209a08e0a709b0ad08b086,
    0x09c09a08709109d0950970a1] = some [] := by
  decide +kernel

-- p = 97, a1 = 3, a2 in [14, 48], 44 certified tuples
theorem c10 : mainCheck2 97 3 14 35
    [0x08f09e08609709809b,
    0x09e09f0a808609a09d0a6090082,
    0x1840840000700000a108e08b08c0ad0990aa09c086,
    0x09e0990a70a609d08609609a082,
    0x0a00860980a209e09209d09a08b09b,
    0x08e0a40990a7088098,
    0x08f0980950a108c097,
    0x1a50a500006f00009808e0a40a209908f08608b09b,
    0x0a108908609608e09e09a0980aa08c,
    0x09e0960ab09c09908609809b,
    0x09308e09e0ad08608b09b,
    0x1840840000580000ad08609809a09209609e09109b,
    0x09209909808c0a409e0910860aa08b,
    0x09a08e09e0ad08608b09b,
    0x09f09b09009209a0990960890a2098,
    0x09909d09b08909609a,
    0x09b0950940960a60880a3098,
    0x09b09609a0980920a309c089,
    0x18608600003e0000900a009b0860a609609908b,
    0x09a09b099096088098,
    0x0a20960990a309209a088098,
    0x09909609a0a8088098,
    0x09a0920990970a3093088,
    0x0a70a50880a30920a809008209a,
    0x0940870890900a3099097,
    0x08c0870a309c08f0a109509a098097082,
    0x09c0aa08e0970990910870a3,
    0x09409d0900a108c097,
    0x0a908f09809008709c0a1,
    0x1a80a808a08c0870000420000870900940a1099097,
    0x09909808e09a09509208c09c0a1,
    0x0900a60a10a809908c097,
    0x08e09f08909a098096,
    0x09409608a0910a209b,
    0x09c09708d099098096,
    0x0940870890900a3099097,
    0x09c09308e0a20a0097095082,
    0x08e08709a0a80920890a3,
    0x08b0860870a80000420000940a708f08909008e0a1,
    0x08d0900930a1098096,
    0x0870920a509b09609a,
    0x08709f09a0920a2097096086,
    0x18f08f18e08e1a10a118708719809819709700007d00009108e0880a20860930a009009b099096082,
    0x39d19d0ab28f08f00029d09d1ab38f18f00007d04100018f08f19209208719f09f19b09b19a09a00003d00009008e0930950a20a009d09b09c09a086] = some [] := by
  decide +kernel

-- p = 97, a1 = 4, a2 in [4, 15], 177 certified tuples
theorem c11 : mainCheck2 97 4 4 12
    [0x09b0940a408e0ad086099091,
    0x1960960890000560000870970850ae08c0940ab084091,
    0x18d18500008d08500004e03900018e08e18708718c08c18508508900007600009509408a0ab0a4086099091,
    0x0970ad08809e094091,
    0x0a409e08c099094091,
    0x1960960890000760000940a609d0a4086099091,
    0x1960960890000360000a50860950ab08b09409a091,
    0x0a509d08c099094091,
    0x0a509d08b09a094091,
    0x0a40990880a109d094,
    0x0a40ab08b09a0a1094,
    0x0a409e09d08b0990a1094,
    0x0a40980880a209e094,
    0x08e09808a09109f094,
    0x08b0850940af0a50840ab088091,
    0x0a60a50990ab091087,
    0x19f09f0890000560000a609708708509509e0940ac099088091,
    0x09e09908809109d095,
    0x09b08709e09109d095,
    0x09e09d08d099095091,
    0x0990a108709e09d095,
    0x0990a209e08709d095,
    0x0990a109e08709d094,
    0x09709d0a90ac091086,
    0x09809d0a90910ac087,
    0x0a009d0940ad0ac086,
    0x08f09d0940a40af087,
    0x0860920a30a108e098,
    0x0a008f09a093091086,
    0x0a008f08b098093091,
    0x1820820a600001e0000a108a09b0ae09108e0980a2086,
    0x09b0910a20a909808e0a1086,
    0x09c0a209f09e0a9088085,
    0x09d0ac09e09f0a9088085,
    0x09a0940910ae0870a1,
    0x19009009b00006b00009409109f0840ae09309808e085,
    0x09f08808f08e098094,
    0x09b0940ad0ac086091,
    0x08508e09b09e092095091,
    0x0900990a40820ab09208a091,
    0x0970a90910a00860960a1,
    0x0910a10a009e0a9087,
    0x09d0940a409009a086,
    0x09d09708e0ac0a209e092091086,
    0x08f09109009808a094,
    0x0910ac0870850980960a2,
    0x09809108609e0960a2,
    0x0990a109d08a09f095,
    0x08e09c0a909e09208709b090,
    0x0900b108509f0a10860a90840a2,
    0x0910a10950940ad09d093087,
    0x09109e09f0960a2087,
    0x0a90a309009708e09c0950ad094085,
    0x0aa0a608c0990a1094,
    0x0aa0a608c09a0a1094,
    0x0970920a609e09a09108c084094,
    0x0a90a60a809908a0a1,
    0x08e0980a10ad09f085,
    0x09909109608709f09d,
    0x08709508e098094092,
    0x08e09908a09109f094,
    0x08e0990ad08d084093094,
    0x0aa08c0940840a60af096089091,
    0x08909109d097095096,
    0x09809108709609f09e,
    0x08e09409e0a50af087095091,
    0x0a508909709b0880aa087094091,
    0x08e0970ac0a208709e,
    0x0a509a0ab08608909e091,
    0x0a50990aa087094091,
    0x0900ad0970890960ac091087094,
    0x09808f0970910ad087094,
    0x08e09708d0ac0990880a2094,
    0x0a609808d0aa08609b0a2094,
    0x0a608c0880990aa087094091,
    0x0890ac08e0870990a2095,
    0x08e0990a00ae087095,
    0x0a509e09b08e086097094089091,
    0x0a509f099094089092096,
    0x09908b0890a90840a50970a0096,
    0x0910890af0a500006100009f08e0980970a109609e094086,
    0x09e09a0920960ac086,
    0x09409b0a109f09d086,
    0x09f0a10950a50af086,
    0x08409509309409e09d,
    0x0910a509c09e09d086,
    0x09608a09f09e098091,
    0x09209509e08709f094,
    0x09a0940880ac09208509509d,
    0x0a70a108d09c09e09d,
    0x08e09709508a093096,
    0x09608808f098094093,
    0x08f098085092091094,
    0x08f099085092091094,
    0x08e098085092094091,
    0x08e0910a708c098093,
    0x0a909408609209309f,
    0x0a109f09a093092086,
    0x09e09f094086092093,
    0x0910920a8098093085,
    0x09509d093092086091,
    0x09509d093086091092,
    0x18f08f00006b00008e0970950910a7093098089085,
    0x08f09c0870a1095093,
    0x0910a009f088094093,
    0x09609408a09309f095,
    0x09209d0a209f08909e,
    0x0b109309d0ac08909f09e,
    0x0950930920a208909e,
    0x0950880930920a209e,
    0x09d09609509408a093,
    0x09209f09609509308909e,
    0x19809800005400009b0a90a30850a109e0ae09308a,
    0x08c09a0880aa095096092091,
    0x0940970920910aa08c083,
    0x09e08608b0a00b008e083091,
    0x0910960a10a008709e,
    0x0a109008c09a09e096,
    0x08b0a009b0a609c092089093,
    0x1980980000580000860a20940900af095091087,
    0x0a50990af0940a709d091087,
    0x08509009909209d091,
    0x09609308609209e0a109d,
    0x08509a0930950a2091,
    0x09108509009709209d,
    0x08609709209d09e094,
    0x0a408709409308d0a3090099,
    0x09209108c09d090099,
    0x0970870a109209e094,
    0x09a0970a409909d09609208808709e,
    0x09209108c09d090099,
    0x08c09a0930950a209e,
    0x08b0980930950a209e,
    0x08e098093087095094,
    0x1a50a508f0000370000a409909509608a09e09d,
    0x0870b00900940910860ac083,
    0x0ad08808508900000a00009009b0980870960ac086091,
    0x0aa0930870a209208e09009f09b097091086,
    0x0940900850970a909508a0ac087,
    0x0960a209b08709409f,
    0x0880a70a309308b0900820af0ab091086,
    0x09109308c0a309b09f,
    0x09308a0950ac0940a20a108609f,
    0x1960960890aa0860000060000a90840940a009309f,
    0x09008c09809b0860a909608909f,
    0x0920850aa08e08909009f098,
    0x08509d09f09e098091,
    0x0ad09e0850950a209f,
    0x19409419209219109118f08f18e08e18b08b0a500006f00008c0aa09b098090096089093,
    0x08808e0a10a309f098,
    0x1920920000770000980850820a4097095091093,
    0x18f08f00003700008e08209709e08c0a7098093091085,
    0x18f08f00003700009508209d0920a208509009809f,
    0x08e0a109008c098093,
    0x19209200003700008c0970910a409809508909f,
    0x19409419209219009018f08f18e08e1830830990000770000950910a7097098090085089093,
    0x08e0850a10a3098093,
    0x0940910ab09309f087,
    0x0970940ab09309f087,
    0x0820950920a009f09d,
    0x0820950920a009f09d,
    0x08d0a30ad09f08e09b08809d,
    0x0930ae0870920a0095,
    0x08e09a0870950920a0,
    0x08e08d0a409f09a095,
    0x0850b008e08209f094091,
    0x0950a909e0a208a09f,
    0x09209d09f0ad08609e,
    0x1b00b018a08a1850850a70000300000920b10a409309108709f094,
    0x09208e09c0870a209e09f,
    0x0970910aa085095092,
    0x08908f09c094093092,
    0x08b0990a0092096094,
    0x08f08d0920a3098094,
    0x09009209d08d099093,
    0x09809108609e0a2096,
    0x08e09909309208909d] = some [] := by
  decide +kernel

-- p = 97, a1 = 4, a2 in [16, 48], 47 certified tuples
theorem c12 : mainCheck2 97 4 16 33
    [0x0960930880a4091092095085098,
    0x08f0890a209d098093,
    0x08e08c09b09109209e,
    0x19909909000005b0000890a608e09609f098092091085,
    0x09a0aa08909e095092,
    0x0a408508908f09a093092,
    0x0ad09f0910a0095093085,
    0x09f0a10ad092085095093,
    0x09709d089096091092,
    0x09e0850a209f09c092,
    0x0990a208909609e092,
    0x0a009709009309a091088092,
    0x08909d0950940a4099,
    0x08e09e09b091096087,
    0x08709f09709209e093,
    0x09109409e0ac0880860a2,
    0x09008b097096093095,
    0x08f0870a008e099095,
    0x0960950940b00ae0880860a2,
    0x09e08f0ac09c0920a2087,
    0x0a808f0950b10a509c09d087,
    0x0970960910ac08d08209d,
    0x0900930870a1098094,
    0x08f09608909409d09a,
    0x0900a409f08d09a092,
    0x08209309d0a0094096,
    0x0930880a70a508e08a099095,
    0x08f0920a00a408d099,
    0x09109008e08d099093,
    0x0960a008d0820a909109208a09d,
    0x0a109b09d0930990860880a2094,
    0x08e08b0950940a4098,
    0x1980980000540000930af08f08609f0a10a2,
    0x18308308b0000300000b10a409e09309709009f095,
    0x09b0910860930920940a2,
    0x09309408b0b10a408409d,
    0x0910930940a009d087,
    0x0910aa0860930940a2,
    0x09d0850a309e0b1090082,
    0x0a40940a30a809d0850950900b1082,
    0x09e08509009f09a095,
    0x28208238b18b08900038218228b08b1890000650320001860860ad18b08b19809819609618508500005600008f08e0860a409d0900b10850ac082,
    0x19809818d08d1a30a31890891a10a118508500007600008d08708f09d0a40b109308e0a9082,
    0x0960a00870a808f08509d09a,
    0x09009f08d0a409a092,
    0x18c08c08b0000180000820960ae08d09a093091092,
    0x1980980000540000910af08f0860a109f0a2] = some [] := by
  decide +kernel

-- p = 97, a1 = 5, a2 in [5, 18], 191 certified tuples
theorem c13 : mainCheck2 97 5 5 14
    [0x09f0960ac0a1091099086,
    0x09c08f08808409f0a8086099091,
    0x09b09708408f0a8086099091,
    0x19c09c08900002c00008b0af0910860950ac08e097084,
    0x09709d0a8086099091,
    0x09709d0a808609a0a1,
    0x09d09b0920af0ad0a508e086,
    0x09b08f08708409f0a808609a091,
    0x09708f08408a0950ab08609a0a1,
    0x09f0950ab08609a0a1,
    0x0a109709c0a70ad084,
    0x0a00950a409708e086,
    0x09708708e09a0990a1,
    0x0a40a009a0920870af09708e086,
    0x09408409809a099091,
    0x0840a80a00af09f09209a086,
    0x0a009f0950a408e086,
    0x0990a209709608e086,
    0x09708f09808b094091,
    0x08f0980ad0a7091085,
    0x09f09c094099091085,
    0x0910a70a509708f085,
    0x09a0a30940990970900ad084,
    0x0a009708709f09508e,
    0x0940980a30ac0ad084,
    0x0a70af0a209a0a108e084,
    0x09e09908b09109d095,
    0x09b08809d099095091,
    0x09408609a0a109d096097,
    0x08e09008f09c095085,
    0x09f08d09c09609708e,
    0x09008f09e08d096097,
    0x08409e09d09a095091,
    0x09109809409008e0860a4,
    0x0a508709a09109d095,
    0x1aa0aa18b08b19809819009009300007700009a09409609109e08f08e0840870a4,
    0x09408e0a40880990a2,
    0x09008f08e0ac095084,
    0x09b09a0a609109d095084,
    0x09408e09b0840990a2,
    0x09e09d0a80a60a208709a0840910a4,
    0x08f0a30a20a109b08e095084,
    0x08f0a309b0940b009509a091084,
    0x09409708408f09b09a0a2,
    0x09a0940990900af084,
    0x08f08e09b09109009a084,
    0x0960910af0ad0ac086,
    0x08508e09b094097091,
    0x09a0a10a4094097086,
    0x0940a208e0a5097087,
    0x0830820a90a000000700009d0a509c09608409708e,
    0x09808b09609909108e,
    0x09d0840a509e09508e,
    0x08408f09d09609a091,
    0x08f09a0a109508e086,
    0x0a00950a408f08e086,
    0x09009d0950a408e087,
    0x09009d0950a408e087,
    0x08f089098097094091,
    0x09a08808f09809108e,
    0x0ae08b0880940900a508e,
    0x08e08f08409d09f094,
    0x09209f09409009809108f08e,
    0x08809108f09e097094,
    0x08808f09809409108e,
    0x08909508f098097091,
    0x0910980a20a508f08609408e,
    0x18208208c08900005400008b0ae08f0880a20a50a4,
    0x09f08c09e09509708f,
    0x0a508609e09509708f,
    0x09f0950a408f08608e,
    0x0950a30ae0a408f087,
    0x09009f09509a08e0a1084,
    0x09009f08d0950a408f,
    0x0940af09509f08e08608f,
    0x0950a408608e09a0a2,
    0x09f09b09509008e0ac08f087,
    0x0a409f0a609708608e,
    0x0950a30ac08708608f08e,
    0x09709f0950a408608e,
    0x09e09f0950a4097087,
    0x09409a09709008f085,
    0x0940a509909008f084,
    0x0a00ae09f0a409308e085,
    0x09209909109708f085,
    0x09909109708a09508f,
    0x09909109709508f084,
    0x0a108a09f09309a08f,
    0x09709e0af09309a084,
    0x0980a309008f09508e0a1084,
    0x09f08f0860a0093099,
    0x0890900a30a109609108f,
    0x0860a50a309709108f,
    0x09709308609a09108f,
    0x09209909109708808e,
    0x09709909809408808e,
    0x09709908808e098094,
    0x0a10a509509b098085,
    0x09309808509709108e,
    0x09a0980a80a209c092084,
    0x0980a009209e09309108409a,
    0x0920900870910a209a,
    0x09909109009708508f,
    0x09808509108f09b0a2,
    0x09e08e0ae08408909508f,
    0x0990840a309109b090,
    0x09008a0920a309908f091,
    0x09a0850a309b090091,
    0x0a90990960a30840a1090,
    0x09b08a09d09309a090,
    0x09c0950a2099084090,
    0x08e09b0ae0970a3085,
    0x0930990a109008508f,
    0x09609708509108f09b,
    0x0a40a108508f097090,
    0x08e0a50a4097088099,
    0x18d08d00005000008f0840830a709009709609e086,
    0x09408408309008e0a4099,
    0x1a90000a900005c02200018b08b19109118d08d1850851a60a600007b00009a0950a009109008f0840870a4,
    0x28708718500038718708500007c0420001a70a719109119009018e08e09319d09d00003b00009a08e0a109e09b091099090087084,
    0x0960970a4099091087,
    0x08e09b09008709109a,
    0x0910930840a309b097,
    0x0970a00a80990a4087,
    0x09309a09b08f0900870a4,
    0x09d09909109708408709f094,
    0x0a009f09609109a09808f084,
    0x0900980ab08b08f0a0093084,
    0x0a009b099093088097,
    0x0960a509109b0ad086,
    0x09608708609109b0900ac082,
    0x0ac09108e08a0870a109d0940a40990860ad083,
    0x0970a00920ab091087,
    0x09a0920a3098091086,
    0x08e08709b0900910a5,
    0x0a008a0920a3098091,
    0x08609609909709108e,
    0x08e09308f0ac099086,
    0x09c09909708b09208e,
    0x08a0a00980a409208e,
    0x09b08f09d0a00950a4,
    0x08209808e0a50990a1,
    0x09108509b09309009a,
    0x0930a50a30ae091086,
    0x0920a30980a10a5087,
    0x0950ab0a109a08e086,
    0x09308e09b084097099,
    0x09b09d0a008c094090,
    0x08f0a509a08a09208e,
    0x0990920850a4097091,
    0x09708d0900ac0830a409b,
    0x0a208908609f0920a4091,
    0x09208508e090097091,
    0x0850a10a909d082097090,
    0x09e09d0a90a2090087,
    0x09c09f09e0a9097087,
    0x09008709109a0a409b,
    0x0af0a508f0860a90840a209b,
    0x18a08a0000600000a608209d0a20a409a09b091090,
    0x09e0af08d0940a209b,
    0x0920860a10a4097090,
    0x08609b09208f0a2097,
    0x08c09009309709e08209808e,
    0x0970a60a309f08209108e,
    0x1a20a200006700008e08a0a609109b09d082099,
    0x09f09709209909808e,
    0x09309808509709108e,
    0x08409909208e0a1098,
    0x0900a60a209f0820a408e,
    0x18e08e00007900009609b09a09009f09209108f087084,
    0x09c0b10950860a709e08208f,
    0x09c0aa09f09208f08608e,
    0x08d0820b00a8099091085090,
    0x08409809f094099091,
    0x08209808e0910a5090,
    0x08b09308e0900a5091,
    0x08b0940990910a5090,
    0x0a109a08e085097095098,
    0x0990930910900850a5,
    0x0a409c09408909609209109a09d082,
    0x08f0900a009d08b094,
    0x09008808f09809908e,
    0x09308e09c0af0970a60a3085,
    0x09b0910ae0920880a3,
    0x08f09309a0850a30a1,
    0x09208408f09109a098,
    0x09f0840970920a3098,
    0x08409109a09d092090,
    0x08e09209b08409109a,
    0x08e08409c09209b09a,
    0x0910820ab0980a408609a090] = some [] := by
  decide +kernel

-- p = 97, a1 = 5, a2 in [19, 48], 21 certified tuples
theorem c14 : mainCheck2 97 5 19 30
    [0x0970920990ab0870a4,
    0x0970920a30ab0a4087,
    0x0910880a109709908e,
    0x08f09809609108709a,
    0x09908a09309b0a20a4,
    0x08809a0920a40a308e,
    0x08c08209609009d09309b0a2,
    0x08909208f0a209a08e,
    0x09108909209809a09508f09008e097084,
    0x08908809509009708e0ae08f084,
    0x09108c09008e098094,
    0x08e09209009b09109a084,
    0x09c08609809609109f08208f,
    0x0a408d0860a10a50ac08209a,
    0x0a409c0980960870860910ac08209a,
    0x08609c09f0960a10a5,
    0x0990ae0980ab0a2091086,
    0x0a509a0a40a2097091084,
    0x0a009b093097099086,
    0x08a09309908e098090,
    0x08f09d09409e08e092090] = some [] := by
  decide +kernel

-- p = 97, a1 = 6, a2 in [6, 13], 310 certified tuples
theorem c15 : mainCheck2 97 6 6 8
    [0x19009000003f00009808e0890a609f09608f0840ae083,
    0x09308f0850a509408e0ae083,
    0x19209200001f00009408f0840ac0860960910af09f099083,
    0x09809109708509508f,
    0x0960850940990a308f,
    0x09909109708409508f,
    0x09809109608409508f,
    0x0840940990a309608f,
    0x19009000005f00009008508e0a308f09f09409a083,
    0x0970940990890a308f,
    0x19209200001f00008f08408e09e09c0a309f09409a083,
    0x19009000005f00008e09f09d08f0a3099094085,
    0x09c09708f0860a809908a091,
    0x0960ac0860a809908a091,
    0x09509b0ae0860af09a08b0a1,
    0x0a109709609509c084,
    0x0910af08609909609d0ad083,
    0x0890920a409609509d,
    0x0890870a30ad09908309c09608f,
    0x09709608a09109509d,
    0x09109609009a09f09c095,
    0x09708b09109509609d,
    0x0a408409709609509d,
    0x09708a09109509609d,
    0x0960a909009c0a409208609509d09a083,
    0x09708a09109509609d,
    0x0970960a90a808a091,
    0x0950a90a809908a0a1,
    0x0a40a209509c09708f085,
    0x09709609509d08a091,
    0x1850850000160000860970ac09609d0a109508e085,
    0x09c0a30840940900860ae0ad09a083,
    0x0970a80890a309608f,
    0x0940840880990a309609c,
    0x09708a0940990a309c,
    0x0970a808d08c0870920a608508f,
    0x0910950ad08608d09608f,
    0x09409a0890a309609d,
    0x09f0900a309c0910a109a094084,
    0x0940880ac09608b09b0a609308d,
    0x08f09109409f0a608d086,
    0x08d0860a60a109709608409508f,
    0x0a409709608409509c,
    0x0a309e0a209709009908d0ad094084,
    0x09a09109509408508f09d09609c0a6083,
    0x0860840940990a309609c,
    0x09508e08609108d08f08508c09f0940a6083,
    0x0970a30830910890af0860a608509d,
    0x09f0860a40a309509c,
    0x0a409709608409509c,
    0x0860970ad09a0a309608409509c,
    0x09508608909f09a0a309c,
    0x09509c09409908a091,
    0x0940a90980a708408b091,
    0x0860a50ae09608409508f,
    0x18f08f0ad0960000710000a109408f0950a609c0a7091084,
    0x09f0a409c0a70a309d085084,
    0x09109509d0ad08608c09f,
    0x0ac0840a009309409809108c09f,
    0x0af0ad09508409408e,
    0x0a809e09a0af08e09708c0a1,
    0x0870a809408e09a0a609908a092,
    0x08b09a09808d08a0a8099091,
    0x0980a309708709508e,
    0x09a0950900970ab0940920a6084,
    0x08a0960a609708e09809308c,
    0x0970870980a309508e,
    0x0a40a709a0a20980950a108e084,
    0x0a408709d09a099091,
    0x0a408709d09a099091,
    0x09b09a0990a1084094,
    0x08208e0860990930ac08f0af09708c,
    0x0a40990aa0910940ad086,
    0x0960a90940a608a091,
    0x09a09509208e09409f086,
    0x08e09308b09509c0ad09a092086,
    0x09a08e0870980a80910a109909209f08c,
    0x0a608a08709d09a099092,
    0x0a608908709d09a099092,
    0x08309a09309409609c08c09f,
    0x0840990a309509c09f,
    0x0aa0820a309000000700009a09209909308409508e08c09f,
    0x09f08c0880af09709309a09209908309d,
    0x09509209609d0a009a086,
    0x0950a90a808a0990a1,
    0x08e08409409809a091,
    0x1950950000370000870820a70af0a309909208e09f09108a,
    0x1a00a000007700009209809a0910a408e09f085,
    0x1a00a000007700009409308f0920ab0a409809109f085,
    0x1a50a50000370000940920b00820a609109a08e087,
    0x0af09408a09f09c0990910a408e,
    0x0980a408709d09a091,
    0x0970960ab09908a091,
    0x0870910af0990920a408e086,
    0x08e09a0a808a0990a1,
    0x09309408c0970af08e086,
    0x0a009409209b09508a09f0930af09708e086,
    0x0980950a909908a0a1,
    0x0840980920990870910af09d086,
    0x08e09a0a808a0990a1,
    0x0a409909108a0820ac09209f08f08e0af097085,
    0x0940970a909a08a092,
    0x0980a408709d09a092,
    0x09b0a80a609908a092,
    0x09a0930a808b0a009d0ae09408f087,
    0x0a008e09a0870820940a609208a,
    0x09808708a0a408e09a092,
    0x0a009b09a09309508509208f08e0870940a6086,
    0x0950a90a809908a092,
    0x09008f0a809309709d09508e086,
    0x09709608a09a0a108e,
    0x09c09a098094092086,
    0x0950ad09609f08f086,
    0x0a409409509c09a092086,
    0x0a109609f0ad08f086,
    0x0960a608508709c099092,
    0x0970a70910af0a608508708f,
    0x0940990b008f08909c0a6093086,
    0x0990a608d08c09c09a092,
    0x09a08309309909409209c08c09f,
    0x08e09909f08609a092,
    0x0950a609c08609a092,
    0x0940860990ad09308c09f,
    0x09208509709f09509c,
    0x08e09909f09a092086,
    0x0950a609c09a092086,
    0x09308c09609f0870ad08608f,
    0x0a609e09a0b00a708f086,
    0x0930860a709408509508f,
    0x09c0940a409a09b092085,
    0x1a90a900006000009b09509409a0930850980920ad08d,
    0x0980a309709508709c,
    0x09709809308409509c,
    0x09808d0a409509409e08f093086,
    0x0950940a40a109c085,
    0x09a0940990a6092085,
    0x08309a0930940a408e08509f,
    0x09209708709f09508e,
    0x1830830a808800002c0000970890870ad08409609f08e,
    0x0a808f08e08709108c0940a7085,
    0x0980a309708709508e,
    0x0970a109f08409408f,
    0x19f09f19409418f08f18e08e08700007d00008f09809d0a70950a60a0084,
    0x0930950860940a408e,
    0x0990a00a608409408e,
    0x18f08f0a20000670000930b109609a09409c0980a0086,
    0x09b08e09a0a808d094092,
    0x09a0940990a6092084,
    0x09608f09e0870930ad08609f,
    0x0990930ad0ae08a08309f,
    0x09608409f0ad0980880a108e,
    0x08c0ad09708409609f08f,
    0x09809508d09409208e,
    0x0910960ad08709f08e,
    0x09708a0a009509408e,
    0x09a0940990a6085084092,
    0x0a409a0920930950a709f08e086,
    0x09a0a208609709e09f,
    0x0a80a109508409408e,
    0x0a109f0890830ad09408408f,
    0x0a50af09a0840850b108609c,
    0x0a50ad08c08d09a0a109c,
    0x1940940ad00007900009708f09a0a60910a509f09e092084,
    0x0ad09a0b009e0950a709f08e086,
    0x0ac0aa0990a3095084,
    0x09c0980910970af089083,
    0x09809708409c0a109609b083,
    0x08e09708509b090095,
    0x08f09c09a090095084,
    0x08a0a509b0a1097096,
    0x1820820b009200004700009f0910a10ac08609009a083096,
    0x1a50a509200006700008608209a0940a10a709108a096,
    0x09909b08a0a109d097,
    0x0a50860af09408d09d097,
    0x0950a20970ad09b09009d084,
    0x09709108408f09d096,
    0x08e0a50a308f08509e,
    0x09f0910ac0970a508e0a408409e,
    0x08f089098091097094,
    0x09709308e0af09e085,
    0x0a90a50a309408f085,
    0x08f09809108709609f,
    0x09508f09d087096094,
    0x09508609e09d096094,
    0x18f08f00003d0000af0880aa0910950a4097084,
    0x0900940970af09c084,
    0x0990a808d08c0a609c088091,
    0x0920a108808e0a40ac08f084095,
    0x09008f08509e09709c,
    0x09a0990880a609108709e,
    0x0900940970a608d08c09c,
    0x09008e0ac0a6095084,
    0x09609709b0910a6084,
    0x0a008e0ae0a60990a2095084,
    0x19309300005b00009e09008909c0ab09408e09108d0a6084,
    0x09008e0ac0a6095084,
    0x09009e09608d08e09c,
    0x0ad0840a90a60960a509b0890b0083,
    0x08508e09b094097091,
    0x09a0a10a4086094097,
    0x09408a08409208e0a5097,
    0x09609e0990a4088094097091,
    0x0ab09808e08709d0a5092,
    0x09c0b008e09b08d091097,
    0x0980840880a109d08e0a5,
    0x08e0a508d09c097092,
    0x08a09c09709208e0a5,
    0x08f08d09408709e08e0a5092,
    0x09d09b09208f09c09e087,
    0x08f089098097094091,
    0x09e09109709809208e094086,
    0x08508e09809009e097,
    0x09809009e09608d097,
    0x0990920900a508f08408709508e,
    0x09909e08c098097092,
    0x09009509c0a509809108d084,
    0x09709208f09809109608709f084,
    0x08f09e08c097098091,
    0x0990970980a1086094,
    0x09408409b09209c097,
    0x08f09a0a109e08c097,
    0x09108f09e09608d097,
    0x09408e08409b09209c,
    0x0910970960a608e0a5092084,
    0x09609809009508e084,
    0x09208c0960a608f0ae09508408e,
    0x08f0b00a909208e09c084,
    0x09609809009e097084,
    0x09708e09009e0af09c084,
    0x08f0850950940b00a509608e084,
    0x19d09d00002a0000a909108a08709d08b09409f0ac083,
    0x09e0a309d09a0840900af087,
    0x09609408f09d0870950a4,
    0x09a09108c09e095094,
    0x09a0a108409d09e094,
    0x09009708f09c084094,
    0x0950aa08409409d0880a708b091,
    0x08509209609b0a60a308d09509d,
    0x0a80ac08709a09109d,
    0x08809609b0990a209d,
    0x0900a608c0960a409d,
    0x0a009c0a709409e084095,
    0x09b0900a70a6095084,
    0x08d08508f0a209b09009e095,
    0x08e0a409909d09009e095,
    0x09709c0940a7095084,
    0x09c09409a0a2095084,
    0x08f09508609408e0a4,
    0x0990850a40940900a709509d08d,
    0x0a409a0900a608c08709e,
    0x09708f08e08509c095,
    0x09109e08f0ad08708d095094,
    0x09109509409d09e084,
    0x0970a708b0a40890b008609408f0ac083,
    0x0990a00840a409409f,
    0x09209c0a40940840ac08709f,
    0x0a908e0a20af087094097,
    0x0b00a40af08408709c09f,
    0x18608600005600008a0aa0950870980a00a4,
    0x08409c09709009f094,
    0x09c09709008709f094,
    0x0910a50890860a40940ad082,
    0x0970a80920960ac086,
    0x0980a80920960ac086,
    0x1970970000560000a509109f08b0940ad0860960ac082,
    0x0a90a50920940ad0960ac086,
    0x09708c0a808d08909208609d0ac083,
    0x0a80a40870a908c08909208609d0ac083,
    0x0a40960a509b0b00ad086,
    0x09f08609a099092096,
    0x09f09a0990a0096086,
    0x0920a50850a4094097,
    0x0a109408a0a709a0820a4,
    0x09a0a108e095094097086,
    0x09a0930920a4086094097,
    0x09209809708e09409008a0830a5,
    0x09a09709409808b0920a4,
    0x09a0a10940ae08a0820a4,
    0x09208e0af0ac0a509e0a408a082,
    0x0900a70940a008a09a082096,
    0x09a0a00940a708a0820a4,
    0x09209a09409308d09e097086096,
    0x0920960a509409f086,
    0x09208408e0a509409f,
    0x09a0a008e09509e094097086,
    0x09208e0960ac08a0830a509f,
    0x09208408e0940a509f,
    0x09908b09309e09608e,
    0x0990a30a609408f09608609d,
    0x0a70840880a109d08e0a5,
    0x09208e0a508509c097,
    0x09208509708e0a50a4,
    0x08409a09808709c09d0950970a1,
    0x0a209009a0a000000b00009609d0950920a608a0820a4,
    0x09908e09a08a0920a4,
    0x09208e09608f09d0870950a4,
    0x0940880a70820af09d0a508e086,
    0x09d0a408e09a08a092,
    0x09208e09608f09d0870950a4,
    0x09708a0950a108e0a5099082,
    0x09608d08e0850950a3094097,
    0x0a20940950a408f08e096087,
    0x08209509c09409708e,
    0x09408f0a40930970af095086,
    0x0a409b093097095086,
    0x0930970950a4096086,
    0x0a009509a0900980820a408e,
    0x08509a0a309409708e,
    0x0a50940b10950870a408e0ad083,
    0x09a0a208d09c08f08e] = some [] := by
  decide +kernel

-- p = 97, a1 = 6, a2 in [14, 48], 108 certified tuples
theorem c16 : mainCheck2 97 6 14 35
    [0x08f089098097091094,
    0x0a708908609009709409609f0ad082,
    0x08a09f098097091094,
    0x0830980890910940ad08f086,
    0x0a909808609409a09208f,
    0x0900a70ac08908209f096,
    0x09808a0a009e096094,
    0x09809a0920840a4094,
    0x0840990910af09e08709d,
    0x09808509708e094091,
    0x0a508b0860940a708209708f,
    0x08609e09a09709208f,
    0x0a908909409209809609109f,
    0x0970ad08b0920a4094,
    0x0a809a0a108508e094,
    0x09908b0930a508e09f,
    0x0920990840900ac0850a409f,
    0x19409400007900009108f0a509e0ac097095086,
    0x09809a0920840a4094,
    0x0990870940840a409709009f,
    0x09a09008b09208e09f09709d094,
    0x0920840a208e09b08309709f,
    0x08e0a508909009f094,
    0x09c09e0a609b09009d084,
    0x2b00b00820840850003b01b018218418500006e03000019d09d1ab0ab0920910900000430000830840990a00a409e09f,
    0x09309609e09709f087,
    0x09209608709f09e097,
    0x0870940a509709009f,
    0x09509c08d0960ac08208f,
    0x09008e0950a509f09c08c08f,
    0x09009c0840a509408f,
    0x08f09609209a08d0a309d,
    0x08e09a08909209609d,
    0x09008a09c0af09e09b082096,
    0x0940ad0ac08908209f096,
    0x09009c09708f08408e,
    0x0a609508c09709408f,
    0x0a10a50a708908209508e,
    0x09f08c0b00a409809209e085,
    0x09409808909109609f,
    0x0a408909609f098091,
    0x09b09e09808b097092,
    0x09f09809509b09e091,
    0x08509509e0930a509c,
    0x08208e0950ae08f087094,
    0x09e0970a80b008509c,
    0x0a80a509a0940910ae0a6085,
    0x1870870000560000a80a308509209509d09b0910ae09e08d,
    0x08f09609209a08d0a309d,
    0x09a0a00980920ae09e09609508d,
    0x08f0ac09a09208509509d,
    0x1b10b100005000009a0920950ae09609408d09d,
    0x0a00a40ad08708f08409c09509d,
    0x18708700006e00008f08809f0ac09a0850920a309d,
    0x0920940960a4097085095098093,
    0x08808f09908e09c092,
    0x09509409208e08409c,
    0x08209e08f08e097095,
    0x09208508f08e09c095,
    0x0970890960a109409d09a082,
    0x0910970940a40a6087,
    0x09e09a09709208f087,
    0x0a908f09809508709c0a1,
    0x19109100007300009e09d09809408f09508c097,
    0x09d09f0a608c09e097,
    0x09409a09709208708f,
    0x0930a609609e08f087,
    0x09009e08509c08f097,
    0x0a408a09309609e097,
    0x09509e08809c09208f,
    0x0900a409d0870ac09608f084,
    0x19f09f0000790000980910960860840a509309b08e095082,
    0x08709109709608f08e,
    0x1850850af00003d0000950b008708f0a50960860ac084,
    0x08f09c08e097095084,
    0x08509509909709208e,
    0x0a809a08e08209f0960860b00af0950a5087,
    0x19f09f19409418f08f18e08e08500007d0000950a20a409b0ad0960a0084,
    0x09808e097093095084,
    0x19409400003d0000910a50970a4096093095086,
    0x09008f09c0a7095086,
    0x19409400007d00009108f0a509e0a4097095084,
    0x09808e09b093095084,
    0x19f09f00003d0000900870a00a509e0a409b093095084,
    0x08f09d0860a4094096,
    0x08f09509c09a0a2086,
    0x0990870b109b08209608f,
    0x09d08e0950a40ae086,
    0x09008a0840970960a7094095086,
    0x095094096093097086,
    0x08509a09009c09608e,
    0x0a70900890a009509608d09e0ad084,
    0x0900850940870950a708209608f,
    0x09d08e09509408d0a40ae086,
    0x08e0a609709608b0a2094,
    0x1a80000a800004b02800018e08e18f08f18d08d18308318b08b00006e0000a408d09509c08908e0af082097,
    0x0a90a80b10ae09d09408c,
    0x0960930a5095094087,
    0x28208208900038218218900006703400018f08f1850851830831a60a619809800005600008608d0970a409e09c0ac082,
    0x1a30a319809818e08e19509518c08c18508508400007600008d0a408b08f0960ae082097,
    0x18f08f0000790000960870a609c0a40940b10860ae082,
    0x08e0880930a5095094,
    0x0a80a508909309408e0af09e086,
    0x0a709508409208709f09e0ad083,
    0x0a609f0980870970a50960a4092091,
    0x09f09a0a708e08f0b1084,
    0x0aa0a508b0af09309408e09c086,
    0x0a50830ae0860af08b0a109c09508e] = some [] := by
  decide +kernel

-- p = 97, a1 = 7, a2 in [7, 22], 219 certified tuples
theorem c17 : mainCheck2 97 7 7 16
    [0x0950980aa09108509f09608e083,
    0x19b09b00002c00009f08c0880a509c0a10ae083,
    0x08f0940980af0ae084,
    0x0980ae09d0890900a70830a1,
    0x0a309109908f0a70a1084,
    0x09909109708409508f,
    0x1ae0ae00001600009a08c0860830820ae0980990a009d0a308f,
    0x09308609f09909608f,
    0x08f09f085094093099,
    0x0a00980af0ae09508f084,
    0x0a20a90af0ae09508f08a,
    0x0980900ad0830850a808b091,
    0x09508f0860a0093099,
    0x09f0920940a608508a091,
    0x0a508708d0a309509d091,
    0x08d0830930b00840a10a308f,
    0x0a90a00910990970840900a1,
    0x09b0990960930890a10a709108f083,
    0x09909209808f0ad08b0a1,
    0x0970a009009a0ad0a1083,
    0x09409d0900aa09c0a309a093083,
    0x09208f0980910a7096090083,
    0x0950830b009308d0a309d,
    0x0900830920a0093099,
    0x18a08a08800001e00009708309608d08f0910860a8084,
    0x0970910840a10a309d,
    0x0950ad0860910a109a09208d08f,
    0x09809109d08f0960a108b,
    0x09108d0860950ad08b0a109608f,
    0x09709109209a0840a109608f,
    0x09709009c09109a0920a1084,
    0x0970910840a109608f,
    0x0980840910a10a309d,
    0x19918500009908500002c01700019309318508518408418308308800003e0000ad0850a50a109909209608f,
    0x09109409309208609a,
    0x09608f09009309808b0a1,
    0x08f09408309309209a,
    0x0a109f09309208609a,
    0x0900920860a0093099,
    0x09408208f0930a609d0a3083,
    0x09208f0860a0093099,
    0x1900900000570000ad09508b0980a109308f09109b096083,
    0x09208f0860a0093099,
    0x0a60920840820860980a109d09609b099093,
    0x0910a109709608409508f,
    0x0920a10860a50a209309a09d,
    0x0b108e0ac08200000700009709e0910980a1096090083,
    0x09208f09f0a00a6083,
    0x0990a308f09c08608c0a009a0af083,
    0x0930a409208e0ad091085,
    0x38a18a08709309900028a08a18719319900006f06c00018f08f1840840820880860000060000860a50a708509509108f,
    0x0960930a80a70910920900a6085083,
    0x0940860a50950850900a7084,
    0x09509a0930a508909108f,
    0x0a508708d0a80960840a209d,
    0x1a80a80820880860000060000860a50a309709d091,
    0x0a10880870af0a508509508f,
    0x08f0b109308d0a908309209a091,
    0x0a508608d0a809608409508f,
    0x0870a70840a50a30910a209d,
    0x0900910a80940a6085083,
    0x09209d0900a40940a1083,
    0x09209109709308808e,
    0x08a0ad0a708500000a00009108f09e09809409909609308e,
    0x0910a009f083094093,
    0x0920940930a70860a1,
    0x0940900850ad0830a308e093,
    0x19209209600006700009108e0a908209709d08f095084093,
    0x0980900ad0a30aa09408608c093,
    0x0a30900ad09508408e09f,
    0x0950a309d0ad08608c09f,
    0x09508f0a309408e084093,
    0x09209109709508808f,
    0x0a40880850950900a1093,
    0x08e0a709808a09709e093094083,
    0x0820b109009700000700009508509a08f0aa0a4094083,
    0x0a109508409309408e,
    0x0a009808409508e093,
    0x09b0820aa0a408509608f09309f,
    0x0960a509509b092083,
    0x09509c084092091093,
    0x09509b091093084092,
    0x09109908709509c098,
    0x09609809708709508e,
    0x09509d0910af083084094,
    0x09209109509d099083,
    0x0980930920b009e08b0a1,
    0x08e09909f08c09a093,
    0x09209009a0830940a1,
    0x09309a0a608508a094091,
    0x08e0a709a098085093,
    0x08e0930990940840a1,
    0x0940a509109b0a30900850a6083,
    0x09a0a00920990a608b084,
    0x0910930840a309b09f,
    0x09609c0920a809f09808c,
    0x19009009d09b00005300009b09508f0840a809708e086099,
    0x09509609d09a0830a0,
    0x0a309708709009f094,
    0x09309608609a09f08f,
    0x0990a308c0a009f08f,
    0x09809f08e0860970930950ab09908c,
    0x09709309509809209f08f,
    0x19a09a00003d00009f08309409309509208c09c,
    0x09209c0a3084090098093,
    0x0990a009f08409408f,
    0x09e0a80a1093084094,
    0x0910940a008f093084,
    0x09509908f094093083,
    0x09209109509d099086,
    0x0a309309c0920a00ad0a1086,
    0x09609c09308c0980a1,
    0x0a408a0ab09d0990950820a1,
    0x09d0930990a609a0a0086,
    0x0950930a90ae08a0860920a0,
    0x09209609009f0ad083,
    0x19909900001d0000a409509408f0880a209909b0980830ad082,
    0x0a60a809109f093090098094083,
    0x0a108f08808a09808608d0af08209f0ad083,
    0x1a10a100003d0000950b109409208909009f,
    0x09208c0a00990ac0a3082,
    0x18d08d0000560000ad0870910a808f09909f086,
    0x09e0930960a80ad0900a6083,
    0x08e0a809f098091083,
    0x0ad0950920aa0a6086091,
    0x09a09108309409509208e,
    0x0920840a309709009f,
    0x0950a508909009f094,
    0x0910a809a0ad092083,
    0x09308f09209108b094,
    0x0940a3083096090093,
    0x09108b0ad094083090093,
    0x09609d09a0ad092083,
    0x08909d08609a0ad095082092,
    0x0910a10a309d099093086,
    0x0910a30a109d09f086,
    0x08309709209109408f,
    0x09308f09109808b0a1,
    0x09c09a09108b098094,
    0x09309109808b0a108f,
    0x18e08e09e09600003300008f08308e09809d0a10a3082093,
    0x09209b09109509d099086,
    0x0950920b009d093086,
    0x0a409c0920ad09308b0980a1,
    0x0980910900a10ad09f086,
    0x0970930900990ad0830850a1,
    0x0980a109d09f0ad086,
    0x0970a1083096090093,
    0x08909709c0930980a1,
    0x0920850910ad09408c08f,
    0x0a109608b0880840af08609a0ad09209c099083,
    0x0820880a108b09208f0ad093083,
    0x08609709c0930980a1,
    0x0950850840880b009309209c09a086,
    0x18608600005600008f0950830880930920ad08e08b,
    0x09609c09a09309508f092083,
    0x0a30ad0860890a209c09f,
    0x0a40950ad096092094083090093,
    0x0a10ad0aa09f092086,
    0x0950840880930b009208608f,
    0x090098094093092083,
    0x09c09008f0a309208d0a80850a0,
    0x09409009209908e08908209f093,
    0x09408c09608f0990a0,
    0x08f09908c0a009a092,
    0x09c09109a084094092,
    0x0960aa0890820a109a09f,
    0x0860920a308f0990a0,
    0x09b08e09e09000000b0000960900920930a808609a,
    0x08209309a091094092,
    0x09508d09909309208f,
    0x0890a30a10a009d09a,
    0x0a30a408308b08e0850a7082093,
    0x0960a509509b098085,
    0x08e08b0850a7094083098093,
    0x0940970900930ad088082,
    0x0920a80a7088090093,
    0x09008f0830a6095082092091,
    0x0960900940ad08b083093,
    0x0940890a209d098093,
    0x09c09009f0a809a0a7085092,
    0x09508e0840a1093092,
    0x0b10870a309009a09509209e093084,
    0x0a10900930880a709508f091086,
    0x0900940a60880860a409108f092,
    0x0880a20a70a508509108f,
    0x0980a409009308808f0910a7085,
    0x09308609809509208f,
    0x09509c099083094092,
    0x09509c0a6092086091,
    0x0940b009209109508808f,
    0x09309409709208808f,
    0x0970960a608c0900920940a109f084,
    0x0a109f0850970aa095082,
    0x0940830960930aa097082,
    0x0970aa09f091092083,
    0x0860a109309709208e,
    0x09b083090092095082098093,
    0x0910920a808509a093,
    0x09208908f0a10a009a,
    0x08f0a10930920ad083,
    0x0960a60970a308e085,
    0x0930850a209209508e,
    0x09c0ac09709a09f08d09909409209109308a,
    0x0a00960910920840a308e09a,
    0x09308e09a09409209908708209f,
    0x0950940820ae08708e09f09a,
    0x09709309b0830b10a309209008509f,
    0x0910a309209008409509808e093,
    0x09108d09209508e093,
    0x08709b09109309609d09909f,
    0x1a10a109000003700009c0990a209308e092095082098,
    0x09f08609c08e0970a60950820a0,
    0x09f09609509c09a098,
    0x0950a20ac098092084,
    0x0860950990a009d091,
    0x0940920a208809709d,
    0x08f0a008d09109f092,
    0x09508d09909309208f] = some [] := by
  decide +kernel

-- p = 97, a1 = 7, a2 in [23, 48], 5 certified tuples
theorem c18 : mainCheck2 97 7 23 26
    [0x09d0930990a609a0a0086,
    0x08f0930ad09a0a0084,
    0x083093099094090092,
    0x09409609509c09a098,
    0x09109a094098092084] = some [] := by
  decide +kernel

-- p = 97, a1 in [8, 8], 107 certified tuples
theorem c19 : mainCheck 97 8 1
    [0x09708f09309a095084,
    0x09208e09008409509c097,
    0x1aa0aa08600001c0000900890950840850a809e09108f097,
    0x09108f090097085095,
    0x09008f0890a7091084096,
    0x08e09008f0a8089083096,
    0x09108f0900a8089083096,
    0x0830a708f091089090095096,
    0x08f09b0a30a1085095,
    0x0850830a109d0a009f08a08e095,
    0x0930900870a0099095,
    0x09409909309f08a08e095,
    0x0a50870900970a90a30910a208a,
    0x0900880940930a50a2,
    0x0900870a40a7093098089096,
    0x0910970a908f0a209d085,
    0x09008909c09b0a208f,
    0x1a80a81920921930931820821a00a019109100006f00009809208f0900960ac0a609408e085083,
    0x09a09408a0930b1090089096,
    0x1a00a000001f00009c08e09509a09e09609d08a,
    0x0970950aa08f0a50830840a3,
    0x0840a909f09e0a009d09408309a,
    0x0a30830900a609408d091,
    0x08e0930910b008308509509b,
    0x0a309a0900890a8096083,
    0x18b08b00006e0000a708209c0af0900a1083097,
    0x0830910900960a209708b09b,
    0x09e0a309909008b0a109d,
    0x08d0950a30a108f09c,
    0x08e09c0990a709e091090084,
    0x0910940900ac0b0083,
    0x0a90920a40950840a109c090,
    0x0a309d0930980960a209708b,
    0x08709009909609c09f08e09d,
    0x08709309a08f09d096,
    0x08f0910a908a0a109d,
    0x09308f0860a0099096,
    0x0830a00a509d095090,
    0x0910930b008b095090,
    0x08309108e0a309d097,
    0x0960830910a309d090,
    0x09109309908b095090,
    0x0900910ab08e08b095,
    0x18b08b00006a0000a409008308b0950960a808209d,
    0x0b008409309a09d0a109709008f089,
    0x0900930980a108f09d089,
    0x0a109008f0a00890960a5,
    0x0a90a109909109f0950970a5087,
    0x0900a10a209708b096,
    0x18508500002e00009d0970950900af08b0a40a2,
    0x08e0970ad08a0900a108909d09b,
    0x08709309a08f09d096,
    0x19a00009a00005b00e0001930931850851840841820821880880000580000ae0a509209c09508b08f09d0a3,
    0x09d0930b008b0a10a3,
    0x0820a109c09608f09d,
    0x08209509c08f09d096,
    0x08f0840900930980a1,
    0x08809309a08f09d096,
    0x09209808b0a108f09d0a3,
    0x09108409509c08f09d,
    0x08f0a50920980a308b0a1,
    0x08409409a09608f09d,
    0x0a409008f0960a808608209d,
    0x08b08f09d09b099096,
    0x08f09f0a60a908909d,
    0x0a70a40850830a108208f09d090,
    0x0a40a108f09d090083,
    0x09b0920940a4091085,
    0x0a909b08309a08b0980850ad093082091,
    0x0920940930a40a7085,
    0x1860860b10a000001f0000950ab09008e085097091,
    0x08409d0a70930a4097095085,
    0x2a90a928e08e09e0003a91a938e18e19e00006700d00018f08f1a90a909318208219109118e08e00006b00009209108f08e0ac0900a6085083,
    0x08f08e0a209b0ae085,
    0x08309509409209909c,
    0x08f08e0950a309c085,
    0x09e0930a509c090085,
    0x09208e09008509c097,
    0x08409f09809a0920820a10a3,
    0x0840a20a00920a50a3,
    0x08e09d08409709509b,
    0x08e0a309109d09b085,
    0x0a00920a50970a3085,
    0x0930b008408f09109d,
    0x09a09d08409509b091,
    0x09c0900ad08409109a09d0a3,
    0x09409108f08809709508a09a09d,
    0x08e0a708509509d090,
    0x09a09708f09d09609109208d,
    0x19009000005700009009509208e0a109c08f08d087,
    0x0820a90950850a109c08f,
    0x0900a30a209109709d084,
    0x08209709609108f09d,
    0x08f09608909409d09a,
    0x08b0aa09408909f09209a,
    0x08209609509108f090097,
    0x08f09d0840a2090096,
    0x1a30a318f08f18b08b1850851830830ad00006e0000a408809609008f0860a8082097,
    0x09209c08e096090084,
    0x09608b0a209c08f09b,
    0x0a40a1085095097090,
    0x19b09b0000560000a70940900b109e08309c0af082,
    0x1a30a319509518b08b1890891850850840000760000900b109e0830a20a9082097,
    0x19b09b00003600009d08408209e09c0a40900910a9083,
    0x09e0850920a4097090,
    0x18b08b0000360000a70820af09c0a108908f09009d,
    0x09608909409709d09a] = some [] := by
  decide +kernel

-- p = 97, a1 in [9, 9], 90 certified tuples
theorem c20 : mainCheck 97 9 1
    [0x0a308a0900a7089097093,
    0x08e0aa0a308f08509e,
    0x09108309309209b096,
    0x09108608a08e0890a6083096093,
    0x0910a108f098095084,
    0x0910ad08408308f095093,
    0x09009609908508f09e,
    0x09e09c092097093083,
    0x0a409a0b00af0830840a3,
    0x0ac0910a10b00980930830a3,
    0x08f0a50a60a208309e,
    0x0840a50980af0880aa083099,
    0x38918918708400028908908718400006005a0001950951890890a809b0920000070000910a10980930830a309a,
    0x0830a60850a20aa093088099,
    0x1a30a30af0850000520000a609708f08809d099098096093,
    0x0ac0910a10aa08409e09a,
    0x09f09209c0a108e0930840a3,
    0x0820aa0a209b08e08309e,
    0x0920960910ac0af08308809e,
    0x08708d0a40b00aa09a08409e,
    0x0ac0910a10aa0a308809e09a,
    0x09a09c0a108e09308309e,
    0x19f09f0ad0960920000070000910a10aa08309e09a,
    0x0a609c0a1098093094083,
    0x0910a10aa0830a309a,
    0x09108e0a40a10aa09a08409e,
    0x0910a10aa08408309e09a,
    0x0990930840a409409f,
    0x09608e09509a0830a4,
    0x09e09909408408f098,
    0x09308309e09a0a409f,
    0x0920a308408309b0ac08809f,
    0x0910ac09f08408f098,
    0x09a08308f0a409f093,
    0x08a0a009f098094093,
    0x0940930a70a108e095086082,
    0x0910a108a09908e095,
    0x0910a108a09908e095,
    0x0910990830a508e09a0a1,
    0x09509209409009608e,
    0x0ae08708b08800000a0000820920890b00ad09308308f,
    0x0a00990830aa08909308f09f,
    0x09c0830910900a209f,
    0x08d08708a0890000120000ad09108b0930a4094,
    0x09308309409209708f,
    0x0930a408c0920ad08309509e,
    0x0af0930b009709209f08f08309e,
    0x0880ae0890a900001200009208509909d0ac091082,
    0x08508309409309109a09d097,
    0x09509e09b0870a2094,
    0x09f09809e08a093090096094,
    0x0970930a309f08909e,
    0x09709408f08a0a509f,
    0x09708e09509e0830a4,
    0x09308e09108f09b0960a5094085,
    0x09109d09709508a093,
    0x09609e0a409f088095,
    0x0860a009e09008e096095093094,
    0x0960aa088095094093,
    0x0a009109b09409608a09a093,
    0x19a09a0a809b0920000430000920960b00880a3093,
    0x0950b10940960ae08a093,
    0x0a10910a00b00980a3083,
    0x09709308e0aa09e085,
    0x19109109200007300008e08a0a20a409c0820aa08509e,
    0x09709a0940ae0870820a3,
    0x09809308409f0a30a1,
    0x08209309a0a309408f,
    0x09a0910870a109408f,
    0x08f09d09b091087096,
    0x09b0a409e09708a09409a089093,
    0x09c09b09f097088099093,
    0x0910930a609b087096,
    0x08e0980a409608a093,
    0x0ac09109a09f0970880a209d08f,
    0x1ad0ad00003800008f0a50a20920950930910ac08a,
    0x0900930980a7087096,
    0x0910a40a00a908308409809308f,
    0x09309f099085098096,
    0x09109b09608a09a093,
    0x0ac0920880a300004900009a0aa0a409709308908309e,
    0x09a0920940970a3089093,
    0x0ac08c09109a0000610000b0089088097099098,
    0x0a009b08e097093095084,
    0x0a309b097088093095,
    0x09808609a09d096094,
    0x09909509408908f08e,
    0x1a30a300007d00009a0930950af0990900a20a0084,
    0x19f09f00003d0000a209b08e0a509a0a0095093084,
    0x09508609a090096094] = some [] := by
  decide +kernel

-- p = 97, a1 in [10, 10], 92 certified tuples
theorem c21 : mainCheck 97 10 1
    [0x0a409d0af0ab08c0880a1,
    0x0930900950a10ab088084,
    0x0a308b0a60a10a00930880af083,
    0x09f0850a509108b09009b08e0a6083,
    0x0900a90960a009209b088083,
    0x09f0880b00a109708709e09c,
    0x0a80ae09808e09b09909108b0a6088,
    0x09a08e0a709b08b0a909c0900a1083,
    0x0840a109009e08e09b,
    0x0900b109809708e09c084,
    0x09e08508b0970b009108409b,
    0x09e0920900940930af0ab084,
    0x0910990b10930a1095090084,
    0x09009f0960a009209b084,
    0x0a709a09f09c08d0af09d0900a1083,
    0x0a209109009d097092084083,
    0x09e08509409c08e0920910b0084,
    0x0950920980a00ab091097094087,
    0x0940920930b009708e0a1083,
    0x08f0870960a809908b0a0,
    0x09909308f0900950a90830a0,
    0x09009908809708f094,
    0x0910ab0a3083097094,
    0x09008e08f09d08d0a1,
    0x09009e0a1097098084,
    0x09a08808f094097093,
    0x0a909308d09809608e,
    0x09108608209808e0b0083096,
    0x08409009d0a0092096,
    0x08f09e08909109809b,
    0x0ab0a109309108e0a6083,
    0x09509b0980a5089097,
    0x0a00910890880b009c08409b,
    0x0830b10a109f0a40af090082097,
    0x09809609709008609e,
    0x08e0960a00b0092083,
    0x08d09309009e09c08e,
    0x09e0980890970a1093,
    0x09e0920970a1093083,
    0x09b08e09209a09e0a1083093,
    0x08e0aa08508209c0a5092,
    0x09e0ae0890960a5098,
    0x08f0a109409809709e08608e,
    0x19218900009208900007202700019409418d08d18508518208208a0000580000ab094090092084091093,
    0x09308409b09209c097,
    0x09409809608d0a0093,
    0x08f08909a09e09c093,
    0x0850a009c09a098095,
    0x09409009d0890960a0092093,
    0x08f08909a09e0a1093,
    0x0940a009b09909508409c093,
    0x09408e0a30910950830a0,
    0x0a308309909c098095,
    0x1a70a70000500000920a508f0a70a009609e090,
    0x09909e09c093088092,
    0x09009209108f08509e,
    0x09d09b09208f09109e087,
    0x1920920000710000a009808309308a09208e0900a809708d,
    0x09309609908508f09e,
    0x09209109909409608f09e0a50a0,
    0x09609809708709508e,
    0x0940970840b00920890a5,
    0x09d09708409209b09c,
    0x0950910920ae08e09f086,
    0x0980a10910a509f09b092096084,
    0x0b108808508d0920960ae09d09a082,
    0x09509209b091093084,
    0x18d08d00004c0000980880820b00ae09b09709309e086,
    0x0a30860a10b1090082097,
    0x0a008909109309209b,
    0x08209108e09309209b,
    0x09e09c08309b096093,
    0x09b08909c098096095,
    0x08509f09609309a09509c08e,
    0x1a90a90000540000900830960a20b1093092084,
    0x08f0890a10b1090082097,
    0x09c09b097083096093,
    0x0920970a608308809c093,
    0x09808609609709009e,
    0x09b0960aa09e09708e092083,
    0x0aa0a309509c08e092083,
    0x1980980000560000a408f08508d0b10970a108309c0af082,
    0x1980980000760000a708d08308e0920930ae082097,
    0x0ac0b108309308e09208d097,
    0x18b08b00007800008e0830820b109a09209d0900af088,
    0x0b109308c0af08e09208d097,
    0x0b008908f0930ab09709609e086,
    0x1aa0aa0000480000980860840820a00900b109e09c08f,
    0x08509809609709009e,
    0x1a70a700005800009009a09508e0930ab09609e086,
    0x0900a209c08f08609e,
    0x0940a50a10a2096095085] = some [] := by
  decide +kernel

-- p = 97, a1 in [11, 11], 137 certified tuples
theorem c22 : mainCheck 97 11 1
    [0x09409909308c0a3090,
    0x0940990930a3090083,
    0x08e0a50a2083094090,
    0x1a80a800004c00009b0880a70970990900940ab091087,
    0x0940990840a309b090,
    0x19809800006c0000940a208808b0910860af09b090,
    0x09a0930ab083094090,
    0x0a50a00a309108609b0900af083,
    0x1a80a800002c0000920900ad0ab08409f09b0af095091083,
    0x0990ab09b083094090,
    0x19809800006c0000a208a08809b0980af090094083,
    0x0a20a809b094090083,
    0x0a209b0940900af083,
    0x08f0a408b09509d099,
    0x0910940a009308c090,
    0x094096099093090083,
    0x09e08b09a0950ab0af09d099083,
    0x08e0a409d095099087,
    0x0850980a00a308f0870a4099,
    0x09409f0a209808e0990a008b0a4,
    0x0910940a009c090087,
    0x0930900ab0950990b0088084,
    0x0950a1094093090083,
    0x0a00970930a2091095084,
    0x0920940a70840870a3090,
    0x09c0940870a3095099,
    0x09008f09c08c0940a3,
    0x08e09c095099094087,
    0x09808e0b00a209708b09b,
    0x0880960a209d08f09109b,
    0x1a60a60850000560000980880a308b0830a7097096090093,
    0x09808e0840a20b008b093,
    0x1ac0ac00005400009a08409709f09b0a70a3087,
    0x09a0a70940870ab09808c09b,
    0x08e09308809d095099,
    0x08e0990980880a3097093,
    0x09008f0940830a3093,
    0x0b109c08709409e09a0a7090084,
    0x0910830a0098093090,
    0x09708b08308409009d0b108708f09b,
    0x09309009f09c09a09e087,
    0x09708309408f09c090,
    0x0a10a009008708f09c,
    0x09a08f0980ac0a3083,
    0x0940830990ac096082090,
    0x18e08e0b109300001f0000980920a30900b0091087,
    0x0820a208b0900b009d087091,
    0x0a00920a30a6091083,
    0x18c08c0000400000860a20ad09409d09709109208e083,
    0x0ab0930920b009e08b0a1,
    0x09608c0ae09408f0a4087099,
    0x0a70ac0ab0a208909f08c09a,
    0x0940900830ac096082099,
    0x094096093083099090,
    0x0a609608209e08e09c09908c09009a,
    0x0940970ab08308b0a4099,
    0x0920b009508c094090,
    0x0a60930900a009a0a4084088095,
    0x09409808308e0a4099,
    0x09409008e0ac08b099,
    0x09008309509a0960a4,
    0x09f08c0a00990ac096082,
    0x09908e09109b0970a5083094090,
    0x0910a708508709209d090,
    0x08d0880af09d0850a6082094091,
    0x09609408309808e09709b090,
    0x0900ab09109a08709d0a2,
    0x0910900a708d0a209d,
    0x08609808f0a509e091,
    0x09509e0a609008b09d094,
    0x09e09f09408d0a209b,
    0x0a509c08f09a0900870a209e,
    0x09208f09c0af0a609008d08309e,
    0x08f0830910970a5090,
    0x09809309209e08e09b09d09a08c,
    0x0990920980ad09e08e0a109b08b,
    0x0930910970b008f092094083,
    0x08c0ac0960820a209d099,
    0x0a109d083090096093,
    0x09609c08d09e0a209a,
    0x09a08e0850830930a60960820a3,
    0x09f09609309c08c09d099,
    0x0a509609c09e0a208c09d,
    0x09708309909808e093,
    0x09809c08d09e0a209d,
    0x08f0930ab0a208c09a,
    0x0930910a309a084094,
    0x0a009e08e0a708509b,
    0x08409d0a009e09b091,
    0x0b009809209e091095083,
    0x0910a008309809209b095,
    0x0a709009f0880a409209e08f09c087,
    0x09a0820a10a709509008709e,
    0x0a209f09108e0970850a50980ab093090088,
    0x1a60a618808818408418308308c0000760000ab09309808f0990900a5091,
    0x09a0910ab0b00850820a3,
    0x09709309a0a60850820a3,
    0x0a009709809109a0920880a3,
    0x0a20a80880ae09808409c090,
    0x09109d0900b00850820a3,
    0x09408d09d09a09e0a1,
    0x0920840a309109a09d,
    0x08e0a20a00a308509b,
    0x09a08408d09309109d0a0092095090,
    0x08e08509b09109a09d,
    0x09208409409d09109a,
    0x08e08808508f0a209d09b,
    0x0a60990a208d09509d093,
    0x09b0ab0a10880a309d,
    0x0930a00910920840870a309a,
    0x09b0a60a10980930830a3,
    0x09f0970920830a309d,
    0x08f08509d09b09109a,
    0x0ab09309409809209109508d,
    0x09b08409109a09d0a3,
    0x08f0a50970920850820a3090,
    0x0910a00a508809d090,
    0x0980a30a008509b090,
    0x0a50a109e0a309d08509c090,
    0x09e0a708809509a090,
    0x09e0a109509d090083,
    0x0940910a609d0a3083,
    0x09709c0940870a3099,
    0x09e08f09c087099094,
    0x0980ac08e0820b00a2084099,
    0x09708e0ac0a708208509b099,
    0x08e0960a508a0a60a4085099,
    0x09509a08e0a90850a4,
    0x09a0a109e0920980940930a2,
    0x0b00930a20940a7086082095,
    0x0a20b00990ab09009e091084,
    0x0860940900ac08e0820a6088,
    0x0980830b00aa0a30950840a4,
    0x08e0ac08308409d09e094,
    0x09c0a209908309d0aa084090,
    0x09809a0a30a908c0840a4,
    0x0950940980ac09e084] = some [] := by
  decide +kernel

-- p = 97, a1 in [12, 12], 141 certified tuples
theorem c23 : mainCheck 97 12 1
    [0x0a50aa0ad09b09208f0b0086082,
    0x09108b0a409409009f0b0082,
    0x1970970000560000a50870a309008b0b008309408f0ac082,
    0x09109c09b0900ac083,
    0x09209c0980a80ac083,
    0x0910940900ac0b0083,
    0x09c0940900ac0b0083,
    0x09209c0970a80ac083,
    0x0840830970920a00870a40a8082,
    0x0960910ac08d08209409f,
    0x0930840a909d08209b090,
    0x0930a60a009d0a9086082,
    0x0910930840a309b09f,
    0x09d0a908608209b0930a3090,
    0x0a50a90a008d0930a40870a8082090,
    0x09109308b0a409b090,
    0x0a00840a80870920a4094090,
    0x0930820960a90840a409b090,
    0x08208d0910ac08b0a4094090,
    0x09908b0a40ac09b083090,
    0x0a20920ab08309b094097,
    0x0910900a00a4098094083,
    0x09308e0aa09b083094097,
    0x0950920aa09e0910970b009408f083,
    0x0970a00920a80a4087,
    0x0910930840a309b097,
    0x0980830970920840ab0a909d0a80a5082,
    0x0980830970840a909d09b0900a8082,
    0x0a50a908c0a3094097,
    0x09e09c0850980920830ab0a80a5082,
    0x09809709308e0840ad0a90a409b09f091087,
    0x0930ab0a50990870940a3097,
    0x0a908408209e0930980a10a309009b097,
    0x0970a00a80920a4087,
    0x0920a80840a309b09f,
    0x0a00920a309409f087,
    0x09e0a90a008309b09f095091,
    0x08b0960a209b094090,
    0x09909308c0a309b09f,
    0x0920930ab083094097,
    0x0ab08e0a209b0970900a40a0083,
    0x0930960aa08a0820a80a1086090,
    0x09e0a50950a90a40a0083,
    0x0910930840a309b09f,
    0x0a30900a009b0970af0a4087,
    0x08708300018718300002d01800018e08e18b08b18a08a1820820aa00003c0000a409a0a80a5083094090,
    0x0940900980b009208b0a4,
    0x09e0af09908b0ac0a00830a4,
    0x0900930a308e09a08f08b0870a0,
    0x0900950a90960830920a0,
    0x09d0a908409908e082093090,
    0x0900960950a90830a0,
    0x09609a0a009b08c09f,
    0x0930a90a80840870a0090,
    0x0900b008508209e0910a80870a0,
    0x0a90840a10a408e082093090,
    0x0aa09609b08509209508209c09f,
    0x0aa0840820940a009c09f,
    0x0a90840940a0093090,
    0x09d0b10930840a109708e,
    0x1820820000540000820aa0950830a00980a4,
    0x09308e084095099097,
    0x09308409708e095099,
    0x09309708e0a50a9087,
    0x08e0a90840ae09209b0880a4,
    0x08f09d0950a90870a4,
    0x1a10a10000270000930ab0a709b08809f0a40a308e0a10a0087,
    0x0980920a80a00a4087,
    0x09d0960950a90870a4,
    0x09b09509308e09909c084090,
    0x09509209b09c090087,
    0x09309d08f0a10960920a8086082,
    0x1820820000540000a00980910a809408f0920a5087,
    0x0950a10a80860820ab0830a0,
    0x09b09709309009608309a0a0,
    0x09b09308f0950a90900840880a0,
    0x09c0950a109309709008c,
    0x09909308f0900950a90870a0,
    0x0960950a10930900830a0,
    0x08808e09509609a0a0,
    0x18e08e0a200003700009909209d09308f0950a90a40a0083,
    0x09f08f0a809d0950a9088084,
    0x09609508408809d0a90830a0,
    0x09c09b08f0a50a9087,
    0x0900a608d0920a4094,
    0x0920970a70a408309b,
    0x09209009f08309b08f,
    0x0a70940830980920a409f,
    0x09308309009f0850920a4094,
    0x18908908d08300001a00008e0840a40ad0a909808709109b,
    0x09c09709008709f09b,
    0x09e0880a008d0a20a40900af09c084,
    0x0980b009209f0900a4084,
    0x0a609208b0a409009f094,
    0x09c08309709009f09b,
    0x09c09709008709f09b,
    0x18700008700005c01500018308319209218e08e18908918508500005000009d09c0970a809308309009f094,
    0x09009809308b0a4094,
    0x09c09709008709f09b,
    0x09e09b0830990a4094098,
    0x0a608c0850a30990a4094098,
    0x09b09809c09308b08e09208f,
    0x09b0830a009309009f,
    0x0ac08d0990900a009f,
    0x09909308409009f09b,
    0x09208f09f0a30830a0,
    0x09109b0ab09c09309408b,
    0x09309b0ae0920880a3,
    0x09f0ac08d0920a3098,
    0x09f0970920830a3098,
    0x09608b09509209b093,
    0x0a40a20920a60980930af0a8087,
    0x09809008c0970a30a1,
    0x0ab09a09c0920a309009308709f,
    0x0970960a1094098087,
    0x09208408f0a409b093,
    0x0920840b109c09508209f093,
    0x09f09b0830a908f0a408c093,
    0x18408408300004e0000980890ab08e09a0a40a008709b,
    0x0a80930920a409f09b094096082,
    0x09608f0950a20a0084,
    0x09008309308f0940a3,
    0x0910980940a70860820a0,
    0x09509a0a80830940900840a0,
    0x0990af0a808b0870a4094,
    0x09909c0ac0a8084094,
    0x09d0880950a1093094,
    0x09d0900960a20a0084,
    0x08408f0a509e0a20a0,
    0x0a50b10a708608209308f0a0,
    0x0870a309d09a09c09b,
    0x09d0920830a009f0a3,
    0x0830a409e0a20a00af0a3093084,
    0x09608e08609209b093,
    0x0850b10950820a4097090,
    0x0a30830940a4090097,
    0x09708508e0a1098090,
    0x1980980000560000a809e08d0830970a409c0ac082,
    0x1980980000760000ac09309008f08e0830b1082097,
    0x08509209c09709008f,
    0x09709b09309008708f] = some [] := by
  decide +kernel

-- p = 97, a1 in [13, 13], 105 certified tuples
theorem c24 : mainCheck 97 13 1
    [0x0930920aa0b00ad082,
    0x0900990a409208e0b0082,
    0x0920a40910940ad083,
    0x09d0a509109b0ad082,
    0x0940900920960ac082,
    0x0960a509109b0ad082,
    0x0a90930ab09508e09d0970a1090082,
    0x0aa0960a50b009b0ad086,
    0x09409009209d0ac082,
    0x0940900a90960ac082,
    0x0960a509109b0ad082,
    0x18908900006c00008709d0a50830ad094091082,
    0x0920900ac08f0a10b0094091082,
    0x18908900006c0000970aa0870a208f0a10b0091082,
    0x18908900006c00008709d0a50830ad09b091082,
    0x0a409308e09f0a90b00900ac082,
    0x0960b10a109e09208e0b0083082,
    0x0a90ad08f0a40a0094090083,
    0x0a509c09a0aa0940b00820860ad083,
    0x0ac0a90920960a8090082,
    0x0aa0910990a308709e0a8082,
    0x0a909208d09309d08409c0a109708e,
    0x09009209d0870910a8086,
    0x0ab0a109909108e0a9082,
    0x0970990920a4091082,
    0x09809d0920940900a50a1095082,
    0x0900830920ac096087091,
    0x0970990910920a4082,
    0x09a0920aa09e094097082,
    0x0920960a509f091082,
    0x0920960940820a2090,
    0x0920950830a509b090,
    0x09b0980920960a8091082,
    0x09a0910920aa09f082,
    0x0a00920960a5091082,
    0x09f09408f0a8096092091082,
    0x0820920960a509409f,
    0x0980910920960a5086,
    0x09a0960a209109208e09f086,
    0x1b00b008c0000360000840a40a808a0a5094090,
    0x1870871860861830831820820ab00007a0000ac0820970a209b09a092099098096,
    0x0900a909a0a009d082,
    0x09108609309d09b090,
    0x09908e08a0a509b090,
    0x38518518738318300028508508728308300005c01700018e08e18b08b18208218a08a18508500004e0000820b008e0920940840a409f090,
    0x08309109a09209d090,
    0x0910920b108a0a5090,
    0x1b00b008c00003e0000a50930830b109908209b090,
    0x09309009908b092096,
    0x09208e0830a509b09f,
    0x08e0af0a20a608a0a5,
    0x0990950830a5094090,
    0x1b00b018b08b18a08a18208218c08c00005e00009d0900930920ab09409f0a5083,
    0x1b00b00aa00001e0000a80a009d09908e0a5084096090,
    0x09908408309c0a509b09f,
    0x0a409e09d0a509a08e0a9082,
    0x09208509509b0a509f,
    0x08f0960a5095092082,
    0x08f0910a10a9099082,
    0x0930890850970820920b008608e,
    0x09b08f09d0960ac082,
    0x09309208f0b008b0a1,
    0x0960990a409808b0a1,
    0x0a50a409c0a009209a09809908609d08208e,
    0x09c09308a09d0820920a00ad0a1086,
    0x0b109708f0920b00a1086,
    0x0910960b109e08b08e,
    0x09309208f0b008b08e,
    0x0930900920a0099082,
    0x0a90a308d0980a1096,
    0x0aa0a50a809f086096,
    0x09909308f09a082096,
    0x09309208f0ac099082,
    0x09308f0900a90820860920a0,
    0x0a908209c09609008e,
    0x0aa09c0980a8086096,
    0x09609409a08209108e08c0ad088095,
    0x0a409908208e0a1095,
    0x08309009209109d0a5,
    0x09108c094090099095,
    0x09909409708e08b095,
    0x0b10aa0ad095091092083,
    0x0900960a00950a4083,
    0x0930900a50820a0092,
    0x08f0910ab09d092083,
    0x0900a90a8092091082,
    0x09b0ae0a8091092087,
    0x09f0900930950000450000950a30920990a60a8082,
    0x09b0ae0a908c0880920a4,
    0x0970ab0a109a08e0a008c088,
    0x09308e09b084097099,
    0x09909209608c094090,
    0x0930970920b008b095,
    0x0a10aa0ae0920a8086082,
    0x0a40920960a809a082,
    0x1950950980a20930000430000930970a909a0a0082,
    0x28e08e09f19200038e18e19f09200007d03f00019109118e08e0980a20930000430000930ae0820860960a0095,
    0x09b08f0900870920a4095,
    0x0950a20a80a60a008e086,
    0x09b09008f0ac0ab082086099,
    0x0950aa0ae0820860960a0,
    0x0960930ae0840880a0095,
    0x0aa0970990840900920a4,
    0x1990990940a20930000230000930ae0870960a4095,
    0x09309008f0a90820a0096] = some [] := by
  decide +kernel

-- p = 97, a1 in [14, 14], 169 certified tuples
theorem c25 : mainCheck 97 14 1
    [0x09819400019809400002c01600019e09e19509518e08e18c08c0b100003f00009608f09809209b0940910ad082,
    0x0930a409208e09009f0b0082,
    0x09209609009f0b0082,
    0x0930a409208e09009f0ad082,
    0x09b0a409209009f09409108e082,
    0x09209009109409609f0ad082,
    0x09209609009f0ad083,
    0x0900980ac09208e0ad083,
    0x1a10a10b100001f0000980a909308f09009f0b0083082,
    0x0a209c09009f0ad083082,
    0x0ad08208309e0a209c09f,
    0x0a409e09809109b082,
    0x0a409e09809109b082,
    0x0a409e09808209109b,
    0x08e09009f0b009809b082,
    0x09f09e09108209809b,
    0x09309109808b0a108f,
    0x08f09108209809e09b,
    0x08f09b0890ad09f090082,
    0x09f09108209809e09b,
    0x0920900b108f08b08609e0ad08d09b,
    0x08e0ad08309e0af0aa09a09f090082,
    0x09b0910a208209209c09f,
    0x09208808209e0a108f0ad083,
    0x08f09108209809e09b,
    0x18608600005600008e0a209309209e08208f0ad09008d,
    0x09b0930aa0980940820860ad083,
    0x0a208208c0930b009208608f,
    0x0900ac0970ad094083,
    0x08f09e0a8097094090082,
    0x09908f09208909d09309c090,
    0x0920a309109e094082,
    0x09109809e094090082,
    0x0ad09b09408209a09f096,
    0x09309f09909d09b082,
    0x0920a009b099096082,
    0x09308d09f0a0099096,
    0x0a20960900a90850a709d091087,
    0x0ab0a709309108e0a6082,
    0x0900ab0a00a809309d0a6082,
    0x18e08e00001f00009708f0ac09c09208d0ad09009f089,
    0x18e08e00001f00009b09909709c09309008909f,
    0x09109e09b0900a6082,
    0x09e0a80ad0a6090082,
    0x09109c0840b009208909d09b,
    0x2a30a309319818b0003a31a319309808b00006e06c0001820821930930850b10a400000700009e0a809a09d0a9090082,
    0x1930930880b10a100000700009e0a80ad0a9090083,
    0x0a109e08e0ad0a6090083,
    0x0a809e08e0ad0ac082083090,
    0x09f0970ad08209b098,
    0x09909208e094091082,
    0x09d0940970900a5082,
    0x0950ad0a608209b098,
    0x08e09b09e097091082,
    0x0970a0095098091082,
    0x0930ad09b0920830910a4,
    0x0900a209209c09f082,
    0x0960820970910900a5,
    0x0a20920a409f083091,
    0x0910820900a209c09f,
    0x093085095098097094,
    0x09308e0860890970ad082098,
    0x08e0970900a5092095082,
    0x0830b109f09c09709e08f092082,
    0x1a40a400004f00009b08f0860ac09f09c09708e092082,
    0x0ad0890920ac096087091,
    0x0aa0950830ac094092088097,
    0x0910900b10940af0a00a209f08609b08f082,
    0x08609309409709208f,
    0x08209709009f09509b,
    0x0910a109208b0a4094,
    0x09d09208b08e0b008909f09b,
    0x19709708600006a0000880870ad0920830960ac08209b,
    0x0a20a00830b10920a3087091,
    0x0a509d08f0920890ad087091,
    0x0920970a70a408309e,
    0x18708708a08600003200008f0870820a209f0ad0a408309b,
    0x0900a209c09f092095082,
    0x0970900a509208f08609e,
    0x08f08309109709009f,
    0x0a209f0830910920a4,
    0x09509309d09009e0a70b1097083094082,
    0x09c0a909b0a208a09f,
    0x0910af09208609c09b08a0a209f,
    0x09b0910970a709c08a09f,
    0x09b09309709c0b10820910b009208e086,
    0x09309809209509b083,
    0x0940ac09b098090083,
    0x09308e09b09e097082,
    0x08e0a208309709009f,
    0x08e0a509f098091082,
    0x08e0a508209f098094,
    0x09a08b0920900a408209f094,
    0x08f09f0970a60a9083,
    0x0a309209a09d00004300009b0a50970b00a808a082,
    0x0960a809009e08d0ad09d0a1089,
    0x0b109d0a80a609e097090082,
    0x18508500004c0000820b008e0920940840a409f090,
    0x18c08c00005c00009d0920890ab0a108309009f094,
    0x09009909c09208f08908609e,
    0x0990820910930a409b,
    0x09b0920830a409709009f,
    0x0910970ad09f08209b,
    0x09909008e0910930ac09f08209d09b,
    0x0930a009809009f09209408c0a4,
    0x08e0a509008909f09b,
    0x0900870980930a40a2,
    0x09008e0b008709f09b,
    0x0820a209109809e090,
    0x09309108709209609f,
    0x09a08d09909309208f,
    0x0a909e0a80a2097091082,
    0x0a20a90a809e09b091086082,
    0x09309b08709009209d,
    0x08209909b0900a30a609709d08b,
    0x0a40a20a60a8097082,
    0x0910900a708d09708f,
    0x0900a508209e098096,
    0x09109809e082094090,
    0x09109a0840920a4094,
    0x0a608409d09f09e09208e0a2,
    0x09e09b0830990a4094098,
    0x09e099092094098096,
    0x38518519538318300028508509528308300005a0130001820820a718a08a18508519809818408400004c0000930820a20920a409f09e0980900b1084,
    0x1b00b018c08c1a70a718208219109118b08b00005c00009d09308d0a50a209208309f0900ab084,
    0x09e0a80a908d0a209b,
    0x09309209b08609e08f,
    0x1850850000480000850b00910820940920a409f090,
    0x0830920a309709009f,
    0x0920840a309709009f,
    0x38518518700028508508700005e01b00018e08e1890891840841ac0ac1850850000480000a809d09409209f0970a3084,
    0x18508500002800009908d0a409f0840a30850970a6098090,
    0x09908209b0840a409709009f,
    0x08f0ad0900a909b087,
    0x0990a30a80850ac09108209d094,
    0x0960a209109e09b087,
    0x0ac09009f08d0a209b,
    0x0900a80830ab09a08209d094,
    0x18c08c00005800009d09209008309a0ab08909f094,
    0x18a08a0000300000a409009d0a309708b0a6089094,
    0x09b0a209e0af0900a608e09709409d08b,
    0x08e0a509008909f09b,
    0x0940a20a60970960b1093086,
    0x18a08a0000280000a409209108a0930b108709f0a2,
    0x09208e09e08709f09b,
    0x0920ab09008909f09b,
    0x1b00b019709719309318b08b18c08c08800005800009d0930830920b108909f094,
    0x1b00b018a08a1870871850850880000300000a60a409008a0a10b108909f094,
    0x08e0ac09008909f09b,
    0x18508500001800009d0990a309e0920940a40840a6090,
    0x09109c0840b009208709d09b,
    0x0990840a609208b0a10a40a2,
    0x1a40a409209109000006100009008709c09e09f09b,
    0x09e0a609408d0a209b,
    0x0a40a609e097090082,
    0x0a40a609e090097082,
    0x09b08f0a20970a9082,
    0x0930830ad09208709609b,
    0x09708f0900a909e087,
    0x08209409109009809e,
    0x09f0a70970900b10ac082,
    0x0a409e09f0a9097082,
    0x09f09a0b10830a909e090082,
    0x0920a408309e097090,
    0x09f09a0b10830af09e090082,
    0x0920a408309e090097,
    0x0970930920b108909e,
    0x09309109a0880920b1087,
    0x08308e0a209709009f] = some [] := by
  decide +kernel

-- p = 97, a1 in [15, 16], 178 certified tuples
theorem c26 : mainCheck 97 15 2
    [0x19e09e0af00003f00009209a09809609108e0b0082,
    0x0970900a5095092082,
    0x0960900ab09b092082,
    0x19e09e0af00001f0000a309f0970950920ad082,
    0x19e09e0b100001f00009a08f08e0960ab0950ad092082,
    0x08f09c0ab095092082,
    0x09508f0960a60b0092083,
    0x08f09c0ab095092083,
    0x1a20a219e09e19509518e08e1860861af0af00005f00009108f09d09909c09a0920ad083082,
    0x09008f09209c099082,
    0x08e0960a608f092082,
    0x0970940aa08208f092,
    0x08e09008209609c093,
    0x08f09809009309708e082,
    0x28b08b28308300038b18b38318300005c01600019a09a1860861850851ae0ae19509500004f00009d09e08f08e0aa09c09f083082,
    0x08f08e09c093092083,
    0x08e09709009908f09409e082,
    0x08e08f09d09f09a096082,
    0x09609209a0830a409e08209808e,
    0x09b09609009809308e082,
    0x0a409609209a08208309e08e,
    0x09308f08c09109808e,
    0x09c09a08f0820b0092089,
    0x09c09a0820b009208908f,
    0x09208f0b009e08b08e,
    0x0970940aa09208f086,
    0x09f09809408e0830990a008f09a09d092082,
    0x18e08e08500004c00008309108408f09a0a10aa092089,
    0x09009c0ac09208908f,
    0x08209e09d0940aa0920960a0083,
    0x0900990a408b098094,
    0x0900990a409808b094,
    0x09c0ac09409208908f,
    0x0a409d08d08b0b109008209b,
    0x09008f09c08a09f08e,
    0x09009308608f0850b109c08308e,
    0x0970900b10ad08c08608e,
    0x0a20820830930aa09208c08f,
    0x0990920ad09e08b09b,
    0x18608600005c0000900990920880ad08f08e08b,
    0x08f08c09709309808e,
    0x09009208209609908f,
    0x09c0a509e08509b08f,
    0x1860860ab0a900001e0000ac09c0a408209e09408f,
    0x09e08e08f0aa090093083082,
    0x18808800005c0000aa09408f08d0970b109309009b09e08e08c,
    0x09308b08f09109808e,
    0x18608600005c0000830990920880b008f08e08b,
    0x09309208f0b008b08e,
    0x09c08209808d09d0ad09e08f08e,
    0x09208f09c0b108e083,
    0x09608a09f09e08f08e,
    0x09c09309208f08e083,
    0x0930b008908309708f08e,
    0x08309009309208f08e,
    0x08e08909c093092090,
    0x09b0920a308209a093,
    0x0940960820a0093090,
    0x0a709d0900a90820a3,
    0x09d09209c08408e090,
    0x09109809008c0a4094,
    0x0980900970820a30a1,
    0x0990860820980aa08c09c08f0a1,
    0x09b08209c08f099092,
    0x0900980820910a2096,
    0x0930900a609b096082,
    0x0910a109809008508e096,
    0x09b08909a09009f096,
    0x09e08e0a609a093082,
    0x09e0980a708909d093,
    0x09e0a70a608909a093,
    0x09708d09909309808e,
    0x0950900a90a309d082,
    0x09909009e0a20a0082,
    0x09009c0980a8096082,
    0x0a40960930ac0a809d082,
    0x0910a209c09a082096,
    0x0a50af0a909d09f082,
    0x09509209009c09a082,
    0x09009808409509c09a,
    0x09c0ac09d084094092,
    0x09509008909f09c09a,
    0x1900900850b10a40000070000a40a109f0ac09a082,
    0x08f0900b10ae08208609d,
    0x0a40920ac0840a108f,
    0x08f0990900960a0082,
    0x08208f0a50a209a0a0,
    0x08308f099094090092,
    0x09808e0930ad090082,
    0x0a60a209a0820960a0,
    0x08209609c093099090,
    0x09809109e0a2096082,
    0x09b08f0ad0820a0096,
    0x0a408209c08a08e093099096,
    0x0910900a609b098082,
    0x0960a509509b098082,
    0x09e08208e0b0096085093,
    0x18f08f0af00001f00009d0990930a40a20a5095098082,
    0x09c0a509b083095098,
    0x0960a509b095098085,
    0x08f08e0890a2098093,
    0x1a60a618508518208218308318a08a0000760000ad09808f09008e0820930a5091,
    0x08e0970900a5095092082,
    0x08208f09d0a409c0a5,
    0x08e0aa08f092091082,
    0x09308e0aa097091082,
    0x09309708e0aa091082,
    0x08e0950a408f092082,
    0x08f0920950860aa08e082094,
    0x08f08e083095092091,
    0x08e09b08508f092091,
    0x08e09e095092085097094,
    0x08308f0920910900a5,
    0x09208e0970a409c09f085082,
    0x09b0ae09109209309a0a30a6082,
    0x09a09908e0880a7092085095098,
    0x08f0a40a709d08a093,
    0x0a90960a50ad08209b,
    0x0b109709409609108e0b0085098,
    0x18c08c00004e00009b08e0860ae0910a309a08c0920a709e083,
    0x0940890a209d098093,
    0x0ad0a409b097092085095098,
    0x09408e0890a2098093,
    0x09c0910840900ad08209a098092,
    0x08e0970900a5092082,
    0x09108309209b095093,
    0x09708e09309c0ab0900a5092082,
    0x0a208208309008f091093095,
    0x08e09709f0900b1095082,
    0x09d09c0a509a09208e0970a40a7098082,
    0x09d08808e0a7098093090082,
    0x08e0b10a409c0a5092082,
    0x0b10a409c0ab09d0900820a5092,
    0x09a08e0b10a409c0ab085092,
    0x08e0a40a20a5085095,
    0x09c0a0098082095092,
    0x09609309b085095092,
    0x08e09c098090093083,
    0x08508f094096090093,
    0x0950a409209108f082,
    0x0950a409108209208f,
    0x09508f08d0b109f09c092082,
    0x09f0a409e097092082,
    0x0950a409e08209208f,
    0x08a09309509109208f,
    0x09109e09308e08209b,
    0x0980880a109e0a209a08608e,
    0x08f0b00950a708808609b,
    0x09f0820970950870a708509b08f,
    0x08409f0a709508509e08f,
    0x0990940aa0880950a4,
    0x09308f0980a7095082,
    0x09d08f0900a50a409e097091086082,
    0x0a309b093097095086,
    0x09609309509108f082,
    0x0a008e0950a40aa082,
    0x09609909b09508f082,
    0x09308e09409109509709b082,
    0x090094096093097086,
    0x0a609709608c0920a509409009509f084,
    0x09408209609508f09f0900980970a508a,
    0x08f0910a409808c09e,
    0x0930830a109e08e094,
    0x09309b08209e09508f,
    0x0930950a708209e08f,
    0x09308e09b08209e08f,
    0x09a08e0950a40aa086082,
    0x0940b10ad08608f09b,
    0x08e0950900b1097082,
    0x0910a109809e09b085,
    0x0a309a0a109509b085,
    0x0860930aa08f083095094,
    0x0a409e09c0af0b1082,
    0x09608e0a90b1097082,
    0x08908e08f0970b109008d,
    0x18f08f0000790000a409c0970960920ae0b1082,
    0x0ad0820860aa0a0083095094,
    0x0820a409e090094097086093] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 16 with hc | hc
    · exact LR8.leaf LR8.c1 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 19 with hc | hc
    · exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 31 with hc | hc
    · exact LR8.leaf LR8.c3 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c4 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · have ha1 : a 1 = 1 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 16 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 16 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 19 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c15 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c16 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · have ha1 : a 1 = 7 := by omega
      rcases Nat.lt_or_ge (a 2) 23 with hd | hd
      · exact LR8.leaf2 LR8.c17 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 15 with hc | hc
    · exact LR8.leaf LR8.c25 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c26 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH2

namespace ChildH3
/-!
# Eight lonely runners: the prime sieve on 97 (a1 17..48), 103 (a1 1..20)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 97, a1 in [17, 18], 160 certified tuples
theorem c0 : mainCheck 97 17 2
    [0x0a209a0830ae0930a5094091082,
    0x0a209b0890a10a309309a0920a8082,
    0x0a20830950ae0910990a50930ab082,
    0x38c18c18538418400028c08c08528408400004e0190001820820aa18408418708719109118808800005600009708209b09309a0a80920a40910a3088,
    0x0a308e0a7088093090,
    0x09a09408209909c092,
    0x09e09909c088093090,
    0x0a809b0890a309209a091,
    0x1a60a608a00005400009b0a908208e090091093,
    0x19509518708718908918208219609618808800006e00009508b08209309b0920ac09f0910a3083,
    0x09208208e0900a509c,
    0x09408209909c0a5090,
    0x0990910930900850a5,
    0x0830920900930a5091,
    0x09108209509d093090,
    0x09108209509a092090,
    0x1a60a618d08d18508518408418a08a00006c0000ab0930940910a50900920a0082,
    0x09808b09909c093090,
    0x09208208b08e09c0a5090,
    0x1a60a608a00006c0000ab09409009208409c093,
    0x1a60a608a00002c0000990960a908b095092091090093,
    0x08908e091093092090,
    0x1ae0ae00006c0000ab09209e09409508e0820930a5091,
    0x08209509e0930a509c,
    0x1ae0ae00005c0000ab09e0940920950820930a5091,
    0x1a60a618a08a1a10a118408418d08d18508500005c0000ab0860940a70820950930920a5090,
    0x08208e0900930a509c,
    0x0aa08e09f09409108f092082,
    0x0830aa09308b0ae08f087094,
    0x09608308e08209f09408f092,
    0x08309309808f0920910a5,
    0x09a0980a409308208e,
    0x0900840830930a1098094,
    0x0a208309b09609a092,
    0x09809308b099090096,
    0x09c08e09308b099094,
    0x18a08a00005600009708408b08809b0a20990920ae082,
    0x09b0ae0b00970920a3082,
    0x18a08a0000560000ab09b0930a40820970920a3,
    0x18a08a0000360000a60a00930a40820970920a3,
    0x08e0a50ae0910920a3082,
    0x38c18c18500028c08c08500005801d00018f08f18808818708718208208618408400004c00008f09509309b0910ae0a3088,
    0x09309b0ab0a80a6082,
    0x09309a0970a60a3082,
    0x0930980ab09b0920a8082,
    0x09709108209809309b09a0920870a3,
    0x09a0930b00970980a00a8085,
    0x09d09309a0a60820850a3,
    0x09b09709309109a08d0920a3,
    0x09b0910ae08d0920a3,
    0x18c08c00004c0000a009a0910920a30930960ae09e08d,
    0x38c18c18538418400028c08c08528408400006804d00018f08f18808818508518708718408400002c0000830a608909b09309109a0a3092,
    0x0a009709309109a0920880a3,
    0x18708700002c0000920950910a309d09b0ae09e088,
    0x0970980a50920820a3,
    0x0a20a508e08308209a0a108f09c092,
    0x09208e08409c098090,
    0x08e09b08409008f09c092,
    0x09809309f0820a30a1,
    0x09409208f0aa09c0900980a3082,
    0x09a09b08e09e08209408f0a1,
    0x09009909e09c092082,
    0x08f09a0970930900a8082,
    0x08209809f09e08f09c,
    0x09109808b0b00a3092082,
    0x09509609d09b0a50a3082,
    0x09a0910820920a3098,
    0x09e0890a209b09a09d,
    0x0a10001a100005c01500019109118808818508518408418c08c0000500000830950a40920a10a808209a09d,
    0x0910920a308209a098,
    0x09109a08d0920a309d,
    0x09209409d08909609a,
    0x09809209e09b08909609a,
    0x09109a08d0920a3098,
    0x09108f09608908709d09b09a,
    0x1890891880881870871840841820820860000680000a409508a0ac0990830920a309d,
    0x1890891850851870871830830aa00005000009b0ad0a409a0820970a3093,
    0x0a409b09f0970880a3093,
    0x0a009c0ad08209a093,
    0x0990a208e096082090098093,
    0x0990910a608208a09d093,
    0x0910a30920a808209309808709a,
    0x0920970a808209a093,
    0x0a60a00a40ad0820840a309c095093,
    0x09f0970830920a3098,
    0x0920a60890970a3093,
    0x09609b09509209a09d08a,
    0x0a40970830920a309d,
    0x1b10b100004800009b0940b10a40a10a308209a093,
    0x09b0a40a10880a3093,
    0x18908918808818708718208208600006800009a0920990910ab0830a309d,
    0x09909108509b09a093,
    0x18c08c0000280000950880970b109409208a09a093,
    0x19609618f08f18908918808818408418708700005800009508908f0910a60920980a3083,
    0x0a40840970920a3098,
    0x18708700003800008f08809f0ac09a08a0920a309d,
    0x0a309508f0890910a809209a085093,
    0x0ab09408d09609208a095093,
    0x08e09608209a098092,
    0x09c0960840900ad08209a09d092,
    0x08e09108209a09d0a3,
    0x09109008e09c08209a098092,
    0x09108308f0a109b09a098092,
    0x1850850a900001c00009a08f09008e0960b00920a30a1084,
    0x0a808808f0a20a108e09a09d09209c089,
    0x0920a009b093095082,
    0x0a009b097088093095,
    0x09309209b0a50820a0,
    0x09208e08409c098090,
    0x0960a009308b095090,
    0x09c09a0980960930820a0090,
    0x09409c0b008b0a009b,
    0x09208208e09c098095,
    0x08e09a08808f09c092,
    0x09509209e08808f09c,
    0x09008309309d0980a3,
    0x09408f08e0890a109a,
    0x0b10a50a30a809a082,
    0x09008309309d098092,
    0x09508e0a80a109d09209808d,
    0x2820820003821820000610380001950951890891830831850850a900005800009a08508f0ac083098092,
    0x09208908f0a109b09a,
    0x0990920a60a20a0082,
    0x08208f0a50a209a0a0,
    0x0950820a0090098092,
    0x0ac0910a00870840920a609508809d,
    0x18908908700005800009c0840a00a6083098092,
    0x0820a90990840a7086093090,
    0x08e0a709509d090082,
    0x09e0830a30840a209d0a009b0950930ad082,
    0x0820a009d09309209b,
    0x09a0920940b10820a0,
    0x18208208a00006600008909d0940b10840ab086093,
    0x0a008e0900af0a7089086093,
    0x09108b09509209b09a,
    0x09909c098093082090,
    0x09308209909609b090,
    0x0940a40a708208a09a090,
    0x08608909c0a60820a0093090,
    0x09408209908a0b10900890a6086093,
    0x0940b108208a0a608d0930a0090,
    0x0940b108d0a009a09d,
    0x08a0ad0a009408409c09a09b,
    0x0a10950ad0900820980a3,
    0x0a70a809509a090082,
    0x09a08208e0a1098090,
    0x09509408309909c093,
    0x0990a408e0900af0b1082,
    0x0a70920930ae09a082,
    0x0a70930880a809208d09d,
    0x08e0a708509209a090,
    0x0850b109d0820a4092097090,
    0x09e09c09d09a088092,
    0x08e0a109d098093083,
    0x08f09409309e0b1083,
    0x09109b0a60980a3083,
    0x09c09b0ab098092083,
    0x08f0910a6098092083,
    0x08e09b0a40b1092083,
    0x18908908700002c00009a08f0840910a608309d092] = some [] := by
  decide +kernel

-- p = 97, a1 in [19, 22], 117 certified tuples
theorem c1 : mainCheck 97 19 4
    [0x09c08309a09609208f08e,
    0x0a909109d0840a50a3,
    0x09809008c0a40a1094,
    0x0a30940a70b10aa082,
    0x0a209a09e0a90ae087,
    0x0990b10ae09f092082,
    0x08308f099094090092,
    0x0a10ae09908f0820a4092,
    0x09b0a408a097099094,
    0x18a08a0ab0000560000840a40950a708e098091082,
    0x0a409f0a309609d0a5099085,
    0x09808e09b097084099,
    0x09308e08209b097099,
    0x0900a409f0a608209b,
    0x0950910a608e0a209b082,
    0x09709f09d08209b099,
    0x0af0840a709f08a097099,
    0x09308e08209b0a5099,
    0x08e08a0880930a7092085097099,
    0x0970a308709c0950a708a08e,
    0x0aa0970a809d09209908209b,
    0x09109a09f0a60870a2,
    0x0930a309709908e0a209b082,
    0x09b0970920a509e085,
    0x0950820960930980b009c08b08e,
    0x09509108e08a0960a60a2087,
    0x0a10830970a209309208f,
    0x09509309108209609a,
    0x08e0920a308709f09a,
    0x09409809a09f096087,
    0x09b09809109608709a,
    0x09d09b09109608709a,
    0x0a409b0a909a093091082,
    0x0a90a409b0960a2091093082,
    0x0a00990a908708909d09b,
    0x09b09109608209a093,
    0x09b08f09a082093096,
    0x0900910a409a09f087,
    0x09309f09b0a00ad087,
    0x09509108e08a093096,
    0x0910930a908d08b09b0a2,
    0x09308e0af0b109a082,
    0x09b08f0a209a0a9082,
    0x08e0a409c0b10ac082,
    0x0a409308e0a909a082,
    0x0900960a209a09309b085,
    0x09e0ac08a08e09609f,
    0x0a20a00830a30950a4094092082,
    0x09109d082095099097,
    0x0a90a809808d09909c08f092,
    0x0880950a40a10a50a3,
    0x09108d09609809008e,
    0x09008309d0ac0a308908e,
    0x09508d09909208f08e,
    0x09609f0980920ac084,
    0x09708f0950a20a0082,
    0x0960930a20a0095082,
    0x0930920a009b095084,
    0x08e0970930a20950a0084,
    0x1ae0000ae00007f04100019d09d19a09a19209218f08f19409400003f00009d09109b0b009e090093095084,
    0x08308209c08e097093095,
    0x0a009b088093097095,
    0x0a10a208608809e0920b0090084,
    0x1ae1900000ae09000007f04100019709719409418f08f18e08e0a100003f0000aa08f0990960920900820a0,
    0x0a309b0a209708b099,
    0x08f09e09d0960a509b0820a2,
    0x09709009609308b099,
    0x09009609308b097095,
    0x09a08209e08e08c0940a0090,
    0x08e0960940b008b0990900a2,
    0x09309909608209809c08e,
    0x0960820a10a308d0b008609c08e,
    0x0a108f09d0980a70920a00aa091082,
    0x08f09d0ac09f0980920aa091084,
    0x0950960a80aa0a0082,
    0x0980870910aa0940a309908a,
    0x0a309c09a09009209b0a209309108f084,
    0x09309809609108f082,
    0x0a109209d09309108f0aa082,
    0x09809209108709608f0860aa082,
    0x0a40960930ac0a809d082,
    0x0b00a609309108f0aa086,
    0x08f0980a408d0910ae083092,
    0x09408f0a20b108d084092,
    0x08e08f09d0920ac084,
    0x0830ac08e0840a109a094,
    0x09009809509c09a084,
    0x0900af0a209c08609a,
    0x0920930a10aa09a082,
    0x0930920aa08209608f,
    0x0920a509608f0b10aa086082,
    0x09209609408209d09a,
    0x08e0a109d094092084,
    0x0af0930a10a20b109209a086,
    0x0aa0960a809a09f087,
    0x0a409f0a30a809a082,
    0x09e09a0870b109509f082,
    0x09309d0820a308d0960a808709a,
    0x0aa0a30960a808709f,
    0x0a30aa08709a09e0ad08f098084,
    0x09109e08309b09609a,
    0x0930a50a3098094087,
    0x09f0a709a0900b10ac082,
    0x0a408f0960ae09a082,
    0x0880a40960a809208d09a,
    0x08d09e0860a409f0ac08209d,
    0x0a609008608b0b10ae08f08d09a,
    0x18f08f0000790000a709a0990960920b10ae082,
    0x0900830a00ac09109208d09a,
    0x08f09609408209d09a,
    0x0960a309a09408308e,
    0x09009308b0a5098094,
    0x18608608a0000540000890aa0970960ae08f093083,
    0x08f09509409208308e,
    0x09408709f09e08f08e,
    0x08e08709609109f092,
    0x0a209b08709609a092] = some [] := by
  decide +kernel

-- p = 97, a1 in [23, 48], 66 certified tuples
theorem c2 : mainCheck 97 23 26
    [0x09d0920a60a20a0082,
    0x0990900960a20a0082,
    0x0990a60a20960a0084,
    0x1a30a300003f00009a0930950ab0990900a20a0084,
    0x1a10a118e08e19b09b19a09a19209218f08f08500003f00009d09109b0a80960900a20a0084,
    0x19809819709719209218f08f18e08e1a10a100003f0000930910ab0990960900a20a0082,
    0x08e0970910930b109a0a0082,
    0x08f0a8097093095084,
    0x09309d0ae09a0a0082,
    0x0a20b108e0a60a0082,
    0x0a20ac0ab09d0a6097091086082,
    0x0a009809109a09509b0930a908e086,
    0x0a608f0820950a209a0a0,
    0x09008f0980ab095082,
    0x19409400007f0000990900910ab0980a2095086082,
    0x0930950820ae0a20840960a0,
    0x0a20920820ae0930840a0095,
    0x09609308f0a0095086,
    0x09009308209509e0a20a0,
    0x0a40a20970930b10a009e091084,
    0x08f0a409b093095084,
    0x0a608f0820950a209a0a0,
    0x08e0970930a20950a0084,
    0x19f09f00001f0000900ab0910a20a50930a009e09d084,
    0x39419400029409400007f06100019f09f19b09b19a09a18f08f08519209200001f0000a709109b0a009a0a509d093084,
    0x39d19d0ab28f08f00029d09d1ab38f18f00007f06100019a09a19709718f08f19f09f19209200001f00009b09809609008e0a20820a0095093,
    0x0940900af08a093099,
    0x0a20900960b009509308a,
    0x09808a08f099094096,
    0x18e08e0a100003f0000960a709009d09508f0820a2,
    0x08f09d0820a0090096,
    0x09309b0a90840a0096,
    0x18e08e0a100001f00009b0950b00940960840a2,
    0x18e08e0a100001f0000990ae08f0ad09608b08d0a0,
    0x0900a508209c098096,
    0x08308f099094090092,
    0x08308f099094090092,
    0x1930930a100001f0000a709409909508f09009208a0880a2,
    0x083097099094090092,
    0x0940910960ae0b00860880a2,
    0x0930920a809f0ad084,
    0x09b09509a0840960a0,
    0x0ab09a08209c097093095,
    0x09509a0840920960a4,
    0x09a0870a009f0a3095,
    0x09609f0b10920ac084,
    0x0930a80840870940900ad08d096,
    0x09309b0ad0840a0096,
    0x09409c08f098095084,
    0x0900a508209c098096,
    0x09d08b08d0920880ae08409a096,
    0x0ac09708308209f08909d0a8090084094,
    0x09b0860b109308209d0a4094,
    0x0ad08e08209309d08b0990a2096,
    0x0930840b109b0950880a4096,
    0x0a109b08209d0af08b0a2099094,
    0x09108e0930860a10a2094,
    0x0950a409e09a090082,
    0x0a109a08208e098090,
    0x0830a109609009809e,
    0x09a0a409e09c0ac082,
    0x0a40920960ae09a082,
    0x08209e09809209c096084090,
    0x0a20a108b0b000000d0000a30b10860ae0a008e08a,
    0x19b09b0870000540000960950850a60830ac098084092,
    0x0950940ac09809e084] = some [] := by
  decide +kernel

-- p = 103, a1 = 1, a2 in [1, 11], 0 certified tuples
theorem c3 : mainCheck2 103 1 1 11
    [] = some [] := by
  decide +kernel

-- p = 103, a1 = 1, a2 in [12, 51], 0 certified tuples
theorem c4 : mainCheck2 103 1 12 40
    [] = some [] := by
  decide +kernel

-- p = 103, a1 = 2, a2 in [2, 13], 8 certified tuples
theorem c5 : mainCheck2 103 2 2 12
    [0x38918908d28508500028908918d38518500006703400018e08e1870871850851960961890890000560000a80880a309208e0a109709d0af086,
    0x38918908f28508500028908918f3851850000270140001850850b319609618908919409418808800003600009708b0af0990860a30940a20920ad088,
    0x09908509d0af0a90a3091088,
    0x39019009828908900029009019838918900005602e00019b09b18d08d1880881aa0aa19109100007900009b09409508f08e0b10a30a408b08a,
    0x0aa0880a70a60a3090,
    0x0a109e08b0b0095085092,
    0x39019009828908900029009019838918900005202a0001880881aa0aa0841910911a60a618e08e0000790000a60a309608b0a409d0b108f08c,
    0x09709208b0950af0a1087] = some [] := by
  decide +kernel

-- p = 103, a1 = 2, a2 in [14, 51], 2 certified tuples
theorem c6 : mainCheck2 103 2 14 38
    [0x09109208a0900a508f,
    0x38d18d08928208200028d08d18938218200006703400018f08f18508518308319909918b08b0000560000a809608f0880a40970900b2082] = some [] := by
  decide +kernel

-- p = 103, a1 = 3, a2 in [3, 16], 8 certified tuples
theorem c7 : mainCheck2 103 3 3 14
    [0x08d00018d00007304a00018e08e18b08b18a08a18908918508508200003c0000850b009f0a80870910a309a,
    0x0930870920910a309b,
    0x09a0930ae0940a3086,
    0x08808f0a009c09e09f,
    0x0a409a09709d0a0094089,
    0x09009508f0a50a008e089,
    0x09f08a09d09909e097,
    0x09d0920a00990a808b086] = some [] := by
  decide +kernel

-- p = 103, a1 = 3, a2 in [17, 51], 1 certified tuples
theorem c8 : mainCheck2 103 3 17 35
    [0x29f09f0ae29009000039f19f1ae39019000007d04100018f08f1940940871a10a119c09c19b09b00003d0000a20a00950ab09e0a809d097086] = some [] := by
  decide +kernel

-- p = 103, a1 = 4, a2 in [4, 19], 9 certified tuples
theorem c9 : mainCheck2 103 4 4 16
    [0x18d18500008d08500004e03900018e08e18708718c08c1850850ac00007600009609508b0ae0a608609a092,
    0x19e09e08a0000360000a60860960ae08c09509a092,
    0x0a709f08d09a095092,
    0x0a60ad08c09b0a3095,
    0x0a108e09c095093085,
    0x09109808f09c0ac0a1096086,
    0x099093097092096087,
    0x1a20a209000006b00009708f0990930860a109f,
    0x0ac09a09709608f08e0ad0920b1098089094085] = some [] := by
  decide +kernel

-- p = 103, a1 = 4, a2 in [20, 51], 3 certified tuples
theorem c10 : mainCheck2 103 4 20 32
    [0x0970940870a40890a109f0af082,
    0x09109008d0980970a0,
    0x28208238d18d08900038218228d08d1890000650320001860860b018b08b19909919609618508500005600008f08e0860a40970900b20850af082] = some [] := by
  decide +kernel

-- p = 103, a1 = 5, a2 in [5, 22], 21 certified tuples
theorem c11 : mainCheck2 103 5 5 18
    [0x1820820ac00005c00009708f08b0b009908409a092,
    0x09a0a209808f0a709d085,
    0x09a0990b30a9090086,
    0x1820820ac00004c00008e0b109708609c0a0095092,
    0x09109008f08508e09d,
    0x09709008f08e09d087,
    0x08f08e0a609a0a4087,
    0x0910b00a109409a085,
    0x0990ad0a109409a085,
    0x0840a609f09c09b095,
    0x0940920a5099090084,
    0x09909b09409c090084,
    0x09c09a0a20a00a9084,
    0x0910900a30960a5085,
    0x09408e085093091090,
    0x09d0940900870920a7,
    0x09d09409b09c091086,
    0x09808e0a60860a309c,
    0x09a09408e0a70a5085,
    0x09308509a09408e0a7,
    0x09c09808409108f0a4] = some [] := by
  decide +kernel

-- p = 103, a1 = 5, a2 in [23, 51], 0 certified tuples
theorem c12 : mainCheck2 103 5 23 29
    [] = some [] := by
  decide +kernel

-- p = 103, a1 = 6, a2 in [6, 26], 25 certified tuples
theorem c13 : mainCheck2 103 6 6 21
    [0x0900950a709408e08508b0b1083,
    0x0a508409e0b009509a083,
    0x0950a90a60a00a808d084,
    0x0970b009a0a40870a108f,
    0x18308308b0000540000970930890a509008c0b108509d095,
    0x09508308609a0a409e0b008c,
    0x19209208b00006c00009908c0830b409a08508e095,
    0x0920950ab0a00a8093084,
    0x085095099094097098,
    0x09309d0ad0940a709808e084,
    0x0910870970a009a0a4095,
    0x0940960970a008709f,
    0x09a0a20a609d0a1087,
    0x09a0a20a008f08e087,
    0x09708709a0a50a1096,
    0x09909708a09109509d,
    0x09b0a009309608d090,
    0x09f0990870950a50850970a90a3089,
    0x0860840950960a60a00af083,
    0x09509108609808f08e,
    0x0b10a10a409808b0b008f08c,
    0x1910910a200006f00009d08f09b0950980920850a6,
    0x09100019100002b01800018f08f19109118308318a08a18508508600003e00009509308708e09b0b00840a5097,
    0x0900a708b0b10a409d08e095084,
    0x09c0890a409e08f08e] = some [] := by
  decide +kernel

-- p = 103, a1 = 6, a2 in [27, 51], 5 certified tuples
theorem c14 : mainCheck2 103 6 27 25
    [0x09408d0a608f0a009f,
    0x09a0890a409e08f08e,
    0x0b20a409d09e0960900a3089,
    0x0900880a70a209d0a6,
    0x09b0a80950a908a0890a3] = some [] := by
  decide +kernel

-- p = 103, a1 in [7, 7], 16 certified tuples
theorem c15 : mainCheck 103 7 1
    [0x0970ad0950a709408f083,
    0x0a809909208909b08b09e0a30b1083,
    0x0a509409109a08c0b0092083,
    0x0950a10a9097090084,
    0x18b08b08500003a00009a0a908309308f0a3094,
    0x0980ad0960a508508f094,
    0x0980840950a609c090,
    0x0a209c08409b09608f,
    0x0930a1098092091095094083,
    0x09208709409b091095,
    0x0a209709f08609b095,
    0x0990980aa0910a10a2086,
    0x08308809c0930920b008e08b,
    0x0980970a70910990a208f09c0a1084,
    0x18800008800007e0020001a80a819c09c19909919709719209209000007d00009609209409c09509308608b09e,
    0x18f08f0910000370000a909908209509c09709008b0920a1] = some [] := by
  decide +kernel

-- p = 103, a1 in [8, 8], 19 certified tuples
theorem c16 : mainCheck 103 8 1
    [0x0980a109508509409a,
    0x09209708309509b096,
    0x0900a009508309409a,
    0x0900ac09c0a60a409408f085,
    0x2ac0ac38e18e0a10003ac1ac28e08e1a100004f01900018f08f1a90a909318208219109118e08e00005700008f0ae0920a609008e0ac085083,
    0x0970840a50a109409a,
    0x09309409b097084090,
    0x0940b308509f099092,
    0x0940b009608608e092,
    0x09e09c099096092083,
    0x09209309a09e096083,
    0x08e0920aa09e0a4083,
    0x0920a009a08c090096,
    0x0a70990840a3090091,
    0x18918800008908800007804100019a09a1830831860861850850ad00003800008c0b209709a087091090,
    0x0ae0a709708a0a40a109309a083,
    0x0910ab0870ac09a085097,
    0x09109208c0a5090098096,
    0x09308f08b099092098] = some [] := by
  decide +kernel

-- p = 103, a1 in [9, 9], 9 certified tuples
theorem c17 : mainCheck 103 9 1
    [0x18700008700007e0090001900901830831880881860861850850000760000ad09009209609108f0890a70a3,
    0x09308909408f0a7098,
    0x08308e0930980a708f,
    0x08e08a09b09609408f,
    0x08708300018718300006103e00019209218b08b1840841830830ab00005e00008f08e0880b1095086098094,
    0x0900850a009908f08e,
    0x09209908508f09409a,
    0x09d09209909508e084,
    0x09608f0ac09c0a5084] = some [] := by
  decide +kernel

-- p = 103, a1 in [10, 10], 8 certified tuples
theorem c18 : mainCheck 103 10 1
    [0x08e09b087094091095,
    0x08609a08e096092097093,
    0x0930920a7086091095,
    0x0b40a50a30a409509d084,
    0x09409909d08e0ad087082,
    0x18c08c0ab0000580000820b40a5093083098094,
    0x18c00008c00005402700019109118e08e1980981890891880880840000760000a708d08f09308308e0ac08209d,
    0x0a308e0a50930a80960990880950b3085] = some [] := by
  decide +kernel

-- p = 103, a1 in [11, 11], 11 certified tuples
theorem c19 : mainCheck 103 11 1
    [0x09a08c0a50990af095091087,
    0x09d09a0a90910a109c087,
    0x0a30980860910b20940a009a084,
    0x08509908f0a609209a,
    0x1840840890000360000830950b208c0a60a0091,
    0x09709809e08309b095,
    0x094095092097089091,
    0x097094095092089091,
    0x0970a80a30930830a5,
    0x0930a50a3084097095,
    0x08809f08f0a40a0094] = some [] := by
  decide +kernel

-- p = 103, a1 in [12, 12], 10 certified tuples
theorem c20 : mainCheck 103 12 1
    [0x09a09809208f08408e0990950af09f0860b2082,
    0x0970920950a10af086082,
    0x0950a209f0ac08608a091,
    0x08e09b0940a50a1087,
    0x18f08f0a200006d0000b00980950940ac08308b0a6,
    0x0930940a208b095090,
    0x09808e0930840a509c,
    0x09608409508e09b094,
    0x09508c0a509609b094,
    0x08709309109809008f] = some [] := by
  decide +kernel

-- p = 103, a1 in [13, 13], 8 certified tuples
theorem c21 : mainCheck 103 13 1
    [0x38218218638518500028208208628508500004e0190001830830aa18c08c18908919a09a1820820000560000970a10910a409a08309208e0b2082,
    0x09208f08e08b0b309f09b087,
    0x0950940a109b09e087,
    0x0b40870a00aa09e09f086,
    0x0a208609409b09e091,
    0x0930a50a90820a208e,
    0x09708709409b095091,
    0x0a70a208d09008f08e] = some [] := by
  decide +kernel

-- p = 103, a1 in [14, 15], 19 certified tuples
theorem c22 : mainCheck 103 14 2
    [0x38518518638218200028508508628208200006804d00018e08e19409418308318c08c18908900002c0000a109209e0910830930b408b0a408e,
    0x08e0b20ac0b30a1083,
    0x08209309f0a009c09d,
    0x18808808900003c00008e0840b30a7096082099091,
    0x18600008600006800d00019009018208218c08c18908918308308800006c00009d0900850950ab08a0a10a0,
    0x08e0820940a60990a1,
    0x09008e09d08d092098,
    0x0a609809108a0a1099,
    0x08e0940850a60a0091,
    0x08d08500018d18500006103c00019309318c08c18408418308308900005c0000830ab09c0a6085099091,
    0x28b08b00038b18b00002c0160001a10a119509518e08e18c08c0b400003f00009f09609209b0940910b0082,
    0x09c09a09f09909d09009e0a9091087,
    0x08f09e0970a1090082,
    0x09f09709109808b08f,
    0x09109b083097094090,
    0x0990920a40980a2082,
    0x09909009f09808b08f,
    0x09f0900820910980b10a008f0a2089,
    0x09408f0a509008709f] = some [] := by
  decide +kernel

-- p = 103, a1 in [16, 17], 19 certified tuples
theorem c23 : mainCheck 103 16 2
    [0x1870870b400003f00009508e09109c0990960930b0082,
    0x0960900a5095092082,
    0x0940830a7096099097095092082,
    0x1a10a10b200001f00009d09f0910950920b0082,
    0x0950960a00b3092083,
    0x08f0aa08a0a309f08e,
    0x0960ab09709108e083,
    0x39819809128308300029809819138318300005c01600019d09d1890891850851b10b119509500004f00009d09e08f08e0aa09c09f083082,
    0x09009c09908f092083,
    0x09109b0950930920850b3083,
    0x08e09709009908f09409e082,
    0x0820920af09509d086093,
    0x0820a409e094093090,
    0x09509f0930aa08208608f,
    0x09109509d0860930ac084,
    0x09a0a90a60a309c082,
    0x08e0a20aa09c0a9082,
    0x09709309e0a1096083,
    0x1870870b400001f00009609109f0940a7095092082] = some [] := by
  decide +kernel

-- p = 103, a1 in [18, 20], 16 certified tuples
theorem c24 : mainCheck 103 18 3
    [0x09209708b099096094,
    0x09508c00019518c00003701a00019f09f19509518408418708708a0000300000910840b309a094083097093,
    0x08309708f09a098091,
    0x09709a09609408b09c,
    0x09909008909d093091,
    0x0820a408e09109609d,
    0x08f08e09e084097095,
    0x28a08a08728308300038a18a18738318300002d0080001820820ad18308318a08a18f08f18908900002c00009809909109208f09a0aa08e0a5089,
    0x0920950a60990a50980a4087,
    0x28a08a28208200038a18a38218200003d01800019109118908918708718a08a18308300002c0000840ab0a409909208509a0a508e,
    0x0850980910ac09409a0a608a,
    0x09e09808f08e0a0087,
    0x09208f0a20890a009e,
    0x09e0870a309108f099,
    0x18a08a0ab0000560000900830b00820a10a50a9087094,
    0x0a40990b10ac09a082] = some [] := by
  decide +kernel

end LR8

theorem solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 19 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 23 with hc | hc
    · exact LR8.leaf LR8.c1 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c2 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · have ha1 : a 1 = 1 := by omega
      rcases Nat.lt_or_ge (a 2) 12 with hd | hd
      · exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 14 with hd | hd
      · exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 23 with hd | hd
      · exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 27 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · exact LR8.leaf LR8.c16 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 10 with hc | hc
    · exact LR8.leaf LR8.c17 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c18 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 12 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 16 with hc | hc
    · exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 18 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
end ChildH3

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
