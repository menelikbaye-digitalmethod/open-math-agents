import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
