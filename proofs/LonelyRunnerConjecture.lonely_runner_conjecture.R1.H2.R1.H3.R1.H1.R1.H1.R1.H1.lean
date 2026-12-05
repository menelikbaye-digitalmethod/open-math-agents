import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
