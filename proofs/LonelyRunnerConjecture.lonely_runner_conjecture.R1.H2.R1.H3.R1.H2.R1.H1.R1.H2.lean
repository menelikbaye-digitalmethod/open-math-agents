import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
