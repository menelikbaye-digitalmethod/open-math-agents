import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
