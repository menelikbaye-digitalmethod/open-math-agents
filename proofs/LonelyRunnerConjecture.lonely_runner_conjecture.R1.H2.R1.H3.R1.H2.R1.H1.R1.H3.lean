import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
