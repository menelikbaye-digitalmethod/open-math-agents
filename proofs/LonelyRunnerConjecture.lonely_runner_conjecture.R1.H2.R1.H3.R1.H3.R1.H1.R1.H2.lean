import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Eight lonely runners: the prime sieve on 67 (a1 3..33), 71 (a1 1..35), 113 (a1 1..3)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 67, a1 = 3, a2 in [3, 19], 365 certified tuples
theorem c0 : mainCheck2 67 3 3 17
    [0x19d09d00000018808818508519409418d08d18a08a19d09d00007c06c00009508e09b09409709108c08509f084,
    0x09109b09008c09508f09f085,
    0x09e09208c09508f085,
    0x09e09109608c0a109409508f085,
    0x0a10910960a009409508f084,
    0x09108c09b09509009408f084,
    0x19409418d08d1890890a200000019509500003c01c00009a09708409f09509c08a086091,
    0x09909509408b0a009b08708e084097091,
    0x19d09d00000019d09d19409419c09c19909918208218d08d00007c03c00009708408809f09609b08b085091,
    0x19d09d00000019c09c19409418d08d19d09d00007c03c00008c08b09808908f09e084091,
    0x19d09d00000019d09d19409418b08b1950951840841870870a200007c03c00009608c09909508b08509b084092,
    0x19d09d00000019409418d08d18a08a1870870a200000019509500007c03c01c00009508a09708e09f08909b086091,
    0x19d09d00000019409418a08a18408418708719d09d00007c03c00008c08709f09708b086092,
    0x19d09d00008900018900007304a00018f08f18a08a18408418708719d09d00007c03c00009608b09809509408c08509b084091,
    0x19d09d00000019609619409418a08a1870870a200007c03c00009e09808c08f09409f09708b085092,
    0x19509500003c00009208a08709708c09608f09e091084,
    0x08d08c08508a097092,
    0x09d08f08b09609c09209f084,
    0x19d09d00005c00009808c08509e08f08709f08408b097092,
    0x19409418e08e18708700000019509500003c01c00009808b09508a08909f08609c084091,
    0x08d08c09a09e091084,
    0x0a008b09609c091084,
    0x09d09608c08b09809e08d097091084,
    0x19509500000019d09d18508519409418a08a18708708200003c01c00009708408508c09409808a09b087091,
    0x09509808d09409b08c097084091,
    0x19509500000019409418d08d18a08a1890890a200005c01c00008309b08609809408d09109f084,
    0x19409418608619509518a08a18708708200000019509500000018c08c18d08d0a109a08a08300005c01c00700009008c09b09309708d09408509f084,
    0x19409418708719509518d08d08200000019509500005c01c00008308e09708a09c09109f094086,
    0x19b09b18f08f18e08e00007c00008d09d09e09809109709608c084,
    0x39419408519d09500029409418509d19500005c03c00018408418508509f09608c00006100008b0a209209e08d097084,
    0x08f0a008c09308508a092097,
    0x09809509f09209b08c097091084,
    0x08e08508b0a009208408c097,
    0x09f08508409808a08708e09509c086091,
    0x0a008b08a08708e09a091,
    0x09609f09b09e091085,
    0x09609409209e08f085,
    0x08708e08c08b098091,
    0x08c09509b09209e085,
    0x08d08b08508c098091,
    0x08d08609708409a09209e08c085,
    0x08d08b08c098091085,
    0x08d08b09108c098085,
    0x08b08c09809108f085,
    0x09609d09f09e085086091,
    0x08b09209e08508609808f,
    0x08e08b09209e086085098,
    0x08708d08a09308c09a091084,
    0x08d09709209e09f085,
    0x08608a09909f09208508f,
    0x09609209409e08708508f,
    0x08a0a109d09f098084,
    0x0a009108b08409308c085098,
    0x08508a08c08d08b084098091,
    0x08b09d08c09a091084,
    0x0a008b09509c091084,
    0x08d08a08b08c098091084,
    0x08e08508c08a098091,
    0x08b09d08c098091085,
    0x09f08809209308409408e098,
    0x08c09509c09409009f085084,
    0x08d08408a08c08509109f086098,
    0x08d09d08509e09709809109508c084,
    0x18508509f09508c00006100009208a09409308e098084,
    0x0a008a0a109c09509109d085,
    0x09208d09409308b09008c09a091084,
    0x08d08b08a09f09108c098085,
    0x08b09e08608409809108f,
    0x08f08c08b09a09e091084,
    0x08b09e08d09a091084,
    0x09209409e09808f084,
    0x08e08708509f09109e08408d098,
    0x09209409d0a0098085,
    0x09209609409e08708f,
    0x08b09808a09909108f085,
    0x09909409e09108708f,
    0x08b08508608a0a208408d098,
    0x08b08508609209e08409708f,
    0x08b08a0a209708f084,
    0x18608618508518308309c00007600009f08808509709409e08409808f,
    0x09908e08309809d09609109408f08c089,
    0x08e09f09a09008408f094,
    0x09c08c09608809208d09f095085094,
    0x09d09108d09808e09508f090085,
    0x18a08a19909900000019d09d00007706c00009b08709909e08f08608909108e09409608c,
    0x08e09808c08209108f08909e086,
    0x18b08b09900003700009b08c09908f08709e09708e092089,
    0x19a09a18a08a09900003700009b08909808f09108e09609708c094086,
    0x18208218a08a00002c00008e08909a08a08709208f08d09608c09e086,
    0x19d09d00006c00009e08409809508f09108e09409708c086,
    0x19c09c09900000018508500007701e00009e09b09808a09208f08c096094086,
    0x09108408e08c08d096,
    0x08a0a10840870a008608c094096,
    0x09208e09f08408d096,
    0x08d08808609b087096094092,
    0x08b09a00006f00009b08508d09608f09409f091087,
    0x09b08b0920840a008e087097,
    0x08e08a09109808709408f,
    0x08a09809308709408f,
    0x09b09308709f08609609109509e08e085,
    0x09a09809608c09209e09508e085,
    0x08b08509108e09808c095086,
    0x18508508800000e0000a108809e08d08f09808c095085,
    0x09809008a09608d08909309409d095085,
    0x09208d08e08f08c085098,
    0x0a009108f08c098085,
    0x19509518e08e18c08c18a08a18308309900000018c08c0000001850851950950a009008409400007707302900009a08609609f09508909208f08e085,
    0x09208408d08f08e098,
    0x09108d08f08e098085,
    0x09108d08f09808c095085,
    0x09509409109e08f085,
    0x19a09a00003f00009409009b09108f08e09e087084,
    0x09509409109e08508f,
    0x09409e08509b08f086091,
    0x09b09009d08c09409508d084,
    0x09e08f09b0a1086085098,
    0x08d09c09e08e090098084,
    0x08c0a0087089096092094,
    0x09708d08809609208709d085094,
    0x08409c08c09208f09f095085,
    0x09308d09609d08f089090084,
    0x08e08d08808409b087096092094,
    0x09409309c08f09108408e098,
    0x09408a09a09809f09009508c085,
    0x09c09609108f09d085,
    0x09909009509c09409709108e085,
    0x09608c0920a009f09508f090085,
    0x09f09c09b09308908709209409d08e09608f085,
    0x09309608d09008909508f08509d084,
    0x09109b09508a08d09d09708f090085,
    0x09c09008909108f09d095085,
    0x18f08f00007900009b08b09c0840a108e085098,
    0x08808a08b096094092,
    0x08a08f08c08409309d087096094,
    0x09b08b08a08509609308f,
    0x09509b08908609309e08408f,
    0x08509d0870a008d086094093098,
    0x0940a209b09009508f085,
    0x0950a008709308a09809408f085,
    0x08608b08a09609308f,
    0x08b08a0a209608508f,
    0x08808709909409e09308508f,
    0x09508f09b093094085,
    0x09508809308f09809408d,
    0x08e08b0930880920a0085098,
    0x08b09c08709509409b09209308f086,
    0x09708c08509309a08f08e08d094095084,
    0x08a08f09b0a2086087097,
    0x08d09708f09b090091084,
    0x08f09b08b085095093094,
    0x08a08f08408e09b0860a1085097,
    0x19209209c00002e00008d08809d0840940a008e097098087,
    0x09508409009309809208b083,
    0x09709409309808509509208c08308f,
    0x08a08908209208b09009909409b085,
    0x09309208b09509b084,
    0x0a209909108a09809b085,
    0x09f09309809408a08509908f,
    0x09308308d09708709908c08509e084092,
    0x09609f08609e08f08b083092,
    0x0a109f09709109008408809409808d093092083,
    0x08c08d0a109208f093097084,
    0x09a08809e08f08b083092091,
    0x09b09508509f08f08b083092091,
    0x09a08509e08f08b083092091,
    0x08609709f08f08b083092091,
    0x18208200007000009308f08d08809f091084092,
    0x09808509308f08c08709e09d09909208b083,
    0x19a09a08a00006b00008d09509208508b098090091093084,
    0x09e09608809c08b098091090084093,
    0x09108c0a109808808f,
    0x09209409d098093084,
    0x09a08c09509208809e09108f084093,
    0x19a09a08a00003b00009208c09509108408f093,
    0x09809209409308f084,
    0x0890a009808509109308b099090084,
    0x08a08c0a008b097084,
    0x08909409008b098093,
    0x08b09809409308708f,
    0x09508f09e094090085092093,
    0x08d08508b098092093,
    0x09708809409209308f,
    0x09e0910a109708f084,
    0x08c0970910a109309808808f,
    0x0a208f08e08d08808608209609409d085093,
    0x0a209d08708509609108f093,
    0x09309109e08f092085,
    0x09e08c084098090093091,
    0x09508b098090093091085,
    0x09209e090093085091,
    0x09e08408f095090085093092,
    0x08a09d095090085093091,
    0x08708e08b08c098091,
    0x08e08a098093085091,
    0x08d08b08508c098091,
    0x09f08a09309208608e098091,
    0x09809e09309208f085091,
    0x09808a09509f090093085091,
    0x08d08c08b099091093,
    0x08f09a09108b083093092,
    0x08d08b099093091085,
    0x08b09609b093085091,
    0x08d08a09a092085093,
    0x08509108b09a08f084092093,
    0x09a08809408f092093,
    0x08d08c09709209e085,
    0x08709209008b098091093,
    0x09008e09408f084098093091,
    0x0930920a209509c085084,
    0x08c09208b09509c084,
    0x08b09d098093091085,
    0x09209e09d085093091,
    0x08b09d098093085091,
    0x19b09b08509e08700001200009209809608809109308f,
    0x09508809409309208f,
    0x09208808509909308f091,
    0x09609f08708509309108f,
    0x08408d08b098092093,
    0x08d09708c09f08a083092093,
    0x09708809409209308f,
    0x18d08d00006f00008e08209309908709708c09209b094085,
    0x0a109408509109009609508f08a08909b087,
    0x18c08c08d00006700009809308c09709208e09b09408f085,
    0x08309109308d09208a098090,
    0x09308a09608f089094090,
    0x08f08609108d09808a095090,
    0x09608f08909408a095090,
    0x19809818b08b18508518908918308318208200000019509500003803700008e08309308509809408a08f09b086,
    0x09709009b08f08e095094084,
    0x09008209c09209608a086,
    0x08f09b09009108e08608a096,
    0x09309209008208a09109c094086,
    0x09008c08808b08a08f09108409c089096,
    0x19709709900003b00009108e09709608c089090094,
    0x09209109c090086094,
    0x08d08708909c08609008a096,
    0x18c08c08e00006b00009a09508e09008309609308d09b091089,
    0x08509c09108f09308d089096,
    0x0a108708408d09609008a097089,
    0x09c09808808c09608d097090089094,
    0x09f09008409208f08a097,
    0x08f0890900a108608a096,
    0x08e08c08309f09608d088,
    0x0a109909409008f09508608a09f091092087,
    0x09e09608c08209909008509b09508b09108f087,
    0x09509608f09308e098086092,
    0x18608609b00000018408400005603a00009d08509c09108b09a08e096092094090087,
    0x19d09d18708718508518208209f08600005600009508509109d09008b099087,
    0x08a08808708409409d089097090,
    0x19509518e08e18c08c18a08a08d00000018c08c00007707300008908608f09608e08409809208b093,
    0x09208409d08f08e089098093,
    0x09108608509009e08409409208f,
    0x18e08e00005700009109e09808a09308808f,
    0x08508f09e08b098088092,
    0x08c08a08e09309008d088092098,
    0x09709009c08709408f,
    0x08b09d09c098090084,
    0x08d096092094084090,
    0x08409509309208f090,
    0x09109409c098084090,
    0x09608509209308f090,
    0x08a09809409008f084,
    0x08808b095094093092,
    0x09109308709409008f,
    0x08e08d08a09708f084,
    0x09908608309c09008409108f,
    0x09008809c08209408b08909d091085,
    0x09008e08a09809408f,
    0x09408709b09509108f09008b085,
    0x09909d08d08909708309b08f084090,
    0x09809409109d090084,
    0x08a0930a008508908b097,
    0x19809818c08c18b08b1880881830830a100000018808800006c06a00008a08908209808809c09008f094,
    0x09808d08c08609309d08909c083094,
    0x08608b096094092093,
    0x09309d087094091090,
    0x08608b096094092093,
    0x08a08508809a09d08b083091,
    0x08908609e09109008a09309208b096,
    0x1950950a200003f00009709309108509e08f08c082,
    0x09c08609208f08909e09409008c082,
    0x09608b09f09508309308a08f08909209009c085,
    0x09508809608e09d08f08409409e086,
    0x18308300000019d09d19709718f08f18a08a18308308b00005004f00009e08809d09708909109408a08f084090,
    0x08f08a08309d08409409e091088090,
    0x09509209b09808908308809708a09d094093090084,
    0x09808808608509b09308c09d08a082094,
    0x09b09809c09309d089094,
    0x0820a000007b00009108709d09308d09709008f084,
    0x18c08c00000019509518e08e18c08c18b08b18308308d00007b07300008908609009e09608e091085093,
    0x09809709309b09209e085,
    0x09708409009409208f,
    0x08409209e08d09808509108f,
    0x09708409b09308b08209208f,
    0x19809818e08e18c08c18b08b00000018c08c00007b06b00008809708c09109508a092086093,
    0x08408c09609308f091,
    0x08709208f09108c098,
    0x09209509309008f09809108c088,
    0x09009208a098093085,
    0x18308300000019509518e08e18c08c18b08b18308308d00000018c08c00007c07b06b00008608f09d09608c091085093,
    0x09509208b098091090093085,
    0x18c08c00000019509518e08e18c08c18a08a18308308d00007b06b00009409608f09509108e093092086,
    0x18c08c00038c18c00028c08c00006103b00019009018f08f18a08a18308308d18c08c00007b05b00009409b09109509309208b089085,
    0x19509518a08a18e08e18c08c18308309900000018c08c00007b03b00008c09f09708909009308f09208b087,
    0x09709c09e08409308f,
    0x08c08b09708a098086093092,
    0x09e09208b09c09108e082090,
    0x09208509e08708409109c082090,
    0x09e09208f08c082093091090,
    0x09808f09208b082093091090,
    0x18708700006e00008f08d08308c08409c091090092099093,
    0x08409608b09508f092090091093,
    0x08409209008b08d096093,
    0x08808b095094093092,
    0x09a08b08409608f092090091093,
    0x08808b096094092093,
    0x08808b096094092093,
    0x19d09d08700005600009d09709409008508409909109c09308d083,
    0x09808509a09e09009209408c082,
    0x09d09b08c09808f091087085,
    0x08f08c09709409d09009c085,
    0x09408a09809309009c085,
    0x09809709409d09009c085,
    0x09309009b09208a09708c09e08209c085,
    0x19209219109118c08c18b08b18408409809000003d00008d09208b08c09f09708f093086,
    0x19709700000019b09b18a08a19709718508519209200007f07d00009908d09b08e09609c09108f084,
    0x1a00a019e09e19609618208208300000018b08b00005803f00009f09908509808f08c0950a1093092090084,
    0x08c08709d08908f09109c090084098,
    0x08f08709108e098090,
    0x09208f09109c090084,
    0x09309208f09d087089090,
    0x08708d096090092094,
    0x08708d096092094090,
    0x09208f09109c084090,
    0x18a08a09700000018c08c19109109500001f01b0000930a109108f092094087089090,
    0x09309408f09809208b089084090,
    0x09109409309009f08f08b092087,
    0x09209b09308f091084,
    0x09f09908609508f09209309108e090084,
    0x08408c09608f093091,
    0x09b09008409609308f091,
    0x09308e09609e087091090,
    0x09308709108c096094,
    0x0900920a00a2087085098,
    0x09209b094087091090,
    0x08f09c098087091090,
    0x0a009309609e087091090,
    0x09c09708f091084090,
    0x09c09309808f087091090,
    0x09909f09c09509309208b089085,
    0x09209c08f091090085,
    0x08d0850a209a08909309509208709109f086,
    0x19009008c00000018a08a00007902f00009309208d09408f09f09d09109708b089085,
    0x08809809208e09108d095094,
    0x09b08d08a08908b09209409f095091090087,
    0x19c09c00007a00009f08d08609908f0a1097089093090091085,
    0x29509509e38b18b00039519519e28b08b00007d04100018b08b18e08e08519709719309319209200003d00009309209008c08a09809608d08f084,
    0x08909d09808d09209b08f084,
    0x08808b095094093092,
    0x08808b095094093092,
    0x08a0980a209009a09108f084,
    0x09308e09909b09108f084,
    0x08608b098094092093,
    0x0950880900840a208309208d09409a09f086,
    0x08608b097094092093] = some [] := by
  decide +kernel

-- p = 67, a1 = 3, a2 in [20, 33], 0 certified tuples
theorem c1 : mainCheck2 67 3 20 14
    [] = some [] := by
  decide +kernel

-- p = 67, a1 = 4, a2 in [4, 16], 458 certified tuples
theorem c2 : mainCheck2 67 4 4 13
    [0x09109f08509508e08c,
    0x09109609409508e085,
    0x09f09d08508409409108e08c,
    0x19b09b18508518408409d19409400000019b09b18508518408409d19409400006a06600008709e09908408e09108c,
    0x08e08a099091098085,
    0x08c0a109f08509508e,
    0x08b0a109409508e085,
    0x08a09f08809108e08c,
    0x19f09f18908918508519d09d00007600009508f08a09108708e0840a008308c,
    0x0860960a109908309508e,
    0x19409409d0000560000a10900850840a008908e09e08308c,
    0x09909508809108e08c,
    0x09e09109609f08808308e,
    0x18918400008908400004e03900018a08a18508518908918408409d00007600008f08e08709f08a08509208c,
    0x09909508909108e08c,
    0x19409409d00003600009b09408f08a08509608909208e08c09f084,
    0x18808818508518408419409409d00003600008608a09f08808e09108c,
    0x09909e08809208e08c,
    0x19409409d00007600009b09809a09509108e08c0a0084,
    0x0920970a008509508e,
    0x19409409d0000360000870a008a08508e09108c,
    0x1a00a01880881850850a209d00003600008509708a09208c08808e0a0083,
    0x08a09109709f08808308e,
    0x19409409d00007600009908409b08e09508509208c,
    0x09a09108609809508e,
    0x08a09208808909609f08308e,
    0x19409409d00003600009908408f09e08808e09108c,
    0x09908a09809209709408808308e,
    0x19409400007600008b08e09709108508a0a009508f08c083,
    0x09a08509509208e08c,
    0x09909408509509f09608809108c08e,
    0x19409400003600008d08a0920970a008e095085,
    0x09a09e08809108e08c,
    0x18808818508518408418708700000018508500007605600008b08609b08e09508509f09709208c,
    0x08f09f09108d08e08609409209808a,
    0x09f09309908e08a092097084,
    0x08a0990a108408709808f,
    0x08a09308708c09408f,
    0x08a09309709408f084,
    0x0860a109909108509809508e,
    0x08409509108e09a08309e08608c,
    0x09509d0a009e08608c,
    0x0a109009f08609709e09408c08e085,
    0x09409109809508e085,
    0x09e08a0970990a108e085,
    0x09b09a09209e08c085,
    0x09909509208f08c085,
    0x08b08a0990a108f085,
    0x08709e09208609508e08c,
    0x09509b09e09108c085,
    0x09409108c08509508e,
    0x09409109809508e085,
    0x08a0840a109909108509808f,
    0x09109f09709408509508f,
    0x09408e09e09208608c,
    0x09409209e08609808e,
    0x09409108609809508f,
    0x09909709408b0a109508e085,
    0x09109e09508f08c085,
    0x08a09909109808f085,
    0x09409209508f08e098085,
    0x08a0910970940a008e085,
    0x09909208c08509508f,
    0x09209609f09508f085,
    0x09108609809409508e,
    0x09408a08c08409f09509109a09708508e,
    0x09609509408e08f09808c091099084,
    0x09409209e08508609808e,
    0x09408b0a109508f085,
    0x08b0a109409508e085,
    0x08a09909109808e085,
    0x09409209508f08e098085,
    0x19309319d09d0a200001c00008408a09a08608b0a109508508e,
    0x08f09909209e086085098,
    0x09b09a08509309009509108a08c09f084,
    0x09f09209409d098084,
    0x09508509a08708e08a091098,
    0x09108709809509408e,
    0x08e09909108c09f084,
    0x09108c09409d09709508f084,
    0x09509208a09409309808e084,
    0x09309f09809408f084,
    0x09d09509309408f08a083097,
    0x0930a009608509508f,
    0x09408508609209e08409708e,
    0x09a09e09809309709408f084,
    0x09f08a09409109509708f084,
    0x09408f09f0860a0097085,
    0x08609609908b09208e,
    0x09108e08c0a0084097,
    0x09608608a09a09508709108e,
    0x08a08309f08f08808409e08509108d08c,
    0x09b09909508408d09108c,
    0x0a109909508508b09108c08e,
    0x09609f08b08809108e,
    0x09a0a108509508e08c,
    0x09a08b08809108e08c,
    0x09808608b09208e08c,
    0x09808b08909108e08c,
    0x0a109808509508e08c,
    0x09808b08809108e08c,
    0x0a109808509508e08c,
    0x09109709608e08c09f08d087,
    0x0a109608609408e08c,
    0x09709608908f08b091,
    0x0a209709f08609408e,
    0x0a109308a08b08609709f08308e,
    0x18c08c0a00000710000970a208609608e09508c08d083,
    0x0a109709808e08d094086,
    0x09808a09109f08e08d087,
    0x09508d08a08509208c097,
    0x09208e09508b08c09809108f085,
    0x09408d08709e08e09108c099097085,
    0x19009008900001e00009709308d08c09f08a09108e087,
    0x08d08c084097099091,
    0x09609108b0a109508708e,
    0x08b09509a09108708e,
    0x08509e08a09508d08609308c,
    0x09b08e09109f09e08c085,
    0x09309e09508f08c085,
    0x09108f09709f09e085,
    0x09808909509208f08c,
    0x08e08b09109f09e08508c,
    0x09108f08608409509309909708d09e085,
    0x09508d09309408f08a083097,
    0x0940970a109608e08d08b083,
    0x0920a009e08d08708f08c,
    0x09508d09e09f08508c,
    0x09509008e08b09f09408d08c085,
    0x08809309509408e08c,
    0x08d08a08b08c084098091,
    0x08e09909809308508c,
    0x08d08708e09808a09108c,
    0x09108508c09509408e,
    0x09108c08709509808e,
    0x09208709809409508e,
    0x09408a08c0a208b09308d084,
    0x09e09208a09108409b09308d09408c085,
    0x08b08908e08d0a209708a083,
    0x08c08a0a109f08908308e,
    0x08a09f08909108e08c,
    0x09409008508408f08909d0880a008308c,
    0x09408a0850910890960a008308e,
    0x08e0900a009e08908308c,
    0x09909e08909108e08c,
    0x19409409d00000018f08f18508508600006a04a00009d08b09108908509609f08308e,
    0x09909508e08508a09208f09408c,
    0x08a09f08909108e08c,
    0x09908a09b09409209608d08e0830a1089,
    0x09408909f08f08a08609509108e08c,
    0x09a08a09408909208e08c,
    0x09e08c09508f0910830960a0089,
    0x09d0830970a008909208c08e,
    0x09d09908308508a08f09409108e08c,
    0x09708f08909d09408e0850a108c08a0880a0083,
    0x08a09109709f08908308e,
    0x08a09208f0950a008908308c,
    0x08a09609108c09f08908308e,
    0x18208218a08a18608600002a00008b08a08509208909609f08308e,
    0x09408f09108e08409a08809e08308c,
    0x09909e09709208d08908308e,
    0x09608a09f0a008b09b0a1089083,
    0x08a09a08409409208e08c,
    0x19409409d00006a00009e09409909608408d09108c08e,
    0x08a08e08d08f0950920830960a0089,
    0x09a09e08909108e08c,
    0x09d08609609908409b08e0890830a109408c,
    0x0a10a009808608d08e094,
    0x09909109008f09d089083097,
    0x08a09108c09f08e084,
    0x08d08f0990900a009508e084,
    0x0a108f09f087098094,
    0x09809308a09408f0000190000920a009708408e,
    0x09109008e0a0087098094,
    0x09109509608f08708d09408e,
    0x0a108508608f09408d08e,
    0x09409c09108708d08e,
    0x08f08a09108708d08e,
    0x08408e09a09308c094,
    0x08509508a093097094,
    0x09b09309d087098094,
    0x09b0a008f0990a1087098,
    0x08e08a09108709809408f,
    0x08a09308709809408f,
    0x09b09308708c09408f,
    0x08a09a0860a108b08308e,
    0x09608909109a08d09408a09008e,
    0x09609409508508f08e,
    0x08a09108708d08f08e,
    0x09d08c08b09009f08508e,
    0x08a08609008e09f09e08508f08c083,
    0x09e08a0970990a108508e,
    0x09a08609209e08508e08c,
    0x09a09209e09808c08508e,
    0x08a09f08909109808e,
    0x08a09a0a108508e08c,
    0x09f08a0940a1098085095,
    0x09408a09a0a109508608c,
    0x09409208e09e08608c,
    0x09409209e08609808e,
    0x09e08a08c0900a0085095,
    0x0a109e09908d09709208b0900a008508e,
    0x08b08a09009a09809208d085095,
    0x08c08a09009f089083095,
    0x09908a09f09209508608c,
    0x08a0920960a0085095,
    0x09908a09a09108609808e,
    0x09a08a09408b0a1085095,
    0x08c08b08a09a0a108508e,
    0x09a08a0990a109808f08e085,
    0x09409a089091098095,
    0x09008908508408e09d09108709608c094,
    0x09009d08908308d09408e,
    0x09008509109a08308d09408e,
    0x09d091089090098095094,
    0x09909708a0a1084095,
    0x09909009f09d09408b0a1084095,
    0x09008909f08c08a08308e094,
    0x08a09709309808408e094,
    0x09a0840a00950830890a109008a,
    0x08e0870850970a108609408d09008a,
    0x09b08a0940a1098095085,
    0x09109808509508f08e,
    0x09109809508f08e085,
    0x08a0900a009508f085,
    0x09009409508f08508e,
    0x09709409508f08e085,
    0x09009e09409809508508f,
    0x09309e09508f08c085,
    0x09009409508508f08e,
    0x09609409508508f08e,
    0x09009409508f08508e,
    0x09709409508f08e085,
    0x09b086085092096094095,
    0x09c08f08c08809108d09908509008e,
    0x09308d08e08f0a009408c085,
    0x09d09a09008d08709f08508c094,
    0x09b08e095088092097094,
    0x09a08409f08d0a108f08e095085,
    0x09008309e09408e08609708f,
    0x09c09d089092098094,
    0x09108708f09f097094085095,
    0x09d09709008d09408e084,
    0x09409a089091098095,
    0x08708d09a099090095,
    0x08d09d09408c09508e084,
    0x09209709408f09508e085,
    0x09b09408c08a089090095,
    0x09a09008708d095094,
    0x0900a0087098095094,
    0x09108709508d09408e,
    0x09108709508d09408e,
    0x09108708d09409508e,
    0x09509208d09408e084,
    0x09109d087096095094,
    0x09608f0a008e094085095,
    0x09509209308d08f08408e,
    0x09a09108708d08f08e,
    0x08d09b09008409408f08e085095,
    0x08f08608d08e094095,
    0x09408a09009508f085,
    0x09a09909208b0a208e095085,
    0x09109e08609708f08e,
    0x09109b08f090097095085,
    0x08a09108708d08f08e,
    0x08608e08a09309608f,
    0x09408a09009508508f,
    0x08f09f086098094095,
    0x18908909c0000380000a209308a09408508f08e,
    0x09608508f08e094095,
    0x08a09108f08708d08e,
    0x08c09508f08e094084,
    0x09709508f08408e094,
    0x09209e08708f08d08e,
    0x19b09b18908908219209200002c00008808409d0980870970a009509408f08e,
    0x08609609908b09208e,
    0x09108408e08d097096,
    0x08b08c09f08d08909108e,
    0x08508d08f08b09108e,
    0x08c0a0087086097095096,
    0x09e08408e09608d08c,
    0x0880a108a08309608d08c,
    0x0900890820a008509e09708408d08c08e,
    0x09609f08508b09108e,
    0x09e09608408e08d08c,
    0x08a08909108e08d08c,
    0x08a09208408e08d08c,
    0x08a08909108e08d08c,
    0x09e08908309608e08d08c,
    0x08a08909108e08d08c,
    0x09608609408e08d08c,
    0x08a08909108e08c08d,
    0x09108509408e08c08d,
    0x09308908309608e08c08d,
    0x09208e08c09709608408d,
    0x08c08e08b09b089092,
    0x19409409a00003d00008f08b09109709208d08c08e087084,
    0x08d09b08909808b092,
    0x09e08908309608d08e08c,
    0x08a08809108e08d08c,
    0x08f08a08909108d08e,
    0x08b08d09f096089092,
    0x08d08409f08c087095097096,
    0x0930960a008708d08e,
    0x09109e08409509808908308e0a009608c,
    0x08608808d09f08c087094091,
    0x09f08808308f09408e08d,
    0x09509c08909108d08e,
    0x08d08909f09108f0950960a008e087,
    0x0a009909109d08909809709609509008a08d087,
    0x09808d08a09f0920860950960a008e087,
    0x08e08308a09108409808c08f0a0087,
    0x18208200005800008d08408a08509709509109d099087,
    0x08209e08e08a09d09109708f09008b085,
    0x18708700006e00009e08c08309209a09d09709409308b085,
    0x08608908308b0930a009708408f,
    0x08709808b09308c094,
    0x08708d09509608a09108f,
    0x0960a00850890910a108b08208e,
    0x09d09709109608b084090095,
    0x08909608b09a09108e,
    0x09808c08809908e0a108b082,
    0x08f08408909908e08b092,
    0x08408b0920a109809508a08d08f082,
    0x08c08a09409808b092,
    0x0a108d08b09209508e08f085,
    0x09108d09e08c08f086095,
    0x0a208a0900860a0096099082095,
    0x09709609909209508e,
    0x09108c0870a0096098085,
    0x09909709a08c0980a1086095,
    0x19309300003f0000a00970870a208a09408f08b09108608e,
    0x09709609a09209508e,
    0x09e08d08908508f08b09208e,
    0x18b08b09100001b00009108c08a08e09609f08f099092087,
    0x1a20a208800000018b08b00005803b00008e08309908c0a108a09608f08d087,
    0x19209209300005700009709208d08808208a08609408f08e0a0087,
    0x09f08809308508a08608e08f08c0920a0087,
    0x09908c09608708d08a09008e,
    0x18408400007e00009809609408e0a008b086091,
    0x0a20900850a009708a083096095,
    0x08409708b091096095,
    0x09308a09109508408e094097,
    0x08c094085097096095,
    0x19209209c00002c00009808d09d08a0840970960a008e087,
    0x08809608a0a109a08208c,
    0x09009409e08508f08c,
    0x09009e08508f09708d,
    0x09e08d08b08509109508c,
    0x0a009008d08c09e08508e,
    0x09609f08b09108508e,
    0x08d08b0a108508e08c,
    0x08d08b08909108e08c,
    0x08e08608909609409e08208c,
    0x08d09e08908209808e08c,
    0x08d09e09808508e08c,
    0x08d08b08909108e08c,
    0x09109f08908308e094097,
    0x08c08508b09308e08d,
    0x09009f08e08509508c08d,
    0x09609308d09408e08c,
    0x09108508c08d09408e,
    0x09909f08509509308c,
    0x09408c08d08a090091085084095,
    0x09609308e08c08d094,
    0x08708a08c09a09308d,
    0x08e08508708a09308c094,
    0x08909009609508c08d,
    0x08909309709808e08d,
    0x085093097098095094,
    0x08809c0a108f08c08509f082,
    0x08d09b08e09108f08c085,
    0x09909108f08c08e09e085,
    0x09909608d08f09209e08508e,
    0x09309e09508f08c085,
    0x09609c0a108508e08d,
    0x08409c09508509909208f,
    0x08e09809f09609908208f,
    0x08b09208c09708f08d,
    0x08e09609409e08508c,
    0x08d08508c08e08b092,
    0x08c08b09208f08e09508d085,
    0x09e09b08608f08508e09008c08d,
    0x08d09e08908209808e08c,
    0x09709208b08209409808f,
    0x08e08b09808909208f,
    0x38718708200028708718200003a0100001a10a118e08e18d08d18b08b08a19a09a00003700008c08a09b09008d08f08e087084,
    0x09709609008f08c08e08408d,
    0x09e08d08609508f08c,
    0x08e08c09508f08408d,
    0x09909009609108d08609508c,
    0x09809309609908209508f,
    0x08f09b08808409509108d,
    0x09409109808609508f,
    0x1a10a10000001a10a118808819209219009008a00004003f00008e0a208b08f08d084095,
    0x18f08f09e08408600002200009e08c09708209808d095,
    0x09309e08609508f08c,
    0x09308c08908309e08509508f,
    0x0940a208b08609e08d08e08508f,
    0x08e08c09708209809508d,
    0x08b0a209609508408d,
    0x09709b0900a0095085,
    0x09909409309009109e09808c089082095,
    0x08c08e09b085095092,
    0x1a20a219b09b19a09a18808800000019a09a00003002f00009a09709208f08d09008b08508e095,
    0x0a109908409008508d08f08209508e,
    0x08c0970a0098095085,
    0x08709709808d09f09408a0a208508e08c082,
    0x09009609408d09508508c,
    0x09408b09108609e09508508c,
    0x08b09d09009608409508d,
    0x08d09b09808508b092,
    0x09508a09708508f08d09108e,
    0x08f0a208508409508e08d,
    0x08a08809008f08e08d,
    0x1a20a200000019d09d18f08f18c08c18708718508508600005004e00009909009709508d09409d08508e,
    0x09709509009809c09109e096085,
    0x19d09d08700005600009d09509708f08c08308e08d,
    0x09609b09209408d09308b085,
    0x18808800000019309309c00005402c00009f08808208b0850a009809509709608e08d,
    0x08d09909309009f08508c,
    0x09908c08508d09f09509708f09208b084,
    0x08c09b09809008e09608708f08d,
    0x08908e08a09309608f,
    0x09408a0a209608508f,
    0x08a0a108e09508508c094,
    0x09508208e09e09408708f09f086,
    0x08208e09708d09f095094087,
    0x19209219109118d08d18c08c18a08a09700003d0000a008f09508e090084098,
    0x09508a0a008f0a108c08408e098,
    0x09508509009f08f098096099082,
    0x09c09608909209108f09808c09508e084,
    0x08508d09909509308c,
    0x08508d09909308c095,
    0x09208f08d08a08709108e08c,
    0x09709308f08709509808e,
    0x09609409909808c089090095,
    0x08e09708d08a09808709409008c08509f082,
    0x08908808d09f08c087094091,
    0x09909409809509308508c,
    0x09408809808709009909f09308508c,
    0x08208c09508d09408e,
    0x0970a208b09308f08d084,
    0x19c09c19a09a0910000670000a208b09709f09809908208f,
    0x09208e09809909009508508f,
    0x09009f098087094096,
    0x08508b08d09909208f,
    0x08209509808e08d09408408f,
    0x09009709808d09d084,
    0x08508b08d09909208f,
    0x08c087095097098094,
    0x09008d08808209d087095097098,
    0x08909308c08d09508f,
    0x08c09509308f08d084,
    0x08608b09608a09308f,
    0x08608a09009609508f,
    0x09408b08e08a09308f,
    0x09308d09408a08309609508f] = some [] := by
  decide +kernel

-- p = 67, a1 = 4, a2 in [17, 33], 44 certified tuples
theorem c3 : mainCheck2 67 4 17 17
    [0x08e09408d09609e084,
    0x08608e0a208a08209608c,
    0x0910860980a008509508f,
    0x19309300002c00009909709808708d08f0a2085095,
    0x1880880a100003000008e08209408d09a0a2095084,
    0x08b09108d096095084,
    0x08e0940840980860950960a0082,
    0x08c0a208908209808d095,
    0x09708c08b08909e09308d08408f,
    0x0920850840870a208c08d08b08f,
    0x09708508409808b09308d,
    0x08f08e09409509108d,
    0x08f08e08c09508d084,
    0x09908e089087092097096095,
    0x08d09d086087097095098,
    0x19209200000019c09c18608600006c05800009308c08409f09a09809009909509409d085,
    0x08f09709b090095085,
    0x08609609709b08e0870a2082,
    0x09609709b089090095,
    0x09309108c08e09009808508809d09508d,
    0x08e09b0a20a0085095,
    0x28208238818808600038218228808818600006503200018608618808808419209219509518508500005600008c08b08609809408a0a20850a0082,
    0x19209200000019209218b08b18f08f18608618408418508500007807600008a08209609808509f08d08c094,
    0x18d08d0a119d09d08800005600009b09708509408f08e08a0a208609f082,
    0x09b08e08309709c08209408a0a208f085,
    0x09709508309e09408908208508a0a208e08c,
    0x09608909a09509f08c087094091,
    0x08c09608f08709b0a208e086,
    0x08608b08a09309608f,
    0x08509408d09608c0860a2083095,
    0x08a08909009509608f,
    0x08a0930a0086098095094087,
    0x09008709609508c094,
    0x090097087098095094,
    0x09d09c08909808e08a0a2083,
    0x08209808c09509408d,
    0x09909708a0a2085095,
    0x18808800005400008d0a208b086097095098,
    0x0950a208a08309708e094,
    0x08209809408608708f08e08a0a2089,
    0x09108508c09508e08d,
    0x09009f08508409508e08d,
    0x09708709809508e094,
    0x08d09f086087097095098] = some [] := by
  decide +kernel

-- p = 67, a1 = 5, a2 in [5, 15], 479 certified tuples
theorem c4 : mainCheck2 67 5 5 11
    [0x08e08b08a09908c085,
    0x09909e08808e09208c,
    0x0950880970a008e09208c083,
    0x08c09d08b0a109008a0a0083,
    0x09509c09f09208c083,
    0x0980a109e09208f08b083,
    0x09308f08b0a108e09208c083,
    0x0a009d0a108f08a097083,
    0x09108609609a08e08a,
    0x09109609a08e08a083,
    0x09209609f0a108808e,
    0x09209609f0a109b083,
    0x09209109609f08e083,
    0x09309b08309209108c,
    0x0950850840a109b08c092083,
    0x08f08908809709208a09f08e083,
    0x09309b08309209108c,
    0x08a0a109f09108c08308908e,
    0x09309008809609b08508a0a008c091083,
    0x09309209108808e08c,
    0x0880a008a09809b08c092083,
    0x09808a0880a009108c08e083,
    0x09209109809509b083,
    0x09608c0990a109509b083,
    0x0930860a209108d09008808a0a0083,
    0x0910a208a09f08e083,
    0x0980960a00950a109b083,
    0x0960a108808908a09f08308e,
    0x08509a09209708f08a,
    0x09308d08209b08609409109808a0a0084,
    0x0a008708308e09109808a,
    0x09908809209808e08a,
    0x0960a108308509a09408e,
    0x09909108e09208609808a,
    0x09709208e0a10980a009008a084,
    0x1870870000001a10a118508500005803c00009308e08408208509508d09609109a08a09f083,
    0x0910a20a109509b084,
    0x0a008709908c09809108308e08a,
    0x0a109109008509209808a,
    0x09a0920a209b09008a083,
    0x0910a209f08e08a083,
    0x09909a09509409f08e083,
    0x18708709c00000019409419009008d00002802700008d09609108509f09a08308a,
    0x09a09209708f08a083,
    0x09608d0a108e09209708a083,
    0x08409109a093092097,
    0x08b0950a008e08a099083,
    0x09609508e08a099083,
    0x08608b09508e09a099,
    0x08b09509008a0a0083,
    0x08509b08e0950920000190000a109009308c083,
    0x09508f09e08509809208b083,
    0x09309508509208f08c,
    0x09008a09508409308e09108c,
    0x08a0a109d084093098,
    0x09509d08a09909308f08609108c,
    0x08c09508a09908808f,
    0x0900a009e083085092098,
    0x09408e09e08609208c,
    0x08e08b0880950930900910850a008c08a083,
    0x09308a09408e08809e08f086091098,
    0x08a0a1097090084099,
    0x09509d08508a093098,
    0x09509108508a09308f08c,
    0x09509d093092098083,
    0x08f08e08a0a1090085093092083098,
    0x09208b08c09508a09908f083,
    0x0910840970a108309908f,
    0x08a0930860980920a108b08308f,
    0x09609108c08a0940a108f083,
    0x08a0a109909808808f,
    0x090092099093098084,
    0x09109509a09308c090099084,
    0x08e092099093098084,
    0x09a09309809408f084,
    0x09408e09009e09a098084,
    0x09909408c08509308b09508409a08f,
    0x08e08a09709308b090084099,
    0x08e08a093099097084,
    0x09209308709809908f,
    0x0870a109408e08f000013000094090085092093098,
    0x09a09309409d097083,
    0x08609409209309708f,
    0x0950860a108b08308e09a,
    0x08f09f086092093097,
    0x09508b08a09308c090099083,
    0x09a09309909708f084,
    0x08708408f08b09909a08a,
    0x08f08608b09a09908a,
    0x08608b09909a08e08a,
    0x09108608b09a08e08a,
    0x09209108708e08b08a,
    0x08f09208b09509008a09a083,
    0x08b08f09208a08c099085,
    0x09e09a08608408c09308308b0a108508e,
    0x09508e08a0a009208c085083,
    0x09208a09e09a0980a108808e,
    0x0a009408c09208a00005100008a0980990a109b085,
    0x08a09e0980a109209a09108b08308e,
    0x09308309509208f08c,
    0x08a09909208f08c085,
    0x08e08c09f09008a09908f095083,
    0x09708c0940a109508f085,
    0x09308909509208f08c,
    0x08e08a08409309108c,
    0x08309208a09309108c,
    0x08a09f08308609809508e,
    0x09909608509508f0830900a009409108a09a084,
    0x08309f08a08709108e08c,
    0x09208a093091098085,
    0x08e08a09309809108c085,
    0x09c0a200003e00009f09009409208c08a08f099084,
    0x0850930900a108e09a09909809208b084,
    0x0930a109b083085092098,
    0x08e0880820910a009a08a08c086,
    0x09008a0a009208608c,
    0x09c09909309109208608c,
    0x09308e09609109a09808808a08f099084,
    0x09608609709a09508f091098085,
    0x09f09109509708a08809908f,
    0x09008408b08a09308c09508e083,
    0x08f09109e08609208c,
    0x09309208a08708f091098,
    0x38218239d19d09500028208229d09d19500004f01900018c08c19d09d08d18208218e08e18b08b00005700009508f08c09108b09a08a0a0085083,
    0x09208c09909f08a08e095083,
    0x19409418208219009018908918408408719b09b00003b00008e08b09309509008c08a0a0085083,
    0x09108e09e08609208c,
    0x09308a09a09108609808e,
    0x08d09009508b09209a08a085083,
    0x08b0a009209609008808f09908a09a084,
    0x09209e08b08c0a108808e,
    0x08f09109808a0a0085,
    0x09709209008b08a0a0085,
    0x09708a09a09509b085,
    0x08a09908f091098085,
    0x08b0830a008a09309208508c08f,
    0x09008f08a09309208c085,
    0x09e08609609208c08f08a085099,
    0x09209309109809608a08509908f,
    0x09209509b086091098,
    0x09209108b09509b085,
    0x09308a09a08b08c0a108808f08e085,
    0x09909309708608a08b09809109a08308e,
    0x0920850a109509108b08308f,
    0x09508c08809108b08a09a08e,
    0x09709408c09b09308a08e09208b083,
    0x09f09308a09708809908e,
    0x09809308e08c0a0099085,
    0x08708c09a09408f08a,
    0x0a109008f09708a09a09208b085,
    0x08509a09709408f08a,
    0x08509a09709408f08a,
    0x18e08e00000019909919409418e08e18a08a08300007b07900009608d0a009109f09809a08a084,
    0x08309a09509908f08a,
    0x09609508809908f08a,
    0x09508d09108f09809409008a084,
    0x0a209a09b09208b08308a,
    0x09a0920a208f08308a,
    0x09709609309a09209b08b09908a084,
    0x08409109a093098099,
    0x09308f09109809a084,
    0x08c08a08609108b09508409a08f,
    0x09208709609808509908f08a,
    0x09609409008f09109709909208b08508a,
    0x08609409209708f08a,
    0x0950a108609b08b08309a,
    0x08f09f09208609708a,
    0x09009309a091086098,
    0x0910a208e0900a008409a,
    0x18d08d00007f00009a09208b09509008a084,
    0x09708b08409909409008e08a,
    0x18208200000019c09c18c08c18d08d18208218b08b00007006f0000a009508508f0890a209208e08308a,
    0x09a08d09108f09809409008a084,
    0x08b09909408808e08a,
    0x08a0a20a108409a08e,
    0x09209108d08b0840a109a08808e08a,
    0x19c09c00000019e09e18908919c09c18c08c18508518308300007006e0000a208509509109b08a08b08609a,
    0x0860a209108b09508409a08f,
    0x0920a20a009b085099,
    0x09408a0a109509b085,
    0x08a09309b0a208e09208b084,
    0x09a09208b09509b084,
    0x09b08309208508f09109808a,
    0x09208509909a09809408e08a,
    0x08609209809408f08a,
    0x09f09709a08708b08f08a,
    0x09c09e09209808a083,
    0x0a209a09b09208b08a083,
    0x09409109008509209808a,
    0x09a09608e08909709208b08f08408a,
    0x0a108609108809009208b08a,
    0x09a09209708f08a083,
    0x08e08c09909209a09408f09708a083,
    0x08e09909109a09208a083097,
    0x08609209809408e08a,
    0x0950860a108b08309a08e,
    0x09209108b08f08609809408e08a,
    0x08409a09209708f08a,
    0x0910a209f08808908e08a,
    0x08608b0a109508409a08e,
    0x08f09f08609208b08a,
    0x09d09108b08c09409b09a09908a083,
    0x09608e09409a09908f09708a084,
    0x08409109a093099097,
    0x08309609908e09208b,
    0x08b08708d08c097092,
    0x09108c09908409708b,
    0x0a108409709009908b,
    0x08e08c09709608d08409208b,
    0x08a08208d09909809409c08308c,
    0x0950a209f09b08e09208b08c083,
    0x08d09808b083092091,
    0x08608d08c09709208a,
    0x08608d09809908b092,
    0x08e08c09f09108608a,
    0x08b09208c084097091,
    0x09208d09f09108608a,
    0x08b08e09608d09f092083091,
    0x09209b08308509709108a,
    0x09a08709208608a08d097091,
    0x09809608e0890a109308d08608a08c,
    0x0990a209309f08e09708a083,
    0x09a08208f09e08808e09108c,
    0x09609009e08909908e08508b092,
    0x09108e09008a09308509a08308b092,
    0x09609508209c08508a09f09108308c,
    0x09609a09e08f08308b092,
    0x0930910a108f08a08808d092,
    0x08a08809f08308e09108c,
    0x09f08f08a08808d08c091,
    0x08f08a09f09708808d091,
    0x09a0830a108b09108809208e,
    0x09609f08b09108808e,
    0x09a08908b0a108808e08c,
    0x09a08b09108808e08c,
    0x0a10a009b09208508b,
    0x09a09609908508909208e08b,
    0x0910a109208e08508b,
    0x09b09608509509908e08b092,
    0x09609c09f09108b083,
    0x09109b09a09208b083,
    0x09a08808f08c09108b,
    0x09609f09108e08b083,
    0x08e08d0910a109c09308c083,
    0x09109a09208e08b083,
    0x09209f08809108e08b,
    0x0930910a109208e083,
    0x08d08808b09309909209108409f08c,
    0x09a08808f09908a092,
    0x08d09a09908a09308508b092,
    0x08f08e08b08809f09108309908a097,
    0x09a08809908f08a092,
    0x08509a09908f08a097,
    0x09a08808d09908a092,
    0x18608600001e00009e08309909a09609408c08e,
    0x0920910a109b08508b,
    0x09a09909509408b09209f08e083,
    0x09409b0a109c09709108b083,
    0x0860a109808909309108e08c,
    0x0960920a208508409508e,
    0x0a109009a08509509809308e08c083,
    0x09909f09c08509308c,
    0x0a209108709809509308c08e,
    0x09909a08909508c09809308408e,
    0x08c09809709f08d08408b092,
    0x09809a08a09309108c084,
    0x09609509b0a109308d08608a08c,
    0x08809809609508d091,
    0x08a08e0a209809309708c08d088,
    0x09908a08609309709f08e083,
    0x08409709908e09208b,
    0x08c09e08e09208308b,
    0x08a08308c09709908b,
    0x08309609908e09208b,
    0x08d08c085097092099,
    0x08508d09809909208b,
    0x08c09708708e09208b,
    0x08a08c09908409708b,
    0x09208c09309708308b,
    0x08509808d09708308b09a099,
    0x09508d08509a099097,
    0x08e0920a0084097099,
    0x08a08308c09909708b,
    0x08a08c09908409708b,
    0x08e08a09809308308b,
    0x09508b08808508a09908f08c,
    0x09508f08a084097093,
    0x09308309509208f08c,
    0x09508309c08b08508a09908c,
    0x08309309909709008b,
    0x08a09309908409708b,
    0x08e0a009709108b083,
    0x19e09e18708718408400007e00008308a09208608f0a008c09308b,
    0x08d08c09709308b08a088,
    0x09808d08509208b093,
    0x08f08a09309908c084,
    0x08e08308b08a099092,
    0x09909209108e08b083,
    0x08e08309109a092099,
    0x08708d08c097092099,
    0x08d08c085097092099,
    0x0920a108a09a09509c087082,
    0x09109209909a08a097085,
    0x08a08d09e08c09709208b08e087,
    0x08f09908308b09208a,
    0x08c09708308b09208a,
    0x08209909708b09208a,
    0x08b08c08409809a091,
    0x08208c09809a099091,
    0x08208b09309809a091,
    0x09609208b08a09a08709508e,
    0x09209709c08b095090084,
    0x09608308b09a09108e,
    0x09708b08a09a08709108e,
    0x09508208808c09009909a091,
    0x08b09509a09108708e,
    0x08309609d09508209108a,
    0x08f09108b08309208a,
    0x08b08709d09608209108a,
    0x08d0a009708b08309a091,
    0x08209709108b09208a,
    0x09908608b092093097,
    0x09508b08508f09608309a09e08208c,
    0x1900900a200001f00009c09509308b08308609e08208c,
    0x09409109009508d08a08308609308c,
    0x09309e09508f08c085,
    0x08c09e09609c099085,
    0x08b08a09908f08c085,
    0x09109c08808208a09a08c,
    0x09509008e09109a09209e085,
    0x09008e09a08a09809109309208b085,
    0x08a09509c09f08c085,
    0x09008e08c08409108509a09209e082,
    0x09809509008409108b08e09a09209e085,
    0x09e08309a08a09308209208b,
    0x08a08909609908f092,
    0x08508a09309508f08c,
    0x19b09b1a20a208400005600008309c09608509a09e08208c,
    0x08e09108808f08c09a09209e085,
    0x09508f08c08a09208509308b09e082,
    0x09e09509c099092085,
    0x08e08b09e097099085,
    0x08b08a09908f08c085,
    0x09c0940a209308a09209f08e08b085,
    0x08e09509308f08b09e092085,
    0x08e08a09309208b085,
    0x08e08c08b08a0990980900a108d085,
    0x09508a0a208c09609c09f085,
    0x08a09309508f08c085,
    0x09808a09608309509c08508c09f082,
    0x08309e08b08a08509908f092,
    0x08e09e09508309009908c,
    0x08b08808a09908f092,
    0x0940a109508f08c092085,
    0x08a09909c09309508f08c085,
    0x0910a109208f08c099085,
    0x08f08e09e08b08a099092085,
    0x09408b08909e09508508f08c,
    0x09e08209509c08a085099092,
    0x08b08408309a09209e08e091085,
    0x08b08808f08a097099,
    0x08e08a08409309108c,
    0x09308308809509e09208b08508e,
    0x09609f08308b09108e,
    0x09308308b09508e08c,
    0x09a08808b09108e08c,
    0x08a0840a108c08308b09308e,
    0x09508408c08b08a09208308e093,
    0x08b09509b084085097099,
    0x09608f09008c09309108b085,
    0x08c0a109b09308b085,
    0x08f09e08b08a09308c085,
    0x09d09608f08a08c09309108b083,
    0x08e08a09309208b083,
    0x08e09e08b08a093092083,
    0x08c09e09b09108b083,
    0x0970990a109108b08308e,
    0x08a09509c09f08508c,
    0x09308309509208f08c,
    0x08e08508209108a09908c,
    0x08709208b09108e08c,
    0x09308308b09508e08c,
    0x09808808b09108e08c,
    0x08d08808209208b08c091,
    0x09309108508c09508e,
    0x09708b09208c09508f084093,
    0x09b09608f08609908c091,
    0x08509008d08a09308c09508e083,
    0x18508500006a00008809f09608409208d099,
    0x09309709509209e09908509c082,
    0x09509309809a09c09108c099085,
    0x08e0830a009508d08509a092099,
    0x09209909f0a109c085,
    0x09e0a009f09309208b085,
    0x09808e08609109e09909709a085,
    0x09108c09f08808d099,
    0x09109a09708808d099,
    0x08f09708a09808509108309308b099,
    0x08a0a20a109c08b085,
    0x09609108e08d09a0a009209308508b083,
    0x08509a09408f08a097,
    0x08b08809408f08a097,
    0x08509a09408f08a097,
    0x0990910a108408d08c08308b093,
    0x0970990910a108e085,
    0x18708700000019d09d19009018a08a18208218708700007006e00009208408d09f091099083093,
    0x09909109a09208508b09308e,
    0x08308b09b096082091093,
    0x08b09e08808d099093,
    0x0850a009909209109308208b,
    0x09309909609b08308508b,
    0x08608b09b096082093091,
    0x09a08809908f097093,
    0x08609609008b08a08c091,
    0x18208200000019b09b19509518508518408408700006c03e00009809e08e0860a209509708a09c091083,
    0x0990940a209e08808e,
    0x09608b09e09b085099,
    0x0970910a109b08b085,
    0x09308b08a08809909708e,
    0x09908a0960a209b08508b,
    0x19209200006e0000a208f08d09509309808a08309f082091,
    0x09608608d09e08b093085091,
    0x08f09f09408e08a0a209808d083,
    0x09b09708c09a09209909108b083,
    0x09209b09309909108b083,
    0x09308f09a09809909108b083,
    0x08f08a09709108b083,
    0x08a08509109a09708e,
    0x08e0a009709108b083,
    0x19c09c08200000019d09d18908908800003402400009509e09408e09108b08a083097,
    0x08509409208b09308e,
    0x09209308309e08b09108808e,
    0x08e08c0a109c09909108b083,
    0x0a108d08208a09909309709108b083,
    0x08209209108409e0a009808708e08d08c08b,
    0x0930860920a208409509c08c085,
    0x09209008309509109808d08a,
    0x08d08c08309308b092,
    0x09508409808808f08509208609909f082,
    0x18a08a09700003d00008a0a009108b090084098,
    0x0a1087089092094090098,
    0x08b08908708e0910a008408c08a098,
    0x08509208d09909808c093084,
    0x18508500000019809819009018c08c18508509500006c06b00008e0a108209809308c09f08f087,
    0x09908e08c083082092094090093084098,
    0x09808809f08708408d08f08c09308b09208a,
    0x09208a09309108c084,
    0x08409808d08b09a093,
    0x08a09308409a09108c,
    0x09008b093084098091,
    0x09409809308c08b08409508e,
    0x18c08c08d09509300001900009309108308509a09408e,
    0x08a09f09508309009109408e08c,
    0x0930a108708509a09808e,
    0x08808d08b093098091,
    0x08808d08b093098091,
    0x0970a209208a09d098093085,
    0x09208709409008e09309108c085,
    0x0930920a208508409508e,
    0x0960920a208508409508e,
    0x09b08808209909808c091,
    0x08b08509a095090098,
    0x09708809108b08d099084093098,
    0x09108808408d08b09309a,
    0x08808209009708b093098,
    0x09709509309109a08309408e,
    0x0930860920a209008e09808c085,
    0x08709608b09309a08e,
    0x09509308d09908a08c09a08e094083,
    0x0890a209709409308409808e,
    0x08a09a09309408f09809608d084,
    0x08309609508c09308f,
    0x19b09b18208208900005c00009b09809608f09508d08a093099,
    0x08309b08209a09508f08c093,
    0x29809819619408500039819809609418500006f06800018a08a1820820a009e08700000a00009509809608808f08c08a,
    0x09509908309309208f,
    0x09609508a08809308d099,
    0x08d08c08309308b092,
    0x09509908808c08b09208f08a] = some [] := by
  decide +kernel

-- p = 67, a1 = 5, a2 in [16, 33], 6 certified tuples
theorem c5 : mainCheck2 67 5 16 18
    [0x08a08309708b09a091,
    0x09208f08a09309908c,
    0x08a09508b08d09a08c084,
    0x08c08f09809a091084,
    0x08808b09609508d091,
    0x08e0a208b09309709908d088] = some [] := by
  decide +kernel

-- p = 67, a1 = 6, a2 in [6, 16], 446 certified tuples
theorem c6 : mainCheck2 67 6 6 11
    [0x08d0a108508908f08e08a,
    0x08d09a08e09b099085,
    0x08b08f08909409008a,
    0x08b08509408f08e08a,
    0x08c09008a08e094083,
    0x08a0870970a109208d08908e,
    0x09e08c08e09208b0880a10a0090084,
    0x18208208600002c00009508409b0a108f08b09208e083,
    0x09108a09608b09d0a109a08e083,
    0x08f09d0a008c0a1083,
    0x09109008f09d097083,
    0x08e08d09b08f0940a1084,
    0x19609619109118b08b08200006f00009708e08d09109d08c090094084,
    0x09808f0870950a009208b090084,
    0x0a108e0920a0087097,
    0x0a10890a009809c09b09608e08709708a083,
    0x09c08e09b08809008f083098094,
    0x08509609a09008e08a,
    0x09109609a08e08a083,
    0x08609208d09908f08a,
    0x09b09a09f09908a08e083,
    0x08309108c09008a08e,
    0x09109609a08a08e083,
    0x09108609609a08e08a,
    0x08d09909a08f08a08e,
    0x08509a09209708f08a,
    0x08e08a0900940830960a0089,
    0x08309109809008e08a,
    0x09c08609609a09008a,
    0x08e0a008308909609008a,
    0x18808818408418308318208219e09e08500003600009508e09f09b09308609608a09409a08d083,
    0x0a108508809a08d09008a,
    0x0970a009b09008a083,
    0x09609109709f08e08a083,
    0x09c08609f08e09609a08308a,
    0x09a09209708f08a083,
    0x09208c08d08a09b0a1083,
    0x08e08808409109009b0a108a083097,
    0x19309318208218508509d18308300003600009408908808d08a0870a108208e09b085,
    0x08d09408a0850a108f09508908e,
    0x09309208f09708709609108d08a08e,
    0x08e08f08a08809108c09f084,
    0x09308d09e08209908a09b08708e08c085,
    0x18508500004e0000a109a09308c09109f08d08808f08a,
    0x09309b08709209708f08a,
    0x18408400000018308309d00004c03e00009008909e0980a008709909208c08a,
    0x08309f09a08809009209908c08a,
    0x1a20a209d00001e00009908909d08808709708e0a0094085,
    0x09908509e08f08209b08e097087,
    0x18d08d00000019809819309308600007705e00008908408209d09908709208e09709b08a085,
    0x18b08b19309318d08d0000370000a20820a108e0870970920a008a085,
    0x08d0880a108a08508e0a0097087,
    0x08e09b08509908f08a,
    0x0890850a108308f09609f08709708a,
    0x09c08d09909208809708a,
    0x09809709108a0850a109a09508908e,
    0x19609608b00004700009208f08308d09109008e094096084,
    0x09c088086092098090094,
    0x18b08b00000019e09e08500006703e0000930910900a109508f08e09b08d089,
    0x0a108a08709b09208d090094089,
    0x09c08e08309509408a08f09b096087,
    0x18c08c18808818708700005400008609909508209608809108d09b08f08a,
    0x1880881870871820821860860000240000880a108609609b08308f08e08a,
    0x09b08808708608f09109809408a,
    0x08f08709009108608e09808a,
    0x09108609609a08e08a,
    0x0910a208808409008a08e,
    0x09c08809209808e08a,
    0x08f09109809408a08808408e,
    0x0910880a208f08908e08a,
    0x19909908500002e00009508709308508209b09109608f08a,
    0x18708700005c0000820a209509108908809a08a09b083,
    0x08e08a08208809a09509609108d09f083,
    0x08a09708609109608f09b08e095089,
    0x0a208a08509c09609209709508908e,
    0x09309c08e087092097,
    0x09108608509209b08709808a,
    0x09108309b08709608f08e08a,
    0x18708709c00002c0000910890a208509b09a08308a,
    0x0a109008e08809209808a,
    0x08e08908f09208a09009108d09b088,
    0x08f08909108d09008a,
    0x0910a208509409509a08a08908e,
    0x09408a08509c09608f09508909f083,
    0x0910860a208f08d08908e08a,
    0x09108609608f08e08a,
    0x08d09908f08a08e083,
    0x09109509609a08708d09409f083,
    0x09c0a208808908f08e08a,
    0x08509109609b08f08308a,
    0x0960890a109508608d09409a08a08e,
    0x18908909c0000340000920890a108708d09408f08a08e,
    0x08e0a10850a209209808908a,
    0x08d0a108808908f08e08a,
    0x09309108609b08709709609208a,
    0x09c08508609309208d08e,
    0x09c086089099092098094,
    0x1980981870870a000007900009909108c0940a108e08d083,
    0x08e09109609f099094084083,
    0x09709208f08d08a09b0a1084083,
    0x09f09b09a08e089093092097,
    0x08409a08c09009908e08a0a0083,
    0x18808818508500005600009d08708408a09908e08c0900a0083,
    0x18608600000018c08c18a08a18308318508518208218608600007807600008b08a09a0950840a0083090,
    0x08f0830820a109508e09208b,
    0x09008609609908f09408e08a,
    0x18808818508518308300002600008509b08308c08e09209008b099,
    0x08b08409908e08a09408f083,
    0x09108c0a0094084090,
    0x08a08b09409009908f084,
    0x08609208b099094090,
    0x08f09508309909609a08e08a,
    0x08a08b0a1094084090,
    0x08a08b099084094090,
    0x08c08b08309908e09a090,
    0x08f09508309909608e09a,
    0x09309908409408c090,
    0x09b08308c09c09008708b099,
    0x0a109d08a09208508b0a0088,
    0x0840a108d09208f08e08a08b087,
    0x09008408209308b09508a0a0083,
    0x08b0a10850890900a008f083,
    0x08509208b08f094090,
    0x09909808408e09a090,
    0x08a09a0840a008b095089090,
    0x08a08808708409409d089097090,
    0x08a0930840a0095089097090,
    0x08809308d09a094090,
    0x08609409308d09a090,
    0x09208f090094093097,
    0x09208409d08f08e089093098,
    0x08b08e08a08409908f,
    0x08b08e08a09908808f,
    0x0920a109708409908f,
    0x09908f09b08e09208b088083,
    0x0950900990910880980a1085,
    0x08f08a09308e092098083,
    0x09908f09b08e09208b083,
    0x08d08309b093084098099090,
    0x39d19d19208c18700029d09d09218c08700006005a00019009019509509e09108d00000700009b08e09108c083099090,
    0x0920850820930980a008708c099,
    0x09009f09408508a08f,
    0x09509a09c098090084,
    0x08e092098094090084,
    0x09c092098094084090,
    0x08c08e09b099090084,
    0x08e09b087098094090,
    0x08e08d09b0a1094084,
    0x090088093092098094,
    0x09309d09408c090084,
    0x09409c09a098084090,
    0x0920970a0099090084,
    0x0950910980a1084090,
    0x09408509a093098090,
    0x0970a10a008808408f090,
    0x1950950a209108d00000700009808e09108c083094090,
    0x0930890900a108e08f097087,
    0x09109309508c09a094084,
    0x09209509a0970a0090088094,
    0x08e092088094093098,
    0x08a09809409008f084,
    0x08a08709809409008f,
    0x08e09b09409008f084,
    0x09909709508a08f084,
    0x08d08309b09508a09008408f,
    0x09509109808f099090084,
    0x09708e08409309109008f08b0890a0085,
    0x09008308e09408a08f,
    0x08d08b08808709b09509008f08a085,
    0x09b08e0830a008a08f084090,
    0x09509208a0a109808f084090,
    0x09c08f08a08e092093087097,
    0x08f08a08e09b08c099090084,
    0x0a008a093085092095089097,
    0x09509109708f084090,
    0x09c09108d08708b08a08f090,
    0x19d09d19309318b08b18808800000018808800006c06a00009b09009f08808308f08a094,
    0x09d09c09808d09f08f08a094083,
    0x09d08c09308f08d08e08509a,
    0x09509408809109308f087098090,
    0x09d09208d09409309809009a085,
    0x085099094092093098,
    0x19809818b08b18908918708718308309d09c00003400008d0a109b08f08e08b08a097087,
    0x0a208e09108c094090083,
    0x08408a09208e08f09709308b,
    0x09d086085094092093097,
    0x08a09309508c09a094083,
    0x08708409509408c09008a,
    0x09409e09609a08308a,
    0x08d08409409008e08a,
    0x08a08309a09208b095,
    0x09108b09a09508a083,
    0x09108b09a08e08a083,
    0x09108608b09a08e08a,
    0x09008a0960860a0092082,
    0x09008c08f09a0a1083095,
    0x09709a08e0a0087082099,
    0x08708c08f09909a08a,
    0x09809508a0a1087082099,
    0x09808309509909a08a,
    0x08309108c09008a08e,
    0x19909919009018a08a18e08e08500000018e08e00007d07900008609b09008409609408f09508a082,
    0x08b08309a09509408a090082,
    0x0870a008b09509408409a09008a,
    0x08409509208e08c08a090,
    0x08a09b099084094090,
    0x08709a09008b09509408808a,
    0x08609408b0a009908a08409009a,
    0x08708508b09a0990a108808a,
    0x0900a108609a08b08e08a,
    0x08208f09509a08a08e,
    0x1a10a109b00007a0000840830910a008e08a08c090,
    0x08409208c09008a08e,
    0x08d08409409008a08e,
    0x08b0a108608209a08e08a,
    0x18408419c09c09d00005400009b09108609008b09a08e08a,
    0x09109d08608709208b08a,
    0x09108709609a08a08e,
    0x09108608b09a08e08a,
    0x09108f08e08708b08a,
    0x09708e099091096095083,
    0x19509500003d00008c08608f08e0990900830a1082,
    0x09208d09309109b09a09008b08e083,
    0x08e08c0860a108309f09009408a08f082,
    0x09d08c09a08a09408e086082,
    0x08a08d08409309208c0a108e083,
    0x08b08f0a109a08a094089083,
    0x08d09809309109508b08a09a08e083,
    0x09709108c08a09409b0a1083,
    0x09308509008d09908e,
    0x09809208d09e08c08708508e0a009a08a082,
    0x09408f08909708a0a1095085,
    0x18e08e00000019909919009018e08e18a08a08300007d07900008609f09508408d08f09a09008a082,
    0x09418b00019408b00006a01b00019009018608618408418208209e0000740000a108408c09008d09208b09508a,
    0x0830a108908b09209509409608a,
    0x09d08308908c09409008a,
    0x08f08909408d09008a,
    0x08409509a08d09008a,
    0x09708c09a08909b09008308a094,
    0x08f0a108608208a09009a,
    0x08f08409d09608d0900850a108808a,
    0x08f09d0a108609708a,
    0x09108609808e08a090,
    0x08d08409a08e08a090,
    0x08509a09808e09408a,
    0x09608408e09409008a,
    0x08d08409409008e08a,
    0x08f0a108608209409008a,
    0x18a08a0000790000930a109109008b084095,
    0x08509108b08d09509308209a,
    0x19c09c00000018908918308318208209d00000019409400007006c06b00009008e09109b08a09608d08609a,
    0x09608808409d09208a09009508b09a083,
    0x09608c08b08909d0a008f08a08409008e083,
    0x08a09309208b085095,
    0x08509509209808309b08209408a,
    0x09b09209509808f09408a083,
    0x08b09509008a09a094083,
    0x09209809508909408a,
    0x08f08609408d09008a,
    0x0a108408809a08d09008a,
    0x09708c08a09a08e094083,
    0x09209008d09408e08a,
    0x08f08608d09009408a,
    0x08508f08d0a109008908a,
    0x08a09308c09a094083,
    0x09608c0a008a0840a108e094083,
    0x09009a09e09208f08508c,
    0x09308d09408a08e09b09e08c085,
    0x0a208409508a09908f,
    0x0a209f08308a09409508508f,
    0x0930a108808509809b092082,
    0x08e0a108909009908f,
    0x08409109708a09908f,
    0x08d08c08308e08609909b09208208f,
    0x08609b08908408300000a00008309009209709908f,
    0x09008e09508a09908f085,
    0x08e09b08a09908f085,
    0x09208f0a108c08e09b085,
    0x09008e09508a09908508f,
    0x09009909208f08c085,
    0x09308a08708d09009b08e08f085,
    0x08908f08b09208c08e095085,
    0x09b09008409308f091098,
    0x0830940a109208a093085098,
    0x0960a00880a108f08908e,
    0x09008a093098095085,
    0x18408409c19009008d00003700009608b0890a109208209808c09308a085,
    0x08e08d08409b09308209508f,
    0x09308309208c09508f,
    0x08e08409909108c095,
    0x08309208d09709b08a094085095,
    0x09308f09108609808e,
    0x0a108a09b08308509a095,
    0x0a10900a008909508f,
    0x09b08f086091098095,
    0x09708a09a09b095085,
    0x09f09409109008d08a09c09308f0a20a008e08c085,
    0x09209008c08309509908f,
    0x09d0a20940a1095085,
    0x09d08c0820a10860960a0085095,
    0x09908f08e09b095083,
    0x09109b085092098095,
    0x09518800019508800007804100018b08b18308318908918708709c0000380000a109508a08b09108508f08e,
    0x09708c09408f09b095083,
    0x09d09609708d09300000700009709408f09b085095,
    0x09b08e08808508409009208d099,
    0x08d0a108e09b099085,
    0x08e09109f08d088099,
    0x09e08d08708a08c09108209008e,
    0x0a208a09309108d09908508e090,
    0x0a209d09108a09609f08509008309908e,
    0x18708700019700009700004b02800018a08a18408418808818208218708700007006e00008d09109908c0a109408308e,
    0x08e09109609f088083099,
    0x0920a209c09108f08d0a1090085,
    0x08409208b09e08a08708f09708e,
    0x09208909c08a08609108d090,
    0x18908900000018a08a09200003802d00009709309208b08f0a208608209108d08a08e,
    0x09d09408a08c0990910a108e08d083,
    0x09a08d09f09b09208c099085,
    0x08a09809309f09009c08c085,
    0x09208c0980a108e09b087082099,
    0x09b08e08908709009208d094,
    0x09808d09308e08c08708509b082099,
    0x09b093087083090088092097099,
    0x08d08508f0a008a09a09209008e099082,
    0x09808c09c09108d08508e08a09409a09508f082,
    0x09309708e09b099085,
    0x09809308e08c09b099085,
    0x09208c08a09809a09908e090095085,
    0x08d08f09409a08e0a0099085,
    0x09308e09809208c0a0099085,
    0x08d0a108a09a09008e095087082,
    0x09309708e09b08a08f087082,
    0x09f08209d09008e08d09508708c099,
    0x09308909009b09509708e085099,
    0x18c08c08d00000018b08b18e08e09200007306300009d09209708e09b08a08f085,
    0x08d09509a08e09b09408c085,
    0x09309708e09b099085,
    0x19a09a18c08c08d00003300009809209008f09708e08a0a1095085,
    0x09f08d09a08909c08a09509008e08c099085,
    0x18c08c08d00007300009008c09809a09208209b085099,
    0x08d0a008408a0a108e095085,
    0x09208e09108309008d094,
    0x09008709208d09908f,
    0x08d09f09109408a09008408b08f,
    0x09809b08708209408a08f,
    0x09b09808708208309009408a08f,
    0x09808e08509508d09008a0a109208b084,
    0x09809408a0890a1095085,
    0x09209808909509408a,
    0x09808709608309009408f08a,
    0x09b0a108c08709708409009408f,
    0x09009908709209708f08a,
    0x09008308609f09708809409a,
    0x09308309508d09409a,
    0x09008709a09909708f,
    0x08e08a09d0a20a0085,
    0x09c08b09b08e09a09408a08f099085,
    0x09009f08509408a08f,
    0x09009f09408a08f085,
    0x08e09b08509408a08f,
    0x08a0a109c0a209b085,
    0x08e09b09408a08f085,
    0x08a0930920a20890a0095085,
    0x09009208a0a1097085,
    0x09009408a0870a1097085,
    0x09809b08508f09408a,
    0x08e09b08509408f08a,
    0x09b09f08808f09408a,
    0x09008c08a09909508e08b08809a,
    0x08509809208d08909009408a,
    0x08f08708e08d09009408a,
    0x09b08e08708309108c09a094,
    0x19709700000019909919409418e08e18a08a08300000018e08e00007f07d07900009a0980930960900a109508f084,
    0x1a20a209e1a00a008300005600009f09708909609208c08f08e0a1090084,
    0x08f08709809508e090,
    0x08b09508409a08e090,
    0x09c087089092098094090,
    0x0970920840960a108f089090,
    0x08a09109809009a084,
    0x09309109a08c09008a08e084,
    0x08a09109809a09008e084,
    0x08d09f08408f0a1090085095,
    0x08b09209f08709308f08e09708a,
    0x09909309108c095084,
    0x08d08409a08a08e090,
    0x09f09508309209108e08c090084094,
    0x08d08308c09108209008a08e,
    0x08a09a08709109808e,
    0x09b08e09609108c094090084,
    0x09108c09008808a08e,
    0x0a00930a209508409a090,
    0x09708f0a108409a08e,
    0x08f09808909508e090,
    0x09008c09509d08d08e083084094,
    0x09308909d08d09808308a08e090,
    0x08f089091098095090,
    0x08d08608b09108209509a090,
    0x09609109709f08308a08e,
    0x18908909c0000340000a108d09608b09108508a09a08e,
    0x09509208d08309408e,
    0x08c08408209108d08e083095094,
    0x09108709709a08f08e,
    0x09b08e08d09108c094095084,
    0x09508c09408409209008d08a08e,
    0x19f09f19409418e08e18a08a08300000018e08e00007d03d0000a209608d09b08e0a009508f084,
    0x19909919409418a08a18e08e08500000018e08e00000019009008718208208900007d03d00a00008d08809b08609608f09509008a082,
    0x19909919009018e08e18a08a00000018e08e00007d03d00008b09b08e0a109a09408f08d084,
    0x18e08e00028e08e00038e18e00007d04100019909919709719509519409408318e08e00007d03d00008509b08a09609409909508f084,
    0x08b08e09509208a096090084,
    0x09209808309508a090,
    0x08a09a08708e098099092082090,
    0x08b08f08309508a090,
    0x08f08709109808e090,
    0x08b09c09509208a096084090,
    0x08208f09509409008a,
    0x08208f09509409008a,
    0x19c09c00000019b09b18908918708718208209d00007006c0000a208608309b09109008e08b08f,
    0x08e09009909b08b08f084,
    0x08708d09a0900a0095085,
    0x08d09008909509408a,
    0x09209809508909408a,
    0x08808509409108a08f08708d090,
    0x08309309609009908f,
    0x08e09b09909008908f,
    0x1890890000340000a108308f09b08a094098087,
    0x09709509b09008f08e094084,
    0x09708308f0a109b09508908a094,
    0x09f09c09b08308400002200009b087095093098094,
    0x09a09109b08a0990900a208f095084,
    0x08208e09b08a08808f09108d084,
    0x0a009109008f08d09a084,
    0x08a09008f08409109809a,
    0x08a09908609b08d08408f,
    0x19c09c00000018908918608618508518208219c09c00007006c00008a08209b09908d08608f,
    0x08609909b09308d08409a08f,
    0x0a109108608d08809a08709b08b085095,
    0x09209b08a08f08708e097,
    0x08e08908609109009208d09b08808a,
    0x08609409a09b08b085095,
    0x09608208f094099092097095,
    0x09108208609609009408f08e08a,
    0x09409209308d09908a08e083,
    0x09208e08b08809308f09b08a097086,
    0x09b086087094092093097,
    0x09209708a09b095084] = some [] := by
  decide +kernel

-- p = 67, a1 = 6, a2 in [17, 33], 106 certified tuples
theorem c7 : mainCheck2 67 6 17 17
    [0x1880880a100003d0000960830940a009808f099090084,
    0x08709409308f091098,
    0x09208609808e08a090,
    0x09109609a08a08e090,
    0x09308f08e09108a090086098,
    0x09a09209c0a2084090,
    0x0a109408409e0920a208a08808e,
    0x09208609809409008a,
    0x09208609809408e08a,
    0x08409109809409008a,
    0x0910a208608209408e08a,
    0x08c09008a08e094084,
    0x09708f0a108409a08e,
    0x0a109b08508308709709108d08f0990940a0088,
    0x09909708408e08509108209b08a08f,
    0x09a08a09908308f09b085095,
    0x08908e09208b095090,
    0x18808800006e0000a009308a0950860a2091082,
    0x19c09c00000019c09c18908918708718508518208209d00007006800008708509b09109608a08f,
    0x0930900a009508a0890a2094083,
    0x0910820950900990a208e08509a,
    0x19c09c00009600019600006c00d00019409418508518308318208219c09c00007006800008708609b09109008b08a09a,
    0x08f09108908e08d08a090,
    0x09208f08e086091090098095,
    0x19c09c00000019e09e18908918708718308319c09c0000780580000a208a08e09009609108d09a,
    0x19c09c00000019809818b08b18908918508518308319c09c00007803800009309108e08f09b08908a0a2098086,
    0x09309e0910a2095084,
    0x0a209d08408309a0940990950900a0085,
    0x09a0920a20a009b085,
    0x08b09409b08a08f099085,
    0x08d08a0a109b095085,
    0x08c08e0a009b085090,
    0x0a10850a2092082095090,
    0x09a09208b095090085,
    0x0a10880840920a008b095085090,
    0x19809818b08b18908918608618308319c09c0000380000910a109509708b08708a08f08e,
    0x09909108708908a08f09b085097,
    0x09108708b08a08f08e,
    0x08f0920a209b095084,
    0x08f0920a209b085095,
    0x08f08e09208b095085,
    0x09b09a08e085092097095,
    0x09c09108d0a108408508e,
    0x09908a0a00970920850880980890a109508e,
    0x28208208600038218218600006703400019209218f08f18508518308308418808800005600009b09908309509408a0a0082,
    0x19209200000018d08d18b08b18308318808818508519209200007807600009d0990a208a095083094,
    0x09b09808909509408a,
    0x09b08608509209809408a,
    0x18908908800005600008e08309b09008509408f08a09f082,
    0x08f09b08709809408a,
    0x09508a0930a2083084094,
    0x09108509208d09008a,
    0x09d09e09c09208e08a0a2083,
    0x09309d0a209f094083,
    0x09209809508909408a,
    0x09209108a0890950900a208e09a085,
    0x0a10850a2092082095090,
    0x08f08609108d09008a,
    0x09109008908709b08608b09a08e08a,
    0x08609a09509108d090,
    0x09009209808909408a,
    0x08f08909809108d09008a,
    0x09b09208d090086098094095,
    0x08a08f08609108d090,
    0x09009209808909408a,
    0x08f08909108d09008a,
    0x085099092098094095,
    0x0920a208a09b095083,
    0x08409d08a08809a0900a108b095085,
    0x09a08908709f0950a108508b0a0088,
    0x18908909c0000340000a109509108608b08a09a08e,
    0x08a0a209a08e094083,
    0x08a0a208509a08e094,
    0x09b08e085095093097094,
    0x08f08e08a09b0a209f083,
    0x18908909c0000340000a109109008908509b09608f08e08a0a2086,
    0x09909108f09b0a2095083,
    0x09e09d00003000008609a08908f08e0a1095085,
    0x0a108a0830840880920960a009909008f,
    0x08f08608d09408e08a,
    0x09108608b08f08e08a,
    0x08d08809408f08a08e,
    0x18908909c00003c00009309008809a09408e08a0a2087,
    0x08b08809408f08e08a,
    0x09108508b09b08f09008908a,
    0x19809818b08b18508518308318908909c00002c00008d0a108608b08a09a08e,
    0x19809819309318508518308309c18908900000019809819309318508518308309c18908900002c01c0000820a209108508a08f08e,
    0x08e09208609809408a,
    0x09108708b08f08e08a,
    0x18908900005c0000a108309308609a09b08709809408a,
    0x08c09008a08e094083,
    0x09a09b09508a08e0940a2083,
    0x09308609709a08f08e,
    0x09b0840830a00920a109608709708e08f08a,
    0x08e09108c095094083,
    0x09009708a08e094083,
    0x09209708a09b095083,
    0x08a08c09508e094083,
    0x08f09908e0940910950a2084,
    0x08a0930a2084083095094,
    0x08e09e09009d0a2084083,
    0x08f0a209b084083095094,
    0x09e08f0990a109708a09408e084,
    0x09d08908409b08e08508f08a092095097,
    0x09e08508409a08f08d08e,
    0x0a00a108308a09409908f088] = some [] := by
  decide +kernel

-- p = 67, a1 in [7, 7], 173 certified tuples
theorem c8 : mainCheck 67 7 1
    [0x09909c08b0870a009708c083,
    0x18608600000018408418308318708718208218608600007807600008a09609c0840a008c083097,
    0x08409009908e09208b,
    0x09b08c08f08b09208e083,
    0x08308f08e09108c09708b0a0087,
    0x08b09908309509608e092,
    0x08c08308f08e09209908b,
    0x08e09b09908409008b,
    0x0a009a08309008e09209908f08708b,
    0x08e09b08c0970a1088084,
    0x09a09909208a08b08309609b084097,
    0x18208208600005800009c09409609b09708b099087,
    0x09008608e09a0a008b083,
    0x09d09c08e09a09708b083,
    0x08b08d09208c09c084,
    0x08d084090096094092,
    0x09608d0830a209c08c09008e09208408b,
    0x08509f08d09008b087096092,
    0x19f09f18708718308318608609e00000019609600005e05d00009c09908409f09a09709208e08308b,
    0x0850900a108b087096092,
    0x0a208d08e08b0890a10880a0087,
    0x0950820a10900980930a008e08709108c09c083,
    0x08509709109c08e08d09a08b083,
    0x08f08e08d0a2094083,
    0x09509408508f0a208e08b0a10890a0087,
    0x08f08a0a009208e0a1086082,
    0x09f08609209108b08e,
    0x08509808e09609a08a,
    0x19a09a19909918708718208200000018708700006c06a00008508709c09208d08c08a096097,
    0x08d09f09108c09008e08608a,
    0x09408c0820970a109608a086,
    0x09109b09708309608a,
    0x09008608a09609208e,
    0x0840a008e08609008a096,
    0x09a09409f08309108e,
    0x08b0a108608209609208e,
    0x08308d08c09008e08a,
    0x09208c09008b08a09108e,
    0x18708700007a00009a09008409508b08e0a0097096083,
    0x09109b09708a083096,
    0x38618618500028608608500007c04300018c08c18408418308318708718608600003a00009509108c09208b09c097096083,
    0x08e08609109b08a083097096,
    0x08b08d09009c0a108a0a0083,
    0x09208d09f09108e083,
    0x09108709b08c08609709608a,
    0x08609f08a08d08b08c08f082092,
    0x09608d08f086095091,
    0x08f08d09c09508c09f083092,
    0x08509808e08d08f086095091,
    0x09b0980a108608b092,
    0x09e08c09008209609108e,
    0x08d0990980a008309c08609208a,
    0x0840860940970a109208c088,
    0x0860a009909208708c08a09a082097,
    0x08b08608d09f08c08f082092,
    0x08709909a08d09108f08a,
    0x08609408d09908a087097092,
    0x09109c08408b08d098082096,
    0x09b08d08b09908709509808a092,
    0x08609b08b08d09909f08f082092,
    0x08b09c08709b08e084097091,
    0x09f09b08f08a0820a109709109208c086,
    0x08b08d08c09009f095083091096,
    0x0a009209008b08c09708e084088091,
    0x09a08c0880940970a109208a086,
    0x0a108809f09b08300001200009608d08f095091,
    0x08309a09509f08d088091,
    0x09509108e09b09f086082,
    0x08b08d08c09f083096,
    0x08d08f09509c083096,
    0x09f08a08f08d0910950820a108e086,
    0x08d090083096095091,
    0x1a10a119509519309318408418208219809800003800008d09708609109508c09f083096,
    0x08609b09108309709608a,
    0x08408e09009e09a08208c,
    0x08508e09a09008d08c09e082,
    0x08a08c0830a109008208d,
    0x09c0910940850a108f08208c,
    0x08e09908309608f08d08c09e082,
    0x08508309008f08a09708d,
    0x09009f08b08309108e,
    0x08c09d08a09109008b09b08d083,
    0x09009f09108b08e083,
    0x08a0a109208e08d083,
    0x19509519009018e08e00001d00009108e0960940830860a108208c,
    0x08609208b09108e08c,
    0x09e0a208a08808c08e09108908d,
    0x08608209108f09e09608d089,
    0x18708709f00003a0000910860a209208a0900a008b088,
    0x08a0a109208e08d083,
    0x09609a08f08a09708d,
    0x08509a08f09409708d,
    0x08509a08f08a09708d,
    0x08c0a109308e08d083,
    0x08609208f08d08a08c,
    0x09609c08308609408d08c,
    0x08e0a109309708d08c096089,
    0x09e0840a008f08209608d,
    0x09e08708208c0a1097089096,
    0x08a0a008309608d08c,
    0x09609208609c09308308c08d,
    0x0a209a09308609608a08c08d,
    0x08e09e08408709608d08c,
    0x08e08608c0a008a097089096,
    0x09808408a09709608e08c08d,
    0x09609108d09a08609408e,
    0x09809309208e08308d,
    0x08308c09008e08d08a,
    0x0900960920a2086094,
    0x0840a209808708d09008a,
    0x19b09b08700004e00009209108909c08b08e09708d096095084,
    0x18508500000019b09b19509518f08f18e08e18508509900006005f00008f09308a09008c08e09108908d,
    0x08609108f08a097096,
    0x08e08308c09a09308d,
    0x0a109d09a09609008408d08509709208b08308e,
    0x09108b09209b08d083,
    0x08909709a08d09008a,
    0x09e08b08d0a009f09c083,
    0x09908b09709f08e083,
    0x09809409208e08d083,
    0x08e0860a109a09608c09408d083,
    0x08b09809708a08e08d083,
    0x08b08408a0900a108d08f082092,
    0x08c09909e08e09b085082,
    0x08509108f09208e08b,
    0x08409a08f09208e08b,
    0x08a09c09208e08d083,
    0x08a09c08409208d08e,
    0x09208f08d08b08c089091,
    0x09208e08408d08708f08c0a109808b088,
    0x09908408808f08209b08e08b086,
    0x08a09708f08e08c09508408d,
    0x18e08e08400004a00009008c08e09b08f08709e099082,
    0x09309108308a08f08e09608c08d09c082,
    0x09e09909308a0a009709c085082,
    0x0960890920a108808a09709c08209b085,
    0x09a08808d099094092,
    0x08308e09008b08d096,
    0x08d084090094096092,
    0x08408d099094096092,
    0x08a09609c08409208e,
    0x08b09c0840a109708d08808e,
    0x08b08809708f09c08a08708d08e,
    0x08f09409208e08308d,
    0x08509b09108309709608b,
    0x08408d09a094099096095097,
    0x09508f08b08509208208d09108e,
    0x08f09409208e08d083,
    0x08c09608e09109f088083,
    0x08a08c09c08e08d083,
    0x09709808409b0a109308d083,
    0x0930910a109c08508208c,
    0x18a08a00003f00009408d09b09008e09108b098096084,
    0x09309208f08b09f0a1089087,
    0x08a09c08709108e08c,
    0x09708f08a09c08709108e,
    0x08d08f09509c089091,
    0x08f08309509c08a09d090091089,
    0x08f08b09209b08d084,
    0x08d084090098094092,
    0x09f09008f08b08608d08c093092,
    0x08f099097098095093092,
    0x08f08709f08e08808a08c08d,
    0x08b09c08e09b08d084,
    0x09f08608309609109008f09408d08e08a,
    0x09309608c09f08808408d,
    0x0900a208f08d08808c08a,
    0x09509609c08f08e08a09f086082,
    0x09909308a08808609f09508408d091096,
    0x08e0910a109708f09308d084,
    0x08e09708f09308d084,
    0x09909709108609609f08f08a08e083,
    0x09c08f0a209f09309708a086] = some [] := by
  decide +kernel

-- p = 67, a1 in [8, 8], 243 certified tuples
theorem c9 : mainCheck 67 8 1
    [0x08a08308c09009908b,
    0x08a08c08709909008b,
    0x08a08309d09009608209908b,
    0x09008a09d08709908b,
    0x19b09b1840840a218d08d00001f0000a008409709408a09908e09508b0a1082,
    0x19309300000018d08d0a200005603f00009408309c0850a00900a108b08e082,
    0x09908f08a08308c09008e08b0a0082,
    0x1840840a200001f0000a008b0a209409a09509909008c083,
    0x18608600000018508519b09b00006c05f0000990940820a209a0a009708c08e08b083,
    0x18608600006c00008709b09908308c0970a008209508b,
    0x18608600000018708718308318608618508518208209f00000018708700007c06c06a00008508309509c09908c08a097,
    0x18608600000018708718308318608618508518208209f00007c06c00009108b08309b08208a09d095084090,
    0x18608600000019d09d18708718508518208218608600007c05c00009908d08308209509008b09d09608a,
    0x18608600000018708718308318508518208218608609f00007c05c00008b0a209509908c083090,
    0x18608600000019109118308318708718608618208218e08e00007c05c00009609508a0a009c099093083097,
    0x18608600018500008500007a04300018d08d18308318708718508518608600007c03c00009908309308a08409b09508b097,
    0x08d09108f0850980a108208b,
    0x08b09208308e08a09d088099,
    0x08c09b08508209009908b,
    0x08408308f09908e09208b,
    0x08e08b08a08808c08509709c082099,
    0x08409308f08e09208b,
    0x09908408f08608e0960a1094088092,
    0x08509c0870a009109008c09908e082,
    0x08509b09608209009908b,
    0x08309609908e09208b,
    0x08508f08a08c097095082099,
    0x08e08a09d084097099,
    0x09409209508c08f09908a08e083,
    0x09708309609908f09508a093088,
    0x09908a08708609208c0900a008e082,
    0x09d09609008709108c08608f0a008208b,
    0x08c09b08508209009908b,
    0x08b08a08509d098096082099,
    0x09d08f08708309b0850900a008208b,
    0x08f08a08708309d0850970a008208b,
    0x08a08308c092090095082099,
    0x09b0850a008b08308f08c09009909108e082,
    0x0850a009709609b08309908f08208b,
    0x08308f09509108c09008b099,
    0x18208208600000018808818c08c0a100005405200008a09d08c08308e09209708b099,
    0x18208208600005400009b09809009609108c09908308f08b,
    0x08d09809109009908f08c08308b,
    0x09008509b08208608c08e09108f099,
    0x0a108208508a08c0a009708708b,
    0x08308a08c0a009008708b,
    0x18208208600005400008209b09608308c08e09209708b099,
    0x08309609908e09208b,
    0x09d08e08809108c09509608309208b099,
    0x08c08e0a2084090099,
    0x09308409808f08708e09208b,
    0x09008a0a009308f0a108308b,
    0x08809d0850970a009108308b,
    0x09e09708d08708508f08e09208b,
    0x08508f08e0a008a08708b,
    0x08b09908409408c090,
    0x09108309309909008b,
    0x08d084090092094098096082,
    0x08f08d09808309908e096092,
    0x09809d09c08709908b,
    0x0a008709808c08b08e09008d08809a,
    0x08808509e08309908e09609a,
    0x08a08c09709c087099,
    0x09408e09209309708b,
    0x09109408c09c084090,
    0x09109408c09a08e090084,
    0x18208200005400009508408808509d09109009c099087,
    0x09309b08709909008b,
    0x08a09809d08709908b,
    0x18208209b00005400009d08f08308d09009a09908b09608a,
    0x08508f08a08c097095082099,
    0x08e08a093099084097,
    0x08a08c08f09509609108b,
    0x18208208600005400009c09b08508308208e08c09909008b09608a,
    0x18208209b00004c0000a009a09c09509208b090099087,
    0x08b09908409408c090,
    0x09408a08d08b08c09008e091087,
    0x18808800002e00008c09c09508309608e09a,
    0x08b08709909408c090,
    0x09709508309909608e09a,
    0x1a10a118808818b08b18a08a18308308518208200002c00009d08f08d08b09909a09609008c08e08a087,
    0x08b09908409408c090,
    0x09008c09109509608a0a0087,
    0x19d09d18708718508518208218608600005c0000830a008509009909309108f08b,
    0x08c09b08709909008b,
    0x08b09808a09d087099,
    0x09618500019608500005a03300018c08c18408418708718208208600006c00009908a0850a009308309008b,
    0x18208208600004c00009108208509d08309909708b,
    0x08a08308c09c090095082099,
    0x19d09d18708718508518208218608600000019d09d00006c06a00009d09209509b09409009c099087,
    0x18208208600004c00008309609b08709909708b,
    0x09009509109d087099,
    0x08f08308e08a09309708708b099,
    0x19d09d19409418a08a18508508618208200000019d09d19409418a08a18508508618208200004c02c00008209b09608309909008b,
    0x18208200000018c08c09800006c06500009909809408c08f08a0850900a108308b,
    0x09008c09b08e09108f087099,
    0x19d09d18708718508518208208600002c00008508a0a108709909708b,
    0x18208208600006c00008a08509409d09908709008b,
    0x09108e08209309709c087099,
    0x0a008f08a08208509d08309709208b,
    0x08e08a09108409d09708708b099,
    0x08c08e0a2099084090,
    0x0a008a09308509209708b,
    0x18808800000019d09d18c08c18b08b1880881830830a100006e06a00008c08a08709009809408308b09d082,
    0x09e09809709608b09409d09108308a08e082,
    0x09809609108e08a08b09d083,
    0x08208c09309409708b,
    0x08a09a08308c0a109008d082,
    0x08a08309009908f08c,
    0x09e08408f08a097093,
    0x09c0860830900940a108208c,
    0x09909308309b094096089097090,
    0x08b08f093094097083,
    0x18608618208209b00005800009d08408f08a09308d09a08c,
    0x08f08b0890950a209909a096083090,
    0x08609508d09d09a083094,
    0x18608600007c00009108b08608f0880a108c084093,
    0x08e08a08f084097099,
    0x0920880a108f09809108e083,
    0x08e08c09b0840a1097088093,
    0x08e08a08408f097093,
    0x08c09908e09b08508208b,
    0x08c08e09b09308b083,
    0x08509809009909208f,
    0x09c08508209809009908f,
    0x19709709618e08e18a08a00002700009909708d08208c0a109808808b,
    0x08a09009c08508209908c,
    0x19a09a19709700003700008209308e09109009808b08d08a08c088,
    0x08d08c08e09208308b,
    0x09008d08808708b0830a108c092085,
    0x08308e08b09809208f,
    0x08c09709008409908f,
    0x0920a109708409308f,
    0x08b0830a209609508808a09308f,
    0x09a08e0840a208f09808808a09909508c083,
    0x0a209409008909509208a09308c08e083,
    0x08e08d0910a108808f,
    0x09408609108b09808f,
    0x0a208d08c09509108f08b099084,
    0x0a108309009809308b,
    0x0830a209508209308f08c,
    0x09208308c09708209809308b,
    0x08e08c09e0a0085095092,
    0x09d09909b09e09208b088083,
    0x08d08c08e08509208b,
    0x09708d08209d0a009808808b,
    0x08209709009809308b,
    0x08e0840870a009309809009c08509408c082,
    0x09008e09b08d08b092098083,
    0x19f09f00000019f09f18708719109118c08c09600004003f00009109308a08e08f088098,
    0x08d08c08e09208b083,
    0x0900850a208e09209308b083098,
    0x08e09809308509208b,
    0x09709309009c085082099,
    0x09b0910890870a109008208e09d09408309809308b,
    0x1a20a200000019d09d18f08f18c08c1870871830830a000005004e00008b09a08509009108e09d094083,
    0x08309609b08e08209908b,
    0x08c09208409b08d09308308b,
    0x08e08d08a08f084097,
    0x09108309309909008b,
    0x09108308f09709008b,
    0x08308e08a098093099,
    0x08508a08f09709008b,
    0x09e08409b08309309909708b,
    0x09308f08e09108c084087099090,
    0x08a0930a008508909708b,
    0x19809818c08c18b08b18308318808808400000018808800006e06a00009108e08f09c09409809008b082,
    0x08b08a08f0a208d094098090083,
    0x09309908c08d09109c08b083,
    0x0830930960920a1094087,
    0x0980940a109c08408b,
    0x08508b08d09909208f,
    0x0920a108309708f08b,
    0x1870871840841830831820821a00a009600007500008b08c08e09008808d09a,
    0x08c08e09209308308b,
    0x08b08c0a108d08509a,
    0x08809008409908f0a109a085,
    0x09609108f08a08709808c083090094,
    0x09509a09c090098084,
    0x09308b09d084098090,
    0x08d084090096092094,
    0x09308b0a1084098090,
    0x08508d096092099090,
    0x18608619709708300004e00008d0a00a209509c08e08709108c,
    0x09108e08409808508c09009c082,
    0x08d08b09c08e08509a,
    0x09c09808e09109009d083094,
    0x08c09909309408f08b084,
    0x08508b08d09909208f,
    0x08209709809909008f,
    0x08a09809d099090084,
    0x09908e08d08f09b08b084,
    0x08409108a09808d08908f08b,
    0x08d09908309309208f,
    0x08e09b087090098094,
    0x08709108a09808d08908b08f,
    0x09409b08309708f08b,
    0x08c09909709008f084,
    0x08f08408c09309408b,
    0x08e0910a108d08a08f088,
    0x08509508a09308409909d083,
    0x08f08e0a2099090084,
    0x08b08208c094093099090084098,
    0x08f08e08b08c08d09a084,
    0x0850a009e09209808c084090,
    0x08d0a009208c084090098,
    0x08209c08409909809008b08f,
    0x0930870950a2099090084,
    0x09309808708d09909109008f08b,
    0x08308d08a09008f08b,
    0x08f09009a09109909709508b0a2084,
    0x09808d0960950a2084,
    0x08f08e0a2099090084,
    0x08e0940840980950930a008609c082,
    0x09008f09308d0a2084,
    0x19c09c18908918708718f08f08600005600009a08c09c09808508209d09409008b,
    0x09209809909409d088083,
    0x0910820980a0093085092090,
    0x08a09408c09809d099084090,
    0x09d09708e09908f08d09308309b08408b,
    0x08e08808708d09d08509708f08a08b,
    0x08e08d09d0870a2099084090,
    0x18808800038818800028808800006503200019209219009018c08c18308308418808800007605600008c08408b0830940980930a0082,
    0x19209200000019009018b08b1830831880880a100000018808800007807603600009c09508209809909d083094,
    0x18808800000019009018b08b18808818308308400007603600008a08209c08d0a208c08b083094,
    0x19009018b08b18808818308308400000018808800000018208218c08c09e09c08908700007603600a00009709108c08e08209d08d08b09808a,
    0x09f08900005000008c08d0a009809308b09a085,
    0x18c08c00000019c09c08800007905600009e09408509008709308f09f08e0830a2082,
    0x18608600005800009408e08a0840a108209108509008f09c083,
    0x09508e08609408209808709f0a208b09008c,
    0x09d09c09808e08d0a2083,
    0x09c09809909d094083,
    0x08c08d0a209c094083,
    0x0970a208f08e08208d08a08b09d083,
    0x09408508b09508d09a,
    0x09508808209709808d0a208b083,
    0x09609308b09508608d08e08509a,
    0x09008209209709808d0a208b083,
    0x09608609409208b093,
    0x09709008808b093098,
    0x09008e0a209d094083,
    0x08c09508e0a2094083,
    0x08e08c08708d091090] = some [] := by
  decide +kernel

-- p = 67, a1 in [9, 10], 338 certified tuples
theorem c10 : mainCheck 67 9 2
    [0x09218e00019208e00002c01600019509518508518f08f1890890a200003f00009909009208c09508e08b0a1082,
    0x09909209108b08e083,
    0x09908f08c08a08b08e0a1092095082,
    0x19909900004f00009a09609108f09e08d08a08c0830a108e08b082,
    0x08c08e08b09a09e09308a082,
    0x09909108b09208e083,
    0x18408418208218708718308318608608800000018708700007606600008908309509a09708a09209909c082,
    0x18708718208218308318608618508508800000018708700000018d08d09818b08b08408f00007606600700009e09608b08d08909508a0a1092082,
    0x09b0970a108209a08a,
    0x18708700000018608618308318508518208208800007605600009609508509d08b09c094082097,
    0x08409b00005000009409d09208e0a008a09a082,
    0x18708700000018608618308318508518208209f0000760560000890a109409709608a09c092082,
    0x18708700038718700028708700007604100018c08c18308318608618508508818708700007603600008808308209c09509209a09708a,
    0x18c08c18a08a18308318508518708718208209f00000018708700007603600009b09609508d08708a0a1085097,
    0x08b09c0a109a08a082,
    0x09509409e09a08a082,
    0x08d09408208c09009a,
    0x08d08b0a108a08c09008e082,
    0x18608600006e00009c09909608b0830a008c08a084095090,
    0x09008b09a09108e082,
    0x09208b09108c09008e,
    0x09309208b085095090,
    0x09008a09609908209109a095,
    0x1a00a018b08b18d08d18308318608600007e00009108309c09709508b09608a082,
    0x09108309a09208b095,
    0x08209109909a09209008b095,
    0x08b08d09009109508a09a082,
    0x09008b09a09108e082,
    0x08709b09008208b095094097096,
    0x08f08b08e09d08209608a,
    0x08e08208609408d08c090,
    0x08208b09909208e08a,
    0x09b09509308b08908d08709d0990970a008609a,
    0x38618628408400028608638418400007e05100018a08a18c08c18408418708718608600002e0000850a108d08209008b09509608a,
    0x08309c09208208b095094096097,
    0x28208208408308600038218218418318600006e03e00019509519d09d08e08b08a00005100009f082083096092095,
    0x08a08309a09208b095,
    0x38618609438718700028608619428708700006e04100018408408818708718608618e08e18308300002e0000840a008a09709509608e08b083,
    0x08208a09a09208b095,
    0x09b087084082091094093099096095097,
    0x28b08b19218800038b18b09208800006e06c00018208218d08d0850a20980000070000a108b09509d08a082,
    0x09409209e09a09108e08a082,
    0x09108b09508d09009a083,
    0x18d08d0880a209800000700009109508b08e09d08a083,
    0x19009018d08d18708708f00005f00009809608d09508b08a08208309a,
    0x08e09409e09609a083,
    0x09108b09208e08a083,
    0x09509409e08208309609a,
    0x08f08b09109708e08d0a1083,
    0x08f08e08b0a1092082,
    0x08f09909208e08b082,
    0x08d08f0a109208b082,
    0x08a09609908f092082,
    0x09408f09208e08b082,
    0x08308208b08a08d08f092,
    0x0970a109c096099082,
    0x08809209c0850900830990a1082,
    0x09009808f0a109c099093096091082,
    0x09909109509208e083,
    0x09e09208209108e08b,
    0x0940980910a108e095082,
    0x08f09c09908b092082,
    0x08b0a109208c08f09908a082,
    0x08e08a08208c09b085097099,
    0x09f09709409308d00000700008d08f0a108308b092,
    0x0a008209208b09108e,
    0x09208b08209808e08c08f086091,
    0x0a009709908c09e082091095,
    0x0970a009808c08209108308b092,
    0x09e08e08b09909a08a092082,
    0x0980a108e08209908b,
    0x08f09d08309608e08208b099,
    0x09c09b08e08d09109f082,
    0x08308f09109209908e08b082,
    0x09d09909c08208308e08b,
    0x08308d08a08c09008e,
    0x09a0860a008c08a00000d00008209608b08d090,
    0x0a209f09c08208309108e,
    0x08209309509608c090,
    0x08809f08308d08a08c09009108e,
    0x0940a208a08708d09008e,
    0x0a009609109a09d083,
    0x09408f0a208a09708e083,
    0x09708e09909c09108b083,
    0x08b09f0a109a09c082,
    0x09809a09509c099092082,
    0x09908c09f09509c082,
    0x08b09809008c0a108208a09a,
    0x0980a008a09a09c082,
    0x09809708a09109a09c082,
    0x0980970a10a0092099082,
    0x08a0920910a108509709c099082,
    0x08208d09a097092099,
    0x19709700007b00009a09809009308c09908f08d09c096082,
    0x09808f09508b09909208a082,
    0x09f09108a0a1082099,
    0x09108b08409c08d09808609a,
    0x08b09808d09009208208a,
    0x0980a009c09208a082,
    0x09809008f08d08b09909208208a,
    0x09608809d09408209208f09108a,
    0x09b08708208f08b0a109208d08808a,
    0x09608c09308a08b092099097082,
    0x09808c08809908708309609509d09208e08b08a082,
    0x09308a08f095099092082,
    0x08c08e09b087085099097,
    0x08c08e09b09f08a082,
    0x09709d09c08308b09a,
    0x08309409708b09208a,
    0x19709700000019209219109118e08e18b08b18a08a08300007f07d00009a09309008c08a08f09609c091082,
    0x19109100000019b09b09e00006a05800009f08909a09308c09809208a0a1082,
    0x18a08a00003d0000a009409008e09108b096082,
    0x09709009408c08208e09208b0890a1087,
    0x08b09308409809a091,
    0x19809819009018208218308318908918408409e00000019809800000019109118e08e08d08b18608608a00006c06b0250000a209509109208f0a108e09008c082,
    0x08b08c09f09508709109a,
    0x08b08c09008709a091,
    0x19109109d00005200008c08b08708409309809a08e0880a1086,
    0x0980840990820910a1092086095,
    0x08a08e08c09008208b09a091,
    0x09408709109c08c09008e082,
    0x08308d08a08c09008e,
    0x08308d08c09008a08e,
    0x09709009108209208a08e,
    0x09408709108c09008e,
    0x0a008a08b09a09008c091087,
    0x09708b08a09a08709108e,
    0x09c089085082000022000090091096099095,
    0x09108a094098096082,
    0x08f09408b099084090096,
    0x19b09b19009018c08c00007f00008b09609309a09808f08d08a082,
    0x08208b099094098096,
    0x08f08a08b08d090087099096,
    0x08b09608209308f091,
    0x09308b08c08409808f08609a091,
    0x09608b08d09309809a09108f084,
    0x09409508b09308408d09809a,
    0x08a08209308b08308d09009a,
    0x08f08a09d08b09108208609a,
    0x09309508c09f090099082086096,
    0x09709109909508b08208a08609a,
    0x18c08c00007300009f08d09b08209009108a08609a,
    0x09e08608e08a09b09609008f084091,
    0x08708209209008b08f08e08c088091,
    0x08609409808b092095,
    0x09408608b092093097,
    0x08e09009409e08c082,
    0x08e09009409e08c082,
    0x09308b09e08f08c082,
    0x08e08b09509409e08c082,
    0x19909919209218b08b1860860a219509500000019909919209218b08b1860860a219509500003702f00008f09309008e08b08c09e082,
    0x08b08a09908f08c082,
    0x08e09008a09a08c082,
    0x08e09008d0a109e082,
    0x09008a09a08c0a1082,
    0x08e09009a0a108c082,
    0x08e09008d0a109e082,
    0x09809608f08409909708e09008d09e082,
    0x09e08a09d09008d082,
    0x1950950a200003f00009709308c08f08b0a1082,
    0x09108a09908f08c082,
    0x08e09009409e08c082,
    0x09b09208e0900a108a09a08c082,
    0x1950950a200001f00009c09308b08f08c09e082,
    0x1950950a200001f00009009909508e08b08c09e082,
    0x0880a108d09008e08509e082,
    0x08b08a09908f08c082,
    0x08b08f08a09d08c09009e08d082,
    0x19909918f08f18e08e1860861a20a200003f00009e08e08a09209a08c09008d082,
    0x0900880850830a108c08a08208d,
    0x09d08a08c0a108208309008d,
    0x18c08c08a00000019509500006903f00009e09709408a08e09008f08d09f09c08c082,
    0x08a09009908f08c082,
    0x1950950a200001f00009408a08e09009f08f09e08c082,
    0x19909918f08f18b08b1860861950950a200001f00009709308b08f08c09e082,
    0x08e09e08309409008d08c,
    0x19509500005f00009208608e08c08f09909008309e082,
    0x19909919209218e08e1860861a00a000000019209200005f04f00008b08609708c08f0990900830a1082,
    0x09008309609c08208a09408d08c,
    0x19909918f08f18e08e1860860840a200001f00008e0830a109009908f08c082,
    0x1950950a200001f00009709509308e0850920830960940a108c082,
    0x09408b09e08208508f08c,
    0x1a20a200000019909919509518f08f18b08b1860861a20a200006005f00009409709308c08f09909608309e082,
    0x09708f09109008d0a108309e082,
    0x08408208b08f08a09708d,
    0x09009f08b09108e082,
    0x09509108c09009308b08e082,
    0x09009f09108b08e082,
    0x08a0840a108c08308b09308e,
    0x08a08608408c0a108308e08d,
    0x08c09d08a09109008b09b093082,
    0x08b09508c09e09008d083,
    0x19a09a00004f00008c08b08f08a09e09d08d083,
    0x18c08c08f00007300009709409609209008b09b093083082,
    0x09208a08c09c08b08e08d083,
    0x28808828308300038818838318300005c0160001940941860861850851a20a218f08f00004f00009709508c08b09e096093083082,
    0x08e08b09e08a09208c09c093083,
    0x08c09e09109b0a1083,
    0x0970a109108b08308e08d,
    0x08b09c09409e08c082,
    0x09509108e0900940a108c082,
    0x09e09208e08c08a09409008d082,
    0x08e0930910950a108c082,
    0x08e09009409e08c082,
    0x09c08e08b09509409208f09e08c082,
    0x09308d08a08b08e09209509e08c082,
    0x08e09609409e08c082,
    0x09509309208b08e09008c09408a08d082,
    0x0920a209008208a08d,
    0x09709008a09e08d09c09408c082,
    0x09c09008a09909309508c082,
    0x08e09009408a08d08c082,
    0x09508b08e09609409208f09e08c082,
    0x08e09e08309409008d08c,
    0x09608e08309009709408d08a082,
    0x09c09209509308309f09009408d08f08a082,
    0x08b09c0940a108308608c,
    0x09208f0950a109908309408e09008d08c082,
    0x09908b09708e08508d09409308a09508c082,
    0x09509008e08909408b08808a08d08c,
    0x08d08c08b08509c09409e083095092082,
    0x08209208b09108e08c,
    0x09609709a08c08809809308a0a1089,
    0x08c09008d09408909808e,
    0x1850851a00a009000007900008b09e08209508a08c08608d,
    0x09009e08208609708a08d,
    0x19b09b18508508700006c00009b09109e08c08a08208b095093,
    0x08e09e08209609308c,
    0x0a209309e09108908f08b083,
    0x09708208b09008509508a093,
    0x08b08c09109509008d083,
    0x09209b09008a08d083,
    0x18c08c00007900009609009509109809309c0a0083082,
    0x09109008a08b0a209208e08d083,
    0x09b09a08c08b09709809008e08a08d083,
    0x08309709009808e08d,
    0x18f08f00003f00009809008e08a0860a009909309e09709a082,
    0x08f09d08309609308209008d,
    0x18408400005000009808c08909708809508e0a108208d08b09c085,
    0x08f08209c08c09709a09409208808d,
    0x08209a09408f08a097,
    0x08209a08f08a09708d,
    0x08e08608308f09409d08b08208d,
    0x08f08c0a108309308d,
    0x09a08608909809608809009109e08e08a083,
    0x08209608a08c09008e08d,
    0x09908809709108909609209b09c08b093083,
    0x09f09109309b08a09d082,
    0x09a09b09409c09808e08d083,
    0x09b09a09409d08d083,
    0x08e08b08f09408a09d083,
    0x0860a00820a209a09808e08308d,
    0x09108b08f08a097083,
    0x08a08509109a09708e,
    0x09309d08f09e09108b08e08d083,
    0x08f08208309a093094097,
    0x08a08c0a109308d083,
    0x09108508b09308e08d,
    0x0a208e08309508909008a08f0840820a108d08b,
    0x08f08c0820970a109408d090089,
    0x08208a09709a08f08d,
    0x09808a09e09709609309509209008909c082,
    0x18a08a00000018508508700007904c00009809708309208f09308d08909c08409508b,
    0x09e09a09209108a09f09c082,
    0x0880890a209209a09708a095085,
    0x08f0880850a109309609208c09c08909008a,
    0x08b09c08308608c09408d,
    0x08f08309709a08c0a108b08808a,
    0x09308f09608b08709d089090,
    0x09308f09608b0870a1089090,
    0x08209108a09308409509a08c,
    0x08d08a09309108208e09a08c,
    0x08a08409809108e090,
    0x09309108d08308509a09408e,
    0x09209109008d09608b084095,
    0x0a109409308208b09009108509a08e,
    0x09108b08509509309a,
    0x09e08c09009f08608309c082,
    0x09109308308b09a08e,
    0x09809208d08309408e,
    0x28a08a19718e00038a18a09708e00007d03f00018d08d19109109209808f00004300008a09308408709009608d,
    0x08a08409809008f08d,
    0x08f08308c09a09308d,
    0x09509309208309809b08908f08e09d09008d084,
    0x08208708909509a09d09008d08b08a,
    0x08d082089099095093096,
    0x09709509808209b09008308a08d,
    0x08c09208b0a209708a083,
    0x08208b09609308c09a08408e08d,
    0x08c0820a109609a083093094,
    0x08a0a009d08208609409a,
    0x09508a0a008208609608c,
    0x09a08208a09308d08c,
    0x19109108e09808f00002300009308f08608309009a08d,
    0x18908900006e00009509308308508609409a08d09d088,
    0x08209009209508a093,
    0x08b0910a208209608c08a,
    0x08e09d09e08208609608c,
    0x09308208e08a08609a09008d,
    0x08b09308409808f08d,
    0x08a09008f08b0a209308608d09a,
    0x0820a209208809008d08a,
    0x08209409008e08d08a,
    0x1850850870000480000990830900910a208d08909609508b,
    0x08d08b098092090089096095,
    0x09209109008d09608b084095,
    0x19d09d18308318908918408409f18508500004800009209108309708d0960890a208b095084,
    0x09809409209009608408b095,
    0x08c08209809109508d,
    0x0980930a009f09c089082,
    0x09109508d08c08b0a2093094083,
    0x08a08308c09a09308d,
    0x09708209609a09308d,
    0x19209200006c00008a08809a0a208909508b09009409d082,
    0x18708700006000008a0890880930830a2092082090,
    0x09708909008a0880a2092093083,
    0x0930990920890a2090082,
    0x09909008f09508a09a08c09608b0920890a2083,
    0x08b0980a20930a0082,
    0x19209200009900019900005402700018c08c18d08d18808818608619209200007807600009b09809508309609d082094,
    0x0880a008308b0a208c08208a094,
    0x08809108308b0a208c08209408a,
    0x09e08c0a009108a09f0a2082,
    0x09d09009809409208a0a2083,
    0x08b0a209d09408d083,
    0x08b09508c09408d083,
    0x09209809009508d083094,
    0x08b0920a209408d083,
    0x0970a209108b08908e09d08308a,
    0x08608b09509309a094,
    0x08c09709208a0a208b088,
    0x09508209309a08d090,
    0x09108208f08508e09a09308d,
    0x0930870830890880990a209809709008d08a,
    0x09e09709209108a09f0a2083,
    0x08b09809708a08e094083,
    0x08c09008a0980a208d083,
    0x08309709009808e08d] = some [] := by
  decide +kernel

-- p = 67, a1 in [11, 13], 346 certified tuples
theorem c11 : mainCheck 67 11 3
    [0x08d08e08c08209508f,
    0x08c08e09009f0a1082,
    0x09808e09009f0a1082,
    0x08a09809009f0a1082,
    0x08f08c09c09009f082,
    0x09808e0900a109f082,
    0x1950951830830a018a08a00003d00009909608408c09009808f08d0a1082,
    0x09809509209009e0a109f082,
    0x09109808e08d08608f08c0880a1082,
    0x08d09b08e09109e08c082,
    0x08d0a108e09b09e082,
    0x08e09a09509808a09308c091082,
    0x09c09109b09309508f08c082,
    0x08c09308e09b09e082,
    0x08b08608309109809509009208f08d08e09e082,
    0x09809c09309b08e08b082,
    0x08308c08b08a09809109909008e08d082,
    0x08b09809008d08f08c0a1085,
    0x09008d08f08c0a1085082,
    0x08b0a109008d09e09108e082,
    0x09d08400006c00009609e0950a109208b08e082,
    0x38718718538418400028708708528408400004e0190001820821a20a208618708718c08c18808800005600009c09108a08e08d09008c099088,
    0x09409b09808a08c09309108b08e0880a1085,
    0x09709208e0a109b099082,
    0x08d09e08f08e09208b082,
    0x08a09009908f092082,
    0x09808a08d08e0890820920a108508b,
    0x0830a109808808e090099,
    0x09909708c08f00006100008a09809008d082,
    0x0830820a108a08409208d08b,
    0x08a08508309908f0a108208b092,
    0x08f0a209c09009f082,
    0x09c09009908208f092,
    0x08a09009908208f092,
    0x09108208a08f097099,
    0x09809308808e09b08d08c08f082,
    0x08c08309508208e09b0a109708808d,
    0x08c09e09009c099082,
    0x08f09708e09b099085,
    0x09209c09908e09b085,
    0x08f09708508e090099,
    0x08b08a09708d0990a1085,
    0x08e08a0a209309b085,
    0x09809c09609908f08c082,
    0x09009c09908f08c085,
    0x09709e09c082085096099,
    0x08208a09808e09008d,
    0x09308f09208e08308b,
    0x09e08308208b08a09208d,
    0x09209c08e09b08d085,
    0x08308a08c08e08d08b,
    0x08f0a109a09809b088085,
    0x09a09309208808b09108e,
    0x18708700000019d09d18708718608618208218808800007006e00009008d08409908f08c0a108308e,
    0x09e09109509208508b09308e,
    0x09b09009908908f092,
    0x0a208f08208609e09108c08e08b08408d,
    0x09b08208c09c09508f083092093,
    0x08e08809708a09808f092093,
    0x09d09108409209009508c08e08808d,
    0x08308209208a09808e095097088093,
    0x0960a109b08308508d08b,
    0x09e09009c082096093,
    0x09208e09b08308508d08b,
    0x08f08e09b082095092,
    0x08208b0880950980a108e085,
    0x0960a109b09308b085,
    0x0a009009608f09c08c093085,
    0x08e08c09109b096093085082,
    0x09e0820950a208f083092093,
    0x0900950a2096093085,
    0x08e09b095093092083,
    0x08a09b0950a208d083,
    0x08e08a09309208508b,
    0x0a208f09b09509208e08d083,
    0x09b096085095093092,
    0x08c09e09b0a109108b083,
    0x0900a208f09208308e08d,
    0x09309e09109b08508b,
    0x0910840a109708808d08e,
    0x09909809b08c08e08b092082,
    0x08c08e09809009f082,
    0x09909809509208c08e08b085082,
    0x09c0910a109309508c082,
    0x09309108e08c08b08d090098082,
    0x09208e08f08208c0a1095085,
    0x08c08a09f09509108e082,
    0x09208d08a08309409108e09508c,
    0x08a09009909208f082,
    0x09e09809609108e08609d09b09208409008c082099,
    0x09709909808208f08b092,
    0x09208308909108a08d08f,
    0x08e08b0960a109908f082,
    0x08d0a108b09208208f,
    0x08c09308b09e08208f,
    0x08308208b09209708f08d,
    0x08e09108a09908c082,
    0x09708a09308308b092,
    0x08f0820a108c09708809b08508d,
    0x09508e09108a09f08f082,
    0x09108e09508808a09908f,
    0x08e0820910830a109008509908f,
    0x09408e09108a08808d08c,
    0x08308e0860950a108c08d08a082,
    0x09b08308e08209509708a08d,
    0x18a08a09700003f00008d09b09008e09108b082098,
    0x09308208c08e0870a108b089098,
    0x08209808b09108e08c,
    0x08a08e08c095084093,
    0x09e09a08209808e08c,
    0x08209808f09108e08c,
    0x09009308b095082098,
    0x08209208f09108e08c,
    0x08e09709308b095098,
    0x08e09308808b095098,
    0x0a008b08f08209809108e,
    0x08d09608f08c09e082091093085095,
    0x09e090082098095093,
    0x08f0a108308609509308c,
    0x09508e09e08c08f08209608b093,
    0x09008c09509e089084098093,
    0x09e090098095093085,
    0x08209009508a093098,
    0x08e09508808a093098,
    0x08d09b08808b095098,
    0x09409108508c09508e,
    0x0a208d09408209109508e,
    0x09e08b09209708f08408d,
    0x08309709809408b092,
    0x08e08c09508f08408d,
    0x08a0950930820a109808608e08c,
    0x08c09c0980a209308d084,
    0x08f08c09408e09e095098092086082,
    0x08c09e09508f08408d,
    0x0910930a208208d08f08608c095,
    0x09108f0a209308408d08c095,
    0x09e09b08f082091095093,
    0x09e09509308208f08c,
    0x08b09e09b09308208f,
    0x08c08208b08609e09708409308f,
    0x09209b08a08c08409508d,
    0x09708e08c08b0a208209508d091086,
    0x09208c08209509308f,
    0x08e09b08209109508d,
    0x08b08308e09709308f,
    0x08e09108c09508408d,
    0x08b08e09708f08408d,
    0x09208e08408208d09b08909508f,
    0x08a08e08c09508408d,
    0x09508e09708f08408d,
    0x08f0890830a208a08408c095093,
    0x08308c09e08b08908f08d,
    0x08308c09209708408f095093,
    0x0970a009b082095092,
    0x08c08609709508a093,
    0x09308c09109b082095,
    0x08309708a09308b092,
    0x08b08308e08a09308f,
    0x08e09b08308509308c095,
    0x09808309608c09308208f095,
    0x08308208e09108c09508d,
    0x09208308e08209308a08d08c095,
    0x08c09109c08e08d083,
    0x18a08a0a200001f00009908c09a09609409808e090082,
    0x1850850000001830830a200005601f00009b09808c08b08809909208e09408d09f082,
    0x09608e08908209009208d099,
    0x1830830a200001f00008e08c08409608209909809008f08d,
    0x09608e08408209009208d099,
    0x08d09808608f09908e09108809f082,
    0x09a08d08c09e09009c082,
    0x38718718500028708708500005801d00018a08a1880881820821a20a218708700004c00009909609c08e09008c094088,
    0x09a09909709e09009c082,
    0x08d09309009c099082,
    0x09808d0990a109009c085,
    0x09c09809309b082085099,
    0x09e08b08609709a08809c09809909108d09408e082,
    0x08f08c09809108b09909208e08d09a082,
    0x1a20a20002a20a20003a21a200004800d00018c08c1880881870871820820861a20a200005004c00008d08608c09908e09109f094088,
    0x09909809308c0a009f0880910a209a08b09709408e085,
    0x09108c09f08808d099,
    0x38718718538418400028708708528408400006804d00018a08a1880881850851a20a218708700002c00008309c08409108e08c09009908d,
    0x09608c09f08808d099,
    0x0880850920a209c08f08d08208b,
    0x09808f09d08e09b082099,
    0x1a10a100003400008f0830a209b08e08208b099,
    0x08d08c0980820a108409209c08508b,
    0x09408708a0980890920a108508b,
    0x08f08309809b08e08209008d,
    0x08c0a109b08208309608e08b08d,
    0x08408b09009609808a08f097099,
    0x09308c08308b09a09708809f082,
    0x09a08f08a09308e09b0900a208b082,
    0x09909309408f09009709c085,
    0x09309008e08b09e099082,
    0x09809309009c099085,
    0x09808d0a109c09b085,
    0x08f09708e09b099085,
    0x08f0970890a009209908e08b082,
    0x08208e08b09308a096092,
    0x09308f08e0a109f08b09e082092099085,
    0x09408b08a0a1097085,
    0x09409b09808e08d09c091082,
    0x09b09c09e08f09408809208d,
    0x08209a08f09409208d,
    0x09509709908f09409208d088,
    0x08308f08c08e08d08b,
    0x19d09d00000018308309b00005800e00009b09008208e09c09108b09a08c08308d,
    0x19709700000019709718a08a19109119609618e08e18b08b08300007f07d00009208b09e09009909f09109308d082,
    0x19c09c09e00005600009f08b09e08908c0930a1096090082,
    0x09509209e08e090082,
    0x08209608b09108e090,
    0x09509209e09c082090,
    0x09308909608b0a1082098090,
    0x09809008b08d09f08c08f099083093,
    0x08b08e09f082093091,
    0x1a20a200005000009308a08809f08d09908e09008c084,
    0x0a209208f08b09008408e0860930a1088,
    0x09509708808d099093,
    0x09e09608a08709108e090,
    0x09609209e08209008e,
    0x09209108b0a108408709c08508e,
    0x19f09f19d09d1830830000001a20a200005004800009608a0a209209a09108209008e,
    0x18708700000019d09d18808818208218708700007006800008d08809409009c08c08408e,
    0x08d08808a08c09008e,
    0x08209609e09309a087091090,
    0x09a08b09308809808f08709108e,
    0x09509608e09209008d093099,
    0x09b09308b0820950980a108e085,
    0x1a20a219d09d19c09c18f08f18c08c1870870860000001a20a200000018d08d08a09b18208208b00005004802500009008d08908209809909109a09d083,
    0x19d09d1880881850850a00000001a20a200005804800009909008a0910a209709a08208e,
    0x18708700000019d09d1880881870871820820a00000001a20a200007006802800008d08c09909109c09408308e,
    0x1a20a219d09d18c08c1840841830831820820860000001a20a200006802800008b08809908308209d09a09108e,
    0x18708700000019d09d1880881870871820820a000007006800008d08f08c09c099083093,
    0x18708700000019509518508519d09d18a08a18808818708700007805800008c08208d09d09909509109008e083,
    0x18708700000019d09d1880881820821870870a000007803800009508c08508409d09209909408d093,
    0x18408418308318208200007800008c08708809d09009409908e08d,
    0x08208b099094098096,
    0x08c08209109308d08b,
    0x08208b08d09908f092,
    0x08d09908309308f092,
    0x08c0a109909608b08d093083,
    0x19509518a08a18308318508518708700005800008c09708e0840a108309608b08d,
    0x09308208308d09b08509608b,
    0x08b08c09909409509809609308d,
    0x09909b08208b096093,
    0x09708509a09b08808b092093,
    0x08809409708b096093,
    0x28208200038218200006103800019509519009018308318508508700005800009708a08408c0a108309308d,
    0x08b08309908409809309609109008e09e082,
    0x09209c08408709908e090,
    0x09008a09209308308d,
    0x19d09d08700005800009408509008a0a208e08d083,
    0x08f08308e0850a009908d09809308b0a1088,
    0x09309109908309609b08508b,
    0x08e09409609509809308b,
    0x08f09808d09c091082,
    0x08f09108209509808d,
    0x19d09d08700005800009708409109c08309308d,
    0x18f08f08600000018d08d00005803d00009508c08309c09a0910a209008b082,
    0x09108d0a109b08b085,
    0x18d08d09600001d00009e09608a0950900a008b0a2088083,
    0x08e0a00a209b085090,
    0x09a09808808b0820950a2090085,
    0x08e08d083096090099,
    0x09609909108a08209508e08b093097,
    0x19d09d00005800009008808d08208e0990960950a2083,
    0x09e08a08f0a209b08508b,
    0x09608409008b095097,
    0x09408a0a00880850a109809509708e08b,
    0x09b0950930a00a2082,
    0x19209200000018d08d18b08b1830831880881850850a100007807600009a09508c08308809808d09f082091,
    0x19a09a18608618a08a19209218c08c00007800009b09209408509508308a0a2082,
    0x09b09009108f08a0a209f082,
    0x19509519009018808818408418708700000018408400005801800009508809908a0850930940a2083,
    0x0a009009b09508e08a0a2083,
    0x09b0950940a208d083,
    0x09b08208a0950a209409808d083,
    0x09b0950940a208d083,
    0x09b09509909409d088083,
    0x09008a0a209308d083,
    0x0900a00850a109809308b088,
    0x08a09a08e0940a2083,
    0x09109709609a08808e09409d083,
    0x08a08e0940a208508b,
    0x09b08e085095093094097,
    0x08d09908f092093083,
    0x0930990960950a2083,
    0x0a20a009808a08908808708209c08b0850a1096093090,
    0x08c09109c08e08d083,
    0x09a09e09b08a08b0a2083,
    0x1940940000300000a10a00920870830820980a209a09308e08b,
    0x08e0910950a208d083,
    0x09008a0a208e08d083,
    0x08d09b0910950a2083,
    0x08a08c09c08e08d083,
    0x19509518a08a18508518408419d09d08700002c0000840970910a108308e08d,
    0x19509518a08a1880881850850a008700002c0000970940960950a209308d083,
    0x19d09d08700002c00009008a08408c0a108308e08d,
    0x19d09d00002c0000990880860970960950930940a2083,
    0x0a208a09009b08d09308b085,
    0x0930830a00940a109809908d088,
    0x09709909208f0900a109308c082,
    0x18a08a09700003d0000a009309108d08a08c09208f0a1090098082,
    0x09009808209609208d094,
    0x08c08b09708209409208a0900890a1087,
    0x09409a09809509c082,
    0x08d08c093090092099082,
    0x0950850a208c09c09208b084,
    0x09709409809009f082,
    0x09908e08c08a089096092094098090082,
    0x09908309209409808509508c09c082,
    0x08e08909509c092094098090082,
    0x09708208d09008909208f09f087,
    0x0a008d08709e08409109a08c,
    0x09c08209809609408c,
    0x09f09608c08309008d094,
    0x0940930980900a009908c09c082,
    0x08e0a2098093090095082,
    0x09308d08c0a209009c082,
    0x0970910a108d0a208c09009c082,
    0x09c08209309609908c,
    0x08d08f09509309009f09908c082,
    0x09e08e08d08908209a09d08b0a008808a085,
    0x09208e09108309508d094,
    0x09108409f08809a08d09909008c,
    0x0a109308b08f08d09508e09a098090085,
    0x09708309409109008e08d08a,
    0x09608e09a08808c09008d094,
    0x08b09208c09708208f08d,
    0x08208f08b08d094092,
    0x09f08d08509708a0950a109208b084,
    0x08a09709a09408d08f082,
    0x08b08d09909208208f,
    0x09408309a08b08209209708f,
    0x09b08808208a08d094092,
    0x09c08709a09708f08d,
    0x09409b09309008809a08d,
    0x09909708808709c09208509809309e09a08f08d08b082,
    0x08b09208a09f08f082,
    0x08c08208f09308b09a,
    0x08308208b09209708f08d,
    0x09808c09409308308b09a,
    0x08b0a108c09708809a08d,
    0x09808c09708b08a09a08d,
    0x09908d08308609409b08e08b09708f08a082,
    0x08b09409e08808f08a] = some [] := by
  decide +kernel

-- p = 67, a1 in [14, 33], 187 certified tuples
theorem c12 : mainCheck 67 14 20
    [0x08b09808709108e090,
    0x08b0930a1082098090,
    0x08a09a08709108e08c,
    0x08e08b09d082098090,
    0x09308b0a1082098090,
    0x19709700000019909918a08a19709719209208300007f03f00008d08f09c09609909308c082,
    0x1970970000a00001a000007f04100019109118e08e18b08b19709719409408300007f03f00009a08b09308f09609009d08c084,
    0x19709700000019709718a08a19309319209218e08e18b08b08300007f03f00008b09409a08d0a109308c084,
    0x19709700000019209219109118e08e18b08b18a08a19709700007f03f00009008a09b08d08e09108f096098082,
    0x1850851a00a018b08b00001f00009c09108e08f0920900a109308c082,
    0x18b08b00003f0000930a108e09a09808a09609008c084,
    0x09809009a0940850a109308c084,
    0x09308f09209109009a08208e09808d08c08a,
    0x08d09e08209808e090,
    0x08d0a009e08a082098090,
    0x19409419109118c08c18b08b09718a08a00000019409419109118c08c18b08b09718a08a00002f01f00008a09309108d08b090082098,
    0x09509209e08708908e090,
    0x0a008c0001a018c00007f04100019209218e08e18b08b18a08a09700003f0000a008b09009d09308c082098,
    0x08e08b09d082098090,
    0x19209219109118c08c18b08b18a08a08309700001f0000a009608b09108e090098082,
    0x09308209d0a109208f089090,
    0x09a09508e090082098,
    0x08f09808709108e090,
    0x19409419109118d08d18c08c18a08a19709700000018c08c00003f03d00009509409b09809109008e08b096082,
    0x09208b09a08d08a08709108e090,
    0x18a08a09700001f00009308d09e08e090084098,
    0x0a008409609d08b089090,
    0x18a08a09700003f00008d08b09f09509a08e090098084,
    0x09808f08709108e090,
    0x18a08a09700001f00009108708208d0930a109008b089098,
    0x09208b08709108e090,
    0x18a08a00000018908908700005f05200009b08d08709009d08b089095093082098,
    0x09209308d08a0a109e09c087089090,
    0x08e08b0890870910a008208c08a098,
    0x0930a208d08a082098090,
    0x0a108d08c08a0a00900820a209609808e08b089,
    0x18a08a18b08b00000f0000940a00910820a109208f089090,
    0x08d082090096092094,
    0x0970a208d08a082098090,
    0x09808d08c0930820a10900890a209208a087,
    0x18a08a09700001f00009308a09e08d096084094090,
    0x0a009e08a0840a108c090093089098,
    0x0970840960a108b089090,
    0x09309408e08c0840890a109208b,
    0x09308f0a1084098090,
    0x08c09308b0a1087089098,
    0x0920a008b0a1087089090,
    0x09b08b0820890870a1095093090098,
    0x09909408c08f0950a209308d08b084,
    0x18a08a09700001f00009009909108d08c09508e098089,
    0x08c0930940920980890a1084,
    0x08f08209d08c087095093098,
    0x09208a08209309108c,
    0x0a209809609309108f09508c082,
    0x08a09109309508c09008409a,
    0x09209708f09109308c095084,
    0x08a09809009a091084,
    0x09808209208b08a08708e09108c,
    0x09909c09009809a084,
    0x08409f08c09808e08808f091,
    0x09f09708808d09808a08e084,
    0x09909709008f0a208d082091084093,
    0x08b0980920820a2090085093,
    0x08a08209308c091095,
    0x08d08209208a08e08c,
    0x08c08f09308409a091,
    0x09c09a08409109609e08c098082,
    0x08f09509208a08209a08e090,
    0x08e09609e08709108c,
    0x09b08209309808f091,
    0x08a08209309509a090,
    0x0930a208d08609808e090,
    0x08a08209008e08c08409a091,
    0x09309108a08908f0870a209609508e08c,
    0x09208708d08a08e090,
    0x09108208a08c08e09008409a,
    0x08e09e09a08709108c,
    0x08e08a09008708c09a08d09e098084,
    0x0a008409608a08b091090,
    0x08a09508409a08e08c,
    0x09a08f08709108e090,
    0x08f08709508209209308a09a08e09108c,
    0x09208708d08a08e08c,
    0x08c08709708208f09309509a,
    0x09309008d08e0880a2086098,
    0x0960920a208209008e,
    0x0970a209509c08708908e,
    0x09109808c09009c082,
    0x08308809009f08c087094091,
    0x08a08209309509a090,
    0x09308608d0a2084098090,
    0x09708809c09208308d09408e,
    0x09709c0820a209808709108e,
    0x09c09208308d09408e,
    0x08c08709008d08a08e,
    0x0a00920980a2087091090,
    0x09409c08708509a09808e,
    0x0970a209808709108e,
    0x08209809009109a095,
    0x0a008f0900960910890a2085095,
    0x08c08d0a2091095084,
    0x18408418908900006a00009809f09a08809908909509009109d082,
    0x08d0930920a2082090,
    0x0980930920a2085090,
    0x08d0a209108508909d084090,
    0x09609209b0820a208e087095,
    0x0980950930a00a2082,
    0x19209200000018f08f18b08b18608618508519209200007807600008c09309f090098082091,
    0x18c08c00007900009309b0910900a209f082,
    0x0860840a008d0a209309809c091082,
    0x08d0a208709009c093098091082,
    0x08209809009f09a095087091,
    0x0980930a00a2095090082,
    0x08e0a208d08908209509009d094083,
    0x08d09d0a008808609108e0a2085,
    0x09a08d0820a2093085090,
    0x09309808d08f091090,
    0x0a109b08908209709008b093098,
    0x09509408d08208f09109f08308a08e,
    0x09509208d08309408e,
    0x08809109f09708e083094,
    0x08509509208d09408e,
    0x08d0a208509308c095,
    0x0900960850a2092086095,
    0x08c09408708d0a2084091095,
    0x08809509208e08d094,
    0x08808209008c09109509408e08d,
    0x09e08f08e08a08b09f09909008d096084,
    0x18e08e00003f00009609909e09408a09309508d08f082,
    0x08208b099094098096,
    0x09b08e08209a09808f09009608408d,
    0x09208b09a09708f08c09308d084,
    0x08208f099098094096,
    0x08b09e09308f08d084,
    0x39619609e00029609619e00007f06100019709719309319209218b08b08318e08e00001f00009608b0a109409a09308d084,
    0x29509509e38b18b00039519519e28b08b00007f06100019209219109118b08b19709718e08e00001f00009509309008c08a09808209608f08d,
    0x19009000005600008f0a208b08809908d09309509409208a,
    0x09e08209209708b08908f08d,
    0x08c09509308f08d084,
    0x08208b08d09909208f,
    0x09508808d09909308f,
    0x08d09908309309208f,
    0x08f09509408c09208309708a0a1084,
    0x09508409409209908d08a,
    0x08f08b0a00990900a2084,
    0x09208208a09509308d08408c,
    0x0990940a00980a2086084,
    0x09009109309809609508f086,
    0x08808209808a0860900a208408d,
    0x09909108208c08f09c08b08d08409a,
    0x09209708f09308d084,
    0x09308f08b08c09a08d084,
    0x08308209208b08a08e08d08c,
    0x08a09008f08408d09809a,
    0x08e09709308f08d084,
    0x09509008b09308408d09809a,
    0x08209808e0900a208a08808f08d,
    0x09308209909109708d08f095,
    0x09908a08f0a209b095084,
    0x08e09b08209109508d,
    0x08308208e09108c09508d,
    0x08d08309108908b0a209708f084,
    0x09508608308e09708f08d,
    0x09008608b098096093,
    0x0a109b08608b09a093,
    0x08c09508f09308d084,
    0x08e09709308f08d084,
    0x19f09f08600005600009b09a08c08609309509909109d082,
    0x09b08908308209109509d08d088,
    0x09208408308f09709b085095,
    0x09309708a08f099095082,
    0x0980950930a00a2082,
    0x19209200000019209218b08b18d08d1880881860860a100007807600009b08609509909d082091,
    0x09b09009108f08a0a209f082,
    0x09b08e08708a09309508609d082091,
    0x09809a0930a00900a208a095082,
    0x09b08808c09109508d,
    0x08809408b09a09508d,
    0x09008808b098092093,
    0x18908900007000008509a09409909d08d088095,
    0x09808609408b092093,
    0x0850970a20980990a108d088,
    0x09b09709108f08a0a209f086082,
    0x18908909c00005400009808d08808f09109f08a08e083,
    0x09d09908809608f08e08d08c09308a09f083,
    0x08e08808d09909308f,
    0x08209309108c09508d] = some [] := by
  decide +kernel

-- p = 71, a1 in [1, 2], 36 certified tuples
theorem c13 : mainCheck 71 1 2
    [0x38d18d08928408400028d08d18938418400006703400018a08a18908918508518f08f18708700005600009c09508a08609208d0990a1084,
    0x38d18d08928408400028d08d18938418400002701400018a08a18808818708718508508218f08f00003600009008a0880a109208409908d0a0086,
    0x38d18d08900028d08d18900006705400018a08a1880881850851960961870870000360000990a208a08608d09809e092084,
    0x18508500002c0000a109208b08608e08d099,
    0x18f08f00000019f09f00000018508500003803602c00008e0820a109909208b08d09809e086,
    0x0880a209308408e08d099,
    0x0890a109208408e08d099,
    0x0880a109208408e08d099,
    0x0a20870a008d09508408e099,
    0x0a108f08708e0850a008d086099,
    0x08f0870a208e08508d08a09a,
    0x08e08b0950a4086087099,
    0x38c18c09128708700028c08c19138718700005602e00019309318908918608619d09d18c08c00007900009308e08f08b08a0a2099098088087,
    0x08f08608b0a209308408d,
    0x0910880840900830a209508708d,
    0x08b09108a0a309e08708d,
    0x0a209d08609b08d08a,
    0x1a10a100000019309300007006f00009c09908f09808a08b08609a,
    0x08f0840830a209508709c08808d,
    0x0a109d09f08708d08a,
    0x38c18c09128708700028c08c19138718700005202a00019309318608618c08c18908908319d09d00007900009309008f0a208808709909808b08a,
    0x18208200000018f08f09600005805700008608c0a408509308a09908e,
    0x09c09909a08e08608b,
    0x28808800038818800005602e00019309318908918608619e09e18c08c00007900009808209308b09909a08e0a208a087,
    0x19509500000019e09e09f00005805600009b09d09008f0820a008d08e08b08c,
    0x19d09d00000018c08c00000018908900007a07904c00009b08308708e09a0980970a308b088,
    0x0a309908708a08d08c08e086098,
    0x08d08b0a009908808a08409808e,
    0x08d0a008808709b099098,
    0x08c09d08d08908a09908b086098,
    0x08d0820a009908a08709b098,
    0x08b0a008608709b099098,
    0x18d08d18c08c18908918808818308319309300000018c08c09300005e05d00008808609008c08b08a0a4092082,
    0x08d0a008608709b099098,
    0x38518538318300028508528308300005001b00018b08b18508518308319309318908900005600009c09008b08609a08f08a0a4082,
    0x18908900004c00008f0a008b08609b099098] = some [] := by
  decide +kernel

-- p = 71, a1 in [3, 4], 133 certified tuples
theorem c14 : mainCheck 71 3 2
    [0x19509518a08a18508518708700000018508508700006c06a00009608809c08609909208d0a1084,
    0x0a208e08708609709e08a084099092,
    0x19509518808818708718208218f08f18e08e18508500003c00009a08d08409609d08608c099092,
    0x19509518a08a18808818508518708700003c00009a08d08409609c08608c099092,
    0x08e08608c08d099093,
    0x19509518b08b1880881870871850850a400000018f08f00003c01c0000970890a109c08608c099092,
    0x08708f08c08d099093,
    0x08709008d08c099092,
    0x08e08608c08d099093,
    0x18708700009b00019b00006a05300019009018c08c18908918608618708700007c03c00009308a08608d09809e092084,
    0x18708700000018f08f00007c03c00009808a0a108509509e084093,
    0x08a0930a109809e084,
    0x0a109a09509e093084,
    0x08a09c09709e0930a1084,
    0x08e08d08a099093084,
    0x19609600001c0000a109908808e09a0a0084092,
    0x08d09a0a009c092084,
    0x08d08a09809e092084,
    0x0a209008b099092084,
    0x09d08d09709008a099084092,
    0x0910a108508409508e099,
    0x08d09309a0940900a0084,
    0x08a0a209308d09e099084,
    0x09708d09808b09609309409e084,
    0x09408d0840870a0086099090,
    0x09208708509008d0a008608f099,
    0x0910960a1095090085,
    0x08c0920a2098090084,
    0x0940980a1095090084,
    0x09108d09508f099084,
    0x08b08d08c09a092084,
    0x08c08508b09b0a0092084,
    0x08b08a098092090085,
    0x0910a108508409508e099,
    0x08b09a09109209f0a0084,
    0x08b08a0a4099090084,
    0x18808818508500001e00008e09908d08309f090093089,
    0x08909e09009908d091086095,
    0x09809009e08b09a0a0089092,
    0x08f0980a1095090085,
    0x0a109508f099090085,
    0x09909209108b083095090093,
    0x08d08a09a094086092,
    0x08809008a09a094092,
    0x19409400000018b08b00000019a09a00006f06b05700009d09808a09109509709308e089085,
    0x18e08e00004f00009709609208c090089091,
    0x18e08e08c09709a00000b00009309008408909c09109f092088,
    0x09108c099094084090,
    0x09508f08d084098092090,
    0x19709700004f0000900a009a09208c095088091,
    0x09008f08709d09109608a085,
    0x1a20a200000019809808f0000380370000a008609509608a091090,
    0x19209219009018c08c18a08a18b08b18308308d00000018b08b00007703700009109508e09709608a085089093,
    0x09308409009409109509c086,
    0x08f09809f0870a009108a082,
    0x0910a009209008a098086094,
    0x09d09b09309008609c09108a082095,
    0x09108609f087092090094095,
    0x08509508e0990900940a0087,
    0x08408c08b098094093,
    0x0950930a009109d085,
    0x0990930a2094097090085,
    0x09809c09309e090085,
    0x09109c094093084090,
    0x08a08e09809c090085,
    0x09109c094093084090,
    0x18b08b18a08a19909918508519209219109119009000007d00009408f08d0a109308c09809a084,
    0x0910890850870a408c084098094,
    0x3961960a028c08c0002960961a038c18c00007d04100018b08b19709719409419109108519009000003d00008c08a09808f08d09a094095093084,
    0x08709008f08c08b08a098,
    0x09608d09808908609109709008a,
    0x18508500000019509508700007605600008f08a0910890a20860a008308d,
    0x18a18400008a08400004e03900018a08a1890891850851840840870000001850850000760360000850880a109008a09308d,
    0x18508500000018508519509508700007603600009d09609b08409208d,
    0x18508508700000019509500007603600009b08b09508609c08409308d,
    0x18508500000019509508700007603600008f0950a108a086092099,
    0x19509518a08a1890891840841850850870000001850850000760360000a108808f0a0084093099,
    0x1950950000001850850870000760360000960a008809c09b084092099,
    0x0900840930a108508a09208d,
    0x08e08509909708d09208f08a,
    0x09109609709e099084,
    0x0920a108608408d09508f,
    0x0920a108608408d09708f,
    0x09609508b0a308609e0890a208308d,
    0x09b09508a0860930890900a008308d,
    0x09b09609208f09f08909408d,
    0x08a08e09608f0930830980a2089,
    0x09c08608a09508909209908f09608e083,
    0x09c09309609908f09f08d089083,
    0x09c09709508309f08f09208908d,
    0x0920a108509009508d,
    0x09c09209908708e08f095,
    0x19509508608d0a20000610000910960840a309f09909008a083,
    0x09b08509508a09409108709608d,
    0x08608a09b09208f08d,
    0x09208e0a208a091085096,
    0x08b09209908708e09508f,
    0x09809609708409008f,
    0x08b09209f08d096084,
    0x08f0830820a009108908e08d,
    0x09208409709808e08d,
    0x08909209709808e08d,
    0x08f08b08909408e097,
    0x09c09509d0980970940a308b085,
    0x08f08509509909708e,
    0x09708f09508d08608b09408e,
    0x09408d08a0890930850a109808408e,
    0x38418408300028408418300004e02800019d09d18d08d18c08c18b08b08a19809800006b00009a09008a08d09609908e08b092087084,
    0x08e0a2099098085096,
    0x08608a09b09208d08f,
    0x08b09b08d09a089092,
    0x18608609d00000019a09a00006c06b00009809308d08b08e090,
    0x09308409808e08d08f090,
    0x08409808c09708b092,
    0x19d09d00009e00019e00005602400019d09d18f08f19209219009018c08c08a00007807700009109009709208b08f08d084,
    0x08409008d09a097092,
    0x1a30a318608619109118d08d08a00007700009909009109208f08b084087097,
    0x08409908c09708b092,
    0x19809800003700008d08c09209908908b094095087097,
    0x1880880000001880881a40a409a00005004f00008708f09309008a08d096,
    0x0900840960a108f08e095085,
    0x09008708f08c08d08a094096,
    0x18a08a00000019109118a08a09900003f03d00009f08e09508f08d084098,
    0x08f08e0840900970a1086098,
    0x08808a09009a095093,
    0x08c09708809508a093,
    0x08d0a00a208409808e,
    0x08509e09909108908d08f090,
    0x09108d0a008408508f08e,
    0x0a209f08608408e08c08d08b093,
    0x0880a2094085097099095,
    0x19309318c08c18508518408419e09e18d08d18608600005e0000a408a08508908e0900a2082095,
    0x38318309928908900028308319938918900004e01900019309318e08e18d08d18508508419e09e00005600008c09a0850a409708a08f0a1082] = some [] := by
  decide +kernel

-- p = 71, a1 in [5, 7], 195 certified tuples
theorem c15 : mainCheck 71 5 3
    [0x18808800000019c09c1880880860000580560000a209909308309b08b,
    0x09108f08a0a209208d084083,
    0x09909b09209a09508a08f083,
    0x09318500019308500002c01700019409418508518408418308308800000019409400003e03d00008d09409208c08a09608f,
    0x0920830960a309309a08908f,
    0x08709208d09909609308c08f,
    0x08b08409409309908f,
    0x08c09509d08309b08a,
    0x09b08a0a308b097088098090,
    0x0940930a1098097090084,
    0x08609508c09108f08a,
    0x09209d08609108d08a,
    0x0a208608d09509108f,
    0x08709809609108f08a,
    0x0870a2090085093099091,
    0x09209d08609108d08a,
    0x0960880a109908409708f,
    0x0920910880a109908408f08a,
    0x19c09c18b08b18d08d18208219b09b19809818f08f00006f0000a40910a109408c08b08308508a,
    0x09c09209a08309108a,
    0x0910870a008b08309908f,
    0x08a09108b097099090084,
    0x09208d09409108b083,
    0x08c08d09408e093084,
    0x08f08208b0a209708a091084093,
    0x09109008b0a1093083,
    0x08c09a09208a094093083,
    0x08309309b08d09a09208508b,
    0x09109d08309b08d08b,
    0x19709709f08209000000700009008a0910940a209308508b083,
    0x09108a0940a209308d084,
    0x08f09408c08a0860a208408d,
    0x09b09509d09108c08408d,
    0x19009018b08b09600003d00008e09a09409308d08a08f088,
    0x09a09509308e094083,
    0x0830a309d08c09308d084,
    0x08a08c08b084094099,
    0x09008308a09b09a092,
    0x08e09208308b08a09b,
    0x08609209108a09b08f,
    0x09008308a09a09b08b,
    0x08a08c08309609508e09b,
    0x0970a308708e09b091,
    0x08f08309a09408d08c,
    0x08208b09208a08d08c,
    0x08c09809a09108808f,
    0x08d08809209808508c09108f,
    0x08a0880a2090085099091,
    0x08f09a08d08c086091,
    0x0920a308d09109708808f,
    0x08b08a0a409a08808f,
    0x09109d08309b08b08d,
    0x08f08309a08c09b08a,
    0x08208b09209108d08c,
    0x09a08509208c09108a,
    0x09408f08b09a08d084,
    0x0910a408308e08c08509408b,
    0x08b09409909d09c083,
    0x08f09c08709a090095,
    0x18808800000019c09c08600005c05400008f08908708e0a208309b095,
    0x1a00a01820820861850850000660000950a208a09109709c08e089,
    0x08f08a0880840a209409c08e083,
    0x19c09c00000018808808600005c05400008d09d0a308309709209108f08508b,
    0x19c09c00000018808808600005c04c00008d08809d09108409b095,
    0x19c09c18808818408418308308600000018808800006c02c00008409d09208f08d090095,
    0x19808300009818300004d02800018d08d18408418808818208208600000018808800006c02c00009109d09809308f08309008b,
    0x19c09c18808818308318208218608600000018808808600006c02c00008f09108e08709509008b0a2084,
    0x19c09c08600000018808800006c02c00008d0870a109108909008b,
    0x08a08808409d09408309708d,
    0x08e09709008f085095,
    0x08f08c09009f08e089084097,
    0x09e08909809c09508f083,
    0x09608e09408f09309008c097084,
    0x09409d08809709208d,
    0x09609909408e0a2089084097,
    0x08509108f09009708b,
    0x08a09d08809208d097,
    0x08f08e08808409d08a091083097,
    0x08e08f08a09d083084097,
    0x09408c08f08e08a09d09c084083,
    0x1a00a000000018e08e08c00005004f00009609409308309b08a09a095097,
    0x09609409909d097083,
    0x08a08309409508d091,
    0x09108b08f08708e08a,
    0x09108b09d09408c090083,
    0x08c09408e08a09109008b083095,
    0x09408c08308b096091,
    0x08c09609508309108a,
    0x08f09c08c097093099084090,
    0x09109d09408709908b,
    0x08a08608d08b09b096,
    0x18308309e08e09300001300009a08608a09b0890960a3083,
    0x19d09d18308318208209e00000018308300005805600008c08909c09008509109b,
    0x08c09008d08609108909b09c083,
    0x19e09e00000018408400004003e00009409608c08909d08b083091,
    0x08608508f09c08b08808d095,
    0x09809c08608f08b08909108d095,
    0x08c08309509108f08a,
    0x08e0a108308509b08b096,
    0x08c09609508309108a,
    0x08a09308309609508e09b,
    0x0980a208708209108f08a,
    0x09108c09008e08a08309509b,
    0x09b08309208c096091,
    0x09009c08708e09b091,
    0x09d09c09508309108a,
    0x09209a09d08608209108a,
    0x09108709209a08f08a,
    0x0910870a008b08309908f,
    0x09008d0a009c08c09f0a4083,
    0x19709719d09d19209200002e00009b08e08f0990840900910a3083,
    0x18808800009200019200005b00e00018c08c18508518408418208218808800006005800009108208709009708b0a1089,
    0x1880880000001a00a000007003000009009d09a08a09909408b096,
    0x09f08509108c09708f,
    0x28308329e09e09700038318339e19e19700006700d00018e08e18c08c18b08b18208208d19b09b00006b00009108e09208c08b09e08a0a4085083,
    0x0940980a1084097090,
    0x18908918808818608619c09c18d08d1820820000680000a208e09309609108408b09509b,
    0x08a09609408e097090085,
    0x08708d09608b095090,
    0x1880881870871820821860860000580000870820a208f08a08b09509b,
    0x08608d09608b095090,
    0x18808818708718208218608618308309f00000018d08d00005805700008f09208e09609108408b09509b,
    0x08209109608b095090,
    0x08609809609008b095,
    0x09d09708b08509508a,
    0x08d09708a09608b083,
    0x09f09a0980850a109608409009708f,
    0x08c09b0a2097090085,
    0x09409809308c097084090,
    0x09b09809c09508f085,
    0x08509b09c08c09708309008f,
    0x09109308f09008708c097,
    0x08c09109c08409008f,
    0x19709719009018b08b18a08a08300000019009000007d07900008a09b09209c09508f09809a084,
    0x09c084092096094098,
    0x09509109c09008f084,
    0x18908900005a00009a08a08509108b08909009c082095,
    0x09509109c08f084090,
    0x19009000000019109100000019709700007d05603d00009a09408508d09b09609c09508f084,
    0x08a08b09609b08d084,
    0x0a208c08808d09b09508a,
    0x09f08d08c08b09b09709508a084,
    0x09c08b08609109209a08a,
    0x09408b0a008909108d,
    0x18d08d18c08c18508518908918308319309300005e00009a08a08508908b0900a2082095,
    0x29409418800039419408800005001b00019309318b08b18508518308308418908900005600009108309d09608509708f08a0a1082,
    0x19309300008800018800004b02800018b08b18308318908918508519309300007006e00008f09c0900a409508a091083,
    0x09d08509708b09508a,
    0x08d09b0970a109d083,
    0x09109c09d09408b0a4083,
    0x08b09309908f084090,
    0x09409209009f0a4084083,
    0x09108b09e0a30a2083,
    0x08c08409809708e093,
    0x09809e08808409709308d,
    0x08f08b09e09308d084,
    0x09708a08208f09308309209e08908e,
    0x08a09608309e08f08209208e,
    0x09208f09d08c084099097,
    0x19909919709719109118c08c1850850a400000019709700003f03d00009609c09809208e0a3083,
    0x09208a09108c09d08909808e,
    0x09108c09d0a308e083,
    0x09708809309808e08d08909c083,
    0x08c09e09b09809509c083,
    0x09508a08e08509c09009808d082,
    0x18d08d0840880a300002200009209d08509109308a09808e08f082,
    0x08309d09a08f09309408e08a08d088,
    0x08e09b09d08908d092096098,
    0x08a0880a409908309309608e,
    0x08e08909209008d0930a0082,
    0x09309109c08c08d08e083,
    0x09d0960a3084083094093,
    0x09e08809308f08d09b09208908b,
    0x08409d09108809b09508d093082,
    0x08409308b09009508d08f092097082,
    0x09109d08309309009808808b,
    0x08e0860830940880a209809308508b,
    0x09108408609d0830a308509308b,
    0x09e09508f08e09a08c094085082097,
    0x09a08509108c097094,
    0x09a09509408409308e,
    0x08f0a308e0940a408608b,
    0x09809a0a009208908e,
    0x08608f09009909408b,
    0x09c09908508909609309408f08b08e,
    0x09309a09c08c08d08308e,
    0x08d08509409108e08b,
    0x0a308208608a09d083093094,
    0x08609d08f08309309408b,
    0x08f08509509309408e,
    0x09a09508409308e094,
    0x09309e08209509a08e08c087097,
    0x09309108f08e09008708c097,
    0x09809409e08608209308d,
    0x08f08b09e09308d084] = some [] := by
  decide +kernel

-- p = 71, a1 in [8, 12], 171 certified tuples
theorem c16 : mainCheck 71 8 5
    [0x09e0940900990a308309a,
    0x09108a08409009509308c09808209a,
    0x09008a08408209109309809508b09a,
    0x08a09508d08c084091,
    0x09808408d09309909709b08b09a,
    0x08209108d08c08b096,
    0x09109d08308809909408b,
    0x08609608f08d08a08c,
    0x08a08308b09608d08c,
    0x08609608f08d08c08a,
    0x08f09308d08309109008c,
    0x08a08308b08d09608c,
    0x18a08a00000019109109900003f03d00009209d0a309508d08b08409a,
    0x09909308608d08a09808209a08c,
    0x08e08908208809009809c08b08408c,
    0x08808e08f09108a08c,
    0x08808f08a09009a08d,
    0x0980a408309a08d08c,
    0x08d0a008808408a09009a,
    0x08608309309808a08d09409a,
    0x08a08b09609108c084,
    0x08a09008309a08d08c,
    0x0a208408e08c08d08b093091,
    0x09508f08d08409808a090,
    0x0950840a009a08809008a,
    0x18d08d18c08c1880881830830a300000019409400005e05a00008c08309a08b0900a2082095,
    0x18d08d00000019e09e00000019409400007905e0560000a108409a08f09f0900910830a4082,
    0x09408208c09909208f,
    0x08b09708208a08f09e09308308e,
    0x09909e09a0960860a308308e,
    0x08e08c09109308f082,
    0x09108208b09a09308f,
    0x08a08208b09609108e,
    0x08509708b09608d09108e,
    0x08a09e09a08209708e,
    0x08a09b09f09208f082,
    0x08a09b09f08209208f,
    0x09709208509108f08e,
    0x09609f09009308208b08e,
    0x08a09b09f09208308f,
    0x09008a08309e08208f08b08e,
    0x09e08509109208f08e,
    0x08a08509b09909208f,
    0x19509500000019e09e09f00005805600009309e09a09608e08208f097,
    0x09308e08c09108f082,
    0x09a09409108208f09708b,
    0x08d0870970a108c08f09b082,
    0x09008a09608e08b097082,
    0x09009608a08f09e082097,
    0x09308c09008a08f09e087097,
    0x1a30a30000360000970930a408709208e09008f,
    0x08208f09208a09608b,
    0x09508c09c09809a082,
    0x08a08b08208d09409809a,
    0x08c08a08b092097091084,
    0x08a09509808f08209308709b09a,
    0x08608c09808b09608a,
    0x08f09f08708609608b08a,
    0x19308f00009318f00002c01600019709718608618e08e1880880a400000019709700003f01f00008b09609409108f08c0a3082,
    0x1990990a400000019709700003f01f00009809008e08c0a3082,
    0x1970970000001990991970970a400003f01f00009809608e08c0a0082,
    0x1990990000001970970a400003f01f00008e09709a09c09f09209008d082,
    0x1990990000001970970a400005f01f00009e09809608e08c0a0083,
    0x1970970000001990990a400005f01f00008c09209e09309008e0a0083,
    0x19909919709718e08e18c08c1850851a40a40000001970970a400005f01f00008f08b09f0970950930a0083082,
    0x09618900019608900004801d00019009018c08c18d08d18308309e00000018308300005c05400008d0970a308c08209108e,
    0x09d0a00820860910a308308e,
    0x09a09e09109b08d082,
    0x08d08c08308609c09809008408e,
    0x18308300000019d09d18308309e00005c0540000920860a408c08209808e,
    0x08c08409009c09808608e,
    0x08d09c08209309108509608e,
    0x28608628408408200038618638418418200003d01000018c08c1900901820821860861840840000340000840a308d08208e08a09b09608c,
    0x19d09d09e00000018308300005c04c00008b0830a409308209108e,
    0x19d09d00000018308309e00005c04c0000920830a408c08209809b,
    0x19d09d00000018308309e00005c04c00008b08309f09308f0890a408508a08e,
    0x19d09d18308318208219e09e00000018308309e00005c04c0000a308509009b09108e09608c,
    0x18308300000019d09d09e00006c02c00008509c09909709609309809b,
    0x08c0a408209808609b09c083,
    0x09909408c09708f09108a08d082,
    0x09308e08b09709209f09008d09808a082,
    0x0900950980a008e091082,
    0x09f09308f08c09709409108a08d082,
    0x09a09708f08c09c09809608308e09108d082,
    0x08c0900980a308309108e082,
    0x08b09509008208a08d,
    0x09209f08208c09108f,
    0x19b09b18d08d1860861830831820820a100000018d08d00007607500008609109909408a09a08f,
    0x09208c08f0a008e082,
    0x1840840001a00000a000005d04400019309319009018708718608618408400006002000009708208e0940a3098096085,
    0x0a409208f08c09d09a097091082,
    0x09208308c09d09408d08a082,
    0x09f09c0a309b08a082,
    0x08c08309308d08b096,
    0x09d09c08309b09508d,
    0x0a409209708c08f09108a082,
    0x09908f08809f09008509508e,
    0x08209808d09409508e,
    0x08209108d09409508e,
    0x0a208f09808e08208609b08d,
    0x0970930900a308d08b09608209b098,
    0x09108c08309609508e09b,
    0x08309408d08c08e08608b096,
    0x0900a308e08709b098,
    0x09108c09309408b096,
    0x19d09d00004c00009d08c08a08209508e09b,
    0x09009c08708e09b091,
    0x08c09d09509108a082,
    0x08a08208b09609108e,
    0x09408808b09709c08709108e,
    0x08609c08d0880a4093082091,
    0x28408428608608200038418438618618200002d00800019009018508518408418208208819c09c00002c00009208308208c09609b08e08a0a4085,
    0x19d09d00000019c09c00000018408400004803002c00009508809b08c0980820a408e09408b,
    0x28408408200038418418200005d04800018b08b18708718508518608618408400001c00009b0930820a308e09408b08a096085,
    0x0930a409b0a2095082,
    0x0830920a008c08709608e,
    0x08e0a008509609109f098087,
    0x19e09e18808818308318208219d09d19c09c18d08d00005800009608e08c0860920a408709b098,
    0x18608600001800009b08c0970950a2085096098,
    0x19c09c1840841830830a100000018408400005801800008308d08b08c0a408709b098,
    0x09908708b08d08409108c096,
    0x18708718508518608618308319e09e0000300000a009608c0860850a40a308709b098,
    0x09209a08c08a0a10a4082,
    0x09d08d08309c08e08208a095,
    0x0a409f0a008208309108a,
    0x19509500000019509519e09e09f0000580560000a009309608208f08c,
    0x08f08b0a309d0940920a0082,
    0x08b08e08c0a3090093082,
    0x08f0880830a009208e08b082,
    0x28908928208200038918938218200006602c0001950951860861850851a20a218e08e00004f00009509408c08b09d096093083082,
    0x09208f08a08c08b09e085094,
    0x09608e09008f08d08c,
    0x08d09d086089099093096,
    0x19509509f00000019e09e00006c04c00008d0900a008e08209408c,
    0x19e09e19509519309318d08d18308309f00000019509500006c04c0000930900a008e082094097,
    0x19e09e00000019509509f00006c04c00008e0880a409809008208f097,
    0x19e09e19509518d08d18708718208219f09f00000019509509f00006c02c00008d0900a008e09708f08c085,
    0x18818500008808500006800d00019509519009018708718208209f00000019509500006c02c00009609508d0a308309408c,
    0x09308c09b09208f08d08b082,
    0x096090099094097082,
    0x0950900a4094089097,
    0x09609009e0a008b082,
    0x09209b09e0a008208b,
    0x18708719c09c19909900001f00008b09709009208f098095082,
    0x0900a40a008308808e097,
    0x09e08f08c08d0940970900a4092082,
    0x09a09e08c09408d0a4097090082,
    0x09a08e09408c08b083,
    0x19e09e1890891840841820820a200000018208200006806600008d0a008e09109a08308c09708f,
    0x09f09908e08c09009e08f097085,
    0x09f08209108c097094,
    0x19f09f19e09e19109118608619509518708718208200006800008e08d08709e09a09008308c09708f,
    0x19e09e18708718408419f09f00003800008d0870a409008e08508c09708f,
    0x09a08209108c097094,
    0x08a08509609309408b,
    0x09508c09c09809a082,
    0x09108d09d09708209a,
    0x18808800005600009109d08b08209809409a,
    0x08a08b09609b08408d,
    0x08d09d08809209a09408c082097,
    0x08209008d09a097092,
    0x08209008d09a097092,
    0x0a008909f09b08709a092,
    0x09008b0a2093082091,
    0x08d09a08909709208e,
    0x09808c0a008308809708e,
    0x08b0900a20a4092082,
    0x0980a008908309a09208e,
    0x08f09a08c08a0a10a4082,
    0x08f09008d08908c091,
    0x08a09b0a409d08c083] = some [] := by
  decide +kernel

-- p = 71, a1 in [13, 35], 88 certified tuples
theorem c17 : mainCheck 71 13 23
    [0x09a09809609408409008c,
    0x08f09a08d08a08c09e082,
    0x09508d09409908509b08f08c,
    0x28908908828508500038918918838518500006703400018d08d18708718308318908918208200005600009609e09a09308f08409009708c,
    0x09809a08c09e08a082,
    0x09308f0970a408a08c09b082,
    0x08a08209b0a109808809008b,
    0x09d08f0970a408c08a0a1082,
    0x09d09b08f08e08d0a409c085,
    0x09808309b09a09708d,
    0x09f09808509509409708a,
    0x19109109900000018a08a00003f03d00008c08a09309508d08b082098,
    0x0920900a008b08208d098,
    0x18208200000018908900000019509500007405403700008708609709309108f08c09c09a084,
    0x08a08c09e082097090,
    0x09808a09e08c08e090087097,
    0x08a09c09308e095085,
    0x08c09208a08f08908e090,
    0x091097083094093090,
    0x09809109408e09008c087097,
    0x19f09f00000018208200007c07400008d09b09309509e090084094,
    0x08c09208a08f08408508e090,
    0x08f09a08d08a08c0a1082,
    0x08c09208e08809008f,
    0x0910a1088084094093090,
    0x28908919628508500038918909638518500006303200018d08d18908918708718308308618208200005400009e09308d08f08e09008c097087,
    0x28908908d00038918918d00007305a00018e08e1870871830831a30a318908900002c00009709809108508c09c08f090084,
    0x18a08a00001f00009509309108f08c087097,
    0x18208200018d00008d00006a05300018e08e18508518808818708718208200007c03c00008e09109a08c09c08f090084,
    0x08c09208e08809008f,
    0x09608a09b08f08d082,
    0x08b09209b08208f08d,
    0x08a0980860a108f096082094,
    0x08c08e09a09208a082,
    0x08f0880910a109b08209809008c,
    0x08c08d08e09009408f09108a,
    0x09309b0a20a4092082,
    0x08a08209809508708c09b092,
    0x19609618d08d0000790000870920990940a408c09b082,
    0x08f09d08c08a0a40a1082,
    0x19309300000019409400007006e00008309a08c09108d09c082092,
    0x0a40850a108209209708a,
    0x1a10a108908608500001200008e08309809909408a09608b,
    0x09908c09c09809a082,
    0x09908c09c09809a084,
    0x19909918a08a19309319409418e08e18b08b08300003f00009e09409d08d09308c09809a084,
    0x19209219109118e08e18b08b18a08a19909900000018a08a09900003f03700008f08d0a109308c09a098082,
    0x19109119d09d08300005600009808909a0930a108a08c082,
    0x0a208c0001a218c00007f04100019109119009018b08b18a08a09900000018a08a00003f01f0000910a00a209308e08c082098,
    0x19209219109118e08e18b08b18a08a09900000018a08a00003f01f00008f08d0a109308c08209a,
    0x19109100000018a08a09900003f01f00008b0a009509309008e08409a,
    0x19109100000018a08a09900003f01f00008c0a408b0880a1089095093086098,
    0x0910a20a408c08a087089098,
    0x09309409008e0820890a109608b,
    0x0880930960a308b0870a1089,
    0x08d082092098096094,
    0x09208b08a0890a109308c084098,
    0x08b0a009508408e09a09008a089,
    0x09909508b08c0920a009b08d09a084,
    0x19909900000019009000007f03f0000960a408f09108d09308c08a082,
    0x1900900000a20001a200007f04100019509519409419009018e08e18b08b08300007f03f00008409209c08c08a09309508d08f082,
    0x09308b09a08f08d082,
    0x0a208b09209708208f08d,
    0x09808a08b08409b09a08d,
    0x09108f08d08808408a09409a,
    0x08a08b08208d09809409a,
    0x09709208c09c08f09809a08d084,
    0x08a08b09609b08d084,
    0x08a08f08208d09409809a,
    0x18e08e00001f00009a09e09409d09509308f08d084,
    0x38f18f00028f08f00007f06100019709719409419309318b08b08318e08e00001f00009a08309c08c09809609b09308d084,
    0x3961960a028c08c0002960961a038c18c00007f06100019409419109118b08b19709718e08e00001f0000a009209308c08a09808209a08f08d,
    0x09a0a109b08f08c08809508a,
    0x08d08b0a2082091093,
    0x08e08209d08f08609b08d,
    0x09108c09309408b096,
    0x09108f08a08c09708d08609b082,
    0x08b09108208608c0a4084098,
    0x08208b09209b09a08d,
    0x0910850920900a408b098084,
    0x08708f08b09108c08a,
    0x18a08a09509808b00001900008d08a08b08709a08c0a4089,
    0x08b09409909a08809008a,
    0x08b0900a20a4092082,
    0x08209008f08c08b09808a,
    0x09809608c09309408b,
    0x0910a408c09308609608b,
    0x18d08d00007900009609a09008c0a40a1082] = some [] := by
  decide +kernel

-- p = 113, a1 = 1, a2 in [1, 7], 1 certified tuples
theorem c18 : mainCheck2 113 1 1 7
    [0x08609b0930a10960a6] = some [] := by
  decide +kernel

-- p = 113, a1 = 1, a2 in [8, 21], 5 certified tuples
theorem c19 : mainCheck2 113 1 8 14
    [0x08309109209909409a,
    0x0b419d09d0b308a0000000b419d09d0b308a000013012000082098096092095,
    0x08209409209b09f095,
    0x082090094093095096,
    0x0820a609a0950a3090] = some [] := by
  decide +kernel

-- p = 113, a1 = 1, a2 in [22, 56], 0 certified tuples
theorem c20 : mainCheck2 113 1 22 35
    [] = some [] := by
  decide +kernel

-- p = 113, a1 = 2, a2 in [2, 8], 34 certified tuples
theorem c21 : mainCheck2 113 2 2 7
    [0x38a18a08e28608600028a08a18e38618600006703400019009018808818508519809818a08a0000560000ac0890a60940900a40990a00b4086,
    0x38a18a09128608600028a08a19138618600002701400018508519809808318a08a19609618908900003600009608c0a60b40940a80b209c087,
    0x1b10b10000360000a60b50890930a50af09c086,
    0x0b40950940890930a6,
    0x0b508a0950930940a7,
    0x0b408a0950940930a6,
    0x0b40950890930940a7,
    0x0b40950890940930a6,
    0x0b408a0950930940a7,
    0x0b508a0950940930a6,
    0x0b40950890930940a7,
    0x0b40950890940930a6,
    0x0b50950890930940a6,
    0x0b40950890930940a6,
    0x0b60890b20930a10860960a6,
    0x0b308a0960930b20940890a6,
    0x1ab0ab0000370000b50a80950a70940af0910a609c086,
    0x08a0b60990860940920a7,
    0x1ac0ac00002c00008a0b609c0890940910a7,
    0x0b608808b0ab0ad0ac09b08a,
    0x0910ae0ac0ad08a0890a7,
    0x39219209a28a08a00029209219a38a18a00005602e00019e09e18e08e1890891ae0ae19209200007900009f0960970910900b60a70a608c08b,
    0x09108c09d0b5097085094,
    0x09a0b508a0af0a1085094,
    0x0890b40980840aa094091,
    0x0b40ae0890ab094091,
    0x09b0a908d0990b60a0086,
    0x0b50ae0890aa094091,
    0x08f08b08a0000060000ad0840a90940a8090,
    0x0a9096089094090093,
    0x0890910970aa0960900b6084,
    0x08e09a0980b70a1084094,
    0x39219209a28a08a00029209219a38a18a00005202a0001890891ae0ae0841920921aa0aa1900900000790000ab0970a608c0a70a00b609008d,
    0x0ad0a909408a0a80a7] = some [] := by
  decide +kernel

-- p = 113, a1 = 2, a2 in [9, 23], 32 certified tuples
theorem c22 : mainCheck2 113 2 9 15
    [0x0830910930a6090096,
    0x1920920000790000a608409f0910a70aa0960b609008b,
    0x08c0ad09f0840ab0b00920890a5,
    0x09e0990a40970880000070000ac0ab0b00890a5,
    0x0ad09408a096095090,
    0x09408c0970a80b30a4083,
    0x0a709608c0910a50a8,
    0x0ad0ab0a508b095090,
    0x18f08f08e08b08a0000120000900ad098082096092095,
    0x0ad0a90940a708a096,
    0x0ad08b0a90940a7096,
    0x0ad0b009408a096090,
    0x09508b0b409b0820ae094089096,
    0x0ad0ac09608b095090,
    0x0ad0a80a709208b095,
    0x0ad08a0ae0930890a5095,
    0x09109a0b309208b095,
    0x09c09e0b408a0a8090,
    0x09308c0900960a8095,
    0x0820930a90a70a50a8,
    0x09008a094093095096,
    0x09608a0910a70a50a8,
    0x0940a708a0ab095092,
    0x0b90970820900a6093095,
    0x08d0940b809c082093090,
    0x0a608b0920ad0950a3082090,
    0x0920950ae08a093091,
    0x0910920950ae08a093,
    0x0ae09208a0a5091090,
    0x0920a808d0950aa0ab0900a7,
    0x0980a20b409108d090,
    0x0820930a90a70a50a8] = some [] := by
  decide +kernel

-- p = 113, a1 = 2, a2 in [24, 56], 18 certified tuples
theorem c23 : mainCheck2 113 2 24 33
    [0x1b00b008a00002e0000910b00a809508c0a90b5097084093,
    0x09608c0910a70a50a6,
    0x0910820b20a509008b0ab0a6,
    0x0a908a0910a50a70a6,
    0x0930a50a709209109008b08d0a6,
    0x0ac09208e094093095,
    0x0a609309209108e090,
    0x0820a50930ab0900910a6,
    0x09508d09109a0b9097082,
    0x09608a0910a50a70a6,
    0x09608a0910a50a70a6,
    0x19609619209218c08c18808818608619c09c00005e0000b008b0890960920910900b909b082,
    0x09909b0b209208a0b9097082,
    0x38818838318300028808828308300005001b00019109118608618508519c09c18c08c0000560000ae0990910890a90980900b9082,
    0x0af0890aa0a90a6093,
    0x0820930a90a50a70a6,
    0x09608c0910a50a70a6,
    0x0820930a90a50a70a6] = some [] := by
  decide +kernel

-- p = 113, a1 = 3, a2 in [3, 7], 192 certified tuples
theorem c24 : mainCheck2 113 3 3 5
    [0x0a20b30af09e0b2086,
    0x09b0930a10960a6086,
    0x09509b0930b20a6086,
    0x1a10a118808819809819009018508518a08a00006c0000aa09708c0a709c0940990b3086,
    0x09b0940a40990b3087,
    0x09109f0aa0a00a10970a6086,
    0x0b40a50890af09008509c,
    0x0b408a0970a40af09008509c,
    0x0a408a0ac0970b409008509e,
    0x1a10a118c08c18508518a08a18308319609600003c0000a80940850a20ad0880920a709c,
    0x1a10a119509518c08c18a08a18508508200003c0000a80940850a20ac0890920a709c,
    0x1a10a119009018c08c18a08a18508508200003c0000850b40a30ac0890930a709c,
    0x0950940880920a709d,
    0x18b08b00003c0000a80940860a20ad0880930a709c,
    0x0950940880920a709c,
    0x18a08a00003c0000850b40a20ac0880930a709e,
    0x0950880940920a709c,
    0x18a08a00003c0000a80a20940880ad0860920a709e,
    0x0950890930940a709c,
    0x0950890940920a709e,
    0x0950880930940a709c,
    0x0950880930940a709e,
    0x0940920a40ae09c087,
    0x1b10b100003c00009d0870900890940a50af09c086,
    0x0950940880900a709d,
    0x0950900940a609e087,
    0x0950910940a609d087,
    0x0900a40ac09d0b4086,
    0x0b40a50a10ad09d086,
    0x0900a50b40ad09e086,
    0x0910a40b40ac09d086,
    0x0940ac0a408c0a609909208509c,
    0x0940a50890ac09308509c,
    0x0940930a50ae09c086,
    0x0940a80b20ac09c086,
    0x09408a0950870a50ac09208509c,
    0x0900940a50ae09c086,
    0x0b50a40a30920a60ac09c086,
    0x0940a508c0b209909208509f,
    0x0b50a80b20af09f086,
    0x0b50a20ab0a10ac09f086,
    0x0880940a50ad09008509c,
    0x0960940880900a709c,
    0x0870990940900a709e,
    0x0950920940a609c087,
    0x0af0940a50990920a708609f,
    0x0950920870940a609c,
    0x0940920a40ac09c087,
    0x0950880920940a609e,
    0x0940920a40ae09c087,
    0x0950940920a609e087,
    0x0a90a10870ae09408509c,
    0x0950870940920a609e,
    0x0910970940a609c087,
    0x0900970940a609e087,
    0x0940900850870a50880a10ad08609f,
    0x0960920940a609f087,
    0x0b40950930a609f087,
    0x0940900850870a50890a10ac08609e,
    0x0940970930a609e087,
    0x0870880aa0a30940ac09308509c,
    0x0b40ad0900a609c087,
    0x0930b40970a609c087,
    0x09b0960930940a7086,
    0x0940a90b20ae09e086,
    0x0960910940a709c086,
    0x0950900a609e0b4086,
    0x0950940920a609e086,
    0x0910960940a609c086,
    0x0940950880900a709d,
    0x0940a50990b309d086,
    0x0b50a90b30ad09d086,
    0x09408a0970900a709f,
    0x0b50950900a709f086,
    0x0940ab0a10ad09f086,
    0x0910a40b40ac09d087,
    0x0970870940920a609f,
    0x0b40b20a40ad09d087,
    0x0b408a0980910a609f,
    0x09d0930870850af0a5094086,
    0x0940aa0b20ad09f087,
    0x0860940a40ac09208509c,
    0x0b40ad0900a709c087,
    0x0910b40970a709c087,
    0x0900a50b40ae09f086,
    0x0a60990b30b409c086,
    0x0b50960920a609f086,
    0x0850af0a40940000610000930900960a609c086,
    0x0940870850890900a50ac08609e,
    0x09408a0970920a609e,
    0x0b50b20960a609e086,
    0x0a70a20b50a60a10ad09e086,
    0x08a0950a709409e0b4093085,
    0x09009c0940b40870860a6,
    0x09b0930b40870860970a6,
    0x1850850b40a409400006100009d09109009409c0960a6086,
    0x0940910a70a60a10ac09c09d086,
    0x09b0930a10980a7086,
    0x09108c0900a909d09c0960a6086,
    0x0b40b309c09908800003100008f0a00a10960a6,
    0x09d0930b20890880970a7,
    0x0950910a80a00b2087,
    0x0930b20950940a6087,
    0x0910a609e0a1099088,
    0x0a20b30a109d099087,
    0x09109e0a10980a6087,
    0x0940860920930a809c,
    0x0910900b80970a7087,
    0x0b30920a809d099087,
    0x0910b00a809e0a10960a6086,
    0x0a10910900b80980a6086,
    0x09b0930a10960a7086,
    0x0940920890930a909f,
    0x0930a809b09c0af0b2086,
    0x0910a00b20970a6086,
    0x09d08b0930a10960a7,
    0x09309c09009f0a009b0a8098086,
    0x09b0b30940a6099087,
    0x0a50a10990b309e087,
    0x09109e0a10970a6087,
    0x0a10910900b80960a7087,
    0x09d0930a10970a6087,
    0x1970970a10930a70000310000880860a00960940a6,
    0x0b00a10b30860000310000a20b20ad09d087,
    0x0930a00b20960a6087,
    0x09b0930a10960a7086,
    0x0a20a10b20ae09f086,
    0x09b0930a10970a6086,
    0x09109e0b20960a6086,
    0x09108c0950900a909f,
    0x09b0b30a10970a7086,
    0x0a10910900b90970a6086,
    0x09b0b30a10960a6086,
    0x0930900b90970a7087,
    0x09d0930a10960a6087,
    0x09209b0870940aa0b209f086,
    0x09109e0a10960a6087,
    0x0910b90b20970a7087,
    0x0a209c0b30b4099088,
    0x09b08b0930a10960a6,
    0x0920900880890a80b408709f,
    0x0910940a809c099088,
    0x0830990ab0a00b40a2094086,
    0x0a109109009709d0a809909c086,
    0x09309e0a10980a7086,
    0x0930900b90960a6086,
    0x0950910a809e0b2086,
    0x0910a00b20980a7086,
    0x0940870920930a909e,
    0x09b0930b20960a6086,
    0x0960930a80a00b2087,
    0x0910900b90960a7087,
    0x09b0890930a10960a6,
    0x1850850b30a30930000610000930900980a909e09f087086,
    0x09b0b30870860a10960a7,
    0x09b0930b20870860970a6,
    0x0a209b0b30b10b2086,
    0x09109e0a10960a6086,
    0x0910900b80960970a6086,
    0x0910a10960aa09e09f086,
    0x1990990a30a20940930000001990990a30a20940930000510310000900b80960a6086,
    0x09109e0a10970960a6087,
    0x0a209b0b30b10b2087086,
    0x0910af09e0b20860870a6,
    0x0910a10ac0aa09e09f087086,
    0x0930860970950940a7,
    0x0940aa09f0b10a609709e08e,
    0x0930870970950940a7,
    0x0940a909908a0a109f,
    0x0970950940a608f09f,
    0x0940ae0a70b409a09908a0a1,
    0x09008e0940910aa09c,
    0x0980880910a209e0a1,
    0x0930960950a20b008a086,
    0x0940a409e0af099088,
    0x0860960910a709e0a1,
    0x0910900a80a108f09d,
    0x0960910a20a00b408b088,
    0x0910af08c0870a609e0a1,
    0x0920950940a608709e,
    0x0a408a09d09a0b209c09b092084,
    0x08709c09b0990910a7,
    0x0950910a809d0a009b,
    0x0920a409d09908609b,
    0x09909f09d09b09c088,
    0x0920a709c09f09b088,
    0x09b09c08a09f09a09d,
    0x09e0a10ae08908609d09b,
    0x0900a409f09909e087,
    0x09d0ae09b0a108909a09e,
    0x09d09b0930a609f09a09908d,
    0x09d09b09a0890a109e] = some [] := by
  decide +kernel

-- p = 113, a1 = 3, a2 in [8, 20], 37 certified tuples
theorem c25 : mainCheck2 113 3 8 13
    [0x0a309e0ae09b08d099,
    0x0940910a409f08b0a0,
    0x0a009c09908609b09a,
    0x0a009d09908609b09a,
    0x0920ad08509909f0a409108b0a0,
    0x0920910a90860a109b,
    0x0a90860990ae09a09308309b,
    0x0930920910a609f09e08b08a,
    0x0870a209d09c09f09a,
    0x09b09c0990b008f08a09a,
    0x09e0880990a009a09b0a1,
    0x0970860b10a209509a0a309b09c09f088,
    0x0860830b10a209909d0940a30a0088,
    0x0860930aa09b09f09a,
    0x09b09909e08709c09a,
    0x0ae09f08809a0aa0a109d0950a609409c087,
    0x0a009909e09d0b409f08e09b,
    0x0a009d0990b40ac08f087,
    0x0900870b009a0940a609908c09f,
    0x08d0a40a00b409908c09f,
    0x0880980910a709f0a0,
    0x18f08f08708b08a0000120000ad0a80930820990ae09b089,
    0x09a0ac09b08c09f099,
    0x09209a08c0980960a8,
    0x09008309b08909a0b209f08e0b1086,
    0x0a00a10ac09c08a09f,
    0x09b0900870a009d0b109f0a2091089,
    0x0a30a009d0b109b09c087,
    0x19009000006f00009f09b09909d09108708d09c,
    0x0a909c0860910ad08d0ae08209b,
    0x0870940900a70a10a0,
    0x0930820a509f0ad09e087099,
    0x09d0af08c09c09e09a,
    0x0a109c09d09b099088,
    0x0870950a60a009d09b,
    0x0a60a20ae08809e0a10ad090082,
    0x18608608d00003e0000af09e08709509c0930910b30a508e] = some [] := by
  decide +kernel

-- p = 113, a1 = 3, a2 in [21, 56], 18 certified tuples
theorem c26 : mainCheck2 113 3 21 36
    [0x0990ae0a208909d09b,
    0x09b08709c09909e09a,
    0x09e09b09c08809909a,
    0x08909509c0970a4099,
    0x09d09b0b009c087099,
    0x09f09c08909d09b099,
    0x0930900a409f087099,
    0x0a20870a009d09909b,
    0x09f08709e09708b0930a50a0,
    0x0ac0b30ae0000420000870900a20a009d09b,
    0x0870970a70a109e0a0,
    0x0ad0a909c0990860ae09a09308209e,
    0x1820820b800007b0000a809b08a0a90a709608309e09a0a009c093,
    0x1ad0ad1900901a50a518708719c09c00007d0000a60910ac09b0b109a0a8086,
    0x0a609c0af09b099086,
    0x2a20a21b23921920003a21a20b229209200007d0410001910911940940871a30a319f09f19e09e00003d0000a60a40970ad09e0ac09f099086,
    0x08209f0a109c0b40a0088,
    0x0880920910900a60a0] = some [] := by
  decide +kernel

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 20 with hd | hd
      · exact LR8.leaf2 LR8.c0 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 16 with hd | hd
      · exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 17 with hd | hd
      · exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c8 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 9 with hc | hc
    · exact LR8.leaf LR8.c9 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c10 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 14 with hc | hc
    · exact LR8.leaf LR8.c11 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c12 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c13 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact LR8.leaf LR8.c14 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 13 with hc | hc
    · exact LR8.leaf LR8.c16 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c17 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · have ha1 : a 1 = 1 := by omega
      rcases Nat.lt_or_ge (a 2) 8 with hd | hd
      · exact LR8.leaf2 LR8.c18 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 22 with hd | hd
      · exact LR8.leaf2 LR8.c19 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c20 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 9 with hd | hd
      · exact LR8.leaf2 LR8.c21 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 24 with hd | hd
      · exact LR8.leaf2 LR8.c22 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c23 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    have ha1 : a 1 = 3 := by omega
    rcases Nat.lt_or_ge (a 2) 8 with hd | hd
    · exact LR8.leaf2 LR8.c24 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 2) 21 with hd | hd
    · exact LR8.leaf2 LR8.c25 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf2 LR8.c26 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
